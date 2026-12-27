import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3441021) (lf 141838208024582) (lf 141838208024582)) (lf 4094042157) (lf 12322848423038629232654) (lf 130307900334283)) (node (node (lf 9731956871) (lf 123157516910646) (lf 9731956871) (lf 9731956871)) (lf 31339772796951) (lf 6241820755) (lf 7852679221)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 121510733373595) (lf 3260675)) (node (lf 106113677861009) (lf 126457663250566) (lf 1013431976714698912) (lf 3424599))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 11409866894) (lf 62127843434573) (lf 132507057873069)) (node (node (lf 936836693155233932) (lf 128655746220096) (lf 936836693155233932) (lf 936836693155233932)) (lf 1107986125593821334) (lf 6376071251) (lf 16577880247)) (node (lf 32437539397643) (lf 4094074909) (lf 6241869901) (lf 3178789)) (node (lf 56628540137479) (lf 15638012041) (lf 1612345848116297798) (lf 3162467))) (node (node (node (lf 5033287691) (lf 123155503644696) (lf 5033287691) (lf 5033287691)) (lf 102816619602099) (lf 132506252353743) (lf 16175169768)) (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279021593) (lf 6510288969) (lf 1121531563521933528)) (node (lf 981886983818403986) (lf 35738221944865) (lf 995415378645057692) (lf 3522871)) (node (lf 3825541159) (lf 120410282221707) (lf 1108013067185733798) (lf 3539307))) (node (node (node (lf 42333143965709) (lf 133051376877596) (lf 42333143965709) (lf 42333143965709)) (lf 4094107701) (lf 6107603027) (lf 134706483716275)) (node (lf 1677910023) (lf 136902151184537) (lf 136903761928345) (lf 2023647)) (node (lf 35736342732825) (lf 14228750536) (lf 106390194929471084095537232) (lf 3227973)) (node (lf 1342130966025822218) (lf 7315628109) (lf 136904835915977) (lf 3539315)))) (node (node (node (node (lf 9799024774) (lf 3359103) (lf 9799024774) (lf 9799024774)) (lf 12684992683) (lf 114912858267791) (lf 129758144512170)) (node (node (lf 927820697673220230) (lf 136351656640566) (lf 927820697673220230) (lf 927820697673220230)) (lf 1396146674501730326) (lf 7852499029) (lf 136905641320661)) (node (lf 101715631349897) (lf 102816283967642) (lf 120410684874907) (lf 3416479)) (node (lf 864779649611399312) (lf 5973352521) (lf 63229100089443) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 126453501706256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 62128917192783) (lf 130307833036972)) (node (node (lf 5570224147) (lf 119860592590926) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 6376071191) (lf 66528306077785)) (node (lf 50031738707979) (lf 106115557187757) (lf 53332555702301) (lf 3326245)) (node (lf 11342766215) (lf 58829174317131) (lf 128108608643271) (lf 3408231))) (node (node (node (lf 9597722763) (lf 133051108442136) (lf 9597722763) (lf 9597722763)) (lf 133603213615283) (lf 123709085556881) (lf 132506990739664)) (node (node (lf 86321931657363) (lf 133055940280416) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297269) (lf 5973286937) (lf 1121531562716496056)) (node (lf 85837127663781805736280084) (lf 11806492703664571285536) (lf 6510338127) (lf 3506491)) (node (lf 7046897705) (lf 129206509461643) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 95118293049483) (lf 1572928) (lf 95118293049483) (lf 95118293049483)) (lf 12685058227) (lf 7718199315) (lf 135805995212979)) (node (lf 100615582834835) (lf 9150418326558640242840) (lf 1117012018828214424) (lf 1056865)) (node (lf 53330676293661) (lf 6912860231) (lf 123710025212121) (lf 3211591)) (node (lf 102815948431499) (lf 13758980237) (lf 132506789159081) (lf 3375481)))) (node (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 122609439662223) (lf 129207784521898)) (node (node (lf 44533509398543) (lf 126456320278586) (lf 44533509398543) (lf 44533509398543)) (lf 135802102669491) (lf 14295916693) (lf 136355885498580)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 990912328639266970) (lf 3547567)) (node (lf 368681) (lf 14564270279) (lf 133606435250403) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 136349106503696) (lf 92919001391241) (lf 92919001391241)) (lf 11216124826914660876304) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 1540282755513466950) (lf 13872528070710125199416)) (node (lf 120407060603027) (lf 106115557138589) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 127004935774343) (lf 58829174300683) (lf 128108608413863) (lf 3539303))) (node (node (node (lf 10403045515) (lf 102265050841116) (lf 10403045515) (lf 10403045515)) (lf 133602945163411) (lf 132505178546321) (lf 63228563054643)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 101717107875993) (lf 66526963769369) (lf 7852499005)) (node (lf 6936696433977169445004) (lf 12953551032) (lf 15101321435) (lf 3375425)) (node (lf 12416524425) (lf 1053955576194228362) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 1884262) (lf 112711552966797) (lf 112711552966797)) (lf 12416622741) (lf 133604958691475) (lf 1108019665060905138)) (node (lf 100065759912070) (lf 33539064422427) (lf 12765570287955625001034) (lf 8658034753)) (node (lf 53330676293649) (lf 127007486189767) (lf 123710025179297) (lf 3408207)) (node (lf 15772115115) (lf 15906611405) (lf 1117020816129196200) (lf 3473785)))) (node (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (lf 11409866894) (lf 999913480378695822) (lf 7584194637)) (node (node (lf 114909770817679) (lf 113262583201856) (lf 114909770817679) (lf 114909770817679)) (lf 828762948696850582) (lf 16443482325) (lf 16712130803)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 53332555817037) (lf 3277083)) (node (lf 1482925) (lf 15638077641) (lf 1892455) (lf 3440993))) (node (node (node (lf 900803498022609030) (lf 102264782405656) (lf 900803498022609030) (lf 900803498022609030)) (lf 32439284424723) (lf 114912858316945) (lf 13577380161132188794928)) (node (node (lf 14161207443) (lf 126458467762266) (lf 14161207443) (lf 14161207443)) (lf 66524279119897) (lf 1777753) (lf 136905775456441)) (node (lf 120409073868947) (lf 864795044384964764) (lf 121510733455517) (lf 3162419)) (node (lf 127005875298439) (lf 12175328519691929477130) (lf 135805189808295) (lf 3359083))) (node (node (node (lf 13624369291) (lf 123155772080156) (lf 13624369291) (lf 13624369291)) (lf 1089971177462849682) (lf 8855446076609906966672) (lf 1666395090623021106)) (node (node (lf 954862087250813074) (lf 136355146301546) (lf 954862087250813074) (lf 954862087250813074)) (lf 136902151184565) (lf 136903762026649) (lf 1711438234930348092)) (node (lf 8117414155484147122316) (lf 178126521466952) (lf 1843297) (lf 3506497)) (node (lf 1400875) (lf 5436448843) (lf 13282196226605859799080) (lf 3391859))) (node (node (node (lf 43431850270731) (lf 2031736) (lf 43431850270731) (lf 43431850270731)) (lf 16443154581) (lf 133055135768722) (lf 2007157)) (node (lf 48930482233367) (lf 1414162721943142426) (lf 122610379350227) (lf 3162371)) (node (lf 123705863938201) (lf 126457663258823) (lf 123709890896033) (lf 3539279)) (node (lf 1417261) (lf 44535523139655) (lf 1630362445917470794) (lf 3219847))))) (node (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 114912858300615) (lf 130307900334251)) (node (node (lf 13892722831) (lf 126456051843126) (lf 13892722831) (lf 13892722831)) (lf 30239992635415) (lf 7852433491) (lf 8121131093)) (node (lf 119307817394327) (lf 103366643826858) (lf 122610245066955) (lf 3293443)) (node (lf 123705863905425) (lf 1646665) (lf 1013431976446263456) (lf 3473751))) (node (node (node (lf 11208417415) (lf 113259361976336) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 53331750412361) (lf 130307900154029)) (node (node (lf 936836693155233928) (lf 131954281152576) (lf 936836693155233928) (lf 936836693155233928)) (lf 1515577) (lf 5973368903) (lf 16577781943)) (node (lf 50029725442059) (lf 4094009373) (lf 6241869853) (lf 3195173)) (node (lf 1324087979945549830) (lf 8560262142083443769480) (lf 1612345848116297766) (lf 3309923))) (node (node (node (lf 2885902347) (lf 126454038577176) (lf 2885902347) (lf 2885902347)) (lf 100617462112403) (lf 123709085573265) (lf 132506990739664)) (node (node (lf 15944596496403) (lf 126458870415456) (lf 15944596496403) (lf 15944596496403)) (lf 94300641405253634983526424) (lf 8120967257) (lf 1121531563521933496)) (node (lf 981886983818403978) (lf 35737953509409) (lf 1826911) (lf 3211577)) (node (lf 7046766631) (lf 129206375243915) (lf 1108012517094375590) (lf 3244397))) (node (node (node (lf 86321394720907) (lf 136349911810076) (lf 86321394720907) (lf 86321394720907)) (lf 3825639445) (lf 7718215763) (lf 134706483585203)) (node (lf 3691192343) (lf 136901614182553) (lf 1117015867454554312) (lf 2015454)) (node (lf 53328528777241) (lf 1630279) (lf 106390194929471084095537184) (lf 3293509)) (node (lf 12550774955) (lf 14027432139) (lf 136904835915945) (lf 3309941)))) (node (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 122609573945487) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 1396146124410372118) (lf 14564368595) (lf 136905641320629)) (node (lf 119309428072601) (lf 1548349) (lf 999920078253867210) (lf 3449251)) (node (lf 1008894837687255184) (lf 7047094345) (lf 194620672491619) (lf 3440987))) (node (node (node (lf 22541666230281) (lf 128652524994576) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 53331750412305) (lf 131957301805228)) (node (node (lf 5570256915) (lf 123159127523406) (lf 5570256915) (lf 5570256915)) (lf 35737953558569) (lf 5973270551) (lf 66528306077753)) (node (lf 10404224881745549475850) (lf 106115557187741) (lf 6510321693) (lf 3162407)) (node (lf 15503532199) (lf 58829979623499) (lf 128108608643239) (lf 3424615))) (node (node (node (lf 10403029131) (lf 136349643374616) (lf 10403029131) (lf 10403029131)) (lf 133602810945683) (lf 132505178579089) (lf 1990771)) (node (node (lf 99516071190675) (lf 136354475212896) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719529) (lf 8120901657) (lf 1121530463204868280)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 778331) (lf 3522875)) (node (lf 12416524455) (lf 129207314768011) (lf 62129454243881) (lf 3408241))) (node (node (node (lf 95118293082253) (lf 1687630) (lf 95118293082253) (lf 95118293082253)) (lf 12148170901) (lf 12470512453668838203410) (lf 133605898215603)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 1117015867454455960) (lf 1056833)) (node (lf 35736342700049) (lf 5302181895) (lf 123710025212113) (lf 3162443)) (node (lf 129205167038635) (lf 14832771277) (lf 136904835670185) (lf 3408249)))) (node (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 999913480378728646) (lf 1941613)) (node (node (lf 114908697059469) (lf 128655343566906) (lf 114908697059469) (lf 114908697059469)) (lf 135802102669479) (lf 14832836821) (lf 136355885498548)) (node (lf 7969822190145161576596) (lf 4362575931) (lf 999919527894007962) (lf 3383707)) (node (lf 160532187676712) (lf 15638012103) (lf 15705358563) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 62128917192721) (lf 62129454063665)) (node (node (lf 14161191059) (lf 133054732320846) (lf 14161191059) (lf 14161191059)) (lf 66524279136281) (lf 1540282755513466902) (lf 13872528070710125068344)) (node (lf 102814874558603) (lf 106115557073053) (lf 123709890978005) (lf 3244331)) (node (lf 12282290311) (lf 58829979607051) (lf 135805190037703) (lf 3211625))) (node (node (node (lf 11476787339) (lf 105563585773596) (lf 11476787339) (lf 11476787339)) (lf 133603213598867) (lf 132506252353681) (lf 1666395641519816786)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297257) (lf 66526426767385) (lf 7315628093)) (node (lf 8117288054694580748428) (lf 106115490054304) (lf 15101321423) (lf 3408193)) (node (lf 15637881001) (lf 1053962173263995018) (lf 66528037642281) (lf 3506545))) (node (node (node (lf 918828891648401546) (lf 1917034) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443187381) (lf 133605361344659) (lf 9076897096180008894642)) (node (lf 100065692762246) (lf 1414163272303001642) (lf 12765570287955625000986) (lf 8657969249)) (node (lf 10625756950164750401552) (lf 113812943986823) (lf 123710025113761) (lf 3440975)) (node (lf 15771984011) (lf 15906480269) (lf 1117024664621220008) (lf 3506553)))) (node (node (node (node (lf 11208302727) (lf 1179664) (lf 11208302727) (lf 11208302727)) (lf 1392806) (lf 999912930287337614) (lf 7584194605)) (node (node (lf 114908697043081) (lf 119859653066816) (lf 114908697043081) (lf 114908697043081)) (lf 1107986675685277862) (lf 14832803989) (lf 16712130791)) (node (lf 1269787) (lf 4362575925) (lf 6510321755) (lf 3490077)) (node (lf 12081004712) (lf 14027399305) (lf 57731273482311) (lf 3490145))) (node (node (node (lf 900812294115631238) (lf 105563317338136) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225878470707) (lf 123709085573321) (lf 13577380161131920359472)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 35737953443865) (lf 6510288981) (lf 136905641238745)) (node (lf 120409073868939) (lf 1581121) (lf 121510733389981) (lf 3359031)) (node (lf 1035927981128999046) (lf 120410416455883) (lf 1108013067185963206) (lf 3391851))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 1089973376486105234) (lf 8855446076609906933904) (lf 135806129692883)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614280857) (lf 136904298930377) (lf 1711438234393477180)) (node (lf 8117414157133615890572) (lf 1679561) (lf 53332555800609) (lf 3522881)) (node (lf 58827831877675) (lf 6241755211) (lf 136905372803303) (lf 3424627))) (node (node (node (lf 43431850270727) (lf 105565330604086) (lf 43431850270727) (lf 43431850270727)) (lf 9002857885867424759956) (lf 1089990970819895442) (lf 8121131123)) (node (lf 48932092846103) (lf 103916399648939) (lf 122610379350219) (lf 3187075)) (node (lf 106113677893777) (lf 113263121064070) (lf 123709622460577) (lf 3162451)) (node (lf 3288703019) (lf 12322848423588720623686) (lf 1630362445917470762) (lf 3375485))))) (node (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 114912858300559) (lf 130307900137643)) (node (node (lf 13892706443) (lf 128655075131446) (lf 13892706443) (lf 13892706443)) (lf 1396146674501828646) (lf 6241853525) (lf 8121131061)) (node (lf 101715631349909) (lf 103366643826842) (lf 122610245066907) (lf 3326211)) (node (lf 123708011454617) (lf 5436416071) (lf 1013430876934635680) (lf 3490135))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 62127843434569) (lf 132507057627309)) (node (node (lf 936836693155217544) (lf 133053792796736) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737953558581) (lf 5973368855) (lf 1117028513516142774)) (node (lf 50031738724379) (lf 95507501207548606221221916) (lf 6510321749) (lf 3227941)) (node (lf 1324114368224616454) (lf 1663051) (lf 1612345848116068390) (lf 3342691))) (node (node (node (lf 5033385995) (lf 128653061865496) (lf 5033385995) (lf 5033385995)) (lf 133602945179827) (lf 132505178595473) (lf 16175169744)) (node (node (lf 29139004497941) (lf 128657893703776) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719541) (lf 6510288921) (lf 1121531563521802424)) (node (lf 981886983751221386) (lf 11806492703664571351088) (lf 6510338139) (lf 3359035)) (node (lf 3825606697) (lf 129207314800843) (lf 1908841) (lf 3309933))) (node (node (node (lf 95117487743115) (lf 1490998) (lf 95117487743115) (lf 95117487743115)) (lf 7852204085) (lf 7718264915) (lf 135805995344083)) (node (lf 3691175955) (lf 7084382990303170461848) (lf 1008925627771322520) (lf 1056889)) (node (lf 35736342732817) (lf 5302198343) (lf 106390194929471084095471648) (lf 3342661)) (node (lf 11611234443) (lf 14832738507) (lf 136905372803273) (lf 3342709)))) (node (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 113813078204559) (lf 129758144315562)) (node (node (lf 26940249612303) (lf 119859250413626) (lf 26940249612303) (lf 26940249612303)) (lf 101717107957927) (lf 14832804051) (lf 134706483601589)) (node (lf 119309428007049) (lf 35738222026805) (lf 999920078253867162) (lf 3482023)) (node (lf 1008911880453062800) (lf 7047159881) (lf 194621209362531) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 62127843434513) (lf 1974385)) (node (node (lf 10134659219) (lf 126457662455886) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 6376022087) (lf 66527500640313)) (node (lf 10404368996933625331722) (lf 103916399665309) (lf 6241820701) (lf 3211559)) (node (lf 100616656707719) (lf 58829979639883) (lf 135805324288199) (lf 3457383))) (node (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (lf 102816619585683) (lf 132506252353737) (lf 64329148555315)) (node (node (lf 117108257235091) (lf 128658296356966) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719513) (lf 66526426865689) (lf 7852630109)) (node (lf 121508719730837) (lf 106115557171361) (lf 6376087631) (lf 3244349)) (node (lf 11342766217) (lf 1053962173398221003) (lf 66527500755017) (lf 3441009))) (node (node (node (lf 112710479126669) (lf 1785946) (lf 112710479126669) (lf 112710479126669)) (lf 16443154611) (lf 133605361361107) (lf 1108019665061036242)) (node (lf 83573018345606) (lf 1531963) (lf 1794139) (lf 8658034801)) (node (lf 53328528744465) (lf 6912794631) (lf 123710025212065) (lf 3342667)) (node (lf 129204227498123) (lf 15906513101) (lf 1117024664621465768) (lf 3424633)))) (node (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (lf 1062952877763674252) (lf 936862535504150670) (lf 7584194667)) (node (node (lf 88520417992841) (lf 133053390143546) (lf 88520417992841) (lf 88520417992841)) (lf 100617327796375) (lf 16443449557) (lf 134706416484532)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 1810525) (lf 3490073)) (node (lf 1417385) (lf 13490512009) (lf 16242229475) (lf 3375457))) (node (node (node (lf 110512261177481) (lf 1245208) (lf 110512261177481) (lf 110512261177481)) (lf 32439284441139) (lf 123709085573325) (lf 13577380161132188991568)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 35737953542169) (lf 1540282755513368598) (lf 13872528070709319761976)) (node (lf 120407060603019) (lf 864795044787683500) (lf 123709890977997) (lf 3309867)) (node (lf 15503646887) (lf 12175256455500821782538) (lf 135805190037671) (lf 3309929))) (node (node (node (lf 13624270987) (lf 113260167282716) (lf 13624270987) (lf 13624270987)) (lf 837769598330101906) (lf 8265082710607389065360) (lf 1666395641519816754)) (node (node (lf 117110136348821) (lf 131957099724906) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297241) (lf 136904298930389) (lf 1711438234930479196)) (node (lf 8117414157133615939732) (lf 12953551008) (lf 14967070927) (lf 3440961)) (node (lf 15637749897) (lf 1053962173398212746) (lf 13282160193960348811304) (lf 3539313))) (node (node (node (lf 918828892453707914) (lf 1966192) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685058197) (lf 133055538430163) (lf 1099011914909499570)) (node (lf 1253401) (lf 1414163272303001626) (lf 12765570287955624935450) (lf 8657969217)) (node (lf 88521223381137) (lf 127007083520135) (lf 123709890961617) (lf 3457359)) (node (lf 129205167022219) (lf 8707854109071898132620) (lf 1925227) (lf 3539321)))) (node (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (lf 1392782) (lf 1712209) (lf 13429734148749316948012)) (node (node (lf 720655664502898824) (lf 123158187999296) (lf 720655664502898824) (lf 720655664502898824)) (lf 1107986675685277846) (lf 16443416725) (lf 16712130743)) (node (lf 32437539397651) (lf 4362575917) (lf 53332555816989) (lf 3522845)) (node (lf 1368103) (lf 15638143177) (lf 57731273482279) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 113259898847256) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225610002451) (lf 132505178595529) (lf 132507057856721)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (lf 66524816023593) (lf 8120901717) (lf 136905641238713)) (node (lf 837755303000948874) (lf 35738222010417) (lf 123709890928797) (lf 3408183)) (node (lf 1384489) (lf 129206509478091) (lf 1108013067185963174) (lf 3441003))) (node (node (node (lf 7453250302387237781643) (lf 128653330300956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 8855446076609772716176) (lf 135806129692851)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 123709622395033) (lf 1056863)) (node (lf 1318945) (lf 1745097) (lf 53332555735073) (lf 3547567)) (node (lf 58827831861259) (lf 6241787981) (lf 132506789404873) (lf 3473779))) (node (node (node (lf 9731956875) (lf 113261912113206) (lf 9731956875) (lf 9731956875)) (lf 1499191) (lf 133055538421906) (lf 66528306159669)) (node (lf 48932092911641) (lf 103916399583387) (lf 121510733439179) (lf 3195139)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 1013431976714764496) (lf 3342675)) (node (lf 4094009387) (lf 12322848423588720623630) (lf 1630362445917274154) (lf 3391869))))) (node (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 122609573945543) (lf 129758144512202)) (node (node (lf 13892706439) (lf 131953610063926) (lf 13892706439) (lf 13892706439)) (lf 1396146674501828630) (lf 5973385237) (lf 13724918087124272185396)) (node (lf 119307280490633) (lf 103366643761306) (lf 122610245001371) (lf 3350935)) (node (lf 123708011454609) (lf 5973286983) (lf 1859683) (lf 3359067))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 44535523123217) (lf 131957302051020)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 31339772813337) (lf 6376071239) (lf 2039929)) (node (lf 50031738707987) (lf 106115557187765) (lf 6510321741) (lf 3309861)) (node (lf 12282306727) (lf 50033081294923) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 5033517067) (lf 131951596797976) (lf 5033517067) (lf 5033517067)) (lf 102816485367955) (lf 132506252353741) (lf 16175136976)) (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 8120901705) (lf 9187586568371679461560)) (node (lf 1286173) (lf 11806492703664571351072) (lf 794719) (lf 3391803)) (node (lf 7046832169) (lf 120410416439435) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 112709673787531) (lf 1523770) (lf 112709673787531) (lf 112709673787531)) (lf 12416622771) (lf 6107586579) (lf 135805995344051)) (node (lf 3691175943) (lf 9150449853405433594024) (lf 1117015867454554264) (lf 1056881)) (node (lf 53328528777233) (lf 56629748359175) (lf 106390194929471083827036192) (lf 3162439)) (node (lf 15772000427) (lf 15906480331) (lf 136905372803241) (lf 3252619)))) (node (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 122609439694991) (lf 1062978719843958954)) (node (node (lf 44532435656719) (lf 123157785346106) (lf 44532435656719) (lf 44532435656719)) (lf 101717107957911) (lf 16443416787) (lf 136905641074869)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 999920078253801626) (lf 3514795)) (node (lf 1008911880453030032) (lf 14027399367) (lf 194621209395299) (lf 3539291))) (node (node (node (lf 84122371432583) (lf 133050571571216) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 62128917192781) (lf 62129722695729)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 6376022039) (lf 13872528070710125199448)) (node (lf 102814874558611) (lf 103916399599773) (lf 6241755165) (lf 3309863)) (node (lf 127005875314855) (lf 50033081278475) (lf 135805324288167) (lf 3506535))) (node (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (lf 133603213631667) (lf 123709085524113) (lf 64329148424243)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184567) (lf 66526963769417) (lf 7852630077)) (node (lf 121508719730829) (lf 106115490054304) (lf 778319) (lf 3350935)) (node (lf 15637749927) (lf 981897982156300426) (lf 66527500754985) (lf 3457393))) (node (node (node (lf 112711552868493) (lf 1835104) (lf 112711552868493) (lf 112711552868493)) (lf 12685090997) (lf 120410819158163) (lf 1108019665061036210)) (node (lf 100065759912082) (lf 33539064487963) (lf 51133398212635) (lf 8658034785)) (node (lf 53330676293657) (lf 12027736546106405347334) (lf 123710025179345) (lf 3359055)) (node (lf 12550758539) (lf 14027432077) (lf 1080992019110232232) (lf 3449251)))) (node (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 11476983951) (lf 999913480378728590) (lf 7315742765)) (node (node (lf 114908697059465) (lf 136351925076026) (lf 114908697059465) (lf 114908697059465)) (lf 135801968320663) (lf 14564368533) (lf 136355885252788)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 53332555817045) (lf 3244315)) (node (lf 1482921) (lf 14564335817) (lf 16242262243) (lf 3408225))) (node (node (node (lf 756688309946753158) (lf 100065759117336) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225610018867) (lf 132505178595533) (lf 13577380161132188991536)) (node (node (lf 12013723795) (lf 123159932829786) (lf 12013723795) (lf 12013723795)) (lf 66524816023605) (lf 1540282755110715414) (lf 136905775456473)) (node (lf 120409073885339) (lf 851282596235411612) (lf 123709890977949) (lf 3211569)) (node (lf 15503515783) (lf 12175328513094859710474) (lf 127008828350631) (lf 3342697))) (node (node (node (lf 11476885643) (lf 119857237147676) (lf 11476885643) (lf 11476885643)) (lf 1089973376620331187) (lf 8855378520966094717072) (lf 1666395641519685682)) (node (node (lf 810733705035423890) (lf 133056611369066) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115288703129) (lf 123709622493337) (lf 1711438234930479164)) (node (lf 8117414157133615939724) (lf 12953518240) (lf 123160269373646) (lf 3473729)) (node (lf 1044936279962468488) (lf 1679437) (lf 13282196222757367775272) (lf 3359091))) (node (node (node (lf 1171471) (lf 1982578) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 119860996235410) (lf 1108019114164240562)) (node (lf 31338296188951) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 8657838145)) (node (lf 106113677893785) (lf 127007486173319) (lf 123709890961569) (lf 3490127)) (node (lf 1053944578930204810) (lf 1695823) (lf 59930564976683) (lf 3187075)))) (node (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 1360014) (lf 53331750412365) (lf 132507057873101)) (node (node (lf 936828446616682632) (lf 126456722931776) (lf 936828446616682632) (lf 936828446616682632)) (lf 1107986675685179542) (lf 9003002018649834406036) (lf 16577880295)) (node (lf 50029725442067) (lf 4362575901) (lf 6241869909) (lf 3326241)) (node (lf 56628540153895) (lf 14564270217) (lf 57731273252903) (lf 3539297))) (node (node (node (lf 1812062219) (lf 119856968712216) (lf 1812062219) (lf 1812062219)) (lf 11289920813158069854226) (lf 114912858284177) (lf 132506990739664)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 66524816023577) (lf 5973385241) (lf 136905641107641)) (node (lf 981870491076804746) (lf 35738222010401) (lf 123709890863261) (lf 3424567)) (node (lf 3288670247) (lf 129207314784459) (lf 1044962122311188646) (lf 3457387))) (node (node (node (lf 15944059559947) (lf 131951865233436) (lf 15944059559947) (lf 15944059559947)) (lf 3825639475) (lf 1728595) (lf 134706483716307)) (node (node (lf 1677910035) (lf 136355683172466) (lf 1677910035) (lf 1677910035)) (lf 136902151184553) (lf 136904298930329) (lf 25636634718)) (node (lf 18143888220177) (lf 1745101) (lf 53332287299617) (lf 3178821)) (node (lf 1342104577746755594) (lf 5436448781) (lf 132506789404841) (lf 3506547))) (node (node (node (lf 113809185431691) (lf 119858981978166) (lf 113809185431691) (lf 113809185431691)) (lf 31339772796967) (lf 1744981) (lf 7852679253)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 121510733439131) (lf 3227907)) (node (lf 123708011454621) (lf 126457260597382) (lf 1013431976714764448) (lf 3359063)) (node (lf 7315234859) (lf 12322848423588720590862) (lf 1630361895557480490) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2386214854907f5 0x105a471c39706c1 0x1e9a472c41b071e 0x171c46547a79016) (w 0x202c3a848e79186 0x1d6e388875a91d3 0x1d54475c7ef0fd9 0x1fb43f787cc8eab)) (q (w 0x23be117834a91db 0x1e62478c5910b75 0x1fb63f688f38fde 0x23de35988f58ace) (w 0x1b7a47cc5c70d5d 0x1fa247dc7131012 0x202c40448fd9016 0x240636f879511ff))) (q (q (w 0x1e9c3f449038ace 0x24162e388f90b42 0x20a23a2c80b0e89 0x206a483c8cf0866) (w 0x1c9a484c8750866 0x242e0c987630f26 0x1c343d6490d86b2 0xa72487c5a70f5b)) (q (w 0x1fa2488c2a10396 0x244e36f88ff91fe 0x23f439d491591f2 0x245e1e2850a91fb) (w 0x238a48cc1cf0be5 0x202c3e4491b87c6 0x247e1ad83d2923b 0x10e621c843f06c1)))) (q (q (q (w 0x88221fc70f0fe5 0x76418347f383e2 0x3ac0d9829e9243 0x249612783029247) (w 0x2052409c8130dbd 0x219a493c6df0e22 0x1ab431d492983e2 0x1f241a585671257)) (q (w 0x22496c7510f2a 0x1fdc39c492f84a6 0x8fe0c9823f0e42 0x17c239cc2af0509) (w 0xd12498c3930b62 0x9cc34b49338626 0x1a1418a86d6926b 0x10dc1b049378dca))) (q (q (w 0x18321bec38f06fa 0x188449cc21d00aa 0x99c12a493b83ce 0x24fe3a28750927b) (w 0x246a4a0c5db0c81 0x14342bf85810916 0x1d824a1c5510a1e 0x14c41ac87910fce)) (q (w 0x1d8616b819a8a63 0x1e463fe87ff0f2d 0x21ba4a2c4410b05 0x1e743cd494782f2) (w 0x1dd24a5c7591293 0x11342c1494d8fa2 0x1dde3ce8776929f 0x1d4a4a8c70b0e7d))))) (q (q (q (q (w 0x21b24a9c7fd0ffe 0x4d400449558a96 0x202c3c349578262 0x1d224adc79512b3) (w 0x1ffc3a3470f8e1e 0x1c3e387878c8e8f 0x223a4c9571119 0x1d244aec12f0266)) (q (w 0x257e4ac87fa8e93 0x258629a843b06c1 0x1d02407c80f0dbd 0xb743b04927924e) (w 0x258e0da821a8ec3 0x5060a180070281 0x21aa0a1c43506c1 0x202c39d49658a9e))) (q (q (w 0x10fe21f86b28e77 0xbd24b3c7550d65 0x1fbc3c049698466 0x1dfe405877e92d7) (w 0x2d4079496d8fd2 0x10fe21f878492df 0xa824b8c1e50439 0x130c43c4973836a)) (q (w 0x22224bbc86f12eb 0x1e524bcc8810986 0x1ffc3fe497b8efe 0x25fe0e7819a92fb) (w 0x64c3a187f90e45 0x26063af83588e87 0x1c1e0c987070e51 0x98e1ac82631215)))) (q (q (q (w 0x21ba394c6a10dc5 0xca41a8490b8a8e 0x1b24345897e9307 0x15c181497f8d8a) (w 0x7bc0044985860a 0x26260f8821a930f 0x1cf24c5c1f10c19 0x1644304498d8e8e)) (q (w 0x26462a986e2931f 0x1e543b7c80b0edd 0x1e263ff87889327 0x265637486e51195) (w 0x265e37686f31195 0x17024ccc46510d9 0xd5a4cdc1ab0bbe 0x267e166899d830a))) (q (q (w 0x9d424d814d01b5 0x104c1f28360829b 0x5324d0c4350b02 0xf1c285414d815a) (w 0x26960da85c09347 0x22e24d3c1b50441 0x20224d4c8d108ca 0x202636f834911d2)) (q (w 0x83410d48e9863e 0x26b622086451357 0xb0a4d7c5c70b49 0x162443942c38e86) (w 0x23124d8c8770e87 0x9ac06d49b38b12 0x26de29d8152936b 0x2144dcc1ef0439)))))) (q (q (q (q (q (w 0xdf61be86469377 0x191432083990be1 0x26fe0d3821e937b 0x265c46386ef11b9) (w 0x3a4126829c932f 0x270e1ce86469383 0x1c343e749c5872e 0x216429188b6938f)) (q (w 0x824108860c9393 0x27361f6862a9397 0x11761ae835f08b9 0x1fa44e7c80b0f71) (w 0x18d447686b493a3 0x274e1bb841891db 0xf4a3edc7ef0fb5 0x275620c841b07c6))) (q (q (w 0x275e02680530139 0x1f5a3dcc91d0f71 0xfb4314480b9016 0x27663238641123b) (w 0x66417349db83a6 0xf941e842e7832a 0xd1a4eec50d0a26 0x1fea4a9c6d912a6)) (q (w 0x23b24efc5f9139e 0x23b636e86150b8e 0x2786133826f0609 0x1b544f1c97d0fd5) (w 0x1fdc37c49e58d62 0x64c000872113cf 0x27ae26886b293d3 0x1f624f6c67b10f1)))) (q (q (q (w 0x12a414349ef8ffe 0x1c243f4873d0d66 0x1b743eb87d90e26 0xa1c47e86b28953) (w 0x12a432b84af0942 0x1ffc3d444a98dba 0x125c06d44af8fb2 0x1c261cf803a892f)) (q (w 0x1be637d86f90001 0x1f2a37dc38f06fd 0x19ec32b473d92fa 0xa2447e86b48f53) (w 0x106c37d84168fb3 0xab4157884a8df7 0x27ce19b835093e3 0xd824fac195032e))) (q (q (w 0x1c443a549f7887a 0x1d2e33d86d88e23 0x1fea4f5c2b313d5 0x16430849f98e8a) (w 0xf1420d49fb80ae 0x14c02a861093fb 0x8ec33d84a893ff 0x28062e386b48953)) (q (w 0x1d5a501c6790ca9 0x764110470d8e1a 0x2816013821e8eaf 0x1f3a503c1f10439) (w 0x2634142470d8e1a 0x28261578868931b 0x282e34d86990b29 0x283635086a30b29))))) (q (q (q (q (w 0x1efa507c1390a19 0x83410e47bf8fa2 0x284e104821c9423 0xbd250ac0570441) (w 0x1ffc3dd4a178476 0x286624784788f77 0x106250dc2cb06a1 0x1c441794a1d887a)) (q (w 0x1c2c39f8284943f 0x1fdc3bd470b8466 0x1dee2e285a08e7f 0x25823b5c7f70ed5) (w 0x15fc2c189618a66 0x15f2511c6e11443 0x1b744774a258882 0xe541c981d691df))) (q (q (w 0x28a626586b4944f 0x1b6a500c6dd1401 0x7641844a2b8c2a 0x28be15988a6945b) (w 0x1eaa518c6150c71 0x14d41b047ab8fde 0x28ce18c88528fdf 0x142a51ac49306c1)) (q (w 0x150c3714a378a6a 0x28ee26d83609473 0x194a51ec19505d5 0x1f5e2c487130fae) (w 0x1b0436482730d29 0x290629987ee947f 0x2282521c4cb0d65 0x17ba522c89f0b12)))) (q (q (q (w 0x291e36086c503a6 0x277e36e89df0db5 0x200c524c7bf0bf9 0x50e21d81429007) (w 0x2734525c21106a9 0x293e2208412949b 0x29461ab826f06a9 0x1c4e38987fb0db5)) (q (w 0xd6400089e70ebd 0x8d411c89e88ebf 0x294e13b869693cf 0x15fa52ac44d06c1) (w 0x13a452bc58307d6 0xc2252cc35b06be 0xca41834a5b849e 0x16041cb857e94bb))) (q (q (w 0x2986245850a94bf 0xd82513ca2706fd 0xe441bd4035806a 0x2996219856694c7) (w 0xa823e9c79d0fa5 0x19b2533c24f0d42 0xf142094a698932 0x1b040e986c494d7)) (q (w 0x29be127867694db 0xa722dbc5b70b29 0x11242c04a718486 0x23fc3594a73830e) (w 0x29d633d88ff8dbe 0x203253bc9010ac5 0x1b7c2788a798f12 0xe9c1d7875e94f7))))))) (q (q (q (q (q (q (w 0xe641c785c094fb 0x142c02c83d094ff 0xc7c1a34a818a1a 0x259c1a34a838dd6) (w 0xfc431449678de2 0x13c43898786950b 0x1e1e30a85f88e27 0x191a527c553149d)) (q (w 0x5dc1a94a878bb6 0x119c230875e9513 0x204640886de9517 0x1a6c36147d18fa2) (w 0x137426b8360951b 0x2a462e28646951f 0x28ea549c2bf0d6a 0x111c52a4a3b89aa))) (q (q (w 0x240f2819a94ab 0xd8254ac1b70356 0x2a5e4e286410c4a 0x246c1b083ed0c15) (w 0x9dc181460b872e 0x23d435a491b84da 0xf247ac5c709a2 0x2a6605280a1002e)) (q (w 0x105a54dc51b09e9 0x1e6a54ec05900a2 0x93c33747d38fa6 0x249e4938286953f) (w 0x1dd620087d10ee9 0x1e063c088f30ac5 0x159a479c5df0b79 0x145453b4aa18846)))) (q (q (q (w 0x2a9640686de9547 0x29da553c7fd0ffe 0x2a9c36a4aa98a56 0x2ab6168829e9557) (w 0x2a22557c51b14ed 0x1ffc4064a898656 0x1d941ac47fd8ffa 0x18ac0d888f28ecb)) (q (w 0x1a6437141b18336 0x203631e86c08fff 0x18d43e7c7d10f9d 0x1e163ce87848fa3) (w 0x1ff636f87fd0db5 0x160a479c1f5125d 0xe40eb4ab18306 0x2ace38888148073))) (q (q (w 0x1d0255ac6df05f2 0xacc49347418eba 0x842094ab781c6 0x24042b04ab9882e) (w 0x2af616a86c49577 0x1b6a55fc31905e9 0x1e6e3cd879d100a 0x20162098ab906fd)) (q (w 0x1682560c4b90af9 0x2e414e4ac38b8e 0x170c01282a0958b 0x16f40e586c8958f) (w 0x6bc2de4ac98bc6 0x19ba566c5e31597 0xdea567c68b048a 0x1b52568c3cf0006))))) (q (q (q (q (w 0xdea569c6350e7a 0x16ec56ac5bd004e 0x2b661bb85c295af 0x24662dd89190b85) (w 0x1b0256dc2770609 0xef44024add8bb6 0x2b861b0814315bf 0x17ba51bc3bf146d)) (q (w 0x2b963648ae3839e 0x2b9e34582450ce1 0x1a5a1acc76306b1 0x1d8e336867704da) (w 0x1912574c161068d 0x70c2ec4aeb8896 0x1b122ecc5a10b4e 0x1e743c64aed89b2))) (q (q (w 0x2bbe09d85128f1b 0x127a559cab30dbd 0x16c1e74af181a6 0xbd2579c6090c0e) (w 0xe943034ab39566 0x2406480856495eb 0x29e636f8a7909e5 0x2bde2c084930b05)) (q (w 0x238257cc36907f5 0x15443714afb86d2 0x28962a98a2495fb 0x18fa57fc69f0dc5) (w 0x8c14d4b018bb6 0xb3c3624b03853a 0x26d605889b4960b 0x29ba4d2c6a31349)))) (q (q (q (w 0x12645294a6f8d42 0x2b7634d8adc960f 0x268a47cc6ed11f1 0x1bbc4f549a38aaa) (w 0x2b3634e8acc93d7 0x245a54dc5451535 0x1bb448249178aaa 0x25fe34c897e920b)) (q (w 0x2b22532c6f314c9 0x15145574ac98d36 0x26861ad89a09613 0x23d2474c6eb11d1) (w 0x1bc449648f58dde 0x1c0e3818000925b 0x2382c7050001 0x1bfc00046fd8dfa))) (q (q (w 0x638080008dff 0x64a380c7210325 0x1c940c947218e46 0x64e39381928e47) (w 0x1c5236fc8150dbd 0x1e7438d47158f3a 0x1c763ae871c8e37 0x1d9a392c7f70f41)) (q (w 0x1fdc39547278fee 0x1cc63fb87308e57 0x1c8237ec7f90df9 0x1f9c37f47218ff2) (w 0x1c8e3f387228dff 0x1c0a000c7c70001 0x1e4c1ac47038f26 0x1c7e3a7871e86b3)))))) (q (q (q (q (q (w 0x24c2382c74f0e09 0x1bac499474f839e 0x1d9e3748b088ebb 0x1e4e26384bd06b1) (w 0x2be23cec0bf08ed 0x1e243b847a1875a 0x6542f886468ee3 0x1f9e32287c78c52)) (q (w 0xd1a3fbc125157d 0x1e2455247f98622 0x24c61d68a7a902b 0x19ba499c3f10c89) (w 0x243253dc477017e 0x173c4864abf8712 0x23ec3a845cf8b9a 0x1f3e3e7863895f3))) (q (q (w 0x25b6359896d0965 0xa1a584c3bb1009 0x12345344b0b8e82 0x19bc247867694d3) (w 0x104c02a83d2961b 0x1340a94b0f8832 0x2c4e18e87069623 0x49436d895f09e9)) (q (w 0x2b7258ac3190a46 0xd943af4b178d12 0xccc1aa4b1986d6 0x2c762e8890c9637) (w 0xa7a58fc0b908ed 0x5f42c04b218372 0x2c9629f84491647 0x2432593c45f0ce1)))) (q (q (q (w 0x16ac14d4b2983b6 0x1f3a596c6c31657 0x154457f47cf8c2a 0x2cc626a8b16965f) (w 0xd52599c56b0dc5 0x2a9c36c4b358616 0x2ce64af84f2966f 0x1b8a4b6c0e312d9)) (q (w 0x2be41a34b3b8d36 0x2cf6309864495f3 0x2ce436c4b3f8db6 0x106259cc319024a) (w 0x2d0602a800306fe 0x193c2794b4387a6 0x181a327c6d90fee 0x8343154b458c26))) (q (q (w 0x181c5a4c611168f 0x2d3600f80089697 0x29f24b6c2b312d9 0x19e43294b4f86ca) (w 0x2d4e1ac87b496a3 0x1f125aac6a30dc5 0x17523e2c61d06b2 0x15fa2eac7210f66)) (q (w 0x27443c347b38aa2 0x274633d858911f2 0x4525abc0eb0221 0x10742c04b598076) (w 0x2ce62918b3896b7 0x186e30d86191219 0x1fa435a82a306ad 0x2d7e194835496bb))))) (q (q (q (q (w 0x14325b0c6150c69 0xf145a54b638236 0x2d962ed8ad69697 0xa8c5b3c6790d89) (w 0xc4c4044b698db2 0x148c092864e96d7 0x55c05780d88c9f 0xf943034b6d82b6)) (q (w 0x10a455d4b6f95e6 0x2ab60d78aac9577 0x1ac25b8c16f068d 0x2dce2e9863b038a) (w 0x194a5bac6150da9 0x1f0c30e4b7788ca 0x19141cc86408c3b 0x1a7c2c887628f87))) (q (q (w 0x12d4006840096f3 0x16443034b7b86d6 0xf741ed83fa96fb 0x104006870496ff) (w 0x11aa006c3ff07f6 0x2e0625884b50152 0x2a4235800d0ef9 0xd52054c4b1096a)) (q (w 0xefc303446b82f6 0xcc40cd477d8c3e 0xfec02083b89707 0xf6c2fc404187fe) (w 0x1c1c3db43b987c2 0x1b643c885628f6f 0xd1c4a58562970b 0x2dd633d8b74970f)))) (q (q (q (w 0x2e2609d83cb0a1d 0x16f25c5c03103ad 0x2bca5c6c5c30726 0x2e3e2c88b7d07ca) (w 0x9620d1c72b0345 0x2e46184830704d2 0x7d45c9c133060d 0x2e5e3a8834a972b)) (q (w 0x11e25ccc0c90181 0x28dc5cdc50f017a 0x15441af8535077e 0x2e7e52a8580973b) (w 0x1434338811b12d1 0x8ac15e875c92d3 0xf3c00384769743 0x192630986489747))) (q (q (w 0x23c25d2c3690961 0x8ac1a248f18d3e 0x1a14341861b057a 0x18aa5d3c6db0db2) (w 0x2ea6308860703d6 0xd4c08b814d0231 0x2eae30c8634829b 0x17143244bad8842)) (q (w 0x2ebe2ee86468c93 0xf9c5cdcb9b0a15 0x2ece1e8850e9763 0x2a0423c8007017a) (w 0x1a84127829a976b 0x2ee62958564976f 0x14ee29d853906c1 0x181c30883f1168d)))))))) (q (q (q (q (q (q (q (w 0x1c8c39981e0968f 0x1043b589808e67 0x2ef6170814c9777 0xd425a9cb530bad) (w 0x99c12d4bbf859e 0x1b125e0c2a1053e 0x181a5e1c2a30972 0x17941b04bc58c3e)) (q (w 0x2f262f085ba978f 0x2f2e29284bb0ac1 0x2f362dd839115ad 0x2f3e27084d906c1) (w 0x28fa5e8c2e106ad 0x176c34d8add0932 0x124c1f588e297a7 0xd742f28a3e91c7))) (q (q (w 0x2f5e30f863e97ab 0x14325ecc313068d 0xc4c1a44bdb8262 0x1a6c2ed8bcc97bb) (w 0xc1c05d825897bf 0xe6451f4be18606 0x1cc40ef4be386ba 0x1f6c32941df8e02)) (q (w 0xe945a24731901e 0x2f9612682a0968b 0x1a525f3c2c90d89 0x179c3204be984ee) (w 0x17bc0cb869497d7 0x2fbe20e864697db 0x2e925f8c02514c5 0x2e96409878508ca)))) (q (q (q (w 0x19125ebca5517ad 0x1a2c5f34bf3883a 0x11cc33b4be78d32 0xfc41f3850a97eb) (w 0x2c860758b2097ef 0xc125fcc3eb06c1 0x10a45b04bfb849e 0x1a2c124867096c3)) (q (w 0x2ffe3d685a097fb 0x272600c6990d81 0x29ec3364c0380d6 0x193e18c864e94f7) (w 0x2d2c5a3835f1735 0x245c2458b9a980b 0x302630f8360980f 0x2012605c6790d85))) (q (q (w 0x245a606c4130722 0xeec5cd4c0f8916 0x304e34786c49823 0x8c611887210e6d) (w 0xeda39bc48f06c1 0x11602289810ed6 0x2b6a1dbc3c51809 0x14ec287476b84da)) (q (w 0x12c400a836e95b7 0x14c20b40158966 0x303a1b7c3c90c22 0xdc42094c058926) (w 0x2f161de8bc4981f 0x1c1a3f6c7ed0ac5 0x1aba60ac2250456 0x11c41b049e393c6))))) (q (q (q (q (w 0xd643f18686982f 0x30661f28a348fc7 0x144a60dc6890cd9 0x69260ec4730272) (w 0x307e143828501ce 0x191a4fbc43713ed 0xd8421e8c218bca 0x2b7e1ad8ade9847)) (q (w 0xea612c59314f5 0xf9c3e34c278036 0x24d413b83528f8f 0x292c3224c298d2e) (w 0x1f1e3e386449497 0x1ad2615c2530611 0x1f4c2b349139226 0x130c2b347d38c6a))) (q (q (w 0x30be1bb841a985b 0x2f6a0eec1dd0bfd 0x122c23d4bdb88e6 0x178c17186c89863) (w 0xdc45e44c338d36 0x30d62aa86e29793 0xd2a61bc3ed06c1 0x1d442b386b50c66)) (q (w 0x203c47d894911d6 0x119425946339026 0x30ee23284b09873 0xc124b3c67b12cd) (w 0xd8c5274c3d925e 0xe445874c3f874a 0x310e34f89909883 0x18fa622c71105ed)))) (q (q (q (w 0x28ea623c36107e2 0xb7c3644c49886a 0x1e6e3cd85629897 0x1b0c626c4950d29) (w 0x314634e86e2989f 0x314e34286830c35 0x1b2262ac12509e5 0x164448c4c578d3a)) (q (w 0x8c05c800898b3 0x87c0db859298b7 0x7bc1834c5d83e2 0xf7c243826298bf) (w 0x52c0a481c50406 0x98e15f88888407 0x1d9a1efc1f10611 0x1644308448789a2))) (q (q (w 0x318e18c86da98c3 0x186a632c1d90439 0x28c2633c5d10ba6 0xafc5c3470d8e1a) (w 0xc6c1a34b8789a2 0x99436c4c69856e 0xd82635c31b068e 0xd1a636c53f0a7a)) (q (w 0xc22637c30d056a 0x1052638c30704d2 0x16bc10d4c7387ce 0x1254245866c98eb) (w 0x29ae2aa8a6a98ef 0x17263cc081043d 0x7c41834c7b83e6 0x31fe2c88c7698fb)))))) (q (q (q (q (q (w 0x87a640c5ab043d 0x284432045af8b5e 0x320e042841a9423 0x31fa642c48b08ed) (w 0x192c2db4c7f8d3e 0x1fbe24987ee8b6f 0x321e28780bd0a15 0x28ea644c1f70435)) (q (w 0x16f2645c4d517ae 0x184c5f94c8d8356 0x124c245850c991f 0x122c58f4c918dc2) (w 0x164c33a86a4963f 0x158c4ad84f09927 0x325e1248302992b 0x184430483e7079d))) (q (q (w 0x264e4c983fc9933 0x139e273835d09d5 0xd5a275c4430b01 0xb5c1a94c9b85ba) (w 0x94c1824c9d8662 0x32865928a8e993f 0x87a651c33106a5 0xccc5c14ca58106)) (q (w 0x16b41c988049707 0x2bc0ad4ca78dc2 0xe8454c4ca982ae 0x6ea655c0a503aa) (w 0x16445a44cad839e 0xe741b04b4996fa 0x32be2c88c7f179a 0x32c6124868b0cdd)))) (q (q (q (w 0xc0a659c1ab0435 0x1ca65ac3070176 0x32de0a98155041e 0x88265cc37106c1) (w 0x59c4264cbb833a 0x32f618c884c82cf 0x1f1a65fc31f1099 0x8ec32a4cc19386)) (q (w 0x28fc5f68a469987 0x331621e841297db 0x1f62257c4af0ca5 0x16ec2e185c5033a) (w 0x331e0ca89bc8fb3 0x22664c2690671 0x12345fc4ccb816e 0x9525fcc5130a1e))) (q (q (w 0x333633b866d04da 0x2e42667c6170dad 0x1c345ee4cd183de 0x6cc10f470d845e) (w 0x334e0da829e97bb 0x169a4c6c98d05e9 0xe3c5fc4cd586c6 0x195a66bc41b082e)) (q (w 0x184c3064cd98476 0x33764f7865699b7 0x170a66fc23b0509 0x336a670c01f0042) (w 0x12342874cdb83b2 0x11e2671caef08f2 0xdcc50e4ce5891a 0x191c1c98418943b))))) (q (q (q (q (w 0x176c2de4ce7887a 0x33ae20e8a9099d3 0x33b611a831505e5 0x160c677c53d0285) (w 0x30264e28c0899e3 0x15fc679cc490b01 0x28a267ac90b0a86 0xe4c1bf4a298dba)) (q (w 0x33e610a819a99ef 0x96a67dc6150dad 0x30c0a44cfd84d2 0x162432a40c3823e) (w 0x33fe2f2863e823f 0x1842680c5030dc5 0x18ea681c60907ce 0x7c412a4d05885a))) (q (q (w 0x2fc1ce85ef032e 0x341e34c866f0cda 0x1f4e37984290fa5 0x1bcc21489930acd) (w 0x342618f88589327 0xe741b08d071a05 0x2bf2683c69918ee 0x7ac3074d0b8d32)) (q (w 0x1394171819b0c46 0x183e133835b077e 0x342c3078d011751 0x341c361893d18ee) (w 0x1a64337866d017e 0x183e34c8c7714f6 0x87a683c52b0ac5 0x343e6708d0d836e)))) (q (q (q (w 0x140c30881f30012 0x19b405f8aff14f6 0x183c34c8c770cde 0x1df44e283608c1f) (w 0x1a6463b860f14f6 0x344631086088c1f 0x1640048ce10439 0x18241088611060e)) (q (w 0x66c0f58d11148e 0x1b1449e8a6d04ce 0x19b4307866f017e 0x340453d4d138d32) (w 0x1844689835d0cda 0x99c0cd893d03d6 0x2fc3078a6d0d8a 0x183e34c866f0cda))) (q (q (w 0x1002680c6e70c69 0x344e45888cf06d2 0x143c315835f14f5 0x16c02b8b470c0e) (w 0x287e50f86de9a2b 0x8240fb4d178626 0x32d40044d198436 0x87410d801f00a2)) (q (w 0x34760f18d1b860e 0x87410d80511699 0x347e4c38306969b 0x66a690cd1d0335) (w 0x3ac1504d2383c6 0x2c3449a4d258366 0x19ec59c4d278cde 0x1fb43594b3988ca))))))) (q (q (q (q (q (q (w 0xc2410483048fdb 0x34ae05f85129a53 0xdea696c6a30b85 0x16442e14d2f971a) (w 0x34ce1b4889e9a63 0x326269ac5910b79 0x9bc1814d37941a 0x34ee0e5821a9a73)) (q (w 0x34f60f18a13060d 0x22c269cc2671a71 0x20fa69fc42b0866 0x191a6a0c8c109a2) (w 0x10cc47a4d4394aa 0x351613382a091eb 0x163247ac16d11e9 0xfea6a3c7070f4a))) (q (q (w 0x72c10f4d49875a 0xb6416f819a9a97 0x146c29588569a9b 0x354633d88b29a9f) (w 0x22fa6a9c67b105d 0x295c2a04d558cf6 0x1e0461c4a578afe 0x28c1f780748f03)) (q (w 0x125c0874d57813a 0xc9c1a94497822e 0xebc1d38a8a9ab3 0x2a2e6ac819a874f) (w 0x18426adc1f11931 0x1a7c6494d5d83e2 0x2c9e33c8b269abf 0x358634f85970b7d)))) (q (q (q (w 0xc9c6b1cd3b0335 0xd742a04d658652 0x353c4e44d6786b6 0x35a66b38a5e9393) (w 0xd5a6b5c1f11a75 0x1a7c2c94d6d85be 0x32d433a867103e2 0x21ca6b7cc9f017a)) (q (w 0x7c44ec4d718c2a 0x154423b4d738436 0x35de295884c9aeb 0x31e26bcc9290605) (w 0x240cd8d7b8352 0x226bec1e303de 0x8746bfc08100fa 0x250c4364d7d9afa))) (q (q (w 0x8626c0c5150a46 0x36160d48d838102 0x361e224844f06c1 0x362600e8023043d) (w 0x332a6c5c20d0335 0xa7c14d8d8d9b12 0x84468e4d8f8dc2 0x364e0f38d109b23)) (q (w 0x1b0c362839d15c5 0x12541ae8ae495c7 0x2afa572cae30d2a 0x8040e2826107ba) (w 0x18dc36b86d50c6a 0xd6c22d42618dce 0xd7c22a445988b2 0x246c02b830488ab))))) (q (q (q (q (w 0x159222dc26d04ee 0x14c0fb4abf8852 0x65469d8d95843e 0x171c31b4d978396) (w 0xd7452a8bae9b33 0x36762d5821a9b37 0x4f26cfc0770439 0x179c3234da180b2)) (q (w 0x369620e89009b47 0x315a6d3ca550af9 0xeb44364da985a6 0x36b61d684f49b57) (w 0x16826d7c45106c1 0x18543e844af895e 0x146c43647d18dce 0xe741c888f09b63))) (q (q (w 0x36d60d5819a9b67 0x1a7c3368db78d16 0x155468a4db98b22 0x2fc3318c850012) (w 0x34546db866e9a2b 0x1644681869f1b72 0xd841de8b7d0c46 0x34543374db798fe)) (q (w 0x36dc2de4d158cda 0xd845e28d150d76 0xddc2c8869f18fe 0x178c6464d1586e2) (w 0x1a2c6ddc19b1b6f 0xdba6dec5910d3e 0xfb453d836f8aaa 0x2df42c8869f06be)))) (q (q (q (w 0x241e48b490792 0x36f43378add017e 0xddc2c8869f1a2a 0x241de8c169a2b) (w 0x345410681ed16fa 0x2260bc37106ee 0x340c1e4836108e2 0xddc2c88c170c22)) (q (w 0x178c2de4c1786e2 0x2df43118db90336 0x1a243458361077a 0x164434f8c170cda) (w 0x131c0224c1786e2 0x12c427884f3097a 0x1b543fd877f12b2 0x25540ac884d0a46))) (q (q (w 0x117c23980bd10da 0x241b78476808b 0x1a5c13b804486df 0x11cc0598a7b0cf2) (w 0xfcc1f6876306de 0x2df4376861307e2 0xf5c5e283bd10ea 0x164434f85f506be)) (q (w 0x1842022c87907ee 0x1dfe1e4836f83e6 0x34562c884710012 0x66c646c5df1919) (w 0x18445a4820d1b73 0x36f62c8869f16fa 0x364c0cd85df0c85 0x177c3234dbf8c0a)))))) (q (q (q (q (q (w 0x36fc688819b1b83 0x8440ac884c9b7f 0x184c3158b150426 0x37160d5821e9b87) (w 0x370c4c781e70336 0x24bc05d88671b7e 0x103420183c90012 0x25543728dbd074a)) (q (w 0x245c346849d10da 0x29a45868d150cda 0x305c43c804506c2 0x164434f837706e2) (w 0x6ac697404586c6 0x1142c8869f0336 0x305e002824b03ce 0x1d8a68ac1d3053d))) (q (q (w 0x16c1e7835f0f3a 0x1e762c8869f008a 0x66a65ec1591979 0x95468a8dbd83ce) (w 0xd84236866d0d1a 0x9456b879d077e 0x305c0048375004e 0x16c02285910d3e)) (q (w 0x1e7417689288f3b 0xdec00284768f3b 0x34561b083bf182f 0xdd457984730011) (w 0x19dc5868d1506b6 0x1a7c302805b0f3a 0x223cec0450b22 0x2e8c6dfc4730796)))) (q (q (q (w 0xd741ba87631747 0x1e7468180450d3e 0x141bd4dc38b22 0x65468885f29b8f) (w 0x371c00481b115ae 0xf2c236866d0d1a 0x370c1b08609008a 0x1a7c2c8879d1a06)) (q (w 0x1e746818dc315a2 0x16441b780450b22 0xdbe670821e8363 0xdec2d8869f0b22) (w 0x1142c8869f15ae 0x370e23987628f3b 0x21926e3c4cb12d9 0x20d4265896d053a))) (q (q (w 0x2fc62d80b3022a 0x1d8c49a86e508be 0x246e18a7b0cf2 0xe545c689650362) (w 0x1e741ae839106ea 0x1142c8869f10f2 0xe56564819a8363 0x2e8c5be8611041a)) (q (w 0x16441ad839106ea 0x6c43458689008a 0x2df42f18d8a8f3b 0xd8468a8ad71a06) (w 0x1142c8869f0f3a 0x1e760d8868b0d12 0x6c42c8869f1b75 0x345614f825492db))))) (q (q (q (q (w 0xd8468181e712d9 0x16440d8868b0d12 0x1b5c28a8cbc92db 0x84c10887fb0daa) (w 0x182437388fb0c26 0x16446c981e710ea 0x2ec0588867072a 0xdd44b28009125e)) (q (w 0x1e7433b896d0722 0x164434f86790d16 0x28121cac1b1008a 0x2fc004879d99c2) (w 0x1a7c1ca866d0cde 0x27fc10e43958b22 0x16441ca81ed12db 0x6c41228acd0336))) (q (q (w 0x36440cd41ed8b22 0x340c1b083911592 0x1a2c12a88f30c12 0x1c00185910d12) (w 0x183c0f681b1072a 0x6c60d8859103da 0x1143088d031745 0x2c3433b83950006)) (q (w 0x7cc34f85910362 0x17741b04045872a 0xd6c5a441b18c3e 0x220f6c1b10be6) (w 0x19b433780bf036e 0x23ce34f868b072b 0x7b21cac69f0729 0x66c47983950d1a)))) (q (q (q (w 0x170c0e7820d0c0a 0x11447885910d3e 0x251c0aa41ed83e6 0x49428a851b109a) (w 0x21a24a3c4f709e2 0x44c4378acd830a 0x1ac425c84c3055e 0x251c3c588eb0d5e)) (q (w 0x21b44aa8dc7106a 0x24a40048dbf017a 0x1b9414e8865036e 0x9e43b1845f18b6) (w 0x1a34136827704e6 0x23cc1ca88790cf2 0x17142c8869f0b86 0xe940f9804511e2))) (q (q (w 0x73c6de81ed16fa 0x23c42c8869f0b86 0x364412a41ed808a 0x19bc1cac199036a) (w 0x73c2f9835d0d2e 0x114478869f0b86 0x1824681862b0332 0x2c32479c59103da)) (q (w 0x23cc2f08361072a 0x1142e188f10c56 0x7b468186090d3e 0x1640ac43958b22) (w 0x21340db8009009e 0x11b44368955162a 0x9a4135866d10ce 0x2c3434686e50492))))))))) (q (q (q (q (q (q (q (q (w 0x6c443c819b14d2 0x73c1ca85db1a22 0x114478869f0b86 0x18243098611074a) (w 0x2c321cac59103da 0x34440d8819b0496 0x23c434f85c3039e 0x16440f68609008a)) (q (w 0x1a2462c48f3872a 0xd824a3c69f06ba 0x19b44a387630bc2 0x114478869f017e) (w 0xe542c881ed1a06 0x664315439591e6 0x2c341b085e10d2e 0x340c47983950cde))) (q (q (w 0x11447881ed0c12 0x2432022c69f0b22 0x105a015c02d0056 0xb62a984430106) (w 0x130c0f6c6c910f1 0xb3c4c143958972 0x23ce167829a8ec7 0x24362c4890f1021)) (q (w 0x243e44b84cb1071 0x26f24a3c3990be5 0xb3c62b4b158422 0x130c26588409747) (w 0x212c26288ca98b7 0xb2c1ab484b98b6 0xd741af8456997b 0x36ee136829a9b23)))) (q (q (q (w 0x86a6dec7c90c69 0x2dc12d4dbf80a6 0x26f26e1c29f0536 0x824108821b036a) (w 0x130c4534dc9832a 0x10cc5dc4dcb8d3a 0x6040bb881b109a 0x7cc49c4bb982ba)) (q (w 0x36fe6df821e9273 0x37361ad8a8f129d 0x21da6e7c2d90335 0x12546044dd1808a) (w 0x302636489d90d86 0x23926e9c1cf043d 0x19da1e9c35b07a6 0x179c4ec4dd58d32))) (q (q (w 0x376610b83089baf 0x376e25c86c91095 0x2d4a6eecdb50b25 0x5c44374b5386ca) (w 0x7c448d4ddf9036 0x378e02780749bc3 0xea4a1c5371285 0x34408c40198032)) (q (w 0x2fa624c8be89bcb 0x21a25e4c69b1791 0x5dc64e4de79bbe 0x37a60c08c9a993b) (w 0x28c2573c69d15cd 0x10f467f4a318dce 0x1d2e372874a99ff 0x30e26f5c6e71455))))) (q (q (q (q (w 0x1a745824c398a96 0x1e862a687a0960b 0x31a25e5c5471795 0x15243e94c698dca) (w 0x2afe3798abe8fa7 0x26825b8c6f716e1 0x1bcc5b049a186be 0x2e962a68ba496c3)) (q (w 0x375a386c6f50e19 0xda45a94dd7832a 0x2456376891496a7 0x2b8253ac6e514e9) (w 0x1b9c5694ae18aa6 0x2dee2a78b7a95a7 0x2aea584c35b1611 0x1bb45b94abb8de6))) (q (q (w 0x254e375895296e7 0x31625c3c6ef170d 0x1bac6354c598d3e 0x335e2aa8cd698d7) (w 0x2ee2657c69f195d 0x1bb45ae4bb98de6 0x2a4e3788a9296bb 0x3be077800501e1)) (q (w 0x32c2078c551146d 0x1ba45e54a378d32 0x2eb63738bac9797 0x2afa61dc54b1875) (w 0x94c6b74abf8a92 0x26862a989a09963 0x264a5bac6ed16e9 0x1c66849938a92)))) (q (q (q (w 0x2c262aa8b0899a3 0x24c255dc5491575 0x5bc5c349318a9a 0xede2aa83b6970f) (w 0x345a5b5c6eb16d5 0x1a5c3374d178dd6 0x6cc5e04d6f961a 0xc002813c9bdb)) (q (w 0x37c618f89529bdf 0x10fe61d867b087d 0x23c434f859115a9 0x37ce2c485a295ab) (w 0x32b26fac3c519ad 0x21526fbc0270b62 0x7da6fcc8190856 0x181402d8dfb841a))) (q (q (w 0x86c6df8dfa9bfb 0x37fe16283509bf7 0x28ec5824e018336 0x29ac6b38da69c07) (w 0x381e076829c9c0b 0x18a2704ca0d0dc5 0xda42d24e0b86b6 0x383e1f183ce9c1b)) (q (w 0x26f2708cdfb0c81 0x33f2709c1b5034e 0x7414f82990d42 0x382c2f84cfd800a) (w 0x38562b886e29c17 0x1e5c70bc97d1bd5 0x1a740da8ae28f2f 0x386e02d86fa9c33)))))) (q (q (q (q (q (w 0x387634e8e19053d 0x17ca70fc0571699 0x2692710c5bd171a 0x206a711c5c506c6) (w 0x10b4712c86f030e 0x14545ad4e278852 0x38a60f3887296b7 0xd7c24684570af9)) (q (w 0xa4c3714e2b86ba 0x38be2aa886c9c5b 0x1b0a2ebc7b70bad 0x10b445547b784ee) (w 0x2140044827904e 0xa72719c0871c63 0x38d634e86c304da 0x21e2669c6a319a5))) (q (q (w 0xc643a54e378d86 0x38ee1db88c09c73 0x38f63048d030c55 0x38fe46885c711bd) (w 0x1bea697cd2f0b85 0x17fa720c0030792 0x7c468d4e43875a 0x391e05a813e9c8b)) (q (w 0x143a724c1e70435 0x11040c54e4b8aa2 0x20c04f4e4d888a 0xca4193819a813f) (w 0x191420286069c9f 0x394e05a83049ca3 0x349a72ac6030c81 0x6bc2c94e57849e)))) (q (q (q (w 0x93c3508bb71ade 0x396e0f886089cb3 0x397635181b51c41 0x1a5272fc2410335) (w 0x19ec46d4e61891e 0x218c29188c09cc7 0x399e19383509ccb 0x1b2a0fec1fd03bd)) (q (w 0x281420d4e698b8a 0x27b443b4a05810e 0x283c05f83049cd7 0xb7c1a84e6d8272) (w 0xc1c02c813e9cdf 0x38543624e71996a 0x154c2bd8c0c9c2b 0x28163708a049ce7))) (q (q (w 0xc1273ac5c70d61 0x30ba695c1391a56 0x144a617c6e1010e 0x9c20c4e778aaa) (w 0x39ee0ae83569cf3 0x21a273ec6a10ce1 0x39aa73fc1691cf6 0x2bba740c6a10d3a)) (q (w 0x1cf45184e838796 0x8c14e473d9bd6 0xa725dbc24f176e 0x3a1601181ad1cbe) (w 0x22743cc150ec9 0x4dc4264e899b12 0x3a362658c389d17 0x39c227fc4ff08ed))))) (q (q (q (q (w 0x7414f4e8f8a02 0xe5c3644e91803e 0x90434a4e938732 0x1445094e95849e) (w 0xa7274bc3030612 0x27fc3f94e99816a 0x382e70589d89d37 0x21b274ec3a50a25)) (q (w 0x6d414d4e9f8aa2 0x6bc6974ea18d46 0x148c74f886e9d47 0x2a9c3a54e9f8a56) (w 0x2c9c36c4ea58dca 0x1e343fd8b2789e6 0x1d2a753c81311f6 0x191a754c5630f22))) (q (q (w 0x313c5d14eab8882 0xb7441a4ead8bce 0xcac42681631cfe 0x39fe19483270336) (w 0x21aa757c1391699 0xda40544eb186d2 0x1ba44858da48153 0x39fc195884d0a56)) (q (w 0xf144024da590de 0x3ad62618a769d67 0x369432286130ff9 0x14ac374890b0616) (w 0x3696437832b109a 0x2ee275bc6e914ed 0x131447d88350f2a 0x3ade3748eb71ada)))) (q (q (q (w 0x39fc75b8eb510f1 0x242c19483270336 0x2134437852b0dd2 0x36966d288750656) (w 0x21ca73fcc530db1 0x3ade43b8eb5808a 0x178c5468c4d0d91 0x1aba626c2df0d36)) (q (w 0x1b9430d8c67098e 0x3aee16e899c9d73 0x2fa65f485770d95 0xa1a75ec2df1519) (w 0x34e46b14ebf8476 0x2a3475e8dce9ac7 0xb24169819a9b9f 0x3b0634d89909d7b))) (q (q (w 0xa7a761c6e11a1d 0x3b1637082d1034e 0x302a763c2430535 0x162445c4c0b8b8a) (w 0x3b2e22583609d93 0x674766c1d90435 0x3b4637789009d9f 0x56c0aa804b00e5)) (q (w 0x3b5637789029da7 0xc00f81f70439 0x3b66092884c9daf 0x204276dc4450c8d) (w 0x10c0f04edd8dce 0x18aa0f0c2f305ea 0x9940c94edf87e6 0x394c00441c18382))))))) (q (q (q (q (q (q (w 0xa74011827708b6 0x9b437082730536 0x1a4624a86909dc3 0xea66cc46519b1) (w 0x33e2771c39b012e 0x2332024c0530092 0xffc1fe8369075a 0x3b96003825499f3)) (q (w 0x3b9e16d82e30335 0xffa73ec24f1cf9 0x66451e4ee986d2 0x1b9c21687ce947b) (w 0x3bb60da89aa9dd7 0x16fa777c2130141 0x6a410f4ef1836e 0x3bd610286d69de7))) (q (q (w 0x2dc277bc52506b1 0xc6c5894b71857e 0x2eae2178baa9627 0x1f9277cc2111a35) (w 0x149c2e74efb982a 0x149c29287649dfb 0x99477d86869dff 0x3c061e586109df7)) (q (w 0x3bda267c4cf1541 0x192c6e14aa18a4e 0x19ec3428d469def 0x2b660db8ad89a8f) (w 0xc12781c5d10ec9 0x374c7104f05848e 0x1d5c2fd4f078b7a 0x3a5e0f78e968eaf)))) (q (q (q (w 0x3c2631b86ab0dad 0x3c2e35886cf0c6d 0x872786c46d06c1 0x18c63d4f0f83e6) (w 0x31ee09a83cb00fa 0x26e2788c08312c9 0x1efc2fd49b980fa 0x3c5628d85649e27)) (q (w 0x321a78bc0850439 0x33846974f19878a 0x3c76043821e9e37 0x2ae278fc08717b9) (w 0x176c5464f21878a 0x3c9626f86c49e47 0x1872793c5911b6d 0x6c4322461d8e46))) (q (q (w 0x3ca630288048363 0x3cae4a0820d13b1 0x3cb630a8f131db9 0x1b7a797c4530c89) (w 0xef43064c45988a 0xefc3064f318c3e 0xf144aa4f338c3e 0x110c2c14f3592ca)) (q (w 0x154c6508f378aa6 0x15fc29e8d869943 0x3ce65928a8f0b06 0x341279dc03306c1) (w 0x2c3423b4f3d845e 0x6741454f3f8cee 0x1b6c2fb84f49e83 0x3d0e5988a548bef))))) (q (q (q (q (w 0x2c9e4be8789164d 0x2c226cacd951965 0x2a3c5114f45886a 0x11045434f47830a) (w 0xd7c29a8c109e93 0xb643624c118aa2 0x10cc78a4f4b8d16 0x10d45474f158dce)) (q (w 0x9a413383509e9b 0x87c20885c29e9f 0xe841cd86469ea3 0x46406480f29ea7) (w 0x10bc7434f55822e 0x3a1e00f8cac885f 0x1c027abc1430af9 0x2f3c364472b8e56))) (q (q (w 0x3d6e0ce82849eb3 0x350a7aec5510a19 0x13542bf4f5f8bca 0x135c6c34f61973e) (w 0x27a27b1c57f0b02 0x14744804f658ba6 0x3da61f883609ecf 0x168a7b5c645138a)) (q (w 0x154c4a24f6d8b1e 0x3dbe16c8352928b 0x160a4a7ca3b129d 0x14fc0a18f719476) (w 0x14fc51d4f738a7a 0x9527bac5810b06 0x114c5914f77817e 0x3de60c384ea9647)))) (q (q (q (w 0x280a7b5c4931ed5 0xb847924a038b0e 0x3df62c88d2e9ef7 0x2b3a7bfc1e70c19) (w 0x18945e34acf8d3a 0x36ba7c0c6450c8e 0x3e0e7c08daf8896 0x36327c2c06b0141)) (q (w 0x6d4669829b1b7e 0x2b8c1368ae49b1b 0x363e6df8d8e9f0f 0x162432c4f89834e) (w 0x32266df8c889f17 0x6746fd4f8d834e 0x1a8c0e98aca9f1f 0x3e460ce85a49597))) (q (q (w 0x11462ee84510c8d 0x162455287bb0bfd 0x9a4137829a9f27 0x3e5e2a187289f2b) (w 0x15fa7ccc1a71b85 0x60c7b14f9b9476 0x302660486409ec7 0x23027cec67b10c1)) (q (w 0x78c4ec4f9f8a36 0x3e8e23286569f43 0x2e4a7d2c1b31b1d 0x1b844914b9383de) (w 0x130c21588b49247 0xce27d3c5630aca 0x3ea618283090412 0x3eae108820d060d)))))) (q (q (q (q (q (w 0x1dc7d6c19d043d 0x34360438d0c9f5f 0xd2a7d8c3630829 0x188c3064fb38452) (w 0x3ede18f88549f6b 0xc227dcc5e71811 0x33260f883071992 0x183a6c1c1f11b05)) (q (w 0x2502335c6630cd6 0x21c1104fbb8422 0x3efe72783509f7b 0x3e9c2b184c31061) (w 0x218c6fc8c2c9f4f 0xea616cfa70a56 0x10a441643a18742 0x66a411cd3f1046))) (q (q (w 0x1b847dc445b88b6 0x3e9e2f185c09a7f 0x159c28d842b1151 0x146c59b4fb98ac6) (w 0x3f060f1821c966f 0x98e4f88263106d 0x20de4f88a2f1075 0x2c0a4f8c0e31069)) (q (w 0x29b40cd4a2f8dc2 0x3f0e163819a9607 0x3f16370829d05a2 0x191a7e3c5c50729) (w 0x146c4124fc98bd2 0x3f3624e89b49f97 0x3a927e7c051027d 0x397c7e24fd1863e)))) (q (q (q (w 0x3f4e1198ab29f8b 0x2be27eac1af1b85 0x2be643c8865055e 0x66a7ebc5db0d91) (w 0xf6427a4fd985b6 0x146455289010f12 0x1b845db800887b3 0x2c863708b209fb7)) (q (w 0x7a619781e9060d 0x3f761828b95125d 0x66a7efcb131dfd 0x140a24fe184da) (w 0x11147c24fe38006 0x3f9e03681529fcb 0x4627f4c5e70d91 0x34c0a94feb8076))) (q (q (w 0x43a7f7c5391fdb 0x4c40044ff181a2 0x7360e6829e9fe7 0x1f8a7fac0d10225) (w 0x4bc0044ff78716 0xa740748f3e9ff3 0x72c2de4ffb8dc2 0x2aca7fec6e103a6)) (q (w 0x38bc4354fff8476 0x1bfc38b812aa003 0x3c6a37fc0ab0257 0x3a400447178dc2) (w 0x1b841718fe89e37 0xb6c34586c49fd3 0x2bae30f8aeaa007 0x1bdc15784c30d69))))) (q (q (q (q (w 0x248649085fca00b 0x66a803c2490609 0xcb40cd50099fd2 0x1854458500b865e) (w 0x238c0a9500d915e 0x22461b48890a01f 0x404611d84650cb1 0x404e320821113b1)) (q (w 0x54a80ac51b1175 0x24f280bc335041e 0x24f6336866f017e 0x3ddc33750198dc2) (w 0x1c0a7bbc6e10cda 0x73408b501b8252 0x182280ec2d1039b 0x49c80d501f8422))) (q (q (w 0x40863098b00a037 0x3162811c45f0a21 0x118c3af4c5986b6 0x2ab63708aaca04b) (w 0x442813c4c311fd 0x9dc33750298046 0xd5a815c6e104d2 0x59c40d502d8302)) (q (w 0x38f4330830882cf 0xa745178f1aa05f 0x261409f50318dc2 0x5bc41a4985860a) (w 0x20d40b1884c82df 0x40ce1b488ce82c7 0x40d641e84d11169 0x10ac41884d1102d)))) (q (q (q (w 0x205e2b18565206a 0x218a81ac5591095 0x14ac42a50378a56 0x40e6295885e90ab) (w 0x191281dc51b102d 0x5ec6b6503d9c9a 0x41060bd8356a07f 0x20d2821ceb510e1)) (q (w 0x370a822c81b02da 0x126c06c50479f2a 0x299a824c15102ae 0x10a4481504b803a) (w 0x3f2c6a08fb8a09b 0x56240bc8172076 0x2c6a6a0c33300d2 0x10ac4174fb982f6))) (q (q (w 0x29d446d48b39166 0x159c21488549f97 0x14ac7ce503b8ac6 0x23e442d504f91fe) (w 0x413c81b50519f3a 0x1a8c7ea504f8ac6 0x19ec36b4fd5832e 0x40dc7dc8830a0a7)) (q (w 0x22d44818a770856 0x415e7e588dca0ab 0x241c4168d5311f1 0x65c756482d9062) (w 0x1e5c2b149078596 0x1e5e46b88610a56 0x96a6a9c5c71225 0x1b346de4ead84da)))))))) (q (q (q (q (q (q (q (w 0x171c48a8abb11f6 0x177c4ec4dbd8852 0x3a45385059832a 0x416e2ed8ba294e3) (w 0x370e34e8ae51b85 0x2344466867b19f5 0x10cc5184cfb919e 0x417e81c8a76a0bb)) (q (w 0x40ee47d87952076 0x30b2830c6151555 0x40e2831c8fb0f2a 0x29dc481882d0866) (w 0x1a9c26188fb0fd2 0xefc5a38b9aa073 0x2ae4004506586be 0x27ce0ca89f2a0cf))) (q (q (w 0x29dc481852b1bf1 0x41a626288389bf3 0xea835c4c51065 0xf20e6c117039a) (w 0x41b604e80a10736 0x218c46f864f1181 0x5c771506f912e 0x3b7e1098ede9dc7)) (q (w 0x21ba479c69d11e5 0x4cc0f450718aa2 0x27f62aa89fc83d3 0x3522774c54f1dd1) (w 0x1bd479e4d498a9a 0x3de62a98f789e7b 0x38d2793c69b1e4d 0x7c67e4e358592)))) (q (q (q (w 0x394e05b8e5299fb 0x2eaa626c1971899 0x15242674bab8dce 0x15263768d98899f) (w 0x38aa6ccc5451e29 0x1a8c7514e2b8916 0x32860ba8ca09d47 0x3ce278ac35d1ebd)) (q (w 0x1bbc47b4f3982ea 0x152e2a58cf891ef 0x2cda67cc5531ee5 0x15143c04b378dd2) (w 0x3a3e74783068f03 0x1dd272cc1971cb1 0x151c61647758a9a 0x2e9e37a8ba68a8f))) (q (q (w 0x30b62c8869f0cd9 0x2a7a5dbc6a1176d 0x1a645fe4a9f8d42 0x133e37784ce97fb) (w 0x36b26c6c6a31b19 0x1a74483454d8a9a 0x2f8e1cb8be2920f 0x399a6d6c6a11cad)) (q (w 0x1b9421f4e57858a 0x1f3e37387ce887f 0x41922a2c545166d 0x153c0544b378efa) (w 0x11561ae84548153 0x2eca2a7c4331059 0x277423c848d06be 0x23747318a42905b))))) (q (q (q (q (w 0x319c36b4bb3908e 0x23ac4be852d0d5e 0x203c5528ea50572 0xae633d831914ea) (w 0x21c2633c1ff05e5 0xb146ac4e639d62 0x46c11983009ccf 0xa4614883028603)) (q (w 0x3ac62c18af709d1 0x225c232881518a9 0x218e43188c11cca 0x2e7a7afc2cb0335) (w 0x22e27b9c57f09ae 0x12d461c906586d2 0x160c6208eb0a0e7 0x41d62168ee89883))) (q (q (w 0x38f252cca591881 0x132c4224c418422 0x86c6d281f6a0ef 0xd440ca81a71b7e) (w 0x3a3441a50798596 0x203c4b5886d10ee 0x18544018deaa0f7 0x21ca401c8db11ae)) (q (w 0xe9440188711f26 0x41ec5078e770a2a 0x14542868e649007 0x17ec4e787fb1bd6) (w 0x236446986150b12 0x2e440188df11ba 0x3746c480ed0112 0x76417d82fd0532)))) (q (q (q (w 0x69c4df8dbf0436 0x3aec0bf8187066e 0x1a8c1a8830b20f2 0xb2c0ca81970dc6) (w 0x21bc28d87809007 0x287a46dc87710da 0x37443382990466 0xedc425830b11b6)) (q (w 0x33f40bb817b0112 0x36fc0ec81f1066e 0x5740d3821f0436 0xb2c1a88195032e) (w 0x69c4c448db8b2a 0x236c0bf8337143f 0xd444018195032e 0x22401cb550596))) (q (q (w 0x1fa42a748db849a 0x57447d89031f96 0x413a732c84b0546 0x39940bd88fb0f2a) (w 0xb3442582a302ba 0x3f2e53a88c89ccb 0xb3442582a31cca 0x40dc0bd854e9ccb)) (q (w 0x23ec53b89030fd2 0x212c73288cb11ba 0x39740ae8351059a 0x22f2732c8030b2e) (w 0x240c3f4851b0a9e 0x212c0ae88fb14ee 0x223c59c88588a9f 0x22de81c88c9116e)))))) (q (q (q (q (q (w 0x418c481817718b5 0xedc59cc15d1046 0x29da2a7c5950a9e 0x40ea62dc84b1392) (w 0x153c0bd8c5b076e 0xa8c2ca815d1f96 0x39941a882cd1096 0x41543b38e3a8a9f)) (q (w 0x212c2a788cb0336 0x16541a882c5059a 0x2d54732880302ba 0x244c53a8e3e8a9f) (w 0x38ee265884298b7 0x212271fc67b10ed 0x171c35884cb0cf6 0xa8c5d98c5b1c76))) (q (q (w 0x61447d87e906a2 0x24522a7c8790a9e 0x2ece43a88711c7e 0x132c4198e391091) (w 0x153e5aa854e9067 0x24544f687971191 0x1e5c82f88c68f2f 0x23ec3fd8cfb1096)) (q (w 0x245413086b08f2f 0x3a9433d86150a5a 0x231c42c88c511ce 0x1e5c0c090391192) (w 0x1f243f487fb19f6 0xc2c5c1815d11f6 0x232c81b87fc8f2f 0x237446c86151706)))) (q (q (q (w 0x38f23cbc30b0f2e 0x21023fec32903e2 0x414455488c90572 0x219c43a88fb0fd2) (w 0x21ba42cc15d1096 0x60445b83b71672 0x2e0c2ca815d10b2 0x2afc1db88b490b3)) (q (w 0x237446f903710c6 0x232c5c188fb0f2a 0x16543cb87fd10b2 0x153c4018b5502ba) (w 0x200e73589148f2f 0x200c42cc4cb1069 0x23ec3fd8cfb10ea 0x210a431c8790616))) (q (q (w 0x414440188d10572 0x219c42c88fb0fd2 0x218c3fe887910ea 0x5fc0c28d8d0b2a) (w 0xae62a7834d0f2e 0xd42148c2910dc5 0x240c7e5454f859a 0x244c2e28647083a)) (q (w 0x5741a882a310f2 0x153e15c854f1096 0x382c4de47979b4a 0x1fec82988c88ffb) (w 0x1e6a401c8fb1bf2 0x1b5a3cdc8cb206e 0x23ec55487fb1f3a 0x1e6c0ae861310de))))) (q (q (q (q (w 0xc2c0ae89bd0c26 0xd343cb89f51096 0xe2421c2b90a9e 0x1814209863d087a) (w 0x2240fb8a271ca2 0x26fc10d8dbf19fa 0xcc4199819b034e 0x2d542ca884302f6)) (q (w 0xae42a7834d0f2e 0xa6467e8f1a8073 0x1bea21ec21f1b7e 0x11d2421c21d0c0a) (w 0x191c06085f106ba 0x18441e284050282 0x214004859501d2 0x6cc4018843042e))) (q (q (w 0x184c185879b087a 0x84419b82750ffa 0xea23acb55137a 0xa5c371479b9ea6) (w 0x10f40d9879b022a 0x3d3c13a84750972 0x27d44de8211066e 0x2d5401c818102ee)) (q (w 0x5742a7834d0f2e 0x78c14840398572 0x286c1a88dff0336 0x293c72687c68523) (w 0xa646c48a270112 0x86c6df85e905f6 0x287c0d389bf13b2 0xd341948e4f16aa)))) (q (q (q (w 0x61c0c2817f0522 0x165c3518ce08523 0x8340f38089198e 0x86c10f8dbf135a) (w 0xd446ff819b1c5a 0xae401c81871436 0x1fec71f86d6852f 0x148c7ce443d91f6)) (q (w 0x1b5c6aa86db0dae 0x184c21e887888eb 0xd345aa89f5137a 0x5fc14882970616) (w 0x3d7a01cc2b90072 0x29441aa83570652 0x21ba15cc039052f 0x40dc515443d82ce))) (q (q (w 0x1fec62d88cb11b2 0x165430488fb20ae 0x212c10482110616 0xa8c166820912c6) (w 0x29441aa8357066e 0xd5c1998f5e8a9f 0xae42a78a5106aa 0x214720454f8072)) (q (w 0x1f1e62d90568f2f 0x14545538833121d 0x21e43e384b90afe 0xae42a78f5f0666) (w 0xb34151835514a2 0xae65aa803906ae 0x32f42a7ca510335 0x200c6e483549007))))))) (q (q (q (q (q (q (w 0x1ca401c82b91067 0x223c55488508073 0x37ac5ad86348573 0xd544be89c70616) (w 0x185435a87eb0fe2 0x36fc68c47eb8b8e 0x1ff23f8c1b506aa 0xd444fa8843962a)) (q (w 0x22de0e78c8890c7 0x237e341852d0da9 0xd42473c1971f31 0x186c130490f8666) (w 0x286e1628ca284c3 0x27ca513c5231c71 0x206a4f9c1970596 0x28ae41a884d02be))) (q (q (w 0xc2c553c1d905e5 0x216642c8878962b 0x66a59ccf8d0335 0x256c2a64b5b997a) (w 0x256e092851d157e 0x21b262dc19d1be5 0x1f47874ca39db2 0x874105906c99f7)) (q (w 0x34662148ee899fb 0x3ec20b7c16f10d1 0x130c5d94d55883a 0x1fc7204bb38e52) (w 0x382e46d83049b93 0x43a71cc1331099 0x3c0271dc0c902ea 0x5d40a84e5183e6)))) (q (q (q (w 0x7c412683089ccb 0x3c060d3819a9cd7 0x1a8453780b917ca 0x3c3e0b4884c97cb) (w 0x1c240874f5390d2 0x3fe47a947098226 0x2ece5d988789f1b 0x2fd6350825117e9)) (q (w 0x3f427ccc07d0439 0x3e2a7cec8571392 0x39ac0044f8b88ca 0x3f4626187669f97) (w 0x2aba7d9c2bd1f65 0x24c44394aaf8986 0xf9c322503790d6 0x290a81ccb0f0826))) (q (q (w 0x8142e7503b857e 0x2dac63486af0dae 0x1d44292867b0626 0xf7447d87fb0fd2) (w 0x7022e7c90314ee 0x69c10d41c186b2 0x41463108cc6a09f 0x1692557caaf10d9)) (q (w 0x317c7055053870a 0x3f2c1e58ce298bf 0x372c3714e6b9cd6 0x15402d821c9b97) (w 0x1b5a82ac00719c6 0x28b2324c6af0c92 0x235c00485fd049a 0x1eec324867b0d9a))))) (q (q (q (q (w 0x2a9420e87e90ff6 0xe9453b890311f6 0x317c1858bb30a1e 0x2abc82a8aa3155e) (w 0x28b62618aaf1cd6 0x117c398859b0961 0x29dc35785150a1a 0x1e1447d87e90cf6)) (q (w 0x22946e5889f1026 0x1c1c77a88088b37 0x1abc1c58eff1626 0x1fa43fd82b7057a) (w 0x23ec53b890314ea 0x414c5504aa38cf6 0x76c10d8193033a 0x1aac1d285fd03b2))) (q (q (w 0x192428782bd0d9a 0x145420e8c69068e 0x1fa43fd87ab0f76 0x2a9453b89030ea2) (w 0x235c18988fb101e 0x2346551889511a2 0x2e42378f3b1c75 0xf2c1e280091166)) (q (w 0x143428788490546 0x14544308b71068e 0x29dc4818aa90ea2 0x2a8c44a831311f6) (w 0x166c46885950efa 0x212605f8ac48b37 0x2ecc5578a2d0b35 0x22622cdc4c30072)))) (q (q (q (w 0x1ca42cd48619a66 0x22564fb84128b37 0x226c45f87491f39 0xe417685591fa2) (w 0x2f423e47498b36 0x22fc2e7888c9167 0xe43b3889b1172 0x222e7c4c30e92)) (q (w 0x214a3a4c1390276 0x107454e488d8a56 0x4d47cc89031bf2 0x19ec32448d180ae) (w 0x97c0e281fb047e 0x2acc4048c45068e 0x1fec446841d0626 0x29dc48187510fd2))) (q (q (w 0x4c42ac88fb0572 0x9f44688009014e 0x173c26187490236 0x97e2cd8bb30072) (w 0x1bea15cc1390011 0x97a2cdc05900a2 0x2f433b425f8e52 0x10141e745cf8176)) (q (w 0x21cc2a6886a8c93 0x21dc5d2886a8e93 0x1cc2446c86d10e2 0xc4c2a248d193da) (w 0x3d4c0998f8c91af 0x2a8e2c48e42945b 0x117c43b89b111a1 0x21c47e5824d0182)))))) (q (q (q (q (q (w 0x5bc00480c901d2 0xcc1bf48d19ea6 0x20c22284190146 0x379c0b7815d111a) (w 0x20c10e488d8ab2 0x130c394888c955f 0x22365d9825f0072 0x3fbc05080331d95)) (q (w 0x3e64031807d13ae 0x2b1439488d0958b 0x5bc2ac8de71ea6 0x97c0ae888d0072) (w 0x41440cd48d19766 0x162471d88a10062 0x19ec53a86550546 0x3a406082430466))) (q (q (w 0x111420c42438192 0xd8c4308b718106 0x1f6c121845f0962 0x229401c880f12d6) (w 0x3bf2121c0390986 0x118c75286d703fe 0x195c1898d17056e 0x1fa44f690270d5e)) (q (w 0x203c3ed88fb0ff6 0x32407480c10466 0x24121886710ee 0x379c7a9815d158a) (w 0x23445d9816f0ab2 0xe412f888d10e2 0xda45b8886a8487 0x90c22f84b106c6)))) (q (q (q (w 0x379c438880f12d6 0xe412f8bb30ab2 0x94406042438986 0x3a4064824308e6) (w 0x5745d98ac50012 0x3d4c2ac8de702de 0x255c01c825f111a 0xe412f888d1ea6)) (q (w 0x97e23490248487 0x118e1e380850df5 0x28ea446c46d0285 0x5fc2c048d18776) (w 0x3c7c4b249578a6e 0x128425384ae96e3 0x129e6d68bb68943 0x242c2a181431571))) (q (q (w 0x2ae60f78308895f 0x21d2634c9710335 0x2746438887713a2 0x24143f484ad0fad) (w 0x27b4256c4a111f2 0x21e42e388771362 0xa4e1498dfa8faf 0x21dc4d88e810959)) (q (w 0x28e434e88790b8e 0x21d44388f9710e6 0x25547cb8595076e 0x4ec67144ad92ca) (w 0x1f5c4394905800e 0x143c29984788faf 0x338e48585430a26 0x1b742fc87b90c69))))) (q (q (q (q (w 0x2ec61af8bb08f73 0xf1c54e872919c5 0x11045b885430012 0x338e4aa84ad1216) (w 0x28ec7398f351981 0x255448584411612 0x16044e187ee9b5b 0x242c2208543128a)) (q (w 0xa4c81e47ef92aa 0x2c247a3829110c6 0x36b451285370882 0x1a744aa85430fde) (w 0xa4648584ad1322 0xc4c36c84a113c5 0x219c74088771362 0x21a434e88790dba))) (q (q (w 0x78c065819a8527 0xa4c12683090182 0x1404148818901d2 0x17a47888cc509fa) (w 0x191c67385c519ee 0x1454671887116e2 0x289429983610a6e 0x110458487ef1b5a)) (q (w 0x25542a187291322 0x350a148c4ad1216 0x14cc1488a6b19ee 0x2dc43f78dad144a) (w 0x2554256890b0882 0x30341e28cc08523 0x128654286448527 0x143a148c29112c9)))) (q (q (q (w 0x143a256c3c10276 0x28e2431c3c7153a 0x3f52148c2910d46 0x2b3441a49e39596) (w 0x12a454ec2b3055e 0x2b2e14888651216 0x274a566c29110c9 0x150c6d68b71810e)) (q (w 0x150c5b84cc18012 0x33163eb887096e3 0x24660887516e2 0x242c2c08c111476) (w 0x2dc62a189651346 0x2b2e4338acb10ed 0x16045658a0f16e1 0x30442a18a3b10f2))) (q (q (w 0x10625b8c90b12ca 0x2f405f85bf1bb2 0x27421cec391073a 0x13a41d2839d0526) (w 0x2dc424584791736 0x2a3c25c85811596 0x30442a18a3b10f2 0x21cc2cb890b12ca)) (q (w 0x150c79a8c06873b 0xc121cec39d12ca 0x2746185831f1d16 0x242c2a1839d0af9) (w 0x18542c487b8873b 0x20d415984a88f73 0x12a6566886710ee 0xc2c1518353106d)))))))))) (q (q (q (q (q (q (w 0x25f447586d70d66 0x2dc636e87cb0f9a 0x1b7431a85c51de1 0x2dc4603c8750c2a) (w 0x21d430a8879159a 0x283c0048cc50972 0x268c28584030952 0x1074547857b0916)) (q (w 0x50c2208875086a 0x150c4b2890b073a 0x21cc2cb88791c7e 0x246c135849e8953) (w 0x764185830304b2 0x273c4be85fd0dae 0x2460387c90f96 0x142c50783a50806))) (q (q (w 0x107414886dd1346 0x18542cb85430286 0xe74220887510e6 0x224d1c9651216) (w 0x150c1bb8403120a 0x24161e3890496e3 0x110421d8c2f1231 0x14244904cc19216)) (q (w 0x1b5c1858cc1074a 0x1f243e589cf12fa 0x11bc5b88009180e 0x50c20e86dd1346) (w 0x21d443986150b2e 0x2414485839d0882 0x21d23e5c54312ca 0x242c1ce84410fae)))) (q (q (q (w 0x2b2c2bf47d792ca 0x1f5c43884a90f96 0x21e471f890b0a86 0x2404389fc8953) (w 0x15fc5658b8916e2 0x242c1ce8143180a 0x25942a18f35190e 0x21e425483b70b2a)) (q (w 0x2594485839d0882 0x12a4760890a8953 0xc6450b47cb92ca 0x5fc3e0884d0e22) (w 0x21dc4d888690f0e 0x2b3448588670e1a 0xc923ebc87302ba 0x1c8c1ac874d0a5e))) (q (q (w 0x8dc11782270326 0x47c51886d70daa 0x273c3ed87c90ff6 0x1e1c2e585c90f7a) (w 0x185436e85890f72 0x9c408280d6864b 0x171433c86cb093e 0x283c43b87b9064a)) (q (w 0xe943eb82ed026e 0x1074286850b0236 0x11fc2208875159a 0x3124221881b0286) (w 0x25942a18cf5073a 0x21c4439890b0952 0xa8c73441058f96 0x1d044e382870c6a))))) (q (q (q (q (w 0x6143f087dd13e2 0x1c3411d88690cb2 0x242c56686dd10ce 0xed2192c61502ba) (w 0xc2c3b6873d0772 0x8cc11e83030e0a 0x17ec32c81d9008e 0x1f244e7880b0f0e)) (q (w 0x1b2a1dac6151462 0x34f47798d4d0bde 0x281443484050a12 0x2400583b5045e) (w 0x21dc2c48325120a 0x117c2378a19148e 0x21cc3e58871020a 0x10ec20e83f709da))) (q (q (w 0x50c2208875159a 0xe7462484431036 0x12a44b2854319ea 0x2cec2ca41059216) (w 0x11042548105076e 0x2594485839d0a86 0x2a74485410592aa 0x321c8334325959a)) (q (w 0xe762a1896510c6 0x86c0ce89f10511 0x1d044e785fd03b2 0x185450087f50fd2) (w 0xc941d28875151e 0xe7443882931e8a 0x242c51c869f0b02 0x2b344b28543020a)))) (q (q (q (w 0xa4e25c887910e6 0x23b41dac2b31069 0x2a3c51c869f10e2 0x1074220843510ea) (w 0x41448584b90526 0x21e44398acd12ca 0x2bc13580d68527 0x5fc0c2849f1926)) (q (w 0x23bc35888690cf2 0x1f543e6875b11d6 0x1a7c43885c70c6a 0x206c236850d1472) (w 0x110c0a1815d064a 0x1b742be857f083a 0x21e42a181050522 0xa4c51288750c2a))) (q (q (w 0x35e439890b12ca 0x25942be88d10739 0xa4e48580d70a86 0x31243448c43148d) (w 0xa4c220843b0286 0x242c06b869912ca 0x22341ce40d7820a 0x35c4b28f35122e)) (q (w 0x35e4aa81051216 0x35c48585371099 0x150c1928582820b 0x242c4b280d712c2) (w 0x2a3c1da86b28527 0xc9648586dd0972 0xc242df82331eb5 0x288c3588acb0b8a)))))) (q (q (q (q (w 0x17f40ec83250526 0x20043a089cf11d6 0x185436a88070ff6 0x366c1d2850110ea) (w 0x29ac209859710e6 0x21e43528e3f06e2 0x145414886dd0a86 0xd844b28961159a)) (q (w 0x242c06b85330a6a 0x14cc61142919472 0x259406b85350522 0x335420943259216) (w 0x1e1c32a83a504fe 0x1fec3d389cf1016 0x162436e85430daa 0xd44434439d8c2a))) (q (q (w 0xe944ef830b063e 0x19e436583930826 0x16242a182a3073a 0x34ac004439d8c2a) (w 0x37ac433830b120a 0x145436e854318c6 0xedc4398615020a 0x28e41488a0b12ca)) (q (w 0xed606b832510ea 0x273c2d38ecf0bf5 0x18542c487fb0f4e 0x21d450583b710e6) (w 0x21dc34d8871064a 0xa4451c836312ca 0x8cc4f88b0a886b 0x1e1c18281850f82)))) (q (q (q (w 0xc7c1d2850110d2 0x37ac1da88670616 0x1b741b9843518c6 0xe7430a85891446) (w 0x21d450583b710e6 0x28ec34d8871064a 0x41451c829110ee 0x2584299853506c2)) (q (w 0x14544b28acd1216 0x27c414343b581ae 0xc140c284358466 0xc7c3a0886710d2) (w 0x277c3e0830b0632 0x104c1d285010f0e 0x162430a839d076a 0xc9443a83b710e6))) (q (w 0x282c34d8a2310e2 0x28e414888771476 0x258456685150a86 0x14cc29a836112ca) (w 0xa46082890b01ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1012735900909727103666564030482),(10,846849518089057878094476066888),(12,900812294585450633),(21,25390246351217788077613065),(22,123708951314577),(26,954875282531164297),(28,9150584965792367902814),(32,6775141880085588885621298107613254),(34,16309379303),(36,8707709978488175976587),(79,936862531678470280),(84,6937411062853300212682058814324815),(97,703177750965524787600633831443),(107,1802335),(119,12215058583),(120,1058469622188753101),(130,14697619484),(143,13651113095330943262770),(149,2139948428184489377798),(160,119859250954395),(161,123709286916303),(166,66801121396443998319747208),(177,85772108308513),(179,85771571437601),(183,105563317608481),(201,222104838832168),(209,1751929944545746950),(216,8892389117549044465872),(224,35364179619045444489150503),(230,40878142366092184906687013652366753926),(238,13355924648406880313355),(239,2140056523923073073162),(240,94911671576630870917136428),(244,102815948316811),(246,1108013066178986104),(254,2250764014361141116938),(257,386576056749472643801173466243810168381466),(280,4132304886632550826000),(287,34456378341592113233592338),(289,5030607101225820640560995740950622),(303,4243124977508542398470),(304,517290344560671890502310452308502714417192),(305,1116992773347090489),(328,16242139231),(329,986407073770889273),(331,106115422937248),(348,986391133134340230),(353,36269877760486248263516184),(371,1116998273120780461),(384,846779545691775003),(428,222656742391880),(439,1108012517094113415),(446,8892375605099619737734),(458,1108013064030789721),(464,1049431081818857606),(467,3357681263619953197062),(476,1630361895557636173),(489,70730351783723065471516810),(492,38689205319406831163146266),(495,129205167079578),(535,279803768429039432424491483185),(538,1396214300976545847),(540,116562259992721),(542,123155772473377),(543,4464630029828544315448),(552,132506654941329),(554,1008923428546789520),(556,1080987069898670224),(557,1103484724587069579),(558,1080987070167130256),(561,8486502193434085908614),(565,106115489833105),(570,940907577912458742044503670844),(579,544988887332945945),(587,455616342022563348727372857480),(592,1085496167889502380),(595,9150679559526753427591),(598,8191345281055344517259),(599,954876934013116511),(615,12987052816778052313120),(627,136354476007576),(629,8302034753246746378385),(639,995412080042664082),(664,29017651170518961222123548),(669,121510733349021),(674,63778184716348),(675,871584748658485019621448228896),(676,13577348635934797389872),(677,100953940049925979601756174),(678,12765628834750780792858),(679,106114416181408),(717,8486502186833526481030),(727,135805324288142),(731,124807925784691),(743,1108019114163789971),(746,33853797224871843798024232),(747,36271648864101102147436584),(748,891425031574052344718489616454),(763,63145347830451359732031829871780257818),(773,8670987647470515396778),(775,9187577560622870315190),(781,4169455099202062680104),(782,33853944816841031007174696),(793,2596448044912654372142095438118944),(804,8043721780623295242378),(807,7708172398800219968447085843800093),(821,9187573052623585460403),(840,136355885498585),(879,28992077918),(892,213856219643910),(893,8486502186836680622214),(894,216055242899462),(895,3062420740409147867142),(896,213308745809960),(897,222652312666118),(898,224851335921670),(899,224853617901608),(900,455612715245090992391564951686),(901,1896113853172211750),(902,34156102367668756306722833),(903,2842939),(904,3547451),(905,316945294522589212418289254460),(906,3514649),(907,8523413698178970861711),(909,3514653),(910,3547421),(911,3350817),(912,216057524879400),(914,3187043),(915,3187015),(916,16309272759),(917,162181455118376),(920,4722888963654916227154),(921,3910943954999190028298),(923,134704336044232),(924,11437526296992653131814),(925,3383607),(927,3187027),(928,3547447),(929,128650578813027),(930,3383611),(931,3416379),(932,12766200854575686836250),(933,1711434386572542012),(935,136355079839911),(938,3088705),(939,13356190384976433078370),(941,3547457),(942,1441187618846343216),(943,3099395317538511470598),(944,106115288629401),(945,1121502422638190765),(946,224306009833544),(947,53332421574688),(949,134702725243034),(951,3383631),(952,2842959),(954,4722776353871411855374),(955,3514703),(957,1612416766616289350),(958,1085496717980950733),(959,129207784562827),(960,316947410253454002462004609046),(962,3514711),(963,1630365194696540234),(964,3416411),(966,3514715),(968,3121505),(969,222659225526348),(971,1058472371169124491),(973,1085459878837821574),(974,1108012517094383751),(976,12322906983029065515087),(979,3383655),(980,1666398390298755122),(981,3449191),(982,3481959),(985,1013430877136027808),(987,9187586561771723751605),(989,3416427),(991,3481963),(993,16175169737),(994,33853944816845430664527916),(995,5030636817228663644870905437028408),(999,508965588073840688),(1000,508965588745044048),(1001,34156139369260888915304480),(1004,40878446666613350935634274124046983190),(1005,3449203),(1009,36272091640008665385730100),(1011,74962293200719307437867208),(1013,306291020220628881539944789543861367799864),(1014,2596448045819348736855267885908000),(1015,132505043992671),(1016,8634116664125348569248),(1017,129205166981262),(1019,1414180314733232157),(1020,96718788228419618752167965),(1022,9150670556728430788776),(1023,16712098014),(1025,106115154411680),(1026,8486502187386772472008),(1028,4722789856972772868128),(1029,3383667),(1030,75264709168105747360973009),(1031,28186771550),(1032,28455207006),(1033,28723642462),(1034,23287824478),(1035,58491062391922126438627389958469173280),(1041,1080977169931051089),(1043,8265069165717538734161),(1046,599233709365912279163365113994),(1049,1117025211692540064),(1051,1116998270905163831),(1057,9150670556728430928040),(1060,1108001519159402643),(1061,136354475475033),(1066,927827291655610446),(1068,16644243545),(1072,1035941176878358592),(1096,1035930174178779194),(1098,8892330559207405863110),(1113,133055538421915),(1115,1053970418392989865),(1128,9187491979034602627275),(1131,522470889196363835),(1133,842273747645841542),(1135,14020102023299264585757),(1136,12322934001327489499206),(1137,14832836817),(1138,999912930287362190),(1139,9076888057641853968553),(1140,423374102322216989),(1141,3449209),(1144,1094503917638443206),(1145,1121502422369714342),(1146,299615645461932319828600889361),(1147,299616551934922587820161171488),(1148,13872496542763753201752),(1149,27717009502),(1150,3088695),(1151,4722911482202540408888),(1152,4722803383716721328160),(1153,4722803383716452892704),(1154,8929224051203115540619),(1155,9187568552321285021865),(1156,131951059804241),(1157,1835103),(1158,38689869460746878073749542),(1159,106115221528733),(1160,1107986125593845910),(1161,4722911475605470642232),(1162,4464634545523806421080),(1163,1058466873409683663),(1164,74962477695182193261347014),(1165,134702725243050),(1166,130307833077932),(1167,1053962173196869770),(1169,1004403884255551623),(1170,1094478076094898346),(1171,4722789852024635015190),(1172,15771983930),(1173,911162559004888571988586995760),(1174,8356652372349728772538716756770848),(1175,1094477525801844870),(1176,4722848418613416312911),(1177,132505983910093),(1178,136355885252793),(1179,1711434386102509621),(1180,15839617163),(1181,132506923147403),(1182,74357941011906631254352054),(1183,2629947),(1184,136905372827879),(1185,1013430323420307610),(1186,1085491219751624864),(1187,1117024664621293736),(1188,3514721),(1189,2892097),(1190,3481935),(1191,75264524615086169770238112),(1192,3449143),(1193,4280058992004488953888),(1194,1785951),(1195,8302034752697057943709),(1196,3383643),(1197,279806791223248854758038175773),(1198,102814874558598),(1199,3121499),(1200,1013431426891784399),(1201,15503646890),(1202,1687647),(1203,36574249190831991095230496),(1204,52177188911508635928551162068634927163),(1205,3449175),(1206,129207784259723),(1207,100065961238662),(1208,11610996875),(1209,1108012514208530582),(1210,16643792985),(1211,16644833369),(1212,1117015865104736310),(1213,2892119),(1214,3416445),(1215,9187573042176412975271),(1216,213310893555784),(1217,106115422945453),(1218,8043627195683594010770),(1219,102815814008966),(1220,15772115110),(1221,129758144315579),(1222,18136064262251954405949466),(1223,1094504467595583658),(1224,16510623951),(1225,34155733468823776722681870),(1226,16644833409),(1227,136355549806721),(1228,14630674515),(1229,1108018014988058793),(1230,123708011643033),(1231,123708011634841),(1232,1013423729370775712),(1234,127558852591799),(1235,127005875323022),(1236,1089997568291422291),(1237,15906218150),(1238,1085491219147366566),(1239,13208413754460270542886),(1240,133056611278947),(1241,8634085096041432768608),(1242,116560246309013),(1243,66196252509633430609363084),(1244,12550545547),(1245,13893066891),(1246,1117025214578606248),(1247,12282306702),(1248,9076640358562769608851),(1249,132505715474633),(1250,16175014089),(1251,3481969),(1252,123159933321309),(1253,129206173802669),(1254,131957301846188),(1256,986391134677246013),(1257,8523395675534191083655),(1258,70730351783723065270190218),(1259,770203506942501000),(1260,132506856521900),(1261,1085496165473288361),(1262,70730351788228314701971594),(1264,102816753819802),(1265,8929264587446643253417),(1266,38690090862210908685041720),(1267,17833685210871661313736710),(1268,1918659564040838266886),(1269,13872496542762679066649),(1270,16643956851),(1271,3416435),(1272,10200997911),(1273,869296994946195612),(1274,869296995013304476),(1275,132505379938511),(1276,3121467),(1277,129207784136843),(1279,129207784038539),(1280,113643491664804369251631160),(1281,1666466567536140338),(1283,15772115086),(1284,105561236906039),(1285,16712130787),(1286,16577749175),(1287,8191345281055680061587),(1288,132506721820814),(1289,12684992654),(1290,91269868142731),(1291,11585073225236054728730),(1293,869295345544462493),(1294,8892330556458223648903),(1295,129205167120553),(1296,8302034752697594929312),(1297,9113705002739697311904),(1298,1085491220020134095),(1299,14020070494802197045277),(1300,13872496536165475090457),(1301,85772108693537),(1302,7084391982655930638369),(1303,1004403884255756423),(1305,864776894657568827),(1306,121510599164104),(1307,1121529913046163637),(1308,2015327),(1309,136904298930380),(1310,1116998273120706712),(1311,9187586567272167833812),(1312,123709890977992),(1313,13872528070710124806169),(1314,8634112159971199967296),(1315,75264709168105197135397064),(1316,1914089222441615402),(1317,1085481872359006368),(1318,1080994216724144288),(1319,1085491219147604166),(1320,12953493664),(1321,136355885252797),(1322,132506252378321),(1323,68010268689595098369097884),(1324,5030617005654268512698271096111256),(1325,1094477526070542490),(1326,869297544030929050),(1327,1013431976714641568),(1328,8191345281056150036682),(1329,119310837670022),(1330,106389641527148872540094481),(1331,1094477526070509718),(1332,1108019114164330709),(1333,1058466322915647686),(1334,1121531563521802409),(1335,1094498968359362743),(1336,9076626847213997465747),(1337,8302034753246612430993),(1338,544998783139381304),(1339,4722803383716721393696),(1340,4722789871818260496410),(1341,9076897096180008960212),(1342,27506161805062804009533446),(1343,1108012515953549478),(1344,70730351792736862400528588),(1345,1441187618644819997),(1346,130307833176236),(1347,136905372786896),(1348,869297544769020057),(1349,7121285486748819062944),(1350,1121530463204991160),(1351,123709622419609),(1352,16174940265),(1353,113647919311233919278915609),(1354,1040430481446068370),(1355,1085495068109471917),(1356,62871522074282909435568268),(1357,1558298803491651610),(1359,1099011914909311159),(1360,222657614946376),(1361,109412029908202684592807978),(1362,27918336094),(1363,1414224295265525810),(1364,4722803383716452499485),(1365,576524531226361948),(1366,8523400165387373060246),(1367,13892927633),(1368,8302034751047790174353),(1369,4722789854223926706202),(1370,4722789853673566847002),(1371,4722911470105294946329),(1372,102816283836555),(1373,508960090381549647),(1374,9187586568370605449369),(1375,12987016787981905813536),(1376,1013431976714698841),(1377,13208413754460270772294),(1378,596753293527842446849910907019),(1379,74357461319975881103687815),(1380,1121523315976634537),(1382,778294),(1383,1121529913046130869),(1384,8043708269824413597895),(1385,4280153591239116816464),(1386,8966176093294126809288),(1387,9076843046387410649288),(1388,1108012517094449287),(1389,8191340768109532520602),(1390,1121530463808970968),(1391,8671005664617535496397),(1392,8671005666267071373512),(1393,75264709168105197135134887),(1394,616568497431330798636186894503),(1395,1121529911972389045),(1396,96718788228420168507957273),(1397,132506923409553),(1398,9187586568370404130969),(1399,8191340772507713495179),(1400,73752592536779443454320793),(1401,8707921672962785788108),(1402,129758144512075),(1403,1013431976244936864),(1404,74960116007462272821067808),(1405,12322934004627232383050),(1406,16510623963),(1407,16309346526),(1408,1121528814205984976),(1409,9187586568370605424812),(1410,1121530462130938039),(1411,136355885326525),(1412,1035948324778795213),(1414,1108019114164265138),(1415,70730351783723615630491846),(1416,66497229585940075653529739),(1417,224854490456104),(1418,1414234198319259698),(1419,9187573055923462799573),(1420,3099408830539973672970),(1421,106114483224733),(1422,299615645535660739432410349608),(1423,119861331779735),(1424,8523400165938068398215),(1425,8892344075504718160017),(1426,1013431975707648145),(1427,69290999354743899200492770458438434842),(1428,264944558653512676857186967592),(1429,74357535129494363737350322),(1430,616568497505077240885111349426),(1431,133606166765787),(1432,9187573055923462873301),(1433,135255031521489),(1434,12953321533),(1435,8929282601847568949453),(1436,1053944579668476076),(1437,16711999710),(1438,16174940269),(1439,14020610977887255494716),(1440,69521425919072440157798539),(1441,4746653366775988860020702597177544),(1442,129207783759947),(1443,1080993118353596618),(1444,8966198612941531087050),(1445,8855495625552529318092),(1446,11409776786),(1447,27506161805062803942424582),(1448,1666466560019808338),(1449,36271648783040158756298792),(1450,15503966391),(1451,65288746488181016082055303),(1452,4381495706021261461097490666356870),(1453,869295345477451936),(1454,124526480584161725298573400),(1455,106115422855328),(1456,13577312603838975057999),(1457,999920078253867035),(1458,75264709154589450182443208),(1459,1121531561642492021),(1460,940909694565930951748989976633),(1461,423374103060545568),(1462,544757697290793403921059741836),(1463,8707921672962987213006),(1465,113652604392412726822567977),(1466,14020070494803673833564),(1467,1666395641519816795),(1468,9150679564477508780242),(1469,12619077197076688879623),(1470,1094504467595583690),(1471,12322848430735546228806),(1472,846853145309238580850943754310),(1473,106115557032093),(1474,316947712484917913868309069856),(1475,36573585135081779058147353),(1476,8670969634721742938251),(1477,8560118005452541993105),(1478,1108012517094400166),(1479,73450951463264434129682638),(1480,8929066404872709161106),(1481,103366643654795),(1482,1058449279075721355),(1483,15200693613226860347424),(1484,63475173277808086433841299),(1485,8929224051753676865738),(1486,1090000317541212365),(1487,8892344075504718610592),(1488,11806461204855794393129),(1489,1121523865061171383),(1490,4722884453457749278799),(1491,940931148387079202435282509884),(1492,8855495625551522644155),(1493,1657386792259428429),(1494,1657386792259280973),(1495,132506654998729),(1496,8929291606847666217165),(1497,74962256289212361784172638),(1498,599233709365916789913710870732),(1499,1094477526137757831),(1500,106392593294463479491338334),(1501,55497418992198156086805039802011418694),(1502,75263786704774878870053000),(1503,136902151209143),(1504,74357866968201516813566098),(1505,1121531563520761913),(1506,1085496717980852429),(1507,1121528814004502732),(1508,1121523315976560841),(1509,193520556744784),(1510,9076843046387410739406),(1511,136903761952921),(1512,136902150979737),(1513,9187568552323835470040),(1514,9187586567272771813577),(1515,8892389116998885998797),(1516,11806492703664504242208),(1517,8966117539901095518355),(1518,12282085511),(1519,9187564043226314383566),(1520,8929070911221921120426),(1521,1121531563387527369),(1522,73450582312183786793959571),(1523,1121529912375042229),(1524,616567288136508743590943850657),(1525,136905372827817),(1526,616568497431330798638334640328),(1527,16175136849),(1528,119310837670039),(1529,16175169617),(1530,1094498968963309715),(1531,1067475172176052429),(1532,8191340771957957787802),(1533,1094478076094898330),(1534,1121529911972421813),(1535,1914087023150121030),(1536,1121530463943196888),(1537,6383294111765278867592),(1538,1058466323519676623),(1540,9187586566722411757740),(1541,1121531559494459497),(1542,8486502192334641946826),(1543,8523395675534191575241),(1544,1089994819580321997),(1545,9187586552977241342133),(1546,1842034374364004401),(1547,8043735295270669844679),(1548,121510599155912),(1549,9187586567821520969938),(1550,8966117539350199099539),(1551,93702598165047054264844328),(1552,136905372598473),(1553,1121528812595175628),(1554,74357941011911032253923540),(1555,900812295659192457),(1556,1117027411990945952),(1557,1094477525197996179),(1558,1099011915513651410),(1559,1112516115446710407),(1560,1089990971155439762),(1561,1121523315305160857),(1562,16510574799),(1563,130306356682952),(1564,1540294300586934294),(1565,1540294300586934342),(1566,8965964399367460831366),(1567,1085491219146563655),(1568,8855504637700055998634),(1569,133606166765775),(1570,4722789854223926640666),(1571,8892375600151817486536),(1572,1121520016837714127),(1573,9187586561773535764649),(1574,1121529363625943209),(1575,75264709159093598961467572),(1576,16711925943),(1577,4464639049123836264488),(1578,104575551798932480008347677),(1579,1121523865061097655),(1580,74962367014719950362878150),(1581,13208620921142909927527),(1582,1022419931227078791),(1583,846779546565034118),(1584,1094503917571096746),(1585,14020102016151365050397),(1586,1163307),(1587,11585046203638290464813),(1588,98967321952395),(1589,14020966698481915174944),(1590,123709890822301),(1591,96718788228419618550841369),(1592,102816485294234),(1593,8744693553474032943246),(1594,135805324288170),(1595,1108019114164297941),(1596,11141259399),(1597,1058466319492587659),(1598,129205234262170),(1599,1094503917571219669),(1600,128108608643214),(1601,999912930287337611),(1602,119861331779730),(1603,999920078253801619),(1604,128655344107686),(1605,9187564045425740357849),(1606,1108018014988288169),(1607,16174129233),(1608,1112509519048122522),(1610,2596388618048186549767876863672352),(1611,1094478076094881962),(1612,8670987648019868237962),(1613,106114214789273),(1614,106115020071065),(1615,1094478076094660755),(1616,1013423726149181585),(1617,119857236893723),(1618,13892894865),(1619,9113741025488798302407),(1620,8117414157133615882380),(1621,8597119575042276073612),(1622,1049465169229701254),(1623,8966176092743431471308),(1624,1099011912359174291),(1625,15503540393),(1626,103366643761299),(1627,544755278406032920444406988938),(1628,1040448076048335047),(1629,11409670183),(1630,106115154387104),(1631,10469515325),(1633,13651113095330338922551),(1635,1117025214578606253),(1636,8670834508587825594522),(1637,98416425255046),(1638,74357904041848494076903570),(1639,14020102020550418202669),(1640,1089973926375932043),(1641,127005942538390),(1643,986402131404865678),(1644,13651113095329869160503),(1645,129206173147179),(1646,1878064824006098994),(1647,11437499272096421175334),(1648,1108012517093924999),(1650,133055739748498),(1651,1085489569880154254),(1652,9187586566722344992934),(1653,16174096465),(1654,1414162722278776874),(1655,1013431426220679325),(1656,68010268703105896915665053),(1657,75263934305763913543311520),(1659,128108541304966),(1660,9187491980133442781341),(1661,15771771019),(1662,52292240525000991210324102),(1663,1121528814205788361),(1664,1657386792527921232),(1665,129207784546474),(1666,111225898279992691517685777),(1667,106390194929471083826642973),(1668,1008892084880941117),(1669,136905506955483),(1670,15503843463),(1671,135255434215559),(1672,1085496717980573866),(1673,827016490278240978391689412622),(1674,609122721168231740982466625682),(1675,423374103060561962),(1676,12322934004627232382990),(1677,12617998506),(1678,12617998509),(1679,846779544618811526),(1680,103366643843240),(1681,102816418193576),(1682,1107986125593714823),(1683,9150693079674101637298),(1684,102816283992218),(1685,8191340768108727459987),(1686,1040455772025577638),(1687,9076838540037661704326),(1688,9076892588182670459046),(1689,1035933472713662528),(1690,9076892588182737838246),(1691,74659840312815975774109834),(1692,102816753819818),(1693,12416532649),(1695,9187564038825448931497),(1696,66498041301226114029617291),(1697,132506722246868),(1698,9076631350813624942742),(1699,4464639043075850993704),(1700,12322906976431257542726),(1701,12416524430),(1702,136902151184556),(1703,119857237205085),(1704,1089984367642452046),(1705,38690090848697360352739384),(1706,932356183070220359),(1707,51989713904173907562283144),(1708,869297544769216672),(1709,8670987648019868377226),(1710,129207784521915),(1711,614092919658015431038170742962),(1712,9113745542284175786150),(1713,102816753746090),(1714,869298644482203818),(1715,121510666248348),(1716,8302034752146832097436),(1717,129205167136937),(1718,136902151053472),(1719,9150693079674101596338),(1720,15704399981),(1721,1085495066095878310),(1722,1013432525933666450),(1723,10469777501),(1724,1058449279075893306),(1725,11342585991),(1726,102816417988753),(1727,9799082127),(1728,1013397887424110621),(1729,1058448727910523015),(1730,93469830946951),(1731,123709286916241),(1732,1237127),(1733,130304208887976),(1734,15503655095),(1735,122607896027302),(1736,1080981022584717456),(1737,132506923581613),(1738,8634116660276118233254),(1739,128655344214185),(1740,12987016787981838319633),(1741,132506655137993),(1742,128108608643242),(1743,1392655),(1744,914332989407846546),(1745,136905372598441),(1746,123158255870139),(1747,8892344075504718643412),(1748,1121523865061089449),(1749,119853948723275),(1751,132505379938449),(1752,14630527069),(1753,1094503917571219657),(1754,127005674012839),(1755,1121531562649469097),(1756,9076883578784056770732),(1757,9076901567341157327014),(1758,316949224232528777659311390799),(1759,1360011),(1760,132506654998697),(1761,616567288431679147526644490420),(1762,15503532174),(1763,38690090862203210626949145),(1764,8671005664617467879563),(1766,8892344075503443116185),(1767,9187577554575287656620),(1768,15772475506),(1769,15637749902),(1770,1121529913046352050),(1771,136905372811433),(1773,9076843042536300937305),(1774,1053967119455453351),(1775,123154966519841),(1776,134705946517685),(1777,918845935957803149),(1778,65288783476248604570755208),(1779,123158188392481),(1780,106114214731921),(1781,1711429987989159996),(1782,74357866968201515739791495),(1783,102265051635847),(1784,4280058992004220321821),(1785,13208386729564038815782),(1786,1058466322848104590),(1787,128106460790951),(1789,130307832889510),(1790,130305752514731),(1791,106115490046133),(1792,869298094457847976),(1793,9187577550725185020087),(1794,328071252348252732171344840666570762535068),(1795,74355727132375417904840838),(1796,15235530935),(1797,6936818045460759527558),(1798,1612345848116142118),(1799,981899631557959818),(1800,1085496168627519654),(1801,1117025214578221223),(1802,9187586568371209437345),(1803,1878063174201868348),(1804,9187577558970179969191),(1805,69521425914549045226987654),(1806,9187577558970179969174),(1807,10403070091),(1808,74962477695182193261084838),(1809,127005874790471),(1810,106113677393936),(1811,869283246352506959),(1812,11611234410),(1813,72543851211627149206864016),(1814,122058207322279),(1815,14966972506),(1816,113809252540550),(1817,13892731023),(1818,1121523862846480534),(1819,1108019664322494584),(1820,102814740209692),(1821,55616380669045303061651592),(1822,1080993118353195178),(1824,8671005664617467854987),(1825,13355924648408021327914),(1826,15772123323),(1827,981870491076845706),(1828,15772000422),(1829,1013430877135913114),(1830,8892272009660383592600),(1831,106115557187752),(1832,129207784661131),(1833,103366643605651),(1834,1085496718383669419),(1835,106115422937269),(1836,74962366987671961165291689),(1837,129758144512187),(1838,9150666051479267631272),(1839,842273747646120104),(1840,134706416476340),(1841,15436726343),(1842,56825306493165181198278796),(1843,869297544702107808),(1846,8191345281054203666579),(1847,136902151209129),(1848,8043694750228364476572),(1850,113643749955257346237980728),(1851,986403781008244890),(1852,8191291231260195799175),(1853,12953518113),(1854,1099011913835569335),(1855,7707632598611867316896462308605992),(1856,16577388661),(1857,8670969634171383144587),(1858,74355837817346209910939783),(1859,1049465169229701263),(1860,10134634634),(1862,12618117945200270843926),(1863,8154375214670621786268),(1864,1107986675684991111),(1865,1121531561172869304),(1866,1103498469489172659),(1867,102816283992203),(1868,9076626847213796155539),(1869,1058470169796722827),(1870,999919527893614667),(1871,14966038557),(1872,127005942538418),(1873,8523413688831578546310),(1874,544998783139414076),(1875,4990074455159325381827441325473818),(1876,2596448045517117281951610592264224),(1877,132506722246863),(1878,1103514962096447634),(1879,120409073991835),(1880,74961702850853658038632600),(1881,71032878404552898167562440),(1882,16309346410),(1883,15503081578),(1884,930967483828802901044206403624),(1885,123708011520153),(1886,136901614297260),(1887,11437499272096421175318),(1888,136904701649103),(1889,127008761438343),(1890,1004403333560213654),(1891,9076626847213997572243),(1892,8486484121854260568154),(1894,1359915),(1895,352295),(1896,4464548966684787605536),(1897,544755279439118145865691332752),(1898,4464548966684519170080),(1899,1053944578930172039),(1900,85768014356507),(1901,132506722099345),(1902,28455084126),(1903,16108069005),(1904,1103504516803125429),(1905,114910240563337),(1906,837769598330101899),(1907,136901614207129),(1908,1504258905759932430),(1909,4169446097500835807249),(1910,130307631538349),(1911,8744693534779314937998),(1913,11342561415),(1915,74355800923858063028699251),(1916,130304678666410),(1917,297140974715081595626671513649),(1919,224306882388040),(1920,100617394946215),(1921,15053088161831360036940),(1922,846779546430816403),(1923,74962477695182193261068430),(1924,7708226811946639649682388093968432),(1925,7627097173532032967984400132669488),(1926,1094495120135913672),(1927,85768417058849),(1929,1914089222441812010),(1930,136905372737737),(1931,13892927627),(1932,8670969634721743102099),(1933,824242854582894726),(1934,13892894855),(1935,13893034119),(1936,8670969634171249090695),(1937,1121530463808970936),(1938,9187586568371209437337),(1939,1121529913650503849),(1940,586854611499674797152971325611),(1941,9187564044875984593067),(1942,508965588342390826),(1943,132506990682257),(1944,1085496716705767594),(1945,1085496717511073962),(1947,1013428677307007121),(1948,1013431972486389905),(1950,13577312602188029632529),(1951,9076892583233995554962),(1952,1396207697397170198),(1953,9187573055923462873297),(1954,1035951624051876045),(1955,74659471382438652375736473),(1956,1121528813870391503),(1957,9187586567820849717429),(1958,1013429227197423769),(1959,12953493683),(1960,9076838540038802890918),(1961,105563586043937),(1962,534845714274322056791045767302),(1963,8302034753247350784207),(1964,9187586561772730384537),(1965,1396207697464320050),(1966,1013430877135978650),(1967,869296445190471852),(1968,9187564039927511089312),(1969,1013431976714248337),(1970,299615645535516606649866469382),(1971,38689205319406831364472861),(1972,130306960687304),(1973,132505983983824),(1974,108211921663782136115421222),(1975,1121502422705283232),(1976,9187491980683266064544),(1977,8892344075504718184601),(1978,9187491980683265704093),(1979,73753441132048326315131060),(1980,1013430876330533009),(1981,9187586568371209511065),(1982,74357904082392436937375878),(1983,129758144315565),(1984,1121528812595183789),(1985,1121528812594897041),(1986,7674624745370176069774),(1987,616568497431330798636186886311),(1988,122607896027305),(1989,13651108587333000847410),(1991,130307832889383),(1992,1612380482799722566),(1993,38689869460746878073782314),(1994,1107989424464371878),(1996,11409694859),(1997,9187491980684071370912),(1999,1117012562409168989),(2000,1085496168627527851),(2001,1666395641519759410),(2002,122607896027271),(2003,9187586561222571794598),(2004,7084391996402779259034),(2005,130304678666394),(2006,1163303),(2007,319503),(2008,936862535503691847),(2009,96718788480624495413166097),(2010,1058458625931321514),(2011,927827290380312637),(2012,106114483200145),(2013,1121528813870096557),(2014,113810863341703),(2015,106115422945448),(2016,12550774926),(2017,833266547921584281),(2018,67404514350052444946505878),(2019,1107986670450122841),(2020,132505111437481),(2021,8670811988389457379462),(2022,134702188167317),(2023,981870491076804751),(2024,66526963785760),(2025,6604510890821396422682),(2027,9187586566722344911032),(2028,1121498023584923801),(2029,73450471631719894493577354),(2030,73450914358082910672863366),(2031,3579087224651779645480),(2032,134702188298408),(2033,119859250946183),(2034,72845418363038630533013646),(2035,66498483964537087903039633),(2036,9187564038827596390553),(2037,4381495706021261492624337325392006),(2038,66498779112442267255906444),(2040,55617266144289887205113992),(2041,986374640459923590),(2042,65288783476248604570755222),(2043,297140974715045566830726447156),(2044,842259452384067718),(2045,601707171629732782909924196505),(2046,1040455773703315625),(2047,38689869402176441069002778),(2048,14966014030),(2049,9187586567820849619097),(2050,13872496536165609381943),(2051,1094478076094881946),(2052,75264524606075670369763481),(2053,103916399558813),(2054,1080992567254687822),(2055,65591937173778705698422924),(2056,13651108582384392953911),(2057,132506856521917),(2058,1053962166686457949),(2059,4462605538907061055616509398958228),(2060,73753441132048326315155638),(2061,1824007880823758854),(2062,74356907723991188050747542),(2063,1058470169930997930),(2064,1121528813870252141),(2065,990912328102002771),(2068,65288156192370657376403591),(2069,1094498969231794357),(2070,106115221364881),(2071,606664070348873527531832426650),(2072,8228076619823156764810),(2073,1080990361922953287),(2074,136349643186265),(2075,8634004038394227417170),(2076,72846414707926881850220742),(2077,13872528070710124879897),(2078,8892393606850322595992),(2079,1121502421430018193),(2080,106115221397649),(2081,16308322406),(2082,83572548182049),(2083,74357866981713966171349158),(2084,465519862336850895076083253388),(2085,8965959893569615552647),(2086,38689795628729638756933664),(2087,12282314921),(2088,1117025214511497389),(2092,132506856513705),(2093,9187564043225643098295),(2094,13577312603838504894481),(2096,4722888962556008579164),(2098,1035947767103086663),(2100,837753100084912186),(2101,702645111263797276),(2102,50780788066544879878111366),(2103,517286693199934869029998259543935298764894),(2104,14967070816),(2105,846820508149126330986011418646),(2106,12322934004626023915534),(2107,1053925883809448025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc1498a8f1069 0x2b3406b890b0a6a 0xdcc23180088527 0x14d41b089650a86) (w 0xc9648580d70a66 0xc946318c1d10cd 0x35c28a86dd0a86 0x24ba1cec291020a)) (q (w 0x19e44338675010e 0x1b741dac6d518c6 0x1a7c2c981050a2a 0x13f42a18ce70522) (w 0x191c1c98a4f078e 0x14d41b089611472 0x259448580d70a66 0x3d1c21a8674876f))) (q (q (w 0x2a0c35888690cf2 0x20043ad874111d6 0x259429a86dd100e 0x41406b890b159a) (w 0x28e443c82930522 0x10d459e83b6886b 0x17141c98a4f09fa 0x25843f7864702ba)) (q (w 0x14cc29a836112ca 0x1a7c2c9890b01ae 0x219a1dbc2911472 0x318c1858501193e) (w 0x57421a8deb073a 0xe441928a2308e6 0xd844b285150dba 0x164c08285330a6a)))) (q (q (q (w 0x28e434f88710b8e 0x21d430a88790522 0x35c4858873076e 0x1d6c18f8ae8864b) (w 0x1fac41a87f510d2 0x12e42bb8a8f1402 0xe7648586dd0a86 0x288c0ae84350769)) (q (w 0x106427e83c7073a 0x171c30a83250826 0x21cc2c983b710ea 0x14d428a86dd0a86) (w 0x242c4b280d712c2 0x21c443c8293020a 0xc961488a390d3e 0x29ac1c984af06f9))) (q (q (w 0xf14299853506c2 0x2584148869f064a 0x28e4485896501ae 0x3d1c514883486fb) (w 0x1d6c3f48a8310d2 0x161c2d087b10f4e 0xdf443a8b4b0b8e 0x30341b18a2302ba)) (q (w 0x21c419283c514d6 0x21e41498a390d3e 0x35c4b085350a86 0xa44082890b12ca) (w 0xa4434c8a3881af 0x23f475f40d781ae 0xa467388610820b 0x2a0206bc0d712a9))))) (q (q (q (q (w 0x20f2149c35f08da 0xc7c6f543258996 0x404062802a86fb 0x3cf4443402b81fe) (w 0x224a062c87d103a 0x126433940ff8c2a 0x1a645f04101891a 0xed6117881e873b)) (q (w 0x19c21dbc3e307a1 0xa8c36544359abe 0x45c13880da88c7 0x20dc43d44a98222) (w 0x13f66fd8644895f 0x2372280c0d715f1 0x1532284c6e50dce 0x40dc43645438ee2))) (q (q (w 0x1b76822886e8b97 0x37aa391c3311edd 0x35c40a473d966a 0x15341788dea8e9b) (w 0x1efc3c687fb0bfa 0x1b9c76e881311f6 0xbc61d680d70c2a 0x3a9a3d3c0d714ed)) (q (w 0x2daa3d8c0d71fa6 0x18840cd47b981ae 0x1ef632386450bce 0x66a1f5c3eb1265) (w 0x179c6d447238e46 0xc6409287b08f83 0x418435487d08f63 0x1aa606b84291576)))) (q (q (q (w 0x15323e5c44f0b05 0x23ea3e6cdeb12be 0x35c443a47d581ae 0x1f760bf8f748faf) (w 0x22f23f0c0d71201 0x66a3f5c8a90852 0x327458d87ef9936 0x1e1a40ac177100f)) (q (w 0x113c558481d875a 0x218e7a9886e906f 0x2236435842910e9 0x1f2a449c2b70e01) (w 0x2b0c43847cb830e 0x23be0ae835491db 0x207247dced905e9 0x58442648fd8b0e))) (q (q (w 0x19b2480c869106a 0x226a47ec45f11fa 0x924691490b8dd6 0x24ce5c98c3c9243) (w 0x153401f807b0dfd 0x1dbc4ac83fd09e2 0xeb421585650f2a 0x248418246ff81ae)) (q (w 0x6dc63c476f860e 0x2fec02b8ff89243 0x1ba44554955924a 0x257e0d58fa69157) (w 0x24ce5c98ff91265 0x2596439881d10e9 0x2a224d1c1e90335 0xc2c68d42dd85ba)))))) (q (q (q (q (q (w 0xf944c549cf868e 0x126473e49df87e2 0x764721448d891a 0x21340b2881a93fb) (w 0x280606b8a7882cb 0xa72502cdab10e5 0x354445a4a19963e 0x289c4fc87f69447)) (q (w 0x1fb606b87ec8fef 0x159a258c0d70961 0x35c2b1456781ae 0x13d606b84f48ac7) (w 0x13c2279c0d709e5 0x35c2b244f181ae 0x158606b85608acb 0x12da25ac0d70969))) (q (q (w 0x35c25944b781ae 0x13de06b84f68967 0xff2496c0d71259 0x35c1ff43fd81ae) (w 0xfee06b83fa87ff 0x23a2200c0d70801 0x35c38948e981ae 0x289e06b8a648e27)) (q (w 0x249a514c0d714e9 0x35c55b492781ae 0x23fe06b88fe9463 0x203a36fc0d70dbd) (w 0x35c552480f81ae 0x204e06b88129473 0x102408c0d71021 0x35c6e3404181ae)))) (q (q (q (w 0x3606b800c94cb 0x2e0253ac0d71569 0x35c3274a7781ae 0x29e606b8b7e8c9f) (w 0x2e1a540c0d71775 0x35c00a4a8981ae 0x2a7606b8d12802b 0x345a481c0d71205)) (q (w 0x35c62a4aa581ae 0x1f4606b87d0956b 0x1cc2486c0d71219 0x35c47b473181ae) (w 0x23d606b88f491ef 0x2ee248ac0d71229 0x35c5554ab781ae 0x2aee06b8ea49557))) (q (q (w 0x3baa559c0d71565 0x35c76a4acb81ae 0x2ba606b8ed0959b 0x3cb257cc0d71db9) (w 0x35c2fb4b0b81ae 0x1f3e06b87ce8bef 0x2c9a404c0d71011 0x35c7b34b1f81ae)) (q (w 0x2cf606b8f92964f 0x31121ecc0d707b1 0x35c7ff4b4b81ae 0x1f1e06b87c696d7) (w 0x41825b8c0d71aa5 0x35c6de4b7f81ae 0x2e1e06b90729703 0x341a5dcc0d720dd))))) (q (q (q (q (w 0x35c40b4bbb81ae 0x244e06b8912902f 0xe2554c0d71551 0x35c754403981ae) (w 0x90e06b8242980f 0x2eca5c2c0d71709 0x35c8264bb381ae 0x18ce06b8632987b)) (q (w 0xa7206bc0d71929 0x31160cd8e5f1a72 0x31140d38d3b053d 0x20141f38b42988b) (w 0x312a62ac4410c8a 0xb646094c4b8bce 0x187c54385929827 0x32563c284b49927))) (q (q (w 0x295451d8c930c89 0x2192649c6990cda 0x187c3224cc193e2 0x295466ac593198b) (w 0x2cbc4854ce39476 0x1e0c3df85f9075a 0x226443d80e30966 0x310c375883b1142)) (q (w 0x184c3128dcf1d7a 0x2c042ed8f230b22 0x161c52a8a3b19c6 0x324c22f84df0972) (w 0x11044688c0c8c4b 0x2bf453d490b8aa2 0x227a312c6990c4a 0x28643394b018dd6)))) (q (q (q (w 0x189435d8d428ce7 0x2866345819a8c4b 0x66a621c69914f6 0x179c3458c939f02) (w 0x2262671ca551a86 0x117c25b4ce78dd6 0x99c16d86711982 0x29ea67ac19b1d7a)) (q (w 0xd846718add19aa 0x15f42a886991e2a 0x1912312c62514aa 0x1e1467a8cd58c42) (w 0x161c2c985a10f5e 0x21a23d7c3690d32 0x346c80c4ce38dd6 0x362c0cd86210b26))) (q (q (w 0x304c582834d0c8a 0x2cc42be858519c6 0x1a6434486c514da 0xf3a67ac62509aa) (w 0x8242c9860d1272 0x66c5af83551eee 0x28941af85510ae6 0x3b6429185429a0f)) (q (w 0x21b4433884d1a92 0x150e439886b1cc6 0x304c5828d070dc5 0x33d44068a6d1662) (w 0x1a6431284d50d12 0x33d67d78ee88c4b 0x1692683c7ff10ed 0x25343d68ee91f5e))))))) (q (q (q (q (q (q (w 0x338a689c369083a 0x1b12312c8770c4a 0x150453486890f5e 0x1a2453647af8d32) (w 0xfac34c85410f5e 0x3da23d7cce71602 0x1a64360863f0d12 0x17142ed87ae9603)) (q (w 0x15a478a8c6d1602 0x21dc2a885530ad6 0x1ebe43b87ff0c4a 0x2c0601080170745) (w 0x2c6a673cd0b10ed 0x345e0cd8d0b82fe 0x1a2c6258ce71ace 0x1ebc34c85e50d82))) (q (q (w 0x3d2a673c8770c4a 0x2ccc3224d238d32 0x2cc453485930c42 0x1a646258d230336) (w 0xd8431288770f5e 0x1ebe3128ce707d6 0x18943d785691a0d 0x29042a88f608c4b)) (q (w 0x2cce78a8a408f5f 0x344c1b48783096d 0x117c5b18a168f07 0x25ac25b886510ce) (w 0x3ba43bc87730e22 0x117c3c1477386d2 0x9d4365849f0b8a 0x1dc509819b0d1e)))) (q (q (q (w 0x5fc18589f50ee6 0x15f4438841d1b4e 0xd440c28cc11666 0x154457e869d0d36) (w 0x6a404447738c4a 0x375c6b98a071712 0x1de64c18e4f0bce 0x15443bc877310d5)) (q (w 0x28941a88b33030e 0x1eba3b9c3571666 0x2ec451d477989b6 0x1de42bd85770c7e) (w 0x189432587730d6e 0x6ea3b9cafd0aa2 0x1de610d821d003e 0x1a6c34e86411b16))) (q (q (w 0x1dcc35c82d905be 0x29042be477395fa 0x36fc044821e8f07 0x1dc77447af8376) (w 0x165c56b4b33883a 0x28ec609819b0c42 0x3d2432383ed1a86 0x1a6c2ed8c4d1282)) (q (w 0x1ae43714b639e2a 0xd5432286410ae6 0x2e26104820d06a2 0x2e2476b8d4d1f7d) (w 0x2d8c0dd801f043a 0xb647df4c139bae 0x86c5c4819b03ee 0x2e266eb8c131b7e))))) (q (q (q (q (w 0x304e223863d15e5 0x119417b870f1569 0x219c436884d1db2 0x1adc609857d0a2a) (w 0x312e0ec86250dc6 0x339e37085710d89 0x344e2208f292079 0x312c645cc8b0d95)) (q (w 0xcdc13b8ce71a26 0xd5c185817f030a 0x2d8c2ca8f1506a2 0x192c3b98b8903e2) (w 0x27fc6ad4c4b8c4a 0x6ec65689f51d56 0x5fc10d821d003e 0x16546a683571896))) (q (q (w 0x192c3b98b8916c6 0x3a1c10e49f58c4a 0x79c3208c4b8436 0x2d8c5c489f50c42) (w 0x38524fac6250c96 0xdb43824b6384ee 0xe1c82d876510e2 0x37425984b70972)) (q (w 0x219434e82cf053a 0x17c03080c70466 0x30c0a482f5142e 0x1c74388896b0296) (w 0xc6455a878f0f16 0x219c2328ed90a46 0x21b440d884d106a 0x61c0c2817f02ba)))) (q (q (q (w 0x394a02fc7730c4a 0x3a14076819b064e 0x241c72f829d11e6 0x27d434e82cf0ec6) (w 0x614312864b00be 0x30e373887480c3 0xb92063c1f10521 0xa8c6c6414984e6)) (q (w 0x1b121b6c3470297 0x165a38ec2c91b76 0x248410d8d2f03ce 0x1dce7b585828ec7) (w 0x1b2436285e50e6d 0x1e2e28a8dea8e6f 0x3b23c7c21302b1 0x1d7a483c003000e))) (q (q (w 0x2e2a055c4810156 0x12060d785df05a2 0x175a4fac6211281 0x25242b041c98392) (w 0x175e37784c31026 0x2e9a5c4c8e30231 0x1b7c3ea875b0ff6 0x2d1a5c5c6eb0626)) (q (w 0x25f451c4d13874a 0x35460038e1e9a7b 0x1b40a981070149 0x357e3ad86de9aa7) (w 0x161201ec39f0079 0x19226b8c183151e 0x13442b1464987c6 0xe5c1c88a6a89a3)))))) (q (q (q (q (q (w 0x36ae747860c872f 0x38c26d6c07d1f81 0xa3474b4dbb9f7a 0xff26e3cdbf1b7b) (w 0x2e44ee47718ee2 0xc2c3c54dcb8272 0x1a74169829c8f17 0x37660da8d2c9b9f)) (q (w 0x290a6fcc02713a9 0x11945004dfb8cf6 0x1b84163829c9c2b 0x38fe09c85569c3f) (w 0x15446ad8b93018d 0x25747ee4e698aa6 0x1b840dc8ac69cd7 0x19142ca8c12958f))) (q (q (w 0x154c2a889410c82 0xd8c2dd8d329ce7 0x2f3c7f44d338dc2 0x3a2e23284f69d0f) (w 0xf3a747c20f0149 0x1a7455e4ea587ca 0x29b4104819a9d4f 0x386a754c6c504de)) (q (w 0x386e0fb8003010a 0x2f82765c11b09e5 0xbf47574ed19a72 0x3b7616d86ca9dab) (w 0x1532775c393161d 0x283421a4ef18f1a 0x376221ac6750ce2 0x7fc17b4a0d86c6)))) (q (q (q (w 0x98c25741ff840e 0x98e11d898c840f 0x66a257c69b16c9 0x1194279498d9a96) (w 0x2e5e3ea8b9696cb 0x1cc26a5c465096d 0x357c1a34ef588ca 0x181c1f18af29dfb)) (q (w 0x19543ed880e9e23 0x3cb61698f889e53 0x16ea79ac1f1139d 0x1f2279dcad7071e) (w 0x16127a4c63b0faa 0x294019810d18da 0x24d473e4f4b80d6 0x3dae3c288129ecf))) (q (q (w 0x24aa7b7c22f0c71 0x24ae4088b97138e 0x21aa3d8c5230f61 0x40ac6da4f818aa6) (w 0x39a402a8e9b1426 0x154c2c88c611932 0x87a6dac1f10aa2 0x148c58f4e698e2e)) (q (w 0x3a6e0f3821c963f 0x3e360ce85870b79 0x12da7b5cf6b096d 0x34f436b4f938f0a) (w 0x1b8474c8fda9f2f 0xa343644e99849e 0x3e7637085e1171a 0x19c266eccdd1471))))) (q (q (q (q (w 0x3e9e370827704d2 0x2227dfc1e7203d 0x3f4e4df81a71b7e 0x11aa7eac17f1435) (w 0x2fc4364446b8656 0x11143224fdb853e 0x346c6b283569fbb 0x338c79a4d6583e2)) (q (w 0xf1473b4fef8676 0x20401780a29ff3 0x292652488109fff 0x40662b48fe7151d) (w 0x3dca7f3c53f1fcd 0x158a80fcdcd18da 0x24c80750258a36 0x1b422580a4a01f))) (q (q (w 0x409e06481528897 0x21d4436895b10e5 0x2134435886710de 0x1ede13787b692b7) (w 0x40de0f183291a35 0x1b22822c02106f5 0x34720a4c6c10292 0x1efc408504d9f76)) (q (w 0x18543738f96a0a7 0x2f428284769f2f 0x40ac1828677161a 0x84472250558492) (w 0x416e6608926a0af 0x168c82fc7ad1021 0x10641dd8cb8a0c3 0x9621ddc439082e)))) (q (q (q (w 0x10cc2b24cb9817e 0x20de26e8836a0c7 0x3ef2833c4290acd 0x297c1b0506f836e) (w 0x3de40c38a730526 0x4176117905ca0e7 0x87c32384090b7d 0x1d3c20386468813)) (q (w 0x17560e385d4880f 0x87c2df838f2089 0x1d3e2ef81ab1b82 0x3be63208ef913b1) (w 0x1fa280fc179203d 0x1ddc40950458faa 0x18a45428bb0a0f3 0x29261d68a48a0f7))) (q (q (w 0xc1433b85cf09fd 0xc0c0f8859289ff 0x41fe28d87e0a0fb 0x22277ccfa11df1) (w 0x21e27d0c21d1aa2 0xb5c1a850818dca 0x420e062887a85af 0x21dc23283ad09ed)) (q (w 0x4216435886d10e6 0x3baa843cd3d0db5 0x15fa775c6e106b6 0xf945a150899482) (w 0x104a5a1c6e1100a 0x1804402508b87ca 0x180637085930c8a 0x423625d84c10ec9)))))))) (q (q (q (q (q (q (q (w 0x2a4a3d0d0790f41 0x10843b24a938fd2 0x30e443f4421884a 0x159c4bd8c38a11f) (w 0x374c4a3497b898a 0x1ba429587e0a123 0x42561178808a127 0xda464acc951025)) (q (w 0x42661899086a12f 0x224a84dc67b1555 0xd241a382230452 0x10641c88c189127) (w 0x164464c4391882e 0x142c6d0850ca13b 0xc8419187009b43 0x5c0848036a13f))) (q (q (w 0x170420c81cb012a 0xdc42c186c90746 0x154c34d84db0bc2 0x25ce35189728213) (w 0x3d7e6c790371ebd 0x315a850c2d10335 0x338c51c4c4f989e 0x20c1c88f36a147)) (q (w 0x110c2c085530886 0x148c42e50a58aa6 0x17fe82985fea14f 0x21a2829cc3b10d9) (w 0x3f5a854cce3172e 0x2c1c2864fd78d36 0x1b8432e865b060a 0x27bc851465b8d32)))) (q (q (q (w 0x19ec32a465d8caa 0x1a7434d8778960f 0x42b60f18778a157 0x16fa53ac23b14e9) (w 0x1b9c409437586ea 0x38067278e00a15f 0x38040cb81a71ebd 0x1a7c69a4e01a06e)) (q (w 0x1b5c24486869a6b 0x1f543fd83132132 0x29e05387048d0f 0x28d205dc0bb1f9d) (w 0xe7e0878113073e 0x25608a80950225 0x1052324c0550c91 0x413c0cd4a358c0a))) (q (q (w 0x313e34e8c4e9ebf 0x36fa3e9c7d310dd 0x16247944fcf852a 0x42c621487ce9e53) (w 0xa3e1478fa511b5 0x341643a8d051035 0x230a859c16f10dd 0x2d8443a49b39366)) (q (w 0x314285ac87310d6 0x1f5c569428f851e 0x21b443a884d0a46 0x2c940be8f9a95a7) (w 0x1f5c31b4b2598da 0xda46a54f9b90ea 0xfa61f48de2a16f 0x3b26f1c1ef0435))))) (q (q (q (q (w 0x47c45d50b9979e 0x47e32b8465117e 0xa3a23dc48f08f5 0x7d46d5428f9f9e) (w 0x1f4e3e988748caf 0x11ee618847b0d89 0x21ba1e1c3c30c19 0x342444e48bf9b62)) (q (w 0x208c41388c69863 0x57404e8de6904f 0x36ae34e89909a13 0x21dc43889b10cb9) (w 0xc032906c8cbb 0xb4c2f38c4e9f9f 0x1b1408784e4a0db 0x63422a8e95136a))) (q (q (w 0x197274ac28f0d3a 0x111c51d86c50cf2 0x1e6c2f286451d2a 0x2d3449d8c4f1f56) (w 0x268c0da828d1306 0x7bc7cc8de3188a 0x93c119869d20da 0xc1478241049a)) (q (w 0x6d4572479b9376 0x311434e8dbf1b8e 0x904127869d03de 0x3c023cdc79b051e) (w 0x130c3d34c459cae 0x1fb637787ec989f 0x29a433684f914f5 0xb2c6c744f98dc2)))) (q (q (q (w 0x378e0cd8dc7834e 0xd5a72bcb1b0335 0x3a560b1815d059a 0x32f474a8a1b1cad) (w 0x91470f4a1b82ba 0x3e8e33d8fa29f57 0x313a836c1b51c91 0x286c28d8879132a)) (q (w 0x57458d8e949437 0x265443c8c4f1d2b 0x14441af83d0989f 0xa8421a80b5126a) (w 0x42ee370847304a2 0x159c20e86451045 0x171435a88eb0f32 0xa8c0408021134a))) (q (q (w 0x1d8a3ccc1b51b1e 0x2247dc8d4f2176 0x3bb428a87990012 0x79c3708d8f1b7e) (w 0x1e660da821f0436 0x19142c38b0b1179 0x15542058f51202a 0x87c7768e950f32)) (q (w 0x40d410d81e703b2 0x6d43708d8f059a 0x188c78685108f33 0x354449c80550746) (w 0xde0448459006e 0x23da22cc99310e9 0x272c1a882a3111a 0x19c433c8459074a)))))) (q (q (q (q (q (w 0x2154004825108e6 0x139c01b8fb900fa 0x145474a86e1206a 0x41442f6859500ee) (w 0x86c0d983811b8e 0x313c3cc859303ce 0x22201bc99510f2 0xd440c082111272)) (q (w 0x6cc01b82cd06ae 0x1e642c981e70436 0xde4ca8879189e 0x11664de88231205) (w 0xd440c082110986 0x3a546e382cd06ae 0x17b64ca845889cf 0x35bc6a0849108f1))) (q (q (w 0xd441aa828d0316 0x15428885ed0422 0x1b840038dbf1aa2 0x145474a81991b8e) (w 0x17b64ca887909ce 0x2240d989ab08b1 0x40d474a8dc70bda 0x313c3cc803709ce)) (q (w 0x204a01bc99510f2 0x19144464459932a 0x8443f084e7883a 0x243c426852b0dd2) (w 0x4541d08ba28bdb 0x2e144da82950972 0x164c33c86891ff6 0x19144e58e1915ca)))) (q (q (q (w 0x102c20789c90316 0x1ba42f685550106 0x284c74a821b036a 0x3e9418582090422) (w 0xb3c5df890f06ae 0x188e0ca81990dc2 0xd446a785550bd9 0x205a2f6ce95121e)) (q (w 0x1e664ca89c91f72 0x87c10e820d1c25 0x40d42b380371046 0x26542f682cd0f32) (w 0x286c62784591292 0x35da01bc6231d2a 0x313c71780371f72 0xde43786231436))) (q (q (w 0x19140818e4d0aad 0x1b845718b051006 0x9a46ff4459806e 0x17b616286e1053a) (w 0x130c311d0972001 0x21bc43c8a1b132a 0x1e662f680dd10e2 0x11642ab863d013d)) (q (w 0x188a04fc6e115c6 0x1d404f84ed0dd2 0x13940c5890706be 0x179425c8103007a) (w 0x1e643db8ae3160a 0x65c437803710e2 0xcc47d285ed01ba 0xd4413b86e11f2a))))) (q (q (q (q (w 0xd5c1628d8d058a 0xdc6f1403d858a 0x13641724037807a 0x3e0c3448b171e46) (w 0x2a1a01ec1950332 0x10b41ff40759e86 0x72c4f0819a813f 0x1a2c3398be68207)) (q (w 0x315a198c2c9048a 0x34ba22cc2d509be 0xd5a1b7c1b506de 0x38c25a44e5830e) (w 0xd42311c4c50bdb 0x87472781e31a9a 0x22542d986008ce7 0xd7c5e283bd086e))) (q (q (w 0x28ec36445b386b6 0x15c4d3859a8f33 0x1b8434e80388b37 0x397a411c6e3102f) (w 0xa7c14e8983034e 0x208c628850890ab 0xb147ca8352912b 0x1a744ca881691ef)) (q (w 0x264e4ca8038921f 0x269601c86e51169 0x2692455c8ab1045 0x22ac44a835700be) (w 0xb3c4d2405f9046 0x38b44d6405f80be 0x265416282cb0336 0x1b8a165c2cf0072)))) (q (q (q (w 0xe4c7024823921e 0x380c2f8835d138a 0x11043228eab0c3e 0x22ac62887fc9157) (w 0x8444f9819b04ee 0x208c220817f0c8a 0xb2c1a883571b1a 0xda02fc89500be)) (q (w 0x17e02f88239f02 0x205e34e8997102d 0x17c40b8e010dc5 0xa3c622829a902f) (w 0x1a74167898310aa 0x2256284803890ab 0x205c7c0805f10aa 0x22ae147829e902f))) (q (q (w 0x243e02f8e010e51 0x264c4cbc85500bd 0x17a483d8c54935b 0x265c4d28eab207a) (w 0x2d544d6817f030a 0x393c50f819b102e 0x17c4c18351064e 0x205c16589a49307)) (q (w 0x17c14b8983132e 0x12c202fc90f1046 0x412a14bc36308be 0x1f3c75a42cb803e) (w 0x296c1048102902f 0x21b458f884c8207 0xd1c43448238ea6 0x2fea411cce31046))))))) (q (q (q (q (q (q (w 0x1a8414e82a10206 0x3ca44524103849e 0x229667188a1113e 0x158a487c1b71719) (w 0x22ac14d49838986 0x1a6c6db48ab8d3a 0x6b416988aa932f 0x26960b28868835b)) (q (w 0x3c6a4d6c35f17ad 0x1a6c4af49b581d6 0x1860308ce292bf 0x3442084c43b0211) (w 0x1ba45dd49f383d6 0x29c61638a709437 0x418a585c6eb17b1 0x1ba48124b178de6))) (q (q (w 0x2eee0be8fe6970b 0xcc25ebc3991dd5 0x1bcc83343318d32 0x237e37288de97b3) (w 0x2ec2121c6ef0485 0x15544824bb187e2 0x1c7634e871c920b 0x372a622c6e51bf5)) (q (w 0x1b8482a4c4f800e 0x353e0c190a49a83 0x396a378c6f11f65 0x1a741ce4db7a0ae) (w 0x372e0ca8fce873b 0x34fa5a0cb411009 0x78c5f24d3f85be 0xdbe351836e97cb)))) (q (q (q (w 0x2dfa2cdc0510b35 0x1ba45544b7f8dce 0x301e3728c069553 0x354a1b6c6f506d9) (w 0x40427f46f582ea 0x13fe3798b808203 0x18ca23ac6e508e9 0x65467e46338dee)) (q (w 0x2b160ba8ac48def 0x195a5c0c69d1fb5 0x1bb47854657972a 0x1aa637786a8972b) (w 0xaa3e3c6e50f8d 0x338c1a4402b82be 0x1a9c121415f8676 0x33f60ca8d3e8487))) (q (q (w 0x426a376c6ed16e1 0x1bac84c46e58dca 0x16ce37085b296e3 0x30f22cdc0030b35) (w 0x110460946f38de6 0x2b1609a8ac49827 0x3d2a61ec55120e5 0x1a9c3e34d3f82ea)) (q (w 0x31562a98c548f8f 0x12da470c3a511c1 0x176c6044d5386c6 0x2a1c01e891c9813) (w 0x844314403d9282 0x19dc32d8674923b 0x37ee0438ef28cb7 0x2ae2700c4c30fd9))))) (q (q (q (q (w 0x38044374ab98276 0x282650488649c03 0x21bc1a3894b1305 0x30dc20b4e0390d2) (w 0xc5c66748e591ca 0x30de0bf857e862f 0x26f24c9c0371325 0x420401c4ccf841a)) (q (w 0x38664c985511c0b 0x421a506ca0d10e1 0x378c2918dff0616 0x420432286130c42) (w 0x5fc4268e1910da 0x427a6f1c9930ae6 0x244c36d86f90582 0x119c2e286130246))) (q (q (w 0x191c322854d16f6 0x25f44a687850b96 0x204440985230f12 0x5fc42690811472) (w 0x20d443c84cb0ae6 0x21cc1d683f7030a 0x264c70c886d1bc6 0x38a2160ce0500be)) (q (w 0x161c0cd821b103a 0x363472e81b5058a 0x21b451c87bb10ea 0xe46e3805f1c32) (w 0x3ebc4d740398a12 0xe44388e6320ea 0x21d4408894d0f5a 0x21e471282c10a12)))) (q (q (q (w 0x264c2ac805f07ee 0x152c83283fe8073 0xb1601c88028583 0xb142a5ca1306a9) (w 0x26ba162c0770072 0x21e443a88711cc6 0x200e26586ec8a9b 0x13d25bdc54b0a9d)) (q (w 0xe441947718ee2 0x371e01c8b5e9067 0x378e4368fa310f1 0xe47338dc716b5) (w 0x371e83a88b896b7 0x32f44c98fd51cad 0x1ec44264dff8072 0x3816284886d10ce))) (q (q (w 0x20964128dc71179 0x217c40c907510b5 0x20cc3708e049033 0x216e6ff8e1916b6) (w 0x21d41fb8e63013d 0x207c327882e813f 0x25344128819013e 0x20443a3878912fa)) (q (w 0x39240cd409f9472 0x27c3f881b511ee 0x17c65e8dff10b6 0x2d6c16280391c32) (w 0x27e41985090dc2 0x11d43e3861520ed 0xc2c2ca8bb91f7e 0x28e44be87890e8e)))))) (q (q (q (q (q (w 0xd6c54c42c58a12 0x164c4e58649079e 0xa3443a82c51ade 0x152c10d807d036a) (w 0x83c15182cd0412 0x13946ff8a51066e 0x1b8402f83f706aa 0x38645ad88331326)) (q (w 0xe601c809f197a 0x225204fc9cb066d 0x314401cc8330072 0xe41678356858b) (w 0x30c84b8870859b 0x21b223ac4b900be 0x198c6d0884d0f62 0xa7c7c38ae304a2))) (q (q (w 0x15c423a80dd053a 0x30c34e82cf0aee 0x11d6166817f0072 0x21c2284cd3d0db1) (w 0x20440ce87ad1c1a 0x17c0618dc30e3a 0xe41678c570b8a 0x3b4748821e8aef)) (q (w 0x674479829f04a2 0xda440887ad0b4a 0x267c34e82cf00be 0x30c2bb88710072) (w 0xb3c23a8c570b8a 0x3632076c8670072 0x3b60768039059e 0xe223ac1b51155)))) (q (q (q (w 0x3b6076857790aa 0x3b401bc0370589 0x240c849906a81db 0x198e83c9074858b) (w 0x30223e3d0790581 0x1a2458247f19f76 0x844322857b14aa 0xdc7a7825b0336)) (q (w 0x3b41ab857706a2 0x1c7038039059e 0xfdc2728fd30112 0x3a4401b899f00be) (w 0x87401c82cf0d3a 0x17e01c8bbf0412 0x3b45d1857b0c8d 0x15de01c8037059a))) (q (q (w 0x15dc2f38b630335 0x2efc01b82cd01da 0x17c01c82cf0d3a 0xe61f183cc806f) (w 0x230c46489b320c1 0x1c85c873680bf 0x27bc08f89a881db 0x146c41f411f99ba)) (q (w 0xb362b38565098a 0x21bc4ca84d110f1 0xf362438878859f 0x121e6ad89ff140d) (w 0x35ba268cd931b71 0x79c6db909d1dca 0x1644268819b1cba 0x1914707860c89a3))))) (q (q (q (q (w 0x15de31081e71276 0x19122bdc62b15e5 0x240239bc61f1e22 0x21ba40cc15d02aa) (w 0xf3641a886d079a 0x207e64c89fb060d 0x5140a0804b02b5 0x20be80b81548097)) (q (w 0x20ce41c82bf112d 0x23fa41cc1771635 0x79c84e48558566 0x217e0f3877890b7) (w 0x27ec0a248958336 0x23264b68c989187 0x12c40c48f383ce 0x1440a2481982ba))) (q (q (w 0xf5247bc5cf00a3 0x1c04443d580aa 0x265606c8993800a 0x78c110499f905e) (w 0x22fc3f049a980ee 0x2c16374886e95c7 0x21b445f874d0e91 0x5740ab88628e9b)) (q (w 0x24ae117892a96b7 0x21e25b1ca0910f1 0x2d2a5d1c8711cea 0x41145d14bb99db2) (w 0x206c15988f4977f 0x219443c883510ea 0x1a5a47ac86f10e2 0x164444a4495892a)))) (q (q (q (w 0x2c6e0ae8b1a9813 0x139a64cc2af1615 0xa8c77e4cbd8c26 0x21d4117881a9b43) (w 0x312a6e1c8691b73 0x371e32286470c06 0x31f2571cae310dd 0x125a6ffc11b0616)) (q (w 0x37746ca4497831a 0x26126cac1950b26 0x261612483271962 0x377600d8017043d) (w 0x2146189831f10a1 0x12c2025c04b02a9 0x36ec1104e0586d2 0x143c67285129b77))) (q (q (w 0x1b7464e843c99cb 0x332c0f98dba9c0f 0x334c75081b501d2 0x181c6c586109c1b) (w 0x2dbe5b785849c33 0x165432c823312e5 0x22712c64b0b0e 0x1b841638a711246)) (q (w 0x38b681988b09c53 0x311e24988e3188d 0x395e45184291131 0x397e2c88ac91c31) (w 0x399e0ae8c9b1bcd 0x39d63458acf0c1d 0x2a0274ac5c51f21 0x400a1edc3fb07b6))))))))) (q (q (q (q (q (q (q (q (w 0x398c2584ee58d32 0x227c84b88989dd7 0x8143804f0b99c6 0xd1c0e286db18d6) (w 0x7ec39943498692 0x7ee17a82f30086 0x1c0641a82bf10f1 0x1b72101c3890405)) (q (w 0x4dc4a143899cce 0xbec69d810e98d7 0x398a733c0b70162 0x1ddc2c384011a5e) (w 0x1dc10b88130bfe 0x244a786c1d910d6 0x149c2ad8c151e06 0x25f43a88deb068a))) (q (q (w 0x428c3ea86850d06 0x21a467188731f2e 0x24a410d4f0390ea 0x74c43c8d731e06) (w 0x65415182e30396 0x399c1ef4f1b85da 0x281c0408d7d145a 0x3ca60ae8c9b0062)) (q (w 0x370443c8b631e05 0x403c84b887112be 0x3744da8bf10972 0xc478d8e3b0232) (w 0x4bc003886f19c6 0x57464d88630192 0x1bb25f8c08310d6 0x21c443a887916c6)))) (q (q (q (w 0xfbc0d58ef9179e 0x27410f8dd30972 0x2fc408c89bf0146 0x218c0188d7d0192) (w 0x21bc1858f1b1e52 0x1f3a6e0c15d1936 0xd043228875111a 0x57464d886917e2)) (q (w 0x24041887310de 0x172a5f8c08100fa 0x2fc278dc86d08ca 0x5540a88a850126) (w 0x1f451680090192 0x218c43781950102 0x2a16722815d1936 0x3240e58b8902a9))) (q (q (w 0x28c6be821f025e 0x37045428b898062 0x2a160ae8c9b10c6 0xc40ca8b891aad) (w 0x4425c4cd7d000e 0x4bc0648e532032 0x3a7c78d4bf19e72 0x4626abc8770aa2)) (q (w 0x137c1718a570936 0x14545208abb10f2 0x21dc6ab8f63106e 0x24d252bc84d0062) (w 0x44408784d709be 0x327c6588e53015e 0x20c426831f14ae 0xc47228b8917e2))))) (q (q (q (q (w 0x35f464d886919c6 0x72c786821e94af 0x40644398119075a 0x1b84435886d07be) (w 0x31ac09780c90612 0xce47338f391942 0x338c018819514ae 0x2a146bd8d7d1936)) (q (w 0xab482d4a5782ba 0xc14705823310ca 0x21a46718007106a 0x5741aa8901025e) (w 0x7645244a85800a 0x42cc19581629713 0x30f44364bf190de 0x21dc6f585150a46))) (q (q (w 0x3e5c51c89ed12fa 0x30f643a908110e6 0x35cc61e89291a75 0x66c16f81cb03a6) (w 0xcac19484e5109a 0x30f618582ed064e 0xab41ef870b101d 0x86c432895d033a)) (q (w 0x281c4948a1f0102 0x3304144470b85da 0x2194156880f12a2 0x21a4805819d034e) (w 0x287e41a8c3d19c6 0x161c43a881d10d9 0x21cc4cb8dd718d6 0x10d414b85c09943)))) (q (q (q (w 0x21dc33c85c50d3e 0x132c6228a431226 0x1f543f488130f0a 0x328443c82bf10f2) (w 0x14c214bca390f76 0x390c26984cd07c2 0x26c4514874b0bf6 0x425a21ac87310ee)) (q (w 0x2f94266ccc10996 0x76441a82bf086a 0x1f5c524886c886b 0x10d443c8dd718d6) (w 0x25f414b88710b26 0x20c4358a390f76 0x86c10f81d905f6 0x1c2c4398a1f1afa))) (q (q (w 0x24040b0832d2016 0x156461e8ce310d2 0x20d40ae830b17e2 0x3dd42278b2482c3) (w 0x346c4fe886a852f 0x28e43dd82970aa6 0x21b46be8a371362 0x21cc1aa8c6b19c6)) (q (w 0x1bb221ac59310e2 0xacc144887501f2 0x6cc051886508a6 0x2040ae819d0036) (w 0x21e44078951043e 0x2a1400484350102 0x2e4c1aa8ce32166 0x21c40b0883502ba)))))) (q (q (q (q (q (w 0x26e45428008886b 0x39140b084351242 0xd54480443582c2 0x5860ae8161086a) (w 0x10d664d8e4f06a9 0x396c43b8e7d1811 0x1a5c43c88731576 0x148c26b84df0f9a)) (q (w 0x2d4057886d012a 0x35f408d8139017a 0x3f04041887510d6 0x137c43c45318336) (w 0x2dc0588abb012a 0x3604615830910ee 0x3f046be81e30a62 0x385c43945318336))) (q (q (w 0x3a7c75289cb1472 0x4342c185850aa2 0xc22086c30b1d1e 0x4444da896f016e) (w 0x361c04b84d7019a 0x3cbc43a8531021a 0x35f47e080050106 0xc2c21a8ce31372)) (q (w 0x4360cd821103c6 0x2132298cd3d1bd5 0x58421a8863021a 0x20dc60c410d82ba) (w 0x154c0168f371ec6 0x3cbc4c587d68e17 0x28e44be86db0c26 0x20dc28a8a411d4a)))) (q (q (q (w 0x172a4fec9b91ec6 0x2c7c22f811b07be 0x28e455d88770ce2 0x3a7c792886d10f2) (w 0xc2c4fe86e10aa2 0x1c2e21a8ce30e16 0x1c2a4fec3e90141 0x434134827704de)) (q (w 0x58421a8863109a 0x3f044fe410d82ba 0x9a6221802d0106 0xfa4037806507a1) (w 0x242a88e6c80cb 0xcc03e83d51482 0x39147ff80a50142 0x290426b87b28067))) (q (q (w 0xcc2278d870072 0xce722826900ca 0xe622785512111 0xe443685230a61) (w 0x114c26b8875063e 0x10d44348ce31b0e 0x421a032ce4510e6 0x21d4037cf2f0c26)) (q (w 0x21cc18f85230a62 0x21a46718e4510da 0x26e40044269886a 0x3ffc13485511a56) (w 0x2134086803300ca 0x5740b0843510c6 0x5840cb8a568067 0x20dc520858080cb))))) (q (q (q (q (w 0x135c01c410d8aa2 0x3d8a01cc10d1b0e 0xca134c5151d3e 0x1574437403380ca) (w 0x137c3e78deb04ef 0xa1c5b18343067e 0x25446f2810f01ba 0x28e4407802f12fa)) (q (w 0x91c13388650012 0x338c0ae82330482 0x2b62087c0d110d2 0x26c41d28871185e) (w 0x1eec43585fb0bfa 0x21cc2cb8a391492 0x2e542338f648483 0x3c0c5008341063a))) (q (q (w 0x129c43788bf1412 0xecc51b802d10f2 0x17ec2fe8587074a 0x1eec4e387e910d6) (w 0x28e440887d51492 0x58421a886919c6 0x21d412e887302ba 0x1948058e450fae)) (q (w 0x904005886d0066 0x4dc097886d0012 0xc0c18281d90236 0x338c43a87d7021e) (w 0x3914439815d086a 0xcc032900b1726 0x11143a6410f82c2 0x4dc4ae8fff08a6)))) (q (q (q (w 0x90621a8ce30236 0x1b41238e89073d 0x54418289e102aa 0x574068810f0482) (w 0x402c5c98e4502c2 0x402c69080650066 0x2dfa032c03300ca 0xbc601410f8cf2)) (q (w 0x133441a41618102 0xc7648587828483 0x42021e8cdb91011 0x240454143d58c4a) (w 0x428a1f4c869109a 0x145443a837d12fa 0x13364348c6d109a 0x14c601b8eb500ea))) (q (q (w 0x18962ed8c4717a5 0x137c4808d5f06d9 0xdc434831f19c6 0x189443a8c6d109a) (w 0x2af4480470b8a62 0x1d4436c836d0cf2 0x1a8c85187d512fa 0xdc434831f19c6)) (q (w 0x189443a870b109a 0x14c663685150a62 0x1c2e434831f1575 0x21e4426874d806e) (w 0x184c79781648f07 0x25f43a886db068e 0x1ece67190a30faa 0x13344268869063e))))))) (q (q (q (q (q (q (w 0x14c43c188771d6a 0x52c01b851518da 0x1b6433c8f228a63 0x1ecc4be82a316c6) (w 0x1bac18f84cd2146 0x31b442685150676 0x1282375ceb50a62 0x1b8c2b6856b16be)) (q (w 0x1fec3c485f68f07 0x3b643ea8a391772 0xf543c188670632 0x2134520886d0a2a) (w 0x11475a864b18da 0x1bae37588690d3e 0x264443588fd0b95 0x2dfc51c86790f76))) (q (q (w 0x1a7c37588750dce 0x21b428a8eb5008a 0x2e2443546eb9482 0x21a41a889911da2) (w 0x37ac1be88670616 0x1c443c4869b0c9e 0x1b7c51c89ed0ff6 0x21cc3eb8b7f0faa)) (q (w 0x2134520886d0a2a 0x14c4375887718da 0x285a3c1c8750dce 0xc6476c8ab50e1e) (w 0x1ece11d87f68e1f 0x1fec4ac8ecb07bd 0xc2c6bc47f78e96 0x1fde23288670fee)))) (q (q (q (w 0x1fec2798dff0e95 0x378c3ef880b0f1a 0x219c23287f70466 0x145476088790f66) (w 0x31b44268a4110da 0x14c4375887710ca 0x2d1c2c38b7689e7 0xc2c30986571d4a)) (q (w 0x21e44f68abb0dca 0x193c43389ef0a2a 0x1fec43b8a390f12 0x1c44520886d0faa) (w 0x21d437384f30dbe 0x1e0c636884d0dd6 0x2cec2b6835489e7 0x2134185831f10d2))) (q (q (w 0xe944c5465798da 0x1e24327886709e2 0x1c44520886d1472 0x21dc636884d0dbe) (w 0x13cc32b86db0c26 0x1bac3c187d50ff6 0x119428a88750dce 0x1bac43b8a4110da)) (q (w 0x145455d887689e7 0x13cc375862510f2 0xacc4ce88348caf 0x21e443282a316c6) (w 0x171430989e48f07 0x29923efc6470c8a 0x15e43ef47f788ca 0xc7c43483550fbf))))) (q (q (q (q (w 0x27b43c186570616 0x13cc31288792102 0x145429886eb10ee 0x1f7a279cc6d109a) (w 0x27b484088790a2a 0xc2c55d453190ee 0x1454298887906aa 0x21dc43c88350566)) (q (w 0x24046f8453190ca 0x21d2312c84d10d2 0xacc3128531177e 0x13cc6368515106a) (w 0x21dc4f6908110f2 0x6141aa453190ca 0xc9c75d819a8c4b 0x18960c28b5f0c4a))) (q (q (w 0x1ecc43385310e16 0x2904436851510ca 0x21dc43c8c6d109a 0x213428a88790e9a) (w 0x1422298c87718da 0xc7c67185150cf2 0x195e636884d10d2 0x1bae34e82d51e49)) (q (w 0x30645d28c0d10d5 0x21b425c856911c6 0x21dc27988711482 0x1c2c6d086c48e17) (w 0x1a7432b86eb1202 0x21a418f8ce30a62 0x195e636884d006e 0x13c23a6c4b91dd5)))) (q (q (q (w 0x21cc309846515ea 0x42bc3c68deb0db6 0x21d437387d50ff6 0x1ecc18580c68f67) (w 0x193c43385150b2a 0x1fec43b90af0f1a 0x1c44520886d0faa 0x13cc43a86e70dbe)) (q (w 0x3e2a3efcc6d109a 0x17ec0ec8e150602 0x1f7c43987d71362 0x193c43387b30616) (w 0x1fec38887bb13de 0x1f5436f8a390f1a 0x145443a86e7215e 0x31b44268a4110da))) (q (q (w 0x13cc438859510ee 0x13c461f85ca8603 0x21b46608465096e 0x1e1432788670c4a) (w 0x204c3fd87110f12 0x14543ea86df1472 0x31b44268a4110da 0x1ece180865710ee)) (q (w 0x368c0cd8327018d 0x126464547df93e6 0x35343ef8a551826 0x16546368a4113e6) (w 0xc043d9853109e6 0x219c232870e8f67 0x290443685150f66 0x219443b8c6d109a)))))) (q (q (q (q (q (w 0x353454547b38cae 0x1c3c4338d6d16be 0x14543d9806108ca 0x31b44268a4110da) (w 0x195c432853110ee 0x2d1427845318602 0x172c3fd87890db6 0x251423287d51472)) (q (w 0x21dc520886d0a2a 0x338c38584f30b2a 0x14c4434831f0602 0x2cfa32bcc6d109a) (w 0x15e418f87d50ff6 0x14c467188690cae 0x31b442685150602 0x14c62b687ff0603))) (q (q (w 0x204232bc6991849 0x398c385c58717fe 0x26b457086070b8a 0xd7c1f883e50cae) (w 0x192c1ea88711482 0x1c2a1f2c4f30602 0x1b0473184f90b8a 0xf9451d89450b06)) (q (w 0x1a6432583d510e2 0xf9627985310602 0xc2c18f835510d1 0x142633c85090caf) (w 0x1684385c5871e21 0x20442e288730f5a 0x21ac73186c10f42 0x107422088e3101a)))) (q (q (q (w 0x1a64298850907ca 0x2134520886d0a2a 0xf54279887118da 0x318a1f2c3010c96) (w 0x219c18c8bb919b6 0x21cc03b83a5140e 0x10743d08ee907f6 0x195c36d4509909a)) (q (w 0x142442686450c26 0x1fec408894d1cc6 0x192c1ea886b0faa 0x21b427988710602) (w 0x142628a8c6d1482 0x110457b8f690c89 0x3572284c5090aa6 0x1b8c30082910c0a))) (q (q (w 0x318c36d88670616 0x31b44268a410a2a 0x15b4180864b07aa 0x19141f887e70c26) (w 0x34f42bc84f307ca 0x1424180864b07aa 0x21a40c282408523 0xd84433831f091a)) (q (w 0x184c1f88c630db6 0x21c4636884d0a2a 0x1fec435850910f2 0x192c1ea82910faa) (w 0x191427983e50602 0x219a148c5090af2 0xd84439831913be 0x19e424c8b7f0db2))))) (q (q (q (q (w 0x1fec636884d0a2a 0xa4443a86e70faa 0x38cc73c8dba87ab 0x24a41ef8c2b125e) (w 0x161c30743e590ce 0x14264d785a710f2 0x13d408d8ed907c9 0x154c4028b41074a)) (q (w 0x31b4520886d0a2a 0x21d427990af0f1a 0xd821f2c3010522 0x1ec443389df091a) (w 0x29c6bf448d8d42 0x100440d8421075e 0x1dc23f866307fe 0x29e4ef87f306c2))) (q (q (w 0x7fc27a804713cd 0x3b645dc88fb18c6 0x68405388670632 0x2194284819d033e) (w 0xf944358e63091a 0x2134520886d0a2a 0x42bc3c6877718da 0x1f543fd84f310e2)) (q (w 0x20443d686df0e22 0xc0414888750dce 0x48c4f440a787aa 0x1d240cf81a108ce) (w 0x1a645a1854d0b96 0xc8419188650dc6 0x13346f584f9006e 0x145405388730b26)))) (q (q (q (w 0x31b44268a4110da 0x13cc43890af0f1a 0x20443d687d50ff6 0xc0414888750dce) (w 0x1a6452340a787aa 0xc2c2638e7e833f 0x8b4434835516ba 0x18d43fd881b1b72)) (q (w 0x1b9c3ea87c90c76 0x33d42a641ff90ea 0x1ddc0ff8f3710d6 0x171c40887ad215e) (w 0x21d4373887110f2 0x10742bc88e3033e 0xc0414883d5014e 0x2d1a053c51509e6))) (q (q (w 0xfec2d083a50b0e 0x33720ffc94d0f5a 0xff2116c4650476 0x16245614291875a) (w 0x1854680432186d2 0xc1c05d83028647 0xf566c480f28177 0xf96409878d2109)) (q (w 0x2b0a210c4df1fad 0x119e45c88c106d2 0x2a4a246cd871ae1 0x67410d44cd8996) (w 0x14266b6819a89e7 0xe8c1c08b01043d 0x15b62c587308a63 0x226a2bcc6e11221)))))))) (q (q (q (q (q (q (q (w 0xd122d3c83f055a 0x3ba4821408d811a 0x1dc6e942918522 0x38b479e88288c03) (w 0x352a32bc36910c2 0x198e43688771cc6 0x21da387c021043d 0x22ea3d9c86d1dea)) (q (w 0x21a2233c4671d92 0x20fa1e8cce307a2 0x338c44d88c12076 0x1f9e73188ec8fbf) (w 0x207a3ffc87510f2 0x3dba40fc3030cc2 0x3e2c4674829885a 0x249241fc8bd11aa))) (q (q (w 0x1822107c20f0416 0x3f12467c6411b3a 0x192c5ea48d59d8a 0x23b616c8d5891c7) (w 0x23ee4a083ed150d 0x1b1239bc77d0e6d 0x240a47ec699127a 0xe5c1b0490b8986)) (q (w 0x1ddc2004397980a 0x24a634f8d309223 0x100421383a71ed5 0x2264430907907fe) (w 0x1dc04080871042 0xe9e44d800b19c6 0x2902213c92f07bd 0x12ac144493d906e)))) (q (q (q (w 0xc9c80349419226 0xc9e1938c9692b3 0xe824d6cd1309e1 0x36cc1b043a183aa) (w 0x146c2eb49af98fe 0x277e01790289373 0x55a4f2ce13043d 0x5b448149f384ea)) (q (w 0xdc434416d8856 0x122e245811093fb 0x28e250fc9ed1745 0x3e2c439411f823e) (w 0x2996438886d14af 0x21bc542c4c51069 0x2a4e3c284b29517 0x37b255acab310cd))) (q (q (w 0xb1c7f84ac3800a 0x96e350825a95c3 0xa62245c4910915 0x3c8212dc29f04b6) (w 0x2e40814af58aaa 0x1a845378f3f017a 0x78c10d4a6f849e 0x27b258fc1b31603)) (q (w 0x353c4d24b258dd6 0xdc59fc90110c6 0x154441b90889683 0x1f843188b70968b) (w 0x6dc7834b478f72 0x214477e4b5d99c2 0xd1431786d696ef 0xaf435682609713))))) (q (q (q (q (w 0x3ac5614261856e 0x2b0e29087648d5b 0x18225cac4cb1451 0x36dc71e4bbf9882) (w 0x3d342bf4bd583e2 0x1f4443a4be58b02 0x21d438688688fa3 0x1e8c33f856c97e3)) (q (w 0xebc1d6870314fa 0x15b61228f3e875f 0xd4233fc07707fd 0x74c0cd4bff9b4a) (w 0x300e1ab8a5116be 0x312a374c6e920fd 0x1f943434c09999e 0x2a9460a864d0d0f))) (q (q (w 0x1efc30a8ced0bf6 0x3e5c36f871115f2 0x305434347e58626 0x19347fb86368d0f) (w 0x33b42fd8aa50fca 0x1c4457c87bf138e 0xc4c7cb84890dbe 0x193630a8b7107ba)) (q (w 0xf74326838b1651 0x1d743e786370556 0x1b7c3ad8af9138e 0x2dc41898f970912) (w 0x76c6a3438b8c2a 0x147c23089308c9b 0x286e2618a1a88c3 0x2ca62bf8a731475)))) (q (q (q (w 0x15446e68a411ee5 0x14d44a78a409827 0x160229ac5511ec2 0x130c25a47738ee6) (w 0x1c6c101494f86d2 0x204c55490931dfa 0x332c1ef42038a56 0x177c0d584088e37)) (q (w 0x306615982888813 0x309637082db1eb1 0x7c469c891b0d85 0x10a4849491b8dc2) (w 0x17b626585ec985f 0x30f62a9818517c9 0xe462a983910b05 0xa7245bc195116d))) (q (q (w 0x233a61fc2d50d3a 0x177c72a48cf8c42 0x1842620c74f1966 0x3cea623c21d081e) (w 0x25ca63fca870bb6 0x16c1e94c8b84ce 0x3caa1bfc37f0df6 0x12743c743d38bb6)) (q (w 0x6cc0da8242992f 0x87c6fb84189943 0xacc3764cb18c8e 0x1aac77e4ccb8972) (w 0x361a355c33b19c6 0x3a451e4ccf8d12 0x28f601b81f70012 0x336e3c28e230969)))))) (q (q (q (q (q (w 0x764287878b060d 0x18543c385fb074a 0x338618c8aba8f17 0x191a676c67b1f2d) (w 0x41e46a44cf5916e 0xc4c5b48b0a9a27 0x34ae2c4881c96d3 0x1b9e37383191565)) (q (w 0x32be2c8877d195d 0x34c666f8ecf05e5 0x34f611d87410e22 0x2602494c92910ed) (w 0x2dc228cc5170a32 0x3ee43914d498c26 0x2b344374723a07e 0x20c0c54d4b90f2))) (q (q (w 0x1bbe37785669aaf 0x3dd23e9c7d310d5 0x21da6acc53d14aa 0x110420b4aff95fe) (w 0x35e633b88769abf 0x35f64368ed90e91 0x21da4f3c9e705e5 0x161c3288d819baa)) (q (w 0xb84365465188be 0x36862c885ee8d97 0x21da549c45f1525 0x6147b94b8f971e) (w 0x370625c8c389b67 0x37561aa8c032025 0x18a4527c3e7149d 0x37c658688769bdb)))) (q (q (q (w 0x35b46a68fbb0ef1 0x338c01b835706aa 0x2c126ffc0c32102 0x30c6ff806180c2) (w 0x8246a64b05a102 0x42046ffc35706aa 0x21da582cce3160a 0x18458248fd91fa)) (q (w 0x3ef2030d0810186 0x1b3439840c39bf2 0x20443df85f91262 0x21da582c061075a) (w 0x33b44514c2b9856 0x36e48544ce39142 0x382e5b18df990d2 0xe25a2c4df1689))) (q (q (w 0xe648089a502ba 0x359c2464e1390c6 0x19e40cf835b06ba 0x1fec1be86d91d6a) (w 0x2d1418f82690faa 0x137c426886910ea 0x57443189a51202 0x251c79d419f80c2)) (q (w 0x18ec1a18912891b 0x17442638425884a 0x1d443e487fb174e 0x21e4134831f0faa) (w 0x2134434887510d6 0x24044d2815d1e6e 0x67e030819f10c6 0x21b43d8803310cd))))) (q (q (q (q (w 0x361c7b1810d0dc2 0x26940ae884d014e 0x218c0cf84dd09ae 0x1092019c0611202) (w 0x1843ea87c90ba2 0xaf430d8f08821b 0x30540308345056e 0x29c7b1419f8eca)) (q (w 0x9a403744259b9a 0x218c019884d063e 0x21a403089a51202 0x1be7e08fc48067) (w 0x39f42c98f430a01 0x184c33c86450cda 0x37ac36d86d910ea 0x24c443387fb08be))) (q (q (w 0xc7c29187b10faa 0x2134435886d10e6 0x154c43486e10066 0x38da134c0610aa2) (w 0x163c2d085c50d56 0xd2436c87250cf2 0x1eac3a887fb0546 0x398c40787d51dfa)) (q (w 0x11418f852310e2 0xcc325884d10da 0x15442a988690dc2 0x11603082690bea) (w 0x92c00481f312d9 0x3df40d5859109a2 0x31642bd44d18dc2 0x152c28444d78b22)))) (q (q (q (w 0x163e0328de68a13 0x1aae0ae8bd10ab2 0x15640b1846b0db9 0x11ae2ac86ab2166) (w 0x58c355c7230db9 0x1b760b7855902ba 0x9445528d7f18c9 0x1c9601b88690466)) (q (w 0x1f46a8850300b9 0x19dc8188ffb03ca 0x2b3c59c806b0e4a 0x3d4c4338d8d0b26) (w 0xb5401b846b0dc2 0x156401b8de70dba 0xe2458d819a80bb 0x379c392c1671c0e))) (q (q (w 0x19fc10e49318ab2 0x71c3f28b5303b2 0x14943e887cf2002 0x1ddc2ae851b0a4e) (w 0x21d43eb881316e2 0x17443288730d4e 0x2f44434846b10ce 0x19fe030815d0dba)) (q (w 0x2c343378f831431 0x1de40ec8aa50466 0x19fc01e8dd70b26 0x11ac02e886910ce) (w 0x1b744988bd10dc2 0x20c2ab405d82ba 0x397c6678a4688d7 0x19fe22784530dc2))))))) (q (q (q (q (q (w 0x13c6c380591fd9 0x12a027c449079e 0x9a40f480d31426 0x3b945368f7b0336) (w 0x15bc2b586e10d12 0x1b7600385510ae6 0xc4792868f0335 0x8740f289d71dce)) (q (w 0x1f966c385730dc2 0x24c616d868f1e49 0x150a3f2c07d0fc9 0x1dc0cd8a131a3a) (w 0x1ddc20e886b0582 0x1842a985511026 0x284c105815a92db 0xb5407949d7843a))) (q (q (w 0x3b8c0888119003a 0x275c0cd4a199326 0x28660698a1913af 0x15ac2cb84af12da) (w 0x3fa4370893106ba 0x15cc2b785531b22 0x2d1450c8268968b 0x3fa437089310ad6)) (q (w 0x2f442b785531b22 0x15dc0cd4a198ae6 0x1b8449885511432 0x15bc2a98d911fd2) (w 0x21a43ae88669433 0x1ddc148886c968b 0x9544d48b539026 0x1b8453d86710b56)))) (q (q (q (w 0x1846ba85511f02 0x1b843308b2a84ab 0x19dc14a8d2c9353 0x7340748d751352) (w 0x154c3708b2106f6 0x7361cc85730ade 0x1a540e68f2d0bdd 0xe6416a86eb1432)) (q (w 0x28bc7f541cd88b2 0xa560cb826d04f2 0xe6414a8a550399 0x15cc22c86eb05aa) (w 0xf520e6ca190ade 0x75408c81170192 0x2f445f685ef008a 0x1b2452a8e930ae6))) (q (q (w 0x28640e686e10ade 0x36246ee8116852b 0x3d5222cc56f0ae6 0x2f4402284590076) (w 0x1b8474981cd0ae6 0x11662b782951866 0x9e408980190231 0xa5461984590d2a)) (q (w 0x15bc3708f251d26 0x165a14aca190ae6 0x66c76181b71c92 0x116614a82e305b6) (w 0x1ddc33bca0507f9 0xf0c10e80771026 0x1847c0855103ca 0x8ec0f188668787))))) (q (q (q (w 0x1f244a89083050a 0x8740ce87d5101e 0x66c1e18089043e 0x116403088770aa6) (w 0x171452a845707da 0x154c3708be3147e 0x2f4450c856f083a 0xb6c15181cd0ae6)) (q (w 0x87a1e1c29505c6 0x29ec2d582551326 0x15442a986e10d7a 0x1845a94255883a) (w 0x26a62a8845980ee 0x284c54acca91529 0xdec2e089a9043a 0x15ac20e835b07de))) (q (w 0x154c0cd80450ae6 0x82c54a4b218dc2 0x29fc4d4821d1426 0x15ac20e8b2106c2) (w 0x1b840cd80450ae6 0x1353 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,123624987840968476690931730),(10,103375185313602399072010312),(12,900812294585450633),(21,46524764912514075155380629188968103953),(22,123708951314577),(25,133603548954657),(26,954875282531164297),(27,1581239),(28,1013430325567782945),(30,616567590700045578469415239825),(32,827043686533867342118183862342),(34,1094498419476005020),(36,8707709978488175976587),(37,544759510679549847462585991314),(39,37389000051368593396386383260223217809),(40,981886983751221391),(46,9187573052074634256417),(47,599233709661082659456545456166),(48,129),(50,12550545441),(55,67404514350050244916592782),(58,1121529914053157089),(70,792320313167218020417454350351),(74,65288783350142316842197135),(79,8670879545684550647964),(83,15101305032),(84,6937411062853300212682058814324815),(85,28110587807869520008265734),(93,8043627195683057139855),(97,579423041812259335300235477127),(98,911196412064095052748571549750),(99,8670987648018660417692),(107,316941969902793790644325793824),(118,5050929130654160419274118334079110),(119,12215058583),(120,1058469622188753101),(127,1053944574970273850),(128,74357904041854541525115058),(129,1094477526070411414),(130,13909362977973501091862),(132,1121523315909451977),(134,36574175403863393710907425),(135,134697758580828),(143,599233709661055637859586695218),(149,2139948428184489377798),(160,119859250954395),(161,123709286916303),(164,616568497062287809880083726488),(165,15503646777),(166,66801121396443998319747208),(175,1441187618913386528),(176,6383294111765815763079),(177,85772108308513),(178,85771571175457),(179,85771571437601),(182,4722803380417313579025),(183,105563317608481),(201,222104838832168),(207,517290348698303259407778375541522428297268),(209,1751929944545746950),(214,1121499123834757255),(216,8892389117549044465872),(224,35364179619045444489150503),(228,36271648864101102483046444),(230,75263934310261463574585488),(238,13355924648406880313355),(239,2140056523923073073162),(240,94911671576630870917136428),(244,102815948316811),(246,1108013066178986104),(253,777458383419313630123598946344),(254,2250764014361141116938),(255,8620618363803362744380568476704838),(257,316941968906529977631728967706),(259,1116998272919207993),(263,1094477526070567053),(278,4722888963654446178359),(280,4132304886632550826000),(287,34456378341592113233592338),(288,6715299460350502297679),(289,8486502173637977514081),(298,22747329088685350128043825352539649679484098289808),(301,56221839838157080735432850),(303,4243124977508542398470),(304,63145794026134200302842725932959539257),(305,34758831188952601950732314),(308,8966171585845671755932),(315,123151544098849),(327,1121499123834839191),(328,12323519465980579930126),(329,73450877617735296687448270),(330,75263934310261463641694352),(331,9187491980680044454033),(348,986391133134340230),(352,100953940049995798590119950),(353,36269877760486248263516184),(354,5756068768515994812448),(357,1094477526070321287),(358,106393515591121023353356320),(359,12987624843750588809241),(363,106115490029721),(366,869297543762387097),(371,1116998273120780461),(376,4169446096402129739835),(384,133056008265928),(395,14020102020550418194477),(398,5050916747929738151449241551757512),(400,108203325485551235583762511),(401,1657386792460812368),(402,927825094242934862),(403,1094480824873951402),(408,9187573047676252905653),(420,960756330244811201601631387680),(428,222656742391880),(438,96722588789153246367678496),(439,127008761299127),(442,8560329705973458714759),(446,14020034461607198728221),(447,4746653366775988855512702708203654),(452,123156644888609),(453,2596445569032944605642687047434288),(456,8302030243050049241230),(458,1108013064030789721),(459,1058466323519627468),(462,9187591041181961060522),(463,66800678634040638034854036),(464,128102769434758),(467,69521278273027067506851862),(471,21269980662230348010795329486976073734),(474,6862837375893064073265),(475,1053957225595887754),(476,1630361895557636173),(477,69823657423518442399604878),(481,616567288099615256544378298512),(486,1117015867521171488),(488,1080969473349353504),(489,1121528814071767211),(490,12215050386),(492,4722803382066446860314),(493,6774587279018832520536411041497158),(495,129205167079578),(498,8929278093848820580378),(500,1441257444345053240),(501,16175046861),(509,1504246261309063238),(510,1504246261309063182),(511,1504246261309030414),(512,1504245711217672206),(515,9150670550679573553319),(516,1085494518957596841),(528,9187564043226247004313),(530,8892344075500691595409),(531,8966176068549947244678),(535,279803768429039432424491483185),(538,106115422748825),(540,116562259992721),(542,123155772473377),(543,4464630029828544315448),(549,8892253969423082332296),(552,132506654941329),(554,1008923428546789520),(556,1094494565815681103),(557,1103484724587069579),(558,1080987070167130256),(560,576519582283112527),(561,1121530463204868153),(563,7261716727097430491967127309467727),(565,1008928926708408463),(570,1121523313359126711),(573,75264709159085901977419922),(576,8892371075658583056529),(579,1058470171877425339),(581,7859263322892843270280),(582,614092617278932527197558784168),(586,136355885293748),(587,37222278560237887437003879249375002760),(592,1085496167889502380),(595,9150679559526753427591),(596,534854175943384603354314457224),(598,8191345281055344517259),(599,9187564043226314293448),(600,188022394601542),(601,188022394601494),(602,188022394503190),(603,188021991850006),(614,15201202598604196814873),(615,12987052816778052313120),(616,5030639291597622262496614617079942),(619,5030639293108927146996287780995244),(626,123708011643025),(627,129756197298257),(629,8302034753246746378385),(632,1558296054712647754),(633,1392679),(634,1558296054712582170),(635,1558295504352788506),(636,1099011914909606109),(638,1085496167016906918),(639,4464621029226963468367),(640,9150404786065225777184),(644,1121502422168240270),(652,1747449987975569480),(664,574473699432974590558946508936),(666,1121528813467689120),(669,121510733349021),(673,70730646931627694062010448),(674,63778184716348),(675,871584748658485019621448228896),(676,13577348635934797389872),(677,106114483224718),(678,13208985781440458899494),(679,106114416181408),(688,12987084341976316444752),(689,12987084341976316444704),(690,12987084341976316379168),(691,12987084341976047943712),(694,74357904041852891922079890),(699,1085496717443973293),(700,1004403334164324502),(701,72544220164525770350887084),(711,123158188744737),(717,999912929011916939),(723,8043645190834743615543),(727,135805324288142),(729,1112521614883938509),(731,124807925784691),(741,8634058124473125273682),(743,1108019114163789971),(746,33853797224871843798065196),(747,66526963794000),(748,891425031574052344718489616454),(758,1540297597712261145),(763,7708172342584394489531290641326106),(767,576519582752784426),(768,15637749775),(773,8670987647470515396778),(775,9187577560622870315190),(781,4169455099202062680104),(782,33853944816841031007174696),(785,1540284403572727833),(786,123708011667609),(793,36574175444400737622622240),(804,119860794843279),(806,299616854535348407794569404456),(807,940939013525417476616874319901),(808,1121494170394583091),(811,7464521014883507249714386206056519),(813,73450582456313818746601626),(814,8929278100444950724658),(817,12618662943985625579542),(821,9187573052623585460403),(825,1121502422638067854),(827,12323479003402921959438),(831,41377150576239022669746815333448450193),(835,2596445569335397615133311635980337),(840,136355885498585),(852,4464621031425986756687),(853,75263897281638387554648097),(854,9076888057641786613895),(869,9187577554574281023641),(878,41377150573763142591162543981479444619),(879,3539072),(882,66528171884636),(883,508939196841566234),(884,53332421509152),(885,1121530462734835865),(886,544997684231733304),(887,12987052816778656350240),(888,11806461178465904492561),(889,508960090113040416),(890,544759209186050273497125691537),(891,6383294109016499798150),(892,213856219643910),(893,8486502186836680622214),(894,216055242899462),(895,21269818390574420968074422795507040273),(896,136349642924089),(897,222652312666118),(898,224851335921670),(899,224853617901608),(900,455612715245090992391564951686),(901,8707921668564135297123),(902,34156102367668756306722833),(903,13356023943),(904,3547451),(905,38689611138769253854429244),(906,3514649),(907,8523413698178970861711),(909,8670811972446337450118),(910,1121515066753458342),(911,3350817),(912,216057524879400),(913,1121502420826038417),(914,1008912429067542561),(915,3187015),(916,16309272759),(917,162181455118376),(920,576524531696156754),(921,3910943954999190028298),(923,1085496717980844237),(924,11437526296992653131814),(925,3383607),(926,14020394778715856134236),(927,3187027),(928,3547447),(929,128650578813027),(930,3383611),(931,3416379),(932,12766200854575686836250),(933,1711434386572542012),(934,1540357530962214994),(935,1085494518957588649),(938,3088705),(939,13356190384976433078370),(941,3547457),(942,1441187618846343216),(943,3099395317538511470598),(944,106115288629401),(945,74357867170876144898850961),(946,224306009833544),(947,53332421574688),(949,134702725243034),(951,1094478076094775450),(952,27808651518889292021841934),(953,1085491220154286240),(954,4722776353871411855374),(955,3514703),(956,126456052400296),(957,1612416766616289350),(958,1085496717980950733),(959,129207784562827),(960,316947410253454002462004609046),(961,136354542829625),(962,3514711),(963,1630365194696540234),(964,3416411),(965,7708211985079540881192986732224610),(966,3514715),(967,71636972226331059042861204),(968,3121505),(969,222659225526348),(971,1058472371169124491),(972,9187586561774139834552),(973,1121499123834839179),(974,1108012517094383751),(976,4722848424660730249295),(979,576514084792107040),(980,1666398390298755122),(981,3449191),(982,3481959),(983,8486430115496465662086),(984,9076892529349401993245),(985,1089990965181972578),(987,1121531562716274869),(988,35738087718944),(989,3416427),(990,1121528814138687668),(991,3481963),(992,1121528812863414441),(993,16175169737),(994,33853944816845430664527916),(995,70730646931584805994356750),(997,8302034751047320739985),(998,34156102421726246828736538),(999,62129588273200),(1000,131948576833616),(1001,72543814246023676207759392),(1002,3383424),(1003,16108044397),(1004,40878446666613350935634274124046983190),(1005,3449203),(1006,9187491980683265974429),(1007,113648177610725984444514394),(1008,576514084792041504),(1009,36272091640008665385730100),(1010,75263934310261461561254027),(1011,13208904697948152930402),(1013,8855419053355559501905),(1014,36574286124867380446691360),(1015,869293695673041049),(1016,9187586566722344689848),(1017,129205166981262),(1019,38690090862214756103020569),(1020,96718788228419618752167965),(1022,9150670556728430788776),(1023,13208985781440458899554),(1025,544997684231471129),(1026,8486502187386772472008),(1027,106113610784921),(1028,576496490458251296),(1029,3383667),(1030,75264709168105747360973009),(1031,3440768),(1032,3473536),(1033,3506304),(1034,12953297049),(1035,1094501710627995696),(1036,4462669912695872074095269986320417),(1038,13355951674954057736271),(1039,606664070164329536047505957034),(1041,40878690035719742583215873113664520218),(1042,827016490278295039179135508494),(1043,1080987069696835665),(1044,111225898279994890541080593),(1046,599233709365912279163365113994),(1047,544751652587908354480348020884),(1049,9150422813657874776121),(1051,1013431975439179921),(1052,106114483200153),(1055,916148173254470455440685531186),(1057,9150670556728430928040),(1060,1108001519159402643),(1061,136354475475033),(1064,102265050898493),(1066,4722911482202137485337),(1068,16644243545),(1069,73450914551754740368515210),(1071,1058472368484491432),(1072,1035941176878358592),(1073,123158188490785),(1094,131955220553809),(1096,1035930174178779194),(1097,960738189273935717818408632337),(1098,1058472368484548776),(1106,73148646198845036336513074),(1109,1121499123901980838),(1113,133055538421915),(1115,128658498338985),(1119,15034171485),(1121,8670987648018525937810),(1124,1058470171877425322),(1127,1085496718316118186),(1128,9187491979034602627275),(1130,8228090130621636223126),(1131,522470889196363835),(1133,842273747645841542),(1135,1711434386102722589),(1136,12323339334091253866566),(1137,9187586566721338155123),(1138,8744756606617729450126),(1139,9076888057641853968553),(1140,35737349390365),(1141,3449209),(1142,1121502422638174368),(1143,12953550881),(1144,1094503917638443206),(1145,1058470171877425325),(1146,74962256289213461229142160),(1147,74357904041852892123193487),(1148,13872496542763753201752),(1149,136905372786893),(1150,75264635300050911911919730),(1151,576527280542253112),(1152,105563586494497),(1153,576514084523606048),(1154,1089991520239968395),(1155,10201784459),(1156,131951059804241),(1157,576527279267119136),(1158,4722884455657577693222),(1159,1108012517094400135),(1160,1932087675817869326),(1161,576527279736946744),(1162,544999334170386520),(1163,1058466873409683663),(1164,74962477695182193261347014),(1165,9187537022178104402101),(1166,130307833036989),(1167,1053962173196869770),(1168,15503335559),(1169,1004403884255551623),(1170,1094478076094898346),(1171,576491542320398358),(1172,1058472919313989746),(1173,316949224232465717916732751889),(1174,1020099166546597742856454406176),(1175,1094477525801844870),(1176,9187586557925043642521),(1177,1094478076094685318),(1178,136355885252793),(1179,1711434386102509621),(1180,15839617163),(1181,132506923147403),(1182,8302034753797307441297),(1183,2629947),(1184,767561514447743917806426972198),(1185,1013430323420307610),(1186,1085491219751624864),(1187,1117024664621293736),(1188,3514721),(1189,2892097),(1190,3481935),(1191,12618117938603604172822),(1192,3449143),(1193,4280058992004488953888),(1194,8965964399369407144070),(1195,8302034752697057943709),(1196,1094480824873951386),(1197,594281949282553230761127018528),(1198,102814874558598),(1199,136904701427881),(1200,1013431426891784399),(1201,15503646890),(1202,13356523701925722153039),(1203,36574249190831991095230496),(1204,52177188911508635928551162068634927163),(1205,3449175),(1206,579425459922225060627583664284),(1207,100065961238662),(1208,11610996875),(1209,127005875388566),(1210,16643792985),(1211,16644833369),(1212,1117015865104736310),(1213,316947410253449492811305132054),(1214,3416445),(1215,9187573042176412975271),(1216,213310893555784),(1217,12987084355170791555104),(1218,73753441096003036688851100),(1219,102815814008966),(1220,15772115110),(1221,129758144315579),(1222,101716906573966),(1223,1094504467595583658),(1224,16510623951),(1225,113259563843727),(1226,64080669308865220405493903),(1227,136904701657257),(1228,14630674515),(1229,1108018014988058793),(1230,123708011643033),(1231,2453370565517033076059532979362225556053688463),(1232,1013423729370775712),(1233,842272097640358027),(1234,105563586428961),(1235,127005875323022),(1236,2709856362043995815226289539028280458649583695),(1237,15906218150),(1238,856727051405647677642160955474),(1239,1094503917571219660),(1240,133056611278947),(1241,8634112177563386011744),(1242,100615582834826),(1243,66196252509633430609363084),(1244,66526963785808),(1245,13893066891),(1246,1117025214578606248),(1247,12282306702),(1248,9076640358562769608851),(1249,132505715474633),(1250,16175014089),(1251,3481969),(1252,123159933321309),(1253,129206173802669),(1254,131957301846188),(1255,96720965417136211108495392),(1256,986391134677246013),(1257,8523395675534191083655),(1258,70730351783723065270190218),(1259,66497561663363848913191054),(1260,132506856521900),(1261,1085496165473288361),(1262,70730351788228314701971594),(1263,65288156192370657376477319),(1264,102816753819802),(1265,8929264587446643253417),(1266,1117025214578221198),(1267,6368825186185023938097789209231366),(1268,1918659564040838266886),(1269,13872496542762679066649),(1270,16643956851),(1271,3416435),(1272,10200997911),(1273,66497598520821549844570252),(1274,1121528814138876077),(1275,132505379938511),(1276,3121467),(1277,129207784136843),(1278,1499200),(1279,129207784038539),(1280,576511335945879578),(1281,1666466567536140338),(1282,128657490829387),(1283,15772115086),(1284,105565331071033),(1285,16712130787),(1286,124257095696455),(1287,8191345281055680061587),(1288,132506721820814),(1289,12684992654),(1290,91269868142731),(1291,11585073225236054728730),(1292,75263934310263664342671504),(1293,1585333595797717021),(1294,8892330556458223648903),(1295,113648177664733993117818936),(1296,8302034752697594929312),(1297,1117025762320228430),(1298,1085491220020134095),(1299,12987016787981636993041),(1300,66528171720760),(1301,85772108693537),(1302,7084391982655930638369),(1303,1004403884255756423),(1304,576527276448301081),(1305,864776894657568827),(1306,71637525718743957326094478),(1307,1121529913046163637),(1308,3408000),(1309,136904298930380),(1310,5030616993865876554747850454548614),(1311,9187586567272167833812),(1312,123709890977992),(1313,13872528070710124806169),(1314,8634112159971199967296),(1315,75264709168105197135397064),(1316,4722852930459380867114),(1317,1085481872359006368),(1318,1080994216724144288),(1319,8892398120348642025670),(1320,12953493664),(1321,136355885252797),(1322,132506252378321),(1323,13651644520086704447538),(1324,5030617005654268512698271096111256),(1325,1094477526070542490),(1326,869297544030929050),(1327,1013431976714641568),(1328,8191345281056150036682),(1329,119310837670022),(1330,13651644583316340760626),(1331,1094477526070509718),(1332,1108019114164330709),(1333,1058466322915647686),(1334,1121531563521802409),(1335,1094498968896233655),(1336,1107986125795041427),(1337,8302034753246612430993),(1338,4722884429266077171738),(1339,103375628089504463544025158),(1340,1504253408134668358),(1341,9076897096180008960212),(1342,27506161805062804009533446),(1343,1108012515953549478),(1344,6774587278111916776881606179225670),(1345,1441187618644819997),(1346,10201342041),(1347,136905372786896),(1348,4464548965583463874585),(1349,15033630809),(1350,1121530463204991160),(1351,123709622419609),(1352,16174940265),(1353,235859404849174),(1355,1085495068109471917),(1356,62871522074282909435568268),(1357,1558298803491651610),(1358,100954161410918088182415374),(1359,1099011914909311159),(1360,222657614946376),(1361,109412029908202684592807978),(1362,35738087735338),(1363,1414224295265525810),(1364,53332219789341),(1365,70376529690716),(1366,8523400165387373060246),(1367,13892927633),(1368,8302034751047790174353),(1369,576493741612089370),(1370,837739903462031386),(1371,12987377111140561461345),(1372,120409074057355),(1373,66528171753532),(1374,9187586568370605449369),(1375,12987016787981905813536),(1376,1013431976714698841),(1377,1837519781365448776),(1378,8892317018168329642123),(1379,8523413698177427456135),(1380,1121523315976634537),(1381,508965587066945553),(1382,544988887132012576),(1383,1121529913046130869),(1384,8043708269824413597895),(1385,72544183234974735011741776),(1386,8966176093294126809288),(1387,9076843046387410649288),(1388,1108012517094449287),(1389,8191340768109532520602),(1390,1121530463808970968),(1391,8671005664617535496397),(1392,55315034689386229911437448),(1393,1008926171889008672),(1394,616568497431330798636186894503),(1395,1121529911972389045),(1396,544988887400448032),(1397,132506923409553),(1398,9187586568370404130969),(1399,8191340772507713495179),(1400,73752592536779443454320793),(1401,8707921672962785788108),(1402,1058466322915647623),(1403,1013431976244936864),(1404,3473521),(1405,12322934004627232383050),(1406,16510623963),(1407,15503966322),(1408,12550774950),(1409,9187586568370605424812),(1410,4243233075995502854223),(1411,1666398390298886194),(1412,1035948324778795213),(1413,1441187618846343200),(1414,1108019114164265138),(1415,70730351783723615630491846),(1416,66497229585940075653529739),(1417,224854490456104),(1418,1414234198319259698),(1419,12987016787981905428497),(1420,3099408830539973672970),(1421,106114483200033),(1422,299615645535660739432410349608),(1423,102816619536519),(1425,8892344075504718160017),(1426,9003024518502002106483),(1427,4722803382066648186909),(1428,75263934305763911932313745),(1430,616568497505077240885111349426),(1431,133606166765787),(1432,9187573055923462873301),(1433,1504317184104259663),(1434,12953321533),(1435,8929282601847568949453),(1436,1053944579668476076),(1437,16711999710),(1438,4722884455657577725994),(1439,113812339654689),(1440,113811735674913),(1441,611613110053923000891658068168),(1442,1441257446357532720),(1443,38689795628728537701638176),(1444,8966198612941531087050),(1445,576493741612023834),(1446,11409776786),(1447,27506161805062803942424582),(1448,1666466560019808338),(1450,15503966391),(1451,65288746488181016082055303),(1452,4381495706021261461097490666356870),(1453,67707963330606158870315041),(1454,9150693078025170075783),(1455,106115422855328),(1456,13577312603838975057999),(1457,136352328237113),(1458,1558308699163549722),(1459,1121531561642492021),(1460,63144820787425168969062126254463344672),(1461,4722884429816101527578),(1462,544757697290793403921059741836),(1463,4787230566592869173743951543910560),(1464,59379802447931),(1465,113652604392412726822567977),(1466,14020070494803673833564),(1467,6862891427334929711136),(1468,9150679564477508780242),(1469,106114147680398),(1470,1094504467595583690),(1471,63779258589276),(1472,75264192488111804352225446),(1473,106115557032093),(1474,1585320401255989280),(1475,103371644061172647422713878),(1476,7708107969702683785733611750654008),(1477,4464621023177971605563),(1478,1108012517094400166),(1479,71335294367430789385797746),(1480,8929066404872709161106),(1481,103366643654795),(1482,66528171458585),(1483,576496490189815840),(1484,63475173277808086433841299),(1485,8929224051753676865738),(1486,1090000317541212365),(1487,8892344075504718610592),(1488,11806461204855794393129),(1489,113648177664733993184927800),(1490,4722884453457749278799),(1492,8855495625551522644155),(1493,1657386792259428429),(1494,1657386792259280973),(1495,132506654998729),(1496,1090001416851513549),(1497,9150666050929243381857),(1498,599233709365916789913710870732),(1499,1094477526137757831),(1500,5755960661781489606698),(1501,8301958157414907936913),(1502,75263786704774878870053000),(1503,1080993118353334442),(1504,74357866968201516813566098),(1505,1121531563520761913),(1506,1085496717980852429),(1507,1121528814004502732),(1508,1121523315976560841),(1509,193520556744784),(1510,9076843046387410739406),(1511,136903761952921),(1512,136902150979737),(1513,9187568552323835470040),(1514,131957167767739),(1515,9113745542833059258569),(1516,12987016787981637378080),(1517,8966117539901095518355),(1518,12282085511),(1519,9187564043226314383566),(1520,8929070911221921120426),(1521,1121531563387527369),(1522,8302034753246746378393),(1523,1121529912375042229),(1524,616567288136508743590943850657),(1525,136905372827817),(1526,616568497431330798638334640328),(1527,16175136849),(1528,72542633208531199503630353),(1529,16175169617),(1530,1094498968963309715),(1531,1067475172176052429),(1532,8191340771957957787802),(1533,1094478076094898330),(1534,1121529911972421813),(1535,123158255853752),(1536,1121530463943196888),(1537,128106058178720),(1538,1058466323519676623),(1539,36574249231379233027620896),(1540,74962293196215706065412264),(1541,1121531559494459497),(1542,8486502192334641946826),(1543,8523395675534191575241),(1544,1089994819580321997),(1545,1085491219952566425),(1546,1842034374364004401),(1547,8043735295270669844679),(1548,11437526291493953937430),(1549,9187586567821520969938),(1550,8966117539350199099539),(1551,93702598165047054264844328),(1552,136905372598473),(1553,1121528812595175628),(1554,9187523506430144848025),(1555,900812295659192457),(1556,1117027411990945952),(1557,842266599142613106),(1558,1099011915513651410),(1559,508960089508675613),(1560,1008911880117026877),(1561,1121523315305160857),(1562,16510574799),(1563,8302034753247350628509),(1564,1540294300586934294),(1565,1540294300586934342),(1566,1013430876330533017),(1567,1121496924475826326),(1568,1085496718316388521),(1569,75264598406563865749192872),(1570,1693419988062765081),(1571,1058470172212977834),(1572,1121520016837714127),(1573,128108541165738),(1574,1121529363625943209),(1575,70730351788226114403623059),(1576,16711925943),(1577,4464639049123836264488),(1578,72846414743959527830970568),(1579,1121523865061097655),(1581,13208620921142909927527),(1582,1022419931227078791),(1583,846779546565034118),(1584,1094503917571096746),(1585,14020102016151365050397),(1586,1163307),(1587,11585046203638290464813),(1588,98967321952395),(1589,1013430325232271517),(1590,123709890822301),(1591,96718788228419618550841369),(1592,102816485294234),(1593,8744693553474032943246),(1594,135805324288170),(1595,1108019114164297941),(1596,11141259399),(1597,1058466319492587659),(1598,129205234262170),(1599,9187586566722344992974),(1600,128108608643214),(1601,999912930287337611),(1602,119861331779730),(1603,999920078253801619),(1604,128655344107686),(1605,1040433231030558870),(1606,1108018014988288169),(1607,16174129233),(1608,1112509519048122522),(1609,9187564032779745657000),(1610,70374650331158),(1611,606662256222175263997708968090),(1612,11806461178467112640544),(1613,106114214789273),(1614,106115020071065),(1615,1094478076094660755),(1616,999899733798363233),(1617,119857236893723),(1618,13892894865),(1619,9113741025488798302407),(1620,8117414157133615882380),(1621,8597119575042276073612),(1622,1049465169229701254),(1623,73451135930705171090972878),(1624,8892330557008382443662),(1625,15503540393),(1626,103366643761299),(1627,544755278406032920444406988938),(1628,1089987120515678387),(1629,11409670183),(1630,113257013321809),(1631,10469515325),(1632,12215058455),(1633,13651113095330338922551),(1634,132506923434189),(1635,1117025214578606253),(1636,8670834508587825594522),(1637,8006431925674176864281),(1638,74357904041848494076903570),(1639,9187582064221826457745),(1640,1089973926375932043),(1641,127005942538390),(1642,132506923434157),(1643,986402131404865678),(1644,13651113095329869160503),(1645,15828346847369078964246),(1646,576524531696025650),(1647,11437499272096421175334),(1648,544998783004925981),(1649,72544183117861903179186236),(1650,8929224051202779725970),(1651,9187577550726460014753),(1652,9187586566722344992934),(1653,16174096465),(1654,544998784414605372),(1655,1013431426220679325),(1656,68010268703105896915665053),(1657,75263934305763913543311520),(1658,1085496167016906921),(1659,128108541304966),(1660,9187491980133442781341),(1661,15771771019),(1662,1121528813333258409),(1663,1121528814205788361),(1664,1657386792527921232),(1665,129207784546474),(1666,111230030490289986723242032),(1667,16711925874),(1668,8265006114225056186401),(1669,123708011552925),(1670,15503843463),(1671,135255434215559),(1672,1085496717980573866),(1673,4722848418062922276934),(1674,609122721168231740982466625682),(1675,1013416031111413917),(1676,12322934004627232382990),(1677,12617998506),(1678,12617998509),(1679,846779544618811526),(1680,103366643843240),(1681,1121529912375124149),(1682,1107986125593714823),(1683,9150693079674101637298),(1684,102816283992218),(1685,109412029935226482185691215),(1687,9076838540037661704326),(1688,777520040665260331767880409138),(1689,70126036470378084172357696),(1690,1094503917638443174),(1691,74659840312815975774109834),(1692,102816753819818),(1693,12416532649),(1694,15975398314778928021559),(1695,68009752032118603607384209),(1696,1094498969231777973),(1697,132506722246868),(1698,9076631350813624942742),(1699,4464639043075850993704),(1700,130298302439483),(1701,1117015858796429344),(1702,136902151184556),(1703,123708950913169),(1704,1269899),(1705,188029843685398),(1706,932356183070220359),(1707,8265073678665901080719),(1708,75264524615086170910752925),(1709,8670987648019868377226),(1710,129207784521915),(1711,8892344075503846113422),(1712,9113745542284175786150),(1713,102816753746090),(1714,129205569806496),(1715,121510666248348),(1716,8302034752146832097436),(1717,129205167136937),(1718,136902151053472),(1719,9150693079674101596338),(1720,8302025739450220486801),(1721,1085495066095878310),(1722,1013432525933666450),(1723,10469777501),(1724,1108009767241400434),(1725,11342585991),(1726,104580717454789898616406075),(1727,9799082127),(1728,1121520566123511922),(1729,1058448727910523015),(1730,93469830946951),(1731,123709286916241),(1732,1237127),(1733,130304208887976),(1734,15503655095),(1735,122607896027302),(1736,1080981022584717456),(1737,132506923581613),(1738,1053967119858172073),(1739,128655344214185),(1740,12987016787981838319633),(1741,132506655137993),(1742,128108608643242),(1743,1392655),(1744,73451099037218123720229032),(1745,136905372598441),(1746,123158255870139),(1747,8892344075504718643412),(1748,1121523865061089449),(1749,136904298848439),(1750,102815948218507),(1751,132505379938449),(1752,14630527069),(1753,8892344075504718454937),(1754,8966176092743968481467),(1755,129207784399021),(1756,131951059542065),(1757,113810863341714),(1758,6899915550115360989323),(1759,1360011),(1760,1540350377290588182),(1761,131954281414705),(1762,15503532174),(1763,8892389115899508555958),(1764,8671005664617467879563),(1765,6383294109016499798155),(1767,1121496924475957398),(1768,15772475506),(1769,15637749902),(1770,1085496166010282144),(1771,136905372811433),(1772,127008761233591),(1773,9076843042536300937305),(1775,123154966519841),(1776,134705946517685),(1777,1666468216199602226),(1778,65288783476248604570755208),(1779,123158188392481),(1780,106114214731921),(1781,1711429987989159996),(1782,72846525442438367859490988),(1783,102265051635847),(1784,1108009767442727026),(1785,13208386729564038815782),(1786,1058466322848104590),(1787,128106460790951),(1788,1080969473349320736),(1789,13892919431),(1790,130305752514731),(1791,136902151069856),(1792,8264686344354639839264),(1793,554655170762103334361312460832),(1794,1540287703315791951),(1795,1008912431550955553),(1796,15235530935),(1797,9150666030035837780000),(1798,71032915230467808044458118),(1799,981899631557959818),(1800,1085496168627519654),(1801,120409409421345),(1802,576523980396781594),(1804,1058470170803470504),(1805,70730646949642642327437483),(1806,9187577558970179969174),(1807,8228072115124017766550),(1808,74962477695182193261084838),(1810,13651613032275862511698),(1811,869283246352506959),(1812,1004403334365520010),(1813,72543851211627149206864016),(1815,14966972506),(1816,113809252540550),(1817,13892731023),(1818,1121523862846480534),(1820,102814740209692),(1821,55616380669045303061651592),(1822,1080993118353195178),(1823,8265145761001031032979),(1824,8671005664617467854987),(1825,13355924648408021327914),(1826,15772123323),(1827,981870491076845706),(1828,15772000422),(1829,1013430877135913114),(1830,8892272009660383592600),(1831,106115557187752),(1832,129207784661131),(1835,8855365002463449587776),(1836,74962366987671961165291689),(1837,129758144512187),(1838,9150666051479267631272),(1839,75264598447103409489789108),(1840,134706416476340),(1841,15436726343),(1842,56825306493165181198278796),(1844,1040455773703487654),(1845,8966176069101917806726),(1847,136902151209129),(1848,8043694750228364476572),(1849,75264561580639609889235167),(1850,1121529913650462901),(1851,986403781008244890),(1853,12953518113),(1854,1099011913835569335),(1856,16577388661),(1857,8670969634171383144587),(1858,74355837817346209910939783),(1859,9187564038826791084185),(1861,1558308699096301594),(1862,12618117945200270843926),(1863,7674696810111240904840),(1864,1107986675684991111),(1865,1121531561172869304),(1866,1612416770911297606),(1867,102816283992203),(1868,73450471631719894493651082),(1869,15772000398),(1870,999919527893614667),(1871,14966038557),(1872,127005942538418),(1873,8523413688831578546310),(1874,995415378242396298),(1875,1121530462130856089),(1876,9187586568370605498539),(1877,132506722246863),(1878,1103514962096447634),(1879,120409073991835),(1880,74961702850853658038632600),(1881,71032878404552898167562440),(1882,16309346410),(1883,15503081578),(1884,930967483828802901044206403624),(1885,123708011520153),(1886,136901614297260),(1887,11437499272096421175318),(1889,127008761438343),(1890,1004403333560213654),(1891,9076626847213997572243),(1894,1359915),(1895,352295),(1897,544755279439118145865691332752),(1898,120409208348827),(1899,1053944578930172039),(1900,85768014356507),(1901,132506722099345),(1902,9187577554574280925337),(1903,16108069005),(1904,1103504516803125429),(1906,1121529912375025817),(1907,136901614207129),(1908,1504258905759932430),(1909,1540357530223050834),(1910,130307631538349),(1911,8744693534779314937998),(1912,15827788350986566361114),(1913,11342561415),(1915,74355800923858063028699251),(1916,132506856521915),(1917,297140974715081595626671513649),(1918,576496490458316832),(1919,224306882388040),(1920,100617394946215),(1922,846779546430816403),(1925,8486430120988654436374),(1927,85768417058849),(1928,8707921672962785812686),(1929,1914089222441812010),(1930,136905372737737),(1931,13892927627),(1932,8670969634721743102099),(1934,13892894855),(1935,13893034119),(1937,1121530463808970936),(1938,9187586568371209437337),(1939,1121529913650503849),(1942,136904164434089),(1944,1085496716705767594),(1945,1085496717511073962),(1946,96722736381128480890748960),(1948,1013431972486389905),(1949,9076843046387410673870),(1950,13577312602188029632529),(1951,9076892583233995554962),(1952,1396207697397170198),(1953,9187573055923462873297),(1954,1035951624051876045),(1955,74659471382438652375736473),(1956,576522881690370096),(1959,12953493683),(1961,105563586043937),(1963,8302034753247350784207),(1965,1396207697464320050),(1966,1013430877135978650),(1967,100617394946218),(1968,9187564039927511089312),(1969,1013431976714248337),(1971,74962366888605413948203191),(1974,108211921663782136115421222),(1976,9187491980683266064544),(1978,9187491980683265704093),(1979,73753441132048326315131060),(1980,1013430876330533009),(1982,74357904082392436937375878),(1983,129758144315565),(1984,15101321294),(1985,1121528812594897041),(1986,7674624745370176069774),(1987,616568497431330798636186886311),(1988,122607896027305),(1989,13651108587333000847410),(1990,1108013067184922663),(1991,130307832889383),(1993,235850747658262),(1995,63779258589244),(1996,11409694859),(1997,13577884630812250144816),(1998,616563963369134864528970277043),(1999,1117012562409168989),(2000,927834992129736838),(2003,1094497319091937461),(2004,7084391996402779259034),(2005,8966122023157207605398),(2006,1163303),(2007,319503),(2008,936862535503691847),(2010,1058458625931321514),(2011,927827290380312637),(2015,129207784415405),(2016,12550774926),(2017,833266547921584281),(2019,1107986670450122841),(2020,132505111437481),(2021,8670811988389457379462),(2022,134702188167317),(2024,66526963785760),(2027,1121528813870317752),(2028,1121498023584923801),(2030,132506990534801),(2031,3579087224651779645480),(2032,134702188298408),(2033,119859250946183),(2034,72845418363038630533013646),(2036,9187564038827596390553),(2039,11806974655895244832800),(2041,986374640459923590),(2042,65288783476248604570755222),(2044,1058466323049865370),(2045,601707171629732782909924196505),(2046,1040455773703315625),(2047,936836693692129415),(2048,14966014030),(2050,13872496536165609381943),(2052,75264524606075670369763481),(2053,103916399558813),(2054,1080992567254687822),(2056,13651108582384392953911),(2057,132506856521917),(2058,1053962166686457949),(2061,1824007880823758854),(2062,74356907723991188050747542),(2063,1085491220153868441),(2064,1121528813870252141),(2065,990912328102002771),(2067,66496823744058005826723980),(2069,1094498969231794357),(2070,106115221364881),(2071,606664070348873527531832426650),(2072,8228076619823156764810),(2074,136349643186265),(2075,12953542829),(2076,72846414707926881850220742),(2078,8892393606850322595992),(2080,106115221397649),(2083,74357866981713966171349158),(2084,465519862336850895076083253388),(2086,1121528813870080173),(2087,12282314921),(2089,1540350927046377542),(2092,132506856513705),(2094,13577312603838505033745),(2095,2941056),(2100,837753100084912186),(2102,129208119910573),(2103,127007485935751),(2104,14967070816),(2106,12322934004626023915534),(2110,1035952721482965170),(2114,12766236898774325248026),(2117,8191349778607792300230),(2118,224306882355276),(2119,103371201177185291807932438),(2120,1117024664621293710),(2121,53331682918429),(2122,4722875425365692776465),(2123,576517383058481174),(2128,833266548458487961),(2129,3408064),(2130,123708950970513),(2131,1053928081825964123),(2133,136905774940328),(2134,1035930730847641768),(2135,3506289),(2136,508965588275159088),(2137,123158188458017),(2138,13577884630817484636257),(2139,12618090917005437296662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc370870f0b81 0x66c7c082551352 0x15cc5e88a190786 0xa5417182db039a) (w 0x78c6ba8ccc84ab 0x164c3d78779000a 0x66c44a85530dc2 0x2f8c52a8bec8787)) (q (w 0xb6c17182550786 0x1b8450c81cd052a 0x277c0dd41cd8ade 0x87c03b82c084ab) (w 0xf0e2a88895052b 0x1dc3248e190581 0xf0a160c41d0aa2 0x15cc20e82e304aa))) (q (q (w 0x291c24e89311f02 0x1b842b7844f17da 0x73422988130eee 0xc42f7425580c2) (w 0xf0e37086c90232 0x12741e182d504a9 0x15bc3708bed148e 0x73422784530ae6)) (q (w 0x161c03087b284ab 0x1b8433c86bd1e76 0xf0e12a85510aa6 0x21d45dc80ff0c69) (w 0x21b4030886910a2 0x8740ec87d50f92 0x44441780971d36 0x2f405c819b1a52)))) (q (q (q (w 0x127c2e2847d1972 0x107437083c30d82 0x73422985730ad6 0x15bc12a8c330aa2) (w 0x18416a82e105b6 0xf0e761800881ff 0x3fc06685970fca 0x113c224825506c2)) (q (w 0x33ec70740cd839a 0x1c3e2a985511c32 0x66c38785ab0ec5 0x3fc24e86c1019a) (w 0x154c37082db06c2 0x30cc0e68449089e 0x66a066c56f04aa 0x25c12a8c331d36))) (q (q (w 0x3c9434a849d0232 0x734066856f0dc2 0x54c56940978ae6 0x25c3f28009016a) (w 0x44c08c802f0136 0x15ac20e8695093a 0x15440e684530ae6 0x1b242e28f250cf2)) (q (w 0xbe370856f019a 0x3c94017868f1b0d 0xbe0e686e1019a 0x7343708ccf1e49) (w 0x1b740a24097805e 0x56c238832f00a2 0x1a24069849f02a6 0x13c035867f1b0e))))) (q (q (q (q (w 0xb8c170819b008a 0x7340178ee5012e 0x15cc2b585510aa6 0x3aa46ce402f8ade) (w 0xb945af83551eee 0x291c360802f0ae6 0x29b40cd8453089e 0x258a027c56f0dc2)) (q (w 0x25e2b786e11d52 0x55c0288fe30ded 0x15ac2a880971952 0x113c523802f0ae6) (w 0x1ac2b786e108a6 0x56a04bc037008a 0x25c1978e7d0922 0x13c01b804500d6))) (q (q (w 0x1b843448a6d0336 0x361c2b785730ad6 0x154c2bb8d90809f 0x1b84536819b009e) (w 0x368204bc56f0aa2 0xe6404b8a7b14aa 0x154437086c114da 0xd5402240978ade)) (q (w 0x1a40ab40b58ae6 0x183202cce0f00b2 0x1645b6820b0426 0x15ac2a88553016a) (w 0x24e470740598ae6 0x154402c89cb0422 0xca402240598aa6 0x7ac40f8069865e)))) (q (q (q (w 0x16205ac5510aa6 0x36202cc689005e 0xfbc7698073000e 0x264c3f940cd96da) (w 0x273207fc1cb0aa6 0x32dc17e860d14aa 0x15ac2a885531c1e 0x350c81741cd8ae6)) (q (w 0x732109c1f50266 0xcd410980ff01b2 0x1142b5802f019a 0x1640cd85731ada) (w 0x25c34486bd009e 0x3fc1f6898a81ff 0x33419a82131c1e 0x1640cd8d6d008a))) (q (q (w 0x154c04b86890d7a 0xbc2b9856b0aa2 0x26540a94059809e 0x3342a982fd043e) (w 0x72c69d856b0ae6 0xa5204bc3ef008a 0x29fc07fc8130eee 0x1a247c0809708ae)) (q (w 0x74c0e58a6d13b2 0x154c370819b1ada 0xbc2b78573083a 0x1842a88059009e) (w 0x3d0c6c88b6c812f 0xb94537820f0b26 0x15ac2a88553008a 0x164027802f0ae6)))))) (q (q (q (q (q (w 0xd5404b8069032a 0x25e2b9809700d2 0x10747c084590a11 0x2ad20e6c5510ae6) (w 0x20bc025811b0616 0x19b411982510922 0x1a245988593161a 0x15ac2a986e11b22)) (q (w 0x154402c804f0ae6 0x7341728045012e 0x83e030802f032a 0x206c433816b17e1) (w 0x2954439883510d2 0xbc20e81cd041e 0x16604b8059009e 0x11419a86890199))) (q (q (w 0x1640cd8d6d14da 0x15ac370804f012e 0x13e017856f0ae6 0x3ed202cc55306dd) (w 0x66c02c859703ce 0x291c172845707c6 0x28fc34a81d314aa 0x2f8c017856f0aa6)) (q (w 0x51204bc04f0dc2 0x7941058157019e 0xb0410e8a1313ae 0x6542b9856b0aa2) (w 0x204c4b6877710d6 0x2b7440685951ce6 0x3644027856f0dc2 0x1840ca8553012e)))) (q (q (q (w 0x21ac1608a10819b 0x6542a988130eee 0x33e030804f0b2a 0x33c79d85770b2d) (w 0x154437080cd0d7a 0x154c04b8d91009e 0x33e6df8008819b 0xde40148b77074d)) (q (w 0x310403085510aa6 0x28ac0a080c1019e 0x3bc66082571da6 0x36a46eb8e61093a) (w 0x74c0e581d114da 0x364406683350336 0x15ac2a9809706be 0xa8c017856f0ae6))) (q (q (w 0x1b840278be30aa2 0x28fc6b98d90812f 0x154c0ca81d30396 0x25c370804f0ade) (w 0x3361978b6c8183 0x87410d8dbd0111 0x66c0f18553163e 0xbc04b80c105ca)) (q (w 0x3061048354812f 0x18341f28ca310cd 0x84419985090c92 0x154c5af80c106aa) (w 0x13c04b85730aa2 0x25c6b6819b00c2 0x19246e540978ae6 0x1dc33b40cf9c1e))))) (q (q (q (q (w 0x1ddc067860d0a12 0x29340cd80c11026 0x15cc20e85531ada 0x114c7c08551005e) (w 0xb02060c061012e 0xb947c0877712c6 0x204a0a0c209032a 0x504509414580c2)) (q (w 0x1bda0a0c597028a 0x150a0e6c57317ba 0x165c2a881e306de 0x2b1c523420b8aa6) (w 0x14417f849d0012 0x2db4654815702b6 0x24c02482150416 0x15ac20e8551039a))) (q (q (w 0x654172856f0ae6 0x114c22486270b2e 0x2f8c04b80c10282 0x126017804f0dc2) (w 0x33c70c906d0b29 0x154c0ca82e50092 0x13c01785730aa2 0xdea024c0c1012e)) (q (w 0x1b842ca85c11242 0x2b2407f40518aa6 0x74c0e580510af6 0x11247c080490336) (w 0x13c5f1809708a6 0x10742a885530dc2 0x22024c0610ade 0x24c04d80bd0052)))) (q (q (q (w 0x5542d585a900c6 0x114337867102b6 0xa62b9856b0dc2 0xfa2027c0611e91) (w 0x2f40aa87d50ea2 0xa46c3849f08fa 0x15ac2a88453148e 0x99c16c82a30ae6)) (q (w 0xb24077826f04e2 0x9cc3608399005e 0x1842b786e10092 0x21d46e1804e8053) (w 0x1b042e282d9083a 0x15bc370804904e6 0x143d740518052 0x3b4c24f804508fa))) (q (q (w 0x1442238add14aa 0x9c413782c90052 0x65c0cc82d904e6 0x15ac2a885530092) (w 0x275a014c5730ade 0x1f1c2b9856b00ee 0x1a3c344849d1ce6 0x15442a9886b14aa)) (q (w 0x18f47eb86c5083a 0x1b842b786c90bce 0x25b2024c0610052 0x3f5c02480451ce6) (w 0x1b241ab85e70c7a 0x1b1452a868f0ae6 0x126370856f0052 0x12e19a80d90095))))))) (q (q (q (q (q (q (w 0x1f5a028c6131e21 0x18d430987b30e16 0x154c3ea87c910ea 0x19e436485c5083a) (w 0x1b842b780290d8a 0x24e03085510092 0xd5a04bc2050c39 0x115a04dc0290ae6)) (q (w 0x267a038c07100d6 0x8742d588f71b0e 0x2db406682090436 0x154c2f7819b00e2) (w 0xbc2b9856b0aa2 0x1a2c0248e930d92 0x15bc01486c50d12 0x24c04d80450dc2))) (q (q (w 0x195c30083fe805f 0x1f5440987c90eee 0x26c7c085c5083a 0xa4364802f0bc6) (w 0x154c02486e10ade 0x333c049402f80c2 0x1b842b780290d8a 0x205c3f34029805e)) (q (w 0x21a4017c8791b72 0x154c43a880f0f56 0x29ec52a8587083a 0x154437080290d2e) (w 0xfbc769404980c2 0x24e138826f02b6 0x21a44338db90f71 0xe6c00c81128137)))) (q (q (q (w 0x660cb8de501a2 0x30640d816b1069 0x24c04d88690032 0x15bc2b5804914aa) (w 0xba024c0450ae6 0x21a4030887520be 0x1a5c52a8a7b0b0e 0x154c37080490332)) (q (w 0xbe2a88029083a 0x21cc4be80510dad 0x1f3c85183130b0e 0x219c43a8db90e62) (w 0x21b423289ed10d2 0x21dc2a8841d0aa6 0xbc52a80610052 0x1f9c40e8eb4805f))) (q (q (w 0x12643c886d10ea 0x203c40887ab0f7e 0x154c3708a7b0b0e 0x30a452a8f810aa2) (w 0x1842b98029005e 0x219c116886480a3 0x14443b89ed10da 0x1544014802f006e)) (q (w 0x2834689402f80c2 0x184c78888731362 0xdc43483130dae 0x33643d988650b0e) (w 0x21ac20e864b13da 0x1fec2a8886d0aa6 0xa440787db0faa 0x13bc1fd405180c2))))) (q (q (q (q (w 0x6d45a58b711cc6 0x279410f81d90c26 0xdc4348313043a 0x14443b829100ee) (w 0xa4409877710ce 0x1544436886b083a 0x1842a9802f1b22 0xc4c0468b0a805f)) (q (w 0x236030886916c6 0x2632049c1cb0335 0x234685835714a2 0xa444268077005e) (w 0x1ddc02888770f62 0x1b843ea88130ea2 0x21ac40d8573083a 0x219c2a8886d0aa6))) (q (q (w 0xa82017c0610052 0x1b8480e8111184e 0x359460189d880a3 0x1ddc1fd408d96be) (w 0x18475a88131cc6 0x1e4291812a819b 0xff474584f100f6 0x33743bb878d047a)) (q (w 0x27b403084651026 0x10742a980cd10ee 0x1544436802905da 0x161c6ae40798bea) (w 0xa443b89ed0f66 0x281a03dc0610aa2 0x21c43bb8ee900ee 0xe9403d8eb51026)))) (q (q (q (w 0xbc20e85f500f2 0x1e603088651036 0x20742e285871e75 0x154c37088750fa2) (w 0x1ee2a8886d083a 0x170c2e2819d1281 0x25442a986e11e76 0x3360308363101e)) (q (w 0x170480581b71265 0x3342cb8c81008a 0x1ec3c1808d1336 0x21c41b183fd00ee) (w 0x1e8468987770f7e 0x21cc50288131022 0x21e4436886500f2 0x15cc20e85510dc2))) (q (q (w 0x3e040308029005e 0x241cd8b5680f3 0x5540ad812f00e2 0x1b846924071865e) (w 0x1ec1198cdc80f7 0x154c03880c90012 0x1e42b9856f0ad6 0x1c6030802f03d2)) (q (w 0x34c57888b302a9 0x25745888a5a80f7 0x14407580e90012 0x15ac2268a5501a6) (w 0xdc02285730ade 0x14603c802f049e 0x3a45298d751cf9 0x3d9a046c10317f6)))))) (q (q (q (q (q (w 0x4bc0998e991aea 0x1140288d91011a 0xdc01780290aa6 0x1b3c2fc405180f2) (w 0x3bf41d685870f7e 0x3ad4537881111fe 0x18401b886910da 0x164c3a88f34811b)) (q (w 0x21dc537808d0faa 0x1c0406084cb172a 0x21a42a88879106a 0x1752046c061006e) (w 0xc6c79a86b11362 0x3bf4263892b0446 0x1d4443b8a29172e 0x33603087d50fd2))) (q (q (w 0xa6c06e81b50cc5 0x1b8406682a3053a 0x1ecc01b88690aa6 0x3374119880f12d6) (w 0x21dc2a8886d08ca 0x3a8c33140cd80c2 0x40c400c80dd1346 0x154c3708a2f053a)) (q (w 0x203c4b585730ade 0x337411987b30b0e 0x5942a8886d08ca 0x14443b89ed019a) (w 0x21e440d8f81011a 0x21a420e802f0052 0x660308079006e 0x66c03d8a5500e1)))) (q (q (q (w 0xb1c16886932016 0x119406681650032 0x234028887713da 0x21e440d886d10d2) (w 0xbc03c80371f02 0x15bc2b5841d0aa2 0x287a00cc0290ae6 0x1b8415182d1091a)) (q (w 0x161c3ea87e910ea 0xa443b89ed0f66 0x15442a9801908a6 0x2464331402f80c2) (w 0x28bc14e837b01ba 0x25ac22786e1005e 0x203c3ed8de30466 0x21dc4f687b30b0e))) (q (q (w 0x154c00c84530052 0x2c72017c0610aa2 0x18e431a85210402 0x8dc75c86e50dae) (w 0x378c5b9802f10ca 0x21e420e887713da 0x361c23f887510da 0x1f543fd87e90f92)) (q (w 0x64229880f0fb6 0xbe03080290aa2 0x154c3098f110fad 0x14600c84530aa2) (w 0x1c0401b85c51a65 0x21942c384b10d5e 0x1fdc3d984cb1486 0xbc4f68465106a))))) (q (q (q (q (w 0x21b443c8f8110ee 0x203c4b587d50fd2 0xbe03080290aa2 0x3ebc2e28f3b0a99) (w 0xa442c380510c6a 0x1ddc3df802f0092 0x204c40887c90f56 0x21b443a87d5101e)) (q (w 0x10742a885530dc2 0x642298f810052 0x19ec398401980c2 0x2aaa014c06108ca) (w 0xbe03085210c32 0x1265bc868d1859 0x71411d82a503f5 0x1c61688f8880a3))) (q (q (w 0x39d203dc98f10ed 0x1a8443b408d8b22 0x33e34c8876819b 0x21da06cc24510ed) (w 0x92c43b40ef8492 0x446345887681ff 0x21da095c68d10ed 0x19b443b41418cde)) (q (w 0x5ae338887682cb 0x21da0e6c67510ed 0x24bc43b41e98b22 0x816325859683f7) (w 0x21da105c66110ed 0x199c43b420f8cca 0x85632f88768427 0xd12116c0610695)))) (q (q (q (w 0x192c12c424580c2 0x92e03085668493 0x1aca12ac0610ac5 0x18435a425780c2) (w 0x9c603086ae84b3 0x21da14ac0610d61 0x11c443b42c188da 0xc6e325847885cb)) (q (w 0x21da194c64b08f9 0x19a443b434588e6 0xde603086388697 0x1b6a1d3c0610da9) (w 0x18431b43e380c2 0xfa603086d687cb 0x15821f7c0610ac9 0x18436c43fd80c2))) (q (q (w 0x112634f887687ff 0x21da226c64b0d49 0x1a2443b424f849e 0x94e129887688b3) (w 0xd1a128c25110ed 0x18431d434780c2 0x11c64bf887688db 0x28fa239c64b0b29)) (q (w 0x18438944798c96 0x123603087a688fb 0x249a24fc72910ed 0x299c43b44cb80c2) (w 0x14260308a3089df 0x21da2a1cae710ed 0x2cc443b456196f2 0x159647888768ac7)))))))) (q (q (q (q (q (q (q (w 0x23fa2b3c0610fa9 0x18436f456b80c2 0x15ce030880e8adf 0x20422bdc0611471) (w 0x29a443b459180c2 0x165e030864e8b2b 0x21da2d4c64b17a5 0x192c5da45d596fa)) (q (w 0x18664b488768c03 0x2f8a313c64b1735 0x29ec43b46358c96 0x18e65f388768c6f) (w 0x2e7231dcc1d10ed 0x1845d2463d8c96 0x195e63b88768c9f 0x21da32fc06118dd))) (q (q (w 0x192c5e0466197b6 0x183e30788768ccb 0x21da333c0611205 0x28dc43b46699692) (w 0x19be3258cd08cdb 0x2432338c0610fb1 0x192c572467580c2 0x19fe64f88768cef)) (q (w 0x21da344c0610e61 0x35bc43b468b9a4e 0x1a4e56a88768d1b 0x21da34ac0610fc1) (w 0x2a7c43b4699976e 0x1a8649288768d3f 0x2fa2352ce5910ed 0x192c62646af8c96)))) (q (q (q (w 0x1ace5fe88768d63 0x2aca35acccd10ed 0x1843ba46d580c2 0x17de03085f68daf) (w 0x21da36cc0611011 0x3cfc43b46db959e 0x1b7e3258f868dbb 0x2c9a37bc64b1821)) (q (w 0x318443b470b80c2 0x1c4e0308b3c8e1f 0x1402394cf2710ed 0x1841ec450180c2) (w 0x1cc6030878087b3 0x2f822a3c0610a8d 0x3fec43b47758c96 0x1e9e7bb88768f03))) (q (q (w 0x2daa3d9d02b10ed 0x192c82347d580c2 0x1f8603089128fb3 0x2cda3f2c06118c5) (w 0x192c47347e78c96 0x20265fa88768fef 0x21da406c64b1761 0x18406b44a7894e)) (q (w 0x203e32589e281af 0x21da408c64b1209 0x24cc43b45cf8b9e 0xa4e14988769027) (w 0x273a40bc95510ed 0x1dbc43b481d80c2 0x207e0308a008edf 0x1ec22e5c0610b95))))) (q (q (q (q (w 0x21da3d8c87700c2 0x18437f466b8cd6 0x22563258a228dff 0x21da459c0611c29) (w 0x192c41648e794b6 0x23c67358876905b 0x21da47bc061172d 0x348c43b48ff9886)) (q (w 0x1d8e32587629207 0x21da482cd4110ed 0x18453a490d9b6a 0x1fe603087f89227) (w 0x25ea48ccd3510ed 0x184449492580c2 0x249e03090969127 0x21da2ffc0610bfd))) (q (q (w 0x18452441018202 0x24be7d388769257 0x1e82498c64b2109 0x1844c147a180c2) (w 0x24e60308c949267 0x21da166c0610599 0x2cbc43b403d807a 0x13e627c88769283)) (q (w 0x380a348c64b0d21 0x192c23d495580c2 0x229632588a488f7 0xb1203ac07510ed) (w 0x40c43b42c580c2 0x25a60308d048207 0x2e424b6c0611f35 0x192c02f497b8c96)))) (q (q (q (w 0x192c32e405f80c2 0x25fe0308cdc8cbb 0x21da32dc65b10ed 0xb2c43b48239046) (w 0xc5e03083168597 0x21da198c33110ed 0x192c67249839836 0x1f1e03087c69317)) (q (w 0x21da42dc85b10ed 0x39d443b498d9cbe 0x26560309094931f 0x9024cfc0611df9) (w 0x184414424180c2 0x26a60308ba29053 0x21da42ac06110a9 0xa4443b4985930a))) (q (q (w 0xc0632583008523 0x198a4d8c06115c5 0x1841a446638c96 0x27360308bb88693) (w 0x21da4acc95910ed 0x15b443b4327864e 0x26be4d788768adb 0xe2a4e7c061168d)) (q (w 0x18408f438b80c2 0x192c356411f8c96 0x275e0308a1e8d5b 0x21da4efc0611711) (w 0x1841d74427884e 0x278e3258eac875f 0x5b2325c64b1971 0x184343416d80c2)))))) (q (q (q (q (q (w 0x80e03082028d0f 0x11824f2ca6f10ed 0x300443b446180c2 0x242e030890a9403) (w 0x344a506cf7d10ed 0x1845b44a1980c2 0x287e657887680c3 0x21da511cee510ed)) (q (w 0xcc43b4a2f9f56 0x9a613488768067 0x21da268c4d110ed 0x11443b44d789ae) (w 0x17602e8876808b 0x21da034c06910ed 0x12443b40b5816a 0x23604688768093))) (q (q (w 0x161243bc93d1ec5 0x26da03cc57f00f2 0x1fc41a8493d82ea 0x26de0ca89da8fe3) (w 0x1fea33fc67f1a3d 0x3bc40a249db8ace 0x1e242bd4a318a46 0x28e622f84f7146f)) (q (w 0xbda51fc2ad133d 0x49429183190bee 0x17de33c83fe85ef 0x290e3a8873b1d7d) (w 0x291e2c885891e25 0xfa24fcc9f907d1 0x3540ac4a498626 0x21bc484837881ab)))) (q (q (q (w 0x171c6f94a4d90ea 0x10be218842e94b7 0x21ee43d823b1149 0xd42092c1251165) (w 0x14ac67042d985b2 0x29865308626914b 0x1e52533ccc1124d 0x6146604a698ace)) (q (w 0x29d626f8cc094df 0x15ca53dcced110d 0x2a5661c8a7f92d6 0x2a7e6b880191ec5) (w 0x91612285670ea1 0x28a555c761069d 0x137c5114ab38062 0x2b1e119816a956b))) (q (q (w 0x267a567c45f02c9 0x33c403c4ad58626 0x1d4c4be83e880f3 0x1f7462480788ea7) (w 0x2f5203cc55302fe 0x161c3ab47dd83d2 0x1d5e0408b5d036e 0x18a2571c32b06a9)) (q (w 0x3b6c7ee8df718e6 0x2b96041821f088a 0xc2c573c50110d1 0x2c4608d87d4961b) (w 0x17fa58ec5c50fc1 0xe8408a4b218b1a 0x2c9e66f88668743 0x42b20f2c1e51e2d))))) (q (q (q (q (w 0x1d541a34b2b832a 0x379a3aac2af052a 0x11ac10f4b2f9c0e 0xe7e3b0839e9663) (w 0x21ba59bc4c30dd9 0x2cc6bc416382c6 0x127413c8fcd01b6 0x9e633c8ac681b7)) (q (w 0x5224ec41d0ccd 0x1464393801588ca 0x28403180088a33 0x374c0cd47279ffe) (w 0x76465d8284958f 0x254450b8913067e 0x8ec2bd87470ae6 0x2cf61598a28850b))) (q (q (w 0x2d1e0718a951182 0x1c5c5a4c1e70409 0x34c25a5c21f0436 0x2d2c0cd4b538476) (w 0x8125abc2d1036a 0x8143a7491b9236 0x23ec1b04b699882 0x81438b44e389c6)) (q (w 0x23ee10d821f03e2 0x2714543845509c5 0x138e7cf88ca88ab 0x512465c2af068d) (w 0x11944bf49c59f26 0x2db667188a696d7 0x1a6c2578bdf11c5 0xd742f08478895f)))) (q (q (q (w 0x28ce4288a3296e7 0x37aa5b2c52316c9 0x252c49949db93b6 0x2dde30a8a469297) (w 0x18ca5bccf1f0485 0x2e261578b7d8986 0x225c8ccc11b81 0x38ca5cacde700fe)) (q (w 0x3c7c0044b978172 0x21d46e187ce9737 0x21cc20c841d0882 0x127c4088328973b) (w 0xd8c01b8b9c8653 0x39042b9896b096e 0x2ac2408c0dd08be 0x12cc25c88110886))) (q (q (w 0x117c4da857312d6 0x116423b481181ba 0x10541e386c508f6 0x17143e8407f80fe) (w 0x111421c848f0d8e 0x12e41b1807f083a 0x15cc4b584b3096e 0x1a7422f8dc910e6)) (q (w 0xd7c076845c80ff 0x3b44fb8bf081db 0x10646f3881b083a 0x15cc4b584b706c6) (w 0x1fc5cb8e4110e6 0x90c43c869d05aa 0xdc22f80dd10de 0x26d4194886701d6))))))) (q (q (q (q (q (q (w 0x2e5c408407f8172 0x29fc259407f80fe 0xca64838b9a81db 0xca203fc0b900fe) (w 0x130c07643298172 0xca455e886f10f2 0x15546428477091e 0x117c06e86e10aa6)) (q (w 0x25ac6a940ed8172 0x269c02d85730836 0x1fc19489b51c66 0x37422f80b901da) (w 0x3b62e2846c80ff 0x1fe03f80b907a9 0x229a05ccde71c15 0x222a194c89d1216))) (q (q (w 0xbca1eaca3310a2 0x10cc437445d8d9e 0x21cc40d88750fa2 0x11b66d88b7e8867) (w 0x66a23dc0cd1321 0x2f1439b448f9072 0x1b3e0718c188d8f 0x29441ab8d970335)) (q (w 0x8742a581f68e6f 0x204633c81648a97 0x3bea41cc9b70ff9 0x276c4cf86d90912) (w 0x24bc0aa48519f2e 0x198609883450cc2 0x171443884490b81 0x1f840ce83630b3e)))) (q (q (q (w 0xacc36785ed1d1a 0x1d0413e88351982 0x167e0a287850ade 0x57e4348dc302bd) (w 0x17b641a8cc11249 0x1b3e43789091361 0x167e35388590b3d 0x3482445cc9d0fdd)) (q (w 0x219c6d28e6f05b2 0x241e0328dde85b3 0x2192492d00b1a41 0x2c4c3e0899f054a) (w 0x4234383825d124a 0xcec1148dc30446 0x14ac42685270972 0x375c3b742299036))) (q (q (w 0x8cc5268fd70cba 0x1b4c36882a318fa 0x1b6447b830b13a2 0x12e4483833b0452) (w 0x21bc295884d026e 0x92c34a85670f92 0x40044378b2f0856 0x13b40a289490aa2)) (q (w 0x21a462e8d7f1036 0x35d428282d918e2 0xb041a286e30012 0x3bc33686b31572) (w 0x1bca114c2ed019e 0xcee43a90b51f8e 0x398c2e287430b41 0xcec1e989d910e2))))) (q (q (q (q (w 0x159c2b987c90f56 0x6644f08c7103e2 0x80c47446d38dc2 0xbfc42689d10407) (w 0x1b4c08d8eaf026e 0x21bc16c8869120e 0xbb42a88e2f2002 0x1aca114c22909da)) (q (w 0x1b4e459881f08be 0xe945238d5f0fad 0x24c474588711c66 0x21cc3718d070d36) (w 0x161c33647c189da 0x154c43589311c86 0x13b443981d90f82 0x46c51c47c18236))) (q (q (w 0x274651b8930936f 0x21ac50289b70d66 0x26de276811b0aa6 0x341c4988e330185) (w 0x38e409780090f82 0x22fc4db8523109a 0x15ec369878d0f76 0x30e276811b028a)) (q (w 0x1a741648e851155 0x402c72246d38332 0x14ec09881548f83 0x7a45e289ae82ab) (w 0x28ce3d58572936f 0x3d7c51bc6211efd 0x26de4db8a1e9473 0xce250fc6570c6d)))) (q (q (q (w 0xae47e54ab192ba 0x66a15cc1b31ca2 0x24a20d6c6d3035a 0x19ac26846d3836e) (w 0x11240f486b50dba 0x37c40d884d689a3 0x216c0cd80ff011a 0x154c48684d1000e)) (q (w 0x7a42248aff0032 0x1b4c4948565039e 0x220d8c929036a 0x1582268cdf104a2) (w 0xd845c6828d0f32 0x135e0f484491a06 0x1ad42b08a8717a9 0x1c36e847709ae))) (q (q (w 0xdc41c78393079e 0x340c387844906c2 0x1121c7c1b103d2 0xdc461849f02b2) (w 0x19ac248869f1dbe 0x260c22c8bbf05ca 0x16546f8807b0ac6 0x11de0f48449071e)) (q (w 0x9c00483c90d25 0x18ac0ca8e210be6 0x2b421e4c1e90892 0x1ec17283c9144a) (w 0x6c468189af0e1e 0x11241c7859506ba 0x3f82248c47703d2 0xe3c6f88d11191a)))))) (q (q (q (q (q (w 0x12440f4844902ca 0x340c387807b0792 0x7a41c7835d0362 0x103410e407b88ee) (w 0x1c3c03d8007079e 0x1ee0f481b11a06 0xd821c7c1431e21 0x1a4a1b8c371077a)) (q (w 0x305c0b285610d76 0xf260d881e90892 0x9c01286bd1a29 0x1a4c05a8d79000a) (w 0x66c31b8c1706f6 0x11244c78ac90afa 0x961e481b103d2 0x960128c170ac1))) (q (q (w 0xdc45798b8f06b6 0x17540d881e9071e 0x154c201857c86e3 0xd7c32b859515e6) (w 0x7a422485d506e2 0x1e741bd43718362 0x19a4512835d0362 0x1ec1b8860506be)) (q (w 0x11240f486570b2a 0xfc41f6802486f7 0xdec1b881b106c2 0xe4c6a18668804b) (w 0xdc430281b106b6 0x23920d8c37b00f6 0x6c40128553042e 0xdec03d83710c0a)))) (q (q (q (w 0x65c2f18696842f 0xe3c47f8e20871f 0x85c22486370b7a 0x6c41b08025178a) (w 0x1ec1b8820d06f6 0x17840a4402583d2 0x21a4019899e80f7 0x13473241b187aa)) (q (w 0xcb4782404d80ae 0x2a5433c8bc2842f 0x19121b8c97f0996 0x358c34c437b9b5e) (w 0xe3e350832f12ba 0x4f21e4c68f06c1 0x20d209ec50f190e 0x65442f42cf859e))) (q (q (w 0x3214172836087e3 0x1edc49786c50bca 0x100e370811104de 0x368a23bc5e31231) (w 0x17ac63644918032 0x11426f86c90b0a 0x35b226bc2e30dc2 0x304434456182ba)) (q (w 0x159649388708ac7 0x298c4af8f2d1982 0x154c2b1886b1af6 0x16562b084b92166) (w 0x1ca44cb88131b29 0xe8c0528381029e 0x31b46bd80350bd6 0x1142c285630a7e))))) (q (q (q (q (w 0x65c0ae80190aa6 0x42cc3708a6d08b2 0x22201ac5610b2a 0x87c6c4846b172a) (w 0x6426b40a59b7e 0x46408b80ad014a 0x35b423886c903aa 0xb8c0ae81950dc2)) (q (w 0x10e405140a5806a 0x155c1c480310106 0x29426c84df02ba 0x204c6184035806a) (w 0x1d9c43740a58616 0x1b846e986c90972 0x2b6171803510da 0x65c7228ab1084d))) (q (q (w 0xd4367414f832a 0x2b42058da308d6 0x5e426b40ad8aae 0x2b400c899d008a) (w 0xa7c66040ad85c6 0x25a20eac6e101ba 0x16140be83819b86 0x1b242e285eb18da)) (q (w 0x1f240228f810032 0x27121d1c6e10ace 0x8cc6bc845f1cc6 0xb4c6608865050e) (w 0x15cc4a885930546 0x12a143c6e10aa6 0x33042bc825113ca 0x1140ca819701ba)))) (q (q (q (w 0x15c42b485650097 0xa1c1d184b90cae 0x3e0437080ad0b26 0x15ec3dd8964850f) (w 0x6bc5c085c089af 0x6be2f186e105a6 0xe8c5e6858709ad 0x1b842f18dd71f02)) (q (w 0x161c4b243a38aa6 0x15ec3dd83a31ffa 0x375c7c0886d050e 0x21d47138ad2850f) (w 0x339c36486790b8a 0xb7c1ab817f0ae2 0x1b846eb8f81050e 0xe8e73184b4850f))) (q (q (w 0x14c22b0c57312d6 0x17ac36481cb03a2 0x64370858518da 0x12e41d141d18aa6) (w 0x15cc4b5855303a2 0x1354105804a83a3 0x73c23886c30ad2 0x33046e782d303aa)) (q (w 0x65437081d101ba 0xa1c0128045015a 0x1f242e283808097 0xa8c6fc41d18ace) (w 0x368c7c081d10d92 0x1b84025857102fa 0x12e01a80450032 0xcdc0e8c4711311))))))))) (q (q (q (q (q (q (q (q (w 0x35b4737817f0ae2 0x12c16f8195032e 0x4104367404b850e 0xd40ca8197066e) (w 0x12c7378cfd05be 0xcac6ab8556850f 0x35b47378287140e 0x2ffa143c04b015a)) (q (w 0x1d9a19bc04b05be 0x1b8443788b71bb6 0xd4436833705be 0xa1e143804b015a) (w 0x1d9a16fc6e1143d 0x21bc43680350972 0xfb45f543378096 0xab456a43a39b46))) (q (q (w 0x220444e888f07db 0x15963b385319082 0x41a426288d71075 0xe9a298c5650a62) (w 0x19e429845658f22 0x2b22298c6e114da 0x13143b3457183d2 0x2c4c017908c8b2b)) (q (w 0x20ec423848d0a8a 0x29b433c81bd0b2a 0x15922a2c51b0dc2 0x10745f582cd0c26) (w 0x19e428d85451b46 0xa1c19b86e114da 0xb364368035015a 0x1b245f58d6b0c51)))) (q (q (q (w 0x65437085e70746 0x6546b581d08747 0x2946bd8df883a3 0x231c0e888c51f2e) (w 0x220444e82ad0746 0x3cb429882cd1082 0xa1c19b8a6d0cf2 0x21b401a80ad0096)) (q (w 0xe1c13840358dc2 0x962052c5cd0b42 0x24411640ad8b8e 0xeb450c8401011e) (w 0x15bc3ad8591129a 0xfc53c875e8123 0x29f436b84f109ee 0xfe23284c7097a))) (q (q (w 0x171406282ab1fbd 0x23dc36c82a30d92 0x156441386950dc2 0x2a92062c591138e) (w 0x219c0ec8b0b0502 0xa1e0ca8b2b0ef2 0x179484683d706c1 0xa94364833b0e0e)) (q (w 0x8cc26582a30556 0x271422f8d811306 0x164c37084b91cc6 0xa1c02e8591138e) (w 0x1742b7875b03f2 0xb360f1881c850f 0x21a4800828710c9 0xa1e43683f10aaa))))) (q (q (q (q (w 0x66c7f482e30675 0x16444e390010dc2 0x66a19bca2300ba 0xa9430d41d183a2) (w 0x2c2c33c887507d2 0x6f45368fe90626 0x1b84434819b10ce 0x1d6c2bd897d1446)) (q (w 0xb8c23843a38ade 0x3ba403b819b043e 0x21941d1855f10e2 0xcdc0e88591129a) (w 0x12ec4368555050e 0x400425c8a230982 0x18243c781b083a3 0x79c7df82a30162))) (q (q (w 0x3f8436481fb0012 0xd846c085e1121e 0x13ec281850708b2 0x26343078e51077e) (w 0x205a058c6e103d2 0x1d6c03041b1a016 0x872143c56f12fa 0x79c2bb8a37081e)) (q (w 0xd8422c816a866f 0x26f43e1847304a2 0x140c0da81b30012 0x364c7248337077e) (w 0x654370893b146e 0x28cc2d143378c42 0x11c626186ee8747 0x15543708b570fed)))) (q (q (q (w 0x242c43c44f7832e 0x1516215881a8a63 0xfba2afc4ed2001 0x154421e85451aee) (w 0x1516534855f20e2 0x301a2afc4c50495 0x2f422cac52b0632 0x27ec33745bd8302)) (q (w 0x73c45545cd9ab6 0x3bda0e7c2d31b52 0x151437142d39d8e 0x21da2eac69b0b7a) (w 0xb5470e45e78aa2 0x19d414184b68c0b 0x86c58a834e8507 0x12de3708b72869f))) (q (q (w 0x31b2307ca430ff1 0x15fa32bcbe509ba 0x195c334c58319de 0x154c275465782f2) (w 0x19ae1b189a089d7 0x239a1a4c6f90691 0x9e4265438f871e 0x1a6c67442798ad6)) (q (w 0x1a6606789828d27 0x1fc234fc03714dd 0x65c6ca46b58d36 0x1af62a98f568d77) (w 0x3d82224c4491419 0x3b5c64446d39ab2 0x1b766e385928daf 0x13422b6c0cd0ad9)))))) (q (q (q (q (q (w 0x155418e44d1819a 0x1a8c0dc8664863b 0x16e450a8cd68ddf 0xc04286fb1906) (w 0xf1e61a8555078e 0x16e65b1895510f1 0x213237ccabb11b1 0x22387c86f2126)) (q (w 0x1ca61e385551e32 0x1d7e43c869d00c1 0x1b2416985c518b5 0xb546c642d38d3a) (w 0x243cd8ab88f1f 0xb5449186e11382 0x1e764248c848f33 0x1ede31c85430592))) (q (q (w 0x267a3e1ca331be5 0x29e484647f18616 0x20ee07284ab001a 0x3292420c5531441) (w 0xeb42ff4847836a 0x10b6216881a9093 0x21cc4368ecd1091 0x7c2a885871f02)) (q (w 0x216e2b18df89093 0x1ac0be8e8f2091 0x217c27e885a90bf 0x10b443a485b8032) (w 0x126c49a84f8885b 0x1ac7478e6502ae 0x3e0421687c682af 0xb540ab89ab198e)))) (q (q (q (w 0x21242e1885b02f2 0x1dc2a88fe30032 0x99c15180170042 0x19940228e910542) (w 0x1b84002801d003e 0xa444124157806e 0xa460a28777085a 0x3e02216c0191a7d)) (q (w 0x10b424dc3370522 0xa84133807705d6 0x940ca80451d22 0x7c33281570aa2) (w 0xdc3708005003a 0xb5442f849a85d7 0x640ab802505d6 0x5c03b85511fc6))) (q (q (w 0x11474882a104ce 0x1400e801f0cca 0xa420abc0370dc2 0x17043238f811af6) (w 0x99c0ab819b03a6 0x7474882a10cca 0x1403b801f0042 0x862a880190dc2)) (q (w 0x2d120abc8590dd9 0x845ee42919b86 0x1c0454887e08043 0x18da175c87910b2) (w 0xd7433c867b0b0e 0x17142f883e90b42 0x1fec4de86470c26 0x10b62c887ad0ace))))) (q (q (q (q (w 0x6e4010855311f5 0x6e46c484ee8937 0x820dcc49b0042 0x8cc52b449b963e) (w 0x1b8485b80dd0542 0x3e0443a84670366 0x1eb40a2878510e2 0x27942b987db0b22)) (q (w 0x6b42a881b90b26 0x3a42150c0210936 0x6b41508bdd1072 0x6e401086e10936) (w 0x1fcc23982ca835b 0x6e40d981ad1ab6 0xc2a885530042 0xc7048d5a8043))) (q (q (w 0x920d6c0870042 0xa420dcc0050dde 0x378a150c0370546 0x2692165c5730fb6) (w 0x126e0ae856315c2 0xa8414c82330595 0x159c3a8869d0102 0x1400e81b30cca)) (q (w 0x2c2c43342a1835a 0x21a4165c5670ea2 0x96c15182d10ac6 0x2a922f8c037032e) (w 0xa8c41982990466 0x3a041f442cb8596 0x21a4165901f07aa 0x159c3fd869d006e)))) (q (q (q (w 0x66c4de86130936 0x7640f382a10be2 0xdc332869d1a6e 0x6cc01080050006) (w 0x6e40438081002e 0x8424f801d035a 0x6b6010849e802f 0x1d4404080370521)) (q (w 0x219a0dcc2a30ace 0x38ac18d42a185f2 0x3d7408d82a08597 0x1b6417983b48543) (w 0xa8429b89a507aa 0x76430383a5153a 0x8cc0cc8e3d0c56 0xdc0dc829904b6))) (q (q (w 0x5c23987e700ee 0x5143bb856f0e22 0x740d982cb0dde 0x840408087035a) (w 0x6e601b8869000a 0x20d443c87011889 0x96e2b387e9203e 0xe944358e630801)) (q (w 0x1ddc12d8def1316 0x5c4348005028a 0x6cc332869d0372 0x6b4002801d0dde) (w 0xdc0108077010e 0x6cc10f81b31312 0x381433c8ace802f 0xec40ee401d91f2))))))) (q (q (q (q (q (q (w 0xbcc02182f4835b 0x22d4159883c8087 0x191c0e982e88373 0x1ca20eec35714a2) (w 0x2fcc3b8425b95ea 0x21ac3e683ad10ea 0x183443942a18a36 0x4c443683cf0542)) (q (w 0x82400480770106 0x354418582111426 0xd7c0a9815b0236 0x5bc069816100d6) (w 0x462150c15d1ea6 0x1442165c2e3179e 0xbe61ae81310a76 0x2dc420f8685012d))) (q (q (w 0x26e42b58313048a 0x219c43688690a36 0x28a4172814f05f2 0x17d431681d70546) (w 0xb2c43c84c3037a 0x3d4c018844b01a6 0x1f4040815d02de 0x379c041886b1afe)) (q (w 0xf7c41740978ab2 0x124c074896f016e 0x46606981191c76 0x4640e581d3012d) (w 0xc40cb80811afe 0x15646f38f5302de 0x28a4054409782ba 0x5143bb878516c6)))) (q (q (q (w 0x21ac0a7c4c31372 0x28c4df841d088a 0x34c165887908fe 0x379c0188f530896) (w 0x28e0ae816f0ab2 0x28c04081191afd 0x65c2ef81d310e2 0x379c7a9816f0062)) (q (w 0xcd20dec15d0ab2 0x6540cb81551ae6 0xf3c04b415586ba 0x35fc08c81cb02aa) (w 0x65c041808100fa 0x3d4c018844b01a6 0x15640ae816f1bce 0x28c4384097837a))) (q (q (w 0xd8204bc0971b8a 0x112c04b8daf1f92 0x379c0b78f530062 0xbca04bc55902ba) (w 0x25443888ebf067e 0x28e11d85730ade 0x80a069c8eb0ae5 0x67433a4119863e)) (q (w 0xda4488814482ab 0x1074543888c82df 0x12e42e281ec837b 0x1bcc027892d0546) (w 0x722027c56711ee 0x167432a41c9871a 0x1b9465e8ae88397 0x7b66458cd283a7))))) (q (q (q (q (w 0x80e50b893f1195 0x34a2165c2a31eb5 0x351414f42e58236 0x146c372429f8dc2) (w 0xc4068819a85f3 0x5746a88d0902a6 0x218c6f3806300fa 0x219c651826280c7)) (q (w 0xccc104821b033a 0x29441ab819b0546 0x57464d830b086a 0x21d20a9c03710ca) (w 0x3b6c43a42638dda 0xc6e3f086ed0b8a 0x3fe07f811102d5 0x99e139826702d5))) (q (q (w 0x66a139c3fd10dd 0xf0456d43339bd2 0xed65508192866b 0xf0603689f31775) (w 0x1f521e7c30b19d9 0x27f410344019946 0x277c14a441f857e 0x157410083e28897)) (q (w 0xd6468083e50326 0x8063418bab18a6 0x10c42eb86cd1a01 0xac415482710402) (w 0x1f844be87c90fd2 0x806261857b0ace 0xaa62958c8f0fc9 0x1f82158c4c30919)))) (q (q (q (w 0x386a1f2c66719d6 0x11fe62588b71812 0x19d2249c2b307c9 0x11e2007c00f0022) (w 0x4637086c10d1e 0x1b1223cc79b11b5 0x126e37082c91dc2 0xad403087071585)) (q (w 0x267c3a887fb0576 0xa8c4cf40618ace 0x16762c3877a856b 0x3afa2efcb5f0335) (w 0xdb443a45f19982 0x198c43385db0626 0xa7406e849b10d2 0x4416486c51fc2))) (q (q (w 0x12e437081970332 0x1e1401b88590aa6 0x15442b38751028a 0x363433140119516) (w 0x219c58582a301f6 0x1e1401b855310d2 0x15442b38751028a 0x402c18140fb9516)) (q (w 0x24c45b281eb109a 0x66c23c8d290236 0x4407d81cf10da 0x8442c85530972) (w 0x2a2c2a881450f1a 0x8ec1b84011906a 0x21b4433886508ca 0x154466088590dc2)))))) (q (q (q (q (q (w 0x1b1207dc0111516 0x73e37089e10ed6 0xdc41b5823d169d 0x21ac2328e8b138a) (w 0x154c370886d10ca 0x7ae2a881450f1a 0xc2c3588a3f10d1 0x8cc69483050336)) (q (w 0x2194331846506e2 0x7ac08d81cf10da 0x12e437084bf01f6 0x1e1466088590aa6) (w 0x2a2c2a88011028a 0x12dc0534011906a 0x16142a980f90cc6 0x1e1425c801902ba))) (q (q (w 0x2a2c2a88011028a 0x182008c83510b2 0x21a40cd831303f2 0x12c37080370c72) (w 0x186433855110da 0x163429083590f45 0x3adc43a896505e2 0x21b42cc8a87004a)) (q (w 0x21a44818d1681f7 0x21943d8884d07da 0x1b84436886700c2 0x12c25f84c90972) (w 0x2a2c008855110b2 0x66c4ae8d2880c3 0x8431c824f008a 0x7ae2a8804b006e)))) (q (q (q (w 0x1484183811b0e91 0x1e8c0cd835900d2 0x161c2c681d9120a 0x3adc3eb89651256) (w 0x642cc8a87004a 0x21ac2a8886d0096 0x8cc328423d8aa6 0x66c0348d2086db)) (q (w 0x398c4e2845f0d66 0x15ec3c687bb047a 0x1840f58cc1028a 0x216402584c9097e) (w 0x2a2c2a985510972 0x7fa030c8350022 0x18c431788711cc6 0x2dc412288731d6e))) (q (q (w 0x3e0c43a82f10b22 0x21a42b1819b0626 0x3f428a80370c72 0x21b442c80110096) (w 0x219c2a9886b0aa2 0x5742c280a706ba 0x2a2c25c801900c2 0x5ac17785f680d3)) (q (w 0x271453e845f09ea 0xa244388e630342 0x1fec3dd874101f6 0x15bc11982390f1a) (w 0x132c0a285670af6 0x21ac433806910ca 0x14542a986e110da 0x12e400c815d0b0a))))) (q (q (q (q (w 0x12fc26480fd01f2 0x2a2c2a8885900c2 0x240c2ef40698022 0x21c4731859c81f7) (w 0x3ec11e81010292 0x1e343dd87ab2016 0x15ec2b98d670466 0x219405384cb028a)) (q (w 0x2164025806903d6 0x3e407e84c9097e 0x442a985510dc2 0x64030815d0b0a) (w 0x4641a84b91516 0x21e46608b3d211d 0x2302025c1450f0a 0x21940718b3d1872))) (q (q (w 0x441e690b3006e 0x2232030c1450f0a 0x21e4434841d099a 0x15542b3886f1a96) (w 0x1860308011006e 0x1a643c8b3d10c9 0x1a2030c01100c2 0x4403090b3006e)) (q (w 0x1a6189896680c3 0x267a07cc51d0919 0xafc246856b0da2 0xdc43c88690022) (w 0x3ee01b90b310de 0x219207ec2b310c9 0x3304259845f04f2 0x5143c280110dc2)))) (q (q (q (w 0x21e407d806101fa 0x514549827880c3 0x21e415980fb8dc2 0x1fa433d87de81fb) (w 0x12c54a8567006e 0x5267f788668203 0x259c3fa83130eb6 0xdc4348701188a)) (q (w 0x7ae008887910ca 0x154c43e89271105 0x2c2c4488f8083ff 0x159c3c28751096a) (w 0x8e615f8011028a 0x8411c87f111e1 0xdc78582bf008a 0x442a88553004a))) (q (q (w 0x1544012801103fe 0x133415f826283ff 0x21c401b856710d2 0x9443c81ff1982) (w 0x18400c855103d6 0x15445a341eb8022 0x3f4008806103d6 0x3f600881eb01c6)) (q (w 0x37620f5c0370095 0x1fa41b1880b1c4a 0x3dc622843f10e2 0x1194327810101ba) (w 0x154c008886d10d6 0x12c43c80610aa2 0x12e03085510022 0x1bb42e2864710e9)))))))) (q (q (q (q (q (q (w 0x158407b88710fc2 0x12c01288790032 0x1842a8855301fa 0x442b0404b8022) (w 0x28a207bccc10aa6 0x7ac43c8869057e 0x3f600880610aa2 0x21e207dc0fb10c9)) (q (w 0x336c3f04101883e 0x158408080fb028a 0x18443c80fd0aa6 0x205c43340fb8022) (w 0x33044cf8b0b0616 0x67a080c5670ea2 0x21d45b8810d0a42 0x6418982eb0fae))) (q (q (w 0x21b4435887308c2 0x159c3fd87c90ea2 0xafc080856b0d0a 0x154c4348cc10042) (w 0x4443c826901f6 0x1842a8804b01fa 0x93c2bc81b0821b 0x3304010810d10ce)) (q (w 0x12c13480fb01ba 0x21b2025c06101fa 0x3f643280fb8b3e 0x154443c804b006e) (w 0x2a44138404b80c2 0x2b343f4841d00c3 0x81c265410d8ace 0x12e025883483d7)))) (q (q (q (w 0x27da0ffc6e10f6d 0x1e742a1420788b2 0x1b840cd8ebd0c72 0x36459642399e5a) (w 0x3af40cd81110db6 0x3e741b042638dc2 0x9e6160869884d3 0x178c0f48bcd0ae1)) (q (w 0x3c0445542bf8dc2 0x35742078a0685d7 0x176c48d84ae85df 0x35e413480b0883f) (w 0xefc28189af0d32 0x1b8415f81e91c32 0x7b466040b18aaa 0x444368a9501ba))) (q (q (w 0xafe0de866684d3 0x21bc1dfc04b0022 0x9a6134843f8aa2 0x2a54585814b1981) (w 0x10fc2b3886d0ea2 0x3a2a24dc01110ce 0xebc23c819b05ca 0x3841b28021035e)) (q (w 0x1e3425880df1982 0x5142328a950f0a 0x12c008886d0aae 0x10fc0d7c86b0b32) (w 0x1462134c2690936 0x199c3c28c3b070a 0x21bc172c145091a 0x16641fb8e2f0aa6))))) (q (q (q (q (w 0x9a643482690022 0x21c4435864f10d9 0x11e60088269087f 0x75424dce951c69) (w 0x15cc49387ab01ba 0x330402582c90022 0x40044388e63124e 0x9a4008847909da)) (q (w 0x1ed43a185d883ab 0x22342118aa10f7a 0x199c37987ab083a 0x1a9c0088573091a) (w 0x21bc27690010096 0x11e44388e630aa2 0x1d9a0eac26903aa 0x154c717886f0022))) (q (q (w 0x132a0eac1d504d3 0x21946608233055a 0x76443386a10606 0x2144495830b0626) (w 0x155c03a88750fae 0x3adc434886b10da 0x12c0ea86a71ba2 0x154415f886e8593)) (q (w 0xafe02580110592 0x64c11f80430e05 0x1d1c189865f0576 0x37c07081010ea2) (w 0x249c2b3857b10ce 0x155c02280210362 0x44434887110d6 0x66c0fc827d057e)))) (q (q (q (w 0x754025803503fe 0x29dc39f89808203 0x253453c85250846 0x1644246866712d6) (w 0x4004008823f8ae6 0x398c2a8886f09da 0x40615f81d50202 0x444388a6710d5)) (q (w 0x9a408082bf03ab 0xf040d788668203 0x161458c8a3b0252 0x46c28a85210a3e) (w 0xd941d78e8b09e2 0x1e244b5886b1876 0x37c07080190aa6 0x24042b1857b0ae6))) (q (q (w 0x442328a952166 0x21b42cc815d0096 0x15a440c40df8202 0x3fc0b586c504d6) (w 0x117c3598267125e 0x33042b9896b0966 0x1b840cd82630222 0x42cc02580350022)) (q (w 0x161426d8a9881c3 0xbc443a40ff80d6 0x840d88eb710ce 0x31b403d8515006a) (w 0x38454380ff0ad2 0x158c00c855310d6 0x57437090b31202 0x37c01a810110da)))))) (q (q (q (q (q (w 0x1544859407b8096 0x386859810081bf 0x1ee08080df00f5 0x32ac1ff86791401) (w 0x3fc18985150ad2 0x25f40cd886700d6 0x15ec01a81ff0362 0x158c0108869087e)) (q (w 0x642a980f71202 0x574025801101c2 0x1ee03d810101be 0x38ba06fca951c5d) (w 0x21bc00885570ece 0x3842aa83be81c3 0x37c2ab40f790de 0x3fc2aa856081ff))) (q (q (w 0x40601b8cc10022 0x6be8008e63047d 0x13b42aa81010022 0x21bc070807b01ee) (w 0x2a545c388a881c3 0x4454a886c81ef 0x38466081018aa2 0x170a131c07b006e)) (q (w 0x1b842c3836d1e82 0x99c26b886c84cf 0xd8c03a8f8110ca 0x1d044b584b50966) (w 0x44012856f0ae6 0x4603d80371982 0x12c070855104c6 0x154c03d803703aa)))) (q (q (q (w 0x1aac0b140e181c2 0x3840ae807b0096 0x2194071810081c3 0x38e070807b006e) (w 0x42080c03707e1 0x12c070855101c6 0xdc070855303aa 0x2d8a008c83500f6)) (q (w 0x22341f282a31b1a 0x25dc43c886f1a96 0x37645a489628097 0x7b410f819b0822) (w 0x1ee00881b5155a 0x155443782e510d9 0x25dc2cc804b07ee 0x3863708c7e8097))) (q (q (w 0x30cc7eb89f51fb1 0xeac27840e38022 0x7b63c7801083ab 0x3afc028c33d00a1) (w 0x219c3e0870e84c7 0x21d4446804f04c6 0x21bc37085f501c6 0x15bc3a0857b0e8e)) (q (w 0x98e0088c3310d6 0x67414482a30675 0x13c6e189211a5e 0x8140708875111a) (w 0x21bc43486e104c6 0x15bc3a085670f92 0x12c0f6886510d6 0x92c34a84b91076))))) (q (q (q (w 0x21ac0f68865037a 0x159c3ca886f0096 0x278a027c1450eee 0x3a9c75088ab01d2) (w 0x4416a81b500f6 0x46c28d88b280f7 0x11b2070c86707be 0x21d415186c50cf2)) (q (w 0x16ec0ce85db0512 0x38410288730b86 0xdc41b182330476 0x15bc3a086e1138a) (w 0x98e71784650aaa 0x1e8c1ac901b07b1 0x15ec4f790110b16 0xa8c5b38b6a84cf))) (q (w 0x219c0708fef0466 0x166437085f504ce 0x3eb2070c5670ea2 0xa8c6fc8b270106) (w 0x336433c8add0d8a 0x15ec4f786e110ce 0x99e717856f0e82 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,123624987840968476690931730),(7,517972787932028935),(8,1826968),(10,846849518568709254457613467720),(11,129207717257351),(12,15101321425),(14,62480652995110302999604781916407660623),(16,123710024900743),(18,1058472921126355058),(20,66528171802715),(21,46524764912514075155380629188968103953),(22,123708951314577),(23,63779258458189),(25,105563586183201),(26,1121518917392867442),(27,1581239),(28,1013430325567782945),(30,616566985978867821882863919218),(31,57495885442121480643095486070796730374),(32,827043686533867342118183862342),(33,1414163272303001611),(34,1013432524591038578),(36,9150643533480057020530),(37,74961924220797987607961632),(38,56825823015510043947835531),(39,69823731228505836205531168),(40,777461105199535243267045515313),(44,1040455773837844663),(46,9187532513623359103009),(47,70730646958599258543751206),(48,13873037025297109516376),(49,67707963330597362710175777),(50,12550545441),(52,36574249190831991028121632),(55,67404514350050244916592782),(56,122607828803737),(58,1121528813870391410),(60,75263934238195073376559248),(61,75264155671194197990760563),(63,14161666199),(70,1121525515335147634),(72,32342123337935603393560593),(73,101716906573991),(74,65288783350142316842197135),(75,8892389095004894404641),(77,1080969476168613920),(79,8670879545684550647964),(81,34759015656392788417978390),(82,113652235457531251960594505),(83,15101305032),(84,6937411062853300212682058814324815),(85,28110587807869520008265734),(86,13872496541113814548536),(88,616565172479421921543903936626),(90,74055377434543204695646322),(92,9150666047628695224464),(93,8043627195683057139855),(96,83572547919905),(97,9187532493836646572123),(98,2776769485345918575111348106041370781445128224),(99,8670987648018660417692),(102,16577388658),(103,16712130674),(105,377),(106,66498779238556251163148428),(107,29319845736440270149992480),(108,100617462112370),(109,9076901590429089308786),(111,1004416524075335702),(112,186345389121380087065631542016121094296311615549865990),(113,9187564045425673232600),(118,1657452763560935472),(119,102816485367922),(120,1058469622188753101),(123,103371644061222677013790742),(124,436899197539844125),(125,119856968966199),(126,119858982486137),(127,8265145767593268412438),(128,129208052883629),(129,842273745968218226),(130,13909362977973501091862),(132,1121523315909451977),(134,8891875642861100400672),(135,134697758580828),(136,136905640812658),(140,436884900130562074),(143,8634112174264918368306),(146,517964540789874717),(149,134704470073458),(158,67103500542403732950974602),(160,1108019663919792242),(161,123709286916303),(162,428),(164,11806974588824565776416),(165,15503646777),(166,66801121396443998319747208),(167,5030513005691289219620038314164303),(169,8043649714779564433441),(170,752164366870962246),(171,9150269674231335542840),(175,11806997176647462387744),(176,6383294111765815763079),(177,123155772538913),(178,1108019663920054386),(179,85771571437601),(181,1108019662846050418),(182,436897547668365329),(183,56630151036942),(201,222104838832168),(207,517290348698303259407778375541522428297268),(209,1751929944545746950),(214,13355924648407215857675),(215,569519823286290464088296980512),(216,6899906534668695027826),(220,9150512885651294593079),(222,1121523314633482321),(224,35364179619045444489150503),(228,36271648864110448331882540),(229,111829918476949987696984103),(230,1099002567986659442),(231,9187482970184066965658),(232,41376886875193639104253563676354363481),(233,7600603557151676006432),(234,12765628834750780817485),(238,74962293083605374415929496),(239,2140056523923073073162),(240,94911671576630870917136428),(242,13892952203),(244,129208120270962),(245,74960485185570012056141846),(246,136904701632695),(253,842271545871089778),(254,2250764014361141116938),(255,9187482971283310157938),(256,4464621029776719011873),(257,299616248522722925113529073690),(258,15705333875),(259,9187582063121241071730),(261,134705409581170),(263,135804921471090),(265,135804921208946),(266,134705409843314),(267,842272646657949843),(276,1121518917460123829),(278,1441187618644951072),(280,4132304886632550826000),(284,9187482971283310084210),(286,60154585139554270059105315659423842376),(287,34457964932739581409280032),(288,819738703186157647),(289,8486502173637977514081),(290,35738154893360),(292,819754100241612915),(293,1585320401054597152),(295,102816619585650),(296,100617327632498),(297,102816350888050),(298,1585320401323098144),(299,1693419988130136120),(300,1693419987324829752),(301,1058466873409667279),(303,4243124977508542398470),(304,63145794026134200302842725932959539257),(305,5050891987013000150513639276077078),(307,41376907157610497233354559053225189408),(312,1693419988130267224),(313,1585390220311461968),(315,123151544098849),(316,1121520566727778418),(321,846785747436581176239911788595),(322,42921109640222703962300442),(323,1032517257473049072298503921696),(327,1121499123834839191),(328,11806997176650281648184),(329,70730351792736862601855090),(330,1693419988130267192),(331,9187491980680044454033),(335,1004403334365626518),(336,66498779256566250820345889),(340,14020610916861205766173),(344,66526963793952),(346,101709188136992),(348,8670987648568349089959),(352,120410819158130),(353,36269877760486248263516184),(354,702645111263723552),(357,1396217600518053938),(358,11806758475416549654560),(359,12987624843754615832608),(361,59488003666212613389503346504907972711),(363,106115490029721),(364,136904231624762),(366,869297543762387097),(367,9003029044096224927858),(370,34760380886610823061553184),(371,1116998273120780461),(373,9187320823005027139756),(375,1058470172212977851),(379,114860719424477891580616733),(380,544998784078979163),(384,123709890822259),(395,1711431637256331309),(397,7637605134989089505336),(398,616566985831266862540575596744),(400,108203325485551235583762511),(401,1657386792460812368),(402,927825094242934862),(403,869297544567799922),(404,9150593972434954092576),(408,9187496482082192269426),(409,869293695672983697),(410,67103463585864089290883211),(411,1085496717779329197),(418,120410684416114),(419,1441187618913452064),(420,7708107958820469602575515224457222),(421,135803847467122),(423,94907798111714443740536882),(428,222656742391880),(439,127008761299127),(440,616568492745186686196964016150),(442,8560329705973458714759),(444,1657386792527724592),(445,132506990575761),(446,14020034461607198728221),(447,4746653366775988855512702708203654),(448,13577884607723579703375),(452,123156644888609),(453,297139765530791377438882824240),(455,842273747042017394),(456,8302030243050049241230),(458,1108013064030789721),(459,1058466323519627468),(462,9187591041181961060522),(463,547231159702156347152316678292),(464,576945347090337350419834077318),(465,57181517660198),(467,208914994790492),(474,3579087224650907090984),(475,1053957225595887754),(476,1630361895557636173),(477,69823657423518442399604878),(481,1040455773702996106),(483,14698537099),(484,1121531011081502901),(486,1117015867521171488),(487,851246857744949355),(488,1080969473349353504),(489,1121528814071767211),(490,105565599793213),(493,6774587279018832520536411041497158),(495,129205167079578),(497,208914457788476),(498,8891875632415135694880),(500,208914994790460),(501,16175046861),(502,292766415063351321),(503,1585320401323032608),(504,129208052793517),(509,1504246261309063238),(510,1585320401323098192),(511,208914994659388),(512,8043483040905179914295),(513,616566985572980912063637790834),(515,9150670550679573553319),(516,1085494518957596841),(527,616566985868151336340504879219),(528,9187564043226247004313),(530,8892344075500691595409),(531,8670811972445465002098),(534,337600986635071574711015020940376802902076),(535,34155733450810477121011761),(537,1080992568462934120),(538,106115422748825),(540,116562259992721),(542,123155772473377),(543,1035947774888009816),(548,8671010159418250674290),(549,7708246677015707570782534862602296),(550,1117028512710443123),(552,132506654941329),(554,75264524642108867918545040),(556,136905641074802),(557,1103484724587069579),(558,11585082259373344309290),(560,58829979689039),(561,1121530463204868153),(563,7261716727097430491967127309467727),(565,1008928926708408463),(568,1585333595798110240),(569,15436898419),(570,1121523313359126711),(571,9187537021624724537458),(573,123708951158898),(574,3984911101120263831612),(575,5030634339535307484575549047128246),(576,8892371075658583056529),(579,1058470171877425339),(581,7859263322892843270280),(582,53332488683552),(583,869293695404581017),(584,1121528813467721897),(585,72842245180744791545348121),(586,136355885293748),(587,37222278560237887437003879249375002760),(589,886440330512926861823436447814),(590,114905475383328),(591,14899667058),(592,1085496167889502380),(595,9150602976892342558834),(596,534854175943384603354314457224),(598,8191345281055344517259),(599,9187564043226314293363),(601,188022394601494),(603,9187519002831322947699),(613,30790016974870),(615,12987052816778052313120),(616,8338887688651923308658),(625,1117015867520909405),(626,123708011643025),(627,129756197298257),(629,1013430876330262673),(631,842273746773524594),(632,1558296054712647754),(633,1392679),(635,571995703844800877012016373875),(636,1099002568859426930),(638,1085496167016906918),(639,4464621029226963468367),(640,1116992767508578336),(644,66524144877593),(664,136345952059424),(666,1121528813467689120),(669,121510733349021),(674,122610244616336),(675,106394622638975222121504800),(676,13577348635934797389872),(677,8633945523489472626826),(678,13208985781440458899494),(679,106114416181408),(687,1585320400517333017),(688,126457662341142),(689,105563317993505),(690,194071587815516),(691,413),(693,66528238829624),(694,8338910206652945940594),(695,432),(697,420),(699,1085496717443973293),(700,1004403334164324502),(701,416),(711,123158188744737),(712,424),(714,36574249231377032057978909),(715,114860719424482289627127837),(717,999912929011916939),(718,1612416774937829446),(719,83571004629047),(723,8043645190834743615543),(724,9187564043225978830963),(727,135805324288142),(729,1112521614883938509),(731,124807925784691),(732,74961665822243220898676768),(734,136902150922385),(741,1053962173397303378),(742,71032730812578761746595955),(743,1108009763550158962),(746,9187519000630755819673),(747,66526963794000),(755,123709756219537),(758,55011733120631324721938464),(760,93698466319586960555311159),(767,58830449360938),(768,579423041886100377884641820787),(770,9187577558970112614550),(773,8670987647470515396778),(775,284745856257174233466464870422),(780,52177188911502288994206700416757366843),(781,4169455099202062680104),(782,33853944816841031007174696),(785,1540284403572727833),(786,123708011667609),(787,8191345281055814402163),(793,36574175444400737622622240),(794,1121531561172869235),(795,9076897086833623203954),(796,1121515066753458290),(797,8191340768108660023410),(798,1058469622188712051),(804,119860794843279),(805,950359589014364275),(806,299616854535348407794569404456),(811,1013431975841865881),(813,68312389427989571186147442),(814,8634112159971267207218),(816,544759812652633238847762882674),(817,12618608894192221315094),(819,53332220182560),(820,8302034751047723122845),(821,1013423729370464327),(822,1121520564580032626),(823,842273196212314227),(824,4990044759108075033841701747089430),(825,1121502422638067854),(826,517972787932479526),(827,616568497357498761056039002227),(831,846779544618713202),(835,297140067983800868063471370289),(836,63779392733266),(837,9150693070325501280370),(838,9150693070325165736050),(840,136355885293683),(841,1121528813870399654),(842,53332488618016),(844,1121520566325100658),(847,123708011454487),(848,846779546565165170),(850,74962034734607802572284018),(852,4464621031425986756687),(854,9076635854411373011059),(855,616564265563687257995042103411),(857,1121511768487010418),(858,1121528813870129336),(861,128658095685801),(862,1013430876934668495),(867,132506923581645),(869,9187577554574281023641),(871,1080987070502141984),(873,9187564039927510597789),(874,32989308665882),(875,128655344107655),(876,35738154827808),(877,1121520564311597170),(878,1085493969268900022),(879,616568497357498761055971893363),(882,66528171884636),(883,508939196841566234),(884,53332421509152),(885,1121530462734835865),(886,544997684231733304),(888,11806461178465904492561),(889,508960090113040416),(890,544759209186050273497125691537),(891,1013430326574817395),(892,9150638966101775188028),(893,8486502186836680622214),(894,216055242899462),(895,2170458015767001613509831021527057),(896,136349642924089),(897,222652312666118),(898,224851335921670),(899,224853617901608),(900,455612715245090992391564951686),(901,436899197002973213),(902,34156102367668756306722833),(903,123155771949088),(904,3547451),(905,517972787932512298),(906,3514649),(907,8523413698178970861711),(909,8670811972446337450118),(910,1121515066753458342),(911,3350817),(912,216057524879400),(913,1121502420826038417),(914,1008912429067542561),(915,62870046285213568077013134),(917,162181455118376),(920,34760196396652087828807702),(921,3910943954999190028298),(923,1053948428160434336),(924,11437526296992653131814),(925,3383607),(926,14020394778715856134236),(928,3547447),(929,128650578813027),(930,3383611),(931,3416379),(932,12766200854575686836250),(933,1711434386572542012),(934,1540357530962214994),(935,1085494518957588649),(937,176479401771068),(938,36574286156377732552253472),(939,7342846369139183625951567336538219),(941,3547457),(942,1441187618846343216),(943,7708107996301523712479381240111136),(944,106115288629401),(945,74357461229898390192660595),(946,224306009833544),(947,53332421574688),(951,846779545558401138),(953,1085491220154286240),(954,6936818044912748806259),(955,3514703),(956,126456052400296),(958,1085496717980950733),(959,129207784562827),(960,559616303415044578916955267186),(961,136354542829625),(962,3514711),(963,1630365194696540234),(964,3416411),(965,7708211985079540881192986732224610),(966,3514715),(967,136904701304985),(968,3121505),(969,222659225526348),(971,1058472371169124491),(972,9187482971833334423705),(976,481941791085035599),(979,73752813929218680074698866),(980,1666398390298755122),(981,3449191),(982,3481959),(983,8486430115496465662086),(984,1107948186603315229),(985,1017936124017287282),(988,35738087718944),(989,3416427),(990,1121528814138687668),(991,3481963),(993,517972787999858726),(994,33853944816845430664527916),(995,8634112174262502154254),(997,8302034751047320739985),(999,62129588273200),(1000,131948576833616),(1001,72543814246023676207759392),(1002,517946946456313882),(1003,16108044397),(1004,74355911613330254497890419),(1005,3449203),(1006,1080993118688862322),(1008,66527433523256),(1009,36272091640008665385730100),(1010,1711427238203187229),(1013,8855419053355559501905),(1014,36574286124867380446691360),(1015,869293695673041049),(1017,129205166981262),(1019,9076635854963142369395),(1020,11806208973589243494429),(1022,9150670556728430788776),(1023,13208985781440458899554),(1025,544997684231471129),(1026,8486502187386772472008),(1027,106113610784921),(1028,1017933924591100018),(1030,1067475172176011379),(1031,8523413677836462268531),(1032,1108009767240900722),(1033,846779544820039794),(1034,12953297049),(1038,11806758473767282212896),(1039,50583642456090),(1041,40878182911102537196400958507946606618),(1043,1080987069696835665),(1044,13577312604387052888081),(1046,579423041849148311052202623091),(1051,1013431975439179921),(1052,9150670556728430895276),(1055,916148173254470455440685531186),(1056,1013430327178813600),(1057,9150670556728430928040),(1059,127007486042257),(1061,136354475475033),(1064,36271980955053267146473504),(1066,544999332492271641),(1068,16644243545),(1072,1035941176878358592),(1073,123158188490785),(1085,579425458704555253046377447483),(1093,869289296821199001),(1094,131955220553809),(1097,117277610963797497126060049),(1098,1117005965138223182),(1106,544998783340470301),(1109,1121499123901980838),(1113,63228093358106),(1119,15034171485),(1124,1058470171877425322),(1125,11806461178467179749408),(1127,1085496718316118186),(1128,9187491979034602627275),(1130,8228090130621636223126),(1133,842273747645841542),(1135,1711434386102722589),(1136,12323339334091253866566),(1137,9187586566721338155123),(1139,842273747041992818),(1140,35737349390365),(1141,3449209),(1142,1121502422638174368),(1143,12953550881),(1145,1058470171877425325),(1146,74962256289213461229142160),(1147,35737886392352),(1148,13872496542763753201752),(1150,75264635300050911911919730),(1152,105563586494497),(1154,1017936123883069554),(1155,123157852200993),(1156,131951059804241),(1157,66526963695648),(1161,517946396431958042),(1162,544999334170386520),(1163,1058466873409683663),(1166,130307833036989),(1167,1053962173196869770),(1168,15503335559),(1169,1004403884255551623),(1170,102816418168989),(1173,486447589735653418),(1175,1004418178309595250),(1176,12766200861180407210010),(1177,1585333595798208544),(1179,1711434386102509621),(1180,5906153494),(1182,542279700448223087761007190156),(1184,127008694296690),(1185,1013430323420307610),(1186,1085491219751624864),(1187,1117024664621293736),(1188,3514721),(1189,1445722007349723168),(1190,3481935),(1191,12618117938603604172822),(1192,3449143),(1193,4280058992004488953888),(1195,8302034752697057943709),(1196,869297544567668850),(1197,594281949282553230761127018528),(1198,102814874558598),(1200,1013431426891784399),(1201,15503646890),(1202,13356523701925722153039),(1205,3449175),(1206,1657456619972001840),(1208,11610996875),(1209,127005875388566),(1210,16643792985),(1212,1117015865104736310),(1213,6899902032168378056819),(1214,3416445),(1215,63779392602162),(1218,73752518646206061589266546),(1219,102815814008966),(1221,8191340768106445422707),(1224,16510623951),(1225,113259563843727),(1226,508942496047562769),(1228,14630674515),(1229,1108018014988058793),(1231,35738154893344),(1233,842272097640358027),(1234,105563586428961),(1235,127005875323022),(1236,13873068562588793446456),(1237,15906218150),(1238,856727051405647677642160955474),(1240,123159932698656),(1241,8634112177563386011744),(1242,100615582834826),(1243,8892389116448727572594),(1245,13893066891),(1246,1117025214578606248),(1247,12282306702),(1249,132505715474633),(1250,5503500310),(1251,3481969),(1252,123159933321309),(1253,129206173802669),(1254,702611573675876394),(1255,4169401060404111040544),(1256,1053962173397491738),(1257,8523395675534191083655),(1258,70730351783723065270190218),(1259,13873068562588726337592),(1260,132506856521900),(1261,62129588371516),(1262,70730351788228314701971594),(1266,1017933375104016498),(1267,6368825186185023938097789209231366),(1268,1918659564040838266886),(1269,13872496542762679066649),(1270,16643956851),(1271,3416435),(1272,10200997911),(1275,132505379938511),(1276,173180866887740),(1277,129207784136843),(1278,1499200),(1279,129207784038539),(1280,1121530463204868210),(1281,1666466567536140338),(1282,128657490829387),(1283,15772115086),(1284,105565331071033),(1285,16712130787),(1287,8191345281055680061587),(1288,132506721820814),(1289,12684992654),(1293,1585333595797717021),(1294,8892330556458223648903),(1297,1121515066619011186),(1298,1085491220020134095),(1299,12987016787981636993041),(1300,66528171720760),(1301,85772108693537),(1302,7084391982655930638369),(1303,8228072115122340020338),(1304,481935193209544730),(1306,71637525718743957326094478),(1308,8892389100503392747690),(1309,136904298930380),(1310,5030616993865876554747850454548614),(1311,292766964819165209),(1312,123709890977992),(1314,8634112159971199967296),(1315,517973337956999210),(1316,1711431637323489339),(1317,1085481872359006368),(1318,13577884625315765780528),(1319,8892398120348642025670),(1320,12953493664),(1321,136355885252797),(1322,132506252378321),(1324,5030617005654268512698271096111256),(1325,108203325485551235583762470),(1326,869297544030929050),(1327,1013431976714641568),(1328,8191345281056149946483),(1330,13651644583316340760626),(1333,1058466322915647686),(1334,1121531563521802409),(1336,1107986125795041427),(1337,8302034753246612430993),(1338,1121520016837492759),(1341,72542264336719364770725942),(1343,343),(1344,6774587278111916776881606179225670),(1345,1441187618644819997),(1346,10201342041),(1347,136905372786896),(1348,4464548965583463874585),(1350,1121530463204991160),(1351,123709622419609),(1354,63228026224662),(1355,1085495068109471917),(1357,1558298803491651610),(1359,1013430876128878737),(1360,222657614946376),(1361,109412029908202684592807978),(1362,35738087735338),(1363,1414224295265525810),(1364,53332219789341),(1365,869298093719552153),(1367,13892927633),(1369,7674606730971398152334),(1370,1121520014421336178),(1371,12987377111140561461345),(1372,120409074057355),(1373,66528171753532),(1375,12987016787981905813536),(1376,1013431976714698841),(1378,8892317018168329642123),(1379,128105185640590),(1381,508965587066945553),(1386,35738087784480),(1387,9076843046387410649288),(1388,1108012517094449287),(1389,8191340768109532520602),(1390,1121530463808970968),(1391,8671005664617535496397),(1393,106115422748829),(1394,8892384599652477272209),(1395,1116998272918454304),(1397,132506923409553),(1398,9187586568370404130969),(1399,8191340772507713495179),(1400,73752592536779443454320793),(1401,8707921672962785788108),(1402,1058466322915647623),(1403,1013431976244936864),(1404,3473521),(1405,12322934004627232383050),(1406,16510623963),(1407,15503966322),(1408,12550774950),(1409,9187586568370605424812),(1410,4243233075995502854223),(1411,1666398390298886194),(1412,1035948324778795213),(1413,1441187618846343200),(1414,1116998273389215776),(1415,70730351783723615630491846),(1416,698121168188039223),(1419,12987016787981905428497),(1421,106114483200033),(1422,128101225529400),(1424,13060808273374600577066),(1425,8892344075504718160017),(1426,9003024518502002106483),(1427,11437819058456290058278),(1428,75263934305763911932313745),(1429,126456388042925),(1431,123157450194977),(1432,1008928926708580497),(1433,1504317184104259663),(1434,12953321533),(1435,544997684231807032),(1436,1053944579668476076),(1437,16711999710),(1438,544998782736457753),(1439,113812339654689),(1440,113811735674913),(1441,611613110053923000891658068168),(1442,1441257446357532720),(1445,8523400178032025321587),(1446,11409776786),(1448,1666466560019808338),(1449,94912114339021036592758839),(1450,15503966391),(1452,4381495706021261461097490666356870),(1453,67707963330606158870315041),(1454,9150693078025170075783),(1456,13577312603838975057999),(1457,136352328237113),(1458,1558308699095932954),(1460,1085494517615108211),(1461,63779392675890),(1462,74962256307210263055564860),(1463,4787230566592869173743951543910560),(1464,59379802447931),(1466,14020070494803673833564),(1467,517976086736068650),(1468,8486502186835405381729),(1469,106114147680398),(1470,4464621025926280839200),(1473,106115557032093),(1474,1585320401255989280),(1476,4464621025926280831008),(1477,4464621023177971605563),(1480,12618550327602232320091),(1481,103366643654795),(1484,63475173277808086433841299),(1487,8892344075504718610592),(1488,11806461204855794393129),(1492,8855495625551522644155),(1494,1657386792259280973),(1495,132506654998729),(1497,9150666050929243381857),(1502,75263786704774878870053000),(1503,1080993118353334442),(1506,1085496717980852429),(1507,1121528814004502732),(1508,1121523315976560841),(1509,193520556744784),(1510,9076843046387410739406),(1511,136903761952921),(1512,136902150979737),(1514,131957167767739),(1515,9113745542833059258569),(1516,12987016787981637378080),(1527,16175136849),(1531,1067475172176052429),(1532,8191340771957957787802),(1538,1058466323519676623),(1539,36574249231379233027620896),(1541,1121531559494459497),(1542,8486502192334641946826),(1543,8523395675534191575241),(1545,1085491219952566425),(1546,1842034374364004401),(1551,93702598165047054264844328),(1552,136905372598473),(1553,1121528812595175628),(1554,9187523506430144848025),(1557,842266599142613106),(1559,508960089508675613),(1561,1121523315305160857),(1563,8302034753247350628509),(1565,1540294300586934342),(1566,1013430876330533017),(1567,1121496924475826326),(1571,1058470172212977834),(1573,128108541165738),(1575,70730351788226114403623059),(1576,16711925943),(1577,4464639049123836264488),(1578,72846414743959527830970568),(1579,1121523865061097655),(1583,846779546565034118),(1586,1163307),(1587,11585046203638290464813),(1588,98967321952395),(1589,1013430325232271517),(1590,123709890822301),(1592,102816485294234),(1594,135805324288170),(1596,11141259399),(1597,1058466319492587659),(1599,9187586566722344992974),(1602,119861331779730),(1604,128655344107686),(1607,16174129233),(1608,1112509519048122522),(1609,9187564032779745657000),(1611,606662256222175263997708968090),(1612,11806461178467112640544),(1613,106114214789273),(1614,106115020071065),(1616,999899733798363233),(1617,119857236893723),(1618,13892894865),(1619,9113741025488798302407),(1622,1049465169229701254),(1624,8892330557008382443662),(1625,15503540393),(1626,103366643761299),(1631,10469515325),(1632,12215058455),(1633,13651113095330338922551),(1634,132506923434189),(1635,1117025214578606253),(1636,8670834508587825594522),(1637,8006431925674176864281),(1641,127005942538390),(1642,132506923434157),(1644,13651113095329869160503),(1647,11437499272096421175334),(1648,544998783004925981),(1649,72544183117861903179186236),(1653,16174096465),(1654,544998784414605372),(1657,75263934305763913543311520),(1658,1085496167016906921),(1659,128108541304966),(1660,9187491980133442781341),(1661,15771771019),(1663,1121528814205788361),(1664,1657386792527921232),(1665,129207784546474),(1667,16711925874),(1670,15503843463),(1671,135255434215559),(1676,12322934004627232382990),(1677,12617998506),(1678,12617998509),(1680,103366643843240),(1682,1107986125593714823),(1684,102816283992218),(1685,109412029935226482185691215),(1687,9076838540037661704326),(1692,102816753819818),(1694,15975398314778928021559),(1699,4464639043075850993704),(1700,130298302439483),(1701,1117015858796429344),(1702,136902151184556),(1703,123708950913169),(1706,932356183070220359),(1709,8670987648019868377226),(1710,129207784521915),(1712,9113745542284175786150),(1713,102816753746090),(1714,129205569806496),(1715,121510666248348),(1716,8302034752146832097436),(1718,136902151053472),(1723,10469777501),(1724,1108009767241400434),(1725,11342585991),(1726,104580717454789898616406075),(1727,9799082127),(1728,1121520566123511922),(1729,1058448727910523015),(1730,93469830946951),(1731,123709286916241),(1732,1237127),(1733,130304208887976),(1734,15503655095),(1735,122607896027302),(1736,1080981022584717456),(1737,132506923581613),(1739,128655344214185),(1740,12987016787981838319633),(1741,132506655137993),(1743,1392655),(1745,136905372598441),(1746,123158255870139),(1747,8892344075504718643412),(1749,136904298848439),(1750,102815948218507),(1751,132505379938449),(1752,14630527069),(1753,8892344075504718454937),(1755,129207784399021),(1757,113810863341714),(1759,1360011),(1761,131954281414705),(1762,15503532174),(1768,15772475506),(1769,15637749902),(1770,1085496166010282144),(1771,136905372811433),(1776,134705946517685),(1777,1666468216199602226),(1779,123158188392481),(1780,106114214731921),(1781,1711429987989159996),(1782,72846525442438367859490988),(1784,1108009767442727026),(1785,13208386729564038815782),(1786,1058466322848104590),(1788,1080969473349320736),(1789,13892919431),(1790,130305752514731),(1791,136902151069856),(1792,8264686344354639839264),(1794,1540287703315791951),(1797,9150666030035837780000),(1798,71032915230467808044458118),(1800,1085496168627519654),(1801,120409409421345),(1804,1058470170803470504),(1806,9187577558970179969174),(1807,8228072115124017766550),(1811,869283246352506959),(1812,1004403334365520010),(1813,72543851211627149206864016),(1815,14966972506),(1816,113809252540550),(1818,1121523862846480534),(1822,1080993118353195178),(1823,8265145761001031032979),(1825,13355924648408021327914),(1826,15772123323),(1827,981870491076845706),(1829,1013430877135913114),(1830,8892272009660383592600),(1831,106115557187752),(1832,129207784661131),(1835,8855365002463449587776),(1837,129758144512187),(1838,9150666051479267631272),(1841,15436726343),(1844,1040455773703487654),(1847,136902151209129),(1848,8043694750228364476572),(1851,986403781008244890),(1853,12953518113),(1857,8670969634171383144587),(1859,9187564038826791084185),(1861,1558308699096301594),(1866,1612416770911297606),(1867,102816283992203),(1869,15772000398),(1870,999919527893614667),(1871,14966038557),(1874,995415378242396298),(1875,1121530462130856089),(1877,132506722246863),(1879,120409073991835),(1880,74961702850853658038632600),(1881,71032878404552898167562440),(1883,15503081578),(1885,123708011520153),(1887,11437499272096421175318),(1890,1004403333560213654),(1895,352295),(1898,120409208348827),(1900,85768014356507),(1902,9187577554574280925337),(1903,16108069005),(1907,136901614207129),(1908,1504258905759932430),(1909,1540357530223050834),(1910,130307631538349),(1911,8744693534779314937998),(1913,11342561415),(1915,74355800923858063028699251),(1916,132506856521915),(1919,224306882388040),(1927,85768417058849),(1930,136905372737737),(1931,13892927627),(1934,13892894855),(1935,13893034119),(1937,1121530463808970936),(1938,9187586568371209437337),(1944,1085496716705767594),(1945,1085496717511073962),(1948,1013431972486389905),(1950,13577312602188029632529),(1954,1035951624051876045),(1955,74659471382438652375736473),(1959,12953493683),(1966,1013430877135978650),(1968,9187564039927511089312),(1969,1013431976714248337),(1974,108211921663782136115421222),(1976,9187491980683266064544),(1978,9187491980683265704093),(1980,1013430876330533009),(1984,15101321294),(1985,1121528812594897041),(1986,7674624745370176069774),(1989,13651108587333000847410),(1990,1108013067184922663),(1991,130307832889383),(1995,63779258589244),(1996,11409694859),(1999,1117012562409168989),(2000,927834992129736838),(2004,7084391996402779259034),(2007,319503),(2008,936862535503691847),(2011,927827290380312637),(2015,129207784415405),(2016,12550774926),(2017,833266547921584281),(2021,8670811988389457379462),(2024,66526963785760),(2030,132506990534801),(2034,72845418363038630533013646),(2036,9187564038827596390553),(2039,11806974655895244832800),(2041,986374640459923590),(2042,65288783476248604570755222),(2044,1058466323049865370),(2047,936836693692129415),(2048,14966014030),(2050,13872496536165609381943),(2052,75264524606075670369763481),(2053,103916399558813),(2054,1080992567254687822),(2056,13651108582384392953911),(2057,132506856521917),(2058,1053962166686457949),(2061,1824007880823758854),(2063,1085491220153868441),(2064,1121528813870252141),(2065,990912328102002771),(2067,66496823744058005826723980),(2070,106115221364881),(2072,8228076619823156764810),(2074,136349643186265),(2075,12953542829),(2076,72846414707926881850220742),(2078,8892393606850322595992),(2086,1121528813870080173),(2087,12282314921),(2089,1540350927046377542),(2092,132506856513705),(2094,13577312603838505033745),(2103,127007485935751),(2104,14967070816),(2106,12322934004626023915534),(2110,1035952721482965170),(2117,8191349778607792300230),(2118,224306882355276),(2120,1117024664621293710),(2128,833266548458487961),(2129,3408064),(2130,123708950970513),(2131,1053928081825964123),(2133,136905774940328),(2135,3506289),(2136,508965588275159088),(2137,123158188458017),(2138,13577884630817484636257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a62ed904d13b1 0x37aa061c0c3039d 0x78c3ba830b117e 0x9a443a80c30336) (w 0x39c070887304ce 0x30cc03d886504c6 0xb9425c84bb0982 0x13c1fb85551c5e)) (q (w 0x21a443785670ff6 0x12e02585990022 0x66c7148c7b0409 0x13dc35687631a5e) (w 0x13e00886e1036a 0x1ee5b189ed0ad5 0x21bc48384c3009e 0x379c431887910d2))) (q (q (w 0x1c5a027c5570096 0x67436282211406 0x28c14582a303b2 0x15ec4f786e11d7e) (w 0x28e11d856f0e82 0x1e9484683a90b15 0x394006865907f6 0x12e405184a50956)) (q (w 0x27bc0a287770b32 0x2aa006c23b0af6 0xd943ea804307ae 0x12cc19f8bcf06d6) (w 0x4475f80a31272 0x15ec3a381450f0a 0x28e11d856f0e82 0x1b22070c2db1fe9)))) (q (q (q (w 0x2c9c151834301da 0x2d2c7c1819d10ea 0x30cc070819b0542 0x1f240ae80110dc2) (w 0x21a42b787410ace 0xc2c58840ed837a 0x73e036815b127a 0x3240838d7f0139)) (q (w 0x3b45e7806d039e 0xff428a80a301ba 0x6f44338865001a 0x21a4437890703da) (w 0x444358557009e 0x1e546f3886302ba 0x3e32006c04b0ace 0x40148088cdf0b8a))) (q (q (w 0x21e4423886516c6 0x15544368de70dc2 0x21a4483886710de 0x26d4068804c809f) (w 0x269c6698ef70fb2 0x4437082d5036a 0x156c0ea908c809b 0xe1428d8272813b)) (q (w 0x162c04e8c3b002a 0x1bf438287a30ed2 0x4a41b880e72036 0xa14808823b024e) (w 0x219c027804d10ca 0x1194434886f120e 0xfdc2aa808310da 0x1e344f78741001a))))) (q (q (q (q (w 0x15bc3ca87e90f0a 0x1b842b381450af6 0x12c6f388630b32 0x1b848508ef6801b) (w 0x203c72e40158022 0x1365c488bc8097 0x13e4e5840f1425 0x11d204ec12f042d)) (q (w 0x101c51a40a385aa 0x11145988fdd043a 0x52064c0830aaa 0x66a00ac19b034e) (w 0x39440088e2900e2 0x141c6c1871a81db 0x36dc6ae82b911aa 0x3b2083ce510022))) (q (q (w 0x17941e440ed9b26 0x66c16d8c250d8a 0x443708e87179e 0x11cc0768556824f) (w 0x130c1f24129801a 0x4a4437887916c6 0x155c3be81268253 0x342398d930252)) (q (w 0x13043bb83da8253 0x1bcc0a286950976 0x21bc43a8e63111a 0x17d42ab84ed2002) (w 0x52094c00d0252 0x25d43b341cf9c52 0x155410bc86d03ab 0x4a45e281270252)))) (q (q (q (w 0x21bc00684731b26 0x1b8416887f68443 0x79c62342638022 0x38a4177801484cf) (w 0x21d200ac77f0022 0x21a443c8b630c66 0x21d445f89ce84d3 0x1554433886904e7)) (q (w 0xbbc43781290442 0x4a600684730252 0x21cc0cd8155053d 0xda443c894f01ba) (w 0x40040a2878504c6 0x4a42ab84ed10e2 0x3a5438e4155801a 0x4416a86e10d92))) (q (q (w 0x37424d829e8443 0x1eac11084b90ac2 0x2d4475342858ae6 0xa2600884b90946) (w 0x66c4388e630509 0x556006826302aa 0x234c261867b0219 0x33ac2d2410d801a)) (q (w 0x2922142c3691dd2 0x219c1428899112a 0x67410e8077021a 0x331c30989ab041a) (w 0x5143bb85670ff6 0x55400685730f56 0xa860068870821b 0x169403b85c51421)))))) (q (q (q (q (q (w 0x199a142c369050a 0x37cc14485c517de 0xa1445785890cea 0xb5477b819d0542) (w 0x1b840aa8199021a 0x27bc0a287770022 0x4a42b987ab0af6 0x98c3fe410d90de)) (q (w 0xa220aac129001a 0x27bc25c82210e86 0xa262b987ab0af6 0x6742e28df32029) (w 0x123406e829f1c6a 0x66c0aa828901fe 0x155443885730f56 0x340948263021a))) (q (q (w 0x22ec7e888d882ab 0x102c32385c50f86 0x26ac106819d043a 0x4a40068555198e) (w 0x37cc60586528577 0x27bc23288730b12 0x6742b987ab0af6 0x66400882d51dee)) (q (w 0x136454b42bf8dc2 0x246f982d30b8a 0x3bdc0ce82bf1176 0x15cc3d582bb05aa) (w 0x155437086ad0252 0x4340aa81e50332 0x43643782a10022 0x21e41478ab90011)))) (q (q (q (w 0x3ac2b085570986 0x4446a80dd01d2 0x8443cc8cc682ab 0x5542ab80111a3a) (w 0x844205864482ab 0xa3e0f18d1d043a 0x3fa4753845b0011 0x3a425c84c310f2)) (q (w 0x37407f801111aa 0x55478f855511aa 0x21bc0aa828f0022 0x87a086c00d021a) (w 0x130c43c8fe90376 0x43400680110972 0x408a029c0530006 0x14c2468eeb0a2a))) (q (q (w 0x5143c2805700b6 0x1b22029c557001a 0x66c16d80d10742 0x12e426188791fd2) (w 0x43400380f30dc2 0x14c7cc85450006 0x87202bc5570022 0x117c288815580aa)) (q (w 0x15c2468eeb0a2a 0x14c7cc8545026a 0x155c00681450f0a 0x21e47f4877880a7) (w 0x3400884b90986 0x4a402981f7021a 0x107467a877880af 0x7dc02b828f8cce))))) (q (q (q (q (w 0x4a4006810d00a6 0x3fa40dd8c8880a7 0x3409484b912ea 0x15e08680030022) (w 0x15c3338d5520a5 0x1e14042821d00b6 0x15e0298555028a 0x38bc4338cd910c9)) (q (w 0x66c16d86c50cf2 0x15ec4f780110dc2 0x4425c89751fd2 0x4341478053021a) (w 0x4a402b81f7001a 0x1ddc774886a80a7 0x1f0c4574057828a 0x1eac0a28777050a))) (q (q (w 0x1dc02b405b8ae6 0x21c402d819d043e 0x191420e86410b8a 0x14c0ca8779041a) (w 0x15e086800d0252 0x1a5402b8555117d 0x1de41068645083a 0x4340068053032a)) (q (w 0x8a40cd405390de 0x130c43c8fe900af 0x16e2ab80110972 0x43443c8b6307c9) (w 0x8346d18056841b 0x14c02d8667083a 0x14c0868b2b0aae 0x30c8044057801a)))) (q (q (q (w 0x12e42618e2f10f2 0x22fc246405b8022 0x2cac02b855500b6 0x4a40068053021a) (w 0x3ebc33a405390de 0x22344398e631dd2 0x5143bb886b10e2 0x15e006812900a6)) (q (w 0x66c438828912e9 0x16e0948263001a 0x38742718a5b2029 0x8cc136819d107e) (w 0x123406e8e1f053e 0x66c163805b01fe 0x4413185730f56 0x15542bd89ef10e2))) (q (q (w 0x34094805300ae 0x6743a183a280b7 0xb5462b8ef70b8a 0x4437084b912ea) (w 0x664006812910e2 0x70452d410d80b6 0x145c2188b37122a 0x1eac717887510e6)) (q (w 0x123433383dd0ae6 0x19e4119811e8383 0x47e16a8e1d187e 0x123406e81c11f3e) (w 0x16c0fc810d01fe 0x15c2aa801110e2 0x16e006812900a6 0xb5417580c31c5d))))))) (q (q (q (q (q (q (w 0x37c25c84c310f2 0x37e00888d501ba 0x21e416a86771155 0x66400886e10986) (w 0x83617288b8821b 0x8340e0811f10f1 0x7e408680ff01ba 0xfdc2aa805b01be)) (q (w 0x34029801100ae 0x9b477b405b8252 0x37e16a829b0d86 0x219a02dc05b10dd) (w 0x38bc43287432022 0x15ec4f7805710e2 0x21bc02d8129001a 0xa8c166819a821b))) (q (q (w 0x1a2433c86c514da 0x1d0c43c84650186 0x12e42618e2f10d2 0x4342b387510dc2) (w 0x3402b812910e2 0xa04217822c8187 0x21d45328517046e 0x199c717886910ca)) (q (w 0x155406180ff091a 0x27bc2b3875100ae 0x4a400680530af6 0x3862029c86f00b6) (w 0xda443a826311c2 0x394407681071c52 0x21c42ab8de710d6 0x14c00684730022)))) (q (q (q (w 0x15c133801480af 0x21e200ac00d08e6 0x384443a832101be 0x19d40ce80110dc2) (w 0x21cc006887106d2 0xda42d085c500ca 0x21c46f3886b0b12 0x540298873001a)) (q (w 0x1c9c00381f680af 0x4410e84451fca 0x130c7538878800f 0x21d202dc0110972) (w 0xa8c59b806f000e 0x37461f829d10f2 0x26fc33c805b152a 0x162423586890466))) (q (q (w 0x218c6f384651f16 0x15c2aa886d10e2 0x27bc3d5801510e6 0x5142bd85730eee) (w 0x57400680110dc2 0x1ea00ac86f00a6 0x1df409388790986 0x155c00a84731b26)) (q (w 0xd044344057801a 0x219a02dc23b05e6 0x7641bc805b1aba 0xe9430386110c26) (w 0x15c43a8afb0852 0x54432847310d6 0x5143bb85670f92 0x34438857b0e8e))))) (q (q (q (q (w 0x49c064405780a6 0x16e0418e9b178a 0x1be43c8b63166d 0x4437080e11605) (w 0x10e41de8fb080f7 0x12e426c8bcf20a6 0x19e406e807a8187 0x1b8411d8cd906e2)) (q (w 0xbbc433407b88ca 0x21d403780c300f6 0x20c4368e9b00b6 0x218c6f380570aaa) (w 0x574239801110e2 0x1e14029801510ca 0x342bd89ef028a 0x87c599864680af))) (q (q (w 0x97c141865880b7 0x2bec2e483a90762 0x6842e2805b10ea 0xda433a85a1033a) (w 0x1e143bb801510ca 0x1eac2bd89ef028a 0x3443885890ae6 0x219a02dc05710e6)) (q (w 0x1554436901100ca 0x379c2c4805b10d6 0x21cc00a886510e2 0x15ec4f7805300ae) (w 0x2c92006c86f001a 0x161c00886890cf2 0x8437081b51a5e 0x342a889990aa6)))) (q (q (q (w 0x14e1198de2802b 0x27bc0088e1f0442 0x15442b987ab0af6 0x1244029857880af) (w 0x1b1c57986210336 0x10fc06e84b900ae 0x154c4388e630cc6 0x27bc0a2878508e6)) (q (w 0x342a880150af6 0x23cc0f981ce80a7 0x154400888c917aa 0x5423980530aa6) (w 0x1bac44a4053801a 0x11942c486530cf2 0x154c00888a9115e 0x119458240578aa2))) (q (q (w 0x16e3a1886d10e6 0x21c42bd89ef00ae 0x14c0068551002a 0x1ee40288b0a802b) (w 0x15ec3a385670ea2 0x107c3c18fee80a3 0x15dc0cd805110ce 0x159c3a8855316d2)) (q (w 0x14e43285f50aa2 0x15e151842116c5 0x54006805310d1 0x15c4f6829480a7) (w 0x12bc56b88790b8a 0x1b8402982051b36 0x159c3f485530022 0xd22029c00d002a)))))) (q (q (q (q (q (w 0x2d94291831f0246 0x29c2c28179109a 0x12e401f887911c6 0x10fc43580e501ce) (w 0x2194731886d0cc6 0x44370805310d2 0x1fec3a885530032 0x1e343c287770ace)) (q (w 0x540068551028a 0x194c33c8f24807f 0x3fbc2c382a316c6 0x21a400886e117aa) (w 0x342a8886d08ca 0x1d442fa805110ce 0x21a42bd89ef0ace 0x5601f801510ca))) (q (q (w 0x5e454f86f50b09 0x46c414884d1036 0x24c43eb85150a46 0x21d423280150b96) (w 0xfc7c0886910da 0x159c0a287c90f1a 0x15442a980190022 0x16a42c24015801a)) (q (w 0x1734433403f89be 0x161c02c886519b2 0xfc43c89ed0052 0x27bc0ae80190022) (w 0x154443680150af6 0x21e201fc00d0aa6 0x29c30988e30dca 0x12e42c28b6f0a2a)))) (q (q (q (w 0x1b8401f8473087e 0x5742a980190aa2 0x16201fc00d002a 0x154443680290b0e) (w 0x12dc053858480a7 0x15e00c801109be 0x2d8c3d187931451 0xa4029802f0b16)) (q (w 0x166402b887913da 0x1544436801502ba 0x3401f88750bea 0x161428a89ac8053) (w 0xa4239843f0972 0x5742a98019007e 0x21b423281450f1a 0xa600a800d0aa2))) (q (q (w 0x21e44f685c504e1 0x161402b84b9179a 0x172c02d851510e2 0x21ac2328029040a) (w 0x5742b387e910da 0x154c00c86e1002a 0x522006c00d0aa2 0x205400840159932)) (q (w 0x2cbc247843c8053 0xbe008815d1936 0x326c00c8a4b0a9d 0xd4201fc011030a) (w 0x362c10489bd05c2 0x4401b87790336 0x328c28e881e80a7 0x21bc433884d08ca))))) (q (q (q (q (w 0x3440a85571c5e 0x3a7c3f640578022 0x21e44f682a30986 0x15140c085bd06ae) (w 0x15c4378815109a 0x23ba02cc011001a 0x1be008800d02a6 0x1d2c273879107f9)) (q (w 0x21e410884c31d3e 0x16f41858a510336 0x2054426802f11de 0x326c02b855510de) (w 0x44006805902ba 0x21b416c81d480af 0x3402b82ed10de 0x74c43c405980de))) (q (q (w 0x369416c8e9f11de 0x15544378815109a 0x4402b82ed00b2 0x328c3734057801a) (w 0xfc40a8875109a 0x219411d85510022 0xfe006803700ae 0x61401f843510cd)) (q (w 0x36008800d00ae 0x6d416380d90535 0xfe00680110dc2 0x4416d81111e45) (w 0x102c5084057801a 0x4202cca870bb6 0x3a44b9406f80e2 0x87c042800904a2)))) (q (q (q (w 0x440da800d1e3e 0x3714208899a80e3 0x1640cd407b8dc2 0x166006803500ae) (w 0x2314042c31310a1 0x81c3d340c3918e 0xfc46c585930c8a 0x164a06cc00d0ef2)) (q (w 0x29c42b68e2919f6 0x37e00680110dc2 0x2842c984d10871 0x66c0358e9b03ca) (w 0x3c7c4df807101be 0x34019815d0aae 0x1a038cde708d6 0x171c10040078192))) (q (q (w 0x37e18989da8193 0x1b0c21c86dd0bdd 0xb6c27084d905be 0x1b840ff8a230222) (w 0x38600680350022 0x21ba076c2d11b19 0x22fc06f40ff842e 0x21c475b886901bf)) (q (w 0x2d8c0038875166e 0xcc6f3807108d6 0x155c43c80ff02ba 0x1e433886f001a) (w 0x16475b80df10e9 0x1c43388690aae 0x27dc36e4059801a 0x136416f86c30bde)))))))) (q (q (q (q (q (q (q (w 0x288c08882db09c2 0xd400886e103fe 0x12e43af4071801a 0x428c3b3875b12fa) (w 0x1a9c43688bf0ade 0x9ca06fc86910de 0x1c40cd80df01b2 0x21bc434855700b2)) (q (w 0x34003803510ce 0x66c74d805c80e3 0x379c235805901c2 0x21bc003803500e2) (w 0x2dea003c00d0aae 0x5740178c9b08d6 0x130c07c40598022 0x21b440a8879109a))) (q (q (w 0x1c02c801110de 0x4464e848e80e3 0x37e484869481b3 0x100c3d984370db9) (w 0x37c35a835100a6 0x2134437886d0a3a 0xb842de803501b2 0x1c01b805900e2)) (q (w 0x1e008800d0aae 0x1e82029c6bb0e9d 0x237446988d90852 0x199a038c8b51182) (w 0x3a471840df904e 0x6d478f84ef043e 0x1232070c00d0022 0x3fe4e480f992ea)))) (q (q (q (w 0x1c22083c00d0066 0x3434409410d831a 0x155c0838007065a 0x155c03d8925001a) (w 0x105203dc107000e 0x17044a385f3123e 0x204c1bb8087036e 0x1b840cb832d1726)) (q (w 0x204a08fc00d0fba 0x78c1978123a0de 0x47e08f800d0336 0x3f4444d804d10fd) (w 0x6ac5988de710f2 0x384083807b023e 0x432026c0070aae 0x16ac10f807b8106))) (q (q (w 0x321436180050196 0x288c08882db00fe 0x1c37086b3120a 0x1340068557006a) (w 0xc2c41140cb8022 0x82c69483030236 0x1b843648a010546 0x3860f1800d0066)) (q (w 0x4fc057807b1425 0x34a474b83031c8e 0x20741518a8d0416 0x12e412a879f0eb6) (w 0xcc58085ab01c2 0x66c0f1906f10d2 0x27240068557006a 0x1c02680110196))))) (q (q (q (q (w 0x12a4245869880f7 0x386006801101e6 0x3437085cf1855 0x125c35f82de821b) (w 0x3cc0c6803b01c2 0xd40cd81e3021a 0xee0038011001a 0x2f2401d846b1f81)) (q (w 0x66c0f1906f00f6 0x1c05185570196 0x3402680350022 0x2746428a228077) (w 0x1ee00680110d66 0xcbc0f181230aad 0x1c01d807b0336 0xee006804d006a))) (q (q (w 0x5ac05e89bb027d 0x3bc2c98de107be 0x13600686e1120a 0x2794350804f0b25) (w 0x78c3bc81e3001a 0x136026804f8336 0x155a03dcdfb0011 0x41c01a8007009a)) (q (w 0x41f2026c03b001a 0x3448280ef065a 0xec026804f0147 0x109a027c557000e) (w 0x164c503808712ba 0x13c4dd807a817b 0x1a3203dc0070aae 0x26ec05e807b04a6)))) (q (q (q (w 0x1b842ab804f006a 0xec02680a3001a 0x3fa01dc86f000e 0x1c00689850222) (w 0x3e2026c03b00b2 0x40dc026819b006a 0xec4e48059001a 0xb7406c404d800e)) (q (w 0x134437404f8022 0x1e003803b009e 0x12472883450785 0xee003800d03d2) (w 0x3443480330a01 0x13601f804987aa 0xfd2027c5c50fa5 0xd140048067093a))) (q (q (w 0x16ac0b284f90a06 0x13c3098c890dae 0xb6c25c8bcf151a 0x234511811100ae) (w 0x15543708199009a 0x3401980110a8a 0x2dc04a404d800e 0x36c24a80091af2)) (q (w 0x2d742818e9b05ce 0xdbc6c987a71ca2 0x1b840f48e190336 0x442a28555001a) (w 0x9444b9404f800e 0x258c4908009147a 0x340da8dbf1b1e 0x1514027804900b3)))))) (q (q (q (q (q (w 0xf2024c04d000e 0xf6008878f001a 0xf4027c88d0e1d 0x155402680490162) (w 0x1c00680330a8a 0x35ec2248c888093 0x155400681950356 0x124437404d800e)) (q (w 0x1260038545009a 0x21a4033c3130a01 0xfc6f3807b90ce 0x2de3308008812b) (w 0x2b14228853b0dae 0x664003809502ea 0x34008804901a2 0x1d5c03180b6812b))) (q (q (w 0x21d435486150a2a 0x1ec43c886b10e6 0x15ec3dd80b902ea 0x34370803b012a) (w 0xfc0cc80070aaa 0xee024801101a2 0x24f40ad8505125d 0x17406f817500da)) (q (w 0x12e42708bcf0a76 0xec0468a2300ae 0x12406880070aaa 0xee437800d0022) (w 0x141c27d8c970d2d 0xdbc3d38fbf0c12 0x340f48e1903ce 0xfe00385550336)))) (q (q (q (w 0x3bb4322841d0a61 0x2364386883080af 0x209c485889711ba 0x27f402c8de700ae) (w 0xfc00385550336 0x2eba02bc0490076 0x145429d83ef083a 0x18e033886680b3)) (q (w 0x2264410842b0651 0x4c4813406380c6 0x248402c800900cf 0x25240ba806b158a) (w 0x1242aa814500c6 0x19a031c011000e 0x2b1422880090a76 0x5746f3816100d6))) (q (q (w 0x124003801100c6 0x174449b83b480c7 0x2d848588615038e 0x21ac43988750d52) (w 0x1f243fd886710f2 0x7e402b80630ace 0xfc00385550336 0xfe43780490076)) (q (w 0x144428a856500b1 0x19e410a808900aa 0x26ac56e8b4d036e 0x11541e989930c26) (w 0x31fc2ed8a110c82 0x17400385550dc2 0x370c0624057801a 0x1c006805d0aaa))))) (q (q (q (q (w 0x12e4260886900b3 0x2c402e805701be 0x66c024800d03da 0xfc00385550076) (w 0x3adc04288688093 0x12401e887510ce 0x3405886a700ba 0xee003803f0076)) (q (w 0x21ba01ec6870715 0x3b4008403b8076 0x340f48e68807f 0x1260d580070aaa) (w 0x1346f3803f1c15 0x124003855500a6 0x37c437403f8076 0x11dc61980530972))) (q (q (w 0x6ac0268de7007e 0x1554008800d0076 0x33ec004403b800e 0x1b841638a711246) (w 0xad4818403f8022 0x33ec040800904a2 0xf5401f819b1d36 0x442a2803310d2)) (q (w 0x6ba024c00d000e 0x13b400688790986 0x13601d80070aaa 0x2e62029c86f1bce) (w 0xd1412880e90262 0x66c67d81610012 0x1240298175007e 0x1bc00680070022)))) (q (q (q (w 0x2afc49988b4807f 0x26f430181648093 0x25c22f86790ef2 0x21d45b18eeb04ae) (w 0x159c27f87850fd2 0x21ac43884c3028a 0x34370804d10f2 0x1c01f803b0aaa)) (q (w 0x3ccc2f7403f90de 0x13845e781f30d86 0x65c31c8e290222 0xb54003800d0dc2) (w 0x944818404d8022 0x248c0068cfb0012 0x4416a80538022 0x18141058e5080af))) (q (q (w 0x66c12883370012 0x1c0068ec5187e 0x18e00882d51246 0xf2c0f98a390135) (w 0x379c03180e90012 0xb54491804d00ae 0x1c01f803b0022 0xfc45758126809b)) (q (w 0x22345e580a880af 0x252411f8de700ae 0x5140e887770f0a 0x444388e632002) (w 0x1342aa84ed001a 0x21bc003803b007e 0x26f47c78284807f 0x37443a8a2f1672))))))) (q (q (q (q (q (q (w 0x130c4a789bf003a 0x202400886e11afe 0x21e46f3800d0b26 0x1e143bb887110d6) (w 0x1eac2b387e9028a 0x1c2aa803f0ae6 0x4004261823f0076 0x3443788791cc6)) (q (w 0xec003855509da 0x117c408856a809b 0x343708eeb16c6 0x15e0a287850aaa) (w 0x21e402b84c320e1 0x1c01f8593009a 0x26fc634404d8076 0x25c4563405780fa))) (q (q (w 0x199c774839500ee 0x15c3bb881b0856 0x21c48008009028a 0x202436d84ed0dc2) (w 0x3401d803f0b26 0x13416a8923000e 0x6ba02bc86f0022 0x13b4006801103a2)) (q (w 0x1c2aa805700c7 0xee437804d0076 0x13401d805d10dd 0x40a01dc00d007e) (w 0x349400480e91c7e 0x34370824f1572 0xfe00385550022 0x14042b586d10919)))) (q (q (q (w 0x307a026c8790986 0x2d8c02640578e56 0x21bc01d803f10d2 0x1f744db80e2809b) (w 0x34a202ec007001a 0x3f040408eaf03f6 0x1c00681e31b5a 0x30cc0cd904d00b2)) (q (w 0x199c25c84c11446 0x15540088869037a 0x3402e803f000e 0x166437803b009a) (w 0x164003855500c5 0x21bc026803b007e 0xfc2c7803a807f 0x844273870e8077))) (q (q (w 0x6041aa8a510336 0x155400885451bd2 0xec014803b000e 0x35dc2eb403f90de) (w 0x844437887909ce 0xd540148a510336 0x5740178c9b0b7a 0x1c2aa803b007e)) (q (w 0x52c4cf40078022 0x1ec4fe88670626 0x25f43eb83a68053 0x178436086792146) (w 0x145429e853f06c2 0xa426f8585150e 0x154400c86e1004a 0x44006804502f2))))) (q (q (q (q (w 0xa8c0294029800e 0x69c216402f9616 0x15440178d8f02be 0x21c443c86e10032) (w 0x267c151856f0eb6 0x398c00388690626 0x1c014855310ce 0x1b843458780805f)) (q (w 0x1c2a8800d0022 0x5bc0ec8d9e8077 0x21c44358a05154a 0xec119886710d2) (w 0xa42a9802f0b26 0xa603d80070aa2 0x219c43482872145 0xa426f85850a2a))) (q (q (w 0x44370804502f2 0xa60038019001a 0x219c3d888151099 0x1b84014802f90da) (w 0x1c2a8800d0022 0x8e416886a48053 0x93c4ae8d290362 0x154401280110042)) (q (w 0x40c201dc00d000e 0x164c0fa81b105a2 0x844f2824f071e 0x1c2a8800d0022) (w 0x1c00c86dc8043 0x1c3128010807f 0x8601d8020809b 0x204c72185871a1d)))) (q (q (q (w 0x140440e830b03b2 0x21a443586e116c6 0x428c3dd80450042 0x21b4014856f0eb6) (w 0x3475b85530aa2 0xe0c053403b800e 0x6426f8585047a 0x1e24008804502f2)) (q (w 0x3adc23090a30f76 0xa42a9886b001a 0xec003855110da 0x2446bd881a8077) (w 0xc2c43988131a42 0x21ac5b185011fde 0x15bc3ad802110d2 0x154c731855110da))) (q (q (w 0x3400380450146 0x2492029c03b0052 0x1140518053006a 0x1c2a8800d0052) (w 0xa6014804d0076 0x1c54780191989 0x1a5c27c403b8022 0x14e003800d0a7a)) (q (w 0x14c2c2849505bd 0x642a8800d120a 0x14e014815d000e 0x17140da8b630fc1) (w 0x12e443c864709fa 0x945d780a70b0a 0x1c00c800d0aa2 0x24aa02cc02902ba)))))) (q (q (q (q (q (w 0x1f5c5d08f970c9a 0x3adc02c887512ca 0x21ac4368599004a 0x1d6c85187bb10f2) (w 0x15442a9800d0ade 0x1c43488670626 0x2dbc2ce863e80b3 0x161428a8b710c26)) (q (w 0x21a40ae80190076 0x219c2a885730f56 0xa402c8e6310e2 0x1ff201dc0070aa6) (w 0x23c40d8ab31f0a 0x28143d0816f00ee 0x64008803b10e6 0x21b4022802902ba))) (q (q (w 0x15442a9800d10d6 0xee003805910e2 0x12f4263871f0ec9 0x2eb479e801d02e6) (w 0x21d43ff85c70b0e 0x1b8402c88710076 0xa42ac801101ea 0x21a44358045028e)) (q (w 0x1f240a2878510f2 0x15cc3d585670fd2 0x760038553001a 0x16142e284b90fc1) (w 0x2ebc30980a70c7e 0x3adc50289650bf2 0xa40ae8019004a 0x21ac2a8886d001a)))) (q (q (q (w 0x1ffa01dc0070aa6 0x2d8c2c3803b007e 0x1eac00e802100a6 0x21e485185730f76) (w 0x1c2a9800d008a 0x2a1c3eb8b70803b 0x21a40068551004a 0x7426f85850a2a)) (q (w 0x57400380190022 0x167450040218052 0xffc33c86370077 0x428c2b9897d0f56) (w 0xc4c01088711cc6 0x21a42a885530dc2 0x137c2c2853d0a2a 0x57400c8011003a))) (q (q (w 0x1c00680450052 0x3adc230823c8043 0x29c1c1886b10da 0x4400e84df0b0a) (w 0x1e24014815d0032 0x8443390a30f76 0x1c2a9800d0aa2 0xd455a8c92807f)) (q (w 0x34022853d0aa2 0x4400e84df0b0a 0x1c014815d0032 0x2ea405a803a80a7) (w 0x268c752853f0336 0x137c2c28ab5006a 0x57400c8011003a 0x8443385730f56))))) (q (q (q (q (w 0x21c42a8800d008a 0x154c014803f1cc6 0x13e2010c053000e 0x842c98873021e) (w 0x145401f805310ea 0x4400e84df0b0a 0x5740038019001a 0x1b8401740198052)) (q (w 0x1c2a8800d0022 0x1e00c804d0032 0x1c5aa400d893e 0x660038afe8023) (w 0x12046c687631f85 0x1b8a00ec6a3036a 0x422c5874021800e 0x23ac0304029800e))) (q (q (w 0x191430983e91002 0x2b92017c67b0626 0xd622280831f0a 0x1c5208961181d) (w 0x24cc02488dc8077 0x1164238de6807f 0x1263f183170e0d 0x250c5308135076d)) (q (w 0x1c29b85810afe 0x1c04183ba809b 0x166157887880a7 0x57432b84eb0ac5) (w 0x1c5bc405d800e 0x76c30b85fa80c3 0x19e2c480a480c7 0xd1a035c0071645)))) (q (q (q (w 0x2b04017406f8ea6 0x1c80f402f800e 0x145420e825a80fb 0x242a044c93308e2) (w 0xf74680408d9cae 0xadc342844a811f 0x2560038b3a8123 0x26e155822b0459)) (q (w 0x66a051c00718a1 0xcd2052ce9b137e 0xbd2054c007026a 0x8cc33c811b13f2) (w 0x1c6c081650a1a 0x2d60038d068163 0x61c2bf87cb1481 0x2e143f540b7800e))) (q (q (w 0x5fc14b40b98496 0x2bb203cc00700f2 0x61460940bd88b2 0x32e19288b4818b) (w 0x19ec159810513d5 0x407c0bf8a5881a3 0x210206cc0070882 0x33ca06dc63d072e)) (q (w 0x37600388411482 0x20c7bc84430721 0x386003865681bf 0x2dc59484db1481) (w 0x297c22b40e3800e 0x39ea074c0070b02 0x6741a740ed8546 0x2544265828b0546))))))))) (q (q (q (q (q (q (q (q (w 0x3e62b787110ae6 0x1c22280831961 0x6e406580ac81ff 0x2b645888ad116a) (w 0x96c52083931d55 0x772065c44114d6 0x110401b817f00f2 0x41622689908207)) (q (w 0x41e4208f45072d 0x3ac2086c00712ad 0x31442085351386 0x362087c0070882) (w 0x366003817f0da6 0xa41c8840d1819 0x1c22089450b02 0x47e0418df48223))) (q (q (w 0x24a091c0830a95 0x87c74d835714a2 0x9bc63440938106 0x20c09183551b2e) (w 0x49e049812386ae 0x16cc07c839f13e1 0xd1405986e30476 0x242457a8cd50012)) (q (w 0x1fc28a8695083a 0x219c1e38ff90a1e 0x21e203fc007078a 0x1a5448480890b52) (w 0x245c5fb8515072e 0x161c239865908be 0x244c0ec86110c1a 0x1f6c0a289490476)))) (q (q (q (w 0x1c1e288670ae6 0x341c04488788167 0x1fc08d80b3000e 0x21d203fc1451292) (w 0x1e1c2fc8695191e 0x144c28683a50a2a 0x117c003857b0f76 0x1f6c43885890cb2)) (q (w 0x205441a40f98ae6 0x27b445289eb109a 0x3e404a812990f2 0x21cc43785670fd2) (w 0x3e608d88670476 0x2424098c47f0c8d 0x341c43c890b083a 0x4d6003803715fe))) (q (q (w 0x49c437807f01f2 0x52659a87d481f3 0x4d2098c41d0261 0x21bc03f80f90292) (w 0x1ef203fc12710ce 0x1ba443a841d14a2 0x5144a481291b32 0x21b443385670fd2)) (q (w 0x49c03f886f1036 0x167c403884c81f3 0x21bc68388791436 0x252407c800710da) (w 0x2e1207cc07f028a 0x21bc40a8835098a 0x25240a48ca310da 0x242a0a4c867028a))))) (q (q (q (q (w 0x341c36788790262 0x1c437803715fe 0x1fc09380f90292 0x206c6cc887480ff) (w 0x10742af40f990da 0xdc03f8864824f 0x4c66a6835680ff 0x10a455f836907b5)) (q (w 0x20d20a4c4c10976 0x22944f5884d100e 0x159c3f4887913da 0x188c5e888348297) (w 0x5143c2814b1cc6 0x4c20a5c86710de 0x1fc0a541318202 0x21e4446890a8297))) (q (q (w 0x20d466080d082a7 0x130c2ca884d102a 0x2cec01b886710f2 0x34643780070296) (w 0x52e44688bf0d29 0xfc27184c30171 0x8ec33d8b6a807f 0x1304007825e8173)) (q (w 0x6b41dc86591a32 0x8ec3798abf0e86 0x219c435887110ea 0x1f6c0a289490eee) (w 0x3e2bd87bb0ae6 0x5220adc1010fdd 0x1bcc3bb89490dd2 0x21bc43a888d028a)))) (q (q (q (w 0x3adc438807f10d6 0xf920b0c0d10bea 0x10ac40d902d0546 0x21bc01b8d4b0482) (w 0x341c43c84c310f2 0x21ac75b887102c2 0x3442fa807f10de 0x2f4443c4161800e)) (q (w 0x8fc31184c3106a 0x21ac2768aff1cc6 0x59600381450f0a 0x206c391893310f1) (w 0x36c43748d7d0856 0x1e344a4816510da 0x21bc433886b028a 0x1fe068807f02c2))) (q (q (w 0xfe41b487a31641 0x130c499823f1542 0x5144a484cf1216 0xdc03f886481a3) (w 0x5863b3823e80ff 0x4f408d817b0165 0x1c1e283c70a1e 0x2adc542848c8167)) (q (w 0x51405989490a2a 0x596437807f10ea 0x5dc0bd89090bd9 0x1474092416b806e) (w 0x1fc433816b109a 0x4960b2886d10de 0x1f920b2c5091069 0xa9c5a9416b8a56)))))) (q (q (q (q (q (w 0x89c77f8707062a 0x2c5c513838d038e 0x5ec40d8433149a 0x2adc41a816b109a) (w 0x1c443e487fb0fae 0x15bc2b389490e82 0x219c4378875028a 0x5aa092c12500fe)) (q (w 0x162c32c41738c2a 0xd6454087a30946 0x1c2c29481490982 0x25243bb8177109a) (w 0x12142b987db028a 0x21d4379888d0d2a 0x8ec54285f510d6 0x21ac43a86f310ce))) (q (q (w 0x526092886f00fe 0x5dc4ad85d502a5 0x524439800f00fe 0x40d20a9c12510de) (w 0x1bcc00781531676 0x494437886b10ea 0x3e003814910e6 0x21c447a82b30635)) (q (w 0x374443c9035106a 0x22346a54125806e 0x252455b8125206a 0x3c03f8875215e) (w 0x4940078d06824b 0x157a007c86f000e 0x213441a817b1212 0x219c43a8173156e)))) (q (q (q (w 0x5142b389490ff6 0x21bc007887300fe 0x2134154870e801f 0x159c3fd817b024b) (w 0x21e481a8b3c8293 0x2cc4354153906a 0x12340b6886d0a2a 0x206c41a84c50ece)) (q (w 0x1fc00788670292 0x21ac67f8eb28167 0x10ac43c86130802 0x22940b58319083a) (w 0x2cc0bb884d0e1e 0x52440d85670ff6 0x1c03f800f10ce 0x107412d886a8167))) (q (q (w 0xb3c6a5816d0a2a 0x5144a49035079a 0x52440d8d07106a 0x2cc03f800f10ce) (w 0x5dc09240b3800e 0x219c2b387fb0166 0x54a059c07f001e 0x1c0598dd11676)) (q (w 0x10748108878824b 0x213438788a502d6 0x2cc6e8812502ee 0x3c03f85670ff6) (w 0x117452340b390ce 0x4a46eb877903b2 0xdc3a1823b0caa 0x1fa42b7871110e2))))) (q (q (q (q (w 0x4d42b987db0ace 0x2cc007887310ce 0x2134309816a824b 0x1fec092817b1fba) (w 0x3c03f88670ace 0x117c74e85fe824b 0x1c2b987db0cb2 0x206c215870e8253)) (q (w 0x2aa20a4c18102ee 0x206c0bd884d098a 0x52441a855f0856 0x1fc43581451292) (w 0x1c2c14125824a 0x5ce003857c82d7 0x10620bdc0070825 0x1c2bf4195800e))) (q (q (w 0x6be00385808333 0x142a0d8c0070a25 0x1c20d41b5800e 0x6f600384168373) (w 0x29ca0e0c0070a19 0x1c40241cf800e 0x74e003860083a3 0x297a0eac0070c31)) (q (w 0x1c31341db800e 0x79e0038b9e83bb 0x18ea0f4c00715bd 0x1c5fb41ed800e) (w 0x7d60038a0e83e7 0x2fe20fbc0071439 0x1c57741ff800e 0x81e00389d28403)))) (q (q (q (w 0x35a2104c0071b4d 0x1c4ee420b800e 0x8560038e82841b 0x1bea110c0071c55) (w 0x1c57b4229800e 0x8e60038f62845b 0x3ce211ec0071ee9 0x1c758423f800e)) (q (w 0x9460038a588497 0x90a12ac00715b5 0x1c5d94243800e 0x98e003903884bf) (w 0x1e5a133c0071019 0x1c256426d800e 0x9ce003829284e3 0x20b2140c007106d))) (q (q (w 0x1c4ea4283800e 0xa1e0038c4e850b 0x30da144c0070b35 0x1c4c5428f800e) (w 0xa5e00382968527 0x2ca214dc0070775 0x1c7b0429d800e 0xa860038db2853f)) (q (w 0xdfa153c0070f15 0x1c21242b5800e 0xafe00387728577 0x1b4a163c0071ee1) (w 0x1c65042c9800e 0xb3e0038a60859b 0x19a209ec0070279 0x40d42494007800e))))))) (q (q (q (q (q (q (w 0x4d2168c181106a 0x14ac426817702a6 0x1fc43c82d10562 0x49404a800f0166) (w 0x40d40b6881a8167 0x4d641a887905a2 0x8ec34982cb0d69 0x49c543416d840a)) (q (w 0x5244a48835026a 0x1fc059886b028a 0xa52007c00f024a 0x8ec33d8cdf0396) (w 0x3e007886e80ff 0x4f2059c23b0a11 0x200a092c3c5078e 0x41c0c288350566))) (q (q (w 0x3ebc83a412790e2 0x9042a685e71036 0x21d44388879006e 0x253443c812710d6) (w 0x49e43a8af90f5a 0x30f405381850415 0x4d6436859f01c2 0x76442683191399)) (q (w 0x674080821b1116 0x21ac120854d030a 0x1eb4093886d026a 0x21d4438887915f2) (w 0x3c093c03710ce 0x1d0c4f68cc28293 0xaa0bbc86710e2 0x330442c82270566)))) (q (q (q (w 0x3de461e881b106a 0x1f9446f85150a5e 0x152420e810d109a 0x21cc3eb85c70646) (w 0x219c43a887110f2 0x1fec3e481450e2a 0x20d2086c0370ace 0x5fc07080071996)) (q (w 0x21cc43682f7109a 0x219c43a887110f2 0x15bc38881450f1a 0x43608685670ff6) (w 0x5ac05384dd0481 0x1f4420e8e27035e 0x21e4439886b0b8e 0x72e01b887510e2))) (q (q (w 0x3c0a4810d821a 0x29c1cd814c8293 0x137c170816b0332 0x100406787b0829b) (w 0xc6408382b190da 0xb2e01b8079109a 0xac642683190561 0x282c11d8aa71c79)) (q (w 0xac40808afd016a 0x4c40bf884d0632 0xb46433856f0e22 0x21b428a81db01b9) (w 0x1e442682f70fca 0x330401541db806e 0x21341eb84b90912 0x2e0c07481991f2e))))) (q (q (q (q (w 0x35b428a82a30616 0x89c39e835706aa 0x21d401b881b1596 0x35f2015c86b106a) (w 0xa5c14e80e30a2a 0x21cc0a681db0056 0xe94811402b8fae 0x1f543c386590236)) (q (w 0x15cc3ed87430476 0x38e439857b0f76 0x4f61e388d10279 0x2c447e845f0e9a) (w 0x145433c80e3019e 0xc643f2886d1f2e 0xac0bf884d05ee 0x21d443888730fae))) (q (q (w 0x1c542c9803710ce 0x1c440a2878d0f0a 0xb442b387fb0ade 0x210426d80dc8057) (w 0x3c01581488163 0x5260c2824081bb 0x7a454781030a81 0x11044a2822d035e)) (q (w 0x3c06581348207 0x902065c87901ba 0x21c401b8a5102b6 0x21ac0a4813590d6) (w 0xdc43888790196 0x43c08840cb801e 0x191c42c8b1c821f 0x43c0c288350566)))) (q (q (q (w 0x902088c8790882 0x9020a4c037018a 0x21b417b884d00fa 0x1fec088886b0292) (w 0x15bc2b3878d0e22 0x21c443c8873028a 0x32c088c03710ce 0x29a065c0dd001e)) (q (w 0xb2414f85350416 0x42ac6fe81d08293 0x26446d1903d1e2a 0x5240bf81850882) (w 0x29c08d81c082b7 0x117c05a8f150faa 0xac46608e63138a 0x5fc426831902b6))) (q (q (w 0xdc4338149030a 0x1104610831c8293 0x3740a480ca82b7 0x338442640cb801e) (w 0x179c07485150a6e 0x117c0788509106a 0x374411d80db12fe 0x2e443640db90ce)) (q (w 0x21e443389ed01b6 0x2cc6e840db9ba2 0x36c0c2883510ce 0x32c00780b390f2) (w 0x25041e7835481b7 0x376439887910ea 0xbdc42680e10b3d 0x213440a859e81d3)))))) (q (q (q (q (q (w 0x219c06e886d05ee 0x5143c6887310f2 0x159c3fd856f0e22 0x219c2f8894081bb) (w 0xacc01b856f0e82 0x21e406e8185106a 0x3740c280fb01e3 0x32c007887901b6)) (q (w 0x21d40768b3681b7 0x3c437887910e2 0x40b4137809e81db 0x574403816706aa) (w 0xe2452882e9013f 0xdc1e28e7b0126 0x24e007886f02ba 0xe9442682a907f5))) (q (q (w 0x219c0ae809f100e 0x24c4358e630482 0x159c0a287fb0eee 0x3b443c8871006e) (w 0x3362049c00f10de 0x328c54d41db93da 0x57404f8807074a 0x15ec3c4886d10ce)) (q (w 0x21e4049886d0b3e 0x39ea049c86f001e 0x398c311883505c2 0x5740988092813f) (w 0x48c3924093801e 0x3c049886f02ba 0x23bc1088cc68247 0x3c049815d0e6e)))) (q (q (q (w 0x48c04f409381da 0x3c2b9896b10de 0x130c51440938126 0x353458d8162813f) (w 0xa8c04f887905c2 0x64007886f1cf6 0x1fd412b400f8126 0x3c43240939a7a)) (q (w 0xa3c092400f806e 0xec12d8143180a 0xa2a01dc00f078a 0x1d0411d82f31d9e) (w 0x1af204fc56f0e22 0x27c0ea813d0582 0xc643888f970cf2 0x29040c289f10ade))) (q (q (w 0x1e408480b1109a 0xdc07888750d36 0xec4398867001e 0x27b442a8878813f) (w 0x289425c8941012a 0x3146cd88351482 0x32c04fc00f013e 0x76c03c82b081db)) (q (w 0x1f6c01b886710da 0x32c00780250ae6 0x1fec3f2402581da 0x1e442685670a46) (w 0x21b401b80db0fae 0x3c012886701da 0x1e3438882f681e3 0x5142b7884d0ff6))))) (q (q (q (q (w 0x21b407880d90ace 0x94076886710e6 0x40c0934025801e 0x57400782cb020e) (w 0x213206cc867004a 0x21b42cb81db00f2 0x1f6c06c803b1d6e 0x15cc3fd878d0e22)) (q (w 0x219c2b381450ade 0xee2fa800f006e 0x3c087802b0219 0x213403c887881b3) (w 0x27c43682f701d2 0x574433887301b2 0x5143c685670ff6 0xdc01d856f0e22))) (q (q (w 0x3a012c025001e 0x57409a403b8166 0x59204fc8790196 0x8ec05c886d018a) (w 0x21e404f8dd10076 0xee4338025001e 0x3a04fc1490055 0x662059c69b15fa)) (q (w 0x8f431a83011722 0x534059886d0562 0x5143c28867006e 0x3c04f869b1ba2) (w 0x2bf415840b38076 0x27c34d80b302fe 0xee433800f0076 0x3c01d81110219)))) (q (q (q (w 0x36c0ae80dc813f 0x2ce01d809f001e 0x2cc6cd80a70541 0x9ca05cc09f001e) (w 0x6640f384b91452 0xc6469e89408197 0xacc065817f109a 0x29042b78879106a)) (q (w 0x3c05980251b36 0x2e4433809f0076 0x9407d8878804b 0x25401540258172) (w 0x219a015c025001e 0x1d42b7874102da 0x3c01d802b0292 0x3e01b8865004a))) (q (q (w 0x9f45b18b3710e9 0x3c437887910e2 0xc4c064899e804b 0xae007886910ce) (w 0x2c2c3ac89490111 0x21a44338b6310f2 0x2bd47f9403b801e 0x3c3c6f38445023e)) (q (w 0x21a443783c70076 0xc4c2dc403b801e 0x3ffc0dd407590d2 0x111404b8083043e) (w 0x20d403a815d1bce 0x21bc01d88bf1512 0x21a4433831310f2 0x190a01dc00f10ea)))))))) (q (q (q (q (w 0x53c20e855d1a92 0x38142e2856b0906 0x1fa43c290050986 0x21ac2b38145133e) (w 0xc4c01588750076 0x21e4438886916c6 0x3c13e886710de 0x9f4007807a8057)) (q (w 0x314c047819e8077 0x8ac5c589a90122 0x271c4be87510fd2 0x159c12284bd098e) (w 0x171c3768af92146 0x1d6434831310e2 0xcc229807d0181 0x1fa43a0807f057e))) (q (q (w 0x428c2b3856f13de 0x1d443a807b82ba 0x9f45b1886910e2 0x3c433802b0076) (w 0xfac1cb85408057 0x11044a281af045a 0xae015887880ff 0x144044c00f10d1)) (q (w 0x2d6a047c8670bea 0x184c76f8b710a2a 0x76408d8609177e 0x21a41898aa50faa) (w 0x11cc00788670476 0x17d40284097811e 0x2ce67c805c813f 0x2cc59f40b982ba)))) (q (q (q (w 0x5740158097001e 0x361c4d240b3811e 0x66429b85330197 0x3c31e8a3b058e) (w 0xe6423140d982ba 0x66405382910cf2 0x21b46c8860b16d6 0x1d440078297047a)) (q (w 0x2a9420081d90ace 0x8ec05980d90626 0xac04b847310ce 0x2d4047815d0112) (w 0x2d401540978056 0x10dc32240b3811e 0x1d1463340d98c3e 0x184c23e40db8f8a))) (q (q (w 0x3763088609074a 0x12e45e78cc10e61 0x2f45e386c881d3 0x379a076cbcf019e) (w 0x9f400780b301fe 0x27c43440f1812e 0x1104163815d10ce 0xac04b80f101b2)) (w 0x27e01580b5001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(3,1013428677307007133),(6,1499250),(7,1581242),(8,1892535),(10,96722736083856270264033312),(11,129207717257351),(12,1892466),(14,72846303955385600410001523),(16,246),(18,9150666050929377624119),(20,8634071641874446803142),(21,1117021915640709175),(22,123708951314577),(23,596755109130410823075322404923),(25,105563586183201),(26,72846414640353093008728209),(27,1581239),(28,1013430325567782945),(29,136351924543520),(30,2434171436923296900330440819662900),(31,871584749913169902095523651616),(32,827043686533867342118183862342),(33,1414163272303001611),(34,8523404682182683713569),(36,556765093046626544839066376178954951622696),(37,74962256293718160636829811),(38,70730462468690554849042547),(39,8855446074957283205152),(40,4243228554251785920544),(41,1040451924674601105),(43,767553654031619006307045310504),(44,136343804387383),(45,1053962167290486863),(46,8302025738899659399201),(47,70730646958599258543751206),(48,1035941726030602337),(49,1630361895557357613),(50,12550545441),(51,931039112868096022658864177225),(52,36574249190831991028121632),(53,1085491220019650705),(55,4280131049598526881824),(56,614090803668837668371406192737),(58,74961887183138571717926968),(60,9187491972435922043037),(61,40047557390586961189023989515581579297),(62,132506251927705),(63,8892389113149386915996),(66,36271980955053267146465312),(68,1523776),(70,72543150100193774236336160),(71,1058448174731419680),(72,940948080690393988921551192117),(73,299616552598978337481368731703),(74,2040039),(75,1080993118621745207),(77,11806425149669825126432),(78,102816485187731),(79,1058472370162319415),(81,2039991),(82,129204898660494),(83,15101305032),(84,986401031759044747),(85,28110587807869520008265734),(86,931005871798895170287752036407),(88,1121520016971915424),(89,1058472368751960096),(90,2039922),(91,1013430327178698897),(92,9187491972435854729249),(93,8043627195683057139855),(94,9187586551326027489394),(96,83572547919905),(97,4868357728519060090176055615643680),(98,1085491219952836761),(99,8670987648018660417692),(100,4464621029226963197985),(101,8301989711202152054817),(102,16577388658),(103,16712130674),(104,299615947840961173878091366432),(105,377),(106,66498779238556251163148428),(107,29319845736440270149992480),(109,68623667182174859123574526721586061362),(110,71032730596343301026758716),(111,1013423728565158033),(112,123708950945945),(113,4746628607064708330525899696332855),(116,5050857318948247723758379613249568),(118,9187564028380088311922),(119,102816485367922),(123,103371644061222677013790742),(124,12987588811658525155360),(126,119858982486137),(127,132505044172945),(128,129208052883629),(130,9150621012183183966323),(140,436884900130562074),(148,66194370739048437453832234),(149,134704470073458),(160,1108019663919792242),(161,123709286916303),(162,428),(165,8855446081557708415008),(167,5030513005691289219620038314164303),(169,1116976278189908023),(170,13624492171),(171,9150269674231335542840),(173,9187564042676491477199),(175,11806997176647462387744),(176,4206294546353446502432),(177,123155772538913),(179,85771571437601),(181,123709555343520),(183,56630151036942),(185,123709823844560),(187,111834788953382527723003959),(189,114363102478534),(201,222104838832168),(202,114363102445710),(204,123709823844512),(209,1751929944545746950),(214,13355924648407215857675),(215,123709823778976),(216,120410617757850),(218,120960977617098),(220,113813011087502),(222,114363102478478),(224,120960977617050),(228,36271648864110448331882540),(229,74962256307231161159631041),(230,1099002567986659442),(231,1013430876196315281),(232,1035942277397692616),(233,70730278001253119375802483),(238,990912328773484659),(239,2140056523923073073162),(240,94911671576630870917136428),(242,13892952203),(245,74960485185570012056141846),(246,986399381619105906),(249,130306826453197),(250,990912328639144083),(251,1085481323139809415),(253,842271545871089778),(254,2250764014361141116938),(255,986403230916870298),(256,986403780672577675),(257,299616248522722925113529073690),(258,15705333875),(259,1040445877024571527),(260,1085491220020134100),(262,8634062630277010899082),(263,135804921471090),(265,135804921208946),(266,1058466323049701515),(267,136354072371232),(272,8855450582408893153424),(276,1035941727305842822),(280,4132304886632550826000),(284,123709823328401),(287,123705595469969),(288,819738703186157647),(289,1035928528602734689),(292,819754100241612915),(293,9150598484838728335512),(295,102816619585650),(296,614088989948012804407853056152),(297,102816350888050),(298,986399382491603098),(299,1693419988130136120),(300,1693419987324829752),(303,1117024664419754081),(304,63145794026134200302842725932959539257),(305,8892384605701536342214),(307,130306826412147),(308,74962256118053579940102176),(310,129208052998283),(312,990912328303599755),(315,123151544098849),(316,1121520566727778418),(320,123708548259985),(321,70730241049186286936604787),(322,8634058125027579117706),(323,8634062628076712550547),(324,113811735666827),(329,986399379404505203),(330,1693419988130267192),(333,8523382166934332252302),(339,940943845724080294948726726754),(346,579425459663898580503449682054),(348,8670987648568349089959),(349,1085491215993086097),(351,132506252345504),(352,120410819158130),(353,36269877760486248263516184),(354,702645111263723552),(356,1121528813467205789),(358,100616522113121),(359,990912329109028979),(363,106115490029721),(364,136904231624762),(380,544998784078979163),(403,869297544567799922),(408,9187496482082192269426),(409,869293695672983697),(418,120410684416114),(421,135803847467122),(442,8560329705973458714759),(445,132506990575761),(446,14020034461607198728221),(448,13577884607723579703375),(453,297139765530791377438882824240),(462,9187591041181961060522),(465,57181517660198),(475,1053957225595887754),(476,1630361895557636173),(483,14698537099),(486,1117015867521171488),(488,1080969473349353504),(490,105565599793213),(495,129205167079578),(497,208914457788476),(500,208914994790460),(501,16175046861),(502,292766415063351321),(504,129208052793517),(509,1504246261309063238),(512,8043483040905179914295),(516,1085494518957596841),(531,8670811972445465002098),(538,106115422748825),(542,123155772473377),(543,1035947774888009816),(550,1117028512710443123),(552,132506654941329),(556,136905641074802),(563,7261716727097430491967127309467727),(569,15436898419),(573,123708951158898),(579,1058470171877425339),(592,1085496167889502380),(595,9150602976892342558834),(613,30790016974870),(626,123708011643025),(632,1558296054712647754),(633,1392679),(639,4464621029226963468367),(666,1121528813467689120),(675,106394622638975222121504800),(678,13208985781440458899494),(689,105563317993505),(691,413),(693,66528238829624),(695,432),(697,420),(701,416),(712,424),(719,83571004629047),(723,8043645190834743615543),(727,135805324288142),(731,124807925784691),(732,74961665822243220898676768),(741,1053962173397303378),(743,1108009763550158962),(755,123709756219537),(775,284745856257174233466464870422),(781,4169455099202062680104),(782,33853944816841031007174696),(804,119860794843279),(805,950359589014364275),(813,68312389427989571186147442),(814,8634112159971267207218),(819,53332220182560),(821,1013423729370464327),(822,1121520564580032626),(823,842273196212314227),(824,4990044759108075033841701747089430),(825,1121502422638067854),(826,517972787932479526),(831,846779544618713202),(835,297140067983800868063471370289),(840,136355885293683),(847,123708011454487),(855,616564265563687257995042103411),(869,9187577554574281023641),(874,32989308665882),(876,35738154827808),(879,616568497357498761055971893363),(888,11806461178465904492561),(891,1013430326574817395),(892,9150638966101775188028),(894,216055242899462),(895,2170458015767001613509831021527057),(896,136349642924089),(897,222652312666118),(899,224853617901608),(904,3547451),(905,517972787932512298),(912,216057524879400),(921,3910943954999190028298),(924,11437526296992653131814),(925,3383607),(926,14020394778715856134236),(928,3547447),(929,128650578813027),(930,3383611),(931,3416379),(932,12766200854575686836250),(935,1085494518957588649),(938,36574286156377732552253472),(941,3547457),(942,1441187618846343216),(944,106115288629401),(946,224306009833544),(951,846779545558401138),(955,3514703),(956,126456052400296),(959,129207784562827),(962,3514711),(963,1630365194696540234),(964,3416411),(966,3514715),(969,222659225526348),(976,481941791085035599),(980,1666398390298755122),(981,3449191),(982,3481959),(983,8486430115496465662086),(988,35738087718944),(989,3416427),(991,3481963),(995,8634112174262502154254),(999,62129588273200),(1000,131948576833616),(1002,517946946456313882),(1003,16108044397),(1005,3449203),(1008,66527433523256),(1017,129205166981262),(1020,11806208973589243494429),(1022,9150670556728430788776),(1028,1017933924591100018),(1033,846779544820039794),(1038,11806758473767282212896),(1052,9150670556728430895276),(1057,9150670556728430928040),(1061,136354475475033),(1064,36271980955053267146473504),(1068,16644243545),(1072,1035941176878358592),(1073,123158188490785),(1085,579425458704555253046377447483),(1097,117277610963797497126060049),(1113,63228093358106),(1119,15034171485),(1125,11806461178467179749408),(1127,1085496718316118186),(1133,842273747645841542),(1139,842273747041992818),(1140,35737349390365),(1141,3449209),(1142,1121502422638174368),(1147,35737886392352),(1148,13872496542763753201752),(1152,105563586494497),(1155,123157852200993),(1157,66526963695648),(1166,130307833036989),(1168,15503335559),(1173,486447589735653418),(1176,12766200861180407210010),(1180,5906153494),(1187,1117024664621293736),(1189,1445722007349723168),(1191,12618117938603604172822),(1193,4280058992004488953888),(1196,869297544567668850),(1198,102814874558598),(1200,1013431426891784399),(1202,13356523701925722153039),(1206,1657456619972001840),(1210,16643792985),(1212,1117015865104736310),(1213,6899902032168378056819),(1214,3416445),(1219,102815814008966),(1224,16510623951),(1225,113259563843727),(1226,508942496047562769),(1231,35738154893344),(1234,105563586428961),(1240,123159932698656),(1241,8634112177563386011744),(1245,13893066891),(1247,12282306702),(1252,123159933321309),(1255,4169401060404111040544),(1256,1053962173397491738),(1259,13873068562588726337592),(1260,132506856521900),(1261,62129588371516),(1266,1017933375104016498),(1267,6368825186185023938097789209231366),(1268,1918659564040838266886),(1270,16643956851),(1271,3416435),(1275,132505379938511),(1277,129207784136843),(1279,129207784038539),(1282,128657490829387),(1283,15772115086),(1284,105565331071033),(1285,16712130787),(1293,1585333595797717021),(1298,1085491220020134095),(1301,85772108693537),(1302,7084391982655930638369),(1304,481935193209544730),(1309,136904298930380),(1311,292766964819165209),(1312,123709890977992),(1314,8634112159971199967296),(1319,8892398120348642025670),(1321,136355885252797),(1322,132506252378321),(1325,108203325485551235583762470),(1326,869297544030929050),(1330,13651644583316340760626),(1336,1107986125795041427),(1338,1121520016837492759),(1341,72542264336719364770725942),(1343,343),(1345,1441187618644819997),(1351,123709622419609),(1361,109412029908202684592807978),(1362,35738087735338),(1365,869298093719552153),(1367,13892927633),(1371,12987377111140561461345),(1373,66528171753532),(1378,8892317018168329642123),(1386,35738087784480),(1388,1108012517094449287),(1393,106115422748829),(1395,1116998272918454304),(1398,9187586568370404130969),(1400,73752592536779443454320793),(1411,1666398390298886194),(1412,1035948324778795213),(1413,1441187618846343200),(1414,1116998273389215776),(1427,11437819058456290058278),(1429,126456388042925),(1439,113812339654689),(1440,113811735674913),(1441,611613110053923000891658068168),(1442,1441257446357532720),(1446,11409776786),(1452,4381495706021261461097490666356870),(1457,136352328237113),(1458,1558308699095932954),(1462,74962256307210263055564860),(1464,59379802447931),(1466,14020070494803673833564),(1467,517976086736068650),(1470,4464621025926280839200),(1488,11806461204855794393129),(1502,75263786704774878870053000),(1503,1080993118353334442),(1511,136903761952921),(1514,131957167767739),(1515,9113745542833059258569),(1516,12987016787981637378080),(1539,36574249231379233027620896),(1546,1842034374364004401),(1551,93702598165047054264844328),(1552,136905372598473),(1553,1121528812595175628),(1557,842266599142613106),(1559,508960089508675613),(1573,128108541165738),(1578,72846414743959527830970568),(1583,846779546565034118),(1586,1163307),(1589,1013430325232271517),(1590,123709890822301),(1592,102816485294234),(1594,135805324288170),(1596,11141259399),(1608,1112509519048122522),(1612,11806461178467112640544),(1613,106114214789273),(1618,13892894865),(1619,9113741025488798302407),(1622,1049465169229701254),(1625,15503540393),(1626,103366643761299),(1631,10469515325),(1632,12215058455),(1636,8670834508587825594522),(1641,127005942538390),(1647,11437499272096421175334),(1648,544998783004925981),(1649,72544183117861903179186236),(1654,544998784414605372),(1659,128108541304966),(1665,129207784546474),(1677,12617998506),(1685,109412029935226482185691215),(1692,102816753819818),(1699,4464639043075850993704),(1702,136902151184556),(1703,123708950913169),(1709,8670987648019868377226),(1710,129207784521915),(1712,9113745542284175786150),(1713,102816753746090),(1714,129205569806496),(1715,121510666248348),(1718,136902151053472),(1725,11342585991),(1730,93469830946951),(1731,123709286916241),(1732,1237127),(1746,123158255870139),(1749,136904298848439),(1751,132505379938449),(1752,14630527069),(1757,113810863341714),(1761,131954281414705),(1769,15637749902),(1770,1085496166010282144),(1771,136905372811433),(1776,134705946517685),(1779,123158188392481),(1781,1711429987989159996),(1782,72846525442438367859490988),(1784,1108009767442727026),(1785,13208386729564038815782),(1788,1080969473349320736),(1789,13892919431),(1791,136902151069856),(1792,8264686344354639839264),(1797,9150666030035837780000),(1798,71032915230467808044458118),(1801,120409409421345),(1826,15772123323),(1827,981870491076845706),(1829,1013430877135913114),(1830,8892272009660383592600),(1831,106115557187752),(1832,129207784661131),(1837,129758144512187),(1841,15436726343),(1847,136902151209129),(1848,8043694750228364476572),(1851,986403781008244890),(1861,1558308699096301594),(1877,132506722246863),(1879,120409073991835),(1885,123708011520153),(1898,120409208348827),(1900,85768014356507),(1902,9187577554574280925337),(1907,136901614207129),(1909,1540357530223050834),(1911,8744693534779314937998),(1913,11342561415),(1916,132506856521915),(1931,13892927627),(1934,13892894855),(1935,13893034119),(1944,1085496716705767594),(1954,1035951624051876045),(1955,74659471382438652375736473),(1959,12953493683),(1966,1013430877135978650),(1974,108211921663782136115421222),(1985,1121528812594897041),(1989,13651108587333000847410),(1995,63779258589244),(1996,11409694859),(2000,927834992129736838),(2004,7084391996402779259034),(2011,927827290380312637),(2021,8670811988389457379462),(2047,936836693692129415),(2050,13872496536165609381943),(2053,103916399558813),(2054,1080992567254687822),(2056,13651108582384392953911),(2057,132506856521917),(2058,1053962166686457949),(2074,136349643186265),(2075,12953542829),(2087,12282314921),(2092,132506856513705),(2094,13577312603838505033745),(2103,127007485935751),(2118,224306882355276),(2120,1117024664621293710),(2129,3408064),(2130,123708950970513),(2131,1053928081825964123),(2137,123158188458017),(2138,13577884630817484636257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe945b8827707f5 0x76430486110c26 0x5143bb8869154a 0x219c43583690476) (w 0x27c007808f10e2 0x23e01580b508e6 0x39c09680010e31 0x132c36a804301ca)) (q (w 0x1002000c56f0e22 0x57429a886707aa 0xac04b808f0166 0x2cc0ae82c9001e) (w 0x2d404b802b011e 0x130c134402b8056 0x2272047c87910de 0x15a046c8a7011a))) (q (q (w 0x337c187830d037e 0x15bc3a0899f11ee 0xc3c02140578476 0x69439686fd0e42) (w 0x3942e9867d164e 0x15ac3a3874101ce 0x428c2b784cb0fc2 0x130c04bc23b001e)) (q (w 0x27bc25287a8813f 0x282485184cb012e 0x8ec007886904fa 0x166443c887510ce) (w 0x24a059c02b012f 0x21bc26189ed0626 0x21a413e88791412 0x134c1f080da8127)))) (q (q (q (w 0x1bc4a98751090a 0x27b464c831300d2 0x18b42fa807d106a 0x782037c23b10f2) (w 0x1cbc39a8c1f0322 0x1d1439c80130e06 0x1d44090811d0e76 0xc443fc860f0406)) (q (w 0x16642fa806f109a 0x92a009c23b10f2 0x574060845308a2 0x1f415d89a480df) (w 0x4c0ae806f80de 0x282443388690126 0x3c015827d10f2 0x6401540138166))) (q (q (w 0x25401540138026 0xe1c02040138026 0x2cfa015c76d0eca 0x145407140418172) (w 0x21bc43a8313139e 0x4c044886710e2 0x2ce1d281bc8127 0x219c11d809314c9)) (q (w 0x24e00985730fb6 0xc4c1c583430001 0x19ec340886910ea 0x1f6c2c486552022) (w 0x218c0a3823b0ae6 0x24c439887110ce 0x722049c013001e 0x4c43940b9844a))))) (q (q (q (q (w 0x36e1f6883481b3 0x179c071c31302bd 0x21a42b3875101b6 0x36e4338093001e) (w 0x21c406c8f8b10d9 0x8ec06d85730fb6 0x34ac45040d990ce 0x227c45188991136)) (q (w 0x3c020817681b7 0x6844f440e58026 0x19d42d084690386 0x18c0d686590d02) (w 0x2284522887b10c2 0x1eac13e889f1132 0x1f6c11d857b0f76 0x1f6c0bb40638ae6))) (q (q (w 0x172405540e78ae6 0x1f546f583a90342 0xc4c3c386750b42 0x19644358e63035a) (w 0x1eac2b387fb0b12 0x1f6c11d857b0f76 0x21cc43888750ae6 0x1f6c04980e500c6)) (q (w 0x4c06c88670ae6 0x3c5b14063801e 0x24e2cc805704fa 0x2d8c437809f10e9) (w 0x166413e800f10f2 0x254433808900c6 0x2e45ec409f80c6 0x21d443587b9216a)))) (q (q (q (w 0x1e54031859910de 0xabc00985670f92 0x19e457640ab854a 0x273c6d883e90536) (w 0x21d418986150106 0x2ac071886f106a 0x159c3fd8751001e 0x15c15682a300a2)) (q (w 0x224049869b0b32 0x1002028c06310ce 0x20d4189823f0bce 0x15c156805101c6) (w 0x166400788670112 0x1462b3875100c6 0x158a02bc09700c5 0x6bc26f84d51b0e))) (q (q (w 0xc4c6f585150332 0x22402b887310ea 0x5740078867013e 0x4c2b387fb00a2) (w 0x14400c802480a3 0x13641608af0804b 0x14e02984590a72 0x23340d083670b49)) (q (w 0x1ccc4f3861b0c5e 0x89434380850a4a 0x1eac2b78711139e 0xa9418987b90ae6) (w 0x159c3a88b0b0556 0x233413f8f6c80af 0x214021862f0f4a 0x1c4402b8687182a)))))) (q (q (q (q (q (w 0x1ee42b987ab0ade 0x1d4458582a50626 0x12ec02440438ace 0xda40b0908d0982) (w 0x14402188748093 0x94353801310ce 0xac80640438112 0x2114415866700a6)) (q (w 0x149c318901510ba 0x21429585250a36 0x273c4ca8687182a 0x5143bb87b90d4e) (w 0x267c15288750626 0x14401280430626 0x4c433808907da 0x4c43380510186))) (q (q (w 0xae04480250d4e 0xd0c34382350001 0x276c2ae851b0f9e 0x21d418981690c2a) (w 0x224015886f10e6 0x14400980250d4e 0x16456a400190ce 0x21d40428872804b)) (q (w 0x219c044803b0d4e 0x1f82015c01300a2 0xee43c987650ba2 0x30540c984891a8e) (w 0x37ac2cc82251f2e 0x2d145d083130122 0x21a443a887300ea 0x219c13e8b6310f2)))) (q (q (q (w 0x3c851897d0f76 0x4c2b387e90ea2 0x66453a84ca8087 0xf428a8265046a) (w 0xc4c30a83e31f2e 0x1a9c43a886910e6 0x3c851897d0086 0x4433805104fa)) (q (w 0x6009802b02ba 0x1de2015c01301cd 0x21a455281d91bae 0xac433823b04fa) (w 0xae00780130002 0x10dc32283e703a1 0x21aa01ec0ed06b6 0x3b401e83d70092))) (q (q (w 0x20d415182a50556 0x21c443983ed1616 0x22401286a710de 0x159c3fd87510056) (w 0xf600088670026 0x3b405e83eb0411 0x2c2c41a82a309be 0x22401280cf07da)) (q (w 0x159c3a8802b007a 0x308a012c00110ce 0x2dc201ec9f71612 0x8c40a786170aba) (w 0x71c2b586850d06 0x4014261875d10d6 0x21e45b180350116 0xcc6f3887110de))))) (q (q (q (q (w 0x1fa43a8862d04fa 0x4439815d0ace 0x22401280130056 0x22021c867001e) (w 0x18a40f980a9068a 0xdec7c18c211ffe 0xcc0ae82791b5e 0x18a2024cde72166)) (q (w 0x1dc77780a100da 0xeb420e816f0c8a 0x21ac024886d0f42 0xcc6f38871006a) (w 0x3c439815d0b26 0x4c015800104fa 0x21c201ac043004a 0x3c5b1887900f6))) (q (q (w 0x219c044800104fa 0xcc1648035004a 0x940ae802b001e 0xafa012c001006a) (w 0x7e44ec402b88a6 0x71c12b86850462 0x5c480284c30b8a 0xd62b387e90c5a)) (q (w 0x21ba021c07d1349 0x21e45a2803500de 0x3c012827d16c6 0x4c00085670ea2) (w 0x6044803b02ba 0x600080950049 0x2194009c25f10dd 0x18443740258002)))) (q (q (q (w 0x4432803590f2 0x334c0758e0c8077 0x21bc5be82a30e02 0x219443a887910d2) (w 0x12601d800f0002 0x124102804b10c9 0xec00c803b0002 0x12e00088648093)) (q (w 0x12602580a30091 0x1461e388090011 0x240418a710149 0x1a7478f8de72166) (w 0x2194007826d004a 0x1c4a029c0010092 0x20c11483a518ca 0x15e78f8de710e2))) (q (q (w 0x16610e82b50509 0x144198819b03ca 0x379c04189bf00ae 0x14c43980250b26) (w 0x1244328f1f001e 0x11443240518002 0x124028800f0002 0x1c0442c8258808b)) (q (w 0x21b47458ed901c2 0x5c11483a5078a 0x171c4338869008a 0x1e34438887510f2) (w 0x3c2b387e9028a 0x20c07140498096 0x219c2b7875b0092 0x12c051800f10d2))))))) (q (q (q (q (q (q (w 0x126022804b08f6 0x23e428f84c704c1 0x119427889ed13ae 0x21e41d283c510da) (w 0x1fec3f487c910d2 0x1e3400788710ace 0x3840604051828a 0x21d4028802d134a)) (q (w 0x124007804110d2 0x4432800d008a 0x1c04070884c8093 0x20c1e88df90622) (w 0x1eac6f9819d043e 0x21c443a85730b8e 0x21e4434886710e6 0x36ac0248045001e))) (q (q (w 0x12c006804b008a 0x171c6e1896c80a3 0x1f24852805390ea 0x10443c88710ace) (w 0x3c024805102ba 0x26440224049808a 0x116024804b0d46 0xba024c0a30095)) (q (w 0x11041898abb0a2a 0x21e401d886910ce 0x12c0518045001e 0x12c008804b001a) (w 0x21e43808156805f 0xa0405382388077 0x44432403b8076 0xec43440458002)))) (q (q (q (w 0x96012800f10e2 0x159c01287c90701 0x21c42e3802f10d6 0x21d4022800f10f2) (w 0x9600088650146 0xee12182cd18f1 0x21ba025c02b0049 0x219443c804b0076)) (q (w 0x32022c0450002 0x4432887900d2 0x3c434870110ce 0x5d40be886f206a) (w 0x242c4374045808a 0x1f4437842b10f2 0x206c017886b004a 0x1c045854045808a))) (q (q (w 0x219c2b38751008a 0xaea022c00f10d2 0xec437804b8306 0x187403387648077) (w 0x33841f4852f0a5a 0x25f4438862d13da 0x23ac2c887ad2146 0x206c11187070ae6)) (q (w 0x443287010076 0xaf415b86d9004a 0x21a44338311133e 0x2194006800f10f2) (w 0x11442680110002 0x379a022c00110ca 0x9401d80518086 0x4007886510f2))))) (q (q (q (q (w 0xac2b1403b808a 0x574012800f2166 0xbc00e800c80af 0x15c01d8051004a) (w 0x40078865004a 0x3da000c049008a 0x2007c1450f0a 0x2f54000401d85da)) (q (w 0xc22017c473004b 0x40f883031daa 0x2f5410980208077 0xee000802f0076) (w 0x8740f680870011 0x40f889bb078a 0x41e28d5d08e6 0x12601780b4808b))) (q (q (w 0x296a028c44d0041 0x192c106405789e6 0x463883090cde 0x7416c805080c3) (w 0x21d45bb887080c7 0x2034c87300cf 0x3bc000406d848e 0x1d6196800080df)) (q (w 0x203dc1f10001 0x4ec000407d83f6 0x22609c8000810b 0x2045c1370001) (w 0x4cc000409185fe 0x25e19580008127 0x204fc12f0001 0xc1c00040a18606)))) (q (q (q (w 0x29e1828000814b 0x2054c3090001 0x78c00040ab849e 0x2f60f780008173) (w 0x2060c2530001 0xbec00040c3849a 0x38e197800081b3 0x2072c2fd0001)) (q (w 0x7b400040e79376 0x3b60fa800081d7 0x2077cc2b0001 0x80400040f1996a) (w 0x3ee336800081ef 0x2081c66f0001 0x297400041079a36 0x4366ad80008213))) (q (q (w 0x2087c7f30001 0x85400041119a72 0x47e7388000823b 0x7f2090c01d03bd) (w 0x393c0004123803a 0x49e6d28000824b 0x2096cd630001 0x2574000412f9d5e)) (q (w 0x4ce80580008263 0x209ac4a70001 0x3f2c000413798be 0x4ee13880008273) (w 0x209eca2d0001 0x207400041499026 0x53e3b78000829b 0x1bfa0abcfa90001)))))) (q (q (q (q (q (w 0x239c000415f803a 0x31e063800082c3 0x20b2c3df0001 0x35940004169850e) (w 0x5c672d800082db 0x20bace450001 0x281c00041779df2 0x60e81b800082fb)) (q (w 0x20c8c39d0001 0x3b5400041938ce6 0x6864bd8000833f 0x20d2c65b0001) (w 0x121c000406580ca 0x6f66358000835b 0x205dc0bb0001 0xc9c00041bf92b2))) (q (q (w 0x71e6f080008387 0x20e4c4350001 0x332400041d1884e 0x76e4f2800083ab) (w 0x20efc2a70001 0x31c400041e191da 0x7964c3800083c7 0x20f3cae30001)) (q (w 0x19fc00041e99656 0x7be6ea800083db 0x200ec01d05b1 0xae400041f1920e) (w 0x7d646d800083e7 0x21ca000c09d0001 0x19e0ec80670076 0x87404ec08307a1)))) (q (q (q (w 0x4174557881a83f3 0x21d4434886f10e6 0x18c03385670f92 0x13c43741fb8076) (w 0x7ec03081fd8116 0x77a033c03b00ce 0x218c438808b0b12 0x18c033887510e6)) (q (w 0x159c2c887fb0f7e 0x37ec0a740638076 0x19e04580970292 0x79403e83450349) (w 0x21e450d884c8293 0x1e54047886f00ce 0x18c05a80630ace 0x21e4068887280cf))) (q (q (w 0x21bc0ec84ed10d6 0x2d401d806300ce 0x49c04640d180c6 0x21e4052830b1196) (w 0x21940fe85670ea2 0x21cc4288868811b 0x294185801d10ea 0x22c02741df8d4e)) (q (w 0x19c046886f03be 0x13e031803b01a2 0x19e43880c910e9 0x13c046c86510f2) (w 0x3941aa40c990de 0x77e0328de681a3 0x242f581a903ad 0x17f41d280eb04aa))))) (q (q (q (q (w 0xc430a85910f7e 0x379c43a808b1dce 0x66c6b680332166 0x5740ec80b9017a) (w 0x45a075c0fb10e6 0x1f4079813b179e 0xb8c0188d850a2a 0xc2c071819b13b6)) (q (w 0x22c05280a901de 0xcc8598de710ea 0x32407d80eb003a 0x18c027815d10e6) (w 0xa0a018c03b0b26 0x4c018403b817a 0x3baa009c0310146 0x5143c2803192ea))) (q (q (w 0x18e08c8868809f 0x27dc0fb8b0906c1 0x2402780c9810e 0x117c1a282c110de) (w 0x14405e8013034a 0x732027c07b0b26 0x3240cd82c10256 0x35ec3fe40eb9bf6)) (q (w 0x159c3ca808b0a8e 0x13c044800901d6 0x7a42c98051017a 0x13e437807b0026) (w 0x3ce46289b30251 0x117c53f803110dd 0x1f40a78dfb041a 0x13c04880d900a2)))) (q (q (q (w 0x752027c07b017a 0x36bc04c853902da 0x264c05f80ed0c8e 0x82076c17d0342) (w 0x101432340fb841e 0x2fc10e8e771896 0x4660d080610152 0x4a6050819f0151)) (q (w 0x3dc09dc34b0041 0x8740d4800900aa 0x1bc060819b0436 0x7a402780510252) (w 0x312c07681d0809f 0x2b1410e808102ca 0x42cc4318de70116 0x7a403d804502da))) (q (q (w 0x77a037c15d0026 0x57403780c183de 0x592027c013009e 0x312c097807b01da) (w 0x33c0f4807b008a 0x1be02780130042 0x44c02fc2c500bd 0x1d603a8275031a)) (q (w 0x4540c781510589 0x29c119826b01e6 0x6ec011801b00ea 0x101410f8193033a) (w 0x10740ff85c50d72 0x375c32286410336 0x4640ec80ff03d2 0x18a40398021019e)))))))) (q (q (q (q (q (q (q (w 0xf41ae835f1922 0xf1c010806f03d2 0x8e009804f01fe 0x6c0c6811700bd) (w 0x171435b86b9033a 0x362478e8193083a 0x3fc06786450c82 0x213200dcdfb010e)) (q (w 0x18a400d403d80c6 0x7a400480c906be 0x13c009802100de 0x8c044808b078e) (w 0x6c00e8de68037 0x6e009804f01fe 0x17941bd826706c1 0x146eb81770f5e))) (q (q (w 0x40c141820d08de 0x4c011c021019e 0x17e037801b009e 0x22c00e803d10dd) (w 0xf6027805f0236 0x74431808b0045 0x13c037801b007a 0x11cc0f9401b8026)) (q (w 0x4bc03d81610436 0x28c01a403d80f6 0x69c14c404f8036 0x30c0b487fd1072) (w 0x2e405e805f8506 0x2c1a031c0a3007a 0x86c16682331366 0x1f6c03188790152)))) (q (q (q (w 0x3401e80a30ae6 0x13e00d8013009e 0x6cc6c488390531 0x2d3405c809103ca) (w 0xf4051804f0112 0x282009c0130036 0x9c142401b8616 0xf60438f1d004f)) (q (w 0x15c45c861505f1 0xf409381ec809f 0x23c03d80e70026 0x87202bc08d00a2) (w 0x18e0778009010e 0x39c031805710dd 0x253c056405780a2 0x1be43288711982))) (q (q (w 0x21d443884ff10d5 0xccc0b140758986 0x1d443c40ad82ce 0x2aaa02bc86f00ae) (w 0x2e400983cd156e 0x15c2b3879501ca 0x1d6046808f10ea 0x21d2046cb0d02e9)) (q (w 0x1eb443c8873009e 0x5d2027c02f0b22 0x20c07c40c9824e 0x21c01340cf843a) (w 0x284078807d1b76 0x159c3ca80ce804f 0x379a03ec0750026 0x4c421e40cf955e))))) (q (q (q (q (w 0xe8a079c0870106 0x21c443a819d0b8e 0x942c380f3021e 0x60c04b80ac81e7) (w 0xf409e40ad8386 0x3cc0098027015a 0x1d443c807d009e 0x13e02b801301ce)) (q (w 0xfa03ac9fb0219 0x13c00985670f2a 0x22a423388bc807f 0x1f6239846500ea) (w 0x21e40cd8c9b00dd 0x57403d81010386 0x1f42b387e903be 0x1eb40a287850062))) (q (q (w 0x19c03840318b22 0x13c01f88650062 0xc643780570026 0xfe03a81030219) (w 0x10742fc80830165 0x21cc3eb80f90e86 0x159c3ca88711362 0x11cc01285910f7e)) (q (w 0x52c01880b50026 0x74434404f8026 0x21bc018804f03e2 0x5f43248646803b) (w 0x21a44a580148063 0x21946d880c916c6 0x3b7200ac01310f2 0x13140c88835038e)))) (q (q (q (w 0x3a406e80d70616 0xe944368db108ca 0x2d450586111896 0x1ec79880150042) (w 0x564378013003a 0x540ae816d019d 0x11cc01f401580f6 0x84c7d08164807f)) (q (w 0x191c00f81ad0132 0x86c0be816d1896 0x13e01f807b0042 0x4c00e8015011a) (w 0x4c00a803f016a 0x20409881d080af 0x218c6f38f99043a 0x5401f804f00ae))) (q (q (w 0x5600e801300f6 0x13e0f48c4b13b1 0x375c6a6812506a1 0x84653817a80af) (w 0x2764322862907ce 0x4c4d8841d03d2 0x379a033c01d002a 0x3fc033815d03de)) (q (w 0x85a033c015003a 0x172a037c86f0026 0x2d44368db108ca 0x19c009806f10de) (w 0x5740604067802a 0x5600e801500ce 0x130c21f401d806a 0x19e04f8008806b)))))) (q (q (q (q (q (w 0x74009803510f1 0x28c00a800d10de 0x560828013802a 0x65200ecef30335) (w 0xd60a1836106e6 0x1be29982c11eb9 0x5247a280870069 0xf1c02280630b26)) (q (w 0x3942038c01300de 0x86a03ec11d01f6 0x5f403e81d1003e 0x2f40a4401f80f6) (w 0x23609d80a880fb 0x14400f859300fa 0x2b40aa81b0815b 0x164c03e80ef0012))) (q (q (w 0x72056c051003e 0xedc0b940b3837e 0x6742a640c19c96 0x1ff42c887ad043e) (w 0x30429b8157032e 0x5143c28eeb0972 0x7c001820d08be 0x2e4059801300e2)) (q (w 0x83409d8051015a 0x1c400f80ad0006 0x6140e440b380a2 0x295425082088193) (w 0x12e442c80c91c16 0x2cc0408a7f1dd6 0x2e4106845f00de 0x1c400f80ad0006)))) (q (q (q (w 0x834046801300a2 0x1c400f80ad0006 0x312c755400380a2 0x206082803e80df) (w 0x2364ec8dd30ff9 0x21cc4358aa310d9 0x3f443c40ad90e2 0x4c0df819b1d76)) (q (w 0x2ce05c80510006 0x2f402c80831c15 0xf4001807b0166 0xf603d8003017a) (w 0x24aa059ca530281 0x21cc435886d0fae 0x764001803d019f 0x17a462a403d80f6))) (q (q (w 0x28140b740d79d56 0x35c03b887110d6 0x23600987fd011a 0xc03d80b9007a) (w 0x6b44ff8062807b 0x5f405480210426 0x14401e800301af 0x18e073806281bb)) (q (w 0x4c06e81cb15cd 0xf403180a50616 0x1f1c43540dd80a2 0x1dc0d68647083a) (w 0x8410e82131896 0xf4054806301ba 0x2212001c00300a2 0x168a01ec88914f6))))) (q (q (q (q (w 0x171c2c887ad09e6 0x942c3887110ea 0x1ec037807b10f2 0x4ac00e40778026) (w 0x21c01a82c1039a 0x164c0448f4503ca 0x14403b80910172 0x167a00ec0130006)) (q (w 0xe940168e0b0192 0x21cc43687d70bfa 0x1efc00e886510f2 0x1dc0ec80130b22) (w 0x22407581e4803b 0x7404680910172 0x164c02880030172 0x4bc001401d80ee))) (q (q (w 0x148c1f1402d803a 0x1f444b6884d0c62 0x21b470585c7012e 0x1fec43a887110e6) (w 0xc2c2b380830f92 0x1440168027043a 0x7443c807701ce 0x76009801d00de)) (q (w 0x4b427289931699 0x1ec009817d0202 0x27c0cb8338805b 0xfc40ba8b4d0ef2) (w 0x74001802d00f6 0xd603d812e805b 0x28244348a831099 0x1d6c0e5807790f2)))) (q (q (q (w 0x7401680130ade 0x267a046c0030116 0x2824434884d063e 0x31403b40dd90f2) (w 0x21c443c886b0482 0x74045856f0eb6 0x236009808d0006 0x6ba059c0b30141)) (q (w 0x1074518884d02f2 0x1d243d082410a2a 0x21e4439886b10da 0x2340a2878d10e2) (w 0xc08d801d005a 0x4bc00f40038026 0x4a00ec07b00a2 0x35a00fc01d0102))) (q (q (w 0x7600f801d00f6 0x1ec080812d06ad 0x14604f8b4c805b 0x7c00e802d0066) (w 0x76001815d00f6 0x37c0cd8c9b1455 0x2e40ae81bf03ce 0x3842ba8250803f)) (q (w 0x1e0ae805d000e 0x18c038801f0066 0x540098003003a 0x22c7a38a2a803f) (w 0x574068402d9e8a 0x25c0648a2a80bb 0x2644016805d004e 0x9e0ae801301be))))))) (q (q (q (q (q (q (w 0x9c019808b000d 0x4c0738015003e 0x5aa00ac01d0006 0x7e0ae804d0196) (w 0x57401580430ac5 0x4c0f781ca804f 0x194029402b82ba 0x159c3e4887110f2)) (q (w 0xc009802b004e 0xc2001c01d002a 0x1844625806f01da 0x1ec024810102ca) (w 0x5623980030026 0x7605c805700d1 0x54015c00303b2 0x86c65686ae805b))) (q (q (w 0x14325834d0382 0x78c05480a50162 0x4c01680610342 0x66a016c0150006) (w 0x16c43540318212 0x35b43bc403390e2 0x276c1858e6e8087 0x21d442685230ef2)) (q (w 0x5fc027887310da 0x1d0c4b240438086 0x136438886b10da 0x54016802b0085) (w 0xc05a80130006 0x76403d801c802b 0x54097801d8006 0xb60f480568057)))) (q (q (q (w 0x4c024806f00e9 0x21b45b2884c8087 0x1e3408d801300f2 0xac0018015028a) (w 0x10c2c887bf009a 0x54239801d0056 0xac021802d0006 0x540018473003a)) (q (w 0xf4200ac003016a 0x3842f38869197e 0x53200ec013002a 0x21a441a81d9055a) (w 0x5400e886500d2 0x11cc012856f0eb6 0xae0ec8068803b 0x11cc012801d00c2))) (q (q (w 0x4c0ad8002803b 0x59462580ec805b 0x8c01681e900f6 0x76001801d005a) (w 0x482011ccbf10d1 0x1e1c1528225008e 0x1d0c04d8a8311d2 0x1a44348875109a)) (q (w 0x1d6c438886510e6 0xd4851856f0f76 0xb600e808b002a 0x1d0c2d085c502ed) (w 0x16444388e630f5a 0x74016803502b6 0x299200ec0130006 0x1a40ec80a90466))))) (q (q (q (q (w 0x5401790a313de 0x48c1e8402d803a 0x26c11b80830766 0x21d4532821d1d16) (w 0x2194439886d10d2 0x27bc3c4806903b2 0x46c2b7875b2146 0x1e24016811b1262)) (q (w 0x7400a802f2146 0xb603d806e802b 0xbe5a18bd70c8d 0xbc51286b70c8d) (w 0xc00e89910882 0x4c01680150026 0xfc0194015802a 0xc05a801d002a))) (q (q (w 0x7c5de8a2a802b 0x14cc012839b089e 0x5ac0cc89611482 0x760ae81bd0a6a) (w 0x290448081cf1455 0x7426d84df1476 0x1b2a00ec15d037a 0x35b451584990bde)) (q (w 0x110406f81430876 0x6640b5804100f2 0x4c001801502ba 0x35b46ff8030803f) (w 0xd044ed402d83c2 0x21d406d88730f9e 0x22ea017c5910f7e 0x46c45988bd0e7a)))) (q (q (q (w 0x5ac20e802f005a 0x1fec0ae81990a2a 0x15c013402d8ace 0x7c01f802d03d2) (w 0xc00a8473003a 0x19ac49c401f8026 0x137c51d8cc1001e 0x11cc00f801d0972)) (q (w 0x540ae80130006 0x20f2001c003016a 0x429a007cfb7147e 0x564598e8b075a) (w 0x5442b85a71505 0x1d6c0a2878d001e 0x28c4429400f8ade 0x5645088991136))) (q (q (w 0x2bc0888d6716b1 0x391c09f819b02e6 0x11040708a8f1a9e 0x4cc0c4807e803b) (w 0x94827801d155e 0x7d409c80a10422 0x11cc0b88d030efe 0x5c01b8045001a)) (q (w 0x7603d80030026 0x5840fa847313fd 0x4c00b817d02ca 0x2200fc07b0006) (w 0x5c016c089010a 0x5e00f80030026 0x5c03a84730019 0x5e00f801d0006)))))) (q (q (q (q (q (w 0xf1c0fa802b0151 0x5c001800d1e3e 0x2f404e8058803b 0x7e1858f1f006e) (w 0x7c0548f1703e9 0x3c7c09b801d002e 0xa3436f401f8006 0x1040038b40805f)) (q (w 0xdc009801d003e 0x191200ec003002e 0x4dc7a2801f923a 0x4c22080031e3e) (w 0x3c7c67b86468063 0x4c22082630006 0x5c00e8031006b 0xb0c676882a803b))) (q (q (w 0x302018c0f50bce 0x1be201fca4109d2 0xd6c0e9851506fa 0x213412e8031007e) (w 0xa640d381330336 0xa8c0e28225045e 0x9f4009899f0db2 0x2e42b387fb10ea)) (q (w 0x794237816903ea 0xc2c5b680bd041a 0x1f40018037026e 0x6f401c40318b26) (w 0xdc009803102ba 0xc600b801d0006 0xc400282830269 0x742c98003017a)))) (q (q (q (w 0x5541414031802e 0x58405480c30526 0xc00b801d0062 0x16443df80ac8063) (w 0x74001859303b6 0xe60ec8031002e 0xc401c803302c1 0xc60018017003a)) (q (w 0x5c0ec80690019 0xbc10c40398006 0x30c149828300aa 0xcc0b0869d0152) (w 0xc018803902c2 0x32017c017003a 0x2f405c800300be 0x2e40d387fc8063))) (q (q (w 0x76401880ac8073 0xbc00685910f7e 0x7600b801d0006 0x7482788430149) (w 0x28c001802f002e 0x5c015401d8006 0x4d42e780088057 0x164c001802b019a)) (q (w 0xae00e80bd002e 0x19d437881a31125 0x398c439881b063e 0x21c44348879109a) (w 0x3c7c63c856f0eb6 0x22c04481e50016 0x3401b802704fa 0xac0098039003a))))) (q (q (q (q (w 0xca005c003002e 0xac006800b006a 0x4bc005c003002e 0x6c0fc400d803a) (w 0x4e0058003006e 0x4c14480671681 0xcc001801d1e3e 0x1972006c017001a)) (q (w 0xdc006823313da 0x2ca006c0170006 0x3406680ab1be2 0x2c00b85930006) (w 0x2848278842801b 0xc00b800b001a 0x340618b4c801b 0x28c00e80030016))) (q (q (w 0x33b443940038006 0x594053830b10f2 0x6f459f400b90ea 0x1c59f400d82ba) (w 0x65484885be800f 0x4e0db8377010e 0x2e001800b0031 0x5e14181d9019d)) (q (w 0x2e41a8876102a5 0x6e00580d910de 0xd4200ec9471ac1 0xd5434f84cb0546) (w 0x2c06c82330036 0x81c0cb801c8037 0x9240db8377010e 0x7603d800303ca)))) (q (q (q (w 0x117c23281c110fd 0x22145ba87a90a2a 0x1fec3ed8889110e 0x8cc2b385730036) (w 0x2b6200dc07b0016 0x81400181e5003a 0xa0c067401d80f6 0x5e05e80168057)) (q (w 0xbe05f820d019d 0x6e001801b0031 0x21940708cc103d5 0x23c2b7875b00ee) (w 0xc600582330036 0x76403d80bd0056 0x2f40ec8031005e 0x379a015c07b0016))) (q (q (w 0x340034031994a 0x1b40cd81ab0062 0x1ec05c8003003a 0xbc03d8016800f) (w 0x1ec0ec802b000e 0x6400d800b017a 0x60c0cd40078006 0x1c0018cb303c6)) (q (w 0x362da80208017 0x1c01280178436 0x232c01e401b8006 0x294185887919c6) (w 0x15bc3ad80070016 0x38c4d2401b8036 0x78c10e819b0106 0x1c00d800b014a))))))))) (q (q (q (q (q (q (w 0x68403289928017 0x6c003800b043a 0x6400380031966 0x3d3c05340078006) (w 0xc82c819b024a 0x2e03d80b9000e 0x21c56c85af0b7d 0x1d5200dc1b706ee)) (q (w 0x171443c886913da 0x7603d830b2026 0x25e4440852b180d 0x400e8889109e) (w 0x1ec10284090336 0x7a00ec30b0172 0x2c00e84410dee 0x1ec102801b03ca))) (q (q (w 0x16e200ec003000e 0x10240cd80011392 0x1ec102830b0172 0x16b4527891c803f) (w 0x26442208eab0c8a 0x2c053801d003e 0x814001801b03ca 0x794036800700f6)) (q (w 0xc204819b0036 0x1ec10280b9000e 0x7e03d803a803b 0x960058b0d014d) (w 0x111c52a807301a9 0xae636806b0c8a 0x206a017c5dd06e9 0x21b46d8886b02be)))) (q (q (q (w 0x18a2018c86f10e6 0x31b4015815907e6 0x36405e81470062 0x6dc0178c7904d6) (w 0x66c036801f03ca 0xc003820520b2 0x1ec00e80250172 0x66a005c00b01ba)) (q (w 0x24843a781e50002 0x9c4318de701fe 0x814005815d03de 0x1c001807b0172) (w 0x78c467819a8003 0x400180071966 0x213429189528017 0x21a45b1886d13da))) (q (q (w 0x8463a9012803b 0x40018007014a 0x600180190016 0x213443685231165) (w 0x79404f8089000f 0x1ec10280030026 0x4e000800b8236 0x88200fc9211c15)) (q (w 0xb3c0da81dd016e 0x17f44378515074a 0x7c30a8c2f16ea 0x21d4439886b109a) (w 0x22c04481e510f2 0x159c3fd81d90006 0x400985910f7e 0x5143c6893100f6))))) (q (q (q (q (w 0x1ec000811b0026 0x22c02e8e128027 0x2c0a2878d1262 0x1ec000811b0026) (w 0x19ec06982948017 0x5dc15185c510f2 0x1ec00080e506a2 0x404580dd0016)) (q (w 0x62c2d68dec8027 0xb5c72681770c8a 0x7e00181ef0042 0x9601485ad0c8d) (w 0x1a440c4810b04f5 0x840128a25035e 0x8c2dc40258882 0x2bc00f80251392))) (q (q (w 0x6c0cd81e5013e 0x2e400180ff0812 0x814000809101ca 0x6e009800b00f6) (w 0x1ec000811b13a1 0x3802009c01b0026 0x21e433d8b63117e 0x27c49081e48037)) (q (w 0x7bc01388631bce 0xc005801302ba 0xc00c807b0002 0x36ec2db81b88017) (w 0x31c07880bb023e 0x2efc2da821a8027 0xb409880130042 0x2c000800320de)))) (q (q (q (w 0x2c0978000803f 0x2ec006810e8043 0xc2c092801c801b 0x32cc0988021003b) (w 0x3400180010016 0x1d400580030262 0x36000801f0042 0x400680051699)) (q (w 0x41bc00440058016 0x1c004c09f0126 0x408d800b0042 0x1401089d10006) (w 0xa002c0010236 0x7400940078012 0x4837802d000e 0x1e001800b1966))) (q (q (w 0x1c010801700e9 0x1e00180010016 0x26001906f0059 0x24659801d020d) (w 0xc005906f0262 0x26432340098002 0x212c338400d83de 0xa8c63a85b11982)) (q (w 0xd440068181030e 0x86c65981ef024a 0x3a006c21d10f2 0x3400a801b0096) (w 0x2d3404f899310ca 0x408d8003043a 0x1c10280050016 0xd4a002c0210012)))))) (q (w 0x32cc0c1812d024a 0x2692003c15d0006 0x4003805100ca 0xc00c80050016) (w 0xc04a80030022 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h23 h31 h43 h55 h59 h61 h79 h88 h95 h97 h107 h119 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3876,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1087 18),(R Z1984 u55 55),Z2732⟩,⟨⟨(R u87 Z332 87),Z4041,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1344,(R u34 Z2122 34),(R u62 Z2972 62)⟩,⟨Z590,(R Z1494 u95 95),Z2311,Z3323⟩,⟨Z820,(R (R Z1798 u97 97) u107 107),(R Z2485 u128 128),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2014,Z2783⟩,⟨⟨(R Z403 u88 88),Z4074,(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1393 u95 95),(R u43 Z2171 43),(R u127 Z3057 127)⟩,⟨Z626,(R u62 Z1519 62),(R u62 Z2337 62),Z3488⟩,⟨Z937,(R u98 Z1841 98),(R (R Z2615 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3931,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1262,Z2045,(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,Z1414,(R u43 Z2228 43),(R Z3118 u128 128)⟩,⟨(R Z667 u79 79),Z1620,(R Z2380 u126 126),Z3579⟩,⟨(R u18 Z972 18),Z1887,(R Z2645 u119 119),Z3809⟩⟩,⟨⟨⟨Z262,Z3958,Z262,Z262⟩,(R u18 Z1299 18),(R u43 Z2065 43),Z2947⟩,⟨(R u43 Z521 43),Z1439,Z2269,(R u127 Z3258 127)⟩,⟨Z789,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2456,Z3635⟩,⟨(R (R Z1046 u17 17) u23 23),(R u34 Z1922 34),Z2681,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3880,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1107 82),Z1991,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z348 u79 79),Z4048,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1366 u31 31) u59 59),(R u34 Z2134 34),Z2994⟩,⟨Z608,(R (R Z1499 u95 95) u125 125),Z2320,Z3331⟩,⟨(R Z824 u79 79),(R u34 Z1810 34),Z2499,Z3735⟩⟩,⟨⟨⟨Z139,Z3912,Z139,Z139⟩,Z1199,Z2019,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,(R u43 Z2177 43),Z3085⟩,⟨Z638,Z1528,Z2344,Z3496⟩,⟨(R u87 Z949 87),Z1855,Z2623,Z3786⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3937,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1268,Z2052,(R (R Z2911 u88 88) u128 128)⟩,⟨⟨Z486,Z4138,Z486,Z486⟩,Z1424,(R u43 Z2232 43),(R Z3122 u128 128)⟩,⟨Z694,(R Z1630 u31 31),(R u63 Z2390 63),Z3595⟩,⟨(R u18 Z985 18),Z1894,Z2653,Z3826⟩⟩,⟨⟨⟨Z281,(R (R Z3966 u15 15) u79 79),Z281,Z281⟩,(R u82 Z1319 82),(R u43 Z2080 43),Z2954⟩,⟨Z541,Z1444,(R Z2273 u107 107),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z793,(R u43 Z1763 43),Z2462,Z3644⟩,⟨Z1057,(R u98 Z1938 98),Z2692,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2002,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z363,Z4059,Z363,Z363⟩,Z1371,(R u98 Z2152 98),(R (R Z3012 u114 114) u126 126)⟩,⟨Z613,Z1503,(R Z2327 u125 125),Z3339⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),Z2525,Z3745⟩⟩,⟨⟨⟨Z184,Z3916,Z184,Z184⟩,(R Z1205 u23 23),Z2028,Z2875⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1403,(R (R u43 Z2191 43) u59 59),(R Z3093 u59 59)⟩,⟨Z651,Z1538,Z2351,Z3517⟩,⟨Z953,Z1868,Z2630,Z3792⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3945,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1277,Z2056,Z2932⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,Z1428,Z2242,(R u62 Z3196 62)⟩,⟨Z718,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u127 Z2411 127),Z3614⟩,⟨(R u82 Z1010 82),(R Z1901 u97 97),Z2664,Z3830⟩⟩,⟨⟨⟨Z293,(R (R Z3975 u15 15) u79 79),Z293,Z293⟩,(R u82 Z1328 82),Z2100,(R Z2961 u125 125)⟩,⟨(R (R Z563 u79 79) u107 107),Z1455,(R Z2297 u61 61),(R u63 Z3271 63)⟩,⟨Z797,Z1778,Z2468,Z3682⟩,⟨(R u87 Z1064 87),(R u98 Z1948 98),(R Z2697 u114 114),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z2009 u119 119),(R u62 Z2767 62)⟩,⟨⟨Z388,Z4067,Z388,Z388⟩,(R Z1388 u95 95),(R u98 Z2160 98),(R u127 Z3045 127)⟩,⟨Z617,(R u62 Z1510 62),Z2331,Z3446⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2594,Z3760⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3924,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1247,Z2041,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1410,Z2223,Z3106⟩,⟨Z663,(R Z1552 u126 126),Z2362,Z3553⟩,⟨Z963,(R Z1877 u33 33),Z2640,Z3801⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3952,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1285 u81 81),Z2061,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z509 u66 66),Z4160,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1433,Z2265,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z722,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2435,Z3618⟩,⟨Z1023,(R u34 Z1906 34),(R Z2673 u50 50),Z3835⟩⟩,⟨⟨⟨Z304,(R (R Z3979 u15 15) u79 79),Z304,Z304⟩,(R u82 Z1334 82),(R (R Z2114 u97 97) u107 107),Z2965⟩,⟨Z572,(R (R Z1473 u31 31) u61 61),Z2303,Z3317⟩,⟨Z816,(R (R Z1793 u97 97) u107 107),Z2476,Z3688⟩,⟨Z1076,Z1959,(R (R Z2721 u55 55) u61 61),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),Z1985,Z2733⟩,⟨⟨(R u87 Z336 87),Z4044,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1355,(R u34 Z2125 34),(R u62 Z2977 62)⟩,⟨Z598,(R (R Z1495 u95 95) u125 125),Z2313,Z3325⟩,⟨Z821,Z1799,(R Z2486 u128 128),Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2016,Z2789⟩,⟨⟨(R Z404 u88 88),Z4075,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1394,(R u43 Z2172 43),(R u127 Z3062 127)⟩,⟨Z627,(R u62 Z1520 62),(R u62 Z2339 62),Z3489⟩,⟨(R (R Z938 u17 17) u23 23),Z1850,(R (R Z2616 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3934,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1264,Z2046,(R (R Z2908 u88 88) u119 119)⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,Z1418,(R u43 Z2229 43),(R Z3119 u128 128)⟩,⟨(R Z668 u79 79),Z1623,Z2382,Z3582⟩,⟨(R u18 Z974 18),Z1888,(R Z2646 u119 119),Z3813⟩⟩,⟨⟨⟨Z275,Z3959,Z275,Z275⟩,(R u18 Z1302 18),(R u43 Z2067 43),Z2948⟩,⟨(R u43 Z522 43),Z1440,(R Z2270 u107 107),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z790,Z1746,Z2458,Z3639⟩,⟨(R u87 Z1051 87),(R u98 Z1932 98),Z2682,Z3848⟩⟩⟩,⟨⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R u82 Z1108 82),Z1993,(R Z2749 u119 119)⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2145 98),Z2995⟩,⟨Z610,Z1500,(R Z2323 u125 125),Z3333⟩,⟨(R Z825 u79 79),(R u34 Z1811 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3737⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,Z1200,Z2020,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u1 Z424 1),Z4105,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1399,(R u43 Z2179 43),Z3086⟩,⟨(R Z639 u15 15),Z1529,(R u62 Z2345 62),Z3498⟩,⟨(R u87 Z950 87),Z1860,Z2624,Z3787⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3938,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1271,Z2053,Z2912⟩,⟨⟨Z488,Z4139,Z488,Z488⟩,Z1425,(R u43 Z2233 43),(R Z3123 u128 128)⟩,⟨Z695,(R Z1631 u31 31),(R u63 (R u43 Z2394 43) 63),Z3596⟩,⟨(R u82 Z998 82),Z1898,Z2654,Z3827⟩⟩,⟨⟨⟨Z287,(R (R Z3969 u15 15) u79 79),Z287,Z287⟩,(R u82 Z1322 82),(R Z2089 u33 33),Z2958⟩,⟨Z546,Z1446,(R Z2274 u107 107),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z794,(R u43 Z1764 43),Z2463,Z3661⟩,⟨Z1058,(R u98 Z1942 98),Z2693,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),(R Z2005 u119 119),Z2753⟩,⟨⟨Z383,Z4060,Z383,Z383⟩,Z1376,(R u98 Z2154 98),(R (R Z3013 u114 114) u126 126)⟩,⟨Z614,(R u62 Z1504 62),(R Z2328 u125 125),Z3341⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3756⟩⟩,⟨⟨⟨Z185,Z3918,Z185,Z185⟩,Z1235,Z2031,Z2878⟩,⟨⟨(R u65 Z441 65),Z4111,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1404,(R (R u43 Z2193 43) u59 59),(R Z3094 u59 59)⟩,⟨Z652,Z1540,Z2356,Z3521⟩,⟨(R u87 Z960 87),Z1872,Z2634,Z3794⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3946,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1280,Z2057,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,Z1429,Z2243,(R u62 Z3197 62)⟩,⟨Z719,(R (R Z1655 u95 95) u128 128),(R u127 Z2416 127),Z3615⟩,⟨(R u82 Z1011 82),(R Z1903 u97 97),Z2665,Z3831⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z3976 u15 15) u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1329 82),Z2109,Z2962⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1469 u31 31) u61 61),(R Z2299 u61 61),(R u63 Z3272 63)⟩,⟨(R Z799 u15 15),Z1779,Z2470,Z3683⟩,⟨(R u87 Z1065 87),(R u98 Z1950 98),(R Z2699 u114 114),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3897 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R Z2010 u119 119),(R u62 Z2768 62)⟩,⟨⟨Z392,Z4069,Z392,Z392⟩,(R Z1389 u95 95),(R u98 Z2161 98),(R u127 Z3049 127)⟩,⟨Z618,(R u62 Z1513 62),(R u62 Z2332 62),Z3456⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),Z2597,Z3762⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3925,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1248,Z2042,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1411,(R u43 Z2224 43),Z3111⟩,⟨Z664,Z1606,Z2364,Z3572⟩,⟨(R Z967 u81 81),Z1880,(R Z2641 u119 119),Z3803⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1286 u81 81),Z2062,Z2941⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1436,Z2266,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z723,(R u98 Z1735 98),Z2448,Z3619⟩,⟨Z1032,(R u34 Z1910 34),Z2678,Z3837⟩⟩,⟨⟨⟨Z307,Z4035,Z307,Z307⟩,Z1337,(R Z2115 u97 97),(R u62 Z2966 62)⟩,⟨Z575,Z1478,Z2304,Z3318⟩,⟨Z817,(R (R Z1794 u97 97) u107 107),Z2479,Z3697⟩,⟨(R u18 Z1077 18),(R Z1979 u55 55),(R (R Z2722 u55 55) u61 61),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z1988,Z2736⟩,⟨⟨(R u87 Z342 87),Z4045,(R u87 Z342 87),(R u87 Z342 87)⟩,(R (R Z1363 u31 31) u59 59),(R u34 Z2128 34),(R u62 Z2978 62)⟩,⟨Z603,(R (R Z1496 u95 95) u125 125),Z2315,Z3327⟩,⟨Z822,(R u34 Z1800 34),(R Z2487 u128 128),Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2017,Z2795⟩,⟨⟨(R Z405 u88 88),Z4076,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1395,(R u43 Z2174 43),(R Z3068 u107 107)⟩,⟨Z628,Z1521,(R u62 Z2341 62),Z3491⟩,⟨(R (R Z940 u17 17) u23 23),Z1852,(R (R Z2619 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3935,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1265,Z2047,(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,Z1421,(R u43 Z2230 43),(R Z3120 u128 128)⟩,⟨(R Z670 u79 79),(R Z1628 u31 31),(R u63 Z2385 63),Z3589⟩,⟨(R u18 Z981 18),Z1892,Z2647,Z3816⟩⟩,⟨⟨⟨Z276,(R (R Z3964 u15 15) u79 79),Z276,Z276⟩,(R u18 Z1303 18),(R u43 Z2076 43),Z2952⟩,⟨(R u43 Z528 43),Z1441,(R Z2271 u107 107),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z791,(R u43 Z1751 43),Z2459,Z3641⟩,⟨(R u87 Z1052 87),(R u98 Z1936 98),Z2690,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z1997,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z361,Z4055,Z361,Z361⟩,Z1369,(R u98 Z2148 98),Z3001⟩,⟨Z611,Z1501,(R Z2325 u125 125),Z3335⟩,⟨(R Z827 u79 79),(R u34 Z1813 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,Z1201,Z2021,Z2859⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1400,(R u43 Z2181 43),Z3091⟩,⟨(R Z640 u15 15),Z1532,(R u62 Z2348 62),Z3500⟩,⟨Z951,Z1866,Z2628,Z3789⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3940 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1273,Z2054,Z2921⟩,⟨⟨Z489,Z4153,Z489,Z489⟩,Z1426,Z2239,(R u62 Z3194 62)⟩,⟨Z716,Z1644,(R u63 Z2396 63),Z3601⟩,⟨(R u82 Z999 82),(R Z1899 u97 97),Z2655,Z3828⟩⟩,⟨⟨⟨Z288,(R (R Z3971 u15 15) u79 79),Z288,Z288⟩,(R u82 Z1323 82),Z2096,(R Z2959 u125 125)⟩,⟨(R (R Z560 u79 79) u107 107),Z1447,Z2276,(R u63 Z3269 63)⟩,⟨Z795,(R u43 Z1766 43),Z2465,Z3670⟩,⟨Z1059,(R u98 Z1943 98),(R Z2695 u114 114),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1126 u88 88),(R Z2007 u119 119),(R u62 Z2755 62)⟩,⟨⟨Z384,Z4062,Z384,Z384⟩,Z1381,(R u98 Z2157 98),(R (R Z3016 u114 114) u126 126)⟩,⟨Z615,(R u62 Z1507 62),Z2329,Z3437⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3758⟩⟩,⟨⟨⟨Z186,(R (R Z3919 u15 15) u79 79),Z186,Z186⟩,Z1236,Z2039,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1406,(R (R u43 Z2195 43) u59 59),(R Z3096 u59 59)⟩,⟨Z653,(R Z1548 u126 126),Z2357,Z3524⟩,⟨(R u87 Z961 87),(R Z1874 u33 33),Z2635,Z3799⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3949,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1282 u81 81),Z2059,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z504,Z4158,Z504,Z504⟩,Z1430,Z2261,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z720,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u127 Z2422 127),Z3616⟩,⟨(R u82 Z1012 82),(R Z1904 u97 97),(R Z2670 u50 50),Z3832⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3977 u15 15) u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1331 82),(R (R Z2111 u97 97) u107 107),(R Z2963 u125 125)⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),(R Z2300 u61 61),(R u63 Z3273 63)⟩,⟨Z814,Z1782,Z2472,Z3684⟩,⟨Z1069,Z1955,Z2700,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2011,(R Z2776 u50 50)⟩,⟨⟨(R Z400 u88 88),Z4070,(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1390 u95 95),(R u98 Z2163 98),(R u127 Z3051 127)⟩,⟨Z624,(R u62 Z1515 62),Z2333,Z3458⟩,⟨Z917,(R u98 Z1839 98),Z2598,Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3928,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1251,Z2043,Z2897⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1412,(R u43 Z2226 43),Z3112⟩,⟨(R Z665 u79 79),Z1617,Z2368,Z3574⟩,⟨Z970,Z1881,(R Z2642 u119 119),Z3805⟩⟩,⟨⟨⟨Z244,Z3956,Z244,Z244⟩,Z1288,Z2063,Z2942⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1437,Z2267,(R u63 Z3235 63)⟩,⟨Z777,(R u98 Z1736 98),Z2450,Z3620⟩,⟨Z1043,(R u34 Z1916 34),Z2679,Z3839⟩⟩,⟨⟨⟨(R u87 Z329 87),Z4038,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1341,(R (R Z2116 u97 97) u107 107),Z2969⟩,⟨Z584,Z1481,Z2307,Z3319⟩,⟨Z818,(R Z1795 u97 97),(R Z2482 u128 128),Z3706⟩,⟨(R u18 Z1081 18),(R Z1982 u55 55),(R (R Z2724 u55 55) u61 61),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),Z1989,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u87 Z345 87),Z4046,(R u87 Z345 87),(R u87 Z345 87)⟩,(R (R Z1364 u31 31) u59 59),(R u34 Z2132 34),(R Z2989 u50 50)⟩,⟨Z606,(R (R Z1497 u95 95) u125 125),Z2317,Z3328⟩,⟨Z823,(R u34 Z1801 34),Z2488,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,Z2018,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,Z1397,(R u43 Z2175 43),Z3071⟩,⟨Z637,Z1527,(R u62 Z2343 62),Z3495⟩,⟨(R u87 Z948 87),Z1854,(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3936,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1267,Z2051,(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨Z472,Z4137,Z472,Z472⟩,Z1423,(R u43 Z2231 43),Z3121⟩,⟨Z671,(R Z1629 u31 31),(R u63 (R u43 Z2388 43) 63),Z3591⟩,⟨(R u18 Z983 18),Z1893,Z2652,Z3823⟩⟩,⟨⟨⟨Z277,(R (R Z3965 u15 15) u79 79),Z277,Z277⟩,(R u82 Z1316 82),(R u43 Z2077 43),Z2953⟩,⟨(R u43 Z532 43),Z1442,(R Z2272 u107 107),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z792,Z1756,Z2460,Z3642⟩,⟨(R u87 Z1053 87),(R u98 Z1937 98),Z2691,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z1999,(R Z2751 u125 125)⟩,⟨⟨Z362,Z4056,Z362,Z362⟩,Z1370,(R u98 Z2151 98),Z3007⟩,⟨Z612,Z1502,(R Z2326 u125 125),Z3337⟩,⟨(R Z828 u79 79),(R u98 Z1826 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3741⟩⟩,⟨⟨⟨Z172,Z3915,Z172,Z172⟩,Z1202,Z2025,Z2872⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1401,(R u43 Z2183 43),(R Z3092 u59 59)⟩,⟨Z650,Z1534,(R u62 Z2349 62),Z3505⟩,⟨Z952,Z1867,Z2629,Z3791⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3944,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1274,Z2055,Z2922⟩,⟨⟨Z492,Z4154,Z492,Z492⟩,Z1427,Z2240,(R u62 Z3195 62)⟩,⟨Z717,(R (R Z1653 u88 88) u95 95),(R u63 (R u43 Z2399 43) 63),Z3613⟩,⟨(R u82 Z1000 82),(R Z1900 u97 97),Z2656,Z3829⟩⟩,⟨⟨⟨Z289,(R (R Z3972 u15 15) u79 79),Z289,Z289⟩,(R u82 Z1325 82),Z2097,(R Z2960 u125 125)⟩,⟨(R (R Z561 u79 79) u107 107),Z1453,Z2285,(R u63 Z3270 63)⟩,⟨Z796,(R Z1769 u33 33),Z2466,Z3680⟩,⟨(R u87 Z1063 87),(R u98 Z1944 98),(R Z2696 u114 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1167 87),(R Z2008 u119 119),(R u62 Z2762 62)⟩,⟨⟨Z386,Z4063,Z386,Z386⟩,Z1387,(R u98 Z2158 98),(R (R Z3017 u114 114) u126 126)⟩,⟨Z616,(R u62 Z1509 62),Z2330,Z3445⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3759⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3923,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1239,Z2040,(R Z2881 u55 55)⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1407,(R (R u43 Z2196 43) u59 59),Z3105⟩,⟨Z654,(R Z1551 u126 126),Z2359,Z3546⟩,⟨(R u87 Z962 87),(R Z1875 u33 33),Z2636,Z3800⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3951,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1283 u81 81),Z2060,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z506 u66 66),Z4159,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1432,Z2262,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z721,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2430 u79 79) u107 107),Z3617⟩,⟨(R Z1021 u88 88),Z1905,(R Z2671 u50 50),Z3833⟩⟩,⟨⟨⟨Z300,(R (R Z3978 u15 15) u79 79),Z300,Z300⟩,(R u82 Z1332 82),(R (R Z2112 u97 97) u107 107),(R Z2964 u125 125)⟩,⟨Z571,(R (R Z1471 u31 31) u61 61),(R Z2302 u61 61),(R u63 Z3274 63)⟩,⟨Z815,Z1791,Z2474,Z3686⟩,⟨(R Z1074 u81 81),Z1958,Z2710,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2013,Z2782⟩,⟨⟨(R Z402 u88 88),Z4073,(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1392 u95 95),Z2166,(R u127 Z3055 127)⟩,⟨Z625,(R u62 Z1516 62),(R u62 Z2335 62),Z3475⟩,⟨Z926,(R u98 Z1840 98),Z2604,Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3930,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1259 u17 17),Z2044,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1413,(R u43 Z2227 43),Z3113⟩,⟨(R Z666 u79 79),Z1618,Z2370,Z3575⟩,⟨(R u18 Z971 18),Z1886,(R Z2643 u119 119),Z3806⟩⟩,⟨⟨⟨Z249,Z3957,Z249,Z249⟩,(R u18 Z1290 18),Z2064,Z2946⟩,⟨⟨(R u43 Z516 43),Z4165,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1438,Z2268,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z788,(R u98 Z1739 98),Z2453,Z3632⟩,⟨(R (R Z1044 u17 17) u23 23),(R u34 Z1918 34),Z2680,Z3840⟩⟩,⟨⟨⟨Z330,Z4040,Z330,Z330⟩,Z1343,Z2117,(R u62 Z2971 62)⟩,⟨Z588,Z1490,Z2309,Z3321⟩,⟨Z819,(R (R Z1796 u97 97) u107 107),(R Z2484 u128 128),Z3716⟩,⟨(R u18 Z1083 18),(R Z1983 u55 55),(R (R Z2726 u55 55) u61 61),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
