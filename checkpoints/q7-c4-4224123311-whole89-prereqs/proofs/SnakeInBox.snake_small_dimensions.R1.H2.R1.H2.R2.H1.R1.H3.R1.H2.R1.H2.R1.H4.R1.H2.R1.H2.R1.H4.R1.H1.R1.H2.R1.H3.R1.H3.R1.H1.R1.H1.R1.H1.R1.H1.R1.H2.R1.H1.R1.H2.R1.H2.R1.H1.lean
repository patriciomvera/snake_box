import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2048908 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 136352328237236) (lf 66528037642313) (lf 102264245534736)) (node (lf 679955) (lf 14564270279) (lf 1666395641519816786) (lf 15435874334)) (node (lf 1482921) (lf 50033618231379) (lf 3490073) (lf 13087752250)) (node (lf 35737416622097) (lf 136354006204616) (lf 3359067) (lf 136354072559706))) (node (node (lf 2617434119) (lf 1441222253865205792) (lf 9150634525732254580904) (lf 286744)) (node (lf 47830836371463) (lf 8043708269824413548682) (lf 16712114419) (lf 13825761358)) (node (lf 127005875364007) (lf 1744981) (lf 3309863) (lf 12885729344)) (node (lf 106114751733905) (lf 14832853149) (lf 3539303) (lf 133057014022256))) (node (node (lf 13624270987) (lf 1679561) (lf 62129722712141) (lf 16241279000)) (node (lf 14765260957) (lf 43435743043599) (lf 16712114393) (lf 16644333688)) (node (lf 102816082665643) (lf 1761367) (lf 3244349) (lf 15436636262)) (node (lf 102816619585683) (lf 1859683) (lf 3482023) (lf 102816619585683))) (node (node (lf 927820697673220230) (lf 127008023060679) (lf 62129454063665) (lf 16107405424)) (node (lf 106113677893777) (lf 7583965261) (lf 3187075) (lf 102266795671606)) (node (lf 15906250925) (lf 66526426882133) (lf 3211591) (lf 133054732320846)) (node (lf 170427993604118) (lf 1892455) (lf 3219847) (lf 170427993604118)))) (node (node (node (lf 1597575) (lf 1531963) (lf 136905372803303) (lf 113259361976336)) (node (lf 12013723795) (lf 15638077641) (lf 134706483716307) (lf 16643981342)) (node (lf 1876149) (lf 50033618214931) (lf 3408159) (lf 12483076154)) (node (lf 106114751783085) (lf 6241869899) (lf 3342685) (lf 16108003440))) (node (node (lf 10134610055) (lf 581699) (lf 1630362445917470794) (lf 12482723864)) (node (lf 100065692762246) (lf 7315497035) (lf 16443662517) (lf 14631067738)) (node (lf 8486322021408760414342) (lf 5704933397) (lf 3440943) (lf 131954281152576)) (node (lf 8855301943827363070096) (lf 1794263) (lf 3391851) (lf 8855301943827363070096))) (node (node (lf 25840603766799) (lf 1876173) (lf 132507057873101) (lf 11678220334)) (node (lf 1288047087694561294) (lf 1504245711217672206) (lf 1999084) (lf 11677491246)) (node (lf 129205167038635) (lf 1540279456911474710) (lf 3440961) (lf 16107724912)) (node (lf 6863008549520194945170) (lf 133606435250403) (lf 3473779) (lf 6863008549520194945170))) (node (node (lf 44531361898505) (lf 127007486173319) (lf 13577380161131920359472) (lf 1335326)) (node (lf 319523) (lf 101553901283135817486237712) (lf 3260675) (lf 113261912113206)) (node (lf 26941189316623) (lf 66526426882121) (lf 3408207) (lf 15369683030)) (node (lf 12282290327) (lf 1612345848116068390) (lf 3408255) (lf 12282290327)))) (node (node (node (lf 1335443) (lf 12550815914) (lf 136904835915945) (lf 15369109520)) (node (lf 116560313360530) (lf 8560262142083443769480) (lf 134156727894194) (lf 12215148598)) (node (lf 10846928735012479320070) (lf 102158438020455122562727954) (lf 3522847) (lf 131953878499386)) (node (lf 97318524493969) (lf 14832853195) (lf 3473761) (lf 16644874360))) (node (node (lf 13355901063) (lf 1630403) (lf 130307900334251) (lf 13825064984)) (node (lf 3959676947) (lf 14832738507) (lf 9150688575524852891828) (lf 15436374118)) (node (lf 1450153) (lf 14832804051) (lf 3162419) (lf 13826023502)) (node (lf 11289668611578869858322) (lf 6241853521) (lf 3539307) (lf 11289668611578869858322))) (node (node (lf 43432789794823) (lf 47834058006599) (lf 16175177933) (lf 1278019)) (node (lf 2214846489) (lf 936862535504150670) (lf 3129472) (lf 119858445107246)) (node (lf 129204361715851) (lf 14564384967) (lf 3547567) (lf 16644595832)) (node (lf 1482931) (lf 827491) (lf 3309941) (lf 1482931))) (node (node (lf 114909770817679) (lf 1646665) (lf 132506990739664) (lf 12885426206)) (node (lf 1368227) (lf 114912858284177) (lf 3449251) (lf 15369420854)) (node (lf 1360112928808026126) (lf 8120901705) (lf 3162451) (lf 133055269191766)) (node (lf 16711606453) (lf 127558852821158) (lf 3539327) (lf 16711606453)))) (node (node (node (lf 1006706695) (lf 12550815914) (lf 132506789159081) (lf 133050571571216)) (node (lf 30238650343447) (lf 58829979639883) (lf 2007157) (lf 12886237248)) (node (lf 96218610196615) (lf 133605092909203) (lf 3260709) (lf 13087801408)) (node (lf 132503030849681) (lf 6241869901) (lf 3309923) (lf 136354877866086))) (node (node (lf 110512261111943) (lf 696393) (lf 129758144512170) (lf 1875992)) (node (lf 155035032076306) (lf 15906611405) (lf 1693423836756607064) (lf 16107462768)) (node (lf 15637749897) (lf 16443449557) (lf 3424567) (lf 14631329882)) (node (lf 133602945179827) (lf 1585317652275527712) (lf 3285391) (lf 133602945179827))) (node (node (lf 113809185431687) (lf 56630151012359) (lf 8855504637150434525356) (lf 14631010394)) (node (lf 35736342700049) (lf 5436465225) (lf 1056881) (lf 128654538260526)) (node (lf 8633913990596238000266) (lf 14430036119) (lf 3260741) (lf 15369617486)) (node (lf 1499191) (lf 1876195) (lf 3424633) (lf 1499191))) (node (node (lf 172051) (lf 5973352521) (lf 1085497268139327664) (lf 14362001438)) (node (lf 19596607522) (lf 941365585509941392) (lf 3383707) (lf 133053121708086)) (node (lf 96768768688270) (lf 136903762043081) (lf 3424599) (lf 126458467762266)) (node (lf 16711688373) (lf 1908841) (lf 9663963152) (lf 16711688373))))) (node (node (node (node (lf 1138823) (lf 136351657132200) (lf 13282160193960349040712) (lf 105562780467216)) (node (lf 5570453523) (lf 15638012103) (lf 1666395641519816754) (lf 15704342558)) (node (lf 1876137) (lf 63227757764691) (lf 3522841) (lf 113262180548666)) (node (lf 62126769446959) (lf 1794139) (lf 3391835) (lf 15436914790))) (node (node (lf 4764917767) (lf 12953460897) (lf 9150666052578913616040) (lf 1335320)) (node (lf 47832447049751) (lf 8634058123378647646346) (lf 136905641320661) (lf 14362001443)) (node (lf 127005338427527) (lf 5973385299) (lf 3309867) (lf 15369502784)) (node (lf 132504104607913) (lf 14832803997) (lf 3211625) (lf 136355548954736))) (node (node (lf 13624500363) (lf 1745097) (lf 1639370194860933196) (lf 16643981336)) (node (lf 14765236372) (lf 1504246261309063238) (lf 136905574121688) (lf 100067235512366)) (node (lf 96218878664843) (lf 48934106488855) (lf 3277117) (lf 15704342595)) (node (lf 133603213631667) (lf 63229100089443) (lf 3506545) (lf 133603213631667))) (node (node (lf 927837190414786698) (lf 118210990497927) (lf 13577380161132188991568) (lf 16241623154)) (node (lf 10805805200) (lf 7583965257) (lf 3195139) (lf 105565330604086)) (node (lf 129754184655018) (lf 5973401673) (lf 3293511) (lf 136353267253326)) (node (lf 1396146124410372118) (lf 57731273482311) (lf 3416479) (lf 1396146124410372118)))) (node (node (node (lf 1204363) (lf 3959840811) (lf 132506789404873) (lf 117657408552976)) (node (lf 14161207443) (lf 15638143177) (lf 134706483716275) (lf 11677319203)) (node (lf 1026919682631073954) (lf 63227757748243) (lf 3440927) (lf 15369453626)) (node (lf 97318524526737) (lf 6107586635) (lf 3318163) (lf 16241279077))) (node (node (lf 11208351879) (lf 614467) (lf 1630362445917470762) (lf 12885426200)) (node (lf 117657878806662) (lf 6241787981) (lf 16712114389) (lf 827427)) (node (lf 11879653543) (lf 6241853525) (lf 3457327) (lf 133053792796736)) (node (lf 1466419) (lf 1794255) (lf 3441003) (lf 1466419))) (node (node (lf 43432789811215) (lf 1876181) (lf 132507057873069) (lf 12215091254)) (node (lf 1318945) (lf 14027448463) (lf 1999068) (lf 13087653934)) (node (lf 129204227498123) (lf 1540279456911376406) (lf 3473729) (lf 16241279043)) (node (lf 8929061901273753084066) (lf 8634112179769926238370) (lf 3506547) (lf 8929061901273753084066))) (node (node (lf 44532435656719) (lf 127008023044231) (lf 132507057856721) (lf 11677319198)) (node (lf 352291) (lf 132505178595533) (lf 3293443) (lf 117659958689846)) (node (lf 1360113478899417126) (lf 66526426882073) (lf 3457359) (lf 126458199326806)) (node (lf 100617327796375) (lf 1612345298024710182) (lf 3441023) (lf 100617327796375)))) (node (node (node (lf 1597587) (lf 1532082) (lf 128108608430249) (lf 126453501706256)) (node (lf 1237015) (lf 1663051) (lf 134156727763122) (lf 12482723875)) (node (lf 10847144907794593103878) (lf 133605092925651) (lf 3178789) (lf 133053390143546)) (node (lf 132503030849705) (lf 120960977617098) (lf 3490145) (lf 128658296356966))) (node (node (lf 13356032135) (lf 1663171) (lf 130307900137643) (lf 14362001432)) (node (lf 6107160595) (lf 15906480331) (lf 2039929) (lf 15704342563)) (node (lf 15637815465) (lf 16443416787) (lf 3309875) (lf 14362001475)) (node (lf 11289920815357025861650) (lf 6241853473) (lf 3178861) (lf 11289920815357025861650))) (node (node (lf 43433863667727) (lf 56630687899719) (lf 16175177901) (lf 1597596)) (node (lf 35736342749201) (lf 1712209) (lf 8658034801) (lf 11677769774)) (node (lf 129205167022219) (lf 14564384919) (lf 3178821) (lf 117661569302606)) (node (lf 16443154611) (lf 860261) (lf 3342709) (lf 16443154611))) (node (node (lf 936845489248256136) (lf 5436416071) (lf 132506990739632) (lf 548894)) (node (lf 1400995) (lf 132505178595473) (lf 3482023) (lf 126456051843126)) (node (lf 97318524477583) (lf 5973286937) (lf 3277139) (lf 136353804124246)) (node (lf 12953510057) (lf 1044962122311188646) (lf 9663873040) (lf 12953510057)))) (node (node (node (lf 4764803079) (lf 2588730) (lf 136904835670185) (lf 136349106503696)) (node (lf 47830836387863) (lf 129206509478091) (lf 66528306159701) (lf 1335363)) (node (lf 127005338443943) (lf 133605361344659) (lf 3309861) (lf 113262583201856)) (node (lf 106114751766673) (lf 1567303803656110156) (lf 3342691) (lf 131957099724906))) (node (node (lf 92368641532038) (lf 11953940565911115726914) (lf 129758144315562) (lf 15435874328)) (node (lf 10738704532) (lf 1695823) (lf 1693423836756508760) (lf 16241279011)) (node (lf 1400875) (lf 14564368533) (lf 3473719) (lf 1597541)) (node (lf 102816485367955) (lf 1585337443753328672) (lf 3375473) (lf 102816485367955))) (node (node (lf 113811198713999) (lf 98531217785703672605851654) (lf 1974385) (lf 1278053)) (node (lf 2214797329) (lf 7583965263) (lf 8657969217) (lf 131953073193006)) (node (lf 8633913991695749628042) (lf 972895731106496662) (lf 3293509) (lf 126457662455886)) (node (lf 1396146124410372118) (lf 1908965) (lf 3449251) (lf 1396146124410372118))) (node (node (lf 188435) (lf 7047094345) (lf 1990771) (lf 14630469662)) (node (lf 1417379) (lf 1080978823360118928) (lf 3178773) (lf 136351656640566)) (node (lf 96768768655502) (lf 119311374647496) (lf 3473751) (lf 128657491050586)) (node (lf 16711688361) (lf 66528037642343) (lf 10939924496) (lf 16711688361))))) (node (node (node (node (lf 1204359) (lf 136352328237224) (lf 13282196222757368004680) (lf 9664225296)) (node (lf 10134659219) (lf 13490512009) (lf 1666395641519685682) (lf 16107044894)) (node (lf 1482925) (lf 63228026200147) (lf 3277083) (lf 117660227125306)) (node (lf 62125695688721) (lf 51133398278219) (lf 3490139) (lf 15705350250))) (node (node (lf 9597689991) (lf 12953452704) (lf 1925227) (lf 11677319192)) (node (lf 118209782145171) (lf 1679437) (lf 136905641320629) (lf 14362632278)) (node (lf 127005875298439) (lf 6241820755) (lf 3359023) (lf 126456722931776)) (node (lf 132503030800529) (lf 14832738461) (lf 3309929) (lf 136355683172466))) (node (node (lf 1171471) (lf 1876169) (lf 1639371844329701452) (lf 1277982)) (node (lf 2214846479) (lf 1504246261309063182) (lf 16443613405) (lf 102266258800686)) (node (lf 129204361732267) (lf 47834326425623) (lf 3350935) (lf 15705071722)) (node (lf 133602945163411) (lf 106993846205060452603936802) (lf 3391859) (lf 133602945163411))) (node (node (lf 927837190414786694) (lf 127007083520135) (lf 13577380161132188991536) (lf 16644276344)) (node (lf 12886220956) (lf 5436416017) (lf 3219847) (lf 12214362166)) (node (lf 1433647) (lf 8120901719) (lf 3342663) (lf 119861129461846)) (node (lf 12282388647) (lf 1612345848116297798) (lf 3359103) (lf 12282388647)))) (node (node (node (lf 1335435) (lf 483379) (lf 132506789404841) (lf 119856431841296)) (node (lf 14161436819) (lf 14564270217) (lf 134706483585203) (lf 11678277678)) (node (lf 1368103) (lf 63228026183699) (lf 3473695) (lf 126456320278586)) (node (lf 132503030849709) (lf 1558296054712647754) (lf 3375457) (lf 16242221170))) (node (node (lf 13355835527) (lf 680003) (lf 1630362445917274154) (lf 548888)) (node (lf 10330573015638421454868) (lf 7315628109) (lf 16712114357) (lf 1335397)) (node (lf 1384615) (lf 7852499029) (lf 3506479) (lf 136352327729216)) (node (lf 63225878470707) (lf 1761487) (lf 3457387) (lf 63225878470707))) (node (node (lf 43433863553039) (lf 1026937276964864194) (lf 15906726093) (lf 12483526714)) (node (lf 18144022437905) (lf 13893197967) (lf 1933532) (lf 113261375242286)) (node (lf 102816082649227) (lf 1540278906820018198) (lf 3506497) (lf 16241942642)) (node (lf 8929043885775664726162) (lf 8929260084949279064226) (lf 3539315) (lf 8929043885775664726162))) (node (node (lf 44533509398537) (lf 7896134315035445444742) (lf 132507057856689) (lf 12214255646)) (node (lf 417827) (lf 114912858316945) (lf 3326211) (lf 119858981978166)) (node (lf 1360113478899417102) (lf 8120901717) (lf 3490127) (lf 128657222615126)) (node (lf 100617260679318) (lf 128108608643271) (lf 3473791) (lf 100617260679318)))) (node (node (node (lf 873787397950750854) (lf 1532074) (lf 136905372803273) (lf 128652524994576)) (node (lf 17044108140563) (lf 50033081294923) (lf 1099011914909499570) (lf 12483584058)) (node (lf 10847144912192639614982) (lf 133605361361107) (lf 3195173) (lf 136351925076026)) (node (lf 106114751783057) (lf 1810525) (lf 3514795) (lf 131956831289446))) (node (node (lf 7305658333200028598407) (lf 1728707) (lf 129207851638955) (lf 14630469656)) (node (lf 6107389983) (lf 14832771277) (lf 13872528070710125199448) (lf 15704809578)) (node (lf 1384585) (lf 14295916693) (lf 3359031) (lf 14362894422)) (node (lf 102816619602099) (lf 5973352481) (lf 3244397) (lf 102816619602099))) (node (node (lf 96216999387275) (lf 56630687948871) (lf 132507057627309) (lf 13825704014)) (node (lf 2214846481) (lf 5436465229) (lf 1056889) (lf 15369355310)) (node (lf 6862972516324592599178) (lf 14430134471) (lf 3195205) (lf 119860592590926)) (node (lf 1482901) (lf 893029) (lf 3252619) (lf 1482901))) (node (node (lf 936845490254913678) (lf 5973286983) (lf 132506990543024) (lf 1597470)) (node (lf 1466531) (lf 132505178579089) (lf 3514795) (lf 128655075131446)) (node (lf 96218744414351) (lf 8120901657) (lf 3342675) (lf 14630559834)) (node (lf 16711688375) (lf 127558852591782) (lf 10470162448) (lf 16711688375)))) (node (node (node (lf 1543626759) (lf 2588736) (lf 9150666052579048063144) (lf 1277976)) (node (lf 47832447000599) (lf 129207314784459) (lf 1675403390463279188) (lf 1597603)) (node (lf 127005875314855) (lf 8043744303020015894674) (lf 3326245) (lf 117660629778496)) (node (lf 132504104607917) (lf 14832853205) (lf 3424615) (lf 133056611369066))) (node (node (lf 109962438189190) (lf 1646787) (lf 129207784521898) (lf 15704342552)) (node (lf 120957017759892) (lf 44535523139655) (lf 136905641238745) (lf 16241680498)) (node (lf 58827831894059) (lf 16443482325) (lf 3506487) (lf 1876163)) (node (lf 133603213615283) (lf 1585337443753263136) (lf 3441009) (lf 133603213615283))) (node (node (lf 113811198697611) (lf 98531217821732469624815622) (lf 70926084186217) (lf 15436316774)) (node (lf 4362346521) (lf 5436465169) (lf 1056833) (lf 133052584837166)) (node (lf 11879686315) (lf 1777753) (lf 3342661) (lf 128656685744206)) (node (lf 170427993702438) (lf 1941733) (lf 3539321) (lf 170427993702438))) (node (node (lf 3422740499) (lf 7047159881) (lf 64329148555347) (lf 827422)) (node (lf 1482915) (lf 1080978823360086160) (lf 3375385) (lf 105565599039546)) (node (lf 96218677297294) (lf 136354006221012) (lf 3490135) (lf 131956025983066)) (node (lf 105565331554472) (lf 62129454243913) (lf 95667175669776) (lf 105565331554472))))) (node (node (node (node (lf 1335431) (lf 136352328220840) (lf 13282196226605860028488) (lf 13087408144)) (node (lf 12013707411) (lf 14564335817) (lf 1666395090623021106) (lf 16241279006)) (node (lf 1876141) (lf 63228026216531) (lf 3359007) (lf 119859250413626)) (node (lf 62126769446929) (lf 6241869907) (lf 3244381) (lf 16107044965))) (node (node (lf 13355786375) (lf 1597507) (lf 59930565173323) (lf 12214255640)) (node (lf 118209782145159) (lf 6241755211) (lf 16443662549) (lf 14630469667)) (node (lf 6715398561535624495238) (lf 7852433491) (lf 3408175) (lf 128655746220096)) (node (lf 132504104607889) (lf 995415378645057692) (lf 3342697) (lf 132504104607889))) (node (node (lf 43431850270727) (lf 1745101) (lf 16175177963) (lf 1335452)) (node (lf 2080563215) (lf 1504246261309030414) (lf 16376496348) (lf 105564793733166)) (node (lf 102815948431499) (lf 1540279456911474758) (lf 3375425) (lf 16107044931)) (node (lf 133603213598867) (lf 106994141352965631956762658) (lf 3424627) (lf 133603213598867))) (node (node (lf 1187857) (lf 127008023109831) (lf 13577380161132188794928) (lf 286750)) (node (lf 12886220944) (lf 7583965201) (lf 3252619) (lf 13087719478)) (node (lf 26941189349415) (lf 5973401625) (lf 3359055) (lf 14362124374)) (node (lf 12282388631) (lf 1612345848116297766) (lf 3383707) (lf 12282388631)))) (node (node (node (lf 1597579) (lf 3959840811) (lf 136904835915977) (lf 9664503824)) (node (lf 151738241949714) (lf 15638012041) (lf 134156727894226) (lf 12214255651)) (node (lf 56628540203047) (lf 102158438002440724053245970) (lf 3490079) (lf 128655343566906)) (node (lf 106114751783081) (lf 14832853203) (lf 3440993) (lf 16643981413))) (node (node (lf 11208417415) (lf 811075) (lf 1630361895557480490) (lf 1597464)) (node (lf 10330573015638421454856) (lf 14027432139) (lf 16443416757) (lf 1876131)) (node (lf 15637749927) (lf 14564368595) (lf 3522863) (lf 13825065027)) (node (lf 63225610002451) (lf 14631485646) (lf 3506539) (lf 63225610002451))) (node (node (lf 25840603750407) (lf 1630279) (lf 15906726061) (lf 12886179904)) (node (lf 35736342749209) (lf 13893165199) (lf 16376496348) (lf 117659421818926)) (node (lf 129205167055019) (lf 14564384979) (lf 3522881) (lf 16643981379)) (node (lf 8929061900174174208146) (lf 8929278099347788546210) (lf 3277173) (lf 8929061900174174208146))) (node (node (lf 97317584773263) (lf 8486430125394151096454) (lf 132507057660081) (lf 12482723870)) (node (lf 811043) (lf 132505178595529) (lf 3350935) (lf 12214640694)) (node (lf 1360113478899384334) (lf 5973385241) (lf 3244369) (lf 131955757547606)) (node (lf 12953510069) (lf 127558852821190) (lf 3506559) (lf 12953510069)))) (node (node (node (lf 1105927) (lf 12550815914) (lf 136905372803241) (lf 131951059927056)) (node (lf 17044108140551) (lf 58829174317131) (lf 133605831098546) (lf 12885426211)) (node (lf 100617059377319) (lf 133605361377491) (lf 3227941) (lf 12885450816)) (node (lf 132504104607919) (lf 6241869909) (lf 3539297) (lf 133056342933606))) (node (node (lf 40133852274697) (lf 1859779) (lf 129758144512202) (lf 827416)) (node (lf 6107389971) (lf 15906513101) (lf 1693423836756607080) (lf 16107044899)) (node (lf 1908905) (lf 14832836821) (lf 3408183) (lf 14630469699)) (node (lf 100617462112403) (lf 1585337443753328720) (lf 3342701) (lf 100617462112403))) (node (node (lf 96216999387271) (lf 47834057990151) (lf 15906480301) (lf 14362574934)) (node (lf 4362346527) (lf 62127843434573) (lf 8658034753) (lf 126455514972206)) (node (lf 8633859947400709554314) (lf 14430134423) (lf 3227973) (lf 13825253454)) (node (lf 2007221) (lf 958565) (lf 3375481) (lf 2007221))) (node (node (lf 936845490254913672) (lf 7047028807) (lf 132506722107568) (lf 13825064990)) (node (lf 1859747) (lf 132505178546321) (lf 3547567) (lf 131953610063926)) (node (lf 96768768688294) (lf 136903762043093) (lf 3359063) (lf 15369715802)) (node (lf 16711606441) (lf 127008761233574) (lf 9663922192) (lf 16711606441)))) (node (node (node (lf 4764852231) (lf 1581121) (lf 8855486620552901755048) (lf 245784)) (node (lf 47830836371475) (lf 129207314768011) (lf 1675405039932047444) (lf 13825064995)) (node (lf 100617059360903) (lf 8929206032956583854226) (lf 3211559) (lf 119859653066816)) (node (lf 132503030833297) (lf 14832853197) (lf 3457383) (lf 136355146301546))) (node (node (lf 11476787339) (lf 1679555) (lf 1941613) (lf 16107044888)) (node (lf 120957017759892) (lf 44535523106831) (lf 16712114409) (lf 16643981347)) (node (lf 1342104577880973346) (lf 16443416725) (lf 3522871) (lf 15435874371)) (node (lf 133602810945683) (lf 1585337443484827680) (lf 3457393) (lf 133602810945683))) (node (node (lf 113811198697607) (lf 127007486189767) (lf 62129722499121) (lf 15704752234)) (node (lf 4362346513) (lf 62127843434513) (lf 3162371) (lf 136351119769646)) (node (lf 15906218155) (lf 5973401685) (lf 3162439) (lf 131955220676686)) (node (lf 170427993702422) (lf 2007269) (lf 3187075) (lf 170427993702422))) (node (node (lf 417811) (lf 14027399367) (lf 64329148424243) (lf 1875998)) (node (lf 1417385) (lf 1728595) (lf 3424537) (lf 12482797626)) (node (lf 1450033) (lf 136354006221000) (lf 3539287) (lf 133055537627226)) (node (lf 1116998272919437480) (lf 66527500755017) (lf 100065222246416) (lf 1116998272919437480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9323d3c2db0585 0x179c28347a9850e 0x14a23d5c5470a0f 0x1ebe2ce87ad8bb6) (w 0xfec3d8c3750c75 0x1e8c1ba863e8f67 0x1ede05a87148f6b 0x153a3dcc7810d12)) (q (w 0x1eee110854f89ee 0x15323d8c7b10f31 0x1ef6287822109ea 0x15243dfc5db0bb1) (w 0x17642ed85bc8f83 0x1f0e1e483ee8b7b 0x163a292c5e70a49 0xefc2ecc5d90bb6))) (q (q (w 0x12d23e3c4b90f8b 0x141c2c647c987f6 0x13423e6c0c90f97 0x175a27cc4f90bca) (w 0x179c2c647cf8bce 0x1f4e2f385e48fa3 0xefc3eac4d10b1a 0x156c2c5851a8faf)) (q (w 0xe5c3ecc23b01f2 0x167e279859e8fb7 0x2d434247dd87d6 0x1f863be87110fbf) (w 0x13443e9c7d30bad 0x14d23f2c7c90fc7 0x8dc21b47cf8f9e 0x4bc21147e78466)))) (q (q (q (w 0x1fae2f385ba8fd3 0xbc412647ed8bca 0x146c07c42ed85da 0x146e27b851085e3) (w 0x110c2ab85d50b69 0x150410d44438476 0x86e07c851709ce 0x5aa273c14f02f9)) (q (w 0x122421b4517821e 0x1fbe24582108a83 0x13423f8c1830441 0x13dc2f847f38bde) (w 0x1432288c51109a2 0x7b23fac52b0b82 0x1a223fbc3eb021a 0x1df23fcc781016a))) (q (q (w 0x4f40b647df8fbe 0x1ff62a382208ff7 0x1ffe07a81c70029 0x322298c5df0a61) (w 0x722400c0d10132 0x57c264480383a2 0x201e2238470900b 0x1024404c12107e1)) (q (w 0x1b1c37187251017 0x124a406c72d0e52 0x16542c9480f8942 0x15aa409c54d1023) (w 0x16542b648158b82 0x14e240bc52d0adb 0x179c2c044f189e2 0x206626e86fc8b03))))) (q (q (q (q (w 0x1aa639c86a90029 0x1a6638c86990029 0x1a5638086950029 0x8922f5c5eb09a1) (w 0x14aa40dc4cd02c2 0xf7c264481d89e6 0x52410c3dd103f 0x14d2357c24d0d5e)) (q (w 0x14d60f085470bce 0x784411c4f50a79 0xf7c26348258a1e 0x176c2bc482787ba) (w 0xd2c414c50b0af3 0x15de2f385769057 0x52416c4f10a15 0x17b2348c6e70d22))) (q (q (w 0x5bc268852b0b82 0x13de27b852e8a57 0x7b2297c1890449 0xe7c126482f8242) (w 0x20c61b286fa873f 0x143a419c5770b19 0x164c1de450f89ea 0x1a9408544f589ea)) (q (w 0x154c11d46a58ed2 0x3e4277851c906b 0x14760a0821489df 0x10e241bc4a10921) (w 0x179c2b348398792 0x160a41dc58d0bcf 0x128426145838bc6 0x143640a850c907b)))) (q (q (q (w 0x1a0426c84090d09 0x210626a8688907f 0x210e26e84d50e59 0x211608d840d07e9) (w 0x14e2423c4d50df5 0x67411247ad8f5a 0x20ae41580c89093 0x5f2425c12107e9)) (q (w 0xc1c3bc484d8242 0x8dc1fb47978f2e 0x1ef4064484f8462 0x21460a682148f7b) (w 0x214e34686cb0029 0x1a8639886a10029 0x1a1c42ac3c30d05 0x216626a879890af))) (q (q (w 0x216e1ec83df091d 0x11d423982890841 0x17be2ca85ee90bb 0x1e8a42fc5110191) (w 0x11da430c4d909aa 0x16fa431c2870516 0xd9436f486589e6 0x40410048678d9e)) (q (w 0x4141014101840a 0x604110420181fe 0x21a62ed85c6840b 0x84a435c5d70975) (w 0x1eb40b8486d83a2 0x21be0d582128f5b 0x144c438c5df09bd 0x12e2439c0f90002)))))) (q (q (q (q (q (w 0x138c000449b8936 0x13962b084e389ca 0x243ac5e30b89 0x12ea26fc4e109be) (w 0x562270c1e10f9e 0x178c29347cf82ba 0x21e6044821290ef 0x21ee38a813d0dbd)) (q (w 0xf3243ec2ef0499 0xbe21e6c0f707b2 0x21fe23984750512 0x220601f80410879) (w 0x10e2441c3a10ca9 0x12642644885888e 0x159e3f58566910f 0x13ce2df84f30a95))) (q (q (w 0x11a22dfc4990995 0x111c26347eb85ce 0x222e0d684869113 0x132a1cfc39d073d) (w 0x21dc2e2488d83a6 0x223e1ca85be8b8b 0x5e22d6c5c10b59 0x10fc26348918256)) (q (w 0x225621f84c89127 0x14dc2f1c5e30b51 0x226621f84cc912f 0x171e2e385db0b55) (w 0x16a244dc40b08e1 0x43c0ee45a990ee 0x227621f847090ef 0x15c244fc33d0999)))) (q (q (q (w 0x132a2b8c5530bbe 0x11dc39448a18956 0x229609d82189147 0x10822cec5db0b39) (w 0x229e23884750266 0x1bf2454c0ff040d 0x7440fe48ab8426 0x130c09b841e915b)) (q (w 0x18bc3118014883f 0x443885528c47 0x4c410145538476 0xf042484871844a) (w 0x22c60e181ec915f 0xf2a459c339098d 0xb9c1df43cb87b2 0x170e2ca85c2916b))) (q (q (w 0x123a45bc1c30425 0x54c10a48b9867a 0x106c1bc84c29177 0x22f609b84c28837) (w 0x22fe36180490bfd 0x12e2460c1c3092d 0xeea3e9c4d10fa6 0x160c2f448c38faa)) (q (w 0x154a462c4d1071a 0x9fc1fa48c7852a 0x20b406448c98512 0x1234258482d83be) (w 0x68c23948cb83a6 0xb1441d83b6919b 0x102423b48cf85b6 0xd2c41983be91a3))))) (q (q (q (q (w 0xc2418085529067 0x5fc1fc84768613 0xefa469c2210976 0x1f1425d47cb8f96) (w 0xf23e2c3fb06ea 0x9603b8075004a 0x172a03ac89102f9 0x172e2c284810b2a)) (q (w 0x12422c9c5c30b25 0xb8c23145c38386 0x176c2f543fd87fa 0x15f229cc1df0a72) (w 0x17b426848239046 0x15ae2b585c10bdb 0x111c36d45c18592 0x744225810a9123))) (q (q (w 0x32246ac8bd083e 0x1b1246bc3491052 0x136444846c58432 0x236616d84629123) (w 0x123a46dc2d9077d 0x17bc2be48dd894e 0x237e1a585ef89a2 0x1342470c4310431)) (q (w 0xcdc26545e98bd2 0x1a34251849311aa 0x344312468d8daa 0x238e1ca84ca91ab) (w 0x129c47188d51185 0x23961d6866b10ce 0x118a473c8d50cd5 0xfec16d83bb0b26)))) (q (q (q (w 0x111c25386db11c6 0xdd431248e9887e 0x1b3447388e911d7 0x15762ae823a91d3) (w 0x1a3436f88e511d1 0xf2446e468d8dae 0x2394448868c91cb 0x224623584c28d1b)) (q (w 0x20ce04e80dd1065 0x17962f287d1076d 0x237a2bec5950af9 0x54c3ff47d18146) (w 0x16f62de846282a7 0x1b1a29fc5510a7d 0x37446148e591a6 0x23b6226824c91d3))) (q (q (w 0x1a3636a86cb0d1a 0x132a3f6c7ed09a1 0x113412683330662 0x1a3634686cb0daa) (w 0x32c06b82250d8d 0x23c609683f091df 0x4741f848f38822 0x8ea47bc41111eb)) (q (w 0xcc13645578aae 0xfda47cc3ef07e2 0x1fa41fb48fb84d2 0x102426147e987de) (w 0x23fe25084c891fb 0x10ea480c4a1098d 0xd6a481c13b0526 0xe943244905849e))))))) (q (q (q (q (q (q (w 0x156e2ad823a920f 0x13323f7c7ef0991 0x241c2664909856a 0x1b54365824d120f) (w 0x1794268490b8d1a 0xb1441d83bc8bcb 0x15c411d483b8096 0x1b1c0d385fc8ae3)) (q (w 0x1612486c0d701aa 0x1a3426445858b2a 0x1b5c3f286da921f 0x243c253890a8fcb) (w 0x10dc02182a09217 0xe54263490f8872 0x219c1fc84b49223 0x244e36f86cb11f2))) (q (q (w 0xf3248ac40908e1 0x3dc1e543cd846e 0x73e07a81ce8797 0xc72093c0f1024d) (w 0xf7c258431d846a 0xf3e07b83ce8963 0x732136c23104d9 0x8d418f41cd81ea)) (q (w 0x5560798154863f 0x55a0acc0f302b1 0x8cc150415781e6 0x4a607881288543) (w 0x72a137c23104dd 0x3d40e441cb81ea 0x56e079815a8393 0x1162119c2330545)))) (q (q (q (w 0xf6c20e42a387ba 0x108e1ed8422883b 0x200a210c3db0841 0x3cc3e7445981ea) (w 0x200e1ef88ca8f9f 0x100a3e4c4d30f91 0xf5c24e440387a6 0x976114825c893b)) (q (w 0x101a202c3d30809 0xf5c24f440787a6 0x6ce07681b2893f 0x4420d8c0ed0361) (w 0xf54222411181d2 0xc461168310888b 0x4fa187c22d061d 0x3a408a413f81d6))) (q (q (w 0x44e0748112822b 0xf1a12dc22904b5 0x3bc1e243c781de 0x20fe41f8840878b) (w 0x233a45ac4d91169 0x8ac46348cb89b2 0xc261168308918f 0x20ca3e2c4d50f89)) (q (w 0x135c3fe483386ce 0x13ae27580008ffb 0x2276c4ed0001 0x144c07c400189d2) (w 0x144e28a80f889d3 0x8ea07cc51901f1 0x156411d45158aaa 0x13462f884d08477))))) (q (q (q (q (w 0x140227fc5db09fd 0x154428145018b2a 0x14662ef855e8a07 0x1452289c5e10a25) (w 0x17542ab45158bc2 0x62dc80008aa3 0x8ea07cc5b901f1 0x162c2b1423b8b72)) (q (w 0x13ae2c584ea8aab 0x13b22abc58b0ab5 0x3c400a44ed8a8a 0x3f607e801481e3) (w 0x5207bc0f70029 0x3d400a40f381e6 0x3ee07d801481eb 0x522a2c69b0029))) (q (q (w 0x19a400a45598d5a 0x157e35880148ab7 0x522b1c6bd0029 0x191c00a458b8d72) (w 0x16e636080148b2b 0x522eac6b50029 0x1c08540158bf6 0x36006810a800f)) (q (w 0x42a008c0110215 0x8bc1e3410b8d3a 0xf1611783c4878f 0xf121e3c3d1078d) (w 0x8dc1e543c587a2 0xf3e1ec83ce8bb7 0x3da2efc3331005 0x89c2a240f7846e)))) (q (q (q (w 0x151639d8558844f 0x156a085c73d0215 0x1d042af45598cea 0x157e3a685628ab7) (w 0x16522b1c7490b15 0x1d442dc458b8ca6 0x16e63a285d48b2b 0x72200ac6070029)) (q (w 0x160c2b445d5824a 0x79e0f384588ad3 0x3d22f0c08d0921 0xc722f8c00d000e) (w 0x11d22f0c48f0bc2 0x114426645fb8572 0xffe1ff87d88c0f 0x84a323c4f90a8d))) (q (q (w 0x13ac2994669891a 0x1a6e25384ca8a67 0x22e234ec451114d 0xccc24b46ad8662) (w 0x2dc09f46b18922 0x155c41a852309be 0xe3412b8251055a 0x16141618429085e)) (q (w 0x17b43f988150b5a 0xa6434586c90da6 0x1ad612787e8816f 0x12ea35cc6470441) (w 0x214a35ec2210f82 0x1b060068011000e 0x22ba39dc4a10995 0x7ec360473d8356)))))) (q (q (q (q (q (w 0x2fa3e0c6d503f2 0xcfe2658649067e 0x1202401c09d0691 0x155c2d248538932) (w 0x26c06688d6915f 0xcfc12648b986d6 0x175c2df84b8867f 0x168c20148cf8aee)) (q (w 0x13cc23445138a26 0x172c1c649178442 0x93425388e28b97 0x1b742f286cb0daa) (w 0xc2248cc6db05b6 0xa6405b87a704ae 0x15b416d868b0da6 0xf2448940b78fe6))) (q (q (w 0x16641e380b70db2 0xedc20083970aae 0x1fcc3df8811096a 0x1b2436986cf0bd6) (w 0x1b3416d86dd0dbe 0x304324491b87c2 0x8e4187491d872a 0x13b42b2857504ba)) (q (w 0x1e9c1c6801f0102 0x232c2c685e70b02 0x1b2414c891d076e 0x1b4436d82db0d16) (w 0xd0436f87e507c2 0x159648586d88473 0x1b7c3f2891b0472 0x246415286db0dba)))) (q (q (q (w 0xeda11cc6cd0da2 0xb6c3f9881111c6 0xac421b48cb8db6 0x8e424c88ca9233) (w 0xe5426642398d9a 0x19aa48dc4511197 0xb4c23c890d921a 0x114448d83b71186)) (q (w 0x100a48ec7f31022 0x123c2d183cb07c2 0x9ec16a82ff0a2a 0x129c47183b7071a) (w 0xfe448e824d0642 0x1efc2c18811096a 0xa642f585e90fe6 0x1b4c36a86cb0db2))) (q (q (w 0x1b7436886cd0d92 0x1b7436f890b08b6 0x247622284289217 0x123c2a883c10b6a) (w 0xbfc18082d905aa 0x2044447838d076e 0x17a43f985830bc6 0x116c36486d30532)) (q (w 0x242c2b283018932 0x1b7436886cd0d9e 0x1b0636a86c09217 0x246c48fc69b0499) (w 0x248636a86cb072a 0xc3a483c451120d 0xb6416a85718ae2 0x20441c683b70102))))) (q (q (q (q (w 0x10fc21485af0b0a 0xc4c24783c10992 0x241c1268321094e 0x1b5436582991242) (w 0xd0436e86c90da6 0xe322b2c6dd0aca 0x159448549078532 0x8e636886cd0472)) (q (w 0x157403dc07b09d9 0x95c1cc83970acb 0xd1c1a483b704a2 0x17ac3f985791022) (w 0x1b2436986db05b6 0x1b3c18386cd0d16 0x95c1cc85649217 0xd1c1a4838d04a2))) (q (q (w 0x17ac2f485790b06 0x93436c83210532 0x1b543658451088e 0x232c34586c90da6) (w 0x2312190c6cd060e 0xaf41db48c58532 0x160c4088347071a 0x17ac2f487f30af2)) (q (w 0xc1c4858321057b 0x972190c6cd0d9e 0xb143d3825d803e 0x15841c4858385b6) (w 0x118c1fd84010a2a 0xe5c1cc86c90da6 0x16ec3f9856d05b6 0xd0436f889909f2)))) (q (q (q (w 0x1442a9490b872a 0x1b54228833e9247 0x1b6c1ca88cb0d96 0x111c266433f9216) (w 0xc8419f86cc9217 0xcfe16d85e48643 0xf0c23e84030969 0x16d448e85eb0f7e)) (q (w 0xc1428a85510b46 0x17a42f18299118a 0x111c48684748807 0xb6416a84030db2) (w 0x230c40883b705a6 0x1b6c36486d30fe6 0x1b3419086df067e 0xa641e184288643))) (q (q (w 0x11f621f84470db2 0x8e215ec3070579 0x139211cc6d10642 0xb142c1830d003e) (w 0xc8616d838d0f4e 0x13961d183a50499 0x1b543658649099a 0x69c11086c68b47)) (q (w 0xb7423a85fd02fe 0x19aa2dac3bd05a6 0x204416283bd018a 0x31614c87f30ada) (w 0x179616d868d0db2 0x160c3d383e308c5 0x178c2b685bb0852 0xa642f487f309f2)))))))) (q (q (q (q (q (q (q (w 0xdc421f868d0db2 0x23ac11c43e386ca 0x13bc2db42398dbe 0xfe444384b48b07) (w 0x1efc1db82d308e2 0x16de3f985eb1022 0x1b02459c3371165 0x158412e490d833e)) (q (w 0xec428a82c50586 0x374312492586e2 0xb6416a8402924f 0xaec11c4403876e) (w 0x23ac1df49298706 0x23ac36f492b8196 0x1f6a496c33f11d7 0x9c449687db8732))) (q (q (w 0x1fcc408892b1252 0x1a2c36486d305b6 0x102c1f749298dbe 0x111c2db492d84c2) (w 0x22761fc889c8b6f 0x23ac2db84030db1 0x1b2436987f31022 0x100e49486db0dbe)) (q (w 0x8922dbc1d30425 0x1b1c2fe88eb834e 0x24be06580dd01b6 0x11f436c82991249) (w 0xe6436486d3088e 0x178c4658365072e 0x1b7c3f985e90ada 0x24c649486db0806)))) (q (q (q (w 0xb742fe80e111c9 0x8e406583bf05a6 0x11f41e786d7125a 0xe0c15d86cb088e) (w 0x1b7c3f9881108f6 0x1b2403d447d899a 0x95c128855d0d16 0x1b3c1838349068e)) (q (w 0x153c3df85e308fa 0x13442f585e90afa 0xe5436486d30fe6 0x100c32483970732) (w 0x1ee49889290db6 0xf24201c26107dd 0xfe41fd86d708fb 0x31443286d908c6))) (q (q (w 0x10fc2f282db0bda 0x122624484c88bcb 0x11a40bf88ef0cd5 0x21941e486d707f6) (w 0xef406286d90bda 0x1b6c16d87f31022 0x1b6411c8241121e 0x1fcc06288111256)) (q (w 0xb6c1c182bb0d96 0x1b7443386db0bca 0x1b622f2c6df00f6 0x15cc18748e58532) (w 0xb5411d866b0166 0x1b2436988c5018a 0xc3e1e4892c818b 0xdb406284470db1))))) (q (q (q (q (w 0x11c2062c37106ca 0x16d22b9c28304fe 0x1fcc2a7881111ce 0x1ec2f280c509a2) (w 0xa2423940c58dbe 0xc3c34645b588ea 0xb1412e82c2861f 0x17960d3847684bb)) (q (w 0x314477c8e71185 0xd2c00e82c8818b 0x1f0c36c492984ae 0x249413082991263) (w 0x118c1fc83fb0dae 0x1fcc2f6856d10ca 0x15841d8836507c6 0x1b2436983710a2a))) (q (q (w 0xf8e21f83970732 0x96427680b30cd5 0x1fcc2b689250586 0x1b6c22386d90532) (w 0xec41b2868b07c6 0x1b2436983710aba 0x10da1d8c3970732 0xec426643e38792)) (q (w 0x1ec36e8867072a 0x3021d8c0c50dbe 0x11f43464925872a 0x158412e82990db2) (w 0x118c1fc84010a2a 0xd0436486d3087e 0x1ad43d344018dae 0x10dc48782930482)))) (q (q (q (w 0x97447282bb0792 0x1b5436586d70802 0xb6c1a083830dbe 0x1b4c28a85610db6) (w 0x12743e444018d92 0x9c411d85cf0802 0x2044432892b0472 0x1fcc2f687bf0ada)) (q (w 0x1b4c36d82db0bd6 0xe0c36f82bb0d92 0x1b7406283970732 0x123a11cc3b100f6) (w 0x24b449044018626 0x1b6414c84290782 0x178c266843f061e 0x1ec36e83950bd2))) (q (q (w 0x1002187c0c50472 0x127425a4401894e 0x173c24e87d288fb 0x100412682710476) (w 0x1b2c22384510796 0x1b7436486d30daa 0xc3c26683970732 0x3141ca86df0472)) (q (w 0x1e9a11cc3b100f6 0x24c2187c347070a 0x1b7436b83c7016e 0x1b2436985570b32) (w 0x173c23e83f904aa 0xc3c12782510476 0x1fcc2bc87bf0ada 0xe6436486d30bd6)))))) (q (q (q (q (q (w 0xc0448940b7872e 0xf1c2cc855704e2 0x1b6414c84290782 0x1b24369843f088e) (w 0x1b741cb83990576 0x1b3c05b86db0dae 0x1ec06283b10472 0x178c2f587bf0dbe)) (q (w 0x3141ca84cd0bd2 0x15e41c3834680f7 0x1b3c03d82550bd6 0x1ee1d880c50472) (w 0x154a05bc4a90921 0xb0a062c2d905aa 0x13b211cc2ab054e 0xe6a00ec2c7003a))) (q (q (w 0x1f4a11dc5510b0e 0xc0636f8867111e 0xc021c2c2ff091d 0xc0603d86d10752) (w 0x97612e855505e1 0xbc623182ad0885 0xec615682a70851 0x1922180c30111dd)) (q (w 0x111c26444438742 0x219c1d486d088fb 0x133203dc07b0602 0xa4c16243018722) (w 0xfdc14183f08723 0x155633484ca8a2b 0x11c22b0c2930725 0x1504444458785a6)))) (q (q (q (w 0xac44874541888e 0x13222e7c3c907c6 0xa2c40346698916 0x6f4248468d850e) (w 0x122448746b58952 0x1f2624582128913 0x9541fc83ef0dad 0x8e423183c1049e)) (q (w 0xc7216bc2d70762 0xd1a1d8c2a10016 0x52410a48e584aa 0x244e2df87d291df) (w 0x101227ac4f50fe5 0xcc0934921915e 0x73a019c3f107de 0xbe2495c1ed03a2))) (q (q (w 0x11cc2388131121a 0xc2c04f834c921b 0x24ce20a824c9263 0xd1c16183030189) (w 0x31612a89291262 0x24a61bc83770499 0x100a49ac40f07dd 0xa0447c4403881e)) (q (w 0xd7c491428187de 0x95449880c50592 0x1ea2062c2d505b2 0x13323d4c337056a) (w 0xd9c3124923889e 0x235449cc3bf126f 0x1fcc40883a90d9e 0x24ee48586db05b6))))) (q (q (q (q (w 0xefa49ec8ed0999 0xb6c3f9881111aa 0x250636d893f86ba 0x24ee368893b0cd5) (w 0x884360819d0d8d 0x250e2da817f0262 0x24ee36884431275 0x114c1d4894311f1)) (q (w 0x23cc25686c111aa 0x2516365840911fa 0x15f42b680c50585 0x120417f856104aa) (w 0xf941fc84c30932 0x1a2c36486d304aa 0x15861d486ce818b 0x16743f9807b018a))) (q (q (w 0x1b5c1e185eb10d2 0x1ec15d8945018b 0x13324a2c4f90a8e 0xb5c490494788ae) (w 0x1b3c1b1889908c6 0x16ec25986c90da6 0x17a42f187f30ada 0xef4195807b07c2)) (q (w 0x251436d82db077e 0x1b4433586cb079e 0x1b6427c858d0dba 0x235436883a91276) (w 0x19ac36e80c50cd6 0x316368893b0db2 0xa0216bc9470499 0x1b2c4a084090752)))) (q (q (q (w 0x1482195c07b0576 0xd2c010811109d6 0x9541f589310fa2 0x15f41e1868b0d92) (w 0x1fcc2f5859d0ac2 0x3141ae832b0dae 0xf3c33586d10dba 0x110c49d86d90d96)) (q (w 0x12b426540218da2 0x17ac4348480818b 0xc0c18585528223 0xb6c00e834c8657) (w 0x23f446386db04ae 0x1204243849900fe 0xc1c34583e1078a 0xa542ab85990aba))) (q (q (w 0x1b0200ec6c90da6 0xa4c2e5425791e6 0x243c0ae83c10876 0x12b409882b50d82) (w 0x11cc1ca88070932 0x111c485840911fa 0xa5618383830d96 0x166426183c510a5)) (q (w 0x944178855707f2 0xe5c49c83b3061e 0x109436486d30732 0x1b6c16d830707c2) (w 0x72128c2bb052a 0xaf41c6836306be 0x15f42c2886904a2 0x17ac2c685bb0ada))))))) (q (q (q (q (q (q (w 0x1ec18384f90fe6 0x7621286dd0042 0x37c1de88131285 0xbdc0ce85fd0d8e) (w 0xb4c15a890d0d82 0x11c41ca84ad0262 0x242c20488fd08e6 0x94603d82bb088e)) (q (w 0x4b41fa82611279 0x132c25686c10822 0x1b2c1ca88a11246 0x239c1de42958daa) (w 0xa5416d84f90b1a 0x7436782510db6 0x4c4239401d80f6 0xa562238251882e))) (q (q (w 0x1b4c21f83fd0fb1 0xa5436d868b0d92 0x132c25686c1099a 0xe541cc83971246) (w 0x8427c85bb00f6 0x201a15ec01d0dae 0x12b436042f187f2 0x11d4444815d061f)) (q (w 0x243c21c82af0562 0x1b2c2238295086e 0x1f0449386c6878b 0xef2208c44f07fb) (w 0x13e42c682db07fa 0xe9448743fd80f6 0x1b2c1fe86491246 0xb6c2c683bd0822)))) (q (q (q (w 0xe0c1e683c50db6 0x8427c82bd0576 0xc8200ec07b003a 0x231419f830704ea) (w 0x1e9c231843f1196 0xf8420486db05b6 0xa6403d868b0d92 0x15b427c85bb07f2)) (q (w 0x7436c87f30b0a 0x232a15ec6dd0042 0xf162148321887e 0x148c33580b5027d) (w 0xf14462830d09d6 0xf0c1f2842f04b2 0x16742f182bd0dae 0x1a2c36485eb0bd2))) (q (q (w 0x7436c82990dba 0x95a09fc3f90042 0x9dc490425788a6 0x1b6c16d87a708c6) (w 0x1b24369843f04ae 0x232c12bc3e10966 0xe5c1cc84c3095a 0x1b5c1e183c4857b)) (q (w 0x16ec2b685e3057a 0x1b7427c87f30bd2 0x1b6414c86cb079e 0x4fc03d8021003a) (w 0xa9412b85a2857b 0xc143678403049a 0x23142dd856d060e 0x1b7436a84f90fe6))))) (q (q (q (q (w 0x1b6414c86cb079e 0x12ac15e8021003a 0x1ec09f84c3095a 0x6ac10786c484af) (w 0x4ec26184990906 0x17a443485e3085e 0x95c36b83c30bd6 0xa6436e807b027e)) (q (w 0x76010801d0db2 0x224a09fc0cb0181 0xb6c19f8463072a 0x102427c86db0b76) (w 0x741ae83f9097a 0x24fc00e420f80f6 0x201c3d4890a84af 0x1b5436582570db6))) (q (q (w 0x1b6a12bc20f003a 0xaf616982db100e 0x242a12bc2570cd5 0xd441f74305872a) (w 0x83c12b83cf0502 0x83e00e82bb0d96 0xeec19f892f0db5 0x1134312891104af)) (q (w 0xd7436a86cb1252 0x7425e84f90b1a 0xc1c472428180f6 0xf0c1e2825687fb) (w 0x163414086d90532 0x18942f485e309f2 0x1fcc2be83fd0d9e 0x841ae820f0dae)))) (q (q (q (w 0xeda140c01d0dba 0x163422682bd1196 0x1b2c36a892909f2 0x1fcc2be83fd0d9e) (w 0x841ae820f0dae 0xa0400e807b0dba 0x13e42c682568503 0x7412bc35d0c4a)) (q (w 0x1b6414c83c3078a 0x1b5c2f485e30502 0x7636e8021041e 0x17aa010c5ef07f9) (w 0x1134264420f90d2 0xaf622784c88503 0x118a1e2c19f08f1 0xad412643fd912a))) (q (q (w 0x12940de84928807 0x128447182568823 0xff212bc07b003a 0xfe416d84f90b76) (w 0x7412b84a10986 0x114c26443fd80f6 0xf2c1c288c48887 0x1b6c20486cb0db2)) (q (w 0x95c25084c307fa 0x24021c2c07b003a 0xc541cf824d08a2 0x12941c286d0894b) (w 0x105423e83cb091e 0x1b2c1fe86db0812 0x95c25084c30daa 0x1284471807b003a)))))) (q (q (q (q (q (w 0x84200ec07b003a 0x127c240407b83a2 0xe16255824c84af 0x130a1e5c3671005) (w 0x164c23343fd898a 0xd1c011825a894b 0x17641dd45238692 0x166612183a68ac3)) (q (w 0x21f22d1c0a30191 0x22cc12642eb85d6 0x165a2ecc4470d1a 0x103446645ef8f76) (w 0x1b3c49b88c28bfb 0x189600e86cd075a 0x1892346c44711fd 0xefa312c66b11aa))) (q (q (w 0xfd22c9c4630b26 0xeb436746c58256 0x1fa23ddc01d0d9a 0x2f2145c3ef0516) (w 0x146429140bd8676 0x8c2b2433b906a 0xefc1a4834705c6 0x13e43f9858d0afa)) (q (w 0x1b2436983050db6 0x18941cb83990d16 0x1b4436e87bb060e 0xefc171833a8acb) (w 0x13e43f9858d0afa 0x7436486d30db6 0x1b040f881269007 0x11dc238812b02c2)))) (q (q (q (w 0x15e42c783bf05a6 0xfc41278269068e 0x133a429c40907de 0x12d424c83ef08d6) (w 0xd1c19d824f04ee 0x16342c785770f7e 0x1b2436982d3077e 0x1b3442986df07c2)) (q (w 0x12bc22986c08677 0x102c471824d099a 0xe5436a86cb081a 0x238c25786c090a7) (w 0x97c0958161049a 0xfbc23b847107e2 0x200c19d860710a6 0x7436686d507c2))) (q (q (w 0x18941cb8399072a 0x1b4436e87bb060e 0xcee3658565079e 0x8c129807d0aa5) (w 0x21d41a48347090e 0xf0c3f985e90afa 0x159436c833b0dae 0xe6434586c90da6)) (q (w 0x1eec1838625072e 0x1eec49b86d10dba 0x1f612f89348047 0x8a19dc2d30fad) (w 0x8e00e86cd0756 0x247a2b2c4a111c5 0x240445346d785de 0x1f6236cc24d08a2))))) (q (q (q (q (w 0xe1c40147bb84e2 0x1b3c31283970732 0x200e00e86cd075a 0x934360825f0d89) (w 0x114c47184a70952 0x1b54365847108ee 0x1b5436586d710a6 0xf84401891b072a)) (q (w 0x7436686250046 0x12843f286de8d8b 0x1eec36c46d78932 0xb4c47184a70dae) (w 0x1b143f98811077e 0x1b2436986d50d96 0xe6401183950d16 0x1a2e3688625072e))) (q (q (w 0x8c2b283ad10cd 0x74366868b0c4a 0x159612382a28047 0xefc25d84610441) (w 0x13e440887bf0a8e 0x8a345c7f30bd6 0x7600e86cd0756 0xa8c011c15f0429)) (q (w 0x1b4618383488d8b 0x2492369c307068d 0x7431286490196 0x18963ff8212803b) (w 0x192604d830711ad 0x1f0236bc4bd0995 0x1eee23886d988a6 0xe1626584510709)))) (q (q (q (w 0x1b543658415099a 0x13240ce830e8fcb 0x105c36c8475061f 0x1b7c26e86c70f76) (w 0x1eee26c86db09aa 0xad4264833d0499 0x1b2c144846b0fca 0x233418746cb8daa)) (q (w 0x1eec36586d908e6 0x135436f84dd0d8e 0x1f02187c4d90db6 0x26441646cb833a) (w 0x1b6625484ca8dab 0x16ba36dc4a90991 0x14fc0f046df8ada 0x93415c84708f77))) (q (q (w 0x76187801c8f83 0x1322187c1610991 0x129445a47e583ae 0x4ec21544a585ce) (w 0x214e00d88729007 0x13b2433c3750df5 0x6f410c487d8162 0x224e0a782149113)) (q (w 0x1bc4008800d0d21 0xcbc2474895800e 0x10d410a43398672 0x22ce02b817a9143) (w 0x1bb2463c0c30c95 0x5f246ac6e1016a 0x20aa3e7c17b0f9e 0x6640bd482b8136))))))))) (q (q (q (q (q (q (q (q (w 0x238e08d83f091af 0x10f421c82b30541 0xdf4121837e91cf 0xdfe378889486fb) (w 0x19b2378c19b0449 0xfec35e489581a2 0xa3c01246bd8306 0x4a2012c0770272)) (q (w 0x46c0bb4077825e 0x12762e8849c921b 0x10aa488c3a10c89 0x74c0e6491b887e) (w 0x248621f8466923f 0x217244cc89908cd 0x88242ec0ff031a 0x22407a45358a6a))) (q (q (w 0x123c0e981c8924b 0xc5c24b4927892e 0x3cc078817c862f 0xfdc0978126925f) (w 0x24d6130893187de 0xe9a133c26707ed 0x24de26584c90572 0x132249cc43f0875)) (q (w 0xb41fb493b87ba 0x10241f8493d8056 0x138c28f8114927f 0x138e1e18482822b) (w 0x132a28fc41508e1 0x8d449485e1071e 0xce4250848f0502 0x17c2140c4a11276)))) (q (q (q (w 0x130c0e883db057a 0x8d40468281117a 0xa062508491091e 0xace21c82b30879) (w 0x24ee02680530bed 0x24ec33b80490c11 0x250e12a82c69283 0x164a4a2c2df08d1)) (q (w 0x217a2c9c4d905b6 0x354301494980a6 0x112c21c494b8ce2 0x2536051882c8897) (w 0x1c6a4a7c2db0589 0x118c23282db0306 0x236626c88d888cb 0x254638d80530ce1))) (q (q (w 0x1e3400680070abd 0x63c0c4800692a7 0x34003869492ab 0x15a416246958e16) (w 0x3cc07881768ad3 0x255e085800d000e 0x85234ac0110d29 0x444ab4959828e)) (q (w 0x1c006855892af 0x256e33f80110cfe 0x1334264833d0961 0x34008869892bb) (w 0x1c7a4afc723000e 0x158425c49618532 0x258e28a826c8ac3 0x259639282550e39))))) (q (q (q (q (w 0x5da4b3c3c907e1 0xfda4b4c131025a 0x227c258496b849e 0x5f40a287ce913f) (w 0x2176229885c92db 0x1d7a4b7c44f0871 0x18d24b8c2dd05ce 0x2e24b9c78106ea)) (q (w 0x1f12000c0010a0a 0xb1205cc0db05ce 0x111c23945058bce 0x25de14c82c292eb) (w 0x7b24bcc1d50175 0x7ec003497b823e 0x734109497d83f2 0xae4151497f90da))) (q (q (w 0x132c264814f1303 0x26160a788e69307 0x260626489810995 0x36c252498783ae) (w 0x48c0bd44a586ea 0x4644594989927a 0xa6421d86829317 0x1340b682c50276)) (q (w 0xbc0bd498d8cd6 0x6344ad498f8052 0xcf420149918326 0x57c26688050807) (w 0x26560a2844a9327 0xbee17d824105f9 0xebc1ad84a1063d 0x20ca17ec2430706)))) (q (q (q (w 0x19ec1d4867904aa 0x184002802905fa 0x19b40bd8681007e 0x7dc09688450c3e) (w 0x5fc26e867712d2 0x13042fb81810cd6 0xbf4229895a85fb 0x11cc15b82f904fe)) (q (w 0x5fc17d82d3097e 0x15541ad42fd83ae 0xa43e383650cf2 0x5ec01f815900c2) (w 0x114c4ad8969025a 0x16d44ba866b098a 0x13742fb817f0302 0x75c12184b10932))) (q (q (w 0x137435c431f8966 0x4844c981768aab 0x4dc0ff842112b6 0xbec17c845108e6) (w 0xc7a0ffc67f0cea 0x19ac0ff82870512 0xb4c2aa817f0302 0x75c2fb821f05f6)) (q (w 0x114448441ff8966 0xbec0ff827f05f2 0x1a2417e855483ff 0x5840bb41ff83fe) (w 0xb6c1de42fd82be 0x5ec01f8158863f 0x4b407f89690843 0x244433d48338262)))))) (q (q (q (q (q (w 0x114c095895a9213 0xe9a488c47108ee 0x100c2664993856a 0x102423944038992) (w 0x19fc33a8402932f 0x266e27286449333 0x13dc2f383911319 0x13741de85970b1a)) (q (w 0x19ac338894101be 0xb4c0bf818d033a 0xbdc2fb82ef0cee 0x114c26683950b6a) (w 0x100c22984cd1212 0xe46229867f0cea 0x13d2474c4dd11d1 0x137406e890985a6))) (q (q (w 0x4c4338861f08f2 0x105c45e84c503f6 0x4c423b498d872a 0x19fc3d4899d882e) (w 0x120a4c6c98d0cea 0x132a4cfc857041e 0x7fa4d0c98d0982 0x1144175824d05ee)) (q (w 0x187c06e847308ee 0x12ac0fd81310ce2 0x256c20b89a1117a 0x7fe33f867510da) (w 0x19b434081ad133d 0xf3c09681f707e2 0x126420b8675052a 0x7fc33784a10d0e)))) (q (q (q (w 0x13740fd8670933f 0x130a4cfc8bd133e 0x266c26549a1895a 0x268420a867f0cea) (w 0x267e4cf895b095a 0x19d420a899b0dad 0x23a236bc99f0cfe 0x7e4338839506ba)) (q (w 0x26344ad499b8c3e 0x10aa4c6c99f1336 0x137409e85e90bc6 0x1a04335867110ae) (w 0xfc421f89910346 0xf3c23884771222 0x201c34184cb0942 0x266242bc66f0cea))) (q (q (w 0x11be42b846f050e 0x19d4237838508e5 0x256c42b82870cfe 0x263436b899f03fe) (w 0x84a0ffc98d018a 0xa6433d4287837a 0x11be17b824c870b 0x1e9a36bc13d0855)) (q (w 0x24462f68857902a 0x134c22683e30526 0x11341f1498d8d12 0x30c322429b8536) (w 0x23741e486ad066a 0x19d412f829b049a 0xa8212fc3c90cfe 0x19dc1278383131a))))) (q (q (q (q (w 0xea433d429b84be 0x103413686850536 0x55408d83f10a2a 0x10c12f83c912b6) (w 0xcd62e784cc8537 0xcc141826d0752 0x71414d80ff028a 0xf2433a8005037e)) (q (w 0xcd20dfc43304be 0xa6e33a825f0866 0xcd6126831511b9 0x1564132829b053a) (w 0xf2433f8675037e 0x4dc47c41bf8086 0x524135826512b6 0x19d40df81bd0ffe))) (q (q (w 0x6fe021825f0792 0xa6e13680050639 0xc7613583190ab1 0xa6e126829d0535) (w 0x994487831b0ab1 0x1ac418e829b0482 0x10cc02181bf092e 0x97c1e4867f0cea)) (q (w 0xc6c14f8558837f 0x4b44ad429b8762 0x125c0e9844f053b 0x99428a829b091e) (w 0x10e412f824304c2 0xa6e1e481bf0566 0x19fc0df82b3066a 0x9b214fc3c90cea)))) (q (q (q (w 0xa7c15080030802 0x6fc159829b049a 0x97c1e4867f0cea 0x23b41e48400837f) (w 0x6fc1f1867f0cea 0x111c09b842284db 0xf2433a826d11f2 0x9b60df83e304be)) (q (w 0x5ac4a0817f00e5 0x11dc342429b82e2 0x17dc49d82c705be 0x6e405b429f80e6) (w 0x4ac4ad8033063b 0xa6c296856d053e 0x93c44081510cd6 0x4ec1f1815f0cee))) (q (q (w 0xa0c13f81bf087a 0x1454086825f050a 0xe4a12fc3c904da 0xa1618d848f098a) (w 0xf8c0af84a90539 0xa142f083c9087a 0x99428a825f0ab2 0xf8c136824304c2)) (q (w 0xa020dfc3c9037e 0x256a0dfc1bf0792 0x5440a58931063a 0xf241fb812f0006) (w 0x5520a5c1bf0f86 0x2340de85590246 0x90e254848f0922 0xfdc097815f12b6))))))) (q (q (q (q (q (q (w 0x52c0df87c30792 0xfdc082824284bf 0x90e0a581bf0792 0x24c2132c5d50ab1) (w 0xfdc1328005038a 0x1614465838c84cb 0xa4c34284d30fe6 0x1a2417f825f07c6)) (q (w 0xc6c33d84910942 0x52c0a28265092e 0x4bc121895b0292 0x6fc3e183c907ee) (w 0xa161c8847484db 0x5ac29285bb0fd5 0x24f403985f7030a 0x134c144828f0ab2))) (q (q (w 0xa14342842304da 0x99424884a10d12 0x5740a281490cd6 0x52c12f824312b6) (w 0x4bc08683f90276 0x6fc3e183c907ee 0x12a40e884908297 0xfdc097844f12b6)) (q (w 0x52c21c81bf0f86 0x1394267414b8792 0x90e06e8554837f 0x97e1e187dd0bd9) (w 0x9961b283670c85 0x187a136c3750c65 0xbfc24b429b86ea 0x9941368772853b)))) (q (q (q (w 0x18c41b3875284cb 0xc6e1b3863c853f 0x5da18ec3670c81 0x256a01fc17b007e) (w 0x1a1a19ac1fb03f2 0x442dc43918296 0x7e43c2897d001a 0x46c4ab43b183f6)) (q (w 0x130a1f1c3d90bb6 0xf7c12583db06f6 0x534492437b848a 0x17da21ec213042a) (w 0x22622c2c0d701be 0x9322eac5bb072a 0x19ae26584af895e 0x252a1e7c237079d))) (q (q (w 0xd9413645858b0a 0x17c600885f084db 0x2172356c2ef0a3d 0x29c4bd47dd820e) (w 0xc7e26c831e8fd7 0x6fa2b8c22d0ae1 0x136419f41bf820e 0x119626c8464867f)) (q (w 0x12921ffc3d307fd 0x135c46744a589aa 0x226626b88d290bb 0x18e031800300c9) (w 0x10dc21c80430541 0x17c608585f080cb 0x302467c4db0fe1 0x65c36540c181c2))))) (q (q (q (q (w 0x1af626d86bc8d97 0xa8a244c2350911 0x13416348d382be 0x6c246ec25505ba) (w 0x1c2c34a490f8a66 0x24960ca82248d2b 0xf9a15bc2b705f1 0x20441dd493b8786)) (q (w 0xfc0af81589297 0x7bc4ab497b82ee 0x4c34c497d83e6 0x9541f4498d801e) (w 0x114086817a87d3 0x26661ee80649323 0x267e1ec899b8492 0x26860f981ef0d81))) (q (q (w 0x268e1ed83dd08e5 0x7144af814301f5 0x108a07dc98d0372 0x212a0a1c3f10a2a) (w 0x552211c3f9049e 0x263621c84370086 0x25540068011125d 0x24be0c4818f0216)) (q (w 0x1c00680110b29 0x258c1fb49558f22 0x269614c842e92c7 0xf2142c4530509) (w 0xbcc07149a7851e 0x11d425389929353 0x26ae14c85049327 0xe544d6c4530999)))) (q (q (q (w 0x12061838480935f 0x26c6229889f0885 0x25f24d9c15f0421 0x4407b497d87b2) (w 0x3de1ec8007001a 0x3c20dac1b50be1 0x26c36849b58022 0x26e61fd84b6936f)) (q (w 0x12c24c3c105130d 0x12c64c0895d0aca 0x15962ed826b07e9 0x1a0a4ddc2550ced) (w 0x274270414b8296 0x7dc07b44e186d6 0x4431149bd83e2 0x18e40038639001a))) (q (q (w 0x26fe10784848c47 0x4400680070b71 0x1c07945b98f0a 0xeb43aa47858022) (w 0x1c35049c18752 0x1a863ac8011001a 0x270e3ad810f0dd1 0x56e229815b02c5)) (q (w 0x120a4e2c0b50cb1 0x6b41e186d70b8e 0x271e20480328b8f 0x5ae24185c502d5) (w 0x132a2e2c4bf0991 0x225c0ee49c9897e 0x162a44bc10f0dae 0x42c20a89c909ca)))))) (q (q (q (q (q (w 0xf740068011000e 0x162e0fc81fb08a6 0x3c436086cb02ed 0x42c006800701e6) (w 0x7e41ee84530022 0xf0c44b46cb83f6 0x85c34a4897835a 0x594019855b112e)) (q (w 0x157c079858b0d96 0x4400385b9106e 0x3dc085800d0be2 0x10fc223845306fe) (w 0x7ec0fa81f907ba 0xaa419388ae8abf 0x121c2418277080e 0x225c1f383eb085e))) (q (q (w 0x16b42cf83c3027a 0x77429b88750a76 0xec229bc10f035a 0x85c34a8537110a) (w 0x89c2ad883712a6 0x116c07a80f30a8a 0x3dc0fa837f0966 0x3d60fc81fb0216)) (q (w 0x7e407a881f000d 0x3207ac55f03f6 0x7ec2af80f5103e 0x207c00840f583f2) (w 0x7ec0fc855f01ea 0x3dc0fa8165138e 0x255a07ac1f903f6 0x3d436081971346)))) (q (q (q (w 0x110a07ac1fb03f2 0x3d40ce8473097e 0xd9c32440f58abe 0x85e4a686ed0c4e) (w 0x89e05180990c65 0x230a1bfc4d509e9 0x151626a83b186ea 0x1514320455f8c52)) (q (w 0x1b2e26a87d68b17 0xc015815902f1 0x225e05a8644903f 0x1baa40fc81f0251) (w 0x89e11386270136 0x22be08780990c75 0xeda4e4c00d0029 0x156a1dbc37509aa))) (q (q (w 0x1e0c0068011000e 0x254e00889528f07 0x272e0b688170589 0x273637d810f0f31) (w 0x11da4e7c0b50d0d 0x14c16449d185e6 0x275605181e093a7 0x7741f384990e79)) (q (w 0x1efc278859d096e 0x25be0a4896e8e7b 0x1ef24ebc4ad1085 0x201a4ecc1810092) (w 0xf6c26149db85d6 0x7940bb49dd87be 0x27860e1849293bf 0xd2a454c1051151))))) (q (q (q (q (w 0x140c2bb80af10a6 0x135c1dd85970b1a 0xefc27f858e8a07 0xe6c04782ab015a) (w 0x21f426f858909f6 0x13f21cdc0b1016a 0x7c05780c90a0e 0xd2c192839b0036)) (q (w 0xe5426b885d0692 0x1cdc353809b0a06 0x33c05880b50eea 0xe6e13680b50eca) (w 0x195a27ec12105f9 0x140e39a876909ca 0x1a9208cc11902f5 0x236a2c4c18b0322))) (q (q (w 0xdb43ec437186e2 0x1d9605a87648b1f 0x1d4a429c10f07cd 0x77242ec2db0756) (w 0x63435248db8a7e 0x1140bd49e38326 0x1086210890c93cb 0x114c26685b509c9)) (q (w 0x27a60bf86b893cf 0x204423383210779 0xc862a5854d10ca 0x13744f449eb8442) (w 0x132c1d0876493db 0x27be2da839e8ecb 0x1f4a03bc02b00ed 0x1264250877304ca)))) (q (q (q (w 0x1c7438284dd0eca 0x127a3b2c6570cf2 0x1140bc4327864e 0x27c622986a4893f) (w 0x1c140d687650ee1 0x137429c47658dd6 0x19e438e86eb044e 0x75c26546eb8eca)) (q (w 0x4dc4ba88328ecb 0x23fa4f8c9f113e7 0x9dc20349f5889e 0x93213bc3e707d6) (w 0x101e23a88630572 0x78a4e8c1a713a1 0x137a4fbc171018e 0x27ee27489f98162))) (q (q (w 0x100a4fec09303c1 0x35c33c49ff8b6a 0x280e25582ea9403 0xc9e2418327090d) (w 0x1b5c06e894b0b5d 0xf241ae876d0c66 0x103c2f084c30782 0xe541d184e50742)) (q (w 0x128447f873b087e 0x1dac26e87350ed2 0x3e42a1821c8bc3 0x3e610f86a30ece) (w 0x111c23a421d8dd6 0x1bae11386788a87 0x5b2203c337080d 0x7dc352494b8fea)))))))) (q (q (q (q (q (q (q (w 0x58421d4a0583e2 0x11544994a0782ba 0x11ba22ac47508ee 0x11be22a82f585ea) (w 0x5ea499c3f91011 0x64c4f94a098596 0x99419d889893e7 0x13e42eb85470ee6)) (q (w 0xf0c243433b89ba 0x1c7419d876e9417 0x12fc0df8656941b 0x278c4f884730b6a) (w 0x87439a81f1140a 0x1f5a4f1ca0d0ede 0x18cc132839b10ba 0x19e43b984dd0e0a))) (q (q (w 0x217645481588737 0x1b3c4f1839b0e39 0x137427c87fc8737 0x88416d832093e3) (w 0x5dc166817f0ea6 0x27d41e68121109a 0x113c0a284390876 0xb3610e84dd140a)) (q (w 0x128441b880513bd 0x277e1ca84f48643 0x10ac21f845f099a 0x13bc2e983270416) (w 0x151c2f188750442 0x1dc41e184f90bd2 0x12cc35187670642 0x137410e8a0513d2)))) (q (q (q (w 0x1db43b585db0e0a 0x219449984688417 0x23fc2a582e7079e 0x16240b082210c16) (w 0xc8610e84dd02fe 0x145425f8503099d 0x25ec47f83cf1012 0x281410581210642)) (q (w 0x2602105c21d03e2 0x82a190c105095a 0x1b3c4f1839b059a 0x4dc47a420b8e3a) (w 0xe6e32387f0859b 0xaa4222c5830889 0x1ff222fc6d7085e 0x13e419d876f0306))) (q (q (w 0x11da19dc77309ba 0x1c72281c40b05ee 0x279a19dc20b0676 0x10c0aa865702ba) (w 0x1a341e68885086e 0x59422387350ed2 0x12842218a0482ab 0x17a42f1845e8a2b)) (q (w 0x1d9c28a87710786 0x4f422d821d0d46 0x1dac0aa876d0e0a 0x17bc1de415589ba) (w 0xb4c0bf84cd072a 0x1374223880712ea 0x6fa22fc1550812 0x24542b988f91406))))) (q (q (q (q (w 0x23dc1f786a508a6 0x117c32b85e1079e 0x5541f0840903e2 0x87438287350ed2) (w 0x1dbc0c1855482ab 0x82c38e833b02aa 0x17a42f1842e82ab 0x1c7450081548417)) (q (w 0x13bc2d3827682ab 0xcee09b847284ef 0x7bc0f986f10d49 0x6ca22fc21d02aa) (w 0x1fd40b841b38a66 0x17c0bd45158192 0x8a4116834c8a67 0x15560bd801c8a97))) (q (q (w 0x5fc022810d02d2 0x3b403f81b282d3 0x25041d5860c8367 0x64408c45838092) (w 0x182416d86168b13 0xd0c16345a792e2 0x174e025885e8687 0xbcc20b81a508ed)) (q (w 0x5040c581788bc3 0x89c04e861e8bdf 0x52422546478682 0x1b3e02980c88897) (w 0x343c2476d8136 0x153c10247858216 0x20dc45e80f68feb 0x181c12647fd8942)))) (q (q (q (w 0x14aa47bc4e511eb 0x4ac019452b821e 0x67c0d285f09267 0x1fd63fa84d092e3) (w 0x230c2be83870691 0x55c10a49e38fe6 0x28360e6800b13d3 0x283e20b81a508e5)) (q (w 0x10e24a9c78d12a5 0x1152508c0f70f0a 0x110c0ae84ab13fe 0x55a22ac023042a) (w 0x8c1c980430866 0x132c10984cd0bbe 0x230a219c2150742 0x180a2efc7d3111e))) (q (q (w 0x25724ffc71b009a 0x17c40e18a138046 0x209a50ac8210426 0x926124824b074e) (w 0x92e18f88130fe1 0x1fc62f887850431 0xb12409c7750475 0x27bc2664a178ad6)) (q (w 0x1cdc462874293df 0xe541de4a19845a 0x2876024885e9437 0x19c250fc9c50c99) (w 0x288e38f8a21816a 0x2d43064a258756 0xade15b8996944f 0x28a60ff819f0509)))))) (q (q (q (q (q (w 0x28ae38486930435 0x1f4a516c4990fa5 0xf4c25a4a2f86ca 0x4ac2394a3187ae) (w 0x28d605a871e9467 0x17c43fe4a378756 0x28e643781e28ffb 0x28ee10889b30f09)) (q (w 0x8e51d80230be1 0x8c41f74a3b9042 0x27c1a44a3d846e 0x9ec2ae830909da) (w 0xe5c2658499096a 0x1efc2bc83950732 0xc262f588c30fae 0x284184404f809e))) (q (q (w 0x1a8c10d430990be 0x444e446a38ece 0x74c2f849c9800e 0x28fe1d2894683a7) (w 0x177a520c0b50f01 0x15bc1744a4389ba 0x21ec3cf42e98aa2 0x15be196823a8aa3)) (q (w 0x21ee3ab869f0435 0x1c0a522c78b0435 0x78a4e0c9c1016a 0xa8421d47ad8f5a) (w 0xeb451f8149089e 0x4dc4784a478752 0x292e1d5867a9493 0x2040004a4d8cee)))) (q (q (q (w 0xfa608783e88003 0x158a527c4bf08e1 0x294600680070022 0x1dd435387370fb1) (w 0x1244046845894a7 0x10fc3f74a55891e 0xf3c21784290276 0x67c3014a578782)) (q (w 0x296616982dd08ea 0xaca52dc1ab03c5 0x2d437e4a5d82a6 0x298647f83cc94bf) (w 0xb6c394845314b1 0x298e52f867094b3 0x4cc532c15d0f09 0x24ee087893a94cf))) (q (q (w 0x19da1c5c38b090d 0x3d43cf4a69816a 0x3542fa4a6b8f36 0x1c4409e879a94db) (w 0x29c61ae835a94df 0x198250dca1b0999 0x29b43224a7389b2 0x273e4e7871294db)) (q (w 0x29d638180530cdd 0x193453bc9c50c89 0xd943324a798752 0x29f62d384f494f7) (w 0x3dc473899b0f09 0x5841808a0691cf 0x266e1e186d68603 0x28ba520ca410e29))))) (q (q (q (q (w 0x256c3448161110e 0x4142548980910f 0x35c068862a94ff 0x2a0e05a86289503) (w 0x37430f4a858c6a 0x2d430f4a8781ae 0x2a2e31a86291513 0x278e1b3809b13c5)) (q (w 0x19c43158a810e3a 0x2a361d683ab0e3e 0xb9415583251025 0x141c2c683bf0776) (w 0x160c30688b90192 0x1aa2172c7370136 0x160e008800d000e 0x8940cd81a103de))) (q (q (w 0x1ddc3c082e501c2 0x177c3b942e593c6 0xc22172c26505ca 0x18b431a8643009e) (w 0xb9431b86210c66 0xeb41d581f504ca 0x7d42ef8688809f 0x13c33c861f06ce)) (q (w 0x66c311404f875a 0xb9606a80d10be6 0x7d417288870cf1 0x32c112813103de) (w 0x190a027c3ad009e 0x278c32c43098136 0x2852354c657150a 0x1aa4443c1ef03e6)))) (q (q (q (w 0xeac02783ad03ea 0x1872354c04f0c8a 0x2a463228a8f81a2 0x17f2027c04f0d52) (w 0x1e2452846a9888e 0x13e0278a8c8f13 0x1db43e5c2db0f95 0x217c2ef830894a3)) (q (w 0x7d4132865500a6 0xdd43b143098cae 0x7bc50a4a8d8c62 0x221c1d48a1e942b) (w 0x177a184c1f50612 0x7d434485df86ea 0xc2432248878c3e 0x28bc3a943099522))) (q (q (w 0x169c3e34a938ec6 0x384517845e952b 0x117e2658499152a 0x190c3b98a510f45) (w 0x2a4c132845f04ca 0x1a9222fc4cb0932 0x117c2298955145e 0x10cc26684cb0932)) (q (w 0x10ce0b283af0742 0x117e40d80e10b4d 0x28560f981f51429 0xeec1df839508bd) (w 0x28be07086f088bf 0x452513ca270c01 0x3a60c2816f01d2 0x45638880b50ef9))))))) (q (q (q (q (q (q (w 0x45452087c501d1 0x25404b822b144e 0x179c54580c9058a 0x165c2c684f70a36) (w 0x14c517845f0b4e 0x4563bb858281d3 0x3a40c2c695016a 0x3a621989c10752)) (q (w 0x28bc229819d10fd 0xea40748185147e 0xdd438a40e98866 0x25cc54580b5030b) (w 0x10cc1d48a1501d2 0x7640f781f503e6 0xdd42f940e98612 0xef454682dd0c36))) (q (q (w 0x2d43aa43098776 0xb9222fc7030867 0x32c11281ef03e6 0xb9644380e981d2) (w 0x7bc0f9819b12b5 0x32c06d82250bee 0x3a6074861f05ca 0xa6437e88ef0e4d)) (q (w 0x1c741d4871f016a 0x146c2f3876d058a 0x285a0cdc5970b1a 0x1c9c1d4871f0532) (w 0xe541b389230e3a 0x29640cd83bd077e 0x66e540862b12be 0x1f5c16982db1145)))) (q (q (q (w 0x4c409b872d06ea 0xb96540862b03ee 0x132c39683950761 0xb940cd81d703e2) (w 0x2a044a8862b0e36 0x13e02780e90ce2 0x1332074ca5f0e3d 0x93c1fa419b9326)) (q (w 0xec630889c885cb 0x1a922c1c86d040d 0x18a2308c6a1075a 0xea44b94185830a) (w 0xb6c3da476d84ca 0xeec1de887f951a 0x35406d861e910f 0x17dc06885f29147))) (q (q (w 0x38447548a39146 0x26c608289b09327 0x1f5a4e0c0291161 0x29a43aa49c985b6) (w 0xf6c1f74a178e06 0x163416e8504944f 0x42c00389b48a0b 0x13e443549b5801a)) (q (w 0x14c2198a7490d7 0xc3c4c044338192 0x29461fd886a861f 0x1c3438880b90c01) (w 0x87c0274a598e2a 0x29d605a863494bf 0x2a2e08e813307e1 0x2a4e31f83670edd))))) (q (q (q (q (w 0x1c1631483670e09 0x2a56330833f0ca9 0x158a52cca590c51 0x156e2ad859514a2) (w 0x191a09cc139134d 0x3d44d8456383b2 0x191e4ac8a468b2b 0x204a22ac10708a9)) (q (w 0x34c4ec48138e6e 0xf561ea8444934f 0x276a222c4d50f8d 0x41c23747c787be) (w 0x92e26e824a88df 0x295a4ecc10713cd 0x13541b849db884a 0x101e4d1840686e3))) (q (q (w 0xb12237c19f08dd 0x57c3c249e785ba 0x132c30384ae948f 0x55a257c109073e) (w 0x26ec340460782ba 0x287650e86009377 0x1cca52bc235091d 0x3c44b14a978a96)) (q (w 0x42c003800d0022 0x2a66090814281e3 0x164a54dc14502f1 0x254276459387f6) (w 0x19ba54fc097153b 0x5043c24a1d943a 0x2a8e08b803e9543 0x2a065408a870ce1)))) (q (q (q (w 0x2a9637e80dd0c51 0x85410981c101e5 0x2a9e1d0864e8383 0x1912189c3130925) (w 0x1562554c64f01ae 0x1992555c69901ae 0x35c3444aad8742 0x246e09d891a955f)) (q (w 0x282a558c215099a 0x23143414a0b860e 0x1a741264ab38cee 0x2a8e0c98aa28d3b) (w 0x45e0c9811702ed 0x1c6a55ac8510381 0x266c3954ab792ca 0x266e39387250dfa))) (q (q (w 0x2692500ca010e39 0x1c7c393871b0786 0x6ac14e4ab98e56 0x49609288fa853b) (w 0x5ec0be81311541 0x1ee0ab807a91f7 0x125a189c4a70625 0xf742384abb8632)) (q (w 0x289c1454abd87b6 0x8f411887e88517 0x158e2b186ea944f 0x10da375c19d0f09) (w 0x124255fc2b10572 0x249a456c8bd115a 0x2b0611b82350026 0x11d2561c44700c9)))))) (q (q (q (q (q (w 0x34c2fa4ac592f6 0x17d6559867a81a7 0x18c454680db1185 0x35c38f4ab38c12) (w 0x1e7c2d3837e958f 0x1c6c06f86089593 0x2b1e563867a9597 0x2662566c04b1001)) (q (w 0x14141de499987b2 0x452282c2dd009a 0x17ea567c1a5033e 0xac450385fb856a) (w 0x2b4e05a85f495a3 0x221a0e4c3190391 0x2b5633b863101a2 0x107a0f3c08903cd))) (q (q (w 0xfb4247441f93ba 0x7e40e44ad78986 0x7260fa848f0922 0x1a12483c9070d05) (w 0x230c19f863f01a2 0x2b6e4b988c295b3 0x23a256ec8e90c61 0x2b7e38f863512e6)) (q (w 0x1ee2483c0b5120d 0x11dc0bf8a6313e2 0x1f7c55e84e50816 0x82427a82d305b6) (w 0xe544218a69112e 0x298e0cc85028f73 0x17c405a819f0bed 0x12a42da84710266)))) (q (q (q (w 0x123c24b84e5098a 0x2b4c3ef82ff157a 0x13d416982db05ba 0xe5453487b90bb6) (w 0xfba3dcc8971086 0xf641ed885b06aa 0x1ee654087b8912f 0x210c3dc8ac715b5)) (q (w 0x111c2da47b9872a 0xae420083a6958f 0x16622e7c5cf0792 0xb6c34245998482) (w 0x2b8e05a8ae18cee 0x2d433889f10d11 0x13d2572cac702fe 0x210c5728ae395c6))) (q (q (w 0x2b9e25480f695cb 0xe8c126839515c9 0x1ee453b83a51332 0x1ee6540839515be) (w 0x24da56fc331126d 0x1ca2572c5db0802 0x203a574c4d909ba 0xd6a0f3c35703ce)) (q (w 0x79c2508adf15ae 0x2b5e2508ae50412 0x2a0446784f308c9 0x74574804f0fbe) (w 0x13241878177087e 0x7940e885f1100a 0x103c2ed849114aa 0x82456b84e5082a))))) (q (q (q (q (w 0x130c1fc88bd13ba 0x107a0f2c7b90942 0x12842cc85cf0d1a 0x236421f8488883f) (w 0x1df418f859110ca 0xfe45748ae30eaa 0xd6c54084a10986 0xe9427284150506)) (q (w 0x130c0f381e5083e 0xe543dc84a113ba 0x2d442041e58412 0x1d8a20fc4d50f02) (w 0x13544aa446589aa 0x13ce0d1819d0913 0x164634484d30d09 0x1e022a8c4d50aa1))) (q (q (w 0x1ee605a868d89aa 0x229a3efc19d08f1 0x29a2432c4470806 0x163417f8581120e) (w 0x12a40e883090926 0x27cc4ab80cb01c2 0x65c4d189d9044a 0x8240f28a77072a)) (q (w 0x17f42628492914f 0xbc05481270112 0x102c130835b07ea 0x2242b9835a805f) (w 0x123c4938497098a 0x216c272802f0bb6 0xbc17f8ad2805f 0x29dc0f28395114e)))) (q (q (q (w 0x1832017c41f0412 0x2b6c06580d511d6 0xbc3c0867b09aa 0x228a017c1e5072a) (w 0x221c093c0cb124a 0x218427c858d10c2 0x2acc4d5858c8ae7 0x221c56485a71282)) (q (w 0x7443880cb01c2 0x15ce53f88610ae6 0x1d543be8973067d 0x29dc1ca802f0ae6) (w 0x674573402f83ca 0x2b1c03284c90346 0x24843f24573888e 0x1ed4112887102fe))) (q (w 0x221c56c80cb076a 0x13e42c685bb15aa 0x13942b9839510c2 0x29dc01783a51332) (w 0x2f83ca 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062456785699311173638),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1425454),(16,38689869442725882091987023),(17,1067478468563206312),(18,1049453074199085201),(23,41210997042101471207199943871316803643),(25,8560329705972183711912),(31,96768768655499),(39,100613904400431),(49,113261375783055),(50,8707921672962785788108),(58,96218677321870),(59,1049465169229701263),(61,8633918499143869104266),(62,1121523315976560841),(91,133605830860978),(92,544997684231217169),(94,990911229328621725),(96,120959232352401),(98,16711909557),(105,702640711069343775),(116,981890284365807647),(120,571997215260455925765106925736),(121,873792345753075846),(122,16712081601),(123,124806650757288),(124,14362878038),(125,4929100957977402469016370397888576),(126,873797843311214726),(128,16644571318),(133,107214464712872),(136,576524531696156754),(137,1324114368627269638),(138,981883686357368922),(139,1085468127255675049),(140,792729753027199111),(146,1040455772629557383),(147,12953444385),(148,1035927981128999046),(156,15637487750),(159,14765236257),(161,9150666051479267508390),(165,133606165790750),(169,73450914385104509913620614),(170,117660630597718),(171,1053937981860438154),(172,1053944578930204810),(173,72846414545774203238719626),(180,3288653839),(181,287236849347309189185243791398),(194,136351924822074),(205,74055672654513126992380060),(216,1378133375436873746),(217,513446645296685062),(218,8412557571359201657000),(223,9003074067446503940253),(224,873801144329126022),(228,75264635376617605081604282),(229,1089973376620331187),(230,1089971177462849682),(231,1089973376486105234),(233,1103507265045233832),(242,4929172769079147181925002626203707),(243,1121529912307957911),(255,136905372303390),(256,16644489389),(258,11806492703663698739217),(261,576519582752784426),(263,3039360),(267,539796867496361243094183829518),(269,6711361570),(270,117660227911766),(275,117659958239255),(281,1053962173263995018),(284,1504253408134668358),(285,30226576990133590396829762),(289,4362469401),(292,15369715868),(293,4169378535259148509216),(296,136905372827817),(299,112443752355270242096283730),(301,12027736546106405347334),(302,6774577377613990829852274626986018),(303,4722884455657577693222),(306,16644751449),(307,1040455773166624934),(310,14362288217),(311,1035941177416278150),(315,886401340035455313957731221538),(320,136905507037410),(322,132502963724318),(323,16308986037),(325,9150666051479267909830),(330,136905372819625),(333,8120901662),(334,133605830058035),(335,117661569327182),(336,981897982156300426),(337,1080994218401956012),(345,129207784546474),(347,616566985868088285946594066576),(350,16376488109),(358,127008761110697),(363,8412706206091232952493),(370,127558852329543),(372,2271877489007275099306782794203152),(373,8892357580805304344770),(374,8412670175645416308881),(376,132506923434089),(378,8892357580805304238225),(381,131955422773392),(382,130303873360038),(384,129207314555053),(386,16175161437),(388,106394622638968623977955360),(391,134156526633137),(392,12470512453668838203410),(393,133605092925618),(395,1094498968963571890),(397,128649974718551),(398,133048558100567),(399,1585329197416046624),(400,136905305702581),(403,13726043988680449474610),(405,2332724718724998253256492586385414),(410,136902151077918),(412,133605831155925),(413,132506990280873),(415,62128581705807),(417,100948589850123809736286222),(440,1585333594590093344),(445,16711983318),(446,16644776150),(447,66526628151328),(450,981843547941068830),(453,13651108582384393084978),(456,129208119345182),(461,576522879072854048),(463,1026942225773822146),(472,810742502202146832),(475,1585333595462565913),(482,8892393620597372199057),(483,194621209362531),(485,1540278906819895321),(486,16242229475),(487,16242262243),(490,61579966644258),(497,70730536080009972552138919),(500,108202698242195238399959087),(510,1121526614914212056),(511,36573880323514957749043234),(512,133605831139541),(513,1062974870412394690),(514,1621361843598311496),(515,8892326058356624605360),(520,1121529911972421813),(525,1121530462063894697),(526,1117024664621465768),(527,136354072633403),(528,579425760714622238660811366566),(529,1040432130981437511),(537,708167596529302768272017711126),(542,873801143792361606),(545,16376537261),(546,544999332492476448),(549,1085496717980688557),(554,1121528811387052205),(556,102266796662930),(559,981897980947316767),(562,136353267327054),(567,9187564032778806075537),(574,16376537323),(576,13651113095330339184727),(580,1116991675178483841),(589,13872528070710057959509),(590,222109201481812),(591,96768768688143),(594,4464621031972453687313),(599,1085487920142893237),(600,9150675063626861543596),(616,3539072),(623,1751936541212688390),(624,38690090808156164995727385),(625,13651113095330943262770),(626,1026942224498704541),(627,1058448728514674830),(628,26039058466),(629,1823994135250616326),(630,1842008533760098310),(631,27448344610),(632,3449143),(633,9150670534185087017089),(634,70374918848544),(635,3547439),(636,3383424),(638,1067480117562171565),(639,3449113),(640,3514649),(641,1085494517279621265),(642,38689020784402751794970641),(643,3383583),(646,2744607),(647,3514655),(648,2351232),(649,4132543606553617956898),(650,14206428078128464511811598),(651,11142297321521979711530),(652,3187015),(653,3547423),(654,12550791341),(655,1121528814205796553),(657,846849518089030855946956030024),(658,3383599),(661,4722830383871055749134),(663,106114617548960),(664,3186995),(665,932341891634348167),(666,38688024552122086167150614),(667,19940752691209069401735408180678549551),(668,70372435574806),(671,3547447),(672,8966203116540420317386),(673,132506923434160),(674,66526627758105),(677,188022327369750),(679,3547457),(680,9150639005139001679915),(681,247613398103517356855681761286),(682,96768164479022),(683,14942313105852063088706),(684,80273610948638),(685,614090803520885369427733774424),(686,15052993570294320398402),(687,837736057318883360),(688,4722911482202406191136),(689,117659958435863),(690,8634121186418619629703),(691,3023183),(692,1562793056464879630),(693,2744448),(694,3514703),(695,35364769991426893740048450),(696,282280555275775397087943393298),(697,601711705544278207634395963585),(699,3383639),(700,3449175),(702,3514711),(704,3383643),(705,136352328278184),(706,12886081569),(707,132506990739537),(708,788222853254332551),(709,1089937637928304672),(711,36573695793019427555393570),(712,136355549028382),(713,36574175493948581404598304),(714,133057081778349),(716,121510666248348),(718,3449191),(719,3481959),(721,10551929453568162258958),(723,131955220938833),(724,2973999),(726,3481963),(730,132506990485680),(731,16443203765),(732,1053941280395296874),(734,13909421554458960920656),(735,1802357),(736,576504187979350030),(737,1099011914909311159),(738,16712040681),(739,287236849716500806075570118703),(741,35063091961364546388115530),(743,4929207435329440567276729204752540),(745,4722722284834474082321),(746,15200693639617622704176),(748,8892389114799325806786),(749,15705358563),(751,70376864612377),(752,1121528812259319953),(753,3416427),(754,1085495067505336465),(755,3383631),(756,3408000),(757,3440768),(758,3473536),(759,842269349196734606),(760,1026919683100868776),(762,70730204155683842242002974),(765,132505983885488),(766,1085497268072095913),(771,1053939631262097546),(776,810742502201671758),(785,98967590600728),(786,1094481374629412998),(803,1058464122482827421),(804,284753715345052483775252078606),(820,133606502326451),(821,8412706201693186441397),(837,4722911480552870125600),(838,136354072633434),(840,819735405792378934),(842,837768498281513018),(844,864771402066083904),(845,16309256405),(846,614091105752709608941368705218),(848,927840490828922958),(849,14362001466),(850,963869287847886934),(852,1085496718316282025),(854,1121528814205788361),(855,64080595611984007657504902),(856,133605831123122),(858,133605830910133),(860,70373106647072),(862,36574175471422335386771488),(864,810743601982406702),(866,1080994218401956027),(869,66526359715872),(871,10551893420373096783894),(872,12618090910408166268950),(873,12618090910408166268998),(874,2029367045683685826574),(875,13355929156955920621615),(876,16309256373),(877,16309387445),(879,2974031),(885,72846193216372715340259496),(888,106114483224721),(898,117660227149882),(925,16712098012),(926,1042418960044743255793500348454),(946,1802421),(950,16643735641),(961,1035926881885814886),(962,1026919682631098536),(964,1080962878159519856),(971,8929260079443331440723),(979,1504264403250921542),(980,1026942225639678146),(981,2629919),(982,16624574905800796888285198),(983,2941231),(984,136354877718617),(985,1035894442332856409),(986,136355548889177),(987,1116994970223075359),(988,1117012563012837407),(989,238047958712342),(990,38688024520588092212690958),(991,3449209),(992,596757225045801650684908077250),(993,1094503917638443206),(994,4464621029225822158873),(995,74055598840513034964295874),(996,134706483716283),(997,10589007621189899247648),(998,1589788262728384526),(999,8633913992245169733770),(1000,4722762847470307696671),(1001,70376865300568),(1002,2891904),(1003,70374650413088),(1004,3689727158896883679266),(1005,3689767699539867222050),(1006,1117025214175502509),(1007,8892393620597372362925),(1008,131956026589296),(1009,3088512),(1010,1933493),(1011,15839617219),(1012,74962256293719262832951494),(1013,968374537145409671),(1014,3022976),(1015,1094504467058352298),(1016,1026923531458674856),(1017,3506304),(1018,576496489585704977),(1019,108205613165563492789141574),(1020,136354072559675),(1021,11142315338119512449038),(1022,75264598415569963344822440),(1023,8965991420966902775942),(1024,1288059732078305294),(1025,1630397080600928354),(1026,16375980203),(1027,132506923630800),(1028,1044962122311065775),(1029,9187564043226314105007),(1030,559606930624056423382736355374),(1031,136905506832562),(1032,3514721),(1033,8043199300386370977864),(1034,3481935),(1035,2744623),(1036,105565599572026),(1037,120959232483488),(1038,3481903),(1039,4746653355894328173782950527434919),(1040,229),(1041,2810167),(1042,157783609884694),(1043,1876188),(1044,2810143),(1045,26599578080260235488075790),(1046,2029367045683685801998),(1047,1040432131183337622),(1048,1116992769119412278),(1049,128655344132265),(1050,14315123807345938333762),(1051,136905506963634),(1052,1094504467595583658),(1053,316940458302743363693362536465),(1054,136905507012824),(1055,128101762514974),(1056,16644055070),(1057,16644571265),(1058,1085494517078286505),(1059,136351656714294),(1060,132504104575136),(1061,1044962120432017583),(1062,1040432130981970062),(1063,15503745190),(1064,12550791307),(1065,13208337187768711438383),(1066,1053905541636317214),(1067,1914091969341636678),(1068,136354877939814),(1070,9150639008438342213770),(1071,576478346570022926),(1072,16644964481),(1073,132505715417264),(1074,74962293205222908407382210),(1075,1116992769119141913),(1076,3449203),(1077,70376865202264),(1078,1532085),(1079,1531955),(1080,1116998822675251360),(1081,450396248902615046),(1082,3416435),(1083,1396172513025081391),(1084,12550594707),(1085,13825065018),(1086,15089733922307694649350),(1087,1117024662808371281),(1088,129207784038539),(1089,121510733398094),(1090,132506923581610),(1091,106394622792125096169013280),(1092,133603213615274),(1093,13651108582383788974135),(1094,14765433011),(1095,958557),(1096,9187577559523492823249),(1097,15772115119),(1098,100059182276633),(1099,133606166798551),(1100,931027632500442595834974445600),(1101,1085497268072218825),(1102,132505110683753),(1103,1117027414004564148),(1104,129207851638971),(1105,1179681),(1106,12550815787),(1108,16644571309),(1109,105565062168634),(1110,75264635376617605148704950),(1111,8485749997727039873047),(1112,1094477526070509718),(1113,792729752825897095),(1114,1585329197147226129),(1115,16308986039),(1116,36573216146123571549315086),(1117,15772115083),(1118,136905573990569),(1119,6715398548333900587023),(1120,1094498968359362743),(1121,70374918914080),(1122,4722848418613416312911),(1123,120958494081078),(1124,127007620407462),(1125,1933405),(1126,1085497268139204777),(1127,1441214007527989280),(1128,1121528813870252208),(1129,1080994218401956011),(1130,981886985562406943),(1131,1085463728604979342),(1132,1657386792527921231),(1133,238047958810662),(1134,12322888959833657434129),(1135,576509136654090262),(1136,1067482319538315442),(1137,1044962122311000233),(1138,12618036865563303231567),(1139,71032435610616092207415434),(1140,50583440990233),(1141,132504104468625),(1142,8744815162209313816770),(1143,15772115117),(1144,127558852821161),(1145,136904701657257),(1146,8892357585203552125122),(1147,8892357580804700258461),(1148,70126220951341723301773506),(1149,8412557569709665730702),(1150,1121530463808970968),(1151,16712098028),(1152,136905507045596),(1153,129758143275051),(1154,972895731106103367),(1156,114907555790880),(1157,16175161564),(1158,1040428282691272873),(1159,19949416089176351397003270),(1160,576522880012599366),(1161,120954869981272),(1162,1121528814205984976),(1163,38689795660247138023374880),(1164,1062978719844114637),(1165,1630433368712503394),(1166,110025605532102609328504906),(1167,1103514961828012178),(1169,15772385453),(1170,106114617442449),(1171,8966135548799832473746),(1172,9187505488733838868674),(1173,8929061901822569136274),(1174,1085494518957662409),(1175,8412584591307564245134),(1176,8523413684433464967302),(1177,70126220951324129169359015),(1178,69823804979450584575099014),(1179,134155050057884),(1180,129206173646957),(1181,108203104088588605979025455),(1182,127008760782983),(1183,1121528813870399654),(1184,113259361722383),(1185,12322888959833724805134),(1186,111225898279992691517685777),(1187,14765629613),(1188,4722722293080878473238),(1189,1292559484488859662),(1190,3209981194294905790478),(1191,1504264403250921486),(1192,927847080649941007),(1193,1089970077414260850),(1194,1116991675178483832),(1195,8412526042313250930856),(1196,12550774923),(1197,98967590600734),(1198,136355684122804),(1199,864790096045736000),(1200,8043645166094993940544),(1201,8523413693231168536710),(1202,8486466149785069477952),(1203,1094503917638443174),(1204,11745444009),(1205,127008760971335),(1206,6862977020473640075402),(1207,129207784399021),(1208,8892357563211104788625),(1210,132506923630768),(1211,12322906976431257542726),(1212,12148015261),(1213,8744810635517526139046),(1214,8375691104809345474732),(1215,133053457809554),(1216,134156526633132),(1217,9003092074696912765099),(1218,71032730812578761746538634),(1219,16108044469),(1220,1040455770549117063),(1221,792729753027223687),(1222,8707921672960638042284),(1223,96768768532615),(1224,96768767614991),(1225,132504104444049),(1226,1085496717980590253),(1227,1121528814205984944),(1228,1058471821144867020),(1229,7342831510231565632045059540516911),(1230,136905372598441),(1231,129207985979598),(1232,869295345074798638),(1233,16175112368),(1234,13355924648408021327914),(1235,4722659242686028103697),(1236,1085482423054246044),(1238,16175038637),(1239,16174653533),(1240,136355684163757),(1241,130304678707373),(1242,1026919682631073959),(1243,103367400738063698075312153),(1244,13872528070710125273191),(1245,1035941169831927838),(1246,136904432869548),(1247,576524531696025650),(1248,8965959893569615552647),(1249,8486430115490425069607),(1250,119857236893727),(1251,75264524642109965081100456),(1252,576522880616620064),(1253,24181431311148993462222862),(1254,9150620988537844391975),(1255,133053390143579),(1256,1085495067438227601),(1257,12322780866295170981919),(1258,1396163716931960863),(1259,134703060787329),(1260,1085474174636761245),(1261,1630427872228106314),(1262,16711983320),(1263,121504625459232),(1264,1099011913835569335),(1265,4722776358266639474713),(1266,96768768655375),(1267,1504245711217238030),(1268,1053945128820244618),(1269,4722875433612365660192),(1270,11878801440),(1271,8892393618399087313072),(1272,66524815949856),(1273,132503634829481),(1274,136905507037357),(1275,767614100285683728870908674079),(1276,14351864159359312584710),(1277,3689646084755191750662),(1278,170434436194342),(1279,7600923328665922953231),(1280,117660629778465),(1281,75264672261099652355055810),(1282,1121513967241756758),(1283,129206173704365),(1284,941366133386502310),(1285,111829881547431942942285874),(1286,599233708074473546525510582444),(1287,1121528814205477009),(1288,8707921674059747000488),(1289,1117025761045676205),(1290,12953542839),(1291,119860593377358),(1292,8634058081589755764803),(1293,1585396819797082144),(1294,56220363850866126269710358),(1295,119859250954271),(1296,105559223697467),(1297,119859652853819),(1298,113812338901051),(1299,9150666051479402201283),(1300,136905372082206),(1301,1523770),(1302,134698765328472),(1303,106114483200145),(1304,1693423836756484184),(1305,1085497268139008167),(1306,981890276178485279),(1307,932350680277409823),(1308,1396218692513349654),(1309,130304678723752),(1310,15571148995),(1311,13758734493),(1312,1117012566838542367),(1313,66526359592992),(1314,133048557846562),(1315,1067478468093370536),(1316,15503999145),(1317,13892272158),(1318,6040436766),(1319,1121531013564825808),(1320,576527280341049432),(1321,981834202427785288),(1323,134156727894211),(1324,9150666050926827143226),(1325,1396214294466838550),(1326,601709891823448838970495361158),(1327,106115154051119),(1328,136905037234403),(1329,1085494517279613073),(1330,1026919682966642856),(1331,1049464069583937707),(1333,1053948423730757738),(1334,10470162465),(1335,8855491099955487432747),(1336,968389381894357081),(1337,16107405441),(1338,119850727104536),(1339,14631010363),(1340,14429929628),(1341,136349911556183),(1342,8855364976077250986016),(1343,133606770819253),(1344,1572897),(1345,102260688543768),(1346,119859249930264),(1347,532513),(1348,6107389976),(1349,1040455771018895529),(1350,136353266999374),(1351,10469253151),(1352,1277985),(1353,131955757547609),(1354,1080977170736316504),(1355,188030850195478),(1356,74962256293718160435437736),(1357,1058442681200779406),(1358,123615100178952994213257222),(1359,15089733908563597926423),(1360,8412557569709665771688),(1361,1085468127255666827),(1362,105565598990369),(1363,121510733283392),(1364,12886179873),(1365,864771402066083873),(1366,136354274697336),(1367,136347495440417),(1368,1630424023937409122),(1370,873801144329429126),(1371,8486466157489234174016),(1372,7342831510231122973240983493804074),(1373,1094498968694833299),(1374,16175112400),(1375,129207784677581),(1376,133603750527158),(1377,8892389113699881304268),(1378,72846414644858892733243558),(1379,132506923376816),(1381,927847086018904097),(1382,10551893424771076136977),(1383,8892312527214696603738),(1384,1085496717645291693),(1386,106394622792125096169013326),(1388,1080934285487833167),(1390,927792106679418945),(1392,131955220422686),(1396,16107700353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048908,get4 s2048908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc4d189d912ad 0x721dac1f3032e 0x29dc01783b514be 0x13921dac41f03ca) (w 0x15ce1d289990ae6 0x249242dc04f0039 0x7cc54c48a781c2 0x229c53e49078792)) (q (w 0x216c4308395024e 0x7940178a77043e 0xd6a017c3b510c2 0xfb4126833103ce) (w 0x23fc2ed82b9081e 0x7240fc80f7057a 0x12844ee84c3117a 0xbe10481e5005e))) (q (q (w 0x230a0e4cadd0e35 0x210c1ae83951502 0x114c3ef41e5805e 0xed647588a2857b) (w 0xd741ca88c30196 0x7960f2802f083e 0x1fcc4088ad915a9 0xd741ca81e510c2)) (q (w 0xcdc49b41e5805e 0xfb60f284a1005e 0xde41f6882109c9 0x19d2017c02f03ca) (w 0xbe0178739016a 0x8540de81410be1 0xb7441d41e58426 0xfb6428862486f3)))) (q (q (q (w 0x20e4ca8d0391 0x1604162838d008e 0xb741de858d0bce 0x19cc33385f70532) (w 0x48c45940018d06 0xb2417f8904808f 0x15c220fc299118a 0x107c30a457186da)) (q (w 0x25241ae82dd0126 0x205400088c309ea 0x2002000c8a30bda 0x48c1fb441f8a1a) (w 0x2564006458184d6 0x20ee04c86ce8fbf 0x214637b86850c7e 0x1ba21bcc0d506f1))) (q (q (w 0x157a42dc9c313ee 0x2004314455f954a 0x43c45786809167 0x17ac278853903ba) (w 0x189c43388e883bb 0x21dc37141dd83ba 0x17ac27881dd0e4a 0x219e4a0816c83bb)) (q (w 0x21de3ca810f0ded 0x7f219fc33f0e51 0xcc419e8411117a 0x22be0178a2a8823) (w 0x15c2412c8250d9d 0x230c05982d505b2 0x197c32288c506fe 0x11ec1ca83410cb6))))) (q (q (q (q (w 0x195455488430cca 0x1cf42a4437f8cb2 0xfec37489c3119e 0x26441245498eb6) (w 0x34e06986448ae3 0x15263b185490ebd 0x926124859910c9 0x224c00e824b0cc1)) (q (w 0x22bc32a8249072a 0x193c554837f0b9e 0xdfe3ea88868493 0x1c0a082fd0fdd) (w 0x1594205841314fe 0x20841f681230b02 0x2504000860c8247 0x1ae40bf81810a06))) (q (q (w 0x196628d85b08003 0x92c2cb851b10a1 0x724000824b910e 0x64218123003a) (w 0x10640c9890908ed 0x1ad41ca87dd000e 0xfb4421837f0bb6 0x2084272802f0002)) (q (w 0x196e1ca88af0492 0x18f439ec10f0ae1 0x7723c9c6830f26 0x77642188c5053a) (w 0x1de433d873d0c69 0xa762ed879303ba 0xa7437681dd0de9 0x176c32d801d0392)))) (q (q (q (w 0x139401783950002 0x612488af1042 0x17bc35a8589000d 0xfb409180570bb6) (w 0x2a1c00040579042 0x1ad420988e68003 0x72613083c90f86 0x2b1c04c817f0a69)) (q (w 0x15244e186770c62 0x1494433429d8dd2 0x8844738547034a 0x10ec0bf84a90276) (w 0x92c2238ac70992 0x740e48a87053a 0x22ec32382a11126 0x210c1d283950002))) (q (q (w 0x924457882109ca 0x2a0449688868003 0x15c4ed801d03ba 0x17b4301858d0b5a) (w 0x1c9c14c837909f2 0x15e338871b1086 0x43c3158a810ae1 0x7243928893003a)) (q (w 0x19c402b88bb0c8e 0x438f871b0dc6 0x9241ca882109ca 0x21841bf4001915e) (w 0x1b5426a864280af 0x77642088470393 0xb0c02983850d05 0x14c0e44249858e)))))) (q (q (q (q (q (w 0x16341de8841108e 0x7432a82490bce 0xb4c038824f02f6 0x103409685e507ea) (w 0xc4c0d581bd0be2 0x38c11185fb074e 0x80441083950196 0x88e14388708393)) (q (w 0x32c1bf41c98392 0x72453f886110e2 0x7264578001072a 0xad4065869d00ad) (w 0x100435a83a710e2 0x20841ca81c90bb6 0x15e2cc88af0002 0x11416981dd13bd))) (q (q (w 0x106408c81ab08ee 0x1f7435a89570426 0x48c09381970bb6 0x208402b84e507da) (w 0x1baa08cc8af0002 0x77427a41238346 0x80c20c847705a6 0x25040d581bd0246)) (q (w 0x32c0708213042a 0xe5408c801d0446 0x4410805709ca 0x1f541844119915e) (w 0x218443880cb01c2 0x15c1ca811914fe 0x10c426440578002 0x2afc1d341198916)))) (q (q (q (w 0x46410a41238802 0x15c45781230426 0xa4409780348393 0x1314247834f06ae) (w 0xbec031811900ca 0x98c01c80e1042a 0x6f43ff85f110e2 0x208427283a50426)) (q (w 0x191c44988bb0ae6 0x22bc00080570392 0x24dc19b84108003 0xe600088af0942) (w 0x24a445e81f90045 0xe426488210572 0x8e00084a1115e 0x24a426184150d89))) (q (q (w 0x3da01cc4a11042 0xa0422784311112 0x12841d2841b0072 0x8c47f882109ca) (w 0x1c52000c8af0002 0x8e01783950abe 0xe614c85690719 0x8c02bc8b70001)) (q (w 0x1804453864c8047 0x13540278379003a 0x87c1ca82990cde 0x25f208cc7150e06) (w 0x1f120dec1970fba 0x6f438881c985b6 0x1c0c09185cf0e1a 0x13c00e862901a2))))) (q (q (q (q (w 0x19bc10f871509aa 0x8c38381190e1e 0x2962091c02f0002 0x48c2b98907114e) (w 0x1c3c26a804f003a 0xbc38387150232 0x15c0008023043e 0x15e1c0835a8047)) (q (w 0xb6c17f80450071 0x584388835b00e6 0xa0c147828911fe 0x130c0f387fd082a) (w 0x1394494841b03e2 0xde4300864d074a 0x1c3c14c88190cde 0x8c2508001072a))) (q (q (w 0xbc38187070e16 0x106c0f886948073 0x1c2c25089f509ca 0x401780390c9a) (w 0x8c45b81f50046 0x24c53840018002 0x1d4426a85390fa6 0x1a440d584990942)) (q (w 0x1c044608497091e 0x8d4118800f0026 0xbc00082370012 0x1fac05280f28003) (w 0x3d43d0402383da 0x23ec00e402f89b2 0x3ce0bc801c8073 0x93408cc23714ad)))) (q (q (q (w 0x209c48084a108a2 0x89c2b1866c8247 0x77608787ac837b 0x6ca0f3c0cd1055) (w 0x334301421f80a2 0x92625188bc8447 0x19da125c8290699 0xa063a986e9129a)) (q (w 0x1dac340894d0de5 0x187c4a686268507 0xa3e0158128850f 0xa760fd81f912ad) (w 0x1de0bb807702f1 0x8540fc88211541 0x12c06442b983f6 0xd5e07086628613))) (q (q (w 0x15721bcc14102c5 0x119a1bfc36f06e6 0x16342dd83bd055a 0xe641de42ad85c2) (w 0x14344a742e185aa 0x1244a580c8870b 0xc00580aa871b 0x10463e586ce874b)) (q (w 0x20619280810aa5 0x2342192c4ab11f9 0x2b2209c91502c2 0x291203cc09500f2) (w 0x1f6220cc2090d76 0x113c0b142e385c6 0x14d626c89e28947 0xbe26a802f0f49))))))) (q (q (q (q (q (q (w 0x23ea2a4c11f09cd 0x1b4438f455390da 0x29e05386988abf 0x1fea2b1c12107ed) (w 0x257c0c6801d13fe 0x100c2da81f702fe 0x1c643918a4f05ea 0x132425584ad15d2)) (q (w 0x7f22b4c6fd1086 0x1c8c20185b50262 0x7f626484ad0e32 0x63400e83d51335) (w 0x9344af82a515a2 0x2454238851f082e 0x1c6439181fd08ea 0x133457484d90d2e))) (q (q (w 0x210c26484ab095a 0xea446e871c8ae7 0x1c942968ab90ada 0x1c9c1f78569027a) (w 0x180c13f86fd079e 0xbac38d828905ea 0x257c0c6801d0956 0x100c2da84ad03ee)) (q (w 0x210c2648573149e 0x162657487190e46 0xbfc183835b0e39 0xa4c1fa85cb03d2) (w 0x281c1e083cd0e3e 0x5742c488850602 0x16d414481f712be 0x293c201827f0f52)))) (q (q (q (w 0x1cac38c87230ae6 0x1324256849915d2 0x7a626683951086 0x7414989ff0589) (w 0x257c393818d140e 0x16d438d81f70ad2 0x100c17584f70ada 0x16c42d782d305ea)) (q (w 0x1c6439181e9149e 0x12ac25688ff15d2 0x257a0f4c8430992 0x1c640f481f708aa) (w 0x210c26484ad15d2 0x1bf41ea85c683d3 0x2b4410a801d0e4e 0x257c152815d031a))) (q (q (w 0x147c3928417049a 0x7f423a891508e2 0x12b425581e90dc6 0x1324266872b0932) (w 0x1c64391884311fe 0x137457484d90d2e 0x114029803883d3 0x11402985548073)) (q (w 0x2d445541fd9056 0x2a9c38f42a589ba 0x74426584dd054a 0xa9626e867113ae) (w 0xc0612783ef12c9 0x7f412783f512c9 0x2a0438d8131025a 0x257c20b83ab0ce2))))) (q (q (q (q (w 0x2ba40f48453054a 0x137438e83671086 0x77c411834a83fb 0x147e1fa81ab049e) (w 0xce419785db0926 0x1b8c431809d049a 0x4c409681f7117a 0x111c22883dd0942)) (q (w 0xa944af84170e32 0x2ba426e81e908a6 0x2f2197c3671086 0xee445e864f072a) (w 0xbac54080e70956 0xb4c4bb871b0bc2 0x1c9c38c83dd1086 0x114c152895f088e))) (q (q (w 0x15ec40a81e915d2 0x1cac36985770b1a 0x26741b384dd065e 0x210c22982a512be) (w 0x2f626e81e915d2 0x1b1c2d6880300e9 0x1b4402280490af6 0x2a04301809b0c92)) (q (w 0x1c942f083c30ce2 0x93c18083ef0e36 0xcbc39583cf017a 0x10fc1b381fd0e3e) (w 0x257c20b84470e4e 0x2ba40f48453054a 0x1d626e871d1086 0xf0c18486590851)))) (q (q (q (w 0xfc417b87250c06 0x93439583cf08ee 0x1284098812d0132 0x130c14c86e30956) (w 0x1c6c3388a8103ee 0xea41d689290e3e 0x257c20b862b00ea 0x111c38c8727054a)) (q (w 0x2ba426e845308a2 0x210c0f483dd087e 0x2f60ff868880eb 0x5aa073c2b10541) (w 0x5c20b5c10f035a 0x102451e41e9902e 0xa860d681e283fb 0x23e2152c7e70e89))) (q (q (w 0x4c00a4301947a 0xff423c4015801e 0x23cc14a83ce865f 0x286a14ac417107a) (w 0x1b34102854d1022 0xb4c3048acb031a 0x114c209846f132e 0xc9403a871b0d42)) (q (w 0x12b414a8409147a 0x1f4357420591fa 0x44006800708a2 0xbac209891501ee) (w 0xa541ef84ad040a 0x23f41928409147a 0x816555822080fb 0x5fc03a84f90a8e)))))) (q (q (q (q (q (w 0x44006800712be 0x130c229899d095a 0xc9655e847708e2 0xf9c21581670409) (w 0x17a42a3859d0bc6 0x255c36084f90bd6 0x1e0c41b89530786 0x1c2f885b912be)) (q (w 0x11b407b8011001a 0x1d421f8453088e 0xc9420b83f9157a 0x442e283248023) (w 0x1802102c86d0023 0x11402489c500e6 0x139400e8aa910be 0x31456281ff037a))) (q (q (w 0x4a409c83ad0756 0x7c4082841700ea 0xc9420a846d0022 0x4a61028447157a) (w 0x2aa401289c51439 0x6f4272801d01ca 0xeac062807703fe 0xc9420a8abd00ea)) (q (w 0x414102815903e2 0x11b409480030022 0x441d687e5088e 0x1d442f4011864a) (w 0x4603e8010804b 0x1ce455589e30c5d 0xeb41d587350ab2 0x44004800f0026)))) (q (q (q (w 0x26bc27a400f80ea 0xb4c3f282510216 0x126418381108023 0xeac44887350e72) (w 0x20f43a683c3075a 0x44223846b0e8a 0xbcc2c280750e82 0xb4c03a84f48023)) (q (w 0x39600782f30b0a 0x4426583df1405 0x3c03e80e5072a 0x111c3f38402801f) (w 0x36606c87f48023 0x19621b82af00c9 0x130c20a81bf0ca9 0x7c435084530e62))) (q (q (w 0x36430440e583ee 0x1cc44ca846f0d9a 0x10bc15483d48217 0x17a42f1813d0dae) (w 0x6344ec86548253 0x1d741e181290d9a 0x1a7c398845b0216 0xbd425f832e8217)) (q (w 0x1d6406c8609033e 0x14743668453099a 0xf343b0810b0e06 0x1d6c07284ab0942) (w 0x1cc40fb81f10d42 0x114c56884cc81b3 0x1f406c871a81cb 0x3c318800f00ea))))) (q (q (q (q (w 0xd141ad875281b3 0xf9429c824f0126 0x17ac2ce84c307f2 0x120c243849905fe) (w 0x17ac434875b035a 0x3c03e80d90dd2 0x161c27a410b80ea 0x2ac2094c395098a)) (q (w 0x42c38185e90bc6 0x4e6007876100ea 0x283c20b8acb0251 0x12b403a851d0c22) (w 0x27f41ad4129898a 0x1b344e1825f049e 0x13c43ad87530252 0xbfc08587030bd6))) (q (q (w 0x1f403a84990222 0x3c3b080d90dd2 0x220c3aa41298272 0x12640888129060e) (w 0x4e4007876100ea 0x85448d84c88253 0x1d8408587030252 0x1d400785e90bc6)) (q (w 0x36425088ac8217 0x1d841e1810a81b3 0x1d6c21285db01b2 0x39a06cc07d001e) (w 0x10dc02184cd1106 0x3643ae8447110a 0x1d742238a61001e 0x10e03e800f01b2)))) (q (q (q (w 0x5ea03ec0cd10bd 0x15f41a640d9925e 0x42e179847481cf 0x4a606589790cad) (w 0x4a435281a10449 0x4a650080cb0de2 0x182c31980cd0cf1 0x21bc41641298252)) (q (w 0x87410486a28273 0x6fe206847682b3 0x5da0b4c16903c1 0x7320ffc179051e) (w 0xb6c1df4205811a 0x9460a78884843b 0x157212fc8db09a1 0x2262147c35f06c6))) (q (q (w 0x1bb2154c5470bae 0x4c453242af8da2 0x95446f4325844a 0x1e400c8872865f) (w 0x213203cc0c9015e 0x261c2584339927a 0x14042878078868b 0x1d1c34280cf0fe6)) (q (w 0x1ca403a87870d6e 0x1d42ca88608773 0xff61d080e287ab 0x1d0a235c5d90085) (w 0x12c6115822f0852 0xd2c1a683230621 0xc8e1d687708623 0x15362a18133100d)))))))) (q (q (q (q (q (q (q (w 0x1ef22aac13b1395 0x4ac27345598132 0x168a2b4c14f02f2 0x101a125c0a30496) (w 0x6342f844078f52 0x161e43484828ae7 0x1a122c4c2990415 0x2fc55445a389b2)) (q (w 0xd9c2f940bf8196 0x157e2af871c8b73 0x17163bf84e30ef5 0xd22271c4e30cbd) (w 0x1fca2e3c32f0f2e 0xc1c2e245cf80ea 0x14344e94485890a 0xeb4055450d8d9e))) (q (q (w 0x268426a8a5e8157 0x17160f981ef12aa 0x17661d483ad0001 0x12642b0c4d50ac1) (w 0x227c2ec8265024e 0x1324266839503de 0xec425286228bc3 0x5fc0cb81950f12)) (q (w 0x10fc1ee81ef12ae 0x1db21d8c5e103e6 0x1b2c1ba81851512 0x114c02e85a7094b) (w 0x6240af81790196 0x139448945e58a5e 0x994148855b0026 0xeb416582cf06fa)))) (q (q (q (w 0xec07185e500c2 0x114c20e83dd09aa 0x14bc0c4815f02f2 0x6142c987028077) (w 0x15ba071c70d0e22 0x28c425c80b504f6 0x230c1558ae10962 0x178c3df887f10d6)) (q (w 0x13542f485eb094a 0x5e401d805b01c6 0x113c0af80cb023e 0x62417e845309fa) (w 0x10fc0f983b10a5e 0x199201dca150bc2 0x2d43b640e3945e 0x38c30d82e70fae))) (q (q (w 0x114c43087a30d12 0x14bc0658a150e2a 0xeac3fc40e38076 0x61455683ae830b) (w 0x176401d8a150e2a 0x133408284c9113e 0x7bc4aa40e381c6 0xee01d80e303e6)) (q (w 0x38e54982db053d 0x27ba01dc1f50075 0x66c221418588a6 0x66e1ea89d908a6) (w 0x740fa886114bd 0x6140cd41ef8076 0x1d443c885c5033a 0x7d40f78a5f09aa))))) (q (q (q (q (w 0x290201dc03b003a 0x3d4232418589aa 0x7be16f82c68337 0x7ce096886d0f09) (w 0xc3a0fac1fd0e91 0x135430d41fd8942 0xb3e05a877a853f 0x1c7a015c02b1381)) (q (w 0x1c9438e872b1416 0xd941dd42fd8e4e 0xec60cc847686fb 0x291a1eac41708ed) (w 0xc54249441d87ba 0xe8409f4315894e 0x34e069864e827f 0x1d2017c02f00e9))) (q (q (w 0x128424744a58076 0x10e07a8042894f 0x1d227ec0f500e9 0x1294027419b8336) (w 0x87626c821c809f 0x1562156c4d90559 0x268c20340cf819e 0x100e4108402880f)) (q (w 0x11aa252c3d30a25 0x3444f1446b81ea 0x136e26d89168a27 0x202208c4d90821) (w 0x8b41954081845a 0x156626e868a8657 0x27aa26bc4d71225 0x134c52844dd89ba)))) (q (q (q (w 0x156e26c89c889a7 0x284a29ac0d10a69 0xfec270456f820a 0x15822e2c10f0b27) (w 0xe14064456186ca 0x17860bf89e4870b 0x5c22f2c3d307cd 0x722f3c42d0b52)) (q (w 0x17be02280531536 0xf743c68001098d 0x20843f843dd87be 0x239c4cf800c898f) (w 0x21d424287968bf7 0x22042b44485937e 0x180644685f08ad3 0x9322b4c5691309))) (q (q (w 0xfc22887ff0626 0x11cc130826b12f6 0x10340c988450236 0x11d453384708627) (w 0x196159844900ca 0xace31a80990dd9 0x2a02224c0990a71 0xfc2308c0cb10e2)) (q (w 0x17c4323c40d1466 0x24d2324c9ad08a2 0x29742fd824d0ad2 0x10041d483ad12de) (w 0xd6a2fdc1c3112e 0x93424682610516 0x98644b85d90996 0x1432145c3750fa5)))))) (q (q (q (q (q (w 0x1e043cf80990532 0xa2c37d86890ec6 0x18fc14c89108c9b 0x195e31a863d0c62) (w 0x195c32683ed0039 0x93c1aa848f0932 0x218413082410fd2 0x2a444b83a9075a)) (q (w 0x9321f6c1c70386 0x17ec1f6892d0c92 0x184444b84010bb2 0x8c402b43ed8386) (w 0x10041f6823d046a 0x15e0e381c30152 0x28f408c84bd06b5 0x1ffa08cc2350462))) (q (q (w 0x23cc2f8811912b2 0x70c44b80a900ae 0x4cc4864057838e 0x13c40ed411991c6) (w 0x3440d586cf0a16 0x30c32a41db8132 0x4342ec83ad03b6 0x70c2ec88c707ee)) (q (w 0x76c061861c83b7 0x71c20080910bb2 0x15c2c0801d04d6 0x19b441f825e83b7) (w 0xfbc1fb810d03b6 0x6ac0e1805704d6 0x26cc266405787c2 0x15e02b821283b7)))) (q (q (q (w 0x23641b6844114a5 0x2d43c0877d096a 0x17ac3df845f059e 0x17d2135c4f90b76) (w 0x199c33e867b0fb6 0xb6c12e42cf8ce6 0x1c2438787110532 0x9ac38187070d26)) (q (w 0x21843f9856d059e 0xfe41f082710816 0x4bc4da834105ae 0xbfc1aa83f707de) (w 0x248c1d683a9046a 0xfdc09789b5106e 0x12441aa849907de 0x225c20085d9092e))) (q (q (w 0x1764061425d80ae 0xc64200809114f2 0x289c130426b80ae 0x114c22b814303d6) (w 0x128426680ff112e 0x29242f841eb8bb2 0x97444b840103d6 0x23d20f5c26b091e)) (q (w 0x251c1304271925a 0x12841388a490be2 0x123c44b84010bb2 0x7ac49380891582) (w 0x15e12e805704d6 0x125a044c0c314f1 0x1820e3c319038e 0x2aea0f5c0050016))))) (q (q (q (q (w 0x81a043c091010e 0x176426540918076 0x1004043808884bb 0x2abc39640898bb2) (w 0x1960328ac284c3 0x222135c5d90e75 0x97612e848d0426 0x1cb431581c90e51)) (q (w 0x17da0e4c71b0e4a 0x1a2430f86850172 0x16f44dc40b98d02 0x9c622287b10f66) (w 0x114417a827f05f1 0xb3e118847308ee 0x9bc12088bb0545 0x85404442d78006))) (q (q (w 0x93447d844d02ae 0xb5c3ff8263005a 0x15c2008231059e 0xeb41d4847b07ba) (w 0x192a131c089092e 0x1f1431842d7905a 0xe43ad875f0ec6 0xbec060864505ae)) (q (w 0x1134126829105a6 0x10042ec821502ae 0xeb41d4847b07ba 0x32c04980570112) (w 0xe6135810110e2 0x263c01c806513d1 0xea423d83dd0012 0x230424b81ab075a)))) (q (q (q (w 0x2a4131835b0112 0xd6c04488c1038e 0xc054403984c6 0x1334131835b0072) (w 0x4c40968137026a 0x230407f81c70bb2 0x97a01cc08904ba 0x18ec3138065821e)) (q (w 0x30614586fa8153 0x30422480650d01 0x218a032c0750152 0xe0412082a30326) (w 0x10041d483ad0ad2 0xe407f826b0112 0x216a054c5d9099a 0x198427b853f05b6))) (q (q (w 0x30625c84450bba 0x1e64321809903b9 0x38432280c10df6 0x4b401a804500c6) (w 0x54c08088710196 0x218415182150276 0xd7407f83ad10c6 0x12640d5835106a6)) (q (w 0x15c04488c1091e 0x125c00e85d9099a 0xa34120823d069e 0x9ac20080a90702) (w 0x8840e440c18072 0x68429280bf0a8e 0xd4022806302da 0xa8c10a813b02a6))))))) (q (q (q (q (q (q (w 0x5fc00e80ff10c2 0x68c03240358256 0x90414680c1006a 0x740438381047a) (w 0x6ac24c84cd0152 0xd4424b848f1182 0x176401c834f06a6 0x2241d680570802)) (q (w 0x70c101403584d6 0x188c26a828a8073 0x12440ed849912aa 0x22413580350072) (w 0x122c26540358bb2 0x84c2ec80350073 0x18c404c843280af 0x1b82031c6770dd2))) (q (q (w 0x1fcc05a850f1166 0x21e51788a280cb 0x176401d873b0405 0x2a636f82c48113) (w 0x2fe00e80991291 0x14c05f80650c69 0x2fe46a8065803a 0x1a24060c37509ad)) (q (w 0x1ca2080c6710c3e 0x135c10e84990886 0x17ac3df83750972 0x290403a84f90b1a) (w 0xeb45408a17150a 0xd407b873b0202 0xea42ec80570112 0x4ae21884cc8113)))) (q (q (q (w 0x64401a85d902ee 0x4d6044812d0112 0x11d423b843100ed 0x54e1bb824880ef) (w 0x1a240abc3fb09b5 0x106c47641a18ce2 0x71e250890102a6 0x2b8434281870342)) (q (w 0xeb433886810bee 0x2241ec82370bb2 0x76e2c280350792 0xf6411b85d9038d) (w 0x13720e3c089006a 0x55a101c711030e 0x1de43be8781030e 0x3a60748203016a))) (q (q (w 0x184c30b87e31371 0x10c410880e90c36 0x122c24c83c900ea 0xea40e384cb099a) (w 0x76c2c280350bb2 0x4d41d685a7026a 0x45c218833a81d3 0x15041ad41178326)) (q (w 0x1d42ec87d706ba 0x1844c7802d0b0a 0x5dc01f817b086a 0x4bc4ba4157875a) (w 0x224074819302ae 0x1dc1698135006a 0x2240748193022e 0x242a03bc0350792))))) (q (q (q (q (w 0x60c0d040e98bb2 0x45e3408ae10d0a 0x1bdc3da80990771 0x72408b839b0c7e) (w 0xf2403a83ad038e 0x1dc540801d006a 0x22dc388411781d2 0xea41cd877d016a)) (q (w 0x3a40278a8100ea 0x1de03b801d022e 0x1a1430f87c50d11 0x71c03b868115c2) (w 0x2a0401a83c9075a 0xe40f6407781d2 0x1dc2ed811d0bb2 0xfd201cc089006a))) (q (q (w 0xe41ac80e9826e 0x1dc2ed8089023a 0x23543364039806a 0xe403a80be822f) (w 0x4be1d48a8102ca 0x19bc14c813d0415 0xf04097867b0296 0x1dc01a85db00ea)) (q (w 0x1eac467412f8752 0x2a04097875f00c6 0x18e1d683a90072 0x18ac04c82990709) (w 0x1c9c4a8812f8e52 0x18c338871f0e36 0x1dc1d483ad022e 0x72031ca810072)))) (q (q (q (w 0x1dc04480631066 0x19ec2c4814a80c7 0x159431241358cee 0x8dc0988137007e) (w 0x176c044811b00c6 0x1c9a08dc03500ee 0x19c4371871f025e 0xb6c0c184dc825f)) (q (w 0x55e1d48a81025e 0x13c44d281671471 0x33c284850b0bc6 0x18fc37b88510132) (w 0x55c342877d0f36 0x1d41e083a9025e 0x2a04031803500ee 0x18e01c811b003a))) (q (q (w 0x1d7c3188183019d 0x18c33b86e90e36 0x7401c8075075a 0x90c31840638236) (w 0xb6c26e40cf8306 0x25445408183019e 0x14c3af40cf875a 0x7403180cf0d0a)) (q (w 0x132a031c3ad0236 0x19408040cf8f92 0x218a032ca8100ea 0x54c14a81230262) (w 0x15c08b85d900ca 0x8dc1ec80630626 0xd42ed80390112 0x1f5a032c3a900ee)))))) (q (q (q (q (q (w 0xb4c17a8153151a 0x269c30481a508ee 0x1ba438d86310132 0x7454080650cee) (w 0xe4031840d0626 0xeb403a80770bb6 0x22401a83d9046e 0x2a3406887d68073)) (q (w 0x18e33b84650c62 0x892032c185017d 0xec03180650196 0x19bc09e813480c7) (w 0x33c03188410296 0xc4c0df801d05a6 0x17641d483ad0bb6 0x3d40d183d90782))) (q (q (w 0xe401a82370112 0x196563801080c7 0xd41ec81a30a9a 0x18e03180390112) (w 0x3fc2ed83e30841 0x1764095896880ef 0xaca067c0350112 0x144436782710f6e)) (q (w 0x1f8450b85a70172 0x32c0708499087e 0x29e443884cb099a 0x21842ec83a9075a) (w 0xd41e481c700c6 0x33c01c803b003a 0x133424588e08173 0xd42ec80b90996)))) (q (q (q (w 0x1de0c780768173 0x187c34483750ab5 0x32c50b80bf0d0a 0xec39d887110c2) (w 0xeb405c805700ee 0x22401a85d90752 0x217a01ac0630072 0x26405a8539043e)) (q (w 0x176436c80348073 0x15e0c98572806b 0x18e19b87a90f81 0xe7a03bc0f902a9) (w 0x64c1ea40899042 0x2fe09d89a48173 0x1902067c82103e5 0x1be43bf874b0072))) (q (q (w 0x11402980f28073 0x3e61b582a881e7 0x21c2080c1a3037d 0x132c0eb81178076) (w 0x3a608e80e88237 0x1df43cd8a0b0f29 0x119a08ec76f0f42 0x21bc4df41238306)) (q (w 0x146427d412b860e 0xca401b808f04b6 0x20c27f80ad015e 0xdac06488b90a16) (w 0x6c27f80ae806f 0x1b5406480370a16 0x200dc36b0132 0xe8c34d40378752))))) (q (q (q (q (w 0x23e09e85168107 0x2b622389191585 0x201a097c08305d5 0x36c3eb40118022) (w 0xec540413585ba 0x1c7c01d8a208297 0x54e1d5803b0dfa 0x15220aac04f0039)) (q (w 0x54c34c815500be 0x1fc48741558076 0x5c34b871703b2 0xbf20abc03b0412) (w 0x22dc1e78125041e 0xeac01d807502ae 0xec34c815302aa 0x556303807282a7))) (q (q (w 0x1dd43c584810ecd 0xd1a0abc3d707a2 0xec2c2416786ca 0x68624285e8830b) (w 0x69630b80490d09 0x18342fb85130be5 0x1d43fa41c78c16 0x1d40e3801d0076)) (q (w 0x1ec04841c98076 0xec13480e91152 0x7240a9407b8006 0xeac0c28003000a) (w 0xec03a86b88123 0x17c08f817b02fe 0xc00281530122 0x4dc0da4091830a)))) (q (q (q (w 0x1f5a074c3db03da 0x1d4169814b04ca 0xcb41ff41858076 0x1af425c87470d6e) (w 0xaac27c85d70976 0x1a220e4c7d71186 0x76e3b987810a26 0xc00281530392)) (q (w 0x7261d5803b00ea 0x18b431f839705c5 0xaac0e486350c42 0x21d40ab87d71186) (w 0xeac01d80750bd2 0x1e520e4c2650296 0x9940e487990ab2 0xc00281530296))) (q (q (w 0x190c4db86888393 0x7b63b987a50f02 0x72645b81c90039 0x94c155839705d1) (w 0x99436987d71186 0x19042e7857d0296 0x18cc31b863b0c5a 0xec03a82bb0c6a)) (q (w 0x116c1d5809100ce 0x99427c82a880cf 0x54c01d80750296 0x19c0ed8003000a) (w 0xec03a81850392 0x1ea033c8b70756 0x4940c282d11142 0x24402c806704d2))))))))) (q (q (q (q (q (q (q (q (w 0x1ee0a586b880cf 0x5fc001800502a6 0x47c01d807502f6 0x19e048805900ce) (w 0x6ac46788ef0239 0x17a443a84d10a9e 0x740e1803b00ea 0x1cc01382d0830b)) (q (w 0x112c4b882470466 0xf340c282f308de 0x140a980090386 0x52c02c83ab0006) (w 0x7dc0f880070122 0x26cc085402780ce 0x1fc0d84073833e 0x76408e84e90a62))) (q (q (w 0x1adc2f4887502ae 0xec03a86b90306 0x9c03988b711de 0x140a981f1000e) (w 0x7dc1d582090006 0x244033814b003a 0x70c47783ce804f 0x9c09289bd0426)) (q (w 0xd744db402780ce 0x173c2be89dd0cfe 0x1ddc31c85c312a6 0xf641ef81070ed2) (w 0xeac01d80270212 0x1ea013c06703ee 0x9c08f817b02fe 0xec03a809100b2)))) (q (q (q (w 0x9e001800502a6 0x9c4b6837b000d 0x4c402f811f0006 0x7c402f811f02f6) (w 0x13a44fc868480b3 0x1d1c3c386b70e22 0x130420384ce80cf 0xdec003800f08a6)) (q (w 0x1ae4467817f00ce 0x5c00481f103ee 0x74001800502a6 0x1d4268854f00b2) (w 0x1e01382bb0076 0x1a007c57d0691 0x58a003c3ad0296 0x29aa013c22102fe))) (q (q (w 0x50a02cc07509aa 0x27ea033c3f1026e 0x3dc49f4073802e 0xb4c44e407b936a) (w 0x5cc17282c680ff 0x159c4a24091808a 0x3bc4d286b281ef 0x2641c640eb81d6)) (q (w 0x47606686408213 0xec37c86d50c81 0x47436e80490356 0x21c208ec6870c32) (w 0x1bc401d895303f6 0x4760dd811d06ae 0xec08e81d10399 0x4763bf89cf0426))))) (q (q (q (q (w 0x1be404c80d110bd 0x1904029802f0076 0x1d82092c6dd0d0e 0x47608e81250756) (w 0x1d843b8809b1291 0x1b741d583a90d0e 0x190406e811d00ea 0x273a06ec11d0e56)) (q (w 0x37606e877f0832 0x1f5c1cb82d90ab9 0x2044170837f1186 0x28c28a411d8fe6) (w 0x13d427c85d4824b 0x54e0c382e7005e 0x77c00c820d0365 0x1d2c04c8801015e))) (q (q (w 0x1942a1401986ea 0x1d8418e832280cb 0x19020b9c31f0776 0x7c43d2418381a2) (w 0x3043d241858b16 0xea401c40c1818a 0x1e943d087710086 0x5cc0c2835d063a)) (q (w 0x3041ca88c30b16 0x13e42c686410306 0x643d24039805e 0x1cac01d81f90df2) (w 0x13fc278850f0072 0x60c01785eb0fe6 0x11406c40198c82 0xec37c812d1002)))) (q (q (q (w 0x135a01cc0dd0f1a 0x19042c58375072a 0x20040b482428183 0x1e940fb86f90132) (w 0x143c01c872b0182 0xbc2f587f309e2 0x644a986410306 0x156c16d83428033)) (q (w 0xe44ec87a08073 0xeac3b08663018e 0x2d43bf83a90ee2 0x37400c851d0e26) (w 0x17b440a81830e9a 0xf1c1054039805e 0x15d418882550582 0x1e7409d887d0b36))) (q (q (w 0x217c2f780f300a2 0x1aec2f585790072 0x1d84058802f0e96 0x1dfc1d487710756) (w 0x6428e8713016a 0x1862017c18301ba 0x62c3d0872b02a6 0x64017818d0312)) (q (w 0x6634380dd0306 0xbe02880b309d9 0x163a01cca9d06fd 0xefa058c86b04f2) (w 0x135a036c0af00da 0xd641d240c186d6 0x281c0d4846d1096 0x5dc417803b0876)))))) (q (q (q (q (q (w 0x10402a89690242 0xfe40484041909a 0xec02086988123 0x2ec554885e8083) (w 0x28d41d5806100de 0x10400580850ce2 0x1d44268177008a 0xec44986fd0242)) (q (w 0xdf2020c82f0126 0xe4c1ca8a810f9a 0x258c4de84350e5a 0x51404980750756) (w 0x22c09080230e3a 0x1c640a886710d32 0x1be01d882f0082 0x19c444986fd146a))) (q (q (w 0xcfa042c0450076 0x180c1c98199072a 0x1c6c4b1804b086a 0xdac51183ab00de) (w 0x4c43c281f10e5a 0x19c4315808502f6 0x8c34c871d0116 0x1c64020814502a2)) (q (w 0x224c37e81210e46 0x322020c82f0076 0xdac435406f819a 0x1c741fc89bd0e5a) (w 0x25b41fa83f70c56 0xc01880290fd6 0xec03a882f0082 0x1a62020c8930242)))) (q (q (q (w 0x1c8438b869700e6 0x1ce01d88930dfa 0x1141278a811055 0x4c409b817b1096) (w 0x48401d81b7040e 0xe9403940858082 0x224c09080851256 0x1ce259803b0e3a)) (q (w 0x19c2042c56b03dd 0x11a2039c03b00e6 0x17b42dd88150122 0x2460bf82df09f2) (w 0x180c0488a250e35 0x5dc02b818b0e52 0x7dc4af814512da 0x1c8c03a800b036e))) (q (q (w 0x224c02086fd0242 0x2ee01d80730e5a 0x1cb405d81f1039d 0xec449804100e6) (w 0x18ac01d871d06ce 0x3ea039c03b0d8e 0xec0bb8989026e 0x58441c40bb8242)) (q (w 0x2ec0998a6512be 0x1c8c4b383c90372 0x36602081210076 0x10439181d10be1) (w 0x24438d40dd8076 0x62c3948603075a 0x1d442680dd031a 0x24aa048c1310076))))) (q (q (q (q (w 0x54453281b7014e 0xec39181310122 0x36402088930242 0x170443a838a8123) (w 0xea4127871f0bd2 0x4dc38d83c11096 0x1142f883ad059a 0x5dc0bd81d1028a)) (q (w 0x36400c80730122 0x1c8c03a80410356 0x10601d86c70242 0x258c16483a912c1) (w 0x10439381210e36 0xec3638563049e 0x1c7404d806e80e7 0x16c13386030ce2))) (q (q (w 0x17b428d881500e6 0x48403a862b09a2 0x1041e7893d008a 0xc22037c03b0d8e) (w 0x146c338862b019a 0x180c512871b09a2 0x7c40a180738332 0x2994005892b0126)) (q (w 0xb34037817b0f9e 0x48439180750dfa 0xec3638041079e 0x10f4545898e80df) (w 0x1bc0a081b501d2 0x202409087230e32 0xec3638041079e 0x24601d885c80df)))) (q (q (q (w 0x19c0488073007d 0x84c37e809300ea 0x1041e7806f105e 0x19e01d86c70242) (w 0x1ce42f805b0445 0x114011867112c6 0x18ac532817b007e 0x1c8c38c807503e2)) (q (w 0x20bc01880930242 0xf3c03782cd0ac6 0x19c01d86c70082 0x19c445185d28063) (w 0x213403a805d0e36 0x50c0cc86030126 0x5dc02083cf0232 0xec36381210062))) (q (q (w 0x19c41b581e680cf 0x3f4052871d0c56 0x634301895f00ce 0x1c6439681430332) (w 0x4840bb8563049e 0x1041e783390232 0x1b1c018884d008a 0x1cc33840678076)) (q (w 0x1d405289630c56 0x24c02281210076 0x1ce07b81ee80df 0x17402a871b0c06) (w 0x12cc406806f0d32 0xf8403a81d900ce 0x158c127880907f2 0x11402083cf0672))))))) (q (q (q (q (q (q (w 0xc40bb817f109a 0x15601d86c70242 0x19c438e809b00f9 0x18ac039871b04ce) (w 0x15c0c587290c06 0x15441781d112be 0x5dc08c804502fe 0xfe41278031109a)) (q (w 0x1d41e788090ac6 0x10436381210e46 0x107447f40318076 0x18ac066802480ab) (w 0x1a640e2882f0126 0x19c4018805f00ba 0xd2a012c03b0d8e 0xd41d2405d8846))) (q (q (w 0x1572014c02900c2 0x21f41b48361052e 0xd438e886b0416 0x4ec07d83c1002e) (w 0x74402b81770176 0xa4458882f0dfa 0x1c8c03a83f9026e 0x1c9c39087170d2e)) (q (w 0x180c012871b0082 0x1b1c09080310ce2 0x193a00bc03b0e5a 0x20bc1d280370186) (w 0x63400681b903aa 0xb40308aa3007e 0xc439180171096 0x180c01286c70242)))) (q (q (q (w 0x232415b400d8076 0x7dc03d8413031a 0x484391800d03e2 0xec30180250d8e) (w 0x20bc4bd8668801b 0x1a644c789890056 0x1043638121007e 0x251200bc03b0062)) (q (w 0x1ca403a83f90fda 0x93c04240298c06 0x1d40bf80291096 0x1c6c00687290d8e) (w 0x5c01d8603004a 0xec301802503d6 0x57409881a8801b 0x484006817b109a))) (q (q (w 0x2aa00bc03b0d8e 0x19c2001c00b0006 0xefc2cb851b0192 0x1d416e837501b6) (w 0x180c001871b0076 0x24c31581f10e5a 0x64c4af81b9105e 0x5ec426815d002e)) (q (w 0x1b1c0188121001a 0xbfc45c40038076 0x8c4f086710e3a 0x1cb431580030f9e) (w 0x257c0dc81f103ae 0x5ec0ae80170326 0x48438c800d109a 0x180c01880410d8e))))) (q (q (q (q (w 0x154c3e740038076 0x36022803b0e46 0x19c40258a370e35 0x180c006814d0dfa) (w 0xc022884d0242 0xe01d80410d8e 0x19c437e83a91469 0x3601d8031116e)) (q (w 0x1fcc435857d00b9 0x1cb4006871d06d6 0x20bc04981f10c56 0x62c0c8895f0372) (w 0xc401d86c700ea 0x160c048400d8006 0x7c402a40178076 0xfc0188041002e))) (q (q (w 0x1b1c006812102ee 0xdac51640178076 0x7dc419872d13c2 0x22c38e862b002e) (w 0x1a640e2882f0046 0x340bb803f008e 0x48402080310006 0xec38c80750d8e)) (q (w 0x8642788a5a8007 0xe5c1cc8834801b 0x190c07a863e802f 0x2a42011c4d509b2) (w 0x7e43114025827e 0x29d2014c1fb145e 0x21b408b4025804a 0x2a3c45180290057)))) (q (q (q (w 0xb7c22240318196 0xec4c086f70932 0xa0a01bc2250196 0xdc422882b04aa) (w 0x1b5441886fb0bfe 0x6ac1438821053a 0x894065803502b2 0xfd44dd40378076)) (q (w 0x77c29e857d0696 0xdc344866d06d6 0x14cc0168281050e 0x6ac3ff81371316) (w 0x1140ba821303ca 0x53444982250196 0x147414e8159042a 0xd401d81bd1042))) (q (q (w 0x147410a80cf02f6 0x25a444485f0805b 0x1b5433a40378422 0x5ec10980450356) (w 0x20843178037019e 0xec37382250196 0x3fc0f2402d805a 0x260a016c821005a)) (q (w 0x62426388890952 0xb60168197031e 0xde0cb88931301 0xda01fc6cb0d11) (w 0xde0c784c70b6e 0x4dc0968a0908ed 0x11e43684c68083 0x8540a783450082)))))) (q (q (q (q (q (w 0x10601680370572 0x5ec03881eb12fd 0x255c09b812d08ee 0x53c1a2804110da) (w 0xdc11282b9042a 0x147401688210076 0x2a4c26c84f4805b 0x38c54a4037952a)) (q (w 0xebc1ca83a1006e 0x1bdc43b87ac806f 0x10600e84d9034a 0x85c14181dd0cd9) (w 0x166401e8155008a 0x68402080e105da 0x32c09d81590032 0xf601d801d037a))) (q (q (w 0xf202ac4d90ded 0x165401b80330756 0x12640a483cf028e 0xcf441083250196) (w 0x257440284bf099a 0x84c0d5810502be 0x8544bf80050026 0xde07f802d0076)) (q (w 0xec40284a10401 0x131a01bc037042a 0x84c0e8803703f6 0x17626c877c807b) (w 0x1a242c885c50d01 0x17e30f866d0d0a 0x1454285813b0019 0xaa006c10f0192)))) (q (q (q (w 0x270c2c9402b807a 0x1ba43ad87630c62 0xeac37640618ebe 0x104429a806100cf) (w 0x6ac29c86f70c4e 0x218401580cb04ca 0xb400e805f037a 0x84c01d8159007a)) (q (w 0x18601d81bc80bf 0xfe44e883ab038d 0x7408784d509c2 0xb401d815900be) (w 0x274409b804680df 0x186c037861280e3 0x17c01e803700e2 0x1824070865480df))) (q (q (w 0x5ba037c02b00de 0x2074280881100da 0x21040f0853b0a7a 0xefa036c10f001a) (w 0x140440880af00d2 0x12442081e10a7a 0x20aa034c10f00da 0x1a043cc80490036)) (q (w 0x74065806f00d2 0x56401e82650056 0x6e030802d0076 0x7434080530271) (w 0xd2c3dd857e80d3 0x6c034810f04aa 0x994015801d0196 0xb401d8159007a))))) (q (q (q (q (w 0x1c42f9401b80c2 0x3402980490c62 0xdc00d863b0c3e 0xac02f801d0196) (w 0x19a006c061005a 0x211c313866d0a26 0x3401d803d02b2 0x6c19786e88037)) (q (w 0x211c030815904ca 0xec00686f3007a 0x4043008212801b 0xefc37b839505a6) (w 0x141c2c688b50776 0x36c33688bf0192 0xdc01688210bfe 0x189c0ac8831001a))) (q (q (w 0xf401d86fb09aa 0x19b429a80668037 0x1c437b862702b2 0xec01b86e90036) (w 0x131a00dc03b037a 0xefc169886d0202 0x104428386f70b1a 0x211c0de866d0d9e)) (q (w 0x1b0c00d802b0196 0xb401d81591062 0x6e006803d006e 0x4b409b851f0425) (w 0x6c13281bd008e 0x56401b803d001a 0x1364537400d8076 0x6e00e855101ea)))) (q (q (q (w 0x1d2015c4d900b1 0x4ec10a81650036 0x8e01180748037 0xde28b87af1275) (w 0xec42380a31081 0x744244403d80ea 0x1d40d1819d01ea 0x1661ef81d2808f)) (q (w 0x85448f800b0c0d 0x7f403a803b061e 0x17c19081ca80bf 0x1d401d886103fa) (w 0x11d2023c04702ca 0x904228805f8806 0xe7c2728a1e80c3 0x19e03a803b1582))) (q (q (w 0xec0e5856f1419 0x2102034c1d100ea 0x4bc4d4406d80a6 0x1be410813708ee) (w 0x66c037815b0be1 0x2c420894d00a6 0x56400684590026 0x211c0348821006a)) (q (w 0x6ac0b2803b01ea 0x1d40e882250196 0xd40ac400b808e 0x16c429f81df013a) (w 0x23425383c10856 0x10fc20e821508b2 0xac0e881ab11fe 0x8c0fd803b00aa)))))))) (q (q (q (q (q (w 0x102034c07510c2 0x136407086850132 0xeb4019826f0b32 0x130425f835b0752) (w 0x21e420e8805099a 0x3410a84c7000a 0xf3c0e581cd040a 0x1540fd802300d2)) (q (w 0x59401d800b10c2 0x74411281ab0036 0x1c52002c04700ea 0x14fc4fb400b89aa) (w 0x125c00c404189ee 0x11443358488808f 0x209c03a80f508a6 0x3d401d820080d3))) (q (q (w 0x1c603484cc80df 0xfd4427840d0816 0x434087824f10b2 0x6f413285151056) (w 0xeb401188a302b2 0x211c00d829f0092 0x3d4420819b0076 0x4dc244407380ea)) (q (w 0x274408584530eca 0x1d407a8073034e 0x13543a840738336 0x1f6109800a80f7) (w 0xa7c49d83f913a1 0x77402080490b42 0xec42381ad021e 0x12bc50f404180ea)))) (q (q (q (w 0x69c475850301c2 0x1d407a884100f6 0x228c02486d4810b 0x10442c8085053e) (w 0x6c109800b035a 0x2640cd802b000a 0x1224420803b108e 0x1d407a847b0b2a)) (q (w 0xd400640418046 0xeac3dc408580ea 0x3d4042800b1082 0x66c020801900ea) (w 0xbac26284748083 0x19a045c6b10922 0x22c2ed81bf05de 0x2140d181031082))) (q (q (w 0x19e03a80f500f6 0x21623a85b50805 0x1034478408b80f6 0xa7c0248840811b) (w 0x5c449d83f913a2 0x16c42d584f70b3a 0x216408783c30856 0x211c015843f011a)) (q (w 0x6403a803b01ea 0x1cc0208067079e 0x12600d80050336 0x10402481371199) (w 0x15c4420404180ea 0x68c11280cb0046 0x211c2fe8859021e 0x10403a803b01ea))))) (q (q (q (q (w 0xbfc13288e48093 0x1a3418b8159092e 0x179c29482990af2 0x1400d806d02e2) (w 0x12421f802b0082 0xec07a8847021e 0x19e1f085db00ea 0x2322039c0a90859)) (q (w 0x1a3418a824d025a 0x6c03680730532 0x1ec0158041000a 0x124228843f0206) (w 0x19c42c81bf05a6 0x19e03a81a301ea 0xe7426583330725 0x68c08182bb059e))) (q (q (w 0x16a4215408d80ea 0x24608783c302e2 0xa4c14c808d0d19 0xb4c03a80f500e6) (w 0x216420681bf07de 0x641e7806d0122 0x68c024843f00ce 0x211c01580410036)) (q (w 0x12603a803b01ea 0x1ec201839f00d1 0x19e03a80f51042 0x4344208a6d0249) (w 0xea40ac88471192 0x250a046c0750076 0x23442c810f03d2 0x1d941d083a902b2)))) (q (q (q (w 0xec42384530912 0xa64346806705ee 0x10400d82d300e6 0x12403a80f50056) (w 0xf4150800a811b 0xfcc0ac800d021a 0xf3c0488859125a 0x14a425484f10032)) (q (w 0x5fc0ce816d0912 0x211c04684c9010a 0x19c13f807b0076 0xb4c03982990d1a) (w 0x3d401580410036 0x19c144804900ea 0xb4c03982990d1a 0x12401580410036))) (w 0x33c07501ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(1,127005874454574),(2,128654873993263),(3,136903090692231),(5,136351925149754),(6,14362878139),(7,1932092624492707862),(8,1085496718383677640),(10,107212048482320),(11,14315123812294747291714),(12,1982578),(13,128651517878315),(14,1425454),(16,38689869442725882091987023),(17,1056792),(18,32437807865880),(19,96722773211589327498780704),(20,1121502420624613400),(21,15704531050),(22,12953542831),(23,123616022718837904980041743),(24,869297534634549272),(25,8560329705972183711912),(26,1990871),(27,284758551638698822890219233322),(28,2028461336664185536118772591681542),(29,1581239),(30,136348099600407),(31,1116941091468476446),(32,1085496161714421807),(33,136905372663886),(35,124258908258418),(36,1085496164399194159),(39,12281446447),(42,131953610203190),(43,8892357563211104788655),(44,134702188298408),(46,131956026122330),(47,1085497265991729328),(48,132504910053552),(49,72846340947973834647601346),(50,132506923598000),(51,72846414649331151714770958),(52,72846525379374228308295809),(54,1116963631389859855),(55,16174817453),(56,8892321545410208661633),(58,1572993),(59,14362820694),(60,47525580171614371584260742168308817942),(61,16644595841),(62,136351388278842),(63,132498466873425),(64,30226576958603994689978374),(65,16309199005),(66,132506990428336),(67,106114483200033),(68,121510733349058),(69,1117025214578163841),(71,91277847448039477437923375),(72,284758853980834190989703069710),(86,8892389113700082729166),(88,316949223900473864736356188194),(91,133605830860978),(92,1121528812326477993),(94,132502694854686),(95,13356212883732445225039),(96,990858444313993241),(98,16711909557),(105,105563586428961),(113,1080981572138246225),(114,132506923409581),(115,1932092074401251350),(117,1630431714076123171),(120,571997215260455925765106925736),(121,792726998207422479),(122,16712081601),(124,1020135437826175645975857856537),(132,136187913165410317496314175505),(133,1085497266461343889),(136,576524531696156754),(137,1324114368627269638),(138,981883686357368922),(139,136352395329696),(141,136354207375520),(142,1010197761372856658194415747097),(145,111225898279994890608189487),(147,12953444385),(148,14362001441),(149,6899658808099068403799),(154,576509136116850705),(165,1499169),(171,1666464917665529957),(172,14362787926),(179,1540297598853333062),(181,2353044271366085089298874074783786),(205,132504976629838),(210,1080943082922696719),(222,14362787863),(224,873801144329126022),(230,1089971177462849682),(246,103372308252102325328347224),(250,136904701403248),(254,1121529913986072753),(255,8486322025807343861928),(261,576519582752784426),(269,6711361570),(270,1585329197147611168),(275,117659958239255),(284,1504253408134668358),(285,30226576990133590396829762),(289,4362469401),(293,26297162157928485549760526),(296,1085496717980688559),(299,112443752355270242096283730),(304,136352327729185),(306,16644751449),(310,14362288217),(315,886401340035455313957731221538),(322,132502963724318),(327,15052993573043837698114),(333,8120901662),(335,136349106577424),(338,15839289450),(340,124528251687765581851271200),(342,1855545174051389472),(343,846816880043501910492797386774),(345,981884780364947479),(348,136902151200943),(350,1085495067505336493),(368,12987084338676909056032),(373,8892357580805304344770),(376,132506923434089),(384,8560329705974331457736),(386,16175161437),(388,10551893412126692392977),(391,134156526633137),(395,1094498968963571890),(397,128649974718551),(400,136905305702581),(403,13726043988680449474610),(405,284756435391235138336973930502),(407,4722830402015615115286),(410,136902151077918),(440,1585333594590093344),(444,1062952328209227949),(456,129208119345182),(463,1026942225773822146),(472,1085495067505189009),(474,132504104468513),(475,1585333595462565913),(482,8892393620597372199057),(485,1540278906819895321),(486,16242229475),(487,16242262243),(500,108202698242195238399959087),(510,121510733029520),(514,1621361843598311496),(521,1121528813870252205),(527,1508736113819459598),(545,16376537261),(554,1121528811387052205),(565,75264524660125464578768974),(567,9187564032778806075537),(574,16376537323),(580,1116991675178483841),(589,13872528070710057959509),(590,222109201481812),(591,96768768688143),(593,129204428841130),(594,504460889471647778),(599,1085487920142893237),(600,199027308986435),(616,3539072),(617,66528037625944),(623,1751936541212688390),(625,111834272093205015993049138),(626,1026942224498704541),(627,1058448728514674830),(629,1823994135250616326),(630,1842008533760098310),(631,27448344610),(633,9150670534185087017089),(634,70374918848544),(635,3547439),(636,3383424),(638,16712081537),(640,3514649),(642,38689020784402751794970641),(646,23879015370789649801011222),(647,3514655),(649,576510785921212441),(651,11142297321521979711530),(652,3187015),(653,3547423),(654,12550791341),(657,846849518089030855946956030024),(661,4722830383871055749134),(663,106114617548960),(667,19940752691209069401735408180678549551),(668,70372435574806),(671,3547447),(674,66526627758105),(677,188022327369750),(679,3547457),(682,51684530623402246461054990),(683,14942313105852063088706),(685,62128313196576),(686,15052993570294320398402),(687,846816881224440323224990384150),(688,544999332760969248),(694,3514703),(699,3383639),(700,3449175),(702,3514711),(706,12886081569),(707,1896079222515712050),(714,133057081778349),(716,121510666248348),(718,3449191),(719,3481959),(721,16107184158),(726,3481963),(730,132506990485680),(732,79170810601488),(735,1802357),(739,6937183316949163393809462680215574),(741,35063091961364546388115530),(743,3506368),(749,15705358563),(751,70376864612377),(752,96218407903247),(753,3416427),(754,1612345298226266150),(755,32644945066118975328665614),(756,3408000),(757,3440768),(758,3473536),(760,1026919683100868776),(785,98967590600728),(803,1085497268072366249),(838,136354072633434),(850,963869287847886934),(852,1085496718316282025),(854,1121528814205788361),(856,133605831123122),(869,66526359715872),(872,12618090910408166268950),(873,12618090910408166268998),(874,2029367045683685826574),(877,16309387445),(898,117660227149882),(925,16712098012),(950,16643735641),(964,1080962878159519856),(979,1504264403250921542),(991,3449209),(995,74055598840513034964295874),(1000,4722762847470307696671),(1001,70376865300568),(1003,70374650413088),(1006,1117025214175502509),(1007,1026923531458642059),(1017,3506304),(1019,108205613165563492789141574),(1024,1288059732078305294),(1029,9187564043226314105007),(1031,136905506832562),(1033,8043199300386370977864),(1034,3481935),(1037,120959232483488),(1039,4746653355894328173782950527434919),(1040,229),(1046,2029367045683685801998),(1050,14315123807345938333762),(1052,1094504467595583658),(1053,86441110935733452277014553),(1056,16644055070),(1059,136351656714294),(1060,132504104575136),(1063,15503745190),(1065,13208337187768711438383),(1066,1053905541636317214),(1067,1914091969341636678),(1068,136354877939814),(1071,576478346570022926),(1072,16644964481),(1076,3449203),(1077,70376865202264),(1078,1532085),(1079,1531955),(1082,3416435),(1085,13825065018),(1090,132506923581610),(1093,13651108582383788974135),(1095,958557),(1098,100059182276633),(1101,1085497268072218825),(1105,1179681),(1106,12550815787),(1115,16308986039),(1118,136905573990569),(1121,70374918914080),(1125,1933405),(1128,1121528813870252208),(1129,1080994218401956011),(1131,1085463728604979342),(1135,576509136654090262),(1138,12618036865563303231567),(1140,50583440990233),(1143,15772115117),(1147,8892357580804700258461),(1151,16712098028),(1153,129758143275051),(1157,16175161564),(1159,19949416089176351397003270),(1162,1121528814205984976),(1166,110025605532102609328504906),(1169,15772385453),(1176,8523413684433464967302),(1177,70126220951324129169359015),(1180,129206173646957),(1188,4722722293080878473238),(1191,1504264403250921486),(1197,98967590600734),(1205,127008760971335),(1213,8744810635517526139046),(1219,16108044469),(1222,8707921672960638042284),(1224,96768767614991),(1225,132504104444049),(1227,1121528814205984944),(1233,16175112368),(1238,16175038637),(1240,136355684163757),(1245,1035941169831927838),(1246,136904432869548),(1247,576524531696025650),(1251,75264524642109965081100456),(1253,24181431311148993462222862),(1254,9150620988537844391975),(1257,12322780866295170981919),(1258,1396163716931960863),(1267,1504245711217238030),(1270,11878801440),(1272,66524815949856),(1273,132503634829481),(1274,136905507037357),(1277,3689646084755191750662),(1282,1121513967241756758),(1283,129206173704365),(1288,8707921674059747000488),(1291,119860593377358),(1292,8634058081589755764803),(1300,136905372082206),(1303,106114483200145),(1304,1693423836756484184),(1309,130304678723752),(1311,13758734493),(1313,66526359592992),(1317,13892272158),(1318,6040436766),(1329,1085494517279613073),(1330,1026919682966642856),(1337,16107405441),(1341,136349911556183),(1344,1572897),(1345,102260688543768),(1347,532513),(1348,6107389976),(1352,1277985),(1353,131955757547609),(1355,188030850195478),(1359,15089733908563597926423),(1364,12886179873),(1370,873801144329429126),(1371,8486466157489234174016),(1374,16175112400),(1376,133603750527158),(1377,8892389113699881304268),(1382,10551893424771076136977),(1383,8892312527214696603738),(1392,131955220422686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048908 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x125417f803d0699 0xfe415e84890952 0xc5c0ac825507d2 0xa642bc859d0d1a) (w 0x5c42f380190a52 0x176c42c810f0122 0xac02080050036 0x3d4024803b108e)) (q (w 0xca01ec06700ea 0x149c2f1842b0782 0x102c23b817f02da 0xec015801b02ca) (w 0xf403380750092 0x15b44b582c880e7 0x10b42f385af021a 0xe7c038408d8532))) (q (q (w 0x11ec1e7808d0d1a 0x1ec01580410036 0x1cc024807501ea 0xf6033803d157a) (w 0x934244819d00c1 0x3d403d86b1016e 0xcc4249407180ea 0x184034824d067a)) (q (w 0x13dc0b6817f08ea 0x1c41e0842b0b62 0x1cc55e803d0032 0xac002801b00ce) (w 0x1d407a804900f6 0x1a3414c89e6807b 0x1ec015889b095e 0x67424481a7053e)))) (q (q (q (w 0x2a030c07501ea 0x132424c821302d6 0x1403088590786 0x15b401d88470056) (w 0x6c0bf816d0a5a 0x67424486db0032 0x104036803d087e 0x2e03a80f50092)) (q (w 0x18624181ad00f9 0x272c21384c90932 0x1b6c00c800b05a6 0x5b4244852710ea) (w 0x1400d817f033a 0x10fc01d88470056 0x104024806d007a 0x10fc042807501ea))) (q (q (w 0x3d403d806d007a 0x1c42005c04100ea 0x13643c4403d89b2 0x12626c81a48083) (w 0x10ac115845d0a6d 0x149c1e985e3085e 0x12cc28b83c3006e 0x19e26c8794806f)) (q (w 0xc3a034c93307e1 0x19c034800b097e 0x6c01d803d006e 0x7f41e7801902fe) (w 0x59400282130016 0x2d402e401b80ea 0xea4033c5a3006f 0xda038c00b00d3))))) (q (q (q (q (w 0xde407873b071e 0x20b453980e10091 0x168c01b8019035a 0xf40388159013a) (w 0x89406580230426 0x1403a803b0036 0xe8453940058016 0x16002802a8037)) (q (w 0x1d401d800b00a9 0x160058861000a 0x3a005c0cd0211 0xa4c2aa402b85fe) (w 0x10201bc4370872 0x12603a81fb03f2 0x12403488ef0079 0x1332034c4fd000a))) (q (q (w 0x13f4002844f0036 0x1a4006803d00ce 0x13f402484fd00ea 0x210400580228037) (w 0xa7c0bf803b108e 0x10ec09d8065034e 0x11f419e824d0562 0x1d4266807b1042)) (q (w 0x1400d8861088e 0x5b448182c48017 0x17342e484f7102a 0x1b444d82d302fe) (w 0x2c20587c70336 0x194266833d00f6 0x1423e84471042 0x211a033c01b10c2)))) (q (q (q (w 0x16424c803b00c2 0x122436d801908fa 0x1aa44108065033a 0x2184002844700ea) (w 0xda030c0670036 0x66c03680610782 0x102c44d87c705a6 0x11f40bf833d0016)) (q (w 0x1ec41084cd00ca 0x6c4308005088e 0x164109898c8017 0x19423e819d0346) (w 0x111c03a81651042 0xde002801b10c2 0xf3403286db09e5 0x111c005803707b2))) (q (q (w 0x1d4002801b10c2 0x21840cb808a800b 0x2e03a8005003a 0x1a3442080b500f9) (w 0x268c03d839f0037 0x114c24481d1032e 0x2184002801d00ea 0x74400d40378016)) (q (w 0x89401b8a6307fa 0x2c2298489032e 0x2184002801d00ea 0x114c24481d70996) (w 0x25ea00dc8610016 0x1400e803b103e 0x74400d821300ea 0x65c4d180650912)))))) (q (q (q (q (q (w 0x114c002801d00ea 0x72005c8610016 0x27cc03a8005005a 0x1400e88610016) (w 0x2d415c803c8017 0x1d407a8005003a 0x147400e401b8016 0x1b5201bc005005b)) (q (w 0x640af81ad093e 0x29cc1d0873b099a 0x32c0118037007a 0xc84020852f0312) (w 0xec00d805500ba 0x3d4002801d03f6 0x3d42d180750016 0x12200dc0750016))) (q (q (w 0x2e03a800b01ea 0x2c0c481450945 0x1d4002801d0036 0x2e01a8018800b) (w 0xcd200dca870c55 0x228c043802901a2 0x22dc0ac40239522 0x20e400c402980ee)) (q (w 0xde00285de806b 0x6201ec29b0d11 0x124c00c40418952 0x1561e480188093) (w 0x88202cc47b079d 0x11ec0e6405d800a 0x19e00283be80c3 0x62034c0050775)))) (q (q (q (w 0x1425d406d8942 0x1ce00284b680e3 0x118a03ac00508cd 0x141de407b800a) (w 0x22e002885e80fb 0x126a046c47b0799 0x144614091800a 0x29e0028538814b)) (q (w 0x13e2054c0050fa1 0x143e940ab800a 0x2de00284d0815f 0x17a205dc0050bd5) (w 0x143f940c3800a 0x33e00285ec819b 0x8206cc8ff0031 0x143eb4021800a))) (q (q (w 0x376002811081b7 0x26c2070c00509e9 0x1450c40e988f6 0x3ee0028a3081ef) (w 0x252207ec0050a55 0x142894101800a 0x42623d85948207 0x1412088c00510d5)) (q (w 0x400c4119800a 0x49645b80188003 0x62097c9f50031 0x1417041339582) (w 0x4e6002832e826f 0x171a09fc0050415 0x237a0a1c00508f6 0x144df4145800a))))) (q (q (q (q (w 0x4ae002812a828f 0x55a041c0830031 0x1408e414988f6 0x53623d81ec823b) (w 0x9a091c0050245 0x1409a4027800a 0x1600280b0826b 0x62058c6db0031)) (q (w 0xb7407040198052 0xe5405240298e36 0x1c442ad8702829f 0x54e2ad86f682a3) (w 0x1b440aac5790175 0x56e2df80ae82af 0x1220aec8950c4d 0x29ec05240498356))) (q (q (w 0x596272815f81a6 0x4cc498805706f1 0x15e2f880090462 0x634019840b02c9) (w 0x2140ac819f033a 0x13341ca80570016 0xf7c02086470be2 0x382019c04700da)) (q (w 0x6740af404185a6 0x11e1d08395033e 0x16d202bc59f019d 0x114c0ec8159008e) (w 0x11e0058107073e 0x4cc0068aa90ac1 0xea40ac84430932 0xe541d080470ea2)))) (q (q (q (w 0x36422984cd03b2 0x9c301404788a6 0xb7423c819f14ca 0x3fc08280e105a6) (w 0x2dc2a78415020e 0x7402680fc804f 0x10a026c17f031a 0xe84329839f004e)) (q (w 0x4242298107072a 0xd7403440fd808e 0x2ac2c6839501fa 0x4ce17b83c481fb) (w 0x105409980d301f9 0x114c0838653073e 0x133402381090742 0x11e02380e908a6))) (q (q (w 0x12640ac8365015d 0x212422984c904c2 0x2a069c1d90196 0x2aa2069c0d301d2) (w 0x58a07ec0d301ea 0x67c0858731017e 0xf0c06780150b5a 0xa9438c874101be)) (q (w 0x116c004873903ea 0x2622980d901ea 0x26b200ac4150265 0x114c083801509ca) (w 0x3d407e80090b0a 0x161a004c04701a6 0x1c041e180bb035a 0x116c0fa82a50e82))))))) (q (q (q (q (q (q (w 0x6344e3401588a6 0x9a05fc0ff132e 0x9e02180f508a6 0xa641e188a5027d) (w 0xa943a0801500c2 0x9c27280130e72 0x76420984c90932 0x3640048107020a)) (q (w 0x26b41ca804708a6 0xe5407040138086 0x2400982d3002b 0xd740524013935a) (w 0x244d683950026 0x18aa013c0e90027 0x1f2030c009006e 0x27b41fc847905a6))) (q (q (w 0x1efc2c6806100e6 0xe5400480bb0156 0x114c2648499099a 0xfe41f4815880c3) (w 0x42c09987630002 0x86a000c1d9033e 0x430d8181011e 0x2dc05d84f70b3a)) (q (w 0x1cb43cf879911ee 0x1843c786bf0ea2 0x11c08387dd003a 0x9c26680830026) (w 0x10444d400188a6 0x8d4019404191ee 0x9c26481d9046e 0x41c000804108a6)))) (q (q (q (w 0x13341ca80830012 0x180a000c453004e 0x1c92014c9f10052 0x2ec4f8859d10a6) (w 0xa4175847107f2 0xf9a014c3c1006a 0xbac23883f900ae 0x186c4e681190ec6)) (q (w 0xd41e080290f32 0x2994149801d110a 0x281c0bf819f031a 0x42128065054a) (w 0x41c07f810503b2 0xe5404180130012 0x1bc2298027099a 0x4e11f83a68003))) (q (q (w 0xcf4009859900bd 0x67422984cd0992 0x212009c001008e 0x24229870113da) (w 0xa60878276804f 0xce07f814103fd 0x7408785e50051 0x76422d89ed0066)) (q (w 0x120c07680bb0b3a 0x114c01384c90932 0x2605d88690012 0x2b0c15282bb08d5) (w 0x114c083842501ca 0x12f43568062804f 0x114c08380430eba 0x13430a40298e8a))))) (q (q (q (q (w 0x1d14229808508de 0x133426484ab0052 0x12cc22980090786 0x193c023808d004e) (w 0x3a432e80130002 0x9c27140098002 0x114c26480e90932 0x6b405d88690cba)) (q (w 0x11c000808d0012 0x442cc84cc8013 0x41c05f840900b2 0x76400480e908a6) (w 0x562004c001008e 0x4c0ec800b02be 0xad423a819f072a 0x11c264833d074e))) (q (q (w 0x114c06c8001099a 0xed454040018012 0x21c4ad40098196 0x894187813103ae) (w 0x134a008c0090196 0x4bc19a401386ca 0x2c09480130d12 0x4e34283910d02)) (q (w 0x2b8430f83b70d11 0xe5404383ad066a 0x187a013c0ab0b1a 0x9c09483070796) (w 0x4c066857d0cf6 0xec0ae80090022 0xc454140098742 0x2a041d080d10c6a)))) (q (q (q (w 0x2a0400480119522 0x2400886448013 0x4640a80ce8013 0x36a009c4990091) (w 0xc1c291402785a6 0x9141ed83008053 0x5740a986e88067 0x10643480ba806b)) (q (w 0xca023c14f0995 0x1c140a8403387b2 0xe02780028093 0x7dc0f889bd01e1) (w 0xc1c0a340338066 0x13e07380cc809b 0x16633780d10c51 0x1f7a02fc8211421))) (q (q (w 0x208453240619042 0x196410806480c7 0x1be39980a3152d 0x372039c00b0019) (w 0xea439780f7111e 0x8b4117800d075a 0x4fa039c42500e6 0x8bc115801d027a)) (q (w 0xb2c39740838dfe 0x10fc02284750592 0x178c09d84b102f2 0x334061813f0ada) (w 0x1094117822b0452 0x21e05a8736810b 0x65c042408f8ce6 0xb22039c0730106)))))) (q (q (q (q (q (w 0x4fc2b6813b093e 0x8bc1158229019a 0x27c448a874e8107 0x12c4169806b087e) (w 0x15b42f182c90586 0x8ac11480cd0186 0x18140398717084a 0x1ae041817f0332)) (q (w 0x173c2b689d30ce5 0x1ac00e822b0452 0x13a035c72f00e6 0xeb433987330146) (w 0x1ae116822900d6 0x18b41b3830500d1 0x15dc2c6806b0e86 0xeb439980a30a96))) (q (q (w 0x1a4068862c80d3 0xe842e5873680d3 0x17c26680b1072a 0x11f422381930932) (w 0x8bc115800100ca 0x19440358743045a 0x274c20f862c8003 0x1cbc00086c900a6)) (q (w 0x6115822900d2 0x17e116822f1115 0x8ac114801113a5 0x19ca034c72f00cb) (w 0x10402f40018002 0xeac04386fe80bf 0x92c022806b89ce 0x19ca039c22d0452)))) (q (q (q (w 0x354302406b80d6 0x434039806b00b6 0x2a5c2bf853f13aa 0x16e39986730146) (w 0xb4c1fc83b10c09 0xb2416183e50096 0x2a5c2bd88150b3e 0x8bc11582290146)) (q (w 0x1ae000873f0e66 0xb0c1f282d305e1 0x8a42bd88150b3e 0x19ca039c22f0456) (w 0x2c02d872f00d6 0x1bfa02fc05f00b7 0x16c046805f04a2 0x15c1f5405b8002))) (q (q (w 0x43c114822f00af 0x439f805b0d92 0xfac4c882c880b7 0x2ec067859d102a) (w 0x17e117822b0452 0x15e364810f00ad 0xf94161807f0851 0x33c2ce88150b5a)) (q (w 0x8bc11582290176 0x1d0c000873f00d7 0x37c02e407f80b6 0x11cc0bf80b70a9e) (w 0xfe423882f30c0a 0x8a405d859d07ca 0x33c2d68429087e 0x1cfc02d8743045e))))) (q (q (q (q (w 0x1fc397822b0002 0x1fc0cb871680ff 0x10a41fc843f08e6 0x33c2ce85ad07ca) (w 0x8bc11582290176 0x439f805b0e86 0x8a4000873f00ae 0x8a40b34001845e)) (q (w 0xeb40374057845a 0x33a02dc67302aa 0x8ac114806f90ae 0x1d1c02d807f8e5e) (w 0x10424340018002 0x409286e48083 0x1d1c1d5807e80b7 0x18b404d850c80ff))) (q (q (w 0x1cbc11582290d92 0x15440540858756 0xd1c1b3862c80ab 0x8a402a873f00e6) (w 0x2141d5872f045a 0x1b9401d871701ae 0x1ccc339807f0002 0x63401940558016)) (q (w 0x1cbc03580830e7e 0x1c5c06b80850756 0x1fc00086e50076 0x1d0c00587330ce6) (w 0x55402b403380aa 0x1d3a02ac00b0e66 0x1bfc04780550066 0x8bc020403380b6)))) (q (q (q (w 0x1cca019c033045a 0x8b411483ad009e 0x12c0cc86048083 0x19cc06b808b00be) (w 0x1cfc020872f0e2e 0x12e00086e50076 0x1cbc025806f0e8d 0x12e11582290082)) (q (w 0x2ec0d5859d0fed 0x12c04980338066 0x4372822f0452 0x8a4019404b8e7e) (w 0xce00086e5045e 0xcc39780930081 0x19cc02586c900ca 0x8a402740338e7e))) (q (q (w 0x26c3164041845a 0x19cc1d687330082 0x12e33980690083 0x146c02e85e10191) (w 0x235c302404f8a9e 0x1e9c16e80450e8e 0x8ac11482c30592 0x437281210022)) (q (w 0x6019804b0d92 0x600080410e5d 0xbc0454011953e 0x18ac540811d0022) (w 0x433886970e42 0x2e00583ae805f 0x292019c4a500e1 0x1061ca803d0012)))))))) (q (q (q (q (q (q (q (w 0x11a025c26511d1 0x2041a4404780da 0x15e056890a80ab 0x2b8202dc36700cd) (w 0x36a02fc3ab1452 0x382032c145057e 0x44c16a82550472 0x13ac2768521051e)) (q (w 0x404045805100ca 0x1a600080cd0ada 0x13b2035c2991239 0x411d406f8002) (w 0x1ce000855680e3 0x157203fc0011069 0x426f40838002 0x21e00089fa810b))) (q (q (w 0x47203cc00100f1 0x4487408f8002 0x1600080048127 0xe200bc001002d) (w 0x2cc04240018002 0x2bc00980a68073 0x28e055858c8027 0x3a041c4ef0105)) (q (w 0x2bc05380cd08fe 0xaac040400f813a 0x29400f808184e6 0x1634068880100b6) (w 0x2741a4850f0156 0x5a02dc0cd0afa 0x90c30f40ad810a 0x2b842fb81a70ce2)))) (q (q (q (w 0x19dc051807d05ba 0x232a03ec17f075a 0x75c4ad40a382c2 0x28c1ca84cb0262) (w 0xdc30f407d80fa 0x20a01bc285017a 0x16ec21f807b04fa 0x2ac1cb83991196)) (q (w 0x19f433d855b01c2 0x19dc3428ae10cce 0x1f401b83ad0752 0xeb41d48a16806f) (w 0x1f4104887a80fb 0x1bc047407d875a 0x25434786ef0107 0x143c080883b012e))) (q (q (w 0x2cc0374095819a 0x23c008808b00a2 0x20a037c68f0dde 0xba041c60f0bf2) (w 0x5ec0278083032a 0x114028810d035e 0x2b3440081e1014e 0x254037801d0132)) (q (w 0x2dc29f80cd0a1e 0x13c0ca871e805f 0x114306810d02f6 0x22c18481e1003a) (w 0xbc15986ed0202 0x2dc29f80cd0a1e 0x2ad40438706805f 0x1dd439c804f023e))))) (q (q (q (q (w 0x14401d871f0d4e 0x2dc080808b003a 0x2c01b807d005e 0x204a027c3a9075a) (w 0x1b2c1b8809105aa 0x7c43c0876d0a8a 0xbc05585d70b1a 0xea41d6800b00fa)) (q (w 0xa9c070406f806e 0x3342b682d5058a 0x1a9c3ba80008107 0x114c08a4001812e) (w 0x1e0423a8477082e 0xb4c30682a9159e 0x87403381350efa 0x31c03780830002))) (q (q (w 0xec38f80ab0b1a 0xeb4005807d005e 0x601b804f0752 0x4404580510071) (w 0x3b407783268023 0x1cc03f85d10022 0x4dc05d8869011e 0xdbc1ba80ab0b1a)) (q (w 0x144049403986e6 0x24a027c08b016a 0xc340278097016a 0xf44355848301ba) (w 0x2ec434803907ae 0xe1c06e403983b2 0x1ada027c3d707a2 0x1fc00880eb1216)))) (q (q (q (w 0xe5c16c804f011e 0x29410e8067072a 0xbc00081370072 0x2ac067858d0b5a) (w 0xdc1d483ad0016 0x964164400180fa 0x2cc2d9808500a2 0x18f414c83c300d6)) (q (w 0x15b4310863f00ae 0x18d406680cf0b5a 0x11dc1fc80048023 0x1616989f102fe) (w 0x234404680110c75 0x18d4055858d026e 0x190c16d863f05a6 0x264c315800513da))) (q (q (w 0x4dc31086370c3a 0x18fc31a80ab0b1a 0x1616e85f305b6 0xb1400f82750159) (w 0x36c05983890586 0x3342b6800501c2 0x431a86370c42 0xdc1d483ad0016)) (q (w 0x344344400180fa 0x49c54040058c86 0x24e44c3400b8002 0x253c09d80750526) (w 0x5fc31f816d05b6 0x14c1128993022e 0x15b42dd800b003a 0x2dc06680ab09ee)))))) (q (q (q (q (q (w 0x8c4518a910196 0x3441d686311502 0x1042df400b8002 0x14005803d015e) (w 0x60008a810046 0x1401e800902b5 0x28bc19a400b81a2 0x3440058a911146)) (q (w 0x44012861e8023 0x940188058804b 0x18a008c0110c3e 0x960bd817d0262) (w 0x2a2017c55b0c7d 0x1cc24e403180b6 0x40f88158806f 0x13443787048073))) (q (q (w 0x18d430f8001016a 0x431980e30756 0x24070403d88b6 0x994036803d072a) (w 0x6a027c4990002 0x1ea028c0cb1036 0x3742dd83c3080a 0xc6c266843f0156)) (q (w 0xe6403989230b4a 0x9b431a830701c2 0x18cc1b1835f0c6e 0x4132806d007a) (w 0x14e02780510932 0x13340bf88d301e5 0x1c451f82ad0106 0x2ac22d86370c3a)))) (q (q (q (w 0x18c430f80e11246 0x14402983830756 0xd8c1af803d009e 0x18cc132806d0932) (w 0x6c00a403d8002 0x16e416e806d0212 0x18cc31784ab08de 0xd7400082650086)) (q (w 0xf45498453099a 0x6b431440158002 0x4319804d0256 0x9940fb86270c6a) (w 0x7ec00d403d8002 0x14fc18581e300d2 0x188431b80b7028e 0x38a021c629035a))) (q (q (w 0x38400e82d30172 0x3400d82650202 0x7dc31386330086 0x10e318800104ca) (w 0x74022812d0049 0x10c1d981010116 0xeac318861f037a 0x5431181f7007a)) (q (w 0x99424c806d095a 0x28ec26440158002 0x22f4544870510da 0x18d41ae8265002a) (w 0x38c070401d8002 0x741d58089082a 0xe54261862f0012 0x413280150996))))) (q (q (q (q (w 0x8c00d400986ba 0x56403081c0802b 0x76000873500ee 0xe40ac83af000e) (w 0x4132800906ce 0x10fc091802c804b 0x3842dd8395099a 0x115454980e30156)) (q (w 0x1a9401d871d0e6a 0x7dc01283ab0072 0x241b3815900ee 0xeba012c00104ca) (w 0xd9c004402d8002 0x2600080250252 0x1c200cc0010031 0xc0c139804b0556))) (q (q (w 0xd241a5855f01b6 0x3342be80090da2 0x1dc06188750292 0x10406040258002) (w 0x240a686710073 0x26c00080cd0afa 0x1dc01d8025007b 0x3c15740258002)) (q (w 0x3342be814d037a 0x1dc00480250083 0x1b443c040258002 0xec0ae809d001e) (w 0x2403b80251502 0x9600080cd0afa 0x43b98a430e39 0x9cc23080328087)))) (q (q (q (w 0x1b441a580db0d4e 0x2ac2eb80cd0afa 0x26c01c40338222 0xc0a6805d0066) (w 0x151c066857d07c2 0x401d80430156 0x1e452640338012 0x2436881430d4e)) (q (w 0x30c43a8149007a 0x334280850f0afa 0x401d80430066 0x1040ac40338012) (w 0xce00080090066 0x94019800d1501 0xec02140258002 0xe6032808a8067))) (q (q (w 0x2b8201ec7630d12 0x1a2433882d301f2 0x2ada01fc0ab007e 0x51401e8a430006) (w 0xeac000803f0136 0xe00480330076 0xe43364033804a 0xf4007803f8dd2)) (q (w 0x240198159037a 0x9601283ab0002 0xec0ae800f0009 0x2401281291502) (w 0x3e00c80058002 0x143c353877500f1 0x26c06681030a02 0x19c2007c00f0012))))))) (q (q (q (q (q (w 0x3c00486891486 0xe0a580030076 0x5643c081030d11 0xda007c0010006) (w 0x444057827b065a 0x2ac15585d701f6 0x1400480a501b6 0xac009400f801e)) (q (w 0x2401f4013819a 0x3c0de83ab02b2 0x1a22007c0030002 0x4c3c786bf0062) (w 0x5640028009001e 0x2c0018001037a 0x2a441d0811a8007 0x2452140058196))) (q (q (w 0x18ac0018a870c86 0xe4318400b8006 0x240ab86350756 0xc0de861f0c66) (w 0x3e005803b0002 0x55c00780050c69 0x43198009037a 0x16005803b0006)) (q (w 0x18cc32180090025 0x89c00180050c4e 0x187c000800b0076 0x7dc00e40038006) (w 0x2940038395018a 0x5640018009075e 0x115450240058002 0x1cd403b81590006)))) (q (q (q (w 0x156c3b740078002 0x141d58753000e 0x152002c0010012 0x15f4139801f0556) (w 0x3340a2808b014a 0x55c353877501b6 0x1d5c34f8080800f 0x7c01c80a501b6)) (q (w 0x3342be83490116 0x1c1d5800b828a 0x1600480050136 0x3e0018009008d) (w 0x17c2fb4005800a 0xc00480db026a 0x6601686770027 0x9cc0148519002d))) (q (q (w 0x29406d857d0da6 0xaec5258017819a 0xf8433c867d0032 0x6600280090002) (w 0x1a0433b80210cf5 0x2400280190cf2 0x94c056401d8002 0xe0c0098a4c803f)) (q (w 0x256a009c005003a 0x215449181f703e2 0x94c03985d104ae 0xe541cb83990da6) (w 0x2940de857d10ea 0x240ab80cd0186 0x1a0433e80030966 0x292c0008679060e))))) (q (q (q (q (w 0x3c00280190026 0x292a009ca81000b 0x16fa003c157000e 0xf0420784830112) (w 0x43442783f707ea 0x21d429f81ad03c6 0x2dc0248035049e 0x3d400681450186)) (q (w 0x5641d580030012 0xeba00cc0010076 0x512003c001000e 0x1c1d5800b1376) (w 0x40de81590012 0x44009401d8076 0xaec00b4005800a 0x18dc0048635075e))) (q (q (w 0x1400086330036 0x7c40de401187c2 0x2400580030002 0xeac30f80010c66) (w 0x9c2094013800a 0xc00481f70c46 0x6f40054017800a 0x43198009002e)) (q (w 0xbc1d580050c3e 0x441d586310026 0x2e002801b0012 0x2842bc801f0da5) (w 0x1c05d80a5013e 0x187c00d86210c6e 0x2400086330c6a 0x1e002800b0c76)))) (q (q (w 0x8e416c832b11c9 0x36c0508579102a 0x4e405d80cf014a 0x1c1d5863104aa) (w 0x2430f800b0c76 0x431986210c6e 0x3a003c0050036 0x1e00280070036)) (q (w 0x2605a800d0c51 0x6f400480190c69 0x187c00180230076 0x740028001000e) (w 0x3c00380030046 0x28003002a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h31 h48 h55 h59 h61 h62 h76 h79 h92 h95 h112 h119 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2048908 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u92 (R Z1443 u76 76) 92),Z2664,Z3902⟩,⟨(R u13 (R u1 Z424 1) 13),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨(R u82 Z907 82),Z2065,Z3437,Z4052⟩,⟨Z1190,(R (R Z2275 u76 76) u112 112),Z3733,Z4131⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1631 u28 28) u31 31),Z2697,(R Z3920 u76 76)⟩,⟨Z530,Z1900,(R u126 Z2992 126),Z3994⟩,⟨Z961,Z2117,Z3505,Z4071⟩,⟨Z1225,(R u126 Z2365 126),Z3792,Z4162⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z2756,(R Z3937 u76 76)⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z1971,(R u92 Z3113 92),Z4014⟩,⟨Z1051,Z2170,Z3601,Z4092⟩,⟨Z1273,Z2488,Z3830,Z1273⟩⟩,⟨⟨(R Z348 u79 79),Z1780,Z2878,(R Z3957 u14 14)⟩,⟨Z817,(R u48 Z2025 48),Z3318,Z4034⟩,⟨(R u82 Z1115 82),Z2226,Z3644,Z4111⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z2594,Z3868,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1447,Z2678,Z3906⟩,⟨(R u65 Z446 65),(R u98 Z1837 98),Z2946,(R Z3979 u79 79)⟩,⟨(R u82 Z914 82),Z2077,Z3462,Z4057⟩,⟨Z1210,(R u13 Z2285 13),Z3749,Z4146⟩⟩,⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨(R (R Z559 u76 76) u79 79),(R u34 Z1911 34),(R u126 Z2998 126),Z3998⟩,⟨Z967,(R u34 Z2126 34),Z3539,Z4075⟩,⟨Z1234,(R u127 (R u111 Z2420 111) 127),Z3803,Z1234⟩⟩,⟨⟨Z308,(R u98 Z1740 98),Z2782,(R Z3943 u14 14)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1984 u47 47) u55 55),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4020⟩,⟨Z1058,(R (R Z2193 u47 47) u59 59),Z3616,Z4096⟩,⟨Z1282,Z2525,Z3839,Z1282⟩⟩,⟨⟨Z360,Z1791,(R Z2884 u55 55),(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2034,Z3323,Z4038⟩,⟨Z1135,Z2231,Z3682,Z4117⟩,⟨(R u92 Z1375 92),(R (R Z2619 u55 55) u59 59),Z3882,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2682,Z3911⟩,⟨(R (R Z509 u66 66) u76 76),Z1850,(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨(R Z938 u20 20),Z2089,Z3467,Z4061⟩,⟨Z1214,(R u111 Z2304 111),Z3761,Z4150⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1689 65) 98),Z2733,(R Z3928 u76 76)⟩,⟨(R u13 Z630 13),(R u98 Z1936 98),Z3015,Z4006⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2148 98),Z3553,Z4080⟩,⟨(R Z1256 u26 26),(R u48 Z2446 48),Z3809,(R Z1256 u26 26)⟩⟩,⟨⟨Z318,Z1751,(R u126 Z2793 126),(R Z3947 u14 14)⟩,⟨(R u48 Z784 48),(R Z2007 u119 119),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4024⟩,⟨Z1065,(R u111 Z2201 111),Z3620,Z4100⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u34 (R u18 Z2551 18) 34),Z3848,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨Z388,Z1799,(R (R Z2906 u119 119) u128 128),(R Z3966 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2044,Z3333,Z4043⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2240 48),Z3697,Z4121⟩,⟨(R u92 Z1424 92),(R (R Z2642 u119 119) u123 123),Z3886,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2692,Z3915⟩,⟨Z518,Z1866,Z2965,Z3988⟩,⟨Z949,Z2106,Z3493,Z4066⟩,⟨Z1218,(R u48 Z2331 48),Z3773,Z4156⟩⟩,⟨⟨Z177,(R u34 Z1720 34),(R (R Z2748 u119 119) u125 125),(R Z3933 u76 76)⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),(R u98 Z1948 98),(R (R Z3094 u28 28) u59 59),Z4010⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3575,Z4084⟩,⟨Z1265,(R u48 (R Z2457 u47 47) 48),Z3823,Z1265⟩⟩,⟨⟨Z333,Z1765,Z2802,(R Z3951 u14 14)⟩,⟨Z794,(R u48 Z2016 48),(R u63 (R u48 Z3272 48) 63),Z4029⟩,⟨Z1074,(R u111 Z2214 111),Z3637,Z4107⟩,⟨Z1341,(R u98 (R u82 Z2577 82) 98),Z3860,Z1341⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R u34 Z1810 34),(R Z2911 u128 128),(R Z3970 u79 79)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R Z2059 u112 112),Z3341,Z4047⟩,⟨(R (R Z1179 u95 95) u119 119),Z2257,Z3719,Z4127⟩,⟨(R u92 Z1433 92),Z2647,Z3898,(R u92 Z1433 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 (R Z1444 u76 76) 92),(R Z2670 u20 20),Z3903⟩,⟨(R u1 Z426 1),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨(R u82 Z909 82),Z2067,Z3439,Z4053⟩,⟨Z1191,Z2276,Z3735,Z4142⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1649 92),Z2699,(R Z3921 u76 76)⟩,⟨Z531,Z1903,Z2994,Z3995⟩,⟨Z962,(R u34 Z2119 34),Z3524,Z4072⟩,⟨Z1226,(R u126 Z2374 126),Z3794,Z4163⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),(R (R Z2778 u22 22) u62 62),(R Z3938 u76 76)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R (R Z1979 u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4017⟩,⟨Z1052,Z2179,Z3602,Z4093⟩,⟨Z1274,Z2499,Z3831,Z1274⟩⟩,⟨⟨(R Z350 u79 79),Z1781,(R Z2880 u55 55),(R Z3958 u14 14)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u48 Z2028 48),Z3319,Z4035⟩,⟨(R (R Z1126 u70 70) u94 94),(R u48 Z2228 48),Z3649,Z4112⟩,⟨(R (R Z1367 u31 31) u59 59),Z2597,Z3875,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u30 Z1452 30),Z2679,Z3907⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),Z2947,Z3981⟩,⟨(R u82 (R Z916 u66 66) 82),Z2080,Z3463,Z4058⟩,⟨Z1211,(R u13 Z2294 13),Z3756,Z4147⟩⟩,⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3925 u76 76)⟩,⟨(R (R Z560 u76 76) u79 79),(R u34 Z1916 34),(R u126 Z3003 126),Z4001⟩,⟨(R u82 Z997 82),(R u34 Z2128 34),Z3540,Z4076⟩,⟨Z1235,(R u127 (R u111 Z2422 111) 127),Z3805,Z1235⟩⟩,⟨⟨Z309,(R u98 Z1742 98),Z2783,(R Z3944 u14 14)⟩,⟨Z777,(R u111 Z1993 111),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4021⟩,⟨Z1059,(R (R Z2195 u47 47) u59 59),Z3617,Z4097⟩,⟨Z1283,Z2537,Z3840,Z1283⟩⟩,⟨⟨Z362,Z1792,Z2897,(R Z3963 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2040,Z3325,Z4039⟩,⟨(R (R Z1151 u31 31) u55 55),Z2233,Z3684,Z4118⟩,⟨Z1381,(R (R Z2620 u55 55) u59 59),Z3883,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2683,Z3912⟩,⟨Z512,Z1852,(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R Z940 u20 20),Z2093,Z3488,Z4062⟩,⟨Z1215,(R (R Z2327 u77 77) u125 125),Z3762,Z4153⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1692 65) 98),Z2736,(R Z3929 u76 76)⟩,⟨(R u13 Z631 13),(R u98 Z1937 98),Z3071,Z4007⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3560,Z4081⟩,⟨(R Z1260 u26 26),(R u48 Z2448 48),Z3810,(R Z1260 u26 26)⟩⟩,⟨⟨Z320,Z1754,(R u126 Z2794 126),(R Z3948 u14 14)⟩,⟨Z785,Z2011,(R u63 Z3269 63),Z4026⟩,⟨Z1069,(R u111 Z2203 111),Z3632,Z4103⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3849,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z402 u70 70),(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3335,Z4044⟩,⟨Z1161,(R u48 Z2241 48),Z3703,Z4122⟩,⟨(R u92 Z1425 92),(R Z2643 u119 119),(R Z3895 u76 76),(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2693,Z3916⟩,⟨Z519,Z1881,Z2968,Z3991⟩,⟨Z950,Z2109,Z3495,Z4067⟩,⟨Z1222,(R (R Z2354 u14 14) u62 62),Z3774,Z4158⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),(R Z3934 u76 76)⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1958,(R (R Z3096 u28 28) u59 59),Z4011⟩,⟨Z1023,(R u98 Z2158 98),Z3577,Z4089⟩,⟨Z1267,(R u48 (R Z2458 u47 47) 48),Z3826,Z1267⟩⟩,⟨⟨Z336,Z1769,Z2859,(R Z3953 u14 14)⟩,⟨(R u48 Z795 48),(R u48 Z2019 48),(R u63 Z3273 63),Z4030⟩,⟨Z1075,(R Z2220 u123 123),Z3639,Z4108⟩,⟨(R (R Z1362 u28 28) u31 31),(R u98 (R u82 Z2583 82) 98),Z3861,(R (R Z1362 u28 28) u31 31)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R u34 Z1811 34),Z2912,(R Z3971 u79 79)⟩,⟨(R u82 Z902 82),(R Z2061 u112 112),Z3412,Z4048⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2271 u76 76) u112 112),Z3721,Z4128⟩,⟨(R u92 Z1438 92),Z2652,Z3899,(R u92 Z1438 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R Z1445 u76 76) 92),(R Z2671 u20 20),Z3904⟩,⟨(R u65 Z434 65),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),(R Z3977 u79 79)⟩,⟨(R u82 Z910 82),Z2070,Z3446,Z4054⟩,⟨Z1192,Z2281,Z3739,Z4144⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2700,(R Z3922 u76 76)⟩,⟨Z554,Z1905,Z2995,Z3996⟩,⟨Z963,(R u34 Z2122 34),Z3536,Z4073⟩,⟨Z1227,(R u126 Z2375 126),Z3799,Z4165⟩⟩,⟨⟨Z300,(R u98 Z1737 98),(R (R Z2779 u22 22) u62 62),(R (R Z3940 u14 14) u79 79)⟩,⟨(R u13 Z726 13),(R (R Z1982 u47 47) u55 55),(R u126 Z3220 126),Z4018⟩,⟨Z1053,Z2185,Z3613,Z4094⟩,⟨Z1277,Z2511,Z3835,Z1277⟩⟩,⟨⟨(R Z351 u79 79),Z1782,(R Z2881 u55 55),(R Z3959 u14 14)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u48 Z2029 48),Z3320,Z4036⟩,⟨Z1129,(R u48 Z2229 48),Z3651,Z4114⟩,⟨(R u92 Z1369 92),(R (R Z2615 u55 55) u59 59),Z3880,(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u30 (R u13 Z1453 13) 30),Z2680,Z3908⟩,⟨(R u65 Z452 65),(R u98 Z1840 98),Z2948,Z3982⟩,⟨Z917,Z2083,Z3464,Z4059⟩,⟨Z1212,(R (R Z2297 u47 47) u61 61),Z3758,Z4148⟩⟩,⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R Z588 u28 28),(R u34 Z1922 34),(R u126 Z3004 126),Z4003⟩,⟨(R u92 (R u82 Z998 82) 92),(R u34 Z2134 34),Z3542,Z4077⟩,⟨Z1248,(R u127 (R u111 Z2425 111) 127),Z3806,Z1248⟩⟩,⟨⟨Z310,(R u98 (R Z1745 u66 66) 98),(R u126 Z2787 126),(R Z3945 u14 14)⟩,⟨Z782,(R u111 Z1999 111),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4022⟩,⟨Z1063,(R (R Z2196 u47 47) u59 59),Z3618,Z4098⟩,⟨Z1285,Z2538,Z3841,Z1285⟩⟩,⟨⟨Z372,Z1794,Z2898,(R Z3964 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2041,Z3327,Z4040⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2235 48),Z3686,Z4119⟩,⟨(R (R Z1393 u95 95) u123 123),Z2623,Z3884,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2690,Z3913⟩,⟨Z513,Z1854,(R Z2963 u125 125),Z3986⟩,⟨(R Z941 u20 20),Z2096,Z3489,Z4063⟩,⟨Z1216,Z2329,Z3763,Z4154⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1694 65) 98),Z2745,(R Z3930 u76 76)⟩,⟨(R u13 Z634 13),(R u98 Z1942 98),(R Z3092 u59 59),Z4008⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z2152 98),Z3572,Z4082⟩,⟨Z1262,(R u48 Z2453 48),Z3813,Z1262⟩⟩,⟨⟨Z329,Z1763,Z2795,(R Z3949 u14 14)⟩,⟨(R u48 Z786 48),(R u48 Z2013 48),(R u63 (R u48 Z3270 48) 63),Z4027⟩,⟨Z1070,(R u111 Z2207 111),Z3633,Z4104⟩,⟨(R u92 (R u82 Z1328 82) 92),(R u34 (R u18 Z2560 18) 34),Z3854,(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R Z403 u70 70),(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),(R Z3968 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2053,Z3337,Z4045⟩,⟨Z1167,(R u48 Z2242 48),Z3706,Z4125⟩,⟨(R u92 Z1427 92),(R (R Z2645 u119 119) u123 123),(R Z3896 u14 14),(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z2695,(R (R Z3918 u14 14) u76 76)⟩,⟨Z522,Z1886,(R (R Z2990 u26 26) u62 62),Z3992⟩,⟨Z952,Z2112,Z3496,Z4068⟩,⟨Z1223,(R u126 Z2361 126),Z3787,Z4159⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u98 Z1730 98),(R (R Z2752 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨(R (R Z719 u70 70) u77 77),Z1959,Z3111,Z4012⟩,⟨Z1038,(R u98 Z2160 98),Z3578,Z4090⟩,⟨Z1268,(R u48 (R Z2459 u47 47) 48),Z3828,Z1268⟩⟩,⟨⟨Z342,Z1770,Z2870,(R Z3955 u14 14)⟩,⟨(R u48 Z796 48),(R u48 Z2020 48),(R u63 (R u48 Z3274 48) 63),Z4031⟩,⟨(R u82 Z1103 82),Z2223,Z3641,Z4109⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3864,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1813 34),Z2920,(R Z3973 u79 79)⟩,⟨(R u82 Z903 82),(R Z2062 u112 112),Z3432,Z4050⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2272 u76 76) u112 112),Z3722,Z4129⟩,⟨(R u92 (R Z1441 u76 76) 92),Z2653,Z3900,(R u92 (R Z1441 u76 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u92 (R Z1446 u76 76) 92),(R Z2673 u20 20),Z3905⟩,⟨(R u65 Z440 65),(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨(R u82 Z912 82),Z2076,Z3460,Z4055⟩,⟨Z1202,(R u13 Z2283 13),Z3745,Z4145⟩⟩,⟨⟨(R u65 Z118 65),Z1659,Z2706,(R Z3923 u76 76)⟩,⟨Z558,(R u34 Z1910 34),(R u126 Z2997 126),Z3997⟩,⟨Z964,(R u34 Z2125 34),Z3538,Z4074⟩,⟨Z1228,(R Z2377 u112 112),Z3800,Z1228⟩⟩,⟨⟨Z307,(R u98 Z1739 98),(R u126 Z2781 126),(R Z3942 u14 14)⟩,⟨(R u13 Z735 13),(R (R Z1983 u47 47) u55 55),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4019⟩,⟨Z1057,(R (R Z2191 u47 47) u59 59),Z3614,Z4095⟩,⟨Z1280,Z2512,Z3837,Z1280⟩⟩,⟨⟨Z353,Z1789,(R Z2883 u55 55),(R Z3961 u79 79)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u48 Z2031 48),Z3322,Z4037⟩,⟨Z1130,(R u48 Z2230 48),Z3680,Z4116⟩,⟨(R u92 Z1370 92),(R (R Z2616 u55 55) u59 59),Z3881,(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u13 Z1464 13),Z2681,Z3910⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z935,Z2088,Z3465,Z4060⟩,⟨Z1213,(R u111 Z2303 111),Z3760,Z4149⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3927 u76 76)⟩,⟨(R Z590 u28 28),(R u98 Z1932 98),(R u126 Z3010 126),Z4004⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3543,Z4079⟩,⟨Z1251,(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3808,Z1251⟩⟩,⟨⟨Z317,Z1746,(R u126 Z2788 126),(R Z3946 u14 14)⟩,⟨Z783,(R u111 Z2002 111),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4023⟩,⟨Z1064,(R u111 Z2197 111),Z3619,Z4099⟩,⟨Z1286,Z2539,Z3847,Z1286⟩⟩,⟨⟨Z387,Z1795,Z2901,(R Z3965 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2043,Z3328,Z4042⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2236 48),Z3691,Z4120⟩,⟨(R u92 Z1421 92),(R (R Z2641 u119 119) u123 123),Z3885,(R u92 Z1421 92)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1498 u77 77) u94 94) u125 125),Z2691,Z3914⟩,⟨Z517,Z1855,(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨Z948,Z2102,Z3491,Z4065⟩,⟨Z1217,(R u48 Z2330 48),Z3764,Z4155⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125),(R Z3932 u76 76)⟩,⟨(R u13 Z637 13),(R u98 Z1943 98),(R (R Z3093 u28 28) u59 59),Z4009⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2154 98),Z3574,Z4083⟩,⟨Z1264,(R u48 (R Z2456 u47 47) 48),Z3817,Z1264⟩⟩,⟨⟨Z332,Z1764,(R u126 Z2799 126),(R Z3950 u14 14)⟩,⟨(R u48 Z787 48),Z2014,(R u63 Z3271 63),Z4028⟩,⟨Z1072,(R u111 Z2209 111),Z3635,Z4106⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2561 18) 34),Z3858,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R Z405 u70 70),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),(R Z3969 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,Z3339,Z4046⟩,⟨(R (R Z1177 u95 95) u119 119),Z2252,Z3716,Z4126⟩,⟨(R u92 Z1429 92),(R (R Z2646 u119 119) u123 123),(R Z3897 u79 79),(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1606,Z2696,(R (R Z3919 u76 76) u79 79)⟩,⟨Z525,Z1898,(R (R Z2991 u26 26) u62 62),Z3993⟩,⟨Z960,Z2115,Z3500,Z4069⟩,⟨Z1224,(R u126 Z2363 126),Z3789,Z4160⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1731 98),Z2753,(R Z3936 u76 76)⟩,⟨(R (R Z720 u77 77) u94 94),Z1965,(R u92 Z3112 92),Z4013⟩,⟨(R (R Z1044 u5 5) u22 22),(R u98 Z2163 98),Z3579,Z4091⟩,⟨Z1271,(R u48 (R Z2460 u47 47) 48),Z3829,Z1271⟩⟩,⟨⟨Z345,Z1778,Z2875,(R Z3956 u14 14)⟩,⟨(R u48 Z797 48),Z2021,Z3317,Z4032⟩,⟨(R u82 Z1109 82),(R u48 Z2224 48),Z3642,Z4110⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3866,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),(R u98 Z1826 98),Z2922,(R Z3974 u79 79)⟩,⟨(R u82 Z906 82),Z2064,Z3434,Z4051⟩,⟨Z1182,(R (R Z2274 u76 76) u112 112),Z3724,Z4130⟩,⟨(R u92 Z1442 92),Z2655,Z3901,(R u92 Z1442 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
