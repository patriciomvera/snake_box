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
private def s2082668 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 30239992635415) (lf 1761487) (lf 3539297)) (node (lf 936845490254913672) (lf 1745101) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 1335331) (lf 15906480331) (lf 16443662517) (lf 16107462768)) (node (lf 129754184655018) (lf 14564368595) (lf 3309867) (lf 14631329882))) (node (node (lf 4764852231) (lf 16711606441) (lf 8929278099347788546210) (lf 3244397)) (node (lf 47830836371463) (lf 127007083520135) (lf 16175177963) (lf 1876124)) (node (lf 1876141) (lf 13893197967) (lf 16376496348) (lf 128654538260526)) (node (lf 1450033) (lf 1540279456911376406) (lf 3277117) (lf 15369617486))) (node (node (lf 13490069641) (lf 12550815914) (lf 128108608643271) (lf 3252619)) (node (lf 1319061) (lf 13490512009) (lf 13577380161131920359472) (lf 14630469662)) (node (lf 127005875364007) (lf 114912858316945) (lf 3227907) (lf 133053121708086)) (node (lf 132504104607917) (lf 136903762043093) (lf 3211591) (lf 126458467762266))) (node (node (lf 96216999387271) (lf 811075) (lf 136905372803303) (lf 9663922192)) (node (lf 14765236372) (lf 129206375243915) (lf 134706483716307) (lf 1597475)) (node (lf 96218878664843) (lf 63227757748243) (lf 3211543) (lf 13087801408)) (node (lf 133602945179827) (lf 121510733439179) (lf 3424599) (lf 131956831289446)))) (node (node (node (lf 1597575) (lf 1396146124410372118) (lf 1585337443753328720) (lf 3424615)) (node (lf 417811) (lf 1630279) (lf 130307900334283) (lf 1277987)) (node (lf 811043) (lf 1695823) (lf 16443416757) (lf 16644333688)) (node (lf 1360113478899417126) (lf 14832836821) (lf 3457327) (lf 15436636262))) (node (node (lf 13355786375) (lf 2039989) (lf 958565) (lf 3441009)) (node (lf 12282159251) (lf 8486430125394151096454) (lf 15906726061) (lf 16241623154)) (node (lf 30239724199943) (lf 5436465229) (lf 16376496348) (lf 102266795671606)) (node (lf 62126769446929) (lf 14430134471) (lf 3440961) (lf 133054732320846))) (node (node (lf 1171471) (lf 12550815914) (lf 127558852821190) (lf 3539321)) (node (lf 1777825) (lf 15638012041) (lf 132506990739664) (lf 15704342558)) (node (lf 8486322024707362447522) (lf 132505178579089) (lf 3326211) (lf 13087752250)) (node (lf 132503030800529) (lf 16711885015) (lf 3260747) (lf 136354072559706))) (node (node (lf 113811198697607) (lf 1859779) (lf 136904835915945) (lf 100065222246416)) (node (lf 2080563215) (lf 8634004080183119200394) (lf 134156727894194) (lf 13825761358)) (node (lf 129204227498123) (lf 133605092925651) (lf 3490079) (lf 12885729344)) (node (lf 102816619585683) (lf 6241869909) (lf 3211609) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 100617327796375) (lf 1859683) (lf 3211625)) (node (lf 10537312403) (lf 47834057990151) (lf 129758144512202) (lf 12483526714)) (node (lf 1859747) (lf 1504246261309063238) (lf 13872528070710125199448) (lf 11677491246)) (node (lf 97318524510375) (lf 16443416725) (lf 3309873) (lf 16107724912))) (node (node (lf 11208417415) (lf 2039977) (lf 2007269) (lf 3391859)) (node (lf 14429905047) (lf 5973286983) (lf 15906480301) (lf 11677319198)) (node (lf 10846928735012479320070) (lf 5436465169) (lf 8658034753) (lf 113261912113206)) (node (lf 132503030849709) (lf 5973401685) (lf 3547567) (lf 15369683030))) (node (node (lf 43433863553039) (lf 4362477601) (lf 127008761233574) (lf 3359103)) (node (lf 6107389983) (lf 58829174317131) (lf 1085497268139327664) (lf 11677319203)) (node (lf 15637749927) (lf 1080978823360118928) (lf 3514795) (lf 12483076154)) (node (lf 1466419) (lf 1794139) (lf 3440975) (lf 15705350250))) (node (node (lf 44532435656719) (lf 827469) (lf 132506789159081) (lf 13087408144)) (node (lf 2214846481) (lf 6241755211) (lf 2007157) (lf 14631067738)) (node (lf 129205167022219) (lf 8043744303020015894674) (lf 3227941) (lf 131954281152576)) (node (lf 6863008549520194945170) (lf 121510733455517) (lf 3490139) (lf 136355683172466)))) (node (node (node (lf 2617319431) (lf 12953510057) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 30238650327059) (lf 98531217821732469624815622) (lf 1941613) (lf 13825704014)) (node (lf 1482915) (lf 14027448523) (lf 136905641238745) (lf 119858445107246)) (node (lf 792729753094504590) (lf 48934106488855) (lf 3473719) (lf 16644595832))) (node (node (lf 145140366778374) (lf 483379) (lf 1612345848116297798) (lf 3195253)) (node (lf 10134659209) (lf 5973286921) (lf 62129454063665) (lf 548894)) (node (lf 96218610196615) (lf 7583965257) (lf 3162371) (lf 15369420854)) (node (lf 106114751783057) (lf 66526426882121) (lf 3260741) (lf 133055269191766))) (node (node (lf 43433863667727) (lf 1597507) (lf 66528037642313) (lf 3473791)) (node (lf 10738704532) (lf 12175328513094859710530) (lf 1666395641519816786) (lf 12482723875)) (node (lf 1400875) (lf 63227757764691) (lf 3326217) (lf 131953878499386)) (node (lf 11289668611578869858322) (lf 6107586635) (lf 3162451) (lf 16242221170))) (node (node (lf 936836693155233928) (lf 1745091) (lf 9150634525732254580904) (lf 9664503824)) (node (lf 12953329821) (lf 7315628109) (lf 16712114419) (lf 15436374118)) (node (lf 8633913991695749628042) (lf 6241820755) (lf 3162407) (lf 13826023502)) (node (lf 16443154611) (lf 14832738461) (lf 3440993) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 170427993702438) (lf 14631485646) (lf 3309923)) (node (lf 1204243) (lf 1876173) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 319523) (lf 14832771277) (lf 134706483601589) (lf 16241279011)) (node (lf 1433647) (lf 14832804051) (lf 3359023) (lf 1597541))) (node (node (lf 2617434119) (lf 2039991) (lf 827491) (lf 3342701)) (node (lf 47832447049751) (lf 127007486173319) (lf 132507057873101) (lf 15436316774)) (node (lf 1876149) (lf 13893165199) (lf 1999084) (lf 131953073193006)) (node (lf 35737416622097) (lf 1540278906820018198) (lf 3309885) (lf 126457662455886))) (node (node (lf 11476787339) (lf 1532082) (lf 128108608643239) (lf 3375481)) (node (lf 14563844233) (lf 14564335817) (lf 132507057856721) (lf 827422)) (node (lf 127005338427527) (lf 132505178595529) (lf 3252619) (lf 136351656640566)) (node (lf 132503030833297) (lf 14564384981) (lf 3293511) (lf 128657491050586))) (node (node (lf 113809185431687) (lf 1630403) (lf 132506789404873) (lf 9663963152)) (node (lf 120957017759892) (lf 129206509461643) (lf 134706483716275) (lf 1335363)) (node (lf 129204361732267) (lf 63228026183699) (lf 3277083) (lf 113262583201856)) (node (lf 102816485367955) (lf 14698569931) (lf 3473751) (lf 133056342933606)))) (node (node (node (lf 1204363) (lf 12282388647) (lf 1585337443753328672) (lf 3457383)) (node (lf 679955) (lf 47834058006599) (lf 130307900334251) (lf 1335452)) (node (lf 1368227) (lf 44535523139655) (lf 9150688575524852891828) (lf 100067235512366)) (node (lf 1360113478899417102) (lf 16443449557) (lf 3506479) (lf 15704342595))) (node (node (lf 10134610055) (lf 1581225) (lf 1876195) (lf 3457393)) (node (lf 14429642899) (lf 8486466154191170060422) (lf 16175177933) (lf 16644276344)) (node (lf 56628540203047) (lf 62127843434573) (lf 3129472) (lf 105565330604086)) (node (lf 1369155862660497424) (lf 14430134423) (lf 3473729) (lf 136353267253326))) (node (node (lf 17043571204103) (lf 2588730) (lf 127558852821158) (lf 3187075)) (node (lf 972865490509791368) (lf 8560262142083443769480) (lf 132506990739632) (lf 16107044894)) (node (lf 8486322021408760414342) (lf 132505178546321) (lf 3350935) (lf 113262180548666)) (node (lf 132504104607889) (lf 16711885013) (lf 3342667) (lf 15435874405))) (node (node (lf 927820697673220230) (lf 630857) (lf 128108608430249) (lf 102264245534736)) (node (lf 1288047087694561294) (lf 8634058123378647646346) (lf 134156727763122) (lf 14362001443)) (node (lf 102816082649227) (lf 133605361361107) (lf 3522847) (lf 15369502784)) (node (lf 133603213631667) (lf 6241869901) (lf 3277145) (lf 136355146301546)))) (node (node (node (lf 1597587) (lf 100617260679318) (lf 63229100089443) (lf 3309929)) (node (lf 12147990677) (lf 56630151012359) (lf 129758144512170) (lf 12886179904)) (node (lf 19596607522) (lf 1504246261309063182) (lf 1693423836756607080) (lf 13087653934)) (node (lf 97318524510351) (lf 9003002018649834406036) (lf 3309875) (lf 16241279043))) (node (node (lf 13355901063) (lf 1116998272919437480) (lf 1892455) (lf 3424627)) (node (lf 118209782145171) (lf 7047028807) (lf 8855504637150434525356) (lf 12214255646)) (node (lf 10847144907794593103878) (lf 62127843434513) (lf 1056881) (lf 117659958689846)) (node (lf 106114751783081) (lf 66526426882133) (lf 3178821) (lf 126458199326806))) (node (node (lf 25840603750407) (lf 1441222253865205792) (lf 1908841) (lf 3383707)) (node (lf 6107389971) (lf 58829979623499) (lf 1990771) (lf 11678277678)) (node (lf 1450153) (lf 1080978823360086160) (lf 3547567) (lf 15369453626)) (node (lf 32439284424723) (lf 51133398278219) (lf 3457359) (lf 16107044965))) (node (node (lf 82209907429036952849072136) (lf 11953940565911115726914) (lf 136904835670185) (lf 113259361976336)) (node (lf 4362346527) (lf 7315497035) (lf 66528306159701) (lf 1335397)) (node (lf 6862972516324592599178) (lf 8929188018558074372242) (lf 3260709) (lf 133053792796736)) (node (lf 8929043885775664726162) (lf 14832853197) (lf 3244381) (lf 8929043885775664726162)))) (node (node (node (lf 4764803079) (lf 1581239) (lf 133606435250403) (lf 3457387)) (node (lf 47830836371475) (lf 127007486189767) (lf 62129722712141) (lf 14362574934)) (node (lf 1417385) (lf 14027448519) (lf 16712114409) (lf 11677769774)) (node (lf 96768768688270) (lf 47834326425623) (lf 3522871) (lf 117661569302606))) (node (node (lf 9731907719) (lf 483371) (lf 1612345848116297766) (lf 3277173)) (node (lf 1237141) (lf 14027399367) (lf 13577380161132188991568) (lf 1597470)) (node (lf 127005338443943) (lf 5436416017) (lf 3187075) (lf 126456051843126)) (node (lf 132504104607919) (lf 8120901717) (lf 3293509) (lf 136353804124246))) (node (node (lf 9961593105863934074886) (lf 581699) (lf 13282160193960349040712) (lf 3506559)) (node (lf 120957017759892) (lf 12175328519691929477186) (lf 1666395641519816754) (lf 12483584058)) (node (lf 58827831894059) (lf 63228026200147) (lf 3244303) (lf 133053390143546)) (node (lf 11289920815357025861650) (lf 1558296054712647754) (lf 3277139) (lf 16643981413))) (node (node (lf 936845489248256136) (lf 1679561) (lf 9150666052578913616040) (lf 15369109520)) (node (lf 106113677893777) (lf 761933) (lf 136905641320661) (lf 15704342563)) (node (lf 11879686315) (lf 7852433491) (lf 3211559) (lf 14362001475)) (node (lf 1482901) (lf 995415378645057692) (lf 3473761) (lf 1482901))))) (node (node (node (node (lf 1204359) (lf 170427993702422) (lf 6241853521) (lf 3342691)) (node (lf 188435) (lf 1876181) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 352291) (lf 15906513101) (lf 16712114389) (lf 16241680498)) (node (lf 26941189349415) (lf 16443416787) (lf 3408175) (lf 1876163))) (node (node (lf 4764917767) (lf 1581237) (lf 860261) (lf 3285391)) (node (lf 47832446984199) (lf 127008023044231) (lf 132507057873069) (lf 15704752234)) (node (lf 1026919682631073954) (lf 936862535504150670) (lf 1999068) (lf 133052584837166)) (node (lf 62126769446959) (lf 14564384979) (lf 3350935) (lf 128656685744206))) (node (node (lf 13624270987) (lf 1532074) (lf 128108608413863) (lf 3424633)) (node (lf 1777813) (lf 15638077641) (lf 132507057856689) (lf 1875998)) (node (lf 127005875298439) (lf 114912858284177) (lf 3260675) (lf 105565599039546)) (node (lf 106114751733905) (lf 136903762043081) (lf 3342663) (lf 131956025983066))) (node (node (lf 113811198713999) (lf 1663171) (lf 132506789404841) (lf 10939924496)) (node (lf 2214846487) (lf 129207314768011) (lf 134706483585203) (lf 1597603)) (node (lf 102815948431499) (lf 102158438002440724053245970) (lf 3440927) (lf 117660629778496)) (node (lf 133603213615283) (lf 120960977617098) (lf 3490135) (lf 136354877866086)))) (node (node (node (lf 1335435) (lf 12282388631) (lf 1585337443753263136) (lf 3506535)) (node (lf 12013723795) (lf 56630687899719) (lf 130307900137643) (lf 11678220334)) (node (lf 1400995) (lf 44535523106831) (lf 2039929) (lf 102266258800686)) (node (lf 1360113478899384334) (lf 16443482325) (lf 3522863) (lf 15705071722))) (node (node (lf 11208351879) (lf 16711688361) (lf 1908965) (lf 3482023)) (node (lf 12282159239) (lf 1646665) (lf 16175177901) (lf 286750)) (node (lf 56628003266567) (lf 5436465225) (lf 8658034801) (lf 12214362166)) (node (lf 106114751783085) (lf 972895731106496662) (lf 3506497) (lf 119861129461846))) (node (node (lf 25840603766799) (lf 2588736) (lf 1044962122311188646) (lf 3219847)) (node (lf 3959676947) (lf 1663051) (lf 132506990543024) (lf 16241279006)) (node (lf 11879653543) (lf 1080978823360118984) (lf 3449251) (lf 117660227125306)) (node (lf 8855234388183685070992) (lf 16711885001) (lf 3359055) (lf 15436914790))) (node (node (lf 927837190347636870) (lf 696393) (lf 136905372803273) (lf 105562780467216)) (node (lf 1318945) (lf 1679437) (lf 1099011914909499570) (lf 14362632278)) (node (lf 129205167055019) (lf 133605092909203) (lf 3178789) (lf 126456722931776)) (node (lf 133602945163411) (lf 1567303803656110156) (lf 3359067) (lf 133057014022256)))) (node (node (node (lf 873787397950750854) (lf 1499317) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 14295474325) (lf 56630687883271) (lf 129758144315562) (lf 1278019)) (node (lf 1384611) (lf 1504246261309030414) (lf 1693423836756607064) (lf 113261375242286)) (node (lf 97318524477583) (lf 1761367) (lf 3408183) (lf 16241942642))) (node (node (lf 13356032135) (lf 1531963) (lf 57731273482311) (lf 3506547)) (node (lf 118209782145159) (lf 7047094345) (lf 1974385) (lf 12482723870)) (node (lf 10847144912192639614982) (lf 7583965261) (lf 8657969217) (lf 119858981978166)) (node (lf 97318524493969) (lf 5973401673) (lf 3195205) (lf 128657222615126))) (node (node (lf 43432789794823) (lf 12953460897) (lf 66528037642343) (lf 3408255)) (node (lf 155035032076306) (lf 58829979639883) (lf 64329148555347) (lf 12214255651)) (node (lf 15637815465) (lf 1728595) (lf 3383707) (lf 126456320278586)) (node (lf 63225878470707) (lf 6241869907) (lf 3490127) (lf 16108003440))) (node (node (lf 114910844690577) (lf 1646787) (lf 9150666052579048063144) (lf 117657408552976)) (node (lf 4362346513) (lf 6241787981) (lf 1675403390463279188) (lf 1876131)) (node (lf 8633859947400709554314) (lf 1744981) (lf 3309861) (lf 136352327729216)) (node (lf 8929061900174174208146) (lf 14832853149) (lf 3318163) (lf 8929061900174174208146)))) (node (node (node (lf 1543626759) (lf 16711688375) (lf 8634112179769926238370) (lf 3506539)) (node (lf 47832446984211) (lf 127008023060679) (lf 1639370194860933196) (lf 14631010394)) (node (lf 1482921) (lf 114912858267791) (lf 136905574121688) (lf 15369355310)) (node (lf 96768768655502) (lf 1540279456911474758) (lf 3178813) (lf 119860592590926))) (node (node (lf 13490004103) (lf 3959840811) (lf 1612345848116068390) (lf 3309941)) (node (lf 1319063) (lf 14564270279) (lf 13577380161132188991536) (lf 13825064990)) (node (lf 127005875314855) (lf 7583965201) (lf 3195139) (lf 128655075131446)) (node (lf 132503030849681) (lf 8120901705) (lf 3342661) (lf 14630559834))) (node (node (lf 96216999387275) (lf 614467) (lf 13282196222757368004680) (lf 3539327)) (node (lf 120957017759892) (lf 129206509478091) (lf 1666395641519685682) (lf 12885426211)) (node (lf 1342104577880973346) (lf 63228026216531) (lf 3375377) (lf 136351925076026)) (node (lf 102816619602099) (lf 14832853203) (lf 3342675) (lf 16644874360))) (node (node (lf 936845490254913678) (lf 1745097) (lf 1925227) (lf 126453501706256)) (node (lf 12953329809) (lf 14027432139) (lf 136905641320629) (lf 15704809578)) (node (lf 15906218155) (lf 6241853525) (lf 3309863) (lf 14362894422)) (node (lf 2007221) (lf 1794263) (lf 3490145) (lf 2007221))))) (node (node (node (node (lf 1335431) (lf 170427993604118) (lf 6241853473) (lf 3359079)) (node (lf 3422740499) (lf 1026937276964864194) (lf 1630361895557480490) (lf 1277982)) (node (lf 417827) (lf 15906611405) (lf 16712114357) (lf 16643981347)) (node (lf 26941189316623) (lf 14295916693) (lf 3440943) (lf 15435874371))) (node (node (lf 4765048839) (lf 16711688373) (lf 893029) (lf 3375473)) (node (lf 10256777044238822162438) (lf 7896134315035445444742) (lf 15906726093) (lf 16107405424)) (node (lf 1368103) (lf 1712209) (lf 1933532) (lf 136351119769646)) (node (lf 62125695688721) (lf 14564384967) (lf 3375425) (lf 131955220676686))) (node (node (lf 13624500363) (lf 12550815914) (lf 127008828350631) (lf 3449251)) (node (lf 1319049) (lf 15638143177) (lf 132507057660081) (lf 15435874334)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 3293443) (lf 12482797626)) (node (lf 132504104607913) (lf 14564384969) (lf 3162443) (lf 133055537627226))) (node (node (lf 113811198697611) (lf 1728707) (lf 136904835915977) (lf 95667175669776)) (node (lf 2214846479) (lf 8043708269824413548682) (lf 134156727894226) (lf 13825064995)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 3473695) (lf 119859653066816)) (node (lf 133602810945683) (lf 1810525) (lf 3539287) (lf 131957099724906)))) (node (node (node (lf 1597579) (lf 12282290327) (lf 1585337443484827680) (lf 3178857)) (node (lf 14161436819) (lf 56630687948871) (lf 129207851638955) (lf 12215091254)) (node (lf 1466531) (lf 43435743043599) (lf 66528306077785) (lf 105564793733166)) (node (lf 1360112928808026126) (lf 14832803989) (lf 3211569) (lf 16107044931))) (node (node (lf 13355835527) (lf 2040001) (lf 1941733) (lf 3506545)) (node (lf 14429642887) (lf 5436416071) (lf 132507057627309) (lf 1335326)) (node (lf 56628540137479) (lf 7583965263) (lf 1056889) (lf 13087719478)) (node (lf 97318524526737) (lf 1777753) (lf 3522881) (lf 14362124374))) (node (node (lf 43432789811215) (lf 1581121) (lf 127558852591782) (lf 3416479)) (node (lf 6107160595) (lf 50033081294923) (lf 132506722107568) (lf 16643981342)) (node (lf 1384615) (lf 941365585509941392) (lf 3482023) (lf 119859250413626)) (node (lf 8855301943827363070096) (lf 1117012018962530504) (lf 3408207) (lf 15704342629))) (node (node (lf 1187857) (lf 827465) (lf 136905372803241) (lf 9664225296)) (node (lf 35736342749201) (lf 5436448843) (lf 133605831098546) (lf 14630469667)) (node (lf 129204361715851) (lf 133605361344659) (lf 3195173) (lf 128655746220096)) (node (lf 133603213598867) (lf 14832853205) (lf 3391835) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 16711606453) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 1237015) (lf 98531217785703672605851654) (lf 129207784521898) (lf 1597596)) (node (lf 1417379) (lf 1504245711217672206) (lf 1693423836756508760) (lf 117659421818926)) (node (lf 96768768688294) (lf 48934106587159) (lf 3424567) (lf 16643981379))) (node (node (lf 7305658333200028598407) (lf 3959840811) (lf 57731273482279) (lf 3539315)) (node (lf 963870385950048390) (lf 7047159881) (lf 62129722499121) (lf 12885426206)) (node (lf 100617059377319) (lf 5436448785) (lf 1056833) (lf 12214640694)) (node (lf 132503030849705) (lf 8120901719) (lf 3227973) (lf 131955757547606))) (node (node (lf 43433863536647) (lf 12953452704) (lf 62129454243913) (lf 3441023)) (node (lf 155037179789330) (lf 12175256455500821782594) (lf 64329148424243) (lf 12215148598)) (node (lf 1908905) (lf 50033618231379) (lf 3293449) (lf 128655343566906)) (node (lf 63225610002451) (lf 6241869899) (lf 3539279) (lf 16241279077))) (node (node (lf 792721505079378056) (lf 1679555) (lf 8855486620552901755048) (lf 119856431841296)) (node (lf 10805813393) (lf 7315529805) (lf 1675405039932047444) (lf 15435874339)) (node (lf 8633913990596238000266) (lf 5973385299) (lf 3326245) (lf 13825065027)) (node (lf 1482931) (lf 14832803997) (lf 3375457) (lf 1482931)))) (node (node (node (lf 2617368583) (lf 1499305) (lf 8929260084949279064226) (lf 3539307)) (node (lf 30238650327047) (lf 118210990497927) (lf 1639371844329701452) (lf 1278053)) (node (lf 1482925) (lf 14027448463) (lf 16443613405) (lf 126455514972206)) (node (lf 96218677297294) (lf 1540279456911474710) (lf 3244349) (lf 13825253454))) (node (node (lf 11342585993) (lf 12550815914) (lf 1612345298024710182) (lf 3342709)) (node (lf 1237129) (lf 15638012103) (lf 13577380161132188794928) (lf 14362001438)) (node (lf 100617059360903) (lf 132505178595533) (lf 3219847) (lf 131953610063926)) (node (lf 106114751766673) (lf 12691900403601495457864) (lf 3162439) (lf 15369715802))) (node (node (lf 113809185431691) (lf 680003) (lf 13282196226605860028488) (lf 10470162448)) (node (lf 14765260957) (lf 129207314784459) (lf 1666395090623021106) (lf 12886237248)) (node (lf 102816082665643) (lf 50033618214931) (lf 3490065) (lf 12885450816)) (node (lf 100617462112403) (lf 14832853195) (lf 3359063) (lf 128658296356966))) (node (node (lf 7674638256168252850312) (lf 1876169) (lf 59930565173323) (lf 128652524994576)) (node (lf 105563922071696) (lf 14832738507) (lf 16443662549) (lf 16107044899)) (node (lf 15906250925) (lf 7852499029) (lf 3244331) (lf 14630469699)) (node (lf 1499191) (lf 1794255) (lf 3514795) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fce0d381a90e1d 0x1fcc33381a50cd9 0x1fd619783108fe7 0x181a3fbc2c3050d) (w 0x3443aa46078ca6 0x1fee3e087f98d8e 0x1d722c3c6470b0d 0x1ff63e486cf01a2)) (q (w 0x94c2d7c5530b5d 0x200632386448fff 0x18a632286470c51 0xa1a401c41b0891) (w 0x194c2c14805878e 0x202632385f8900f 0x145420786458c8a 0x2036079840e9017))) (q (q (w 0x14aa407c4550a21 0x17da408c5550ca2 0x194c32848138ca6 0x205e29585f7102b) (w 0x17d42ba4819881e 0x206e13981130b76 0x207e19d881d87d2 0x10fc305c54f0c15)) (q (w 0x208e06886ca9043 0x14ac40ac8150c85 0x1242413c80f104b 0x11ea414c26504d2) (w 0x194c313482b82a2 0xa1a417c651105b 0x44a1a0c341068a 0x116440d45758aea)))) (q (q (q (w 0x20ce04880e29063 0x188241ac5530ad5 0x9cc24e85b70c82 0x157e2ff855e893b) (w 0x15c42a1859f0495 0x5b40cf45438226 0x167e0ac82448ae3 0x15542c188378316)) (q (w 0x160e27084908aab 0x90241cc4e30481 0x694129483b83d6 0x20fe0f78242907b) (w 0x1972420c65b0a55 0x15ae2b5852b0aa6 0x210e21f81270425 0x1f12422c0d10d9d))) (q (q (w 0x56c0c548239046 0x212635886b5108f 0x52425c5a704a5 0x11e2426c10f03de) (w 0x1252222c2bf088a 0x1294427c19b008a 0x7c2428c1630362 0x5f4291485383ee)) (q (w 0x215e25084c890ab 0x118442cc1410895 0x1dc4387872b0eda 0x13e4275485b8eea) (w 0x217e250849090bb 0x1472430c2250249 0x1bb400a486388da 0x17fc2fe48658efa))))) (q (q (q (q (w 0x174a434c5ad10cf 0x14dc35b486b8c5a 0x17fc2ea486d81f2 0x21be29b86928bab) (w 0x17b2438c54d0b2d 0x14dc3a245ed8ca6 0x21d629b876690e7 0x1bc63c086f10029)) (q (w 0x1b7e3b086df0029 0x1b6e3a486db0029 0x95a32bc6570a55 0x21e6293887782fe) (w 0x2012430c22b10c1 0x5040cb48058786 0x21f62a7858890f7 0x10bc43fc4310a45))) (q (q (w 0xa1c37a80149103 0x10bc21885208deb 0x221632385e09107 0x22261d088878aca) (w 0x15922efc6530bbd 0x1b5c00a488b90e2 0x18b432c46d78e5e 0x6342c4c52b0b12)) (q (w 0x154e2a9858c911b 0x84a2c6c1ad04ad 0xfcc143488f8282 0x224e1db86ce9123) (w 0x225639983b70e85 0x15a244bc5df0bed 0x17f420645698aa2 0x1bb409245518aa2)))) (q (q (q (w 0x16cc13946ed8f62 0x43408782409133 0x226c44088609137 0x44c2a585769137) (w 0x15de0af82448a97 0x65a44ec8070bed 0x13e4274489f82da 0x228e20d84929143)) (q (w 0x17dc452c6530b99 0x17be32785ee914f 0x1472454c6090879 0x153445448ab89f2) (w 0x22a629786ce8a9b 0x1dd2456c4ab0999 0x113a457c5370a5e 0x1d0a458c13b08ca))) (q (q (w 0x161c2cb48b38a5e 0x22d60e082568b0f 0x1ac438b888901d5 0x22de0a0844e9113) (w 0x114245cc141033d 0x91245dc26304d2 0x1c4c00a48bd82d6 0x1ba400a48bf8da6)) (q (w 0x104c36446e98ef2 0x1f92461c6cd1183 0x10c427348c58a5e 0x5ac0cd48c78856) (w 0x132c16284789193 0x17fc32d48cb899a 0x15ae2b580ea8cb7 0x2336299852f0fdd)))))) (q (q (q (q (q (w 0x233e16182c7099d 0x1c9a468c54f0c55 0xb2a469c717076e 0x94a46ac34308c6) (w 0x191c31948d78346 0x236e021807691b3 0x90a46ec1571195 0x53c0a448df83d2)) (q (w 0x5640e882408293 0x238e321851691c3 0x63a472c1f70485 0x74412148e78b0e) (w 0x23ae325853891d3 0x23b608980010ada 0x14f629f853d0001 0x193c318453f8b82))) (q (q (w 0x23be0ad818e8c63 0x14e629d85390001 0x161229dc17b02ed 0x23412145858c9e) (w 0x1d740ad872691e3 0x23d61a1828691e7 0x107e088842b083d 0x23de0218045092d)) (q (w 0x124a47cc3f50d31 0x13c429148fb8942 0x173641685cc91fb 0xfea2a7c54f0b55) (w 0x153c315482d871a 0x18ae27885248a9f 0x148247fc33d0981 0x75426f49018942)))) (q (q (q (w 0x22461f788909207 0x1492482c38b0a15 0xf9c315490783f2 0x186e316861a9213) (w 0x1212485c14d0335 0x1264290490d82b6 0x244624c8522921f 0x1654327c64f0c2d)) (q (w 0xdce1c283729227 0x186248ac4990a4d 0x132230cc6330c8e 0x161430b463388c6) (w 0x185e24c84c88b0b 0x176248bc38d0a4d 0x14522ecc5b30c96 0x192c2e3491989e2))) (q (q (w 0x246e28285248b8f 0x247639181a30d01 0x247248fc183034a 0x564124491d8fe6) (w 0x182632386089243 0x1324266815508f1 0x249612187449247 0x11da493c24503e1)) (q (w 0x144a494c51d02ae 0x186c242492b89e2 0x24be21b84bc925b 0x9cc00088eb0b65) (w 0x74e0e988ec8b67 0x13a208ac1150029 0x7ac10948eb8822 0x24ce1c585209263))))) (q (q (q (q (w 0x103a20ec42b0839 0x17fc3174935867a 0x24de0f582428c5f 0x91249cc38d09cd) (w 0xf1428e493b82e2 0x55c28e447388e6 0x2cc05a8014927b 0x25060f584ee927f)) (q (w 0x205629588150a29 0x19524a1c8170815 0x251629583db0bde 0x113a4a3c2cf0b65) (w 0x3aa4a4c2c50576 0x142a445c2051116 0x132a4a5c1f909ca 0x229c204494d838e))) (q (q (w 0x133a4a7c32f0626 0x225c207495188c2 0xd5c2d949538742 0x114c267495586be) (w 0x94c28b81a112af 0x256e0fc824092b3 0x18d2485c90b033d 0x18d62f884d90bfe)) (q (w 0xb642a485a50b95 0x129c24842d98002 0x18bc2fe495d85ba 0x115c19c84ba92bf) (w 0x249e0fc892692c3 0x249c09e84a90249 0x112c27384ef03f2 0xa9c13e82bf06e2)))) (q (q (q (w 0x1c32493c41b0926 0x1ac449b896381a2 0x11440a881470e32 0x259620d86d30892) (w 0xa7427384ff050d 0xb844b289270752 0x1b4c24b82e305ca 0x2c20d87130e3a)) (q (w 0x5c428181f085c3 0x106c17084e709de 0xeb2170c00b0da6 0x195a281c0970786) (w 0x165e10285970c8e 0x191e20788a70621 0x18b432cc6590a55 0x18b618b85d38ba6))) (q (q (w 0x1a3243bc87710c1 0x131c1a6492781ee 0x222a1a6c07700f2 0xe3402484eb03a2) (w 0x1a3414080db069a 0x2f443b870f01e6 0x1c2c38e86d30176 0x2f625087228177)) (q (w 0x2fc1d6434d88aa 0x1c4c17082a90786 0x13c078856a817f 0x140c05f80bb0cce) (w 0xaa41e186b1075a 0x100c38a871305c2 0x2fe43b870e8177 0x24a40fb84a50249))))))) (q (q (q (q (q (q (w 0x91442943c3927a 0x139c275848b0da6 0x14b405e44c789f6 0x1784404840a8a07) (w 0xf941f8868c8bc3 0x1c9c28180bb1013 0xc9205dc00b098e 0x254c44483270092)) (q (w 0xf0a263c4010e2e 0x1b4c27d84eb0796 0x18bc25d43c38e3a 0x103c39185fd08aa) (w 0x17c1928327068e 0x221c07545038e3e 0xc944aa8049073e 0x1c32317c327066e))) (q (q (w 0x18bc40c48778492 0xa3414a85030cce 0x1c6c3688711098e 0xffc38c871f0932) (w 0x100438b86b10146 0x3b407980be898f 0x1c9c46984c7017f 0x100438e86d30786)) (q (w 0x14cc05e44c78d62 0x100415584c70a07 0xb8438587130176 0xaae19784ba8177) (w 0xb86306834d0871 0x1ac21a6c1711075 0xff438c834d12c6 0x119422544c78176)))) (q (q (q (w 0xcb4207460d827a 0x1c6406886b08c5f 0xd34386888987fe 0x103c1978722869b) (w 0x194432985f70942 0xf4420146538a56 0x2594404871892cb 0x2ec263834d1013)) (q (w 0xd3627f84e68177 0x2ee05d84c78912 0x196e295865b0bc9 0x122c12449658742) (w 0x1c344b3c84d09de 0xff4358871901a2 0x20224b4c7130176 0x1c4c4b3870d1112))) (q (q (w 0x195632a852a9113 0x131c05d89691111 0x3cc10d870e8177 0x259e1f385249113) (w 0x13fc4b380bf1285 0x1b4c20086b111a6 0x222435849698e3a 0xd4498896292d7)) (q (w 0x25ac32983af075a 0xc38986d3127e 0x1c6435887150176 0x257c25d465387fa) (w 0x259c22a832f0816 0x126425084ff0e46 0x1c7436980be927f 0x72403d40bf8d62))))) (q (q (q (q (w 0x1c8c33384a5024a 0x1034193832f0662 0x1c74369896703ca 0xb842ff85fd10a6) (w 0x13fc27384eb0822 0xeb41448029005e 0x2fc49f83af015e 0x2ec00286d30ca6)) (q (w 0x16f413940298e2a 0x25a401488088177 0x131c38f83c30e4e 0x2fe20d834c8053) (w 0xa605f85030051 0x102205fc4c30a39 0x1792170c6511026 0x28c4b243c38bfe))) (q (q (w 0x140e1fb868c898f 0x1c3a2cdc5b10b35 0xcbc25f45b192b2 0x179625382868b7b) (w 0xa638e87130052 0x14922fec82f0a55 0x129c14383850706 0xa601487130e3a)) (q (w 0x3b407982570e1d 0x16ec2fa863c8ca3 0x144419a827309ea 0x189c32189610976) (w 0x10e2329c4550a66 0x2184387480988aa 0x1b4e38e86d301e6 0x11a4409c14f0895)))) (q (q (q (w 0x218609e844a905f 0x16dc139493f88d2 0x112c01a82a68b6f 0xa8c22849598892) (w 0x1124415845092c3 0x25a6230851c9057 0x14824b5c4f90a45 0xb3424a496d89f2)) (q (w 0xfe4346496f82b2 0x16ee2dd827292e3 0x144241cc8390a45 0x25c429349738c8a) (w 0x1c4c4bac28712e3 0x10e24bbc0290e3a 0xb84295497988be 0xc4c453840c85c3))) (q (q (w 0x176413948a7809e 0x1c3c0e586668bb3 0x17c24bdc0f301e2 0xa429145f18bfe) (w 0x25f605182048bff 0x25fe38f88270e45 0xe4a4bbc4ff12ed 0x25dc2ff4393812a)) (q (w 0xfbe1f785208bff 0x124c248804705cd 0x25ec08d88ca92ef 0xc524c0c71d0da6) (w 0xa3c3fa49838baa 0x234c2298510930b 0x261e393871312b2 0x95a4c4c4610991)))))) (q (q (q (q (q (w 0x9a420f498b8342 0x1076088841c883f 0x51a0fac10f03e9 0x99c1b841478216) (w 0x142e218850a86e3 0xa9a210c1110841 0x43c0f942a784c6 0x5ce086817283e7)) (q (w 0x5d20bbc10d02ed 0x9941734175821a 0x52e085814a85cf 0xaa2222c42d0889) (w 0x43c0f842a984c6 0x5e6086817883e3 0x12ca175c26505d5 0x99417444b3885e))) (q (q (w 0x11d6216847485d3 0x11ea23bc42d08ed 0x10b423c447b885a 0x214e087885288f3) (w 0x52248ec24f1239 0x99c1b941498216 0x2416218890486e7 0x252a29dc10d0a75)) (q (w 0x14b4407494b8862 0x116e212845a901f 0x203227ac42909e9 0x96c14c480d8a6e) (w 0xb6e12e82da8533 0x117216bc25d05ad 0x109422f445d884a 0x13de21484f688bf)))) (q (q (q (w 0x7620edc10703b5 0x40c09841d9820e 0x127e213849e8263 0xd921b3c25f06cd) (w 0x4140ae436584be 0x4d6081813482bb 0xa5a099c1030265 0x42420b429784b6)) (q (w 0x10560848414882f 0x235220cc1090831 0x14cc49a48d58536 0x253e299894e926b) (w 0x23b216cc25d05b1 0x9744a3498d820a 0x255612f8954928f 0x2425c5311095))) (q (q (w 0x152400045478a8e 0x15062a080008a93 0x44a000c5450001 0x15bc08945458ada) (w 0x44e2b981128adb 0x9ca2b7c5b504e5 0x197429542738b72 0x15ce32585be8a57)) (q (w 0x18e22bcc64b0af1 0x19342b645b58c9a 0x15be326856e8adb 0x16da2a0c6410a81) (w 0x18942e445b78c82 0x631280008b73 0x9ca089c6250225 0x17d42ab42738c4a))))) (q (q (q (q (w 0x16fe2fa85c28aaf 0x16ea2a3c5f50a8d 0x16942ac45bb8bea 0x15262d285488ab3) (w 0x52085c10b0029 0x44400a41198232 0x40608080148223 0x52086c10d0029)) (q (w 0x45c00a410f821e 0x16963718014822f 0x522e1c6f30029 0x1be400a45c98d5e) (w 0x189638280148beb 0x5231cc7010029 0x1c2400a46418d16 0x193637e80148c97))) (q (q (w 0x49200ac6650029 0x340924007800e 0x460088124801b 0x105a092c6e50249) (w 0x98420a441784c2 0x10661308418882b 0x105220bc423082d 0x108c20c44158846)) (q (w 0x1976134841c8833 0x1112210c42b0841 0xe144a5444582a2 0x44613481108ccb) (w 0x1692080c6e10201 0x1e0c2e1425984b2 0x4963c281248b4b 0x17d22e1c6bb0b91)))) (q (q (q (w 0x1e5431245c98f12 0x18963c886388beb 0x192a31cc6970c81 0x1e3432646418f32) (w 0x5633880148c97 0x173a326c14503e1 0x83442945cf8bde 0x1abe04784e88d17)) (q (w 0x1b860068007021d 0x1abe27386af06e1 0x149a371c3070999 0x20442d346e58956) (w 0x164e2a385928de7 0x24e237cc4ff0a49 0xe1427746fd8706 0x90c4b1438589d2))) (q (q (w 0x14e4069815c8e03 0xbe42dd88990b02 0x121c1ed82910516 0x186c2f883110902) (w 0x1c6c32c884110d6 0x1c1616a86d10e22 0x3ac050809b0a91 0x1e0e144882a8e13)) (q (w 0x17723c2c6f304a5 0x1c45f49398a92 0x149245fc00d0022 0x744475494b89f2) (w 0x258e180852691d7 0x1c74113822d117d 0x1a341c880dc931f 0x13c426c49918a4a)))))))) (q (q (q (q (q (q (q (w 0x184e2dd86129327 0x14524cac991050d 0x265e2ef86430c56 0x26662b6861108b5) (w 0x266e2a485c5052d 0x153e129854f0981 0x259a31ac63507b5 0x1c4c38e828709fe)) (q (w 0xcbc39282e1133b 0xa444aa499f8e46 0x1c6c16a87050fea 0x21042ea832f0da2) (w 0x1c8420d89868e0b 0x16ec30184170e0a 0x1444204845907d2 0x195c420880110ce))) (q (q (w 0x1c9c388871b0e2e 0x10cc38a832f0e4a 0x268e2e082989343 0xc4c22c80210ade) (w 0x20042ea85110fea 0x269619786571082 0x269e1f380df0d19 0x177414c826d06c9)) (q (w 0x8404585490b8a 0x22942f687f507b6 0x269c204894f0bee 0xcbc368871105aa) (w 0x25fc21987190e46 0x1c824a7c3950e4e 0x26844a789a78bfe 0x1c8c392872712fe)))) (q (q (q (w 0x1c5438c899f05da 0x219c4b38408929f 0x267e391832f1082 0x253e38a894f09e2) (w 0x12ac4d0c3e70a4d 0x25ee4bd86b09353 0x10244a1832709a2 0x210443384ab1352)) (q (w 0x1074219845a9357 0xd542b784e70c22 0x10241ed82b50652 0xa1c1ba84ff12ce) (w 0x219c28884531356 0x195442088010bde 0x1c4c39082d50cae 0x1c54388871b0e3a))) (q (q (w 0x17fc25a87250e32 0x12024d5c7250e4e 0x104431089ad893e 0xcb419484e70b6e) (w 0xf6c204835506ae 0x17bc32788671212 0x1c6c16a86551082 0x26be27884b50e22)) (q (w 0x1c5438b89ab134e 0x22fa4d5c7250e32 0x1be414348bf8e3a 0x1c4c1f389a91363) (w 0x12ac29149b38e3a 0x25c62558970936b 0xca42ecc5d906c9 0xf6c204808b065a))))) (q (q (q (q (w 0x120430e85f110ce 0x139c20885230932 0xa1c1ba84ff06d2 0x1c4c16a89b312e2) (w 0x1c94388871b0e3a 0xbfc2934971872a 0x25c44d349b78922 0x1c544a789ab0e4a)) (q (w 0x2142a4494f8e32 0xfa44d3c0bb12e3 0x1024145829107d6 0x2214433839d073e) (w 0x1c8c19786571082 0x1c5436887110e36 0x26e638b89ab86ba 0xa2c14883eb134d))) (q (q (w 0x17bc1ce839f07b6 0xb5432b8655110a 0x1284143872106ea 0x1c6c38e87130956) (w 0xd744d086d10e22 0xb544a249bb8e2a 0xf6c1858408928b 0x22142f78867073a)) (q (w 0xc2e32b86551082 0x1c5c1ae89b91376 0x8414c49b98e2a 0xcbc18987f50533) (w 0x15bc2e083d71377 0x1c6c25d845508b2 0xcbc1f483eb0e22 0x204431388410baa)))) (q (q (q (w 0xe543938915137b 0x1542d949bf87ce 0x1c7425589949383 0xf9c4d089958e26) (w 0x149a4dfc9bf0e46 0x26fc38a49c38942 0xcbc17049b99372 0x135422d851085c3)) (q (w 0x26b432b88010826 0x15bc2db86110c42 0x193c16a894506b6 0x25ec26644d58caa) (w 0xca426a87210942 0x219c2048327065a 0x1c4438d88411286 0x26e439382e10e46))) (q (q (w 0x104c24046118e2a 0x1264250872105aa 0x26e61ae830a92f7 0x184638c8611129d) (w 0xc4c18884130531 0x128439082d50902 0x268424c89bd0e46 0x1954420864f0baa)) (q (w 0x10142b785c10e4e 0xef4388871b07d6 0x253e39383bb076e 0x26ec1b180210a7d) (w 0x251429fc7f50626 0xcbc42085d505aa 0xcbc29f83da937f 0x10541ec84d88a7f)))))) (q (q (q (q (q (w 0x14fc16785bb0c06 0x12ec2878455137e 0xef436887110e36 0x195c46c83bb076e) (w 0x21042ea86550bde 0x143e19788110c4e 0x17be1fb83f9050d 0x1c4c34689bf8a4e)) (q (w 0x143c24c89c58e3a 0xa1c2818990938f 0x140e38e87130956 0x72c4c8c2530e1d) (w 0xcc426686670342 0x27124e4c40d064e 0x271c281c7230a06 0x1c6438a894f0e2a))) (q (q (w 0x39c358494f8e4e 0x219c189840d138f 0x272e16a88410baa 0x273619780290e42) (w 0x1c542818719138a 0x12ea281c94f0e4a 0x12044dd87f5086a 0x204432785d50c4e)) (q (w 0x1c8416a86551082 0xedc1de84990052 0x1c9439185271377 0x15bc2e0840507ce) (w 0xeec388871b07d6 0xda41c949cf877a 0x26a4143439389fe 0xf9c34689cf0726)))) (q (q (q (w 0x234c4a787250a06 0x1c9c38e87130c22 0xb821c9c7190e2a 0x188a281c723075e) (w 0x26ac4de46118a96 0x1c543918727075e 0x2692311c3e7122a 0x20444cf865309e2)) (q (w 0xb5439187110e36 0x1c9c24c80290e42 0xf3c2938725072a 0x188c392899d0502) (w 0x140c1f383eb07d2 0x2652281c3af0e2a 0x1c4c25582870712 0x23f428846238e3a))) (q (q (w 0x102419384c908a6 0x210432b88671002 0x24ce1c489328ca7 0x1c74389862312ea) (w 0x253e0e188be8c47 0x1c641c986230a05 0x140e25589b08727 0xc4c18885c10531)) (q (w 0x188e1de84050ade 0x1024196832909a9 0xf44184839289ab 0x1c3c3f9884a92eb) (w 0x3b434680f901ee 0x148c112850a932b 0x267635880f30e1e 0x25d424c827d09a6))))) (q (q (q (q (w 0x219c2068811132a 0xb84287832f1082 0xfac40e450f8e4e 0x25d4156850f103b) (w 0x1c4438d8811132a 0x2672287c7270da2 0x134c1c984a104fa 0x25d425089c892eb)) (q (w 0x14ac2d787230612 0x249c33349758e42 0x249e076840d0662 0xa744cec4630891) (w 0x1c7c20989ac933f 0x193c3918393133e 0x134c23e84210caa 0xb541e883090e26))) (q (q (w 0x272c19485b70c42 0xef41dd892712ea 0xf44388871b11a6 0x1c9c42088670a1e) (w 0x194e25086528c43 0x1c8230bc4530c2d 0x219c310865309aa 0x1c9c388871b1082)) (q (w 0x90a26ac50f0e46 0x1b4c358462183f2 0x1c8416a86228ca7 0x1c4438d84a112f6) (w 0x26841db83e907d6 0x210432a85d50c9e 0x143c39184d50e4e 0x199c07d85b08da7)))) (q (q (q (w 0x3b420783270662 0x108438f899f0726 0xc2438984a112f6 0x210443384d307a2) (w 0x25c22d8c5270e4e 0xa2c05d86d10e22 0xd741cf839d0522 0x200432785b10e2e)) (q (w 0x195c32a83c30b5e 0x1c4438d88410a56 0x1a341f483eb07ce 0x1b4c287872309aa) (w 0x143e14e844889ab 0x115438f85b18836 0x234439084bb08a6 0x273419786591396))) (q (q (w 0x194435846d38932 0x1c7c22a84c10342 0x1c8432c88d10836 0x2104433840d1396) (w 0x9ec4bb8723065e 0x272c4ca87210726 0xf4418487131022 0x234c39186d3065e)) (q (w 0x1b4e39384d50e4a 0xd92493c2d50e41 0x9cc35880cf0bb6 0x1c6c4a289cb0652) (w 0x106c4cf45db8e22 0x25d611288be92e3 0xeec2ed84a10e41 0x13224bdc3bd076e))))))) (q (q (q (q (q (q (w 0x1ac24d2c2bf0576 0x3b41c989711302 0x16bc43389c907a2 0x1c94184852b1082) (w 0xedc1dd85db0e42 0x234c369897b077a 0x132a2edc72709aa 0xa2369c4cd058a)) (q (w 0xa64188497b92e2 0x176c17042998626 0xdd425582869303 0xc5a1bac71d0e26) (w 0x267c38f8435138e 0x17641bd83750a22 0x22c208832d0652 0x175443384810812))) (q (q (w 0x21044a188010c9e 0xb544a286570caa 0x1c6c24c84a10e42 0x1c921bac3950e22) (w 0x194a21ac4d50bfe 0x199c36989ab8386 0x250c43384090662 0x1c8c1ba84351082)) (q (w 0x1c9c26a85db1302 0x114c4d584d0886b 0x1764333837b0a22 0xc9c19683290662) (w 0x200443384090116 0x251432b88411286 0xe541ba84350e42 0x135439387110e36)))) (q (q (q (w 0xdd64c087230bb6 0xe8421f80230a71 0x16ec44c86030832 0x182443384090652) (w 0xd7c32b8841110a 0x1066147830b06ae 0xc5a05ec9810179 0x10d614883a1003a)) (q (w 0x1024196832912aa 0x210444285d510ce 0x2f439082d50cae 0x1c5c18586d10e36) (w 0x1c7a05ec5db06ea 0xab44bb84190836 0x1c4c23e85ff04f6 0xc2436887110e36))) (q (q (w 0x14e220cc72507a2 0xcb41948899086a 0x22142ea88670812 0x1c8416a86571082) (w 0xd7c1ab80bd0832 0x1c6c1ba87170616 0x176c26a86d10e22 0xc2e4018720817b)) (q (w 0x1c7c311829d05aa 0x234425d845308aa 0x26ec42086590baa 0x15bc2e08405076e) (w 0xfac388871b077a 0x1ac21bac49907d2 0xc441498549019e 0xb5442085d50c46))))) (q (q (q (q (w 0xdd439184a10e42 0x2ec20283b70da2 0xfac388871b077a 0x106c248437587d2) (w 0xf9c1ba85268833 0x1c9c26a872511a6 0xf9c06f4375817a 0x1c842d880288bb7)) (q (w 0x15bc2e0829905aa 0x126425d845308b2 0x1c7c1ca87110e36 0x9ec3c187f48053) (w 0x106c2488977059a 0xa414c89270612 0x1c9c38e87130e3e 0x1c8c197839507a2))) (q (q (w 0x1c4438d856f0b82 0xa427a880e8053 0xe4c15682730c76 0x20042ea88d1132a) (w 0x195c42086591022 0xc24388871b0e46 0xfa41f583d10e4e 0xdd426a8725017a)) (q (w 0xda61b484e68053 0x1204208899f1365 0x12644bd872105aa 0xf9c32a864f0a4e) (w 0x2f401484d50e4a 0xda627f83688727 0x205222cc4f50a21 0xab4139863b09ea)))) (q (q (q (w 0x12ac20e8369050e 0x1c6c38e87130942 0xfa41f587250e22 0x1c9c01483930a4e) (w 0xdd426a80bd07ce 0xe741e987f48053 0x105c382830a8727 0x16ec30187250e3e)) (q (w 0x114c14787110e36 0xa2c139863b08b2 0x20042ea83930512 0x1c6c32b8841110a) (w 0xc2e1f483eb0e22 0x16ec15689af130d 0x120420884170c06 0x1264250872105aa))) (q (q (w 0xfac18487110e36 0x1c8c38f872507d2 0xdd401487170616 0x200439384d5017a) (w 0x149c32a864f0cae 0xe72185c0bd07ce 0xa3c32b888507aa 0x2f401487170616)) (q (w 0x1404274402986ea 0xcb419485b2817b 0xbd417883108617 0xc5400e854886eb) (w 0x16dc2f983ec89ab 0xba618082e887db 0x1c9c46989091029 0x17ce1aa84e68b63)))))) (q (q (q (q (q (w 0x17fe25182df0921 0x16c216dc2db0621 0x16c6014871907fa 0xa6614c85bf0ae9) (w 0x127625d82f90939 0xbc424045bf88aa 0x12b4329462385f2 0xb8439189430a4e)) (q (w 0xfd434645b18b62 0x16c401487190c77 0x194e2a586148b63 0x1c62382c4a10a45) (w 0xa42d888d307fa 0x16c61fa80de8053 0x1e0e000856301ad 0x12441efc3df0a4d))) (q (q (w 0x25ee1668312924f 0x112a4c0c1dd0485 0xf924c3c451057e 0xc9c2644995859a) (w 0x12842c189009357 0x106417f89768b07 0x138c29149ad8836 0xb0c1638856935f)) (q (w 0x14040f284e88587 0x114c224871e9367 0x12ec2088289051e 0xcae195862306ea) (w 0x188e173800b06e1 0x9124ddc28f0739 0x118c20f49bd82ce 0x271e250885712ee)))) (q (q (q (w 0x12ea4e4c62b1029 0x152c31f49cb922a 0xb6c2e38898939b 0x15462a888408b8f) (w 0x184c22e49cf865e 0x112401a814693a3 0x7dc0fa49d38896 0x253c1a749d58426)) (q (w 0x253e26584c902a6 0x275e1b0809b0745 0xc2a4ecc46d050d 0x275c1ce831106b2) (w 0xa1a185c28f086a 0x11221e2c3c50782 0x119c287443588ce 0x112415e89588a1f))) (q (q (w 0xf341e58286857b 0xc5c1d889c093b7 0xcb414789d70616 0xc0c3fb430b8652) (w 0x12a429347f78712 0x141c11888be9383 0x277e229851d13bb 0x103c1be83b5093a)) (q (w 0x2786388871b081a 0x278e079822f0e1d 0xff438b89c113c2 0x196442088d110ce) (w 0x270c391832f08fa 0x179429349e58052 0x1c4c1e683cb13cf 0x27941e6c0290e3a))))) (q (q (q (q (w 0x1c3a4f2c7190d62 0x54c12988bf0382 0x27924f4c6d30342 0xa24f2c7190c76) (w 0x27a44ac49eb93c6 0x22fc44484ad07fa 0x25a4417850713a6 0xc42444c71308c2)) (q (w 0xa3c1e185d50616 0x13c426c8355132a 0xa3c21c84530a3a 0xc2e36887110e36) (w 0xc2c4cac3fd0e2d 0x236430488410052 0xc2e38f84130cae 0x169c01483091112))) (q (q (w 0x12c429348899022 0x12ec19589d093db 0x1c6c38b83b5122a 0x1754313850d0e22) (w 0x10cc32a864f1082 0x103c206837d0052 0x10844448723065e 0x1c9438c86b10e26)) (q (w 0x279439088110bee 0xa44f1871907fa 0x1ac4392830b0d62 0xc2e38c89e50e42) (w 0xaf2195c9ed050d 0x103a444c46107fa 0x205c19783af13d6 0xc2438988890e46)))) (q (q (q (w 0x151c2be48898052 0x131c1d080230262 0x1c44147843f13ae 0x26541e184130da2) (w 0x1c7c42086570c12 0x1c9418583af1112 0x1c4c21086b10e32 0x1c6431d89e50e42)) (q (w 0x18ee28385248617 0x172a444c57b0265 0xc5416d80550a92 0x136216dc28f13ae) (w 0x16ca2e5c65711b2 0x84a1b0c35906c2 0x13541d1499583d2 0x251c3918291065e))) (q (q (w 0x137c278808912d2 0x1b44219841509b2 0x16ec30180bb06ba 0xb3e388871b059e) (w 0x18d24a3c82f117d 0x5ec2088495059a 0x54c18188bf12ee 0xf9c42b84f10a0e)) (q (w 0x270c23089690996 0xd741e887130942 0x147420a899293cb 0x12742dd84530c06) (w 0x278420383930516 0xf9c1f583e91382 0x10cc23e87110e36 0x2794391832f06ba))))))))) (q (q (q (q (q (q (q (q (w 0xec416743938612 0xe4c4dc83db076a 0x17541e185f111b2 0x210432b85f70c4e) (w 0xc2c014835d1022 0x27a2167c47d0e4a 0x1c3c07a840d10d2 0x22fc1a581c10cce)) (q (w 0x54c1938303129e 0x132c26483e70a0e 0x12844e1846112d2 0x149a1c9c0290612) (w 0xa744f3449d894e 0x22fc234814f089e 0x246c4e085250a0e 0x246e38e871307ce))) (q (q (w 0x17dc20689e30d61 0x1c8c48d832f1022 0xa416787170726 0x11bc0a984ca859f) (w 0x22fa48dc4a10727 0x24040bd894f8a0e 0x124c17e82ff099a 0x128448d849112ee)) (q (w 0x277c25d49018e26 0xa24c9c4990952 0x9ec4bb49b993ba 0x25da23bc41f08ee) (w 0x26e434689c107f2 0x1c8c19789930e26 0xc241e8841f1202 0xb3c18588110c4e)))) (q (q (q (w 0x24f423b49b98052 0xcbc4c989b90a3a 0x204431389010e46 0xc2438982cf083e) (w 0xb3e18583d10052 0xb841ae82b10a7d 0x12ec24c89a1128a 0x1184391832f0fea)) (q (w 0xa436887110866 0x2044313845305aa 0x1c8442085f10baa 0x11de392830b059e) (w 0x120429fc4991341 0x1ac4068815c9203 0x25141b185470b02 0x10e424382931202))) (q (q (w 0x193c23b871f0826 0x1c4432b86550c12 0x1c8416a87250da2 0xd8e229830b059e) (w 0x274223bc4ad128d 0xcbc3fa84bb0566 0x1c6c24c84770e46 0x11de219850d0e22)) (q (w 0xfac28e85071342 0x104c480494787d2 0x175432789470e3e 0x204442086550c4e) (w 0xb5438984210e4a 0xa418582cf0e42 0x11dc4e2490186c6 0x1c5c287828705da))))) (q (q (q (q (w 0x189c2ea835d06b6 0x1c744088841128a 0xb5438984210e4a 0x240418582cf0e42) (w 0xd8c28e85070a0a 0x8f443b435b8052 0x147427884db03a2 0x2364327848702b2)) (q (w 0x1c7c20986570caa 0x1c94014836306b6 0xc2c167872105aa 0xb3e1f389c0847b) (w 0xb8425d83e7121d 0x20443918627065e 0xebc229851908c2 0xf321adc029047a))) (q (q (w 0x8f41d782e107ce 0x215c3fb89c286c7 0x1c7438983630e46 0x133a1b1c35b047a) (w 0xf9c4e143cd864e 0xaf41d3844888ef 0x1c4c1ad83630842 0x26ea15ec23d0612)) (q (w 0xf2438b435b86ba 0x1c7c42083c306b6 0x1c9418583af057a 0xd6a11ec23d0052) (w 0x236432b42bd8cb6 0xd6e19384cc8617 0x13ba1b1c82f13a5 0x129c291450f86de)))) (q (q (q (w 0x21de25485228cb7 0x22444b64901917e 0x251e0e184d0921f 0xa1a488c9110975) (w 0x26d439149938606 0xa427c83af05c2 0x1c7438989db047a 0x8f427c89670052)) (q (w 0x189c48849b58052 0x114c19788111223 0x8f44da84f90a3a 0x12b429149b98052) (w 0x10742f989449387 0x1c8c23087130e42 0x26d427c851d1372 0x25b22f9c029047a))) (q (q (w 0xdac44882870956 0x27142f98718938b 0x11b4382841d09ce 0x1c4c4dc872308c2) (w 0x26d427c851d0e3a 0x13e44b38029047a 0x151a014c029047a 0x7dc120423d810a)) (q (w 0x171413582968be7 0x94042854905b2 0x9ae1cf839d07b6 0x163a16cc17d02e5) (w 0x24a22c7c1ab0ada 0x12422e2c27d0a0a 0x13dc26c4929883e 0x26e62828286936b)))))) (q (q (q (q (q (w 0x3624c8c22f1321 0x141c29149c581ee 0xd8e111836293a3 0xe7c1ce8025052d) (w 0x9ae1ae826a93bb 0x24a616684331251 0xfea322c6450815 0xcd440d49df84fa)) (q (w 0x279605180ea93c7 0xd74135892907b5 0x9ae2f685df08fa 0x1c6c40889e31221) (w 0x147422986d10e22 0x17b61d783b1076a 0xa1a47ac33f11e9 0x244625082c31266))) (q (q (w 0xf3a494c7ff0c01 0xd8a140c27b0502 0x25f438543cf88c2 0x744068870d03d6) (w 0x7140df89748e1b 0x1c3c07886670ca2 0x841d1465181e6 0x2ec384854901d2)) (q (w 0xf0c2068335019e 0xed41d885f70ad2 0x1c6c4a188111082 0x1c8c1ae86d10e22) (w 0x9ac2fb46678e2e 0x6844c8426b8816 0x17dc2068327099a 0x234c25088110b4e)))) (q (q (q (w 0x1b4438884a104d6 0x9ae38b87250052 0xb4c499c5bb0c79 0x17c431883db136a) (w 0x1c7c20988410caa 0x234c1da83b1079e 0x1c842108943076e 0x1c941ae866704d6)) (q (w 0x1c5c388871b0e26 0xffc38c86b10802 0x2402135c0290e2a 0x234c27c893d0452) (w 0x1c542008943075e 0x17b21e7c26b0052 0x1c8c4a188d309f2 0xa438a84010e2e))) (q (q (w 0x12844b545ed84d6 0x744438897c8ccf 0x88c27486570e16 0x250c1d78969083a) (w 0x1c0220ec71309f2 0x102c300859b0e1a 0x17b41e7841d11a6 0x1ac4200871704d6)) (q (w 0xa438a83ff0e32 0x103a135c6b10ca2 0x10e21e7c4bb12be 0x534227441d856a) (w 0x24407b80dc8bdb 0x1c5420087168ca3 0x122429347018052 0x1124163882a8913))))) (q (q (q (q (w 0x1c364b9840e8e17 0x240644c857313b9 0x25ce4b384f109b9 0xe7419c8025134d) (w 0x17dc1e1840f073e 0x11dc39188111082 0xfac36887110e36 0x1c041ae826b07d2)) (q (w 0x24024bac7190e4a 0x17dc1e1840f0672 0x1c6c39188111082 0x51a4bec0290e22) (w 0x5340bf88bf042e 0x103c19384cf0992 0xa8c1ce88850bf2 0x1184224844b0512))) (q (q (w 0x112426185289323 0xa24159851109e2 0x177c400839d1202 0xc9c20785f70bf2) (w 0x1c9c21987110e36 0x22fa2efc7151322 0xa1c2938509095a 0x1c4c232846312ce)) (q (w 0x22fa4c8c3e70e3a 0x5fc14389670a12 0x1324225829b029a 0x1b944c88449099e) (w 0x1c74219897d0bbe 0xfac1f380290e2a 0x1c041ae826b07d2 0x25d421087190e4a)))) (q (q (q (w 0x21c2d945df8e26 0xe7426f8025051a 0x19541e18631073e 0x177c38f84131082) (w 0x1c4438d89750e42 0x9ac1f483eb0da2 0x1c64392870106ba 0xb3c4a78966810f)) (q (w 0x204431389ca8bbf 0x114c13583e70e46 0x177c210836308c2 0xd8e13587130462) (w 0x20442fb862713c1 0x11f416784770e46 0x18c44da42cf84d6 0xb3c39084130caa))) (q (q (w 0x16ec31e83630e3e 0x10141db88d3076a 0xe541ae8087075e 0x1c641f583e90e02) (w 0x1c9413587110e36 0xb3e14d8434810f 0xa438a83ff010d 0xd8e27c8966810f)) (q (w 0x248a21ac3431361 0x11de14384ab12da 0x25f22efc2ad1035 0x9ac1f483eb07aa) (w 0xa438a84010e2e 0x22fc14d85ec8e03 0x259c27f8501050e 0x1c4c26484cf095a))))))) (q (q (q (q (q (q (w 0x1c4c21a89910e3a 0x1c044d483e70e3a 0x1c5413580870866 0x25fc39344358052) (w 0x11da380c4f109f2 0x259c27f87010bbe 0x2104433840f064e 0x1c6c38e8713086a)) (q (w 0x21c1f386d10e22 0x1c6413583e907d6 0xd8c20088d2886b 0x1c5421a826b010e) (w 0x12e412940878052 0x20042d3840f0a2e 0x210432b881110ce 0x1c541ff808686c7))) (q (q (w 0x5f412240298052 0x130221ac4b3010f 0xcf449a847792be 0x177e1ae839e8973) (w 0xe72368c09501b9 0x3b42ed470186ba 0xa6014826b0d1a 0x263a135c84d0485)) (q (w 0x1c66264868d895a 0x149c29284ab1371 0x1c6e38e871308da 0x1c7e29181c1129d) (w 0x1c64237868d099a 0x14bc39385370e1e 0xa1a38cc5330e46 0x1c6c1818523071a)))) (q (q (q (w 0x1c7438982c50986 0x132c4a6871e8e27 0x1c3c38c87130d1a 0x1c8c29787270a6e) (w 0x7044c7468d8a66 0x1c6628085248e27 0x81a38dc5010a45 0xc1c264471d8b36)) (q (w 0x1a34014471f850e 0x1a360bf85228053 0x1032390c1fd0a45 0x106c24b47238c02) (w 0x1c9e06685488e4b 0x22b2469c0cf0a8d 0x79412448ad8692 0x25360b68244926b))) (q (q (w 0x1ce4008800d0dad 0x9140688728929f 0x253e003894e92bf 0xe061c5838109cd) (w 0x66a1c5c0610339 0x52c0cf49758362 0x34439a490b9216 0x20324bfc72912fb)) (q (w 0x14ec0cf4897912e 0x6f40ce453b833a 0x264609d844a931f 0xb9a27ac9cd09e9) (w 0x125c4d3c4930602 0x24ce49984589353 0x1aca4a7c739129d 0x6fc12b49b181e6))))) (q (q (q (q (w 0x272e29b88409373 0x52a4e6c17f0a4d 0x213428749e182a2 0x13a24f3c72f0dae) (w 0x65a27ec1e509fa 0x8ac4a749e98276 0xfd434349eb844a 0x27c624c848293df)) (q (w 0x12fa4f9c499097d 0x6c446549f5922a 0x154c0c549f78236 0x27ee17e834e93f3) (w 0x7c24fec08d021d 0x27fe27784e703f2 0x2806086810b033d 0x51a501c17d0995))) (q (q (w 0x2816224845102a2 0xb6624b82d90921 0x18aa503c2c7089d 0xc1c1fd4a0987ea) (w 0x1372505c5250a46 0x154c0c44a0d83aa 0x28462178522941f 0x148a509c1d50405)) (q (w 0xbc2284a1583f2 0x11842254a17805a 0x255e19389569433 0x136a503c29b140d) (w 0x11b42644a1b8826 0x1abc1ee8524943b 0x139c32d8267078a 0x13e4508838109f2)))) (q (q (q (w 0x10b443b86e08703 0xe0449e851d03ee 0x13a42738267011e 0xc0424b438189f2) (w 0x16433043018926 0x134339465b80a2 0xc52508c65b0d7a 0xccc2604a1f851e)) (q (w 0x14cc19783ce9443 0x288e02c856a879f 0x19b2512c0a3073d 0x124a513c6b701e2) (w 0x3cc5134a29894a 0x222a515c0ed0102 0xcbc1894a2d8146 0xaae29982aa945f))) (q (q (w 0xa3c4c2854d0ba1 0x5742a385808a9b 0x1a0c0dc87728b03 0x3400385f48ba3) (w 0x1c36d4a318fb2 0xc4a519c753001a 0x42c0cb45cf8b9e 0x4940068007021a)) (q (w 0x28ce0088a32946b 0x91251bc17b0489 0x4451a416582ca 0x1c00685c2946b) (w 0x28e636280110d8a 0x28ee291838d0a15 0x15dc51c4a3d8a4e 0x290600886de947f)))))) (q (q (q (q (q (w 0x1dac0af816b000e 0x345204a43848a 0x84a520c76b000e 0x1452522c13f015a) (w 0x82c11946458c8a 0xa9a119c14f03ee 0x106c2284a47930e 0x292e20d844a9493)) (q (w 0x65a526c4f903e5 0x2702527c153029e 0x114251dc4a91476 0x245c2854a518512) (w 0x294e25689f6922f 0x29560b184a90925 0x295e198833d0f4d 0x6000856301a9))) (q (q (w 0x132a06ac1f70425 0xb541884a598942 0x297616a831294b7 0xc5a52fc1fb01b1) (w 0x8b40034a618512 0x236426e4a63844e 0x299e147873094cb 0x1cea2f0c5e10bbd)) (q (w 0xc1c2594a698826 0x29b60b689a894d7 0x1492537c16d092d 0x672535c52314d6) (w 0xe2a538ca170286 0x1740854a738272 0x12543644a7580c2 0x62c189815905aa)))) (q (q (q (w 0x67253bc6b100a2 0x264a018c02b0062 0x149c42a8993871a 0x58c5144a7982fa) (w 0xae400c80389453 0x642ab85748033 0x9ec1a9401980e6 0x14dc3c2435186a2)) (q (w 0x5f40bf819686a7 0x17c03185c28aaf 0x29ee197840c80bf 0x29f60ce804302ed) (w 0x54c0a7811b149e 0x70c0e48a3894ff 0x2a0e02080ca9503 0xe24f7c9ef0d81))) (q (q (w 0x103c18a82b90036 0x149a00dc33100e6 0x132a01cc5231326 0x25ec53b407388c2) (w 0x18042fb8553114a 0x284407a8537081a 0x6c40e086b10d6e 0xd0c35e83270342)) (q (w 0xf9c369834b0cc2 0x149c4f784ad0a4e 0x1b1435d8039095a 0xc9c2a842b9895a) (w 0x11bc0a984ce92f7 0x27be1188a389327 0x8a44f74a7791ca 0x2a1e0f28242950b))))) (q (q (q (q (w 0xa1a544c2d50d81 0x6843ff4a8b8696 0x2a360ad84828fff 0x1964547c86b0fe9) (w 0x14b42538419059a 0x129c20c4a918d9e 0x3843434a9385ba 0xd3420d86fd070e)) (q (w 0x1aec14d8a93050e 0xb9a1c3c41b0d8a 0x1af414483d11522 0xff43604a91870e) (w 0x119415386cb1522 0x5cc09d844b130e 0x11c1c3841b1472 0x2a4e4d685269523))) (q (q (w 0x274c15f82a707fa 0x7b4548811b02c6 0x106c35d800503ce 0x2a4a0f3c48d070e) (w 0x2a4635d8387091a 0xd36143836b0699 0x170c1508a9105be 0x106c36286bb03ce)) (q (w 0x55c4ac41e7808e 0x59c15282a11472 0x1aec0f381e5109a 0x79e02383870836) (w 0x2a46153800506e1 0x2a4e152836d0b85 0xb7e14382df1521 0xa844bb836f0b85)))) (q (q (q (w 0xe1454982df04f6 0x123402381e709de 0xe1c20d86c50d76 0xdbc17285c283cf) (w 0x53c51c42df8c46 0x13bc0fc84a90c47 0xa844c382df09ce 0x124c1c3827d053a)) (q (w 0xb7e20d81e70602 0x1b140f38301069a 0xa9a1a6c41b0d76 0xd34173800306d2) (w 0x79c18082df050e 0xe1c20d86c50d76 0x179420d836883cf 0x79c20c86c50d76))) (q (q (w 0x12840ab847a85bf 0x106c35d82df12b2 0xb7e0f38419070e 0x62450881a100f5) (w 0x133c365434d831e 0x198432d83150666 0x78405e465b80f6 0x53451c89d3017b)) (q (w 0xd342c585d50cb6 0xa2447b816f0d62 0x56420c817d0d7a 0xafc15d81e7092e) (w 0x261c09383870582 0xf92160c41b05be 0xd361b784e70a3e 0x10640be85010c45)))))))) (q (q (q (q (q (q (q (w 0xd34357841b092e 0xa844c382c10b86 0x106416f827d053a 0xe020f3c41b03ce) (w 0x79e0f382a18836 0x5a450280bd1471 0x11440a8800302de 0x5a60f388030836)) (q (w 0x7942e1814302e5 0x140427384e9011e 0x5440be8a390583 0x79c401841b08a2) (w 0x47c16042df82d2 0x5a40f3841b08a2 0xd3632685c28583 0xd3400281ed1409))) (q (q (w 0x26841ed434d88a2 0x1b2c29688410be2 0xd5416f8419059a 0x1b0427484f90d9e) (w 0x58c1a684ef06de 0xb0451c816702d2 0x200c20d845102a2 0xae4266438783ce)) (q (w 0x201c31388fe8c47 0x1ec33081a70312 0xb1416485c3142e 0x1b2c23d83870a5a) (w 0x13a427c86cf0c46 0x58c0b386b1069a 0xb7c1608a3902f6 0x49c229815902d2)))) (q (q (q (w 0x200c20d845102a2 0x7dc274416983ce 0x5442548a390a02 0x124c0f3880308a2) (w 0x28e20b4c41b02d2 0x14a20d3c1bf02aa 0x208432c41e78bde 0xb1423d42c18826)) (q (w 0xd36021819685bf 0x213a1c3c3b70d7d 0xd340ce464d82de 0xc4c4b786c8869b) (w 0x284419888490316 0x196e35886610d7a 0x20860e381c11471 0x672427c1690d99))) (q (q (w 0x192a47fc15502a2 0x1f44531800d0022 0x90a4b7c22d044e 0x4ec51a41e383c6) (w 0x27f24bbc42b0cba 0x27f6121824502d6 0x298e07980f50cc1 0x27d631383e713e9)) (q (w 0x2a460e381c1129d 0x2a4e0df81c5129d 0xa1a54ac09301c5 0x9a421045098a12) (w 0x27ae10d89ea8843 0xfba513ca63144d 0x4437043ef89fe 0xd0e1a18a1c8dc3))))) (q (q (q (q (w 0x25d2529c12114a5 0x14cc53d4a9782c6 0x28ee08f8a3a94f7 0x17122ecc25f0bb1) (w 0x4142c045c5850a 0x79e09081e68b03 0xb82413c52d104d 0x9d44e342e18a66)) (q (w 0x1c36297870c938f 0xb9a4cbc531132d 0x2a662488493008e 0x27da370c1250dc1) (w 0x9ec4e349f78242 0x1c4e0dd8712938f 0xc522dfc52d0b7d 0x2a6e147833100a2))) (q (q (w 0x16a0ecc59303b1 0x28ca02dc5410ab6 0x4fc4ea45418ea6 0x28ce0dc82568ab7) (w 0x10ea182c305069d 0xcc434c4a9d8826 0x5f40bb4a9f8cbe 0x1b7a550c197069a)) (q (w 0x10f2551c00f0026 0x49c0ce4aa5851e 0xbf41734aa78092 0x2aae55084ca9553) (w 0xa0c556c42f1531 0x132a558c42b155f 0x45a559c42d085e 0x7840f68a4102c2)))) (q (q (q (w 0x261c23d4aa39546 0xcf432f4ab58896 0x12440238172956f 0x5ec0b94ab98926) (w 0x2aee4518419008e 0x170a22ec65308b9 0x1fc2329c06900ce 0x280255ec7e308aa)) (q (w 0x443204a018022 0x1f7455fc007001a 0x291e52384509583 0x15ea561c2d5090d) (w 0x188a098c1310ada 0x122c265456d895a 0x188e25684cc8af7 0xf9c562c4ad0a4d))) (q (q (w 0x2b261ae84d8958f 0x2b2e25689171385 0x442566c17d0481 0x10ac003800d0022) (w 0x2b460ee86e0959f 0x144a569c0110215 0x6f40cd4ad588aa 0x2b660f4823e95af)) (q (w 0x2b6e32e82a5089d 0x28f256ec13f033d 0x9c0984adf82fe 0x1af2013c43b1012) (w 0x7541024131851e 0x2b8e18584dc95c3 0x4400680070c95 0x1c08647d18fa2)))))) (q (q (q (q (q (w 0x10043ce4ae58022 0x1c3744ae787fa 0x2ba63d08011001a 0x2bae3d1812b0e61) (w 0x632576c0d10d39 0x136a2c2c4810b0a 0x7542098a8d0c32 0x2bbe23089d28c33)) (q (w 0x1f02578c553108d 0xd241434af38826 0x2bde28d852295eb 0x80a57cc51b0a49) (w 0x244e0958a8d1226 0x11b457c85ef0c71 0x340088007024a 0x89c11684ad085e))) (q (q (w 0x22fc389819695f3 0x34003810d0216 0x10bc2568011024a 0x244a389c22d044e) (w 0x1502489c1d50826 0x274c2e48913048e 0x43457c87130306 0x1c3e888a10bea)) (q (w 0x49400686e10022 0x1284256894f159e 0x874113842f0932 0xdec30945f5845a) (w 0x136c159845f05e6 0x10ec21f848709be 0x182c209815b1226 0x165431885990c36)))) (q (q (q (w 0x165609581d50406 0x15042ca88fb12dd 0x17244508a31048e 0x43c08685a504b2) (w 0x8744a7850d096a 0x89c1168125159e 0x91c43f8006848f 0x91e2fa822d044e)) (q (w 0x17d4123887f0019 0x42123c227045a 0x89c2fa824710fe 0x8740c18aef045a) (w 0x91e113822d159e 0x22fc0dd8ab31469 0x91e1168227048e 0x1b6a12cc14b0699))) (q (q (w 0x146c4e14599869a 0x17d412381c10996 0x17d62978550848f 0x3400880070c71) (w 0x1c4e29788188c27 0xc01681770335 0x244e068868690ff 0x344378496f8d22)) (q (w 0x2bee006801495f3 0x172244ec89d0315 0x1f340068011000e 0x2bf60958a128f9b) (w 0x2400780130c71 0x28c60088a3095ff 0x1f92507ca0f0a55 0x14aa580c7430256))))) (q (q (q (q (w 0x1b04297804d15e2 0x1f0c3a786770f92 0x2c0e06886c895e3 0x133a582c0d10d99) (w 0x16418b4b07868e 0x81a585c28f1613 0x13c44754b0d8146 0x182428982030876)) (q (w 0x20ea475c80110e2 0x10a42ba416782ce 0x2ac057810c961f 0x2c4e28388ae9623) (w 0x1472506c35d1419 0x1dc258ac431085a 0x1f7a3f9c91f0fe6 0x634423873d0256))) (q (q (w 0x82e1058196923f 0x2c5e114823115d1 0x1f258cc1410aad 0x17bc34d4b1b82fe) (w 0x67258ec77d0f62 0x13435f41398272 0xcd42df840c963f 0x152c1dd83bd0176)) (q (w 0x234443388010a2e 0x16fe32c88410cae 0x145c28983bb09e9 0x6bc0da86ec89eb) (w 0x2c8e17284969643 0x4d2317c3bd0c5d 0x4d60c4818b003e 0x62622588ff1569)))) (q (q (q (w 0x1eb2592c16b0481 0x15e409a4b2781a2 0x115401341358a8a 0x15e60b7819a804f) (w 0x190c27a48f791ee 0x232602e88c889eb 0x66a594c61b0905 0x285c5234b2b80ce)) (q (w 0x2cbe034853a965b 0x2cc60db81b10dd9 0xdc6277838506e1 0x95a599c0490339) (w 0x29f44f44b3581f2 0x6cc0d686ec966f 0x6ce34d8b35044a 0x17ba59cc09f0a71))) (q (q (w 0x2cee25685270da6 0x103259ec1a10f09 0x234443384bf0a7e 0x94c29fc5ab0b5a) (w 0x2cf25a0c33d167f 0x2d163b28b438a6e 0x2a8409382390405 0x149c29584a10b36)) (q (w 0x100a5a3c7330e9a 0x4740a580c711aa 0x31c53f86ec818f 0x1b4c2508aa110fe) (w 0x2d1c1fa85ef119e 0x14dc3be87b11676 0x2d02063cb450eca 0x14dc06387b70352))))))) (q (q (q (q (q (q (w 0x31e3b280f70cea 0x36243fc3f5164d 0x21fc06f48d58122 0x31e35f874d018e) (w 0x278243fc6d31121 0x31c34d49e1805a 0x2c9e11c8596818f 0x66a1bdc37b09ed)) (q (w 0x12b43764b418092 0x1afc07980c6968b 0x29fa063c1b30eca 0x2d140d9c15714b2) (w 0x2d1e254896a968b 0x10ec21f82b308bd 0x2d26066853888bf 0x26459c4b4b8a8a))) (q (q (w 0x2d3604b82069673 0x1afa5a7c6d30071 0x141447a4b5181e6 0x136c1bd84de96a7) (w 0x63c00e81d286f7 0x1dec1018207046e 0x74a00ec6eb0f5e 0x2d5637587af0ef6)) (q (w 0x15d45aa823d0b2d 0x154c2cd801d0252 0x1c5c3b285370a56 0x1bac3a68733018e) (w 0x147200ec77b0f5e 0x17bc1fc846713b6 0x1df43d884f91296 0x14c2a340c78f66)))) (q (q (q (w 0x2d5604781f0847b 0x44e08985a10499 0x93612786eb0f5e 0x1284266401d803a) (w 0x2d5e20d8a468b43 0x2d6610b82210dd9 0x15be2b785e9077d 0x2d6e0bd817f0929)) (q (w 0x133426784af13b1 0x27661a48a8a895f 0x114c42c4a8b895e 0x2d7e56586ec96bb) (w 0x79a0d9c1b70365 0x132c36984531256 0x68410a86ed168a 0x169c32182530d36))) (q (q (w 0x14dc3be81b31022 0x137a0d9c7bb003a 0x6cc3db492b8826 0x79c34d41b38eca) (w 0x2d1426586d30a36 0x1df410b8b591662 0x2d3c2d04b31803a 0x2d860938aa0968b)) (q (w 0x6ce0d98b310f6d 0x72598c3e71285 0x14dc27a4b63842a 0x1ecc22a85be89eb) (w 0x14dc37587af0ef6 0x1bb22dfc7bb08fa 0x65c0b18b63043e 0x745a185bf0282))))) (q (q (q (q (w 0x219605488648b7f 0x148c2718213148a 0xd345508ab50842 0x291600e8a7f0282) (w 0x13d43048413004d 0x1ecc22a88110cae 0x740ff86eb0f5e 0x2912013c7bb0a6e)) (q (w 0x16fc3da80271686 0x1c5c0d984b50eca 0x14dc408884a804f 0x94c197853e89eb) (w 0x65c19081a10f36 0x2d1c20f81411172 0x12a40b18493092a 0x16fe00e853716b2))) (q (q (w 0x13e445088550415 0x149c1f385508417 0x8dc2418499096e 0x94c2a5863f06f6) (w 0x19542d3864f0c62 0x82c3dc84131022 0x2cf428686eb0f5e 0x1d3429b801d16b2)) (q (w 0x82e3da87b30cba 0x10844688b5d0981 0x19d44b585ab067a 0x684590817f04a6) (w 0x14a211bc01d0a6e 0x21644c3851b163a 0x8dc550896b0842 0x85c5ac820b0282)))) (q (q (q (w 0x6cc01385bf003a 0x2962013c7650e2e 0x12843d88b4311ba 0x54c55d8b5e8367) (w 0x6cc5a284a10e42 0x60c3be87b10942 0x82e0ab88608367 0x6cc3db86f31079)) (q (w 0x6ce01387650a6e 0x7211bc1a509e9 0x19d21bdc6ed043e 0x6840e18847163e) (w 0x1ec408d84ad1196 0x12de3a6852b0aa6 0xdee00e80bd06f5 0xbcc24fc611093d))) (q (q (w 0x104c2d5ca8d090e 0x12d425b837b0f72 0x1ecc0ad86eb0f5e 0x14dc3a686550c9e) (w 0x1edc0d2884a86f7 0x14dc32e881106f6 0x4d21bdc7b50f76 0x1bac3d7852b0aa6)) (q (w 0x56c29b801d03fe 0x133a09ac4330e9a 0x149a25bc4630696 0x1ec434d85ef0a06) (w 0x2a52281c4b70efa 0x3dc3d8877d0bde 0x184607b80de8b7f 0x79c07183910a15)))))) (q (q (q (q (w 0x3dc2df86ed095a 0x1084306869b0bde 0x68c33a84b70a06 0x1df43d881350342) (w 0x4d61bd87b5003a 0x6cc09a82370f6d 0x4d601387650f76 0x5cc34d817b1675)) (q (w 0x107c47d8491008e 0x12843be87b10cce 0x270c5ac41b38306 0x193c2d5423789f2) (w 0x8dc3dc84130caa 0x12d400e86eb0f5e 0x6cc3da874d02b6 0x10320d9c5370f66))) (q (q (w 0x68429383e71252 0x128442b8a59064e 0x8de0d984610a6e 0x26944ac8b5303cd) (w 0x112437684ad1312 0x1a6c0638421127e 0x10cc2308217046e 0x743be87b10366)) (q (w 0x1edc0d28352818f 0x9c3b28135018e 0x19543278486804f 0x9a09ac413018f) (w 0x2d22013c76516a2 0x1640c7856b0046 0x117a0d9c65910fa 0x132a0f3c54b0c2a)))) (q (q (q (w 0x7b4287423782ae 0xe4616a890c86f7 0x28920edc59303b5 0x13c4f2445f87aa) (w 0x143e1ae84dc8a07 0x84a2c9c8d30ae9 0x44003800d0216 0x1cc22d5cad1024a)) (q (w 0x185619885bf87fe 0xe8a31fc6690e6a 0xa2333c25b04be 0x1240938187033a) (w 0x2240ed46f38342 0xffc33b41db820e 0xc9238bc04d1422 0x27e429547b58512))) (q (q (w 0x23760da813890c3 0x243605180591115 0xa2c1da832d12a5 0x1342bb870e8517) (w 0x8a41188a2d1482 0x1a40cf49298e56 0x254e5118698927f 0x295c339832f0d01)) (q (w 0x29161cc831493f3 0x210440c856b0baa 0x2aee1db87ee94af 0x56402681a310c1) (w 0x2c7e027856a963b 0x2c8623781c9099d 0xb45868e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2435231445201759387654),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,45195780318025012126024906445628252174),(13,58492806812863093263752837735553048590),(14,117660227911766),(19,117660630597718),(20,1425454),(24,96768768532615),(28,1062974870412394690),(45,193138595101796551330933891078),(47,932325396946477086),(57,1121528814205984944),(67,15906332845),(93,15052993570294320398402),(94,133605830877365),(95,9187577559523492823249),(99,576519582752784426),(106,100617462005910),(128,80273610948643),(133,873790146729820294),(134,873792345753075846),(135,873796743799586950),(136,124804368777350),(137,6711410722),(138,873791246241448070),(139,873793445264703622),(140,873797843311214726),(146,107214464712872),(152,927798153926205470),(153,1324114368627269638),(154,4722884455657577725994),(156,792729753027199111),(163,819750800968704134),(164,126456052433063),(165,1035927981128999046),(174,163831125229611),(178,12550774923),(179,1094503914618151085),(180,133606435250206),(185,837765199746654346),(186,1053937981860438154),(187,1053944578930204810),(188,1053944579064422538),(196,74962256293718159898493070),(211,8597052032044659515422),(217,64636307639085277393803101341980295199),(233,30225580726326077035921414),(236,19949416089176351397003270),(237,513446645296685062),(241,12550840467),(243,886401340035455313957731221538),(248,837769598330101906),(249,1089971177462849682),(250,1089973376486105234),(261,127008761110697),(281,136352328212647),(283,132506990280873),(286,122406174417886809864421391),(291,16712081601),(294,14362878038),(300,69519950035413760782459014),(309,1094481374629412998),(313,14794739153262386675778),(320,136354006221005),(325,4722758339472834953238),(331,12027736546106405347334),(332,6774577377613990829852274626986018),(336,136905507037415),(339,963883583378350214),(340,1035941177416278150),(341,1657386792527921231),(348,132505178316830),(350,38689869442725882091987023),(352,4722884455657577693222),(353,132506923507913),(359,1121523315976560841),(363,1486237360290627659),(364,8670987639222433071242),(365,31243321878943707634555287773012210295862385197087),(367,1117024664621293736),(368,62128581705807),(371,981897982156300426),(372,1067481768373346442),(373,1053962173263995018),(384,129207784546474),(386,1067468024477974672),(389,3039360),(405,8412706206091232952493),(416,8412670175645416308881),(417,1121528814205788361),(422,96768768655499),(424,131955422773392),(425,4362469408),(429,132506990280785),(432,2332724718724998253256492586385414),(433,4722911480552870125600),(434,12470512451469814947858),(435,12470512453668838203410),(436,133605831139541),(440,8966135553199758000274),(441,1103514963975757970),(442,1504253408134668358),(445,1094498968963309715),(448,136905507037410),(450,133605831123122),(451,117655865073694),(453,792729752825897095),(456,109411771653779054783848495),(457,136905372827817),(481,3514711),(482,9187505488733838868674),(486,132506721845329),(487,4169450606598625550368),(495,15839486155),(502,30226576990133590396829762),(503,133606502260949),(522,194620672491619),(523,194621209362531),(524,1094504467595583690),(526,13208332681419164295238),(527,16242229475),(528,16242262243),(538,1080994218401956027),(546,136355079839911),(556,931043344366741608341088960596),(557,1621357445551800392),(558,4427691511732970782754),(559,103366589081324454855237663),(569,1121530462063894697),(570,1117024664621465768),(571,13023977838920633810992),(572,1117020816129196200),(573,1117024664621220008),(580,129207851778251),(590,15772385485),(591,504463088360718370),(599,616566985757421333402327842989),(601,1080994218401956012),(603,1085494517279621265),(604,38689795660251534928904209),(611,4722762847470307696671),(618,8296332496021207130562548075782162),(634,66524815949856),(635,204517216788564),(638,1121529913046163637),(641,86441406191729420733243409),(644,9039931528996330160309),(645,1117027414004367540),(647,13651113095329869389874),(661,3539072),(668,1751936541212688390),(669,8633913992245169733770),(670,1769950939722170374),(671,11843386218201611632672),(672,837768498281513018),(673,6711361570),(674,26039058466),(675,1823994135250616326),(676,1842008533760098310),(677,27448344610),(678,34155991790799201449361446),(679,38689795660247138023374880),(680,70374918848544),(681,3547439),(682,1860089453662822414),(683,130303873360038),(684,3350793),(685,73146875099735434166681735),(687,3514641),(692,3514655),(693,576478346570022926),(694,132502963724318),(695,297135835857889432578000748610),(696,1058448728514674830),(697,3187015),(698,27112800290),(699,12550791341),(700,1058442681200525451),(701,8892389116999019921579),(704,2435231451799701569542),(705,8966203116540420317386),(706,267427390867211961919565250574),(707,2548015),(708,2482304),(710,106114617548960),(711,4132521059414798778384),(713,3689758678594166710278),(714,19940752691209069401735408180678549551),(715,70372435574806),(716,56221544654215406439940154),(717,3547447),(719,1531947),(720,132506923434160),(722,80273610948709),(725,68915671624575129729958038),(727,3547457),(728,14698152093),(729,247613398103517356855681761286),(730,3219829),(731,14647165200672710262850),(732,3285323),(733,14942313105852063088706),(734,13577380161132188786736),(735,120408737693750),(737,80273610948638),(738,1121528264047395029),(739,454634856505781752285016908601761049657410),(740,1035908187906162790),(741,576524531696156754),(742,3023183),(743,1562793056464879630),(744,8929021365024385925136),(745,2744448),(746,3514703),(748,282280555275775397087943393298),(749,10738704477),(751,12618090910408166268950),(752,316947410068982056475947171862),(754,8744815162209313816770),(758,1044962120431968425),(759,1026942224498704541),(760,3514715),(761,12550840490),(762,66526628151328),(766,3022976),(767,1085496717980950733),(771,3383655),(772,3449191),(773,3481959),(774,1085494518957400233),(776,14765236369),(777,1026919682631073948),(778,986388379388526609),(779,132505110683753),(780,287236849716500806075570118703),(781,3481963),(784,16443203765),(785,132505111232685),(786,1080944184179867760),(788,3088753),(789,1802357),(790,576504187979350030),(791,12987084355169583439904),(792,3416435),(793,1085497268072218825),(794,35063091961364546388115530),(796,85771705991302),(797,16711909557),(799,819734303059091510),(800,1116972981198831736),(802,4722911482202406191136),(803,38688873214956512337248288),(805,1053922586415644778),(806,1062978716488294539),(807,3416427),(808,120956816351377),(809,932341339932188702),(810,3408000),(811,3440768),(812,3473536),(813,6775072594737610544871108510089246),(814,15705358563),(818,136355885244595),(819,188022327369750),(837,102266595106962),(838,16376012973),(855,9003105606939157643476),(872,120960574554269),(873,132506990485680),(875,819735405792378934),(877,837749804301860922),(879,864771402066083904),(880,1026919683100868776),(881,1085489020191482032),(882,16175038669),(884,927821796849270862),(886,963869287847886934),(888,981864992377716826),(889,3288653839),(890,64080595611984007657504902),(892,16309256405),(894,133605831188693),(896,12618090910408166268998),(898,16376537323),(900,1012721393541574235948188950542),(901,74962256293719262833090758),(902,4464634540574997348384),(905,66526359715872),(907,648567827518971919),(908,16309256373),(909,16309387445),(910,238047958712342),(911,596757225045801650684908077250),(912,1933493),(913,1945625413942902816),(914,1094503917571096746),(915,15089733922307694649350),(961,3320711202731244797958),(962,70373106647072),(986,936862535503691847),(998,1035926881885814886),(1000,1053941280395296874),(1017,8855301942176215605295),(1018,1504264403250921542),(1019,1026942225639678146),(1020,126456320278619),(1021,126458468450406),(1022,136354073100408),(1023,1950155954020950048),(1024,3449209),(1025,1094503917638443206),(1026,1026940026482163906),(1027,3383599),(1028,13208413754460270772294),(1029,4722911482202137690144),(1030,1585315452715278367),(1031,13872496542763753201752),(1032,3383424),(1033,127558852821161),(1034,70376865300568),(1035,2891904),(1036,70374650413088),(1037,3689727158896883679266),(1038,3689767699539867222050),(1039,247616118740054349878963486737),(1040,1085473625149415454),(1041,131956025983035),(1042,3088512),(1043,544999334170386520),(1044,15839617219),(1045,74962256293719262832951494),(1046,1103503419372044444),(1047,136904701657257),(1048,299615645535732801426105581602),(1049,120957017759891),(1050,3547423),(1051,1360189895024697358),(1052,1094504467058352298),(1053,133603213631658),(1054,11806492730053185888288),(1055,16308986003),(1056,3506304),(1057,108205613165563492789141574),(1058,136347495653435),(1059,11142315338119512449038),(1060,91280762353385084899541006),(1061,1855549571292594208),(1062,8965991420966902775942),(1063,129208119345182),(1064,1085496714558021771),(1065,102266796662930),(1066,16375980203),(1067,132506923630800),(1068,1044962122311065775),(1069,559606930624056423382736355374),(1070,136905506832562),(1071,132506923581642),(1072,576487143736950798),(1073,1121530463808848073),(1074,7896030705301886910550),(1075,3514721),(1076,2892097),(1077,3481935),(1078,88521223184414),(1079,12886179969),(1080,3449143),(1081,105565599572026),(1082,119859653386330),(1083,16376488109),(1084,120959232483488),(1085,1040432131049119914),(1086,3481903),(1087,72846488521926424458182832),(1088,229),(1089,1876188),(1090,3449175),(1091,2810143),(1092,1765467132109578246),(1093,2029367045683685801998),(1094,576487143736918030),(1095,1040432131183337622),(1096,1026942225773822146),(1097,136345415245854),(1098,1117010367546597430),(1099,1544783056068943903),(1100,14315123807345938333762),(1101,12953542828),(1102,1589797059895312398),(1103,1058448728581857446),(1104,136905506963634),(1105,1094504467595583658),(1106,3383631),(1107,316940458302743363693362536465),(1108,16644055070),(1109,136905507012824),(1110,132504909906065),(1111,16644571265),(1112,1085494517078286505),(1113,136351656714294),(1114,132504104575136),(1115,1044962120432017583),(1116,1040432130981970062),(1117,15503745190),(1118,12550791307),(1119,810743601982406702),(1120,1053905541636317214),(1121,1089999759597133854),(1122,136354877939814),(1123,16309330130),(1124,842269899086766219),(1125,74962293209726508034556072),(1126,16644964481),(1127,132505715417264),(1128,3481969),(1129,14942272563556993196038),(1130,10738704531),(1131,11806492703663698739217),(1132,3449203),(1133,6494024117452704669832),(1134,788222853254332551),(1135,12550856851),(1136,12549775403),(1137,1855553423341846616),(1138,1532085),(1139,1400645325454360590),(1140,1531955),(1141,1042418960044743255793500348454),(1142,450396248902615046),(1143,11142315338119445266446),(1144,12550594707),(1145,9150422825756194070571),(1146,8892357580805304344770),(1147,1058470169058599051),(1148,121510733398094),(1149,132506923581610),(1150,1933429),(1151,128104850071694),(1152,465523227633248939804593254790408115388482),(1153,13651108582383788974135),(1154,1117027414004408500),(1155,14765433011),(1156,958557),(1157,8486322025257252274310),(1158,26297051409907301109465119),(1159,75264598451605360051028162),(1160,8892389114799325806786),(1161,10469728315),(1162,1802349),(1163,1117027414004564148),(1164,1693488158656634968),(1165,136905372819625),(1166,1080959577744744497),(1167,747786514375139103323181146126),(1168,12550815787),(1169,74962293209726508034818248),(1170,105565062168634),(1171,129758144512219),(1172,41376116054493991692398807754746355729),(1173,13651108587333000773682),(1174,1914089222441615402),(1175,911162558709718156508953706535),(1176,1094477526070509718),(1177,511805949951477851509452113648690531991618),(1178,133603213615274),(1179,16308986039),(1180,1526756559844163590),(1181,15772115083),(1182,136905573990569),(1183,932341341542989959),(1184,1094498968359362743),(1185,70374918914080),(1186,4722848418613416312911),(1187,8892393620597372199057),(1188,127007620407462),(1189,16712098012),(1190,15772115119),(1191,819754099772031030),(1192,1121528813870252208),(1193,62265435670790992851886102),(1194,247615514129579597174357114886),(1195,132502963167313),(1196,70126220951341723301773506),(1197,134702725243050),(1198,129207784562893),(1199,819748596777140255),(1200,1040455772629418119),(1201,14765629643),(1202,576509136654090262),(1203,1998941),(1204,1121530463808970968),(1205,16712098028),(1206,136905507045596),(1207,12483526747),(1208,8966203116541158547657),(1209,1666395090287476786),(1210,1085463729074946190),(1211,70730536080009972552138919),(1212,7302553858654636807934968194465862),(1213,114907555790880),(1214,981884778284761119),(1215,981886985562406943),(1216,12550856885),(1217,1932088225909227534),(1218,12322934004626561294410),(1219,127008761258150),(1220,1121528814205984976),(1221,12953321521),(1222,450396249506594822),(1223,1085463728604979342),(1224,1044962122311000233),(1225,136905372598441),(1226,842273746773524627),(1227,1544855626588028993),(1228,4132543606553617956898),(1229,252563344724350999822212415494),(1230,1085494518957547718),(1231,1085494518957662409),(1232,1933405),(1233,14462706768234112671750),(1234,132506990485703),(1235,71032730812578762820239498),(1236,8670987648019868237962),(1237,132506990739537),(1238,601710194387062244390360170690),(1239,133606502326451),(1240,100059920646177),(1241,133605830910133),(1242,112443752355270242096283730),(1243,129758144512205),(1244,106114483224721),(1245,12618036865563303231567),(1246,15772115117),(1247,1062974869808365725),(1248,15772385453),(1249,16376537261),(1250,10537304209),(1251,73148904475794366233428169),(1252,120954869981272),(1253,3506241),(1254,14765400237),(1255,576522880885055520),(1256,16712040629),(1257,8560329705972183711912),(1258,8929061901822569136274),(1259,12618090908207934595091),(1260,8892357580805304238225),(1261,1121521666105114818),(1262,846849518089030855946956030024),(1263,995415378108162204),(1264,1049465169229701263),(1265,34155844131274919848198178),(1266,10551929453568162258958),(1267,601707171482019217629267410998),(1268,1040428282691272873),(1269,12953419830),(1270,14765629613),(1271,136901278662686),(1272,1630433364417462314),(1273,13577871061738244931632),(1274,15200693639617622704176),(1275,9150670557827942441133),(1276,131955220938833),(1277,941365585442832528),(1278,873801143792361606),(1279,8966135548799832473746),(1280,4624869764775942602002249773301894),(1281,1085495065357689003),(1282,8523413684433464967302),(1283,1040450824827379878),(1284,14698127477),(1285,134155050057884),(1286,111829918476942290041921591),(1287,576487143736950822),(1288,113259361722383),(1289,1396179110363324454),(1290,15839174835),(1291,127008760782983),(1292,1121528813870399654),(1293,13651113095330943262770),(1294,1121528814205796553),(1295,12322888959833724805134),(1296,111225898279992691517685777),(1297,4722722293080878473238),(1298,12617969311018801094687),(1299,12886081569),(1300,1085496717980590253),(1301,7674710322557778927647),(1302,3209981194294905790478),(1303,1504264403250921486),(1304,8929251051358054056050),(1305,106114617442449),(1306,8412526042313250930856),(1307,12550807725),(1308,98967590600734),(1309,136355684114605),(1310,136355684122804),(1311,842272098110210078),(1312,864790096045736000),(1313,7084391996402578030656),(1314,100948589850123809736286222),(1315,8523413693231168536710),(1316,1094503917571063974),(1317,1094503917638443174),(1318,9187582030683701665938),(1319,11745444009),(1320,127008760971335),(1321,1117025214175502509),(1322,129207784300717),(1323,38688836321468362099253262),(1324,132506923630768),(1325,12322906976431257542726),(1326,12322906976431257542670),(1327,12148015261),(1328,1504311682250915854),(1329,9664208929),(1330,1896079222515580978),(1331,7600878270131204579382),(1332,8486321992267675230262),(1333,134156526633132),(1334,71032730812578761746538634),(1335,1058470170803527855),(1336,1040455770549117063),(1337,792729753027223687),(1338,7158124922353115865231),(1339,136901748424734),(1340,8412656659897859285163),(1341,1585329197416046624),(1342,70729023428980979902275750),(1343,128655344132265),(1344,1085466478122246174),(1345,7969898751338625532049),(1346,16711516190),(1347,16308986037),(1348,981843547941068830),(1349,616566985757421325704538464401),(1350,13355929156955920621615),(1351,1914091969341636678),(1352,8892199938323725557814),(1353,7121262966551994310710),(1354,120958427070621),(1355,1085496714558021774),(1356,8707921672962785788108),(1357,12322888959833657434129),(1358,13208386729564038815782),(1359,113260167823441),(1360,8744810635517526139046),(1361,4929100957977402469016370397888576),(1362,13208337187767973437478),(1363,96768767614991),(1364,981899631557959818),(1365,72846414752945283790135462),(1366,8671001163217602461900),(1367,1058471821681836238),(1368,129207985979598),(1369,16175112368),(1370,9150666051479267508390),(1371,85771571568721),(1372,8707921672960638042284),(1373,1117024656500138071),(1374,9150675058121249792105),(1375,9150611980242568675448),(1376,1116991675178483832),(1377,13355924648408021327914),(1378,16175038637),(1379,16174653533),(1380,13651113095330339184727),(1381,1117025764669554861),(1382,130304678707373),(1383,124806650757288),(1384,8412557571359201657000),(1385,564559297457987292910505246854),(1386,13872528070710125273191),(1387,1085463728873414798),(1388,102816619511955),(1389,8634121186418619629703),(1390,824254950485901447),(1391,1117025760575889581),(1392,1396179110363324438),(1393,576524531696025650),(1394,68915929865476964667949194),(1395,14429143118),(1396,927840490828922958),(1397,8486430115490425069607),(1398,119857236893727),(1399,75264524642109965081100456),(1400,614088989689614236995618734127),(1401,8486484121854260568154),(1402,72846193301957052722593937),(1403,16712040681),(1404,8043438017558255984671),(1405,564555065922452710034360025104),(1406,11437499296285878313007),(1407,1597596),(1408,9150620988537844391975),(1409,128649974734907),(1410,133048558116923),(1411,1085495067438088337),(1412,12322780866295170981919),(1413,100949106358957323512569887),(1414,1396163716931960863),(1415,27112939554),(1416,968380583989403786),(1417,134703060787329),(1418,16711983320),(1419,136903023493198),(1420,1067480117562171565),(1421,8744693534779314937998),(1422,6309362969698252349457),(1423,4722722284834474082321),(1424,1121528812326428817),(1425,1058470171944239243),(1426,102816284008587),(1427,70372704051222),(1428,1914089222441812010),(1429,932341891634380939),(1430,8523413693231168536719),(1431,70729798237268071574225031),(1432,121504625524768),(1433,96768768655375),(1434,12953452701),(1435,579425760714622238660811366566),(1436,14351864157160289329175),(1437,8892357570907484823709),(1438,97315369525280),(1439,4722875433612365660192),(1440,96768768688143),(1441,11878801440),(1442,1121528812259319953),(1443,136905507037357),(1444,14351864159359312584710),(1445,3689646084755191750662),(1446,170434436194342),(1447,8892393618398416224432),(1448,117653516066849),(1449,75264672261099652355055810),(1450,950361788171845811),(1451,73450914551752541345202310),(1453,129206173704365),(1456,8744810635517526138919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c5acc1af0335 0x2d7e030810e96bb 0x29925b1c6ef0f05 0x1e0a532c657072e) (w 0x4dc0ce47838116 0x345724b65836a 0x1bbc2a14ae5824a 0x143c3414b678f7a)) (q (w 0x15ac32a804d0c62 0xa442a84f109f2 0x2da611886e08a1f 0x2182287c1d10a1e) (w 0x2c743344b6b82b2 0x8a4014850f0146 0x2c7604880e08a1f 0x15425b6c94b03e6))) (q (q (w 0x5ec2b686cb067a 0x143c33082310dc2 0x9145b38b6d07ce 0x8d407680f71102) (w 0xffc34e450f8452 0x2dc64aa84dc96df 0x18c434f86890d52 0x2dce2b5865500a6)) (q (w 0x28c1cb84dd0e81 0x2dbc32a8b730c62 0xbb427c84f10052 0xffc0be852707f6) (w 0x1b3226ec8550a0a 0x1374359859714ca 0x1b8442a84f109f2 0x13760e88881048a)))) (q (q (q (w 0x1adc494c9290cd9 0xffc07680f70a1e 0x8c426e450f83a2 0x8a41da80ed0a1e) (w 0x143e1bc83ec89bb 0x2da2532c4f90d5d 0x2cc42934b698452 0x9144408b6902fa)) (q (w 0x2c545b44b3181da 0x137626e8b3096d3 0x2b3a598c5af11ad 0x13e44508b73927a) (w 0x137626e824296eb 0x13725bbc6790a85 0x14dc49444dd8446 0x21b407b81d101da))) (q (q (w 0x2de637282869253 0x88c4944b7b8bde 0x137626e824310de 0x912437c12b1119) (w 0x1340d1892996d6 0x14dc01480f70cea 0x29c29e856096d7 0x1afc5b5869a814f)) (q (w 0x100426e85618eca 0x1c5c07b869c89bb 0x3b43608735145a 0x2dae0518596945b) (w 0x207a19dc33b1035 0x22544a1881907d6 0x1cdc36a872d0cd2 0x22bc20080ed16d6))))) (q (q (q (q (w 0x2424205481f83a2 0x16b440088670a2a 0xedc46b8b7d8b52 0x207c35b86cf0cc2) (w 0x74451680ed01ee 0xffc01484dd115e 0x28b60e88b6a903f 0x207c34388af0d1e)) (q (w 0x2cc4295481f89ba 0x2dfe014867716d7 0x2e063f784a10fd5 0x19fa5c1cb6b0d09) (w 0x1a0a5c2c6810942 0x134029866316e2 0x2e1e050859296e3 0x2cc42b5866f0cc6))) (q (q (w 0x144421282b516e2 0xf9c1f5852509e2 0x250c40c880111b2 0x2e0c1db852b0cae) (w 0x25ca5b8c02916fe 0xd7432b894311b2 0x1dd43b98973876e 0x25cc3664b7f8ece)) (q (w 0x2dfc5b886cf0d82 0x2b424b9c0ed01ee 0x10bc0f58a3b043e 0xabc20989009477) (w 0x1aa41ae870109be 0xfac1f486950d3e 0x250c40c83c311b2 0x240635288410cae)))) (q (q (q (w 0xedc4808a3b1479 0xc240768b6f0d56 0x25cc0f581dd03a2 0x22bc0e8881f03d6) (w 0x15aa40fc3ff09ba 0x90a480c7850de6 0x8542d5481f903e 0x18842914973843e)) (q (w 0xf0c1ea839e9477 0xf9c3224b6f9286 0x2dc6291852709e2 0x1a6a5bfc3350b65) (w 0x2dac33a4b8381ee 0x22bc40f876501da 0x2e0c200802909ba 0x90a26ec401103e))) (q (q (w 0xfd431d881f96da 0x2da25c1c0ff16db 0x2e2604380c98192 0x5ec020897b00f5) (w 0x149c12283e71122 0x2c03680c90242 0x25ac0f980050026 0x2e0c0768b8913a2)) (q (w 0x90c26e83950806 0x11bc0e484ca80db 0x27463ec8a308193 0x28c65678ae50925) (w 0x1d8c39580a31445 0x227644e840c9713 0x5ec2828b4f095d 0x12be04382451386)))))) (q (q (q (q (q (w 0x2d3e1ca84dd0805 0x8c425782291481 0x14cc3b587610ee2 0x1b60368b8b8a6e) (w 0xf94023848d02e9 0x90c2938665010e 0x2e3612283f50a4a 0x694197853f1079)) (q (w 0x14fc48686ca8a7f 0x212c403818a971f 0x1acc39f8059034a 0x90c0ac81d1171e) (w 0x1aaa403c6ab048a 0x24244a1484b971a 0x19941f24909902a 0x1ffc03d4b8f8a4a))) (q (q (w 0x102c020834b0c02 0x10c5c783e71122 0x9140ba800f008e 0x12844258243076e) (w 0x10bc34c8807095a 0x2dc2021cb8d0052 0x3b402186ab076e 0x2e2435b4043971a)) (q (w 0x3fc01480ed0086 0x1b44578b4f171a 0x1234174404389ba 0x149c1b983e5008e) (w 0x9141fa85251296 0xba60d285bc80db 0x19b21b9c2230085 0x28f22dec76300a2)))) (q (q (q (w 0x90c37081eb010e 0xfec44147ff9102 0x1ffa141c283050a 0xdcc142c21f042a) (w 0x11dc53d40438086 0x1fcc44e4373865e 0xd3a23bc02913f2 0x1ffe36984cd0606)) (q (w 0x29ec403c8691079 0x1b845728248907b 0x11de2cf84769097 0x21a626e8b830805) (w 0x1d8c44ecb6b0ce5 0x2dc601480ed169f 0x1c8e1988b310e45 0x68409589510cf9))) (q (q (w 0x9140ac818b031e 0x154429583270aa6 0x1b542a14b838e46 0x2e0c23b4b898e6e) (w 0x284411a8b890052 0x246c5204b838052 0xc4c16a84af0ede 0xcc420685f7114a)) (q (w 0x1d9c336876108ee 0xa45088b151706 0x1ef41e989b488ef 0x9cc2da84230fae) (w 0xac41df85eb0bd2 0x103c12e82f106fa 0x180431b8313062a 0x9ce1988b310bae))))) (q (q (q (q (w 0x2dc423b83e7103d 0xf241fe822901fe 0xefe26e80ed10d2 0x8d4391866316ed) (w 0x19b419885f488ef 0x2d3c01484770eea 0x1ef41f644778052 0x175420283128b6b)) (q (w 0xb5442085e99212 0x1a1433b853f170a 0x17ae1f3852716d6 0xf5c31bc5d30625) (w 0x17ac3b3866d0662 0x207e5b586608bd7 0x2e345a785eb08ed 0xa407680ff1422))) (q (q (w 0x22ba1dfc4dd077e 0x169a1dfc3bf1716 0x3dc34c44778aaa 0xf245b482428aab) (w 0xf9c04385268bd7 0x13341a483fa90d3 0x12b40e18505136b 0x1a4a5a7cac51386)) (q (w 0x17ac5a786a70a7e 0x3b434d855507fa 0x94a2f5cb8b01ee 0x21fc293447788ee) (w 0x2b141c689b490ff 0xeb24dac9c3095a 0x25c2ea83af14c2 0x222c4e5890906aa)))) (q (q (q (w 0x1a940e882d5128a 0x1a7401480590486 0xd244164a6187fa 0x12842d085270a46) (w 0xb542f489ca8693 0x6841a486a514c2 0xff4355869d08ee 0x26d21a4c02900b2)) (q (w 0x161c10145e98386 0x161e0828103031e 0x14fc35383490d1d 0x22bc34986870052) (w 0x3dc2f5869b0aaa 0x13740768029077e 0xf9c20643498086 0x14fe1118348877f))) (q (q (w 0xa22b0c0430ac1 0xfa42b745eb913a 0x103420782b105e2 0x175c30083150626) (w 0x1a143e483311662 0x206a2b7c7970fb6 0x17d41dd83bd0652 0x19bc33186791286)) (q (w 0x28442f584770346 0x12b448e45d78052 0x87c10a84770b56 0x2c42eb83e70a4e) (w 0x15bc01488811422 0x22bc1a480ed0bd6 0x158450883fd0a7e 0x10e021802909ba))))))) (q (q (q (q (q (q (w 0x260a2b7cacd12e5 0x19941d688410512 0xebc29385250ade 0x205c206840f07ce) (w 0x1dac3b1866d0662 0x13740768a110086 0x2c429f88af0052 0x63a021c3490ac2)) (q (w 0x9142a481590046 0xef419480bb010a 0x17d42b585530776 0x1a7c344852b1286) (w 0x1a721a4c0590d2a 0x9431643bd87fa 0x2141eb80bb0a92 0x21042b588670c5e))) (q (q (w 0xfa434a869f0d12 0x1641a483bd07d6 0x155434380290d56 0x14fc45784dd01da) (w 0x10e02180f70ac2 0xd2602680d10cd5 0x1c5c1dec0a30ad5 0xa226ec3ff0e6a)) (q (w 0xef439443498692 0xa426e834901a2 0x10c0768349804e 0x21d4068887289bb) (w 0x13761ff804309ba 0x3fc26e886d103d 0x1a4226ec02901da 0x15561ff853f95da)))) (q (q (q (w 0x10c26e80f70d0e 0xef650883bc89bb 0xef4398863f14ad 0x100c29b83d11422) (w 0x6321dec02701da 0x20642af85530032 0x660d188410a56 0x1b0c35e86610662)) (q (w 0xef40768a110d5a 0x14dc021802909ba 0xef60518952831b 0x694365856d1509) (w 0xef4343455f8342 0xa407683bd8d1e 0x13740c6853701ee 0x1ada0c6c043004e))) (q (q (w 0x15863b384dd81a2 0x295c35b45d787fe 0x175c3b1833100a2 0x17ae3a2802901da) (w 0x1d141ff84dd10e9 0x49c0e982088c5b 0xa241488461089e 0x21ac54d83150eda)) (q (w 0x27942b2856710e2 0x1d7c36e87690146 0x1a4a0e9c0510662 0x18b43b181d310da) (w 0x17ac45785330ee2 0x9c01480ed0cda 0x10c0c687450e56 0x74c07b869283a7))))) (q (q (q (q (w 0x74e111818d831a 0x1ca148c0d10ced 0x3dc3434305860a 0x2a140e1856c8acb) (w 0x1d4436c85428bd7 0x2422332c0430c5b 0x3443e48689876e 0x9c07686650e2f)) (q (w 0x19961ff81d30086 0x1a143d5833114ad 0x207e1db8814902f 0x284429284f1102e) (w 0x1a1240bc0ed07ea 0x205c07f482d8d12 0x74c3328403004e 0x218207fc0430052))) (q (q (w 0x199634c80590476 0x1442344c6890d55 0x1a2240bc429084a 0x9c07680ff01ee) (w 0x198207fc1d30086 0xfa434380f70676 0xedc389894305ea 0x1b3c35686b90d86)) (q (w 0x9c07683ff0d82 0xcee07f81d30086 0x19841db83311031 0xcec35e80ed0d9e) (w 0x10c01381d301fe 0x132a07fc0ff0aca 0x3443b341d3829a 0x88c457433b87fe)))) (q (q (q (w 0x27ea07fc18d01fe 0x128424a85a10da6 0x21860688ae6831b 0x9ca436c6e116e9) (w 0x14dc39183e71296 0xe5443082910a1a 0xa42008a1107fa 0xbec1dd85b484e7)) (q (w 0x219c317840d101a 0x16d63bf83310a6e 0x16d42c5823b0315 0xa4406881a30f92) (w 0x3b4316827310c2 0xa42008a1107fa 0x14fa139c0ff0086 0x3dc07f83fd0086))) (q (q (w 0x1ab400c427384e6 0x1af419885370d86 0x198450880290802 0x9cc014840101da) (w 0x66139856501fe 0xff400c85610e89 0x82200cc04301fe 0x168c125404391d2)) (q (w 0x28c39a40ff91a6 0x14dc23b42738f5a 0x1340d1829181e6 0x19bc2c98676809b) (w 0x14c02686790cc6 0x19a4051856b0052 0x14dc014804d0cea 0x14dc5b5404d81e6)))))) (q (q (q (q (q (w 0x88c026447781e6 0x20b433a404d87fe 0x134079853708ee 0x21f441b404d8052) (w 0x3cc39889e50ace 0x158633981a31422 0x15842b2c2231719 0xa402684030f36)) (q (w 0x197c23b8028809b 0x2b34572404d809a 0x21c37044778482 0x112223bc88108ee) (w 0x283a2b0c26904c6 0x28922c5c5370b3e 0x8a456745a38f06 0x11dc4de8a308b6b))) (q (q (w 0x1c8e23b85268cc7 0x168e32b88850b45 0x1ef43c1c2350a85 0x20de1ff882d8dde) (w 0x21860d2812b0b15 0xed42a880cf16fd 0x1cb436a87370762 0x21d4403840a90eb)) (q (w 0x14c079853710c2 0x172c468892e900f 0x13c41ae86590b16 0x149c29287410932) (w 0x201c1f388611296 0x14dc2b581a50a6e 0x3a4148480781e6 0x1f2148c1a5100e)))) (q (q (q (w 0x166c02148078386 0x4ac021c5370a56 0x201c114894e90c3 0x218439f8347168a) (w 0x14dc2b582910092 0x1cdc5c3429181e6 0xa44051872d0daa 0x14e42ce824a8523)) (q (w 0x221406781030cce 0x8d429b86570b16 0x198a125c1a500a6 0x162e44082310452) (w 0x3fa125c24b0051 0x221433380430206 0x14c11a85370cae 0x201c2da40438052))) (q (q (w 0x1cec1a38b4515de 0x12412580430e7e 0x15ac01488370522 0x2542021c0f30a6e) (w 0x6840d2873f068e 0x10c051873b0f0a 0x3cc29b80290522 0x1dec2c94043906e)) (q (w 0xffc3d686eb0f5e 0xec03b40ff80a6 0x3fe07f80288497 0x164a148c0870999) (w 0x3cc29b856b013e 0x1eb437587af0ef6 0x10c39980ff07fe 0x168a021c04d0032))))) (q (q (q (q (w 0x1bbc3bf87c9076e 0x1361ff82350a6e 0x1f6c3cb80530b25 0x117a07fc3b70e0e) (w 0x3fc32b8943110a 0x14dc0148053009a 0x14dc051856b01e6 0x26c1cf404d81e6)) (q (w 0xad405d89550a92 0xfa429284f10a22 0x200444283e707d6 0x3fe32b89431032) (w 0x3cc29b802900a6 0x1cd439686d50e6e 0x28407f445f87fe 0x22543a1845f0ad6))) (q (q (w 0x1cdc36a872d0e6a 0xffc0798537009a 0x240438e40438086 0x13607985370a56) (w 0x3fe3d786eb0a85 0x1b2021c2350086 0x6434c83f51066 0x1a62036c0430806)) (q (w 0x10c201806d171a 0x10c14282230087 0x100c5b68b8c8087 0x100c2b280430612) (w 0x1c8a036c0430612 0x2434347445f8c76 0xa412181d101e6 0x1c0088afa8acb)))) (q (q (q (w 0x10c2b2869a8b27 0x7e4370404380da 0xa14111804280db 0x2bbc2e440438086) (w 0x1c0088acf001a 0x167606886da8acb 0x276c54145a38de2 0x24406f83f90bde)) (q (w 0x3c2d146638242 0x2cf404046eb8012 0x1bac2f783450082 0x48406c80df0122) (w 0x1bae1ff80f30a6e 0x15044a780a3164d 0xd2437582290462 0xd2629b80f3004e))) (q (q (w 0xd24375c5b10805 0x1baa1a4c0430032 0xfc436846eb8612 0x1b461fc89ec87e3) (w 0x15541a4c2230691 0x14dc01483bd0086 0xd24021802701e6 0x3443e443498446)) (q (w 0x15560798352877b 0x3cc38ec5371211 0x14dc5be82528e47 0x14dc5b789ca8e67) (w 0x1b6447647ad81e6 0x26c05087510e8e 0xffc3a783b70f5a 0xffc38b47ad8eba)))))))) (q (q (q (q (q (q (q (w 0x9c3d680f30a6e 0x199238bc0430692 0x16c601485370b62 0x21fc5c088f30365) (w 0x1e5c07985370a8a 0x1e6438387db0fba 0xa40d287ef0342 0x16c631687ab0b62)) (q (w 0x100c2d883b70e45 0x10c01383490e2e 0x1b9c2a140438032 0x8d420083498f3e) (w 0x14dc49445b18086 0x1c5e014866580b2 0xff43bf823516c5 0x1cd42b58099013e))) (q (q (w 0x10c1fe80f30a6e 0x2932391c02900b2 0x22ec57288550cc6 0x1f8435382290462) (w 0x1592331cb150fe6 0x133c043846f0452 0xc4a2b2cb15099a 0x198a3d6c55107ae)) (q (w 0x29a2b2c1a10aca 0x8c2b2812b0e5a 0x5640c781270206 0xf241ca82450486) (w 0x33c3d68327012e 0x14ac2b585d50aa6 0x16407985371396 0x29aa011c029034a)))) (q (q (q (w 0x29e27c896b010e 0x16c438b80230e45 0x8e11180190086 0x15d4026809f11a5) (w 0x1c1c3ed87970acb 0x1d0c02183fd0f92 0x19943d545758046 0x21c56845b18802)) (q (w 0xc9c121821f099a 0x14dc4e585d50f5a 0x6843e487dd01e6 0xff42d881a50fde) (w 0x15d420087ab00b2 0x8e01180290086 0x1e7c37387770ac9 0x25cc59d85e88acb))) (q (q (w 0x159439887a10ef2 0x19cc0d287a70342 0x1cc405885550346 0xff42008ae70aca) (w 0x10c1fe882c8aab 0x1b5439b87828acb 0x144c21485428aeb 0x1e3c59c45138a6e)) (q (w 0x114c22d84cf0c1e 0x63c2c3812b0a26 0x90c193815903a2 0x190c31787ad048a) (w 0x20442ea88670aa6 0x14dc02689cb0a56 0x69402c823501e6 0x15542b287170342))))) (q (q (q (q (w 0x15d401180290086 0x1342868284809b 0x27c5a540238046 0x151411d81b2809b) (w 0x1bbc3de80f30a6e 0x1d3c57383fd0efe 0x34431641b387fa 0xa402180230366)) (q (w 0x10e47382088047 0xc9c1a289f30071 0x8ee2088a508367 0x1b0222dc1571025) (w 0x155635e851387fe 0x824052809d1319 0x283c0ac824103a2 0x5d22b2c52b0b36))) (q (q (w 0x25ac0438231001a 0x291a2bac8810452 0x15d421081f3000a 0x144c1148243048a) (w 0x15d609586c7024e 0x15d42c3cb8d0d0d 0x1ae435f85370aca 0x27ba2bac6c10d86)) (q (w 0x161c1148575137a 0x8c35886b30d82 0x137c23f83da8aeb 0x1b2c10083e7097a) (w 0x11a423083a308be 0x1144225828908a6 0x1b24366842106ba 0x12f4365445f824e)))) (q (q (q (w 0x276c28e896908a6 0x25ac4a58499060e 0x4ac363845f09f2 0xf0c2f8862711b2) (w 0x210440886570aca 0x1b0c35c86bb1102 0xb2a22fc6bf0b16 0xd140208a070536)) (q (w 0x145c36385ef08a6 0x190c093812b0a4a 0x2054408856509e2 0x1b0c35c86bb1102) (w 0xedc3998a630d0e 0x1afc201845f0d9e 0x28f214dc3d10a6e 0xa6c3584345942a))) (q (q (w 0x8c35985750046 0x276c1148b728537 0x25ac1c084a9094e 0xa6c35a445f89f2) (w 0x49c507429b8046 0xa16111828488d3 0x25cc05680a90b85 0x59e41d816702e2)) (q (w 0x1ad20b8ca3b1479 0xa6e011829b050a 0x11fe1f384071391 0x166c10188e1141d) (w 0x21400044bd8a56 0x4a412181d10b2e 0x1ab435a8537097a 0x11a2000c6b30d72)))))) (q (q (q (q (q (w 0x4a641d893102b2 0x2b2c363860d0b55 0x12040ee86cb1186 0x5c424c856f05d2) (w 0x189c30d81290842 0x1b1429b88110cb2 0x1b2416a82230d92 0x1af41fe86c10d6a)) (q (w 0xba2094c0b10802 0x128440886cb0c4e 0x59c11181710932 0x1b1435e80010252) (w 0x14dc14d84010d6a 0x1022000c0230d62 0x190c23f851712ae 0x2104408890910ce))) (q (q (w 0x1b3c0b3c3b70253 0x1b2c0d085370abe 0x1ac400086bf034a 0x4ac55241718046) (w 0x14dc1db85168537 0x12f629b816688d3 0xe3e1c4838f0195 0xe22b2c28f087d)) (q (w 0x29642d084a1058a 0xc5c11d86c68adf 0x6140c3812b090e 0x166c30d8203024e) (w 0x210429586590baa 0x1b2412182d503a2 0x68429b86b30ade 0x69436586c50d76)))) (q (q (q (w 0xff436084010d7a 0x2c42b68972830f 0x1ad436286cb030e 0x40d081a502e2) (w 0x26fa000c0230d62 0x5c603c8b1b0082 0x6cc0b888d500bd 0x16bc313825314c6)) (q (w 0x1aec35e852b1022 0x157c29b86eb0d8a 0x5c628d84c880bf 0x1b2c15c89c3095a) (w 0x17e3438a8500be 0x15cc05d835713b9 0x61e22a85450a96 0x10242348339066a))) (q (q (w 0x11fc1e188670c86 0x14dc2aa88411022 0xba20d9c3b70e66 0x13c424c85150c52) (w 0x100c1fa85250a4e 0x1ab429b81b30612 0x6ce1db86c30d72 0x104421b89d30d8d)) (q (w 0x1b240ad8a8d141e 0x148c22984990942 0x186c27881c908d2 0x196440a81290c86) (w 0x1b2c1db85371022 0xedc3998a630366 0x69425e86ca8367 0x8d401381b30342))))) (q (q (q (q (w 0x1ac402f86870d9e 0x6600080190046 0x189202fc15b1585 0x6ce00680070022) (w 0x7260ea835d09bd 0x1ef4377877f1035 0x1f4c3c7881a8477 0x61c28b42b98dfe)) (q (w 0xedc2048339066a 0x190c42088670786 0x14420c3c5371022 0xfa429284f11062) (w 0xedc0c383e707d6 0x61e29b88110c86 0x298c09482151501 0x1212094c5371286))) (q (q (w 0x1284364815b07ae 0x4a41f385270932 0xc2428981870d96 0xedc36186b90d5a) (w 0x4a629b86590c36 0x4a420183f51391 0x14dc11186cf076e 0x9c01186b10d0e)) (q (w 0x6600c8001046a 0x139c274808f10a5 0x139c5aa84e88253 0xe342f783fa830f) (w 0x102629185270da6 0x126425083910d91 0x1b2c33088ad0812 0x1aec0d081a50346)))) (q (q (q (w 0x14420d1c6c10d8a 0x25ac1b286cf0776 0x230c20984370bba 0x261c04586c70a92) (w 0x13c41f385ef128a 0x49c29185270822 0x283c02b8499090e 0x56c424839105aa)) (q (w 0x1ab435d82350d92 0x14ac2a986c50d72 0x196430d88110c86 0x2cec0e1865a80af) (w 0x1b1435d8a850942 0x136c2088a9886cb 0x148c29384f107f2 0xd9436582e90932))) (q (q (w 0x1acc22f86cd03aa 0x1aec11a85370446 0xff420086bd0d8a 0x2a0428089c686cb) (w 0x196c2f786d30696 0x1aec25085230a4e 0x7f448b43918d8a 0x115429186c702d2)) (q (w 0xcbc17484c10932 0xd9436783910d96 0x8d40d1868700ae 0x154c42085d5072a) (w 0x186c40886270a56 0x1b0432b88d90cb2 0x100435e853707fa 0x401186b10032))))))) (q (q (q (q (q (q (w 0x3c13282d88003 0x34c2a3401984d2 0x1b743b481128047 0x26dc54c40018002) (w 0xa5c15984588227 0x8f429e863d0b82 0xd541f2405380a6 0xf6447484de82d3)) (q (w 0x8f60938a508347 0xe7c1af835700a5 0x204426383c30c86 0x14e1db80a31082) (w 0xcb409683590b65 0x275c160839d05a2 0xa3c1db8b0b143e 0x195c442865910d6))) (q (q (w 0xace0688744825b 0x177a174c96b083d 0x249c08940e581ca 0xd5e15986b68227) (w 0xd7e2a080d11471 0x5541b2c17b15c9 0x16409588ee8723 0x1d043f187a90fd2)) (q (w 0x247a1ecc75b0d9a 0x2bb4360443780b2 0x116600e83fd0e9e 0x1d5c39e8afd0fbd) (w 0xb544c6848688bf 0x75c3a58751004a 0x80c509820704b6 0x195c438812b0582)))) (q (q (q (w 0x11fe20986550c9e 0x11fc394805f0e61 0x1fe432a864f0826 0x195c43883d908be) (w 0x7202fc52b0aa6 0x1ad423fc0a307fa 0x4ac50982070e9e 0xff4096801c890b)) (q (w 0x1cb4398874300b2 0x1acc39a87370daa 0x11fc570412d890a 0x1d54363873b0f82) (w 0x17c1ec845f025a 0x195c29588710aa6 0x4b623b8a3c80bf 0x1fac3f885950eb9))) (q (q (w 0x231429787970fb6 0x4b402f88b30a66 0x4117822b044a 0x2c0c3ab405f8052) (w 0xf660518ae0825b 0x1f0c1fe801d0d92 0x1cf432b8871025a 0x2b7c1af445f8eae)) (q (w 0x3e412b822f0456 0x44b78477844a 0x12160938a1288ff 0x1d2c25ec0d10d79) (w 0x284402c81a68a37 0x1d3c1fa8878834f 0x274c0d388470a82 0x3e412b822b0342))))) (q (q (q (q (w 0x2b2c30941a7844a 0x274c093842d156a 0x8bc11582251426 0x17c21081a70d22) (w 0x21c423f800108be 0xa429585530cae 0x15140d3868e8a8b 0x422f805f0842)) (q (w 0xa4295855308fe 0x15541ec801c834f 0x69c573874b0e62 0x69e23f865710e2) (w 0xf6616a8a9f0625 0xff419883870e25 0xe1e36086610d9e 0x90c1a280871135))) (q (q (w 0xe1e1c386bc868b 0x69c000822f0689 0x9142168364834f 0x95c115822513a6) (w 0x11dc354434581f2 0x3b44c5445f8002 0x28c02c8a23108e 0x1f1c1fe801d0d9a)) (q (w 0x4295855308be 0x1fa43ad87a90e82 0x1aa222fc029034e 0x40d3845f068a) (w 0x1faa0d3c05f0842 0x1eaa22fc7e7048e 0x1a9a23fc7a7048e 0x11dc2a2c6ab048e)))) (q (q (q (w 0x69c00085330a5e 0x894565800688ef 0x49c2258a4708ca 0xff400e80a30086) (w 0x1f74479805903aa 0x1d0c3ae87c9119a 0x117c014822f1152 0x69c23b85330a5e)) (q (w 0x11fc000842100be 0x69c29785330002 0x1fb412387f08087 0x4299852f0086) (w 0x14bc2a24043834e 0x10c1a281a70a66 0x10e000842100be 0x89412b81c10c25))) (q (q (w 0x69e141805f8456 0x72c2a08a11123d 0x95c11581a10382 0xf621a2c22501f2) (w 0xf66096851b1422 0xd14141805f01fa 0x14ac32c855310d6 0x16241a2405f87a2)) (q (w 0x1d0c58686ce868b 0x195c438881f1602 0x4a4278845908bf 0xd1611783450cba) (w 0x1c4c31f89e5070d 0xff400e86ab076e 0x284429588350d3a 0x17e02f8344870f)))))) (q (q (q (q (q (w 0x1f7c3f38ad50fd5 0xa421b8056868b 0x1d6456a875c80af 0x15c36044378eaa) (w 0x247c5078aeb00b2 0xff41a2843702b6 0x13c40d0845f003a 0x89407c818704ae)) (q (w 0x14ac2a988110c86 0x15e32e822f0052 0x1a1c02c8a2f0d4d 0x1964435869905aa) (w 0x1b3c22a829a868b 0xa6e35986c70d96 0x2c041db89190251 0x56c14d8059031e))) (q (q (w 0x190c32e80290d22 0x154c32b86091022 0xff400e86990a56 0x15c35283450d3a) (w 0xa4021805f045e 0x70456040578002 0x3e412b822b00bf 0x2334355818f844a)) (q (w 0x411780570a5e 0xa6e278881e80af 0x49423184c5137d 0x8ac21881c113a6) (w 0x89407c818704ae 0x2b044488878868b 0x10c4231881f0f32 0x89409489d309e2)))) (q (q (q (w 0x91c00e84030456 0xff40d344598002 0x10c02b834508b2 0x21ac1ec41a78002) (w 0x3f41c3c659070e 0xd140d380ed07b3 0x91c02b80430052 0x22d456741a78002)) (q (w 0xf621a2c22b044a 0x69c1a280ed01f2 0x69e0148001048e 0x1c0df8a111119) (w 0x2ad42188127028e 0x8ac11281290342 0xa40008257045e 0x15e0d380570086))) (q (q (w 0x51e55a8007028d 0x3e407e822f070d 0x56c33f438781da 0x62c2a880f10cd6) (w 0xf9c50889f90cb6 0x2b3c43c81bf02fe 0x95c11582250342 0x14ac32c855310d6)) (q (w 0xa40d3838700ae 0x3c432f40578002 0x95c112805e834f 0x8bc466405f848e) (w 0x1aaa02fc22b00be 0x3e42a243878a5e 0x17e299852f00be 0x226a02bc00100ae))))) (q (q (q (q (w 0x116612b83d9946e 0x71e0e381c11095 0x1ffc5624477950e 0x220423b889b095a) (w 0x27e4434855088ff 0x3b407e847f1136 0x402b804308b2 0x146e07e825688b3)) (q (w 0x11de440847708fe 0x116423b80a71199 0x10e021800100ae 0xeb202bc6e106e1) (w 0xefc29340a7875e 0xefe29986a686e3 0x10e000821b0085 0x44a0d3c1a70d0d))) (q (q (w 0x1f821a2c4a1068a 0x126425f873f10de 0xa240ac844f092a 0xc4c18a818b059a) (w 0x19642ea855311a2 0x1a1a0c5c8410a56 0x11de348845995da 0x6342d086d314f1)) (q (w 0x3f412a842b159e 0x8ac25083450226 0x40218019044a 0x6361db86aa8227) (w 0x184a1a2c51b0001 0x11fe5678ab9085e 0xf9c46689f90aa1 0x3e423f84a90a4e)))) (q (q (q (w 0x8ac021825701da 0x41178113044a 0x153400e4345868a 0xb34095845507fa) (w 0x125c2e486251352 0x1c008800d028e 0x2b0455c842f15ca 0x6fc5498ae9159e)) (q (w 0x1af40788672828f 0x27e4508818b0aa2 0x245c20d814908ea 0x233443c852307ce) (w 0x5ec24982550342 0xd140a381cd02fe 0xa4117822b044a 0x44e08980010086))) (q (q (w 0x2b3c4d48aaf15c9 0x5264de889a828f 0x10e00080430226 0x44e0bf83df16b5) (w 0x4520c5c88115a1 0x1eda0e6c26505ca 0x86c02142e59576 0xcfc26640438002)) (q (w 0x2afc3cc84ad0812 0x59a19fcab307fe 0x91c112833f0a5e 0x61c02987c682cf) (w 0x75412d812b108e 0x283c2a984f1020e 0x14ac40a8597098e 0x14bc1db80a302b6))))))))) (q (q (q (q (q (q (q (q (w 0x2a442a087d1159e 0x91c112818f1042 0x2a32029c1c10342 0x2c14351818f8826) (w 0x2bc44e9812d0d22 0x126426285010842 0xf9c30985270a4a 0x186c35583b71286)) (q (w 0x100400e80290cb2 0x69c1ff82830342 0xcfe1de875c825b 0x14c096852f1152) (w 0xc240b381cb0382 0x91c1ff801d0052 0x14e02184010002 0x1b3c0bf88fd103d))) (q (q (w 0xa6c560412d9472 0x207c19f416794d6 0x59c0bf852309e2 0x95c11788cd025a) (w 0xa6e00e822501f2 0x95c11780ed0d11 0xf9c55b8550867f 0x59c0df8879034e)) (q (w 0xcfc117822504aa 0xefc0b3c0010d4e 0x100400e80010536 0x14e029804307fe) (w 0x16840e082251461 0x148c1c6843111ea 0x14c00c84a10a4e 0x1f8200cc0010086)))) (q (q (q (w 0x2ad41aa84ed157a 0x4ac28b8a2509e2 0x207c57081d1024e 0x28c2cb8b0d076e) (w 0x253c2a08acf1582 0x14ac2cd88410786 0x117a0dfc8110c86 0x148c27889171146)) (q (w 0x4b40df817b02fe 0x2334200801d04ae 0x89407c822f025b 0x14c00080290086) (w 0xcfc00e41bf8032 0x4b412a88cd0802 0x6fc0148225045e 0x402180530032))) (q (q (w 0x3e445a889a8033 0x250c0e581a680a7 0x14941db83e7067e 0x71c12181f90d56) (w 0x14c1238881067e 0x91c1c380010032 0x1a6c000801900a6 0x6402980430802)) (q (w 0xf6459a40538002 0x10040b3869a825b 0x10c096822f119a 0x10e02980010032) (w 0x14e08f850114d5 0x6400081490085 0x200cc0010456 0x15a000c0190436))))) (q (q (q (q (w 0x1bc200cc011159e 0x10e008800d000e 0x26e202bc7d50365 0x3443e2412d81f6) (w 0x1efc02141498eb2 0x59e2a080d10087 0x6ce3a580d10f39 0x20dfc2d50c6d)) (q (w 0xacc3b341c78306 0xa6e144844e84ab 0x1062159c67b0b25 0x1bb219fc72502fa) (w 0x22821a2cae90802 0xdfc49943878dc2 0x209c19c82f51002 0x1c4c4a1865708aa))) (q (q (w 0xf6608f8aca877f 0x10263e180d10ead 0x206222fc02b1261 0x2d40884475865e) (w 0xcc4341447f8166 0x12f43ce44938f52 0x10b422444c78e96 0x145e06887c089db)) (q (w 0x2b4a28dc8810dc1 0x15160068125000e 0x29aa2a6c81111c5 0x11542a6455f8d1a) (w 0x7e60fc81f48adb 0x3c433d82250b25 0x4f40aa844a8adf 0x15d60818b0e827b)))) (q (q (q (w 0x232a2c3c24707b1 0x109422e45899566 0x12be09084ae88bb 0x202a24fc427093d) (w 0x14cc25c458b8a5e 0x164e0908a8a8973 0x2cea2cac5371079 0x106c27345ab8242)) (q (w 0x17a6297862e8b63 0x164a1b9c53306e5 0xcc418945938386 0x184e1988a1e8c1b) (w 0x12e2314c17d15c9 0x1b9428444b988aa 0x4c436345098a4a 0x18be4358a1e8263))) (q (q (w 0x2ad231bc6670ef5 0xedc3a6463f8282 0x198e0b1819a8cb7 0x2b02332ca7d032d) (w 0x10e2333c6ed076e 0x12e4330467b8732 0x196c3ae44b98d9e 0x1a36093853a8d13)) (q (w 0x2d4059820f0b31 0x2d60af8ae48167 0x15e2107c1370699 0xc9c3da457980ba) (w 0x84c04789d48b33 0x1ac61f38610811f 0x43217dc2fb07d9 0x1b96122824303d2)))))) (q (q (q (q (q (w 0x1a4a375c0b110c9 0x3cc365471787ea 0x1cce0b78b228e47 0x1a1a3a6c16d15b1) (w 0x170a3c1c69301e6 0x3cc35e47a181e6 0x3cc36347ad8ec6 0x1e8436f47e38eda)) (q (w 0x1fce07986ce8f43 0x1fe6083810909bd 0x149c3ffc15913e1 0x17456b4807848a) (w 0x204e1ae892a9017 0x92424b8265021d 0x1b223a6c74d02da 0x83a40dc6bd128a))) (q (q (w 0x4dc0cb420f836e 0x12944fb481f836e 0x1b9645e86e49043 0x1dca287c25f0a1d) (w 0x1dbc3b68745031e 0x20b65a88764831f 0x2b0a418c0f31481 0x3cc3b548338826)) (q (w 0x10457a48378d8a 0x17446d83f100fa 0xfc60de800f1016 0x2cba0a2c14512c1) (w 0x54c05a480b827e 0x132205ac19d033e 0xaa241dc42d085e 0x13b4385483d857e)))) (q (q (q (w 0x9d4131882a89db 0x21260b5890a8e17 0x9a4133801313fd 0x21862508a9890a7) (w 0x197a432caa10999 0x206c360486981de 0x21d6079876e9037 0x19ca43cc0f30ecd)) (q (w 0x1b0243ec76301ea 0x21d4364487990f2 0x21fe2158aac90eb 0x84c03081ed0219) (w 0x1b8e18186e2911b 0x206a44ec2ff16b6 0xdb40f848a981a2 0x1a2e046868a915b))) (q (q (w 0x22ce28e844109cd 0x139c27482271159 0xcbc3e248ad843a 0x8ac56748c38f3a) (w 0x231607c82250b1a 0x148a465c32f0be9 0x2b3c10984e31632 0x2c410f81410c7e)) (q (w 0x1ff246dc001042a 0x133c0d0835709ea 0x208c41d85ef08c6 0x8d42a88327065e) (w 0xf9c45784bd1226 0x23860de84b686af 0x1b8406881c30cc1 0x140436984c902aa))))) (q (q (q (q (w 0x139c27785ef0a3e 0x22a441183551076 0x1544193832f0662 0xf9c25e83570cba) (w 0x11221abc913115e 0x10ac21688c70752 0x6d40298ace897b 0x1e8402e8077035e)) (q (w 0xeb405580af13fe 0x238446d88a906aa 0x40768235053a 0x238e51388af0082) (w 0x239e04880ab0195 0xa7c0d7834d022d 0x87c1d686e10466 0x140447389ff0162))) (q (q (w 0x22a41aa84e709de 0x402088e30cba 0x8d41f388370bde 0x1e0c51380ed115e) (w 0x3dc040423386ae 0x19dc0008041037a 0xc9c19783310f8a 0x17bc1abc7c90bea)) (q (w 0x1efc3ce88790d3a 0x1b4a119c3e70466 0xda41fd48e38942 0x23a64d6841b060e) (w 0x1b2a477c27b13bd 0x344479c6bd065e 0x1adc27a86ce91fb 0x240647181a101a2)))) (q (q (q (w 0x22bc48088fd0aa1 0x21fc1fb828707ce 0x23f6119845907f2 0x1f14480c1bd11c5) (w 0x4198832f0cee 0x23f43ce88af0aa2 0xfe41fb887f050e 0x23f611983e708b2)) (q (w 0xda484c05d0f41 0xa7c486c061024e 0x5bc086843b1622 0x10454c84950822) (w 0x246628f8128922f 0x24764d6841b11b6 0x68448b857905cd 0x182415584c10932))) (q (q (w 0x204432b84550c4e 0x3cc36786cb11e6 0x240448e87e309ba 0x21e4000804111ce) (w 0xfe41fb887f050e 0x22bc3d68a270f06 0x8d411988fd01da 0x21fe1c18a0a8467)) (q (w 0x239e32e83691415 0x23f629985370ee1 0xeae1d5868b10b9 0x13e443f88b30759) (w 0x13e447382350756 0x197411181288d17 0x8d434585ef08ce 0x8cc27c851d162a))))))) (q (q (q (q (q (q (w 0x2d1c114886c8d17 0x13e458a893d0d16 0xe449142338466 0x6ec59a468b8942) (w 0x4119845910bb 0x13bc11586e090ff 0x231c07c88c50b1a 0x446688a906aa)) (q (w 0x28cc33b48a980a6 0xd5c07680f10002 0x1efc3ce86c10bde 0x11641f3887f1152) (w 0x246454c43578466 0x41fc8235118a 0xd5e119845906ae 0xd5a07dc0fb1465))) (q (q (w 0xeb21abc2330436 0x110414383830756 0x25ac32e830708ce 0x22b41138acf10ee) (w 0x13e458a851d127a 0x89e11a823306ae 0x244c1fc88811009 0xc1e34e8233844e)) (q (w 0x1efc18383f91009 0x17ba113c233044e 0x34435d42339102 0x1a44113c2270f02) (w 0x7940af86e0860f 0x229a0f2c243048a 0x22f413543578662 0xd34059888c8707)))) (q (q (q (w 0x6f40a08197033a 0xe0c53981e48167 0xe2e0a1838a8883 0x1ad22ecc3bb0bb1) (w 0x1f9a43bc74501e6 0x50c228487f865e 0xb5443f42a5854a 0x3243fc317062a)) (q (w 0x3c41ab416582ca 0x22360b5810c86af 0x2316c2270c59 0x1034198866b1202) (w 0x68412985ad10ce 0x229e3ae852f11c6 0x1762454c0f10be9 0x250c0678329065a))) (q (q (w 0x1a9434389450bea 0x134c1f383950d3e 0x1a643c188af0d56 0x22b61a6884c8bb3) (w 0x1a1a2ecc5d90d39 0x23bc345486990d2 0x1654353468b8506 0x1a2c1f3894d0052)) (q (w 0x1764474862d0d32 0x1fba2cac6930f06 0x155c41c45d9939e 0x11ac029800702be) (w 0x50c1528adb08c6 0x4235c8810706 0x110423889f88d17 0x68419382cb03ca))))) (q (q (q (q (w 0x13d42fa83c7007a 0x11061c1829f0f56 0x11c40db897b099d 0x26cc1f38a53000e) (w 0x243433f44718cba 0x115445485f911d6 0x1f9c3ef832f14f6 0xeb41aa881b128a)) (q (w 0xa7c1e380af007a 0x22bc23885d916ce 0x89c34584410706 0x18b42ca88810bde) (w 0x2bc1d6403d87ce 0x250c1aa83af08e3 0xf439a873d128a 0x22bc1c1829f0882))) (q (q (w 0x18b42ca88810bde 0x1a01ec00107ce 0x19745ae89b311ba 0x22041c1846b00c2) (w 0xf451384418002 0x165431688810bde 0x11ae4a68000807b 0x19b201ec62d007a)) (q (w 0x1dbc16a83570882 0x11ac35b8763115e 0x22042f7803d0ece 0xf6316859507ce) (w 0x226a220ca890d91 0xf42cac0010aee 0x2b3c1c3403d8c5a 0x24f42bb884a870f)))) (q (q (q (w 0xa0c1e482290002 0xa0e01e84f90c5a 0xf1428e846d0869 0x2b3a21ac4f91102) (w 0xe04254848b126a 0x13e41fc8473086a 0xa0c4b588810bde 0x161201ec62d007a)) (q (w 0x126409381a100b2 0x113c25b84110052 0x267c23180b30c66 0x1502059c34b053a) (w 0x2f410f800114a6 0xd5c33580b30cba 0x1d743a285310d6a 0x232c3ac40b38eae))) (q (q (w 0x1d7435a80f30166 0x17bc3ab82d50e8a 0x1d4c3a7874b060e 0x2ce01e822707ce) (w 0x2f616a85cf07b5 0x2ce05989370079 0xa0e01e897111b5 0x3cc3a583e7114d)) (q (w 0x2d7a1c0c2270d6a 0x49c109819d03da 0x2a6423f84110876 0xaac01484990c9a) (w 0x181c46881a1034a 0x17dc2fd83730cd6 0xcbc53d84551152 0xa0c3aa83810eb2)))))) (q (q (q (q (q (w 0x3cc18383f90bde 0x1d2c3ae87450d6a 0xf411383e70ea6 0x86c01e89370166) (w 0x12405e40b3807a 0xeb403d832f06aa 0xb144b5817f0eb2 0x21b423682bf0592)) (q (w 0x11cc10b851d0756 0x1a441fc85ef078a 0x21cc35a83570cd6 0xf41f3875705aa) (w 0x1d3c3a980b309f2 0x150203dc2270e96 0x2d1c2f78473042e 0x1ec348875309f2))) (q (q (w 0x874059803d044e 0xf601e80b3126e 0x165c40a8097014d 0x13e43cc852f00f7) (w 0x139c36b81d109e2 0x4c3a4894109de 0x241338263001e 0xf6113803d04d2)) (q (w 0x68402481270331 0x166c12980eb040e 0x2b72053c5af106a 0x91c3f640b38056) (w 0x2d401440bd8a66 0x6960cd80288333 0xe8a113c4fb1279 0xb40a54283910e)))) (q (q (q (w 0xc9c0248a1e857f 0x65c4f0819a858b 0xd5e02780ea860f 0x12fa1b9c15f0301) (w 0x17dc313840d05f2 0x2d2444c42f9866a 0xca41f5840c866b 0xde404585b28703)) (q (w 0xf1628289688757 0x10d64c4817f12a1 0x274223fc4a500e5 0x20227dc22b044a) (w 0x2742061c0db0186 0x8a43f840db842a 0x2f43f84585876e 0x4fc2b840bd8a5e))) (q (q (w 0x173e47280b48b67 0x11422ecc05d16b9 0x8f41d145f58282 0x8f643888850412) (w 0x6c401485bd108d 0x1b4c11081a11482 0x1dac0b889d90072 0x141428388fd0ec2)) (q (w 0x17e63a288af0a46 0x54c52081b10001 0x1d843b580390da6 0x63a2fdc5230a0e) (w 0x22740d88029093e 0x11bc1438a4105da 0x13344c484c9143a 0x1b743b0876b0bf6))))) (q (q (q (q (w 0x141c29388fd0a66 0x63e45785230a0a 0xa416685bd0625 0x29043b781b116b6) (w 0x1b4c3b182210bf2 0xe447a85530baa 0x187c30e832713b2 0x1d843b5818f02e2)) (q (w 0x1414283896b11fa 0x29020b8c8af0a46 0x1d840b88221095e 0x22bc291850711fa) (w 0x1d1424f861882e3 0x227412280290ede 0x2904176817b0362 0x28743b6846f050e))) (q (q (w 0x17ec26689890992 0x141c28281710e56 0x148c293877309e2 0x1d843b588af12d6) (w 0x14dc47e85330dba 0x12402c819882e3 0x14dc0688924831f 0x66438b87668333)) (q (w 0x2c4c0fb85250a6e 0x29020ccc5370d6e 0x14dc25681990462 0x5c6457817111fa) (w 0x14920ccc3c30e01 0x2a1436742ed8c42 0x154e0de807c895f 0x280217fc2ff05cd)))) (q (q (q (w 0x2a5c2dec00d000e 0x6c450189748bf3 0x8c41148ae48bf7 0x18660ea87588c0f) (w 0x1a1230ec4610ac1 0x82230fc66d09ea 0x20a43c6462183aa 0x19362b089588c5b)) (q (w 0x5600780130029 0x22ac417891b0841 0x219c1b8468b88de 0x6c438a88d70b5a) (w 0x1cc193867310fa 0x2ba425684350b26 0x15841e281710ec6 0x25a4283868b08c2))) (q (q (w 0x12ac16786f486e3 0x2b3c008800d000e 0xdc447a84351312 0x158434584310a0e) (w 0xb3e4b483c508c2 0x169c1b8c7a104a5 0x29040d081711022 0x141c008800d000e)) (q (w 0x132428e84ad1326 0xdc21e2c83b099e 0x193c21d8483030a 0x195c32a85a70c12) (w 0x104c51a88bf1022 0x29043e688a113a2 0x3400386e10fa2 0x12842628acf0022)))))))) (q (q (q (q (q (q (w 0x20ec0b88499095a 0x6161e2846f08a6 0x8a40c28af70789 0x2b1c2a84185859e) (w 0xc9c3908393024a 0x13c41ae85ca86e3 0xffc05f877d0f02 0x22ac3ca84130802)) (q (w 0xdc425084c30f1a 0xd1c51381710f12 0xc9c0b88550817f 0xdc60c28347144e) (w 0x2fc292843116a5 0x614167837107ce 0x12844148038817f 0x124417e8a98830b))) (q (q (w 0x121c179849e85fb 0x12b444e852686e3 0xe6c1d6879a8727 0x10e42cb8289012e) (w 0x195c304851d08a6 0x136c26f84f106aa 0x195c46c87a303aa 0x2fc16782230e62)) (q (w 0x26ac2a843c582e2 0x201a243c3e70a3e 0xf143a586550c9e 0x127e05f87a902e2) (w 0x324237887d090d 0x141c0b88577068a 0x2d341d640c98a3e 0x1c5457582c10512)))) (q (q (q (w 0x21c43d1879b0192 0xd541e2874b0cae 0xb3c0b884f10b96 0x2fc3d482230e62) (w 0x23e43ce40c9893e 0x13c42e580c906ba 0x127c05f87a902e2 0x9143ff85228193)) (q (w 0x1ea41e2874b0192 0x5c405f86550c9e 0x13e44e18b168193 0x104c0644345817e) (w 0x2fc3d183450f52 0x23e417f40c9859e 0x23ec24880470a4e 0x2fc06487a50942))) (q (q (w 0x3243d284a105d2 0x1122064c2cf017e 0x2b92167c9590576 0xa3421c42e982c6) (w 0x2cb447f844a85ff 0x58c5ac4345956a 0x49c208844a878b 0x127e1e183a2890f)) (q (w 0x1fa261c3470999 0x1a6a283c0610076 0x95a2d6c0ed14be 0x26e42d686ed038a) (w 0x24b432c41c581da 0x7160e2882c8b5b 0x7411583650489 0x1d941128b350436))))) (q (q (q (q (w 0x19d43d886bf01de 0x3fa077c69b038a 0x133a00ec01d046a 0xbc15340ff88ca) (w 0x66c15f8196838b 0xafe19e840c854f 0x148a339c143127d 0x5b447d467592b6)) (q (w 0x111418d84ce8d17 0x113415d81c48637 0x119409d80ff033a 0x111616a85ac838b) (w 0x2ea226c0f10d65 0xd922d6c3b1076a 0x2592348c25702a6 0x1e44372469b851e))) (q (q (w 0x1b92376c13f0dcb 0x21c02b46e58006 0x7744988219147a 0x120a10cc21d0dda) (w 0x1f8430d841306e2 0x1f9c2108a170cb2 0x2d4122815902da 0x7743f687d50dfe)) (q (w 0x5c437281e90c4a 0x77637689310432 0x15a0f4ca171171 0x84a10cc215043e) (w 0x73a0eec6ed03ba 0x8761a6819f00ba 0x57c0ee820d047d 0x9cc36041dd8432)))) (q (q (q (w 0x1ada106c7010742 0x27a210cc1710f0a 0x2444064423f836e 0x984240878a86e3) (w 0xddc1b346e584ba 0x1ee2376c3a10746 0x1545a546f58802 0x5c4026856a8e2b)) (q (w 0x5bc24b404d849e 0x1c5402642e385c6 0x1c5607b8a82809b 0x1c5e2d0815510ad) (w 0x5b40cd814d0ae1 0x1bae05686ea829b 0xc9203ac07501c5 0x3f404040e3891a))) (q (q (w 0x28c14189e4891b 0x1d4e0d886e08507 0xbaa3cdc8d909b5 0x286c352479d92c6) (w 0x1f460b888408d4b 0x1f560768077144d 0x1ffe1fe84010079 0x1aba322c52f0c89)) (q (w 0x1bf637e84e707ba 0x1e42403c3330629 0x4dc332461d8c3a 0x9ec1754137946a) (w 0x1e4606887c285d7 0x1d9a22fc02d08bd 0x1db43b287731026 0x76c10448298ede)))))) (q (q (q (q (q (w 0x20b61db840a83b7 0x103a41cc1bd099d 0x11bc267483b876e 0x18a6217862888df) (w 0x5c2423c8690d25 0x86c0b840bd817a 0x21b627c84e690d3 0x1bf2064c2470191)) (q (w 0x14cc15f46fd8ffe 0xbe629982f8857f 0xb3a01cc8810071 0x4942de42cf8ac2) (w 0x16f62128998824b 0x153a1b8c24706e1 0x97c1d545358a6a 0x30e07b80c28757))) (q (q (w 0x712106c3950419 0x97c1b041c5836e 0xd8e29b836286c3 0x27221f8c0f707e1) (w 0x14dc59f45318a62 0x14b6296856c8a6f 0x1a23ac53308e9 0x1fd2299c22b044a)) (q (w 0x1a409c454f859a 0x15b64cb839e8273 0x162a322c3b70c89 0x684599458b8c56) (w 0x10ee212843a90e7 0x12402c86630051 0x1f6401e85208cc7 0x3201ec431085e)))) (q (q (q (w 0x10a0a3c1471562 0x241c370435f86be 0x13345548494885f 0x12940b188510362) (w 0x214649d8a6c894b 0xbf426683910991 0x43a17ec3010946 0x3e42c64301917a)) (q (w 0x55445d88ac81f3 0x112a1c8c13b1322 0xeb20e9c46503a6 0xa1c272829d09da) (w 0x128e25e87ff0a4a 0x21b413381651099 0x20b2c4bd105e 0x2b1441544ed917a))) (q (q (w 0x13b4426827504c6 0x59425e87ff0dc2 0x27a20b2c0010722 0x21c8c99102aa) (w 0x149a0b2c165054a 0x59412142a5959a 0x1636447800082cb 0xaac1dd849b0475)) (q (w 0x3443e487c50a22 0x195c40081b30f22 0x206a0d9c8110c4e 0x1ab436186c1103a) (w 0xcbc14c423b8d72 0x1d443ab875905aa 0x6cc3a5874f0db2 0x233442085d50476))))) (q (q (q (q (w 0x114c21982ad08c6 0x5442a283950656 0xd541d484510892 0x270420083fd04ce) (w 0x11440a885451142 0x13a41d484f10892 0x12f41b487ff09de 0x50400041b382ca)) (q (w 0xea41b681f108a2 0x128a0f8c1650366 0x12c455a82110e16 0x149c08d84bd095a) (w 0x1b8211dc7ff09f2 0x12f41b4823b08b6 0x8ee0f884e70366 0x128a14cc99f16f1))) (q (q (w 0xa6422d86e113da 0x12f41b487ff09f2 0x27fc046885309ce 0x6cc0b281f10476) (w 0x5960b182a6811b 0x38423b41b3828e 0xdb40f784ee83e3 0x14ec0b0819e83df)) (q (w 0x14005806a8477 0x3c419885508533 0xcae53f8000855b 0x1ffc56283fd06be) (w 0x34375821286bf 0x14921b6c5450dc2 0x23cc0df43a98ffe 0x112635e86c10d92)))) (q (q (w 0x116e07680df0f05 0x5fc314819b0001 0x87c3ff836d0a4e 0x10041fe84d3007a) (w 0x30406f436d872a 0x112429f87ff01c2 0xff41af88690092 0x1dd2060c36d0802)) (q (w 0x2b5428b436d8fe6 0x1b3a224c6571002 0xef223bc6c715aa 0x195c40084770892) (w 0x195c40084371046 0x13c427c83bd919a 0xff41af80c1030e 0xc1811a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(12,73450656238788712510881960),(13,58492806812863093263752837735553048590),(14,14362787926),(17,14942272563558670942214),(19,117660630597718),(20,1425454),(24,96768768532615),(28,129756399468738),(30,1031444175865364594),(33,981883686357368922),(38,2028436574841048498591739681177631),(41,133606770819253),(43,1080962878159519856),(45,193138595101796551330933891078),(47,1581185),(54,1103507265045233832),(57,1121528814205984944),(58,8117508742071639507089),(61,532377692803730466707819913266),(67,15906332845),(70,1094501718212403380),(71,8929174493463661822102),(83,8782716688778993169534198567133206),(89,824254950485975175),(90,8412557569709665730702),(93,15052993570294320398402),(94,16241401970),(95,9187564034978701901902),(96,8966171586394890649780),(97,8117544787912363843729),(99,576519582752784426),(100,136905372663886),(106,100617462005910),(109,1089971726681702514),(113,71637525718743957326094478),(114,103367400738063698075328543),(119,14362001441),(124,106114617548957),(125,106114617417873),(127,1085494517749383337),(128,80273610948643),(133,873790146729820294),(134,873792345753075846),(135,873796743799586950),(136,124804368777350),(137,129207314555053),(138,873791246241448070),(139,873793445264703622),(140,873797843311214726),(146,8412526041763293757582),(148,1099011914909302966),(150,106114483200145),(152,1035941169831927838),(153,1324114368627269638),(154,4722884455657577725994),(155,579424854020289055635369484460),(156,932341891634372743),(158,1040455771018895529),(162,1040455772629557383),(163,8670951612624034693288),(164,1080983769819512863),(165,1035927981128999046),(166,1058448728514699406),(174,163831125229611),(178,71032878224385271357874344),(179,8043618184635646017567),(180,120960977551443),(184,1572993),(185,837765199746654346),(186,1053937981860438154),(187,1053944578930204810),(188,1053944579064422538),(194,1085496718115086536),(195,9003105606937009897652),(196,74962256293718159898493070),(197,842273747646120104),(198,136349911556183),(199,68915671611056628024205327),(204,15827824379233628250182),(209,13651432850903882489931),(210,96768432914478),(211,10470162465),(217,4766935775170271871863816046633128),(223,4722848418062922276878),(226,72846304045474638944657577),(227,47),(228,111829881506892948957519927),(230,8670956114573656211590),(233,1085497268072366249),(236,19949416089176351397003270),(237,767557281178026244116104527878),(238,1080966727188471920),(241,12550840467),(242,1094500066327388328),(243,886401340035455313957731221538),(244,8523413676186657964167),(247,1094498968694907027),(248,120960910311572),(249,1089971177462849682),(250,1089973376486105234),(252,1103514962096447634),(261,127008761110697),(262,103371201177185291808202822),(263,1085468127255666827),(268,105556337754142),(270,594269253753459172555980325003),(275,1121529912375287977),(281,121509458231453),(283,132506990280873),(285,8633913992245639692430),(286,1042415336882693115867868577814),(287,1085494515534741673),(291,16712081601),(293,792721505079378055),(294,14362878038),(298,981890284365807647),(300,69519950035413760782459014),(309,1094481374629412998),(313,8043744286519219970071),(320,136354006221005),(321,26297162157928485549760526),(322,1532087),(325,4722758339472834953238),(328,1085481871956377773),(331,12027736546106405347334),(332,113259563843727),(333,127558852329543),(336,136905507037415),(338,120958829871277),(339,8486322025807343861928),(340,1035941177416278150),(341,1657386792527921231),(342,576511335140155409),(345,810742502202146832),(348,1080925488857841736),(350,38689869442725882091987023),(351,1585329197415661585),(352,4722884455657577693222),(353,132506923507913),(354,12323366372182095224911),(359,8560329705974331482318),(363,1486237360290627659),(364,8670987639222433071242),(365,31243321878943707634555287773012210295862385197087),(367,1117024664621293736),(368,62128581705807),(369,1058470171138973835),(370,1117024663345430617),(371,981897982156300426),(372,8670996634326321684648),(373,1053962173196869770),(374,14765482165),(380,1855545174051389472),(381,3689767698990916763714),(382,596758131740188882953326665908),(383,13208337187768711700553),(384,7158178972147660243078),(386,616566985868088285946594066576),(387,8597218666330316988586),(389,3039360),(397,9150670541882943471783),(405,15704998057),(410,2028448957264014187375489957748742),(413,932350680277409823),(415,1094503917571096749),(416,8412670175645416308881),(417,1121528814205788361),(418,614090803558139187331616596134),(420,13825065018),(422,96768768655499),(424,131955422773392),(425,4362469408),(427,10551893412126692392977),(429,132506990280785),(432,284756435391235138336973930502),(433,544997683224911904),(434,1026919682966642856),(435,12470512453668838203410),(436,133605831139541),(438,136352327729185),(440,75264524660125464578768974),(441,1062952328209227949),(442,1504253408134668358),(445,1094498968963309715),(448,12987084338676909056032),(449,1094481374629716102),(450,133605831123122),(451,9187573048773214306472),(453,1040428282691068039),(455,995412626375884936),(456,1040455770481967273),(457,132506923409581),(468,16376553687),(469,30226576958603994689978374),(478,9150666050928974970996),(479,2596448045215476163395106697134112),(481,3514711),(482,1058442131310518414),(486,132506721845329),(487,4169450606598625550368),(492,136355684163757),(495,15839486155),(502,30226576990133590396829762),(503,133606502260949),(504,72846193333463555530432651),(516,1053962172055240735),(522,194620672491619),(523,194621209362531),(524,1094504467595583690),(526,13208332681419164295238),(527,16242229475),(528,16242262243),(535,1026941673333424296),(538,1121528813870252205),(541,1612345298226266150),(544,1053962164874338334),(546,4722852930459380867114),(550,100059182276625),(556,14631010363),(557,14765522977),(558,540489686490611746),(559,1094477526070321287),(564,1693419987324821569),(565,1925307),(567,1121528812326486185),(568,972895731106496647),(569,1121530462063894697),(570,62128313196576),(572,1117020816129196200),(573,1117024664621220008),(575,9187564045425672847533),(578,1396207701423775799),(579,127558851780647),(580,129207851778251),(582,936854837177491592),(585,1089984369185931345),(590,15772385485),(591,1932092074401251350),(594,8892389109301029232813),(599,11543707678),(601,1080994218401956012),(603,1085494517279621265),(604,614061784984482822801965973534),(609,1085497266461343889),(611,119860593377358),(618,8296332496021207130562548075782162),(622,105559223697467),(630,1532043),(634,66524815949856),(635,204517216788564),(637,133053860380786),(638,1121529913046163637),(641,86441406191729420733243409),(643,7674638264415596716167),(644,8892357585202746769589),(645,1117027414004367540),(647,3689767698990849687624),(649,13892272158),(653,98968060395688),(661,3539072),(662,66528037625944),(664,120954399948865),(665,125357278986375),(666,4169432579004432777248),(667,508950742720446496),(668,1751936541212688390),(669,8633913992245169733770),(670,1769950939722170374),(671,119859250954271),(672,837768498281513018),(673,6711361570),(674,1026919682631073959),(675,1823994135250616326),(676,1842008533760098310),(677,27448344610),(678,70376865202264),(679,1504313883555913798),(680,70374918848544),(681,8892267488468502978702),(682,6040436766),(683,130303873360038),(684,3350793),(685,73146875099735434166681735),(687,134156526633137),(688,15571148995),(690,13208332681419566997542),(692,3514655),(693,576478346570022926),(694,66495384587235043788202006),(695,7121217923956435329055),(696,1058448728514674830),(697,3187015),(698,27112939559),(699,12550791341),(700,1058442681200550027),(701,8892389116999019921579),(704,2435231451799701569542),(705,8966203116540420317386),(706,1089970623277113431),(707,133057081778349),(708,9150670557827942449320),(709,990858444381224992),(710,127005875388566),(711,4132521059414798778384),(713,9187564032778806075537),(714,1581243),(715,70372435574806),(716,932356183070220359),(717,3547447),(718,6862846396840844943391),(719,1531947),(720,132506923434160),(721,8043618165941666365471),(722,80273610948709),(725,1085474174636761245),(726,15052993573043837698114),(727,3547457),(728,1099011915513651410),(729,8670811988390866698375),(730,136904432779432),(731,14647165200672710262850),(732,3285323),(733,14942313105852063088706),(734,504460889471647778),(735,120408737693750),(737,80273610948638),(738,1121528264047395029),(739,454634856505781752285016908601761049657410),(740,1035908187906162790),(741,576524531696156754),(742,3023183),(743,1026923531123081358),(744,8929021365024385925136),(745,2744448),(746,3514703),(747,113812338901051),(748,842269349196734603),(749,10738704477),(751,12618090910408166268950),(752,316947410068982056475947171862),(754,8744815162209313816770),(756,1585333594590093344),(757,136905372082206),(758,1044962120431968425),(759,1026942224498704541),(760,3514715),(761,12550840490),(762,1040455772025577647),(764,596758131740044746872449204366),(765,1085495065290580110),(766,3022976),(767,1085496717980950733),(771,136904499888299),(772,3449191),(773,3481959),(774,1504245711217238030),(776,14765236369),(777,12322888959833657188366),(778,986388379388526609),(779,132505110683753),(780,8855274888140710928435),(781,3481963),(782,136904701403248),(783,9150449830856451424272),(784,11437499272096353927190),(785,132505111232685),(786,1080944184179867760),(788,130304208887976),(789,1802357),(790,15839289450),(791,15680196381248863199246),(792,3416435),(793,1085497268072218825),(794,35063091961364546388115530),(795,188030850195478),(796,85771705991302),(797,16711909557),(799,74962256293718160435437736),(800,1116972981198831736),(802,544999332760969248),(803,38688873214956512337248288),(805,1053922586415644778),(806,8560329705974331457736),(807,3416427),(808,120956816351377),(809,932341339932188702),(810,3408000),(811,3440768),(812,3473536),(813,963872582959571002),(814,15705358563),(817,8670762443290964123663),(818,8633913992795529773222),(819,9150548929847785488473),(825,1040445325121503367),(826,129754922918058),(829,108202698242201286385262615),(836,1117010367815032890),(837,1085496717980688559),(838,8633913992243559088167),(840,1026926829993549984),(845,4722830402015615115286),(850,111834272093205015993049138),(855,9003105606939157643476),(856,10537279581),(872,13758734493),(873,132506990485680),(875,819735405792378934),(877,837749804301860922),(879,864771402066083904),(880,1026919683100868776),(881,132505983885488),(882,199027308986435),(884,927821796849270862),(885,100615448510550),(886,846853145309220564801958363154),(888,981864992377716826),(889,3288653839),(890,133054799429718),(892,16309256405),(894,134156727894237),(896,12618090910408166268998),(898,16376537323),(900,1012721393541574235948188950542),(902,4464634540574997348384),(905,66526359715872),(906,7969898749689358090385),(907,132506923434153),(908,16309256373),(909,16309387445),(910,66526359592992),(911,596757225045801650684908077250),(912,1933493),(913,131948912058401),(914,1094503917571096746),(915,15089733922307694649350),(921,1058470171944280203),(934,71032730672954528108724358),(937,72846193157825370428661928),(961,12886179873),(962,70373106647072),(973,1896079222515712050),(974,1053963273715146890),(976,864771402066083873),(982,113262583201825),(986,936862535503691847),(998,1035926881885814886),(1000,3506368),(1002,864787895008952353),(1009,126456722931745),(1018,1504264403250921542),(1019,1026942225639678146),(1020,203417369329699),(1021,126458468450406),(1022,136354073100408),(1023,16309264599),(1024,3449209),(1025,1094503917638443206),(1026,1026940026482163906),(1027,12322933991431280402446),(1028,13208413754460270772294),(1029,70729798237272470224715911),(1030,1585315452715278367),(1031,13872496542763753201752),(1032,3383424),(1033,111829881547431942942285874),(1034,70376865300568),(1035,1693423836756484184),(1036,70374650413088),(1037,70730204155683842242002974),(1039,1085468127255675049),(1040,9150670557278186627245),(1042,3088512),(1043,544999334170386520),(1044,7505090787060779112545626662371378),(1046,12987084355170455969824),(1048,7084360466806669058079),(1049,109412029908202684592807978),(1050,3547423),(1051,15369502753),(1052,1085495067505189009),(1053,12987084355170120368160),(1054,1049465170840576134),(1055,16308986003),(1056,3506304),(1057,108205613165563492789141574),(1058,136347495653435),(1059,105563586428961),(1060,69520134529876093897367686),(1061,1026923531458674856),(1062,8965991420966902775942),(1063,129208119345182),(1064,8670987648019868377263),(1065,133603750527158),(1066,16375980203),(1067,132506923630800),(1068,1044962122311065775),(1069,559606930624056423382736355374),(1070,132504104591517),(1071,132506923581642),(1072,8892389113699881304268),(1073,1121530463808848073),(1074,72846414644858892733243558),(1075,3514721),(1077,3481935),(1078,136905506963666),(1079,4722830383871055749134),(1080,3449143),(1081,96218407903247),(1082,128655746220065),(1083,105565598990369),(1084,119859653066785),(1085,1040432131049119914),(1087,100954161428869262558674958),(1088,229),(1089,1876188),(1090,3449175),(1092,1765467132109578246),(1093,2029367045683685801998),(1094,7158178969948368552070),(1095,1040432131183337622),(1096,1026942225773822146),(1097,136345415245854),(1098,1117010367546597430),(1099,1544783056068943903),(1100,14315123807345938333762),(1101,12953542828),(1103,1058448728581857446),(1105,1094504467595583658),(1106,3383631),(1109,136905507012824),(1112,1085494517078286505),(1114,132504104575136),(1115,1044962120432017583),(1116,1040432130981970062),(1117,15503745190),(1118,12550791307),(1120,1053905541636317214),(1121,1080983771161509969),(1122,124807523197085),(1124,842269899086766219),(1127,132505715417264),(1129,14942272563556993196038),(1130,10738704531),(1132,3449203),(1135,12550856851),(1136,1085494517279613073),(1137,132506923376816),(1138,1532085),(1142,450396248902615046),(1143,121510666248348),(1144,12550594707),(1145,131955220422686),(1147,1058470169058599051),(1149,132506923581610),(1153,13651108582383788974135),(1154,1117027414004408500),(1156,58034896359533268515733537),(1157,8486322025257252274310),(1159,75264598451605360051028162),(1162,1802349),(1168,12550815787),(1173,13651108587333000773682),(1176,1094477526070509718),(1179,16308986039),(1180,1526756559844163590),(1181,15772115083),(1182,136905573990569),(1183,932341341542989959),(1184,1094498968359362743),(1185,70374918914080),(1186,4722848418613416312911),(1187,8892393620597372199057),(1188,127007620407462),(1189,16712098012),(1190,15772115119),(1191,819754099772031030),(1192,1121528813870252208),(1195,132502963167313),(1198,129207784562893),(1199,819748596777140255),(1202,576509136654090262),(1203,1998941),(1204,1121530463808970968),(1205,16712098028),(1206,136905507045596),(1209,1026923531660001430),(1210,1085463729074946190),(1211,70730536080009972552138919),(1212,7302553858654636807934968194465862),(1214,981884778284761119),(1215,981886985562406943),(1216,12550856885),(1218,12322934004626561294410),(1220,1121528814205984976),(1223,1085463728604979342),(1224,1044962122311000233),(1226,842273746773524627),(1229,252563344724350999822212415494),(1230,1085494518957547718),(1231,1085494518957662409),(1232,1933405),(1233,14462706768234112671750),(1234,132506990485703),(1235,71032730812578762820239498),(1239,133606502326451),(1240,100059920646177),(1244,106114483224721),(1245,12618036865563303231567),(1248,15772385453),(1249,16376537261),(1250,10537304209),(1253,3506241),(1254,14765400237),(1256,1089970077414260850),(1257,8560329705972183711912),(1258,8929061901822569136274),(1259,12618090908207934595091),(1260,8892357580805304238225),(1261,1121521666105114818),(1262,846849518089030855946956030024),(1265,34155844131274919848198178),(1266,10551929453568162258958),(1267,601707171482019217629267410998),(1268,1040428282691272873),(1269,12953419830),(1274,15200693639617622704176),(1276,131955220938833),(1278,873801143792361606),(1279,8966135548799832473746),(1282,8523413684433464967302),(1284,14698127477),(1286,111829918476942290041921591),(1289,1396179110363324454),(1291,127008760782983),(1292,1121528813870399654),(1295,12322888959833724805134),(1296,111225898279992691517685777),(1297,4722722293080878473238),(1298,12617969311018801094687),(1299,12886081569),(1300,1085496717980590253),(1301,7674710322557778927647),(1302,806214707882418207),(1304,8707921674059747000488),(1305,106114617442449),(1306,8412526042313250930856),(1308,98967590600734),(1310,136355684122804),(1311,842272098110210078),(1312,864790096045736000),(1313,7084391996402578030656),(1314,100948589850123809736286222),(1315,8523413693231168536710),(1316,1094503917571063974),(1317,1094503917638443174),(1319,11745444009),(1321,1117025214175502509),(1322,129207784300717),(1324,132506923630768),(1325,12322906976431257542726),(1326,12322906976431257542670),(1327,12148015261),(1329,9664208929),(1330,9187573047676253159636),(1331,7600878270131204579382),(1332,8486321992267675230262),(1335,1058470170803527855),(1336,1040455770549117063),(1337,792729753027223687),(1338,7158124922353115865231),(1339,136901748424734),(1341,1585329197416046624),(1344,1085466478122246174),(1346,16711516190),(1347,16308986037),(1351,1914091969341636678),(1354,120958427070621),(1356,8707921672962785788108),(1358,13208386729564038815782),(1359,113260167823441),(1360,8744810635517526139046),(1361,4929100957977402469016370397888576),(1363,96768767614991),(1365,72846414752945283790135462),(1370,9150666051479267508390),(1376,1116991675178483832),(1377,13355924648408021327914),(1378,16175038637),(1380,13651113095330339184727),(1383,124806650757288),(1384,8412557571359201657000),(1386,13872528070710125273191),(1387,1085463728873414798),(1389,8634121186418619629703),(1392,1396179110363324438),(1393,576524531696025650),(1394,1026919682631098536),(1396,927840490828922958),(1399,75264524642109965081100456),(1401,8486484121854260568154),(1404,8043438017558255984671),(1407,1597596),(1411,1085495067438088337),(1412,12322780866295170981919),(1414,1396163716931960863),(1416,968380583989403786),(1419,136903023493198),(1420,1067480117562171565),(1422,14765236371),(1423,4722722284834474082321),(1424,1121528812326428817),(1426,102816284008587),(1427,70372704051222),(1428,1914089222441812010),(1429,932341891634380939),(1430,8523413693231168536719),(1431,70729798237268071574225031),(1434,12953452701),(1435,579425760714622238660811366566),(1436,14351864157160289329175),(1440,96768768688143),(1441,11878801440),(1443,136905507037357),(1451,73450914551752541345202310),(1453,129206173704365),(1454,842269349196734606),(1456,8744810635517526138919),(1458,824254950418817166),(1469,8892357580804700258461),(1474,1067432284041068560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff40c384f10779 0xbf4430435f811a 0x12a410f814685fb 0x127420083fd1532) (w 0x30417e87ff06be 0x10041fe84d3007a 0x252a060c7ff1296 0x90c06042fd8ffe)) (q (w 0xd3a1afc3a909ca 0x133c25589d90576 0x12ca1a7c2630996 0xc154827b1276) (w 0x5d412280c08753 0xbc14380b5094e 0xd3c1d4884d053e 0xf4046836904c6))) (q (q (w 0x13bc20083fd09a6 0xa7e23881758182 0x226c0c787a11115 0xa7c2e186e90dae) (w 0x10041fe84d3007a 0x250427781d103de 0x5d41d680970182 0x53c0ab852709da)) (q (w 0xd7c08d87ff02a6 0x1ec36b41758182 0xe9c17e81ef0c82 0x13bc0e880c11282) (w 0x5c41d284e709e2 0x1eac23a87ee80f7 0x20142558815031f 0x5c43c1807b0012)))) (q (q (q (w 0x13c41d784d3007a 0x10043ff852705fa 0xe94122816b09ce 0x1ee06083fd02ea) (w 0x3820f7c11b1135 0x5d40f7807b018a 0x1ee00080c10ffe 0x7ac293817f054d)) (q (w 0x442582a502be 0x23401e80c100f6 0x1ffc1fe840109a6 0xf42718524807b) (w 0x6ca03dc2430ffe 0x2e40f8408d8836 0x44402e83510596 0x111c0a183ad0156))) (q (q (w 0x2014143819b0886 0x18a42ab84e109fe 0x149c29284ad0962 0x421582690802) (w 0x2b3c32e807b07fa 0x1ffc4e687ff007a 0x23203dc03d159e 0x1004000807b139a)) (q (w 0xf456787ff07fa 0x2364e0865c80f7 0x148205ccb190a4d 0x1ffc58c888f09c6) (w 0x1982060c0b10002 0x1adc062c6cb0352 0x1ec060808c82eb 0x1ee01e87ff159e))))) (q (q (q (q (w 0x149a046c1b514e5 0xf43ff81970916 0x1ec0a7807b036a 0x133c24583068183) (w 0xf0411341b3899a 0x7be22a853483d7 0x17920f8c6b70d9e 0x13e44b681eb08e6)) (q (w 0x1b2c0d481f103d7 0x1adc363866111e6 0x10ac13487ff0802 0x289c01e841b00f6) (w 0x9a43ff81ea83e3 0x7ae03d803d0856 0x89e3ac81a90a6d 0x1f143e481a903dd))) (q (q (w 0x95411380d10f82 0x1a044128ad483df 0x9040f786850cfa 0x13c420d81710916) (w 0x7ac292852709c6 0x289c01e87ff07fa 0x10044fc80c103e2 0x122c11b41eb8182)) (q (w 0xeb20f7c1b7103e 0x1ffc40c83af0b06 0xc40178a2702e2 0xd340ce848f00d6) (w 0x29620f8c401032e 0x7ac0db81f102a2 0xc9c060803d00f6 0x7ac0db81ef0366)))) (q (q (q (w 0x401e841b00f6 0x6ce4bf86b28183 0x7ae060832b00f5 0x55c1a68adb04d5) (w 0x4ec0f5826902a6 0xf4060865d00f6 0x238c0c2403d8002 0x19744bb8b368183)) (q (w 0x8ac03d41eb8236 0x3f4519403d807a 0x1ffc38c803c80f7 0x3f60db8752807b) (w 0x7be2488629092d 0x107c26f81d1111d 0x1b1a0f8c4d30822 0x1c7a113c73b0146))) (q (q (w 0x9a11bc3890fee 0x22044484027849a 0x9360db846e8483 0xa7e178825d0b8d) (w 0x299c11342a58622 0x4c41cf839d144a 0x5bc10e42fd873a 0x6bc0da8a38843b)) (q (w 0xd74032881a8657 0x2014360807f0d7e 0xf9c1fa83f90fee 0xe0c06e80cb0d9a) (w 0x1b14002809111e2 0x1da03fc6bb129a 0x22f403f85c300c2 0xfc19581710f06)))))) (q (q (q (q (q (w 0x47408d889b01da 0x1fe0ac8ac2807f 0x28fa048c0610495 0xfe01f824b91ca) (w 0x1dd21a7c2530edd 0x1e143b8876d15aa 0xd460b888110c86 0xd7e14784131011)) (q (w 0x24f20fdc1fb0195 0x1640d2436989f2 0xda41c340598092 0x13bc51686d6834b) (w 0x4c3be86bb1282 0x9a40048267001e 0x204c3f0438782e2 0x1edc3f687c50fce))) (q (q (w 0xbbc17b8480874b 0xbde1fb86f885df 0xea63ab84130ea9 0x20621deca690e79) (w 0xa9c00043c1876e 0x13c3178566886f 0x2902223c3570662 0x61442b4449842a)) (q (w 0x1d9c10d84dc830b 0x11be1ff821b0e8a 0x1b7c00080690b65 0x762238c21b08de) (w 0x1b743af81ff0112 0x11ce10d8235002e 0x10840a2830b1051 0x86c0b88473126e)))) (q (q (q (w 0x1b7c237847107fe 0x220c21741458436 0x1f5c56487ae8617 0x10be21484230f7a) (w 0x289a1cec3b70739 0x20ec3f2446f8436 0x5c43c244718f66 0x4fc0ce81a10436)) (q (w 0x11de440897288e7 0x514000806908e5 0x5162378003000a 0x10b4109815715a1) (w 0x11ce10a83648427 0x1f643df86670e01 0xa2423981230f62 0x2b401d8931006e))) (q (q (w 0x6745ae88410786 0x409f893f16ca 0x18c1ff821b02e2 0xe7a0a2c223028a) (w 0x142ad448b8786 0x94c0d08180891f 0x32c1c480748937 0x1dc03c8341012a)) (q (w 0x18c01d8783106e 0x86c00480ed08de 0xc4054063815a 0xc033884880eb) (w 0x285c0a1818880f3 0x112c0ab8ab48197 0x112e056848e8713 0x11be2a28acf1431))))) (q (q (q (q (w 0x185a24ec25706d9 0xa6c18a44a3864e 0x28820cac049032a 0x2b0c37d429b8b9a) (w 0x278a082c1050212 0x24e41b344a78672 0x12ae07b88d486cf 0x12c614783b70741)) (q (w 0x2f42a8881113e9 0x19920d4c1a9067a 0x1682259c11b02a2 0x161437a40c18182) (w 0x12f653d840b0f52 0x1dcc35480f909f5 0x15aa26ec00101e6 0xcbc0d544e38092))) (q (q (w 0x16444a687e914ba 0x1f1c06888d30eb6 0x1ee420083fd0f52 0x1e4c38180a3013e) (w 0x21ac07480010306 0x36a0d5c0bd0cb2 0x6ac06dc741043e 0x1dcc26e80bd0f0a)) (q (w 0xfd43e341ab89f6 0x239406e875b01a2 0x138c0ce40dd8126 0x6ac06e89d1029e) (w 0x137405e800101ee 0x76a06ec6a90d06 0x124025819d024e 0x21c400087930ad6)))) (q (q (q (w 0xf5c156414f8cae 0xff43d487c70c1a 0x3a405187b90802 0x196443584dd029e) (w 0x37411a80db017a 0xd5c522840e81b7 0x1ea424987b9009e 0x3443e383ff07fa)) (q (w 0x21ac2b480db0eb6 0x204432c88410bee 0x37403784dd017a 0x8bc3c2877281b7) (w 0x1ea4027801a81bb 0x1e143dc85d10802 0x156406e87f1076e 0xbe426082b70176))) (q (q (w 0x68400087d70f26 0x204431385f70aba 0x20641be865910d6 0x6e05e84dd0aa2) (w 0x2744354809301c1 0xf9c00d87ed036e 0x36c26e80010aa2 0x12c2a4401b817a)) (q (w 0x1ee406785ad0e12 0xcdc1ff84010f8e 0x1e4c38186830926 0x2742025c4dd0fae) (w 0x6f40da87ed097a 0x137400084050096 0x21042b488110bee 0x12e00d80bd01b6))))))) (q (q (q (q (q (q (w 0x6d407b8a9513a1 0xbb43ad40dd8002 0x1f1c0db80d113a2 0x124c19e83ff0fda) (w 0xf9c35480dd0d06 0x36c00d804b1286 0x6e26e80bd0002 0x12e23a832f1489)) (q (w 0x3a402585ab0fd9 0x1ee41ff87a90d52 0x1d6c06887c707fa 0x1e54000801b0aee) (w 0x2f432c886b09ba 0xc3c20b80c68097 0x18142ee86ed051e 0x1543f481590e4e))) (q (q (w 0x12c2b5866300b2 0x1e4c3818657110a 0xffc3d480cd017a 0x3443e383fd0f72) (w 0x400d85770eb6 0x6a4341404b89ba 0x6b40d787ed0ee6 0x137400d804b0362)) (q (w 0x11942bd401b8002 0x12e0db81c5047e 0x1b3205ec1f7111d 0x5044ca401b8036) (w 0x3760aa85ec81b7 0x3861278171164d 0x11220a7c4c5060d 0x5040cb821b16b6)))) (q (q (q (w 0x6a645c8045149e 0x1b7a0cac4530329 0x223c054821b0352 0x5bc05486de8353) (w 0x2b4447821b0352 0x174c403416f911e 0x21ac0ca84c08353 0xccc40886590c4e)) (q (w 0x175c3b141958342 0x22e40d7866d032a 0x3f41b28a410ee2 0x1d143b5817103be) (w 0x1c3c4a6815302de 0x1c1410e41958436 0x7e40fa810f023e 0x5043b08153032a))) (q (q (w 0x1c3c4a6844b02de 0x87c174410f8436 0x1dac087819703ee 0x86c387816f0282) (w 0x29c40ab8aa2821f 0x6560a0821b032e 0xd94520817f1145 0x106c0f0819502aa)) (q (w 0x50410d876b1496 0x86c387810f02de 0x17d418e84cc821f 0xc520aac1410712) (w 0x1d8c32c886b06b6 0x5040b8838902aa 0x108402485f50512 0x88c10d870f021e))))) (q (q (q (q (w 0x43c0a081931542 0x291a0aac21b0e1e 0x27542eb816f8162 0x55429d80030016) (w 0x43c21081410e8a 0xc20aac21b0e1e 0x2b4410989fd027a 0x1dac3b0815502be)) (q (w 0x43c21088590282 0x45a09ec21b0e1e 0xd320aac1770152 0x1dac3b0815508e6) (w 0x223c019820b0486 0x43c21085f5027a 0x4f610d870f0282 0x7a445c806702dd))) (q (q (w 0x50409e810f0842 0x4620b7c21b0e1e 0x6c4520816f0152 0x5040cb8761156a) (w 0x43c21081e90722 0x5be10d870f027a 0x1d8c336829b100d 0x2a436f806700ba)) (q (w 0x7fc0b7850d10b6 0x2164229843302e2 0x10840f485f50512 0x68445c8049021e) (w 0x1c3c0a0813d032e 0x88c1c4416f8436 0x5bc44781f701fa 0x1dac210813d032e)))) (q (q (q (w 0x86c087870f0282 0x7b4054888e827b 0x1a4033816f8dbe 0x64e10d870f027a) (w 0xd340d882150019 0xac3b5806b0357 0xb4405d41df8436 0x31c39383b90766)) (q (w 0x5c01e87650a9a 0x6540ac8aa30822 0x1d140fb80fd032e 0x55c0ef8931111e) (w 0x1b743b5817108a6 0x43c3b787690ebe 0x4f435b81930ec6 0x86c3ba870f0282))) (q (q (w 0x1ac10781aa802f 0x1dac00b88b7005e 0x86c0c9870f0282 0x6c44a48304802f) (w 0x85c110846f086a 0x1c3c0a0876b002e 0x26ba00bc21b0326 0x29c422f888f1542)) (q (w 0x5041a686df0062 0x86c09e810f0e1e 0x114c2fe8a208063 0x656336877102e2) (w 0x65445b82890351 0x1dc438781710342 0x19b40c98763002e 0x64c14c80310436)))))) (q (q (q (q (q (w 0x5ec0a981ce802f 0x50400b819d1172 0x1122018c21b0e1e 0x6740bd8031036e) (w 0x1c3c0a080171172 0x173c29d40178436 0xc6024821b0ed6 0x5ee10d81530891)) (q (w 0x1adc027833b0ec5 0x19b4018816b0e8a 0x5c02488b90282 0x5e10d810f0e1e) (w 0x86c38781af02f5 0xe2c0b74031802e 0x4f400b8031069a 0x5e10d870f0282))) (q (q (w 0x296a018c4b3099d 0x3b403e410f8ba6 0x5ae524801a827b 0x5be1f483eb1131) (w 0x5ee334804f0e61 0x64e342804f0f55 0x656134826514dd 0x1a120d4c7130d9d)) (q (w 0x103a0d5c6cf01e2 0xc52341cf8a5e 0x1b6218806c83bf 0x6a0f0c0390999) (w 0x1b4c01c41e989de 0x134c51e4039899a 0x7de2b0878883eb 0x5c20fcc3550915)))) (q (q (q (w 0x6fc3e4405f80be 0x43a0b8c05f0fd6 0x15fc14985b7083a 0xb54063815d0b02) (w 0x57602f86570c12 0x1aaa0dfc8df0e85 0x28c0df40fb81f6 0xff43dd836d0ad6)) (q (w 0x124367829901f6 0x17432040fb80be 0x15dc4b941bf80c2 0x2c7c04b80a30e86) (w 0x1a143d586cf0fba 0x1eec07d81bf0356 0x5c207dc05f07fa 0x25343d580490662))) (q (q (w 0x6f424e41ab81f6 0xcbc3f7420b81da 0x1eac02481710416 0x6ac342894d01f6) (w 0x25141bb89428417 0x9429c816f1132 0xcb4194886b062e 0x1240b886590ad6)) (q (w 0x1b3c38387db0f2e 0x1fac07d87c905aa 0x6fc04187ab129a 0x17c10581ab0d0a) (w 0xf601e801a804b 0x20e35b80c50431 0x6bc0da88310655 0x4032840281f7))))) (q (q (q (q (w 0x6d40d7812482e3 0x6fe093823a8357 0x6a105c5010035 0x13ac00d421389ce) (w 0x87620d801a842f 0x1082110c4d30a15 0x138400d424f89a6 0x94e02f82528527)) (q (w 0x103a0f9c4d303e5 0x17c205429980be 0xab627c801a8537 0x6a174c05f0a29) (w 0xdbc00d430586d6 0xc3e02f84be860f 0x103218ec05f0975 0x7b400d433380be))) (q (q (w 0xcde02f84c083db 0x107a19dc05f0ad5 0x134c482433d89a6 0xdae02f894286b7) (w 0x165a1b7c05f0c8d 0x200c00d438980be 0xece02f88108723 0x14aa1dcc05f1029)) (q (w 0x17c32b440b80be 0x103e02f8654881b 0x1962208c05f1081 0x17c4a2441780be) (w 0xe161c2801a8837 0x6a1f7c3ef0035 0x25ac00d44198832 0x107e357801a883b)))) (q (q (q (w 0x275215ec05f0579 0x17c40c442189a6 0x117e27e801a8893 0xb02239c9e70035) (w 0x20fc00d42c180be 0x124e02f85ca8917 0xf6224ec05f0aa1 0x27fc00d43d989a6)) (q (w 0x12ee487801a8967 0x6a25ec94b0035 0x1c9400d42a18542 0x4d602f8134897f) (w 0x21ba260c05f102d 0x17c51144dd80be 0x138e02f85e089c3 0x2c7a145c05f0515))) (q (q (w 0x4a400d44e580be 0x61e0c3801a8253 0x6a19fc33f0035 0x17c1df405380a6) (w 0x139e2d8801a877f 0x1532274c4d30b0d 0xdec00d44eb80be 0x23e269808e86f7)) (q (w 0x29a1c1c3830035 0x79400d40a780be 0x13b65a3801a83cb 0x6a277c8530035) (w 0x17c1c0426b84d6 0x6600c801a8703 0x6a27cca650035 0x22ac00d44fb90da)))))))) (q (q (q (q (q (q (q (w 0x13fe543801a89fb 0x31a280c05f0d35 0x17c22240c780be 0x142e02f882c888b) (w 0x6a288c05f12c9 0x17c57145158dfa 0xe9626983a48a2f 0x6a0d2c1a50035)) (q (w 0xe1c00d45218e32 0xda61b4801a870f 0x6a1a7c05f069d 0x17c23842f785ee) (w 0x10be269842e88e3 0x112a247c4d3091d 0x17c24d444b89a6 0xf0602f83c08937))) (q (q (w 0x43a269cb570035 0x1c6c00d405f80be 0x47c17681768037 0x48e0918508821f) (w 0xbb620b84131651 0x186c2228af30905 0xedc3e44483882e 0x1cf422287308a13)) (q (w 0x25c44782728a57 0x115622a8a9c8a5f 0x1d2a29ac3e706d5 0x1cfa29bc75908ea) (w 0x2214206454d88ea 0x5ba2abc5df0aa3 0x15661b582af0a72 0x8bc39580f3101a)))) (q (q (q (w 0xebc39686d50e6e 0x1c4a2adc3b30bee 0x155c04d80a10ab2 0x156c3a180e50ab3) (w 0x28404d83c3041a 0x1cdc00e85570822 0x1acc1d7872d0daa 0x26e444d40e58e6a)) (q (w 0x3cc078872b0cd2 0x156c2ed836a8ab7 0x156e359868f075e 0x15761d7862b0771) (w 0x27aa2b0c5f70531 0x19a44d8872b025a 0x85a096c68f089a 0x87428a444d83a2))) (q (q (w 0x15ae1aa82128acf 0x15fe3138915061d 0x636423818d06d5 0x3f41b945818bde) (w 0x2413184ef140a 0x118c2c045838dc2 0x70c0e081b113a6 0x160c01e8039003a)) (q (w 0x74c370852707ce 0x7a415684310416 0x10c6193849c83a7 0xf9c0e181c10319) (w 0x182c20b458187ea 0x742c086d28b07 0x48444884ad03fe 0x1e0c3224581807a))))) (q (q (q (q (w 0x270c27884ef0b2a 0x16043cc83fd003a 0x149c0ff83e707ea 0x1606256841d095a) (w 0x70c1b2849b0cd9 0x1274193833109a2 0x11b4090811b023e 0x137224dc40b0b5e)) (q (w 0x6840d8802900a2 0x224424d80c880a3 0x4841f383f50d2e 0x13762c084e9095a) (w 0xf9c26e83af0535 0x251a14dc3b30bee 0x211c14d434b8696 0x1a5c448846d0696))) (q (q (w 0x13a41fa84ad0242 0xf6425685270b02 0xedc1dc429b8b02 0x148c1b684f1003a) (w 0x7fc07688b5095a 0x13741ec803c89bb 0x1374123878289bb 0x1de403f818089d3)) (q (w 0x5430d81c30986 0x1e2407a8413082e 0x1e0430e862d0ec2 0x107412384b50012) (w 0x11b41a54015895a 0x1fc2f78ac480ff 0x5451384ad0242 0xa6c26e824709d2)))) (q (q (q (w 0x10340ea879a802b 0x18b43c487490826 0x1fe25684b50c3a 0x46c03981b115dd) (w 0x91c256849a80e7 0x248406341818192 0x1fc0f982d50826 0x4c3c0862d0f12)) (q (w 0x148c27881810bde 0x48408f81ff086a 0xa6c256841d002a 0x1fe0648ac507ce) (w 0x1fc19383e70939 0xdaa03fcac5002a 0x2b141f3807f075e 0x26944ce407f802a))) (q (q (w 0x7ce03f83d88303 0x1fc1a5ca530001 0x2dec218863280ff 0x9a413381d28863) (w 0x12b40f9852303fe 0x54090807f0862 0x7cc29383e705ee 0x9dc1fd407f895a)) (q (w 0x74c47781e083a7 0x12b42938523071a 0x70603f829b0382 0x74e5868a130d69) (w 0xe20f0c1611655 0x5425687491686 0x79e09581e683e7 0x9a608d815f054d)))))) (q (q (q (q (q (w 0xa4095843b03cd 0x7fc25a8b4304d2 0x136c083840d0c12 0x12b40f9852309e2) (w 0x5620688d9002a 0x2184316830906e1 0x12b4090847d0726 0x14641a1823683cf)) (q (w 0x12b409080c90f4a 0x14433f40c98f1a 0x1e3425680390b26 0x149c29185050192) (w 0x143425680150826 0x1a4c14d833d03ce 0xf6435181c100fe 0x79c352401580fe))) (q (q (w 0x12b429183d909e2 0x75420688d90d46 0xa6c03f833d002a 0x6144778526802b) (w 0x4840398461049e 0x7fc00a83d9095a 0x7200ac07f0536 0x7040ff803d031a)) (q (w 0xc0c26681c307ce 0xa6c291838d07f6 0x12b420e807f0a4e 0x3443294015802a) (w 0x289a028c6f10db6 0x3c3d04073844a 0x5c44c7407f8012 0x3b446a40c98002)))) (q (q (q (w 0x89411580108243 0xa1c020848c830b 0x1b8a0c6c1cb13b2 0x1a840c241c18396) (w 0x86c096824709ba 0x32090c1210f06 0x1da0c2c2250456 0xec0c6838f0056)) (q (w 0x13740c286390012 0x91c0e581c1025a 0x1e0c0d386a10436 0x168a015c12101da) (w 0x226c1fa81210a66 0x4b412384dd0056 0x91c26e81850436 0x28aa03bc21b025a))) (q (q (w 0x1f8a0c6ca270082 0x2dc103829d0256 0xb2c20580330b36 0xce3908097098a) (w 0x63405bc1bd0001 0xa1c51389d9144e 0xfdc1fc812100fe 0x289a03bc0770056)) (q (w 0xaf420f418d816e 0x19743f1851f0f5a 0x63425b84d1160e 0xb0c1e382c701de) (w 0xa1c1fa86c1075e 0xfdc35d89d907f2 0x63603b802b144e 0x8540fd80330259))))) (q (q (q (q (w 0x2040de8a810052 0x289c4ec8041031a 0x1aec143812101da 0xac1fb83f900ee) (w 0x61429985c28057 0x86c123812d09ba 0x220409080770056 0xce23384fc8057)) (q (w 0x14b203bc22b1471 0x21ac20b4081876e 0x616278844c8243 0x12742ea83750b8d) (w 0x11241d883b50822 0xf44096872d0e6e 0x11f419783fd003a 0x7060508334831b))) (q (q (w 0x12841f78181050d 0x1ce4397821d0bfe 0x17a419481c08303 0x1b5439b87430782) (w 0xff400e812d0e5a 0x26ea0e0c41110ce 0x22540e0850b06f2 0xff400e812d0e86)) (q (w 0x70620888670786 0x12ec15682c310c5 0x60439d81c10942 0x1ce4397818d0e7e) (w 0xf8429441818e52 0x1264278841909ce 0x1d0c19783cf0e1a 0xe64096873f0542)))) (q (q (q (w 0xa3c39d839108a6 0x60414483fd003a 0x145148a04831b 0xe1427384b300da) (w 0x17fc2318287060a 0x5ac1c88151031a 0xa24147873b043a 0x7439c872f0302)) (q (w 0x1cbc4ed406d87fa 0xdfc24941518e72 0xad417f416b86b2 0x6361ae89dc8303) (w 0x70619884010e61 0x1d0c1b583e70ab9 0x54609683af02a2 0xebc14081c10891))) (q (q (w 0x11220a8c151025a 0x5441e480e50c2a 0x4b41d780f70cd2 0x30a072c55b0d1e) (w 0xcc439f8669037a 0xc9c1b583e708ea 0x16fc1d7812d0892 0x1acc4be80010d1e)) (q (w 0x1932061c0e50e52 0x1cc2072c27f085a 0x10320a8c12d0a9a 0x58c12741c191b2) (w 0x6740cb8b2d0387 0x79e0a08a350397 0x7ce13a847b03ed 0x7120fbc5350a49))))))) (q (q (q (q (q (q (w 0x2712025c04b049e 0x10ac07241ff8126 0x5e0e3801681cb 0x2cb2072c0e503cd) (w 0x65c0ce816d049e 0x138c1f3856c838f 0x25a40fe846e83cf 0xd8a11bc1b70362)) (q (w 0x127c2084247876e 0x9fe44b839e84ef 0xa1a140c2930a49 0x220400842879102) (w 0x36440800c8023 0x276a003c881000d 0x220451a42939102 0xa764408a308537))) (q (q (w 0x2d2150c88115c9 0x22041f840b59102 0x79644081e4856b 0x181a15ec8810bf1) (w 0x22044ec42c39102 0x4964408124858f 0x1a4200cc8810031 0x22041b242cb9102)) (q (w 0xbfe440834085ef 0x4da19ac88106e1 0x22042a241379102 0x69644081a48683) (w 0x6aa07ec88101f9 0x220406041ab9102 0x8de44082368183 0xd9a109c4f10425)))) (q (q (q (w 0x140413b83770116 0xd0e19d8055051e 0x1da1acc1af06e5 0x1a1c03bc0f9044a) (w 0xd9e01f8a6286cb 0xdc63bd80a30c6d 0x974014815b018d 0x1dda0adc74704c2)) (q (w 0x1242668317063e 0x564372819b0932 0x103c06385d50c9e 0x98412e825b0822) (w 0x3443bf437388fa 0x56c0dd837286ff 0x2d0418b415b8b2a 0x104406385d502b2))) (q (q (w 0xdce130825d04b6 0x126427a89890f2d 0xc44372832700e2 0x103c2ea864f062e) (w 0x11f412e825b0822 0x6f4337815b0ebe 0x1ae2038c3730342 0x96c3e885d51612)) (q (w 0x56c038802904ba 0x28c13b40298eee 0xa420086b90ef6 0x2642014c25f04b6) (w 0x1c623289e90af6 0xf9c1fa86350efd 0x13c414e85270036 0x30438284a1036e))))) (q (q (q (q (w 0x97c130825d002a 0x51a00ac0290f16 0x5434a401b847e 0x68406040158002) (w 0x984481402984a6 0x48458440c184be 0x1ddc0a3c25d04b6 0x3060e080c082b7)) (q (w 0x15c41ff837f0e8d 0x96c1418049053b 0xa7435c428384be 0x194078866e853b) (w 0x2c340938283053a 0x28c31b85e70b36 0x19ba078c77b0d72 0x13c19384531072))) (q (q (w 0x182c18b83110872 0x28c31b85e310d6 0x1dec130825d04b6 0x1ddc35c80150f0e) (w 0x304078c03d01e2 0x30434587468183 0x30600a80f1067a 0x984078c583087d)) (q (w 0x304388812b04b6 0xc5a060c0150f0e 0x1824435843f154e 0x97412d840d082e) (w 0x4ac078428384c2 0x128c24040f18e22 0x21ac30d84390622 0x96c20684170c12)))) (q (q (q (w 0x543c3826104ba 0x94a095c0c10f16 0x68420585af01ea 0x13241a3866f0996) (w 0x1034304843908a6 0x186c240849904b6 0x3043c58261082e 0x1ddc12e80150f0e)) (q (w 0x6ec3af40f58256 0x114c24c84cb01ea 0x182430d84390902 0x97412d840d082e) (w 0x1e1c060878b04c2 0x543c380f1002a 0xe7200ac26104b6 0xdc2060c25f04b6))) (q (q (w 0x3c635c85510802 0x96c07aca8f082d 0x1e3c078877704ba 0x70426f4015802a) (w 0x54111872c81e3 0x1dec2a880c08257 0x4ac3cb41c1807a 0x6dc0ce412b8382)) (q (w 0x97c13080f08383 0x9dc3bd40f18256 0x4ae12f825b0802 0xa0c02781bd0cdd) (w 0x1d7c35c80f30676 0x86c3c3812b0eee 0x1e3a12fc0150e5a 0x4ac3bb825f01ea)))))) (q (q (q (q (q (w 0x210a07ac25d04b6 0x3c420681d10c12 0x96c07a809701e3 0x1e1c00a872d04c2) (w 0x98412d80f081eb 0x4aa078c0150e5a 0x51c0788777012e 0x1e1c35c80f50e22)) (q (w 0x304111879681e3 0x10043bd84110786 0x56c060c0150e5a 0x21cc07540f58d72) (w 0x3ae2d7883504a6 0x1243c7898f0cdd 0xc4418b87f50662 0xcda095c25d04b6))) (q (q (w 0x4aa0a3c45d065e 0x5439681410242 0x5607880f50e22 0x5600a80c10eed) (w 0x30609f87330e99 0x9e41c281ed0215 0xb5c2dc856281e3 0xbb406382f301ae)) (q (w 0x3d60f18a4281af 0x1332090c13b0381 0xf4201412b858e 0x7060ee875882b7) (w 0x7da0b2c11b02c9 0x7761b483af055a 0x76a0fbc3ab073d 0x21e20edc0150b36)))) (q (q (q (w 0x1fa0eec1dd045a 0x5459c407f8026 0x33c010899a845b 0x155c19d8277076a) (w 0x146a129c01506ba 0x9142bb888d03c6 0x8c40f242438486 0x97610584e684b7)) (q (w 0x6c44ba86290999 0x5940bf841c84bf 0x2154221819e84c3 0x12f415680490a2a) (w 0x13e213cc33b09fa 0xf432e80bf0b8a 0x9e4130815b0612 0x21e40ee82730086))) (q (q (w 0x5920eec03d0d82 0x159437b41658226 0x13ea084c1030212 0x59432e84bd07ba) (w 0xebc000822903ba 0x77411481a483bb 0xedc0e741a5875e 0x9861e087aa83bb)) (q (w 0x9c35581a70781 0x9e61ff8a9f07fa 0x188a141c3ff0d31 0x8c411482b30362) (w 0xf4434f82fa853b 0xa641d883b50666 0x541fe8027034e 0x27e4198829c85af))))) (q (q (q (q (w 0x41ff82d7064e 0x1a3a16bc28304f2 0x1a1c02789e50446 0xb5c30088350cbe) (w 0xff401382790506 0x17ac4794279834e 0x2ce40b7428387fe 0x54224836b065a)) (q (w 0x5bc158805e85af 0x226202fc015080a 0xccc20d832d06ee 0x17dc1c08b3900be) (w 0x21443ef83b305ae 0x1f0419e87a30fc6 0xff401e84010002 0x1cec3638227003a))) (q (q (w 0x17e00a87cb0dee 0xc5c29e832d1345 0xcec2ea809f0626 0x16f2176c0150822) (w 0xc3422442f3865a 0x8041d142fb8a22 0xdd424e42018582 0x16b40998329051e)) (q (w 0xbec2a385490afa 0x1754270833b00aa 0x1522099c0150822 0x541f6430d802a) (w 0xcde00a85ba862f 0x2ea1b4c0151131 0x5429c40bb802a 0xdce00a853c86e3)))) (q (q (q (w 0xb6a1bbc01509a9 0x5447642db802a 0x8e00a802286ff 0x1321c0c015077d) (w 0x542d6404d802a 0x16e00a805a870b 0x7621c6c015094d 0x540ae41d9802a)) (q (w 0x5be00a816e82bb 0xd0a1c7c0150ab1 0x6141c44015802a 0xb419241858772) (w 0x8d4013402d806a 0x7ae08e81ea806b 0xc5a1a1c0a30675 0x20341ba83b50762))) (q (q (w 0x17dc20b886b093a 0xecc2fb43918766 0xf0417984ea8727 0xdc41b442f381e6) (w 0xefe2a580ba873b 0x111a1b7c32706dd 0xdd41c243c78146 0xe641e7c3770793)) (q (w 0xbd41d5409d813a 0x135c10243ab855e 0x1844c7420585d2 0xf76278856a87b3) (w 0x1dc21f0c80f1376 0xdc40b743ed8e46 0xfde030890887e3 0x7ba09eca27027a))))))))) (q (q (q (q (q (q (q (q (w 0x55c52c43f9959e 0x21c457043fb836e 0x4442594405881a 0x1aea20cc10d04ce) (w 0xff457c441b8146 0x82420d80270b86 0x1b6c0ea840d10e2 0x4341318451024e)) (q (w 0xb640bc441b8222 0x44420d872f0bea 0xb66086826504c6 0x17d40bc833f02e5) (w 0x98c08882d90832 0x150a088c10d04ca 0x44411a85a50202 0xf42ca83868203))) (q (q (w 0x170c1ff86f10b3a 0xf60868779021a 0x192c20981a3018d 0x10343a488d9032a) (w 0x170c0ac86f101a2 0x408085c9007a 0x4343bc83ff021a 0x1e340b6859c807b)) (q (w 0x56420b861b1066 0x172401e8001021a 0xc240ad86f10202 0xb0201ec6bb007a) (w 0xfd457f40c7824e 0x434132826707ca 0xf6086803d0203 0x1982086c6190e7d)))) (q (q (q (w 0xccc19888f3016e 0x2de20086bd0726 0x28e20b9c17f1341 0xf9c292815303fa) (w 0x15fa05bc0b702e6 0x23cc24e83b307ce 0x217400041738d96 0xd4c35b81730d0e)) (q (w 0x2cd434341738802 0xadc1df41798d6e 0x26843138499063a 0x12741d983e907d6) (w 0x1ab436186c108ea 0xff435e86cb11e6 0x1b0c2c741958802 0x18320d1c4b50d5a))) (q (q (w 0x60c0cd81a30092 0x1264222800102b2 0xa401c86c90882 0x104420585d50b5e) (w 0x5e435e86c10d76 0xff405b8173032a 0x110c44f40398802 0x19d400d40b790a2)) (q (w 0x5b447d84a1067a 0x8cc091401b894a 0x10041fe84c682e7 0x5e411a834882f3) (w 0xbc424e41798802 0x10442ea83290626 0x6841a98254832b 0x21fc46183148347))))) (q (q (q (q (w 0x133c02c88f703fb 0xd0408581610346 0x10442ea821b0842 0x11da0b0c2630512) (w 0x8540b082638aee 0x133c02c81fc82c3 0x175410d82450346 0x7bc42a82890822)) (q (w 0x584005801105ce 0x9ec13e82bb0442 0xcf4000883d0552 0xbc05a4161842a) (w 0x40b0848f027e 0x13cc0ae402f842a 0xea43ab875d09b2 0x236406887510eaa))) (q (q (w 0x8e449540b5881a 0x2d43e0874f0f86 0x236419d8195010a 0x18a40fa4085881a) (w 0xd540c1808500b2 0x86c000815b0346 0x58c47b89a6810b 0xd040d1808503de)) (q (w 0xbc1d68263011e 0x10040ad833d042a 0x86c0bc803907fa 0x87c05880010446) (w 0x10040fa815a805f 0x223c28d8b1907fa 0x405880bd043e 0x259a017c223005e)))) (q (q (q (w 0xebc1b5821506b6 0xff4200815b005e 0xac41f8402f8446 0xf5c18883130042) (w 0x49c1034085819e 0x2a540d5819d011f 0x19dc1f3869d01ee 0x4024804f01d2)) (q (w 0x102c2cd803902f2 0x2641ce40b187fa 0x2c419d8195013e 0x10442ea808506fa) (w 0xe40bc849d0892 0x15dc16182448133 0x8bc3b3804d0e9e 0x21404c85e90f92))) (q (q (w 0xff401c81790002 0xecc2fb8449093a 0x1cd204cc4110baa 0x5e40178099010a) (w 0x175422483fd0072 0x1b52042c49d0822 0x26608381030406 0x12043a8801b0f9d)) (q (w 0xaac1e981d50572 0x1cdc3de84d909b6 0x108c213827104de 0x2640428429084a) (w 0x166c46c861b06fa 0x105c24e84490c4e 0x41d9840b081a 0xff40ad8179005e)))))) (q (q (q (q (q (w 0x5cc4a7401b8802 0x1a3c0a7823f11c2 0x1cbc2d0852b02b2 0x133424c84cf0e6a) (w 0x10041fe8001037a 0x1cfc19383310cd2 0xbc0bc801b065e 0x2140be895e810b)) (q (w 0x1cfc33481bd099a 0xe401780010e6a 0xcc4197832707fa 0x16aa042c1790036) (w 0x34429f87590e92 0x2660be817f048a 0xaca04fc0ff0535 0x27e04f81bd036e))) (q (q (w 0x1dc4058c58f09e9 0x1bfc02b822b016b 0x40c187ef0fa6 0x6dc0ab84ce80af) (w 0x6f415940ff864e 0x402b80ff0536 0x15e19780990662 0x7ec07b88ef021d)) (q (w 0xcf446488511622 0xa9c1fe840102b6 0x6f44678275023a 0x3dc29f40998002) (w 0x2c4207fc3fd03f6 0x26407f80af04b2 0x11e413a88cf0592 0x40de811d054e)))) (q (q (q (w 0x26447081728133 0x6c02b8327099e 0x5e40178001037a 0x1d2207fc3fd0072) (w 0x14fc07f88bb090a 0x133c04c840b0b36 0x15c1938001037a 0x56c0bc80850036)) (q (w 0xe4017840107fa 0x16406782ec81ff 0x4c3c6803d05aa 0x16620b861b020a) (w 0x462081c3bb06d5 0x2dc464805903c6 0x264219838b01fe 0xc9c00081bd099e))) (q (q (w 0xe5400d808500ae 0xff401c8179005e 0x267c33e40598802 0x120432f841302e6) (w 0x12845c2824f05aa 0xcc419780590ce2 0x15c24c84170c36 0x56c01c81790036)) (q (w 0xda202cc40107fa 0x26611682d70776 0x1f4c37f82250169 0x60c02b80590fde) (w 0x6c198832f0002 0x15e1fe803902f2 0xc341f881030175 0x26419d8055019e))))) (q (q (q (q (w 0xcbc3f787d30dfe 0x187a02cc329065a 0x13340d081bd0376 0xe4000805700b2) (w 0x5e400d8331064e 0x6f414e4057810a 0x6c19883270002 0x18a202cc17900ae)) (q (w 0x133c4a8814f0452 0x41188059099a 0xbc02b801b064e 0x232446a862480b3) (w 0x2d0c00080f70a0e 0x1a9c11787710292 0xe402b805913f2 0x5e400d832f064e))) (q (q (w 0x1f0a01cc3fd0802 0x53c42881590906 0x27a02bc499067a 0x6f4266808711ca) (w 0x133c02b83270cee 0xcc433b81bd099a 0xb0a02bc8c3064e 0x1f244a8814f02fa)) (q (w 0x116442e87670162 0x133426780570e9e 0x1bbc4618677037a 0xcbc19880390f7a) (w 0x40c1801b064e 0xff4200815b005e 0x50c121401b82f2 0x6b4513402f8276)))) (q (q (q (w 0x23543c14039835e 0x3b412281e30596 0x3ec04840578036 0x40768a270f42) (w 0x164165824480b3 0x6443ea408581da 0x7ec12283a7006e 0xfdc3d080af0076)) (q (w 0x3b40428073044a 0x22f402b80010036 0x15bc03b40378002 0x95c0dc8039034e) (w 0x7ea01cc0ed0456 0x3ea01dc0af0076 0xe4513878303fe 0x21e202bc01b0002))) (q (q (w 0x21dc1fe807381a2 0x6c01b80010072 0xae015801a806f 0x170c05587150465) (w 0xfb417083af0076 0x1eb407683e70056 0xe43c18093144e 0xdc00086bb0036)) (q (w 0x1e0c07680df0802 0xae00d80010072 0x1e0c01584ab00b1 0x6c0008039144e) (w 0x10404a82868057 0x1f5406c845b0606 0x3c005805d027a 0x1e0c51380570056))))))) (q (q (q (q (q (q (w 0x400d80ed0072 0x67c0a982f68017 0x4bc02d400f833a 0xae0a280748037) (w 0x166c024868d0411 0x13aa01bc40b0676 0x148201dc44912ae 0x84160404187ea)) (q (w 0x167c06b4057803e 0x104c26f808b0e96 0x35a02ec40f0c62 0x744044824902b2) (w 0x1763a5841300ba 0x21604d839906ed 0x100a044c3271641 0x764409408b8016))) (q (q (w 0x13f423382408123 0x5b42f94093897a 0x26617a8316812b 0x79a04fc2fb0675) (w 0x253435a40ab86ba 0x2c638e86b6815f 0x61200dc0cd0035 0xe7a05ac41103f2)) (q (w 0x20044388885040a 0x272c1c78198816f 0x35e04683828177 0xabc01082f503ed) (w 0x144419d836b0786 0x1bbc3de84490822 0x1b9c1d540d98aae 0x27c1b584490f3e)))) (q (q (q (w 0xf0c1cf833b0042 0x3aa06fc5110822 0x53409240f7811e 0x198207fca6f0642) (w 0x15cc0b741038506 0xf0c38082af031a 0x416208836b0892 0x3662ab80d90a25)) (q (w 0x1442087c00b0806 0x222208cc0df0262 0xc1410b413d86e6 0xcb41b089ba8293) (w 0x284442886b06ea 0x103420b836b0892 0xc020a6c28f0a02 0x3ac04b888f01b6))) (q (q (w 0x1afc3b281450282 0x2c00e80270efa 0x504075801681b7 0xc8c2fa41458002) (w 0x25c05e81f1001e 0x40a0835d028a 0xdcc083823c828b 0xa5c4a685c1049e)) (q (w 0x33c34482b10042 0x28c4f280d104ee 0x10cc0008145112a 0x15a4184840d0816) (w 0x2c20786310822 0x36c284889306ba 0x2c00084030816 0x5045a181c68043))))) (q (q (q (q (w 0x2c00e80270eca 0x53e0a080ea828b 0x7c431f80fd01c9 0xe5c10f80bd111e) (w 0x400b814f012e 0xbc4c740fd8016 0xbe02481930f32 0x4ec1a081e30215)) (q (w 0x93c01781890196 0x1a244a68577117a 0x1f6c3838775009a 0x279402483b70f32) (w 0x103c31880fd112a 0x51420885690816 0x4005802107fe 0xffc0a283b70f56))) (q (q (w 0x51444980010042 0x8601083ff0002 0xbe20580db0289 0x87c05e8b4301c9) (w 0x2c00b814f012e 0x253a06dc40b0002 0x238426684ad0246 0x12c1988669037a)) (q (w 0xf9c0a8872f0e62 0x11241b580a3064e 0x2c06d800101be 0x12e000802f0042) (w 0x23cc33081bd0075 0x1b3c35e81a90662 0x12e01080010096 0x6842fa81c310f5)))) (q (q (q (w 0x3c28d83530646 0x50410f80bd111e 0x1cd205ec001002e 0x18c421780a3020a) (w 0x1b0206dc00b081e 0x25c05e80db020a 0xc241ff842f021e 0x103c318802f0096)) (q (w 0x8400584330002 0x198a017c2230043 0x12411481250226 0x4f2025c2310676) (w 0x7540668209003e 0x12c37387310e96 0x102c2cd84330306 0xb3c4a8401f8676))) (q (q (w 0x12e0058461046e 0x1cfc53d86b10d1d 0xcec1d985f702f6 0x75c3a8837e817b) (w 0x2f4104810703aa 0x8a4092823b024e 0x154024840b0b36 0x93c02582310676)) (q (w 0x49c0ef40bd803e 0x1d2c0ea8209006e 0x7c12780bd0e62 0x7e005840b0b36) (w 0xde47285770249 0x8c419d8049003e 0x12c23f85b4803f 0x29ea05ec231046e)))))) (q (q (q (q (q (w 0x2f439f832f054a 0x2f6398873708fa 0x1cfc19783cf14f5 0x1cc405e824f0096) (w 0x28c04d87370daa 0xec41da801f0732 0x10442ea83b30bee 0xf441d7800b003a)) (q (w 0x2c01780010806 0x58c053401f8042 0x9544bf8229024a 0xffc118840b129a) (w 0x1d3a053c33b0092 0x82408381d504a6 0x8a4092823b024e 0x124205859b12fe))) (q (q (w 0x2f6005801d0676 0xcec0248037014e 0x8c401784330002 0x7c1ff83090042) (w 0x28c4a6897e814f 0x39616983da81b7 0xc341b8838502de 0x1b541da80db0e7a)) (q (w 0x28c04d80a104e6 0xffc21780a7072e 0x10442f88001003e 0xbc00e840f0c62) (w 0x37c00e401f8016 0x29e00f800b005e 0x203423082370799 0x28c39580c302a2)))) (q (q (q (w 0x17dc0108001014e 0x2c017801d0766 0x41413940a7803e 0xc241ff842f021e) (w 0x103c318801f014e 0x10cc005802f003a 0x457080ae803f 0x291a017c40b0b36)) (q (w 0x6840ba838b011e 0xbc127804b06a6 0x1acc205859b0d6e 0x4010800b0446) (w 0x6f4330402f803e 0xc9c479833112a2 0x274017404b8d7a 0x12c14c849d075e))) (q (q (w 0x435e82230d66 0x1afc35686c30042 0x10442ea83b30bee 0x28fa017c00b003e) (w 0xe240ea86b50452 0x8c301408f8462 0x103c31881c9082a 0x1ab4219847d015e)) (q (w 0x6fa04ec00b0d7e 0x20c0e98a3900ca 0x283427889690452 0x103c31886bf0d6a) (w 0x144c005840b0b36 0x29404e824b0462 0x8c411186b3011e 0xc242898105075e))))) (q (q (q (q (w 0x7c36186bf005e 0x8421980010016 0x50c07a810a803f 0x28241dc40218276) (w 0x3bc3c1836d076e 0xbe0058403003e 0x1012047c0f3002d 0x27600580ef0146)) (q (w 0x840e38a5f01f5 0x3cc04e8877117a 0x4b400580ed0002 0x1e0c513807f011e) (w 0x21c1ac4021803e 0x72c09381d2810f 0x8c411480fb1472 0x2c077840b0b36))) (q (q (w 0x1adc1b38223025a 0x289c000802f0042 0x5c3954021803e 0x3bc1db80f3144a) (w 0x85417b402f8016 0x50445c8b65033a 0xbc1b6409d80ca 0x21e41ae84110786)) (q (w 0x7c077802107fe 0xdc43b402f8016 0x28c1c481d50462 0x194017808f025a) (w 0x3bc0108a270002 0x121a017c00b003e 0x11a40e48a1308a6 0x3bc1b6809d025a)))) (q (q (q (w 0xffc43c8a270016 0x435b836710ee 0x101c0728384811f 0x63413684f6813b) (w 0x18f42e08415013a 0x8c1b9830d0c06 0x7540698389014a 0x88c09681c9141a)) (q (w 0xd9c43b808f0a1a 0xd7401786ad0d6e 0xc241ff842f10f2 0x17c4318859b0042) (w 0x103c20586430786 0x10cc00083b30822 0x7e005801f01de 0xa2010c16904fd))) (q (q (w 0x11da011c0b70b52 0xa600580270dd6 0x2aa017c21f0a81 0x1d743a287290146) (w 0x2c00e874f0d12 0x1c60db8070811f 0x65c0cf832116b5 0xc6c07140a582c6)) (q (w 0xd1c06484c315ae 0x1941ff800b037a 0xa400e40a78002 0x1ac2b840298016) (w 0x5b406084770166 0xbe3998215005e 0x1d5439483c70cd5 0xa4017894d0e96)))))))) (q (q (q (q (q (q (w 0xaf2017c33d0e66 0x125a055c215043e 0x2ac00982650202 0x2ae399844b00d6) (w 0x2be44a87370299 0x15a419d89e5044e 0x103430481090822 0x64c1db80de8167)) (q (w 0x2cc39840b781d2 0x10442b480b713ca 0xbc11a80ab016f 0x100c39988210052) (w 0x400f833d0016 0x452a802e8183 0x30e0058403067a 0x17543f28193143d))) (q (q (w 0xd413084110782 0x7c06089f90186 0xb341b740c18016 0x196c147885f0b42) (w 0xa43aa875d0e96 0x2c20187331042 0xa6a061c001067a 0x1882064c215043e)) (q (w 0x2bc39d40d38146 0x263c084812701a6 0x1034024859b0c12 0x2c00080b30816) (w 0x28c01140af803e 0x1d8c3d58731076e 0x30c3998029015e 0x6f4410894d0192)))) (q (q (q (w 0xcf400584030182 0x532011c001003e 0x1d2c32d87510db2 0x9c3aa80b38eba) (w 0x7c0058001129a 0xa3c1ba82da8183 0x1f94061ca7b065e 0x11d406dc3b705ca)) (q (w 0x10441e185d50212 0x532071c40d0c12 0x38c06d87e10fa6 0x10441e185d50212) (w 0x1e9a06dc40d0c12 0x36c3b187ab048e 0x30401a83b30bee 0xf4423e801f0046))) (q (q (w 0x322011c00b0806 0x150201ac1bd1452 0x2aa060c2310452 0x140c33e40ab806a) (w 0x5ec30940db8e76 0x19e409940e38cd2 0x38c05180d3088e 0x166c304810901b6)) (q (w 0x103406685690baa 0x304066c4110816 0x36e3bc83348183 0x1db43e5804d0e75) (w 0x39620686090212 0x3a611882c3086d 0x36c07481bd0181 0x17fc014894d0156))))) (q (q (q (q (w 0x439980231452 0x7c19e800b0806 0xbc0668b168157 0x100c0118223004e) (w 0xbe000801f0016 0xcbc1d883b5053d 0x14dc4c2828f14f6 0x1d643aa874b0ea2)) (q (w 0x136026873e8183 0x42406187710fa6 0xecc2fb802701ca 0x182420883c30baa) (w 0x36e005801f081a 0x1cc44f2801b01a5 0x30406d87a30dce 0x11f40c1802f00de))) (q (q (w 0xecc2fb802707a2 0x166c20885d50ad2 0x8c05582230816 0x400f800b0806) (w 0x7c19e800114aa 0xea00dc001129a 0xedc011c4f50342 0x9c00d86b70d9e)) (q (w 0x28a400d8a850016 0x2534000801f067a 0x1754152402f8002 0x104424e83b1076a) (w 0x1b2c09888f308ea 0x22c1e885550d86 0x6c23e800b004e 0x44a6801f005e)))) (q (q (q (w 0x3240a98ac08037 0x1c84150402f842a 0x23ec42f83190e2e 0xcf400d8a290942) (w 0x1ad201dc001003e 0x125a037c3ff011e 0x240098265007a 0x7bc19081248013)) (q (w 0x2112009c215043e 0xd8c365403d876e 0xf406886b70d9e 0x1f241b187c4807b) (w 0x1bc01e87670a12 0x4c171802907fe 0xcf400d803b14aa 0xafa01ec001003e))) (q (q (w 0xa541b8805b02de 0x43c067833b0562 0x28c2fb83c30746 0x1b6439483b30822) (w 0x1ad43ac87550ea2 0x16e1ae80010306 0x24f4047c2291471 0x1acc0ea851709e2)) (q (w 0xa41ae801301a2 0xcf400d82e314aa 0xa4a055c001003e 0xc2402d80ab12ba) (w 0xb8c014800907fe 0x6c01d8a550026 0xf4000801f067a 0x1cd413980e08013)))))) (q (q (q (q (q (w 0x243b386c10e9e 0x295400983ff0016 0x400f833d0036 0x1f32004c001129a) (w 0x2cc35a401b842a 0x31c06a403b804e 0x53404b86c91472 0xbc1db84c10962)) (q (w 0x87c0138109051e 0x10441e183b30c86 0xbe005840d0c12 0x46404d80a106e1) (w 0x142c0c0816b06d2 0x1eac20982ef076e 0x1b9c3d282610aaa 0x9c00d802f0f3e))) (q (q (w 0xecc2fb8001043e 0x1034304840f0c9e 0x2404583d10016 0x2914224401b803e) (w 0x19f4198804f09ca 0x1e8c2e486a3056a 0x175400580270d8e 0x88c00d402f8822)) (q (w 0x287c4ab843c8037 0x7c529403d851e 0x17ea00dc0010036 0xf421e804908a6) (w 0x6a01ec1b1051e 0xedc3fe401b8446 0x142027c00b004e 0x400681250022)))) (q (q (q (w 0x112c10a801187fe 0x6e000821f0036 0x6c111801f0695 0x83c0c58b248037) (w 0x42bb80010052 0x88c45e86408157 0x2b408c80b3876e 0x423b80970152)) (q (w 0x2ae00080ab0aee 0x2b62bb88bd0051 0x43c23b80a90165 0xac1ff8477012e) (w 0x2c05580ad0057 0xc7c14840b38002 0x2cc0d8815f0336 0x7c00d80010156))) (q (q (w 0x3943aa401b8012 0x2c00e86c70f46 0x1eac05780cc8157 0x2c00e803b0d9e) (w 0xee00f801b0156 0x6c00e83b70586 0xf9c0b440af8016 0x11c057836b05fa)) (q (w 0x10441e1801b003a 0x2be045800b003e 0xec11882290019 0x2c00d801d076e) (w 0x67c0db814a801b 0xd541f280450336 0x341b582fd07ce 0x740008003015e))))) (w 0x7c20883c30036 0x6c08b0016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(3,98967590600839),(4,129205502107680),(5,215),(6,596749365699650934306363039776),(7,98967791911054),(8,7637789815014035882118),(9,8670987641971010822316),(10,2312449737668424247267662166745110),(11,15503646784),(12,8043744285425212391538),(13,1085473075594420256),(14,14362787926),(15,15503720563),(16,4462672391594575399181699711754262),(17,1085434036555882528),(18,9150512904899258343544),(19,14362820694),(20,11543855190),(21,38884259824927671038418054425334177824),(22,936862535503896711),(23,40047658869509434305108414995140231200),(24,72846414644858892733243561),(25,1121523315305422962),(26,8892389113697532240017),(27,102816082624654),(28,12953444385),(29,614091104867103749517167452192),(30,7261929654897778417183320917532710),(31,842269347316768798),(32,120408671232114),(33,981883686357368922),(37,9187518993482721665054),(38,39880531549424135651425247574679093279),(39,136354073100377),(40,539804425902567862544498770054),(41,131957100290162),(43,517972787932028935),(44,864790094300659745),(45,326709291971005603557231874948224524959776),(46,62263922943232146712150074),(47,8486367067851400724503),(49,113811735502881),(54,4766908530817115286564888622915607),(55,614080828481101167308191514656),(56,1085496718316134569),(57,981890275842727967),(58,8634008573885799587975),(59,106114617417758),(60,8486434621845811880075),(61,12953444497),(63,13087801377),(64,66528037625943),(65,1080969473349124126),(66,8296332498741585417643786171047959),(67,102816082665617),(68,1121528809708986449),(69,1786062),(70,96218610016391),(71,136900741759006),(72,503637012865901204836561325864600259936262),(73,9187519000632299634802),(74,129205167104175),(76,3689767698990916837448),(78,8276079805139522449503281249665057),(79,3247018813573319352342),(82,1058459723631009958),(83,1117025214511308945),(85,69520835551192941132038176),(86,12550791254),(88,864757654814457886),(90,4464625524579582271510),(91,41210733353441835153331862200184471583),(92,1040452472483995821),(93,20106906160966786686259929391059697695),(94,22747228714907536945244621979774260162383103385622),(95,9187564034978701901902),(97,32156849903345165088026223914452236448469449179167),(98,1080943079768596510),(101,9150666051479267565703),(102,38219483505848383462619326385842552863),(105,93695994163116321102151711),(107,7158178969948234326130),(108,65894094639006147273818134),(110,127006882013353),(111,7600454922966447415318),(113,6774834893927281416949091845718047),(116,1121522763267702956),(117,130872677081342680924151830),(119,14362001441),(120,68312167945452498931728498),(123,1072149772228812641836520955926),(124,106114617548957),(127,71032730763028720015237292),(129,1121516709174558736),(132,1612415116274950179),(134,8855274924974552252467),(135,8043298378478862467094),(136,8523233525602546958470),(138,873791246241448070),(139,873793445264703622),(140,8486430063813982421014),(144,1085494515534733454),(146,810744151738220686),(148,1099002566376079474),(149,8892393609601316421777),(150,12214255649),(152,1035941169831927838),(154,517972787932512298),(155,70729023460508926341406892),(156,932341891634372743),(163,911160140858051892456888598562),(164,1098998719897288818),(165,1035927981128999046),(166,2332732150294427396269865938714655),(168,1080977172481114166),(170,579414578150822326337904132230),(173,14631420018),(178,8671005662966522962093),(179,8043618184635646017567),(181,517967839459205205),(184,119861129912463),(187,1053944578930204810),(189,7600878292668978028559),(192,13208332681419567013961),(195,9003029023752843591794),(199,9150666037728257966112),(201,9150512881256066441231),(202,43435876941838),(210,75264118638075764183613529),(212,1116941091468476446),(213,810745251450986638),(217,119859251167286),(224,1080964527627829306),(226,72846304045474638944657577),(228,111829881506892948957519927),(230,8670956114573656211590),(231,1585333595194130464),(237,130870426092171431447281670),(238,1585333595127021600),(240,932341891634405515),(242,102816082624626),(244,124258908258418),(245,8634098645877877235881),(246,100617327632498),(247,1058470170803470504),(249,1117024662070820966),(256,6936868843000473018281953585455155),(261,16443154546),(262,103371201177185291808202822),(265,124258907758706),(268,105556337754142),(270,129208120270962),(275,1035927976699158551),(281,121509458231453),(285,8633913992245639692430),(288,121510733349058),(291,544997683157803040),(294,1121528812326477993),(297,2332729671694228797331117286088726),(301,136901748449394),(302,1058472920119418994),(303,72845455288060222754848910),(304,9150512849917301080096),(308,8486344547104082747565),(309,873801141309194354),(313,8043744286519219970071),(315,47834259308566),(316,120409006768272),(320,124809335431282),(322,1532087),(325,391856603189739542),(329,136903761952962),(333,810744701695393960),(339,8486322025807343861928),(342,16712114290),(345,810742502202146832),(352,517972787932479526),(354,12323366372182095224911),(355,1085484072456175761),(367,1117024664621293736),(370,1117024663345430617),(372,206716307144792),(373,1053962173196869770),(377,2454448891441507465465814298411039),(380,1855545174051389472),(382,103371644007166285533864018),(383,954878033860771985),(387,120410684416114),(389,120958292951208),(390,224852409729030),(391,1657386792527724592),(405,810745251450986526),(411,1824012830304206920),(413,17594266599438),(414,15436898419),(416,98967590600871),(417,391843406298734606),(418,614090803558139187331616596134),(422,96768768655499),(423,11806970155047147929632),(424,74962256289195864613060640),(425,4362469408),(427,10551893412126692392977),(431,886401642377635721902182555727),(432,284756435391235138336973930502),(433,544997683224911904),(434,12953444382),(436,1747451636638908488),(437,6174736416),(438,136352327729185),(440,213857293451270),(442,1504253408134668358),(445,1017933924591100018),(448,36574212409954727765934112),(449,873801143792222322),(450,1837523629521952844),(451,963877535527428210),(453,1040428282691068039),(454,508961739112063010),(456,2028463815869326822337042880659487),(466,7505085835300621971024521898885170),(473,413),(476,8121122904),(478,8634112154473641828406),(480,66526292607008),(481,3514711),(482,1058442131310518414),(484,1010260021052575824295135666246),(492,1085463728604979335),(494,124252666609747),(495,15839486155),(496,62480652945560966867165760774480781391),(502,131954281152545),(503,129757070663794),(504,30226576994630590135418886),(507,7084337934513338441761),(508,1058456975187476648),(509,132506923163817),(516,1053962172055240735),(517,432),(518,420),(519,416),(520,428),(535,1666451723256750181),(539,1035927981665894568),(547,31133049944347491539533841),(548,5906235424),(554,108203325485551235583762470),(559,1121520564580032626),(565,1925307),(568,106394622747093496196890656),(569,559615093345517799776568885302),(570,62128313196576),(571,102816619528342),(573,1117024664621220008),(580,129207851778251),(581,12550561906),(585,63779392733266),(590,6174670880),(599,11543707678),(601,8338874179505261527154),(604,614061784984482822801965973534),(606,16711909490),(607,1058472919582457970),(608,206716307021912),(617,71032915262005098922950770),(626,355801964828868625),(630,136904969658482),(631,107214867447922),(637,136904365981810),(639,12550840434),(640,463919145969901590),(644,1117012560395837527),(645,1585333595462623264),(647,3689767698990849687624),(649,13892272158),(650,134155587002482),(653,98968060395688),(656,14765432946),(663,571994192503022884788084400151),(664,120954399948865),(669,8633913992245169733770),(671,119859250954271),(672,837768498281513018),(679,1504313883555913798),(681,8892267488468502978702),(682,6040436766),(687,134156526633137),(688,226505301557280),(691,1099007517198622834),(692,3514655),(698,27112939559),(699,12550791341),(700,1058442681200550027),(708,9150670557827942449320),(709,990858444381224992),(710,127005875388566),(714,1581243),(716,932356183070220359),(717,3547447),(746,3514703),(748,842269349196734603),(756,1585333594590093344),(760,3514715),(772,3449191),(776,14765236369),(788,130304208887976),(792,3416435),(797,16711909557),(799,74962256293718160435437736),(808,120956816351377),(814,15705358563),(818,8633913992795529773222),(819,9150548929847785488473),(825,1040445325121503367),(829,108202698242201286385262615),(836,1117010367815032890),(872,13758734493),(889,3288653839),(910,66526359592992),(921,1058470171944280203),(961,12886179873),(974,1053963273715146890),(982,113262583201825),(986,936862535503691847),(998,1035926881885814886),(1009,126456722931745),(1020,203417369329699),(1021,126458468450406),(1033,111829881547431942942285874),(1043,544999334170386520),(1058,136347495653435),(1063,129208119345182),(1066,16375980203),(1074,72846414644858892733243558),(1075,3514721),(1082,128655746220065),(1083,105565598990369),(1084,119859653066785),(1085,1040432131049119914),(1095,1040432131183337622),(1098,1117010367546597430),(1106,3383631),(1112,1085494517078286505),(1117,15503745190),(1118,12550791307),(1120,1053905541636317214),(1122,124807523197085),(1124,842269899086766219),(1136,1085494517279613073),(1138,1532085),(1145,131955220422686),(1153,13651108582383788974135),(1157,8486322025257252274310),(1182,136905573990569),(1190,15772115119),(1191,819754099772031030),(1212,7302553858654636807934968194465862),(1215,981886985562406943),(1216,12550856885),(1218,12322934004626561294410),(1223,1085463728604979342),(1232,1933405),(1245,12618036865563303231567),(1248,15772385453),(1253,3506241),(1259,12618090908207934595091),(1266,10551929453568162258958),(1276,131955220938833),(1286,111829918476942290041921591),(1295,12322888959833724805134),(1298,12617969311018801094687),(1299,12886081569),(1300,1085496717980590253),(1308,98967590600734),(1311,842272098110210078),(1312,864790096045736000),(1315,8523413693231168536710),(1321,1117025214175502509),(1322,129207784300717),(1336,1040455770549117063),(1338,7158124922353115865231),(1339,136901748424734),(1341,1585329197416046624),(1365,72846414752945283790135462),(1376,1116991675178483832),(1378,16175038637),(1380,13651113095330339184727),(1383,124806650757288),(1396,927840490828922958),(1420,1067480117562171565),(1422,14765236371),(1426,102816284008587),(1431,70729798237268071574225031),(1454,842269349196734606),(1456,8744810635517526138919),(1458,824254950418817166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1160a5806b0a75 0x6f40228229000d 0xedc01d8231054e 0x6c00e801f0002) (w 0x2400681770016 0xa9c0de80448077 0xc60db8030808b 0x8a400e80b70431)) (q (w 0x1140d081bd000e 0x11241938031054e 0x400681770076 0x24005801f0036) (w 0x1bc4228508801b 0x2c00e83b707fe 0x3418483af017e 0x1664106403b8036))) (q (q (w 0x242c023803b0892 0x74000800300ce 0x7c20883c30036 0xe00683ff0016) (w 0xd3c20989030365 0x1161ff800900de 0x169c022863b0021 0x89c20786310766)) (q (w 0x8341cd836b07ce 0x7408784110786 0xa9c0d0800d07fe 0xec22483270062) (w 0x5dc00f801b0016 0x4600080090006 0x44597879d0059 0xdac22483e7064e)))) (q (q (q (w 0x341ff80030076 0x1272001c0090002 0x5f426683271342 0xc08d81b1086e) (w 0xe00d801f0002 0x2dc1608127131d 0x1eac3f586cf051e 0x7400087e5004a)) (q (w 0x12401b400d8016 0x23944a740118676 0x2c00e80110146 0xedc0068231011e) (w 0x96005801d0002 0x28c36a814d0e61 0xb401186b6805b 0xecc321800d0982))) (q (q (w 0x2c00e811900be 0xc00d801f0012 0x28c39b802c801b 0x34126808f0047) (w 0x464224805f064e 0x2400f8001004a 0x2c001801b003a 0x960d88268801b)) (q (w 0xc00d8001001a 0x89c129400d803e 0xb636386f70f82 0xdc409a82d306d1) (w 0x27940ac8057019e 0x142412287eb0e0e 0x10442b4801d112a 0xc62078631085e))))) (q (q (q (q (w 0x28436a80910e79 0x4413980a30136 0x7400080310462 0x103c31882350016) (w 0x29dc367403787fe 0xedc1d883b5006e 0xfc201bc00b003a 0x2894139809b0daa)) (q (w 0x12ba01dc3c3003a 0xe6c01d86b70a62 0x8341f3828d052a 0xb401b810f06d6) (w 0x3418483ff085e 0x6c0008025003a 0x18c420883c30006 0x24005801f081e))) (q (q (w 0x25c10880ea8007 0x9c0148477164a 0x1d9435f85770016 0x36205800b004e) (w 0x15413b837506c1 0x1c1c3ed8a7b051e 0xecc2fb82e50f56 0xed41db84110baa)) (q (w 0x11d43f0401b8676 0x4240a640258f46 0x63a014c40d0c12 0x88c3f240378446) (w 0x2141e48a7a808b 0x1c1c3ed832f0732 0x17dc172801b0f56 0xedc20885d50766)))) (q (q (q (w 0xc1db80450446 0x15d200dc00b003e 0x209c0b58045866e 0x1e9c20984550672) (w 0x190c26080290f4a 0x9420686090766 0xdc1b5844905ea 0x24001800d0036)) (q (w 0xb0200dc001003e 0x4c450f83530de6 0x1adc36388f30d92 0xa620885d50d7a) (w 0xc000800d0036 0x13a006c01f0012 0x6e00683ff0446 0xd7420984f10925))) (q (q (w 0xf9c3e487eb0a4a 0x1bec05d876e806f 0x2ec3e2404f8f86 0x115202bc7710dfe) (w 0xcdc02b88270aea 0x13c209816b0302 0x112417a840d0c12 0x11422a404f86d6)) (q (w 0x1b241f48339104e 0x182402785130d96 0x18c41ff842f081a 0x112417a800b081e) (w 0x88c01b404586d6 0x1fec00d836b008a 0xc00683ff004e 0x6e005801f0012)))))) (q (q (q (q (q (w 0x15dc005802b0001 0x4006801b015a 0x8c08c400d8012 0x1f4c02687588037) (w 0xae3d387710dfe 0x10e41b8842506d1 0x275c50f841300aa 0xa3c19780c306ea)) (q (w 0xd8201bc10914f6 0x4bc26f86f305f2 0x1160ea89e501a6 0x1e94398874b0826) (w 0xac01b879f0dce 0xa400d83b1076a 0x17dc055808b07a2 0xf0c2ea85690766))) (q (q (w 0x166c20786310822 0xc20686090816 0x3400e8009003e 0x4341d2401b8016) (w 0x16a015c40f0c62 0x136005801d01a2 0x1bbc3a780450e69 0xecc2048413009a)) (q (w 0x102c2cd84110ad2 0xb42078631085e 0xffc0158309003a 0x24001800d0036) (w 0x1ad2022c00b003e 0x144c35988c10392 0x1122026c00b003a 0x13402283b50672)))) (q (q (q (w 0xc241ff802d0056 0xc20786310036 0x3400e8009003e 0x8c4008401b8016) (w 0x11602f87e50057 0x25e409783710c1d 0x1f4c39f84130582 0xa3c01b89d70fce)) (q (w 0xedc1d883b5008a 0x17541d985f70002 0xf4400d84110786 0x1824084808b0052) (w 0x740048003081a 0xde00f800b001a 0x8e08c80230049 0xdc3d1805d0f49))) (q (q (w 0x22c1e880290046 0x74004801f0006 0x6c11a800b001a 0xa6051802a8047) (w 0x24f4229867b0021 0xebc20686090a3a 0x1cd42788ac88023 0xc401483bd0022)) (q (w 0x7420786310002 0x28fa008c3ff0016 0x239424984f1127a 0x144c46086cf06ba) (w 0xedc1d883b50022 0xb400d8001075e 0xc24005801d07fe 0x7c00680230012))))) (q (q (q (q (w 0x1b2c1f4838c8013 0xe6c01d85130d5a 0x1124106828d052a 0xb4004810f06d6) (w 0x8c18483ff085e 0x103c31884110786 0x3400e801f0006 0x153c0f740038016)) (q (w 0x85414783ed043e 0x1f8c51387ad006a 0x3bc00f833d0002 0x4a004c00b0006) (w 0xcf4000800914aa 0x6f45554009803e 0xd7c111836c801b 0x289c000800d07da))) (q (q (w 0x3bc14782c1024e 0x21d400f87e30016 0x87c520400d8006 0xfc0798981010e) (w 0xa3c21c8453001a 0x1f8c51387ad0826 0x2c077801f0002 0x26004800310ea)) (q (w 0xfb4006c3470aa5 0x5c4111836d0102 0x241ff87e3144e 0x104420685d50c12) (w 0x3bc076801f0002 0x1622004c00b0006 0x6f41fd80e90942 0x2419e80011452)))) (q (q (q (w 0x46001801f144e 0xc3c12880e70d6d 0xb3450f84910932 0x441f68985065e) (w 0x189c077833d0f5a 0x2c20885d50766 0x46001801f0fc6 0xf140de80e9014d)) (q (w 0xdb2009c00100ca 0x24f4092401b8102 0xb743da40238452 0xf2c149820d05fe) (w 0x13c4011402b875e 0x25407f4023941a 0x6c015802310ee 0x21e41e2801307da))) (q (q (w 0x1fc00883ff00ca 0xcf400087e3144e 0xc004812d01de 0x103c31884110786) (w 0x133a008c00b003e 0x4e0de898f058a 0xb441b0820109bd 0x4c1f6898508ae)) (q (w 0x49c097842508a6 0x42414782c10872 0x2409680ef0002 0x18c420883c30baa) (w 0x2c2068609081e 0x7c3f18413144e 0x4e001801110ea 0xfc512830d0139))))))) (q (q (q (q (q (q (w 0x75c1008877052a 0xd7440981c9020e 0x1eb41ff8879085e 0x1f8c51384130026) (w 0x2409680ef0002 0xf0c001801110ea 0x103c31884110be2 0x94a001c00b003e)) (q (w 0x18c43fc897f0146 0x2600e835d081e 0x89407c822b0a81 0x4600180d10a7e) (w 0x89407c822b0085 0xc4a680110a7e 0x4e44a81508023 0xc00dc07b04f1))) (q (q (w 0x1c1a08a46803f 0x3e4462822b000f 0x7a011c00b044a 0x441ff8023129a) (w 0x8c405e40118006 0x2413980d90a12 0x44219821b003a 0x2c20183090006)) (q (w 0x242ca80028013 0x1e00580068013 0xffc0118595003d 0xc01c80030012) (w 0x8ac0b340098002 0x4629f822501f2 0x332011c0010006 0x2ba414d85410372)))) (q (q (q (w 0x7c11280f90456 0x86c00e802307fe 0x4004800b0006 0x7e01c80008013) (w 0xc00f85950011 0x241b280028013 0x2c6426640038002 0x3c00c831f0362)) (q (w 0x504001800b043e 0x87c52980188013 0x702007c0030016 0x2c3ae868906c6) (w 0x14ba00bc001002e 0x144068833b03da 0x8ec03a804900ce 0x504001800b014a))) (q (q (w 0x87c00c40238002 0x5c00580030046 0x2600082150012 0x45c0f680a90b19) (w 0x29403a823b00ce 0x854001800b0032 0x5e00081411176 0x702004c2230011)) (q (w 0x1d443ae86890702 0x2c00080030eaa 0x8e000800f01a2 0x1f2428483810f89) (w 0x9c01187bd0f82 0x2410a800f0016 0x88c000800302b6 0x3e2cd80f68013))))) (q (q (q (q (w 0x1484105856700a5 0xc8c45840238006 0xf54285402b8242 0x3c2f38601144a) (w 0x1d143ae86890146 0x2c01380010e52 0x262016c00901a2 0x73c28582af06f2)) (q (w 0x179c30083a1144a 0x9cc3e48509001e 0xb43b387bd0e6a 0x2400580270002) (w 0x8cc1498032805b 0xc600184bd0da2 0x13bc00582290032 0x14fc004802d0462))) (q (q (w 0x197409440338006 0xd600182ad09da 0x8c401982290032 0xc0058009005a) (w 0x197407882fe8013 0xf140f0819d00fa 0x5c10a80190356 0x56c000806316ca)) (q (w 0x5c403f800301da 0x200bc00b144e 0x1cc43b400d801a 0xedc05840098012) (w 0x2c013802d8d9e 0x215456740338012 0xcac0c3819b03d6 0x1f8c278884f0046)))) (q (q (q (w 0x3436580810772 0x3b4513801702e2 0x436783b70066 0xc0ad800b004e) (w 0x5e114800d8012 0x5c51c80310d0d 0x3411880090d76 0x28e41118034802f)) (q (w 0x8c400480170452 0x440004009801a 0x2400083650012 0x6dc0f581c48013) (w 0x1454292400d8016 0x4aa008c0030416 0xac0f24017837a 0x4001815b0012))) (q (q (w 0xc0f280088047 0xbac192402b8002 0x50c22782df08f6 0x22f41c182a300d2) (w 0x2534219811d03e6 0x19cc1c140338006 0x2c0f9801902be 0x6601984330006)) (q (w 0xe0c15180dd0271 0x8c00c813b1176 0x24000800302b6 0x24000800304b6) (w 0x2c1c381148033 0x13c41a840238006 0x4e40db81a10abe 0x8c447280590046)))))) (q (q (q (q (q (w 0xac1428079129a 0xc004801902b6 0x24001848b0002 0x29c2004c0090b2a) (w 0x12fc08880cb037a 0x97439983e3060e 0x240008003043a 0xb1c18581488033)) (q (w 0xc26782410416 0x110c0084023823e 0x23840de86650046 0x410a84ef023e) (w 0x2413c80190006 0x9e4001801900a6 0x1a008c2290012 0x4001821d14aa))) (q (q (w 0x223a00cc00907fe 0x8e08b815503da 0xf6409b834d10f6 0x50445d8003037a) (w 0x21ec1c580228057 0x18fc56781af069a 0xc0a088bb0056 0x5e1f780168047)) (q (w 0x240008003095a 0xae00081bd0536 0x1aaa003cacf000d 0x1a4c3c186a7048e) (w 0xac019c00b004e 0x400c802309de 0x44004800304f2 0x12f41f982928023)))) (q (q (q (w 0x88c27780030126 0x4600480030022 0x6d404684d30cc9 0xc005811b0276) (w 0x6600483ff0002 0x4600482790022 0x2400880030081 0x41fa80b88047)) (q (w 0x241ff80070012 0x20a01ac0110046 0x2c01380130686 0x4e024800907fe) (w 0x5fc0cd8611144e 0xfd456285270c52 0x1c01a80090002 0x44011800907fe))) (q (q (w 0x88c2778030806b 0xc0118007006a 0x8e008800907fe 0x2c10e80710689) (w 0x4ec00483ff0006 0xa041f240318002 0x4c29d819f008e 0x289c10f800307ea)) (q (w 0x341a280110032 0xc400483ff0016 0x8c401180010276 0xf8c0f4400d8046) (w 0xc567851b07f2 0x12a41ef84948023 0x410a801102c6 0xd5c34240138012))))) (q (q (q (q (w 0xf042b486cf0f56 0x111c34240198822 0x841db87e50f56 0x3141db84b88043) (w 0x8436786c70d96 0x111c3b6402193f2 0x8435b87630cda 0x87c0094021944e)) (q (w 0x1eac0c983148027 0xf042ea83990d9e 0x6620880190892 0x270400883fb0001) (w 0xc13c83f50a42 0x1b439840238012 0x2c740e640318146 0x9c00180310042))) (q (q (w 0x9e4009800d0016 0x162a01ac00907fe 0x12ca01bc6cf076e 0x8400283e30912) (w 0x9c01b8031006a 0x289c009800d0016 0xfd429089c10022 0x8c4fc800304f2)) (q (w 0x5a002c00907fe 0x2400080030942 0x240b28000802f 0x1400b80328043) (w 0x5e001801309de 0x2400180110082 0x8e00680130042 0x45400b83f50ca1)))) (q (q (q (w 0x8c0da808d0af2 0x13bc0048001000a 0x88c002c0030026 0x8c411480108027) (w 0x4c008c0090042 0xaca002c00d000a 0x27e4000833114a6 0x4e00483ff0032)) (q (w 0x27e40098a5315d1 0xffc01380010032 0x854006800b0012 0x543d54013843e) (w 0x37c1db87070fca 0x219409f802e802b 0xedc0d78327004a 0x43f287cd08e2))) (q (q (w 0xc32e837b004e 0xffc002841110ce 0x5e006800b0012 0x4dc2c48b610079) (w 0x660058027037a 0x2b0452086670e39 0xcbc1c840218016 0xedc17287db0eea)) (q (w 0x64013828f07a2 0x17542068609002e 0x87c10a800b0822 0x3400280090026) (w 0xca428740238002 0x26ec26080258bd2 0x8c0c7844906d6 0x175401383d10032)))))))) (q (q (q (q (q (q (w 0x190c20888670786 0xffc20686090766 0x85400b800b0012 0x40068005043e) (w 0x29d443240238026 0x1e9a017c1af04be 0xedc193802f0702 0x1de43cf87ab04c2)) (q (w 0x9c00b80210046 0x19741bd800b07fe 0x410f80130012 0xc0068005042a) (w 0xfb410a80188027 0xfdc1db8b6507c2 0x19741bd80270002 0x1eb41b68a270006))) (q (q (w 0x10441e185d50fc6 0x103430483b30c86 0x2c00483ff000a 0x4e0098017801a) (w 0x87c33082150055 0x5c0d488f30662 0x1aec3678555076e 0xffc01383d10026)) (q (w 0xbf2009c00b0012 0x1d0c224836b004a 0x28c3988737112a 0x104400a83c310ce) (w 0xffc01383d10006 0x4c006800b0012 0x1b3c1db871c802f 0x9c00b802c8033)))) (q (q (q (w 0x84c1dc40178016 0xffc00182fd06aa 0xdb41db84110786 0x2c0138013002e) (w 0x3400480050cba 0x13ea00bc2230027 0xc0d282fd06aa 0xf0c32e802707a2)) (q (w 0x1400580170822 0x4c006800907fe 0x263c0a387ee800b 0x76c38381270de6) (w 0x15444a83b70d0a 0x27c14584e50092 0x8d400080030676 0x741d986270816))) (q (q (w 0x3600282850016 0x22543a1847505e5 0x34051872b0daa 0xa14005801d0866) (w 0x28c05a400d800a 0x343d58731076e 0x7400483ff0006 0x3600282850016)) (q (w 0x1adc00580190039 0x14142800d0027 0x5e0bd833a801b 0xa1400e80290001) (w 0xffc00b80198016 0x3400282850012 0x2d74030826a802f 0x8600080030bb2))))) (q (q (q (q (w 0x841148231129d 0x64142872f0047 0x5e0068005002e 0x11242ea80850709) (w 0x5ec19889cb032a 0x28c36a87370cd2 0x28c395872f0046 0x7400483ff002e)) (q (w 0x34002800b050a 0x5c00c8730802f 0x34142800907fe 0xebc0494017800a) (w 0x5c35d804b0892 0xc00483ff0002 0x17dc0ee400d801a 0x38c33488a50662))) (q (q (w 0x2344648472802f 0x197427f894f036a 0x1cbc00b802108d6 0x400187430e76) (w 0xa1400e800907fe 0x5e006800b000a 0xc00b80a30029 0x7400483ff07a2)) (q (w 0x14142800b001a 0xe7c1ee82e8802b 0x3c32e85e70c92 0x1cc41db80a3129a) (w 0xc00a87630f56 0x7400483ff0002 0x14142800b001a 0x3e00282850026)))) (q (q (q (w 0x19a445283310ac1 0xa14008401381c6 0x544044894e8023 0x8432e845f0892) (w 0x1cbc0d280130022 0xffc1e880030e76 0x2c006801d0012 0x460078005050a)) (q (w 0x4e05181a501bd 0xffc1e880030022 0x2c006801d0012 0x460078005050a) (w 0xc00880130e61 0x7400483ff07a2 0x14142800b001a 0xcc40814011801e))) (q (q (w 0x442aa81a50892 0x3400483d10006 0x360078005050a 0x841ff80d7000d) (w 0x34472807f144e 0x400280030012 0x1eb41db8500800f 0x7409680a307fe)) (q (w 0x289c01f800b050a 0x1c3f18001000a 0x341b68009001a 0xf440d28500801f) (w 0xa1400e812d0146 0xc513803f0016 0x1c3f18001000a 0x241ff800d0f5a)))))) (q (q (w 0x28c06f4003801e 0x1dc115894f0cce 0xffc000822501f2 0x86c005801d0012) (w 0x24000801b0006 0x1654001822f0006 0x1801f0006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1355,(R u127 (R u111 Z2425 111) 127),Z3764⟩,⟨(R Z405 u70 70),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨Z830,(R u98 Z1937 98),(R u126 Z2998 126),Z4010⟩,⟨(R (R Z1126 u70 70) u94 94),(R u98 Z2145 98),Z3524,Z4084⟩⟩,⟨⟨(R u1 Z101 1),(R u92 Z1429 92),Z2539,Z3813⟩,⟨Z530,Z1782,(R u126 Z2781 126),(R Z3954 u14 14)⟩,⟨(R u82 Z912 82),(R u111 Z1999 111),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4029⟩,⟨Z1182,(R (R Z2195 u47 47) u59 59),Z3602,Z4107⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2623,Z3854⟩,⟨(R u92 (R u76 Z603 76) 92),(R u98 Z1829 98),(R Z2884 u55 55),(R Z3971 u79 79)⟩,⟨Z961,Z2041,Z3321,Z4047⟩,⟨Z1223,Z2252,Z3644,Z4127⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1669 1) 34),Z2678,(R Z3897 u79 79)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z1888,Z2946,Z3990⟩,⟨Z1052,Z2080,Z3424,Z4066⟩,⟨Z1265,Z2307,Z3719,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1367 u31 31) u59 59),(R u48 (R Z2456 u47 47) 48),Z3787⟩,⟨(R u13 (R u1 Z423 1) 13),Z1746,Z2732,(R Z3941 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R u126 Z3010 126),Z4014⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3540,Z4092⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u76 Z1436 76) 92),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u76 Z541 76),Z1795,(R u126 Z2788 126),(R Z3958 u14 14)⟩,⟨Z934,(R u48 Z2013 48),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4034⟩,⟨Z1202,(R u111 Z2207 111),Z3616,Z4111⟩⟩,⟨⟨Z300,(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨(R u92 (R u76 Z610 76) 92),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),(R Z3976 u79 79)⟩,⟨Z965,Z2053,Z3327,Z4052⟩,⟨Z1227,(R u76 Z2259 76),Z3666,Z4131⟩⟩,⟨⟨Z345,(R u98 (R u65 Z1695 65) 98),Z2682,Z3901⟩,⟨(R u13 Z735 13),Z1901,(R (R Z2960 u123 123) u125 125),Z3994⟩,⟨Z1059,Z2093,Z3465,Z4071⟩,⟨Z1273,(R u48 Z2330 48),Z3726,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1381,Z2488,Z3794⟩,⟨(R u76 Z486 76),Z1764,(R (R Z2747 u119 119) u125 125),(R Z3945 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),(R Z3092 u59 59),Z4020⟩,⟨Z1156,(R u98 Z2163 98),Z3550,Z4096⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u76 Z1440 76) 92),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u76 Z548 76),(R u34 Z1801 34),(R u126 Z2799 126),(R Z3963 u79 79)⟩,⟨(R Z938 u20 20),(R u48 Z2020 48),(R u63 Z3271 63),Z4038⟩,⟨Z1212,(R u48 Z2224 48),Z3620,Z4117⟩⟩,⟨⟨Z310,(R u30 Z1620 30),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R u13 Z634 13),Z1855,(R Z2911 u128 128),Z3981⟩,⟨(R u82 Z1000 82),(R Z2061 u112 112),Z3337,Z4057⟩,⟨Z1235,Z2276,Z3683,Z4144⟩⟩,⟨⟨Z362,(R u34 Z1724 34),Z2692,Z3905⟩,⟨(R u48 Z786 48),(R u34 Z1910 34),Z2965,Z3998⟩,⟨Z1069,Z2112,Z3491,Z4075⟩,⟨Z1282,Z2362,Z3739,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u92 Z1425 92),Z2513,Z3805⟩,⟨Z524,Z1770,Z2753,(R Z3949 u14 14)⟩,⟨(R u82 Z903 82),(R u111 Z1986 111),Z3111,Z4024⟩,⟨(R Z1178 u119 119),Z2179,Z3577,Z4100⟩⟩,⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),(R u30 (R u13 Z1453 13) 30),(R (R Z2615 u55 55) u59 59),Z3843⟩,⟨(R u76 Z593 76),(R u34 Z1814 34),Z2878,(R Z3967 u79 79)⟩,⟨Z949,(R u48 Z2028 48),Z3317,Z4043⟩,⟨Z1216,Z2231,Z3637,Z4121⟩⟩,⟨⟨Z320,Z1659,Z2664,Z3884⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R Z1875 u5 5),(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨Z1023,Z2067,Z3359,Z4061⟩,⟨(R Z1256 u26 26),(R u13 Z2294 13),Z3697,Z4148⟩⟩,⟨⟨(R Z401 u70 70),(R u98 Z1732 98),Z2697,Z3910⟩,⟨(R u76 Z815 76),(R u34 Z1922 34),(R u126 Z2992 126),Z4006⟩,⟨Z1075,(R u34 Z2122 34),Z3498,Z4080⟩,⟨(R u82 Z1323 82),(R u126 Z2375 126),Z3760,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3773⟩,⟨Z406,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3001,Z4011⟩,⟨Z1129,(R u98 Z2148 98),Z3536,Z4089⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u76 Z1430 76) 92),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨Z531,Z1791,Z2782,(R Z3955 u14 14)⟩,⟨(R u82 Z914 82),(R u111 Z2002 111),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4030⟩,⟨Z1190,(R (R Z2196 u47 47) u59 59),Z3603,Z4108⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2624,Z3858⟩,⟨(R u76 Z606 76),(R u98 Z1836 98),Z2897,(R Z3973 u79 79)⟩,⟨Z962,Z2043,Z3322,Z4048⟩,⟨Z1224,(R u76 Z2253 76),Z3649,Z4128⟩⟩,⟨⟨Z333,(R u98 (R u65 Z1689 65) 98),Z2679,Z3898⟩,⟨(R (R Z723 u70 70) u94 94),Z1894,Z2947,Z3991⟩,⟨Z1053,Z2083,Z3446,Z4067⟩,⟨Z1267,(R u111 Z2313 111),Z3721,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z1369 92),(R u48 (R Z2458 u47 47) 48),Z3789⟩,⟨(R u13 (R u1 Z424 1) 13),Z1751,Z2733,(R Z3942 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,Z3015,Z4017⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3542,Z4093⟩⟩,⟨⟨(R u65 Z125 65),(R u92 (R u76 Z1437 76) 92),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u76 Z542 76),Z1796,(R u126 Z2793 126),(R Z3959 u14 14)⟩,⟨Z935,Z2014,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4035⟩,⟨(R (R Z1205 u20 20) u22 22),(R u111 Z2209 111),Z3617,Z4112⟩⟩,⟨⟨Z305,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u76 Z613 76),Z1850,(R (R Z2907 u119 119) u128 128),(R Z3977 u79 79)⟩,⟨Z967,Z2056,Z3328,Z4053⟩,⟨Z1228,(R u76 Z2265 76),Z3670,Z4141⟩⟩,⟨⟨(R Z348 u79 79),(R u34 Z1719 34),Z2683,Z3902⟩,⟨(R (R Z749 u31 31) u47 47),Z1903,(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨Z1063,Z2096,Z3467,Z4072⟩,⟨Z1274,(R u48 Z2331 48),Z3729,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1393 u95 95) u123 123),Z2499,Z3799⟩,⟨(R u76 Z497 76),Z1765,(R (R Z2748 u119 119) u125 125),(R Z3946 u14 14)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R (R Z1982 u47 47) u55 55),(R (R Z3093 u28 28) u59 59),Z4021⟩,⟨Z1158,Z2166,Z3560,Z4097⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1442 92),Z2594,Z3837⟩,⟨Z554,(R u34 Z1802 34),Z2802,(R Z3964 u79 79)⟩,⟨(R Z940 u20 20),Z2021,(R u63 (R u48 Z3272 48) 63),Z4039⟩,⟨Z1213,Z2226,Z3632,Z4118⟩⟩,⟨⟨Z317,(R (R Z1631 u28 28) u31 31),Z2647,Z3881⟩,⟨(R u13 Z637 13),Z1860,Z2912,Z3982⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2062 u112 112),Z3339,Z4058⟩,⟨Z1247,Z2281,Z3684,Z4145⟩⟩,⟨⟨Z378,(R u34 (R Z1729 u2 2) 34),Z2693,Z3906⟩,⟨(R u48 Z787 48),(R u34 Z1911 34),Z2968,Z4003⟩,⟨Z1070,Z2114,Z3493,Z4076⟩,⟨Z1285,(R u126 Z2363 126),Z3745,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u92 (R u76 Z1426 76) 92),Z2525,Z3806⟩,⟨Z525,Z1778,Z2756,(R Z3950 u14 14)⟩,⟨(R u82 Z906 82),(R u111 Z1989 111),(R u92 Z3112 92),Z4026⟩,⟨(R (R Z1179 u95 95) u119 119),Z2185,Z3579,Z4103⟩⟩,⟨⟨(R u76 Z172 76),(R u30 (R u13 Z1455 13) 30),(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨(R u92 (R u76 Z594 76) 92),(R u98 Z1826 98),(R Z2880 u55 55),(R Z3968 u79 79)⟩,⟨Z950,(R u48 Z2029 48),Z3318,Z4044⟩,⟨Z1217,(R u48 Z2235 48),Z3639,Z4122⟩⟩,⟨⟨(R Z323 u5 5),(R u34 (R u1 Z1663 1) 34),(R Z2670 u20 20),Z3885⟩,⟨(R (R Z719 u70 70) u77 77),(R Z1877 u5 5),(R (R Z2934 u59 59) u61 61),Z3986⟩,⟨Z1038,Z2070,Z3385,Z4062⟩,⟨(R Z1260 u26 26),(R (R Z2297 u47 47) u61 61),Z3703,Z4149⟩⟩,⟨⟨(R Z402 u70 70),(R u98 Z1735 98),Z2699,Z3911⟩,⟨Z817,(R u34 (R u6 Z1923 6) 34),Z2994,Z4007⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3500,Z4081⟩,⟨(R u92 (R u82 Z1328 82) 92),(R Z2377 u112 112),Z3761,(R u92 (R u82 Z1328 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u48 Z2446 48),Z3774⟩,⟨(R u13 (R u1 Z417 1) 13),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R u126 Z3003 126),Z4012⟩,⟨Z1130,(R u98 Z2151 98),Z3538,Z4090⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R u76 Z1432 76) 92),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z532,Z1792,Z2783,(R Z3956 u14 14)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2007 u119 119),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4031⟩,⟨Z1191,(R u111 Z2197 111),Z3613,Z4109⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2630,Z3860⟩,⟨(R u92 (R u76 Z607 76) 92),(R u98 Z1837 98),Z2898,(R Z3974 u79 79)⟩,⟨Z963,Z2044,Z3323,Z4050⟩,⟨Z1225,Z2257,Z3651,Z4129⟩⟩,⟨⟨Z336,(R u98 (R u65 Z1692 65) 98),Z2680,Z3899⟩,⟨(R u13 Z725 13),Z1898,Z2948,Z3992⟩,⟨Z1057,Z2088,Z3463,Z4068⟩,⟨Z1268,(R (R Z2327 u77 77) u125 125),Z3722,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u92 Z1370 92),(R u48 (R Z2459 u47 47) 48),Z3791⟩,⟨(R u65 Z446 65),Z1754,Z2736,(R Z3943 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1965,Z3071,Z4018⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3543,Z4094⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1438 92),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u76 Z546 76),Z1799,(R u126 Z2794 126),(R Z3961 u79 79)⟩,⟨Z936,(R u48 Z2016 48),(R u63 Z3269 63),Z4036⟩,⟨Z1210,(R Z2220 u123 123),Z3618,Z4114⟩⟩,⟨⟨Z308,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R Z2643 u119 119),Z3868⟩,⟨(R u13 Z630 13),Z1852,(R (R Z2909 u119 119) u128 128),(R Z3978 u79 79)⟩,⟨(R u82 Z997 82),(R Z2058 u112 112),Z3333,Z4054⟩,⟨Z1231,(R u76 Z2269 76),Z3680,Z4142⟩⟩,⟨⟨(R Z352 u79 79),(R u34 Z1720 34),Z2690,Z3903⟩,⟨Z777,Z1905,(R Z2963 u125 125),Z3996⟩,⟨Z1064,Z2106,Z3488,Z4073⟩,⟨Z1277,(R (R Z2354 u14 14) u62 62),Z3733,Z4162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u92 (R u76 Z1423 76) 92),Z2511,Z3800⟩,⟨(R u76 Z498 76),Z1766,(R (R Z2750 u119 119) u125 125),(R Z3947 u14 14)⟩,⟨(R u82 Z901 82),(R (R Z1983 u47 47) u55 55),(R (R Z3094 u28 28) u59 59),Z4022⟩,⟨Z1161,Z2170,Z3574,Z4098⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2597,Z3840⟩,⟨Z558,(R u34 Z1811 34),Z2859,(R Z3965 u79 79)⟩,⟨(R Z941 u20 20),(R u48 Z2025 48),(R u63 Z3273 63),Z4040⟩,⟨Z1214,(R u48 Z2228 48),Z3633,Z4119⟩⟩,⟨⟨Z318,(R u92 Z1649 92),Z2652,Z3882⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),Z1866,Z2920,Z3983⟩,⟨(R u82 Z1009 82),Z2064,Z3341,Z4059⟩,⟨Z1248,(R u13 Z2283 13),Z3686,Z4146⟩⟩,⟨⟨Z399,(R u98 Z1730 98),Z2695,Z3907⟩,⟨(R u48 Z797 48),(R u34 Z1916 34),(R (R Z2990 u26 26) u62 62),Z4004⟩,⟨Z1072,Z2117,Z3495,Z4077⟩,⟨Z1286,(R u126 Z2365 126),Z3756,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 Z1427 92),Z2537,Z3808⟩,⟨Z528,Z1780,(R (R Z2778 u22 22) u62 62),(R Z3951 u14 14)⟩,⟨(R u82 Z907 82),Z1991,(R (R Z3118 u123 123) u128 128),Z4027⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3598,Z4104⟩⟩,⟨⟨(R u76 Z176 76),(R u13 Z1464 13),(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R u92 (R u76 Z597 76) 92),(R u98 Z1827 98),(R Z2881 u55 55),(R Z3969 u79 79)⟩,⟨Z952,(R u48 Z2031 48),Z3319,Z4045⟩,⟨Z1218,(R u48 Z2240 48),Z3641,Z4125⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1666 1) 34),(R Z2671 u20 20),Z3886⟩,⟨(R (R Z720 u77 77) u94 94),Z1881,(R (R Z2935 u59 59) u61 61),Z3987⟩,⟨(R (R Z1044 u5 5) u22 22),Z2076,Z3392,Z4063⟩,⟨Z1262,(R u111 Z2303 111),Z3706,Z4150⟩⟩,⟨⟨(R Z403 u70 70),(R u98 Z1736 98),Z2700,Z3912⟩,⟨(R u76 Z820 76),(R u98 Z1932 98),Z2995,Z4008⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3505,Z4082⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u127 (R u111 Z2420 111) 127),Z3762,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u48 Z2448 48),Z3784⟩,⟨(R u1 Z420 1),(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61),(R (R Z3940 u14 14) u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R u126 Z3004 126),Z4013⟩,⟨Z1135,(R u98 Z2152 98),Z3539,Z4091⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1433 92),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R Z536 u12 12),Z1794,(R u126 Z2787 126),(R Z3957 u14 14)⟩,⟨Z917,Z2011,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4032⟩,⟨Z1192,(R u111 Z2201 111),Z3614,Z4110⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1498 u77 77) u94 94) u125 125),Z2636,Z3861⟩,⟨(R u92 (R u76 Z608 76) 92),(R u98 Z1839 98),Z2901,(R Z3975 u79 79)⟩,⟨Z964,Z2047,Z3325,Z4051⟩,⟨Z1226,(R u76 Z2258 76),Z3661,Z4130⟩⟩,⟨⟨Z342,(R u98 (R u65 Z1694 65) 98),Z2681,Z3900⟩,⟨(R u13 Z726 13),Z1900,(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨Z1058,Z2089,Z3464,Z4069⟩,⟨Z1271,Z2329,Z3724,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u92 Z1375 92),(R u48 (R Z2460 u47 47) 48),Z3793⟩,⟨(R u65 Z452 65),Z1763,Z2745,(R Z3944 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1971,Z3085,Z4019⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3546,Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1439 76) 92),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u76 Z547 76),(R u34 Z1800 34),Z2795,(R Z3962 u79 79)⟩,⟨Z937,(R u48 Z2019 48),(R u63 (R u48 Z3270 48) 63),Z4037⟩,⟨Z1211,Z2223,Z3619,Z4116⟩⟩,⟨⟨Z309,Z1606,(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u13 Z631 13),Z1854,(R (R Z2910 u119 119) u128 128),(R Z3979 u79 79)⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2059 u112 112),Z3335,Z4055⟩,⟨Z1234,(R Z2270 u112 112),Z3682,Z4143⟩⟩,⟨⟨Z353,(R u34 Z1721 34),Z2691,Z3904⟩,⟨Z785,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨Z1065,Z2109,Z3489,Z4074⟩,⟨Z1280,(R u126 Z2361 126),Z3735,Z4163⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1424 92),Z2512,Z3803⟩,⟨Z512,Z1769,(R (R Z2752 u119 119) u125 125),(R Z3948 u14 14)⟩,⟨(R u82 Z902 82),(R (R Z1984 u47 47) u55 55),(R (R Z3096 u28 28) u59 59),Z4023⟩,⟨(R (R Z1177 u95 95) u119 119),Z2174,Z3575,Z4099⟩⟩,⟨⟨Z139,(R u30 Z1452 30),Z2598,Z3841⟩,⟨(R Z564 u79 79),(R u34 Z1813 34),Z2875,(R Z3966 u79 79)⟩,⟨Z948,(R u48 Z2026 48),(R u63 (R u48 Z3274 48) 63),Z4042⟩,⟨Z1215,(R u48 Z2229 48),Z3635,Z4120⟩⟩,⟨⟨Z319,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2653,Z3883⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R Z1874 u5 5),Z2922,Z3984⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2065,Z3357,Z4060⟩,⟨Z1251,(R u13 Z2285 13),Z3688,Z4147⟩⟩,⟨⟨(R Z400 u70 70),(R u98 Z1731 98),Z2696,Z3908⟩,⟨(R u76 Z814 76),(R u34 Z1917 34),(R (R Z2991 u26 26) u62 62),Z4005⟩,⟨Z1074,(R u34 Z2119 34),Z3496,Z4079⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u126 Z2374 126),Z3758,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 (R u76 Z1428 76) 92),Z2538,Z3809⟩,⟨Z529,Z1781,(R (R Z2779 u22 22) u62 62),(R Z3953 u14 14)⟩,⟨(R u82 Z910 82),(R u111 Z1993 111),(R u126 Z3220 126),Z4028⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3601,Z4106⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R u92 (R u76 Z599 76) 92),(R u98 Z1828 98),(R Z2883 u55 55),(R Z3970 u79 79)⟩,⟨Z960,Z2040,Z3320,Z4046⟩,⟨Z1222,(R Z2247 u12 12),Z3642,Z4126⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1668 1) 34),(R Z2673 u20 20),(R Z3896 u14 14)⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z1886,(R (R Z2938 u59 59) u61 61),Z3988⟩,⟨Z1051,Z2077,Z3397,Z4065⟩,⟨Z1264,(R u111 Z2304 111),Z3716,Z4153⟩⟩,⟨⟨Z404,(R u98 Z1737 98),Z2706,Z3913⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1936 98),(R u126 Z2997 126),Z4009⟩,⟨(R u82 Z1115 82),(R u34 Z2134 34),Z3521,Z4083⟩,⟨Z1341,(R u127 (R u111 Z2422 111) 127),Z3763,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
