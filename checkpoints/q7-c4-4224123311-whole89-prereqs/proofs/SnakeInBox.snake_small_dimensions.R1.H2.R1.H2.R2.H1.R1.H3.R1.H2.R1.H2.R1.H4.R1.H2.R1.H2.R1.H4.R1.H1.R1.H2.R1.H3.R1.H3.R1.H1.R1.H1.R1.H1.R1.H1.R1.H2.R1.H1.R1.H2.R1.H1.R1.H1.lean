import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2082589 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15369683030) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 26391433527310) (lf 8929188018558074372242) (lf 3211543)) (node (lf 783705509597364358) (lf 134152566751380) (lf 6241869907) (lf 3219847)) (node (lf 1253401) (lf 1679561) (lf 62129454243913) (lf 12214255646)) (node (lf 1417379) (lf 7315497035) (lf 64329148555347) (lf 113261912113206))) (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 1369155862660497424) (lf 14564368533) (lf 3277113)) (node (lf 7674638256168252850312) (lf 35737953558553) (lf 14832853149) (lf 15369109520)) (node (lf 972865490711134344) (lf 127007486189767) (lf 9150666052579048063176) (lf 11678277678)) (node (lf 10847144912192639614982) (lf 43985767317574) (lf 66528306159701) (lf 12483076154))) (node (node (node (lf 1122313) (lf 136355683172466) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 14564384919) (lf 3342663)) (node (lf 86321931657363) (lf 12550815914) (lf 106993846205060452603936802) (lf 113259898847256)) (node (lf 18144022421519) (lf 7047094345) (lf 129758144315562) (lf 827427)) (node (lf 15637749927) (lf 62127843434513) (lf 66528305946681) (lf 131954281152576))) (node (node (lf 17043571204103) (lf 133602945179827) (lf 8120901657) (lf 3309923)) (node (lf 47832446984211) (lf 614467) (lf 57731273482279) (lf 12886179904)) (node (lf 106113677861009) (lf 58829979623499) (lf 8855504637150434525356) (lf 11677491246)) (node (lf 129204361715851) (lf 1080978823360086160) (lf 1999068) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 133055269191766) (lf 1597575) (lf 1597575)) (lf 97318524510351) (lf 6241820755) (lf 3227941)) (node (lf 927837190347636870) (lf 31339772698647) (lf 14832853203) (lf 9663963152)) (node (lf 88520954929301) (lf 1876173) (lf 13282196222757368004680) (lf 1597470)) (node (lf 1876137) (lf 761933) (lf 63779392602162) (lf 15369420854))) (node (node (node (lf 4765048839) (lf 16242221170) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 9003002018649834406036) (lf 3277117)) (node (lf 188435) (lf 1405189058262908952) (lf 1794263) (lf 133050571571216)) (node (lf 6107389983) (lf 127007083520135) (lf 1925227) (lf 12483584058)) (node (lf 100616656707719) (lf 14027448523) (lf 136905641320661) (lf 131953878499386))) (node (node (lf 110511187370119) (lf 8855301943827497320592) (lf 14430036119) (lf 3342667)) (node (lf 117108525703317) (lf 4362543153) (lf 8929260084949279064226) (lf 15369175064)) (node (lf 18144022437905) (lf 14564270279) (lf 1639370194860933196) (lf 15436374118)) (node (lf 1044931881915957384) (lf 5436416017) (lf 66528238829624) (lf 13826023502))) (node (node (lf 25840603750407) (lf 102816619585683) (lf 136903762043081) (lf 3309929)) (node (lf 47832446984199) (lf 1663171) (lf 56631426072614) (lf 14362574934)) (node (lf 105563922038928) (lf 129206509478091) (lf 62129655578672) (lf 119858445107246)) (node (lf 8633913990596238000266) (lf 63228026200147) (lf 3187075) (lf 16644595832)))) (node (node (node (node (lf 1335443) (lf 126458467762266) (lf 1335443) (lf 1335443)) (lf 96768768688270) (lf 7852499029) (lf 3162407)) (node (lf 88520417992841) (lf 30790016876566) (lf 1810525) (lf 102264245534736)) (node (lf 119307817394327) (lf 47834058006599) (lf 132506789404841) (lf 827422)) (node (lf 1026919682631073954) (lf 14832771277) (lf 134706483585203) (lf 133053121708086))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 132504104607919) (lf 48934106488855) (lf 3195205)) (node (lf 679955) (lf 483379) (lf 6241853521) (lf 10200834072)) (node (lf 121506840682645) (lf 7896134315035445444742) (lf 59380809154602) (lf 1335363)) (node (lf 127005338427527) (lf 13893197967) (lf 134706483601589) (lf 13087801408))) (node (node (lf 110512261243017) (lf 32439284424723) (lf 5973401673) (lf 3342675)) (node (lf 1237015) (lf 35737886392352) (lf 893029) (lf 133051108442136)) (node (lf 2214846481) (lf 15638077641) (lf 132507057873069) (lf 16107462768)) (node (lf 102816082665643) (lf 114912858316945) (lf 16712106216) (lf 14631329882))) (node (node (lf 9961593105863934074886) (lf 6863008549520194945170) (lf 136903761928345) (lf 3342701)) (node (lf 100615582834823) (lf 696393) (lf 127008828350631) (lf 15436316774)) (node (lf 417827) (lf 129206509461643) (lf 132507057856689) (lf 128654538260526)) (node (lf 15906250925) (lf 63228026183699) (lf 3252619) (lf 15369617486)))) (node (node (node (node (lf 1006706695) (lf 136354072559706) (lf 1006706695) (lf 1006706695)) (lf 35737416622097) (lf 16443416787) (lf 3309867)) (node (lf 792721505079378056) (lf 12282380454) (lf 14832853205) (lf 113259361976336)) (node (lf 720660063086346376) (lf 56630151012359) (lf 136905372803273) (lf 16107044894)) (node (lf 56628003266567) (lf 44535523139655) (lf 134156727763122) (lf 13087752250))) (node (node (node (lf 11208417415) (lf 133056611369066) (lf 11208417415) (lf 11208417415)) (lf 132503030833297) (lf 48384350666774) (lf 3342661)) (node (lf 12013723795) (lf 12550815914) (lf 6174670880) (lf 102264782405656)) (node (lf 14765260957) (lf 5436416071) (lf 130307900137643) (lf 14362001443)) (node (lf 8486322021408760414342) (lf 5436465229) (lf 16443416757) (lf 12885729344))) (node (node (lf 13624270987) (lf 11289668611578869858322) (lf 8120901717) (lf 3293533)) (node (lf 47830836387863) (lf 12953452704) (lf 1941733) (lf 1335452)) (node (lf 4362346513) (lf 8560262142083443769480) (lf 16175177933) (lf 16644333688)) (node (lf 129205167038635) (lf 132505178579089) (lf 136905574121688) (lf 15436636262))) (node (node (lf 113809185431687) (lf 8929061901273685835922) (lf 1117012018962432152) (lf 3309941)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 127558852591782) (lf 16644276344)) (node (lf 1466531) (lf 8634058123378647646346) (lf 132506990543024) (lf 102266795671606)) (node (lf 26941189349391) (lf 133605361361107) (lf 3350935) (lf 133054732320846))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 26391433494542) (lf 8929206032956583854226) (lf 3277083)) (node (lf 927820697673220230) (lf 1499191) (lf 6241869899) (lf 83572547584016)) (node (lf 31338296188951) (lf 1745097) (lf 66527500755017) (lf 12482723870)) (node (lf 1482915) (lf 6241787981) (lf 64329148424243) (lf 117659958689846))) (node (node (node (lf 4764852231) (lf 16107044965) (lf 4764852231) (lf 4764852231)) (lf 106114751783085) (lf 16443482325) (lf 3309881)) (node (lf 936845490254913672) (lf 66524816023607) (lf 14832803997) (lf 126453501706256)) (node (lf 972865490711117960) (lf 113812943986823) (lf 8855486620552901755048) (lf 12214255651)) (node (lf 100617059377319) (lf 43985767317518) (lf 1675403390463279188) (lf 15369453626))) (node (node (lf 1188989885655097350) (lf 7084346957107568115856) (lf 119311441649815) (lf 3162443)) (node (lf 117108257235091) (lf 2588730) (lf 106994141352965631956762658) (lf 117657945423896)) (node (lf 2080563215) (lf 7047159881) (lf 129207784521898) (lf 1335397)) (node (lf 11879653513) (lf 7583965261) (lf 66527500640313) (lf 133053792796736))) (node (node (lf 25840603766799) (lf 102816485367955) (lf 103972048106303450790821912) (lf 3342691)) (node (lf 30238650327047) (lf 680003) (lf 57181517660230) (lf 1278019)) (node (lf 88521156264080) (lf 58829979639883) (lf 1974385) (lf 13087653934)) (node (lf 129205167022219) (lf 1728595) (lf 1933532) (lf 16241279043)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 97318524477583) (lf 7852433491) (lf 3260709)) (node (lf 1187857) (lf 30239992635415) (lf 14832853195) (lf 10939924496)) (node (lf 84122774184073) (lf 1876181) (lf 13282196226605860028488) (lf 13825064990)) (node (lf 1482925) (lf 14027432139) (lf 63228495937586) (lf 126456051843126))) (node (node (node (lf 9597689991) (lf 16643981413) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 1761367) (lf 3309885)) (node (lf 3422740499) (lf 1405189058732695576) (lf 1794255) (lf 136349106503696)) (node (lf 6107389971) (lf 127008023109831) (lf 59930565173323) (lf 12885426211)) (node (lf 127005875314855) (lf 14027448519) (lf 136905641320629) (lf 133053390143546))) (node (node (lf 110512261111943) (lf 8855301943827497287824) (lf 972895731106496662) (lf 3244369)) (node (lf 117110136316053) (lf 4362543137) (lf 8929278099347788546210) (lf 126454038577176)) (node (lf 35736342749209) (lf 15638012103) (lf 1639371844329701452) (lf 15704342563)) (node (lf 1400875) (lf 7583965201) (lf 66527433523256) (lf 14362001475))) (node (node (lf 43432789794823) (lf 133603213631667) (lf 119311441666201) (lf 3342697)) (node (lf 84023517546404981246148614) (lf 1728707) (lf 128108608643271) (lf 14631010394)) (node (lf 1335331) (lf 113813212455051) (lf 62129655382064) (lf 11677769774)) (node (lf 8633913991695749628042) (lf 63228026216531) (lf 3195139) (lf 117661569302606)))) (node (node (node (node (lf 1597587) (lf 128657491050586) (lf 1597587) (lf 1597587)) (lf 96768768655502) (lf 6241820693) (lf 3211559)) (node (lf 97317584773263) (lf 30239925518358) (lf 6241869909) (lf 105562780467216)) (node (lf 119307280507017) (lf 56630687899719) (lf 136904835915977) (lf 1875998)) (node (lf 1368103) (lf 15906513101) (lf 133605898215603) (lf 136351656640566))) (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 132503030849681) (lf 47834326425623) (lf 3227973)) (node (lf 10134659219) (lf 483371) (lf 6241853473) (lf 10939990040)) (node (lf 10738704532) (lf 8486430125394151096454) (lf 58830449360938) (lf 1597603)) (node (lf 127005875298439) (lf 13893165199) (lf 16712114389) (lf 113262583201856))) (node (node (lf 900803498022609030) (lf 63225878470707) (lf 8120901719) (lf 3178841)) (node (lf 17044108140563) (lf 1581232) (lf 958565) (lf 136349643374616)) (node (lf 4362346527) (lf 15638143177) (lf 15906726093) (lf 16241279011)) (node (lf 96218878664843) (lf 132505178595529) (lf 16712106200) (lf 1597541))) (node (node (lf 96216999387275) (lf 8929061901273753084066) (lf 1117012018962530504) (lf 3285391)) (node (lf 118207768879239) (lf 827465) (lf 127558852821190) (lf 15704752234)) (node (lf 811043) (lf 129207314768011) (lf 132507057660081) (lf 131953073193006)) (node (lf 129754184655018) (lf 102158438002440724053245970) (lf 3260675) (lf 126457662455886)))) (node (node (node (node (lf 2617319431) (lf 15435874405) (lf 2617319431) (lf 2617319431)) (lf 62126769446959) (lf 14295916693) (lf 3211569)) (node (lf 936836693155233928) (lf 12282380438) (lf 121510733455517) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 56630687883271) (lf 136905372803241) (lf 16241279006)) (node (lf 56628540137479) (lf 44535523139599) (lf 1099011914909499570) (lf 113262180548666))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 106114751733905) (lf 47834259308566) (lf 3162439)) (node (lf 14161207443) (lf 1532082) (lf 5906235424) (lf 105563317338136)) (node (lf 14765236372) (lf 5973286983) (lf 129207851638955) (lf 14362632278)) (node (lf 8486322024707295297670) (lf 5436465225) (lf 9150688575524852891828) (lf 15369502784))) (node (node (lf 13624500363) (lf 11289920815357025861650) (lf 5973385241) (lf 3342685)) (node (lf 47832447000599) (lf 12953452704) (lf 2007269) (lf 11678220334)) (node (lf 88521223381137) (lf 1663051) (lf 16175177901) (lf 100067235512366)) (node (lf 129204227498123) (lf 132505178546321) (lf 16443613405) (lf 15704342595))) (node (node (lf 113811198713999) (lf 12148170901) (lf 1117012018828214424) (lf 3342709)) (node (lf 819738705199775878) (lf 1646787) (lf 127008761233574) (lf 286750)) (node (lf 1859747) (lf 1679437) (lf 132506722107568) (lf 105565330604086)) (node (lf 26941189316623) (lf 133605092909203) (lf 3293449) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 128657222615126) (lf 1204359) (lf 1204359)) (lf 25841342136334) (lf 1744981) (lf 3178789)) (node (lf 927837190414786698) (lf 31339772796967) (lf 6107586635) (lf 10470162448)) (node (lf 3246879176145877778452) (lf 1876169) (lf 66528037642313) (lf 12885426206)) (node (lf 1417385) (lf 7315529805) (lf 63779392733266) (lf 119858981978166))) (node (node (node (lf 2617434119) (lf 16108003440) (lf 2617434119) (lf 2617434119)) (lf 97318524526737) (lf 14832803989) (lf 3178813)) (node (lf 1204243) (lf 66524279136281) (lf 14832738461) (lf 128652524994576)) (node (lf 3959676947) (lf 127008023060679) (lf 9150634525732254580904) (lf 12215148598)) (node (lf 96218610196615) (lf 43985767284750) (lf 1675405039932047444) (lf 126456320278586))) (node (node (lf 84122371432583) (lf 8855301943827497320616) (lf 14430134471) (lf 3244363)) (node (lf 99516339626131) (lf 2588736) (lf 133606435250403) (lf 119856968712216)) (node (lf 17594266599438) (lf 5973286921) (lf 1941613) (lf 1876131)) (node (lf 15637815465) (lf 5436448785) (lf 66528238960728) (lf 136352327729216))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 136903762043093) (lf 3178857)) (node (lf 47830836371463) (lf 811075) (lf 57181517660198) (lf 1597596)) (node (lf 105563922071704) (lf 12175256455500821782594) (lf 62129454063665) (lf 113261375242286)) (node (lf 6862972516324592599178) (lf 50033618231379) (lf 16376496348) (lf 16241942642)))) (node (node (node (node (lf 1335435) (lf 14630559834) (lf 1335435) (lf 1335435)) (lf 96218744414351) (lf 6241853525) (lf 3309861)) (node (lf 44532435656719) (lf 30790016974886) (lf 14698569931) (lf 95667175669776)) (node (lf 119307280507029) (lf 1026937276964864194) (lf 136905372803303) (lf 14362001438)) (node (lf 1876141) (lf 14832738507) (lf 134706483716307) (lf 128655075131446))) (node (node (node (lf 10134560903) (lf 16644874360) (lf 10134560903) (lf 10134560903)) (lf 132503030849705) (lf 48934106587207) (lf 3350935)) (node (lf 5570224147) (lf 1531963) (lf 1761487) (lf 10470227992)) (node (lf 155035032076306) (lf 127007486173319) (lf 59380809351242) (lf 12886237248)) (node (lf 100617059360903) (lf 14027448463) (lf 16443662549) (lf 136351925076026))) (node (node (lf 92919001391241) (lf 8855301943827363070096) (lf 1777753) (lf 3162451)) (node (lf 954862087250813074) (lf 4362477601) (lf 827491) (lf 128653061865496)) (node (lf 2214846489) (lf 13490512009) (lf 16175177963) (lf 15704809578)) (node (lf 58827831894059) (lf 101553901283135817486237712) (lf 136905641238745) (lf 14362894422))) (node (node (lf 43433863536647) (lf 133602945163411) (lf 136903762043033) (lf 3178861)) (node (lf 100615582834835) (lf 1859779) (lf 128108608643239) (lf 1278053)) (node (lf 319523) (lf 129207314784459) (lf 62129386946608) (lf 15369355310)) (node (lf 11879686315) (lf 50033618214931) (lf 3219847) (lf 119860592590926)))) (node (node (node (node (lf 873787397950750854) (lf 131956025983066) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218677297294) (lf 14564368595) (lf 3260711)) (node (lf 114910844559497) (lf 100617327796375) (lf 6241869901) (lf 9664225296)) (node (lf 119307817394325) (lf 56630687948871) (lf 136904835915945) (lf 15435874334)) (node (lf 30239724199943) (lf 15906611405) (lf 134156727894226) (lf 105565599039546))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 106114751766673) (lf 48384350765126) (lf 3260741)) (node (lf 12013707411) (lf 3959840811) (lf 6174736464) (lf 95667712540696)) (node (lf 120957017759892) (lf 8486466154191170060422) (lf 130307900334283) (lf 13825064995)) (node (lf 6715398561535624495238) (lf 936862535504150670) (lf 16712114357) (lf 117660629778496))) (node (node (lf 900812294115631238) (lf 63225610002451) (lf 5973401625) (lf 3211609)) (node (lf 17044108140551) (lf 1581216) (lf 1876195) (lf 1277982)) (node (lf 2214797329) (lf 14564270217) (lf 15906726061) (lf 16241680498)) (node (lf 129204361732267) (lf 114912858284177) (lf 136905574121688) (lf 1876163))) (node (node (lf 113809185431691) (lf 8929043885775664726162) (lf 977398781112287384) (lf 3178869)) (node (lf 118209782161559) (lf 696397) (lf 127558852821158) (lf 16107405424)) (node (lf 1368227) (lf 8043708269824413548682) (lf 132506990739664) (lf 133052584837166)) (node (lf 1433647) (lf 102158438020455122562727954) (lf 3293443) (lf 128656685744206)))) (node (node (node (node (lf 4764803079) (lf 15436914790) (lf 4764803079) (lf 4764803079)) (lf 62125695688721) (lf 14832836821) (lf 3309875)) (node (lf 936845489248256136) (lf 12282282134) (lf 14832853197) (lf 119856431841296)) (node (lf 972865490711134356) (lf 98531217785703672605851654) (lf 132506789159081) (lf 16643981342)) (node (lf 10846928735012479320070) (lf 44535523106831) (lf 133605831098546) (lf 117660227125306))) (node (node (node (lf 13356032135) (lf 133057014022256) (lf 13356032135) (lf 13356032135)) (lf 132504104607913) (lf 14564384979) (lf 3211591)) (node (lf 14161436819) (lf 1532074) (lf 1859683) (lf 10201096216)) (node (lf 120957017759892) (lf 7047028807) (lf 129758144512202) (lf 14630469667)) (node (lf 11879653543) (lf 7583965263) (lf 2039929) (lf 126456722931776))) (node (node (lf 111062084075659) (lf 102816619602099) (lf 8120901705) (lf 3318163)) (node (lf 30238650327059) (lf 1597507) (lf 1892455) (lf 12215091254)) (node (lf 106113677893785) (lf 50033081294923) (lf 132507057627309) (lf 102266258800686)) (node (lf 102816082649227) (lf 941365585509941392) (lf 16376496348) (lf 15705071722))) (node (node (lf 113811198697611) (lf 16443154611) (lf 1794139) (lf 3252619)) (node (lf 963853893275631750) (lf 1679555) (lf 1908841) (lf 1335326)) (node (lf 19596607522) (lf 5436448843) (lf 1085497268139327664) (lf 12214362166)) (node (lf 216198623455920142) (lf 133605361344659) (lf 3326217) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 5973385299) (lf 3195173)) (node (lf 927837190414786694) (lf 31339772796951) (lf 50583642456138) (lf 9663922192)) (node (lf 3246879176145877778440) (lf 1745101) (lf 13282160193960349040712) (lf 548894)) (node (lf 1482921) (lf 7315628109) (lf 63779392733234) (lf 12214640694))) (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 132503030849709) (lf 16443416725) (lf 3244349)) (node (lf 172051) (lf 66524816023577) (lf 995415378645057692) (lf 131951059927056)) (node (lf 6107160595) (lf 118210990497927) (lf 9150666052578913616040) (lf 12482723875)) (node (lf 127005338443943) (lf 43435675926542) (lf 16712114419) (lf 128655343566906))) (node (node (lf 92919001325703) (lf 8855234388183685070992) (lf 14430134423) (lf 3260747)) (node (lf 99516339658901) (lf 1581121) (lf 8634112179769926238370) (lf 10201374744)) (node (lf 1318945) (lf 14027399367) (lf 62129722712141) (lf 15435874339)) (node (lf 15637749897) (lf 7583965257) (lf 66528238960696) (lf 13825065027))) (node (node (lf 43433863553039) (lf 133602810945683) (lf 119311441764505) (lf 3211625)) (node (lf 47832447049751) (lf 1630403) (lf 57181517430822) (lf 13825704014)) (node (lf 105563922071696) (lf 12175328519691929477186) (lf 62129655578704) (lf 117659421818926)) (node (lf 8633859947400709554314) (lf 63227757764691) (lf 3162371) (lf 16643981379)))) (node (node (node (node (lf 1597579) (lf 15369715802) (lf 1597579) (lf 1597579)) (lf 96768768688294) (lf 7852466261) (lf 3326245)) (node (lf 2951695242168969052168) (lf 30790016974870) (lf 120960977617098) (lf 100065222246416)) (node (lf 88520954929289) (lf 1630279) (lf 132506789404873) (lf 14630469662)) (node (lf 1876149) (lf 15906480331) (lf 134706483716275) (lf 131953610063926))) (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 48934106587159) (lf 3178821)) (node (lf 417811) (lf 3959840811) (lf 14631485646) (lf 10200793112)) (node (lf 155037179789330) (lf 127008023044231) (lf 59380809351210) (lf 1597475)) (node (lf 127005875364007) (lf 113813078204559) (lf 16443662517) (lf 12885450816))) (node (node (lf 110511187435657) (lf 1466419) (lf 5973401685) (lf 3277139)) (node (lf 954862087519248530) (lf 35737953509409) (lf 860261) (lf 131951596797976)) (node (lf 35736342749201) (lf 14564335817) (lf 132507057873101) (lf 16107044899)) (node (lf 1342104577880973346) (lf 132505178595533) (lf 136905574121688) (lf 14630469699))) (node (node (lf 43433863667727) (lf 133603213598867) (lf 136903762026649) (lf 3244397)) (node (lf 118207768879251) (lf 630857) (lf 128108608413863) (lf 1876124)) (node (lf 352291) (lf 129206375243915) (lf 132507057856721) (lf 126455514972206)) (node (lf 15906218155) (lf 63227757748243) (lf 3227907) (lf 13825253454)))) (node (node (node (node (lf 1105927) (lf 133055537627226) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 14832804051) (lf 3309863)) (node (lf 114910844690577) (lf 100617260679318) (lf 1567303803656110156) (lf 13087408144)) (node (lf 119307280490633) (lf 47834057990151) (lf 128108608430249) (lf 15704342558)) (node (lf 56628540203047) (lf 1695823) (lf 134156727894194) (lf 12482797626))) (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 132504104607917) (lf 48384350765078) (lf 3293509)) (node (lf 14161191059) (lf 12550815914) (lf 6174736416) (lf 100065759117336)) (node (lf 120957017759892) (lf 1646665) (lf 130307900334251) (lf 13825761358)) (node (lf 8486285992611741450374) (lf 1712209) (lf 136905641074869) (lf 119859653066816))) (node (node (lf 11476787339) (lf 63225878437907) (lf 66526426882073) (lf 3244381)) (node (lf 30238650343447) (lf 12953452704) (lf 1908965) (lf 1277987)) (node (lf 4362346521) (lf 15638012041) (lf 130307900154029) (lf 16643981347)) (node (lf 102815948431499) (lf 132505178595473) (lf 16712007896) (lf 15435874371))) (node (node (lf 96216999387271) (lf 8929061900174174208146) (lf 1117012018962530456) (lf 3277173)) (node (lf 118209782145171) (lf 827469) (lf 1044962122311188646) (lf 16241623154)) (node (lf 1400995) (lf 8634004080183119200394) (lf 132506990739632) (lf 136351119769646)) (node (lf 26941189349415) (lf 133605092925651) (lf 3326211) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 62126769446929) (lf 16443449557) (lf 3211577)) (node (lf 936845490254913678) (lf 100617260679318) (lf 121510733389981) (lf 9664503824)) (node (lf 972861642219094152) (lf 98531217821732469624815622) (lf 136904835670185) (lf 11677319203)) (node (lf 10847144907794593103878) (lf 43435743043599) (lf 2007157) (lf 119859250413626))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030800529) (lf 14564384967) (lf 3293511)) (node (lf 945853788350218387) (lf 12550815914) (lf 63229100089443) (lf 13087473688)) (node (lf 2214846479) (lf 5973352521) (lf 129758144512170) (lf 14631067738)) (node (lf 11342766217) (lf 5436465169) (lf 66528306077785) (lf 128655746220096))) (node (node (lf 1171471) (lf 100617462112403) (lf 5973286937) (lf 3162467)) (node (lf 47830836371475) (lf 581699) (lf 57731273482311) (lf 12483526714)) (node (lf 106113677893777) (lf 58829174317131) (lf 15906480301) (lf 105564793733166)) (node (lf 129205167055019) (lf 1080978823360118928) (lf 1999084) (lf 16107044931))) (node (node (lf 113811198697607) (lf 16443154581) (lf 51133398278219) (lf 3187075)) (node (lf 963870385950048390) (lf 1745091) (lf 66528037642343) (lf 11677319198)) (node (lf 1384611) (lf 6241755211) (lf 1990771) (lf 13087719478)) (node (lf 26391433527334) (lf 8043744303020015894674) (lf 3244303) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a421c4d10a91 0x1a4a422c21d043e 0x2116422868d0436 0x138a423c3bd0741) (w 0xc32424c2df05ca 0x4a43d2484b869e 0x1b2a426c8110e2a 0x214627f884f88c2)) (q (w 0x214e41f84610d9d 0x215638e81290f59 0x15c04048579032 0x213e427883490b3) (w 0x13ca42dc34f08f5 0x11ac186485d898a 0x21860a984ba90bf 0x1a8a431c4ff0b89))) (q (q (w 0x1a1a432c8310796 0x1832433c7190796 0xbe40be86370cba 0xf24435c49310d3) (w 0x21be094871890db 0x14f2438c8150f52 0x149a439c2e905da 0xf5418648758382)) (q (w 0x18340be487787a2 0x21e628288688c1b 0x19ba43dc0c10279 0x1524304887d8cfa) (w 0x21f4319487f82fa 0xb0a2a4c2f90a92 0x5f430485f10c4e 0x189e0ef82148be3)))) (q (q (q (w 0xaf243ec19703fd 0x220e10088818396 0x221607881ad0539 0xae2443c58d0a79) (w 0x9ac15c48898b1e 0x223610d82d09117 0x1c0a447c26f0575 0xa6a448c6ff03be)) (q (w 0x64c14f489381a2 0x4a438e489589d2 0x205244cc819112f 0x734100486f90de) (w 0x227637f87031137 0x12ec44fc5c30ad9 0x9bc00a48a185a2 0xa8c14648a382f2))) (q (q (w 0xd2c2778524914b 0xf419281b6914f 0x84402c85409153 0x75411385511157) (w 0x22be06b8144915b 0x7bc2ef48b1829a 0x22d62a685749167 0x143445bc1af09e9)) (q (w 0x1f043af877b0f7a 0x11b42eb48b98f8a 0x22f62d385989177 0x173a45fc54d0a79) (w 0x1cec00a48c18a32 0x1cfc00a48c38f9a 0x1cb400a473f8fa2 0x1ca400a472d8f62))))) (q (q (q (q (w 0x7c416b47298f32 0x119c42f48c58bc6 0x231e0d7820e90bf 0x232626c84db0bbd) (w 0x17723a2c7450029 0x52465c4d909b6 0x842392c77f0e4a 0xa8c40548cd83a6)) (q (w 0xa7a467c7b50f06 0x127418648d1835e 0x2356229871c91a7 0x235e3c184530f25) (w 0x181a46cc46d0ba5 0x187e0be861f0d02 0x1cee400873b0321 0x183a46dc62f05f1))) (q (q (w 0xaf22fcc17d0bf2 0x169c2e9460f83a2 0x237e0ef820e91bb 0x165a470c23105a5) (w 0x131429f48e38b4e 0x239e2d385ce91cb 0x13e2474c5590af1 0x1c2a475c1a70a22)) (q (w 0x6bc27c48ed874a 0x23c60d7821491df 0x20ce41983eb1021 0x13ea479c1dd0429) (w 0x23b247ac2e705da 0x187c15448ed828a 0x23de0ee82bc8c3f 0x23e639087630029)))) (q (q (q (w 0x1cde3e487370029 0x1c6c47dc4bf0e2d 0x23fe13d80ce91fb 0x240626a84db0b29) (w 0x6da481c1dd0421 0x7042bd41b782ea 0x15dc1a88524920b 0x136c2e849078af2)) (q (w 0x9a414d490989ae 0xd4c2bd490b81da 0x114c3bb490d869e 0x864168490f8ece) (w 0x244e02b80989223 0xae248ac2690575 0x20f248bc1cb049e 0x93c15d49198af2))) (q (q (w 0x247633f85e69237 0x247e0be80010c0a 0x2490c5a10b91 0x18f42f5c5ed0bd6) (w 0x248e23085c88bdb 0x2492c1cd0409 0x7a22f3c5e90bce 0x2e415d45e983da)) (q (w 0xa8415186d2924f 0x24ae11e82d29253 0x24b63d681cd0eed 0x24be3ad82a30ebd) (w 0x248a498c3d30619 0x13542644933854a 0xd441ee44c982f6 0x150a49ac5770af2)))))) (q (q (q (q (q (w 0xb4249bc05700b2 0x128437349398546 0x24f62a6853e9277 0x178249fc423094d) (w 0x15342ee49418b3e 0x251615187049287 0x251e3d882a30fd1 0x234a4a4c2530b15)) (q (w 0x107c2dd48d38932 0x253613e85e09297 0x8424a7c4911281 0x7342984951837a) (w 0x25562a285dc92a7 0x17824abc5450bbd 0x106420049598832 0x25762b9856092b7))) (q (q (w 0x15d24afc5450bc5 0x65c14649618a1e 0x25962a2857492c7 0x19324b3c4230bc5) (w 0x190a326c62f0cfe 0x13f42e546438cfe 0x16cc2f049698af6 0x25b610b856a92d7)) (q (w 0x25be3b982190d4d 0x25ba4b8c1f50436 0xa943e2496f908a 0x25d620e830c92e7) (w 0x14924bbc18b0499 0x25e62ba8579038a 0x25ee20f83550619 0x92612581850491)))) (q (q (q (w 0x175a125c2bd04e1 0x78410a497d89fa 0x2606270856892ff 0x1ace35f86b30029) (w 0x18ba4c1c21705b1 0x18be17c8001123a 0x52128c251123d 0x12f42cb417f82fe)) (q (w 0x2616135829e923b 0x131a4c3c41f0bb9 0xd2419844c789aa 0x262e1e584ba9313) (w 0x16524c6c26b0575 0x78c15e498f8846 0x147c23485ce9323 0x26561c8809c9327))) (q (q (w 0x265e07b80f90029 0xa6a4ccc26b0b39 0xd1c27c499b84be 0x16442dd499d86a2) (w 0x167c2e2499f84fa 0x2686279859509fa 0x15ea4d1c23d0aed 0x57416a49a58a1a)) (q (w 0xfb41f2862e934f 0x26a627e857a87db 0xa9c16885cb042e 0x15dc2ae830c9357) (w 0x9f415c49ad921a 0x13fc23085ca935f 0x25464a882149363 0xda44d9c5530a79))))) (q (q (q (q (w 0x26de1358596936b 0x26e628083c70acd 0x642125c27d0495 0x9f412581ab0aaa) (w 0xffc27a85950b3a 0x14fc19883030696 0x4a43ae424b898a 0x1da437f898d1377)) (q (w 0x13cc27d81c1036a 0xc324dec4c50e42 0x111419285950b5a 0xdcc1b789bd0496) (w 0x1db4390854306e2 0x92e00584c50ec6 0x16740f185b104e1 0x1c84262824b0b2a))) (q (q (w 0x119c35a424b8016 0x16c606880d70896 0x1ad423082a5020d 0x26f63ad86ff0b62) (w 0x26fe2ce853700b9 0x26fc4e0c24f051d 0x1d6c02f82d5125e 0x119c225810f028a)) (q (w 0x1bfc2d88041137a 0x1d6c3b1824b0666 0x54c16a875e8083 0x12bc020810f828e) (w 0xb643af40418dfe 0x107c4e08598937b 0x10e24dfc0d70896 0x26fc3b3831508ae)))) (q (q (q (w 0x2c37f80fb01ae 0x1ad4152824b0ede 0x32436d49bf8eb6 0x270e0a381231383) (w 0x48c4e2c15b0db5 0x15343b949c19382 0x1940a88144938f 0x1044e0868d1393)) (q (w 0x1d6c23386ff0b62 0x1d8c1258333137e 0x1ad2020c4af0eca 0xc5421c846f01b6) (w 0x174c22684650ece 0x16c63b7875b0b52 0x26fe247849b0db5 0x1d942d887770082))) (q (q (w 0x10e43b340418496 0x1d402e45b1895a 0x1a344c589c69383 0x11bc35a814d1382) (w 0x165429b85d3089a 0x1dca4e0c6ff0b52 0x1d41da83d71362 0xf141f68436938f)) (q (w 0x1a3425d80e71397 0x16c4189831b138e 0x1c7c3b082a5029a 0x39c25587690ed6) (w 0x271e25687670dfe 0xed44e6c3b70975 0x1d724e8c075139f 0x272c25d49d38582))))))) (q (q (q (q (q (q (w 0xc4c18d89d10d1a 0x1dac38f87610b62 0x39c25587690ede 0x16c625687670dfe) (w 0x3241da80950231 0x1d7c36d807505b2 0x51c0a881530d1a 0x243c4e386b50b62)) (q (w 0x12b43b789c10eee 0x12b419a80ff0dfe 0x1d6c00587630082 0xef42b340418496) (w 0x92e0f1888a812b 0x1da412589bb0dfd 0x13d22d8c0410952 0x12ea4e0c1ab0a22))) (q (q (w 0x8ec16c49c78776 0x1da409486fe9397 0x92c3ae89d18956 0x12ec1de87728497) (w 0x11f425749d58a9a 0x275c4df876893af 0x275e0de81b6937f 0x1042d8824b137d)) (q (w 0x92e2d685948083 0x10602085b18a6a 0x16744ecc5370581 0x4a43ae89db9146) (w 0x10425486ff0ed2 0x27444df49dd8ec6 0x27743b189db0eba 0x1782020c5b10082)))) (q (q (q (w 0x1d762d485d3083a 0x17824e8c1a90539 0x43c25b49db8922 0x1bfc48785ad13b6) (w 0x43c37f49dd895a 0xf44c289ba93bf 0x277c4ea844d0896 0xc3b18721132e)) (q (w 0x1da437f87650082 0x276c25b49978952 0x270a4eac5ad1377 0x1ad43468467008a) (w 0x119e37f814d02a2 0x15440c8823f0139 0xef41df87730d1a 0x276c13284b9076e))) (q (q (w 0x47a4e1c76d0e42 0x16644e182710196 0x112c01880370b5a 0x113423086b501e6) (w 0x1c844cb846713aa 0x1063b28041000a 0x1ad2065c63905f1 0x1044df4467823a)) (q (w 0x16c43ae877713ba 0x16c627f84e28083 0x3d435a46398ee6 0x1d762b785ce8e43) (w 0x10e24cbc0db0871 0x78c45149bf81ce 0x275625186da9387 0x277606d82a5051d))))) (q (q (q (q (w 0x12da4f0c9ab0ebd 0x11342eb49e382ae 0x279e1de856a93cb 0xcd625683350769) (w 0xa6414d8039036d 0x27ae2a9830c93d3 0x1063b687630082 0xc3420c84170bc1)) (q (w 0x1043b1876d0aa6 0x51c0a989bc8083 0x18dc32e867893db 0x17141e182f90b46) (w 0x27be27f89b90ace 0x1a344f8c24105b1 0x54c0a889f38ebe 0x2ec14d49f5828e))) (q (q (w 0x27e628a85d693ef 0x27ee28a81ab09e9 0x27f62d582610b2d 0xcc2319c63305f1) (w 0x27fe27984f5007a 0x13ea500c32d09f5 0x159a43ac4f310ea 0x14342e74a0389fa)) (q (w 0x281e2d385de940b 0x1502504c5a70bb9 0x112a505c1cb06b6 0x129436d4a0d861e) (w 0x28460e08522941f 0x284e2d582610b31 0x165231bc63705f1 0x22242ef4a15897a)))) (q (q (q (w 0x283e50785e29113 0x1db43b18a17861a 0x142c2714a198082 0x286e03283a28a17) (w 0x1a32326c64d05f1 0x54c0a8875f0482 0x287e02085de943b 0x1dba510c8630ee5)) (q (w 0x28843b746398c72 0x28662d68a189443 0x287a214c0c90851 0x12642ee4a199432) (w 0x14f402d8374943f 0xa9c3904a238a7e 0x1772390c75f125e 0xc54423492f8922))) (q (q (w 0x243c27e85c4944b 0x289e3bb876313fe 0xa62514c50d0ae9 0x1322515c29b0072) (w 0x2d447f44c985da 0x131e0bd84c691ff 0x6d213bc17904ed 0x5d40dd41b582ea)) (q (w 0xffe17583fe8377 0x132a2ddc4db0b75 0xb9c19844cb82f6 0x9d60bc82748663) (w 0x792201c2eb0805 0x5dc0f441e582ee 0x79e0bb81e683d3 0x10021bac2e906e9)))))) (q (q (q (q (q (w 0x5d40dc440185d6 0x9e60bc82788373 0xcca453c4d7114d 0x5e4139433385ce) (w 0x9c60bc827084e7 0xde20f5c17703d5 0x13642b0437985d2 0xdde17483768ac3)) (q (w 0x148a290c4d70a41 0x135c293452389ae 0x149626b85248a4f 0x25ea4b7c2c712dd) (w 0xbac4ad497b89b6 0x252e26d894a92b7 0x26222f4c1770bd1 0x136c4cf498985ce))) (q (q (w 0x22a60ba88a8933f 0x168a283c4cf0a0d 0xb7c18f45a389a6 0xd9e1708366863f) (w 0x14221b2c2e106c9 0x134c2d24509899e 0x96e0b8825a8b4b 0x67212cc17104b1)) (q (w 0x13442a5419d82da 0xfd617183f48a97 0x73a1f9c2e307e5 0x5b40d041cf82de) (w 0x67e0b6819e8343 0x130a18ec2df0639 0x5cc26044c382e6 0x257626c895c8983)))) (q (q (q (w 0x247a4e8c0f113a1 0xb8c1f64a2d82de 0x265e22a899687db 0x22fac5f50001) (w 0x17bc00045f78bee 0x62f980008bdf 0x5f22f9c60502f9 0x18240be46058c0e)) (q (w 0x5f6305817c8c0f 0xbe2304c63105f1 0x19fc32f42f98c6a 0x18c633f863a8c17) (w 0x1812308c67f0c21 0x1a0430446058d02 0x17be33e85ee8c13 0x18ca303c67d0c0d))) (q (q (w 0x19cc30a46338cfa 0x18d633986468c2b 0x5f2000c6730001 0x19cc17c417d8ce6) (w 0x17ee32e85fa85f3 0x196231dc65d0c7d 0x19742fa463f8cba 0x18de32e86368beb)) (q (w 0x17da2fec62d0bf9 0x5d400a45f78c5a 0x60e0c1801482eb 0x520bdc17b0029) (w 0x5dc00a416b82d6 0x5e60bc801482ef 0x520c0c1810029 0x1d0c00a462d8e62))))) (q (q (q (q (w 0x196637e80148c8f 0x5232ec7490029 0x1d4400a465f8eaa 0x19f636c80148ce7) (w 0x5233fc7590029 0x1a2c00a46818e9a 0x1e0038190802b 0x642006c00d0321)) (q (w 0x1ccc0c840118022 0x130e17284c28323 0x130a260c2e50981 0x133426044c3899a) (w 0x1a2e3ea87448983 0x132a36cc2ed098d 0x70445344cb89aa 0x1cc620c899e8dfb))) (q (q (w 0x5aa0bdc2ed02f5 0xb74316416b8e5e 0x191e3e986468c5b 0x25720c8c7d50321) (w 0x1c2432c472f8726 0x19763ec865c8cb3 0x19ca32fc7e50cbd 0x1b9433e46738fc2)) (q (w 0x19fe3f4867e8cfb 0x52340c7dd0d01 0x6cc13840158d2e 0x1cce05e85968dcb) (w 0x1d0e006800702f1 0x1cce2ca873307fd 0x178a3a2c3950af1 0x140c43447498ab2)))) (q (q (q (w 0x18762fa861c8a07 0x17823a6c0d90dfd 0x15644bc47518b5a 0x1d6620b898e8eab) (w 0x1f4e2cb84190b39 0x18642f3812b039d 0xc441c3863711b6 0x14b42998487062e)) (q (w 0x1c7c3b0876b0742 0x37c2fb47d586c6 0x21d2453c14501ca 0xf8c50a495d861e) (w 0x267e25e852c931f 0xb4250ac0bb07fd 0x28c62bc8a2f842e 0x23e2519c5f70ca1))) (q (q (w 0x28d60068011000e 0x247251bc5a70bc1 0x39c0a2491d849e 0x28ee1c785e29473) (w 0x28f607b80f911f1 0x162251fc1bd0531 0x109c09b4a41849e 0x25b2521c5e10db6)) (q (w 0xa9c233496d8a8a 0x1722233c75f0e42 0x167c2c24a45854a 0x292631b8668948f) (w 0x19aa525ca430619 0x199c2834a4d8bee 0x6ac02a4a4f8c0a 0x190418e4a51823e)))))))) (q (q (q (q (q (q (q (w 0x16b44ed4a538bee 0x29563b1876d061a 0x1f54423831707d9 0xef438f876b06c6) (w 0x295e31e831e8fab 0xe8c28280230c12 0x29661de85c5108e 0x12d424881390db5)) (q (w 0x1dc252dc773077a 0x296c3b24a5d9432 0x297e02f83a294b7 0x1dcc1de89db0969) (w 0x298e1c6853c94c3 0x1564532c4910bc5 0x287650e86fe94cf 0x12d425b83b70afa))) (q (q (w 0x141a534c55914ce 0x165433384c709ba 0xd041dc83e30c12 0x16b44ed84b5090e) (w 0x13f4534830d080a 0x1d8c3b883630b8a 0x1d943b0876b0eda 0x28642b187750ed2)) (q (w 0x14b2534c7750eee 0x12f43378a6b8a96 0xeec1dc85950c66 0x121c25a83e307ca) (w 0x1d843b58363129e 0x2974536c59f0ac6 0x1da43b2876714d2 0x1db451a4a698eea)))) (q (q (q (w 0x1d463a8830c946b 0x1db43b1849114ce 0x29c62ac85de94df 0xfca507c559141d) (w 0x1514296464d8c9a 0x165425e85df14e7 0x283c18685ad07ee 0x1dd43b6876306c6)) (q (w 0x14f41c685e2941f 0x1dd45078a5c94eb 0x1da43b28a5b14d2 0x296e05485f6941f) (w 0x12542498a5d8196 0x10dc25a8311062e 0x1dac3b983bd086a 0xfac3b2871f0ec2))) (q (q (w 0x297253bc76714d3 0x121c1888317092a 0x10141b18435086e 0x15642a6830d0ee2) (w 0x1d843b5876d0ec6 0x1d941f58a650e3e 0x29ee1b1848694f3 0x10d424383990969)) (q (w 0x1d9c1f58a7714f2 0x8c18f4a778eca 0xef41d18847063f 0x182431e848314f3) (w 0x1dac2b384ff0a0a 0xef424984950ec2 0x10ac3bb895f14fb 0x1ac3174a7f8922))))) (q (q (q (q (w 0x1db42ac8a4a9503 0x12445328a4b8ec6 0x178a53fca7f0ee6 0x29fc3b24a838a9a) (w 0xef425a4a7794ee 0x160428385c494ff 0x19bc5358a85897e 0xfa430486330cce)) (q (w 0x15e2543c36314f6 0x2a1c3b8854d143a 0x12d41db83bb0772 0x1d843b58a1d896e) (w 0x29dc3bb8a7f0ee6 0x12fc2964a778eca 0x15142a6877106c6 0x1da453b8a0e950f))) (q (q (w 0xe8425f831e941f 0x1dc41b1852d0746 0x151453e87730a9a 0x182431e877714ca) (w 0x1d843b584950962 0x1ddc22c845308ba 0xfc401185ec94ef 0x17b642383a314f2)) (q (w 0x2a261de836314f6 0x17b61de85ed090d 0x198426084850b09 0x2a242f6835d0c6e) (w 0x1dac2b385bf09fe 0x114c22e871f0ec2 0xc321aec3bd08b2 0x178c2dfc4a3094a)))) (q (q (q (w 0x1db43b186db1513 0x2a361ae85451517 0x156418689d51485 0x177a4eac76d0ec6) (w 0x1d7c168846704fe 0x8fc1208239146a 0xefc2bc868d042e 0x2a2a233c4b9076e)) (q (w 0x2a344eac77313aa 0x1da43b28a770eca 0x4fc37f4a438eee 0x29de1b183a30972) (w 0x2a361de80410ee2 0x1d944ea87691516 0x159a4eaca430eea 0x14b453c884709be))) (q (q (w 0x1514020877106c6 0x178c53cc45308ba 0x12c424887750ee6 0x1dac24a86090c7a) (w 0x2a3e22e84590ec2 0x10a62d683f70851 0x2a3c2148a670619 0x1dd44ea84910db6)) (q (w 0x243c23086b51486 0x1ddc3b68763141e 0x29fa214c7690eca 0x19c24eac773089a) (w 0x29a453e46718bf2 0x1d943b98777089a 0x2962507c49112be 0x1dac53089ef0b3e)))))) (q (q (q (q (q (w 0x1dc41b187730ec2 0x10ac3bb85450082 0xc1c23985e30eea 0x124c507877514aa) (w 0x1d944ea8491092a 0x107452549d5889a 0x1db43b18559061a 0x261e20e898693df)) (q (w 0x1db43b189ef142e 0x10a63b4842913aa 0xc7a4eac5590ea1 0x18241d183a10c7a) (w 0x21a24f7c45d0962 0xe5c2144a0f88ba 0x21144504a1788fa 0x1ad40ae815b0ebe))) (q (q (w 0x51c25d84610db6 0x54c4d3875e9487 0x292e2f184a70dfe 0x1ad4181830108fa) (w 0x285c2a2877708c2 0xd741de84b91486 0x21aa1aec77714fe 0xcdc1ae886b892a)) (q (w 0x1dac1de8a43142e 0xd763bb871f0ec2 0x153418083031495 0x1ddc23086b50852) (w 0x285c2a68466942f 0x243c2268773072e 0x1a3250bc7710eee 0x51c25c83bf138a)))) (q (q (q (w 0x292e28784f2938b 0x12fc5354a55864a 0x1dcc2148a550ede 0x1d8c2bf85290996) (w 0x19bc1b1847d072e 0x285c53b83b90c66 0x116423086b5138a 0x1d843b5890f08ba)) (q (w 0x27163bb835d08fa 0x28724b2c4fd12c9 0x1ddc3b0876b138a 0xaea4e2c35d0ee6) (w 0x27d437f4a1784fa 0x55c0aa89f2943b 0xd8c4f749f3828e 0x1dac2a68a870ee2))) (q (q (w 0x114c24984950ec2 0x1dcc4e2877714ca 0x278435a4a5986ba 0xefc346815b02be) (w 0x10a40a384bb076e 0x2a1c265876f14aa 0x11f41cb87630a9a 0x27862f187770afe)) (q (w 0x32c38f876114b5 0x10dc21a83170622 0x1dac4f0876707d6 0x124c24a84910ec2) (w 0xd743b989c50db6 0xc94279435d94b2 0x1dbc4f0c4c5138b 0x1dc42b384fd09fe))))) (q (q (q (q (w 0x151454683bd14ee 0x296e2c685de94b3 0x15b410b89ed0dfd 0x1dc4262876f09fe) (w 0x1dcc1de84b914ee 0x1dc421483011446 0xe5c3b18a771486 0x1dcc52c83bd08fa)) (q (w 0x1ddc1ae8775121e 0x29661b1877093db 0x1bfc093864f07e5 0x29ec53b83b905f2) (w 0x2952327c7610ed6 0x15343b84a61898a 0x117422984590c9e 0xd2c1a3857494d3))) (q (q (w 0x129c2d785dc94ef 0x71411c815b146a 0x15d434683010606 0xedc1df8a190af2) (w 0x11f450e84b908ce 0x1ad432787710eea 0x1174229845908c2 0x243c4f68a69089a)) (q (w 0x15da233c77706ba 0x102327c57906a2 0xc7c1d049ed94c2 0x119c53f431f8746) (w 0x1dcc50e84b694c3 0x119e2338a61143b 0xc5c21c801f074d 0x29a642e877094c3)))) (q (q (q (w 0x1dbc4f7832506c6 0x29e42b384fd09fe 0x182431e84b108a6 0x12543b0876b08ba) (w 0x1bfa53cc5450926 0xe8418c85f7024e 0x15343b8836313de 0x114c38f8a790ee6)) (q (w 0x1dac22e80cb0962 0x27be24984950ec2 0x178a53cc4c50a79 0x1dd4487849113de) (w 0x27be233877706ba 0x10253ec4910271 0xc7c1b1877113c2 0x13f428286090c7a))) (q (q (w 0x1d843b585450ace 0x211a020c76f0856 0x288c1ad830112ba 0x29641cb84c50a7a) (w 0x1d8c3b78041063e 0x10ac23e87770eda 0x182431e8773077a 0x218a020c7610ed6)) (q (w 0xbe433b80410b46 0xef45218429066e 0xe5c3b0876b0ee6 0x124c24a847d0eee) (w 0x27bc1ae877508ce 0x10a61fb85948083 0x14b425e8a5514dd 0x15144f6877106c6))))))) (q (q (q (q (q (q (w 0xd743ba84910bc6 0x10a2282c4670082 0x168c2e244298b5a 0x27862d185c892bb) (w 0x11ac0ad804f0241 0x1d7c39082a70d6a 0x27b60af89f08e43 0xefc34689e10e42)) (q (w 0x19dc4ae84df0742 0x10a4186833705f2 0x1dc426383630a5a 0x1d8c2a2854d0ab2) (w 0x1dd43b0876b0eda 0x1dbc36d8493092a 0x1ddc02085050bc6 0x27bc1ae84670922))) (q (q (w 0x10d423f88468083 0x130c3ea8a6889bf 0x18dc33087750ede 0x13f418a87610ed6) (w 0xc4417c867712ba 0x1d843b584df061e 0x289a17cc493092a 0x198431b833714da)) (q (w 0xd8c29684bd0986 0x1dac2a2854d0ee2 0x124c24a83970ec2 0xbe43b9876f0eea) (w 0x119c4f780410ece 0x12442f1877706ba 0x120421a42f988ce 0x1043b382f9062a)))) (q (q (q (w 0x165a020c9ef08ce 0xee431742f98b5e 0x27d425d835d8776 0x1d843b586ff01ca) (w 0x1d3435a44678e3e 0x102423344df934e 0xc5421a8439015a 0xe0c1bf83a08a0b)) (q (w 0xe9400f85f68cef 0x243c28287668e43 0x19e4283895c8a0b 0x199e30486370cce) (w 0xc3c1cc899f09e5 0x102418684350a1e 0x1db43b18667080a 0x1dbc2b187610ed6))) (q (q (w 0x18cc32b84968733 0x1f563b0876b0e9b 0x10d4287830f09e5 0x10162028409061a) (w 0xe642bf84cb0faa 0x1d8c2a685590ee2 0xee42a2876f0eda 0x1d9c02087770776)) (q (w 0x119a1ccc505121e 0xc4421a8439015a 0x158c3b0876b0cce 0x17d406f86fe88cf) (w 0x171401385070cd2 0x10242088437086a 0x1c7c3b0846705e2 0xfbc39044678ac6))))) (q (q (q (q (w 0x18cc18884350872 0x195e24b86570cb6 0x119c2bf84cb080a 0x1d843b5876d0ec6) (w 0x15642a6876f0e3e 0x19d427e895c880b 0x1dbc261860b09e6 0x29345424467897a)) (q (w 0x50437f465b87de 0x119c32d84370283 0xe8c530852d061e 0xbbc17a837f0cee) (w 0x1d842a68771080a 0x12ec2a285630e3e 0xfd4390865085df 0x2b621a8439015a))) (q (q (w 0x1043bb839905dd 0xbbe282890f0ece 0x2b217ac38f06ed 0x29921ccc3bb0622) (w 0xb3c4de42ef85de 0x10161c3856b042e 0x1c7c3b0876b0cae 0x195a233c147077a)) (q (w 0x141638f87610ed6 0x119c32bc94f0b91 0x1ad232dc3bd0976 0x172c06881030242) (w 0x13f41ab8353086e 0x28644d084f307c6 0x1dd405684c5061e 0x51c38f87610cb6)))) (q (q (q (w 0xbbc3b983bd0976 0x1043bb8767121e 0x5042c084368207 0xe1c1bf83a30a5a) (w 0x12ec23385c90a0a 0x10143a64467877a 0x10160a387610ed6 0x10dc282c3e30b29)) (q (w 0xe8c2968141097a 0x167c3ea838706fe 0x1dd41cc84050b92 0x1dbc081877108ce) (w 0xef425d871f0ec2 0x1d9c48782ef0ee6 0x2b2081c0410eee 0x218c31c84350b02))) (q (q (w 0x1d8408184dd062a 0x1d9c02087770e3e 0xbbc3b983bd121e 0x1d7c43086fe815b) (w 0x102436d843709be 0xbbc3b983bd015a 0x14f2056c767121e 0xe82081c54f06da)) (q (w 0x12a4056414186ce 0x1832056c0410ed2 0x1522177c31f0c76 0xd9e2b3831f870e) (w 0xdfc296439989fe 0x29fc50e4405870e 0x128436d40ad815a 0x137e2fc866a88cf)))))) (q (q (q (q (q (w 0x1da22a4c54d0bbd 0x104056890f0952 0x2b625081388083 0x4ba2c0c5390579) (w 0x178a31cc0010c06 0x196e29e863b8916 0x13d2333c25d0575 0x123a335c4fb0696)) (q (w 0xedc2ba467586b6 0x153444389428fab 0x29e41c68a22910f 0x163c2ef499f898a) (w 0x26f6193830c9343 0x27861a783531169 0x27be2d782650b2d 0xaea4faca5b1445))) (q (q (w 0xc5421a4a198b1e 0x289e0ec82bc943b 0x22d4511850f0991 0x9ac14c4a438a9a) (w 0x29664a085c8949b 0x19ea52dc95f0acd 0x126c1864a698bf2 0x190c46d449f893e)) (q (w 0xef425c46438282 0x2926524850894db 0x13d4279803d0369 0x2a1622685d294df) (w 0x2a1e1f780df0875 0xc32546c54f0a79 0xf9c1ae4a8f8a32 0x298454384350742)))) (q (q (q (w 0x1194186435d862a 0x144c4e24a9188d2 0x13cc1a489fe938b 0x11c4237830c9527) (w 0x2a0254bc6b5152b 0x2a1c1ae83a7089e 0xd761dc83bb062a 0x212e20e83911095)) (q (w 0xd9a540c5550bc5 0x12ec206845112fa 0xd9e3b0876b0972 0x14a42548767021e) (w 0x1045418773077a 0x11bc4f585e29533 0x12ec0a686b508e2 0x1043b68763077a))) (q (q (w 0x2a0c3b98a9b889a 0x119c3b486ff1532 0x260c2b54a998ed2 0xef40a381530ebe) (w 0x2a7628685d69307 0x19d418a835d0741 0x173c2cf858507c6 0x1dac18a84e309fa)) (q (w 0x1d9a1aec71f0ec2 0x1041ae86758952 0x10454e876f097e 0x2a7e2af85e286bb) (w 0x280e2eb85451405 0x1dcc1de80410bc6 0x1bfc54c877106ba 0xc321aec7750ed2))))) (q (q (q (q (w 0x12a45494aa1953e 0x257c4c14aa38a1a 0x260e1de844d0976 0x1dca552c5b50ba1) (w 0xe5c3b18aa31306 0x17d430b49838082 0x26fc21c8025033a 0x1d8418a84e9150e)) (q (w 0x32a551c4bf0e3e 0x2a8c33a4aa78812 0xd7422689830ede 0x132c37f87690eea) (w 0x119c54c87710ec6 0xdb44d9435d8ed2 0x19d62da85e088cf 0x19224c1c613033d))) (q (q (w 0xe940a0806b0bee 0x18ba0a0c315150e 0x26ce1f3864987de 0x112a54cc269053d) (w 0x174c14e841909de 0x28d2551c0f50bae 0x2a740204aa993f2 0x2ab62a985e29557)) (q (w 0x2a042f085b51551 0x277c25c4aaf8922 0x2aac3b98aaf077a 0x146c2eb4aab8082) (w 0x2ac60268120955f 0x250c0f685b51469 0x14fc1c5838d0af2 0x1534557853d1446)))) (q (q (q (w 0x147c54549438ec6 0x16d451a85d70082 0x12945114ab38082 0x1d8c55986db1502) (w 0x250c3b983bd1406 0xd741cb847d0992 0x1042e980411556 0xfac19d85ec9287)) (q (w 0x15145328a7b14fe 0x1dcc1de88470ace 0x1c7c3b084dd0a1a 0x1dc427e83630082) (w 0x17b63ba835d1286 0x14b4501c54514c9 0x1bfc09481ce9557 0x29ec1f885f50c32))) (q (q (w 0x138c29983191556 0x1d842f6876f097e 0x1dc41b187750e3e 0x73e27e835d1286) (w 0x29222f6c55b1551 0xef44238567067a 0x1dac2a285ed0ee6 0xcf626e85bd0ec2)) (q (w 0x12542e785b514ca 0x12fc55545ed8926 0xd8c3ba85ed0ede 0x1041ae89430ee2) (w 0xcf454545ed839e 0x1d9c4e2830d06f6 0x1db453d83eb07d2 0xd8c3b184cb0eea))))))))) (q (q (q (q (q (q (q (q (w 0x17b41ae89430ee2 0x73c2e785b50b66 0xad44e9433d8082 0x173c2cf8587049e) (w 0x1dbc25f85330396 0x1dd402081cf067a 0xd744a1877106c6 0x159c2488954839f)) (q (w 0x14343b983bd14fe 0x73c22684fd0b9a 0x124454d42b58082 0xcf60e7844d14fe) (w 0x1dcc45a884b1505 0x73c3b68763067a 0x22d43b9433d856a 0x26221f4c3b7077a))) (q (q (w 0xcf437f45ed8076 0x18662488a82867b 0x2a4c4a1c43f09e5 0x1d8c15a833d0996) (w 0x1dca15ac1cf072e 0xcf625b8a7f13e6 0x11b42a986b5125e 0x11343b687631522)) (q (w 0x255602081cf0b9a 0xcf24e9c3eb1439 0x1dc41b184bf1556 0x1d9c23686b512aa) (w 0x113415a876f13a6 0x73c020877506ba 0xfa453284b492ab 0x1d8c3b68a910aa6)))) (q (q (q (w 0xad43b789d30ece 0x1043ba835d089a 0x1ad21f4c955039e 0x274c3b3846d067a) (w 0xd7422682b50ede 0x2aac02081cf0eea 0xfa43b88363097e 0x1dd41ae82b50ede)) (q (w 0xad62d585d2839f 0x177a19ec3fd0b39 0x234c504435d8aa6 0x1ad64ab856687d3) (w 0x17824aac3910619 0x29c43b9495791a6 0x1042d3844d14fe 0x27cc54b4a49839e))) (q (q (w 0x292453f84b70ee6 0x104226876d0ec6 0x1040e785a713b6 0x13f41de86b493e7) (w 0x73c4f985a70b9e 0x156c2ef46b58082 0x131c2828a7a9493 0x1dcc28687630ee2)) (q (w 0x27cc2d385cf0d6a 0x2822282c041039e 0xfe4469830d0ab2 0x29c4282876894e3) (w 0x14642a484c70b2a 0x1d8c35a87730a1a 0x27cc2d385cf0eda 0x169c4ed8041039e))))) (q (q (q (q (w 0x17d2020c041039e 0x9ac4f441cf8152 0x14160e28522898f 0xc3235ac59f0ba1) (w 0x7bc0f249f386d2 0x884302861a9517 0x186e2d985d28443 0x2a5e18684a312d5)) (q (w 0xc3254dc5a50b09 0x56c0994aa98b66 0x2ace2da85de9557 0x173a55ac96b0619) (w 0x9c18e4ab78bb6 0x2a3255cc437086a 0x16844344a8d86d2 0x2af618184a69577))) (q (q (w 0xb5255fc3c310d1 0x12842f04ac1828e 0x2b160af82d49587 0x24c2563c38d12e9) (w 0x261c18643cf879e 0x11ca498c54d13c2 0x268a239c301060e 0x8c21d49878a22)) (q (w 0x32c45385f70286 0x113c25c83c3024e 0x1d843b584b708a2 0x1d9c3b983eb0e3e) (w 0x2b2655485d29347 0x143428c84c9151a 0x1d8c25c83b7116a 0x243c02087650eda)))) (q (q (q (w 0x19e2565c4b7089a 0x2a6c1b08acd8c6e 0x2a743b784bf090e 0x114c4878451089e) (w 0x2b2c3b884b7089a 0x1dac3ba83eb1346 0x1bfc25687670ec2 0x1043b284ab0ed2)) (q (w 0x113446e890e9347 0x1043b284ad096e 0x153450349a39346 0x1bfc08789a29597) (w 0x6cc19684f8821f 0x2b3e20a84029347 0x4da568c1bd09f1 0x1d9a569c0c102b6))) (q (q (w 0x2b560208765095a 0x21d229ac5350bc5 0x2ae256bc4f306a6 0x162256cc8db0c62) (w 0x2b764ed8adb8b3e 0x10d41e3802714b9 0x18643b984bb086e 0x125438f87610ed6)) (q (w 0x2b541f5810f0926 0x2b6252ec7690eea 0x1dac3b984bb078e 0x28d256fc0410ec2) (w 0xc342f185b90ab6 0x1d8c288850f13b6 0x28d2570c4910eda 0x7c418689db0b72)))))) (q (q (q (q (q (w 0x15d427a8321037a 0x1d2457084f30af6 0x1db426e8adf139a 0x125424880410eca) (w 0x2b541f5810f0926 0x297426587690eea 0x2ac3174ae38ec6 0x10d42c580270626)) (q (w 0x2b8c3b784bf086e 0x1d843b58a5d0ee2 0x43c24984950e3e 0x1da43ba8ad507d6) (w 0x124452d87728157 0x175c28684fd021e 0x18641b3877294b7 0x2a6a1b3c10f0a52))) (q (q (w 0x1dbc1b38771097e 0x114431b867914b6 0x11342588453121e 0x2b5421583eb0156) (w 0x1dac3b484950926 0x12ac3ba810f0ec2 0x276a055c0410eca 0xf4c3a843678b4e)) (q (w 0x156450489788ea3 0xcdc434476f861a 0x12542408ade8ee3 0x12b43b3810f0926) (w 0x2b4252dc0410eca 0x16bc1868a350642 0x15ec2ad89db0b5a 0x2b843b687630aea)))) (q (q (q (w 0x12443b687630ea2 0x2ac26e8a5b14ce 0x1d460208765021e 0x167c2d38a210eed) (w 0x1ddc3b8876e8eef 0x12ec1db89db0b5a 0x1dac3b687630ea2 0x2ac248871f0ec2)) (q (w 0x1da40878493092a 0xd9c256890e8e3f 0x1d9438f810f0156 0xc1c2b040ab8082) (w 0x172c2b282d0821f 0x125450743678976 0x12ac055471f8926 0xaf2020c0410eca))) (q (q (w 0x1d462b080ab83de 0x4da3b1c3eb086d 0xfac21a476b8192 0x1064ef80408edb) (w 0x1d8a3b7c8a30575 0x17342f2477181b2 0x174a3bbc5590aea 0x17342f049df8b6a)) (q (w 0x15d42ed85d0941f 0x17662da85d89443 0x178252dc0d7051d 0x16bc2ef4a5d8b5e) (w 0x2a6e4698ab494cf 0x5d256ac1f10bbd 0x1e4a56fc0390176 0x13142a14ae1854e))))) (q (q (q (q (w 0x2b96230879295c7 0x17d2573c1250bed 0xf644744ae9824e 0x2bae13282c091d3) (w 0x1c92576c1df0579 0x2bbe3c48011001a 0xaf4578c1290ef1 0x2bbe0038aee95e7)) (q (w 0x2bd620f84150b29 0x84a57bc53b0579 0x78402e4af980ee 0x1e14094870095f7) (w 0x2bfe2628af495fb 0xffa580c2270421 0x6e410a4415882a 0x2bc4380495192a2))) (q (q (w 0x2c0e09d86dc95e3 0x1de4582c1290f09 0x84c2f48214960f 0x2c2606c81448bd3) (w 0x13d2585c2330425 0x29a42d14b0d834e 0x14fc1c78374961f 0xc0c23c4b118a86)) (q (w 0x2b344ae447788ee 0x25763c48aee88f3 0xb5a566c1530e01 0x7c42f14aef846a) (w 0x2c560e081b89627 0x2c5e03c80750e49 0x2bfc54983530619 0x228c19e4b19898a)))) (q (q (q (w 0x83a58dc77f0e4a 0x19e42d14b1d834e 0x2c860c98202963f 0x9d2591c5450a5d) (w 0x257c2b54b2584fa 0x6141138906964f 0x2cae05c81789653 0x16742ca827d04e1)) (q (w 0x2cbe0d7829c965b 0x2cc60bb81750429 0xb42599c1ef0aed 0x7040da4b358542) (w 0x7fa59bc4f309f6 0xc9459b4b39839a 0x150c545853c9677 0x2cf61a984f89517))) (q (q (w 0x247a59fc32b09f5 0xe5425341998332 0x2d0e2f085df1683 0x20b25a2c2530b11) (w 0x13642ef4b479212 0x2d2e129828c9693 0x2d3601a803709f5 0x13ea5a7c3cb1079)) (q (w 0x7c42b04b518076 0x2d5628684f496a7 0x26a25abc1bd05a5 0xc8459e4b59876e) (w 0x2d6e27781b6967b 0x15d25aec4bf0b0d 0x12242f04b5f8a32 0xd741758a910e66))))))) (q (q (q (q (q (q (w 0x2d2457a85a70b2a 0xd762d385d30b4e 0x2d2629f838f0a85 0x2d86033806f0d0d) (w 0x2d8438580630d31 0x2d8e18a83a496c3 0x5125b2c3c10ad9 0xef425d4b6780de)) (q (w 0x2dae073843696d3 0x2db638281510d25 0x2dbe37380950de9 0x2db25b8c5510a7d) (w 0x2dce0a380a302a6 0x1c125bac0e7051d 0x211a5bbc7b300de 0x2dee2a18b7986b6))) (q (q (w 0x2df6354822f0f85 0x20a400680070cbd 0x8a4111800696ff 0x8a411187429703) (w 0x3400387289707 0x5d41074b858f46 0x644006800702ee 0x2e160088b84970f)) (q (w 0xaf25c4c1ed0579 0x445c34b8b83ae 0x1c0068658970f 0x2e3638980110e26) (w 0x2e3e2ef84230b75 0x183c5c64b918bc6 0x2e56008872c9727 0x1eec0e881dd000e)))) (q (q (q (w 0x345ca4b97857a 0xfa5cac7bb000e 0x19ac1984b99865a 0x2e7626284fa9737) (w 0x2e7e3de83150f69 0x9d25d0c4c509e9 0x2e3c5404ba38b4e 0xc3c27d4b8f8aaa)) (q (w 0x2e9e20b83fe974b 0x17a24b3c9670b75 0x2ca25d4c21503aa 0x155429f4bab8ab6) (w 0x1fda5d7c1d5175b 0x1b125d8c3bf0796 0x4b25d9c81908c2 0x15da000c0010c06))) (q (q (w 0xd8c1d0412d8a9a 0x2ede1b183a2976b 0xa7a5dcc30f074d 0x9d41604bbb835a) (w 0x2efe18a8780977b 0x15825e0c4bf0f15 0x8a40c84bc3872a 0x2f1e10482bc978b)) (q (w 0x2c425e4c0c70265 0x77c2a14bcb83be 0x177c5e185e0979b 0x2d340d882129787) (w 0x2f460d28af8979f 0x2f4e03b807302e9 0x2f5603b80730cb1 0x2f5e01980390425))))) (q (q (q (q (w 0xa7414c8bd99656 0x2f7646984a697b7 0x22cc4aac42312a9 0x2dc25efc1ef0bc6) (w 0xd4c5084b7183aa 0x10a508c5d10ba6 0x183200dc3450036 0x6e047801b0bf6)) (q (w 0xf7e1ef830107c1 0xf860f781f1041d 0x17ee03a80790cb1 0x2f86109805703d1) (w 0x2e325f1c4ff0ad1 0x46a5f2c239047e 0x740214be7809e 0x23c25d83a5068a))) (q (q (w 0x25542f1401d877e 0x14342bb40438bbe 0xd162df86d4811f 0x8dc38281590971) (w 0x193c1ed8687076e 0x10c2ad85e30922 0x25562ad87130e12 0x1c242e885190689)) (q (w 0x2fa633a85b50e26 0x28825f5c3b70971 0x1c4c3848aaf1096 0x265c3574a218a36) (w 0x104c1c18868932f 0x55c08284bb096e 0x1abc19b82a101b6 0x2a4454a830d0e1a)))) (q (q (q (w 0x1bec38987090ab2 0x1c0422687110e0e 0x243418644138bc6 0x161a5f6c7090e26) (w 0x1c541278bef91fa 0x2fb40de84f50532 0x1c242a685590996 0x167c2f1871b0a36)) (q (w 0x17842d385b30826 0x24ac38244139442 0x2e3428d85d70826 0xd142f0441397d2) (w 0x176428c87130e12 0xd165578b8d0b6a 0x1c3a2ecc2650575 0xf6c1864a2186c6))) (q (q (w 0x2fb60e6852e97d3 0x2fc62a98b7914f1 0x2fce1b4855314f1 0x1b525fac51509e9) (w 0x13143ac841b0276 0xc845f9830d0496 0x2fce26287130e12 0xc3c23e8bf106e9)) (q (w 0x1c3a5f8cbf30e16 0xcc438c8bf10952 0x69c27a866b0a22 0x2fcc2628b8d03ca) (w 0x267c2f14bf180b6 0xd2c19884a917ef 0x2fc40c281d514de 0x1c24002826704da)))))) (q (q (q (q (q (w 0x2fc629c8bf3098a 0x1c245f9853917ed 0xc341fc824a97f3 0x19641948bf906da) (w 0x1314389870917e2 0x47c4cb424b80b6 0x2c641fc8595084e 0x1c4c384836d061a)) (q (w 0x2fcc386830f098a 0xca4018803b17ee 0x9ac4518701065e 0x14e45f987090496) (w 0x141ff424b80b6 0xfec32c49978662 0xdb44cb4b19865e 0xff432c4997861a))) (q (q (w 0x265c18083291446 0x92c2ce87d31632 0x1c4c384853900b6 0x1c62125cbf3098a) (w 0x1c2c187854d16f6 0x1314125853f17e6 0x27ac26284288497 0x92c53c87130e12)) (q (w 0x1abc22b8434932f 0x16541f1841b023e 0xec4f58aff0b5a 0x265c38683310062) (w 0xc3c26287130e12 0x92c53c871d17e6 0x2d8410b809c8063 0xbe24cbc20503fe)))) (q (q (q (w 0x265c37f4a2384c2 0x150c0e5893703c2 0x2fcc1a683470496 0x1314018866b0326) (w 0x16542ed848e932f 0x115c5224aff87fa 0x2b7c05b811f0d5e 0x1c04545826f0b3a)) (q (w 0x16bc5c681ab034e 0x150c53c81ef0e12 0x2bfc399859f098a 0x19ac38689970cb2) (w 0xd241928329069a 0x92c53c80310606 0xd72018c4c50e3a 0xc601880b7898a))) (q (q (w 0x76c59b8a231719 0x13ec0e0800303c2 0x76e018885d098a 0x99432c81b103c9) (w 0x16bc2ca8597017a 0x7040f78b8d0497 0xc442e84c509f6 0x62c125432983b6)) (q (w 0x76c01884c509f6 0x1b9637286588497 0x1b94002826d166d 0x299424346e589f6) (w 0xf8c1948a7906b6 0x1b942ce83fd0e1e 0x2e340ec81db03aa 0x131427d81c10496))))) (q (q (q (q (w 0x15e24cbc03110ba 0x8740ff495592aa 0x19645a6809d0d0e 0x149c4cb835106ae) (w 0x165c2d389550e32 0x7540ec86ff0dca 0xca41258b8d03da 0x7040c981cb03b6)) (q (w 0xc442e84c509f6 0x1abc152828c83b7 0x7d459b8039023e 0x92e38084fb0326) (w 0x85c1e0809d0d0d 0xdc438585690ace 0x1bfc0d88659126e 0x93c130827b0496))) (q (q (w 0xd441ab85af0b2e 0x1c642938ad7171a 0x2dc2a685550e3a 0x13ec0e084fd0e26) (w 0x15142a1803110ba 0x92e26281db0a7e 0x99c194c5551719 0xc442e84fb0382)) (q (w 0x92c26281db0a7e 0x165c2d783288497 0x7040ed853f0496 0x1314018885d09f6) (w 0x76e2eb871c8063 0x1792125c44d08a6 0x55c59a42678b7e 0x179625f84e88653)))) (q (q (q (w 0x1b4a372c3510a4d 0x1b0a4cbc45308aa 0x11843574aff88c2 0x164405e82769633) (w 0xf8c2ce4b7b84fa 0x265c57f880a97e3 0x1b0422a87ea932f 0x2fde13e829897e7)) (q (w 0x1b325fcc3570139 0x11543684bfb88aa 0x2ffe11182d297fb 0x9da600c057041d) (w 0x300e14e82990172 0x482602c4530e19 0x22aa603c04701e6 0x300410948ab83c2))) (q (q (w 0xe8c50587169803 0x2d841df889d0402 0x282e37f86870e16 0x302611e82371719) (w 0x84a605c0310e35 0x15aa606c1c50382 0x98c15d4c0f843e 0x11342eb899684c7)) (q (w 0x1b640d38b869823 0x11d42e74c1389aa 0xc1426d830b09ae 0xaf40ee8b2a982b) (w 0x5643434c178576 0x12445934c1982a6 0x306e1de8a7f164f 0x307611e823712b9)))))))) (q (q (q (q (q (q (q (w 0xc3260fc1390db9 0x31c0914c218b6e 0x3096063813c9847 0x308a613c5b90619) (w 0xbb42654c29952a 0x1cbe0f8872e8997 0x2db256fc2eb15bd 0x5844e54b6d9832)) (q (w 0x2bfe2298afe9397 0x287a563c2e9158d 0x443a14a1f8b5a 0xf4e1e98b5e8e87) (w 0x2c025d5c18d1755 0x3e45dd4c2b83aa 0x2e3e0c58b8e9777 0x29c2326c2e30c99))) (q (q (w 0x24245084a7185d6 0x99e0c682669423 0x26b2614c18f1851 0x119455149ad831a) (w 0x290e17d8a429547 0x140a0ccc16d0331 0xc0434503899e 0x16c1ba4085810a)) (q (w 0x1d0a043c53d0a7e 0x63459447438322 0x290e1808a429653 0x15824fac2eb13e9) (w 0x187412c4c2d83de 0x17bc2ff807084b3 0x17be3d18b8480e3 0x13922ffc22f05ad)))) (q (q (q (w 0xefc3734b85897e 0x7bc0f44c2f8d0a 0x84a618c20f1802 0xdd2619c05f0326) (w 0x30c42bb4c358716 0x30e626c8086986f 0x30f626a8c3b8612 0x30fe13b8005036d)) (q (w 0x310626b84d90aed 0x310e0d781a3120d 0xa74622c1af1421 0x13d43358526988f) (w 0x312e1e586849893 0x313629e805b03c9 0x7b40f24c4f8a7e 0x31464728a7900b6))) (q (q (w 0x196226fc4df0a11 0xa62629c07f00fa 0x9f414d4c5584be 0x311414c4c578ba2) (w 0x2cc262cc2610b56 0x2e040068c5b8022 0x2e0611182290322 0x1c00680110cfd)) (q (w 0x2e6c27d4c5d905a 0x317e1b185329737 0x6760ce86050c25 0x2fa302c55b12a9) (w 0x4ec0b140bf87c6 0x255607a829a8c27 0x15e2630c5370aed 0x156c2bb4c638ab6))))) (q (q (q (q (w 0x156c2f14c6589fa 0x1612634c49118cf 0x259c5244c6b87d6 0x7bc15c4c6d8ab6) (w 0x34008817a98df 0x1d0a638c4d5000e 0x440ba4c7384ba 0x31de10382d298eb)) (q (w 0x171a63cc22905a5 0x31cc15d4c7b89fe 0x31fe11d823518fb 0x852640c2330421) (w 0x8ec6394c8380ee 0xe414d4c85846a 0xa6a643c26b149a 0xe40d48c8998e6))) (q (q (w 0xade13482b69917 0x2f0c5c8810f0b75 0x1b6419784f8821f 0x240078658991b) (w 0x16cc20e85d2991f 0x324e2a185609923 0x325601a80330539 0xd3e1a8834f0bad)) (q (w 0x852191c3230769 0x7c45c84c97835a 0x8743434c99821e 0x16c4014819c843b) (w 0x714624402989ca 0x326e35a8586833b 0xa6264ec0f70535 0x6ac6394c9f835e)))) (q (q (q (w 0x2e6a650c29b053a 0x110407e4ca38356 0x175c14e8111194b 0xb5463981c5037a) (w 0x1c2a653c2bb05a6 0xc438b4ca9862a 0xa9406d82909957 0x32be129828e995b)) (q (w 0x32c628684410bad 0x32ce25484ab0661 0x1b2400680110d65 0x162265ac6c9000e) (w 0x32de1ad848f07c6 0x4400680070d01 0x68c14e4cb99042 0x4400381769977))) (q (q (w 0x12a425687ec997b 0x340038736997f 0xf72660c7f10022 0x330e2bb857b0ab2) (w 0x33163f981970f01 0x2a2c2ad81eb03e5 0x7ce00782e90322 0xc342ac80430af1)) (q (w 0x16d42d984c903e6 0x15c42e841f38b4e 0x4a43754cc78bbe 0x331e66382d29993) (w 0x29ba60ec2991839 0x2d7432e4ccb8a1a 0x307414182531996 0x8dc0c8817518e2)))))) (q (q (q (q (q (w 0x24f465c82bf0e52 0x340038b7f02ee 0x31c43a181910022 0x167c26d85a70b6a) (w 0x8dc49588e1198e 0x13f435a42bf85a6 0x30762d385d08d6b 0xc3265cc4bf1021)) (q (w 0x6e46004cc787b2 0x39c06b86c2999b 0x334623084b6999f 0x33443684cd38d72) (w 0x44003867c99ab 0x4a436a4cd7801a 0x1c0c06c879c99b3 0x3643c14cdb8d72))) (q (q (w 0x1b2a667cccf0d6e 0x1e0266ec19701ae 0x1cfa66fc78d176e 0x3400a4ce18252) (w 0x44003865c99c7 0x19f240ec81d001a 0x3396004800f0026 0x1a125bfc01116fd)) (q (w 0x18c44d4ce780c6 0x204c3cf869d0e1e 0x33ae094871699d3 0x15ea676c1290e35) (w 0x1bc1d34cef87ae 0x33ce073829099e3 0x2294272859f1239 0x7645d6491d8b8e)))) (q (q (q (w 0x33d6269860c975b 0x33de07780f302ed 0x2d1267cc0630289 0x13845a54b4587d6) (w 0x2b0c3744cfb8b8e 0x167c5424ac38ffa 0x136c26b85ce99fb 0x25c442287c099ff)) (q (w 0x1e340cb882e908b 0x9124b8c2031136 0x91604f809b0386 0x27a680c1af07c1) (w 0x16fc3744d0383e2 0x341e3e688011a0b 0x1c32684c1a50425 0x2afc2b64d0b80c6))) (q (q (w 0xf0c1cc84b89a1b 0x17e422c845d0196 0x1dc4514d0f8b96 0x2c3a688cc010426) (w 0x2c3e2e585c708b2 0x344e112822b0e75 0x271a68ac3730a85 0x3c414e49c788ba)) (q (w 0x300a68cc1b31a2f 0x6bc0ce4d1b8afe 0x840d0419d916e 0x21a20d0c1ff0402) (w 0x30346244d1d88b2 0x68c39d4d1f89ea 0x348e0ee82b89a43 0x1c34692c1290ff9))))) (q (q (q (q (w 0x34a6335830c9a4f 0x34ae2f986110341 0x12dc0d0841110c5 0x32c2f984590c22) (w 0x1faa0d0c1cd0bf2 0xa2696c3bd0956 0xf0c43f402989fe 0x17cc308819e90ff)) (q (w 0x7841084611804a 0xdcc0398afa9a5f 0x240e039890295f7 0x2e6a698c07d0421) (w 0x1fc2f44d33969a 0x34de28685d09a6b 0x13145fac1a717e9 0x1cea69dc73b1a73))) (q (q (w 0x150269ec22d044e 0xffa69fc54f06d2 0x84a6a0c59d0fa6 0x57416b4d4380be) (w 0x351e5f08b1c9a8b 0x52437489a70d85 0x179a6a4c22f0d36 0x193c2df4d4b81c6)) (q (w 0x2a526a6c55b0bc6 0x174c50385e1072a 0x353e16888cf0b4e 0x1ed43e68801042e) (w 0x64c15888a49aa3 0x169c2a6880b1862 0x1e0c3ce85e10bc6 0x166c50a811e9aa7)))) (q (q (q (w 0xa0439d8c1300a2 0x193c2ed854d1862 0x128c2df8131121a 0x20046a68d530942) (w 0x166e6a887b50f9a 0x166c403821f1a9d 0x1f34400815b0d36 0x1284692459b8f6a)) (q (w 0x4ca6a7c5e11a4b 0x349409c4d518182 0x166e386879d0b36 0x1cea6a9c64f11a5) (w 0xd458a4d558aaa 0x166e2cd86e8962b 0x169c40589970b91 0xa843ce8d4f0b3e))) (q (q (w 0x1c343c187b50d86 0x16922cdc6e90b36 0x11344c5440b8816 0x201c2eb8d4f8d36) (w 0x355e11681c50456 0x201c34d83cb181d 0x7c439d822d0456 0x2b0c2da85e30a8a)) (q (w 0x1e0c49c880b0252 0x356638687b5042e 0x32ba6adc5b50e75 0x184612988a50c22) (w 0x18426aec05f0421 0x1ffc40588cf19f6 0x94c2c387b50e72 0x297a308c7831012))))))) (q (q (q (q (q (q (w 0x201c10883bd196e 0x175a52fc55b03de 0x33ee28d8cb7952a 0x279425d4d5f8ab2) (w 0x201c04a83bd09fa 0x200452f873b1abe 0x12ac3f585450f9a 0x18442da81290ffa)) (q (w 0x17842cf85e303ea 0x1e743c1880904a6 0x166c386879d1ab2 0x279605a813a8c23) (w 0x2794596427984f2 0x9e42f0858f16f6 0x202213cc6110dd2 0x1e7412782530b36))) (q (q (w 0xa84147459b8f06 0x1e0c13c86c3199e 0x9e62cd870d0f6a 0x1c342cdcd250dd1) (w 0x1e742cd82788c23 0x1ed438681530e1a 0x269c4cb898a84f3 0x8bc34d8231100e)) (q (w 0x9e438686e91a92 0x166c16982788b37 0x279633a873a8b37 0x166c16982290446) (w 0x18443ce427984f2 0x1554503427984f2 0x24341ca830c8b37 0xa240a246118af2)))) (q (q (q (w 0x8140a1829294bf 0x356609285e69a93 0x3746a54d618be6 0x358e32780429a97) (w 0x1c32628cc510af2 0x16cc1e74d6582a6 0x161c205858a9acf 0x182c33d84c10817)) (q (w 0x942305c5f30bf2 0xa441578205003e 0x1ce43ff87cb114a 0x1ffc3e58250803f) (w 0x73c14742af8e72 0x7c0ca860d055e 0x1d9c3da880b119e 0x1ce43ce878304f2))) (q (q (w 0x1b0a00fc7cb0ffe 0x173c10d8a950652 0x13942a684fd100e 0x128439984bd0db2) (w 0x281c51b84a3094a 0x13743e688010b4e 0xacc0ff41cf832e 0x20245a582c9055f)) (q (w 0x73e3748197039e 0x12f42628bed1009 0x151425184a10e66 0x200c2d38a07146e) (w 0xb2459c860a919f 0x2b0a305c253051a 0x17d409580b115b6 0x94c30581950c1a))))) (q (q (q (q (w 0x1f2c0e788cf1012 0x16f437487390ffe 0x1e0c3ce87b5003e 0x2ad200fc2790ece) (w 0x73e18183070eb2 0x9c213cc0690be9 0x13ac1da460b817a 0xb12561c1e500ae)) (q (w 0x1ffc0bec17d0c52 0x7c162c2c70e72 0x18a62a68578803f 0x2b6e26285ad1a51) (w 0x184259ccccf0e19 0x9e43064611883a 0x34a62628b9a84f3 0x118a6b4c1d50a81))) (q (q (w 0x1502304c6090caa 0x2a3a32ac1ed03e2 0x15762bc857b0aba 0x1574547c3d917d1) (w 0xa646008bd897d3 0x1cea5ecc1af165e 0x22ac5ed4d6b98da 0x27344d548ab9886)) (q (w 0x310e40586c3132e 0xa6c24484171429 0x105e13085af0b32 0x12dc1e283c91a39) (w 0x1a6c54184910972 0x1f2c2a688ab0466 0x1f3439c88010ffe 0x1b62455c80b003e)))) (q (q (q (w 0xbe613082f9193e 0x68c50acc0117b5 0x2f645d5873b1adb 0xbe63e682f91a7a) (w 0x34963ce8d250bc5 0x200c25f82b30a5d 0x7c2a28571116e 0x12fc2c548b78f3a)) (q (w 0x1ba445b8d249adf 0x5140138d58916f 0x1794108805f0be6 0x30c429781930396) (w 0x12fc0c389070a8a 0x34946908c029a4b 0x22dc5ec88031756 0x201417c88090996))) (q (q (w 0x20043ff87cb1156 0x7c3ce87cd0e72 0x341217cc8070e1a 0x34f45528a830a32) (w 0x18a2455c7cd1002 0x153445588b79ac6 0x12da455c7cd1002 0x15c42e9844d125e)) (q (w 0x201c69e8aa50b6a 0x34160c98c30925f 0x12dc24885dd09ca 0x174c404844d097e) (w 0x2a942da89fd09fa 0x7c5ec88030db2 0xffa690c8050f9a 0x2bd4136890d14e2)))))) (q (q (q (q (q (w 0x169c2cb88dd0b2a 0x31942724a719002 0x12fc0c981a30e76 0x348453888091806) (w 0x7c5ec88030db2 0x22ac49788050f9a 0x12da17cc2f9100e 0x13fc68748ab8922)) (q (w 0x29c607688c2925f 0x13fc58784bf0051 0xa0c39c87ff1006 0x2f8a014c80b003e) (w 0x1ffc43fc8a110fe 0x24ba587c5290e72 0x1ce43ff87cb0592 0x2c3c401880b0a52))) (q (q (w 0x349a497c80b1006 0x85c4508b0f9a5a 0x1e743e6892f17b2 0x24be405801f0ece) (w 0x177c22c859f10c5 0x2f8c1e385451a1a 0xa416484ff1142 0x1ce43ff87cb1006)) (q (w 0x12945a940299016 0x163c37485e10bbe 0x2f6414c819d0996 0x7c0d785630f9a) (w 0x1ed449788050052 0x1e72014c76705f2 0x2c9c25c419d961e 0x67610b819d125f)))) (q (q (q (w 0x237460e83530a09 0x28dc1a985be8a0b 0x356a587c8dd183a 0x8440d18a1103aa) (w 0x355429f4b538426 0x68c508820d0b6a 0x2d4c3e6893717b6 0x169c5088a1496a7)) (q (w 0x6745a984c917b7 0x67600f85630f9a 0x166e62c859b1a75 0x154c64885bf17b9) (w 0x16d428985df0bc2 0x6bc2cd8c03154a 0x158c3e68801033a 0xd4c2e9419d803e))) (q (q (w 0x166e55285b50a46 0x262c272844d12f9 0x344c601869b0326 0x202425f8d570b36) (w 0x200c00f85630a0a 0x12dc1e18aa696a7 0x175c22685f90976 0x167c27e85010b0a)) (q (w 0x300c0c98a1109ca 0x158c39c87ff0f96 0x2a9e4018809003e 0x2a9c5eec1870b35) (w 0x2d4c5ed8809097e 0x158c00f87cd1006 0x23746898d4e954f 0x2f0a5a9c56318b2))))) (q (q (q (q (w 0x31660c58bdb8b6a 0x6bc5ec8b531806 0xa40ce8805154e 0x1f343b382f90ac6) (w 0x313449e4029803e 0x7d40c58a670992 0x12e20cec0290a9a 0x299e2f182f98922)) (q (w 0x71445a8aa7876e 0x27a25a9c54d0e76 0x7b449e8a490b1e 0xa40fa8b53030a) (w 0x1f3440088b7003e 0x7925a9c19d0a9a 0x24f429e805b18da 0x7d40ce8b530992))) (q (q (w 0x288a0cec54d0052 0xf6c4b04b53898a 0x22dc2a682431a0e 0x20040c3818b1506) (w 0x153401481f50f9a 0x1f344008c508487 0x26740214c4d8a9a 0x200428881bd116a)) (q (w 0x31346b5854d0f9a 0x67412188b703ea 0xa43e688010a9a 0x14a410d887e833b) (w 0x202c40187ff0e72 0x67401487b5100e 0x22de0c984e68487 0x178456dc55315b5)))) (q (q (w 0x19ac37485bf0bc6 0x1f34400873b0356 0x2d4e00f8b53098a 0x31360c981cb03fd) (w 0x6142aa8c4911ca 0x201c10d84c516a6 0x161420484b696a7 0x32c26085a108b2)) (q (w 0x17e41e183c70cc6 0x13745a988091142 0x674403821b0486 0x1ce43ff87cb0a52) (w 0x67640580290f6a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2435231445201759387654),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,16617155279851088244460716823297531918),(14,79792018896319547550343182),(15,117660227911766),(20,7896071256936496349216),(24,133606435250206),(32,1425454),(33,1062974870412394690),(56,193138595101796551330933891078),(66,113261375783055),(67,8707921672962785788108),(71,1121528814205984944),(74,62129655578703),(85,15906332845),(86,14698152093),(91,136905507037415),(95,801723206977347667),(101,15052993570294320398402),(129,1085496717980950733),(135,9150675063626861543596),(150,132506923630768),(160,156547503143886888008750128474345328361503),(181,80273610948643),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(190,6711410722),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(204,3800479675433942835218),(206,74962071749697538177548320),(207,1324114368627269638),(208,11053866270076140232873250318871954180050369396768),(218,819750800968704134),(219,1035923583082487942),(220,1035927981128999046),(221,1035927981531652230),(231,9187573048776301650114),(237,127557845319710),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(249,41377191155915021786182115310137884840),(270,648580472037040158),(272,4132521059414798778384),(290,594274090083935937877033230478),(292,1080969475564880016),(293,127549322223646),(296,30225580726326077035921414),(300,19949416089176351397003270),(301,1378164162030886930),(305,12550840467),(307,9003074067446503940253),(312,837769598330101906),(313,1089973376620331187),(314,1089971177462849682),(315,1089973376486105234),(316,30225580672271335293075471),(343,32438814629926),(346,136905506881717),(347,102816619511955),(351,16712081601),(354,14362878038),(375,252569994332908253892697456674),(378,1067481768373346442),(380,14831714336),(398,12027736546106405347334),(399,32947139744653367101161538),(401,7674777890850203615367),(404,35737819283481),(408,963883583378350214),(409,1035941177416278150),(410,569515289851756770775348134022),(414,1094498968963268755),(418,1121528812863324190),(423,16711819465),(430,136905507037410),(434,1486237360290627659),(435,4464621020978478514208),(442,981897982156300426),(443,1053955576194228362),(444,1053962173263995018),(460,20106865611006487074551378498111995970),(487,8892357580805304344770),(489,1121528814205788361),(495,131955422773392),(496,130303873360038),(500,75264598451605360051028162),(502,247615514129579597174357114886),(505,12470512451469814947858),(506,12470512453668838203410),(511,981902380739747986),(512,1089988771796639890),(513,1089990970819895442),(514,58830449516621),(517,1675405039797813298),(521,136905372303390),(522,981904030141407378),(523,1094496219848695989),(532,133605831139541),(563,129207784661197),(569,136354006221005),(571,136354006220952),(572,2454453843806570243158346656448578),(591,8412710713539151020189),(608,194620672491619),(609,194621209362531),(611,8966153550553756844200),(612,16242229475),(613,16242262243),(623,4427691511732970782754),(641,36573880323514957749043234),(642,1121529913986039985),(643,1621357445551800392),(644,1621361843598311496),(645,891353100192596835057327996998),(656,1117024664621465800),(657,1080992019110232232),(658,1117020816129196200),(659,1117024664621220008),(666,129207851778251),(676,16376537323),(677,200118633341004),(686,616566985757421333402327842989),(688,1080994218401956012),(704,130307900137659),(717,1121528264047108264),(721,204517015437396),(722,204517216788564),(728,544997684231815238),(733,1117027414004367540),(735,1026942224498704541),(748,16308986037),(754,517972787932479526),(755,1751936541212688390),(756,8633913992245169733770),(757,1769950939722170374),(758,977398780709626007),(759,837768498281513018),(760,6711361570),(761,26039058466),(762,1823994135250616326),(763,1842008533760098310),(764,27448344610),(765,932325396946477086),(766,3350793),(767,106114617442449),(770,132502963724318),(771,26643038242),(772,2434136767347830231678982132613144),(773,950361788171845811),(774,27112800290),(775,12550791341),(776,72846193342493847952310448),(777,990880438909304976),(778,3285287),(780,16175161437),(781,16711876821),(782,1382641371768307718),(783,4427668968992734986264),(787,1058448728514674830),(788,132506923434160),(790,80273610948675),(791,247613398103517356855681761286),(792,3187015),(793,14647165200672710262850),(794,3285323),(795,14942313105852063088706),(796,3320711202731244797958),(797,15839486155),(799,3318109),(801,17614299407965097948433072918719152194),(803,80273610948709),(804,19109680895795488180404525656088788998),(806,282280555275775397087943393298),(807,132506990485680),(810,129206173704365),(811,66526695325752),(812,80273610948638),(813,129758144512219),(814,1035908187906162790),(815,1089951383434608754),(819,12550856885),(821,127008761258150),(824,24495554594),(825,1080944184179867760),(826,16711909557),(827,51132592922694),(830,85771705991302),(831,1116972981198831736),(832,1053922586415644778),(837,125903880405126),(857,684627416971264024),(858,16711065705),(876,15705358563),(882,1117024664621293736),(894,136355079839911),(911,36573695811042073542934562),(912,1012659133566734209357168435218),(914,819735405792378934),(916,837749804301860922),(918,864771402066083904),(919,130307833077937),(920,136355885244595),(921,9003105606939157643476),(923,927821796849270862),(925,963869287847886934),(927,981864992377716826),(929,1026919683100868776),(930,1085489020191482032),(932,16175038669),(934,30226576990133590396829762),(936,1080994218401956027),(938,74962293182703809416765640),(940,133605831188693),(942,9187577559523492823249),(945,517963990832963606),(949,990909026748571801),(950,517963990832963654),(951,1094481374629412998),(952,4243161012903637934105),(955,9187564037178396377293),(1001,133605831123122),(1002,132506990739537),(1038,1035926881885814886),(1049,8929260079443331440723),(1057,200118431989836),(1058,8855301942176215605295),(1059,62127709175878),(1060,6980165699),(1061,1026942225639678146),(1062,126458468450406),(1063,1117019161626460249),(1064,8486186887577791701081),(1065,1117024659184681049),(1066,136351925076059),(1067,136354073100408),(1068,783720353071489158),(1069,1117012018828288152),(1070,1094503917638443206),(1071,8412692696941886718105),(1072,48383880863775),(1073,544999334170386520),(1074,1080990364070625361),(1075,131951059673118),(1076,3689727158896883679266),(1077,3689767699539867222050),(1078,247616118740054349878963486737),(1079,131956025983035),(1080,131956026589296),(1081,15839617219),(1082,74962256293719262832951494),(1083,8412670175645416308881),(1084,299615645535732801426105581602),(1085,990879889489076371),(1086,463901001410535466),(1087,2454451368531065316702301991485472),(1088,1531947),(1089,102807558807566),(1090,100617059246215),(1091,8966203116540420317386),(1092,1094504467058352298),(1093,133603213631658),(1094,508942495779250208),(1095,16308986003),(1096,1058439924568932382),(1097,12282380311),(1098,6752310054181652938822),(1099,136347495653435),(1100,136354072559675),(1101,481917598943272974),(1102,6862972480582209224718),(1103,4464621021529240969264),(1104,4464621016580431937568),(1105,8965991420966902775942),(1106,544971292731129894),(1107,123615875086320927827550222),(1108,7933005284633293947047),(1109,14831779872),(1110,1085496714558021771),(1111,247715573772001294),(1112,30238650343438),(1113,16375980203),(1114,132506923630800),(1115,91816201084998),(1116,559606930624056423382736355374),(1117,136904768675993),(1118,136905506832562),(1119,132506923581642),(1120,1121530463808848073),(1121,963850593868234838),(1122,120959232483488),(1123,1040432131049119914),(1124,229),(1125,1876188),(1126,792729753295634571),(1127,616567589703574550392177385519),(1128,1040432131183337622),(1129,1026942225773822146),(1130,136345415245854),(1131,1117010367546597430),(1132,136905573982361),(1133,14315123807345938333762),(1134,16712098008),(1135,1058448728581857446),(1136,16174817455),(1137,136905506963634),(1138,1094504467595583658),(1139,136905507012824),(1140,132504909906065),(1141,1085494517078286505),(1142,7600418884823579541518),(1143,1044962120432017583),(1144,1040432130981970062),(1145,842269348726947979),(1146,15503745190),(1147,12550791307),(1148,783706608773414958),(1149,1053905541636317214),(1150,1089999759597133854),(1151,116560246309013),(1152,16309330130),(1153,842269899086766219),(1154,1085481871218122919),(1155,74962293209726508034556072),(1156,2040037),(1157,102816619372691),(1158,132505715417264),(1159,1117010367009726510),(1160,292764765259038737),(1161,6494024117452704669832),(1162,12550856851),(1163,12549775403),(1164,8929287095548503801968),(1165,1531955),(1166,601675432936124829964601581606),(1167,450396248902615046),(1168,544998782736703544),(1169,66528238567449),(1170,481917598876090382),(1171,12550594707),(1172,1116976274834137143),(1173,16174817449),(1174,9150422825756194070571),(1175,62127776071712),(1176,8892389114799325806786),(1177,66528238559257),(1178,8892393606303452627088),(1179,129207784038539),(1180,544971292731113504),(1181,121510733398094),(1182,132506923581610),(1183,1103503419372044444),(1184,1802357),(1185,1044962122311344343),(1186,864757652734271518),(1187,1116999922856960055),(1188,517967838720778295),(1189,1117027414004408500),(1190,14765433011),(1191,958557),(1192,8486322025257252274310),(1193,486447588594638895),(1194,118209782366361),(1195,1099003668102447298),(1196,14765695187),(1197,1103514963975757970),(1198,819754099772031030),(1199,1802349),(1200,1085497268072218825),(1201,463901551636135983),(1202,132505110683753),(1203,1117027414004564148),(1204,8892267489015641079864),(1205,16711909589),(1206,130304007086160),(1207,1080959577744744497),(1208,70730646769417284110114830),(1209,9150449786876590481433),(1210,8412710712439907877058),(1211,8855301946026721869968),(1212,74962293209726508034818248),(1213,1103501219409182857),(1214,16711876713),(1215,1058442130840731787),(1216,4169450606049607680039),(1217,1765467132109578246),(1218,1094477526070509718),(1219,1085497268072095913),(1220,977398780709625990),(1221,62128312811537),(1222,16308986039),(1223,134156726853715),(1224,15772115083),(1225,1121530462063894697),(1226,8154384215269987958920),(1227,136353804386393),(1228,1094498968359362743),(1229,100617461874835),(1230,127007620407462),(1231,601710194387062244390360170690),(1232,133606502326451),(1233,1044962121035997319),(1234,1121528813870252208),(1235,12953297049),(1236,132505111232617),(1237,72845455022300008735309849),(1238,72846340898429289400500397),(1239,134702725243050),(1240,544997684231471129),(1241,2332724718724998253256492586385414),(1242,129207784562893),(1243,1099011914909311159),(1244,62129655570505),(1245,16375283744),(1246,68916704772860842610278535),(1247,396364600662482975),(1248,1085494518957400233),(1249,73450914385104509913620614),(1250,1121523315976626377),(1251,66525755678752),(1252,43432789852177),(1253,106114214731921),(1254,14026473504),(1255,7637861882501664538656),(1256,100616656593031),(1257,4243215057748501389391),(1258,73451135939710721145241794),(1259,1035925232752582790),(1260,1067482319538315442),(1261,1998941),(1262,544983387359035417),(1263,16711876789),(1264,132506923507913),(1265,50583440990233),(1266,9187469458284666486870),(1267,62129655373872),(1268,1035928531555958952),(1269,8744815162209313816770),(1270,132504104444049),(1271,133605830910133),(1272,132504104468625),(1273,71032804572534009650282690),(1274,73450951463257286632915148),(1275,116010759110803),(1276,136904701575337),(1277,1121523315976364201),(1278,1121529913046130869),(1279,70126220951341723301773506),(1280,1040455772629418119),(1281,893021),(1282,1121530463808970968),(1283,16712098028),(1284,136905507045596),(1285,71334224253586687509528606),(1286,972895731106103367),(1287,136904835825881),(1288,1121530463741853863),(1289,1121529911972389045),(1290,873798944836411558),(1291,16443203765),(1292,134706483716283),(1293,360331405865246737),(1294,463919145969926223),(1295,133606502260949),(1296,981843547941068830),(1297,133605830877365),(1298,508963388580814922),(1299,15772115117),(1300,1121528814205984976),(1301,12282380423),(1302,450396249506594822),(1303,97311141593120),(1304,8892393607393635139616),(1305,1526756559844163590),(1306,810743601982406702),(1307,16712098012),(1308,391843406298734606),(1309,14765629643),(1310,7932924206094562181166),(1311,100617260769449),(1312,98414076256338),(1313,73148904475794366233428169),(1314,544999332492271641),(1315,134697892724818),(1316,16376537261),(1317,1085494518957547718),(1318,133603213631654),(1319,4132543606553617956898),(1320,38385839873995164823210134551548526726),(1321,252563344724350999822212415494),(1322,1085494518957662409),(1323,14462706768234112671750),(1324,120954399948856),(1325,252231819058208793),(1326,16309256373),(1327,2103176543825018740750),(1328,396364601266618375),(1329,1062978719844114637),(1330,1933405),(1331,15838347296),(1332,25032425506),(1333,13429734147649268449354),(1334,62128581632032),(1335,8560329705972183711912),(1336,64684283546847403920375894),(1337,130299309342794),(1338,129758144512205),(1339,132506990485703),(1340,1094504467595583690),(1341,481935743771099215),(1342,10738704477),(1343,62128581705807),(1344,15772385453),(1345,16175161564),(1346,16712106073),(1347,517961790601289747),(1348,1062974869808365725),(1349,8670987639222433071242),(1350,1085496717980852429),(1351,8892357580805304238225),(1352,9187505488733838868674),(1353,70126220951343373106135234),(1354,9187505488733100589209),(1355,9187505481586006573213),(1356,842273746773524627),(1357,9187505489832612266178),(1358,136905372786904),(1359,14765629613),(1360,8412706206091232952493),(1361,9187518998433074962585),(1362,16712007861),(1363,15839404064),(1364,9187582055974079889602),(1365,86321931649169),(1366,15772385485),(1367,136905372663977),(1368,7969754636150751019153),(1369,16712040629),(1370,9187505490382368080066),(1371,1121526614914212056),(1372,98531217830747915955060808),(1373,299616854830487293131156373538),(1374,995415378108162204),(1375,34155844131274919848198178),(1376,1581089),(1377,38718451175941767950235793873742168235),(1378,12953297041),(1379,1026942225639629000),(1380,9187505488183344824514),(1381,136905507086571),(1382,100059920646177),(1383,1089990971155439762),(1384,1044962120431968425),(1385,990878239953150097),(1386,16376012973),(1387,74962256293719262833090758),(1388,16949685405121786696791823749202116674),(1389,606664070238193087282589221030),(1390,63228160393266),(1391,116009685147786),(1392,9150404751430072582169),(1393,1094503917571096746),(1394,1116992769119141913),(1395,15089733922307694649350),(1396,14942272563556993196038),(1397,133603213615274),(1398,15772115119),(1399,106114483224721),(1400,102266795941942),(1401,819748596777140255),(1402,133605831155925),(1403,129207851638971),(1404,792729752825897095),(1405,1058466320700547211),(1406,119858981724214),(1407,117657945710681),(1408,1085463729074946190),(1409,120958494081078),(1410,981884778284761119),(1411,981886985562406943),(1412,391830761847857166),(1413,1085463728604979342),(1414,1044962122311000233),(1415,1121529913180438685),(1416,8670987648019868237962),(1417,14765400237),(1418,1049465169229701263),(1419,7637771781922016583734),(1420,83571004612638),(1421,601707171482019217629267410998),(1422,1040428282691272873),(1423,222109201481812),(1424,91812442529806),(1425,130299309342762),(1426,1103514961828012178),(1427,62128648749104),(1428,9150670557827942441133),(1429,873796744135131270),(1430,8966135548799832473746),(1431,127005875363990),(1432,7158124910807975280774),(1433,1085495065357689003),(1434,292764215570333721),(1435,8523413684433464967302),(1436,963870386016665623),(1437,69823804979450584575099014),(1438,1040450824827379878),(1439,1040455773166624934),(1440,1067474622353146012),(1441,134155050057884),(1442,4280162589091381600311),(1443,1876088),(1444,129207784546474),(1445,517946396499173414),(1446,127008760782983),(1447,1090003058870067217),(1448,1040455769877831815),(1450,1121528813870399654),(1451,12953395367),(1452,132502963167313),(1453,8597079050343285055622),(1454,522480785875066930),(1455,1121528814205796553),(1456,113259361722383),(1457,463918595744325646),(1458,508963937799503889),(1459,355810211233259542),(1460,62128313196576),(1461,396364601467789343),(1462,12886081569),(1463,1080977170736447592),(1464,1085496717980590253),(1465,7674710322557778927647),(1466,391843957598208031),(1467,927847080649941007),(1468,111608014168134),(1469,134704335896755),(1470,8929021365024385925136),(1471,8929251051358054056050),(1472,8412584591307564245134),(1473,564559297937638673671957897362),(1474,517972787999858726),(1475,8412526042313250930856),(1476,12550807725),(1477,12550774923),(1478,98967590600734),(1479,136355684114605),(1480,136355684122804),(1481,842272098110210078),(1482,864790096045736000),(1483,7084391996402578030656),(1484,69823103782471361639809159),(1485,8523413693231168536710),(1486,1094503917571063974),(1487,8486466149785069477952),(1488,1094503917638443174),(1489,9187582030683701665938),(1490,127008760971335),(1491,995415378779332754),(1492,6862977020473640075402),(1493,1117025214175502509),(1494,129207784399021),(1495,129207784300717),(1496,131955220422673),(1497,1117012564556595289),(1498,481935193277063238),(1499,481935193277063182),(1500,109406709170190),(1501,968374537145409671),(1502,8929066404873380380818),(1503,7600878270131204579382),(1504,8486321992267675230262),(1505,134156526633132),(1506,7195099482442733838508),(1507,102816216899727),(1508,99516541018265),(1509,71032730812578761746538634),(1510,1058470170803527855),(1511,1040455770549117063),(1512,792729753027223687),(1513,7158124922353115865231),(1514,788210208870621214),(1515,96768768532615),(1516,1040438178832842927),(1517,1121528264315543724),(1518,136905305669813),(1519,8412656659897859285163),(1520,70729023428980979902275750),(1521,544997684567400496),(1522,1085466478122246174),(1523,65289410570967669760229521),(1524,616566985757421325704538464401),(1525,14026506272),(1526,486447590205251631),(1527,73148645685392346746077214),(1528,133605830836307),(1529,963883580156223566),(1530,1121523315976298665),(1531,134702456807590),(1532,8597119597583875055758),(1533,1053925882802675799),(1534,1089954680358510679),(1535,12953444525),(1536,96768768655499),(1537,1089973376687440038),(1538,117655865073694),(1539,7969961806681882173575),(1540,1085473625149415454),(1541,129208119345182),(1542,128104850071694),(1543,508966136890007569),(1544,127557711364185),(1545,70730536080009972552138919),(1546,136904567341208),(1547,873801143792361606),(1548,9664208929),(1549,62128313196592),(1550,16712098024),(1551,120958494179382),(1552,75264672202539662455619765),(1553,7969808679346547925128),(1554,990891434562527385),(1555,9039931528996330160309),(1556,616555801939071663091001532552),(1557,1085496714558021774),(1558,1080994218401956011),(1559,113260167823441),(1560,8744810635517526139046),(1561,96768767614991),(1562,981899631557959818),(1563,72846414752945283790135462),(1564,8671001163217602461900),(1565,1058471821681836238),(1566,129207985979598),(1567,599232499111751435999570624679),(1568,16175112368),(1569,74962293110604425748553760),(1570,9187577558970112794791),(1571,9187577558970112794774),(1572,9150666051479267508390),(1573,85771571568721),(1574,94019451748399),(1575,8707921672960638042284),(1577,932341339932188702),(1578,100617462005907),(1579,1121523862846480534),(1580,136905305702581),(1581,4624869764775942602002249773301894),(1582,1116991675178483832),(1583,481939042305957930),(1584,8892389116999019921579),(1585,132505111232685),(1587,16175038637),(1588,16174653533),(1589,522480785270988887),(1590,1117025764669554861),(1591,130304678707373),(1592,124806650757288),(1593,8412557571359201657000),(1594,564559297457987292910505246854),(1595,106114617532583),(1596,12953444521),(1597,544999334170386488),(1598,1026923531660001448),(1599,8412584595156257611921),(1600,1085463728873414798),(1601,788223404419457159),(1602,68915893003520062491336849),(1603,133603213631623),(1604,8412557571358731862166),(1605,8412557571358731853959),(1606,8634121186418619629703),(1607,13087424542),(1608,16711917781),(1609,72544293951494368339001514),(1610,12282093703),(1611,824254950485901447),(1612,9150675063626861543601),(1613,1121523858282397746),(1614,118209782366355),(1615,127005875388591),(1616,8523422685585472848022),(1617,69823804974949733793865862),(1618,977364692157743238),(1619,616563055457122896961785184390),(1620,927798153926205470),(1621,133606165790750),(1622,544983387358937113),(1623,517946396499173398),(1624,1121528813870309527),(1625,120409946644614),(1626,810742502202212376),(1627,9187523509178924023961),(1628,8486484121854260568154),(1629,100617059377302),(1630,68915929865476964667949194),(1631,14429143118),(1632,927840490828922958),(1633,8892375591904674709648),(1634,8486430115490425069607),(1635,72846193301957052722593937),(1636,119857236893727),(1637,75264524642109965081100456),(1638,69519950035413760782459014),(1639,963870386016215063),(1640,66526627758105),(1641,6862873409089941487648),(1642,8928908745346887942176),(1643,1026919682631073948),(1644,10469728315),(1645,963872585039691799),(1646,69518842685763405895426071),(1647,70729761325719340385222670),(1648,8043438017558255984671),(1649,564555065922452710034360025104),(1650,1597596),(1651,702640709861367823),(1652,70730204065620645653119023),(1653,128649974734907),(1654,133048558116923),(1655,1085495067438088337),(1656,355825057190502431),(1657,391843957598109727),(1658,27112939554),(1659,7932973744041330139274),(1660,211686776753012753),(1661,75264524628587072376348825),(1662,16711065689),(1663,16711983320),(1664,1067480117562171565),(1665,8744693534779314937998),(1666,8744810635517526138919),(1667,121510397804630),(1668,792729753027199111),(1669,963817602411536399),(1670,279805884639533079183202058274),(1672,601697498894834647785387901073),(1674,1058470171944239243),(1675,100616455266439),(1676,127005875183751),(1677,837770148085809267),(1678,36573695793019427555393570),(1679,74962256293718159898493070),(1681,102816284008587),(1684,73450914551752541345202310),(1685,30831297992208557176864802),(1686,986405973722316881),(1687,1058442681200525451),(1688,932341891634380939),(1689,8523413693231168536719),(1690,70729798237268071574225031),(1691,136905574195431),(1692,9187573052624927580329),(1695,1085496716705767594),(1696,8966135553199758000274),(1697,96768768655375),(1698,106114684526745),(1699,579425760714622238660811366566),(1700,2029367053930761338911),(1701,14351864157160289329175),(1702,8892357570907484823709),(1704,87971467567251),(1705,72846488521926424458182832),(1708,14351864159359312584710),(1710,96768768688143),(1711,75264524669132663162216601),(1712,3689646084755191750662),(1713,8892393618398416224432),(1714,117653516066849),(1715,75264672261099652355055810),(1716,1062978718233125037),(1718,873798944836411561),(1719,517972787932577842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082589,get4 s2082589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1441db844d06b1 0x12e425b8a770a3a 0x16bc24885bf0e76 0x1f3440085df0bc6) (w 0x7242b780a080a3 0x1a6c11f815b009a 0x17c0c980511a16 0x73444d81ff0dd2)) (q (w 0x103c2d142438f3a 0x125a207c5c70b96 0x12ec1b1835f08b2 0x33bc1db87eb0972) (w 0x14c420784fd0af6 0x14431f867b0a8a 0xb24374860d0bf2 0x90c10b82190d36))) (q (q (w 0x73439c87ff0e76 0x1a6a028c57f0f3a 0x8e444d82439a16 0x6142ad8907042e) (w 0x142207c79d1002 0x152a028c01f1446 0x14cc1c085a18ce2 0x168e40484bf17da)) (q (w 0x158c621840f00a2 0x73440587390ffe 0x682028c79d1006 0x86c45083c3078e) (w 0x144207c8070343 0x1ce43ff87cb0db2 0x1e74405801f0506 0x1ffc6954051900a)))) (q (q (q (w 0x73400f82830e72 0x15ea338c4dd0f3a 0x178a5a9c50f07b6 0x200437485bf13aa) (w 0x30924eacb530f9a 0x56c40087cd0b7e 0x31960ad813898a3 0x99c09e84270b75)) (q (w 0x56c628873b0ab6 0x310c4e086e90b7e 0x1a6c5a989d50996 0x200433882170432) (w 0x144402801f0f9a 0x202c0ce8805081e 0x1e7439c87ff0f96 0xa43da801f0506))) (q (q (w 0x1ba40f68d4c80a3 0x24f429e805b03ca 0x1f344008acb0992 0x2c3a0cec1f50a9a) (w 0x1ba42d187cd1002 0x7342b187390ffe 0x200c0ce88050f3a 0x22d41a78042833b)) (q (w 0x14343e688010a9a 0x359c133440f833a 0x156c5148a7713fe 0x132c4fd84f30e76) (w 0x2a9420786e9119e 0x20040ce84dd0a1a 0x67600f879d0f9a 0x12dc2498d2d0ff9))))) (q (q (q (q (w 0x175c2fc844d0196 0x26e42b584fd0786 0x132462785450ad2 0x1ffc3e586e9161e) (w 0x200c3e687391002 0x17c5fc85d6881f 0xf2c22682010d36 0x12dc0e581ed076e)) (q (w 0x1244683853f0972 0x155450385e30992 0x201c10d81f5081e 0xd2427c440f833a) (w 0x144c0d589f90b47 0x178c2da8d070e76 0x11d2338c01f0bbe 0x16cc54a81ab0b46))) (q (q (w 0x2a942e885d70e76 0x2a5a2d1c7cd1002 0x19c42a985a30a26 0x7c3e688010dd2) (w 0xabe0c982ae8b47 0x175c338c44d096d 0x124468385131373 0x103c2d185550bc6)) (q (w 0x103e01487b500a2 0x17e412b867b0815 0x202425f81ff0332 0x73439c87ff0f96) (w 0x28dc25087328333 0x1ba40cc85a7039e 0x1f3440088030db2 0x2014403821b0b7a)))) (q (q (q (w 0x27ec5ed873a8333 0x137437488cf0996 0x1e7400f819d0332 0x95e0c98c02839f) (w 0x62c37488cf03fe 0x7340cc84dd039e 0x201c10d840f100a 0x1e740148051033a)) (q (w 0x175a014c7b5003e 0x14ca028c51308e2 0x35940144199897e 0x946ac40298f6a) (w 0x6760378205028a 0x11340e7c97d0ad9 0xcf2207c3bd1836 0xd8c4a9433d84da))) (q (q (w 0x19ee0d18c028b47 0x233e0c980d10539 0x2daa12dc61d04b5 0x19451c461d8902) (w 0x2756017811e92a7 0x28e24fdc2191271 0xfac2c44a9780c6 0x2b2e574860c954b)) (q (w 0x7f60e5819303f9 0x51406882bd053a 0x240d68a1497b7 0x340ba829e97f3) (w 0x31cc0c88011000e 0x114c1df87fa9887 0x1e02628c4b70972 0x3440a24d078956)))))) (q (q (q (q (q (w 0x146c3c74d0b8536 0xefc6834d0f92ba 0x348634787851a27 0x349616f82e30875) (w 0x64c0fd82130081 0x96a693c21700be 0x1a7212dc171015e 0x34ae0318b610956)) (q (w 0x1502696c30f0769 0x19c42e945578aae 0x8ac68446718b56 0x320e0ef8c829a77) (w 0x10e269ec06f1471 0x812188c31108a2 0x852467c145119e 0x33f42c44d4f80fe))) (q (q (w 0x28e26abc4371aab 0x2d9c3734d5b99ce 0x12dc22986aa9ad7 0xd5c02a4c5198a2) (w 0x1a641de86a69ae3 0x2e241694bb19762 0x35d650b800c9ae7 0x5146bbc4310749)) (q (w 0x114c41f4d798976 0x12e425b83cb1af7 0x18c10c82009afb 0x145427c4d7f8396) (w 0x360e03281449b03 0x174420e835308e9 0x8fc2bd4d858ba6 0x36261eb8d878a36)))) (q (q (q (w 0x7446c5c2250421 0x24a457086b69b1b 0x24a44b986ba95c3 0x25ce39e86389253) (w 0x10ac66780db0d5d 0x364621785889b1f 0x2d9a31cc0b10c71 0x68c1094d9381b2)) (q (w 0x3465e4d958456 0x1cf42f84cbd8322 0x2a943544d97901a 0x366e1f58d569b33) (w 0x1046bf88dd0d52 0x72c1004d9d849e 0x39c6bf868e9b3f 0x4ea6bfc0411b3a))) (q (q (w 0x28dc13a8d9d8182 0x169c6cd871a9b43 0x147c1254d9b9166 0x36961e584b89b47) (w 0x1d0c0f686050e32 0x1c2434385bf1b46 0x365c6d084911afe 0x51c0ad88c9057a)) (q (w 0x368e22689df055a 0x47a6d3c4ab0dd5 0x16cc13a88ff0172 0x277c02685d311ba) (w 0x36ae1f685889b53 0x1a437686d70dee 0x16243c84dad828a 0x369c6d680e7085e))))) (q (q (q (q (w 0xdec2d3859f0082 0x12ac0f785e3094e 0x1c6a6d7c8b30b66 0x36bc3878d9b1b22) (w 0x1d0c459859f0b4e 0x93c25588c9057a 0x36be54b86929b37 0x368c3828db18ef6)) (q (w 0x104255814702b6 0x59c6d48d9a9b47 0x277c22881471b46 0x10243a64d9b889a) (w 0x1e146958a389b47 0x35fe6bf82bc9b67 0x9d46dac5a70e65 0x36842df82ed0026))) (q (q (w 0x148a6dbc4ab095a 0x3c59b81e70a9a 0x1744176800905ce 0x19d455985b50b7e) (w 0x11bc6db81870316 0xaf46d98d7f08e2 0x12ac0a3815b1192 0x36a43a14d7f8082)) (q (w 0x2d045034da993be 0x2d045594db9946e 0x22ac2f14b418cea 0x36a46dec1ef1b77) (w 0x154c6dd4dbf9192 0x4c0058a9503ce 0x36e46de8b4104ea 0x232415e8dbf08de)))) (q (q (q (w 0x36a25a0c4ab028e 0x2d040b34da999fe 0x1d0a5a0cd9b1afe 0x16fc2eb851f1b7a) (w 0x35fe15e89df1b42 0x11bc2df86751b6d 0x1c4c0a38d7f08e2 0x366c5a086d50e12)) (q (w 0x51c0ad8dae9683 0x2d04382877b0dc2 0xba44f94b418082 0x2d0415d49f38a7a) (w 0x35fe10c8bda9683 0x1edc6cdc69d1a56 0x10425581471b5f 0x36f634f85f09b6f))) (q (q (w 0x2f6c0ff806302da 0xab40a382bd0396 0xed26dfc041108a 0x3c174808117d6) (w 0x16fc248800905ce 0x36fc2ad83d30bc6 0x3432040c909028e 0x18c69286890d3e)) (q (w 0x51403186a7028a 0x704422829d01a2 0x51c0408c730a36 0x13f40ad89090082) (w 0x2a9438d4d0d8bae 0x113c6864dbf8e1e 0x174c2cf8dbf08a2 0x12ac127826b089a))))))) (q (q (q (q (q (q (w 0xc4c6864dc19682 0x34443284930872 0x70414e84bb096e 0x20463989f90a36) (w 0x24240a385d71b6e 0x12ac6d7486582b6 0x12ec1e58d989a1b 0x1a9c03182029b33)) (q (w 0x36be02088451b32 0x36bc6dbc9cd0af5 0x7040de85d10b3e 0x64c686808118e6) (w 0x51c4328111053a 0x93c0ad89090082 0x2065a08dc104d6 0x21962e9859f1b7d))) (q (q (w 0x15642cf8d990e31 0x2a542df85e30bc2 0x1c24387886508e2 0x93c1358dc10102) (w 0x2d0448484ab028e 0x1922040c2bb02b6 0x1a42b685890786 0x318a324c21b17b6)) (q (w 0x2054686c3d70472 0x174c2cf80410c92 0x1cf440685d709fa 0x20526ccc4ab0f9e) (w 0x36646398d890c92 0x1cf43e787b7102e 0x242402084ab101a 0x174c2cf826b049e)))) (q (q (q (w 0x36b2324c5d709fa 0x15a42b683850286 0x9ac127821b17b6 0x1046ccc6f508a2) (w 0x175c27e85d30b3e 0x34363708d0d089a 0x174c2cf8d990dc1 0x362422685d709fa)) (q (w 0x1043248d0d18e6 0x113c228844d1212 0x343655286f68c93 0x174c2cf826b049e) (w 0x36b62cf8d0c9b33 0x177c2f0855f094d 0x34362558d0d0b3e 0x32846c48dad1421))) (q (q (w 0x9ac127890918e6 0x4442378d0d053a 0x369c135824f1b32 0xaec5a0808102ce) (w 0x2d063a4830c8103 0x175c2d985190b7e 0x65c1014ca18ba6 0x18c10c88829a1b)) (q (w 0x3666020815b0d36 0x3ae07585eb0c01 0x1ed43868d990dd1 0x20625680810c03) (w 0x1edc6ccc2a316e9 0x36b638788190f0a 0x51415180630d55 0x21a26d7c0e7051e))))) (q (q (q (q (w 0x125443643c98792 0x1a3c46b84b70976 0x36bc3c387230efa 0x93c02084ad028e) (w 0x21b602081471b62 0x36be38e89fb0d0d 0x21b46d8c7050e02 0x93c6d6814702b6)) (q (w 0x21b625580410102 0xa3c6d6c2a30df1 0x1d0a6e0c24f01ce 0x1b726e1c239047e) (w 0x21b436a86e11b82 0x366c020486d8102 0x20fc2a6883a9b37 0x37160318d7e9b83))) (q (q (w 0x15343524dc78d56 0x36ac3544dc98d4e 0x36ae03180690d12 0x1a246e5c0e51595) (w 0x36ac6bf81450d2a 0x167c2e284cf0682 0x12ec24884950bc2 0x371c6d5c453096e)) (q (w 0x12da6cdc0411b36 0x2b7622983eb15ba 0x371e3db87c50f86 0x1c743878add0e35) (w 0x51c0ad8dc71b36 0x366e187876c95bb 0x17c37b8371076a 0x12ec5ed867d076e)))) (q (q (q (w 0x371c10d86f49b8f 0x2e3c2a68c7313a2 0x9ac37c845304d2 0x12fc56c4b8f89b2) (w 0xfac3b6858b0672 0x124c37186ed0dee 0x1bcc25b84bb092a 0x2b645c78b9095b3)) (q (w 0x51c6d386f908a6 0x9741278041072e 0x9ac56e86e104d6 0x12ac040824f10da) (w 0x21b41358add0daa 0x21b604084ab049e 0x2b6649c8d270289 0x177a436c86d0575))) (q (q (w 0x120421b4add942e 0x1a6a6e3c4b7171f 0x37363da814713f6 0x1ba26e7c3c30c5d) (w 0x1e0c6e68dd182b6 0x104040886d1016 0x371434d4081895a 0x21b438687b5028e)) (q (w 0x374404084ad0082 0xaea040c4ad10da 0x128433a886d9b42 0x28da6e2c1671b43) (w 0x11c404a87c911a6 0x13642e888dd09fa 0x1e3a6e6c5a70a8a 0x16541f18dcd16d6)))))) (q (q (q (q (q (w 0x174428a851b0db2 0x2ac6d48743089a 0x13640ad85a704ca 0x37560f382bc9ba7) (w 0x16d413a8dd78016 0x17926ecc0ab1786 0x19740cb8ddb862a 0x1f7459b865f0e4a)) (q (w 0xb9c00780130f92 0x156c6d48a950012 0x374c2658dd90ab2 0x374e26c804102b6) (w 0x1974073831511d9 0x1c94339806f077a 0x3c00987c9166e 0x2a54176800905ce))) (q (q (w 0x15542a685531b52 0x56c0a384d91ba6 0x23b6020842b095e 0x7b40278beb0139) (w 0x178c15e849111a6 0xdb46eb4dd3831a 0x242454a88d3091e 0x2246e98da908e2)) (q (w 0x14009800b017a 0x23b45598a0704ea 0x12bc6e2815b028e 0x22615d80810856) (w 0xdb628d823f0aed 0x14fa476c82916fd 0x1dea5bfcc71197a 0x1b526e9c7b31a7a)))) (q (q (q (w 0x12bc6e2815b0112 0x2a52044c42b0102 0x1b641768dd78aa6 0x307423785150e66) (w 0x169c13287430ba6 0x358c2ae4dd989b2 0xaf452481ed0b66 0x2042574d638156)) (q (w 0x357c1b64ddd8856 0x277c23888d29bbf 0xa8c3474de18cea 0x14e40f34de38d56) (w 0x1cc4055848f00b6 0x12842f082bb0bc6 0x2dd438c4de5857a 0x22825bac2a3111a))) (q (q (w 0x2dd43c7821b077a 0x2dd637c82bb049e 0x12da6f3cde50df1 0x37ae2e48de9929e) (w 0x123a6f6c51d0af5 0x22ac6f7c5e10e62 0x114c15e81e700b6 0x156c2a68de70576)) (q (w 0x379402086e716ea 0x1be42298dba96eb 0x2dd66f2814716ea 0x51c5ba8dd30e09) (w 0x2040448ddd0082 0x16c29c82f48113 0x28dc2f1895b091e 0xbd615e84a10bc2))))) (q (q (q (q (w 0x15142eb84fd0ad1 0x10041c7848e96eb 0x11c42378a9511a6 0x10ac10d8dcd16ea) (w 0x10063e4890b1212 0x1fdc6ef8d6318f9 0x10448487c90802 0x1c6410d840e8803)) (q (w 0x279e10d89e696eb 0x2f0c24e895b091d 0x19cc0f1805b0ac2 0x9743a189d113ce) (w 0x242415e82bb04d6 0x10ac05585451216 0x197c0c98dda92b7 0x3c3ee81c90cba))) (q (q (w 0x377c28d823f1382 0x1d0c265804d13a2 0x156c15d826b04ba 0x2424200895b0a9a) (w 0x2caa200c0411216 0x47c63980f103ae 0xc342eb804f0a3e 0x12da6ddc909152a)) (q (w 0x1f2432f8b671b22 0x36ec004800f191e 0x167c12782bd019e 0xaec248849d0846) (w 0xbd42f185df140e 0x33e559842b1216 0x34647c1750531 0x10040674d91800e)))) (q (q (q (w 0x1f02200c041028e 0x1d0c6ef8d79077a 0x242405582bb04ba 0x1ecc5bb80cf0f62) (w 0x1040a384010e0a 0x22448582f502ce 0x1006040842b095e 0x2e426ddcd5f0aed)) (q (w 0xaec3a1826b0156 0x129c4654dcd9192 0x19ca184c3090616 0x151408781e313ce) (w 0xf6c04e430b9722 0x37bc11f805711a6 0x15340f3800f00b6 0x1344e886e70616))) (q (q (w 0x9745c88dcd0156 0x232415e82bb04d6 0x374e4858de50082 0x1b82685c06f1a15) (w 0x37940b380811ba6 0x2260448ddd0802 0x43a200c1851b99 0x23fa6edc2bd03c6)) (q (w 0x2ec425c4ddd884e 0x37c62f3866c9bcf 0x37ce3a18cbd0581 0x8644888a5f0405) (w 0x2046e284ae94bf 0x65c4d286a29b8b 0x72c1008205042e 0x297c25c83b7057a)))))))) (q (q (q (q (q (q (q (w 0x1e1c39185f09beb 0x1046fa8de69bef 0x1bec38885f09beb 0xab46fb8df51bf3) (w 0x2e526fac04116c2 0x1ec46f38d63155e 0x21b26faccff1bea 0x277c0b38df50922)) (q (w 0x2040a38dc508da 0x1fec4fd869890db 0x36f24fdc7810f66 0xab46fb8a5f0d12) (w 0x37161df84b89b7b 0x36c40208dbd0d26 0x36f602089fb16c2 0xe8a6fac80d0e99))) (q (q (w 0x37ee1b18deb0962 0x1a74151888d1b92 0x12442f18a5f0d56 0x120c1d14dfd9bee) (w 0x1edc34983bf1bff 0x27ec6de8db11bfa 0x51c0b38b611bca 0x2044368041055a)) (q (w 0x27ee0ad86e690db 0x36a62368da90575 0x12446d8c0ab0bc5 0xf642534dbd94da) (w 0x8e42d98dfd8af2 0x38066338a490ab6 0x36a47008dbd0de9 0x51c37489fb0952)))) (q (q (q (w 0x354c2f14da982b6 0x1b746d6888c9aa7 0x319c2118dfc9b5b 0x112a524ca490ab6) (w 0xf8c068844d1772 0xd8c53d828f1bd6 0x1bc15d86f3049e 0xa8c25486eb0082)) (q (w 0x177c1ec893e9773 0x36f62a686290bc6 0x36f43798dfb1771 0x1bac15182d1042e) (w 0x10403784a90df2 0x292611c8a489773 0xb8c3e78a7b0fb5 0x5bc0b682049b7b))) (q (q (w 0x1bd45dc86dc9bf7 0x1b8436a80411b5a 0x56c6d486e913f6 0x224040814710da) (w 0x3244ea81b690db 0xa740e0846d1546 0x12ba4eac8bb01ea 0x2ee648586e905ea)) (q (w 0x22a42778ca10a45 0x2754201844b05ce 0x59c135829d0382 0x255423680f51176) (w 0x2240408bb90952 0x22a643689091216 0x275645480891ba1 0x13be27784030895))))) (q (q (q (q (w 0x47c02281b71546 0x174c14e81c11bba 0x11b407a88bb04d6 0x56c4ea84a912aa) (w 0x22a6436890b1152 0x18024eacb210539 0x64c10240898112 0x35fc38546018396)) (q (w 0x2a8e0208b610d32 0x2ee63558d7f0e39 0x116422e83b910d1 0x1a2434f84b70972) (w 0x2a8c5ed82190d2a 0xcca551c04116c2 0xc0c064803d14a2 0x1cc44a585bb0896))) (q (q (w 0x3d44aa829d04ba 0x263455184910bc2 0x51c5dc82ad1bf2 0x2d840b388a910da) (w 0x16ee02080810112 0x1cc4225830f0749 0x124422685e10536 0x1a4c1df84b90976)) (q (w 0x51c5b085bb0f66 0x3d445480410102 0x8122ddc86d0112 0xaf42fb81cb004a) (w 0x11741dc80cb0152 0x12dc25c814508b2 0x1bc37186ed0dae 0x21b625486ea8e63)))) (q (q (q (w 0x32c2fb8027074d 0x5144e380a90906 0x124c37186ed0dae 0x1bc398886d092a) (w 0xa72398c0410df2 0x1b52436c23f120a 0x2040a389fb0e62 0x16ec0ad80891152)) (q (w 0x22609486908103 0x12ac6d945bb80c6 0x16ee2dd80408e63 0x16ec0948a390ef1) (w 0x16ee01480410e62 0x247a398c081028e 0x94c6ab80e101d2 0x1c0c587871b07d6))) (q (q (w 0x1c4438987090e1e 0x1cc438086fb0e0e 0x12ac040802902ce 0x22a666486de8e63) (w 0x27ee36a89058956 0x1cc6040873102b6 0x35e2528cb611471 0x2d8452887811a42)) (q (w 0xa40a384af08fa 0x12ec00d820294a3 0x28dc38d401b8432 0x1a1c1df801a9547) (w 0x2d8437d87110e16 0x1cc452881470202 0x35aa650c0810082 0x18142094d5781ce)))))) (q (q (q (q (q (w 0x35ae10b821b0e32 0x35fe36e8d570da9 0x32840ad8041028e 0x1cc604080290e62) (w 0x1de43818a970d21 0x4a467c869c952f 0x2bf46d784ab01ce 0x1040a38a970956)) (q (w 0x2a5e04080290e62 0x294438081471b5d 0x1cc40408041152e 0x294609486de8e63) (w 0x2a5e0738b670f35 0x1b540148d570db9 0x51c398815b13f6 0x1c12398c0810082))) (q (q (w 0x2bf63db89fb8252 0x35e43824ca18956 0x32843d983bf00ce 0x1a4c3ca8041028e) (w 0x19e04087310052 0x19c6abc15b0dc1 0x3444ea40678e62 0x51c6d4c1450e63)) (q (w 0x1a4410c870300c6 0x36b6040804100ce 0x2046d6815b0dbd 0x36be0948d2a9b5b) (w 0x7ca6d9c1290d39 0x174c28c851b0a1a 0x1020f9c9090bae 0xbb43994daf9b5e)))) (q (q (q (w 0x23742d38b0f08de 0x8646d94dd19212 0x51c6d78da91bf3 0x12ac6d680670082) (w 0x56c0948da69b5f 0x36a26d7cdad1b5e 0x283c6614dfd96c2 0x85c4b781f308e2)) (q (w 0x51c0b384a11bfa 0x19c6d78041095e 0x1bc6d441f38102 0x1bc3734a0f8dce) (w 0x64c49286f29987 0x3441db829d0c52 0x1b9c37a81451af2 0x85c10d8cc30082))) (q (q (w 0x7cc0ad8925941e 0xa402081471b5e 0x7ce6d680670102 0xf2c6078a030971) (w 0x178c1e985be9407 0x280c38c84130ab6 0x24240a381670d0e 0x56c36a4a0f8e12)) (q (w 0x104a507ca0f181f 0x1284501871918ce 0x51c25781670d0e 0x18120b3c1f3141e) (w 0x59a507c4130472 0x36a20b3c1f3181e 0x1c9c2f841f380c6 0x6ac6014cc38f42))))) (q (q (q (q (w 0x4a46958da89b5b 0xefc6bc4df99bf2 0x38160a38dfc9c07 0x114c703c2c91bd5) (w 0x51c70282190d56 0x19c0b38daf0052 0x802033c0810082 0x1b9c702c06f0566)) (q (w 0x382e2298dea9c13 0x1712706c2c90df2 0x3822707c4d3099e 0x330c033815b1c1a) (w 0x2040148041028e 0x1a1a033cdaf02ce 0x124c36a815b0792 0x114c25d84b70706))) (q (q (w 0x1c7437d87070e22 0xa40a384ab0e1e 0xf2603381670102 0x1a1c22983bf0975) (w 0xf2438581470e3a 0x204014816700ce 0x15da033c067181e 0x4a43db4167837a)) (q (w 0x380c34943c98956 0x1ecc5bb8d57028e 0x1e5401480410792 0x19c382808100ce) (w 0x355e0948cbe80cf 0x12a46d98a5f1609 0x2d6a6d7c4ad16c2 0x2dec0e0844b007a)))) (q (q (q (w 0x255445d85d3053a 0x1042368daf01ea 0x380e22c8df49b5f 0x380a706c1930539) (w 0x271c25c88610712 0x4a440c87cf077e 0x330c6d78d571b66 0x19c04084a9028e)) (q (w 0x12a404088a89aaf 0x355e6ab815b00ce 0x1c4437d81010035 0x104256870b077e) (w 0x12b40a3868716c2 0x303c0338d570082 0x2bf43ca401b9aae 0x19c254801b15fb))) (q (q (w 0x246c149401b8102 0x2ba431582c280cf 0x187e3c3861e8103 0x18ae3fe80e70f09) (w 0x303e0a982a905a1 0x1c8c3be8ae90c46 0x303a6abc0e701ca 0x2ba431182190b7a)) (q (w 0x1df4391862b01ca 0x54c080814501ce 0x1ffc2f94c0f80c6 0x1ce43c18d4b0e72) (w 0x18c0a28c0f0f96 0x2b2c34e4c0f82a6 0x303c34f86890d2a 0x39c0a2804100d2))))))) (q (q (q (q (q (q (w 0x104607869b0d1e 0x54c6d44c0f82a6 0x380e03182191b5f 0xaec3b1824f1aa9) (w 0x355634e83eb0286 0x180614e86010579 0x1aa46aa814501a2 0x303c701869b131a)) (q (w 0x303e25581530082 0x1e3c3c68619096d 0x54c52f461991ae 0x297e1568df700c6) (w 0x1aac22982a31bd5 0x54c52f869b0d1e 0x18c10c8daf14bf 0x246c6d54daf8082))) (q (q (w 0x1a6c34e86ab131a 0x12ac6078a5f1b5e 0x1e0252fc1530082 0x303e5b081531472) (w 0x37946d5c90b05e9 0x297c25787eb181e 0x54c51c4a5f8082 0x297c02086dd00c6)) (q (w 0x297c3748a5f0d0a 0x1a147018040981f 0x32f252fca5f181e 0x1d0a607c2b918de) (w 0x303e4648c0f0156 0x36be17682e709e5 0x2daa6fbc88103fd 0x289c5bf46398c72)))) (q (q (q (w 0x12c40e74e03981e 0x303c2f14e11889a 0xedc6818244981f 0x384e15685f09a07) (w 0x12ac70ac73d101a 0x86c0cb8df69c2f 0x12e40938dce9c33 0x1c8c3c3844f08a2)) (q (w 0x37443c84dcf8efa 0x54c70c8dcf0ec6 0x26042c24dcf80d2 0x15142cf83eb1bee) (w 0x28dc2f185e10f22 0x86c6e784911c32 0x86c6ab8153028a 0x27a4c0c5bd0202))) (q (q (w 0x65c0334d578472 0x386650b85d29b9f 0x19c43c88763089a 0x386e24886748ce3) (w 0x355c4ae86718ce2 0x373c3c783d71b12 0x12ac4c0815300be 0x372a4c0c153028a)) (q (w 0x39c3be87230f0e 0x189416149819302 0x49c0b68d250bce 0x86c03482ad1bee) (w 0x27e44ef8e028587 0xb0c02046259192 0x223431182a88587 0x202154c15315d2))))) (q (q (q (q (w 0xab4692806702da 0x31c2033c04100d2 0x36246658d570ce2 0x19c3c7878b07ae) (w 0x26040a9805f0586 0x54c0a280411c2e 0x1c8c30f82d080cf 0x1e3c1eb89a48103)) (q (w 0x1e2c04082170436 0x4044c0806701ce 0x385c2de81530082 0x1ffc3e58aca80cf) (w 0x1a425587fd0e72 0xb0e02280988103 0x187e54a83d10135 0x15e2040c0810081))) (q (q (w 0x38c56546238156 0x1ffc3e58153028a 0x20425587fd0e72 0x36e2033c0670f06) (w 0x9e2040c8dd08de 0x49c37186ed0dae 0x54c51c8da70082 0x1b7452f801b00ce)) (q (w 0x1ba400d8a5f00ce 0x19e52f801b00ce 0x1f3c40c84530c71 0x9e625582ad0e7a) (w 0x20ac3f380691595 0x12da31cc4530eae 0x9e431c861d8c3a 0x5140a9804100d2)))) (q (q (q (w 0x10da13cc15301ce 0x32c1f685f701be 0x17842cf85c50682 0x12ec24884950926) (w 0x10403483ed896e 0x1df4391878702a6 0xfb231cc4ab0f0a 0x18e41f6c14501ca)) (q (w 0x1df43c288d70f26 0x54c13c87870e46 0xa42033c0670956 0x17c213cc15315b2) (w 0x19c31cc7ff0e72 0x21ec17a4067855a 0xe4c12246718942 0x2a541f4855f0ab2))) (q (q (w 0x1b9a39cc8dd08e2 0x19c257801b0ce2 0x19c46f286e68ce3 0x482033c067095e) (w 0x242402280f10c3e 0x19ca30fc0790012 0x18b40b5873f0552 0x16fa154c0690506)) (q (w 0x75c09c824507aa 0x12ac02082a9001e 0x1d0a154c05f057a 0xaa41eb8d891aae) (w 0x97448485bd00be 0x10408088cf0576 0x187c15e81cb02a6 0x340c43042a99216)))))) (q (q (q (q (q (w 0x86c2b18e110bc6 0xaea30fc4910082 0x19260a984b70c92 0x54c6d4805f0c3d) (w 0x187e32480410436 0x19d47008d8919ad 0x187c32484910dea 0x1ba448484ab0036)) (q (w 0x19c52f801b0552 0x1e40d98b988553 0x1d8a30fc04501e2 0x191c22983ed0286) (w 0x1cfc32f862d02d6 0xf5c04d43ed8cfe 0x230a324c0751bb6 0x9ac134864907da))) (q (q (w 0x100415d804d13a2 0x12ac0a986671b9a 0x19260ec853e87db 0x48408c842111fd) (w 0x6c15483ec8ce3 0xbd2154c06714be 0x1b9c6f282bb04d2 0x19e03382a9095e)) (q (w 0xe5c2578da11bc9 0x54c5ed42a980ce 0xe5c6d542f580de 0xe5c25782a91bca) (w 0x19d460742a980ce 0x54c69e86dc87db 0x4467147838082 0x1e0c37447fd800e)))) (q (q (q (w 0x1d0a3c1c2a900ce 0xbc33848cf84fa 0x19c60788a2b053a 0x2e2c00a82191b51) (w 0x3c6dd48ff82a6 0x8644b780150a36 0x242c02082f5042e 0x242c47f42f59212)) (q (w 0x23fc17a8c7291ff 0x54c0208d0b00de 0x1e0c33880671212 0x377a17ac01b0552) (w 0x153463981e7001e 0xaf4067895b0156 0x1046858909072e 0xe5c25782f502a6))) (q (q (w 0x3142067c78300ce 0x79c02d8def0922 0xaf45c8830b0a9a 0x9ac338890b072e) (w 0x104685825d0802 0x33c1cb8dd302a6 0x19c1cb84af0036 0xaa437487830552)) (q (w 0x34665865c80cf 0x33e003801118e2 0x2a540278c210ba5 0x4a439442a99852) (w 0x2f9a185c73f05eb 0x4e425285bf152a 0x1782200c18d0182 0xaa62da82a9094a))))) (q (q (q (q (w 0x48404d803301fd 0x12942df8a95009e 0x24007830a8ce3 0x16fc1ea86708617) (w 0x4cc09c80c10616 0xc2a338c4ab031a 0x28e458b430b8026 0x1e0e014824500be)) (q (w 0x11c447fc5bf0269 0x304008804d0246 0x2a5430d47838f06 0x256e1ea83d1061a) (w 0x44006800719c1 0x256c3c18d890bde 0x19c4255830b0552 0x203a2ddc1530b76))) (q (q (w 0x12ac2dd87a30252 0x16ec05684ae8b77 0x175a2ddc0670036 0x19c654a830d0a32) (w 0x14428f874313d1 0x126c3b547839212 0x27a414a81208937 0x16cc186805106ae)) (q (w 0x242454a85d70ba6 0x25be2528a9e92b7 0x25bc6e8895b1805 0x2aa24c0c18b030a) (w 0x277c2eb85d30f06 0x300a3c1c909152a 0x297e2eb88dd0382 0x300c006800702e9)))) (q (q (q (w 0x2aa648488dd14be 0x3072565c7431b21 0xa6c14e82770382 0x2aa45658135021a) (w 0x462086c4a51212 0x3b4008829d037e 0x1294612810d0182 0x242418589810f06)) (q (w 0x21ec086430b8956 0x300a43dc4a5021b 0x6144b7895b161e 0x37f24c0c9090316) (w 0x2aa60a986990432 0x1e0c55482a90219 0x12bc3e484a11302 0x19c020801b0616))) (q (q (w 0x323a086c5bb1212 0x309443d42a982f2 0x12844c087830617 0xbac174848e90f7) (w 0xe5c25784a110f6 0x19c00d85bb021a 0x35fc0338905021b 0x19c01481530082)) (q (w 0x249436f45bb821a 0x10408685bb120a 0x436033802902a6 0x3494406873d04a1) (w 0x7ec0fc81291a92 0x39c0a9814500d2 0x54c54b877883f3 0x9e6151827884a3))))))))) (q (q (q (q (q (q (q (q (w 0x16ee3bc87ad01ce 0x24e443dc1291031 0x16ec58281f902a6 0x7e601480410956) (w 0x54c5b382790ff5 0x18622ddc0e704f3 0x54c25d83bd1136 0x381a30cc06f11ae)) (q (w 0x1e0430c892582a6 0x9442dd88d70f26 0x7e6014804103f2 0xf32128c4ab10f5) (w 0x371a1e6c6330c96 0x1c9c48f45bb82a6 0x37c07287a10f2e 0x12ac3cf84530b76))) (q (q (w 0x102455c45bb8f5a 0xf1c2fc8df50c82 0x12dc25d887f0706 0x1cf4406845302a6) (w 0xa0c0a981a10f9e 0x6863e7873d101a 0x19140e683650a61 0x178c2a686071026)) (q (w 0x12ec24883830b42 0x1cf44068153096e 0x1041cb81a1102a 0x125a0d0c4ab08a6) (w 0x1714208860d0c7e 0x13f425b84bb0706 0x85c10d881519de 0x37e4406873d0342)))) (q (q (q (w 0x114c0a980410956 0xa42dd82510252 0x686033810d03f2 0x2b602080ad1c11) (w 0x354c6e0892d0339 0x20b43f381530be6 0x85c3f487571056 0x2b4020821b107e)) (q (w 0x3562056ccc30ff6 0x36a439a87c700d2 0x1fbc39a81530be6 0x1a60208e050082) (w 0x2b403484531249 0x7e40d084af1986 0x6c0338029021a 0x1fbc39a85f080cf))) (q (q (w 0x19c15684ad00d3 0x4360378882815b 0xab44b941a18082 0x37407184a90f9e) (w 0x12a40a98785028a 0x7e6020806f00ce 0x32f445984011745 0x1bd44ef89f911ea)) (q (w 0x94667f88451062 0x2ac28d89df019d 0x33e67f85790af6 0x942200cdff0971) (w 0x3aa067c217019e 0x9406781970efa 0x72c102819302da 0x10ac08082bd0576))))) (q (q (q (q (w 0x10041db80d108da 0x1bc0a98145024e 0x6840fc80410436 0x2b600d8067015a) (w 0x9ac21384ef036d 0x48408e81c1005e 0xa6c48588bb0ba6 0x11b405680f5053a)) (q (w 0x2b603384a90036 0x183413c80e315d1 0x1d5c41587e7019f 0x19c25684a91032) (w 0x3ae05687930082 0x436256810d0ff5 0x21b42bc80ab18e5 0x54c20083b70576))) (q (q (w 0x85c07a8819105a 0x2ee4086821b107e 0x12b43fd806f0952 0x10403380eb02a6) (w 0x16f406740ad815a 0x33e3f787350f8e 0x3ae14e81931bed 0x3534524410d81ea)) (q (w 0x6845588c888343 0x1f240a98deb089a 0x85c06787810fe2 0x86434c821b0fee) (w 0x1e0407a810d0592 0x12a42568cbf019e 0x19c2548e14819f 0x1c8c3c38e12821b)))) (q (q (q (w 0x54c16882a30343 0x171c26985f083f3 0x19943ef8d4a84a3 0x94427e85070af6) (w 0x72c1028dfb032e 0x271c20082bd076e 0x16f4156815304f2 0x86c16484ad00de)) (q (w 0x33c08681f9042e 0x2b400d804100ce 0x1bc300410d8342 0x7e641385f08343) (w 0x43402080f50341 0x10400d80ad019e 0x38c6b040ad80ce 0xbc5ad844a819f))) (q (q (w 0xa740908b7b0382 0x11b445d89550ba6 0x9844aa410d81ea 0x946063811c8343) (w 0x54c2f982b30339 0x12a43e7873d101a 0x676254879f197e 0x2b40ce81291985)) (q (w 0x220a033c04100ce 0xf6442f40ad859a 0x9e625e8ba4833b 0x3d4558819d10d9) (w 0x15541ba8540833b 0x12a4256896f03b2 0x125e255870e8567 0x38451644ef8e16)))))) (q (q (q (q (q (w 0xae4127829301d2 0x79a283c1ff0396 0x2ac5e18d5f001a 0x23246f085a7140e) (w 0x9d40028b9a8b43 0xaec15e85a10996 0x1c2424b88c91bc2 0x65c38a81930e1e)) (q (w 0x16ee6f286d48b43 0x1c1c38685070b42 0x4622d0c70f0e22 0x1ce413a80b50172) (w 0x16845138b8d009a 0x2d842dd8de10576 0x232437f87090e1e 0x15b213ac05f092e))) (q (q (w 0x6c13a45a1877a 0x376415c427580ce 0x281c1ae85550a6e 0x2acc6eb89de8c03) (w 0x1c0413a88828c1b 0x121a13ac0670dfe 0x12442b4858b0a56 0x10ec1f687190516)) (q (w 0xc3c27e85150a1a 0x132c1f584fb09ea 0xfb60c987170e36 0x281427e85690e31) (w 0x15141ca8a950b9e 0xfb42d38a07146e 0x232428381970e2a 0xfb638887070e12)))) (q (q (q (w 0x14542268d9b09f1 0x64c0cb87150c4a 0x72c0ec81ff197a 0x1804306871b057a) (w 0x1c2423e88c907da 0xc841ac41d98e1a 0x13f41ea804f167a 0x17842e587150b7e)) (q (w 0x141c2cf8193032e 0x1c1c38488c90b92 0x306436a82a30e22 0x1c7422982a305a2) (w 0x11f438684af03b2 0x1c0413a80670dfe 0x263c53d41d980ce 0x28dc2a284910a5a))) (q (q (w 0x9d61b185a7140e 0x281c2a98a950ba5 0x76438143218b4e 0xe542f041d980ce) (w 0x2a542c4859f0bbe 0x2324387886507d6 0xaec135871b049e 0x358c20943ed8e12)) (q (w 0xfb423e84ef16ea 0xfb6384870d1192 0x3ae3b180d101d5 0x1c6c07585bb0e1d) (w 0xfb438e8453131a 0x3b432c40eb8e1a 0x9ac0f1829b01e2 0x2b745c843ed9116))))) (q (q (q (q (w 0x19c07586fe8a0f 0x3ae03381d90e06 0x2e345ef81ed013d 0x2d8438a89f9138a) (w 0x7fc100819700be 0x277c26582bd0396 0x1c4c384846d04ea 0x1c5c256870b0e02)) (q (w 0x29620ecc4a90e1e 0x213ac4910966 0x29ec05880ad00da 0x1c74151893904ea) (w 0x1c1c37d870303b2 0x12a438787170e02 0x7fa056c4ad0e16 0x21f20ecc8a5122e))) (q (q (w 0x189415e87150396 0x2295c70108da 0xaec127828f0152 0x1bec38181d9032a) (w 0x14ac38e82a30e0e 0x63818701015a 0x6fc4ad896f1719 0x2554090829d1bba)) (q (w 0x11b44ef85d3023a 0x2612056c0f50e12 0x310a0cac88b189a 0x23f463687151382) (w 0x279c296825d0e32 0x132c28385450536 0x2b438b8713032a 0x1c3c381871706c6)))) (q (q (q (w 0x3d4256870b0952 0x15344f38718832b 0xfb405685070a8a 0x1c0c3858001032a) (w 0x19c37f80eb095a 0x2d6425a40018036 0x2b66f582750b96 0x1c74075c2a308a6)) (q (w 0x86c38c82171ad6 0x1bfc00087010e1a 0x114c2e5419580ce 0xc5427441d98546) (w 0x3c009865c87db 0x15341a880428a0f 0xaf2295c12d0c52 0x274402686591226))) (q (q (w 0x1c4c15d826918e6 0x1c0c38c86870c0a 0x65410c821b042e 0x400d80670dfe) (w 0xe9c13c8714832b 0x7dc0fd81970a66 0xd8c127828d0326 0xa8c29587170576)) (q (w 0x85c3808d6b0e3a 0x86c38c87130e12 0x12a438784ad0e16 0x6743028c8883ef) (w 0x1c6434381f701ea 0x65438187090e26 0x410b821b0432 0x600d80670dfe))))))) (q (q (q (q (q (q (w 0x6563c082a30ff5 0x11f438c85a109dd 0x13f41298dbf0ce2 0x175c38d859f0b66) (w 0x1c2454a8b0f0ba6 0x1c044b7819d8e26 0x2d1427741f79ad6 0x178c2cf854513ce)) (q (w 0x67438d84a50bc2 0x35ac3898709161e 0x1c040fb84130e32 0xf9455c419d8daa) (w 0x17cc2fc86310196 0xf1c1e181f789fe 0x13bc13a84b503b2 0x7ee151845305a2))) (q (q (w 0x12bc13ac4a114b1 0x1c1c37d81fb072e 0x7ee22982a30e22 0x12f42708a6f0e29) (w 0x1c5c0e68bed03fe 0x177c27e85450a9a 0x2b42cf823f03b2 0x114c38082a30b92)) (q (w 0xb4460c81fb0e32 0x1c620fdc7010546 0x7ec10b821b01d6 0x1c7438082ad0052) (w 0x19c37f819d0daa 0x3ae00082ad0052 0x19ca0cec1cd18bd 0x7ee00680070022)))) (q (q (q (w 0x9e612983eb0b15 0x203439e87cf10d1 0x208c3ef886887cb 0xedc4b4452b8e9e) (w 0x12dc25a82cf0b77 0x12941854601842e 0x1b5438489810f06 0x7dc2e5430b855a)) (q (w 0x12d416583c70786 0x17120fbc453096e 0x124c2f0859f10f2 0x114c0fb8491092a) (w 0x1836027809a83ef 0xa0412f85bf0bf6 0x167c5f285e1018e 0xb2c1db85c9015a))) (q (q (w 0x1c2425b84b51832 0x14c22fdc6d50e26 0x153438b81cd0906 0x17ec24885e30a8a) (w 0xe5c24b81f70e32 0x114c38887070df6 0x14c41cd84ba83ef 0x1c5c16581cd113a)) (q (w 0x167c2a2854d0b92 0x128438c85e10bc6 0x7dc38584af1836 0xc2c38e8453055a) (w 0x26a42e241f78daa 0x178425d859f076e 0x18040568491059e 0x7dc10b821b0e32))))) (q (q (q (q (w 0x1bfc185871d08a6 0xab4014801b00ce 0x165a056c0eb0002 0x129a075c5950c16) (w 0x178c32784230b7e 0x168c38b41f78bbe 0x23a40fb85450a9a 0x86c10c87190d0e)) (q (w 0x1c3c3898709042e 0x1c7422c85c483ef 0x13843288a0707e6 0x1c542fb88fd097e) (w 0x16fc53d866b0162 0x178c25e859f0922 0x151429981930bbe 0x168c1b181ff00da))) (q (q (w 0xab438b81cd113a 0x1c4c38386fb0e12 0x353411c8a0a80db 0x1c4c38484130a9a) (w 0x161c25e808683ff 0x177c2f1859f094a 0x7fc38c89e70a8a 0x1c04190871b04a6)) (q (w 0x1c4c38482ad021a 0x43625484ad0e16 0xf6c5f285af1485 0x178c50585bf0c9e) (w 0x1c4c384854d0bbe 0x13c611896683ff 0x178c38a85bf0062 0x113460c84ff0bbe)))) (q (q (q (w 0x306c450856d0a8a 0x7fc38c83bd13ce 0x1b54036810d0e3a 0x1c2421582ad03ee) (w 0x1c2c254870f0e26 0x19c37f80ad095a 0x2a2a000c0010036 0x6e176800f05d2)) (q (w 0x14b40e585451111 0xc625e84cb0a66 0x5f2033c12b0be9 0x6000872b0f72) (w 0x27ca036ca75010d 0xc32056c30d0aa6 0xf8c247410d8a3e 0x121448d858a82fb))) (q (q (w 0x7fe4e18b4883ef 0x1e52185c1931749 0x163c2e843218252 0xfce50384c88737) (w 0x1c12036c65b00d9 0x4a45c644858642 0x7b465e44e18bde 0x220a300c1c50bf7)) (q (w 0xb5410b816116c2 0x2d8c38a460b85a6 0x35e437346198e16 0x5845b08bb10c32) (w 0x1bd230cc14702ba 0x33ac3d34625934e 0x39c5608b668c67 0x204c254801f0e2e)))))) (q (q (q (q (q (w 0x18fe3c687f50c66 0x1c2a320c95f0b45 0x2d8444d46458252 0xb541698161042e) (w 0x431f89a70dbe 0x301425d463f8082 0x1a1c38e84a9077e 0x2325c70b0e1e)) (q (w 0x182e31f80410c16 0x12ec6908a390c95 0x12a400f86f908a6 0x1eb231fcb610dd6) (w 0x192e3d287a918f6 0x1a1232dc2d50001 0x62c5e1467182a2 0x8f411b8df28dff))) (q (q (w 0x87610e87188e73 0x112a3c1c7431a81 0x445654845889a 0xb4c00048658322) (w 0x1046d4889c90f3 0x16bc20b85e090fb 0x21e410b887c882f 0x2d840a389a70de6)) (q (w 0x10430582d502c2 0x62c123487d8002 0x5844f8487f830e 0x19c633886d49107) (w 0x1c0a44dcced0f55 0x1ce244ec79b00de 0x182c16988c90cce 0x329a452c87d0002)))) (q (q (q (w 0x23240788b2b1716 0x3262474c90b0576 0xb4c15d88e904d6 0x19cc2078c9891d3) (w 0xbac00787c91332 0x242c07888e905da 0x31ca207c2d3042e 0xa740de88e99ae6)) (q (w 0x58443f840f0536 0x182c16988c905aa 0x103e452887d0002 0x258400181b51339) (w 0x16bc2a084c903ca 0x177c638848b11a6 0xb4c11e82370bc6 0x153403684d50036))) (q (q (w 0xe346cf85408c17 0x177c63885b9094e 0x85c11e82370bc6 0x1534036860b05a6) (w 0x5740b0804116c2 0x16e6000840f0cb6 0x1b7c305ccc90da9 0x27e42aa824690fb)) (q (w 0x12ec248844d0bc6 0x11f430c863f0972 0x10420784af003e 0x5845d8815d028e) (w 0x12a443e46198002 0x40ae86190c7f 0x16e632d85b910f2 0x24fa30cc4530df1))))) (q (q (q (q (w 0x2dfa32dc5df071a 0x15342ef88c9142e 0x16e4169823d046e 0x32f243cc001081e) (w 0x22966388b111876 0xb4c0b08a27048d 0x16e4000840f05aa 0x24bc37a45b990f2)) (q (w 0xb540a389a71762 0x262a48bc2d3042e 0x1c74343870d08a6 0x245a492c4a90e32) (w 0x443c85b91396 0x28ac07681748b73 0x177a43cc29b0532 0x8dc2a68309119e))) (q (q (w 0x195432d85e2922f 0x255448b824703e2 0x5844d3840f095e 0x42dc82d305aa) (w 0x15040fe82988cb7 0x177c638848b04fa 0x1042a6806d0bc6 0x2d841698237042e)) (q (w 0x103c2dc82d502c2 0x1b632d80410002 0x7f60f8863b0ca9 0x58432d806d048e) (w 0x420782d505a6 0x103e4648c7280db 0x196e174837302fd 0x245e07a8b570539)))) (q (q (q (w 0x2492496cd7b100d 0x262a492cb61028a 0x24943468773121e 0x34408885d7095e) (w 0x8f40e281bd053a 0x245c16a82d3028e 0x42dc806d1396 0x1bc425f8bec80db)) (q (w 0x29bc31986df19da 0x15c42d784cb19d2 0x335c2f185e10a8a 0x1be422984b70922) (w 0x85c256801f0082 0x16e633884ab0612 0x16e2346c87b0f59 0xb4c1208237134e))) (q (q (w 0x16e60368001057e 0x178c2488c4b0971 0x51c0b0824703e2 0x416986f505aa) (w 0x16e62dc8001134e 0x13241b48ac31a7d 0x2dfc4d385af094e 0x18a445a8237189e)) (q (w 0x177c21184db079e 0x6c255854d0bc6 0x6e000806d0b72 0x24fa1e7c9a70001) (w 0x19542f185df06d2 0xb4c0b0824703e2 0x6c1e784ab05aa 0x6e000806d0b72)))))))) (q (q (q (q (q (q (w 0xb4c25b82410ce1 0x1be42f084530922 0xb4c39c82bb04fa 0x6c4d382bf1192) (w 0x1b425686e90002 0x91a1e7c001134e 0xb5416981611712 0x6e1e780010036)) (q (w 0xf3e0c585af1785 0x1b541e58d5b0d1d 0x1bd42dcc6710976 0x12b42eb844d0dd2) (w 0x18642dc4739934e 0x1ce437480410dea 0x12b4169823d038a 0x6c4e589a70082))) (q (q (w 0x1b5200dc06d0002 0x339c6d445b9934e 0x220c3388041042e 0x6c2dc89a705a6) (w 0x369434346198002 0x355404447398e32 0x1bdc6d48d2b00c6 0x12da040c0810e72)) (q (w 0x149c44588a90496 0xb4c10b808112ce 0x124416a8161028e 0x177c21184a70602) (w 0x21fc36d89a70bc6 0xb4c12381f103da 0x269c16a81610c32 0x400d806d0956)))) (q (q (q (w 0x44d384ad0dd2 0x44414e408180da 0xb540e281bd0bae 0x26346ed408985a6) (w 0x224482890b0cfa 0x27440c281870b72 0x400d8081134e 0x1782000c06d0c32)) (q (w 0x1b62da801b9b0a 0x20636781570f81 0x2260a9814d0d75 0x1b14123c1290d71) (w 0x54c0ab86ae8847 0x19f609486ae8c33 0x371a36dc94313f1 0x1ed439cc45501b2))) (q (q (w 0x1edc38286bb0112 0x12b425581f50002 0x1ce469581448ee7 0x222c67c869a9117) (w 0x7cc34d488b895a 0x85c256888b01b2 0x222c0f986829117 0xb4c16a821702be)) (q (w 0x1e0a0f9c1f50002 0x1cfa3c1c01118e2 0x222e008800d000e 0x1c3422a898b0e31) (w 0x7d400086af095a 0x105c60449058d0e 0x12b4562890505a6 0x290414d441783e6))))) (q (q (q (q (w 0x10dc2f080d10b3e 0x1c6c1f584b70922 0x1c343578455082e 0x7d400081f30e1e) (w 0x7ce56084ad0956 0x6ac28a8c1d1805 0x8d40368864882f 0xb4c16a81630476)) (q (w 0x108c39c86ea80db 0x31fc0b142358dd2 0x8d4482c2d305aa 0x12b40fa80010612) (w 0x7cc36a84ab03e6 0x1b540a686ac846b 0x40f98235122f 0x9040b141f383ea))) (q (q (w 0x219211ac2d505a6 0x20940fd49259192 0x7ce0f9877283f7 0x1dce3568d930dcd) (w 0x1dcc3f58c1b100d 0x265c11a82d3042e 0x20c23b9c1f50002 0x3054036493f862a)) (q (w 0x1b60fa80010ee6 0x1dce36084610ff5 0x448284a91151 0x1b4254830903ea) (w 0x7d400089170daa 0x24160af8aee80db 0x20524a1cdb30d21 0x222a4adc7a90252)))) (q (q (q (w 0x8dc49a488b901e 0x24164b789050ab6 0x299a49ac4610f59 0x241648281f11762) (w 0xefc35584610d05 0x259e25b84b90ee6 0xb4c0af82171bf9 0x1fb24b4c06d05aa)) (q (w 0x26063cd89738252 0x21924b4cac112d1 0xb540af8713120a 0x11844c5490585a6) (w 0xa7422085d70e3a 0x263c608898a931f 0x1c6448281bd038a 0xb4c00086af1812))) (q (q (w 0x241616a815f0d0e 0xafc38e84610975 0x1a1c1df890510fe 0x1b416a82d302be) (w 0x1c2c0fa80010d5e 0x1eda036cac112d2 0x22043ca487f8642 0x1edc0c98129040a)) (q (w 0x1ed406884a9053a 0x1aec3d98d93028a 0x1b4382808916ee 0x1b60fa800103e6) (w 0x1ff20f9c30f09f1 0x7bc53c46a18d42 0x12b439d47fd95c6 0x24d435c49059982)))))) (q (q (q (q (w 0x25a665f87ea926b 0x263e4cb84a91765 0xb624cec3790645 0x214a4d4c23b02be) (w 0x12dc25c8773077a 0x5440aa86ae9383 0x1a1c0a68682938b 0x109406649c5938a)) (q (w 0x11e2212c1330272 0x218c1e383830822 0x11e625d84b709fe 0x1e9a4f3c18b18d9) (w 0x26124f9c8130252 0x289c6384a058066 0x51403189429417 0x3dc07c817a9287))) (q (q (w 0x1fe41df86a8944f 0x1e6c32287ec945b 0x290e05a81369483 0x13ca524c1871b59) (w 0x4a44084a6789ae 0x29e6464874294eb 0x340c8800718e9 0x2aa64a68276952f)) (q (w 0x51403789731139 0x25ce56a8bc2913b 0x172a558c5a71421 0x9f413b4ab389fe) (w 0xa740de8c729587 0x2b2e46482d30536 0x262256ac2c700d9 0x4ca221c03b0886)))) (q (q (w 0x266a4c4c8ed04f6 0x30fc601499b81da 0x71427a4ad993d2 0x4445654ae98356) (w 0x201a577c2d50bae 0x1e72587c6cf08aa 0x1b9a58bc6b908aa 0x33d259ec6f514fe)) (w 0xb5782da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,136905573974168),(14,79792018896319547550343182),(15,117660227911766),(20,117660630597718),(24,1053967119924682826),(32,1425454),(33,1062974870412394690),(40,136904701452441),(51,14942272563558670942214),(52,13825065018),(54,12281446447),(56,193138595101796551330933891078),(64,1080969473886650401),(66,113261375783055),(67,8707921672962785788108),(68,105563317084191),(71,1121528814205984944),(74,62129655578703),(85,15906332845),(86,71032804635587153480974530),(91,136905507037415),(95,801723206977347667),(101,15052993570294320398402),(103,30225580726326075895046167),(117,9003105606937009897652),(129,1085496717980950733),(134,75264229480686291741327529),(135,9150675063626861543596),(150,132506923630768),(160,156547503143886888008750128474345328361503),(179,1085497268139008167),(181,80273610948643),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(190,120960977551443),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(202,9150512902143969075257),(204,517972787932512298),(206,3948044634570407501871),(207,1324114368627269638),(208,1094492919233421465),(218,819750800968704134),(219,1035923583082487942),(220,1035927981128999046),(221,1035927981531652230),(231,1121515062055010352),(236,544992735355478071),(237,127557845319710),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(249,127558852329543),(251,842236358814294091),(252,133048557846562),(253,1080962878159519856),(254,129207314555053),(255,601709891823448838970495361158),(270,1080943078694838302),(272,4132521059414798778384),(282,132504104435864),(289,963849490866233359),(290,594274090083935937877033230478),(291,837753099681783832),(292,1080969475564880016),(293,127549322223646),(296,7969808679346547925142),(299,1089973376687439911),(300,19949416089176351397003270),(301,513446645296685062),(305,12550840467),(307,9003074067446503940253),(312,837769598330101906),(313,1089973376620331187),(314,986374638177812536),(315,1089973376486105234),(316,4243192539750297198647),(340,873798942822842502),(343,91813180735535),(345,8670938091379322232970),(346,136905506881717),(347,102816619511955),(351,16712081601),(353,6493974574008512921735),(354,14362878038),(375,252569994332908253892697456674),(378,6862846396840844943391),(380,14831714336),(388,15369715868),(389,127008760193063),(392,47834058006550),(398,12027736546106405347334),(399,32947139744653367101161538),(400,864793389143949343),(401,7674777890850203615367),(404,35737819283481),(408,963883583378350214),(409,1035941177416278150),(410,569515289851756770775348134022),(414,1094498968963309715),(418,1121528812863324190),(423,16711819465),(430,136905507037410),(434,1486237360290627659),(435,4464621020978478514208),(438,1121528814205477009),(442,981897982156300426),(443,1053955576194228362),(444,1053962173263995018),(460,20106865611006487074551378498111995970),(461,1121529913449144499),(484,932350680277409823),(486,2271877489007275099306782794203152),(487,133606770819253),(489,1121528814205788361),(495,131955422773392),(496,130303873360038),(498,981834202427785288),(500,75264598451605360051028162),(502,463924643528040486),(505,136905037234403),(506,12470512453668838203410),(511,981902380739747986),(512,409871551857688590),(513,1089990970819895442),(514,58830449516621),(517,1675405039797813298),(519,842273747646120104),(521,136905372303390),(522,981904030141407378),(523,9187518982488143069353),(529,981886983548952600),(530,810735904394248338),(532,133605831139541),(545,119310837670039),(563,129207784661197),(569,136354006221005),(571,136354006220952),(572,299615948062349129858532524064),(578,105565599260736),(587,13892272158),(589,986405427121201305),(591,8412710713539151020189),(608,194620672491619),(609,194621209362531),(611,8966153550553756844200),(612,16242229475),(613,16242262243),(623,4427691511732970782754),(624,837768498281513051),(631,6040436766),(641,36573880323514957749043234),(642,1121529913986039985),(643,126456924520550),(644,1621361843598311496),(645,891353100192596835057327996998),(656,1117024664621465800),(657,1080992019110232232),(658,1117020816129196200),(659,1117024664621220008),(661,1080925488857841736),(666,129207851778251),(676,16376537323),(677,200118633341004),(683,1058458625931321514),(686,616566985757421333402327842989),(688,1080994218401956012),(704,130307900137659),(717,1121528264047108264),(720,62129386938416),(721,3984978655114472939567),(722,204517216788564),(728,544997684231815238),(732,12953264158),(733,8892123343588780810296),(735,1026942224498704541),(748,16308986037),(754,517972787932479526),(755,1751936541212688390),(756,8633913992245169733770),(757,1769950939722170374),(758,977398780709626007),(759,837768498281513018),(760,6711361570),(761,26039058466),(762,1823994135250616326),(763,1842008533760098310),(764,27448344610),(765,1026919682966642856),(766,3350793),(767,106114617442449),(768,1049464069583937707),(770,132502963724318),(771,26643038242),(772,2434136767347830231678982132613144),(773,14631010363),(774,7674750846159474008206),(775,12550791341),(776,72846193342493847952310448),(777,990880438909304976),(778,3285287),(780,10201079841),(781,16711876821),(782,3357703786014794055711),(783,8523328107792261324935),(785,1085481871956377773),(786,131954348597360),(787,1058448728514674830),(788,132506923434160),(789,8043744286519219970071),(790,80273610948675),(791,247613398103517356855681761286),(792,3187015),(793,128655343566939),(794,3285323),(795,14942313105852063088706),(796,14362001466),(797,15839486155),(799,14429929628),(800,8117049327625412501551),(801,17614299407965097948433072918719152194),(802,113255805206587),(803,80273610948709),(804,1062978719843836077),(805,74962256289192566078259256),(806,282280555275775397087943393298),(807,132506990485680),(810,129206173704365),(811,66526695325752),(812,80273610948638),(813,8670956114573656211590),(814,1035908187906162790),(815,1089951383434608754),(819,12550856885),(821,127008761258150),(824,10470162465),(825,1080944184179867760),(826,16711909557),(827,51132592922694),(829,8929061901823508865193),(830,83568991100952),(831,1116972981198831736),(832,1053922586415644778),(837,125903880405126),(838,1117012566838542367),(848,810742502202146832),(857,684627416971264024),(858,16711065705),(876,15705358563),(877,9187523510829668032681),(882,1117024664621293736),(894,136355079839911),(895,134156526633141),(911,36573695811042073542934562),(912,1012659133566734209357168435218),(914,819735405792378934),(916,837749804301860922),(918,864771402066083904),(919,130307833077937),(920,824185123242172430),(921,9003105606939157643476),(923,927821796849270862),(924,409875396994261017),(925,963869287847886934),(927,981864992377716826),(929,1026919683100868776),(930,1085489020191482032),(932,16175038669),(934,30226576990133590396829762),(936,1080994218401956027),(938,74962293182703809416765640),(940,133605831188693),(942,9187577559523492823249),(945,517963990832963606),(949,990909026748571801),(950,517963990832963654),(951,1094481374629412998),(952,4243161012903637934105),(953,1117005967486820430),(955,9187564037178396377293),(961,73450656238788712510881960),(1001,133605831123122),(1002,132506990739537),(1022,1094503917571096749),(1038,1035926881885814886),(1049,8929260079443331440723),(1057,200118431989836),(1058,968389381894357081),(1059,62127709175878),(1060,6980165699),(1061,1026942225639678146),(1062,126458468450406),(1063,1117019161626460249),(1064,8486186887577791701081),(1065,1117024659184681049),(1066,136351925076059),(1067,136354073100408),(1068,783720353071489158),(1069,1117012018828288152),(1070,1094503917638443206),(1071,8412692696941886718105),(1072,48383880863775),(1073,544999334170386520),(1074,1026921332435419304),(1075,131951059673118),(1076,3689727158896883679266),(1077,3689767699539867222050),(1078,8892267492867153510545),(1079,131956025983035),(1080,131956026589296),(1081,15839617219),(1082,74962256293719262832951494),(1083,8412670175645416308881),(1084,873798944970449034),(1085,1117012562408857631),(1086,14631256220),(1087,981890284365807647),(1088,1531947),(1089,132504104411281),(1090,100617059246215),(1091,8966203116540420317386),(1092,1094504467058352298),(1093,981883686357368922),(1094,508942495779250208),(1095,16308986003),(1096,1058439924568932382),(1097,12282380311),(1098,6752310054181652938822),(1099,136347495653435),(1100,136354072559675),(1101,133053390143579),(1102,65894058065251029718654998),(1103,4464621021529240969264),(1104,4464621016580431937568),(1105,8965991420966902775942),(1106,71032435610616092207415434),(1107,123615875086320927827550222),(1108,119859250954271),(1109,14831779872),(1110,1085496714558021771),(1111,247715573772001294),(1112,30238650343438),(1113,16375980203),(1114,132506923630800),(1115,91816201084998),(1116,559606930624056423382736355374),(1117,136904768675993),(1118,136905506832562),(1119,132506923581642),(1120,1121530463808848073),(1121,963850593868234838),(1122,120959232483488),(1123,1040432131049119914),(1124,229),(1125,1876188),(1126,792729753295634571),(1127,1103507265045233832),(1128,1040432131183337622),(1129,1026942225773822146),(1130,136345415245854),(1131,1117010367546597430),(1132,136905573982361),(1133,14315123807345938333762),(1134,16712098008),(1135,1058448728581857446),(1136,16174817455),(1137,136905506963634),(1138,1094504467595583658),(1139,136905507012824),(1140,8412584595156257628328),(1141,1085494517078286505),(1142,1089970077414260850),(1143,1044962120432017583),(1144,1040432130981970062),(1145,842269348726947979),(1146,15503745190),(1147,12550791307),(1148,783706608773414958),(1149,1053905541636317214),(1150,1089999759597133854),(1151,8412616124200396234900),(1152,16309330130),(1153,842269899086766219),(1154,810742502201671758),(1155,74962293209726508034556072),(1156,2040037),(1157,102816619372691),(1158,132505715417264),(1159,1117010367009726510),(1160,292764765259038737),(1161,6494024117452704669832),(1162,12550856851),(1163,10470228001),(1164,8929287095548503801968),(1165,1531955),(1166,601675432936124829964601581606),(1167,450396248902615046),(1168,544998782736703544),(1169,66528238567449),(1170,100617394946216),(1171,12550594707),(1172,1116998270905163831),(1173,16174817449),(1174,1117024663345430617),(1175,62127776071712),(1176,8892389114799325806786),(1177,66528238559257),(1178,1116994972370542650),(1179,129207784038539),(1180,544971292731113504),(1181,121510733398094),(1182,132506923581610),(1183,8855473044873370263623),(1184,1802357),(1185,65893320006336896987029526),(1186,864757652734271518),(1187,1116999922856960055),(1188,517967838720778295),(1189,1117027414004408500),(1190,14765433011),(1191,958557),(1192,8486322025257252274310),(1193,3210089283434741751825),(1194,118209782366361),(1195,1099003668102447298),(1196,14765695187),(1197,1080983769819512863),(1198,819754099772031030),(1199,1802349),(1200,1085497268072218825),(1201,463901551636135983),(1202,132505110683753),(1203,9150512885655724064800),(1204,113255738163278),(1205,16711909589),(1206,130304007086160),(1207,13758734493),(1208,70730646769417284110114830),(1209,134156526633137),(1210,8412710712439907877058),(1211,8855301946026721869968),(1212,74962293209726508034818248),(1213,1103501219409182857),(1214,16711876713),(1215,1058442130840731787),(1216,981897980947316767),(1217,1765467132109578246),(1218,1094477526070509718),(1219,1085497268072095913),(1220,73146616795774958712365170),(1221,62128312811537),(1222,16308986039),(1223,136349643128921),(1224,15772115083),(1225,1121530462063894697),(1226,8154384215269987958920),(1227,136353804386393),(1228,1094498968359362743),(1229,100617461899411),(1230,4746623651983399795855580090941575),(1231,601710194387062244390360170690),(1232,133606502326451),(1233,1044962121035997319),(1234,1121528813870252208),(1235,12953297049),(1236,106114214764689),(1237,72845455022300008735309849),(1238,72846340898429289400500397),(1239,134702725243050),(1240,544997684231471129),(1241,2332724718724998253256492586385414),(1242,129207784562893),(1243,1099011914909311159),(1244,136904767668256),(1245,16375283744),(1246,68916704772860842610278535),(1247,396364600662482975),(1248,9150666037730405482528),(1249,73450914385104509913620614),(1250,10201727009),(1251,66525755678752),(1252,43432789852177),(1253,106114214731921),(1254,14026473504),(1255,7637861882501664538656),(1256,100616656593031),(1257,4243215057748501389391),(1258,824241198402494478),(1259,1035925232752582790),(1260,1067482319538315442),(1261,1998941),(1262,544983387359035417),(1263,16711876789),(1264,132506923507913),(1265,50583440990233),(1266,9187469458284666486870),(1267,136355684163757),(1268,1035928531555958952),(1269,8744815162209313816770),(1270,132504104444049),(1271,133605830910133),(1272,132504104468625),(1273,1053962172055240735),(1274,73450951463257286632915148),(1275,116010759110803),(1276,136904701575337),(1277,105559223697467),(1278,1121529913046130869),(1279,70126220951341723301773506),(1280,1040455772629418119),(1281,62126769307665),(1282,8965959893569615552647),(1283,16712098028),(1284,136905507045596),(1285,1058470719552651432),(1286,972895731106103367),(1287,136905372082206),(1288,1121530463741853863),(1289,1121529911972389045),(1290,873798944836411558),(1291,16443203765),(1292,134706483716283),(1293,360331405865246737),(1294,463919145969926223),(1295,133606502260949),(1296,981843547941068830),(1297,133605830877365),(1298,508963388580814922),(1299,1022435325195247754),(1300,1121528814205984976),(1301,12282380423),(1302,1089984369185931345),(1303,97311141593120),(1304,8892393607393635139616),(1305,1526756559844163590),(1306,810743601982406702),(1307,16712098012),(1308,391843406298734606),(1309,14765629643),(1310,7932924206094562181166),(1311,100617260769449),(1312,119860593377358),(1313,990890335050899603),(1314,544999332492271641),(1315,134697892724818),(1316,1089998115900416169),(1317,1085494518957547718),(1318,133603213631654),(1319,4132543606553617956898),(1320,102265051111455),(1321,252563344724350999822212415494),(1322,1085494518957662409),(1323,14462706768234112671750),(1324,120954399948856),(1325,252231819058208793),(1326,16309256373),(1327,9187451428493732511913),(1328,396364601266618375),(1329,1062978719844114637),(1330,1933405),(1331,127008962789574),(1332,25032425506),(1333,13429734147649268449354),(1334,62128581632032),(1335,8560329705972183711912),(1336,64684283546847403920375894),(1337,130299309342794),(1338,1035947767908229151),(1339,132506990485703),(1340,98968060395688),(1341,481935743771099215),(1342,10738704477),(1343,62128581705807),(1344,15772385453),(1345,16175161564),(1346,16712106073),(1347,517961790601289747),(1348,1062974869808365725),(1349,8670987639222433071242),(1350,1085496717980852429),(1351,8892357580805304238225),(1352,9187505488733838868674),(1353,70126220951343373106135234),(1354,9187505488733100589209),(1355,1026919682631073959),(1356,842273746773524627),(1357,9187505489832612266178),(1358,136905372786904),(1359,14765629613),(1360,8412706206091232952493),(1361,136903962542110),(1362,522480784801194034),(1363,15839404064),(1364,1089992068586430610),(1365,86321931649169),(1366,15772385485),(1367,136905372663977),(1368,1121529913986039975),(1369,544997684231733304),(1370,9187505490382368080066),(1371,1121526614914212056),(1372,98531217830747915955060808),(1373,299616854830487293131156373538),(1374,995415378108162204),(1375,34155844131274919848198178),(1376,1581089),(1377,1103514962096447634),(1378,12953297041),(1379,1026942225639629000),(1380,9187505488183344824514),(1381,869297544702034070),(1382,100059920646177),(1383,1089990971155439762),(1384,1044962120431968425),(1385,990878239953150097),(1386,12953509935),(1387,74962256293719262833090758),(1388,73148498426729119549341864),(1389,606664070238193087282589221030),(1390,15839223989),(1391,116009685147786),(1392,1116992773347090489),(1393,1094503917571096746),(1394,1116992769119141913),(1395,15089733922307694649350),(1396,1040455771018895529),(1397,133603213615274),(1398,15772115119),(1399,75264192429558412059443353),(1400,102266795941942),(1401,819748596777140255),(1402,133605831155925),(1403,129207851638971),(1404,792729752825897095),(1405,1058466320700547211),(1406,119859653853248),(1407,117657945710681),(1408,1085463729074946190),(1409,120958494081078),(1410,981884778284761119),(1411,981886985562406943),(1412,391830761847857166),(1413,1085463728604979342),(1414,1044962122311000233),(1415,1080981568514555993),(1416,8670987648019868237962),(1417,14765400237),(1418,1049465169229701263),(1419,963872585039945786),(1420,83571004612638),(1421,601707171482019217629267410998),(1422,1040428282691272873),(1423,222109201481812),(1424,91812442529806),(1425,130299309342762),(1426,1103514961828012178),(1427,62128648749104),(1428,9150670557827942441133),(1429,873796744135131270),(1430,8966135548799832473746),(1431,127005875363990),(1432,7158124910807975280774),(1433,1085495065357689003),(1434,292764215570333721),(1435,8523413684433464967302),(1436,963870386016665623),(1437,69823804979450584575099014),(1438,1080977170736316504),(1439,1040455773166624934),(1440,8892357585203552125122),(1441,134155050057884),(1442,4280162589091381600311),(1443,1876088),(1444,129207784546474),(1445,517946396499173414),(1446,127008760782983),(1447,1090003058870067217),(1448,1040455769877831815),(1449,1085494517279621265),(1450,1121528813870399654),(1451,27112939559),(1452,132502963167313),(1454,522480785875066930),(1455,1121528814205796553),(1456,113259361722383),(1457,463918595744325646),(1458,508963937799503889),(1459,355810211233259542),(1460,62128313196576),(1461,396364601467789343),(1462,12886081569),(1463,1080977170736447592),(1464,1085496717980590253),(1465,7674710322557778927647),(1467,927847080649941007),(1468,111608014168134),(1470,8929021365024385925136),(1472,8412584591307564245134),(1473,564559297937638673671957897362),(1474,517972787999858726),(1475,8412526042313250930856),(1477,12550774923),(1478,98967590600734),(1479,418884799030812694),(1481,842272098110210078),(1482,864790096045736000),(1483,7084391996402578030656),(1485,8523413693231168536710),(1486,1094503917571063974),(1487,8486466149785069477952),(1488,1094503917638443174),(1491,995415378779332754),(1492,6862977020473640075402),(1493,1117025214175502509),(1494,129207784399021),(1495,129207784300717),(1496,131955220938833),(1497,1117012564556595289),(1498,481935193277063238),(1499,481935193277063182),(1501,968374537145409671),(1502,8929066404873380380818),(1503,7600878270131204579382),(1504,8486321992267675230262),(1505,134156526633132),(1506,7195099482442733838508),(1507,102816216899727),(1508,99516541018265),(1509,71032730812578761746538634),(1510,1058470170803527855),(1511,1040455770549117063),(1512,792729753027223687),(1513,7158124922353115865231),(1514,788210208870621214),(1515,96768768532615),(1516,1040438178832842927),(1518,136905305669813),(1520,70729023428980979902275750),(1521,544997684567400496),(1522,1085466478122246174),(1523,65289410570967669760229521),(1524,616566985757421325704538464401),(1525,14026506272),(1527,73148645685392346746077214),(1528,133605830836307),(1529,963883580156223566),(1530,1121523315976298665),(1531,134702456807590),(1532,100617126535303),(1533,1053925882802675799),(1534,1089954680358510679),(1535,12953444525),(1536,96768768655499),(1537,1089973376687440038),(1539,7969961806681882173575),(1540,1085473625149415454),(1541,129208119345182),(1542,128104850071694),(1544,127557711364185),(1545,70730536080009972552138919),(1547,873801143792361606),(1548,9664208929),(1550,16712098024),(1551,120958494179382),(1553,7969808679346547925128),(1554,990891434562527385),(1555,9039931528996330160309),(1557,1085496714558021774),(1558,1080994218401956011),(1559,113260167823441),(1560,8744810635517526139046),(1561,96768767614991),(1562,981899631557959818),(1563,72846414752945283790135462),(1564,8671001163217602461900),(1566,129207985979598),(1568,16175112368),(1570,9187577558970112794791),(1571,9187577558970112794774),(1572,9150666051479267508390),(1577,932341339932188702),(1578,100617462005907),(1579,1121523862846480534),(1580,136905305702581),(1581,4624869764775942602002249773301894),(1582,1116991675178483832),(1583,481939042305957930),(1584,8892389116999019921579),(1585,132505111232685),(1586,120956816400529),(1587,16175038637),(1588,16174653533),(1589,522480785270988887),(1591,130304678707373),(1592,124806650757288),(1593,8412557571359201657000),(1595,106114617532583),(1596,12953444521),(1597,544999334170386488),(1598,1026923531660001448),(1600,1085463728873414798),(1601,8670811983992216232071),(1602,68915893003520062491336849),(1603,133603213631623),(1604,8412557571358731862166),(1605,8412557571358731853959),(1606,8634121186418619629703),(1608,16711917781),(1609,72544293951494368339001514),(1610,12282093703),(1611,824254950485901447),(1613,1121523858282397746),(1614,118209782366355),(1615,127005875388591),(1616,113812338901051),(1617,69823804974949733793865862),(1618,977364692157743238),(1620,927798153926205470),(1621,133606165790750),(1622,544983387358937113),(1623,517946396499173398),(1624,1121528813870309527),(1625,120409946644614),(1626,810742502202212376),(1627,9187523509178924023961),(1628,8486484121854260568154),(1629,100617059377302),(1630,1026919682631098536),(1632,927840490828922958),(1633,1523770),(1634,8486430115490425069607),(1635,72846193301957052722593937),(1636,119857236893727),(1638,69519950035413760782459014),(1639,963870386016215063),(1640,66526627758105),(1641,6862873409089941487648),(1642,8928908745346887942176),(1644,10469728315),(1645,963872585039691799),(1646,69518842685763405895426071),(1647,70729761325719340385222670),(1648,8043438017558255984671),(1650,1597596),(1653,128649974734907),(1655,1085495067438088337),(1656,355825057190502431),(1657,391843957598109727),(1659,7932973744041330139274),(1660,211686776753012753),(1661,75264524628587072376348825),(1662,16711065689),(1663,16711983320),(1664,1067480117562171565),(1666,8744810635517526138919),(1667,120408737693750),(1668,792729753027199111),(1670,463901001410535438),(1671,75264229273503114548084790),(1672,601697498894834647785387901073),(1673,986388379388526609),(1674,1058470171944239243),(1675,100616455266439),(1676,127005875183751),(1677,837770148085809267),(1678,36573695793019427555393570),(1679,74962256293718159898493070),(1681,102816284008587),(1682,5839020054),(1683,3288653839),(1684,73450914551752541345202310),(1686,936862535503691847),(1687,1058442681200525451),(1688,932341891634380939),(1689,8523413693231168536719),(1690,70729798237268071574225031),(1691,136905574195431),(1692,9187573052624927580329),(1693,788222853254332551),(1696,8966135553199758000274),(1697,96768768655375),(1698,106114684526745),(1699,579425760714622238660811366566),(1701,14351864157160289329175),(1702,8892357570907484823709),(1703,932341341542989959),(1704,87971467567251),(1708,14351864159359312584710),(1710,96768768688143),(1712,3689646084755191750662),(1713,9187564041574899212461),(1714,117653516066849),(1715,75264672261099652355055810),(1716,1062978718233125037),(1718,873798944836411561),(1719,517972787932577842),(1720,1049431081818857606),(1721,12953542829),(1722,9039931519648602062987),(1723,3283912302273648320526),(1726,9150665975053880131601),(1728,1121523314097201318),(1729,355801964828868625),(1730,1121530462466654360),(1731,1121528812326428817),(1733,788225053955334286),(1734,842269349196734606),(1735,819738700904062999),(1737,3210089279036695240729),(1738,824254950418817166),(1739,14630469690),(1740,4464503914743112024095),(1742,120956816400531),(1745,30226576990133040641015874),(1746,62128581246993),(1751,15571148995),(1752,14765482157),(1754,9187573047676253159636),(1755,1085495065356992544),(1758,1053962165746786371),(1761,8892357563211104788625),(1762,50582836740113),(1764,1067432284041068560),(1770,1053945128820244618),(1777,9150404794861318774800),(1778,1117013116661907613),(1779,1080977169931010080),(1780,7852458016),(1781,66526359519264),(1782,1085481872895901865),(1784,1643850150155796486),(1785,1026923531458674856),(1786,65889888668765151050661954),(1797,66526292410400),(1798,12282150951),(1799,8121000024),(1804,136903694704821),(1805,16711589981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35d25adc2831b1d 0x145436d4b7589b6 0x279e15f89e68db7 0x241a159cb8b0565) (w 0x133c26f49079882 0xc7e268831e89bf 0x358a56dc4db15b5 0x1f3c6fa4b7b831a)) (q (w 0x2e260a78cf896ff 0x2fa22aec18d0ab9 0x6346a64b91831a 0xc629480309733) (w 0x297a5d1c4c50b29 0x61c20b4a5f830e 0x18466208610882f 0xe8a5c8c2391721))) (q (q (w 0xefc5b14ba5877e 0x2f6e0f78cbc9773 0x2f7e2f08749184d 0x1c520f3c1ed03cd) (w 0xbac2ca4be99952 0x301669287ca97db 0x3122607c26902f1 0x114c3ce4c15835e)) (q (w 0x6bc47a8bd88f3b 0x306e0ea821097b3 0x25233dc1870cf5 0x28fc4f44c2189fe) (w 0x2f865f0820e947f 0x309e39d845318b9 0x1eb2614c98b0d0d 0x34c2fb4c3b8f3a)))) (q (q (q (w 0x1d0a621c0d5187f 0x64c5c24c4b97fe 0x313e0c985e8989b 0x305a628c2691939) (w 0x3002636c0fd0026 0x1cc6974c758346 0x323e153888c98ff 0x326639682a70d65)) (q (w 0x22604486190e09 0x329e3ca81570d71 0x3192654c3b71a59 0xe243a64cbf8922) (w 0xaf40eb8c7c8713 0xaec134817683af 0x9ac6a04c7d857a 0x29c607a8a709997))) (q (q (w 0x19f649a867d1765 0x46247fc04f11fd 0x1bd266bc0c102b6 0x54c38c4ce38942) (w 0x19f607a867c99cf 0x1662674c1e11a29 0x77c15b43f787ee 0x1b840a986d499db)) (q (w 0x340e0a9865899eb 0x342e3d981530e15 0x34563de81530e29 0x102a681cd030e59) (w 0x1c72534c4bf14d2 0x72c5914d2182a6 0x349615e85e31647 0x35ba695c0731901))))) (q (q (q (q (w 0xba40bc4d2f87d6 0x33b40ef82c10a86 0x34f60b4813699db 0x34fe3858a7b0e2d) (w 0x31d23aac7550619 0x68c1074c75845a 0x15445944d49845a 0x353647b8c7c9653)) (q (w 0x47a05ec0bd13ed 0x1eca1a4c349069a 0xb8c6d1434d973e 0x2e7e6b287b493ef) (w 0x317a6a9c1531729 0x54c3dd4d55897e 0x13c6634d578e26 0x1cc489849b013e))) (q (q (w 0x126e119800f1a56 0x17a25f8c24f17e1 0x6cc5004cc78066 0x356e0d68d349403) (w 0x16721fbc5ad07ed 0x358e1368d5f87f6 0x359626b84d90ae9 0x2b5a6b5c34b0665)) (q (w 0xb9c43a4a6794ce 0x2d6c59c4ad785f6 0xe341ca853c9673 0x2a4e2868a9296b7) (w 0x2cb26b7c1dd12a1 0x35d617682eb0026 0x1dea6bcc54d010d 0x30c42bc49299252)))) (q (q (q (w 0x514032869c9af7 0x34fc3874d7f8252 0x35fe6bf89809a7f 0x1eda6c4c1530f7d) (w 0x56434c4d8f82a6 0x363c3874d918f66 0x36266c487169b1f 0x22c26cdc14b0d59)) (q (w 0x135461c4d9f80ca 0x36861f18a7a9873 0x5da6d1c1970409 0x222a6d3c07704da) (w 0x1d126d4c23f0472 0xe544bc47458722 0x19543a24dab8722 0x4a469f4dad871a))) (q (q (w 0x1b040a689c09b67 0x2b543804db98e16 0x36ee38a821d1a1a 0x36fe3f683bd1029) (w 0x29fc367814d0e31 0x2ecc25b4dc1896e 0x372e4f186c09b8f 0x1edc3628bb313c5)) (q (w 0x2cb405c859c9b9b 0x163c68085de9b9f 0x6bc60a8c71053e 0x40d080f51976) (w 0x24e413087009ba3 0x1664242812910ae 0x176c0e1821718e2 0x25841ac857b0ab6)))))) (q (q (q (q (q (w 0x16fc192850f14aa 0x36cc43783e31aca 0xab425c83b7077a 0x70e248864519b2) (w 0x1a1a242c23316a5 0x1d0c0948dd38472 0x16bc3278575038a 0x16542ce85bf0bb6)) (q (w 0x36cc43783e31aca 0x12e41db83bd077e 0x124432281c30db2 0x111427941c399b2) (w 0x191626a84d71202 0x89411583cf18e1 0x2cb468180730132 0xf8c22580ef01e6))) (q (q (w 0xc942428dd11b66 0x13c0008147055a 0x46a6ebcb6d0112 0x4826ecc0c101de) (w 0xf8c6ec8b2d01ea 0x13c6eb86d91b66 0x12446ab80890b7e 0x33d45b68147055a)) (q (w 0x56c05141c38386 0x1a74000804f0466 0xef41df8bb3102a 0x2ece25c84b7076e) (w 0x1fb46c786eb0b7e 0x70e24881c3101e 0x129a6ebc54d0c9d 0x267c26283950852)))) (q (q (q (w 0x2af61808abc9bb7 0x377638583bd0e31 0x27d42254ddf8252 0x24e423087010cfa) (w 0xab4382871d096e 0x375c53b82170252 0x377c25c467d8a9a 0x16bc638467d8cfa)) (q (w 0xc34248867c93eb 0x182c2528c390946 0x8cc6eb467d8386 0xef434e88151bbf) (w 0x373425c8001077e 0x30e4186867d0fda 0x124430584a50946 0x1cc681467d8386))) (q (q (w 0x1dc0c9803e9bc3 0x5dc2728cf7064e 0x21c2a084bd03c2 0x308c0754def809e) (w 0x267c2628dd10bb6 0x37bc63f8374933f 0x2542b68545042e 0x1c7438c8ddd09fe)) (q (w 0x267c68a89fb02a6 0x40278dd91bbe 0x30e41868d8f0112 0x2db467a84a50946) (w 0x70c33e81471a16 0x25e20e1c8dd055a 0x70a33ec54d0086 0x176c2cc499f91c2))))) (q (q (q (q (w 0x3ec0da80b9130e 0xc9422584f90072 0x112a0dac0010a1e 0x16742ed80b914ee) (w 0x6d436c8595165a 0x36ca0dac9010b7e 0x12444cf81b507c6 0x6d6156860b0386)) (q (w 0x51c0a889f10d39 0x1fb438785bf1766 0x182c24881b5101e 0x17fc4e241b58386) (w 0x269c4c3c9c1028e 0xb540a389c0933f 0x267c6d9c0011767 0x70c3058491036a))) (q (q (w 0x8f411b89f4836b 0x15346eb80870bbe 0x269c2488986846f 0x30e42df8237130f) (w 0x8dc2488db3094a 0x6d42528c390b7e 0xa6a0dac1c30c16 0x3d40d08cbb1896)) (q (w 0x267e56a80408343 0x27d60e181b511c2 0x129461c82370b7d 0x312e0368040846f) (w 0x312a6d9c15f0bfd 0x6d430582c7130e 0x6d646e89f50386 0x6d42268cf5096d)))) (q (q (q (w 0x376c6d541c38922 0x372c3d94987957a 0x24046d0882093eb 0x22425b48218fe2) (w 0x1134248882110be 0x20860e181b5094a 0x3732480cc391261 0x2404410880f10be)) (q (w 0x6d424881c3094a 0x20453f89f49043 0x2092040c44d096e 0x20442f87f114fe) (w 0x20840da8491089a 0xb42040c1c3094a 0x12944c341c395c2 0x27c44e248219262))) (q (q (w 0x124425b8901828e 0x217c04081b5089a 0x6d466c88c9094a 0x2046e08db88103) (w 0x336425288c910be 0x2060da844d0922 0x53438749878dd6 0x129442f86c51b8e)) (q (w 0x6d44078491130e 0x10745a140818102 0x261e04085a7036a 0x261c61cc8c90b7d) (w 0x2060da808108d2 0x2043e881290e11 0x1b846cd86d48103 0x11a604086de836b))))))) (q (q (q (q (q (q (w 0x1a3a4c3c5930575 0x1d0a6cdc6a3032e 0xaec15e826503a2 0x286e1df8a1a9b43) (w 0x27d26d5c8f70edd 0x371434349f58ee6 0x36ac5e88da09b73 0x2be60d88af89b83)) (q (w 0x29ec1d383e31419 0x11643264a0d86c6 0x1e540a987028c9b 0x34450686a49b8f) (w 0x12e45b3844d077e 0x28364e28db9096e 0x13ea6c0c1a71b01 0x326dcc32f0362))) (q (q (w 0x35c5b34dcb9716 0x1e3c38c86cf1b9b 0x37660ee81769ba3 0x1ae2653cca719a5) (w 0xa8c48e4cd39162 0x65c66e8714923b 0x278a66ec28f051a 0x2b8466e86b715ca)) (q (w 0x1dec494896295cb 0x330a572cae50f7a 0x28bc6eb4cc38102 0xee41dd864c945f) (w 0x29ec25c84b7024e 0x10ac37686f30daa 0x33d437c857f0922 0x3004451464d8dce)))) (q (q (q (w 0x193632686ea99bb 0xc261848abd0cf9 0xc242488a6d0de9 0x33d43268ddb0dce) (w 0x7441f088888613 0x143c28b83cf000e 0x36ac0d88db9191a 0x283434e45179192)) (q (w 0x85c10c8b5316c2 0x27d44e08ae105a2 0x193628b80410002 0x36846e0851d1761) (w 0x12410b83b706b2 0x27d449c84b908d6 0x36ac19387fb0f02 0x8b45f5857a8093))) (q (q (w 0x12445d580070a3a 0x20da33ec6d913de 0x112c1f18a7b14da 0xc9c4e0846b01e6) (w 0x1246d5867d1b2e 0x23242df80810c9a 0x1262488cc30612 0x19f638b8dcd0d99)) (q (w 0x222653d8bf115c9 0x22243878dcd0d89 0x1e3233ec6d90cfa 0x27d433e87851112) (w 0x1b6402480410002 0x23242df84910c9a 0x1a024c3091986 0x1b646c689ef1a76))))) (q (q (q (q (w 0x23246d5851700ee 0x145c00086188a2f 0x23242df804916da 0x70a024c3091986) (w 0x18644e08dd7042e 0x12440248aed0002 0xc2466188c90b7e 0x22452a89c08093)) (q (w 0xc402080011112 0xd8c50d86930a2e 0xc638287b30f7e 0x435d80891b99) (w 0x1c140188aed0082 0x1243db87b30ef6 0xc2424888c90b7e 0x288438b40319986))) (q (q (w 0x124411a8bb28093 0x8a46f941c38062 0x23841e782d30446 0xc446481c30002) (w 0x57c4b341c39986 0x70c24882d5028e 0xc40e189a70062 0x8d629b85de8387)) (q (w 0x2d6c25343098b1e 0xc2415e45178852 0x70c66185170576 0xd640e0803e8a2f) (w 0x176c2ca843d088e 0xf7c0428309010e 0xc9c025815f057a 0x994451874305aa)))) (q (q (q (w 0x23242df84a50576 0xacc5768991046e 0x330c01881c30a2e 0x169c6488b428063) (w 0x2a4446e404b8062 0x173c28c8750810b 0x70e2d388c91522 0x155429b8aeb18e1)) (q (w 0x12944c981c306ba 0x281c46485bf0b4e 0xc666180310096 0x29544b084bd14e5) (w 0x2eac2f7404b87b6 0x288c07a886d0002 0xf6c02586d9194e 0x1eb43818a1b0d22))) (q (q (w 0x29b43d4404b8f4e 0x1c0c0a9804b0387 0x16fc3d383630f2a 0x1e8c3cf879b08d2) (w 0x12e01880810922 0x12c11bc98d0061 0x25542c9844a8097 0x21c15386b901ea)) (q (w 0x1534517882114ee 0x54c3d687a30062 0x16fc0e180810e06 0x1c0c0a98469094a) (w 0x12443d1879b0f2a 0xc44c6804b0102 0x53449a84b68097 0x1b402081a10d72)))))) (q (q (q (q (q (w 0x12c38187a3058e 0x8dc24880810062 0x68623d844a8097 0x12c36f84a50109) (w 0x281a025c0810f46 0x26340254085872a 0x34442240318062 0x251c025c28f0b92)) (q (w 0x4c4cc872505ce 0x16741278009001e 0xbb417585950b3e 0x2b1400a41c38fd2) (w 0x1f7211bc3631436 0x129c38482370a7a 0x16542ed85a70386 0xbf43e887c90f32))) (q (q (w 0xbfc007801305d2 0xc4176800905d6 0x3dc0bb40318102 0x325a040c29f1776) (w 0x84402041c38066 0x9961768bec846f 0x28242d38559061a 0x2ce438042b39196)) (q (w 0x5245844309999e 0xd760a48692864f 0x6e21cac5a90ba5 0x17c5b143db806a) (w 0x2c541084469876e 0x57c37b44a7841e 0x116c22f80ca8a2f 0x19365fb85d28b53)))) (q (q (q (w 0x83c5cd81d50995 0x327233ec22515f2 0xe1c2b547a384be 0x236a1e1c3c30972) (w 0x125425c48219ab2 0x25540b148458772 0xc00580fc90db 0x1024058862e9113)) (q (w 0x2a4012891e8c5f 0x2692012c1450406 0x412054ca2903e2 0x28a053c0d3014e) (w 0x28a082c11b1096 0x178a4b0c135022e 0x7e24b3c2bd0a72 0x3320fcc2ad0ea6))) (q (q (w 0x4e4210827b022a 0x45600582bb0276 0x2102210c3c710d1 0x1134229886993be) (w 0x27be0d686269383 0x36324fac7630f6d 0x1f40bc4a0d80e6 0x3e43964a1b9a9e)) (q (w 0x6b413481749443 0x13ea517c29d0536 0xc2c21d4a73835e 0xd3c23a430b8526) (w 0x15dc11680010bae 0x146c60e4ae58a36 0x2c5650b85e095d7 0x27a59cc4130e39))))) (q (q (q (q (w 0x37c42a54b438466 0xdd61c683748a97 0x2d6e006800718b5 0x2ccc5804bb39856) (w 0x146455b4b33844e 0x94c3d443d387a6 0x33fc1e988d2956f 0x2eee2868dae87a7)) (q (w 0x1a4c5f6c9390d55 0x24a6570892897e3 0x2ad25fbc2530525 0x36bc4ff4ab5860e) (w 0x35942ac8ac893ff 0x343a564c5d70a32 0x28d427281970552 0x1c006801109fa))) (q (q (w 0x1d0c47188ed097e 0x53c2094a3598e2 0x13942c3828505a2 0x174c2cf82a91a1e) (w 0x23b425f8b9509fa 0x1c340874311c6 0x4465e8c71127a 0x158c6b2851b001a)) (q (w 0x1a0451a8233002a 0x1c65e881d127a 0x158c6388011001a 0x85c2eb851b1aca) (w 0x300a00acac90af2 0x15e44eb82bd140e 0x1e946868778829f 0xe3419a428592e2)))) (q (q (q (w 0x177c2f185b3061a 0x14646b2828500be 0x175c0a78041042e 0x281c264893d044e) (w 0x2b242bc801503da 0x542bc81ed057a 0x145de414f9592 0x250c47e84e292e3)) (q (w 0xc3c4e283090de2 0xc341c683b50002 0x178c2d983d30b7e 0x281c2568d650bbe) (w 0x25c4142805f0082 0x175c28c84fd0082 0x24f41138239042e 0x53c2bc81ed0992))) (q (q (w 0xa165648015140e 0xa1451582bd04ed 0x7b4503814f000a 0x277c5648579002a) (w 0x167c2e94015953a 0x12fc142c585029f 0xe361f587d90fba 0x1f941c6854d10e5)) (q (w 0x12ac3e68db50fa2 0x5417682ff095a 0x31a425c4015953a 0x12b44ef8ae50322) (w 0x31aa1c6c2ff076e 0x1f343e883d38b3e 0x12fc25684ab0eba 0x15bc3ee88e70fca)))))))) (q (q (q (q (q (q (q (w 0x2db43ec838d0a9a 0x2db45f5438d87ae 0x359a2b7c01507ae 0x12441c685e109b6) (w 0x5600a8a9d0ade 0xe362a688730085 0xe2e29e838b010d 0x173c28c82670dcd)) (q (w 0x277c660855b0f92 0x93c4f44267955e 0x36b42f1456f8b0e 0x95c27245cf8ab6) (w 0x15ba12bc7f9097e 0x1fd425f82570c1e 0x13f428c830d0b9e 0x1fcc3f887c90bae))) (q (q (w 0x167c55789df1982 0x99c2d387f90b66 0x161a12bc015153a 0x95c3c08253029e) (w 0x1f5425c4267802a 0x1e6a2b7c4910bb6 0x543fc82671a4a 0x146c6c8856e8b9f)) (q (w 0x16d4307890506da 0x25f4272436d8bb6 0x1fcc1b68765198a 0x95c54e82670f36) (w 0xdb62e780150ff2 0xdb41f5893b0fd9 0x543fc859f0b0a 0x2c8c2ef436d8b9e)))) (q (q (q (w 0x99c3cd836d057a 0x1fe425f80150ff2 0x2a7400a87f311ba 0x178c49d837484cf) (w 0x153449e853d00b6 0xfcc00a82670fea 0x5413387f50a9a 0xc4c2714267953a)) (q (w 0xdd60ca87b286db 0x1eca1f9c89f05a1 0x6560ca86e7134e 0x31246998c0d09e9) (w 0x173e0ea8d8a8adf 0x13d23aecb810425 0x14ca3b2c193097a 0x360a3eac16f02e6))) (q (q (w 0x175a3f8c6ad01b2 0x15e22f6c29d0bda 0x114050489f87ae 0x2b045cf48fd80ee) (w 0x24ee2fd82bc920b 0x7e00f82ad0c71 0x28a31cc5110af5 0xdc198494387b2)) (q (w 0x25c600084748663 0x83a4ebcd270521 0x6ea1edc21107b6 0x2a5446e41bb806a) (w 0x2b260d88d4e946b 0x177a572cda50d35 0x77c49e45df935e 0x1bf41d5857a9647))))) (q (q (q (q (w 0x13dc1a383308757 0x14440d386390426 0x13de1b185308663 0x32a37eca8f0af5) (w 0x1e125c0c44f08a2 0xc5421c4b9f8ec6 0x29c00c891e977b 0x2c4200cc145020e)) (q (w 0x36cc00040a7898a 0x1a9c37a86cf0f82 0x41e0a8814d02a6 0xada588c7e11a99) (w 0xc5884beb98ee 0x2c443f08a2e9623 0x30ae5a688f09623 0x1f7c38c814b0031))) (q (q (w 0x316e3e088230e9e 0x300410a80730499 0x2b7c36c899898d3 0x7740ef8a4d035e) (w 0x2040768c6c95bf 0x8340198b2b0ce6 0x20658887e103ba 0x8363e082a718b5)) (q (w 0x316e367880708ae 0x2cac5c180f101f2 0x84c14c826904ba 0x77441f80d1104a) (w 0xaf40408b110fc2 0x2fac6288c5a8103 0x2040d6867301da 0x2c440ee883f01a2)))) (q (q (q (w 0x25f42714081857a 0xc5425f8bbd089a 0x2b7c15b8672904b 0x2e6a4becb11190e) (w 0x209441881af16a2 0x20458880d10fee 0x29a441848258856 0xec14c84fb049e)) (q (w 0x2c44411874f0072 0x20f426580810b7a 0x12ac40a4a69906e 0x167c25f858507d6) (w 0xa640d78c451062 0x1f844128a691656 0x20f426580811622 0x19ca040c83712fa))) (q (q (w 0x201a412c0f701f2 0x20658888250102 0x77c15b81c30ce5 0x20647b80811622) (w 0x1db421c862b0e1d 0x1eb41518794856f 0x25f61688704904b 0x87610081450439)) (q (w 0x99a534c22d1639 0x5146dd4adf9262 0xb9429687da9623 0x101c1fa4b5185c2) (w 0x20225f5c4390876 0x1ac6b04c45895a 0x33e067814498a3 0x316e1b881e10a85)))))) (q (q (q (q (q (w 0x1aa2067cc51019d 0x56c5f345178a2e 0x18a40e288b497cf 0x31b6250813a98a3) (w 0x77c10881bd0c4d 0x29c60788a7098ef 0x46408e835512e9 0x47c048811c92eb)) (q (w 0x327604b813c992f 0x28a29cc5390769 0x212c3084ca782c2 0x23a648488e88c23) (w 0xb4c64288590579 0x23a463c80331212 0x23a60a2865890b3 0x23a2661c2270e85))) (q (q (w 0x9a406888591a06 0x11044b8485980be 0x5345b3873691d3 0x407e86b3095a) (w 0x9a432c80d111f2 0x12fc0e28c9a91f3 0x85410986810bf6 0x23d432e88f9179a)) (q (w 0x5ec14a825d049e 0xba4345826b0cbe 0x1a2e42c826902f2 0x124455e84ab1679) (w 0x30b40b484250bc6 0x113420f84750602 0x71411685d70ba2 0x1d740e185fb1b2a)))) (q (q (q (w 0x974134862717f2 0x3e40788c95052a 0x59220fc9090d16 0x59611d809b18da) (w 0x267c12489e11ba9 0x12dc2488966884b 0x12bc19183790112 0x724212823b02ca)) (q (w 0xd3c1808c95030a 0x2720b2c353089a 0x922191c25d1276 0x872212c1f116be) (w 0x2af4255821d96c2 0x36c415e81330396 0x104212855d10b3 0xc8c4e28d7302d2))) (q (q (w 0xa540688165000e 0xb407c8c950012 0x3341a7841f1212 0x9a434580f10606) (w 0x2164020416584ba 0xc8c4e28d7302d2 0x175c28f8519000e 0xb464a80d102ca)) (q (w 0x3341a7841f1212 0x9a434580f10606 0x4dc0da416584ba 0x321416c41b5828e) (w 0xc8e0a389c50112 0x2d9c35784551779 0x3c4484832301a2 0x15765b38714884b))))) (q (q (q (q (w 0x15742128b670e19 0x3c4484832301a2 0x1a2c20f804101f2 0x10e4189862e884b) (w 0x12fc25b84050b16 0x1cd43f987f517e6 0x25a43f787f90f8e 0x344127847d0956)) (q (w 0x3c44848323002e 0x9ac212868b01f2 0x216651d83788abb 0x12ec24883b7076a) (w 0xc8c01d8c95096e 0x3e425780f11212 0x6146ea48f98d16 0x2b5412b85231277))) (q (q (w 0x107c47c8c11089a 0x1a2c07c80f102ca 0x2a6a212c55d084a 0x24240b2800908ce) (w 0x1094345826b0992 0x2b4648896a8abb 0x13240b280091212 0x1574257826b084a)) (q (w 0x107c020868b01f2 0x145450584ca815b 0x9ac05684fb09f2 0x1a2c01d829504ba) (w 0x2b622a86828077 0x1ed20b2cb8305a5 0x6140eb441f93ea 0x242401d8413084b)))) (q (q (q (w 0x109648484248abb 0x1a8a345c2bf16d9 0x18c35286a916ba 0x1a2e11f868b028a) (w 0x14c2ac83d90af9 0x7241aa811312f6 0x8b4345804080a7 0x2abc2e8859f00a6)) (q (w 0x93c21287430a36 0xa54068825d04d6 0x242401d800f0006 0x9ac2658b550aba) (w 0x24c454e4053852a 0x15342a084c906de 0x9ac02981e3127a 0x14e484803b001e))) (q (q (w 0x44e5488a9501f9 0x78e40b8b5d1025 0x1bc437b8b5d0de5 0x2ef4419843686df) (w 0x25c46c28ab487b3 0xfac0f144258b9a 0x23dc01d41e38b12 0x106620c84028abb)) (q (w 0xc8a2aec55d0081 0x15740fa89090002 0x4ec00080cc8647 0x24242eb851f0b7e) (w 0x1bce25281148d17 0x2f0c2d9868b0226 0xc4c881d7030a 0x23a2345c909001e))))))) (q (q (q (q (q (q (w 0xc0898301060e 0x27e41b748e9801e 0x9ac127855f0e86 0x174c2cf890904ba) (w 0x97434588e90ea2 0x14c484855d03ea 0x1d0a1b7c2690076 0xdbc5408553021a)) (q (w 0x16cc2eb800f0bc6 0x7d412e88e90ba6 0x9a401d89090aba 0xc344ca821c821b) (w 0x75c0e2851f038e 0x43415e81cb00ae 0x23a42e985d70b66 0xec00780d104d2))) (q (q (w 0x14c2ae81f51212 0x112427d40538646 0x2b3c20c85d2821b 0x51c04c8b6c843b) (w 0xdbe48481d68647 0x2bbc08986f302c5 0xdbc0c281c50bae 0xb4c484800f0006)) (q (w 0x9a41698c8505aa 0x3f2089c9090076 0x23dc07ec001095a 0x2fbc38a436f8006) (w 0xdbc02944198e36 0x1d8a029c2690076 0x28f43b48767121e 0x37944c88ad50eea)))) (q (q (q (w 0x3440898163021e 0xb541698acb190a 0x1d0c63c892b0002 0x35cc12e826b1192) (w 0x2b9440341138576 0x12dc5d88453095a 0x51c470822f0972 0x178c24882d505a6)) (q (w 0x12a4256803084d3 0x1654244873286df 0x265c25b44898eb2 0xa740a380f101f2) (w 0xa644a6849105aa 0x25fc03e8de68a3f 0x8bc0a3851f0552 0x1bfc16a8c5505a6))) (q (q (w 0x253424888e104fa 0x17c0a2451f8532 0x141c5f187e08abb 0x151428f800911ea) (w 0xb4c10b826911c2 0xba417e8c928a0f 0x176c09d42fd85da 0xa6c0b180b30502)) (q (w 0x2ce154825f1336 0xe3c19a8bb10ad5 0x8bc10b83010726 0xbf410581af035a) (w 0x23841698507040e 0x13642a28c7910ca 0x4ec436451f84d2 0x13246748c5b095e))))) (q (q (q (q (w 0x1a2e2f085af04fe 0xa04098810902c5 0x42614d868b0bb6 0x13242488c5b1bcd) (w 0x4260848261129a 0x6bc0a3851f0ac2 0x238410382fd0166 0xb4c1178507035a)) (q (w 0x136463c886505aa 0x51c084413184d2 0x1fdc6c187188213 0xe3c14d833501a2) (w 0x1cbc2b0827d0602 0x4c435381090dfe 0x81c10582fd0166 0x8bc28381ad035e))) (q (q (w 0xb54169814711c2 0x9a463c84d910ca 0x44c42a40b397fe 0x263c4c541098166) (w 0x1aac08486f9134e 0x51c470822f107e 0x2ce05982d505a6 0x2fca084c2610535)) (q (w 0x1ae2089cb0f077a 0x311c05941319362 0x9a614d88e104fa 0x16d422081110035) (w 0xb5413480b313be 0x2d1c63c88648223 0x4445ff80b30b7a 0x4461e083a48167)))) (q (q (q (w 0x2ea2134c07d1655 0x6bc5cd8003169a 0xbf650b86fe8503 0xcd65c381a317c1) (w 0x204a1bcc30106f1 0x2cc4cf438f8252 0x141e029829c8167 0x1eda28fc0351409)) (q (w 0x1ef43da87c31a5e 0x114c431468b8f7e 0x96e12d82928de7 0x12ea37fc453096d) (w 0x141c14c475188a6 0x1d6628d857a8a0f 0xe661de839914d9 0x2f6a3b3c1a90a0d))) (q (q (w 0x327c000476989b2 0x21562d385948fc3 0x1222133c2bf04cd 0x62467d448986de) (w 0x52e0a588ae90db 0x25e2308cc410c21 0x232402148e19aca 0x23a60c88b5a8087)) (q (w 0x2b7a47cc4cf149d 0x53439c490f857e 0x18be171862e8e73 0xada4b0c15b12c1) (w 0x8b419842b78856 0x259e17189b28663 0x152a24dc15b0935 0x2eec549454b82de)))))) (q (q (q (q (q (w 0x25ae03f8d0892d3 0x17224bcc1971959 0x2ce45e1497b88a6 0xc3404285e092ff) (w 0x1c02042c5a70a26 0x85c6a14945928a 0x1bc60d8040932b 0xc42ee499f80be)) (q (w 0x136626d84d91052 0x37ca4d9cb210531 0x30f400649f59192 0x138444548a5914a) (w 0x28161118bc489c3 0x78e2c481e31065 0x31da419ccd10e39 0x25343a14937926e))) (q (q (w 0x24de49b8bca9417 0x89c2bc8c350a81 0x22b62a881d5115a 0x156445183f70619) (w 0xc941978c311802 0x8b447581a70aee 0x26445e543f78a22 0x15e430085749477)) (q (w 0xe2e5a4854f0716 0x153e36280d70f09 0x222300c8f702f1 0x1eb251ec14705aa) (w 0x3372527c6b9054e 0x69c58681c511ea 0x14440b384f49527 0x59e63385590e86)))) (q (q (q (w 0x229418689371675 0x12a42568bad03fe 0x7fe13586450852 0x16441928a670895) (w 0x19141b785e1061a 0x299e5b4878e864b 0x11845228a9b8f02 0x1c746e687fa956b)) (q (w 0x211a55acab50f26 0x1b3436086cf06c6 0x36ac0204acb8d8a 0x16542cf8acb156a) (w 0xc0443a830f088a 0x191425484ad064a 0x2b3e137826b01f6 0x2b3c52a81670619))) (q (q (w 0x1914214836f03fe 0xb9c0d04167947a 0x10a40b382fb05d6 0x59e137826b01f6) (w 0x36bc13285cd0895 0x228a0d0c2eb05ce 0x1b6c3a181a11716 0x9ac32280fb02ce)) (q (w 0x372c451416784de 0x191436d885505d6 0x7fe47b80008343 0xbec1738c6710e9) (w 0xdbc3a181ff1146 0x2a4c0d081670c8a 0x2c720b3c1670002 0x2d9a0d0cb0d038a))))) (q (q (q (q (w 0x1b9a2e6c0d7029a 0xdbc25685cd0276 0x1736135836f1606 0xdbc2e6813b0d59) (w 0x1041378429019a 0x17360b38db90002 0xa341528a370e39 0x173435787010db7)) (q (w 0xcbc00084fb0326 0x93c13581671b72 0x31bc2f1416786de 0x59e0b382ba8b9b) (w 0x25422c854707c9 0x4a440c88150b8a 0x26042a3c38f07cb 0x1c3c4358d3e8b8b))) (q (q (w 0x21ae38386fb0e22 0x1ea41b183bd05dd 0x1e7c39387a10f4e 0x143c43585c50f36) (w 0x2a8427e84dd066e 0x13cc0e08a970856 0xbac1f1844509f6 0x238c54084ad0952)) (q (w 0x13cc27d81c1152e 0x16742cb84450b3e 0x59c322842906de 0x18fc1b7813a85df) (w 0x6bc0008429019a 0x11141fd827109f6 0xc92138c16705de 0x157c624829515ae)))) (q (q (q (w 0x178c0c286450ab6 0xa72222c36f0b4e 0x11143a181ab021a 0x165417786450852) (w 0xb64044410d84e2 0x1045658ab5028e 0x178a16cc1e90342 0x71c08f82d915b6)) (q (w 0x167c3a18511038a 0xc3c27a85a71aea 0x19ac1868a9f09f6 0x12b427d843f1aea) (w 0x1914214836f0952 0x2cb405c80b50016 0x16541778167021a 0x29545a0444584e2))) (q (q (w 0xc3c05382d889eb 0x69c279800103ca 0x29e0c281c1037a 0x29c3a18a9f0649) (w 0x12b42d3844509ea 0x1914214836f0952 0x2c6ba85950b3e 0x9c40868b2d0172)) (q (w 0x18fa053c2ef02ce 0x7541ed40b98276 0x21f20b3c8a5021b 0x9bc2ce42718276) (w 0x34f443e426f87f6 0xbbe0de829c85b3 0x18fa192cd3d0c7d 0x8e419243fb826e))))))))) (q (q (q (q (q (q (q (q (w 0x406680b306de 0x74c10a4239844e 0x133430444458bd2 0x212427384e50676) (w 0x14005808289e7 0x33405a8d5e89eb 0x17160a88dc4819b 0x179a083c1070e31)) (q (w 0x236c5da83a30046 0x171c2e483430962 0x24cc35789a7128a 0x1c1c3888b390e02) (w 0x124c0948cd90256 0x19161b187d5092a 0x12c42f3806b0745 0xa8c4e38a5911b6))) (q (q (w 0x1ae44d3879502a6 0x1eb436f81271266 0x1c0c3cb87a10ef2 0x124c24a87d50c8a) (w 0x13d2322c36314f6 0x8b410884a70dfa 0x1de449987ac8dbf 0x402086410d72)) (q (w 0x2cb400581e90dbe 0x29046ba864507c6 0x2c0f486de8c83 0x18ce32086328c8b) (w 0x10346a5835f11b5 0x35fc2988641938e 0x15140a384b90976 0x15dc09083b7151e)))) (q (q (q (w 0x30040e081bf0af6 0x14c611681cb03d2 0x12e425d86410745 0x1cc1db81471afe) (w 0x5d402f857b0242 0x84425381bf034a 0x10f42238531041e 0x41168645165a)) (q (w 0x1e7c40c89330d8a 0x204c3f6870f0f0a 0x18cc39e87cf101a 0x12b42bf84d906de) (w 0x10a42708d750952 0x29c07585a70952 0x241a270c36f18ce 0x6142ad82391412))) (q (q (w 0x358c053842906de 0xc345478dec8473 0x3c64c87e88a63 0x2cc43285310012) (w 0x2cc1b783248c67 0x248c3f443258002 0xc9431985310d7e 0x3342f1855910ca)) (q (w 0x10a41b783350002 0x12a4256857f09b2 0xc9627082391ac6 0x3d40b480cd07f5) (w 0x10a41b782ef047e 0x136419288650166 0x8e425684a90afe 0x264c3a1432589c2))))) (q (q (q (q (w 0xc9447185a70566 0x10a41b784e10472 0x12b4254857f09b2 0x178211cc36f1282) (w 0x3d465d42b386de 0x6fc04e43258002 0x275402f8b61053a 0x21bc32543fb85de)) (q (w 0x1b41fd82c90436 0x61417783350082 0x1c5c2d1870287f7 0x138644e870b0e1e) (w 0x10419a822b05b1 0xe4c1fd80d109c2 0x178c0da85450ac2 0x29c1b782b30b3e))) (q (q (w 0x12a4256857f09b2 0x3340c280b30472 0x297a16cc429064a 0xb6616c8855087a) (w 0x1c3c38b8ddd176d 0xef45db43fb8e16 0x1e9c3cd84e18f52 0x4e467a45318f3e)) (q (w 0x33405c45a3828e 0x10a410880010173 0x21942f181f10ed2 0x15fc26c82d906de) (w 0x2e216cc4ad0952 0xfca05cc36f0852 0x2da43db8633843e 0x205440c869d077a)))) (q (q (q (w 0x4e40ad81290fda 0x168c25684a907f6 0x2e4454836f0166 0x28dc02f83fb0a62) (w 0x12b4254836f0472 0x111c6e740b985b2 0x172442885c685b3 0x24a432588711132)) (q (w 0x12a4053859f07f7 0x2e411c80eb0b4e 0x14c669087c4888f 0x171e3258c7b10dd) (w 0x171c4a281530641 0xc8668a8d8f0a62 0x29b404a83e5063d 0x20d469384f2863f))) (q (q (w 0x151c19d89c7074a 0xef404a856d070e 0xe1e5368b69081a 0x1f9c40c88450c11) (w 0x133c2e1834307cb 0x151e4a2871c89e7 0x13ca2e1c8250ef1 0x29b45b48387081a)) (q (w 0x1f04151883e89e7 0x170c27985c78f1e 0x29d2279c3750a8e 0x133c1a183e518f6) (w 0x2da4206864b070e 0x31ec38e438794da 0x31ec3fd43e58e2a 0xf941c386418fe6)))))) (q (q (q (q (q (w 0x40419084f310e2 0x167c256842b088e 0x2e407585a7014e 0x1b3a190c4a90472) (w 0xb4a1c3c6f5134e 0xef4223c5e312da 0xc84254887106de 0x269c37342398472)) (q (w 0x1e043fd89330d82 0x167c2d383210472 0x2e625680b901d6 0x218c3b981950c81) (w 0x6563f987f70ff6 0x2b145d8844710e1 0xdbc25484ad0c7e 0x1c642a383e48473))) (q (q (w 0x204463d88188643 0x256c190864b0252 0x116418f43e58642 0x1ef45b484ff08ba) (w 0x11641cc431f8f5e 0x1df43c38b6908ba 0x170c18f82a30f16 0xf942e1887b0b8e)) (q (w 0x167c19081950a52 0x1134090419581d6 0x1f044528863009a 0x14c468a81531502) (w 0x6540a38b6d0112 0x12a425682390642 0x29c16c80b906de 0x35e20cac0eb0b3e)))) (q (q (q (w 0x308440a42d98716 0x24d4559431f8fda 0x4a43d48795149e 0x2da218fc0b3063e) (w 0xc863f98831109e 0x1abc1c5c2a71361 0xc8418f87190e0a 0xc9442b80b30112)) (q (w 0x21c2a28555114a 0x2ab425684a905b2 0xb64053836f032a 0x12a42bf84d90172) (w 0x21e1b78a37095a 0x21a05cc36f146d 0x65615985910576 0x1f1435d89b10f81))) (q (q (w 0xd1c1ee42b38f7a 0x15dc2bd8559151e 0x26442b0431f85ce 0xc8600183330602) (w 0x12c4a38a0505a5 0x9bc451867f0e4a 0x93c04389990172 0x12e2ca859f0b3a)) (q (w 0x65400080f303fe 0x1b3a0ffc449010e 0x223438c878f14b6 0x24ec16c81b50566) (w 0xb4c10989290082 0x12a42bf84d906de 0x2e42ce824f095a 0xc21480cd014e))))) (q (q (q (q (w 0x7fc07d80330072 0x21c13781951332 0xe6616882b2868f 0x136405382d9036a) (w 0x33425684a90afe 0x24a41b782170852 0x51c1cc42d98172 0xd643aa8249048a)) (q (w 0x10a449482d90e5e 0x12b4254857f09b2 0x178c10b80a70172 0x2d84588424586de) (w 0xb5411e823b028e 0x29c0c284ad048a 0xcc004844901a2 0x26640ff80fb005a))) (q (q (w 0xd1c0e2808704de 0xe62016c1950082 0x8ac4948245938a 0x85c016875d045a) (w 0x3ec01c8033068e 0x12a42bf84d903fe 0x6544cc826f095a 0xb605380b9010e)) (q (w 0x342410b822b0489 0x61419088a3006e 0x3ee49485e305ce 0x8b4186851d063d) (w 0x3ea0ffc2e70ab2 0xb9c2f181ff02ca 0x12a42bf84d906de 0x26642ce826f095a)))) (q (q (q (w 0x112c05380b9010e 0x3ee2148195005a 0x91636589630d6d 0x1b6a124c9230f25) (w 0x92452d8715032e 0x270a122c929048a 0x10a415e8553137a 0x12b4254857f09b2)) (q (w 0xdbc2f182e7010e 0xc840f382bc8493 0x92412282d3047a 0x12b407d80410bc6) (w 0x1674127818506de 0x21c4cc85950b3e 0xb422580a70172 0x24e441f40fb832a))) (q (q (w 0x2ec42b5878f0f82 0x84c0a382170456 0x228c01e8037180e 0x178c2a281ff0642) (w 0x29c4cc818506de 0xb9c07d800102ca 0x6542ce802d0896 0x1364043826f0172)) (q (w 0x10a425684a90afe 0x10f421f804a805b 0x1fec5b4883e8097 0x14845e381c881f7) (w 0x69401f885f0ab2 0x23dc0258009008e 0x15fc26c80a708d6 0xb421f84410172))))))) (q (q (q (q (q (q (w 0x12a4043836f0bc6 0x8b44864047895a 0x11c23d83010ac2 0x10a425484ad126e) (w 0xb40c280b9010e 0x1bd2023c36f0bc6 0x24a41598d3d111a 0x6d40e481bb013a)) (q (w 0x243416980410002 0xdbc05380871332 0xd4c42d80cd087a 0x11c000847b06aa) (w 0x12e01680b90852 0x270c01f805f0401 0x6142b082bd0396 0x3360de82170082))) (q (q (w 0x12c066823d0489 0x11ec17d830106aa 0x178c02380010082 0x16544cc824f0b3e) (w 0x10f4220843f0b3a 0x29c214836f005a 0x1d0a016c0b9010e 0x912023c2bb1626)) (q (w 0x10416985e10b3e 0x2572025c24f04d6 0x31744328cb51266 0x12c2cb85cd0b3e) (w 0xf6a023c001008e 0x74413585e303e2 0xb40238df30b9a 0x29c26c80870172)))) (q (q (q (w 0xdbc25484ad0afe 0x11e2c785e0805b 0x12e15d836f005a 0x59a043c4ed0bad) (w 0x35c44e40a7898a 0x2e638587810d82 0x3360948cd30ef1 0xdbc2f181f105a5)) (q (w 0x9c20b2c02d18e2 0x1cc1ef83590216 0x6c422580ef02f6 0xc3410884ed09e2) (w 0xf842c685ad10be 0x17842ad855f0ed2 0x135417684ad0bc6 0x1b6402584a90002))) (q (q (w 0x2c4c1b7802d18e2 0x42e0168c7106de 0x40858b13014d 0x31c41b784a9095a) (w 0x2a0436c40a7805a 0x59e6e680408217 0x1bc0b380cd0d89 0x59e58380cd8082)) (q (w 0x1c740cac46114b1 0x1a320d2c9290d5e 0x6944948423032a 0x12c0b280a7146e) (w 0x178a053c4a906de 0x67465541b59a02 0x1c2c0cec70f0e06 0x2f64020889d0377))))) (q (q (q (q (w 0x12f42aa81f10db2 0x22425484ad0bc6 0x17842c7829b01a2 0x163c2ee41c986de) (w 0x41b78d0111a2 0x87c34341ff81ea 0x91638282018e32 0x29c0e481ff0215)) (q (w 0xdbc638804b02ca 0x369c10740a7805a 0x68c6ca8a27053e 0x29c115802d05da) (w 0x5961158bd08217 0xdbc10785370bc5 0x726053822b005a 0x22a40ffc0ef19ad))) (q (q (w 0x9244a083fa8493 0x1c6427f891c8493 0x1c0438287150e3a 0x5fc1b784a90492) (w 0x6fc0c982ed02ca 0x7240e08c1d025a 0x31fc085802d098a 0x42e57680a70456)) (q (w 0x15e42bd8537094d 0x7262328394837f 0x926382854705a1 0x28240e4899313d5) (w 0x87c124826f8b4e 0xdbc38286870e32 0xb405384d505da 0xdbc137427196da)))) (q (q (q (w 0x29c01684d505da 0x170c10f82d084df 0x87c49c429f8f52 0x4a43c288151032) (w 0x31ea10fc87f053e 0x1aac35186a71bc6 0x14dc15c887f043e 0x178c2c7859f098a)) (q (w 0xdbc254826f0bc2 0x42c1388b6d005a 0x9c60d18a4c843f 0x35b414c81c50735) (w 0x206214fc1a305da 0xae640886c50716 0x1aac351838b0d05 0x1c743198c2885b3))) (q (q (w 0x12a415c82d90252 0xb665b6802d098a 0x2db416c88530975 0x1ea216cc4ad1762) (w 0x1eb452787a50262 0x9c414f8afd05b2 0x29c254821f064a 0x4c6085802d098a)) (q (w 0x87e11682ed1ad9 0x12ec22688870895 0x2f5c01b8b6d06de 0x3004109853b0106) (w 0x4b201bc4ad041e 0x4c411680370382 0xedc085802d014e 0x4c4116821f037e)))))) (q (q (q (q (q (w 0xde01684c5014e 0x1fea085c36f1505 0x4b63fb86c1191e 0x4c638c821b0491) (w 0x20fc42980d70419 0x4c444686cf0f1e 0x131413789290566 0x40448041005a)) (q (w 0x1ea2098c10b006e 0x6fe40a8129131a 0x26cc1358129149d 0x6fc10d82b9111a) (w 0x12a4256812d00de 0xb4262806d0112 0x104098810b0002 0x1c72096c26f006e))) (q (q (w 0x1c5438c86af0716 0xb4262826f025a 0x4c4036810b0002 0xa6201bc0370082) (w 0x29c1b781ab008e 0x11e01680370db2 0x59a085cb070e01 0x12a404481f5008e)) (q (w 0x4c60e68532825b 0x1b6425e812d0339 0x2e42548037005a 0x12b425480470112) (w 0x4b645786ba8173 0x14546c0843f0bad 0xa3c1588934833b 0xef415080d70976)))) (q (q (q (w 0x2bf4583895b0846 0x67452081a50112 0x12a425680b90082 0xdc36c80a706de) (w 0x1a3a05cc047005a 0x84c10b822b17da 0x2dfa0dfc05f00ca 0x2da4206845d080a)) (q (w 0x20546df88190972 0x1e9a0e6c1291026 0x6fc0e6879f09c2 0x1c7c5b441bf9482) (w 0x377438c871d0972 0x1c1c37d87110e1e 0x6fe57e8a41037e 0x300458e81ff02ed))) (q (q (w 0x7361158af9009a 0x6740df8b6d19ea 0x12b405c8001034e 0x29c25e82ed0952) (w 0x11c01680370db2 0x33d40e680888173 0x12ea0cec1a716da 0x32346d541bf9762)) (q (w 0x1b640d380b9038a 0xb417680a7006e 0x2f5c4c3844a839b 0x30041098083065e) (w 0x69c05c84ad039a 0xb405380370db2 0x8ac68882ba839b 0xdc36c81a70172))))) (q (q (q (q (w 0x2e601682ed014e 0x2e40e6844d037d 0x29c17684ad033a 0x2e601680370db2) (w 0x6766e883bd0749 0x4b6382812d0ef5 0x52c36386b10049 0x337c3c241bf8436)) (q (w 0x2cd435741bf837e 0x86c0df81cd8e02 0x22409684ad077a 0x67416f8dd10952) (w 0x40208089006e 0x1b02096c0470172 0x1c2c3c087b30296 0x402384ad025a))) (q (q (w 0xca4360412d8172 0x7320a5c21b0f02 0x22410d814b00de 0x1fda0a5c4ad16ee) (w 0x52c0cec71900de 0x2e40008041025a 0x178205cc047095a 0x3340d2412d9432)) (q (w 0x42c1b78aeb0112 0x2e41fb80010096 0x11c05382ed09aa 0x12a401b802d0db2) (w 0x7243b984ba819b 0x8fc2bd83b7151e 0x1b0406b8b890d32 0x33438587810f66)))) (q (q (q (w 0xfdc00080410112 0x1b6402380b90a22 0x135417684ad006e 0x12ea01bc0a7005a) (w 0x1c2c3608773029a 0x59c0a382d6808f 0x4b40dd80b3008e 0x18e40008041076e)) (q (w 0x12a425686d907ee 0x8f426a84bd06de 0xb417680a7057e 0x375c1c64047806e) (w 0x135411e8c510173 0x11c01b80a7005a 0x1b646098d46808f 0x31e400040cd830a))) (q (q (w 0x8e2096c037014e 0x27620a5c037008e 0x52c2f085e30b1e 0x3320a5c02d06de) (w 0x11845b441a58452 0x59c38c86af0e3a 0x28dc16a81471482 0x52c02581a50166)) (q (w 0xb41b784a9095a 0x4b40238037014e 0xde0b085fe805b 0xb61b78a5d0059) (w 0x852023c22d1985 0x277c369404b9436 0x4b64d38670814f 0x1da42a1414b938a)))))))) (q (q (q (q (q (q (w 0x221415441678a7a 0x24fc3fb41a59336 0x1e2c07387148377 0x72611782d2837f) (w 0xa20e6c4fd16dd 0x23244694029858a 0x1e2c06d86ca83ff 0x1d62106ca1d086e)) (q (w 0x13f445b421f845a 0xdfc17086428473 0x6fa124c3a1047b 0x10dc21a8b6b177e) (w 0x31a2135c43517d2 0xa9c38e426f83c2 0xa7e4aa82718d5e 0x2e32159c22d1ad9))) (q (q (w 0x22215cc2250456 0x34fa162c1470bfe 0x28438683eb00f6 0x1294425885f0e1e) (w 0x46c38d84910942 0x3044938dab026e 0x1c245768713000a 0x196403b80988143)) (q (w 0xae467a88f70142 0xb4c0a382c5009a 0xa3a050c1870572 0x464380854701a2) (w 0x316415d824f04ba 0x224415e4119818e 0x23fc08c82ad03ea 0x17fc38487130466)))) (q (q (q (w 0x2bb417e4119818e 0x18440278c2285b3 0x4dc38487130b7e 0x466063811905b2) (w 0x2e4a161c0770585 0xb1405086d50232 0x24e441d40a1828e 0x1f1208cc7bf0f1a)) (q (w 0xb443e087bd18f6 0xc5425f85b0858b 0x6346b2824c85b3 0x1bc11b41898312) (w 0x115c4d5423780be 0x1b1415087b685fb 0xc865218276863f 0x2d9c02f8c0d0081))) (q (q (w 0x6ac283432f828a 0x1c941278d98868f 0x1c243f489990b3a 0x3c00987cd0f62) (w 0xd56176800905d6 0xd6635284f70d39 0x205441b8d2f1061 0x15aa1b7c807107a)) (q (w 0x246c2c4438b8436 0x32ec644438d87d6 0xdf41c2852c872b 0x23c1c989a486fb) (w 0x1e9c25f87a4811f 0xe665e0878c8727 0x35e21cdc3db0001 0xb4a1eec54d14c6))))) (q (q (q (q (w 0x28d46c243df8a0a 0x71c6b843e18b4e 0xefc0aa84ba87cb 0xfde6c28aa882ab) (w 0x2221fdc5070532 0x2cc4fd44238166 0x12ac05987950f6e 0x10f603f89ee8853)) (q (w 0x2cc214872d1896 0xa0c0578258888f 0xab400b872b0f5e 0x2804345445d8166) (w 0x2cc22e898d0996 0x1cb421484470956 0x109c2ea44298166 0x109e0788045023e))) (q (q (w 0xaf40f3c1e70139 0x2766e1809c888f 0x267222ec8cb1415 0xd46001830106a2) (w 0x20344138c6b0ffd 0x10d2232c4d3099a 0x2cc5b6447b88a6 0x1c3c697871689b3)) (q (w 0x1d4441a44e18e2a 0x1ce434144f19006 0x13ce34d869d0d0e 0x28ac38d824f09c1) (w 0x27541218063098e 0x427980410432 0x10a414e81ad0366 0x1d9c2558003000a)))) (q (q (q (w 0x90c01d82ba8487 0x321c265403b8006 0x1cc45c442439402 0x864488827100c6) (w 0x104000821989e6 0x136400180050852 0x11a263c03b0956 0x262c1db80810312)) (q (w 0x97405984f30976 0x6b410989971456 0x147646483948313 0x353c0e8818901e2) (w 0xec263807f035a 0x273a01dc4d90956 0x265c50084d90a76 0xec196843d0002))) (q (q (w 0x6cc14e8033057a 0x322a019c1b30a0e 0x141c4c684c9175a 0x401982191212) (w 0x136401d843d0082 0x12ac00180050852 0x108c4cb84ba8067 0x1044281403b876e)) (q (w 0x323c2e487df0e9e 0x12dc1c182a70b96 0x1ce438e41898976 0x10f640582199032) (w 0xc00284290312 0x124c21041898956 0x1b1435886bd0d9e 0x12ec25b83830312)))))) (q (q (q (q (q (w 0x265c21184ab08ca 0x1b2c15383668313 0x265c0c488351062 0xc00284290846) (w 0x1b4c3b8871c8313 0x108640588411032 0x6264c681890081 0xc4c1c184930799)) (q (w 0x265c3b684bb096e 0x1b2c35e86d10846 0xe5c36286c30d8e 0x158c25580330116) (w 0x108c4cb89aa879b 0xc0028429079a 0xec0c483cd087a 0x626000898d0956))) (q (q (w 0xcc0c4861f0075 0xed457b82428077 0x6241968a010076 0x149a01dc03300f2) (w 0xa9c65a418986a2 0xb4414c842104ba 0x142148423132e 0x84c10b8d8d0006)) (q (w 0x1e401d81ad1b2a 0x1466584ab0066 0x2c2c0c489a30db2 0x320c25580791b2a) (w 0x62601d81ad0066 0x1db2121cc73052d 0x2004414880f184e 0xfc1878243031e)))) (q (q (q (w 0x6240788045130a 0xec0d68d951b1a 0xee01980790956 0x21dc2918a95084d) (w 0x79c1eb83d507a2 0x1da44848cbd0c92 0x1324022876700f2 0xc517861f190e)) (q (w 0x3c414d825d0012 0x62601d8033057a 0xc43b8bad088d 0xbc26480790012) (w 0x90e2d98a1083cf 0x79c12183d70139 0x322c12e802f00f2 0xcc643850713d2))) (q (q (w 0x141a019c03b0ece 0xce01d80330366 0x33fc389844d0ee1 0x203c36489b711da) (w 0x135426d818d1002 0x1d9c2558033031e 0x141a019c1890076 0xce01d8033035a)) (q (w 0xcc5d48909000d 0xee03f81ad0006 0xec0e28c1d0cf5 0x1fc0d682130066) (w 0x98413e83fa8077 0x6b4002803b0532 0x401dc1ad1a2e 0x336c5c7879e813b))))) (q (q (q (q (w 0x1ae458b89e30956 0xa400180050852 0x2a8a0c4c033013a 0x12445bf87630252) (w 0x12dc1e384370812 0x63610d83c30976 0x29c52f88dd15b1 0x16f4014844d08aa)) (q (w 0x344157829c814f 0x21c410d80a7031a 0x10a425580410052 0xec0198003000a) (w 0x268a053c189013a 0x34d4212418d8a1a 0x135c28980091a32 0xc25680331346))) (q (q (w 0x237419681b3173a 0x21c410d856c8367 0x90e5448cc883cf 0x19bc12186fb0c0d) (w 0x11942a283851086 0x2410d81890ad2 0x132c29484d70a26 0xec02081e71402)) (q (w 0xc00284290366 0x13f425584ad0066 0xcc438818d1346 0xee0c684ab095a) (w 0x984003855b140d 0xfda0c4ca2b1aca 0x140d481891586 0x636515809d0066)))) (q (w 0xcc0028ac307f5 0x6220d4ca2b013a 0x12b40c681a915d6 0xe5c22682568313) (w 0x27421184bb0166 0x6260c483b7095a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1121528812863611072),(12,2028458857761423481440725824118806),(13,136905573974168),(14,79792018896319547550343182),(15,14362787926),(18,247607956904198815313656274958),(20,14362820694),(22,1990871),(24,1094496220117393614),(25,963884132261617799),(27,106114617385105),(29,1121523314701295751),(32,1425454),(33,129756399468738),(35,8892357563211104788655),(36,1053962164874338334),(37,62569069307998211073687698),(40,136904701452441),(41,1121499123834839191),(51,14942272563558670942214),(52,13825065018),(54,12281446447),(56,193138595101796551330933891078),(64,1080966727188471920),(66,75264598438096211040436418),(67,1121523316043743399),(68,12886147105),(71,1121528813870227632),(74,62129655578703),(78,9187442432839349641351),(80,842269347316768798),(83,616566683599762412688632766496),(84,1121528813870252205),(85,15906332845),(86,684626314170916880),(89,1581239),(91,136905507037415),(92,1085496718115086512),(94,14161469587),(95,801723206977347667),(101,15052993570294320398402),(102,70730536107033769406750889),(103,247611886577249404252552691743),(117,9003105606937009897652),(125,9150666037728257966112),(126,932340790511943814),(129,1085496717980950733),(130,37887480772766443279360020708420886664),(131,16107044897),(132,133602945179798),(133,119859251167286),(134,71032878224385271357874344),(135,9150675063626861543596),(136,508950193299922958),(137,8855401038960740999249),(138,990911227583766667),(140,74962034757124696029134880),(150,106113140916257),(152,481939041164943407),(160,156547503143886888008750128474345328361503),(165,12953190433),(167,16711876725),(170,48383813427217),(178,96218610016391),(179,1058470170803470504),(181,80273610948643),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(190,120960977551443),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(196,1121528812259434631),(200,107214464712872),(202,120954399686681),(204,517972787932512298),(206,1080977167783157775),(207,1324114368627269638),(208,1040455770481967273),(210,7158160958848662446218),(218,1040452472483995821),(219,1035923583082487942),(220,1035927981128999046),(221,8855473096552094556231),(223,1035927976699158551),(225,824254950485975175),(228,12953444497),(230,1080992017499258988),(231,1121515062055010352),(235,1026923531659968651),(236,544992735355478071),(237,127557845319710),(241,599233709661055631262449590322),(242,837765199746654346),(244,1053944578930204810),(245,1053944579064422538),(249,127558852329543),(251,842236358814294091),(252,16241877106),(253,1080962878159519856),(254,129207314555053),(255,121510733349058),(256,1080943079768596510),(262,69519949927279535533473871),(268,1117012562409087001),(270,1121529362753675410),(271,1121528812326477993),(272,4132521059414798778384),(282,134156191031467),(283,792726998207422479),(284,128104312660038),(286,17614299415394551720453234350648524870),(290,1080969473349263390),(291,837753099681783832),(292,2150183034105780239313138958794822),(293,127549322223646),(296,7969808679346547925142),(300,19949416089176351397003270),(301,34456821090473678647508998),(305,12550840467),(306,16376553667),(307,136905372663886),(308,62569069307998209798430854),(309,8486430115491096485970),(311,594282250333222840224126910603),(312,1116976274834137118),(313,1089973376620331187),(314,986374638177812536),(315,1089973376486105234),(316,4243192539750297198647),(320,571996610354788220889556443309),(322,1121515062189375570),(335,74961333740315296645193758),(340,873798942822842502),(345,1085474175106539689),(346,136905506881717),(347,8043600134497370824774),(348,810745251450986526),(351,16712081601),(353,6494042131851751071879),(354,614090803521092522910729764896),(364,36574249303445074409611343),(375,100617193595030),(378,6862846396840844943391),(380,14831714336),(382,72845455022299458979495961),(388,117659959230487),(389,69823804402924402805981206),(392,47834058006550),(398,12027736546106405347334),(399,8043645190834743615543),(400,73148129491845996023644317),(401,864787895008952353),(402,118209782292633),(403,391830211689324558),(404,35737819283481),(407,8596943890118533701654),(408,72846304045474638944657577),(409,1035941177416278150),(410,579424854020289055635369484460),(414,1094498968963309715),(418,1121528812863324190),(419,1121523313359118505),(420,905332936777318548),(422,8486466157489234174016),(423,16711819465),(426,9150679552930220605627),(428,70730203876449669356011536),(430,7084198277837396107289),(434,1486237360290627659),(435,4464621020978478514208),(438,468430992672743497),(439,599235523197413105073153507378),(442,9150512907648506642489),(443,1053955576194228362),(444,1053962173196869770),(446,58830449418317),(451,131954348261400),(452,3689767698990916763714),(453,508966136890007599),(454,842236909710958679),(455,1053962166686146591),(457,8634112156672665083962),(458,8412557571358933221526),(460,8634112154473641828406),(461,8486322025807008301209),(469,9150670541882943471783),(481,62127574745120),(484,932350680277409823),(487,133606770819253),(489,1103445137201782871),(492,73148498570792074580975638),(493,8486322025807343861928),(494,8892389113700082729166),(495,1121529913986040001),(496,75264598415572714405855426),(498,128102769434758),(500,75264598451605360051028162),(502,463924643528040486),(505,36574175408367542557081632),(506,12470512453668838203410),(511,981902380739747986),(512,409871551857688590),(513,1089990970819895442),(514,58830449516621),(517,1675405039797813298),(519,842273747646120104),(521,136905372303390),(522,981904030141407378),(523,1121523313292009641),(524,8929278100439849910302),(527,65894353240215193989414934),(528,74962330022141060967235672),(529,12282167329),(545,119310837670039),(546,8633913992245639692430),(558,120958292951208),(562,133055538446437),(563,129207784661197),(564,941330944114745423),(569,136354006221005),(571,136354006220952),(572,299615948062349129858532524064),(573,66526292623430),(578,1085494517279613073),(580,134156727894237),(587,13892272158),(589,596756015787733446905841197195),(591,8412710713539151020189),(595,8597218666330316988586),(608,194620672491619),(609,194621209362531),(612,16242229475),(613,16242262243),(620,12282101793),(623,540489686490611746),(624,70730646931577659638300702),(631,6040436766),(632,9150621006128822747168),(633,981902376712667152),(634,113259563843727),(635,486447589735653418),(642,1121529913986039985),(643,136901748514982),(644,1621361843598311496),(645,891353100192596835057327996998),(651,1089977223501201424),(654,842273747377684630),(655,1094477526070321287),(657,1080992019110232232),(658,1117020816129196200),(659,1117024664621220008),(661,1080925488857841736),(664,136352327729185),(666,129207851778251),(668,71637525718743957326094478),(675,1116998272918429726),(676,16376537323),(677,33853944681727544023728134),(679,8043600154838469697559),(683,1058458625931321514),(686,78617229123606),(688,1080994218401956012),(695,614090803558139187331616596134),(704,130307900137659),(717,1121528264047108264),(720,62129386938416),(721,14765522977),(722,204517216788564),(724,15052993573043099418649),(732,12953264158),(733,8892123343588780810296),(737,9150449853955188408377),(738,50582836731921),(739,9150666030035837517881),(742,120958829871277),(743,1058442131310518414),(748,16308986037),(751,129754922918058),(754,517972787932479526),(755,1751936541212688390),(756,8633913992245169733770),(757,1769950939722170374),(758,75264192524144450668519590),(759,837768498281513018),(760,6711361570),(761,26039058466),(762,1823994135250616326),(763,1842008533760098310),(764,27448344610),(765,1026919682966642856),(766,3350793),(768,7158178972147660243078),(770,132502963724318),(772,2434136767347830231678982132613144),(773,14631010363),(774,7674750846159474008206),(775,12550791341),(776,1085489020795371696),(777,990880438909304976),(778,3285287),(780,10201079841),(781,16711876821),(782,3357703786014794055711),(785,1085481871956377773),(786,131954348597360),(787,1058448728514674830),(788,132506923434160),(789,8043744286519219970071),(790,80273610948675),(791,30226576958603994689978374),(792,3187015),(794,3285323),(795,14942313105852063088706),(796,1085494517749383337),(797,15839486155),(801,17614299407965097948433072918719152194),(803,80273610948709),(806,1121515066753458342),(807,132506990485680),(810,129206173704365),(811,66526695325752),(812,80273610948638),(813,8670956114573656211590),(814,1035908187906162790),(815,1089951383434608754),(819,12550856885),(821,127008761258150),(824,10470162465),(825,1080944184179867760),(826,16711909557),(827,51132592922694),(829,1089973376687399081),(830,599232802376341099175820443793),(831,1116972981198831736),(832,1053922586415644778),(848,810742502202146832),(857,684627416971264024),(858,16711065705),(876,15705358563),(882,1117024664621293736),(889,544999334170386519),(895,66526628208672),(912,1012659133566734209357168435218),(914,819735405792378934),(916,837749804301860922),(918,864771402066083904),(921,9003105606939157643476),(923,927821796849270862),(924,50033617788953),(925,963869287847886934),(927,981864992377716826),(929,1026919683100868776),(930,132505983885488),(932,16175038669),(934,30226576990133590396829762),(936,66526292607008),(945,517963990832963606),(946,127558851780647),(948,130304208887976),(949,990909026748571801),(950,517963990832963654),(951,1094481374629412998),(955,9187564037178396377293),(961,73450656238788712510881960),(974,963872582959571002),(977,118209782390931),(1001,133605831123122),(1008,127005875388569),(1016,47153715167025545955500049),(1022,1094503917571096749),(1038,1035926881885814886),(1040,2028448957264014187375489957748742),(1049,1116943287270490137),(1058,50033081294880),(1059,62127709175878),(1062,126458468450406),(1066,136905506963666),(1067,136354073100408),(1068,1053963273715146890),(1070,1094503917638443206),(1071,8412692696941886718105),(1072,48383880863775),(1073,544999334170386520),(1075,131951059673118),(1076,1089989869227147378),(1078,9187564028380759531673),(1081,15839617219),(1083,8412670175645416308881),(1084,873798944970449034),(1087,981890284365807647),(1088,1531947),(1089,132504104411281),(1090,100617059246215),(1092,117657945956491),(1093,981883686357368922),(1095,16308986003),(1097,12282380311),(1098,6752310054181652938822),(1099,136347495653435),(1101,133053390143579),(1103,1085497266461343889),(1104,4464621016580431937568),(1106,8670951612624034693288),(1107,123615875086320927827550222),(1108,119859250954271),(1109,14831779872),(1110,8892389109301029232813),(1112,30238650343438),(1113,16375980203),(1114,132506923630800),(1116,559606930624056423382736355374),(1117,136904768675993),(1118,136905506832562),(1119,132506923581642),(1120,1121530463808848073),(1121,963850593868234838),(1122,120959232483488),(1123,1040432131049119914),(1124,229),(1126,792729753295634571),(1127,1103507265045233832),(1128,1040432131183337622),(1130,136345415245854),(1131,1117010367546597430),(1132,136905573982361),(1133,14315123807345938333762),(1134,16712098008),(1135,1058448728581857446),(1136,9150670557827942711496),(1138,1094504467595583658),(1139,136905507012824),(1140,8412526041763293757582),(1141,1085494517078286505),(1142,1089970077414260850),(1143,1044962120432017583),(1144,1040432130981970062),(1145,842269348726947979),(1146,15503745190),(1147,12550791307),(1148,504460889471647778),(1149,1053905541636317214),(1150,62870636662092568835793031),(1152,132504104402977),(1153,842269899086766219),(1154,14362001441),(1155,9150670557827942449320),(1157,102816619372691),(1158,132505715417264),(1159,75264524660125464578768974),(1161,6494024117452704669832),(1162,12550856851),(1163,10470228001),(1164,8929287095548503801968),(1165,1531955),(1167,450396248902615046),(1168,544998782736703544),(1170,100617394946216),(1172,1116998272919207993),(1173,16174817449),(1174,1117024663345430617),(1175,62127776071712),(1176,8892389114799325806786),(1177,66528238559257),(1179,71032730812578761746538665),(1180,544971292731113504),(1182,132506923581610),(1184,1802357),(1185,8892253978219376681096),(1188,517967838720778295),(1189,1117027414004408500),(1190,14765433011),(1191,958557),(1192,8486322025257252274310),(1193,3210089283434741751825),(1194,118209782366361),(1195,1099003668102447298),(1196,14765695187),(1197,1080983769819512863),(1198,819754099772031030),(1199,1802349),(1200,66498926902578084607893649),(1202,132505110683753),(1203,284756435391235138336973930502),(1204,75264524642109967430238414),(1205,932341891634372743),(1207,13758734493),(1208,977398781112287406),(1209,134156526633137),(1210,564567458592812481988309205140),(1211,8855301946026721869968),(1212,4464575984431777832985),(1213,66528238821432),(1214,864721918002200606),(1215,1099006963482558494),(1217,1765467132109578246),(1220,73146616795774958712365170),(1221,62128312811537),(1222,16308986039),(1223,136349643128921),(1224,15772115083),(1226,96218407903247),(1227,136353804386393),(1229,100617461899411),(1231,8670762443290964123663),(1232,133606502326451),(1234,1121528813870252208),(1235,12953297049),(1236,106114214764689),(1237,72845455022300008735309849),(1238,72846340898429289400500397),(1239,134702725243050),(1242,129207784562893),(1244,136904767668256),(1245,16375283744),(1247,396364600662482975),(1248,1089970623277113431),(1250,10201727009),(1251,66525755678752),(1252,43432789852177),(1253,106114214731921),(1254,14026473504),(1256,100616656593031),(1257,4243215057748501389391),(1259,252231818991026191),(1261,1998941),(1262,544983387359035417),(1263,16711876789),(1264,132506923507913),(1265,50583440990233),(1266,9187469458284666486870),(1267,133057081778349),(1270,132504104444049),(1272,132504104468625),(1273,1053962172055240735),(1274,102816418201768),(1275,3689767698990849687624),(1276,136904701575337),(1278,1121529913046130869),(1279,8560329705974331457736),(1281,62126769307665),(1286,842269349196734603),(1287,136905372082206),(1289,1121529911972389045),(1290,873798944836411558),(1291,16443203765),(1294,463919145969926223),(1295,133606502260949),(1296,64986847178252377344000064),(1297,133605830877365),(1298,508963388580814922),(1300,1121528814205984976),(1301,12282380423),(1302,1089984369185931345),(1304,8892393607393635139616),(1305,1526756559844163590),(1307,16712098012),(1308,391843406298734606),(1309,8670987648019868377263),(1310,1245217),(1311,1035928531555983534),(1312,119860593377358),(1314,544999332492271641),(1315,134697892724818),(1316,1089998115900416169),(1317,1085494518957547718),(1318,133603213631654),(1320,102265051111455),(1321,252563344724350999822212415494),(1322,1085494518957662409),(1323,14462706768234112671750),(1324,120954399948856),(1326,16309256373),(1327,1121515066954801321),(1328,396364601266618375),(1330,1933405),(1331,8855256858896579870752),(1332,1085494515534741673),(1333,13429734147649268449354),(1334,62128581632032),(1335,8560329705972183711912),(1336,824242854582894678),(1337,1040455772025577647),(1339,132506990485703),(1340,98968060395688),(1341,481935743771099215),(1342,10738704477),(1343,62128581705807),(1344,15772385453),(1345,16175161564),(1346,16712106073),(1347,517961790601289747),(1349,8670987639222433071242),(1350,1085496717980852429),(1351,8892357580805304238225),(1352,9187505488733838868674),(1354,9187505488733100589209),(1355,1026919682631073959),(1356,842273746773524627),(1357,8855364996965287247904),(1358,136905372786904),(1362,522480784801194034),(1363,15839404064),(1365,86321931649169),(1367,136905372663977),(1368,1121529913986039975),(1369,544997684231733304),(1371,8855274888140710928435),(1372,98531217830747915955060808),(1373,299616854830487293131156373538),(1374,121510666248348),(1375,34155844131274919848198178),(1376,1581089),(1377,1103514962096447634),(1378,12953297041),(1379,1026942225639629000),(1380,1040445325121503367),(1382,100059920646177),(1384,1044962120431968425),(1385,990878239953150097),(1390,15839223989),(1392,1116992773347090489),(1393,1094503917571096746),(1395,15089733922307694649350),(1396,1040455771018895529),(1398,15772115119),(1400,102266795941942),(1401,819748596777140255),(1402,133605831155925),(1404,1040428282691068039),(1405,1058466320700547211),(1407,117657945710681),(1408,1085463729074946190),(1410,981884778284761119),(1411,981886985562406943),(1412,391830761847857166),(1413,1085463728604979342),(1414,1044962122311000233),(1415,1080981568514555993),(1418,14765482165),(1419,963872585039945786),(1420,83571004612638),(1421,601707171482019217629267410998),(1422,1040428282691272873),(1423,222109201481812),(1425,1085496717980688559),(1426,1103514961828012178),(1427,62128648749104),(1428,9150670557278186627245),(1429,873796744135131270),(1430,8966135548799832473746),(1431,127005875363990),(1432,7158124910807975280774),(1433,1085495065290580110),(1435,8523413684433464967302),(1436,132502694854686),(1439,1040455773166624934),(1441,8892267488468502978702),(1442,4280162589091381600311),(1445,517946396499173414),(1446,127008760782983),(1447,1090003058870067217),(1448,15704358979),(1449,1085494517279621265),(1450,1121528813870399654),(1451,27112939559),(1452,132502963167313),(1454,522480785875066930),(1457,463918595744325646),(1458,508963937799503889),(1459,355810211233259542),(1460,62128313196576),(1461,396364601467789343),(1462,12886081569),(1464,1085496717980590253),(1465,7674710322557778927647),(1466,1103484724587069579),(1468,111608014168134),(1469,1121528811387052205),(1470,8929021365024385925136),(1472,15052993573043837698114),(1474,517972787999858726),(1475,8412526042313250930856),(1478,98967590600734),(1480,9187564032778806075537),(1481,842272098110210078),(1482,864790096045736000),(1483,7084391996402578030656),(1484,1085474174636761245),(1485,8523413693231168536710),(1486,1094503917571063974),(1487,65893172301802461796417558),(1488,1094503917638443174),(1489,1099011915513651410),(1490,43435675492366),(1491,995415378779332754),(1492,6862977020473640075402),(1493,1117025214175502509),(1495,129207784300717),(1496,131955220938833),(1497,596758131740044746872449204366),(1498,481935193277063238),(1499,481935193277063182),(1500,463918595676708878),(1501,136905372786883),(1502,463919145969901590),(1505,134156526633132),(1508,99516541018265),(1510,1058470170803527855),(1511,1040455770549117063),(1513,7158124922353115865231),(1514,788210208870621214),(1515,96768768532615),(1516,127005875372207),(1518,136905305669813),(1519,8892357585202746769589),(1520,8633913992795529773222),(1522,1085466478122246174),(1523,65289410557456870878118033),(1524,1035941169831927838),(1525,102158438020456770957393938),(1528,74960485014379899432206352),(1530,1121523315976298665),(1531,517946396431925270),(1532,100617126535303),(1533,1053925882802675799),(1534,1089954680358510679),(1536,96768768655499),(1537,1089973376687440038),(1538,14361845782),(1540,1085473625149415454),(1541,129208119345182),(1542,128104850071694),(1543,7158178974346951868550),(1544,127557711364185),(1546,74962256293718160435437736),(1547,873801143792361606),(1548,9664208929),(1550,16712098024),(1551,120958494179382),(1553,7969808679346547925128),(1554,990891434562527385),(1557,8523413676186657964167),(1558,1080994218401956011),(1559,113260167823441),(1560,8744810635517526139046),(1561,96768767614991),(1563,72846414752945283790135462),(1564,121509458231453),(1565,1117010367815032890),(1567,123615100178952994213257222),(1569,15089733908563597926423),(1570,133054799429718),(1571,9187577558970112794774),(1572,9150666051479267508390),(1574,752164366870970471),(1575,8633913992243559088167),(1576,132506923434153),(1577,932341339932188702),(1578,100617462005907),(1579,1121523862846480534),(1581,1058470171138973835),(1582,1116991675178483832),(1583,481939042305957930),(1584,8892389116999019921579),(1585,132505111232685),(1586,120956816400529),(1587,16175038637),(1592,124806650757288),(1593,8412557571359201657000),(1594,1085468127255666827),(1595,1058448728514699406),(1598,873801144329126022),(1599,1058442681200550027),(1600,1085463728873414798),(1604,8412557571358731862166),(1605,8412557571358731853959),(1610,12282093703),(1611,7969682573058819367055),(1614,8117508742071639507089),(1615,127005875388591),(1616,113812338901051),(1617,69823804974949733793865862),(1618,977364692157743238),(1619,7674714826158548066440),(1620,932356183070220359),(1622,544983387358937113),(1623,517946396499173398),(1624,1121528813870309527),(1625,120409946644614),(1626,810742502202212376),(1627,9187523509178924023961),(1628,8486484121854260568154),(1629,100617059377302),(1630,1026919682631098536),(1631,86321931624541),(1632,927840490828922958),(1634,8486430115490425069607),(1635,70729023424472431063023751),(1638,69519950035413760782459014),(1639,963870386016215063),(1640,66526627758105),(1642,8928908745346887942176),(1643,5792966772361025167496),(1648,8043438017558255984671),(1649,131956228186224),(1650,1597596),(1651,131948912058401),(1652,1058470171944280203),(1653,128649974734907),(1654,71032730672954528108724358),(1655,1085495067438088337),(1656,355825057190502431),(1657,391843957598109727),(1658,12886179873),(1659,7932973744041330139274),(1660,211686776753012753),(1662,16711065689),(1665,864771402066083873),(1666,8744810635517526138919),(1667,120408737693750),(1669,113262583201825),(1673,986388379388526609),(1674,126456722931745),(1676,127005875183751),(1677,837770148085809267),(1678,36573695793019427555393570),(1679,74962256293718159898493070),(1681,102816284008587),(1683,3288653839),(1684,73450914551752541345202310),(1685,1085463728873414795),(1686,936862535503691847),(1687,4243233078744281964594),(1688,932341891634380939),(1689,8523413693231168536719),(1690,70729798237268071574225031),(1691,136905574195431),(1692,9187573052624927580329),(1696,8966135553199758000274),(1698,106114684526745),(1700,1085468127255675049),(1701,14351864157160289329175),(1702,873801144329429126),(1704,87971467567251),(1705,7084360466806669058079),(1706,4243233078744281899050),(1707,15369502753),(1708,14351864159359312584710),(1709,70729798237272470224715911),(1710,96768768688143),(1712,3689646084755191750662),(1716,1062978718233125037),(1717,1049465170840576134),(1718,873798944836411561),(1719,69520134529876093897367686),(1721,12953542829),(1722,133603750527158),(1723,3283912302273648320526),(1725,72846414644858892733243558),(1726,9150665975053880131601),(1729,355801964828868625),(1730,1121530462466654360),(1731,1121528812326428817),(1732,128655746220065),(1734,842269349196734606),(1735,119859653066785),(1737,3210089279036695240729),(1738,824254950418817166),(1741,8486322008206566809616),(1742,120956816400531),(1743,355814609212612625),(1744,1094500066327388328),(1745,463901001343385614),(1746,62128581246993),(1748,8892312527214696603738),(1749,1094481374629716102),(1751,15571148995),(1753,106114617417873),(1754,9187573047676253159636),(1755,1085495065356992544),(1758,1053962165746786371),(1759,1080983771161509969),(1761,8892357563211104788625),(1763,105565598990369),(1764,1067432284041068560),(1765,1026923531458642059),(1766,2914833287466285522969),(1769,1085464828585426960),(1772,7158178969948368552070),(1774,131955220422686),(1776,58034896359533268515733537),(1777,9150404794861318774800),(1778,1117013116661907613),(1780,7852458016),(1781,66526359519264),(1797,66526292410400),(1798,12282150951),(1799,8121000024),(1804,136903694704821),(1805,16711589981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec0c484ad014d 0x108c256809c8077 0x107464e403b8076 0x26c43b80c90236) (w 0x11467a8d570132 0x240a384d900f2 0x356a03cc0f10166 0x1e4211409b8006)) (q (w 0xc03e8d6e80f3 0x29e0c38976813b 0x46e5a681b11a3d 0x2d5200bc0171ac1) (w 0x14c20c4ca9718e2 0x9846a0418d85ae 0x6ce1db89648353 0x17c10581f30749))) (q (q (w 0x5cc62f874a83cf 0x269c368416f82de 0x18c28b41f38dee 0xb540a380d7028a) (w 0x2cc3c887750e36 0xf1c55f41f383e6 0x1fe46c988088417 0x1dd425584a90e36)) (q (w 0x7cc3e186d102ae 0x205c0fc889a82af 0xeec065415782ae 0x16a425b84bb0926) (w 0x40ab41f3908a 0x7e651983f482af 0x10e2121c15b1aa1 0x1c6a12bc31508a6)))) (q (q (q (w 0x34c435487f91b06 0xabe0ab81dd1206 0x2f821a8c1df135d 0x18a21c2c1850382) (w 0x270462240b98172 0xf3653684b70ff2 0x5443e18b7d05b5 0xb6e0ab814702a6)) (q (w 0x325c22688ab0269 0x3040ad82db01a2 0x55c03b80730cbe 0x84402f814507a3) (w 0x15721eac2db02ae 0xac43d543f585b6 0x64c149824f0576 0xac61fa81570426))) (q (q (w 0x4d4027849f102d 0x6943d589130252 0x365447680c70cce 0x20a41fa82b10f22) (w 0xf540ad81570fca 0x36544c4829a826b 0x2462158c15b02ae 0x13dc1db83bd0a8a)) (q (w 0x1eac0ef8839176e 0x12a43fc88170252 0x1e440738809095a 0x3440a183d10562) (w 0x55c1ea81cb026a 0x96a09ac6f70d52 0x17c03082130326 0xac60ab87e3028a))))) (q (q (q (q (w 0x205c5d284830b89 0x202425684a90ff2 0xb6c158814301ce 0xaa406882ae8563) (w 0x1e44485839517f2 0x1f9441482ad0562 0xabe09a82db02ae 0x1946c18d770975)) (q (w 0x1fe451688090563 0x4a440b84ab0952 0x22c16d82af0f56 0x19400e4135826a) (w 0x20245be84ad0ff2 0x175c420845307e6 0x13f41a180cb0bfa 0x209c3f183c30ada))) (q (q (w 0x113410b810102ae 0xb6c25c84bb081a 0x1bdc063813a803b 0x7441e822d11da) (w 0xb6c0ab84b90922 0x1842fb401d826a 0x20240938b81114e 0xf1425584ad102e)) (q (w 0x1f8c3a986a9145a 0x23b2030c2db104e 0x8cc115883d079a 0xb6c0ab84b100c2) (w 0x2d3a157c01d026a 0x55c3e18b7d0462 0x56c61288ec878b 0x1eaa1e8c1570456)))) (q (q (q (w 0x8b409488ed162a 0xf2c255883d102e 0x1bdc1e886a9145a 0x7415784b70922) (w 0x7616d8157026a 0xa6c5158ca50ba5 0x2104062827b04fe 0x5a41538791026e)) (q (w 0x1b4416382d10652 0x202425687f8818b 0x12ec3c88bfd1b3e 0xb6c3e183c50166) (w 0x18425b41358da2 0x19ea030c2db0972 0x31447681bd0a0e 0x210403084910dee))) (q (q (w 0xb4419482a70f22 0xb6c0ab808b026a 0x18610b801d0da2 0xa9c4208e1b0799) (w 0x8ac168883d11da 0x1843548b7d0466 0x1b4416d8157042e 0x18442cd4061803a)) (q (w 0x21045ec89df0cea 0xb4419482a70f22 0x3160c381570fca 0x12dc66a844d10d1) (w 0x19d40ca8840826b 0x4dc2488134826f 0x1b4416d80c50592 0x1f0a062c061003a)))))) (q (q (q (q (q (w 0x31603080c505a6 0x22c419482a113ad 0x1f0c6b6879101ae 0x1b440ab87e505a6) (w 0x3144768061003a 0x2da41de8d76803b 0x1845cc883c80c3 0x12ac3fc86f70286)) (q (w 0x4a440b84a91012 0x55c00e860f0f56 0x14ca030c2db0fca 0x2fac18a839f0986) (w 0x72c57386630ca2 0x267c11b806b1072 0x1f8c3a98061028a 0x202425587f9024a))) (q (q (w 0x1eac09488170952 0xb6c0ab801d0c1e 0x1f0c50186a880c3 0x89c1118225107a) (w 0x55c16d801d00c2 0x29a42888c60803b 0x1c6a030c22d0662 0x49c2fb401d803a)) (q (w 0x30fc2d440c580d6 0x172c19f8d1c826b 0x55e0d78a98826f 0x129a0b4c1c515a1) (w 0x115c52c41958ae2 0x13f40f34223854e 0x1cac00b872c83cf 0x2bb43ca87b90f5e)))) (q (q (q (w 0x97c60140178166 0xabe64f8aed035e 0xabc14e8889002d 0x2cc3828101035e) (w 0xf040f3856c802f 0x32843d941e7842e 0x23c4112869303ce 0x11c2fd8b950f82)) (q (w 0x327c3ca87bb04be 0x2cc3af8aed0cf6 0x9be2a4826e855f 0x2b0c13b81790316) (w 0x6bc3d8867b055e 0x5c35d8885193e 0x2f64059875f15da 0x239200bc0b30ebe))) (q (q (w 0x7142fd8b9503e2 0x1eec5d0826117b2 0xabe64f81af0166 0xa7464a826f1655) (w 0x1eec3d8874304fa 0x9be0598c9f035e 0x1a4c25681e70f65 0x9bc11382250f82)) (q (w 0xabc33d80b311e2 0x288414e41e795da 0x79c0f085fb04be 0x6bc05987bb0cf6) (w 0x2f641578c9f15da 0x2cc3af82af002e 0x2cc5ec875e802f 0x79e059875f0412))))) (q (q (q (q (w 0x826539844313bd 0x1ed421c844d0c99 0x29cc1878209167e 0x1d7c0d780170996) (w 0x360a104c0d10166 0x3d438286bb0292 0x1a4c65087b31736 0x3441048c490466)) (q (w 0x17a42fd8003053a 0x1e5452481e70426 0x5c26581af0f76 0x2f5a0f3c0b30ebe) (w 0x31cc14e8c1715d2 0x1eec3d881e703a2 0x1d7c00b84cb035e 0x2cc3af8c9f0166))) (q (q (w 0x51403d835c83cf 0x360c07a89c48413 0x1f43d98b9b0e0a 0x1a4c0688c2b11e2) (w 0x132c0d08c490466 0x6bc0f3820f002e 0x1c12137c0b30ebe 0x3b43da86bb064e)) (q (w 0x2e54137818301ee 0x312411982270d26 0x6840d7820f0f62 0x17c00b84cb1856) (w 0x2cc3af81e711e2 0x1aec10487048343 0x2cc07b80ed1736 0x826068805f035e)))) (q (q (q (w 0x1cc3d981110d25 0x22e4104872d00fa 0x137414181a10b7a 0x132c6158a73061e) (w 0x79c478805f002e 0x1d7c59780b30ebe 0x5240a241a18166 0x234406880ed0d76)) (q (w 0x1fc03e872d04da 0x2cc3af87050342 0x2f6413080468293 0x1d7c3dd8047993e) (w 0x26820f3c0b30342 0x2f3c28f88d11862 0x6bc600872d17ae 0x2cc0d080170ebe))) (q (q (w 0x1f0427e8b648413 0xc3c088426f8d26 0x85c13788ef0223 0x1ecc0f387c10ebe) (w 0x82405986930292 0x2cc349814909ea 0x1d4460e87c48293 0x2cc34983cb16da)) (q (w 0x4443d9832b0f6a 0x1f0412681c511de 0x23c40f686930342 0x1d7c0d781490426) (w 0x1d7c3dd80470166 0x17a2088c0b30342 0x1eca0a4c05f149a 0x1e5438280650792))))))) (q (q (q (q (q (q (w 0x684349814903ba 0x44402f88f1035e 0x5e05980170ebe 0x8ac5ca8261193d) (w 0x684059875f044a 0x2cc3af8bd9002e 0x4461c2857a802f 0x720a4c147013d)) (q (w 0x125446d41a1973a 0x1943c041dd8926 0x1943fd41e78d1e 0xba45e641ed8d56) (w 0x2bb45e1420985da 0x8a44fa8a170462 0x1aaa114c60f05a6 0xf7a0a8c71d02a2))) (q (q (w 0x35cc2d38bc3016e 0x12444dc426f857e 0x35cc4fa82d3038a 0x36142da82d5028e) (w 0x2c9405a8612855f 0xb54169823b0576 0xabc2f0867513ea 0x9be6b980b304de)) (q (w 0x1a0c3558d9b1959 0x1c52157c14500c6 0x1abc380871d12f2 0xabe05982af05b7) (w 0x1fec3608cc51959 0x22ac4a642ed8f02 0xb540a389970576 0x8ec169432784de)))) (q (q (q (w 0x1e12157c2af0477 0x1ce4176832b8956 0x51c15786b716ce 0x35cc19389f505aa) (w 0x8a402082db0612 0xabe059801f04de 0x2c2216dc24105a5 0x1ce4195406380c6)) (q (w 0x7c35b82ed8e02 0x43c13e8bc2864f 0xbb400f410f8576 0x2cc193878085db) (w 0xc245b38700864f 0x1d6c19382d5028e 0x1fea193c2290166 0x1bc0c986c1195a))) (q (q (w 0xaf429b81450cd6 0x25c0498581076a 0x27d42ec810f05a6 0x8ec293834b0082) (w 0xabc19381470612 0x7c1148d7304de 0x8ec4fa8add0166 0x14dc53740939ae6)) (q (w 0x2b7411480b3057a 0x9bc4fa85d9021e 0x8ec04982af1ae6 0x24e16d815f0daa) (w 0x1a7204bc7630e1d 0x1b12031c73900c6 0x379404b80630ec6 0x8a400f81630082))))) (q (q (q (q (w 0x265c04981470166 0x18e2ec801d04de 0x35cc031892b13e9 0x12ea031c0b30612) (w 0x265c049814710ce 0x2e6a031c06304de 0x33e427940978006 0x2cc0a38041199e)) (q (w 0x379404980630452 0x9bc114809302c6 0x18e114800105aa 0x72049c4db119d) (w 0x193c021410f8b3a 0x36bc3ec41638af2 0x8ee1f184368453 0xaaa137c8bd0039))) (q (q (w 0x183c02042ab8c42 0xb6e54889de855f 0xc9e41d8bb71031 0x1be2195c9150f25) (w 0x39c195433f9b66 0x12a44058531028a 0x17c38e84f5067e 0x1dc039867e8657)) (q (w 0x1e4c3078394867f 0x20b46c180d101ce 0x54435587fb0e3a 0x12a4405832b067e) (w 0x17c1df832682a3 0xcae0a88aed0ff6 0x6360a382330319 0xc9c0c683bd107d)))) (q (q (q (w 0x2bb40a887fb00be 0x12da0c6c32b0d56 0x77446d8a7b080e 0xee41d380270bce) (w 0x17c19381450776 0x1c743ab882b0fce 0x20ec0a8881906c6 0xcfc05287fb15da)) (q (w 0x9e0c6832b0d56 0x25f2016c02d0039 0x5462a387050402 0x175a0c6cd8d1911) (w 0x186435d4201981a 0x2f6413082b8864f 0x354c15c432b993e 0x12ba19fc2250456))) (q (q (w 0x23a21a5c00100f6 0xaea1aec22b044a 0x263400f43858126 0x1cc02e43958052) (w 0x1c2403787c8873f 0x11846f48a448783 0xf2658c871c878b 0x7213bc57f04ed)) (q (w 0x16ac00e426184c2 0xf462d7801c879b 0x721eac5950039 0x131400e43df8b32) (w 0xfde2bf84ca87eb 0x721fdc58f0039 0x163400e441d8b26 0x100e2bf8402884b)))))) (q (q (q (q (q (w 0x72213c5a70039 0xff400e43f987f2 0x9ce2bf827287fb 0x1322136c26d0039) (w 0x15fc4a544298afe 0x110e509801c887b 0x72223c85d0039 0x287c00e44578fa6)) (q (w 0x1316399801c8987 0x7215ac2b50039 0x2c6c00e44c795ea 0x132e447801c8993) (w 0x7226ccc1d0039 0xfa400e44db965a 0x13ce51b801c87d3 0x72281c8dd0039))) (q (q (w 0x27f400e45179446 0x2de05b801c8a3f 0x72290cae30039 0x3ac00e45379a72) (w 0x14ee3fe801c81d7 0x721e7c3cf0039 0x15fc4f345599746 0x157e558801c8abb)) (q (w 0x722b4c57f0cf5 0xc400e433d867a 0x15c66d5801c8063 0x722c0c98d0039) (w 0x35d400e458d9b42 0x16463b7801c8b1f 0x72282c5050039 0x36d400e45938f06)))) (q (q (q (w 0x165e42a801c8b2b 0x72132c2650039 0x15fc33e459991ce 0x16762ec801c8b37) (w 0x721ecc57f07b1 0x15fc10e44898912 0x216042801c843b 0xdba20cc57f0831)) (q (w 0x297400e436f8afe 0xd561aa801c8b4f 0x72190c57f0641 0x6a400e43e187c2) (w 0x78e2bf81e28353 0x1082232c57f08c9 0x15fc56144218afe 0x11e023801c8aff))) (q (q (w 0x722d4cd290039 0xcac00e41098212 0x761ca801c8657 0x321cacde30d25) (w 0x7a22d5c22b044a 0x2f7a2d6c18b162a 0x12fc297418f831e 0x13dc65c852e8b5f)) (q (w 0x16c622988188a5f 0x1e022dfc2a31695 0x18aa2eac78d09ee 0x15aa2ecc0d111a2) (w 0x2e122fec71910ce 0x2da43cd44ff89fe 0x22ac60f45ff8f52 0x181e22686b7029a))))) (q (q (q (q (w 0x12dc19c85e703b9 0x1dec0a988610c23 0x1df43918787134e 0x12ea309c6dd089a) (w 0x1d8c06f80e50c22 0x37c30982b68c23 0x113400f876301ca 0x1dea309c7850e02)) (q (w 0x187e36e8153134e 0x113430f8a7d096d 0x1c0430387010dba 0x2b3416a877a8c0f) (w 0x93c1ef461f828e 0x18ce1fa84888c43 0x25ea31fc3e307a9 0x292a320c7ad0b86))) (q (q (w 0xf9408f464594ee 0x33cc5a5870287cb 0x192e0e98d308c93 0x193e0c281d107b5) (w 0x1cfc394812918a5 0x52e0a58b6c8ca3 0x197e004800f1a05 0x19ae000834b1615)) (q (w 0x19be04481471aa1 0x271233dc01312e9 0x51c33789f11aa2 0xc340278ca68cdf) (w 0x294233ec241151e 0x19ea345c0ef00c6 0x1264375868b0186 0x1d12061c0130cfa)))) (q (q (q (w 0x30c48b44998482 0x51c33884990dde 0x19bc36a866f19ea 0x33d44f886708187) (w 0x13c5b94499828e 0x2337cb6d0112 0x224337867b8466 0xc345b68a8f16da)) (q (w 0x128c25280c30cbe 0x2db2061cac10932 0x1312337c0890cf6 0x34542ed8d0b13a6) (w 0x2d4c2be8cef0db2 0x11ac1a989050cde 0x1284387844d13c2 0x2a3c252830d0112))) (q (q (w 0x12645b684a30e12 0x308c5f2457d8186 0x2a3c027857d0146 0xc340a38b6d0112) (w 0x128c25280c30e12 0x269c48040a38932 0x28e46484990146 0x2aca061c5130b31)) (q (w 0x167c310449988a6 0x12e433b86428afb 0x1e1c25d844f08a2 0x7c23e861f0efa) (w 0x176e29483bd0952 0xc32310c0e51041 0x40c2a684c30c8a 0x190e3c4877f07ea)))))))) (q (q (q (q (q (q (q (w 0x1d444e383b90c41 0x1df439187870f26 0x1886254801f0c3e 0x188437f84091439) (w 0x7c30f879311ae 0x278446044098952 0x10242a683e9084e 0x176c3c786430f16)) (q (w 0x10263bc87890efe 0x7c218861f14cd 0x2cda2edc4090952 0x136c049800516e2) (w 0xc341fc84570ab2 0x7042ed81030a1e 0x1e2c1fa81a1088e 0x1dfc204830f062a))) (q (q (w 0x686254801f0f12 0x8344e983e70e99 0x25a43be87870f16 0xeec3c7893107ee) (w 0xe0c2268397077a 0x1dfc548801f152a 0x2a44176420d8f12 0x1dfc3c48a950d6e)) (q (w 0x12dc25d820d0f02 0x1612106c61f089a 0xdb2176c3e70822 0xfac55c436d8682) (w 0xef43a4878e8813 0x17241a08aba888f 0x12b43c0450f8b96 0x1a3c310c3bf0bb7)))) (q (q (q (w 0xb540ae815f08ee 0x113410684bb0dba 0x184415b415d8c3e 0x217c494850e8c87) (w 0x1c040ae8643003e 0x12ec10684950f26 0x1e1c2268785096e 0x1dfc30f877d0e46)) (q (w 0xd043a6415d8f12 0x1e1c49489210b96 0x12dc25d83830efa 0x143e3c9861f089a) (w 0x57c321cd130d1d 0x1dfc42f86070a1e 0x57423e86dd0f12 0x187c22684bb041a))) (q (q (w 0x181c0ad864282bf 0x57436e815f08ee 0x834226861f0976 0xc1c180897082bb) (w 0x1294223415f82ba 0x57c2ed815d0dba 0x57e30f844d0976 0x15142a981cb0ba9)) (q (w 0x1e1425285e3057a 0x57436e84ad0952 0x111e119808e841b 0xc1c180820d08e9) (w 0x188425d420d82ba 0x57430f844d08e6 0x184c68984ba88e7 0x56c347847308da))))) (q (q (q (q (w 0x1b7430f844d041a 0x8cc4b0420d8c0e 0x2da41df878f0d1e 0x12ec1db84b70922) (w 0x1b74683844d0c3e 0xc1c180847502be 0x1de43808b0502ba 0x834578415d841a)) (q (w 0x57c254878482bf 0x3034474415d82ba 0xc1426b89fe82bf 0xc1630f8a9a841b) (w 0x83c69981d507ed 0x6bc5c383078426 0xbec293822888e7 0x1841fb83308453))) (q (q (w 0x11d6576800080c3 0x32ba23bc0c71555 0x34dc05342cb8596 0x2e6c0f083f689af) (w 0x832287c8f51662 0x114090420d89aa 0x176e58b85fe89ab 0x11ca00bc06d002d)) (q (w 0xfdc699406d841a 0x836107821303be 0x11ce151845306cd 0x1c3438e8453086d) (w 0x1d443b83b48c0f 0x188627e856c8c27 0x1f02309c8c90c25 0x25641ff464382a6)))) (q (q (q (w 0x12b425580bb174e 0xffe21285e08177 0x184c1b5860d0619 0x1d6464887700ea) (w 0xc32018c4030061 0x2324008430d9192 0x36464800c8023 0x2a42003c8c9000d)) (q (w 0x2324498436b9192 0x127e464849e884b 0x2b1a306c8c91529 0x23245c346139192) (w 0x19be4648c8a8c8b 0x32f21f4c8c907d1 0x23240eb467b9192 0x126e464849a83af))) (q (q (w 0x372a2c6c8c90b19 0x23246e1467d9192 0x1a364648bb28d17 0x255a349c8c9151d) (w 0x232408246999192 0x1a9646488e8820b 0x17ea2c9c8c90b25 0x232443b45fb9192)) (q (w 0x1b26464890e8d53 0x2a5a19ac8c90669 0x232404246d19192 0xf8646483e0810b) (w 0x32da0c4c8c90311 0x23241ae46db9192 0x636464818c86bb 0x11a05cc8c90171)))))) (q (q (q (q (q (w 0x232416d40479192 0x16ae46485aa85b7 0xf520afc8c902bd 0x2c40fc46df8b3e) (w 0xc545de843b080e 0x1b620fcc14500d6 0x28460c4085810a 0x16f42da897e8ddf)) (q (w 0x1bde15e81df0316 0xb42337c66f0a0d 0x39c60246fd8512 0x18a38dc7cb0e27) (w 0x253c2c2471f805a 0x12b425487c71b7a 0x1c7c17182e500c6 0x4c4020471f8a52))) (q (q (w 0x4c63cb82e505c2 0x15e41d383ad0f8d 0x2d44108854500be 0xb8416f85330396) (w 0x1f3a396c52905ca 0x1cb2397c7070252 0x4c638f81310462 0x14cc0e58d5d074d)) (q (w 0x1c7e17282e105be 0x151449c8a290fcd 0xe845a883b7011a 0x14a417082df074e) (w 0x8cc34a81310f5e 0x1c1a046c71f042e 0x10417082df19e2 0x10ea046c7c7011a)))) (q (q (q (w 0x12b438387cb01ce 0x23617182df011a 0x2c32098c4ad0e35 0x14462888b1d18c2) (w 0x124425084870f9d 0xb8c170854d0bc6 0x2292046c08d0fb6 0x234371471b94d2)) (q (w 0xb4410b80b8811b 0xb944a446e38546 0xb7c678471f85c6 0x1cc63e3872d85c2) (w 0xb43e587130e0d 0x1e5a38fc71f0e27 0x1c4c214871f1646 0xb942744713811a))) (q (q (w 0x1c4c3b0819705be 0x13a2389c08d0fae 0x30120cbc761032e 0x138c14484fd1176) (w 0xa843f386bd09d2 0x1f5c17282df0546 0x30cc1d34289811a 0xb9417082df09d2)) (q (w 0xe840d9852c8e3f 0xb9417082df09c6 0x1f6c04687d70367 0x56416847338e26) (w 0x1a542bb82170512 0x138c27e857507ae 0xb94296854505be 0x2343eb87130fb6))))) (q (q (q (q (w 0xa2639987c705c2 0x15dc14482310f5d 0x138c29684fd0a8a 0x1f6c17282e105be) (w 0x65c04687d70e26 0xb9416f808d0fae 0xb8c16f847a811b 0x4c60988706832f)) (q (w 0x1f1c17082df108d 0x2343ef81310513 0x2342c0877c811b 0x1f7c25582888263) (w 0x11ee2a88d688513 0x11ec2a18d4918e1 0x1544159867a8aa3 0x2343be82dd08f6))) (q (q (w 0x46c986bc85bb 0x11ee25587c70ec2 0x2dc2268a1d0fad 0xb43e582e3056a) (w 0x2214136862c8aa3 0x115406886bd0536 0xb741b98435180a 0x1f1c17182df0aa2)) (q (w 0x1ebc0a9847b0956 0xa24046877d0166 0xb7601687cb0e0e 0x1f1c0d980470fad) (w 0x1ebc0a9847b0956 0xa24046877d0166 0x1f6c01687cb0e0e 0x65c3e541b385ba)))) (q (q (q (w 0x6cc3f34197805a 0x8b41094197832e 0xa2626384c48367 0x316c2c983af1751) (w 0x14dc539851f02ce 0x1cba16ec1af07ea 0x4c60988797032e 0x4c417182e50b15)) (q (w 0x65e049829a8263 0xb7c256843b0f95 0x8cc34a42e385c6 0x54c0a2871f00ca) (w 0xb8c3e387af0e0e 0x2343be80b30fae 0xdcc42387de86e7 0xb8416f82e30f8e))) (q (q (w 0x4c4127889486e7 0xb7c1b980d1075f 0x1f5c046877d05ca 0xb9416f83ae86e7) (w 0xb8a172c08d0efa 0xb943e382e381a2 0x1c1c1b987610e5a 0x93c14d42e58fae)) (q (w 0x1df4171813106e7 0x1c1c3988131811a 0xb444ca814485c7 0x1f7c5858694875f) (w 0xe9c42383bf00be 0xb7e17082df0742 0xb7a170c4df0b41 0x1d84046877d035e))))))) (q (q (q (q (q (q (w 0x1f1a046c2e505c6 0x33b2046c08d0262 0x5d2098c1ad19d2 0xb7e17f845704da) (w 0x512171c08d1885 0x2240f982e3018a 0x1c1439587b90d76 0x18d430140c5811a)) (q (w 0x14cc1c0812f06ca 0x98c5cb412f8b5e 0x162467e876285cb 0x6ce0d381b286cb) (w 0x12ba1c0c6930af1 0x2043d44435805a 0x115e47c85ca8103 0x1aba23dc5b70619))) (q (q (w 0x28f425b44c79066 0x278a26fc4910792 0x6140864551932e 0x15d621389ba821b) (w 0x96a2bbc62f086d 0x4c32f425b811a 0x99404284c48b5f 0x140c21384d908de)) (q (w 0x17c1004085805a 0x460684d88403 0x83c11a8594898b 0x140c213855f08de) (w 0xb426283ad043e 0x40428537086a 0x8d41168504846b 0x21600080850a6e)))) (q (q (q (w 0x8d6068829d0611 0x14540d585ed09f1 0xb4213801a8357 0xb4144401b810a) (w 0x1a9c0ac8938810b 0x56641f87c10f1e 0x92144c5f903e5 0x80c0b686fd0f0e)) (q (w 0x80e0468b6700de 0xa22262c08d1a95 0x8c5294289811a 0x51421d8451024e) (w 0x141604683eb0ec6 0x183c6ec826314f1 0x155a29bc2bb057a 0xf8436c83530c26))) (q (q (w 0x122426c85031166 0x2a0a1f0c42709e6 0x6c2c643dd87ba 0x15661e885588aaf) (w 0x89c58087690af1 0x4360fe810c8b2b 0x5b40b983ed0e8d 0x33041008a3887db)) (q (w 0x140a2dbc78109de 0x15a400045ed889a 0x184e3a8871c8c07 0x1d42316c7510ff5) (w 0x12a401486f90ce2 0x1b9a31ac4ab185e 0x89c63146958956 0x1a9e55789df0d42))))) (q (q (q (q (w 0x12e423e86ed0711 0x19c425d844f08a2 0xe2604684a90052 0x11c430681ff0eed) (w 0x2ec41df86a70d2e 0x42558389076e 0x1b521c4c6950c6a 0xa425586e70fe2)) (q (w 0x18d61c486710952 0x1a12338c4550975 0x283c6ee46358c6a 0x352c0ee46958956) (w 0x23425d84b70776 0x77419d8bb48d7b 0x236a258c08d0962 0x12e453d83bb080e))) (q (q (w 0x1af44228d4b0962 0x1fcc68a8a3b105e 0x12b400088110852 0x6fc00f84a9005a) (w 0x206c3a3878b0e2a 0x7042834407811a 0x295a373c5d70963 0xe8c1d385eb0776)) (q (w 0x1c1e046814501c6 0x23e2389cc551a35 0x8bc3e0471f8776 0x1cbe1fe826e8e5b) (w 0x14b4530837b0a95 0x2c1ad83770a66 0x123a1bbc08d014a 0x1cbc496837719c6)))) (q (q (q (w 0x12a440387f7106e 0x12ac1fe810f097a 0x34414b878e86ef 0x20fc4968257137e) (w 0x13a40c9826f100e 0xddc1fa88310376 0x1fdc1fe810f097a 0x1c6425488070956)) (q (w 0x9be245813a8377 0x11344df83171ac1 0x208c3a784270ba6 0x132c3d484ab0fee) (w 0x1c640dd826d0f1e 0xa5e04684a9100e 0xa3c36786250b8d 0x1c643c780e713ba))) (q (q (w 0xa5c41f84a9100e 0x6ee0dd824f04da 0xa0c2e382a5070d 0x39c127828f107e) (w 0xa5e25488070e32 0x174c2e883530d31 0x21a9c013052e 0xe7425d4377988e)) (q (w 0x514587837b8872 0x54c40386cf01b2 0x89427a8ba8870f 0x1b6005806d035e) (w 0x2ec4248815b0641 0x24b43a884b70dea 0x54c1c38377107e 0x2cc607825f0f82)))))) (q (q (q (q (q (w 0x201c38c83530f1e 0x6ec25584a90fee 0x1400580131656 0x414027849e84bf) (w 0x10ea082c15b0642 0x9ca145c5e50516 0x9ce0dd825f04fa 0x1c640ce83090289)) (q (w 0x2c63e8001020e 0x10425580050026 0x2fd45ae8830820f 0x20dc1fb8093052e) (w 0x12a40838aed0c1e 0x6ec127825f0b3e 0x4c0058c7d0f1e 0x59a083c2bb000a))) (q (q (w 0x161c25f883704de 0x24c03688310852 0xe1c0008cbb0dea 0x93c38c81bb0fee) (w 0x2c0098b2b016a 0x97c2cf827d000a 0x2cc3e084ab0952 0x2fa036c10704e6)) (q (w 0x6ec37a85890182 0xdec45840bf80da 0x5343e080b30f1e 0x1b3c1c38b0f01b2) (w 0x67640387190fee 0xee418a86770971 0x17dc30b8b81033e 0x514035837b0bea)))) (q (q (q (w 0x21e212fc08d16ce 0x1b4137c00b0026 0x1b625584a9033a 0x1bd44d3864304bd) (w 0x1e3c12980e70526 0x12a4403819d00da 0x208c3a780a50e32 0x41c3d484ab0fee)) (q (w 0xd8c535406d8376 0x67604685f6820f 0x18da0ddc08d0e99 0x23446d4273811a) (w 0x32e04680ca852f 0x17aa15dc08d0bcd 0x2343904321811a 0x506046814086a7))) (q (q (w 0x35621c3c08d123d 0x234033448b811a 0x11e6046847880cf 0x3582012c08d0049) (w 0x23400c44e9811a 0x33e04680ce8033 0x2e0227ac08d0c11 0x234038454b811a)) (q (w 0x82e046820a80e3 0x9620f9c08d03e5 0x23409b4259811a 0x77604681dc826f) (w 0x184209ac08d0269 0x2340fc45e7811a 0x7e609382ba811b 0x15f62e4857d051d))))) (q (q (q (q (w 0xd601e80350769 0x2e9a01ec2ad0051 0x61c06640318062 0x17ae1e58690819b) (w 0x313202ec1d300b9 0x17d62eb871309fa 0x19dc228844f0375 0x9822fbc4b910c2)) (q (w 0x1f8407685fb0a1e 0x6ac68c8b2f17b2 0x425488f1035e 0x1d4438f85ca8c13) (w 0xaec14b461182a6 0x17e62fc80ca8c2f 0xad422180bd0829 0x1f44788428882b))) (q (q (w 0x152a221c1e118b6 0x18de1a986258cee 0x10da321c0e10862 0x36c522828f0b06) (w 0xe0c3174699854a 0x12dc011862f8672 0x10dc0a688b10ce2 0x160c147471381b6)) (q (w 0x2c2a2c1c2a30b92 0x18fa38fc1af00f6 0x18fe4318a1d0b3e 0x208c2f984c50e31) (w 0x339c3e045f38e9e 0x30402286728e43 0x1cbe0ad811d0242 0x78432a839f0499)))) (q (q (q (w 0x1cc615d81dc873f 0x3782396c2330e59 0x1dac044473380ee 0x5223a1c14719ea) (w 0x59a0a4cb6d0e66 0x1094091474598e2 0x250c17f80c90247 0x2245b6804d19ea)) (q (w 0x52217fc22d028e 0x1d265b6865f0d26 0x1d2400980c10245 0x33d4026894305fe) (w 0x51c1168b6d0112 0xbac0bd84da809b 0x39c384412382ee 0x19642548ce085ff))) (q (q (w 0x94c14982ff0052 0xb9c27d81930e52 0x7aa17fc17b02ee 0xbfc3bf8a731516) (w 0x5dc17482e702f6 0x7ac29d81e485ff 0x5ec17f812314e6 0x48e0bb82e905ce)) (q (w 0xab4323816b0be1 0x1ce446141e58246 0x12b439f86b30cb2 0x1041e084ab0002) (w 0x19740e587251b46 0x7ae0bb804103ca 0x1acc32f86711185 0xed400084ad076e))))))))) (q (q (q (q (q (q (q (q (w 0xa7217fc2e905ce 0x17c102819301fa 0x3f6059804105fe 0x1cfc5b382e303e5) (w 0x1acc58488c30952 0x191c0b580010cbe 0x1cdc05986590082 0x72c0bb81eb01fa)) (q (w 0x72c0f580fd0782 0xd5207ec04102ee 0x7440c8801b00c6 0x1cfc13e82f5005a) (w 0x5ec255810f07aa 0x3f40bb865905d6 0x14ca016c1770f92 0x82434084bf03ee))) (q (q (w 0x72c39f81290f32 0x79432e802d0cb2 0x1f24255817701fa 0x77c17a402d82ee) (w 0x5dc0e58d550fba 0x79432e802d01fa 0xb41cb84350e7e 0x64c2f2402d8e12)) (q (w 0x123c2508ce481fb 0x5ae0bb82e905d6 0x1e3a016c177005a 0x374c6ee4177956e) (w 0x1c020c8c70b077e 0x24c51f41e58652 0x131c0f28a9d0ba6 0x8fc00087050d5e)))) (q (q (q (w 0x377434382330482 0x12dc25c844d077e 0x24e10b84ad0e16 0x12b404981910971) (w 0x6460f88a648127 0x13e412789910831 0x112414c8d1b02fe 0x6f40e280f701f2)) (q (w 0x12b421a8b8d05de 0xb4207bc7090952 0x253433a895504e2 0x2cc382821701ee) (w 0x12440c885e10b3e 0x30242fe40f78126 0x1aba07cc217158a 0xb440f285471176))) (q (q (w 0x2e340e280f90e0a 0x6442a286d5042e 0x3e607b809314ca 0x24e435789a70e09) (w 0x3e433a871d1266 0x124410b85e10b3e 0x3dc38080930daa 0xd24018844a8127)) (q (w 0x117461c84a308d6 0x9c414f80f5018e 0x61c38484a9095a 0x129416d40318f46) (w 0xc42a340f78cea 0xb44163870901ee 0x113425d40318daa 0x175c2588a5e81f3))))) (q (q (q (q (w 0x104c6ee80f90323 0x137c52c40f9895a 0x3e438e82710792 0x377431040f9864a) (w 0x1c7459c88bb0e32 0x1c040f289390d5e 0x12b40188b8d01f2 0x113427e81da8063)) (q (w 0x3e65b4856d1142 0xc430287191bba 0xc604984ad0e16 0x6f638c8ddd125d) (w 0x71625d85b90791 0xb5c0b083c50d5d 0x1c2c0e283bf0d0e 0x104c59c80b30e02))) (q (q (w 0xc438281bd0c0a 0x1c12018c093095a 0xd0c2fc416185a6 0x125453285450ace) (w 0x1c3c5b484b90926 0x1c646ee86fb0e22 0x6f625684a90e16 0x158c37d87110441)) (q (w 0x71402f8ba4838b 0x40e581f50422 0x1242a286af09ee 0x1b8c0b183c50e2e) (w 0x1c2c38787090e02 0x5863028b3902c2 0x72c25f88c70e29 0x1c5c02484f70a5a)))) (q (q (q (w 0x1c240b185450a9a 0xa2435740498e1e 0x1c2c38780490002 0x58421a86fb0e22) (w 0x12a40498031037a 0x13b446f4031895a 0xdac54e40499476 0x24da047cbbb011e)) (q (w 0x325a049c5110852 0x177c38d416199ee 0x77c49e854d0852 0x30e40c74163915a) (w 0x7161138b98837b 0x76e25684a91481 0x12b40ed82ad00d1 0x76e0ce81f280d3))) (q (q (w 0x35406987230f0e 0x672069cb671b9a 0xb8c0a2806b024e 0x796391878703e6) (w 0x7ae34f868903b5 0x1ac06281271b66 0x7946cf88b10542 0x7de08080d30082)) (q (w 0xc7c0208db30d39 0x153c3c28b671b06 0x1a720fbc10103ee 0x360c18f80410392) (w 0x4042a7878516ce 0x1b5c09381da8393 0x794458806b0dda 0x3120e4c1f70392)))))) (q (q (q (q (q (w 0x84c1d781eb045e 0x17c035819304aa 0x367c4588291051e 0x34c0f2804101ae) (w 0x8bc3db40c58202 0x1a740c98213075e 0x360c148804100be 0x153c3c28b67028a)) (q (w 0x31608081c9018a 0x6b46a684e90f3d 0x1cf440687d1075e 0xe1a069c0b30f6e) (w 0x514035873d101a 0x35e254803100d2 0x4940ba81d70f3d 0x1f440d680d7014a))) (q (q (w 0x17c6c1869d1b2a 0x3145b38041028a 0x12b421a803100d2 0x110432640d78952) (w 0x141c14e81c99a36 0x34c153881901ae 0x2d9c0a2804100d6 0x1a406280b30f6e)) (q (w 0x12a425684350062 0x24841dc81ba81a7 0xa9c66884bb138e 0x20340808819131e) (w 0xa6c12e88a901ee 0x31405987b70fa2 0x12a4256843500d2 0x35e01880d301a2)))) (q (q (q (w 0xee41d1837f0971 0x1cf4406813481ef 0x156c445413581aa 0x20642bc857b0a36) (w 0xedc34e89ab1b52 0x2da425d8155102a 0x50c06b80f7026a 0x1a406280b30f6e)) (q (w 0x34c25484ad086a 0x1ac0fc40d38062 0x102a06bc2e3028a 0x19e406b817102e6) (w 0x21140f98273052e 0x4d622f845b08c2 0x514094806b04b1 0x354094825883af))) (q (q (w 0x161c2c283f103ae 0x4d426984cd0e82 0x12042c240d58506 0x1d3a09ac4d3099a) (w 0xa5c06b816f1506 0x124c1dd813503e6 0x12dc5b484bb0922 0x314069884501aa)) (q (w 0xc425484ad086a 0xfdc52a40c580d2 0x12b421a8a83037a 0xd1c20b40d38952) (w 0x315c177818881ab 0x269428680a91962 0x2cbc28381c881af 0x12a42568435035e))))) (q (q (q (q (w 0x920c4c001026b 0x31435886c70436 0x726018806900de 0x23c1a785730085) (w 0x1040e486cf01ae 0x62435f8017026a 0xc641d34043818a 0x49c33682bb00d6)) (q (w 0x1b341b184bf020e 0x1b1435886cf07ba 0xc344b78cb4811f 0x13d430d8191066e) (w 0x2f74249844d0d5a 0x23c2b18a6d16d2 0x1b1c35f86cb108a 0x35e21485bd0d8a))) (q (q (w 0x35ac22580bd0439 0x3d444288bb08da 0x10ac02180d70002 0xc425484ad086a) (w 0x22a2021c0c500d2 0x154048815b031a 0xc0c20d811d023e 0x15644280bd0806)) (q (w 0x9ec154867d04ed 0xb9c1998349016a 0x255444280550896 0x425484ad086a) (w 0x156018832501ea 0x15400080f5165d 0x24621e89da80ab 0x1244048894d0535)))) (q (q (q (w 0x3d402a844d096e 0x10c25484ad086a 0x10a45b4808e80ab 0x11642fc40918d96) (w 0x211435886c70122 0x24636986c5138e 0x2da41f9821717b1 0xacc65a40b5877a)) (q (w 0x12443568c6701a6 0x24405a86cf0972 0x2cc35d86bf0da6 0x10d401880690086) (w 0x15406284a9095a 0x1a0c1198bd8817b 0x2d436780bd077e 0xc425684350122))) (q (q (w 0x2cc35d84a900d2 0x31402180550da6 0x32d40e0829c8087 0xedc2bd85790156) (w 0x1ae436786670802 0x4a410b821b01a2 0x104037802516ce 0x1aec36386b10086)) (q (w 0x12a405980550d8a 0x9606280690062 0x85c2bd84fd026d 0x10e1db82a31272) (w 0x2694214808f0d95 0x1b3c1db86c5108a 0x10202ac6d3077a 0x15410b82330406))))))) (q (q (q (q (q (q (w 0x1ab44f686bb0086 0x1adc42286b10d8e 0x1a0c1de86cf0d8a 0xcec3984055877e) (w 0x120c1d083a30046 0x12e425d806f824e 0x1b1436386b100aa 0x64c151829080ab)) (q (w 0xd746a282130f6e 0x118c375815b184a 0x23e20684910ca6 0x37640ad8cf709a9) (w 0x1e7c15e86eb11ee 0x23c15d848b014a 0x19403581430d3a 0x9402a800100be))) (q (q (w 0x10d40188069018a 0x1f44226842b095a 0x37430b40658952 0x1940a280f701c6) (w 0x12e425d806f081a 0xe12032c03100d2 0x23e45d88d9181a 0x17c067879f0c1e)) (q (w 0x271c19d8819074a 0x154000806f00ca 0xc403480c5004a 0x12e425684a9086a) (w 0x363404740658976 0x1e12047c00100be 0x1a4012806500de 0x12e425d84a90062)))) (q (q (q (w 0x167c46c875680cb 0x1c8c14685870b82 0x10d40b8816d02e6 0x207a037c4a9095a) (w 0x14ac29687a102c6 0x161c04a847f04a6 0xbcc3c3880d0b0a 0x133c26684d105ee)) (q (w 0x1034037806509a6 0x15400084b90976 0xc403480c5004a 0x19625684a9086a) (w 0x29a424281bd12b9 0x17540e586dd032a 0x15ec3c2877f0c52 0x411985790a8a))) (q (q (w 0x10d401880c500aa 0xefc34784ad0952 0x1941de878f076e 0x2bca037c02500d2) (w 0x8cc2bc806f03de 0x43c2878f0d1e 0xc4062802500aa 0xedc25684a9086a)) (q (w 0x1a403283bf077a 0x1ea43cc8b9880df 0x7c415e81291152 0x18e4322409183de) (w 0x8cc11686a0814b 0x17cc1d740a5814a 0x272c0d387c10b8e 0x40528bb103f6))))) (q (q (q (q (w 0x88449c40a5876e 0x272c05ac7c10157 0x2ec4411874f03f6 0x2f600081f5107e) (w 0x1b5c37680430dc1 0x5940168cd70df2 0x8b42bd81c71396 0x24c34840d3876e)) (q (w 0x72c09480d306b2 0xcbc253805701a2 0xedc116857b02be 0x1a82049c3bf0772) (w 0x2f404986450466 0x15141df8001014a 0x16b2048c3bd0122 0x33dc090815b157a))) (q (q (w 0x10d421489031476 0x61c1ed84a9095a 0x4119890d05f6 0x4840ad88a88127) (w 0x333467b40a58952 0xd5c04980a501e6 0xf6c29282fb121a 0x24e0008233030e)) (q (w 0x15ec04984850379 0x1bc0328091076e 0x9402a80010466 0x10d40188069018a) (w 0x16fa052c4ad0952 0x1ec43cc87e90326 0x22a44d380a511ea 0x4119857b0126)))) (q (q (q (w 0x1bc0328091076e 0x10d403480c500aa 0xc401284ad0952 0x8dc0938706814b) (w 0x4c3ee802d06c6 0x116425b40bd82de 0x2f4131818281a7 0x2be405280491206)) (q (w 0x8cc2bd809309ba 0x1bc04883b70002 0x10ac062805500ca 0x10d40188069004a) (w 0x1a8a024c4ad0952 0x1a1425f81bd14aa 0x37241fb83630a5a 0xef402486970a9a))) (q (q (w 0x1bc0488545077e 0x94062805500ca 0x12a421a803100d2 0x116414b4049895a) (w 0x2d2048c4c50d7a 0x208c3a786f5134e 0x40fa8049107e 0xef4062802500aa)) (q (w 0xc40348065077e 0x12a4256843500de 0x1cc406980ca8093 0x5140358127033a) (w 0x20fc411874f0122 0x2461dc83bb077a 0x85c119823117e1 0x402480910af2)))))) (q (q (q (q (q (w 0xc4062802500aa 0x1a403283bf076e 0x12a4256843500de 0x411986a68093) (w 0x11b403283bf076e 0x31401280550092 0x12a421a803100d2 0x277c3b44091895a)) (q (w 0x15e42bd89a5032a 0xedc0008aaf0122 0x154024846d00ca 0xc403480c5004a) (w 0x24625684a9086a 0x23c0a280d10e5d 0x2ec437a895b11ee 0x4024846d0122))) (q (q (w 0xc4062802500aa 0x10d40348065077a 0x204a024c4a9095a 0x65451d81cb0a5e) (w 0x1eda047c5450852 0x1cf440680431106 0x1a7411989a51032 0x15ec1dc808f076e)) (q (w 0xefc34e82330af2 0x582021cdbf076e 0x1da41098c01018e 0x2abc4d281950372) (w 0x2ac47e881908da 0x182c4d3815b0f6e 0x15e42bd80430f3e 0x1cf46df869d0466)))) (q (q (q (w 0x1bc02487d1101a 0x1941db83bd077e 0x9402a800103ea 0x12a42568435018a) (w 0x14da012c0690062 0x33d2018c1a70362 0x940a382d51aa2 0x340c19f82c28087)) (q (w 0x126000814716da 0x10fc01f82070645 0x3cc0228121057a 0x52c16a87331a06) (w 0x10c0008025028e 0x4b201fc00111ee 0x10e0a382d7045e 0xcfa022c0f309a9))) (q (q (w 0x10c5b68cf508ee 0x363a02ac0250002 0x371c25480658252 0x9401f80010086) (w 0x1a60518024807f 0x19640778be71871 0x1c8453f844d008a 0x342c0a3849100d2)) (q (w 0x10c67a80c716da 0xfc0008709004a 0x33d40a38139095a 0xfe01280010086) (w 0x33d401f82430091 0x94000804316da 0x13c064830c807f 0xc8c09985a30722))))) (q (q (q (q (w 0x3c00580730292 0x33d45b68055007e 0x401281470086 0x1b4c0a6871c801f) (w 0x3c51e8024807f 0x960cd8070801f 0x26a021cb690d9d 0x3c03140458066)) (q (w 0x17c6278292809f 0x16ec25d4055828a 0x1be38989be80d3 0x2c7a047c4a10b4d) (w 0x8c2f2409184e6 0x220409740938042 0x12fc2c580b10f36 0xb040e5812e8147))) (q (q (w 0x12fc051824f015e 0x386401440a38f36 0x246c58b40a5801e 0x1abc0078129154a) (w 0x1b0c08984ab0d8a 0x12e2055c563001e 0x109c0558491147a 0x2be2cf800f132e)) (q (w 0x2c60a388c5064d 0x161425f85090acd 0x19a45fd85e30a8a 0x12e424a82731502) (w 0x1b1c57f86c507d6 0x2ac3618451089e 0x167c0078997084e 0x8da05ac0af0162)))) (q (q (q (w 0x3dc2f18217185a 0x1ab40dd896f0786 0xd4a05ec5630d8e 0x2f2062c0df0862) (w 0x1b0435784b91502 0x2c405a847d0956 0x114422780ab015e 0x1b0c4cb84270b3e)) (q (w 0xc9c17c40ab801e 0x2b41df84270aba 0x1b0c35f85b31722 0x1134007899704ce) (w 0x2ac587855b0bc6 0x94c35c40ab801e 0x3c3618aa5071a 0x265c0c886b70d8a))) (q (q (w 0xc9a056c00f089a 0xa4c356825f1352 0x1ac4363858907de 0x44a057c6b904a6) (w 0x12e402083b7043e 0x18c193899716ce 0x1b0c4e48683015e 0x3c4cb81910d6e)) (q (w 0x3042020c6c1089a 0x104259800f065e 0x12ac36086af0612 0x2ac65a8191015a) (w 0x11342cf84270b6a 0x265c2e9800f132e 0xc9a020c00f089a 0x19f463e40ab9582)))))))) (q (q (q (q (q (q (w 0x3c3e68029003e 0x7c257803b015b 0x265c0208455014a 0xaba057c00f089a) (w 0x12442f185450716 0x2dec58781130972 0x1cec05987b50f9a 0x1b9c05784ab014a)) (q (w 0x10422a801f0052 0x296226800f132e 0x34ba057c00f095d 0x115402040b184b2) (w 0x10600780a5120a 0x13cc2cc851303fd 0x2d65b382ae814b 0x7205ec3510ba5))) (q (q (w 0x1604123401d801e 0x15441c181ba8193 0x107c25d83e70672 0x1043b184370872) (w 0x32e007802908ca 0x1c14069c4df0445 0x36400780410842 0xa405980cb01af)) (q (w 0x1a645cf40cb801e 0x32c06ec4210612 0x32e00780290082 0x36c34c87631031) (w 0x32c04480b30c3e 0x32e00780410052 0x38e25b82a70cad 0x3be007880b0f6a)))) (q (q (q (w 0x1cf419c856508ad 0x172c3b184390976 0x3cc06c80d281e7 0x5c21082a705a2) (w 0x3c05980ef09ba 0xa9c00c40d38082 0x1cf427780199032 0x1043b1841f07b2)) (q (w 0x34c23280d7001e 0x10400780b301de 0x34c06e801e81a7 0x222069c00f0082) (w 0x3c06580d300c6 0x34e05980ee8197 0x1c7406bc37b0289 0xbf46ee40dd8ff6))) (q (q (w 0x12ec38e8705076e 0x38c00b834c81df 0x3bc06c843901ba 0x34c05984ab001e) (w 0x3be06580d38082 0x3ce3c080d70e01 0x7c18480dd0d32 0x12ac007804101de)) (q (w 0x1a6401f40cb8196 0x241404480b30c3e 0x32e00780410196 0x7206ecaed0e05) (w 0x203400c401d8196 0x36439c887f0e7a 0x6600e80b30082 0x10438e80e30e09))))) (q (q (q (q (w 0x742c08018803b 0x108c06980b30196 0x7609280248033 0x3c00c8219003d) (w 0x34e152810a804b 0x17241a084110121 0xe0c70780d30b96 0x32c02084b70976)) (q (w 0x862012c0250032 0x3c00f80411bd6 0x1c12048c01915c2 0x18c3db40d380c6) (w 0x6400f80d30e72 0x960488025001e 0x3ca048c23b0af9 0xc24255801f0082))) (q (q (w 0x9600c800f004a 0x1c72069c2a50121 0x34c415875700de 0x7c0658041004a) (w 0x9600c800f0612 0x32c02080d3007e 0x6400f861f01b6 0x10da00cc025001e)) (q (w 0x70422e40258b06 0x15e42bd855b007f 0xa6c341894d0d16 0xedc1df8491053a) (w 0x12dc36780d10612 0x1045b480d70976 0x1864357800f0d86 0x179c3b6406f8032)))) (q (q (q (w 0x1b0425586c50197 0x1b1c020861900de 0x1aec00786c30d62 0xfa037c0190d5e) (w 0x1a2c356857b1732 0x8d414d868304c2 0xc241db83bf0922 0x12ec25b86cf01a2)) (q (w 0x1afc0208b6901ae 0x1aec30c800f0d86 0xfe03780190d5e 0x2b82069c1650ae1) (w 0x1b4c0208deb0192 0x1b1435d861900de 0xfc36086af0956 0x35c360403f8032))) (q (q (w 0x1872037c6c50956 0x6435b86c30082 0x1bc007803f0166 0x2cc3618041199e) (w 0x1abc0078019007e 0x6601f8ac10032 0x31f405681150321 0xec24886e90cea)) (q (w 0x6402084af096e 0x3c3e68029003e 0x2d424889e4807f 0x6402080d5096e) (w 0x12ac3f58029003e 0x1b9c0db406f801e 0x2b62338b23084a 0x12ec0a2839d0bc9)))))) (q (q (q (q (q (w 0x141c0c980ad100a 0x640208b7b0cde 0x1fac3e68029003e 0x3c401803f0956) (w 0x2da440340ad8852 0x1fac03780ad016b 0x3c020803f0956 0xedc6c3869a80df)) (q (w 0xa6c25d840f02aa 0x7c00c804116f6 0x12ac3f587cd0052 0x2d400780d1007e) (w 0x1bc01f84ab0fd6 0x15da01fc00f0082 0x12dc19c80230706 0x203425d8439028a))) (q (q (w 0x18ba037c7630e7a 0x12dc25d87ef0e6a 0x10dc0a2802301ae 0x12ac05ac439015b) (w 0x10401f80d900de 0x640208574807f 0x35600784148193 0xa4201fc03f0191)) (q (w 0x249206cc3af0326 0x1a9206dc5070346 0x38e5e683b118ee 0x554077c6950d0d) (w 0x3ce00c80410976 0x77207ac0af0e16 0x1db419c84090c62 0x125c083c4b70976)))) (q (q (q (w 0x1c3438880f5072e 0xfc020800f09ba 0x1c2c4e9870e81eb 0xfc07a870d0e2a) (w 0x315a089c00f0082 0xc4c39841158472 0x11f407984ee823b 0x2a92079c03f0226)) (q (w 0x9cc33c85a506e6 0x124c24a876d0626 0x1d8c25b80d10612 0x1c4400c85bd0082) (w 0x125c007870d0e2a 0x32401f80f501e6 0x125a044c089007f 0x2502037c76300de))) (q (q (w 0x12f4289858703fe 0x64c47a84fb09f2 0xc1418782530526 0xafc03184390bb6) (w 0x7c25580190082 0x12ba079c00f0166 0x10e207ac00f00de 0x12ac089c0b517d2)) (q (w 0xc2400f804101ea 0x260a090c0b3001e 0x4be149812d8642 0x222099c3f907bd) (w 0x41a01fc03f1582 0x10436284af072e 0x3c36183270d8e 0xc22044c4dd007e))))) (q (w 0x6400780d118ae 0x2da4367850d016a 0x3c36180190082 0xfc25586c10d5e) (w 0x26b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(3,98967590600839),(6,98967590600843),(7,215),(8,98967590600851),(10,1121528812863611072),(11,15503646784),(12,2031768),(13,136903828775026),(14,17115392619773425756900271236482990095),(15,14362787926),(18,36574249190844086058672150),(19,9150512904899258343544),(20,14362820694),(22,94018043199622),(24,1040438179101270183),(25,963884132261617799),(26,936862535503896711),(27,106114617385105),(29,136903090692231),(30,14362001467),(31,1245209),(32,1245273),(33,8855121750907758575640),(34,8634040110628063273095),(35,1085494516071653490),(36,7084360456359833059361),(37,62569069307998211073687698),(38,8892389095005297647649),(39,1581243),(40,136904701452441),(41,1121499123834839191),(42,4746544413844701197895758948589590),(46,909823343607267467),(48,72846303991427043289276531),(49,14362878139),(50,981890275842727967),(51,1824007880823816198),(52,8892123343588780605472),(54,131956093378672),(55,65894094639006147273818134),(56,23575750736072334194630662),(58,524949145873950733104911097995),(60,113811735502881),(64,1080964527627829306),(66,1099002568523849842),(67,1121523316043743399),(68,1040451373576159347),(70,2312449737668424247267662166745110),(71,120408671232114),(72,36574212297355938035589142),(73,517972787932028935),(74,62129655578703),(75,8523413693231168536715),(77,8634008573885799587975),(78,8486434621845811880075),(80,842269347316768798),(81,62263922943232146712150074),(82,9187519000632299634802),(83,1080969475833340048),(84,1121528813870252205),(85,10200817688),(86,62262926728962577770209302),(87,1786062),(88,19109822912278910766906865583306981382),(89,1581239),(90,7600454922966447415318),(91,136904970133618),(92,16175161520),(93,14161666199),(94,9187537013379595411631),(95,594277413190985740220013346866),(97,1121523315305422962),(98,1012661853945021290595263701015),(100,10201481248),(101,284756435538831614969550995487),(102,8634098645877877235881),(103,30226060341671992343396383),(105,7158178969948234326130),(106,1121516166265086066),(107,3247018813573319352342),(108,52892902937101426485354518),(109,9187320822455069958316),(110,129204360790046),(113,71032730763028720015237292),(117,9003029023752843591794),(119,1121516709174558736),(121,69823546625927418306887702),(122,8043298378478862467094),(123,43435876941838),(124,34155106238985175625367582),(125,9150666037728257966112),(126,752164366870962246),(129,1085496717980950733),(130,2442195689264036061209492668436141752452259955),(131,284757040333796326963105349664),(132,100617461874802),(133,119859251167286),(134,8671005662966522962093),(135,124258908258418),(136,72846414644858892733243561),(137,8486430063813982421014),(138,75262384594584995663503430),(140,74962034757124696029134880),(141,9150666051479267565703),(142,2089335805294862135035292683485190),(144,1035934027368783904),(145,8523233525602546958470),(150,3763342978062366162950),(151,252556392589118868877561970694),(152,71032730817071915745009831),(153,1098998719897288818),(154,1040451922593775648),(160,19109802629869004883880630917278220319),(167,16711876725),(168,74962256118053583093760030),(171,8523238035801190350995),(172,74962256118053583094415408),(174,119309226369078),(175,1049437680969285774),(178,96218610016391),(179,1058470170803470504),(180,127006882013353),(181,986382336437338246),(186,873790146729820294),(187,8855274924974552252467),(188,873796743799586950),(189,124804368777350),(190,120960977551443),(191,873791246241448070),(192,873793445264703622),(199,1085488469898707125),(203,1103482525563814038),(204,517972787932512298),(206,224852409729030),(207,1324114368627269638),(208,4766908530817115286564888622915607),(210,7158160958848662446218),(212,68312352552513623454531698),(213,9187518997882849386665),(217,1085494515534733454),(218,1040452472483995821),(220,1035927981128999046),(222,1085477474379669661),(223,1035927976699158551),(225,824254950485975175),(226,1085474174569652381),(230,1080992017499258988),(231,1121515062055010352),(236,544992735355478071),(238,1747451637243011144),(241,70730646931578211273465906),(243,7600878292668978028559),(244,1053944578930204810),(246,9150512881256066441231),(254,129207314555053),(255,121510733349058),(256,1121515066216488975),(260,129205704024239),(261,508961739112063010),(262,571992983282095897931664375923),(271,1121528812326477993),(276,1117024662070820966),(284,128104312660038),(286,17614299415394551720453234350648524870),(290,1080969473349263390),(292,2150183034105780239313138958794822),(293,127549322223646),(296,7969808679346547925142),(299,544992185599778838),(301,4206118887823285338118),(303,2028456385809726635129214718885906),(304,100617462112370),(305,12550840467),(306,16376160370),(308,62569069307998209798430854),(309,8486430115491096485970),(310,100617327632498),(311,100617260572819),(313,1824012830304206920),(314,986374638177812536),(315,837768498751094899),(316,4243192539750297198647),(320,571996610354788220889556443309),(322,1121515062189375570),(325,284758551601733291993645637683),(331,1747451636638908488),(340,873798942822842502),(341,1801505825941299224),(344,3210093800228508655633),(345,1085474175106539689),(346,136903694655602),(347,8043600134497370824774),(348,810745251450986526),(349,213857293451270),(354,614090803521092522910729764896),(357,4243043903368260231190),(364,36574249303445074409611343),(366,41376988307056557189834117586112340082),(367,68312167945452498931728498),(368,36271944012010131133169698),(370,7084391993653329027136),(374,517967839459205205),(386,1080977172481114166),(387,571992983282046357785873268851),(388,117659959230487),(389,69823804402924402805981206),(392,47834058006550),(398,12027736546106405347334),(400,216056316706822),(403,105563317084184),(405,8523220017002620796958),(407,8596943890118533701654),(408,72846304045474638944657577),(410,70729023460508926341406892),(414,1017933924591100018),(415,7084360469555918807073),(418,1121528812863324190),(421,981902376779784335),(425,123615616890470482393096210),(426,9150548938095465029746),(430,810745251450986638),(434,75259875432023019672190998),(435,4464621020978478514208),(438,463924643528056905),(439,594281949503914164038923059250),(442,9150512907648506642489),(443,9187577558970112614550),(444,1053962173196869770),(446,58830449418317),(448,8892393609601316421777),(451,54977863237638),(452,986390583445758096),(455,1053962166686146591),(457,8634112156672665083962),(458,9150449851753615007760),(460,8634112154473641828406),(461,8486322025807008301209),(463,594282250702234285641232089227),(469,9150670541882943471783),(481,62127574745120),(486,136905640812658),(487,131957100290162),(488,16443154546),(489,1103445137201782871),(493,8486322025807343861928),(495,134154512908402),(496,9187514494282416627826),(498,70427898675125208245993606),(500,9187541518629362745458),(502,126449676312611),(506,129208120270962),(507,15705333875),(509,134705409581170),(510,120410684416114),(511,124809335431282),(514,58830449516621),(515,69520319019838678158327831),(516,807171665994927526810191773768),(519,842273747646120104),(521,136905372303390),(526,124808731189362),(530,1085496717376848066),(531,16712114290),(532,15436898419),(538,14631420018),(545,8670902060383414083699),(546,8633913992245639692430),(547,9187564043224904753297),(558,120958292951208),(562,119861129666661),(564,941330944114745423),(569,4464621020428722692128),(570,15772115097),(571,99516339658897),(572,36574212409954727765934112),(573,9187582042779671871669),(578,1085494517279613073),(580,134155587002482),(587,13892272158),(588,544997684231725112),(589,72845861093901949281116299),(591,995415927595483293),(608,194620672491619),(609,129757070663794),(612,559615093345517799776568885302),(613,12550561906),(619,75264635322555715573653648),(620,16712007794),(621,8338874179505261527154),(624,70730646931577659638300702),(631,6040436766),(632,9150621006128822747168),(633,16711909490),(639,4464630041924447559718),(641,16711876722),(642,2332729671694228797331117286088726),(643,136901748514982),(645,891353100192596835057327996998),(647,38385799324028820287287117882892271731),(648,8892389116445841547433),(651,124257096343666),(654,842273747377684630),(655,1121520564311597170),(656,1058472919582457970),(657,1080992019110232232),(659,1117024664621220008),(664,136352327729185),(666,129207851778251),(668,71637525718743957326094478),(675,1116998272918429726),(676,16376537323),(677,1837523629521952844),(683,1121516166533472370),(684,1058472920119418994),(687,1121528264046993522),(688,1080994218401956012),(692,837770147750289523),(695,614090803558139187331616596134),(696,873801143792222322),(703,1103484175300837491),(704,12550856818),(710,102816082624626),(711,107214867447922),(712,873801141309194354),(713,8043744285425212391538),(714,72845455288060222754848910),(715,136904365981810),(717,571992983282041853086264336499),(718,12550840434),(720,62129386938416),(722,204517216788564),(723,14765432946),(724,71032915262005098922950770),(725,810745251450986635),(727,13087801377),(728,1117012560395837527),(731,338957130787767945272752515298596728979488),(732,12953264158),(737,9150449853955188408377),(738,50582836731921),(742,120958829871277),(743,1058442131310518414),(748,571994192503022884788084400151),(754,517972787932479526),(756,8633913992245169733770),(757,837748703112077370),(758,16711041113),(759,837768498281513018),(762,616559428421391601848783036519),(763,2028463815869326822337042880659487),(765,98967926169768),(767,8855364999164310536224),(768,7158178972147660243078),(769,837770147347505267),(771,1117010360835227670),(772,75264155653174300312281230),(774,1121515617918664857),(775,12550791341),(776,20106845318688829157095950734059651103),(777,1116940541712662558),(778,3285287),(779,30226244885683268952932358),(783,12214255649),(785,1085481871956377773),(786,123314123368390617182363718),(787,1058448728514674830),(788,132506923434160),(789,8043744286519219970071),(790,9150512849917301080096),(793,1099007517198622834),(794,120409006768272),(795,16617236431784212097856197113747267602),(797,15839486155),(799,559585471969401838981364768847),(800,74960485203600907333984314),(801,2028471244114283703351585555103767),(802,810744701695393960),(804,6862706757209615163430),(805,932341891634405515),(806,1121515066753458342),(807,8486344547104082747565),(808,539804425902567862544498770054),(810,129206173704365),(812,80273610948638),(813,8670956114573656211590),(814,1035908187906162790),(819,12550856885),(821,8892312545905656144017),(825,1080944184179867760),(826,16711909557),(827,51132592922694),(829,98967590625448),(831,1116972981198831736),(838,72846451475293346767110286),(841,1085484072456175761),(848,810742502202146832),(850,810744151738220686),(852,954878033860771985),(858,16711065705),(868,9187564045423861055566),(872,98967590600871),(876,15705358563),(877,1121523864255873177),(879,124258907758706),(882,1117024664621293736),(887,842269341948059678),(889,544999334170386519),(891,1121499123700588574),(894,2398324453952643661847),(895,66526628208672),(911,8892371088853662294161),(912,131954281152545),(914,819735405792378934),(918,797233351043711040),(920,30226576994630590135418886),(921,7084337934513338441761),(927,981864992377716826),(929,120960574816289),(930,1058456975187476648),(936,66526292607008),(945,517963990832963606),(946,127558851780647),(948,130304208887976),(950,517963990832963654),(974,963872582959571002),(1008,127005875388569),(1038,1035926881885814886),(1062,126458468450406),(1067,136354073100408),(1068,1053963273715146890),(1073,544999334170386520),(1075,131951059673118),(1078,9187564028380759531673),(1081,15839617219),(1084,873798944970449034),(1090,100617059246215),(1097,12282380311),(1099,136347495653435),(1103,1085497266461343889),(1108,119859250954271),(1109,14831779872),(1113,16375980203),(1114,132506923630800),(1119,132506923581642),(1126,792729753295634571),(1128,1040432131183337622),(1130,136345415245854),(1131,1117010367546597430),(1136,9150670557827942711496),(1141,1085494517078286505),(1144,1040432130981970062),(1145,842269348726947979),(1146,15503745190),(1147,12550791307),(1149,1053905541636317214),(1153,842269899086766219),(1154,14362001441),(1155,9150670557827942449320),(1157,102816619372691),(1170,100617394946216),(1174,1117024663345430617),(1180,544971292731113504),(1182,132506923581610),(1188,517967838720778295),(1191,958557),(1192,8486322025257252274310),(1193,3210089283434741751825),(1198,819754099772031030),(1199,1802349),(1203,284756435391235138336973930502),(1205,932341891634372743),(1207,13758734493),(1209,134156526633137),(1221,62128312811537),(1229,100617461899411),(1231,8670762443290964123663),(1234,1121528813870252208),(1235,12953297049),(1238,72846340898429289400500397),(1239,134702725243050),(1242,129207784562893),(1247,396364600662482975),(1251,66525755678752),(1254,14026473504),(1256,100616656593031),(1263,16711876789),(1273,1053962172055240735),(1275,3689767698990849687624),(1276,136904701575337),(1286,842269349196734603),(1290,873798944836411558),(1294,463919145969926223),(1298,508963388580814922),(1304,8892393607393635139616),(1308,391843406298734606),(1315,134697892724818),(1324,120954399948856),(1334,62128581632032),(1336,824242854582894678),(1340,98968060395688),(1344,15772385453),(1345,16175161564),(1346,16712106073),(1347,517961790601289747),(1350,1085496717980852429),(1358,136905372786904),(1363,15839404064),(1365,86321931649169),(1367,136905372663977),(1374,121510666248348),(1376,1581089),(1380,1040445325121503367),(1385,990878239953150097),(1398,15772115119),(1404,1040428282691068039),(1405,1058466320700547211),(1411,981886985562406943),(1413,1085463728604979342),(1427,62128648749104),(1428,9150670557278186627245),(1429,873796744135131270),(1431,127005875363990),(1432,7158124910807975280774),(1433,1085495065290580110),(1436,132502694854686),(1441,8892267488468502978702),(1442,4280162589091381600311),(1445,517946396499173414),(1451,27112939559),(1452,132502963167313),(1457,463918595744325646),(1460,62128313196576),(1461,396364601467789343),(1462,12886081569),(1464,1085496717980590253),(1466,1103484724587069579),(1468,111608014168134),(1474,517972787999858726),(1478,98967590600734),(1480,9187564032778806075537),(1481,842272098110210078),(1482,864790096045736000),(1485,8523413693231168536710),(1493,1117025214175502509),(1495,129207784300717),(1496,131955220938833),(1500,463918595676708878),(1502,463919145969901590),(1508,99516541018265),(1511,1040455770549117063),(1513,7158124922353115865231),(1514,788210208870621214),(1516,127005875372207),(1518,136905305669813),(1520,8633913992795529773222),(1524,1035941169831927838),(1531,517946396431925270),(1541,129208119345182),(1543,7158178974346951868550),(1546,74962256293718160435437736),(1563,72846414752945283790135462),(1564,121509458231453),(1565,1117010367815032890),(1571,9187577558970112794774),(1572,9150666051479267508390),(1576,132506923434153),(1581,1058470171138973835),(1582,1116991675178483832),(1586,120956816400529),(1587,16175038637),(1592,124806650757288),(1594,1085468127255666827),(1599,1058442681200550027),(1600,1085463728873414798),(1615,127005875388591),(1617,69823804974949733793865862),(1620,932356183070220359),(1623,517946396499173398),(1625,120409946644614),(1626,810742502202212376),(1629,100617059377302),(1631,86321931624541),(1632,927840490828922958),(1635,70729023424472431063023751),(1652,1058470171944280203),(1653,128649974734907),(1658,12886179873),(1666,8744810635517526138919),(1669,113262583201825),(1674,126456722931745),(1676,127005875183751),(1677,837770148085809267),(1679,74962256293718159898493070),(1681,102816284008587),(1683,3288653839),(1685,1085463728873414795),(1686,936862535503691847),(1687,4243233078744281964594),(1690,70729798237268071574225031),(1691,136905574195431),(1700,1085468127255675049),(1725,72846414644858892733243558),(1726,9150665975053880131601),(1729,355801964828868625),(1732,128655746220065),(1734,842269349196734606),(1735,119859653066785),(1738,824254950418817166),(1742,120956816400531),(1746,62128581246993),(1755,1085495065356992544),(1763,105565598990369),(1774,131955220422686),(1781,66526359519264),(1797,66526292410400),(1798,12282150951),(1799,8121000024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082589 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac65a89cd0151 0x3c01f80190082 0xc2405a40198956 0x3c36180410032) (w 0x10c255803f0d5e 0x22425586c1026a 0x6601f83270082 0x37c072811d0ed9)) (q (w 0x1ac436380f5096e 0x1b0c36286af064e 0x643658041001e 0x259c50e4043807e) (w 0x12ec07286770776 0x22618a8bbd096e 0x1b2c02184ab0d82 0x1b1c02086af0032))) (q (q (w 0xc9c00786c30d62 0xc9c0644019807e 0x1ae200cc03f0032 0x1b12020c12900c6) (w 0x2cc184804101e6 0x3c00c86af1582 0x645608121007e 0x6601f80ab0192)) (q (w 0x23cc01fc90b0551 0x10600c814500be 0x34446881570c01 0x1c3401981af0082) (w 0x3c00f80290f9a 0x23cc68c803e8067 0x514094805f1876 0x40d788f5001e)))) (q (q (q (w 0x344597403f8032 0x64000803f0087 0xc840b8830a807f 0xc74576863d07ee) (w 0x49c61d833b0046 0x39c51c81290876 0x64000803f11ae 0xfac007839709ba)) (q (w 0x12bc01985b111aa 0x8e00780190002 0x346414c88f7181d 0x7c01487cd035e) (w 0x143a019c019001e 0x23c468c8b2f01da 0x64007814500be 0x640008043035e))) (q (q (w 0x1fa40188b0a807f 0x5d2018c05f03da 0x46c0d386d104c6 0x23dc1fb80311a3e) (w 0x33c61d8aed0c1e 0x114c3f4882b0eae 0xfc46b8a3900be 0x3c01184ab0066)) (q (w 0x114c3fd80190002 0x401184ab0066 0x401988d50032 0x11d400c40238032) (w 0x156c0c7895c8063 0x1a3c11984850af2 0x1dfc3c08061077e 0x39c1db8491060a))))) (q (q (q (q (w 0x405a84bb096e 0x8c007803f0032 0x10e00c80010066 0x8cc0348bd90a8d) (w 0x12ec1df8ddd0d0e 0x4021871d0e16 0x2021c0230032 0x1e12030c019165e)) (q (w 0x3c23280e7020e 0x2ac083870e8157 0x119407a80d100c2 0xcc02183970956) (w 0x3c26e80190002 0x2aac45440238046 0x74c69b824d04f6 0x15a468d84ab0096))) (q (q (w 0xfc0768b2b0afe 0x327c5ec88f50a0e 0x40d78d19165e 0x267a019c0230032) (w 0x17c4ef86a503fa 0x4b201fc9f9028a 0x94c09282930042 0xfc39a87810f36)) (q (w 0x860a284dd03ea 0x1e3c5368cbf0db9 0xfe0a2801903ce 0x94c12a87a1070d) (w 0x64c01f829302e2 0x17c4ef86a5088a 0x2a744fc814500d6 0x64c04b403f8042)))) (q (q (q (w 0x1e6c129829300aa 0x841fb803f0f02 0x183c3524021801e 0x17c010803f93be) (w 0x29b2010c9f9028a 0x2a743c783bd0c6e 0x37c3c387230f02 0x7c010843101ce)) (q (w 0x4257844d001e 0x64011800f0066 0x7c4043853e8043 0x1a940ea82150422) (w 0x51402f89f913be 0x12e22689de8087 0x5c412985050f3d 0x1a9422281930526))) (q (q (w 0x51402f8b070096 0x10a025c00f003e 0x17c01f804b089a 0xcc26e8001028a) (w 0x64011844d13f2 0x10e01084ab072e 0x12e0738aed160d 0x77402ac361090d)) (q (w 0x1e340ce82bb0a96 0x18ac39184510096 0x10bc07380df01ca 0x8425584650086) (w 0xcc00f80190002 0x2d400f4021801e 0x10e010800f0066 0x39c0ae8a9d0609)))))) (q (q (q (q (q (w 0xcc00f80230086 0x18aa021c021001e 0x12ac23280f5020e 0x7c0108043072e) (w 0x8626e800f0066 0x15fc68d8bd509ad 0x327c5ec850701da 0x640d78609165e)) (q (w 0x3741648cae8067 0x2a7438c8ddd01f2 0x10e00c870b0002 0x1c0c2da85cd1719) (w 0xa4c12782530ba6 0x91457c8b9b0326 0x29b407c8491042e 0xfdc54e87191bba))) (q (q (w 0x1c2c38289f90086 0x3c25780330e02 0x8400c80010046 0x269411986868087) (w 0x1c2c1db8ddd077e 0x113432180428097 0x1c0402584bb0972 0x4257870b0066)) (q (w 0x1bec38880230032 0x10e00780210e1a 0x327c28380ed0afd 0x40d780610ba6) (w 0x277c5c940618032 0x25e0a78b44810f 0x125c007870d0e06 0x27e40308701010e)))) (q (q (q (w 0xe5c24b8107089a 0x84388870d0086 0x137400c8001001e 0x94c09740218046) (w 0x6c417281748047 0x13f42d04043834e 0x83427c82170e5a 0x8c6e388f70086)) (q (w 0x2dac187831707de 0x5c3bd80e7137e 0x7d422981530e56 0x2db426e80190002) (w 0x8468589050b5e 0x2bec1fb4023801e 0x8c2984061834a 0x1845c640238042))) (q (q (w 0x180c442859b1736 0x18600c800f035e 0x114c030854704e9 0x14c401187050dde) (w 0x2db467a80190002 0x12bc01089050b5e 0x54c00b4023801e 0x174c2da8b9480c3)) (q (w 0xaaa043c44d13f2 0x26fc18b819f0c2a 0xa4c0c9859b010e 0x640808253195e) (w 0x39c2de84dd03ea 0x21e0a9800f120a 0x10c1068bc9067d 0x54c0438dc711ee))))) (q (q (q (q (w 0x342c0a380190002 0x18430f8023001e 0x8467a8b6d0b5e 0x152c1af84c08087) (w 0xd4c2c583a10cc6 0xb2c217843101c2 0x94c007890509ba 0x192416781ce810f)) (q (w 0xc1c5c881930e42 0x94419f8b8d0e86 0x24140a3801913f2 0x2ae0258705001e) (w 0x45c19f8bd50131 0x2ac09e80c70182 0x12d424882cb01a2 0x12c6e3861f010e))) (q (q (w 0x1bec38286ef0066 0x12bc01180430e22 0x51c00c80011a16 0x842d78b6d19ea) (w 0x5c3bd4023801e 0x2414229815316d6 0x110c0d24017801e 0x84c62485fb07ee)) (q (w 0x6bc38f88f11b2a 0x14c2019c07b0032 0x12ac6c783eb002e 0x3c01089050046) (w 0x27e401f8dc6802f 0x2dac1b2844d04a6 0x5c030861f01ce 0x2db400c800100f6)))) (q (q (q (w 0x8c2558d8f07d6 0x5e0078021120a 0x9e45a584fd0ec9 0xcc30f854703b2) (w 0x2db400789050a62 0x371c2558d8f0b5e 0x6400087050dde 0x6bc23b8d1a8067)) (q (w 0x1542a540438032 0xbc42d240558966 0x18f426080550812 0xc840ce86610cf2) (w 0x4ac1b280e900ce 0x187c13c8b4504a6 0x371c01985bd0086 0x5c37d87050dde))) (q (q (w 0x12ac2328d8f07d6 0x640008023072e 0x24145b68cf509ba 0x10da00bc00f0042) (w 0x29c428e402182fa 0x8e00c800f0052 0x30ec3bc80e70ec5 0xce007801f0f3e)) (q (w 0x1952021c22d0a21 0x75410782150762 0x19e61c867480c3 0x227c64083ab0a71) (w 0x3c11983d70cd6 0x64000807b0956 0x3c011801e810f 0x17bc0d18d1a8047))))))) (q (q (q (q (q (q (w 0x70c04186268133 0x2640ef81310a3a 0x2666748019034a 0x1e6c3bc89530d21) (w 0x8243cc40ab95da 0x33a401180ab0132 0x3b465d40998852 0x640d28b310d1a)) (q (w 0xba40b585428157 0x20c05580b38026 0x3266748019110a 0x37646b87870111) (w 0xfb40a28a39037e 0x7b422980b481c3 0x3843c040e98286 0x324074c0e91472))) (q (q (w 0x12bc6748b290046 0x400b8429001e 0x2ebc04c40f38032 0x12bc21480190002) (w 0x7b45b14101801e 0xf43168751106a 0x5c0798bb10202 0x273431440f3801e)) (q (w 0x40600787ad0f3a 0x640d282b30c89 0x33a400c88850166 0x45e0738bf6820f) (w 0x64c08b80dd0f15 0x38402f8b0b07da 0x5c00780190002 0x114c073802481bb)))) (q (q (q (w 0x3743d987fb0f02 0x41c0808ce90046 0x3cc1198b2915da 0x5c214800f095e) (w 0x222012c0190002 0x1e6c3ce87a10e4e 0xa43d280e18f5a 0x3c00c800115da)) (q (w 0x19dc0a040f3802e 0x40653683bd062a 0x476229892d106a 0x2da2036c06d0ce5) (w 0x1bca090c3ed023a 0x1fcc3fd86ff129e 0x12bc036847d0242 0x33a42948885001e))) (q (q (w 0x640008429095e 0x208c044406d801e 0xfb4090811d1062 0x1e0423987f6823b) (w 0x1b408e87b30ff6 0x5c01280f3007a 0x3c257847d0a52 0x8cc5b88106804b)) (q (w 0x174c28c847a807b 0x18342f7806d8db6 0x3ce00c879910da 0x1a8a064c03d0191) (w 0x2ee2083c78b12a6 0x97a08ec68f03ce 0x39c08b8d830d3e 0x4941f68107023a))))) (q (q (q (q (w 0x1b22079c0f3020f 0x33c3c541218f92 0x1912092c3ed1036 0x4436860d00da) (w 0x24059406d8032 0x1b411980f28167 0x8c57680c90242 0x2cc0128b710206)) (q (w 0x12bc00c800119d2 0x3ce00b8429001e 0x21e42b48baf14f1 0x4862148019034a) (w 0x113424886750b6d 0x2ec408384bb0972 0x484014847d0132 0x33a401280b301e6))) (q (q (w 0x5c214800f095e 0x8f2012c0190002 0x29b41de844f08a2 0x1e842ff8a25062a) (w 0x2663d487a50f36 0x208c067c0cf0f1d 0xa409283ed0202 0x45a095c00f002e)) (q (w 0x1cd43c08a39003a 0x22c04c812b0fe6 0x11f429481f5004a 0x2cc07981210052) (w 0x10a400784af19d2 0x2ebc00c8001002e 0x5c21480190002 0x7600c800115da)))) (q (q (q (w 0x6400080c9015d 0x1a2012c0170852 0x114c034c939042e 0x1c04382871d0a8e) (w 0x3c014801d004a 0x10a45b8801d0826 0x2bb400c8001002e 0x922012c0190002)) (q (w 0x2da425c844f08a2 0x1c4438c8be91bba 0xa4057847d09de 0x9400e8529001e) (w 0x640008aed002e 0x6942b48c5c803b 0x2aa012c0190fd2 0x153445f88730762))) (q (q (w 0x10a400e888518b6 0x22e00c8001002e 0x2661f581290c0d 0x20643c282a31461) (w 0x34432080990f6e 0x31c2a4811f0b3e 0x2a0c33d8357157a 0x1b2462888b511c2)) (q (w 0x22fc43983a9084a 0xe5c007854d127a 0x2dc40118a8d0956 0x5c214801d18b6) (w 0x22e04580190002 0xce25580330e05 0x4c174802d0a85 0x2bb404540138012)))))) (q (q (q (q (q (w 0x1a92045c0190002 0x38c2b481670762 0x316c0098019034a 0x2ae22988968133) (w 0x1c742a383670e31 0x2ac09480b38e0a 0x1e1415183668157 0x1edc2d88819102a)) (q (w 0x8c25580330156 0x22c5d7809918b6 0x400b8429003a 0x7746d240ab8032) (w 0xcec18d82bb00e2 0x10ec07a8127028a 0x1e84393877901ce 0x7d438187a90f4a))) (q (q (w 0x1c61f580190002 0x1c04129814f0b11 0x8c1f580990252 0x10a400e8c5b175e) (w 0x32600c8001002e 0x1c406489b50c19 0x8c00984ab072e 0x22c5d7809918b6)) (q (w 0x400b8429003a 0x57a009c0ab0032 0x11342eb85d30b6a 0x18ac0a280f500be) (w 0x3c05580130e1e 0x26462d80230956 0x5c214801d175e 0x457680190002)))) (q (q (q (w 0x126c35140138032 0x20741df81a50de2 0x3c3ec87f309e2 0x1c0a00ec0190002) (w 0x1aaa045c02901c2 0x1be424d81ed1772 0xa400c80250e3a 0x3f414e4025801e)) (q (w 0x22406887170157 0x942298e0f04ae 0x3c01483ed062a 0x37c07282ba804b) (w 0xdb417682970226 0x12fc1be84530dfe 0x1fd431684ef0ff6 0x7401287ef0e6a))) (q (q (w 0x6400085690052 0x4c057847d001e 0xefc158401d802e 0x1974378849b0d46) (w 0xa400c87150fe6 0x8e43264025801e 0x45414e40c98bae 0x324226811301a2)) (q (w 0x1134216828481c3 0x1014176861681e7 0x3cc08984b701be 0x1fbc39a87f5097e) (w 0x2fa418a83130636 0x24944cd802501c2 0x15a44428029003a 0x2bc00780190002))))) (q (q (q (q (w 0x139a00ec0170026 0x3f618a8b6316b2 0x400e80171755 0x12442e241158032) (w 0x30408286a30276 0x2c07686f110f2 0x1c543ec87f3004a 0x62c00b80af110a)) (q (w 0x7400c8001044e 0x17c27e8b328183 0x89c18a80fd09ce 0x3cc27e8db681fb) (w 0x1fd425f85e5170a 0x346c0c980c101fa 0x740c58227022a 0x3c01480190002))) (q (q (w 0x114c42b401d8026 0x41600780c18052 0x34408ac45d0535 0x12dc248802901ea) (w 0x640008569020a 0x486007801d0956 0x3435280110ca1 0x4625580190002)) (q (w 0x4ae47d838f0725 0x113406480f3097e 0x452064c00f0052 0x3d425b80d10922) (w 0x4409080c901e7 0x2134442800f0052 0x42b4801d0956 0x45600b80130032)))) (q (q (q (w 0x7425580171099 0x645d580008243 0x93c43c412d802e 0x643d387991a5e) (w 0x1612097c00f0052 0x33ac25f8b850d6a 0x3c01483eb025e 0x4be0c58d1b0326)) (q (w 0x17d427e846f1359 0x1f44409873f170a 0x4b468d8193025e 0x62c25588850026) (w 0x7408a82270c96 0x7609080190002 0x8c63a840f1a45 0x430780190002))) (q (q (w 0x23dc33f41158032 0x348c0b589ae8243 0x48402985d301b6 0x44c257844d08a6) (w 0x147406880ed01e2 0x183c00780190002 0x64000811500a7 0x183c47b802281e3)) (q (w 0x2dd401689ae822b 0x48455785d301b6 0x1474076844d08a6 0x147406880f50032) (w 0x3c408a80450956 0x4b600c8001001e 0x74410883ad0c45 0x4078812d044e)))))))) (q (q (q (q (q (q (q (w 0x4c00b801d0032 0x1fcc09287a4803b 0x3c6007801f0e2a 0x1c743fd80dd020d) (w 0x3c4007801f0116 0xf92045c017003a 0x174c2eb8b0b04fe 0x22c557800d0372)) (q (w 0x64000844d08a6 0x2c07f801f002e 0x15c0078003003a 0x9ac248817c80af) (w 0x7c02d8057096e 0x2bc0078017003a 0x31c1f285d680af 0x114c0458aaf001a))) (q (q (w 0x2c07f801f089a 0x18d40078003003a 0x6400080571a56 0x8b40dc400b815e) (w 0x123c02c8211042a 0x12dc135849107c6 0x400180570016 0x5c00e801f0032)) (q (w 0x17a2005c0af001e 0x331a006c1b90106 0xbc10a40398072 0xe4015c11f0056) (w 0x18d40068007018e 0x22c55783db0466 0x64000844d08a6 0x3c00e801f002e)))) (q (q (q (w 0x4c00581e9015e 0xf6c119800c805f 0xe61168110801b 0x179438286fd0e01) (w 0x15e00f811901d2 0xac00c84710379 0x1c31a80c700ae 0x3410b82330012)) (q (w 0xedc219803907b6 0x44c25d826b01a2 0x3c400581e9005e 0x7c00c8001015e) (w 0x4c0078017003a 0xcc44b85b08013 0x3c00f84530956 0x74004844d002a))) (q (q (w 0x12ec65482b68017 0x1f44a8805b0016 0x7c00c80010006 0x12ac0078017003a) (w 0x2524085400d8012 0x4c0198119097e 0x19d400840158956 0x12dc24881bf002a)) (q (w 0x7c07a82b70866 0xf6c10b80090956 0x2c25d83b70072 0x7a400b801d001e) (w 0x640008013001a 0x34d442c8034802b 0x12ec24883b7002a 0x12ac006800b096e))))) (q (q (q (q (w 0x4c00c80010012 0x2e5c287f48013 0xe6c0f78aa70af1 0x40048185044e) (w 0x2600e80170032 0x3a42f281931615 0x1fec41d871d062a 0x640008835004e)) (q (w 0xfa006c00f003e 0x257200ac14500be 0x7c00a80e713be 0x2e32013c44d001e) (w 0x2abc013802b8dee 0x42268453001a 0x9e007801f0032 0x39c39180890f01))) (q (q (w 0x1c042a38068805f 0x34707802f0e0a 0x3c00f8113080e 0x7400b80190026) (w 0x1e1c017400d8012 0x87c015802f81ce 0x12ec20383b7001a 0x6400080270226)) (q (w 0x7400f8013002e 0x193a006c00f0012 0x40068027844e 0x5c004801d0032) (w 0x20440df8504801b 0xa5a015c7150e8e 0x49c15d819906c2 0x1d5c51c81cb0126)))) (q (q (q (w 0x235c2d882bd1076 0x1e32019c465003e 0x37c07287230162 0x2abc00a862b01ce) (w 0x7c00c80010066 0x113425582ad001e 0xd41a2871c806b 0x1134229844f08a2)) (q (w 0x1cc201ac00f003e 0x2dac31580df0e46 0x296459c4039803e 0xe438084e1050e) (w 0x1244189831b0866 0xd407a84b7056e 0xe5c25584650056 0x4013801f001a))) (q (q (w 0x5c004801d0032 0x102004c013001e 0xc69180d1052a 0x1f3401480230a3a) (w 0xa4386860f001e 0x2f7441a4003801e 0x19dc4b3400d903a 0x29b418a806b0876)) (q (w 0x24b43fd87571056 0x760a2845108a6 0x13f4005c3150015 0x19342eb80e10326) (w 0x51402f86a5003a 0x113400780190002 0x9e055883a8047 0x10c401380e11249)))))) (q (q (q (q (q (w 0x114c006802301a2 0x5c00980090006 0x3600c80010ad2 0x8e3f98b691061) (w 0x13fa013c3ed0111 0x9c3fa87f71c1a 0xdda01ac0231c1e 0x34401a80fb032e)) (q (w 0x24001800d0226 0x42b480170026 0x384309400d8032 0x1c546ee8be9171a) (w 0x5c0048003001a 0x3600c80010ad2 0x124427e895f0129 0x20c441a8a6d0bae))) (q (q (w 0x189453640358fe6 0x20ac1de8431018a 0x24b400e87fb0eae 0x2c273401d88a6) (w 0x175c68d84fd0326 0x11342298035003a 0x4c00780170012 0x9cc5ab400b8316)) (q (w 0xf1c43182ed003b 0x1fd43fb84bf09fe 0xe0c0118e0f004e 0x1fd2013c4b70976) (w 0x2fc2c38b69097e 0xa6c2cf824f04ee 0x34401380fb188e 0xc00581130046)))) (q (q (q (w 0x5c0098009095e 0x62c00c8001001e 0x349c2f2400b801a 0x1c5c5f48b6301f2) (w 0x1c1438a8ddd0e32 0x14c005400d8e16 0x640008003001a 0xe00b80130012)) (q (w 0x12ac42680c90209 0x1142b480170022 0x3c00980190002 0x42b480f30006) (w 0xc25580290032 0x2e14095400b801e 0x346c27e819309ca 0x213422680c10bae))) (q (q (w 0x3c00980030956 0x2e005818b002e 0x17841f584bf148d 0x4624888191076) (w 0x9e409874b0195 0xd63a780cb1029 0xd44318b5709fd 0x12fc176836d04e6)) (q (w 0x12dc25d8383004e 0x218c00e84fe804f 0x1c6438b8493078e 0x12ac2328027092e) (w 0x12dc25d8383001e 0x167c12781e2803b 0x740088c470536 0x2c07a84b701a2))))) (q (q (q (q (w 0x640008029109a 0x4c00480030956 0x36a005c00f002e 0x1134229812113be) (w 0x147406880ed00de 0x6400080450956 0x2c08a860f001e 0x4c00c80010006)) (q (w 0x174413e8d1a8007 0xbc089400b8532 0x208c06787a88023 0xa5a00ec7f70e9e) (w 0x1ac27182bb099e 0x19dc5438b63097e 0x29b418a83bd0202 0xf0c4b3402787da))) (q (q (w 0x45c0cd858b1a4e 0x12fc01ac2531472 0x1cd43fa87810f36 0x114400e80270fde) (w 0x11f40068011089e 0x5c00480f1015e 0x3c001801f0026 0x760bb836e8023)) (q (w 0x3c00f812900e1 0x1e7c01a8784807f 0x27cc25f803f0e7a 0xe5c00f802b08ca) (w 0xc00884ab003a 0x3c00b80130012 0x23ec13c8702806b 0x3c00f84970e02)))) (q (q (q (w 0x11441e384ba807f 0xac00e803f006a 0x2400883970956 0xc00f8013002e) (w 0xcbc2eb4011801e 0x642038835002a 0x66c15d8664803b 0x1e3c25f85e50a16)) (q (w 0x9c54388371046 0x113c228801d062a 0x64000844d08a6 0x2bc006847d0022) (w 0x7c009800907da 0x7600b800f0006 0x9e089802f0045 0x743f980a30fe9))) (q (q (w 0x2bc23e800d004e 0x7c00980170012 0x44156800f0006 0x28e41008014801b) (w 0xf4c3c2401581ce 0xcc00a8399150a 0x3c00f80190002 0xa1200ec44d0956)) (q (w 0x125c47d871d07d6 0x114c2278451003a 0x12ac0158011089a 0x4c1cb800f003e) (w 0x4600b8003001a 0x1bec38c84930415 0xc6c2198039092e 0x12dc25d82b70626))))))) (q (q (q (q (q (q (w 0x1194015801101ea 0x2400683970956 0x3c001801f002e 0x26fc22680148007) (w 0x15a45bc81668013 0x2bb40d283150e42 0x16bc6858ce9007a 0x468a84af16da)) (q (w 0x241400b84290032 0x262006c00f0006 0x64000800d175e 0x30da006c0170852) (w 0x2c29840118466 0x4008872105b2 0x17940c98b6d0032 0x34540078905062a))) (q (q (w 0x2e0018d89002e 0x2c333833f1429 0x138c2f284fd0326 0x16bc68584bf062a) (w 0x640008d1516da 0x36240078905002e 0x2d0a005c00d0006 0x174c298401187ae)) (q (w 0x3c482844d08a6 0x4c44987628027 0x12fc2c2824f0b3e 0x363c68a83eb1a5e) (w 0x346c4800b0956 0x3c0018905002e 0x1b42a689068017 0x2dc4119804d0206)))) (q (q (q (w 0x2db421480190002 0x5c00784af0b5e 0x4fc382400d8006 0x14f42a2856b059a) (w 0x28941de835b16c6 0x10a4685800d0e42 0x5c68a800f120a 0x1b4043400d8006)) (q (w 0x1ec2e78a8d0466 0x151a009c0190002 0x14c4229849916d6 0xda4696401d8c3e) (w 0x11bc30682b70d52 0x2f40714027889a 0x7401380971b8e 0x173c1f580130e42))) (q (q (w 0x34255807b1b1e 0x468a8b6d0b5e 0x187c48284290032 0x3c00b80030016) (w 0x2c2c234857a801b 0xa2c2c540138466 0x2894280835f12ce 0x133c27e80130e42)) (q (w 0x179427181930336 0x6400083ed062a 0x3c005861f120a 0x5c68a84bf16da) (w 0x4e001800d1b12 0x2845b5819d00a9 0x9541458dc70636 0xfac697827902e2))))) (q (q (q (q (w 0x342c2558d8f08ca 0x34545b684bf0026 0x187c48280190002 0xc0068d890016) (w 0x22a2001c00f002e 0xc005c019134e 0x4e46b8304801b 0x6400bc0370711)) (q (w 0x1b445cd401d8006 0x269c00c4007800e 0x1e0078006804f 0xc00689a70039) (w 0xc02780190002 0x342dc8002801b 0x98414c40038032 0x34da006c003035e))) (q (q (w 0x11a00ec003079a 0xeb4599402b8006 0xb2017c0a90a1a 0x274463a8d4901da) (w 0x164a016c0191976 0xc007802d1756 0x16ac2f587508067 0x327c5978bd91656)) (q (w 0xa43d680811a32 0x6bc47a800d001e 0x176201ac0190002 0x1944094814504da) (w 0x111404d805f00fa 0x6bc001800f00c2 0x1a7201bc0190002 0x8ac40a85b11316)))) (q (q (q (w 0xdc2c98bd90252 0xd400780290006 0x64000800d0056 0x604136826e806b) (w 0x18404d844500fa 0x34001800f0b26 0x6400081af11ea 0x164c1348444806f)) (q (w 0x6c16e8c9f165e 0x3447a80350076 0x4001800f035e 0xf441ef40358032) (w 0xc08482610176 0x30ec23c80808073 0xc3d287a10f5a 0x4a400780190002))) (q (q (w 0xee00c80010066 0x20642d884791029 0xa401d880d1022 0xd401c8033001e) (w 0x640008003086a 0x164c3cc83e08077 0xc06a800f0036 0x10d401a803b0252)) (q (w 0x1f441f0403d8006 0x3c00d8593007a 0x10d401a803b01aa 0x18cc1e740358006) (w 0xee00185a707a2 0xf60d983b311d5 0x3c01e81c50b25 0x39c06c403f8006)))))) (q (q (q (q (q (w 0x1de43ca85c30083 0x3c01480190002 0x362022c0350252 0x1e1431588190546) (w 0x6400080450f6e 0x164a022c035001e 0x6c007801d005e 0x1d42f4402f8006)) (q (w 0x2f84053815b0696 0x2142e884eb09da 0xad41e680b708de 0x10d4017800f0316) (w 0xbe00c80010006 0x25bc61c860d0185 0x11e001801909e6 0x163c007802f0b26))) (q (q (w 0x22a401a80450036 0x11c4033404d8006 0xc2c78019056a 0x163c00783e0809f) (w 0x13402785930006 0x22a401a80450036 0x31fa01ac003001e 0xdc40f08d2b073e)) (q (w 0x266c0d481a50db2 0x1160018019001e 0x27c36c82df0d51 0xd742e7864b0426) (w 0x365401b80450b26 0x51c21a800100f2 0x2db41a585af0006 0x201bc019001e)))) (q (q (q (w 0x371a008c0190022 0x169a01ac03500ca 0x1c7422980031156 0x1364338750808b) (w 0x64000802b0656 0xc38e800f0052 0x13c01f80b2809f 0x6400080450daa)) (q (w 0x114c3848003086a 0xd400780290e3a 0x1c4423c8718807f 0x11401c8032808b) (w 0x1c7401484530e2a 0x37aa019c003001e 0x401f80330a8e 0x114c00184350032))) (q (q (w 0xd400780290e3a 0x3344598c708067 0xec15c80eb0422 0x172468a859f1816) (w 0x151c00887190932 0x51c5b680370696 0x438e84530066 0x10d400780290032)) (q (w 0x1b52008c0350006 0xd40088709005e 0x2e3402386d4805f 0x6c01a8709005e) (w 0x148a017c0030022 0xf3423885d11672 0x16f400c818b056a 0xf82019c0030036))))) (q (q (q (q (w 0xcc5c6800f0e12 0xd401780030036 0x16e400580118022 0xcc2005c0110032) (w 0x46007822d019a 0xc1e884890bc1 0xce1198380805f 0x167201ac0030b01)) (q (w 0xf42c640378006 0x400184350016 0x163400540398032 0xee00c80010006) (w 0x1b9429383790769 0xcb403f81b109f2 0x61c11488f70ae2 0xf60018aed09ba))) (q (q (w 0x164c0e88ac90ae1 0x1374001800f0452 0x5a44b5403d807a 0x69c47a8571065a) (w 0xc21a8039007a 0x155c00580190002 0x2c00c80010006 0x3c1aa817e8073)) (q (w 0x2c9c6be403d8006 0x56416283950796 0x25cc2cf800f003e 0x25ac0b2822d042e) (w 0x6c01b8049007a 0xec01a809d15da 0xc0058039086a 0xc26580190002)))) (q (q (q (w 0x3c00580630016 0x46c1198bce8017 0x12341fe85210246 0xc1fa855919d2) (w 0x6e00580190002 0xf44349845d0265 0x62c001857b03fe 0xe4276802e8073)) (q (w 0x62c242823317c2 0xc000800d0b1e 0x2c00c83890036 0xe24001801b079e) (w 0xfa200dc0190016 0x11c42e881cd0a8a 0x6c15a83cd003a 0x12ac000800d0b1e))) (q (q (w 0x3600580030032 0x305463882251429 0x6e0d788f50056 0x156c00ec4c30065) (w 0x2c00c80010006 0x6400082330c8a 0x1e63880068057 0x4c37a84730df1)) (q (w 0x2c3708cf50956 0xac019c00f0052 0xe24000801b0b1e 0x3400580030032) (w 0x13cc24e860c8037 0x163c0018019014a 0x1c112801b17b2 0xe242558001001a))))))))) (q (q (q (q (q (q (q (w 0x3600580030032 0x8ac0b285a917c1 0xc0078185034e 0x2c25580190002) (w 0x641c4800d0037 0xc047400d8016 0x6d201cc00b001a 0x2c00c80010942)) (q (w 0xe400584ab000e 0x28e40a8403b801a 0x12ac00780290026 0x6201ec05f0016) (w 0x2db401e403f98ca 0x1da40f88211007e 0x42508c670bc6 0x1c01d800b0032))) (q (q (w 0x3401c800b0956 0x107402c848e8077 0x23d424f826d02f2 0x14414086090fc2) (w 0xc0078d19035e 0x2c25580190002 0xfc2c78046807f 0xc01c80070076)) (q (w 0xe6006800b0956 0xc042b084a10bb9 0x16a41fd81691966 0xb465187e117b2) (w 0x2c255800313a2 0x40d38185001e 0x10c2b7403b8032 0x12ac001800f07ea)))) (q (q (q (w 0x6400081a70016 0x16c1ff848e807f 0x128401e85e9042a 0x6c5b6803b0006) (w 0x3c008856f001a 0x69c01f800b0956 0x3601c80190002 0xe4006851509b1)) (q (w 0x2bec0bd400d8006 0xc4cd8517110a 0x4600580190002 0x29e43a2848d021d) (w 0x150200dc00318e2 0x6c0ea85550c76 0x6400083890022 0x2a0400d40118016))) (q (q (w 0xc00884a10b4e 0x5ac10740118016 0x64000822b18fe 0x360c35540398016) (w 0x1d4438e803b8ff6 0xee229803a807b 0x13438e40218042 0x1284010cb6d0042)) (q (w 0x3b432d80390c6a 0x274401681a301a2 0x6400080111976 0x3c014800b0956) (w 0x1fec0f683a48023 0x12ec3a884310e3a 0x8b405c4039807a 0x2a0400d80190002))))) (q (q (q (q (w 0xc31a84a10b4e 0x6843c0403d8016 0x367432d403f81ce 0xc00c803f0042) (w 0x18d4008800f0052 0x2962021c00b0956 0x11638e854708a6 0x14246853509b5)) (q (w 0x11401f80430042 0x6c008800f0052 0x18d425085a71502 0x2c255803d0006) (w 0xc2a6801c800b 0x7600580190002 0x2c00c810d0001 0x1400e80328043))) (q (q (w 0x7600180110b1e 0x2c001801b011e 0x6e00680110042 0x5fc00e84a115a5) (w 0x6c115816518fe 0x2c00c8001000a 0x1600180110b1e 0x11c4306855307d1)) (q (w 0x64213850304ca 0x1600580050006 0x1a82008c03b0169 0x6400083bf1756) (w 0x2c25580391762 0x6c5d58cc08037 0x6400080391762 0x3c00584ab0052)))) (q (q (q (w 0x34465d8109001a 0x6400080030022 0x3c014800b0956 0x20d404687fa8023) (w 0x6e05a84530eae 0x12ac014847d0006 0x9200ec00f0016 0xedc0118d7b035a)) (q (w 0x20742788453044a 0xa400c8001106a 0x1400186d9067a 0x34007800b0956) (w 0x241c68280fc8043 0x3c0148233066a 0x1f141de85f68067 0x11f4229892d1056))) (q (q (w 0x840198029062a 0x32ec0018109001e 0x2c008801d01a2 0x64000800d000a) (w 0x271c1dc89f68073 0x12dc50e8e0f0077 0xcc01c80fb0976 0x2c255802908fa)) (q (w 0xc0848021001e 0x1400e80d11976 0x4400c8001001a 0x16545e98d7a8073) (w 0x11e43fb403d844a 0x18b422983b7007a 0xe43e487ef0ff6 0x12ac0148021124a)))))) (q (q (q (q (q (w 0x2c36c833d001e 0x4240008cbb0022 0x34002801d01a2 0xca008c0030032) (w 0x18fc06887210212 0x1ccc22982571b2a 0xcf401480190002 0x14c45b680030db2)) (q (w 0x12ac0028d151a16 0x76006800f0016 0x42401540118022 0xefc068802d0d0e) (w 0x7425d8bbd1bba 0x1c7438a84ef08a6 0x400180110e12 0x12ac014847d0032))) (q (q (w 0x46006800f0016 0x12ec25b803b04d5 0x1e043c388d70f26 0x11f4001801b01ce) (w 0x3c00584ab0052 0x382a00ec011001a 0xa400e871d0a8e 0x172200ec011001e)) (q (w 0x9ac2a383e30dbe 0x114c2558003137e 0x187c6858d15062a 0xa4008801d0a62) (w 0x12ac00286d9001e 0x1a92008c00d0016 0x1cc2d58d95119a 0x942f68022803b)))) (q (q (q (w 0x1436c833d0956 0x22140058003001a 0x8600c80010022 0x29e40c980fd0abd) (w 0x34465d829b053a 0x41f68021011a 0x64007802908fa 0x1400186d90a3e)) (q (w 0x86008800d0016 0xc011c5ed0169 0x29e2012c00b0956 0x34465d829b07c2) (w 0xa401087c9004a 0x1b6428f84ab001e 0x2c001800d000a 0x8600c80010022))) (q (q (w 0x17c1ad805d02bd 0x12ec5b183a10496 0x196400e8687077e 0x8438a8be909de) (w 0x12ac007802908fa 0x1436c833d0a3e 0x22140058003001a 0x8600c80010022)) (q (w 0x17b413583e30b2d 0x8436c80290006 0x2c2558005001e 0xaa2010c011001a) (w 0x147c19e8885003a 0x2c00c80010006 0x109c01780ea803b 0x2db42d7801d0006))))) (q (q (q (q (w 0x1436c80110042 0xb8441f4005801a 0x1d5c0c98d271616 0x235c22986ab04b6) (w 0xc446c1805f00d6 0x4001814501ae 0x3c00f82ad0032 0x1c92006c005006a)) (q (w 0x8cc4818af90996 0x2da430883bf072a 0x235c3c980130976 0x34073877b0e46) (w 0x12ac00c80010006 0x3c00f84dd0016 0x242006c005006a 0x1e041ba845301ce))) (q (q (w 0x12ac001800d0ff6 0xd4007801f0016 0x382c38e400d800a 0x462a3800f003e) (w 0x360028035001a 0x2009c1e70289 0xd400f8019002a 0x113406b4015801e)) (q (w 0x12ac009801d802a 0x3c01a801f0016 0x1642009c00d000a 0xc5068d8d00ee) (w 0x2572010c0190002 0x9600182b513f2 0x1dfc01080d7089a 0x740078035003e)))) (q (q (q (w 0x3c01a801f0026 0x152a009c00d000a 0xefc07b84bb018a 0x1c8c3c3868f03ce) (w 0x111c182401d81ce 0x84012844d0c1a 0x4c073877f003a 0x2c25580190002)) (q (w 0x140078035003e 0x2b40044013801a 0x2c25580190002 0x3c01a801f01ce) (w 0x4c3c08015089a 0x3401a800b0956 0x11340524009800a 0x24384804b0976))) (q (q (w 0x2c25580190002 0x1322004c00d0006 0x257411581651206 0x8401886d90b3a) (w 0xc3c5877f023a 0x2c25580190002 0x3c0028035003e 0x39c00d400d8012)) (q (w 0x12ac23e8003001a 0x3c004801f0016 0x102004c005006a 0x243d9878106ea) (w 0x2c25580190002 0x1401a800f003e 0x2600280350022 0x34008c0e70045))))))) (q (q (q (w 0x7c00584ab0006 0x240028035001e 0x340088780801b 0x7c00584ab0006) (w 0x240028035001e 0x12ec1df80ee801b 0xc00684ef0bda 0x26004800b08fa)) (q (w 0x8425580d3000d 0x2401b85af16da 0x400280030016 0x95c68540078032) (w 0x7c30f80e70956 0x2db4050800f006a 0x345400c8001000a 0x14c40058009000e))) (q (q (w 0x17b45de400d8012 0xd400f861f01ce 0xc5b680a1001e 0x345400c8001000a) (w 0x12ac0048d0b000e 0x9c001c00d0016 0x2c00c8001002e 0x3c00180630006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h31 h48 h55 h59 h61 h62 h64 h79 h92 h95 h112 h119 h123 h125 h126 h128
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
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2082589 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4117,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2114,Z3424⟩,⟨(R Z347 u79 79),(R (R Z1337 u92 92) u94 94),(R u13 Z2283 13),Z3868⟩,⟨Z565,(R u98 Z1735 98),Z2653,(R Z3964 u79 79)⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z2920,Z4038⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1205 u20 20) u22 22),(R u98 Z2158 98),Z3585⟩,⟨Z404,Z1400,(R u126 Z2365 126),Z3911⟩,⟨(R Z616 u92 92),Z1778,Z2694,Z3982⟩,⟨(R Z941 u20 20),(R (R (R Z1979 u47 47) u55 55) u167 167),Z2968,Z4057⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,Z1228,(R u111 Z2203 111),Z3651⟩,⟨Z486,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2511,Z3928⟩,⟨Z729,(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z4001⟩,⟨(R u82 Z1000 82),Z2021,Z3087,Z4075⟩⟩,⟨⟨Z305,Z1265,(R u48 Z2242 48),Z3773⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),Z2598,(R Z3946 u14 14)⟩,⟨Z820,Z1860,Z2802,Z4020⟩,⟨Z1065,(R Z2062 u112 112),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,(R u34 Z2122 34),Z3491⟩,⟨(R Z352 u79 79),Z1349,(R u111 Z2303 111),Z3898⟩,⟨Z592,(R u98 Z1740 98),(R Z2671 u20 20),(R Z3968 u79 79)⟩,⟨(R u82 Z909 82),(R u34 (R u6 Z1923 6) 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4043⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,Z2166,Z3602⟩,⟨(R u13 (R u1 Z417 1) 13),(R (R Z1418 u20 20) u26 26),(R u127 (R u111 Z2420 111) 127),Z3915⟩,⟨(R u13 Z634 13),Z1782,Z2700,Z3986⟩,⟨Z951,(R u111 Z1986 111),Z2994,Z4061⟩⟩,⟨⟨Z176,Z1232,(R u111 Z2214 111),Z3670⟩,⟨Z498,(R u30 Z1617 30),Z2538,Z3933⟩,⟨Z782,(R u98 Z1827 98),(R (R Z2778 u22 22) u62 62),Z4006⟩,⟨(R Z1021 u92 92),(R u48 Z2029 48),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4080⟩⟩,⟨⟨Z317,Z1273,Z2257,Z3799⟩,⟨Z532,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3950 u14 14)⟩,⟨(R (R Z828 u79 79) u112 112),Z1881,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4024⟩,⟨Z1074,Z2070,Z3318,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4127,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3498⟩,⟨Z384,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2329,Z3902⟩,⟨Z598,Z1751,Z2680,(R Z3973 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),Z2948,Z4047⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,Z2179,Z3633⟩,⟨(R u13 (R u1 Z424 1) 13),(R u30 (R u13 Z1453 13) 30),(R u48 Z2446 48),Z3920⟩,⟨Z710,Z1794,(R (R (R Z2724 u55 55) u61 61) u181 181),Z3991⟩,⟨Z962,(R u111 Z1999 111),Z3001,Z4066⟩⟩,⟨⟨Z187,Z1247,(R u48 Z2228 48),Z3706⟩,⟨Z512,(R (R (R Z1631 u31 31) u64 64) u160 160),(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨(R u48 Z786 48),(R u98 Z1837 98),Z2783,Z4010⟩,⟨Z1051,Z2041,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4084⟩⟩,⟨⟨(R Z323 u5 5),Z1282,Z2269,Z3817⟩,⟨Z546,(R u34 Z1720 34),Z2636,(R Z3955 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,Z2898,Z4029⟩,⟨(R u82 Z1115 82),Z2083,Z3322,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4131,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1190,(R u98 Z2151 98),Z3524⟩,⟨(R Z400 u70 70),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u126 Z2361 126),Z3906⟩,⟨(R Z612 u92 92),Z1765,Z2690,(R Z3977 u79 79)⟩,⟨Z936,Z1959,(R (R Z2961 u123 123) u125 125),Z4052⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1224,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3641⟩,⟨(R u65 Z446 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3924⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u34 Z1800 34),Z2736,Z3995⟩,⟨Z967,(R u48 Z2013 48),(R u126 Z3010 126),Z4071⟩⟩,⟨⟨(R u65 Z233 65),(R Z1256 u26 26),(R u48 Z2235 48),Z3747⟩,⟨Z519,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),(R Z3942 u14 14)⟩,⟨(R u48 Z797 48),Z1850,(R u126 Z2793 126),Z4014⟩,⟨Z1058,Z2053,(R (R Z3123 u92 92) u128 128),Z4092⟩⟩,⟨⟨Z333,Z1287,(R Z2274 u112 112),Z3848⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),(R Z3959 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1903,(R (R Z2909 u119 119) u128 128),Z4034⟩,⟨Z1132,Z2096,Z3328,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2115,Z3446⟩,⟨(R Z348 u79 79),Z1341,(R u13 Z2285 13),Z3895⟩,⟨Z571,(R u98 Z1736 98),Z2655,(R Z3965 u79 79)⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z2922,Z4039⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4145,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1210,(R u98 Z2160 98),Z3586⟩,⟨(R Z405 u70 70),Z1401,(R u126 Z2374 126),Z3912⟩,⟨(R Z617 u92 92),Z1779,Z2696,Z3983⟩,⟨Z948,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z2990 u26 26) u62 62),Z4058⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1229,Z2205,Z3661⟩,⟨Z489,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2512,Z3929⟩,⟨(R u13 Z735 13),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z4003⟩,⟨(R u82 Z1008 82),(R u48 Z2025 48),Z3091,Z4076⟩⟩,⟨⟨Z308,Z1267,Z2247,Z3774⟩,⟨Z529,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3947 u14 14)⟩,⟨(R (R Z825 u79 79) u112 112),Z1866,Z2859,Z4021⟩,⟨Z1069,Z2064,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1161,(R u34 Z2125 34),Z3493⟩,⟨Z353,Z1355,(R u111 Z2304 111),Z3899⟩,⟨Z593,(R u98 Z1742 98),(R Z2673 u20 20),(R Z3969 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4044⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,Z2170,Z3603⟩,⟨(R u1 Z420 1),(R (R Z1420 u20 20) u26 26),(R u127 (R u111 Z2422 111) 127),Z3916⟩,⟨(R u13 Z637 13),Z1789,Z2706,Z3987⟩,⟨Z952,(R u111 Z1989 111),Z2995,Z4062⟩⟩,⟨⟨Z177,Z1233,(R Z2220 u123 123),Z3691⟩,⟨Z501,(R u30 Z1618 30),Z2539,Z3934⟩,⟨Z783,(R u98 Z1828 98),(R (R Z2779 u22 22) u62 62),Z4007⟩,⟨Z1023,(R u48 Z2031 48),(R (R (R Z3096 u59 59) u64 64) u188 188),Z4081⟩⟩,⟨⟨Z318,Z1274,Z2258,Z3800⟩,⟨Z536,(R u98 (R u65 Z1694 65) 98),Z2623,(R Z3951 u14 14)⟩,⟨Z830,Z1882,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4026⟩,⟨Z1075,Z2076,Z3319,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3500⟩,⟨Z387,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2330 48),Z3903⟩,⟨Z600,Z1754,Z2681,(R Z3974 u79 79)⟩,⟨Z917,(R u98 Z1943 98),Z2958,Z4048⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1218,Z2185,Z3635⟩,⟨(R u65 Z434 65),(R u30 (R u13 Z1455 13) 30),(R u48 Z2448 48),Z3921⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1795,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3992⟩,⟨Z963,(R u111 Z2002 111),(R u126 Z3003 126),Z4067⟩⟩,⟨⟨(R Z189 u66 66),Z1248,(R u48 Z2229 48),Z3725⟩,⟨Z513,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨(R u48 Z787 48),(R u98 Z1839 98),(R u126 Z2787 126),Z4011⟩,⟨Z1052,Z2043,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4089⟩⟩,⟨⟨Z329,Z1283,(R Z2270 u112 112),Z3823⟩,⟨Z547,(R u34 Z1721 34),(R (R Z2641 u119 119) u123 123),(R Z3956 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z2901,Z4030⟩,⟨(R (R Z1126 u70 70) u94 94),Z2088,Z3323,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4141,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1191,(R u98 Z2152 98),Z3546⟩,⟨(R Z401 u70 70),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2362,Z3907⟩,⟨Z613,Z1766,Z2691,(R Z3978 u79 79)⟩,⟨Z937,Z1962,(R Z2963 u125 125),Z4053⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1225,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3642⟩,⟨(R u65 Z447 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3925⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u34 Z1801 34),Z2745,Z3996⟩,⟨Z969,(R u48 Z2016 48),Z3015,Z4072⟩⟩,⟨⟨(R u65 Z239 65),(R Z1260 u26 26),(R u48 Z2236 48),Z3749⟩,⟨Z522,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u98 (R u82 Z2587 82) 98),(R Z3943 u14 14)⟩,⟨Z814,Z1852,(R u126 Z2794 126),Z4017⟩,⟨Z1059,Z2056,(R u126 Z3220 126),Z4093⟩⟩,⟨⟨Z336,(R u82 Z1322 82),(R Z2275 u112 112),Z3849⟩,⟨(R Z559 u79 79),(R u98 Z1730 98),(R (R Z2646 u119 119) u123 123),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z2910 u119 119) u128 128),Z4035⟩,⟨Z1135,Z2106,Z3357,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2117,Z3488⟩,⟨(R Z350 u79 79),Z1343,(R u13 Z2294 13),(R Z3896 u14 14)⟩,⟨(R Z588 u140 140),(R u98 Z1737 98),Z2664,(R Z3966 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4040⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1211,(R u98 Z2161 98),Z3598⟩,⟨Z406,Z1404,(R u126 Z2375 126),Z3913⟩,⟨(R u13 Z630 13),Z1780,Z2697,Z3984⟩,⟨Z949,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z2991 u26 26) u62 62),Z4059⟩⟩,⟨⟨Z172,Z1230,(R u111 Z2207 111),Z3665⟩,⟨Z491,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z2525,Z3930⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u34 Z1814 34),Z2753,Z4004⟩,⟨(R u82 Z1009 82),(R u48 Z2026 48),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4077⟩⟩,⟨⟨Z309,Z1268,Z2252,Z3793⟩,⟨Z530,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3948 u14 14)⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1874 u5 5),Z2878,Z4022⟩,⟨Z1070,Z2065,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4125,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1167,(R u34 Z2128 34),Z3495⟩,⟨Z362,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u111 Z2313 111),Z3900⟩,⟨Z595,(R u98 (R Z1745 u66 66) 98),Z2678,(R Z3970 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z2946,Z4045⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1215,Z2172,Z3613⟩,⟨(R u1 Z421 1),Z1447,(R u127 (R u111 Z2425 111) 127),(R Z3918 u14 14)⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),Z1791,(R (R (R Z2721 u55 55) u61 61) u181 181),Z3988⟩,⟨Z960,(R u111 Z1993 111),(R u126 Z2997 126),Z4063⟩⟩,⟨⟨Z184,Z1234,Z2223,Z3697⟩,⟨(R Z509 u66 66),(R u30 Z1620 30),(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨(R u48 Z784 48),(R u98 Z1829 98),(R u126 Z2781 126),Z4008⟩,⟨Z1038,Z2034,Z3111,Z4082⟩⟩,⟨⟨Z319,Z1277,Z2259,Z3810⟩,⟨Z541,(R u98 (R u65 Z1695 65) 98),Z2624,(R Z3953 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4027⟩,⟨(R u82 Z1103 82),Z2077,Z3320,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4129,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3503⟩,⟨Z398,Z1381,(R u48 Z2331 48),Z3904⟩,⟨Z604,Z1763,Z2682,(R Z3975 u79 79)⟩,⟨Z934,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z4050⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1222,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3637⟩,⟨(R u65 Z440 65),(R u13 Z1464 13),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3922⟩,⟨(R (R Z719 u70 70) u77 77),Z1796,Z2732,Z3993⟩,⟨Z964,(R Z2007 u119 119),(R u126 Z3004 126),Z4068⟩⟩,⟨⟨(R Z190 u66 66),Z1251,(R u48 Z2230 48),Z3726⟩,⟨Z517,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),(R (R Z3940 u14 14) u79 79)⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),(R u126 Z2788 126),Z4012⟩,⟨Z1053,Z2044,(R (R Z3121 u92 92) u123 123),Z4090⟩⟩,⟨⟨Z330,Z1285,(R Z2271 u112 112),Z3842⟩,⟨Z548,(R u34 Z1723 34),(R (R Z2642 u119 119) u123 123),(R Z3957 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1900,(R (R Z2906 u119 119) u128 128),Z4031⟩,⟨Z1129,Z2089,Z3325,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1192,(R u98 Z2154 98),Z3560⟩,⟨(R Z402 u70 70),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u126 Z2363 126),Z3908⟩,⟨(R Z614 u92 92),Z1769,Z2692,(R Z3979 u79 79)⟩,⟨(R Z938 u20 20),Z1965,(R (R Z2964 u123 123) u125 125),Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1226,(R u111 Z2197 111),Z3644⟩,⟨(R u65 Z452 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2488,Z3926⟩,⟨(R (R Z723 u70 70) u94 94),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨(R u82 Z997 82),(R u48 Z2019 48),Z3071,Z4073⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1262,(R u48 Z2240 48),Z3756⟩,⟨Z524,Z1659,Z2594,(R Z3944 u14 14)⟩,⟨Z815,Z1854,Z2795,Z4018⟩,⟨Z1063,(R Z2059 u112 112),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4094⟩⟩,⟨⟨Z342,(R u82 Z1323 82),Z2276,Z3854⟩,⟨(R Z560 u79 79),(R u98 Z1731 98),Z2647,(R Z3962 u79 79)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u34 Z1906 34),(R Z2911 u128 128),Z4036⟩,⟨(R (R Z1150 u31 31) u151 151),Z2109,Z3359,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,(R u34 Z2119 34),Z3489⟩,⟨(R Z351 u79 79),Z1344,(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3897 u79 79)⟩,⟨(R Z590 u140 140),(R u98 Z1739 98),(R Z2670 u20 20),(R Z3967 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4042⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1212,(R u98 Z2163 98),Z3601⟩,⟨(R u13 (R u1 Z411 1) 13),Z1413,(R Z2377 u112 112),Z3914⟩,⟨(R u13 Z631 13),Z1781,Z2699,Z3985⟩,⟨Z950,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u126 Z2992 126),Z4060⟩⟩,⟨⟨Z175,Z1231,(R u111 Z2209 111),Z3666⟩,⟨Z497,Z1606,Z2537,Z3932⟩,⟨Z777,(R u98 Z1826 98),Z2756,Z4005⟩,⟨(R u82 Z1012 82),(R u48 Z2028 48),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4079⟩⟩,⟨⟨Z310,Z1271,Z2253,Z3794⟩,⟨Z531,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3949 u14 14)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1877 u5 5),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4023⟩,⟨Z1072,Z2067,Z3317,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4126,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3496⟩,⟨(R Z378 u136 136),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2327 u77 77) u125 125),Z3901⟩,⟨Z596,Z1746,Z2679,(R Z3971 u79 79)⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z2947,Z4046⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,Z2174,Z3632⟩,⟨(R u13 (R u1 Z423 1) 13),(R u30 Z1452 30),(R (R u111 (R Z2430 u79 79) 111) u112 112),(R Z3919 u79 79)⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),Z1792,(R (R (R Z2722 u55 55) u61 61) u181 181),Z3990⟩,⟨Z961,Z1997,(R u126 Z2998 126),Z4065⟩⟩,⟨⟨Z185,Z1235,(R u48 Z2224 48),Z3703⟩,⟨(R Z510 u66 66),Z1623,(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨Z785,(R u98 Z1836 98),Z2782,Z4009⟩,⟨(R (R Z1044 u5 5) u22 22),Z2040,(R (R Z3118 u123 123) u128 128),Z4083⟩⟩,⟨⟨Z320,Z1280,Z2265,Z3813⟩,⟨Z542,(R u34 Z1719 34),Z2630,(R Z3954 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,Z2897,Z4028⟩,⟨(R u82 Z1109 82),Z2080,Z3321,Z4106⟩⟩⟩,⟨⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1182,(R u98 Z2148 98),Z3505⟩,⟨Z399,(R (R Z1388 u92 92) u95 95),(R (R Z2354 u14 14) u62 62),Z3905⟩,⟨Z606,Z1764,Z2683,(R Z3976 u79 79)⟩,⟨Z935,Z1958,(R (R Z2960 u123 123) u125 125),Z4051⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1223,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3639⟩,⟨(R u65 Z441 65),(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3923⟩,⟨(R (R Z720 u77 77) u94 94),Z1799,Z2733,Z3994⟩,⟨Z966,Z2011,Z3007,Z4069⟩⟩,⟨⟨(R u65 Z232 65),Z1254,Z2233,Z3745⟩,⟨Z518,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),(R Z3941 u14 14)⟩,⟨(R u48 Z796 48),(R u98 Z1841 98),Z2789,Z4013⟩,⟨Z1057,Z2047,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4091⟩⟩,⟨⟨Z332,Z1286,(R Z2272 u112 112),Z3847⟩,⟨Z554,(R u34 Z1724 34),(R Z2643 u119 119),(R Z3958 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1901,(R (R Z2907 u119 119) u128 128),Z4032⟩,⟨Z1130,Z2093,Z3327,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1202,(R u98 Z2157 98),Z3582⟩,⟨(R Z403 u70 70),(R (R Z1393 u95 95) u123 123),Z2364,Z3910⟩,⟨(R Z615 u92 92),Z1770,Z2693,Z3981⟩,⟨(R Z940 u20 20),Z1971,Z2965,Z4055⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,Z1227,(R u111 Z2201 111),Z3649⟩,⟨(R Z455 u77 77),(R (R (R Z1498 u77 77) u94 94) u125 125),Z2499,Z3927⟩,⟨(R u13 Z726 13),(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3998⟩,⟨(R u82 Z999 82),(R u48 Z2020 48),Z3085,Z4074⟩⟩,⟨⟨Z300,Z1264,(R u48 Z2241 48),Z3765⟩,⟨Z525,(R u34 (R u1 Z1663 1) 34),Z2597,(R Z3945 u14 14)⟩,⟨Z817,Z1855,(R u126 Z2799 126),Z4019⟩,⟨Z1064,(R Z2061 u112 112),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4095⟩⟩,⟨⟨Z345,(R u82 Z1334 82),Z2281,Z3866⟩,⟨(R Z564 u79 79),(R u98 Z1732 98),Z2652,(R Z3963 u79 79)⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z2912,Z4037⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2112,Z3385,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
