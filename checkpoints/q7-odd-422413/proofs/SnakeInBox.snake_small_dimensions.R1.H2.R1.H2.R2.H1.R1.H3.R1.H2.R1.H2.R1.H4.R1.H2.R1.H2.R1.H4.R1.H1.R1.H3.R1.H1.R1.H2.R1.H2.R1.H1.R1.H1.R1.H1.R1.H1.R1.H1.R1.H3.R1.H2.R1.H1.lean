import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (lf 155659) (lf 32439284424723) (lf 14698569931) (lf 3342667)) (node (lf 10182981059645553156114) (lf 1414163272302936090) (lf 136905372803303) (lf 95667712540696)) (node (lf 121506840682645) (lf 1745091) (lf 68727597867123) (lf 119858445107246)) (node (lf 1400875) (lf 1744981) (lf 3293443) (lf 16241942642))) (node (node (lf 4765048839) (lf 8929061900174174208146) (lf 139103053717661) (lf 3440993)) (node (lf 100615582834835) (lf 68723570860061) (lf 1630362445917470762) (lf 10940022812)) (node (lf 10805805208) (lf 127007486173319) (lf 139104933028021) (lf 12214640694)) (node (lf 129205167022219) (lf 48934106587207) (lf 3490079) (lf 15369683030))) (node (node (lf 11476787339) (lf 31339772796967) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 972865490711134356) (lf 106115557138589) (lf 132507057873069) (lf 11678277678)) (node (lf 1876137) (lf 129207314800843) (lf 136905574121688) (lf 126456320278586)) (node (lf 15906349229) (lf 1777753) (lf 3277107) (lf 15705350250))) (node (node (lf 1812127763) (lf 66524816023607) (lf 1612345848116297798) (lf 3187075)) (node (lf 50031738707979) (lf 106115557105825) (lf 132506990739632) (lf 15436374118)) (node (lf 100617059360903) (lf 13893165199) (lf 139104127525053) (lf 133053792796736)) (node (lf 96218677297294) (lf 1117012018962530456) (lf 3375425) (lf 138554169589866)))) (node (node (node (lf 1335431) (lf 102816619602099) (lf 1810525) (lf 3424599)) (node (lf 117108525703317) (lf 103366643826858) (lf 136904835915945) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 1745101) (lf 68727597867093) (lf 128654538260526)) (node (lf 58827831861259) (lf 7852466261) (lf 3449251) (lf 14362984534))) (node (node (lf 11208417415) (lf 7852171315) (lf 1135028616763703452) (lf 3162467)) (node (lf 118209782161559) (lf 68723839311917) (lf 130307900334251) (lf 105563585773596)) (node (lf 417827) (lf 8486466154191170060422) (lf 9150688575524852891828) (lf 16107618358)) (node (lf 8633913991695749628042) (lf 1540279456911474758) (lf 3260709) (lf 133055269191766))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 8929260084949279064226) (lf 3359091)) (node (lf 118757994471572) (lf 139101174472861) (lf 139104396091597) (lf 12483584058)) (node (lf 1026919682631073954) (lf 8634004080183119200394) (lf 136905574121688) (lf 136351925076026)) (node (lf 166029410254886) (lf 66526426882073) (lf 3522871) (lf 16242221170))) (node (node (lf 5570256915) (lf 66524816023605) (lf 128108608643271) (lf 3416479)) (node (lf 120407060603019) (lf 12953452704) (lf 1666395641519816786) (lf 16241279011)) (node (lf 6715398561535624495238) (lf 63227757764691) (lf 139104060407996) (lf 1687747)) (node (lf 132503030849705) (lf 51133398278171) (lf 3522881) (lf 136355683172466)))) (node (node (node (lf 1597579) (lf 133603213615283) (lf 68725718605853) (lf 3391835)) (node (lf 3691192343) (lf 102816283967642) (lf 136904835670185) (lf 10201374744)) (node (lf 8117414157133615890572) (lf 1630279) (lf 112434676557187076642734132) (lf 138550143057966)) (node (lf 96218878664843) (lf 16443416787) (lf 3383707) (lf 15436726374))) (node (node (lf 1138699) (lf 12685058227) (lf 1761487) (lf 3457383)) (node (lf 963853893275631750) (lf 106115557187757) (lf 129758144315562) (lf 119857237147676)) (node (lf 1466531) (lf 127557845983430) (lf 66528306077753) (lf 105565599039546)) (node (lf 11879686315) (lf 14564384979) (lf 3326251) (lf 15369715802))) (node (node (lf 112160656171146) (lf 12282380438) (lf 893029) (lf 3539315)) (node (lf 6107144219) (lf 9298023808194401697964) (lf 8855504637150434525356) (lf 1687587)) (node (lf 56628540203047) (lf 15906480331) (lf 68727329235005) (lf 13825998912)) (node (lf 97318524510375) (lf 119311441764505) (lf 3359035) (lf 128658296356966))) (node (node (lf 12013707411) (lf 94300641436780481642561560) (lf 127558852821190) (lf 3408255)) (node (lf 981870491076804746) (lf 811075) (lf 134706483716307) (lf 16912769148)) (node (lf 1384489) (lf 63228026183699) (lf 1056893) (lf 14631329882)) (node (lf 864788446912544936) (lf 1558296054712582170) (lf 3227973) (lf 864788446912544936)))) (node (node (node (lf 1105927) (lf 133603213598867) (lf 12839492372788973043740) (lf 3244381)) (node (lf 5838659603) (lf 35738222026781) (lf 9150666052578913616040) (lf 16107372568)) (node (lf 2342938) (lf 127007486189767) (lf 139104664576213) (lf 13087719478)) (node (lf 129204227498123) (lf 16443482325) (lf 3359007) (lf 16644685944))) (node (node (lf 10403029131) (lf 16443220149) (lf 193522637176920) (lf 3391851)) (node (lf 88520954929301) (lf 139100906021045) (lf 1639370194860933164) (lf 133051376877596)) (node (lf 1417379) (lf 120410416455883) (lf 13872528070710125199416) (lf 117660227125306)) (node (lf 12685025453) (lf 14430134471) (lf 3457327) (lf 133055537627226))) (node (node (lf 95667109314694) (lf 31339772813337) (lf 1941733) (lf 3375481)) (node (lf 3959644171) (lf 1441222253865304120) (lf 16175169768) (lf 14630469667)) (node (lf 127005338443943) (lf 15906480269) (lf 14020102025498287898684) (lf 15369502784)) (node (lf 792729753094504590) (lf 136903762026649) (lf 3506491) (lf 138553901154406))) (node (node (lf 14161207443) (lf 33539064422427) (lf 127008761233574) (lf 3539327)) (node (lf 1286173) (lf 1859779) (lf 134156727894194) (lf 11677491246)) (node (lf 11879653543) (lf 133605361361107) (lf 1056833) (lf 15705071722)) (node (lf 1080969475564880040) (lf 14832853147) (lf 3162439) (lf 1080969475564880040))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878470707) (lf 14698569883) (lf 3162451)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 132506789404873) (lf 100065759117336)) (node (lf 121506840682637) (lf 1679561) (lf 66528306159701) (lf 11677769774)) (node (lf 32438747504683) (lf 5973385299) (lf 3326211) (lf 16643981379))) (node (node (lf 10134610055) (lf 8929061901273685835922) (lf 139103053652125) (lf 3490145)) (node (lf 118207768879251) (lf 35738221977629) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 12886220956) (lf 127008023044231) (lf 136905641074869) (lf 15369420854)) (node (lf 6862972516324592599178) (lf 48934106587159) (lf 3522847) (lf 126458199326806))) (node (node (lf 13624270987) (lf 31339772698647) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 972865490711134356) (lf 139101174472885) (lf 139104127639757) (lf 12214255651)) (node (lf 1482925) (lf 129206509461643) (lf 16712106216) (lf 128655343566906)) (node (lf 15906218125) (lf 5973401685) (lf 3359031) (lf 1966181))) (node (node (lf 3422740499) (lf 31339772715033) (lf 1612345848116297766) (lf 3219847)) (node (lf 102814874558611) (lf 12953551024) (lf 1990771) (lf 15704809578)) (node (lf 127005875364007) (lf 113813011087502) (lf 139104597410012) (lf 136352327729216)) (node (lf 106114751783085) (lf 1117012018962432152) (lf 3408193) (lf 16242311282)))) (node (node (node (lf 1597575) (lf 100617462112403) (lf 6241869909) (lf 3490135)) (node (lf 954862087250813074) (lf 103366643826842) (lf 136905372803273) (lf 13825671192)) (node (lf 8117414157133615939732) (lf 1876173) (lf 68727597867061) (lf 16107552814)) (node (lf 90067113590792198824411146) (lf 7852499029) (lf 3482023) (lf 14631419994))) (node (node (lf 13355901063) (lf 4094107701) (lf 1135028616763637916) (lf 3309923)) (node (lf 118209782145171) (lf 68723839311901) (lf 130307900137643) (lf 13087506460)) (node (lf 811043) (lf 14564270279) (lf 9298262528114529304756) (lf 133053121708086)) (node (lf 1417261) (lf 1540279456911474710) (lf 3309861) (lf 136353804124246))) (node (node (lf 7453250302387237781643) (lf 1396146124410372118) (lf 8929278099347788546210) (lf 3391859)) (node (lf 1269787) (lf 139100905971869) (lf 139104396091565) (lf 12885426211)) (node (lf 1368103) (lf 8634058123378647646346) (lf 2072701) (lf 138550948364346)) (node (lf 20267261994) (lf 8120901717) (lf 3211577) (lf 16643981413))) (node (node (lf 5570453523) (lf 66524816023593) (lf 128108608643239) (lf 3539325)) (node (lf 120409073885339) (lf 581699) (lf 1666395641519816754) (lf 16241680498)) (node (lf 8486322024707362447522) (lf 63228026200147) (lf 1139544861982818492) (lf 14362001475)) (node (lf 132504104607919) (lf 50033349713947) (lf 3547567) (lf 138554706460786)))) (node (node (node (lf 1335443) (lf 102816619585683) (lf 8389369941) (lf 3440987)) (node (lf 5838675991) (lf 1548349) (lf 9150666052579048063176) (lf 15369175064)) (node (lf 19193348118) (lf 56630687883271) (lf 139104933028083) (lf 102266795671606)) (node (lf 129204361732267) (lf 14832836821) (lf 3178773) (lf 15705161834))) (node (node (lf 2885902347) (lf 12148170901) (lf 14631485646) (lf 3539303)) (node (lf 963870385950048390) (lf 106115557187741) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 1859747) (lf 1663051) (lf 66528305946681) (lf 12482797626)) (node (lf 12684992683) (lf 119311441748119) (lf 3359023) (lf 126458467762266))) (node (node (lf 112161729912970) (lf 12282282134) (lf 958565) (lf 3309941)) (node (lf 50031738724379) (lf 9298010295745849426076) (lf 9298226494919463764140) (lf 1687715)) (node (lf 56628540137479) (lf 13758980237) (lf 14020102025498824900700) (lf 117660629778496)) (node (lf 97318524510351) (lf 136903762043081) (lf 3391803) (lf 16108011622))) (node (node (lf 14161191059) (lf 1531963) (lf 127558852821158) (lf 3441023)) (node (lf 981886983818403986) (lf 1630403) (lf 134706483716275) (lf 100067235512366)) (node (lf 3825541159) (lf 102157552558725185994768402) (lf 8658067521) (lf 1597541)) (node (lf 8855301943827497320616) (lf 1558295504352788506) (lf 3260741) (lf 8855301943827497320616)))) (node (node (node (lf 581639) (lf 6863008549520194945170) (lf 139103053766869) (lf 3318163)) (node (lf 3691175943) (lf 68723839311931) (lf 1925227) (lf 133051108442136)) (node (lf 2342934) (lf 113812943986823) (lf 139104664576181) (lf 13825916982)) (node (lf 102816082649227) (lf 14832803989) (lf 3408159) (lf 16913121404))) (node (node (lf 11476770955) (lf 16443154581) (lf 1859683) (lf 3441003)) (node (lf 119307817394327) (lf 103916399599773) (lf 1639378441399468076) (lf 136349911810076)) (node (lf 1482915) (lf 129206509478091) (lf 13872528070710125068344) (lf 119859250413626)) (node (lf 11879686285) (lf 14430134423) (lf 3506479) (lf 136354072559706))) (node (node (lf 113259295359110) (lf 66524279136309) (lf 2007269) (lf 3408249)) (node (lf 6107127819) (lf 1441222253865304120) (lf 132506990739632) (lf 14631067738)) (node (lf 100616656707719) (lf 1062970472097464460) (lf 139104664527069) (lf 126456722931776)) (node (lf 96768768688294) (lf 136903761928345) (lf 3522875) (lf 16108044394))) (node (node (lf 12013756563) (lf 32439015923739) (lf 1908841) (lf 85772107743256)) (node (lf 1279072875734867994) (lf 178127595274306) (lf 134156727763122) (lf 13087653934)) (node (lf 15637749927) (lf 133605092909203) (lf 3162371) (lf 1966147)) (node (lf 1080969475564863656) (lf 121510733439179) (lf 3211591) (lf 1080969475564863656))))) (node (node (node (node (lf 1138823) (lf 92484965266054652776169490) (lf 14698504347) (lf 3293523)) (node (lf 99516071190675) (lf 103916399648939) (lf 132506789404841) (lf 102264782405656)) (node (lf 121508719763613) (lf 1745097) (lf 66528306159669) (lf 15369355310)) (node (lf 32438747488267) (lf 7852433491) (lf 3350935) (lf 16644595832))) (node (node (lf 11208351879) (lf 1482805) (lf 1135028616763703500) (lf 3514795)) (node (lf 100615582834823) (lf 68723839311925) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 12886220952) (lf 7896134315035445444742) (lf 139104664330421) (lf 126456051843126)) (node (lf 8633859947400709554314) (lf 48934106488855) (lf 3178789) (lf 128657222615126))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 133606435250403) (lf 3285391)) (node (lf 118757524684948) (lf 106115557073053) (lf 139104127639725) (lf 12215148598)) (node (lf 1876141) (lf 129207314768011) (lf 16712106200) (lf 16107651130)) (node (lf 8707709976289488486540) (lf 8120901719) (lf 3424567) (lf 1966309))) (node (node (lf 5570224147) (lf 66524279136297) (lf 1612345848116068390) (lf 3375485)) (node (lf 120407060603027) (lf 12953551008) (lf 64329148555315) (lf 1966115)) (node (lf 127005338427527) (lf 1728595) (lf 139104597409980) (lf 138551351017536)) (node (lf 132503030849709) (lf 1117012018828214424) (lf 3440961) (lf 16644964472)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 8389369947) (lf 3539287)) (node (lf 954862087519248530) (lf 103366643761306) (lf 136905372803241) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 1876181) (lf 112434528969722038816768052) (lf 133052584837166)) (node (lf 90068884478223274941366282) (lf 14564368595) (lf 3514795) (lf 1687653))) (node (node (lf 13356032135) (lf 7852204085) (lf 1794263) (lf 3342691)) (node (lf 118209782145159) (lf 95509714816837451367415836) (lf 129758144512202) (lf 13825703964)) (node (lf 1368227) (lf 15638012103) (lf 9298276040562678857908) (lf 136351656640566)) (node (lf 4094009387) (lf 1540279456911376406) (lf 3326245) (lf 138552827412566))) (node (node (lf 95118293049483) (lf 100617327796375) (lf 827491) (lf 3424627)) (node (lf 1946378251) (lf 139100905906333) (lf 132507057627309) (lf 12886237248)) (node (lf 30239724216359) (lf 8634058124478159274122) (lf 68727329366109) (lf 12885450816)) (node (lf 20267261990) (lf 8120901657) (lf 3277113) (lf 16644874360))) (node (node (lf 10134659219) (lf 66524816023577) (lf 128108608413863) (lf 3359103)) (node (lf 120409073868947) (lf 614467) (lf 1666395641519685682) (lf 16643981347)) (node (lf 8486285992611741450374) (lf 63228026216531) (lf 3129472) (lf 14362894422)) (node (lf 132504104607917) (lf 1558296054712647754) (lf 3178821) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 133603213631667) (lf 6241820701) (lf 3490139)) (node (lf 47832447000599) (lf 35738222026805) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 19193348118) (lf 1468220762288046086) (lf 136905641320661) (lf 105565330604086)) (node (lf 102815948431499) (lf 16443449557) (lf 3424537) (lf 1966286))) (node (node (lf 5033385995) (lf 16443154611) (lf 761945) (lf 3309929)) (node (lf 1253401) (lf 139101174472891) (lf 129207784521898) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 66527500640313) (lf 13087752250)) (node (lf 11611234445) (lf 14564384967) (lf 3408175) (lf 128657491050586))) (node (node (lf 113811198697611) (lf 100617260679318) (lf 1876195) (lf 3342709)) (node (lf 3959644179) (lf 9298023808193998979228) (lf 9298240007367613317292) (lf 14362001443)) (node (lf 100617059377319) (lf 15906611405) (lf 14020102025498824900668) (lf 119859653066816)) (node (lf 97318524477583) (lf 119311441666201) (lf 3440955) (lf 133056342933606))) (node (node (lf 10403111059) (lf 33539064487979) (lf 1044962122311188646) (lf 3473791)) (node (lf 981886983818403978) (lf 1663171) (lf 134706483585203) (lf 102266258800686)) (node (lf 7046766631) (lf 102158438002440724053245970) (lf 1056889) (lf 1876163)) (node (lf 1080961229026328744) (lf 14832853203) (lf 3293509) (lf 1080961229026328744)))) (node (node (node (lf 2617434119) (lf 8929061901273753084066) (lf 139103053766861) (lf 3375457)) (node (lf 5838659591) (lf 68723570860085) (lf 59930565173323) (lf 136349643374616)) (node (lf 19193348118) (lf 127008023060679) (lf 134706483601589) (lf 117659958689846)) (node (lf 129205167055019) (lf 16443416725) (lf 3440927) (lf 119861129461846))) (node (node (lf 13624254603) (lf 1098981675319574676) (lf 63229100089443) (lf 3457387)) (node (lf 119307817394325) (lf 139100906021037) (lf 139104396091627) (lf 138548935098396)) (node (lf 1417385) (lf 113813212455051) (lf 13872528070709319761976) (lf 12483076154)) (node (lf 15906250925) (lf 14430036119) (lf 3522863) (lf 138553095848026))) (node (node (lf 113261375774858) (lf 35737953558569) (lf 1892455) (lf 3424633)) (node (lf 6107389979) (lf 175930450911292) (lf 16175169712) (lf 1335397)) (node (lf 127005875314855) (lf 13893198023) (lf 139104664527037) (lf 128655746220096)) (node (lf 96768768688270) (lf 1117012018962530504) (lf 3277117) (lf 133056611369066))) (node (node (lf 14161240211) (lf 1414163272303001642) (lf 66527500754985) (lf 10200834072)) (node (lf 88521223397525) (lf 1646787) (lf 133605831098546) (lf 13825851438)) (node (lf 15637815465) (lf 8043744303020015894674) (lf 3187075) (lf 1966275)) (node (lf 1466419) (lf 121510733439131) (lf 3342663) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 92487031301390908245950482) (lf 990912328639266970) (lf 3359063)) (node (lf 99516339658901) (lf 846779546229620890) (lf 136904835915977) (lf 105563317338136)) (node (lf 6936696433977169445004) (lf 1876169) (lf 68727329415221) (lf 126455514972206)) (node (lf 58827831894059) (lf 5704933397) (lf 3416479) (lf 16913031292))) (node (node (lf 13355835527) (lf 3557187605) (lf 995415378645057692) (lf 3539297)) (node (lf 118207768879239) (lf 35738221912093) (lf 130307900334283) (lf 102265050841116)) (node (lf 352291) (lf 8486430125394151096454) (lf 9298276040563618513076) (lf 128655075131446)) (node (lf 8633913990596238000266) (lf 47834326425623) (lf 3195173) (lf 16107880534))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 8634112179769926238370) (lf 3482023)) (node (lf 118757994471574) (lf 139101174472877) (lf 130307900154029) (lf 12482723875)) (node (lf 1876149) (lf 8043708269824413548682) (lf 16712007896) (lf 133053390143546)) (node (lf 1433647) (lf 5973401625) (lf 3506487) (lf 16241279077))) (node (node (lf 3422773267) (lf 66524279136281) (lf 1612345298024710182) (lf 3391869)) (node (lf 102814874558603) (lf 106115489988768) (lf 64329148424243) (lf 1966243)) (node (lf 127005875298439) (lf 50033618231379) (lf 139104597278908) (lf 1687619)) (node (lf 106114751783081) (lf 1794139) (lf 3506497) (lf 16913399932)))) (node (node (node (lf 1335435) (lf 102816485367955) (lf 6241869853) (lf 3359067)) (node (lf 1237015) (lf 846779546229620890) (lf 132506789159081) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 1026937276964864194) (lf 112434676543674628493180980) (lf 136351119769646)) (node (lf 102816082665643) (lf 14832804051) (lf 3547567) (lf 1876174))) (node (node (lf 891803995751956615) (lf 7852236853) (lf 1794255) (lf 3424615)) (node (lf 819738705199775878) (lf 106115557187765) (lf 129758144512170) (lf 117658213859356)) (node (lf 1400995) (lf 15638143177) (lf 2039929) (lf 138550679928886)) (node (lf 7315365933) (lf 1540278906820018198) (lf 3162411) (lf 14630559834))) (node (node (lf 112711552966797) (lf 12282380454) (lf 860261) (lf 3506547)) (node (lf 3959660571) (lf 7084401006900703232156) (lf 139104127393965) (lf 1597603)) (node (lf 30239724199943) (lf 14832738507) (lf 68727329366077) (lf 13087801408)) (node (lf 166029410254886) (lf 136903762043093) (lf 3309881) (lf 16913309820))) (node (node (lf 10403094675) (lf 94300641405253634983526424) (lf 127008828350631) (lf 3383707)) (node (lf 120409073868939) (lf 680003) (lf 1666395090623021106) (lf 16644333688)) (node (lf 8486322021408760414342) (lf 50033618214931) (lf 8658067577) (lf 14630469699)) (node (lf 132504104607913) (lf 1558296054712647706) (lf 3195205) (lf 132504104607913)))) (node (node (node (lf 873787397950750854) (lf 133602945163411) (lf 8389369885) (lf 3539291)) (node (lf 3691175955) (lf 35738222026797) (lf 9150634525732254580904) (lf 128653061865496)) (node (lf 19193348118) (lf 1468229558381068294) (lf 136905641320629) (lf 12214362166)) (node (lf 129205167038635) (lf 14564368533) (lf 3490077) (lf 16242032754))) (node (node (lf 5033517067) (lf 12685058197) (lf 8657805401) (lf 3342697)) (node (lf 10330573028832560988180) (lf 103916399665309) (lf 1941613) (lf 16107405340)) (node (lf 1384611) (lf 1486246156182241290) (lf 13872528070710125199448) (lf 13825949754)) (node (lf 15906218155) (lf 14564384919) (lf 3440943) (lf 16107913306))) (node (node (lf 113811198697607) (lf 35737953558581) (lf 1908965) (lf 3252619)) (node (lf 6107127827) (lf 1581121) (lf 132507057856689) (lf 14362632278)) (node (lf 96218610196615) (lf 14832738445) (lf 14020102025498824769596) (lf 12885729344)) (node (lf 96218744414351) (lf 136903762043033) (lf 3473723) (lf 136354877866086))) (node (node (lf 12013723795) (lf 33539064487963) (lf 127558852591782) (lf 3506559)) (node (lf 981886983751221386) (lf 1728707) (lf 134156727894226) (lf 105564793733166)) (node (lf 7046897705) (lf 133605092925651) (lf 8658034753) (lf 15436636262)) (node (lf 1080969475564880044) (lf 14832853195) (lf 3342661) (lf 1080969475564880044)))) (node (node (node (lf 4764917767) (lf 8929043885775664726162) (lf 139103053766813) (lf 3408225)) (node (lf 5838921751) (lf 68723570860077) (lf 1630362445917470794) (lf 138548666662936)) (node (lf 106113677893785) (lf 118210990497927) (lf 139104933028053) (lf 119858981978166)) (node (lf 129204361715851) (lf 1761367) (lf 3473695) (lf 14362124374))) (node (node (lf 10403045515) (lf 1499191) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 87971199107220) (lf 139100906021021) (lf 132507057873101) (lf 11677319203)) (node (lf 1482921) (lf 129207314784459) (lf 136905641238745) (lf 15369453626)) (node (lf 12684992653) (lf 972895731106496662) (lf 3162419) (lf 15436914790))) (node (node (lf 113261375774854) (lf 35737953558553) (lf 57731273482279) (lf 3449251)) (node (lf 50031738707987) (lf 175930450911288) (lf 16175136944) (lf 1876131)) (node (lf 127004935774343) (lf 13893197967) (lf 139104664395965) (lf 16107700288)) (node (lf 96768768655502) (lf 977398781112287384) (lf 3350935) (lf 136355146301546))) (node (node (lf 14161436819) (lf 1414163272303001626) (lf 1621361843598295080) (lf 10939990040)) (node (lf 121506840682651) (lf 1679555) (lf 2007157) (lf 117659421818926)) (node (lf 127555161366694) (lf 8929188018558074372242) (lf 3260675) (lf 16241279043)) (node (lf 32439284441139) (lf 121510733373595) (lf 3162443) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17843f7c66f0b31 0x1fce32f85b68fe3 0x19bc2f047f58c5e 0x1f941e686988fef) (w 0x1fee06e81168ff3 0x1623fec7bb0e92 0x163c2f447ff8082 0xb7c2c685e68bd3)) (q (w 0x197c32e48018b42 0x14e4402c5e51007 0x11c2404c2df100f 0xf54187480b888a) (w 0x203e32f8620901b 0x1fbc30e48118cba 0x15b240ac11b1027 0x196240bc5910cda))) (q (q (w 0x19bc30e48198cde 0x2076337866c9037 0x174240fc56d0c3a 0x162c31845d18cde) (w 0x208610b80168c63 0x16ca40ec81d0cb1 0x20642e148238fee 0xbd417c84ac9033)) (q (w 0x209e0bd8498904b 0x168a414c35b061d 0x6740f0482b8b1e 0x20be0a881c8905b) (w 0x32c418c1810519 0x16cc08c88338396 0x9422c8c5910b32 0x5841294599842a)))) (q (q (q (w 0x32c14645b3814a 0x20de10a8288906b 0x1edc41cc40f0d6d 0x20f633b856c9077) (w 0x168c2b6858f0cf1 0x16e4323859e907f 0x210e04f87fa9083 0x462422c08f04a1)) (q (w 0x61c0e5484781ba 0x4c410c80169093 0x169433085be9097 0x912103c135040e) (w 0xa742aa45bf84c2 0x12c2285c56f0a16 0x46a426c1dd0086 0x6dc2b2484f8122))) (q (q (w 0x17442f048518366 0x215625e84d890a7 0x13ea42bc3d70a8d 0x12f425648598a26) (w 0xb743f8811a90b7 0x1d94159874a8fe3 0xb2415f873090bb 0x19a430f485d90ba)) (q (w 0x122c2a0485f8cce 0x1084289830f10c3 0x1d7c3b187610846 0x218e3b2874f0eb2) (w 0x5a432c2bf0515 0x188a433c76d0dae 0x21a62f386238c4a 0x1712435c1ef05d1))))) (q (q (q (q (w 0x19a42f145898b12 0x21be16e886d8cce 0x21c607280e9002d 0x1874307c66f0c1d) (w 0x21d633485d290e7 0x15e43aa48778b36 0x1b24438873a90f3 0x1b6c00b48718e6a)) (q (w 0x38c07386db8ee2 0x1992438c87101d6 0x1e1c00b487b8c1e 0x1b3400b487d8de2) (w 0x1b2400b46cd8e9e 0x16142fb46c98e6a 0x15b243fc5ad05f6 0xf4440646738ce6))) (q (q (w 0x22060b181da901b 0x3ca441c58b0b71 0x5a079c0f5001a 0x1b7e18780f58dbe) (w 0x922442c66f0b85 0x22142f048879032 0x7f413f42498492 0x116422d8562910b)) (q (w 0x222e32f86089113 0x223e1d6888d8b3a 0x1672303c66f0c0d 0x1d405948918b12) (w 0x1c6436280169127 0x16e432386748d8b 0x225e0e688958ada 0xb9a2dec58f0b79)))) (q (q (q (w 0x226e163889983c6 0x1d4c38e82610f55 0x227e0b18254913b 0x1cb220ec41d061d) (w 0x199a450c71d078a 0x16342d048a38cd2 0x229e1eb8544914b 0x169a454c17b0291)) (q (w 0x169e09a85cb0cc6 0x1bfc15781e70291 0x6e439c87a10dae 0x22ae0f181488b97) (w 0x16ea08ac88f0229 0x16362d081cd0b1a 0x1b5e3d086d70291 0x1592456c5ed05f5))) (q (q (w 0x522457c45908b6 0x16b2378c7cf0de2 0x7822c2c1350b0a 0x144c2a245ad807e) (w 0x22ae0f388aa9163 0xac417181b10511 0x116c28b88a89167 0x22a609685450a8e)) (q (w 0xa2245ac2b50515 0xb7245bc28b008a 0x6740ed48b990d2 0x22f60ce84b09177) (w 0x13e245fc1eb05c5 0x111425748c18a26 0x231633486109187 0x1f9a463c8910225)))))) (q (q (q (q (q (w 0x44a464c7d90902 0x7ac3f348cb9056 0x144c2a048cd8e22 0x1e9c24087a2919f) (w 0x15e42ba876291a3 0x564242847691a7 0x235e2ba872c91ab 0xb9a2e2c7f30b89)) (q (w 0x4c412747f383da 0x167c08d48d9825a 0x93a2c5c5b90b16 0x223c08d45b98462) (w 0x22aa46ec6ff11b7 0x22ae46c81630b72 0x1eca46cc16303c1 0x23863ea88df86da))) (q (q (w 0x238e14d82990d79 0x15b416e87f70cd9 0x11e2472c2ab0fef 0x46a473c2f305f2) (w 0x169c13748019002 0x66c2d6828c8b4f 0x1b0437d80168b5b 0x1da4369801691d3)) (q (w 0x23ae119808c8da7 0x13da476c5750fad 0x772477c45508b6 0x732478c0550336) (w 0x4b40b6458b8b16 0x23ce0bd84de82db 0x23d60aa81e703bd 0x16862d086250ced)))) (q (q (q (w 0x1f9233bc83f0235 0x82414448f78aea 0x116c2a148f9855e 0x84c12848fb88ae) (w 0xcbc26f48fd8142 0x1bfc1e2870e91ff 0x6cc0e084b09203 0x241623d84de9207)) (q (w 0x1754483c65f0c99 0x192633786489213 0xb6a485c4b709b9 0x24362ab886d90da) (w 0x243e38f81510f65 0x912488c45909a5 0x73a489c1cf0b8a 0x61c48945c58b8a))) (q (q (w 0x6cc0d249138406 0x15ea48ac28b0522 0xc2d289178cc2 0x11ec29c4919826a) (w 0x24761e6853a9237 0x73a48fc6690c95 0xe5c0464921830e 0x72c41182dc9247)) (q (w 0x15f42bd80029047 0x15f60f587a68af7 0x1552492c1eb09bd 0x6c40d3492789fe) (w 0x24ae33485b49253 0xa6c16e492d8ba6 0x24c64378556925f 0x24ce12f82610d39))))) (q (q (q (q (w 0x5aa429c8530501 0x61c387416b825a 0x98437b49358e92 0xa4c41849378de6) (w 0x163e2c785da9063 0x155a2edc4b70ab1 0x99c48e49398a02 0x4cc22a8448923b)) (q (w 0x24ee2e886648893 0x24f602280470969 0x24fe02080430969 0x12ba4a0c26105bd) (w 0xe642134943897a 0x13fc1498566928b 0x252625e8562928f 0x252e3a782610f09))) (q (q (w 0x91a20dc41b0839 0x8d42b3441d918e 0x192e495864a918f 0x18f2495c4ff0acd) (w 0x8e42b1463d8c8e 0x6e40ee46478ad2 0x5e40ee494d8366 0x25461618566929f)) (q (w 0x18e24a9c20304fd 0xe441bf46398cd2 0x255625b856886ff 0x18ee326865f0c75) (w 0x1362326c58f04f9 0x54412249578906 0x256e1cc856892b3 0x72a301c6610c05)))) (q (q (q (w 0x17fa2c3c5870b6a 0x14043cd45ff8cc2 0xa44097891492bb 0x257e15a8566922b) (w 0x18ba4b0c2670ec5 0x24b4141462f8cbe 0x259615086a892c7 0xc3a443c8870a71)) (q (w 0x50c0fd49678726 0x13740be849692d3 0xcac187496b89b2 0x161e2c385d292db) (w 0x1cc22e9c5630ec9 0x4f40fb496f830e 0x5f42a341f783f2 0x25c60cf81e083f3))) (q (q (w 0x5a4b9c8830395 0x156233fc6890cfe 0x245c2f649758cca 0x24622f6c2fb0006) (w 0x14b248bc1ff0402 0x5a4bbc55f0472 0x24ec13e4137826e 0x85412a493b8aae)) (q (w 0x25ee23d854292f3 0xa324bec2150521 0x21fc09a497f8562 0xba40dc82e490ff) (w 0x260e1ca85629303 0x111a2e2c5c50495 0x15e43b2444788aa 0x22e421c49858ae2))))))) (q (q (q (q (q (q (w 0x10a4184842a9173 0x10ae1cc84f68853 0x5a4c3c5670e21 0x10e24c4c0ab015a) (w 0x263608b898b9026 0x13f24c7c093022d 0x82c1284991842a 0x2656334859a9327)) (q (w 0x14ea4cbc8770231 0x140440ec56d103a 0x266e40f84389333 0xfb44cec8c50ce1) (w 0x267e2b8840d0ada 0x46a4d0c8770501 0x269612389a39122 0x269e2b982ab05b5))) (q (q (w 0x26a611a84f50a51 0x13ba269c35509a5 0x14da13dc4a504f6 0x11c427b847b09fe) (w 0x26b60f784da9357 0xb924d7c48109bd 0x265430849b1823e 0x3741f887fb132b)) (q (w 0xdbc1b385ec9367 0x13640de84d286df 0x133418744d389be 0xa224dac8ff09b6) (w 0x45a4dbc2350472 0xf1c44749b9819e 0xfc2447c98f0126 0x253c0f049bb881a)))) (q (q (q (w 0xfbc4398438929f 0x15b42d0811890e7 0x160c2ef86008b43 0x12b24dec003066e) (w 0x85427c49bf8986 0x12d41a186fc9383 0x147410d49c3888a 0x270c27b84fd0342)) (q (w 0x271600686c1088a 0x2441df83d10d01 0x224412343d1811e 0x1c2c25e87109123) (w 0x10e24e4c56f138f 0x2372304c609101e 0x10344e3480f8862 0x15141e0881f0872))) (q (q (w 0x237621787010a2a 0xeac4e5c88d0235 0xdbe189836f139b 0x1afc37c880f901e) (w 0x1c0438380310e06 0x10c437f809f085e 0x237621888dd1202 0x23744e3c571138d)) (q (w 0x23764e286f30dfa 0x2716218832906c5 0x273e28a83cf0a89 0x4524e8c83f022d) (w 0x27c4e84115813e 0x275621886fc93a7 0x11ca4ebc1a112f9 0x52426a815d090a))))) (q (q (q (q (w 0x13dc0cc851d0a32 0x1c1436084451386 0x17dc17d41998612 0x24c1b7888e8bef) (w 0x15141e083d90d02 0x1c0c35f86f90a2a 0x10bc38087070062 0x27404c85ec86df)) (q (w 0x203c38186bf0df2 0xc438186bf0df2 0x240421787010e0e 0x10bc38080dd06de) (w 0x275c37a86ff0702 0xe06204899a86df 0x1bf2407c17902d9 0x23740cc89d506de))) (q (q (w 0x1bf401f836286df 0x1bec4ea832906de 0x15b20ccc8dd0332 0x199c33483298ce2) (w 0xa4c08786a286df 0x19942a985550822 0x27242b6866d0cde 0xe741cc870f0e22)) (q (w 0x13dc27f85150a32 0xf402384a70e02 0x66625b8199068a 0x212c27e84a90521) (w 0x45c37a80cb0ce3 0x1c041e8883f0ff6 0x664218842d064e 0x20fc3fd43d18df6)))) (q (q (q (w 0x10bc380809f111f 0x1bd437e88dd8dfe 0x10e2338c6fb0ce2 0x270e33386690c3e) (w 0x10ca4eac40d0aa6 0x105c4cd49d987ce 0x274a4eec6a313b7 0x1bfc33889df8196)) (q (w 0x68a1e8c19907a2 0x13f425a884b036e 0x262419383be8ce3 0x203c26f49898862) (w 0x14dc385847b049e 0x154c33386690cb6 0x3944ee465b881a 0x240432d8701080e))) (q (q (w 0xe6438889890e1e 0x13fc1ca85150a32 0xf44379821709f6 0x12dc3388445138e) (w 0x1b0437d8199002e 0x154c43d89ba81cb 0x10bc380840d01ba 0x145438789c90dfa)) (q (w 0x1c4427e884b0dea 0x129c27b84ff0a32 0x39437d84b70666 0x223c37a40e58332) (w 0xf4615f86a28333 0x196e206840f0e22 0x10e4333c40d130e 0x1c040498199103e)))))) (q (q (q (q (q (w 0xe4c34086fd085e 0x1bfc2a283c107b2 0x93a338c515139e 0x1474481814902b6) (w 0x85425484fb0512 0x147638286c11322 0x13fc28c89d50e21 0x21ee0ad82528d03)) (q (w 0x1c444c3c40d1335 0x23c43d8149098a 0x83438286c10332 0x12dc28e868109f6) (w 0x102433341998e02 0x199e15989b08a3b 0x1bd4340851d1335 0x24040cc86f311ba))) (q (q (w 0x12dc218842f0e02 0x23761b785528333 0x1bf24c4c2c91361 0x66607286710332) (w 0xd1c21889010d01 0x145418486fb0e02 0x1a0621786fc8ce3 0x66425384f70ce2)) (q (w 0x271c0728005096e 0x10e440d85c281cb 0x18943054199848e 0x182e0d0884a8b87) (w 0xa0c338c58f0cf1 0x3444e8481b8ada 0x17262f585c8938f 0x273e2b682470cf2)))) (q (q (q (w 0xb8a4eac2a104fd 0x172412549dd83de 0x278e2b8871093c3 0x1c2a4f2c3c10871) (w 0x1bec072830f097e 0x27942a240e58e0a 0x15b4336866f0c3a 0x19be014816c8cdb)) (q (w 0x206a4f2c24f04a2 0x19d42b649e781ba 0x94409f866e8ceb 0x27c08b466f849e) (w 0x27ae27f854493d3 0x143c2fa861b0ca5 0xe342a2450f85f6 0x1c2c25f830f0722))) (q (q (w 0x27b607287050df6 0x27b44f7c9011335 0x1c441bc8701081a 0x12fc1878377097a) (w 0x39438286fb0e16 0x27242a2870e86f3 0xc3c1c6839106f2 0x1bec382870b097e)) (q (w 0x1e412840e581ca 0x2726244854686f3 0x27b6244815d08e5 0x27c628b820d09f1) (w 0xc922f8c5f105f5 0x27ce2388473005a 0x11e24fac32108f1 0xa2a413c471104e))))) (q (q (q (q (w 0x12042a049f78472 0x27ee289856293f3 0x12524fec0dd0505 0x83427d49ff82f6) (w 0x168c08d4a018a2e 0x3741f845a38bd6 0x17d62fa82fa8bd7 0x13dc27e82350a59)) (q (w 0x281616e86f69407 0x1184233817508fd 0x1364246814882eb 0x15941a782311206) (w 0x119e28989fb09f6 0x19b2503c3c10a89 0x12340d881490a2e 0xcec25884d909ba))) (q (q (w 0x119c388840d0ae2 0x39437d830f0e16 0x119e37e86c10e0a 0x37406883d10de9) (w 0x394233896a87a3 0x1372233c70b0e0a 0x1a043804a098362 0x1852233c4671417)) (q (w 0x19c42b646158c4a 0x103428a866c8ce3 0xe4c2a24a0d88ce 0x284638889fb141f) (w 0x119c28a80e5141a 0x14542b88a10941b 0x28445068a0a9423 0xd1a233c46701ca)))) (q (q (q (w 0x282e25784ad0092 0x283620686210871 0x522338c67104fd 0x25ac3854a1183da) (w 0x119e07284670e0a 0xb8a509c08f077d 0x26741f74a158526 0x6cc0d1499d8ada)) (q (w 0x28240a44a17850a 0xd1c21689f3090a 0x12411a86fb0e0a 0x13dc184870b0d82) (w 0x208449b4a0989fa 0x19744d5853b0642 0x1b044808a0d0cbe 0x13dc27f84fd0df6))) (q (q (w 0x1214508465d8e1e 0x10c423884dd0cba 0x28241a0870106ba 0x146428a87110e16) (w 0x230c02487050d82 0x12b427b84fd046a 0xd7623380e5088a 0x1bd437b829b1275)) (q (w 0x5240d8819705c6 0x60438286c10912 0x197611a81fd09fe 0x5c4e4821702d1) (w 0x11cc4f9802d076a 0x280c206865d08e2 0x285c27b85690e22 0x1b0446184fd0092)))))))) (q (q (q (q (q (q (q (w 0xcfc380833b069e 0x1c1437d835d061e 0x119c0728445095a 0xd7624084d881cb) (w 0x15c438785130e21 0x111427b80e50aea 0x166c08c40e588ce 0x93a233c6110cd2)) (q (w 0x1122308c2510052 0x1c4475444985f2 0x111e09984468cbb 0x5a2110c1310441) (w 0xbdc1be4169825a 0x14a622d852886fb 0x112a295c45b0a55 0xbcc192444b8266))) (q (q (w 0x87e098821e864b 0x69a0d1c12f0345 0x4bc0d241a7825e 0xd1e17a8346834b) (w 0x88a0b7c12d02dd 0xbcc19342238262 0x149e22d8526864f 0x86a10ec1310439)) (q (w 0x116c296421b8262 0x6a609781a88a5b 0x13421a5c2f50695 0xbd41a444d188b2) (w 0xd3617a834c8693 0x1252249c4570925 0x115c24c449588ae 0x135622c84d48933)))) (q (q (q (w 0xdfa24bc457092d 0x4bc494437f85ee 0x1b0622d89a88cd3 0x632410c39912ed) (w 0xbb419b418d824e 0x11fe227847e866f 0x1432288c4530a21 0x4a4102450d88a6)) (q (w 0x12ee22884ba840b 0xdca25cc4510971 0xbbc1ba437385de 0x62e093818a86eb) (w 0xc5218bc2eb062d 0x4ac220431585d6 0x10fe095843e8883 0x2472221c12b0885))) (q (q (w 0x29443d48eb8aea 0x4a6094820690f7 0x22e2103c2ed1379 0x15cc47248b98af2) (w 0x16062c0800291cb 0xa2c1c5830005 0x169409a40038afe 0x16962d481348aff)) (q (w 0xbea09ac5ab0269 0x17cc17d45a98bde 0x15b633c856c85f7 0x165a2cac65f0b29) (w 0x198431445978c4a 0x17be33085f88b57 0x16a22d7c6610b5d 0x195c2f845a98cc6))))) (q (q (q (q (w 0xe32280028be3 0xbea2d2c6450b49 0x186c30242fb8c8a 0x160630d85808be7) (w 0x16c22fac61b0be9 0x177c2c145b18bbe 0x4b609680168b07 0x5a09dc13b002d)) (q (w 0x4bc00b41338266 0x4c60988016825f 0x5a09cc139002d 0x1b8400b45df8dba) (w 0x181637580168bf3 0x5a30dc6e7002d 0x1bbc00b46258d42 0x5e37180168c53))) (q (q (w 0x522004c0090291 0x4c0a4400f801e 0x52636781488027 0x10fa220c2f10881) (w 0xbc4221443f85e2 0x110622684408887 0x110a21fc44d087d 0x1dd407a4443889a)) (q (w 0x191617c844681eb 0x1b02225c4550895 0x116c41046578722 0x4ce17c81328cbf) (w 0x5222efc7730bbd 0x1ddc2fc41498eea 0x18163c086048bf3 0x189230dc77d0c35)))) (q (q (q (w 0x1e1431446258d56 0x5e3bc80168c53 0x9fa330c571130d 0x125c26f466390ea) (w 0x25ac48881bd027a 0x1a8606989d48cf3 0x13e2360c4b712d5 0x2409846cf80fe)) (q (w 0x1b3c1be46dd801e 0x231419446cf89ee 0x1b8e1aa84dc8dc3 0x21fa373c0911349) (w 0x1140d246eb88fa 0x1dce02280f08ddf 0x205c2f048218516 0x24a64528846923b))) (q (q (w 0xb4c172493b907a 0x261e067827e92ef 0x25aa4d4c0d113d1 0xe3c21549ab8992) (w 0x13e41c884fc8857 0x26f604f89a48723 0x136426f81bd1221 0x159c0e084d093ab)) (q (w 0x27404c85829413 0xaa42c24a0d8236 0x285e28a89f89423 0xdf250cc86f0ab1) (w 0x247416f4a1b80f2 0x17843f78118943b 0xb7c402853c943f 0x23a229ec4d908f6)))))) (q (q (q (q (q (w 0x201600780130012 0x7f4510c36509f5 0x289645281189447 0x942513c48109a5) (w 0x12dc50c4a2983fa 0x15a250cc48109b2 0x27c4004a2b856a 0x28be1b78556945b)) (q (w 0x28c6188808f075d 0xfba519c91d05b5 0x12742a94a35932a 0x28de45183ed09d2) (w 0x168251cc4c109b9 0xafc2b34a3b81a2 0x28fe012812c947b 0x13a2520c1fd1089))) (q (q (w 0x17d431a4a4389fe 0xf2404989cc948b 0xb6c4a3853a948f 0x183430385e90cb2) (w 0x292e06781189493 0xba417281b903e9 0x7b415882e6949b 0x160c2fe8316949f)) (q (w 0x282650485628bfb 0x147c2b14a518a3e 0x295626084da94a7 0x295e068841107dd) (w 0x15a21bcc07f06f1 0x1c144024a598472 0x102432d8568900b 0x1084211830e8cb7)))) (q (q (q (w 0x13740dc856894b7 0x190e2c2864294bb 0x10e24c1c3931305 0xfca31fc63f0c46) (w 0x6bc25c427b84f6 0x11c20d7c5530aae 0xa2a25cc31d0906 0x10fc2754a5f846a)) (q (w 0x298e18e847094c3 0x312532c32d09b1 0x11142564a678476 0x14641bb84f694d3) (w 0xa4c1648a0494d7 0x29b628d84f8940b 0xd22537c15d04a5 0xaa443f434986a2))) (q (q (w 0x17c430c841890ff 0x12fc19f84ac8833 0x18664e185568be3 0x21a616d88690871) (w 0x6be2fa8641035d 0x11ca320c08f0235 0xa324e1c479065a 0x205421c4a71856a)) (q (w 0x29d604f811a94e7 0x10e2337c66f0a59 0xd3c5054a77882e 0x87a505c44514d2) (w 0x29e6148828d0462 0x215253dc31f061d 0x39c1464a7d865e 0x1fda540c1a114ff))))) (q (q (q (q (w 0x14cc2ab4a838536 0xa2c0d886ee8a67 0x12b40cb84d4950b 0x65c1464a87896a) (w 0x2892545c2b11513 0x93a546c83d0196 0x1b40464a8f842a 0xb6a548c0c70192)) (q (w 0xd72549c81d128e 0xb40b44a95897a 0x12b254bc47308e2 0x122c1874a99897e) (w 0xf4c1e7830e9537 0x2a762438470879f 0x27ca531c48714c5 0xc3a54fc4710656))) (q (q (w 0x14aa550c3db07b2 0x122c2a34aa3846a 0x2a9e04f8676954b 0x150a554c08f0ced) (w 0xcfc4df4aab8a42 0x131415e8568867f 0x148415c8566937f 0xa3403d821e955b)) (q (w 0x16bc0c54aaf8512 0x241c274418b8afe 0x2ac621e85af8ce6 0x14aa559c21304a9) (w 0xb342b44ab58472 0x12342a34ab7898a 0x2aee29088049573 0x201255ec4490959)))) (q (q (q (w 0x160a55fc2cb059a 0x1bd413d818906e2 0x1c0c205865b0bee 0x12dc25286bf0df2) (w 0x11ac129427b893e 0x103c55b86a29583 0xed42384ac38812 0x2b1e28b8544958b)) (q (w 0x45a564c1c10acd 0x8541454acb8122 0x145c10884fa959b 0x159415f8426959f) (w 0x1592568c51313f6 0x1842c04ad38996 0x2b5e15882e295ab 0x198256cc21513c9))) (q (q (w 0x5f424a4adb8782 0x2b7e27f854295bb 0x17f2570c33b061d 0xfbc00f803500c2) (w 0x17f61d583a907da 0x68a571c0cb0231 0x148c2a24ae5836e 0x22b42ff833695cf)) (q (w 0x1234240816c8bff 0x11ec189846095d3 0x13fc03385410af6 0x2bae21e84e909de) (w 0x13a427782290a21 0x2bbe28f830e95db 0x6ba575caeb1159 0x126c37c870313d6))))))) (q (q (q (q (q (q (w 0x2946528830e95e3 0x294e20d8a53061d 0x33608c80cd1419 0xc5a4fbc23513ed) (w 0x2bce1d583a9003e 0x2af22fec36d0bf9 0x2a6255ec33308ba 0x204421c4a998676)) (q (w 0x16a62d485fa9023 0x17ee16382c31009 0xa2257ac305084d 0x2af41f64af7856a) (w 0x183c303836d0bfa 0x2af614b86f48bfb 0x14362fa86530a19 0x159a57cc34f12cd))) (q (q (w 0xe242864afb883e 0x145427b422f845e 0x8bc2a9438986ee 0x12042a3422f8ab2) (w 0x29f44c1830e8a1b 0xc241ee4afd897a 0x8c410d43dd8606 0x2c0624289ac95ff)) (q (w 0x812581c2190521 0x36c10342058b82 0x4641f6809d0132 0x81e3f7860f0236) (w 0xf0c103866515e1 0x126c35f86610782 0x1c3421886ff06da 0x1bf421787010e22)))) (q (q (q (w 0xcd457583ee840f 0x267c30a891f0c5e 0x1c1c41e83290ce6 0x19841e083c30a1a) (w 0x1be438182070e12 0x1c341b687110d7e 0x10c437f842f0e02 0x1982103c70b0dfa)) (q (w 0x1c0438882071202 0x81e37e8431085e 0x136425b8adf0aa5 0x187c45180e50916) (w 0x1bd42cc86f28aa7 0xeac06e808f013e 0x181c2a9836510e6 0x154e38884390c3a))) (q (q (w 0x14542788a99061d 0x151c24580e50a8a 0x1c1437d85530782 0xe8c33b45538dfa) (w 0x160c18981748b83 0x17d42fb849d0c6a 0xfbc19a80d7045e 0x143438385c107da)) (q (w 0x19cc33286150c5e 0xf041e18817107a 0x14bc2a987091336 0x1bfc35f86f90e06) (w 0x10bc38087110862 0x81c38584e30dfa 0x5d637e843113de 0x81e21c85fd0c39))))) (q (q (q (q (w 0x2a64117caef0a89 0x2154240848b0892 0x240437e87050df6 0x1be425e82070782) (w 0x81e37f870d0d7e 0x194a1f6c1fd09dd 0xca448f8aed0bea 0xf0c2868707087a)) (q (w 0x266c1e083c51202 0xdb438582070e12 0x1bfc37c87030e1a 0x1bf421787010862) (w 0x144c50342078a96 0x1bf4218899b1202 0x3120bac175040e 0x10bc3804207810e))) (q (q (w 0x1c4437e8175081a 0x154e04789d0893b 0x12b425783430345 0x170625e8ac30cb6) (w 0x17f637e84310dfd 0x209a303c43502e9 0x2bca31ac471065e 0x13b232dc8ad0bde)) (q (w 0x17a450246f389fe 0x15a427f84e90ca2 0x170425e89490876 0x103c35184090e16) (w 0x1c342fe836d02ea 0x240624e86fd0e02 0x1c0c41e85c30cb5 0x102c22e865b8df2)))) (q (q (q (w 0x1c34380836d02ea 0xcd42c149ef8bfa 0x7c03185f704f6 0x247c1d583a909de) (w 0xca42e186150c72 0x27bc383843d107a 0x1be438189010e12 0x5d4205849d0d7e)) (q (w 0x1c0438685fd06da 0x2a72031c175086a 0x1a04031427b8632 0xc660bc816880c7) (w 0x2afc072848f10a9 0x12f44a4856909e2 0x103c35184090b82 0x127403187010e16))) (q (q (w 0x289221ac6fd02ea 0x102c32d883d07d2 0x1bf421886ff02ea 0x221437a44f188ba) (w 0x147427c829307a2 0x2af21e8c4090ace 0x9a41278585042a 0x5e437b893705ba)) (q (w 0x137c265880503de 0x11ec23e85f709b2 0x1c2c38785370a76 0xf4427f85130a36) (w 0xca440185e110ea 0x1c1c2238673102e 0x1be438186fb09e2 0x102c031849d0d7e)))))) (q (q (q (q (q (w 0x181c380843502ea 0x5d618484d080c7 0xeaa031c68100c5 0xdb41d443d186da) (w 0x10d6425828a8753 0x24c223c36d1399 0x127614987f688fb 0xa2a278c1fd049d)) (q (w 0x14842a2451d893a 0x17f629085668b83 0xc3c2fd83550ac9 0x1bec197848d0a7e) (w 0x2bba303c3930e0a 0x17ec2b485670992 0x1c1437d848b091a 0x201429085488cb7))) (q (q (w 0x136426f84cb03de 0x15940f68aba8d03 0xb8a351c5fb09ba 0x12342fd86a309ae) (w 0x14842b246818d02 0x26b40f685fb100a 0x157417145fb89b6 0x7bc55588048d47)) (q (w 0x1a8c2a146bf83da 0x146c2b246a38d7e 0x1bd62c782808d7f 0x194a37cc5750e1d) (w 0x14fc26c46538b02 0x17ea37dc4c90ac6 0x181c32d45fb8d46 0x1c3c38587110bf6)))) (q (q (q (w 0x15e42ba85710dee 0x6f42b245fb80c6 0x196e4f180628c0f 0x196c34085790ded) (w 0x1be403185fb0e16 0xe54295406380c6 0x186232dc5430bf7 0x50c0fa4681882e)) (q (w 0xd4c02946a3827e 0x1c0e06983ee8df3 0x103c39782bf0d49 0x66c1464707881a) (w 0x1c3e0c081ca8e13 0xa42480c26d0e59 0x111425a4937833a 0x278e1e6872c939b))) (q (q (w 0x21a61e6826d10d1 0x27be06a80d90b05 0x214e14d8853125d 0x35e06b80db0b01) (w 0x281614682310521 0x1c8c009800f0d89 0x2a76075828c944b 0xc6601281d50631)) (q (w 0x21ca55dc1eb03b5 0x245124abd881e 0x2afe218871a944b 0x2b0e1ca838d09ed) (w 0x12d2575c19d0519 0x11145614aed8892 0x2c1609180be95e3 0xdf2583c1e503b9))))) (q (q (q (q (w 0x5bc0f04b09871a 0x11bc0f04b0b929e 0x19a40f04b0d896a 0xb2c2b3466983be) (w 0x236e04988da961f 0x286a588c15908e5 0x8441444a1b871a 0x12bc1a883469627)) (q (w 0xc141f14b15896a 0x1c8c51243e187c2 0x289616082e487c7 0x20f258bc2190515) (w 0xb041f14b198af2 0x6f42b44b1b858a 0x5ec0b74b1d8372 0x2c86197830e963f))) (q (q (w 0x2c8e108851709f1 0xf8a592c15903b5 0xa22593c2b1055e 0x25aa594c28d00f6) (w 0x16f40e54b2b86aa 0x42c0df8052965b 0x34408c4b2f8212 0x2cce0a581cc9663)) (q (w 0x87a59ac20309d5 0x79426e4b37846a 0x2cee2de81ce9673 0xb5259ec3cf0a8d) (w 0xb7a59fc1b90462 0x1dc09842498492 0x13dc11a821a9683 0x97c1244b4389fa)))) (q (q (q (w 0x2d160d689188493 0x94a492c4811249 0x4b40f04b4782c6 0x5ec0b44b49825e) (w 0xc745a5c47108f2 0x24b6496827c969b 0x2b9625a8ae50959 0x31a5a7c32f08ed)) (q (w 0x165c07d4b5187ae 0x109a07dc27f0bb2 0x159c2b2859786aa 0x2d5610184ec96a7) (w 0xc525abc8fb0f99 0x13b218ac2eb0b52 0x80c1224b59923e 0x2d7611a856496b7))) (q (q (w 0x2466178844d1231 0x2ad25afc1ed15ad 0x24b40e74b618abe 0x2d8e28984f6925b) (w 0x9f45b2c14b09e1 0x191427c4b678392 0x2dae240847296d3 0x9f25b6c14b0391)) (q (w 0x15a20ffc1ff053a 0x10f42504b6f899e 0x11b40b64b71830e 0x2dd621e84ea96e7) (w 0x150a5bbc48b09b1 0x86c0a38b219642 0x12cc142821a96f3 0x158c2b2834f0462))))))))) (q (q (q (q (q (q (q (q (w 0xa142594b7b8986 0xfee2b1856507f6 0x1fc5bd82f71641 0x2b0c28984f909ee) (w 0x86c1fd8ad08967 0x2b0c259814708b2 0x13e427b807f16f6 0xfee28985450a26)) (q (w 0x12ce25783510969 0x1b3c568c42f0f29 0x2c8627b8ac30762 0x7225bdc0910ced) (w 0x54444b4895912a 0x2dfe04f83aa96fb 0x2e0639b80cf0d59 0x1b7418784910a85))) (q (q (w 0x12d4591819708b2 0x17c42008b79095a 0x2b0c59083b10d9e 0x13e427b807f05ee) (w 0x2c8626084ae8803 0x15b2200c4010a89 0x24302464d8c9a 0x22302c7c9001e)) (q (w 0x1b725bcc1e703c6 0x1b225c1c1e703c6 0x2e1639f800f0012 0x24097812d03b5) (w 0x28fa5c3c149001e 0x28fe0ee81db007e 0x2e125c4c36d10e5 0x5240974b858026)))) (q (q (q (w 0x2e365948a3e9717 0xa325c3c013170d 0x2e3e0c78b8d971a 0x2e462b283990a51) (w 0x4c3664b938ad2 0x63c0cd8009172b 0x3c5ca4b978eb2 0x28fa5cac7590012)) (q (w 0x29412a4b9983ca 0x14ea5cec1611737 0x6cc14548119022 0x270c1924b9f8522) (w 0x2e8603e84fa864b 0xaf42628b91137d 0x2e8e18884789723 0xdf25d2c2bd155d))) (q (q (w 0x256c2944ba7871e 0x2b26564856292b7 0x2ea60f081930cd1 0x12ba5d5c4cb1671) (w 0x2ebe0c98bad898a 0x2ec60c7894d0519 0x149a5d9c35900a5 0x103c35e452792b6)) (q (w 0xf3433d495b881a 0xf343474bb58d76 0x103c3534bb78f76 0x2eee25e84da9773) (w 0x1cba5dec16104a9 0x6541464bbf881a 0x1ac420b87bc9783 0x25743cb495b92b6))))) (q (q (q (q (w 0x2f0e289856492bb 0x1c92304c60907a1 0x228c2ed4bc5887a 0x31c49180be8bb7) (w 0x2f1e15782e49247 0x6745e4c35509a1 0x5225e5c5670aca 0x83c1434bcd83ce)) (q (w 0x78c0f38013055e 0x67458a4bcf83a6 0x2f4e0ce84b497a3 0x2c5a510c4ff1441) (w 0x2f242b34ba19742 0xff45d34bc98aca 0x2f560b281de974f 0x2d04011802903bd))) (q (q (w 0x2f66129824f17af 0x27fa5edc1931641 0x2f762a18545065e 0xe5418289ff0a8d) (w 0xa2a5efcbdd0a56 0x8d411c89b7008a 0x6dc0de81da97c3 0x77c02081a697c7)) (q (w 0x2f9e279844897cb 0xb8a54ec2bf1539 0x29644a44be9856a 0x120426d4a59897a) (w 0x148415c856497d7 0x2fbe2bc899a97db 0x28725f8c48d09bd 0x7a426f4bf384be)))) (q (q (q (w 0x2fde1db825297eb 0x3c25fcc4bd0ac9 0xa2414580451742 0x2ff60c384a097f7) (w 0x202e197832b1015 0x1fb25ffc48908e5 0x2fca600c5710aea 0xf243414bf38af2)) (q (w 0x70426e4c038e5a 0x301e1e28b56980b 0x30261e283c70d39 0xba2605c3cd0d19) (w 0x1fc1104c0d83ce 0x1eaa607c23509ea 0x93a604cc091816 0xb1c1714c11846a))) (q (q (w 0x1040ed4c1383c6 0x93c03b8220982b 0x67c4264c1784a6 0x305660a81de909b) (w 0x30660be817b03bd 0x2d0260dc20f0515 0x3076145828d0336 0x26da2d8c5b10c01)) (q (w 0x7b41f14601833a 0xe40294c1f83de 0xc3a610c10b0222 0xc241ef4c238a4a) (w 0xbe42254c258606 0xece1d98a1a8897 0x1be250dc39916c1 0x115c4ff46f9807a)))))) (q (q (q (q (q (w 0x289608f8a2493ff 0x2be25b0c3c51815 0x15cc4974af985ea 0x1b7600986dc925f) (w 0x2ef249cc56f1271 0x4ac48c4bbd815a 0x24660a18b908257 0x17fa501c8ef1405)) (q (w 0x23ec5ee45ff85da 0x2f760bd82529723 0x26d24ccc56f1331 0x15cc48649b5828a) (w 0x21a62ba8868921b 0x1baa340c5710d01 0x15dc29e46eb889e 0x29262bb8a488a7b))) (q (q (w 0x17602e800500bd 0x12b42578049068d 0x1b760a486dc80bf 0x214a5d0c2191741) (w 0x15cc54148538ae6 0x28662bc8a189507 0x302e15a82af0a59 0x309e02383ff0695)) (q (w 0x13e25c2c73f1709 0x118a614c3910a5a 0x2e1c4024c2b887a 0x137c26e84570382) (w 0x30be16182e2985b 0x76c60a81b7034d 0x30ce18189109863 0x17a61ac23104a1)))) (q (q (q (w 0x30e61858c3788b2 0x1c0b64c3b88aa 0x116426d4c3d8442 0x30c426e4c3f88ae) (w 0x310601182529863 0x2e4224bcc33092d 0x310e1298c3382c6 0x1262622c045147d)) (q (w 0x1b3a623c4731386 0x1240d14c498856 0x68a625c4af095a 0x230c53480490362) (w 0x150c11a8250989b 0x3146106824e989f 0x314e25784b309a9 0x3c62ac0131691))) (q (q (w 0x78c0f3814916f2 0x3c009862896f3 0x11e262bc7cd0012 0x14043d64325864a) (w 0x132c26e4c598f52 0x317603a80f098b7 0xa3262fc0ff0241 0xabc6164c61807e)) (q (w 0xabc5c34c2d838e 0x6dc59c4c638562 0x319e03a828a98cb 0x23e4634c6ef0515) (w 0x482635c2af0286 0x12f45154c6d821e 0x31c6054825098df 0x13a2639c4cb0ad1))))) (q (q (q (q (w 0x123c26f4c7586da 0x132c2938ad298ef 0x31e60db82888a4f 0x31ee56c8179151d) (w 0x4ca63ec05b16f1 0x1154004800f0026 0x320610486dc98ff 0x2b5a641c0130259)) (q (w 0x14043f14c8583c6 0x7441714c878fce 0xdc0d6818a9913 0x16942ee4127824e) (w 0x17760f382e28317 0x2ca4146804701e1 0x32360ce8b8c9917 0xbe417a82ff150d))) (q (q (w 0x323e2378362950f 0x3202648c07d09f9 0x324e148828d0576 0xa1e15b8209050d) (w 0x94264ac02b04a5 0x325e10a8a8f0052 0x56c64ccc8104a1 0x135c2b24c9b8052)) (q (w 0x2e4c0ba8528993b 0xffc64541759792 0x327e28f8a0e8a53 0xb92650c4b509a1) (w 0x946204ca38242 0xc6e18d83629883 0x329610a82090a55 0x329e148803f1299)))) (q (q (q (w 0xa1a654c16103c1 0x329c144428781ce 0x32ae0dc8c14994f 0x944656c0750521) (w 0x84c1444caf8426 0x32ce0de8b929963 0x32d662981bd095d 0x31041278c191901)) (q (w 0x125c26f4cb782c2 0x32e60558250892f 0x320265dc163049d 0x32f6128825302ba) (w 0x2c265fc28505c5 0x151c12980bb076e 0xb94640817d02f2 0x24e2660c28b05c6))) (q (q (w 0x155a661c56f06de 0x1994510c3ef1442 0x331641e88170c2a 0x217e21c885f1271) (w 0x123432dc65b0a8d 0x331e0f38b249273 0x266a076c0ed147d 0x122432d4cc9878a)) (q (w 0x331e0ce8cc69997 0xa2a666c203048d 0x4c33f4ccf8572 0x1a4c0048693001e) (w 0x3c00480168d27 0x94a668c7c10026 0x63c5944cd382aa 0x4c004812e99ab))))))) (q (q (q (q (q (q (w 0x336663f8c2899af 0x336e21684310f15 0x4c00780090da5 0x54438d4cdd8f1e) (w 0x135c2a14cdf8f22 0x16f44244ce18aca 0x3396441884899c7 0x482673c20b049d)) (q (w 0x1ac2674c253014a 0x4644238ceb819e 0x338667082e299db 0x10f45fe863b09d5) (w 0x33be1278c1e8c77 0x2a5a31dc2030c75 0x192c0e44cf18902 0x10f40a8864b89d6))) (q (q (w 0x8fc1018cf10bf2 0x5240968c7f19de 0x1b240f68805030e 0x4bc4a18cd10512) (w 0x4c00780090c0a 0x148463f86dd0292 0x338427f845b0a26 0xb8c0f689dd117e)) (q (w 0x24b60c3892c99c3 0x13ac677c47b15bd 0x544318890708c6 0x17e42eb85d5087a) (w 0x71c0c38cf104fa 0x2012679c203047e 0x250c6688cf31576 0x4bc15a8b850526)))) (q (q (q (w 0x31fc36e88c10c0a 0x4c0078009025a 0xb1c0a4852f16ae 0xf8a55dcce10586) (w 0x240968abb049e 0x2d5c00786dd0026 0xb0c16381490a5e 0x116426c4abb99c2)) (q (w 0x241c2ce4cf388ae 0x33c35a4cf589d6 0x21d413e827f030e 0x138267bcced0b36) (w 0x338424685430aba 0x150a270cabb03de 0x291423f4abb8a26 0x338606e8cea948b))) (q (q (w 0x1592489c1511225 0x2443464ceb856a 0x103c36d4cf9813e 0x3c00980090c4a) (w 0x33f606886a699f7 0x33fe34280930e71 0x33e434180930e39 0x544048869499f3)) (q (w 0x340e42088469a03 0x242fc4d058396 0x341e3df800f0026 0x1812684c2c305c9) (w 0x5442c546058026 0x15d4671856c9a17 0x34360a8889499c7 0x1ed439d8ce30f75))))) (q (q (q (q (w 0x343e0c38d0499c7 0x33c5654d118fba 0x29b61088a6c9a27 0x20da5d6c1971759) (w 0x97c16d4d15832e 0xd661ac84d49a2f 0x114c0b9822d0269 0x28c053812e9a33)) (q (w 0x261429088d29a37 0x347e4ab8a5a9a3b 0x8e45f08c670259 0x8d412782510052) (w 0x25ce4b9859e9a43 0x348e1ae84bf1541 0x2d6a5aac36d16a9 0x19642e4853908be))) (q (q (w 0x1aba22fc8170ada 0x2bee3d6879d15f6 0x10e4692c4ff140d 0x115c2a04d278aae) (w 0x5443e84d2988b6 0x34ae0e688490e4e 0x280a696c2611439 0x34be17c82f70602)) (q (w 0x77a698c21509f5 0x104c2fa4d3382ae 0x28461528a109a6b 0x94a69bc3450969) (w 0x34ee0b38d39814a 0x27d269ec4e3182d 0x96c2c24d3f82ca 0x66c6534d4184ca)))) (q (q (q (w 0x350e0718866994f 0x15b26a2c15108c5 0x23c08b4d47965a 0xaf415c86d69a93) (w 0x1ea462c8b349a97 0x21b64368554966b 0x7726a6c63d0941 0x35042fb4d4f80aa)) (q (w 0x354e20b86ae9aa3 0x15ea6aac18116d9 0x12042a14d5781b2 0x356e25f84dc9ab3) (w 0x11145ffc15917fd 0x357e06786ae9abb 0x1b5a37ac6f50ad9 0x26ea6b0c1e903ca))) (q (q (w 0xccc1a0879d01ba 0x358e19d84b08683 0x130459c4d65897e 0x35a625b835c9acf) (w 0x35ae27e839106f9 0x166a6b6c17902dd 0x28822edc4dd0bb6 0x24ea510c8a3118a)) (q (w 0x35c63ce8d6f8ae2 0x1e226b9c11f05d1 0x1ce46b88d75885e 0xa0443b811c9ae3) (w 0x1046208879c9aef 0x3ea6bcc09b0af5 0x3ee15080cf082e 0x22fa6bdc5710ced)))))) (q (q (q (q (q (w 0xd8423c4d7d8462 0x34b43d54d7f83be 0x360e27f891a9b03 0x34b26c2cb1f09bd) (w 0x8dc05f4d878aee 0x36260128b1e846f 0x362e2648c77061d 0x1c0a089c0cb0225)) (q (w 0x15e43fb4d8d881e 0xe161c285109b1f 0x144638e8d810ea5 0x12346c8caa10a8d) (w 0x1e726cac4c91b27 0x15e449d8d979aea 0x231a6ccc7390ea6 0x2ecc2b548c78462))) (q (q (w 0x1c40a18235021e 0x88c10e800d00f6 0x43c0e18bb28447 0x2d0c006807b00e2) (w 0x159c2b484f3181e 0x37450f41c38446 0x15ae070881a8447 0x366250fc5130acd)) (q (w 0xb24171457d8afa 0x366e6cc8d710f5a 0x33c3d585750b41 0x15f46cd86af0e72) (w 0x366e27087a68afb 0x35c43d68d990afa 0x35c616386d68afb 0x356427f8d690aa9)))) (q (q (q (w 0x35a63d185730f4e 0x36763d388d109bd 0x230c20084b7124d 0x367e2068558924f) (w 0x118a6d0c9210f49 0xd54187447f88fe 0x249a6d1c4dd11fe 0x141c2754927888a)) (q (w 0x16043168135087e 0x53c0a680610b06 0x36961018b5b199a 0x9fa48dc8031235) (w 0x135c54b4da781ba 0x46a626c445189a 0x14243754da98486 0x5442aa850b08c6))) (q (q (w 0x12d43d184b70876 0x6040c189cd0962 0x1b543b583410396 0x1bfc38e87890ae2) (w 0x16f441e86150f56 0x18bc40b86650ada 0xd063d685710ce6 0x14262be81cb0dfd)) (q (w 0x142e132814d0489 0x25c04d857b0afe 0x61413c8275023a 0xd0414f829d0a12) (w 0x1c7436a879f0ed6 0x22943d5857d0dfe 0x15b42e485bd107a 0xd0639c87ad0ae2))))) (q (q (q (q (w 0x206a375c8490f49 0x1baa6d5c0d50402 0x16f42be86ff0682 0x1ce43d685710ada) (w 0x53c0a6812a8683 0x9f406c829f039e 0x16f40ff8dab1036 0x12ba6d5c56d0b1e)) (q (w 0x205c3328555096e 0x25c04d812a9b5b 0x54422f824b04ca 0x4ae101856d0b92) (w 0x35042c2814d16b5 0xa74095843f0c5a 0x1b543cf849b1b5a 0x60421d856d0b92))) (q (q (w 0x80c6d58183030a 0x4ac0c387a48257 0x316459a82031b56 0x19cc48383410f52) (w 0x15f437f871d0f56 0x4ae3d685710e72 0x15c42b685bd0a11 0x3546ab42658f5a)) (q (w 0xd062b88b7c853b 0x60438e89270f46 0x205c33281870f4a 0x9e408c445f8ae2) (w 0x20f4452845f0a13 0x1ce413287ad0ae2 0x15fa132c57d0dfe 0x53c0a6845f853a)))) (q (q (q (w 0x9f40ff81cf053e 0x15b42c785bd1036 0x18b468c8a6083ff 0x53c6d289ef0b02) (w 0x254c06a889702a2 0x241c2b6858f0b92 0x61c0c181850ce6 0x1b542b8820303fe)) (q (w 0x7fc284876b0f3e 0x1ea4101883d114a 0x1dac2b8812b04ca 0x1bfc38e86d50f3e) (w 0x4ae39c87ad0afa 0x118a0ffc0971af1 0x53448b42658886 0xa7e0c18185029e))) (q (q (w 0x26ea221c5870505 0x61c32645098c1e 0x1e9448bc1fd0c9b 0x225a493c3fb1182) (w 0x1c744f7c1510af2 0x29863a9857d0dfe 0x227459ac5791465 0x11146d04d198ea6)) (q (w 0x1e8c2b685bd124e 0x1e9426188c2924f 0x1a3432681811542 0x97c120827d1162) (w 0x1e841948b3510ea 0x1e8c493871d0eda 0x15f437f812b0af2 0xe1427748c38e72)))))))) (q (q (q (q (q (q (q (w 0x195421f838589d6 0x95c2bf85850b56 0x60c16c892784ba 0x21d448f85e904fa) (w 0x80c32683290ada 0x1b543cf88c30f52 0x15f437f871d0e72 0x14bc2bc812b0a96)) (q (w 0x230e22283fa85b3 0x1d4c53082d91a31 0x9d613a81ce85b3 0x16f42e485bf8b7e) (w 0x29862bc81510ada 0x111427c8d8308e5 0x7f46abc6eb1a33 0x270c52d81c29af3))) (q (q (w 0x1db43d084451a32 0xa6435782930af2 0x1eac3a9873905b2 0x2b526c1c12b113a) (w 0x61c252881b006a 0x35e44e78d830f4a 0x4d42bf85ab0882 0x16fc0a5814f029a)) (q (w 0x18e42de85c91006 0x138c194856d0ce6 0x1e8c14a82970af2 0xb643d5889d14c2) (w 0x1c742be86ff0ea6 0x1dac3cf86d50e72 0x16040c2856a8b7f 0x13bc281806506e6)))) (q (q (q (w 0x17cc194891f09d6 0x61c14e881a86e7 0x15fc2d58373087e 0x2d6c285814f026a) (w 0x80c2b689cf0b92 0x1dac53085bf0f52 0x1bfc38e86d50f3e 0xa5414b85790afa)) (q (w 0x1eac3a9873905b2 0x18fc5fe429d913a 0x10ec22283c10f4a 0x107c24386cf0a82) (w 0x12dc204842114b6 0x1e842898bc3143e 0x10863d185790eda 0xa5c1228921124d))) (q (q (w 0x107c4aa45038406 0x38401a879d0946 0x1a43798afa81c3 0x206c070858101be) (w 0x19541c2843f030e 0x4d42bf85850b56 0x1724281814f029a 0x15b431c891f0b7a)) (q (w 0x10843d482030652 0x1b543cf876b13de 0xa5c14985790a96 0x14bc14c86af052a) (w 0x1ce43a982d9053a 0x4ac2be86ff0e3a 0x37e1618d7080d3 0x1e9a14ac575112d))))) (q (q (q (q (w 0x2ff425b85691a3e 0x3842c0862b0882 0xa043d28d5f0592 0x804120829f1a32) (w 0x1e843cf876b03fa 0x1e8c271876d0daa 0x1e9a070c14f0296 0x604100c4451286)) (q (w 0x384326827d0f4a 0x21d45be87a3052a 0x19cc40183290c72 0x141427540e18aea) (w 0xa563158135087e 0x53c14a80d50b01 0x142c0c28183039a 0x80c4a9864d04fa))) (q (q (w 0x16f42e480e10f52 0xca42b68875123e 0x1b543cf876b16fa 0x15f437f871d0e72) (w 0x1eac2ba80690256 0x1e9c0f78bba81c3 0x12f435f429d88f6 0xa743d380df0dae)) (q (w 0x1e9c0f68bba81bf 0x1c7206fc47b01be 0x12242a1429d96fa 0xc242158a50853f) (w 0x366c07042d9860a 0x722070c0690256 0x54413a41c98306 0x126c06f82648843)))) (q (q (q (w 0x35043168da109c6 0x18bc0e48421048a 0x15b433985bd0b92 0x1b543cf87ab0aea) (w 0x1fc10d40df82a2 0x1ce46cd80de84cb 0x1c7407080690256 0x7fa06fc57d0dfe)) (q (w 0x96c2bf8895030a 0x2d6c12dc24b0a16 0x15b42de85c90392 0x1e7c3b587ab0aea) (w 0x1ea46cd82030daa 0x1c7439c815101be 0x1a4095857d0dfe 0x104234836281bf))) (q (q (w 0x16f413a40418346 0x3843d585750ada 0x9d639c857d0dfe 0x72413a825b0489) (w 0x1c7436a879f0ed6 0x17242de857d0dfe 0x1ce43d585750ada 0x7f41208d568393)) (q (w 0x159a12dc14b0f46 0xcfc20d830f0a32 0x11144e180dd0f3a 0x206c375876d0f42) (w 0x15b42de87a30526 0x61c10087a484eb 0x1e8c12d82750302 0x19cc401856d0b7a)))))) (q (q (q (q (q (w 0x15d46a342018296 0x18b4282858484b7 0xdcc032843f09da 0x474194891f052a) (w 0x60c13c82950b02 0x80c12d8187030a 0x53c0a682010f52 0xca4452891f0392)) (q (w 0x1dac3d58575107a 0x1c7439c86d50f3e 0x384095857d0dfe 0x1a40958d9b01be) (w 0x1a625e84dc80cb 0x368a06fc187105d 0x37451040e18726 0x2ccc129412b881a))) (q (q (w 0x2214095414d811e 0x123436b412b81ba 0x6c40de84b08307 0x137c2668a9a830b) (w 0x23c3fd41c989ba 0x96e04787f08403 0x2d1c1278c1517ad 0x8d45ef427582c6)) (q (w 0x30545ec42959722 0x13ba1b9c155067f 0x17c45294421887a 0x11a605088668883) (w 0x22c455d832f15b9 0x287c1978a5a8947 0x2152266c8b11576 0x23c062450382fa)))) (q (q (q (w 0x142e24288548a0b 0x12ea232c14b08c9 0xf6c2a344bb8c86 0x18e4252456b890e) (w 0x15f621e84a58652 0x305a2d5c155182d 0x19843aa45bf8296 0x1e62316c7650be7)) (q (w 0x198438f463f878a 0x195653a872c8c87 0x1eea375c8a514e9 0xf8a490c7ed081a) (w 0x1e62493c2b70576 0x27be3dd8955885e 0x1fbc30e8439081a 0x29463f6872d14ea))) (q (q (w 0x294e53a840d1315 0x29d2530cbb3021d 0x1d5254dc5e10fde 0x294e54d894114a6) (w 0x72a321c9850c86 0x1c6a418c2dd1062 0x190e3218ad5885e 0x10bc54d89410ea1)) (q (w 0x190e4c2864314a6 0x1d9439782611459 0x190e52889850c86 0x97443f4a2d930a) (w 0x27c40087f104ae 0x1bb43b187ed10ff 0xf0c45087830f96 0x2b5438f4a51878a))))) (q (q (q (q (w 0x2a6e4158a7494a7 0x26141cf8a510c85 0x324c0c78c808c87 0x94c669816101ea) (w 0x46c065808f04a2 0x32da07ac8fd0232 0x137426f816117c6 0x10343db87b10db6)) (q (w 0x3d43f7861d0872 0x94a528c8fd11e2 0x32c047828d1aaa 0xb7408c811b0526) (w 0x15b42f485bd1056 0x294457dc06315bb 0x1b4a528c39f0866 0x5540b08c930336))) (q (q (w 0x23f43c78769067e 0x294457d842f01d6 0x2d6e217875094a3 0x294652885f38be6) (w 0x2ece0058161067d 0x39c60a81551925 0x1f3c5d9887d0336 0x2614528876515f6)) (q (w 0x7446494a5191fa 0x32045ce824f10e2 0x1edc3d881e503d2 0x21c61398439081a) (w 0x337253fc19b14fd 0x7940f4819b050e 0x21c421787950da6 0x3d2143c5b311fa)))) (q (q (q (w 0x190466940f594fe 0xadc0dc82dd172a 0x17a441580f50526 0x334a07ac2870c4e) (w 0x29fc649829304b6 0x1f3c143c19b01ce 0x16cc07a887d0eca 0x2aa412940f591fa)) (q (w 0x294407a8afa90e3 0x23c1e840f5930a 0x3d42f9876494a3 0x17ce0738c9281eb) (w 0x23f42d982870c51 0xf14603876315f6 0x48c32180f5050f 0x1e0c43f4643930a))) (q (q (w 0x43a43fc6ed0f96 0xaec6498aa9836a 0x18fe31f843897af 0xb525ecc3c50cc1) (w 0x2ff614582910366 0x210608d8841039d 0xa440a5808f0302 0xa32603c24f04a2)) (q (w 0x34660e08cb7836e 0x162a68fc05703bd 0x22e26a0c08f0296 0x355e2a28d558782) (w 0x35c61f1848d0e51 0x24c66ab84ff1261 0x18742cd88a31a4d 0xbbc1d74d278fde))))))) (q (q (q (q (q (q (w 0x15c5ea4d5785d6 0x35e64c287f697ab 0x2a9a6c1c31106c5 0x9bc50e4d9b930a) (w 0x2d40b885a50b9a 0x5c636187210a5e 0x16961e0866114a5 0x36860c78d4700c5)) (q (w 0x16942a282350dba 0xa340c08d9b02e2 0x35e414982a9054a 0x190c47d89850a3a) (w 0x35e61e185f68a3b 0x277c2d2850513a1 0x261428e80cb01fa 0x14761e080c48a0b))) (q (q (w 0x224604f889113d1 0x27224efcaa90519 0xa4c15d83e31aaa 0x62e0c582ac9553) (w 0x1cba156c5a9062d 0x261428285a9954e 0x3556217879a8a0b 0x23f436d85b315f5)) (q (w 0x10e41d189d09b37 0x1fbc462861d07de 0x32c6cd840d0b36 0x39c075898515c6) (w 0x369602a894e9b37 0x94c0bd8bd71901 0x15142a180bb017a 0x2f5c0044dab91f6)))) (q (q (q (w 0xec0874dad90f6 0x10342ab4daf851a 0x5ec12d82529b63 0x36bc14982bb1902) (w 0x151c6d6813104b7 0x32942fd83010112 0x23ec10a82091b56 0x3c5c54db391fa)) (q (w 0x2ec052854702f6 0x94412782b70576 0x366c6d982910516 0x190c47e88fb130a) (w 0x5ec2a34b8b8a0a 0x36b412d887c9b37 0x32942fd80890a8e 0x23ec10a82091b56))) (q (q (w 0x366c378425b91fa 0x93c15b82bb0176 0x2a3412d828b04a2 0x190c4c285051716) (w 0x131e26384b084b7 0x1ab2282c82b13d1 0x96c0914b8b8556 0x13fc1e0868084b7)) (q (w 0x2faa340c5430a8e 0x1ef26cdc1c10372 0x29d26d9c79b085e 0x241c3794db59316) (w 0xfbc1e086130a8a 0x1512379c36d10e6 0xa2c12882390176 0x3443794bfd97fa))))) (q (q (q (q (w 0x36de0cb84c68de7 0x26146dccaa70e29 0x36f65ad87549b77 0x2b8a6dfc25b1b75) (w 0x36ba51ac0cb146a 0x199436685570526 0x13b404486491b5a 0x28d46d584ff194a)) (q (w 0x854104876106da 0x23f43b2875903fa 0x2f845eb8b948c93 0x1514366817b01ce) (w 0x2ec05c80a50a8e 0x23f43ac8251049e 0x1d94206864897af 0x26140918dbd17ae))) (q (q (w 0x96e12d8dbf0c86 0x25fa321c05703c1 0x5f436e81b115c6 0x8d42ab829305c6) (w 0xf042a3854509fe 0x20f44cd8665114a 0x274a324c8fb102e 0x1af439787bd01a2)) (q (w 0x294a324c95b0c92 0xf9c4e9c677013e 0x192608f864917af 0x36ae6ac84f308e5) (w 0x36b63f387d91192 0x233445f828503b5 0x1fac6d681510e22 0xfbc125836d0296)))) (q (q (q (w 0x166c2ce88c50b12 0x256c3de80d11352 0x27c3f386bd03fa 0x19242b8872f1aaa) (w 0xf146da4649823e 0x262c4d447118f76 0x36b63f286b7078a 0x2cc26d7cc01154d)) (q (w 0x1a9438f84391026 0xe7c6d78dbf9142 0x189a6d7c95b1802 0x47c6d74a9b9536) (w 0x105c3cd4dc18c92 0x1c6a31fc63f0d5a 0x3704217863f1536 0x19263248c01023e))) (q (q (w 0x2a9c3528a3b0e3d 0x2fc254dc11f17ae 0x2b3c63f8dc183de 0xd941b687eb09fa) (w 0x256c3de80d107de 0x23146aa86bd1166 0x1cbc3f38a750b36 0x192408f8a9b0ae2)) (q (w 0x30045eb8dae8c93 0x192608f86491537 0x1c7a6d7c4170d59 0x123464047118e22) (w 0x37162a38dc396be 0x207c21c83c10f6e 0x1bcc3f14dc791f6 0xf04379cdc50d6e)))))) (q (q (q (q (q (w 0x7f42b888fb0872 0x23ec3794dc9842a 0x1bce10a81fd0ae2 0x372e56b81b112fd) (w 0x94c2a1817b1902 0x2b8c37980bb0bf6 0x371c6e486271056 0x23ec08f82150412)) (q (w 0x2f8400746f38ae2 0xa2c15781489b8f 0x5ec6e380f1025a 0x2ec05285470a8a) (w 0x47c128824f1166 0x13b26e4c8fb11fa 0x1f9c4838dc315be 0xdb406883ef0c26))) (q (q (w 0x1bcc3f586bd0f7a 0x256c6e481fd042a 0x184e32488fb023e 0x10e43ca83c11b89) (w 0x150c05d8bdc8de7 0xa4c2ab84ff0a8a 0x372c640887b1982 0x228c57188fb11fa)) (q (w 0x1bcc313861f1056 0x36bc2b8842f11f6 0x10bc3cd842f023e 0x371c6bd887c8de7) (w 0x2942a3854502f6 0x93c459808f0176 0x23f430986f304a2 0x96c309c64911f6)))) (q (q (q (w 0xdb42338a568de7 0x1aec3f487bb01a2 0x85440f8439078a 0x2b7e0688b8888cf) (w 0x119e600895b08cd 0x119c217881f0c7d 0x10bc3cb44679802 0x256c56f87bc9713)) (q (w 0xf146aa87eb0d7a 0x300410a84670fda 0x1aec4e387ba88cf 0x9440478a73078a) (w 0x271e2338c0112b6 0x94404788150c7d 0x2636068898c94e7 0x119c539842f138d))) (q (q (w 0x192408f86f31802 0xf143f2425b84b6 0x12046d546f38872 0x94c4418b32938f) (w 0x23c599c67515bf 0x2d642cd4cc18cee 0x36826d5cb3106da 0x6046a34da18302)) (q (w 0xaa415281709b5f 0x11da0b8c931154e 0x5c436e42a58912 0x5c66d088fb0422) (w 0x24c61e08db50b49 0x24c42a283991545 0x36ec2d4840902e2 0x41407f828d130a))))) (q (q (q (q (w 0x1d8a0b8c25b0246 0xf141e188a110fe 0x5c44c2839f145a 0xf1413081988b53) (w 0x1d9439787ed013e 0x26140fe81710b52 0xa2a0b8c25b0812 0x48c0ccc10501fe)) (q (w 0x5c612d81710b53 0x19b243fc3991949 0x5c443f89850812 0x3d40b8493184b6) (w 0x24c40b88985050e 0x3d612d85a90246 0x370c1298cbd13fd 0x150c47d80bb07b6))) (q (q (w 0x372c43f84670a8a 0x96c08f842907f2 0x15120b8c0f50c92 0x29ca143c8a91436) (w 0xa2c05d82871802 0x372c0b88251049e 0x1924214842f07f2 0x3d612d80f5023e)) (q (w 0x1e2a0b8c3c70d0d 0xf7a12dc439081a 0x15142a18393065e 0x119e2068a2e850f) (w 0x16a649989010d05 0x192649989610d0d 0x335a43fc1971641 0x87a480c149001e)))) (q (q (q (w 0x38c07f8aad143e 0x36bc0314931857e 0x43c26180529267 0x6dc0068083034a) (w 0x14e50f8569043e 0x24c415f89330519 0x1b3a041c0f50246 0x165c5e1421f8a26)) (q (w 0x130c6b14597943e 0x122417c86451542 0x10c42898abb0d9e 0x24ce47d83d9085e) (w 0x25864d4840f1315 0xc3c062800b1125 0x224e21885470922 0x2c17987ff06c5))) (q (q (w 0x130c25588931542 0x6dc28f81a51202 0x2ab42b4856701fa 0xa2c14488b7115e) (w 0xfba07ec2bf0332 0x3c2449c6150746 0x2b824c5c013001e 0xf424ffc4ad05ea)) (q (w 0x3f40914a1b911a 0xd8a041c0f50106 0xbcc00882f500b2 0x2ddc2b48a5b0016) (w 0x1d7a516c2bf0996 0x28b647d8a2d15f6 0x28b4640817b10e1 0x18a438c54711f6)))))))))) (q (q (q (q (q (w 0x2ec129814b112e 0x21c604180f510e2 0x151c0db817b0291 0x2ec5568569025e) (w 0x18440cc8289116e 0xafc4388251049e 0x20e04188fd01ea 0x65c2628c8b0961)) (q (w 0x20c0914871885e 0x22dc15e800e8107 0xc3c2648568912f 0x151c28f848b14b6) (w 0x296c37d4a2d8a8a 0x1d3c51683db1542 0x22bc37dc5790ebe 0x28be09180f5057e))) (q (q (w 0xd941b688590ec1 0x20e517808294e7 0x271c517c179152d 0x151c11a85fb09e6) (w 0x1e8c6ce88d11ab2 0x15e438e8b7d0f4e 0x18c2bc8add00c6 0x2a8e6d7828c938f)) (q (w 0x271c56e82bf1262 0x22b2498c57900c6 0x24c409141ff83fe 0x24c621880830ea6) (w 0x167c23b888316d9 0x60409781190642 0xa2445b80cb01c6 0x1e8c50c82930516)))) (q (q (q (w 0x1db45be87a711a2 0x10c43ce840d0af2 0x10c43a98123085e 0x45c0658bfc938f) (w 0xa4c36b8d270576 0x151c45b8d2102f6 0x23c05d88670a8a 0x23f4128824f0c22)) (q (w 0x1eb420689c70e3a 0x10bc3ce876d00c6 0x10c404187530af2 0x28ec3ce49c79262) (w 0x2866357842f0862 0x225a07ec43101fa 0x219c2e0854702f6 0x94412786110176))) (q (q (w 0x24c44e380fd11fa 0x20c3d087530af2 0x9844de40838862 0x3f63dd871f0eaa) (w 0x9ac13481ad0269 0x102c16f81cb0bea 0x266c3fb85e90b7a 0x1c5c450872d0ada)) (q (w 0x10c455387210d86 0xab2498c8d300c6 0xeb40a7815106ce 0x1624445824b0756) (w 0xf1404f8a750b3a 0x1d5c3a687630e2a 0x3f40fe80631262 0x3f6217808303fa))))) (q (q (q (w 0x53e3f284bd0fbd 0x241c204892b09d9 0xf141b686731336 0x2bec3aa87630ec2) (w 0x28ec35a42ad857e 0x1ad618883a886cf 0x3f410a82ad0245 0x20c469842f03fa)) (q (w 0x34b439440fd81ea 0x126c25e875f029e 0xa2445b81b7034a 0x53e0cc82bf0ad2) (w 0x1adc394840f1b59 0x234c0a78122855b 0x53e07e80f50106 0x1d7a495c2bd18f1))) (q (q (w 0x6dc0d284bd15ba 0xafc14488b70ad2 0x2742498c0630332 0x224e4cd883d1126) (w 0x26f615c8d210ac9 0xeaa4c6c40f1319 0x266c4e885c307d2 0x24c409143e9907a)) (q (w 0x20c46980fd029e 0x229459840fd81ea 0x36c1e585ec829f 0x1fbc31181190872) (w 0x17842f3809b012e 0x498c9411002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(32,4726373434563167179472825352552619),(41,2821383225409160509869133467972593130702848153),(46,13825851535),(47,8707921672962785788108),(49,1425454),(50,117660227911766),(52,139104396075184),(65,75263270087851126350422169),(102,15090724729621026455581),(107,14942272563556993163270),(111,11142315362309506523183),(112,8892357585753643434160),(114,8966176081197418266670),(118,66195846802871445708161179),(121,119859250954395),(122,1135009921240342615),(125,68723436568605),(126,62568995557050162894544983),(137,19194404886),(138,396364600662482970),(147,247610677466957843638193053736),(148,282280554095039643588122443794),(149,1032536902406541046956813680699),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,873791246241448070),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(166,166038537101335),(167,28790448157),(180,819750800968704134),(181,1035927981531660455),(182,1035923583082487942),(183,1035927981128999046),(184,864774697312247872),(186,626472622208523650349258932396),(193,75264524651110567131840598),(194,129206173704365),(197,2515266397298923014271456770277404),(198,10994736874783114616842),(204,995398333932773533),(209,837765199746654346),(210,1053937981860438154),(211,1053944578930204810),(212,1053944579064422538),(215,7707632599820903803469134247395394),(225,76472675504796724245192861),(228,75264524628591470422917293),(251,131954281685166),(252,136903694622889),(255,30226244840637926830432266),(256,157240296955963),(258,14757656497436332810258),(259,972877035851686038),(269,837769598330101906),(270,1089973376620331187),(271,76473745663672971553325268),(272,1089973376486105234),(273,21542690875),(279,76473745596113478644990146),(283,851279846114009238),(292,4722659247084544401430),(301,12987489725868579725400),(306,950361788171845811),(314,1040438178832842927),(317,1121523315976560841),(323,1121530462466654360),(330,623997044361407791260415451303),(334,7896026189055526617135),(335,136905574113449),(338,1121523314097201318),(342,74962256073003292095635543),(364,5132066197314535769347329586012354),(381,220458792943682),(394,450407247374770182),(395,179227241013254),(396,100067437764751),(397,932356187030143111),(402,8523413693231168536710),(403,1035941177416278150),(404,3408000),(411,181426532737034),(415,873798944836411558),(416,68726389399599),(419,981897982156300426),(420,1067481768373346442),(421,1053962173263995018),(422,1053962173398212746),(428,1135039063398908045),(430,136905372827879),(435,1053928083302465627),(439,3121280),(441,873798944836411561),(442,12470512451469814947858),(444,14161469587),(446,981902380739747986),(447,1103514963975757970),(448,14832107608),(450,921139219441970303187357696050),(452,1121529913046393045),(456,133605831123122),(468,12618090910408166268998),(473,119861331779735),(487,9187505488733838868674),(488,12618090910408166268950),(494,136354006221005),(496,136354006220952),(497,819754099772031030),(500,576510785988780054),(502,1666430276136091730),(509,9335174031210683580598),(512,9187577560622870315190),(520,8043744255183340355613),(524,37480390175752495332605980),(525,9335079443522806939842),(526,252231819058167830),(528,13651108587333000773682),(532,138553297944732),(533,133605831188693),(538,73449401725068866288173190),(543,194620672491619),(544,42041886283447707976425676387663806658),(545,265739868960014362),(547,517963990832963606),(548,16242229475),(549,16242262243),(559,2028404386283927211470834052063238),(562,1612380482799722566),(563,576529479565533244),(564,64684283546847403920375894),(574,517963990832963609),(575,108816532174561988472799270),(585,1117024664621465800),(586,1080992019110232232),(587,5111781311226231937892171847663784),(588,1117024664621220008),(590,12684623937),(593,9335174031211019157681),(594,576519582752784426),(601,129207784546474),(604,1085494518957662409),(605,37480722248650126090633250),(611,1058458625931321514),(614,76473745663674069454127261),(616,1080994218401956012),(617,9298244509318241878237),(618,1135039063399170220),(624,139104932995265),(632,12282282035),(641,1139543212647915689),(642,238050106335258),(644,1860055371688263706),(645,1139543212648358057),(646,136905372786904),(647,37481017459632091190280244),(648,9150548936445526016086),(654,84122707066969),(659,76473708765689468830515373),(660,66800641758581733673107611),(661,1135041812513849524),(662,1135043461982617780),(665,940873120095347681622732800057),(670,8892393559566422908984),(681,10134487066),(693,136904701452441),(694,3539072),(701,14351864145614343323654),(702,4722884455657577725994),(703,14315123789751604543522),(704,14942159955973048975366),(705,15089733908562725388294),(706,15089887040847405711394),(707,21139677226),(708,3449143),(709,3154427926),(710,19260629030),(711,3547451),(712,227061769134127),(714,3449113),(715,76473745663668573103947932),(716,133603213631638),(720,1048602),(721,3547158),(722,119309226450998),(723,2434136757675242939008448914014232),(724,1116992773347090489),(725,8929061901823508865193),(726,846779546028261515),(727,576524531696156754),(728,2711851),(729,100617059246215),(732,103916131229862),(734,3547439),(735,1089973376687439911),(736,139104932790453),(737,3514711),(738,2029367053930761338902),(740,3547447),(741,64684652643872754857623598),(744,3383611),(745,9003074078441485598784),(749,86749319680697082839793724),(750,106115489980585),(751,80273610948709),(756,3547457),(757,1558296054712582203),(758,30226244840626380884492294),(759,3187015),(760,1085496717980950733),(761,68915671624569631903293579),(762,222657816199234),(763,224307083640898),(764,1035908187906162790),(765,1135041812513890484),(766,1139547609687883957),(767,477436541720420362),(768,1103511113872875695),(769,3187027),(770,8929251051358054056050),(771,1139544858761240749),(772,38689869393186286190911510),(773,73450914385104509913620614),(775,3383643),(776,12282380423),(777,76171513983567888588677207),(778,3514715),(780,4722929496600915673148),(781,131951194357894),(785,3514721),(786,702641815480746012),(788,1116972981198831736),(790,1135026965750415424),(791,3449191),(792,3481959),(794,74962256293719262833090758),(796,3416427),(797,287236849716500806075570118703),(798,3481963),(799,106394770402106484743733335),(800,2343063),(801,932341341542989959),(802,15705358563),(803,139104060407989),(804,1116998270905163831),(805,35063091961341453690814502),(806,4722848401019082522671),(809,13761568335255637671942),(810,1288165845084602455),(811,136355885244595),(813,1135044011537268916),(814,116560246309013),(815,136355885326525),(816,8389353560),(817,1878034033922162714),(819,106115422724249),(820,8633913992245169733770),(822,136905573269596),(823,623996742240588306150480822446),(824,576493741612089370),(825,3440768),(826,3473536),(827,1048598),(828,623996742093032377857938653384),(831,684627416971264024),(832,1121523858953175069),(841,810742502202212376),(848,11585118278274758623261),(849,131953543487662),(858,12618469225971206258775),(863,1139544312226742453),(864,9150670554529273544813),(866,819735405792378934),(868,837749804301860922),(870,864771402066083904),(871,9003105606939157643476),(873,113259496685702),(875,963869287847886934),(877,981864992377716826),(878,1026919683100868776),(879,64080595611984007657504902),(880,2842752),(881,132505983885488),(883,30790016974873),(885,28790415415),(887,1053937981860438171),(888,1135006073687965820),(889,12987624852549098242135),(890,576493741612023834),(892,13624508557),(893,626472923923253521869723345025),(897,12765561280206010277917),(899,6973711533054328791094),(900,846779546028163211),(903,20268277807),(904,74961444416248653296648279),(953,981878737481195666),(1015,3383583),(1016,70373106745366),(1017,1085473625686253728),(1018,2941231),(1019,8590467132),(1020,136355549216857),(1021,157236270161942),(1022,10552654622728702066710),(1023,95668988403846),(1024,70373106712598),(1025,3449209),(1026,810743601982406702),(1027,11843386222602074521656),(1028,4722911482203211309112),(1029,1094503917571219657),(1030,8412692696941886718105),(1031,1035925232752582790),(1032,4722911482202406191160),(1033,2892063),(1034,2891798),(1035,3383424),(1036,3088695),(1037,576493191252230170),(1038,576527280542253112),(1039,2891904),(1040,65893393987040003142942866),(1041,576496490458243114),(1042,15839617219),(1043,74962256293719262832951494),(1044,584376615431939790232647909516),(1045,3547423),(1046,1058448728514674830),(1047,1360143716006092842),(1048,96725208244848655849758767),(1049,1360190454108643355),(1050,103366643761179),(1051,1094478076094898346),(1052,131951865077851),(1053,131956026343517),(1054,3506304),(1055,2351232),(1056,25841342136342),(1057,1288079527045980215),(1058,12282380311),(1059,19193880635),(1060,166033436925999),(1061,8965991420966902775942),(1062,1062978716488294539),(1063,19193585689),(1064,139104596893867),(1065,562985691508981786),(1066,139104396075240),(1067,136904768675993),(1068,1139547611231568050),(1069,1139543212648317130),(1070,851266649557827642),(1071,38690238458685343983665212),(1072,1121530463808848073),(1073,547234786442654129104586948672),(1074,1139513522008596634),(1075,963850593868234838),(1076,544986136809275417),(1077,132504104542368),(1078,38690238436163495743946808),(1079,209465555558460),(1080,76473228992688428298903708),(1081,4722780864069048614938),(1082,3416379),(1083,2580767),(1084,119859653386330),(1085,100616656593031),(1086,1134987379708313724),(1087,1085496717980688557),(1088,1040432131049119914),(1089,3481903),(1090,1414228693312036890),(1091,316949224343213723158590046230),(1092,16980418780),(1093,3449175),(1094,2810143),(1095,70374851567638),(1096,391843957598208026),(1097,576511335945920538),(1098,70371898638374),(1099,76472970648195005167239307),(1100,869298093920985248),(1101,1139516820342284448),(1102,9150548936445525671993),(1103,1040432131183337622),(1104,1117010367546597430),(1105,3416445),(1106,3514655),(1107,136905573982361),(1108,1121529912374952103),(1109,69823878667341090608521391),(1110,213311967363138),(1111,16980418748),(1112,139104933011672),(1113,106115422896301),(1114,1139516821147631770),(1115,103366643826827),(1116,50583440990268),(1117,1058448728581857446),(1118,1062978718233223343),(1119,132504104698031),(1120,1139547611231699122),(1121,9335174031210683621558),(1122,3416411),(1123,139102986346675),(1124,1135044010932404326),(1125,29058351126),(1126,1135013220848730158),(1127,1139547611231748312),(1128,1121524414682021974),(1129,16644571265),(1130,1085494517078286505),(1131,136351656714294),(1132,1040432130981970062),(1133,48384350666777),(1134,576529479565672540),(1135,8486484121853924925523),(1136,8929260079443331440723),(1137,1134992872366907451),(1138,8389140509),(1139,15503745190),(1140,783706608773414958),(1141,1693419988129865753),(1142,136354877939814),(1143,16309330130),(1144,932347939015483531),(1145,132502963691687),(1146,869295345141883022),(1147,16644964481),(1148,869297544702107818),(1149,2040037),(1150,102816619372691),(1151,132505715417264),(1152,1026919682631098536),(1153,129206173802669),(1154,16174678121),(1155,3449203),(1156,3039547),(1157,16174678125),(1158,4612208486566060326968),(1159,8486484158686758821927),(1160,1135037413930401964),(1161,34760565381055563587575855),(1162,8633918497494601515146),(1163,6604510897968222003247),(1164,9335169527061300076717),(1165,15533207919153485086776),(1166,2629760),(1167,3416435),(1168,1135043460169924701),(1169,6641548528247993712786),(1170,1121528813870129327),(1171,6973711533059362496566),(1172,28790448187),(1173,1139541010403442861),(1174,3947873480190435123238),(1175,175930249584699),(1176,21270102351736512327114096761165504546),(1177,626472924476768444517927166105),(1178,9150422825756194070571),(1179,1058448728716075162),(1180,9298280542513910939817),(1181,8590680123),(1182,129207784136843),(1183,129207784038539),(1184,1441222257623441463),(1185,1139543212648317098),(1186,1103503419372044444),(1187,139102985822269),(1188,1139544862318485724),(1189,1116999922856960055),(1190,103915594293390),(1191,96218677321870),(1192,1139544860908855477),(1193,11585073225236054728730),(1194,16644792440),(1195,132506990731465),(1196,11437445227251558137903),(1197,138553096110173),(1198,1135040160829743221),(1199,1139544860908855483),(1200,4722776358820086472733),(1201,1364623126042066970),(1202,7084252354570109820987),(1203,8412710712439907877058),(1204,1080969475833340072),(1205,9150670557827942875336),(1206,8412692695292619317442),(1207,7084387452663326171179),(1208,1058442130840731787),(1209,19260629034),(1210,15200693646215699202108),(1211,76169447916702588174860444),(1212,1094477526070509718),(1213,16712106089),(1214,1094477526070542490),(1215,869297544030929050),(1216,12953428128),(1217,139104060383445),(1218,16913006721),(1219,1414163272303001629),(1220,139101174210713),(1221,68916815309192502525001883),(1222,576510785988304918),(1223,157236001456153),(1224,1094498968359362743),(1225,100617461874835),(1226,2842911),(1227,2580506),(1228,563016481593032760),(1229,8590688344),(1230,576511335945879578),(1231,68725584314442),(1232,1292566082363932698),(1233,2547734),(1234,30790016974870),(1235,1441220604597829661),(1236,1288079527045947421),(1237,76473708761179824573751496),(1238,1085497268139204777),(1239,136905372786864),(1240,106115489833113),(1241,414381198463688726),(1242,72846340898429289400500397),(1243,134702725243050),(1244,157234122432534),(1245,1558314196654440474),(1246,9335115457474271305909),(1247,1139539913106481325),(1248,1099011914909311159),(1249,127008761258150),(1250,69520872489724782211874950),(1252,136904701575337),(1253,2809878),(1254,1094503917571096746),(1255,576491542320398358),(1256,8590147606),(1257,100064148799575),(1258,1135039612953886924),(1259,8966176068551893532811),(1260,14362984539),(1261,70377133506589),(1262,132504104698025),(1263,66497856896844568011686036),(1264,1950088878576943126),(1265,1116992769119141913),(1266,1035928531555958952),(1267,576510784042319914),(1268,157236001693722),(1269,16711876725),(1270,1121523315976364201),(1271,16643981402),(1272,1121529913046130869),(1273,70126220951341723301773506),(1274,1040455772629418119),(1275,134702725243034),(1276,1121530463808970968),(1277,1139547611231781084),(1278,1414180314733232170),(1279,71335294353922738880110792),(1280,1121529911972389045),(1281,9298276039463033012434),(1282,102816485294234),(1283,16712106073),(1284,9335151511563212128460),(1285,601710194387062244390360170690),(1286,15090724729621026455562),(1287,136905574031573),(1288,123617277192009961460531234),(1289,972895731106496535),(1290,12953452605),(1291,9187573055923462799573),(1292,963884130180792406),(1293,10588949062300115591190),(1294,8590467128),(1295,1139547611231649980),(1296,8458366497383761163934009743867930),(1297,134156726722611),(1298,106115020071065),(1299,76171514199766513923948765),(1300,12282150963),(1301,1139540462862344379),(1302,626472924403031012768403128477),(1303,70126220951324129169359015),(1304,1540340484101824594),(1305,70373106745400),(1306,85218325913682),(1307,567652471836961082712777695863899983405138),(1308,132506923172013),(1309,8590680093),(1310,1139544860908806301),(1311,7158129430352400441490),(1312,12281339927),(1313,1666466560019808338),(1314,4427691510632385364008),(1315,66526292623385),(1316,103674724075314193145274424),(1317,19193618461),(1318,1080970025119318176),(1319,1085473625619144864),(1320,12618253053189092474967),(1321,12214550582),(1322,1085496718383251629),(1323,1558314196654506013),(1324,1139543212648267957),(1325,9335079443521531822237),(1326,1139543212715376813),(1327,1103485275349622938),(1328,586850076478099532079491612810),(1329,1121523315976626377),(1330,132506990485703),(1331,1103500668109529238),(1332,1094504467595583690),(1333,1139544311555875029),(1334,1139544311555645621),(1335,127005875314838),(1336,1139516821147566234),(1337,626472922595024844836840300608),(1338,19193847863),(1339,1585337445967921181),(1340,8929066404872709161106),(1341,68916704772860842610278535),(1342,1139543212648243401),(1343,846779546028187787),(1344,1058449279075721355),(1345,8389140539),(1346,70729097265498520244568235),(1347,1135039063264878779),(1348,1058449279075852442),(1349,1058452027854921882),(1350,1269888),(1351,133603213631654),(1352,7969948301930314039449),(1353,792358097817877920941605396536),(1354,1139547611097555175),(1355,8560329705972183711912),(1356,1085496717980852429),(1357,1135043457754300503),(1358,1139531114798727325),(1359,70126220951343373106135234),(1360,9187505488733100589209),(1361,846779544618663983),(1362,136905372664009),(1363,8590647351),(1364,41376907073421808927365231473100070966),(1365,139104932921525),(1366,1139547609687875765),(1367,8929070911221921120426),(1368,4722888963655520280658),(1369,842273746773524627),(1370,1135041812513849533),(1371,1139539913106366621),(1372,136905372663977),(1373,139104933011688),(1374,4722776358819750715418),(1375,14429896758),(1376,1049465722005545110),(1377,133605831155925),(1378,1044962122311344343),(1379,136905506881717),(1380,139104597278893),(1381,157233853972505),(1382,1094478076094898330),(1383,1121529911972421813),(1384,1966299),(1385,1139544862318100653),(1386,14698332214),(1387,106115422879917),(1388,8966153550553756844200),(1389,14563647579),(1390,842273744222691375),(1391,233658503053359),(1393,2343067),(1394,8670987639222433071242),(1395,136903694917813),(1396,9187564044322335940742),(1397,1058449279075868826),(1398,1090000317876617386),(1399,76473745672681269380055234),(1400,1094503917571219669),(1401,12619041175976855396434),(1402,995415378108162204),(1403,1139516821147631786),(1404,1026942225639629000),(1405,842273747310215233),(1406,76473450479740094625972418),(1407,851282596369686674),(1408,1085497268072095913),(1409,1094477525197996179),(1410,864776900630986900),(1411,1085463729074946190),(1412,981904030141407378),(1413,8486322025257252274310),(1414,71032915207958055708082318),(1415,1139544860908757149),(1416,1044962122311000233),(1417,1094478076094881962),(1418,8670987648019868237962),(1419,1094478076094660755),(1420,3506241),(1421,7121294492848293650486),(1422,139102986313901),(1423,1049465169229701254),(1425,1121529913046163637),(1426,1040428282691272873),(1427,7121294495598012334134),(1428,103366643761299),(1429,74962293182703810289180872),(1430,29058523178),(1431,66498447071048940483936394),(1432,19193880605),(1433,100615381319727),(1434,4362567736),(1435,1103514961828012178),(1436,132506990272685),(1437,238047421874214),(1438,9187523509179662303426),(1439,9298023808193931911324),(1440,873796744135131270),(1441,8966135548799832473746),(1442,16616688737389691836617105506075492358),(1443,127005875363990),(1444,7158124910807975280774),(1445,8523413684433464967302),(1446,69823804979450584575099014),(1447,1040450824424702118),(1448,1121514515453911190),(1449,9335151499467107565724),(1450,111829918476942290041921591),(1451,1876088),(1452,1878064824006098994),(1453,14698414144),(1454,1139540460714762419),(1455,132504104689837),(1456,117657945710681),(1457,1139547611231699154),(1458,12281339943),(1459,94911819497360631901052970),(1460,1099011915446534322),(1461,1121528813870399654),(1463,1139531665762648237),(1464,109412029912708484048576559),(1465,8597079050343285055622),(1466,13651113095330943262770),(1467,136905372827849),(1468,8412584591307564245134),(1469,8590385177),(1470,70375656841263),(1471,1540279456911474743),(1472,113262181187611),(1473,564559297937638673671957897362),(1474,837768498281513018),(1475,8412526042313250930856),(1476,16242139250),(1477,927827293534429245),(1478,7158183480145401471146),(1479,7158183480145401471149),(1480,1121530463741853863),(1481,9335169527061367193780),(1482,864790096045736000),(1483,58035339234529919429312576),(1484,72844938756707061037490322),(1485,824256599484997767),(1486,824256600088977543),(1487,102816283992218),(1488,1099011912359174291),(1489,127008760971335),(1490,76473487157030168680571050),(1491,995413179554291858),(1492,6862977020473640075402),(1493,139104395583661),(1494,1139539913509134509),(1495,1139539913509036205),(1496,842269349196808334),(1497,100617126535303),(1498,1116978479696125980),(1499,1117012564556595289),(1500,837755298839748666),(1501,1139543212648366256),(1502,968374537145409671),(1503,1135007167897362486),(1504,846779545893945483),(1505,1139547611231781052),(1506,8486321992267675230262),(1507,106115422920864),(1508,9335151511563211866284),(1509,626471413208682846405227020459),(1510,7195099482442733838508),(1511,564558995484809328130700501135),(1512,71032730812578761746538634),(1513,1058470170803527855),(1514,1040445325188653191),(1515,120408738103383),(1516,68727597654103),(1517,1085496717980590253),(1518,128105386942614),(1519,623997044361407791260415459495),(1520,134702725243019),(1521,130303873360038),(1522,70729023428980979902275750),(1523,134705611301043),(1524,139101174456496),(1525,1121528814205984944),(1526,1139547610761617589),(1527,6174736449),(1528,136905372336297),(1529,4362526745),(1530,132506721837225),(1531,119311441518758),(1532,1139544862318485692),(1533,73753441096000287909757084),(1535,1121523315976298665),(1536,16913465473),(1537,9150404799260976144438),(1538,132503836164269),(1539,842273747578863663),(1540,136353804386393),(1541,9150688559029829476539),(1542,106114617516192),(1543,134704335896755),(1544,134702456807590),(1545,139101174358189),(1546,96768768655499),(1547,1089973376687440038),(1548,128104850071694),(1549,846779546430816403),(1550,58639839069350577686372486),(1551,8892199938323725557814),(1552,66498447197157976790245524),(1553,76473598022154291630325941),(1554,119311374590104),(1555,1053963822531436699),(1556,9298276039463032750258),(1557,13208386729564038815782),(1558,72844901926277005385785512),(1559,139101174407344),(1560,8892384588107202551974),(1561,9187577558970112794791),(1562,103916131229846),(1563,8671001163217602461900),(1564,1058471821681836238),(1565,129207985979598),(1566,599232499111751435999570624679),(1567,16175112368),(1568,12282093703),(1569,9187577558970112794774),(1570,7158129430351393734795),(1571,9150666051479267508390),(1572,9003105606939359002838),(1573,8707921672960638042284),(1574,4929222291819206602202799395946664),(1575,1121523862846480534),(1576,133602945179814),(1577,9298240006267967209642),(1578,4624869764775942602002249773301894),(1579,1116991675178483832),(1580,9298249001915302977622),(1581,139104395591853),(1582,981870491076845706),(1583,121506840666264),(1584,846779545692528779),(1585,68915893012529460567990440),(1586,132502896615595),(1587,846779546229465235),(1588,70729097265498520043225259),(1589,70729281732942006387622062),(1590,66497856779740532003995788),(1591,9335137998014611202235),(1592,118209782366361),(1593,1139543211641372845),(1594,13651113095330339184727),(1595,132504641470633),(1597,8966153550553756868782),(1598,564562924715097516459835867270),(1599,124806650757288),(1600,8412557571359201657000),(1601,564559297457987292910505246854),(1602,106115422871725),(1603,1135040163111444597),(1604,869298093920968871),(1605,8043694750228364476572),(1606,8670843516337842946223),(1607,8523418192982236782734),(1608,1094498966211616915),(1609,68915671624569631903293594),(1610,109413689245831),(1611,133603213631623),(1612,8412557571358731862166),(1613,8412557571358731853959),(1614,9335151512112900571313),(1615,139104932831445),(1616,72544293951494368339001514),(1617,106115489824920),(1618,9298262511619103187123),(1619,842270998598623371),(1620,824254950485901447),(1621,851276548451647627),(1622,842270998262898835),(1623,102816619511955),(1624,846779546565165203),(1625,76473708765660331235483821),(1626,9298240006267967250602),(1627,1067456478330593434),(1628,118209782366355),(1629,127005875388591),(1630,8523422685585472848022),(1631,869297544433631403),(1632,12281970735),(1633,563016481593065532),(1634,601692661014597148005957599258),(1635,8671010152272834715817),(1636,70376865103959),(1637,9298280542513239851177),(1638,11437499272096421175318),(1639,1139513522210095258),(1640,1053941280395296874),(1641,100617059377302),(1642,846779546028318867),(1644,76171477315255875388407976),(1645,1761370),(1646,113261778665640),(1647,1035941176207073319),(1648,119857236893723),(1649,9150639022731992711215),(1650,233653402034223),(1651,100617462005907),(1652,824250002079711367),(1653,1139544861982597307),(1654,157244793782331),(1655,16711065705),(1656,75264524642109965081100456),(1657,1974501),(1658,1292596872448065586),(1659,70730203930466475263279151),(1660,117659959230487),(1661,68916815309192502525001821),(1662,837755298705260571),(1663,963872585039691799),(1664,8486186851289478258711),(1665,20334731323),(1666,50031738871850),(1667,1035926881885814886),(1668,139101174407328),(1669,56628540203030),(1670,576517380843626538),(1671,58829979476015),(1672,8929278036666497851439),(1673,1288061932712206361),(1674,8966176069101918019757),(1675,11806492703664571342873),(1676,130304678666394),(1677,7932973744041330139274),(1678,134703060787329),(1679,932341891634348167),(1680,1103488573884522677),(1681,616566986015761329823841534105),(1682,16711065689),(1684,16711983320),(1685,11142887389289425362991),(1686,70376864882743),(1687,138555110088899),(1688,1099011913835569335),(1689,792729753027199111),(1690,1824026575273435202),(1691,1058470171944239243),(1692,100616455266439),(1693,127005875183751),(1694,837770148085809267),(1695,1040455772629491847),(1696,11208417327),(1697,64684431138816591129526358),(1698,13208337187768711438383),(1699,8590319658),(1700,19194372122),(1701,9335016375533689962582),(1702,1914089222441812010),(1703,932341891634380939),(1704,299611715751902665553339580450),(1705,963856090553622614),(1706,16913227900),(1707,188022327369750),(1708,136905574195431),(1709,132506923409584),(1710,9187573052624927580329),(1711,963856087936098331),(1712,8892294512816187367510),(1714,1085496716705767594),(1715,132506923163821),(1716,940909693384929489171434184764),(1717,8966135553199758000274),(1718,1035927981732978822),(1719,8389353531),(1720,9187527987488173162550),(1721,106114684526745),(1722,14698594390),(1723,270248416054034454),(1724,1837523629521952834),(1725,1024022),(1726,1085473625216540847),(1727,8523413689380864647334),(1728,9150548901254710960183),(1729,113813010628679),(1730,8892366571509669748870),(1731,8120705079),(1732,1049465169229701263),(1733,626470506403817828721353949353),(1734,1558295504352665629),(1735,532540),(1736,9187523509178924023961),(1737,75264524628587072376348825),(1738,626472924403071551762119073945),(1739,14362034262),(1740,117660630597718),(1741,1121528813870096557),(1743,14020102025498287890492),(1745,72846193342493848220745904),(1746,932341341543014539),(1747,1414180314800414770),(1748,157233988427815),(1749,4280162589091381526557),(1752,14020102025498824761404),(1753,16912449626),(1755,1058458625931436205),(1756,864791192603910208),(1758,12885639232),(1759,614084153838743818090354278454),(1760,136905372475561),(1765,106115422855322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc08c80db0bd9 0x1784205809b012e 0x1dac4a089311002 0x22743a986d50f3e) (w 0x10bc3ce87ab0e3a 0x10c404188d301fa 0x3f456e8752812f 0x10c4031808311a6)) (q (w 0x14c1454083812e 0x107c15f80eb155a 0xa32029c123153a 0xaf40db8ac907f2) (w 0x3f64468a74812f 0xa2a2f6cc690511 0x18124e3c56907f2 0x240425746058f92))) (q (q (w 0xaf45444ac998fe 0x20c02984329513 0x32da029c0f5073e 0x13743ca4add857a) (w 0x6c428f81c895c3 0x2c8615e828d15a6 0x13625b6c5790ea1 0x20c2194bfd891a)) (q (w 0xaf46394c69873e 0x12425581a498e7 0x15a432b8add080e 0xafc07585670516) (w 0x48c32bca9d083e 0x3d40298c6915bb 0x124255834880a7 0x287c2b4837f080e)))) (q (q (q (w 0x107c15f80eb0ace 0xd142584349953a 0x31e6096824e86ff 0x48a65bc009001e) (w 0xe7c04184330692 0x14e02988fd01ea 0xc2c18684271111 0x3d40298adc8693)) (q (w 0x6840ba405398d2 0x28ec3564175851a 0x1972634ccdb15bb 0x10b43c44cd7873a) (w 0x358e01f80f09a4f 0x367635b80d10f6d 0x73252fc2b714bd 0x20ac16f8da19b52))) (q (q (w 0x15b46d4c5e90b7a 0x1f419383be9b5b 0x28e07880070146 0x1d42498c2611261) (w 0x36be031871b1b5a 0x36ba0c5c1ad0315 0x9a40c54db58106 0xb7c16e81cb04d6)) (q (w 0x36d20c5c5e90b7a 0x17825b6c08316da 0x28ec3db45918b22 0x262c1484db58d6e) (w 0x164416f4dbb9202 0x105620a85f68b23 0x2a41eb80890189 0x329451687949b87))))) (q (q (q (q (w 0x5ec64082bb1b86 0x215c091854504a6 0x1da463883d70152 0x23ec02980830f12) (w 0x2bec5b6405396da 0x20c3a8805311a6 0x20e06e889280a7 0x28b62178aa70e3d)) (q (w 0x28b449d8aa70e25 0x15e40298a2d9b32 0x2db651d86a695f7 0x15e45eb4dc38e76) (w 0x14c57d8d990866 0x1eec130880095f7 0x371e4528b189b8b 0x70a5ebcbd70865))) (q (q (w 0xfbc1b68a7310c6 0x15c42ba83c1086e 0xf4426687608387 0x70e3a787590386) (w 0x6043b089331161 0xb2c6bb8953172a 0x222c0e18293059a 0x166c2ce8875118a)) (q (w 0x48c06e8843013e 0x1cc438a842f10f2 0x36e43a888d3130a 0x70e0298afb1b32) (w 0x1a9c21bc0d11125 0xa9c0b985a6899b 0xb7416f81cd0546 0x18a2d3c5bb0bce)))) (q (q (q (w 0x5f40f845e79982 0x62e0c5856c90c7 0x371c08c82791a8d 0x29ce2f381c284f3) (w 0x151a57dc17909b5 0x93c30880bb15d2 0x15e45394ae984a2 0x166c14986629a8f)) (q (w 0x1d6409188470df6 0x21e406e88d3130a 0x7f40298731085e 0x234c6a3875f15d2) (w 0x1d420e1c1c314e6 0x1cda0e1c1c31a8e 0x36b438d46638862 0x2dca37dc5790862))) (q (q (w 0x303c0bd83bf005a 0x31c442b854504a6 0x18c1eb86fb0152 0x336c11189408df7) (w 0x15e4218871b0f32 0x211c56f859e8447 0x1bec11180a919b6 0x70c02980630cc6)) (q (w 0x14c218875080a7 0x22dc09940538386 0x70e10a8c971ad6 0x88e3ce809f0e3d) (w 0x8ac13781731129 0xa4c14685910302 0x173c3fb826f8af2 0x274361871701ae)))))) (q (q (q (q (q (w 0xa740658579013e 0x88c08c852f0af2 0x21e605a8dc70236 0xa340c0826f1045) (w 0x173c065852f0af2 0x464111809d01ae 0x46c04f87170d86 0x2aa2137c0b51b8e)) (q (w 0x1c9413782b70e0e 0x371c08d8223013e 0x90c44a426f90f2 0x15e414685910302) (w 0xafc6b487ac8487 0x36a433582430526 0x15e443c826f0e3a 0x371c08c811b0196))) (q (q (w 0x15e4660424380c6 0x10bc031824304df 0x1c7c1118dc48487 0x36a445045918af2) (w 0x173e2bc86610ada 0x1cb2335c5791b59 0x19ac39086c30316 0x173c07c82730af2)) (q (w 0x90c031826f0b22 0x1c3c146418b885e 0x1fc42cf82931106 0x15e438d809f14ea) (w 0x173e13780628487 0x10cc3c480eb0486 0x2cc2075c0630316 0x27c2f086a50fde)))) (q (q (q (w 0x62e2bc880105be 0x10542fa83c30871 0xa9c12e8585026a 0x200431382438546) (w 0x1c7c1118da90fe2 0x1ebc36c876f0d62 0x15e455342a38af2 0x1a940a785a68beb)) (q (w 0x17d42bc87210d86 0x3ac03180b50546 0x15e450c842f0a5e 0x1874121414f81d6) (w 0x27c3f787f11002 0x1e34356871b14ea 0x15e43c487670da2 0x1a942078dbe8487))) (q (q (w 0x25842c28d788547 0x1f2c37686bb054e 0x97412b87f10f06 0x15e40c5809f04c2) (w 0x1abc20789308317 0x1dac3cf86d50f56 0x164415185790316 0x15e4121842f029e)) (q (w 0x11c2075c5cf01d6 0x17b20a7c2f905e6 0xd5c550418b8422 0x297c08581070a8a) (w 0x165a121c087056e 0x35aa153c8b107b2 0xd5e10a8c970266 0x350a2c2cc8113c9))))) (q (q (q (q (w 0x1c078459181ce 0x28ec3574597800a 0x28ec36d45a78f3a 0x1b746dd45f58c4a) (w 0xa340da81068cd7 0xaec5e046ed8576 0x1c3e11a86dc8e0f 0x1e0e002800701ed)) (q (w 0x31fc0078cf10bf1 0x1c4a3e5c0090026 0x15e4516480181ba 0x3ac6cc857917ae) (w 0x208e552830e81d7 0xfc4e248799542 0x3ae2e780ea912b 0x173e26e886309b1))) (q (q (w 0x15ac24886dd13c9 0x934063486391f6 0x147c187856b13ca 0x15ae47d8aa10a8a) (w 0xb36166842316dd 0x151c2a2886315dd 0x218e47d8aa10b82 0x151c458817b182d)) (q (w 0x286636e8cb69263 0x1d22516c13118f1 0x297e3a5873b17b2 0x9e2539c9350fbd) (w 0x32c41842798af2 0x22942f485bd0232 0x18c2bc8b190ada 0x2aa624284de9063)))) (q (q (q (w 0x1bee21686fb0f75 0x2c6445288470cc5 0x1bee07588310df6 0x31c256fc0a916a1) (w 0x9e45194aef841a 0x15e439d871f04c2 0x34b43894279885a 0x371c4234b518af2)) (q (w 0x9bc031827916a2 0x3ac41886fb00c6 0x22dc308812e81d7 0x234c49d426f8512) (w 0x9440508d6a84f3 0x274452086708df7 0x19345b281ce8ce3 0x20c62b685bd030e))) (q (q (w 0x15125a8c9730231 0xd1c2584b65994a 0x10c41668197098a 0x2a7c2864b6f885a) (w 0x159c2548c48953f 0x2d745c94b738aca 0x2f0615b86d696bb 0x1e625ebc1b91809)) (q (w 0x1892607c71b04c2 0x312600780090026 0x2261ec80890185 0x186a65bc4bf06b9) (w 0x350e00780090026 0x351e3f0840d0f69 0x6fe16881bf0211 0x13fc28a8b550fd5))))))) (q (q (q (q (q (q (w 0x35a655088790a8a 0x312a6d4c1b918b5 0x13e26d6c4af0366 0x13da132c4f704ca) (w 0xbd45724db99612 0x35626ddc2f90022 0xd3c2b44dbf8a2e 0x37166d6805f095a)) (q (w 0xd7254fc481153d 0x2aea6e3caa10992 0x21743544dc9891a 0x1024207856710bb) (w 0x2a6443c4dcd8a96 0x27fe26189fe90f3 0xd42ff4dcf861e 0xf444cf83ef0786))) (q (q (w 0x20f430a85c306da 0xf040614dd1881a 0xd9403980790756 0x1ce1cf84fd1ad6) (w 0x1c526e9c5bb0399 0x10c43a98dd30dd6 0x1c543ad81510ea2 0x2e526eac0eb0dee)) (q (w 0x1a42e08ab90362 0x1d644a18a991542 0x3ac3a84dd78e9e 0x2c2428682d89bb3) (w 0x230427b86cf00fe 0x2a9c3a942d98a26 0x3ac6ec84310e2a 0x37760fe824a9bb7)))) (q (q (q (w 0xa226efc5170a85 0x2eb45ca4de19bba 0x37961b284069bc7 0x2e8a6f3c60b0965) (w 0x3f41e84ba38296 0x2a7c1eb850c81fb 0x37a62408aba953f 0x11cc6ca817917d5)) (q (w 0x112a5f5c48119e2 0x1d7c6f48beb152a 0x37546ed898511a6 0x2a56075874f0eb2) (w 0x150c4f2848d1721 0x21141e84beb849e 0x7f45f58763078a 0xdb42d784ef09fe))) (q (q (w 0x19cc483888b087a 0x61c4f348458eb6 0x2fae0fe82150e62 0x2fac27e83791ad5) (w 0x1d4c3aa88450ec2 0x19146ec8431085e 0x3ac37b8a950eba 0x36b41fb8568908b)) (q (w 0x102c2ff43f7895a 0x37561b683ef07e6 0xccc6ea803115c9 0x126c13980dd07e6) (w 0xc244ff4dd586da 0x218e5d688630606 0x94c04488790529 0x295c04786a904a2))))) (q (q (q (q (w 0x1d6443187651ba2 0x1cc41b6849b0e9e 0x112419488c51baa 0x1d4c21787550ec2) (w 0xf42044c7570862 0x2243b183c5029a 0x19d433988831116 0x10bc3aa86f70ec2)) (q (w 0x275a044c4310ea6 0x23c1ab811d0196 0x1cc410a825111fa 0x1d5441e88a51276) (w 0x3764218842f0112 0x14c0758a95108a 0x476672859e8113 0xa0a1abc0cf0232))) (q (q (w 0x173a3abc4ef1212 0x173e4f2813d1b2a 0x1942422c18713f9 0x5341b684ef0b46) (w 0xdb427786510b7a 0x1d4c37b875b087a 0x10bc3aa805315be 0x1d7c6ec85cf03fa)) (q (w 0x2a54044898511a6 0x53607587590e9e 0x22c428982171b71 0x1d74322814d0ec2) (w 0x173c217805315be 0x2614469875f1bb2 0x1d643a78a950112 0x614167414d81d6)))) (q (q (q (w 0x296c57c8c9f1b46 0x2f0c4588215041a 0x12f42248b7713f6 0x37642e7814d1bae) (w 0x2244c288d30ebe 0x2a54075874f0eb2 0x53620786a88113 0x143423883c10d69)) (q (w 0x28c412942cf8902 0x294461a45a388f2 0x14842e08bc90782 0x28ec35445cf8286) (w 0x15ac2e78b95059a 0x19cc44582cf0b46 0x1d84225836d13da 0xb3e3a78adf0ea6))) (q (q (w 0x2e54166898d0d51 0xecc244808f1402 0xb641e08aa11582 0x2b7c16788b11576) (w 0xb3e3aa87590e9e 0x324c36681951729 0x37439888fd0486 0x295c1f786a90196)) (q (w 0xdb44f68329118a 0x1d3c3ac87610896 0x1cc20cac7531a76 0x1d4c37d82150106) (w 0x90e2178755081a 0x224c39880cb180d 0x1d546ac84f30106 0x654121875f085e)))))) (q (q (q (q (q (w 0x1d4c1678765081a 0x14c54a808915be 0x376421787550dee 0x371c2a3405381d6) (w 0x1d644c2875f0902 0x348c2a341958e9e 0x14c3af82438902 0x3ac3a78759032a)) (q (w 0x37344cd40538112 0x7f429b884509fe 0x23c238825108f6 0x112c1d483d10622) (w 0x205c32c83c50ec2 0xca443a86731116 0x225c4b741958eba 0xd9427d851b039e))) (q (q (w 0x52c0ae83ab0d9a 0x944127808f0142 0xf143ac819517d6 0x15b42de86731116) (w 0x1d920cacd3b0eba 0x1d4c1e281950cc2 0x65621787550862 0xb3e06d833507e5)) (q (w 0x2a5437b81951bb1 0x14c3b188d30112 0x85c098419581d6 0xfde1fb8dc485b3) (w 0x16041f98037039d 0x13bc21f862b01ae 0x23c04c825103fa 0xea41e8814b003e)))) (q (q (q (w 0x241c46285bd0b46 0x19cc194856d1116 0x1d34365836d08ba 0x10c43a9849b0dee) (w 0x13ba00fc42f0eaa 0x222c48383d11482 0x7c21d867306da 0x1d8c2188753078a)) (q (w 0x234c21787550ec2 0x2a5404481951bb2 0x206a00fc0eb00a6 0x3741a189cd0302) (w 0x85410b87310d9a 0x10c469d86fb03fa 0x7c222842f0eaa 0x14c46981951bb2))) (q (q (w 0x7e0758a950112 0x2402029c4e10f29 0x35e0be80898362 0x2db2075c1ef0f29) (w 0x21120caca251a56 0x2e141f18cd10406 0x37c3ee443f832a 0x37e3a3872b0faa)) (q (w 0x15ae174811f18d1 0x3ac21f82c71965 0x21d406f81950ad6 0x37e2b685bd0652) (w 0x72c0c08ae314e1 0x16f44ec80df032b 0x7c029856d1056 0x34ac5c240df80c6))))) (q (q (q (q (w 0x30aa21fc2e50586 0x6c4557456b82a2 0xb1c075843e8b03 0x15b42de82e505d2) (w 0x168e53a8a52887f 0x10b42e7cced0e75 0x10fc08f89d300ca 0x20ac0ca856d1056)) (q (w 0x18c00f856d0b7a 0x14c3cc40df81be 0x37c00f8575087f 0x149e163852681bf) (w 0x1aca315cb7d0e35 0x193414982a11362 0x1f443ea87d90406 0x18ae31587410e4a))) (q (q (w 0x1ed42168aa70f49 0x8d42f6436786ce 0xf642fd8ab50286 0xd9a35ac5470a86) (w 0x19cc31781511856 0x11ec3cb87910e36 0x1ad603186670d6a 0x17b21b3c3670e4d)) (q (w 0x155c0fe82931166 0x1a94280841709d6 0x10f45be872d0e5e 0x241c40b86650d6a) (w 0x18ac33383670ce6 0x1e44031801f01be 0x1cac5be87d486cf 0x1e6a1b3c06306ce)))) (q (q (q (w 0x37c1b3862b8ae2 0xd9e423874281bf 0x19235ac56d1056 0x1ad43da842d154e) (w 0xb2417246b58e4e 0x16f442487368fa3 0x1ad603186b50ada 0x15b42de882b0329)) (q (w 0x65635a8063003e 0x10ca3eac181155d 0x7c35a866718d2 0x332c66e47dd87ce) (w 0xf1415782b10f32 0x105c07a899b05ca 0x336c3cd86ad0f12 0x6543ee801f0cce))) (q (q (w 0x1f7a0cac0df0d6a 0x1ad63f087db09c2 0x1e1c6008a9f0fcd 0x6542ba843f0ae2) (w 0x37e00f844b01be 0xf6c132813f0929 0x138445885131576 0x20ac4238736832b)) (q (w 0x1923eec56d087f 0x20ac2e7842d0b46 0x1f744c485a38ada 0x292c35d4845803e) (w 0x73c2dd88a51312 0x5443a487df126a 0x2114476857511ae 0x18c00f8645032a)))))))) (q (q (q (q (q (q (q (w 0x7b463f419581be 0xb941618264839f 0xb1c1618c7e90c7 0x15b421f85a290f3) (w 0xba40f78878887f 0x47c21f45a385ca 0xb9424488789213 0x5e4239496f9576)) (q (w 0x2766174817d13a7 0x27b616382c318ad 0x218a4fec4e105ca 0x27644fe88f70a26) (w 0x168c4b788f690c7 0x15d43cc486390c6 0x50c1618bc892df 0x24d40678b5093fb))) (q (q (w 0x14c03187490d76 0x15d435a8863023e 0x37c00f8195108a 0x1b742f641958a96) (w 0x62c422c1ef03da 0x22bc5f4886383da 0x25c5e44935856a 0x25e2898bc3054e)) (q (w 0x65406f89350f29 0x1b746b54195803e 0x145c11884f893ff 0x307c5be87ca9463) (w 0x7b40f780631462 0x19146df8c7e8f97 0xb940f781ed0f96 0x2e123e5c8fb05d2)))) (q (q (q (w 0x13e248bcc29122e 0x3342518c2310472 0xa4c3228a31122e 0x115c36e8c28922f) (w 0x30a520ca971462 0x10fa061c3bb0762 0x245c5208c7f144a 0xb9417481b903de)) (q (w 0x37c3e5819500c6 0x1204322443f803e 0xb8416984df1462 0x245e59885ce8f97) (w 0x18ac00f8909087d 0x1f9a21fc795032a 0x61c3ed4a418ae2 0x211c3a54a518e8a))) (q (q (w 0xc2c22b89d494a7 0x218a54fc845152b 0x3374431c147055e 0x7c52782e903de) (w 0x2ad636e8cd8954f 0x218e157886305c5 0x2b06335842d0dad 0x2b7e61f8bf115ae)) (q (w 0x19943cd86c10ab1 0x1e24216895b102e 0x121424782e30526 0x300461f84df156a) (w 0x13745718d188ab3 0x30042ac856d1056 0x156607a811f15be 0x218c2ac82e1153d))))) (q (q (q (q (w 0x65406f801f154e 0xefa06fc795087e 0x33c37a41958782 0x5240098a18887f) (w 0x18c41887368ab3 0x1d241ab86ba8d83 0x13843c985e70aea 0x7c03180df1312)) (q (w 0xa4c36048318f2a 0x7c06f82e30f26 0x7f44cb827c8d83 0x1af45748187019e) (w 0x15c460086b50e96 0x47c14986c10aea 0x20c403182e905c6 0x8da360c01f01be))) (q (q (w 0x18c17085b91a82 0x7b44188a950ab2 0x7c06f86c103de 0x33c0fe8962846f) (w 0x1af457481871092 0x15c460086b50e96 0x8dc17285e70aea 0x7bc54a8559144a)) (q (w 0x37c03186c103da 0x2d9a11bc831003e 0x220c2cd8875030e 0x8dc3ca46c18b3e) (w 0x211410485ec846f 0xad45f488af03da 0x94c05487889063 0x137c157855902f6)))) (q (q (q (w 0xba456b82e301ea 0x31ac2ac4863952a 0x218c0f681ef1902 0x7c06f8831152a) (w 0x36b206fc795046e 0x168c1fb423788b2 0x2a5c2fc45a3897a 0x2df40048013001e)) (q (w 0x36b42b8845909ae 0x289458d8c7f0de2 0x20c60f781b900c6 0x2df43cb8c4d0f21) (w 0x1ab407d85710406 0x18c39b871b0f36 0xba40f782e51062 0x1e5400f80df0b46))) (q (q (w 0x314c22c890081f7 0x11222d1cc7f1b5a 0x31fc20d851b12ae 0x7b42b485651063) (w 0x36ec03482e103de 0x218e25e83f708aa 0x31a42ba88470e91 0x72c2dd88a50b9e)) (q (w 0x109c1a784b10302 0x15a42b28c7f0a4a 0x1a417081ef03da 0x12f41fb88630866) (w 0x3ea2e7c06309c2 0x173c315801f1212 0x7c07d811f01be 0x47c17340fb8f2a)))))) (q (q (q (q (q (w 0x25d43cd45cf8566 0x256c26e84b7102e 0x37041498d271802 0x173c17182af1582) (w 0x30fc56b82e901ea 0x28c14545cf80d2 0x8d45f084810916 0x229c42b83d7055e)) (q (w 0x23ec33384330cd6 0x1bc426b86808147 0xa4c1578ac91892 0x7b427088fb0cce) (w 0x3d43c4468183de 0x28c216868105ca 0x173c0f781ed09c2 0x189c4b784388147))) (q (q (w 0x319c06283c1165a 0x60414589c701e2 0x26dc5f0823b046a 0x15944578ac90812) (w 0x7b415a84bd0ad2 0x28c33385cf03de 0x7c06f806301f6 0x31fc61c866a8d03)) (q (w 0x29d4409863e90c7 0x2c9c431842d0dae 0xdd2484cc01055e 0x22b400085010c06) (w 0x10e41c185ff035e 0x228c30e89bb07de 0x3442cd87ef118a 0x1e6c3568cdb1662)))) (q (q (q (w 0x256c3b3878d0f32 0x3d46938c010866 0x28c340890905ca 0x7bc0f6849b0cce) (w 0x7c06f80fb0b9e 0x2c5461c89008003 0x43ca40a398fe 0x30fc51c85588003)) (q (w 0x31fc11b86dc81f7 0x3ee11880fb0372 0x8de1288d41049d 0x37c000806301f6) (w 0x1844050812c81f7 0x2d021bac251049e 0x1e521c1c25319d2 0x1c3c2b240fb81f6))) (q (q (w 0x1ab22e7c4bd0692 0x7342dd88a5122e 0x10cc05482530296 0x407d89b100c6) (w 0x115441845bb803e 0x12f41fb85690aca 0xfde17181ed1b76 0x17fe000823700c5)) (q (w 0x135c2a38c010ad9 0x220c0e5818106fe 0x2ec08d859f1056 0xe0e1298383011e) (w 0x151455084490be1 0x357c39c45f19ab2 0x8d410685f08c07 0x180a2f8c8fb0dba))))) (q (q (q (q (w 0x229431181190c7e 0x52c2f88c011ba6 0x7b41fb85ff0706 0xb9417189b11b76) (w 0x7c06f800101f6 0x1e542dd842d00c6 0x12bc14289e481f7 0x115c22c842d13e6)) (q (w 0x31fc0a48863060e 0xc1e15782b10ab2 0x218c0cb8c8b0309 0xe0e2198c710412) (w 0x23c0a5858b11d1 0x9441278611116e 0x1b5c45780f487ef 0x6122ddc2091902))) (q (q (w 0xfdc2dd8a8b080a 0xb941718383085a 0x3ec47e8667060e 0x3ee00f800101be) (w 0xc1e08f80eb05d1 0xd1617a8345026d 0xc1c16980690f29 0x4fc09e801f01be)) (q (w 0x7c07d80eb01f6 0x3ae07582e2860f 0xc1e00f80fb060e 0xb8c14284df18a5) (w 0x5e40bd844917d2 0x31c41298a6f042a 0x1ea21c1c13d0152 0x3bc3d589d71986)))) (q (q (q (w 0x1eb44338dc1082e 0x7bc17480f50d5e 0x10cc33388fd10f6 0xfde15a82930706) (w 0x6841bf83590095 0xfdc543813701de 0x10cc1a2813d056a 0x3ac43d88fd0706)) (q (w 0x407d805d060e 0x10fa000c01f01be 0x27b40c38c490aea 0x13845c28cd10692) (w 0xa4c16382c30592 0xdb421e87568097 0x1fac0c380cf0406 0x1f8435e87bd0fb2))) (q (q (w 0x266c2b8874b0e5e 0x1f2c6ac85450782 0x18c54d82d30472 0x47c4ad843100ca) (w 0x37e000842f003e 0x27c075c0cf1aed 0x1f8435e80fb830e 0x1ed2183c74b0e5e)) (q (w 0x301406f434586ce 0x18c025801f05d2 0x37e00f8001085e 0x170c06e80730f71) (w 0x20f437a81fd0406 0x27c2b881870c9a 0x1bc45c28cd118fe 0x1ce1498a251636))))))) (q (q (q (q (q (q (w 0x15c411c866d1535 0x1cc4ad830705a6 0x18c025829300ca 0xb840008431085e) (w 0x12e00f80df0372 0xb0c16483491a85 0x35cc6da40df858e 0x36d2183c0df1482)) (q (w 0xc1c17081b900e6 0x10c403280df1482 0x7c031804b085e 0x2dc4359404b8002) (w 0xd9c5dc8d11081e 0x146c2258ce3152e 0x15a42b384b709ae 0xf144cd840919f6))) (q (q (w 0x19d4452863d0caa 0x10c40328063107a 0x1eea039c42f0692 0x15d43a487df1a1e) (w 0xb8c0f6898900e6 0x1384025842f00c6 0x19da039c001003e 0x370c04183078446)) (q (w 0x1ef21acc42f0862 0x15c435a874b1a1e 0x256c1ac83678aea 0x10bc21880651362) (w 0x400f806300e6 0x10bc6da404b8096 0x34143db40738002 0x10bc031874514a2)))) (q (q (q (w 0x36b2025c04b0002 0x1046b2437f90f2 0x146c21384490676 0x7b46258ac9144a) (w 0xe6422d806910aa 0x12f41bf85690aca 0x367c36d4041885e 0x3c00480130cca)) (q (w 0x15c422c84b7102e 0xb1463f86f11b5a 0x35a21bfc293144a 0xe0e48f81811aca) (w 0x33c53a859b1aee 0x1cbc35e87bd013e 0x15c4600874b0f9e 0x1941bf895b06b2))) (q (q (w 0x10bc1498dbb0862 0x7c000804b0082 0xdfc4d8801e86ff 0x34141c1859a86ff) (w 0x1cbc35e87bd1352 0x15c4600874b0f9e 0x256c218806506b2 0x1046dd8063085e)) (q (w 0xdfc000801f0096 0x7c21780de8083 0x1c4206fc0410002 0x262400f437f885e) (w 0x159419d89448707 0x7d40de81850ad2 0xe0c1fbc42f05c6 0x7c000804b01be))))) (q (q (q (q (w 0xb142d140df8082 0x297c49483068707 0xe0c4d84307907a 0x104025801f144a) (w 0x88c4dc404b81be 0x36d21c1c73b0d62 0x12c202c42f1482 0x106000804101be)) (q (w 0x19542b383c50701 0x7b442285ed046a 0x22bc41e82e3114a 0x224a025c4e1056a) (w 0x1024145837f0196 0x12c63788710b9e 0x427082b5085e 0x12e00f80410cce))) (q (q (w 0x37e0208935003d 0x21c42b2851b1591 0xdb43f480df097a 0x26a42cd88c507de) (w 0x1aec3dd80d1081e 0x10bc025857511ae 0x138415a88af0002 0x12e00f80410cce)) (q (w 0x1e743d585751475 0x10bc02580df8d5e 0x199c000843109c2 0x1602025c01f0082) (w 0x25c17181f50d46 0x23dc0394097856a 0x7c0208667012e 0x146c5e440738096)))) (q (q (q (w 0x199c1fb40978286 0x40258073056a 0x28ea025c041003e 0x1abc3d6879d0ae2) (w 0x3d43d3407381ea 0x2f1c527866a86ff 0x10fc07a85a6887f 0x4217843111f6)) (q (w 0x160600f80410096 0x10bc2d3804b1535 0x16042d1c0010862 0x160600f80410cce) (w 0x1f3c3d68613087d 0x199c2c085711802 0x7c000842f0862 0x1022c0c04b0082))) (q (q (w 0x19aa2d3c01f0cce 0x2f1c17482e50372 0x29042d145bb91f6 0x12c2c0837f0b76) (w 0x7c21780410b4e 0xb92020c0010862 0xa4c442404b8562 0xdb43f182a710b2)) (q (w 0x21d44628d8d06ca 0x367435b88430b36 0x13843a287290f6e 0x19400f8989085e) (w 0xa8a2c0c0010862 0x20f4452838314ea 0xa8e2188065085e 0x1d2435d80fb0fbd)))))) (q (q (q (q (q (w 0x1a4151857511ae 0x18c0f782e30526 0x19400f80411312 0x3ee2c080010862) (w 0x160407d88f70545 0x3ee000801f1312 0x1edc3f1809f01f9 0xf043d3842f0e52)) (q (w 0x10bc21882a70a8e 0xab207ec2b51312 0xa8e3db87a711ee 0x2fa40f7817d01fa) (w 0x2624217843101f6 0x3ee000801f0082 0xb8c08f807305a5 0x4f409f81ef05d2))) (q (q (w 0x1f9c23387b680e7 0x5f42a184ff1482 0x26c417480fd8526 0xb92156c42f023e) (w 0xd6407a82e901fa 0x1cc156895b1482 0x1cc3d38431085e 0x19207ec431085e)) (q (w 0x10145208667060e 0x10bc218807301fa 0x3ec00f80410002 0xb1c16185588083) (w 0x3ee2f3804080e7 0xdb40a58c510fd1 0x231444183ef039a 0x103c08c859b0b3e)))) (q (q (q (w 0x15d435d87bb01a2 0x156403184e101f6 0xd2403982e303da 0x4217801f1312) (w 0x262427080df0082 0x4218801f085e 0xa2c45b80f081bf 0xab604184cc81fb)) (q (w 0x36ac3a281fd15ed 0x1f6c1538d0f0fc6 0x330447b87b70d6e 0xd24039856509fe) (w 0xfdc0d880631312 0x37c17181f5037a 0x10bc4c4834900e6 0x1e9c00f80410002))) (q (q (w 0x1ce000843101be 0xab445288471771 0x33c33840df907a 0x262406f873b0d62) (w 0xb8c1498be9085e 0x9fc0bd84f0855b 0x166c3ef88751776 0x1d2406888470d82)) (q (w 0xc1e2ba86bb0f76 0xab439c86030ce1 0x2fa41718293060e 0x10c40f784e100c6) (w 0x1044c48001085e 0x1eda156c01f00e6 0x2ec12940df81be 0xb940be81790a8e))))) (q (q (q (q (w 0x262406f82b517d2 0x37e21780de860f 0x5d412980cb0aa5 0x2fa42fa81c302f2) (w 0xc1c06f88fd056a 0x4f409f842f0862 0x104039898910f6 0x37e00082ad003e)) (q (w 0x6040fe827d0e89 0x24cc42c8293056a 0xdb43f182a71162 0x21d446283ef06ca) (w 0x1adc6ce8b310b36 0x37c47b883b0f6e 0x7c4c48073085e 0xab43d382ad0002))) (q (q (w 0x10fa039c0010862 0x2a3c4bb40df81ea 0x150c12985fb0176 0x4fc0be81790a8e) (w 0x37041bf40f5827a 0x3d417182e905a6 0x156207ac13d027e 0x26c417482c503de)) (q (w 0xb8a0baca25023e 0x286414981c383da 0x7f410b820d04fe 0x90c1b689e50fd6) (w 0x21d446287e107de 0x2cc43a5859b023a 0x3d435e80df01a2 0x1ef43d6817512b6)))) (q (q (q (w 0x30045208b570f0e 0x10c407d85750ae2 0x7c0208001085e 0x159a000c06300e6) (w 0x2b144e4401f850e 0xf1c04983e88083 0x4c63f89fe80e7 0x3c00486da81bf)) (q (w 0x2aec60b40f58026 0x328a07dc15d0912 0x12f4580411d856a 0x90e3e28d4282eb) (w 0x1e62153c14b1675 0x3d2156c68b079a 0xf343a440f58f62 0xd6607f8568860f))) (q (q (w 0x2bda1bfc2ad0871 0x6dc53443839202 0x10c436b43e9939a 0x198c39c43f799ba) (w 0x1a7c1e687ec880b 0x133621882ac887f 0x1e22183c3070d09 0x10b45db44f199b6)) (q (w 0x354c3d645539812 0x1e6a2c0c95b085a 0x168e21c859f881a 0x27c4106844513c9) (w 0xdfc206843e8b4f 0x1a7c1e387ac86ff 0xdfe1bf85a28b77 0x5e40be8a8f0cb5))))))))) (q (q (q (q (q (q (q (q (w 0x1fe421c45a3827e 0x17c668c84dc8b9f 0x19822fac4310ea5 0xe6c04545ff878e) (w 0x1b721cdc107021a 0x1b74460461396ae 0x2b0c24883de8c7f 0x149a326cabb1162)) (q (w 0x12f462545278286 0xf4444687fa8cab 0x1a0615981208cc7 0x1ace17182c50241) (w 0xb1417181bb021d 0x1ef45db825a8d83 0x294c3de425b86fe 0x1d2c06e87bc8deb))) (q (q (w 0x2ac05681328e23 0x1d2c0c387e08eaf 0x23ec5af8584830f 0x1f2e1048c6a8b0b) (w 0x24e23e7c45708e1 0xb1c0e147e1827e 0x5240048c828387 0x181c5e447f9801e)) (q (w 0x20c62898b908c0f 0xb8a41dc2c90241 0x211612789e502f2 0x1cea431c2350441) (w 0x5e464048719772 0x22bc5f4825104a6 0x7bc5544885856a 0x224e0098c78911b)))) (q (q (q (w 0x1cea0fac1bd03e9 0x264a47ec6a701a2 0x30f460b49098142 0x321c5ba491793ca) (w 0x28e2494c7e30fb6 0x1fec358493383da 0xf041c049359372 0x25160d08a2c8703)) (q (w 0xb942a380bb1109 0xd0c5164963856a 0xf1c3d3497585ea 0xf1c39c49778d32) (w 0xf1c35749938d0a 0xb143f949978cf6 0x26ee1a78c268fe7 0x102383c0e70e0d))) (q (q (w 0x138429340418912 0x271e03b8c668a4f 0x2dba4e6c13f1995 0x13843f049d78e0e) (w 0x27ce0a28b208fc3 0x722228c4510975 0x15c423341c9828a 0x12ee294828c88cf)) (q (w 0xa52294c8fb17bd 0x15c46d8429591f6 0x24c609f893093ff 0x3ea4a0c5771281) (w 0x30fc07040fb827e 0x4ae2b8812a81c3 0x1f4a4a2ca871289 0x2402494c7e51252))))) (q (q (q (q (w 0x1b741c14a19836e 0x28e60698abc8707 0x294e16186a305c5 0x28da52fc1b10349) (w 0x13da51bc8c5123e 0xabc62b4a6985ee 0x3c4494a958562 0x168c0a486130012)) (q (w 0x6e447d852f055e 0x20f44528cec8b47 0x224e6ab876a8c27 0x4c254dc1c118a5) (w 0xf1439c4a9f8426 0x6745438b8c8e73 0xe0018204954f 0x9d2102c0cf131d))) (q (q (w 0x137213ac16311ce 0x7ac1744497892e 0x1eb2562c063157b 0xb1444c4adf878a) (w 0x2ba60b18c309133 0x8623180210629 0x1eda18ac1e70485 0x288c38142018402)) (q (w 0x17462e8860f04fe 0xb8a2d5c13f0b55 0x261a381c2c503c6 0x2cc435349878542) (w 0x31c40904b1b8e76 0x2c9e660870a9643 0x1182596cbe503b5 0x1ce43a443a5874a)))) (q (q (q (w 0x2d9e20787ba9677 0xb925b6c14b1855 0x84c65c4b6f856a 0x5403a8c1c96e3) (w 0x7441444bbb8162 0x32045f0c24f17bf 0x2fae0aa8c1497cb 0x2a3a603c2171971)) (q (w 0x3bc4c58c1d82aa 0x20dc14882b9057a 0x4ba4c5c2150336 0x307e146828b0426) (w 0x1eda234c0a908d1 0x67c69b4c27908e 0x6741098290986b 0x5360a687549873))) (q (q (w 0x309a61ec2bf183d 0x3412613c83d114a 0x48c0604c4994e6 0x10861b684208183) (w 0xc3a626c1250215 0x7a45f549ab9356 0x319e20686f497d7 0x31a60f4815503b5)) (q (w 0x2a4e40b85e11525 0x19564a181b30ca9 0x31da384c709183d 0x882635c30f03d2) (w 0xcac0624c79918e 0x30860928c209907 0x1092643c07b1921 0xa6c0954c918856)))))) (q (q (q (q (q (w 0x28a413f4c9390ea 0x8c3344ca38bb2 0x27d60b389f49967 0x58465cc0570cd1) (w 0x33460cd82909997 0x85c66cc37b09f9 0x275422b867899b7 0xcb619683268cf3)) (q (w 0x209a31ac7cf0c69 0x24023e7c2fd05e6 0xd542564ce383da 0x5e45f84ce5869e) (w 0x33a6678848108e6 0x2d0a67dc19b1615 0x343e17c82f7002a 0x1c52688c4bd00bd))) (q (q (w 0x16c33446498c92 0x349e06e83ee9a47 0x1a3a4cac7fb132a 0x30da69bc71f16f6) (w 0xc142124c3788aa 0x145c4fc4d418606 0x324c2f1892e9a87 0x2cd445185328bc7)) (q (w 0x3242299c3291336 0x24be505844506aa 0xd94370c6e11a4d 0xd3c0c286e29923) (w 0x7b45638c7e9927 0xd5437184ad03de 0x355e1cc85449aa7 0x35bc3c54d5f884a)))) (q (q (q (w 0x27ac2ab4d698f36 0x4ae43a812a9adf 0x31fa0fcc1f905d1 0x47c5128899181a) (w 0x176430a8d8c9ae7 0x1c7a6bbc28106ca 0x16a416f4d959b0e 0x2ede5db899a9b3b)) (q (w 0x11540a08457152d 0x368e2ad84d89b3f 0x115c47783b908e1 0x29ac2134dab88aa) (w 0x282e505844506aa 0x25aa57ac30315e9 0x146c63f4db1897a 0x9e613c878a9b6b))) (q (q (w 0x1d7a6dcc4810f29 0x122c3ca4dc38af2 0x35a445882789b8b 0x371e47b861284f3) (w 0x7b46e6c57518ad 0x2444204dd183de 0x375647b86769ba7 0x9cc539c57514e5)) (q (w 0x37662ba87ba9baf 0x36c2309c96f0c25 0xb2445f4a0b9416 0x35a413c86131b63) (w 0x2c042ad84fa9bb7 0xa4057816900ee 0x120c18e83bf08ee 0x29941df4de98002))))) (q (q (q (q (w 0x2d0c27e855b00ee 0x296c6f4864509ee 0x10246ed8c9111de 0x9cc30982791ad2) (w 0x173a532c78b12de 0x18744d88c9191ee 0x299447b82c9102e 0x35a413c86130812)) (q (w 0x7bc0f68db494cb 0x12f4034805f0aca 0x324640f8c909b6b 0x36d44d888f70812) (w 0x29946b484230592 0x1912309c2790c26 0x1b8c213842b15d2 0x25bc6604a6583d6))) (q (q (w 0x29961398a6500c6 0x1eec574c5751981 0xd245058a649bb7 0x184c6e38af51ad2) (w 0x36c42f34a0b84f2 0x35a413c8a0b0c26 0x29946eb8d0494cb 0x9e45058db100c6)) (q (w 0x108c6da4a659ad2 0x29946ed4d058592 0x35a46d880631a0a 0x1e54505861304f2) (w 0xe0413ccd691162 0x370c21c438192de 0x369c51183ee8c27 0x183c313858f01ba)))) (q (q (q (w 0xd743094a0b8c3a 0xec427b8a0b0c8a 0xa4c21383550782 0xe04289839316a6) (w 0x282e2048d6904f2 0x19122e8c0d30ba1 0x14c5054a23853e 0x282e3c583811ad2)) (q (w 0x35a450588fb14b5 0x282e13c838107a6 0x31fc11883b109f5 0x215424684ad1206) (w 0x22e435448558a26 0x2154309861d0ba2 0x14c14985130782 0x2d4c1aa834f0f16))) (q (q (w 0x144c1c98409084e 0x282c13c83811ad2 0xb2445c875880a7 0x14c52d88af0526) (w 0x9e41e0838107a6 0x14e3b484091ad2 0x2b2a13ccb8b0f35 0x1a7435d872d01a2)) (q (w 0x1ef42b987548703 0x15ce52b86ac87a7 0xf94212830b144d 0x1b722e8cd410726) (w 0xa34309c211031e 0x1cdc07f81050332 0x41667984d3090a 0x289a21aca7f0869))))))) (q (q (q (q (q (q (w 0x14c39b44d39a52 0x1e646c3871a90ab 0xa2a532c7511417 0x289a309c28d0c26) (w 0x31c41bf4acb99e6 0x299410a88170c3a 0x14c39b8acb130a 0x245642589149597)) (q (w 0x59e0b380ad12f1 0x2b3402280e3025d 0xf5c2e84b8b906e 0x36543dd44d389a6) (w 0x2e2c14985328ba3 0x1cec3dd85d102ce 0x1ef43aa83d3144e 0x14c2048acb0f62))) (q (q (w 0x350459543d38852 0x191421584250616 0x16c5a445d187a6 0x7940048013001e) (w 0x109418586e303d2 0x191421588551646 0x1a2a3d8c5d107a6 0x43a8871b17e6)) (q (w 0x942565c7b1144f 0x2ae456c43b38766 0x2b2c10a89910766 0x19142e887b110aa) (w 0x41444c43d387a6 0x285c6be888d156a 0x10ac1c984fb0c8a 0x1b8c212838f0732)))) (q (q (q (w 0x41602981eb187e 0x2d7c2f682111569 0x1746159888d1b56 0x2314441883307dd) (w 0x300403183290cea 0x19142158a0306ca 0x102442a82b30ba2 0x174621483d3020a)) (q (w 0x1ec638d8b7b0d15 0x14c39b86670c56 0x1612419c3d30852 0x1cdc159883313ba) (w 0x14c08285d109a6 0x4163c583d30852 0x25e21e9c0e30265 0x34c40ae84d38776))) (q (q (w 0xa960ac82a48ba3 0x20ce191816508f1 0x212c071812f0511 0xf4a21aca7f086a) (w 0x1c1c00743d381ce 0x1ca44278698942f 0x41608287949597 0x151256cc19b025d)) (q (w 0xd3c45e4d0589ea 0x55c6c24d6986aa 0x359c36e81e903b6 0x1d7c6c387289b4f) (w 0xacc5c64db18fca 0x8646d38db11706 0xe6469884fb0422 0x35a42128c37071e))))) (q (q (q (q (w 0x414214819d125e 0x19843974c3790aa 0x273c68082449b4f 0x2fba680c6730b12) (w 0x16a4680868313c6 0x1c54324895893c7 0x19cc2c489e30eb6 0xe3c1cc84fb03fa)) (q (w 0x18c0008b2b084a 0x30046a08c370812 0x25aa4acc105125e 0xb9407f828d0952) (w 0xacc59584250856 0x350442a842912b2 0x28724acc105125e 0x25643af8c01181e))) (q (q (w 0x10243338c9093c7 0x21544f189591802 0xc3421249598852 0x1d5c2cc430b8616) (w 0x34c24f1c4b10342 0x942595c38f0732 0x19bc6988bef8776 0x854082892f1656)) (q (w 0x215461b830b12b2 0x1f4c0a887288cdf 0x10941e78d5692b3 0x35a45134c378616) (w 0x19bc0298737186e 0xd3c6a94053820a 0x2a2c07f87f2944f 0x289e5138d5e8fe7)))) (q (q (q (w 0xd5456781ef1591 0x289c1e783b101c2 0x7e2070c30b0fe6 0x145c5f38c7f0332) (w 0x36dc4cd83c10a8a 0x30dc1aa834f095a 0x14c42a80e11482 0x24bc33784290812)) (q (w 0x31ec3714053820a 0x2dc44a240e19ad2 0xd3c07084b1192e 0x2154595842506aa) (w 0x14e0298105125e 0x2bda070cc151095 0x2992082c2b51042 0x7e60298855023a))) (q (q (w 0x2b02185c2b5117d 0x2fa4214c1e303ce 0x7e4000830b012e 0x299415a88af073e) (w 0x338a0fcc05310aa 0x29c41088be903de 0x7e417280ff0332 0x215453282b5115e)) (q (w 0x10a20fcc79500a6 0x67457b8b8d0422 0x33aa214c2b5115e 0x109a337c4f30952) (w 0x472371ca6b19ca 0x29941cf84290002 0x4760fc805310aa 0x2e3410881e70db9)))))) (q (q (q (q (q (w 0xad4457819d15ee 0xad40cc82e48853 0xcc40bd802e8333 0x156c27b83b10776) (w 0x29c402e866f00be 0x1b74172831f01fe 0x108c0cc82111096 0xad454088af14b6)) (q (w 0x7e408e89d70852 0x476029885514ca 0x1b720ccc3931aad 0xd7432288c11b92) (w 0x158415c82bd0f2a 0x215447d819916a6 0x666029811d0a26 0x21620fccc7f0c7d))) (q (q (w 0xa142a284298762 0x109c2b0834f0962 0x664507851316a6 0x14c08e851310aa) (w 0xf3c6e285408333 0x22bc52d85130846 0x215408e8199057e 0x1dcc41b411d80a6)) (q (w 0x336c4e0865f159a 0x225c60381388333 0x59c24289bd1582 0x8541cf89ab09b2) (w 0x209a2b0c3551656 0x262c4bc83bd0eae 0x157c2e8463f82c6 0x174610a88b7112e)))) (q (q (q (w 0x24542cc80ab01e1 0x59c31f89bd0ba2 0x109c1aa8af50692 0x19140cc41679656) (w 0x2bd4213856102ce 0x215459580530692 0x325c5c54167823a 0x21540b38199857e)) (q (w 0x278a0b3c11d00a6 0x1b8c2138355069e 0x664029811d1656 0x474029816710aa) (w 0x109e1f283be82cf 0x85469883b31161 0x4740b388550a26 0x23c0ca405380a6))) (q (q (w 0x14a08ec9cf103a 0x25743cc40538ed2 0x2ef4055812e82cf 0x334c64c40ab84aa) (w 0x4c401181e0832b 0x32a212ac213049a 0x32ac2d643b38046 0x1f8c27087ea8ac3)) (q (w 0x232c30b45d18ae2 0x197e17c8a688c7f 0x3252337c05d005d 0x5442e246e3805a) (w 0x1fce0f681c88ee7 0x5ba410c9cb075d 0x8d448b4855804a 0x232e286854513ca))))) (q (q (q (q (w 0x76c0ee80251b09 0x76c6c481dc922b 0x45c3fd8cfc925f 0x4c15789c6928b) (w 0x9441278c9b0162 0x2d7c3f088fb1902 0xa240c08b5092bb 0x1c7468587a292f3)) (q (w 0x26f660885449317 0xa1a4b9c9730235 0xe6c08681070476 0x740b98b44820f) (w 0x7340e580610066 0x20ac2de811b0232 0x147c4fc401d8456 0xd740de89ae8067))) (q (q (w 0xb7c00e82dc80c3 0x34622401d8bd2 0x8cc05e808a8bd3 0xec087810d072e) (w 0x39c006828d0516 0x2f62bb8a928077 0x1fa2086c36103bd 0x20b23f4c5750ba2)) (q (w 0xf443aa49cb82c2 0x278e02d894c93af 0x283e32180550261 0x4b2513c2131959) (w 0x94c12881610426 0x29a60b1847894cb 0x234a545c36d1339 0xeba549cdc31ab2)))) (q (q (q (w 0x1624445824b1746 0x72e0e58062875f 0x12345ca81e5122d 0x148426e835d09b2) (w 0x9641318450922f 0x245c6e142598d0e 0x234c4c285651786 0x2ff42248de284c7)) (q (w 0x15942908bc306ba 0x1d441b685f488a3 0x13ac327861507de 0x27cc14480cb03fa) (w 0x10f45ca87550362 0x2ddc3ad848d0836 0x1d6426e835d09b2 0x13fc5e187610e9e))) (q (q (w 0x15a420485650a42 0x370c13184510eba 0x18ea131c8d3130a 0x1d74398891304b2) (w 0x324c55780630002 0x2e540d581b103ca 0x2ddc3ad848d061e 0x1c5426e835d09b2)) (q (w 0x13fc290851f04c6 0x2f0c2b285690ec2 0x1d644c2854b11a6 0x9666e186cb0e9e) (w 0x54c1b883350ca5 0x118c6c683f1070a 0x17543188615120e 0x254c21e85d70bb2)))))))) (q (q (q (q (q (q (w 0x191451887610406 0x152c469852f0eba 0x1d6c149874d0d96 0xb2c35480d3044a) (w 0x35dc27d4153930a 0x12b425884490302 0x2be43aa80d302a6 0x151435484090836)) (q (w 0x8e416582310c8e 0x36a423d848d172a 0x234c1ae84d916ee 0x370c3a78759130a) (w 0x10ca069c2590526 0x9440ea83b7138a 0x1c542dc861113ca 0x151420d80d315f2))) (q (q (w 0x8e411886470e62 0x36a42468b950572 0x13741ae84d916ee 0x1d643a78dc304b2) (w 0x34e2bc898511a6 0x8120a9c48d0a85 0xdb46c686171056 0x1cc43b086a91b7a)) (q (w 0x159c5568ac30596 0x1d4c3438287061e 0xf3c550848b0c8a 0x34742a285431526) (w 0x1d3c264845911a6 0x26140698dc3097a 0x15e45ad42058af2 0x8146e48b9484b3)))) (q (q (q (w 0x15e406989850996 0x1d82131c8d31b86 0x9643aa826308fa 0x2cf42bc8753078e) (w 0x2e542468d930d0e 0x132c264874f040a 0x34c22c8dc30af2 0x1122069c8d3130a)) (q (w 0x34442e42058a16 0x6044b9425981ba 0x13640be84dc84c7 0x24c50d898e86e3) (w 0xd1e1a78346870b 0x1146007800918a9 0x175e2288193160d 0x1eda2facda90db9))) (q (q (w 0x7ea31dc7a706da 0x33d408c4653827e 0x544101864a8eb3 0x2176240814e8c97) (w 0x234e34380950e29 0x1102324c5a90c91 0x18466e4441897a 0x244e4fc85211392)) (q (w 0x24264827b0dbd 0xd7463f8013001e 0x116c290891300c2 0xcc240814f1392) (w 0x1324117403393f2 0x8be2a3848b19e6 0x118c275824105bd 0x19cc2f0862f120e))))) (q (q (q (q (w 0x13fc5168d71102e 0x2e5423d80d30a8a 0x1b744608605087a 0x31fc4a18009002e) (w 0x123400780131202 0x151c2468d0719e6 0x2c6c424834484f7 0x19d414788a51106)) (q (w 0xa34110842f107a 0xcf41ad8a5b112a 0x2f0c069851f061e 0x79403181bb0a8a) (w 0x6c45e184491286 0x9ec6d4813909ba 0x33cc2a3848b045e 0x2ca45e18c16851f))) (q (q (w 0x1c4a19ec4dd101e 0x220c695874116fa 0x18c06983458cea 0x250c0f2828f067a) (w 0x6c46d48bc30892 0x2e9411784dd04f6 0x7940d8828f067a 0x9ec6d48bc309ba)) (q (w 0x2abc1a2428f845e 0x250c0f280d300c6 0x2f0c26e81b10892 0xcf6117827b1b52) (w 0x15a41fc8a5b0b2d 0xcf43088221051a 0x6c45e1828f000e 0x8bc26e827b1b52)))) (q (q (q (w 0x17042a3848b19e6 0x9ee0698676845f 0x16ba117c033045d 0x1ddc3bc843d13d6) (w 0x12f4412428f86da 0x87c3b88781051e 0xc04218842f0eda 0xcc069822f05f2)) (q (w 0x24d44a2873a845f 0xcf60f28b8e851f 0x250c64981b30ad1 0x16fc23143458996) (w 0x1e5c21e86730c5e 0x181648386728b7f 0xcf44f281fd09d6 0x1e4c21e85bf057a))) (q (q (w 0x11ec245830f068a 0x1e443c787690a8e 0x13fc55c85c119ba 0x144c3cb84490a3e) (w 0x8bc06980330a8a 0x80c4f584ea868b 0xd1438d8673120e 0x106a2dfc0d3045e)) (q (w 0x8bc3c7876910c2 0x15743ea84a08dbf 0x12742b44779896e 0x1cdc19486390ef2) (w 0xd1406985210b7e 0x18e611787970ea2 0xcf41fb848d1b45 0x157e2af85210ed2)))))) (q (q (q (q (q (w 0x337c231847b0a8d 0x18bc3c8855f0dfa 0x34c2df87370ce6 0x8bc3cb83450066) (w 0x2ddc20d43458c72 0x1da41a2836d0f16 0x34c27f85af0f1e 0x18e42ad822f0f2e)) (q (w 0x22c43cb843d0a8a 0xd16019822f0f22 0x1244a486df068d 0x1e4c4a184bd095a) (w 0xc3a1a3c22f068a 0x1e3c3b4834f16ee 0x6cc5fe8cdc8abf 0x148428f855f0ad2))) (q (q (w 0x12f44a184ad068e 0xd1611783450f26 0xcc1a288b10891 0xd162548aae8067) (w 0xd1e3c586e10e6d 0x6322afc2bf0511 0x6b401b83370b62 0x1854141827f07e6)) (q (w 0x13bc328864f0b1e 0x2de40ef403781ba 0x6b62e4856c831b 0x20f219bc36f0aa9) (w 0x742b6436f81a6 0x16fe5ac83288b63 0x18e611c823109f5 0x32142ee8be505c5)))) (q (q (q (w 0x55460a805a8c9f 0x19460f38bb311ea 0x1b7e0a382af0c9d 0x2c942358a550dad) (w 0x1b860ce8d6103b6 0x10e237ec2931171 0xaec5e04779881a 0xac40f18b8c8fab)) (q (w 0xac436b480f831e 0x100c5844849855e 0x225600083de90c3 0xdf2489cd9b0679) (w 0x13f41c8807d0806 0x245e1088a310516 0x76a4a2c83103b5 0x22c242ac1dd10aa))) (q (q (w 0x138c57649859542 0x5440d6824493cb 0x9160b28642835b 0x27ae0a185211791) (w 0x1c724b4c13f12d1 0x26dc2b249f39b0e 0x6744a149f98572 0x27cc18587529437)) (q (w 0x136a185c0650f4e 0x128425b8bed0306 0x15220c1c181031e 0x1574518c68d1542) (w 0xb7c26d825f0992 0x1db40c18b8d125e 0x1d4c03287a10e3a 0x19d431e88170bc2))))) (q (q (q (q (w 0x60e3d384e101a6 0x97c26484d71461 0x358416f852117da 0x10f440b85e10306) (w 0x1c743b680650f46 0x1d4c06987a50f42 0x1b5a0c1c7a709c2 0x2ffc24089131556)) (q (w 0x286c18587ab0306 0x1e9c03287a90eda 0xb7e6ac87aa8307 0x8e411a8bdf09bd) (w 0x19416f850d0bf6 0x1eac24084730306 0x26dc6ac42df8f4e 0x244e6c387528617))) (q (q (w 0x286e3d3871d03d6 0x28c63a9889d1011 0x1d4c44e8807134d 0x28c2403c56f0a5e) (w 0x212445f4a318a5e 0x2aa426f847b1462 0xb7c2b78c591436 0x60c3d687a700ca)) (q (w 0x1abc20b8cc285bf 0x7ac17182930566 0x244c3d687a700ca 0x105e0c187a90e3a) (w 0x15245508bf30d19 0x12cc25789b709ae 0x15266b087a10eda 0x13ac31b824108fd)))) (q (q (q (w 0x18c4483825d1422 0x19d43398a1d0fee 0x1b543cf87a5087a 0x6742a442418f46) (w 0x11fe3d587a70482 0x18de3d38bf110a9 0x11fc31b819d0481 0x1ea438e80d30ea6)) (q (w 0xb7c0c187ad00ca 0xb8a120c4170f56 0x7ac5f8847f9092 0x105c3d582411227) (w 0x192120c7a700ca 0x128220bc7a71226 0x10f433a863d1216 0x18dc0c0819d0f4a))) (q (w 0x34c3d187a700ca 0x1eb428087ab082e 0x18f42a784a08c6f 0x1e9421e86750fee) (w 0x242e3d18181033a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,130870942790162728790384674),(15,9335174031759029797016),(16,886396504000121950215061798983),(25,1139547611097399488),(27,284758249185828961997027688494),(29,8117544776917985763467),(32,1121523315976626345),(37,106115422855328),(41,1094496220117393614),(46,13825851535),(47,8707921672962785788108),(48,136905372786861),(49,1425454),(50,117660227911766),(52,139104396075184),(57,70374851797017),(65,576511335945920571),(68,1026919682966642856),(75,9335147007963584495797),(81,71032435610616092207415434),(85,532372856547274895651708911754),(94,9335043359741414219832),(96,7969858216743157285012),(97,968389929100058772),(102,15090724729621026455581),(105,1572993),(107,1049464069583937707),(111,73450656238788712510881960),(112,601697498894834647785387901062),(114,8966176081197418266670),(117,270248416054059030),(118,66195846802871445708161179),(121,119859250954395),(122,981883686357368922),(125,9335174024610325127337),(126,8043627195683594010770),(130,76472601740338977031028882),(131,5050849886471497265461494757343372),(134,932354536085250214),(137,19194404886),(138,396364600662482970),(142,4361238059448159983270460796624946),(147,247610677466957843638193053736),(148,282280554095039643588122443794),(149,15385679000908801212475),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,873791246241448070),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(166,981890282352779328),(167,15571148995),(169,136905574195369),(179,1135043461781241973),(180,819750800968704134),(181,1035927981531660455),(182,1035923583082487942),(183,1035927981128999046),(184,864774697312247872),(186,9335137998015349399721),(193,76473487332688146468298838),(194,129206173704365),(195,9298212957725321977899),(197,73450877464594764864536748),(198,8412584591307429953678),(202,8412557571358933221526),(204,9335146982671662899357),(209,837765199746654346),(210,1053937981860438154),(211,1053944578930204810),(212,1053944579064422538),(214,4722830384421281349679),(215,7707632599820903803469134247395394),(223,41875144472763757057525538908229812372),(225,139104395731117),(228,9187564032778806100141),(229,20268302378),(231,8892353066758370107560),(250,1080994214576505000),(251,131954281685166),(252,76473745663674068514472104),(255,30226244840637926830432266),(256,1288161449454264379),(258,9335142504913780367529),(259,972877035851686038),(269,837769598330101906),(270,1089973376620331187),(271,76473745663672971553325268),(272,1089973376486105234),(273,981902378725490711),(279,9335174030109896728768),(283,12282380335),(288,73148350978876769347469398),(289,131953476337832),(290,1040445325121503367),(292,4722659247084544401430),(298,480377259277109102104450097290),(300,7084400972809869197339),(301,106394770402113085169139840),(305,11476000790),(306,9003105606937009897652),(311,7158183480145871257746),(314,127005875372207),(316,1135020366264541245),(317,1572886),(323,1121530462466654360),(327,1288149352678916118),(330,76171514204273412018692263),(334,7896026189055526617135),(335,136905574113449),(337,9150666044331636736156),(338,1121523314097250473),(339,238055474978858),(342,136353267515481),(358,139101979648157),(359,1558304301049856011),(364,8965991418767879520390),(367,73148535500378294627721302),(381,220458792943682),(387,1116994972370542650),(389,9187564043223696842922),(394,8855306449076593483948),(395,179227241013254),(396,100067437764751),(397,932356187030143111),(402,8523413693231168536710),(403,1035941177416278150),(404,3408000),(406,1049465170840576134),(411,576529479565672508),(414,8892204445222357557421),(415,873798944836411558),(416,68726389399599),(418,599234616539928354955323687092),(419,8043708259923774898258),(420,139103590629532),(421,1053962173263995018),(422,1053962173398212746),(427,58827831894045),(428,9335115454173991379099),(430,136905372827879),(435,76170960693838968198799407),(439,3506368),(440,16175169705),(441,873798944836411561),(442,873798944970449034),(444,14161469587),(446,981902380739747986),(447,106394770402106484475297883),(448,86447346507247450219020379),(449,76472970675220451356410024),(450,4243161012903637893145),(452,1121529913046393045),(456,133605831123122),(461,465519862336850895076083253388),(466,108202698242201286385262615),(468,12618090910408166268998),(471,1042415336882693115867868577814),(473,824254950485975175),(487,9187505488733838868674),(488,12618090910408166268950),(489,1022419930287661190),(494,136354006221005),(496,136354006220952),(497,819754099772031030),(500,1094503917571096749),(502,1666430276136091730),(507,98967590600790),(509,9335174031210683580598),(512,9187577560622870315190),(514,12482953274),(520,8043744255183340355613),(522,1837523629790216221),(523,9187442425142701318230),(524,37480390175752495332605980),(525,9335079443522806939842),(526,252231819058167830),(528,111829881547431942942285874),(531,614083247070718255807155339414),(532,9335174031209475530930),(533,133605831188693),(538,73449401725068867697614982),(539,576511335945920541),(543,1135043455740772441),(544,5132066196709888365076580157423810),(545,265739868960014362),(547,517963990832963606),(548,16242229475),(549,16242262243),(552,68915929865478614002499726),(559,2028404386283927211470834052063238),(562,1612380482799722566),(563,68727262109756),(564,6752197464743073595478),(574,517963990832963609),(575,7896075761091920330838),(585,1117024664621465800),(586,1080992019110232232),(587,623996742093032377854448730280),(588,1117024664621220008),(590,12684623937),(593,9335174031211019157681),(594,576519582752784426),(601,129207784546474),(604,1085494518957662409),(605,8154375214670621786268),(611,1058458625931321514),(614,136353871495257),(616,1080994218401956012),(617,8966086009753754329254),(618,1135039063399170220),(624,139104932995265),(632,13825163350),(641,1139543212647915689),(642,238050106335258),(644,1860055371688263706),(645,1139543212648358057),(646,136905372786904),(647,37481017459632091190280244),(648,9150548936445526016086),(654,84122707066969),(659,1139543762806513837),(660,76171514204273412018700455),(661,1135041812513849524),(662,1135043461982617780),(665,4722929499349694554172),(670,8892393559566422908984),(676,2776770848469431096447165289276796769550213175),(681,136349643128921),(684,1026921332435419304),(687,1139513522008703133),(688,842269349196906635),(693,108203104088588605979025455),(694,3539072),(697,12766074726300544360530),(701,14351864145614343323654),(702,4722884455657577725994),(703,14315123789751604543522),(704,138548934844502),(705,15089733908562725388294),(706,616566985831122729758635704488),(707,21139677226),(708,3449143),(709,3154427926),(710,19260629030),(711,3547451),(712,7896048723000072126550),(714,3449113),(715,119857237680263),(716,133603213631638),(719,138552290287707),(720,1048602),(721,76171513983568989845381297),(722,119309226450998),(723,75264598447077018861682856),(724,1116992773347090489),(725,1089973376687399081),(726,846779546028261515),(727,576524531696156754),(728,4722816879120628441122),(729,100617059246215),(732,103916131229862),(733,1135024764043100249),(734,3547439),(735,576524531696025650),(736,139104932790453),(737,3514711),(738,2029367053930761338902),(740,3547447),(741,64684652643872754857623598),(743,12987624852550709149788),(744,1121529361075282034),(745,9003074078441485598784),(747,596758131740044746872449204366),(749,86749319680697082839793724),(750,106115489980585),(751,80273610948709),(753,1094443435035205691),(755,12282347648),(756,873795096478441611),(757,1558296054712582203),(758,8633923006042299809964),(759,3187015),(760,1085470326346064026),(761,68915671624569631903293579),(762,76473450448193454274404520),(763,224307083640898),(764,1035908187906162790),(765,1135041812513890484),(766,1139547609687883957),(767,68725584355353),(768,1103511113872875695),(769,963872585308356635),(770,3039360),(771,9335151511563211866289),(772,38689869393186286190911510),(773,73450914385104509913620614),(775,3383643),(776,12282380423),(777,73450656103665879947215002),(778,3514715),(780,4722929496600915673148),(781,131951194357894),(785,3514721),(786,702641815480746012),(788,1116972981198831736),(789,16913121409),(790,1135026965750415424),(791,3449191),(792,3481959),(794,9150666051479267909830),(795,5111736737222538978716401582104662),(796,133604757184693),(797,1080983771698585683),(798,3481963),(799,23286988822),(800,2343063),(801,932341341542989959),(802,15705358563),(803,139104060407989),(804,1116998272919207993),(805,287236849531992808752303956010),(806,76473745663672971284521112),(807,8412584595706281910447),(808,927847638392758441),(809,1080969475833340076),(810,76473450479738993235148974),(811,9335169514413695025309),(813,1135044011537268916),(814,116560246309013),(815,16376553667),(816,8389353560),(817,4243161012903638163478),(819,106115422724249),(820,8633913992245169733770),(821,68916815340722098231640220),(822,136905573269596),(823,7600950366763207540871),(824,824229104579993626),(825,3440768),(826,3473536),(827,1048598),(828,76171477306278366437540040),(831,684627416971264024),(832,869298644482007192),(841,810742502202212376),(848,11585118278274758623261),(849,131953543487662),(857,869291496716902552),(858,1053948423999258730),(863,1139544312226742453),(864,8117436682278578372756),(866,819735405792378934),(868,837749804301860922),(870,864771402066083904),(871,9003105606939157643476),(873,113259496685702),(875,963869287847886934),(877,981864992377716826),(878,1026919683100868776),(879,869297544702107823),(880,4888642616122358569327925799542870),(881,13356163207),(883,30790016974873),(885,28790415415),(886,6899861494274374975636),(887,1053937981860438171),(888,1135006073687965820),(889,12987624852549098242135),(890,1288168046524317820),(892,13624508557),(893,73450582451812417874051225),(894,103910023561281),(897,106114617548957),(899,102815948316811),(900,58639839069354977142194310),(903,1103507265045233832),(904,1135026965348057115),(924,963872582959571002),(939,1022435325195247754),(940,522480785270652954),(953,3800277004654618165270),(956,1585337445967945816),(961,119859250946183),(984,113261912719488),(997,8633945524040772264110),(999,9150666051479402201283),(1000,139101174235293),(1002,7896057746692873887830),(1006,113262180958299),(1008,1121529364297031849),(1012,133053860028530),(1015,3383583),(1016,70373106745366),(1017,9187564032778806239405),(1018,2941231),(1019,8590467132),(1020,1026919682631073959),(1021,157236270161942),(1022,10552654622728702066710),(1023,95668988403846),(1024,837769592356388891),(1025,3449209),(1026,810743601982406702),(1027,4340911079167280080233661442211869),(1028,4722911482203211309112),(1029,1094503917571219657),(1030,8412692696941886718105),(1031,873804443132747949),(1032,4722911482202406191160),(1033,2892063),(1034,2891798),(1035,3383424),(1036,3088695),(1037,576493191252230170),(1038,576527280542253112),(1039,2891904),(1040,47834259308566),(1041,75264524628593670654361794),(1042,15839617219),(1043,74962256293719262832951494),(1044,584376615431939790232647909516),(1045,3547423),(1046,1058448728514674830),(1047,1360143716006092842),(1048,9335174031211019157671),(1049,1040455773166362759),(1050,103366643761179),(1051,1094478076094898346),(1052,131951865077851),(1053,1139516821281710232),(1054,3506304),(1055,2351232),(1056,25841342136342),(1057,1288079527045980215),(1058,8486371572000851640494),(1059,19193880635),(1060,7896075762192170156118),(1061,8965991420966902775942),(1062,1062978716488294539),(1063,19193585689),(1064,139104596893867),(1065,562985691508981786),(1066,8486322025807343861928),(1067,136904768675993),(1068,1139547611231568050),(1069,1139543212648317130),(1070,136905372786883),(1071,38690238458685343983665212),(1072,977398781044809874),(1073,1103514962096447634),(1074,1139513522008596634),(1075,963850593868234838),(1076,544986136809275417),(1077,132504104542368),(1078,38690238436163495743946808),(1079,209465555558460),(1080,981886983817895994),(1081,4722780864069048614938),(1082,3416379),(1083,2580767),(1084,1139535513248047272),(1085,100616656593031),(1086,1134987379708313724),(1087,1085496717980688557),(1088,1040432131049119914),(1089,3481903),(1090,9334921798841735151766),(1091,316949224343213723158590046230),(1092,16980418780),(1093,3449175),(1094,132506654875817),(1095,70374851567638),(1096,391843957598208026),(1097,188030850195478),(1098,977398781112287406),(1099,76472970648195005167239307),(1100,869290946961080477),(1101,1139516820342284448),(1102,9150548936445525671993),(1103,1040432131183337622),(1104,1117010367546597430),(1105,3416445),(1106,3514655),(1107,136905573982361),(1108,1121529912374952103),(1109,69823878667341090608521391),(1110,213311967363138),(1111,16980418748),(1112,139104933011672),(1113,106115422896301),(1114,1139516821147631770),(1115,103366643826827),(1116,50583440990268),(1117,1058448728581857446),(1118,1062978718233223343),(1119,132504104698031),(1120,1139547611231699122),(1121,9335174031210683621558),(1122,3416411),(1123,139102986346675),(1124,1135044010932404326),(1125,616567288468509585279213224104),(1126,1135013220848730158),(1127,1139547611231748312),(1128,1121524414682021974),(1129,7084369463005371957271),(1130,1085494517078286505),(1131,136351656714294),(1132,1040432130981970062),(1133,48384350666777),(1134,576529479565672540),(1135,8486484121853924925523),(1136,8929260079443331440723),(1137,1134992872366907451),(1138,8389140509),(1139,15503745190),(1140,783706608773414958),(1141,1693419988129865753),(1142,136354877939814),(1143,16309330130),(1144,932347939015483531),(1145,132502963691687),(1146,869295345141883022),(1147,16644964481),(1148,869297544702107818),(1149,2040037),(1150,981886983817609243),(1151,132505715417264),(1152,1026919682631098536),(1153,129206173802669),(1154,16174678121),(1155,3449203),(1156,100617461899411),(1157,313095338209394559468818786072989371383873),(1158,4612208486566060326968),(1159,8486484158686758821927),(1160,1135037413930401964),(1162,8892366571509669814442),(1163,1094498968627798197),(1164,9335169527061300076717),(1165,15533207919153485086776),(1166,2629760),(1167,3416435),(1168,1135043460169924701),(1169,6641548528247993712786),(1170,1121528813870129327),(1171,6973711533059362496566),(1172,916151800548492188690220367922),(1173,1139541010403442861),(1174,3947873480190435123238),(1175,8597218666330316988586),(1176,9335174016363987919017),(1177,132506923311277),(1178,1288149350664855574),(1179,1058448728716075162),(1180,9298280542513910939817),(1181,8590680123),(1182,129207784136843),(1183,129207784038539),(1184,175929981149239),(1185,1139543212648317098),(1186,626472924476872039954143109290),(1187,139102985822269),(1188,1139544862318485724),(1189,1116999922856960055),(1190,103915594293390),(1191,96218677321870),(1192,1139544860908855477),(1193,11585073225236054728730),(1194,16644792440),(1195,132506990731465),(1196,1080990366620311591),(1197,138553096110173),(1198,616567288468500581928517689496),(1199,1139544860908855483),(1200,4722776358820086472733),(1201,626472924070831977511016300697),(1202,7084252354570109820987),(1203,8412710712439907877058),(1204,131954281717937),(1205,9150670557827942875336),(1206,8412692695292619317442),(1207,16644685953),(1208,1058442130840731787),(1209,3154460694),(1210,8670902071379067289734),(1211,131955757875289),(1212,846779546228613146),(1213,16712106089),(1214,1094477526070542490),(1215,869297544030929050),(1216,12953428128),(1217,139104060383445),(1218,76473745663674070125265049),(1219,1414199006430904349),(1220,139101174210713),(1221,8486466144287980904470),(1222,576510785988304918),(1223,157236001456153),(1224,1094498968359362743),(1225,963872585039945786),(1226,414381199000559638),(1227,963856092365529116),(1228,563016481593032760),(1229,8590688344),(1230,576511335945879578),(1231,68725584314442),(1232,1292566082363932698),(1233,2547734),(1234,30790016974870),(1235,1441220604597829661),(1236,1288079527045947421),(1237,626472622171585122908642017474),(1238,1085497268139204777),(1239,136905372786864),(1240,106115489833113),(1241,414381198463688726),(1242,72846340898429289400500397),(1243,134702725243050),(1244,157234122432534),(1245,128657693171867),(1246,1121515066753458342),(1247,1139539913106481325),(1248,1099011914909311159),(1249,127008761258150),(1250,69520872489724782211874950),(1251,103366643605651),(1252,136904701575337),(1253,8670811988390866698375),(1254,1135044011537260713),(1255,576491542320398358),(1256,8590147606),(1257,1044962122311016617),(1258,1135039612953886924),(1259,846816880412436791966988501014),(1260,1040455771689918624),(1261,70377133506589),(1262,132504104698025),(1263,66497856896844568011686036),(1264,1950088878576943126),(1265,7600909834916786684038),(1266,1058472369826644083),(1267,576510784042319914),(1268,157236001693722),(1269,9335174029561348718773),(1270,9335169500120178032760),(1271,16643981402),(1272,1121529913046130869),(1273,963870383936290881),(1274,1040455772629557383),(1275,134702725243034),(1276,1139540460647653546),(1277,1139547611231781084),(1278,9335151511563211907253),(1279,1711436585662898236),(1280,1121529911972389045),(1281,9298276039463033012434),(1282,102816485294234),(1283,16712106073),(1284,9335151511563212128460),(1285,136353267761217),(1286,15090724729621026455562),(1287,512565815771121345115649622159),(1288,123617277192009961460531234),(1289,972895731106496535),(1290,12953452605),(1291,8412557569709195894923),(1292,1067478468093370536),(1293,7896026215998393622614),(1294,8590467128),(1295,1139547611231649980),(1296,8458366497383761163934009743867930),(1297,1121530463339176105),(1298,106115020071065),(1299,842273747041968275),(1300,12282150963),(1301,1139540462862344379),(1302,873798942822842502),(1303,70126220951324129169359015),(1304,529896371968675629968030236758),(1305,70373106745400),(1306,85218325913682),(1307,8458081755156015649691427482067026),(1308,4722776358819750961181),(1309,8590680093),(1310,1139544860908806301),(1311,7158129430352400441490),(1312,16913399937),(1313,1666466560019808338),(1314,4427691510632385364008),(1315,66526292623385),(1316,103674724075314193145274424),(1317,19193618461),(1318,1080970025119318176),(1319,1085473625619144864),(1320,1080992565912002603),(1321,1139542660073562286),(1323,1558314196654506013),(1324,1139543212648267957),(1325,9335079443521531822237),(1326,1139543212715376813),(1327,1053939631262097546),(1328,586850076478099532079491612810),(1329,1121523315976626377),(1330,7158178974346683531402),(1331,1103500668109529238),(1332,1040455772025577647),(1333,1139544311555875029),(1334,1139544311555645621),(1335,127005875314838),(1336,1139516821147566234),(1337,9150639005139001679915),(1338,19193847863),(1339,1585337445967921181),(1340,8929066404872709161106),(1341,68916704772860842610278535),(1342,1139543212648243401),(1343,846779546028187787),(1344,1058449279075721355),(1345,8389140539),(1346,70729097265498520244568235),(1347,1135039063264878779),(1348,1139539910891774106),(1349,4722884447410435317786),(1350,1269888),(1351,133603213631654),(1352,7969948301930314039449),(1354,9150454359204419666040),(1355,8560329705972183711912),(1356,1085496717980852429),(1357,76171182140359338062487722),(1358,1139531114798727325),(1359,7158178974346951868550),(1360,9187505488733100589209),(1361,846779544618663983),(1362,136905372664009),(1363,76171182131326297667141807),(1364,132506654736553),(1366,1139547609687875765),(1367,8929070911221921120426),(1368,4722888963655520280658),(1369,842273746773524627),(1370,76171477315282263801692328),(1371,1139539913106366621),(1372,136905372663977),(1373,139104933011688),(1374,132504104591520),(1375,14429896758),(1376,68915671611059932532801622),(1377,133605831155925),(1378,132504104468526),(1379,136905506881717),(1380,8707921674059747000488),(1381,157246270390424),(1383,1121529911972421813),(1384,1966299),(1385,1139544862318100653),(1386,14698332214),(1387,106115422879917),(1388,7158178969948368552070),(1389,14563647579),(1390,113260167692379),(1391,1135024762164027481),(1392,15839379632),(1393,2343067),(1394,8670987639222433071242),(1395,136903694917813),(1396,12281913391),(1397,1058449279075868826),(1399,1094492919233421465),(1400,1094503917571219669),(1401,12619041175976855396434),(1402,121510666248348),(1403,1139516821147631786),(1404,1026942225639629000),(1405,1085497268139008167),(1406,76473450479740094625972418),(1407,851282596369686674),(1408,1085497268072095913),(1409,1094477525197996179),(1410,864776900630986900),(1411,1085463729074946190),(1412,981904030141407378),(1413,8486322025257252274310),(1414,71032915207958055708082318),(1415,1139544860908757149),(1416,1044962122311000233),(1417,1094478076094881962),(1418,8670987648019868237962),(1419,1094478076094660755),(1420,3506241),(1421,1288149352678916154),(1422,139102986313901),(1423,1049465169229701254),(1424,968374537145295004),(1425,1121529913046163637),(1426,1040428282691272873),(1427,131953677680768),(1428,103366643761299),(1430,8633913992795529773222),(1431,66498447071048940483936394),(1432,19193880605),(1433,100615381319727),(1434,4362567736),(1435,1103514961828012178),(1436,132506990272685),(1437,1117010367815032890),(1438,9187523509179662303426),(1439,9298023808193931911324),(1440,873796744135131270),(1441,8966135548799832473746),(1443,127005875363990),(1444,7158124910807975280774),(1445,8523413684433464967302),(1446,69823804979450584575099014),(1447,1040450824424702118),(1448,3154460698),(1450,111829918476942290041921591),(1451,1876088),(1454,9335169527061367193779),(1455,132504104689837),(1456,117657945710681),(1457,1139547611231699154),(1458,76171514087164425658622131),(1459,1117012562409136157),(1460,1099011915446534322),(1461,1121528813870399654),(1462,13208620921142909927527),(1463,139101174456480),(1465,626471413319574997075018350763),(1466,13651113095330943262770),(1467,136905372827849),(1469,8590385177),(1470,70375656841263),(1471,1540279456911474743),(1472,113262181187611),(1473,564559297937638673671957897362),(1474,837768498281513018),(1475,8412526042313250930856),(1476,16242139250),(1477,73449401725068868234485894),(1478,7158183480145401471146),(1479,7158183480145401471149),(1480,1121530463741853863),(1481,9335169527061367193780),(1482,864790096045736000),(1483,58035339234529919429312576),(1484,72844938756707061037490322),(1485,824256599484997767),(1486,824256600088977543),(1487,102816283992218),(1488,1099011912359174291),(1490,76473487157030168680571050),(1491,995413179554291858),(1492,6862977020473640075402),(1493,139104395583661),(1494,1139539913509134509),(1495,1139539913509036205),(1496,842269349196808334),(1497,100617126535303),(1498,1116978479696125980),(1499,9150566928850178768986),(1500,837755298839748666),(1501,64684468167423723425685638),(1503,1135007167897362486),(1505,1139547611231781052),(1506,8486321992267675230262),(1507,106115422920864),(1508,9335151511563211866284),(1509,626471413208682846405227020459),(1510,7195099482442733838508),(1511,564558995484809328130700501135),(1512,71032730812578761746538634),(1513,1058470170803527855),(1514,1040445325188653191),(1515,16174784685),(1516,68727597654103),(1517,1085496717980590253),(1518,128105386942614),(1520,6936818045462370459823),(1521,130303873360038),(1524,139101174456496),(1525,1085468127255666827),(1527,118211661455538),(1528,136905372336297),(1529,4362526745),(1530,132506721837225),(1531,119311441518758),(1532,1139544862318485692),(1533,73753441096000287909757084),(1535,1121523315976298665),(1536,16913465473),(1537,9150404799260976144438),(1538,132503836164269),(1539,133605092679827),(1540,136353804386393),(1541,9150688559029829476539),(1542,106114617516192),(1543,1117005969499889721),(1545,139101174358189),(1546,96768768655499),(1547,1089973376687440038),(1548,128104850071694),(1549,846779546430816403),(1550,1094477526070583465),(1551,58639839069354975732777094),(1552,544755279586764162646475473044),(1553,76473598022154291630325941),(1554,119311374590104),(1555,131956026114107),(1556,9298276039463032750258),(1557,13208386729564038815782),(1558,72844901926277005385785512),(1559,139101174407344),(1560,8892384588107202551974),(1561,9187577558970112794791),(1562,1058470171944280203),(1564,8670811988390866796691),(1565,129207985979598),(1566,626456299680560257235109888134),(1567,16175112368),(1568,12282093703),(1569,9187577558970112794774),(1571,9150666051479267508390),(1572,614088988508968559888606650415),(1573,8707921672960638042284),(1574,66498004475291961021104276),(1575,1121523862846480534),(1576,133602945179814),(1577,9298240006267967209642),(1579,1116991675178483832),(1580,9298249001915302977622),(1581,139104395591853),(1582,981870491076845706),(1583,121506840666264),(1584,846779545692528779),(1585,68915893012529460567990440),(1586,132502896615595),(1587,10552672637127211327579),(1588,1085468127255675049),(1589,72846193301954303540715689),(1590,66497856779740532003995788),(1591,9335137998014611202235),(1592,118209782366361),(1593,1139543211641364653),(1594,13651113095330339184727),(1595,132504641470633),(1596,9335142493365619548306),(1597,8966153550553756868782),(1598,564562924715097516459835867270),(1599,124806650757288),(1600,8412557571359201657000),(1601,905332936777318548),(1602,106115422871725),(1603,133605830647955),(1604,869298093920968871),(1605,8043694750228364476572),(1606,8670843516337842946223),(1607,8523418192982236782734),(1608,1117024659184812124),(1611,133603213631623),(1612,8412557571358731862166),(1613,8412557571358731853959),(1614,9335151512112900571313),(1615,139104932831445),(1616,72544293951494368339001514),(1617,15791237168294584082458),(1618,9298262511619103187123),(1619,842270998598623371),(1623,102816619511955),(1624,846779546565165203),(1625,70729023424472431063023751),(1626,9298240006267967250602),(1627,1121528814138876109),(1628,70729798237268071574225031),(1629,127005875388591),(1630,8523422685585472848022),(1631,869297544433631403),(1632,12281970735),(1633,563016481593065532),(1634,601692661014597148005957599258),(1635,8671010152272834715817),(1636,70376865103959),(1637,70729798237272470224715911),(1638,11437499272096421175318),(1639,1139513522210095258),(1640,842270998598467723),(1641,100617059377302),(1642,846779546028318867),(1643,134702188167317),(1644,1094498968694833299),(1645,1094498968694874259),(1646,113261778665640),(1648,119857236893723),(1651,100617462005907),(1652,9187564043226314096814),(1653,1139544861982597307),(1654,157244793782331),(1655,16711065705),(1656,75264524642109965081100456),(1657,1974501),(1659,70730203930466475263279151),(1660,117659959230487),(1661,69520134529876093897367686),(1663,963872585039691799),(1665,20334731323),(1666,1121529912375271603),(1667,1035926881885814886),(1668,139101174407328),(1670,576517380843626538),(1671,133603750527158),(1672,76473450479738995181469900),(1673,1288061932712206361),(1674,8966176069101918019757),(1675,11806492703664571342873),(1676,130304678666394),(1677,7932973744041330139274),(1679,932341891634348167),(1680,1103488573884522677),(1681,70729761343779924155121798),(1682,16711065689),(1683,1558296054712647739),(1684,16711983320),(1686,70376864882743),(1687,138555110088899),(1689,792729753027199111),(1690,1824026575273435202),(1691,981884784526491738),(1692,100616455266439),(1693,127005875183751),(1694,837770148085809267),(1695,1040455772629491847),(1697,9187573055923462799541),(1698,13208337187768711438383),(1699,1135035763588415581),(1700,19194372122),(1701,9335016375533689962582),(1702,1914089222441812010),(1703,932341891634380939),(1704,299611715751902665553339580450),(1706,16913227900),(1708,136905574195431),(1709,132506923409584),(1710,9187573052624927580329),(1712,8892294512816187367510),(1713,981870491076804751),(1714,1085496716705767594),(1715,132506923163821),(1717,8966135553199758000274),(1718,1035927981732978822),(1719,114857140314786375599358012),(1720,9187527987488173162550),(1721,1022423230030520473),(1722,14698594390),(1724,1837523629521952834),(1725,1024022),(1726,1085473625216540847),(1727,8523413689380864647334),(1728,9150548901254710960183),(1729,113813010628679),(1731,8120705079),(1733,626470506403817828721353949353),(1735,532540),(1736,9187523509178924023961),(1737,75264524628587072376348825),(1738,981884782445805633),(1739,14362034262),(1740,117660630597718),(1741,1121528813870096557),(1742,11807033199947460640833),(1743,127008962429102),(1744,1360244321454317615),(1746,932341341543014539),(1747,1135007167763120182),(1749,133606166798551),(1750,8707921672960839467182),(1751,927847088569827456),(1752,136355549544630),(1753,16912449626),(1755,1058458625931436205),(1756,136904835915982),(1757,129205704016046),(1758,12885639232),(1759,1121529914053157045),(1760,136905372475561),(1765,106115422855322),(1766,1116991675178483841),(1767,626468692683038006252437831874),(1768,9150670534185087017089),(1769,247723820847513625),(1770,16644964374),(1772,136354072633434),(1774,1396214294466838550),(1775,136905507012789),(1776,93698687838172068329078806),(1778,990912328102002771),(1779,601709891823448838970495361158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153c24f81270941 0x28743fb863d04ba 0x15243d2843d0cea 0x34c3a986371216) (w 0x140428387ab082e 0x1eb416f87a30482 0x9cc38e879f0306 0x71c3d487a700ca)) (q (w 0x60e50d87aa824f 0x24dc48680ed0821 0x8c43a9889d0d5e 0x2e3414988490faa) (w 0x1db43d68c590306 0x26dc6ac87ab027e 0x6743d384490dc2 0x3b603281270896))) (q (q (w 0x67407684bd13f1 0x49c22584490dc2 0x1b5a076c7a700ca 0x11244fc8ba50a16) (w 0x1e9c22584bd00ca 0x60e23d8808824f 0x90626c87ab113a 0x9020c1c18309b1)) (q (w 0x1d4c06986d70a42 0x1e9c25e856509fe 0x816102844a85bf 0x19436b82b905bd) (w 0x65c3d3820505bf 0x49e2258065024e 0x3fc102c0010241 0xb945c98235199e)))) (q (q (q (w 0x138415a8a2b19d6 0x3b403284bd024e 0x2072093c7a70896 0x1a34604841184ce) (w 0x1eac62c856f0002 0x1e9c076871d06ba 0xd7609387ad0892 0x7f43d58c590eb1)) (q (w 0xa244db8d590196 0x1ea43d384a9051a 0x49c22584490876 0x1b5a1aec35d00ca) (w 0x2abc0cb84a91602 0x112c22487a706ba 0x15bc19b435d80ca 0x273425b87ab18b2))) (q (q (w 0xd7414988491602 0x1eb422487a700ca 0x31644364337824e 0x35621aec7ad04c2) (w 0x1eac437855509fe 0x1eb422484b706ba 0xd76149875301a6 0x105e6ac85fb0a19)) (q (w 0x31640c1449f8f56 0x11241ae849f04c2 0x60a1aec75301a6 0x112c1308c59068a) (w 0xcdc1ae875301a6 0x19438e87a7024e 0x1e9c2248127093e 0x11244d787a6868b))))) (q (q (q (q (w 0xd140a1813f03e2 0x17921aec33701da 0x250426f849f9236 0xd743d5889d18b2) (w 0x1e9c076871d03e2 0xcdc3a980d3024e 0x49e1a28143027e 0x54a19bcc591461)) (q (w 0x1eac0f8813f0a56 0x3b438e87531b0e 0x1e9c26f84d9037a 0x262c0008cf8868b) (w 0x49c07686ff152e 0xc241a2835d83de 0x126c3d384df13aa 0x1e9c1ae84de868b))) (q (q (w 0x8bc550868c8a0f 0x361c50e87ab04be 0xd1426485070ea6 0x1e243d0871d0eda) (w 0x1a32117c7a709b2 0x287412f81f11b26 0x1e8438e876d0ea6 0x2a6426f84d9037a)) (q (w 0x1e943d38789024e 0x1e8a0f8c0ed045e 0x7bc678822f96fa 0x49c37f871d03e2) (w 0x49e07687a709be 0x1eac6c3835d0ea5 0x1e9c26f871d024e 0x31646a58564824f)))) (q (q (q (w 0x14420f8c18309fe 0xd163d381270902 0x1e9c093848508fd 0x1494675435d80ca) (w 0x20ac6d0853888ff 0x205c2b686590b7a 0x11fc62c85078f56 0xd740f684d70dae)) (q (w 0x1bfc38e8065068a 0x1eac242847b01da 0xd163d381270902 0x141c27f8ceb18b1) (w 0x1c74032835d09ae 0x1eac23d80ed0dfe 0xd763d381270902 0x22740f884c9066d))) (q (q (w 0xd14187835d0ea6 0x121424184810f56 0x1e9c3d0876d00ca 0x1bfa093c12708f6) (w 0x3b409387a3053a 0x13842ba87aa81db 0x34c3d385710f5a 0x2fa403240ed81da)) (q (w 0x49e36b87a703de 0x2e9a0f8c1c30f4d 0x333c4af84fb1742 0x7c409382110a36) (w 0x49e03280ed056a 0x8443098ba709f5 0x1e220f8cba1027e 0x66c4338d3300ae)))))) (q (q (q (q (q (w 0x7c436b8d61171a 0x1e843b685671742 0x14643d08d8a866f 0x13743b6851b1ac2) (w 0xcdc28d86d71ac2 0xcde3d3806501da 0x54c1a2c89d1465 0x1d4c14980d30f4e)) (q (w 0x127c16d435d824e 0x15743d5889d09b6 0x35841ae84ff0a26 0xcdc14982b90dae) (w 0x34c07687a700ca 0x360216dc1270ea6 0x34c076871d0a26 0x1eaa19bc1270ea6))) (q (q (w 0x1e9c0698d2d02a6 0xcdc09387530e3a 0x1bbc14443378dae 0x84415c82df199e) (w 0x1940768337027e 0x90216dc2db024e 0x132c5698bc309fe 0x3b43d382db057a)) (q (w 0x49c3a980d300ca 0xff403e837c824f 0x12341a24241871e 0x1e9c09387ad0ae2) (w 0x24744d342db8ea6 0x1abc3a987ad0ae2 0x434642df8faa 0x1d4c16d82df04be)))) (q (q (q (w 0xa4c03281270e3a 0x121411742db838e 0x15c438e82db1092 0x1943d381270f5a) (w 0x6741428b68845f 0x172c4248485125e 0x18c3d380ed04e6 0x1fda16dc065045e)) (q (w 0xa4c09387ad0ae2 0xb6e16d82df8ea6 0x21243ea88070d5d 0x1e8c46884850f56) (w 0x49c3d687a700ca 0xcde16d84ff08f6 0x1b5c322848d1851 0x24bc0c7819d050a))) (q (q (w 0x3b411780631ac2 0x8e403287a7024e 0x8be19b845d05b6 0x27cc3a942db85c6) (w 0xb6e16d83378f56 0x49c3d685710539 0x2c8a14ec2db11a2 0xcf464686d70c8a)) (q (w 0x1234240829d00c6 0x3b43d3876d05b6 0x191214ec22f00ca 0x2c8c16dc289033a) (w 0x1bfa1a2cd610422 0x1204468834516fa 0x1eb42b880ed0e3a 0xa741178065024e))))) (q (q (q (q (w 0x111448b435d8f4e 0x17b40c08d0d0f46 0x7b436b82110512 0x3b438e81c7066e) (w 0x1e9c09387ad0ae2 0xa740be822f00ca 0x7ac288422f86ba 0xa741ae822f00c6)) (q (w 0x1e9c09387ad0ae2 0xa766c387aa845f 0x145c5678ba110c1 0x1e8430983371a86) (w 0x1e9c6b081eb03d2 0x15c424e806501da 0x7ac3a981270f5a 0x7ac16f43378f4e))) (q (q (w 0xd1414e42df8f4e 0x7ac3a9833705be 0x19407687a70e3a 0xf0469a899a853b) (w 0x95c1548547026a 0x28743fb87ab04ba 0x1dac36a879f1b0e 0x1eb42b8822f0e3a)) (q (w 0x62c36b4135824e 0x1d4c0f781ed1092 0x19407687a7026a 0x111454b4065853a) (w 0xa7411780ed0f46 0x11144e9413580ca 0x8bc07687a3026a 0xa7437f8b7d00ca)))) (q (q (q (w 0x49c3d685710e3a 0x8bc26f87a680cb 0xadc5c3406580ca 0x33c2d040ed8576) (w 0x4d6270872e824f 0x34a0c5c50111b9 0x111458a422f9302 0x13fc3038b8c853b)) (q (w 0x19cc21e890709d6 0x304c25a80d30fb6 0x32043f18449008e 0xa2441b861b03fa) (w 0x1f4c0aa87c51652 0x5843be870902c6 0xaa40c78c988553 0x90a154c1550f8a))) (q (q (w 0x55415482b9057a 0x5543e28c988553 0x1adc47287e685bf 0xb7c15882bb0ebe) (w 0x1df438442df8552 0x186a19bc2df02c2 0x1d7a1a2c0e301ce 0x1adc3e2864f11ca)) (q (w 0xb7c0b08337068a 0x32c2154c2a90fce 0x12743af42df9912 0xaa4129433781a6) (w 0x19cc48389288553 0xe3e047827a86bb 0x90a1fec0d313a1 0x5541fe82af1166))))))) (q (q (q (q (q (q (w 0x23c14880cb049e 0x1fc43af447f8552 0x9340ed8b8301a6 0x1df4149847f0412) (w 0xaa4513808f0f8a 0x78401f825488ff 0x11fc144828d049a 0x114212ac2a90efa)) (q (w 0x1df419b82af11ea 0xcde12a818f0f8a 0xcdc0eb81d3067d 0x2eea19bc2550efa) (w 0x2d0430d80ab0142 0x1df40cd81d70046 0x2e0c13d40ab8552 0x77c12782130412))) (q (q (w 0xaa43be808f0f8a 0x2ae12a83370156 0x58430d82df04f5 0x66c04783370156) (w 0x482055c2550552 0x88c1d642558176 0x98439842a98752 0x4dc0f942df8e92)) (q (w 0x17ac35341f38272 0x3743a243378d62 0x80c40d43a98f6e 0x11fe20f8120875b) (w 0x127e17285a305d1 0x2c92283c877130d 0x2bf4019450b83d2 0xa5c22f81188a23)))) (q (q (q (w 0x20ac04d825704ba 0x15b433b8a1d0fee 0x12d204dc2d701a6 0x223a0cfc343033e) (w 0x140c03442578122 0x7740bc882c84bb 0x2942344343833a 0x1ee03d8d6288bf)) (q (w 0x11a632d848d0155 0x23c281ca410ced 0x6c463080588a33 0x1b7456b8c850562) (w 0x149647d80230412 0x1ffc02c803f14e1 0x14943f0808f0a06 0x11a202cc2150046))) (q (q (w 0x149402c81e717d2 0xe3c02cc209042a 0xc141978b6488d3 0x82410a865b092a) (w 0x14ae0f286dc8a4b 0x15261048c6903b6 0xbd417983630ed1 0x84c09884690a9f)) (q (w 0x15563f0858488d3 0x23c104818d04f5 0x23ec2348c41049a 0x6942ae88348b0b) (w 0x7dc53e8b7713a2 0x18ec27645a381a6 0x60448f8a9d0ba2 0x138408d89730b36))))) (q (q (q (q (w 0xb9409080630cee 0x13fc2d185bd856a 0xcbc2a1813d02fe 0x7d41ac81208b47) (w 0x13846e58be9149a 0xc6c2194359857a 0x2a8c1fc89bb0637 0x346406583fc87f3)) (q (w 0x34c03183f90ad2 0xfe65d682bd06b2 0x196c22485a30012 0x8540fe832f08ee) (w 0x2b4620824d011e 0x2942c288fb0056 0xfe21fec20908d2 0x124424380090892))) (q (q (w 0xff42a28547194a 0x2b4620808f042a 0x294182858511f6 0x16f21fcc20908d2) (w 0xad45f4860709fe 0x7f4069895d1482 0x11a405680a5011e 0xff666082150b0a)) (q (w 0x35ec3cd84410f29 0xfe4005808f085e 0x11a410a844911f6 0x25243db444187fa) (w 0x1ef46e78c9f0a3e 0x20e421c449191f6 0x34c15f883d0c46 0x25244af85670782)))) (q (q (q (w 0x373c64f851f0a8a 0x147e219844911f6 0x1cc3f3895d01a5 0x124428f87ad0d3e) (w 0x112405283f90016 0x1104219821507fa 0x22220c469015a 0x3302248c48d10fe)) (q (w 0x196c248851f9482 0x8241fe84410a96 0x854234844911f6 0x3c21fec58500c6) (w 0x26fc544841b14b6 0x110628f870a8837 0x112c63f84810836 0xff423c84770912))) (q (q (w 0x85447d858507f2 0x2c12682090426 0x762015c4690056 0x1d4a0eccb83197e) (w 0x138413d43f993ae 0x66c2a4427b811e 0xf3c55080b087fb 0x105c2aa838e8837)) (q (w 0xff410a820904f6 0x9ee126802b11f6 0xdb43dc8b750f69 0x108c01d43fd89da) (w 0xc941de84788847 0x3bc073895a88d3 0x76413d844081cf 0xac00888fb00b2)))))) (q (q (q (q (q (w 0x9ee1048213049a 0x23ec04485f30409 0x124615a82e517d2 0x258c20d84230241) (w 0x124409e817d0a8e 0x2fa447d8011000a 0x76413d82b505ca 0x934104821300b2)) (q (w 0xae47d802b0022 0x23642924059871e 0x11040cd80551b4a 0x2c1c47d845083b3) (w 0x8240cd805517d6 0x105c0b6427b8022 0x34c2f3441784a6 0x9ec000895d0837))) (q (q (w 0x76610a843103b2 0x24e40028059082d 0x17c213dc2150412 0x33cc0ca8b9903ca) (w 0x164109827b0336 0x164129427b8022 0xa5665e8294882f 0x1e52211c0d31981)) (q (w 0x94a0ecc27b03b2 0x85436e8939052a 0x110202cc0590412 0x2e4a13dcc8516be) (w 0x85456b81bd06b2 0x4158813d0412 0x375213dc27b190a 0x2774442808f0056)))) (q (q (q (w 0x82415a88af0dba 0x3004660402b84f6 0x2ac38542958056 0x33044024359852a) (w 0xb8c1ac89dd03d6 0xac600827b0412 0xa5614a806286b3 0xa540f58c691859)) (q (w 0x2ac5934285850a 0xac6008359050a 0xa560ce84ae850b 0xa142978b5700b1) (w 0x1562015c27b0056 0x2a1a02cc6df02aa 0x6844e3813b10ba 0x5b447c82af0f96))) (q (q (w 0x14bc5ab80590ab2 0x57434088448277 0x944308849f0276 0x2d5c45980590002) (w 0x4ee015824f0a5e 0x138445b89c70c35 0x944308813b056a 0x2ba4314413b8056)) (q (w 0x4ec45b89c711d2 0x5b6015861104a2 0x5b415a8c010bcd 0x93c459813b00b2) (w 0x125c3e240598056 0x1d46578c3903a2 0x7ac3e2416d8282 0x4b40cd82910bd2))))) (q (q (q (q (w 0x1844128824f02da 0x116467588b30eea 0x33043828cbb08b6 0xac02c87cd0aea) (w 0x7ac61f402b8276 0xf1421887a680b3 0x15d445f899b0f2a 0x14a096c5690812)) (q (w 0x204209dc42d0862 0xfd4367416d8aea 0xdca13dc42b09ee 0x20940d3428583ce) (w 0x55460a81db067e 0x10bc3c7435983ce 0xb0c1ac85590692 0xac09682c70592))) (q (q (w 0x16ac32f833e825b 0xb0c2ac81e702aa 0xd2622c82c70aba 0xfd65c381eb0485) (w 0x11fc255831b14b5 0x2b41d98c410242 0x34241298459014a 0xd2445f823513fa)) (q (w 0x93c463802b025a 0x25c402a8794814b 0x27f467380a5145a 0x4b41a488bf046a) (w 0x22fc3be824f0056 0x296015812d0692 0xbe417a82ff1941 0x8f42ad8a608637)))) (q (q (q (w 0x944090807500da 0x1b6516820b1212 0xc0c1a889c50f29 0xc6c0ea816302c2) (w 0x22fc61780a503a2 0xd2422c85dd07ea 0x2c8203ac12d0056 0x67c219803d021e)) (q (w 0x112461a84b5127a 0xf62b3851b0476 0x8f408080b90241 0xf6128803d0ab6) (w 0x834224819f0f29 0x58c03a84d1007a 0x22fc0e8831b00da 0x342461780a502c2))) (q (q (w 0xd2422c85dd07ea 0xf6609812d0056 0x1b601e88bf0fc9 0x1b44f6834906b1) (w 0xf601e802b1826 0x1e6421880830f55 0x30043f689ef081a 0x1b60158749007a)) (q (w 0x5542d58d2f067d 0x1643e2407583ce 0x1aba02cc0750ab2 0x35f43ca40a5824e) (w 0x1ae205ccc710862 0x4060fe820d0d42 0x163c0808d4904a1 0x21cc313836d1056)))))))) (q (q (q (q (q (q (q (w 0x37405283c50872 0x4061068250814b 0x26341b6808f0fd6 0x2b7c35e87ad10e6) (w 0x289405c80dd014a 0x29601e806d1802 0x30044cd84cd16c1 0x164052803d00da)) (q (w 0x2960158063007a 0x256c16088cd05c5 0x1641f380a5081a 0x2960158063007a) (w 0x16416088bf0e89 0xac031803d014a 0x944047828e825b 0x1012105c02b041a))) (q (q (w 0x295c105874706da 0x1641f3812d0d4e 0x187430786271056 0x2943a5840d0872) (w 0xac031803d1802 0xc1c05c8b3a825b 0xf402c80a5025a 0x101202cc02b00c6)) (q (w 0x296015806d078a 0x45a05cc70300c5 0x4b6068839f19fe 0x2534510805505b1) (w 0x4b42d982e30526 0x34452b836d0e8e 0x78c21980b90d4e 0x189c415861f0e6a)))) (q (q (q (w 0x18743078405073e 0x1d2c20680a50872 0xf460083e700b2 0x24ea02cc02b00c6) (w 0x18c02c803d1802 0x70426e87b680b3 0x1b2052c1e305c6 0x13c401e8c011992)) (q (w 0x2b82052c0a5085e 0x155c3f340b98382 0x20fc26e8a40825b 0x78c1718c130382) (w 0x1d2c52586bc8417 0x1ab4525873685b3 0x93428e43078e06 0x145437d86190cba))) (q (q (w 0x30cc294864509fe 0x256c09084dd1206 0xc1c217843106be 0x76c0b182d90ae2) (w 0xa4c0d981c1129a 0xb8c609870305d2 0x82c0f181430056 0x256c217830685b3)) (q (w 0x82c01e80a50e06 0xb640e380590056 0x82e62d8c00814b 0x23dc0e88c5306b9) (w 0x310c1718449007a 0x35f411a8231041a 0x94c1288b4703fa 0x7ac6ea42d9814a))))) (q (q (q (q (w 0xdb42068994860f 0x23c0f585028637 0x2ec00f433f85b2 0xcfc2e08521076e) (w 0xb6404782e1060e 0x24d42178b80803f 0x10bc35840bb822e 0x1fbc30e8a770d5a)) (q (w 0x274205dc3c50176 0x2ec6d9433f8c06 0x276c35340bb867e 0x300405d874b1676) (w 0x71c015806d00b2 0x7c61782e30582 0x151205dc2d9011e 0xb0416c80bb04aa))) (q (q (w 0x2ee00f82e30472 0x1ef43dc855310bd 0x151403680591802 0xedc05485810c72) (w 0x2ec1cf842d0776 0xb8c14982c10472 0xb640e3801f185e 0x2e440478306803f)) (q (w 0x16e411c88ab05b2 0x7c56282e905ca 0x156200fc1c7028e 0x1b600f80a511f6) (w 0x30340e38ac50485 0x156205dc0a5003e 0x10c42978b570ca2 0x16403a80f484ab)))) (q (q (q (w 0xac2168255007a 0x95600f80a5038e 0x1d407a842f19b9 0x71c015803d00b2) (w 0x2c201ec01f014a 0x2ecc1298015023e 0xd64142834905a6 0x1b42ee81e702aa)) (q (w 0x7c05d8255007a 0x151a00fc02b014a 0x5ec1818309112a 0x1dc6e0824f09aa) (w 0xf600f80010162 0xf7c18188ff09a9 0x151c2a1865b0a2a 0x401e825302f6))) (q (q (w 0x14bc5ab8559003e 0x5ec4d6851e807b 0x16600f806304a6 0xf402c8dc10a31) (w 0xf62978b570ab2 0x370402cc51904a5 0x2d5c2ac803d02b6 0x7bc02c403d8a5e)) (q (w 0x2d5c2ac803d02f2 0x2ae428c403d8a5e 0x14bc5ab8559076e 0x7c220403d807a) (w 0xf4129817917e2 0xf62978b570ab2 0x3ec0bc84a3182d 0xba400f820480b3)))))) (q (q (q (q (q (w 0x138402c82e30592 0xac2978b570ab2 0x7b4359403d807a 0x18c660822f0002) (w 0x1eda02cc03d003e 0x107c0a581cd1a06 0x2f0c2b48121182e 0x1d1416382e3037a)) (q (w 0x8bc00080591482 0xac00f80631982 0x23dc660403d807a 0x16600f8063007a) (w 0x2772036c1ed0415 0x21ac0008c011076 0x15d43e6806d0ab2 0xf400f80631982))) (q (q (w 0x31243dd403d80b2 0x18c66085750e92 0xd9c660405989c2 0x16400f802b00c6) (w 0x8da02cc01f0056 0x18c1618bf9046a 0x312a036c01f007a 0x313c25f84810892)) (q (w 0x4fc46583b7079e 0x1d66dd81470286 0x1eb2052c13f0b4d 0x1fac03a83c1070a) (w 0x1ef438880a51196 0x33042b88c010d3e 0xf409f800100c6 0xac00f805900da)))) (q (q (q (w 0x16600f85e68057 0x1644b784e10c55 0x2902015c02b085e 0xac01e801f14a6) (w 0xf620680828057 0xb8a02cc85d0ef9 0x3fc25d406d98c6 0xad457b8a71118e)) (q (w 0x2e1c0aa8b2c80eb 0x2ee2898606814b 0xd2a07dc5071371 0xa843de41cd8606) (w 0x231413f83f1066e 0x3384676859b10ea 0x7c01585e6840b 0x82e20688dc803f))) (q (q (w 0x2642117c417049d 0x8de097813305ee 0x1d4c3b084210ea9 0x2fd212ac75d0eb6) (w 0x1384019427f891a 0xa160f48aa88067 0x10e2160c1431749 0x33420a42d9878a)) (q (w 0xc1e0ad822e819b 0x34a19bc4591431 0xac069433f8fd2 0x9ee09d827a8057) (w 0x364a1a4c5710ef1 0x52422843598282 0xd9e270851086bb 0x2872154c39f0551))))) (q (q (q (q (w 0x15e429943858af2 0x60e2bb81828767 0x178416b80d305b9 0x62a16ec11b0fde) (w 0x15c699418b8ade 0x1016181849287eb 0xeaa20ac4890c89 0x90427d44179492)) (q (w 0x90615a828b12be 0x31fa20fc3c502d9 0x3342215c2bd0572 0x48c06440ef81de) (w 0x159c1aa8bc28883 0x1224243842b061e 0x10ac2b343558a26 0x114653a88a08857))) (q (q (w 0x11643e480530ac5 0x22bc1c1405388b6 0x30ec0074383856a 0x2a3414640a38146) (w 0x12260f18bcc88ff 0x1246031801f0845 0x16fc48f83fd11c1 0x4ac15086ac87fb)) (q (w 0x33b42cd879b0f16 0x24fc1a1412b8e6e 0x125e46386dc8543 0x2c42150c2a117a1) (w 0x316c6a3449f890a 0x1da46028b8e8957 0x35c26c44bb83ca 0x35e25984bf09ba)))) (q (q (q (w 0x10c43c5820b0f35 0x2aa2105cc01085a 0x24438f44b382f2 0x24f414644cd8d1e) (w 0x12dc10544d5962a 0xc24216843100be 0x13dc27f838914d6 0x23ac397420b86ee)) (q (w 0x1c7a276c7ed0d3e 0x103434787bb11d6 0x141e05380c48a07 0x66c2d68d6d1719) (w 0x146613089ce8a23 0xefc0478c010ced 0x14762188507064e 0x205c32c850309d9))) (q (q (w 0x19e42e744ed9802 0x187428e84ed0a07 0xe246008309102e 0xddc27b839d09fe) (w 0xc14535842d0416 0x9b440e451d9586 0x1a3c2a987550a3f 0x10fc28f87648a4b)) (q (w 0x2484292840d0d3e 0x300440b861d0a06 0xb400286688a07 0x2a41df8327004e) (w 0x7c10a85030002 0xc2418284310a3a 0x13fc1c883891586 0x10b4105837709ee))))))) (q (q (q (q (q (q (w 0x79455a402794d6 0x4c45378c15188e 0xc3466d80a902c6 0xe241c88a6b0602) (w 0x4c601380011066 0x4c45a180770189 0x13dc1ce83911586 0x207c1bf413186ee)) (q (w 0x300421884ed176e 0xddc27b84ff0712 0x4c60988a6b085a 0x3dc07980390221) (w 0x3ce0df810a8073 0x20cc0b18469168d 0x10c4098842300c6 0x10c40954131804e))) (q (q (w 0x223464841bf885a 0x1b04095437f9802 0x10c4276837f156a 0x13fc1c4830d0276) (w 0x9c21684f7073a 0x7c5a18c8714d6 0x1e52095c3770262 0x774236833709b6)) (q (w 0x463e805b031a 0x47c44c439d827a 0x2ad40d38b2488d3 0x4ac0008c7d073a) (w 0x1c0068077077e 0x10c4098801f1686 0xe245358ac3061a 0x9c10583770722)))) (q (q (q (w 0x2ad458387948257 0x16b45c681590632 0x66c10a84670526 0x98459a41319096) (w 0x10c4098879a8417 0xc3421888330f16 0x13dc27f83890602 0x4ac013842d06ee)) (q (w 0x1a1a098ca6b0722 0xc6634f869d0766 0x1d8a1cec3cd02d9 0xc641ce87ed121a) (w 0x2d7c24c43198c92 0x41bf8ab5152e 0x285c13c875086ff 0x11e401483be8767))) (q (q (w 0x12cc0b444db8646 0x13b41d983188967 0x12cc2398485042a 0xdfc26d884b1922) (w 0x854098800109da 0x300427f80270256 0x29ac1c8838909ee 0xc3418083771586)) (q (w 0x9e2168431060a 0x187430785730f35 0x256c5db84bb0b9e 0x2d2c0ac8ab5142e) (w 0x212c1b283b908f2 0x10c46978a031802 0x8546d58027085a 0x5f447380e08257))))) (q (q (q (q (w 0x11ca070c1591622 0x132436e848515f6 0xa845a6413198e6 0x2eb46f380a3061e) (w 0x36ac013842d0862 0x18d41df4301842a 0x282418784f5063a 0x1c6a186cdab0276)) (q (w 0xc663cc83cd0822 0x1a6218ec2bf0869 0x13dc27f83198632 0xc3418188270772) (w 0x2bc6d5843111ee 0xc3a1bbc219042a 0xc041bb84b90262 0x4ac6d580270276))) (q (q (w 0xbdc17984268257 0x2bc013812b05fa 0xefa095c219042a 0x3412098c4f70a7e) (w 0x2bc23881310762 0x151a180c219042a 0x4ac18083b51b72 0x335c220412b8862)) (q (w 0x1b740008c85142e 0x86421884f70da6 0x4ac6d5804107ae 0x285c32e80c08603) (w 0xbdc1dd884b101e 0x1041eb86dd0602 0x4ac0008dab004e 0x15a40de8b8e8603)))) (q (q (q (w 0x48c0618a03057a 0x4450b880f0cba 0x1b7400080270276 0x34bc63988268187) (w 0x30c42582fd05e6 0x4ac6d5813b0dba 0x4ac00080e10602 0x2c440be8b248187)) (q (w 0x4ae452884e81c3 0x52c0488ddd0b8e 0xaec4ef430188f2 0x2cc408c86a50196) (w 0x10b4180871f0b1a 0x11e40a582150276 0x6d4571828c8603 0x2b8c08743778576))) (q (q (w 0x19ea1bbc2bb06ee 0x1a3c2c683771662 0x9c045813b0602 0x36ac0af86dd0432) (w 0x18c19184790296 0x10b406188330002 0xaf449585688187 0xc06218879482bf)) (q (w 0x13f41dc84710902 0x1fe40af852d0647 0xee4238847902f6 0x4ec06184fd09f2) (w 0x1cda061cdab004e 0x209a1bbc78b01ba 0x35421bfc4cf14ba 0x1e641a385390816)))))) (q (q (q (q (q (w 0x1e2c3c686d10e36 0x23dc33988030ece 0xc3a1c4c47b0906 0x1fe40d5838906fe) (w 0xee423c847102f6 0x10c421682f706ca 0xdfe2658a5c8357 0x30a41dd82510355)) (q (w 0x13f427c84ff0646 0x30c6d580270276 0xc8e09281108357 0xe263c585e30e6d) (w 0x106a1c8c40d10d1 0x86c00f847902c6 0x30c0d583b906f6 0x9343e7830c8437))) (q (q (w 0x132c26784c5188e 0x12421d9c13d1b56 0x15a40d981b91102 0xece09d85130766) (w 0x109e23c83bd04a5 0x11061da846d0a8d 0x1104098c13108e1 0x109a236c427049a)) (q (w 0x14b41d986dd02ba 0x6ac6d5802708da 0xc621d9c21b09ee 0x2684676431991ee) (w 0x31418c442799c2 0x144c27f86dd090a 0x2974623446d88e6 0x144c236813d099e)))) (q (q (q (w 0xed468789c3061e 0x9c09d843108f2 0x2d0c03b80711b56 0x13dc0d580c30766) (w 0x121457d446d8436 0xc3c26485690bea 0x418c44838972 0x278c2b4431982b2)) (q (w 0x5a45d7830d099e 0x11b424183190dba 0x9c09d84310a26 0x343c27b84ff1b56) (w 0x2d0c03b800d000e 0x6ac061821b0766 0xc660c9829c861b 0x492236c4311a45))) (q (q (w 0x6fc02781090d82 0x42609d846d0002 0x256c5a8820511f9 0x6040d98063021e) (w 0xa7418c833306a6 0x4c4220810907d2 0x10453186dd061e 0x1c403b830d1406)) (q (w 0x2d0c003800d190e 0x7f410d83b31a1e 0x10c46d580c30356 0x106013813b085a) (w 0x290403bc4310f61 0x335c66c808c8187 0x43e6768b1a8213 0x270411b83070a59))))) (q (q (q (q (w 0xc7c198413199b6 0x9c005830f079e 0x17c26080a3091a 0x10c41808c3b01ae) (w 0x5446e941ab885a 0x81636285f90cfe 0x86e1bd821909f9 0x17431382a7005d)) (q (w 0x300418f83bb04b6 0x2c0d5830f1406 0x604098821b040a 0x1040138b150346) (w 0x35c02f84c10146 0x421684311876 0xcc2098c30100c6 0xc3c24783b10772))) (q (q (w 0x130405180270022 0x10c461d80d700be 0x6ae0988301085a 0x123c0d58b3d1405) (w 0x9c0988011061e 0x35c02f84c10146 0x10b421883011876 0x9945f8852c8263)) (q (w 0x4c415081e9004e 0x35c02f84c10146 0x10c421683011876 0x4c40f483730357) (w 0x35c02f84c10146 0xc0421684311876 0x1e1c2f1874e840b 0x7c10287350ee2)))) (q (q (q (w 0x28c09882a10356 0xc0406b805f0982 0x17e21684311876 0x2fc455c817917ed) (w 0x6ae0bc82528263 0xeec0d58bdd09bd 0x9c18081311406 0x81626989908263)) (q (w 0x3da14ec1e50921 0x7c191403f807e 0x49407b8b2e854f 0x1242026c04d009e) (w 0xa9c0dc81b303b6 0x7c216813b009a 0x1b7466d808b040a 0xeec27e813111de))) (q (q (w 0x13e12980a9004e 0x2a6334819103c1 0x13e102804f037d 0x3de12683bb09f9) (w 0x1e6c3c5840d068d 0x10b421884f706ca 0xcb41df42058056 0x31c41eb885709ea)) (q (w 0x40b082050a5a 0x3dc02080270862 0xfc4a64205809e 0x23ba01fc11101e6) (w 0xfa088cd290762 0x124400f804d024a 0x10b408887f9007f 0x6fc02781310276))))))))) (q (q (q (q (q (q (q (q (w 0x336c01382050116 0x315c14d8390809b 0x1a4c5c280f5172a 0x22c026803f0de2) (w 0x9c09d81bf040a 0x4c400f8cdb085a 0xfe02780f70b32 0x2534026c33d0601)) (q (w 0xc040f281c8809f 0x9402782650a5a 0x9c0b5816f0016 0x13e09e803f0082) (w 0x3de2cd88a30259 0x78c0ed81b305c5 0x95c34541118002 0x343c3f980c2825b))) (q (q (w 0xfc132852d0222 0x1e52061c04f004e 0x1e52088c43103ca 0x17c21881111862) (w 0x1c466c404f809e 0x6e405c405f8116 0x3cc643803900e3 0x4ec2168431024a)) (q (w 0x402f80c3037e 0x31b2027c027009e 0x4944bf82b1036a 0x9c02f804f0276) (w 0xa340d88ae08173 0x30c59f8ae08187 0x346405c86ed0096 0x17c0278431173e)))) (q (q (q (w 0x2d7c520404b804e 0x2444e840b981a6 0x3ce34c87290187 0x10c438d80c30d15) (w 0xfc02580cb0172 0x44442a404b809e 0x13c0258001031e 0x12e01f8041027a)) (q (w 0x46c1e580db03fd 0x2fc445287990232 0x18ac0f4883d0cc2 0x1b4438d83f70f36) (w 0x13e3b3878b0f1a 0x10b4218839f0602 0x2e6000804b007e 0x34c5208dc11801))) (q (q (w 0x20f409586948187 0x10c43cd85710682 0x18c02787948223 0x10c41cf871b0222) (w 0x12c01f842d0082 0x25bc3ee403f8172 0x69c4798c148097 0x40f4891503d2)) (q (w 0x19cc40188eb0d1e 0x12c38f87bb0aea 0x10c466e842d0862 0x10401f82650a26) (w 0x12e01f813b06fe 0xfc265829d09b9 0xc3c63b86dc809f 0x13242ae865f09f2))))) (q (q (q (q (w 0x138c029804f09ba 0xfc218842d004e 0x14c05284908173 0x10b421884e3007e) (w 0x106a088c04b009e 0x4442ac801f03d2 0x10b4271803f00a6 0x12e025804f0862)) (q (w 0x13c36e81ab0171 0x13dc13285670776 0x4ec02584ff09f2 0x10b4271803f00a6) (w 0xac613404b8862 0x20fc087404f8e8a 0x10b4025804e8173 0x43e16f8712809f))) (q (q (w 0x1b943bd809b0ebd 0x13c3a287290f86 0x49c356409b8096 0x1e64475868b1312) (w 0x200c04d871b0e6e 0x13fc28988f70ce6 0x10c4025804f04ca 0x35c688404b807e)) (q (w 0x14c0258301009f 0x10c4216803f09c6 0x2d8c1d885448097 0x1a1a04dc03f0a26) (w 0x35e59a87150dce 0x1924088cb350ea1 0xafc04680c50862 0x27042b3895f0526)))) (q (q (q (w 0x86c01f80270276 0x2361dd809b0096 0xeec01381090181 0x2b8c14540c1811a) (w 0x20f445280c1057e 0x13d4025803f01a6 0x199c08240c1811a 0x86c01f842d0182)) (q (w 0x30604684f50096 0x192407e82930221 0x10c4216803f020a 0x3f604d804b0436) (w 0x3082079c0d301e5 0x3cc082c13d0992 0xafc14580cb0ad2 0x79c0bc866e81e7))) (q (q (w 0x22dc09b80f305c6 0x30402f80fd057e 0x10c401f80270276 0xeec17b804b0436) (w 0x94404684f50772 0x2361dd808d09ea 0xc0c26881a109a9 0x2a42060c005064e)) (q (w 0x3ce15f82b50246 0x252c2448c0b05c5 0x18a43628575023a 0x26c10d80271096) (w 0x13f40fe804b1322 0x144207ec4f709fe 0x29c07e801101e6 0xfc02080270002)))))) (q (q (q (q (q (w 0xef4025808d1322 0x7f414980d6814f 0x41420284d081af 0x4f40d2828d18ba) (w 0x1ca4373869881e7 0x35c2b480f3009e 0x2fa40ef817f0c92 0x138c01f80530276)) (q (w 0x13f40fe8431085a 0x9c02f80410136 0x2bc0118029000a 0x86c0468991014e) (w 0x26ac0fb404f8096 0x138c02980270662 0x10404d8431085a 0x7bc6ea405f807e))) (q (q (w 0xef4047809b00be 0x264405380af0016 0x13c0be804b0436 0x192406b405f811a) (w 0x28743af40d7856a 0x7a4079c0d30c92 0x8c027805f031a 0x14c05380af0052)) (q (w 0x10c421684e3007e 0x12c04689910436 0x1324635404f8136 0x2e0c171405f85e6) (w 0xbcc2b4805f01e6 0x1a1c0a6839c814f 0xad43248b350ec6 0x4ec0538293057e)))) (q (q (q (w 0x10b4271803f00a6 0x13fc27e821b0862 0x26c025899109ee 0x9c046804f077e) (w 0x1a540d68682814f 0x1cb41e6881c815f 0x34c32480af0dce 0x130c53d860a815f)) (q (w 0x138c029802709aa 0xbcc0258431085a 0x3ce09d803f0ad2 0x23dc0608a5f08fd) (w 0x3cc05782e303de 0x29c03180d70ad2 0xfc09d842d0862 0x13fc27e81fd027a))) (q (q (w 0x26c025899109ee 0x23402783bf0082 0x15a402f8794814f 0xefc05380010276) (w 0xfc029808d009e 0x9c218842d09c6 0x320c283832680bf 0x29c02f82bf0212)) (q (w 0x23427b804f077e 0x10c401f8041004e 0xedc582404f8096 0xafc08482b500bf) (w 0x13c1d884f7004e 0x1d7a046c03f0096 0x192419784d9166a 0xad42ae808d07ca))))) (q (q (q (q (w 0x26c01f80270526 0xec4025899109ee 0xed407e408d809e 0x42402f40a78762) (w 0x13c1d8802709ee 0x34c0e9847e80bf 0x2034264849302fe 0x29c0058157005e)) (q (w 0xf542ee805f14fe 0x26c27180530082 0x15a402783b5076e 0x12c09d803f011a) (w 0x23fa02fc431085a 0xf9418184d103d2 0x10b421882a100be 0x4f404d804b004e))) (q (q (w 0xfc0468569009e 0x23fc3ca405f8276 0x17c00083e50862 0x29e027809b004e) (w 0x134426a866f0c15 0x2ba060c179027a 0xc0c05380c103de 0x403183e505fa)) (q (w 0x13fc046856900be 0x13f427b899103fa 0x13c1d883b7076a 0xfc02080270276) (w 0x26c0258431085a 0x341c2ba8b7c804f 0x18c62b855907c6 0x240f9404f98e6)))) (q (q (q (w 0x225c0af8af705ee 0x1b7202fc08909fa 0x13e027805f163a 0x2b5c2b384ff015d) (w 0x85436e82bd00c6 0xf34208405f83fa 0x156434983e30aea 0x13e40af84ff18ae)) (q (w 0x13e000804f00be 0x1b74480855f1581 0x15a40de885480bf 0x57c15e818f042a) (w 0x26c013804f00be 0xfc029804b0436 0x10c4271839f0082 0xc8a013c13b085a))) (q (q (w 0x187412d403f8116 0x12e0008041902e 0xcf43ca404f9802 0xbe42168431009e) (w 0x9c279842b18fe 0xbe4026404f8276 0xba026c02718fe 0x151402e83b7076a)) (q (w 0xa3421880470266 0x36dc1e78544805f 0xbe4222816b005e 0x85410c8c7f08aa) (w 0x9c279804d009e 0x19146ac8300805f 0x9c279804f005e 0x20f44528aca805f))))))) (q (q (q (q (q (q (w 0x22400084dd1482 0x1154017818f036e 0x13cc215821518fe 0xc02017c13b004e) (w 0x10ac0e08b3f09ba 0xac415d813b09e6 0xbe0138c7f005e 0x10c40cb80710511)) (q (w 0x11e0138c7f005e 0x34c026c0f70231 0x13c1498978809f 0x32c031866d09fe) (w 0x4ec0af895b01a6 0x31fc0178b9f085a 0x13fc026404f804e 0x4cc149837b09f6))) (q (q (w 0x13c0c78ca70512 0x57c4ad80d30196 0x2e7c21685970276 0x1360138c7f005e) (w 0x151424385151051 0x115417c813b0a8e 0xd6c1e7404f8c8a 0xa240db81b5009e)) (q (w 0x13438382bb069a 0x115417c843100c2 0x4ec63f802f085a 0x22cc01380470c8a) (w 0x1360138c7f005e 0xefc027c3950a59 0x76c1bd846f09f6 0xaec0dc80f118ba)))) (q (q (q (w 0x10b40c78ca70512 0x2e7c09d815f004e 0x10c40268c010096 0x31fc017815f085a) (w 0x9c02386450276 0x31fc38181bf005f 0x18ac0964047804e 0x12e39b801f0e36)) (q (w 0x12c3de84cd1af5 0x10c40238001003e 0xb8a023c02f085a 0x11c1638569037a) (w 0x11e0138c7f0276 0x12e50f81c113f5 0x1363cd83890ea1 0x462029c20b0f75))) (q (q (w 0x34c41e88a506ee 0x10c4216802f008e 0x11e218804c805f 0x24ba026cb470001) (w 0x17626e84df0952 0x1740f482f906e5 0x1114017830103d2 0x1c620d805f804e)) (q (w 0x1e2c3cd82ad0cc1 0x34c03880768113 0x191202fc05f0002 0xbc013805f14de) (w 0x5f460a841a80e3 0x1c41de875708ee 0x17c322802f02ba 0x48c4914071804e))))) (q (q (q (q (w 0xc041428dae80ef 0x34c02f864500e2 0x17e01780270862 0xbc0f78aa90c89) (w 0x102038c05f004e 0x17c6e0842d0862 0xbc12e802f0186 0x174000404180e2)) (q (w 0x7bc03884450082 0x17c00f802f004e 0x1702013c4310f2a 0x9c09d88c70852) (w 0x10ec6a288cc805f 0x232431c84f705c6 0x377c39783b108f6 0x15c4013802f158e))) (q (q (w 0x1fb44f685668083 0x20ac319804080bb 0x1a7c3a580910ff6 0x4ec02e802f0e5e) (w 0x15d42b88027027e 0x145c28d87ec8083 0x2b3c02087bc80bf 0xbc56383b107ae)) (q (w 0x15c42ba805f00ba 0x9c09f813b085a 0x10c44a8879a8083 0x1e6a02ec0270276) (w 0x9c218805d0a36 0x17e2a5808880bb 0x22fc3ca40718a2e 0x10b421880710002)))) (q (q (q (w 0x1c6013823900ba 0x2b1c1e086611a6d 0x9c216843100be 0x2fea02ec05d0082) (w 0x2e402fc211055e 0x1042168027144a 0x322020c07100ba 0x31a02ec0bf076e)) (q (w 0x8cc27d83b10776 0x48c013805d0476 0xf34343405d8082 0x10fc5da89a70702) (w 0x20f44cd85e1114a 0x2edc32480d3102e 0x256c02e804101a6 0x9644ce4071885a))) (q (q (w 0x19240698bb7166a 0x2cd40a6408b8526 0x13ec14983650116 0x152c28d88c70ace) (w 0x4ec216864900e2 0x17602e8041004e 0x145c02080d30cd9 0x174017895b004e)) (q (w 0xaac3a5402f885a 0x2c3a02ec8e30d4e 0x178c3a440718a36 0x14c38f408b9b0e) (w 0x104216804680a7 0x84409d802f00e2 0xe40854047804e 0xadc546828a8073)))))) (q (q (q (q (q (w 0xbc02080d3008e 0x167c3c5408d804e 0x22940468c668137 0x1c402080d3107a) (w 0x10b409d8027005e 0x145c453868e814f 0x1cec14d80531a2e 0x34c38f87550f7a)) (q (w 0x104017813b00e2 0x14e046842d004e 0x2be27d8365068d 0x1cc4389808b0e95) (w 0x2bc06985171276 0x205c2f08053014e 0x4ec038804701a6 0x10b40138041005e))) (q (q (w 0x2fba017c08d0862 0x1060178027041a 0xe4313882b051d 0x9bc047812504b6) (w 0x146c6978c0704a2 0x18e427d8a010476 0xac1068aef0082 0x4ec013802f003e)) (q (w 0x14aa013c431085a 0x283c0f0402b83d2 0x12b419b84b4805f 0x24242d98a2c8073) (w 0x11e04f87248083 0x14e6cc801f00c9 0x1c628b89f10801 0x1c6a045c47b08c9)))) (q (q (q (w 0x2dcc144408d96fe 0x25e15c8211012e 0x1ee146807b0511 0x5040a28cf303f5) (w 0x2be67088fc814f 0x102405cc63f07dd 0x1ab414c8750817f 0x21d450a89528183)) (q (w 0x251c5aa40c38b36 0x32648f887512a6 0x29e206bc8010e3d 0x1462079c0070b2e) (w 0x13f436281fd013e 0x1db43a787851322 0x2c17b8011002a 0x1a9207bc0d305f2))) (q (q (w 0x1cb207ecb3114ea 0x10843e94105813e 0x1e9c3f187b70fb6 0xc5c2f785928213) (w 0x2dc1c382270102 0x291c2ce806b0b2a 0x1b9c00d83c90236 0x118200dc2670122)) (q (w 0x5cc23140218042 0x2294525406b82ee 0x2de44681ce8103 0x1d02085c57111b9) (w 0x1c9a088c743087a 0x2154000411d978a 0x4b642589368257 0x2fa2098c2af1625))))) (q (q (q (q (w 0x2614143413b8946 0x10bc3aa41458a26 0x2bc4405830e829b 0x93c1438c7882bb) (w 0x3741f9415f845e 0x5fe00f838e82d7 0xa0c34381fd1735 0x7c415858f131e)) (q (w 0x1cc4069856d0302 0x7c36681610c86 0x7c06e814c831b 0x124400f8731031a) (w 0x124402b89ca829b 0x7c3a9814d0d9a 0x10242a685d2831b 0x128403384b71516))) (q (q (w 0x19d419a863d0006 0x13944fa875b0afa 0x34c11f87610896 0x643a986cb0e9a) (w 0x7c3aa875d04e6 0x60464b822909fe 0x952033c1610c86 0x325c22589f50c0a)) (q (w 0x19e00f80d300ce 0x112c4fa8ab10eb5 0x7c3ae80d30ec2 0x325c3b0836d00ce) (w 0x10bc00f87530eaa 0x1b340a6818d0922 0x72033c01f0ea6 0x222424b401d8efe)))) (q (q (q (w 0x1f1c63a879e829b 0x636229844d0f5e 0x2cca0d5c3fd0651 0xaa0d6c01f01a6) (w 0x82400f80ab014e 0x15c0b081df0c22 0x23ec00440a78922 0x58400280a71752)) (q (w 0x17445c41b580ae 0x6fe4bb81b792b6 0x6fc1cd86f906c5 0x49421782d10f06) (w 0x7a42d586e31576 0x19c00f81b502fa 0x140538ba9000e 0x6d602b816103be))) (q (q (w 0x16e400f82871899 0x1e0c1278233046a 0x29c0da8161085e 0x265c07d8992837f) (w 0x19c0df81b70b76 0x7f4129808f000e 0x584053842f049e 0x83411a815f000a)) (q (w 0x58400381b5049e 0x1ef207dc1611a72 0x586541818713ce 0x1cf439986c70b61) (w 0x5860fe80d302c2 0x1a620dac0fb0001 0xdbc45283a9131e 0x29c2178053003e)))))))) (q (q (q (q (q (w 0x170c1d541bf836a 0x1cc217873a8393 0x6da0e7c01f01a6 0xc3c0838515140e) (w 0x13745bb81250376 0x2c0b0833b0982 0x1c0338cf3003e 0x6d407d8063000a)) (q (w 0x1844053842f0f06 0x132c5e1410797ae 0x8340048bd7020e 0x223a083c61119e6) (w 0x2a0c3de869f0126 0x58600f80d3024b 0x5840ddc1cf0d09 0x218c1108287118e))) (q (q (w 0x1c033815b020e 0x6d40538053000a 0x31041b18611085e 0x4940dd415b8dc6) (w 0x7c069886302be 0x14c002800700ce 0x49630881b5014e 0xb44212803f036d)) (q (w 0xf0455d851506a2 0x12340a983710df2 0x3144083813d1572 0x31041b1815b024a) (w 0x19c053801f0dc6 0x10bc0da8005000e 0x2b40d6403f8862 0x3ea01fc03f037e)))) (q (q (q (w 0xfc03140ad8862 0x14665403f815a 0x35ac03c8598815b 0x1ad203cc2151322) (w 0x3ee06985750ae2 0x41e002805519f5 0x137c0028b1f1829 0x2fc442a81b3034e)) (q (w 0x12ba092c8bf03d6 0x31fc5b5415b9536 0xb84631415f8ff2 0x2b720b0cc3f117e) (w 0x5842468c01023e 0x5820d3c2e909be 0x176a0d6c2e917e2 0x6d61f3854b12b6))) (q (q (w 0x6d407e843100c9 0x6b460088bf0526 0x7c174811f034e 0xacc45f41a78a96) (w 0x69e17481a70242 0x6740ad8cb5154d 0x6b6048897282b7 0x1caa0dac33f0b41)) (q (w 0x434d801f16f6 0x742b641b7867e 0x1d8406987c70dd2 0x291200ec70d036e) (w 0x2f1a0bbc1770a6a 0x6745e98aaf00ea 0x7ac0d34075803e 0xa4011882c834f))))) (q (q (q (q (w 0x4f40bd8b2c8047 0x1ea42188796836f 0x6ee19f8677013e 0x6ec39586410329) (w 0x20f4452801d0f92 0x2e243dc41bb867e 0x73e3a380dd037f 0x2f20ddc1b50376)) (q (w 0x3b43a340bd8812 0x1f2406880dd0d72 0x6d40dc81bf003a 0x73a076c1bb027a) (w 0x3b400e81bb171e 0x1f8a076c1b50f02 0x740dd80ed03ca 0x7741af84b4803b))) (q (q (w 0x6d608f8c0c81db 0xa6c45c84131159 0x5f40bc84768377 0x28cc13b89ce837f) (w 0x73e16b80d313a2 0x94a0f9c4d7125d 0x7c37b816302fe 0x9d4106802a82ff)) (q (w 0x6dc26f402b9976 0x7ee14d8d6e83ef 0x22b20ffc163045d 0x138434c42058816) (w 0x15c434f85750d3a 0x4c428d8bca8413 0x7ac0f381e30706 0x2f4a098c2b517d2)))) (q (q (q (w 0x1d2105c2f905ea 0x7546474075856a 0x1124105819d005e 0x2ca403a84a70f2a) (w 0x33ac5e4819d0512 0xbe0f58131056a 0x1d639488a513d1 0xa2c06588f7107a)) (q (w 0xe0c01782350a42 0x19415a81eb03ce 0xbe15a82e3003e 0x7563c285751335) (w 0x4c4017818f0581 0x25642e2402f803e 0xb8a098c0630e52 0xad400f82c10362))) (q (q (w 0x187447b86f28437 0x32c20481190fde 0x6f44bf8a2b1786 0x1945f481c30362) (w 0x70e10d82b5003e 0x144c5e488c30275 0x13840e182b5003e 0x22d40fe81308277)) (q (w 0x48419580ff037e 0x33e4270854707be 0x6040be8399005e 0xb940e1838317d2) (w 0xad409d801f155e 0x5f42a141318a42 0x70c098838317d2 0x437))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(13,36573769570985773218627609),(14,1982578),(15,1581239),(16,108202698242202386500862036),(17,1058448728514551943),(19,1990871),(21,8966203114341933703343),(23,1139528366422450351),(25,139104932995288),(27,284758249185828961997027688494),(28,1058470170803470504),(29,8117544776917985763467),(30,576529477887778875),(31,136903090692231),(32,7158160958848662446218),(35,1035927976699158551),(37,1139547611231649965),(38,127005875183766),(39,1135043461982658740),(41,14362820694),(44,16711999683),(46,1135009371148263485),(47,73753441096003036688851100),(48,136905372786861),(49,1425454),(50,14362787926),(51,7896138809285666750528),(52,139104396075184),(53,1612345298024603689),(54,8412584595155787833512),(56,1121529913650462901),(57,70374851797017),(58,1932176193751801882),(59,7084360458009570361490),(60,8966135553199758074039),(61,8043627195683057139855),(64,28790186013),(65,576511335945920571),(68,1135043460170629272),(69,1612416770911297606),(70,12618500788002036047954),(75,626471413319597515073155195061),(77,138553096519773),(81,8670951612624034693288),(82,579424854020289055635369484460),(83,113812004331655),(84,8633913992245639692430),(85,131953946189999),(86,8634008573885799587975),(87,119859250954267),(91,8892371099849449701553),(92,414381199000289302),(93,76473745663680669208248497),(94,9334597487985141751864),(95,995345550931083286),(96,927847086824071227),(97,86747548793258855467769882),(100,8458391268877788209022059355234330),(102,86441885870143326432542749),(105,1572993),(107,981886985562406939),(111,73450656238788712510881960),(112,1040455770481967273),(114,8966176081197418266670),(115,1135009920837574749),(117,270248416054059030),(118,8670987641970541060266),(119,986391134678147211),(121,73148055709374399720423559),(122,981883686357368922),(123,9150679552930220605627),(125,15704531050),(126,1288129559455817815),(128,133602945179798),(130,1116992771199787031),(131,8486434621845811880075),(132,916148777938759212642279800882),(133,68727262249052),(134,932354536085250214),(135,9150449853955188408377),(136,8634112156672665083962),(137,19194404886),(138,396364600662482970),(142,8634112154473641828406),(146,616566985978863318833261101231),(147,8590417949),(148,282280554095039643588122443794),(149,8486322025807008301209),(150,601709890642776143012215996550),(151,873792345753075846),(152,626472924550573439061109203096),(153,124804368777350),(154,9187564022332639903798),(155,873791246241448070),(156,873793445264703622),(157,9335174031209274024123),(162,626472924476817991813362712770),(164,107214464712872),(166,1139531664017686696),(167,15571148995),(169,136905574195369),(173,9298240006267967332527),(174,73450914551760238665105602),(175,75264524642111064458494120),(176,72844901917263758749925537),(179,1135043461781241973),(180,819750800968704134),(181,1558295504352788539),(182,544999332760977464),(183,1035927981128999046),(184,864774697312247872),(186,9335137998015349399721),(187,3874266664375648010297),(191,127005874454574),(193,8892393559568301957176),(194,129206173704365),(195,9298212957725321977899),(197,563016481593196636),(198,1666464917665529957),(202,8412557571358933221526),(204,9335146982671662899357),(207,1058470171138973835),(209,837765199746654346),(210,1053937981860438154),(211,8892199941072168656987),(212,1053944579064422538),(213,4908922549543367785345734207529010),(214,30239724224537),(215,7707632599820903803469134247395394),(218,869290946692620441),(219,8634125667475641458857),(221,117270416639045803012792379),(223,127006882013353),(225,1139528366422450349),(228,1932092624492707862),(229,20268302378),(230,1053962173196869770),(231,292766415130648598),(234,136352528826456),(236,9298280512273448853643),(248,4949509651067026421044859769364655),(249,72846525437937515333279914),(250,1080994214576505000),(251,8892384588107202551977),(252,76473745663674068514472104),(253,940909693458729988909940875323),(255,1121523313359118511),(256,1288161449454264379),(258,1747451637243011138),(259,972877035851686038),(260,106113073684504),(261,129205704024239),(269,626472923665098186780384329880),(270,1089973376620331187),(271,76473745663672971553325268),(273,981902378725490711),(279,136901748514982),(283,73449143448125039587704966),(288,76473561196225635710099634),(289,131953476337832),(290,1040445325121503367),(292,4722659247084544401430),(302,139104396075177),(305,11476000790),(316,1135020366264541245),(317,134156727894237),(319,136905372328105),(322,132506654728361),(330,1062978719843836079),(335,136905574113449),(337,9150666044331636736156),(338,1121523314097250473),(340,103371201177185291808202822),(342,136353267515481),(358,139101979648157),(359,1558304301049856011),(364,1585337445699518551),(365,8486524694388450672815),(366,4362567702),(381,220458792943682),(389,9187564043223696842922),(394,8855306449076593483948),(397,4612203982418153529366),(398,76473524082046261934661766),(402,8523413693231168536710),(404,3408000),(414,8892204445222357557421),(417,1058448728514699406),(418,1080966725443477638),(420,193522435842136),(421,1053962173263995018),(426,42041886288398561291628534474988863675),(427,58827831894045),(428,9187564028380759531673),(430,8412526041763293757582),(435,76473745654670720771915970),(440,16175169705),(441,873798944836411561),(442,873798944970449034),(444,14161469587),(446,981902380739747986),(449,9334921798841533825192),(450,532536),(466,108202698242201286385262615),(470,4722884429266077171738),(471,1042415336882693115867868577814),(487,9187505488733838868674),(488,12618090910408166268950),(489,1022419930287661190),(494,136354006221005),(496,136354006220952),(497,819754099772031030),(500,1094503917571096749),(502,1666430276136091730),(506,932341891634372743),(508,846816881224440323224990384150),(509,9335174031210683580598),(512,9187577560622870315190),(522,1121524965713928361),(523,5131994359914411246737367526473750),(524,37480390175752495332605980),(525,12886401198),(526,252231819058167830),(527,544999332760969272),(528,111829881547431942942285874),(529,12886401071),(531,981870484700749866),(533,9335151504415446753448),(538,73449401725068867697614982),(539,576511335945920541),(545,265739868960014362),(547,517963990832963606),(548,16242229475),(549,16242262243),(552,10552654620529410121815),(559,824242854582894678),(563,68727262109756),(564,869290946961055897),(574,517963990832963609),(584,1499310),(586,1080992019110232232),(587,9335079442970366541992),(588,1117024664621220008),(590,12684623937),(591,1085494518957334697),(593,9335174031211019157681),(594,576519582752784426),(597,72846414689889391246917725),(604,1085494518957662409),(605,1085480772444741805),(611,1058458625931321514),(624,139104932995265),(632,13825163350),(642,238050106335258),(644,1860055371688263706),(645,1085494515534741673),(646,136905372786904),(647,37481017459632091190280244),(659,1139543762806513837),(670,8892393559566422908984),(679,1597582),(684,1026921332435419304),(688,842269349196906635),(693,108203104088588605979025455),(694,3539072),(701,14351864145614343323654),(703,14315123789751604543522),(705,15089733908562725388294),(707,21139677226),(708,3449143),(709,3154427926),(712,7896048723000072126550),(716,133603213631638),(720,1048602),(722,119309226450998),(724,1116992773347090489),(725,1089973376687399081),(726,846779546028261515),(727,576524531696156754),(728,4722816879120628441122),(729,100617059246215),(733,1135024764043100249),(735,576524531696025650),(736,139104932790453),(737,3514711),(738,2029367053930761338902),(740,3547447),(747,596758131740044746872449204366),(750,106115489980585),(751,80273610948709),(757,1558296054712582203),(758,8633923006042299809964),(759,3187015),(763,224307083640898),(764,1035908187906162790),(766,1139547609687883957),(767,68725584355353),(768,1103511113872875695),(771,9335151511563211866289),(772,38689869393186286190911510),(775,3383643),(777,73450656103665879947215002),(778,3514715),(785,3514721),(786,702641815480746012),(788,1116972981198831736),(789,16913121409),(790,1135026965750415424),(791,3449191),(792,3481959),(796,133604757184693),(802,15705358563),(803,139104060407989),(804,1116998272919207993),(805,287236849531992808752303956010),(806,76473745663672971284521112),(809,1080969475833340076),(810,76473450479738993235148974),(811,9335169514413695025309),(815,16376553667),(816,8389353560),(817,4243161012903638163478),(819,106115422724249),(821,68916815340722098231640220),(824,824229104579993626),(825,3440768),(826,3473536),(827,1048598),(832,869298644482007192),(849,131953543487662),(863,1139544312226742453),(866,819735405792378934),(868,837749804301860922),(871,9003105606939157643476),(873,113259496685702),(875,963869287847886934),(877,981864992377716826),(883,30790016974873),(885,28790415415),(888,1135006073687965820),(890,1288168046524317820),(894,103910023561281),(903,1103507265045233832),(904,1135026965348057115),(924,963872582959571002),(953,3800277004654618165270),(1000,139101174235293),(1008,1121529364297031849),(1015,3383583),(1018,2941231),(1020,1026919682631073959),(1021,157236270161942),(1022,10552654622728702066710),(1025,3449209),(1030,8412692696941886718105),(1031,873804443132747949),(1033,2892063),(1034,2891798),(1035,3383424),(1036,3088695),(1037,576493191252230170),(1038,576527280542253112),(1040,47834259308566),(1041,75264524628593670654361794),(1042,15839617219),(1045,3547423),(1046,1058448728514674830),(1047,1360143716006092842),(1048,9335174031211019157671),(1051,1094478076094898346),(1054,3506304),(1056,25841342136342),(1057,1288079527045980215),(1059,19193880635),(1061,8965991420966902775942),(1062,1062978716488294539),(1064,139104596893867),(1065,562985691508981786),(1066,8486322025807343861928),(1068,1139547611231568050),(1069,1139543212648317130),(1070,136905372786883),(1074,1139513522008596634),(1075,963850593868234838),(1077,132504104542368),(1080,981886983817895994),(1081,4722780864069048614938),(1084,1139535513248047272),(1085,100616656593031),(1086,1134987379708313724),(1089,3481903),(1091,316949224343213723158590046230),(1093,3449175),(1094,132506654875817),(1095,70374851567638),(1096,391843957598208026),(1097,188030850195478),(1098,977398781112287406),(1101,1139516820342284448),(1103,1040432131183337622),(1104,1117010367546597430),(1105,3416445),(1106,3514655),(1107,136905573982361),(1108,1121529912374952103),(1110,213311967363138),(1111,16980418748),(1112,139104933011672),(1114,1139516821147631770),(1117,1058448728581857446),(1118,1062978718233223343),(1119,132504104698031),(1120,1139547611231699122),(1121,9335174031210683621558),(1122,3416411),(1124,1135044010932404326),(1127,1139547611231748312),(1129,7084369463005371957271),(1130,1085494517078286505),(1131,136351656714294),(1133,48384350666777),(1135,8486484121853924925523),(1138,8389140509),(1139,15503745190),(1142,136354877939814),(1144,932347939015483531),(1147,16644964481),(1151,132505715417264),(1152,1026919682631098536),(1153,129206173802669),(1154,16174678121),(1155,3449203),(1156,100617461899411),(1159,8486484158686758821927),(1160,1135037413930401964),(1162,8892366571509669814442),(1163,1094498968627798197),(1164,9335169527061300076717),(1167,3416435),(1168,1135043460169924701),(1170,1121528813870129327),(1171,6973711533059362496566),(1174,3947873480190435123238),(1176,9335174016363987919017),(1177,132506923311277),(1179,1058448728716075162),(1181,8590680123),(1184,175929981149239),(1185,1139543212648317098),(1186,626472924476872039954143109290),(1189,1116999922856960055),(1190,103915594293390),(1191,96218677321870),(1193,11585073225236054728730),(1194,16644792440),(1195,132506990731465),(1197,138553096110173),(1200,4722776358820086472733),(1202,7084252354570109820987),(1203,8412710712439907877058),(1204,131954281717937),(1205,9150670557827942875336),(1206,8412692695292619317442),(1209,3154460694),(1210,8670902071379067289734),(1211,131955757875289),(1213,16712106089),(1214,1094477526070542490),(1217,139104060383445),(1222,576510785988304918),(1224,1094498968359362743),(1225,963872585039945786),(1226,414381199000559638),(1227,963856092365529116),(1228,563016481593032760),(1229,8590688344),(1231,68725584314442),(1233,2547734),(1234,30790016974870),(1236,1288079527045947421),(1239,136905372786864),(1240,106115489833113),(1241,414381198463688726),(1242,72846340898429289400500397),(1243,134702725243050),(1246,1121515066753458342),(1250,69520872489724782211874950),(1252,136904701575337),(1256,8590147606),(1260,1040455771689918624),(1264,1950088878576943126),(1266,1058472369826644083),(1268,157236001693722),(1269,9335174029561348718773),(1275,134702725243034),(1276,1139540460647653546),(1279,1711436585662898236),(1280,1121529911972389045),(1282,102816485294234),(1285,136353267761217),(1286,15090724729621026455562),(1288,123617277192009961460531234),(1289,972895731106496535),(1291,8412557569709195894923),(1295,1139547611231649980),(1297,1121530463339176105),(1298,106115020071065),(1300,12282150963),(1303,70126220951324129169359015),(1306,85218325913682),(1307,8458081755156015649691427482067026),(1308,4722776358819750961181),(1309,8590680093),(1310,1139544860908806301),(1311,7158129430352400441490),(1312,16913399937),(1313,1666466560019808338),(1319,1085473625619144864),(1320,1080992565912002603),(1324,1139543212648267957),(1325,9335079443521531822237),(1327,1053939631262097546),(1330,7158178974346683531402),(1331,1103500668109529238),(1332,1040455772025577647),(1334,1139544311555645621),(1335,127005875314838),(1336,1139516821147566234),(1337,9150639005139001679915),(1338,19193847863),(1343,846779546028187787),(1344,1058449279075721355),(1345,8389140539),(1346,70729097265498520244568235),(1349,4722884447410435317786),(1350,1269888),(1351,133603213631654),(1354,9150454359204419666040),(1355,8560329705972183711912),(1356,1085496717980852429),(1359,7158178974346951868550),(1360,9187505488733100589209),(1362,136905372664009),(1366,1139547609687875765),(1367,8929070911221921120426),(1369,842273746773524627),(1371,1139539913106366621),(1372,136905372663977),(1373,139104933011688),(1374,132504104591520),(1375,14429896758),(1377,133605831155925),(1379,136905506881717),(1380,8707921674059747000488),(1383,1121529911972421813),(1384,1966299),(1386,14698332214),(1388,7158178969948368552070),(1389,14563647579),(1391,1135024762164027481),(1394,8670987639222433071242),(1395,136903694917813),(1397,1058449279075868826),(1401,12619041175976855396434),(1402,121510666248348),(1403,1139516821147631786),(1404,1026942225639629000),(1406,76473450479740094625972418),(1407,851282596369686674),(1409,1094477525197996179),(1410,864776900630986900),(1412,981904030141407378),(1413,8486322025257252274310),(1414,71032915207958055708082318),(1416,1044962122311000233),(1419,1094478076094660755),(1420,3506241),(1428,103366643761299),(1430,8633913992795529773222),(1432,19193880605),(1434,4362567736),(1435,1103514961828012178),(1436,132506990272685),(1437,1117010367815032890),(1443,127005875363990),(1444,7158124910807975280774),(1445,8523413684433464967302),(1447,1040450824424702118),(1448,3154460698),(1454,9335169527061367193779),(1455,132504104689837),(1457,1139547611231699154),(1459,1117012562409136157),(1462,13208620921142909927527),(1463,139101174456480),(1465,626471413319574997075018350763),(1471,1540279456911474743),(1472,113262181187611),(1474,837768498281513018),(1475,8412526042313250930856),(1477,73449401725068868234485894),(1478,7158183480145401471146),(1482,864790096045736000),(1483,58035339234529919429312576),(1486,824256600088977543),(1487,102816283992218),(1488,1099011912359174291),(1493,139104395583661),(1494,1139539913509134509),(1495,1139539913509036205),(1496,842269349196808334),(1500,837755298839748666),(1503,1135007167897362486),(1507,106115422920864),(1511,564558995484809328130700501135),(1513,1058470170803527855),(1514,1040445325188653191),(1516,68727597654103),(1517,1085496717980590253),(1520,6936818045462370459823),(1521,130303873360038),(1524,139101174456496),(1525,1085468127255666827),(1528,136905372336297),(1529,4362526745),(1532,1139544862318485692),(1535,1121523315976298665),(1536,16913465473),(1537,9150404799260976144438),(1540,136353804386393),(1542,106114617516192),(1543,1117005969499889721),(1546,96768768655499),(1548,128104850071694),(1549,846779546430816403),(1550,1094477526070583465),(1551,58639839069354975732777094),(1553,76473598022154291630325941),(1554,119311374590104),(1556,9298276039463032750258),(1557,13208386729564038815782),(1562,1058470171944280203),(1566,626456299680560257235109888134),(1567,16175112368),(1571,9150666051479267508390),(1573,8707921672960638042284),(1575,1121523862846480534),(1579,1116991675178483832),(1582,981870491076845706),(1583,121506840666264),(1585,68915893012529460567990440),(1586,132502896615595),(1588,1085468127255675049),(1591,9335137998014611202235),(1593,1139543211641364653),(1594,13651113095330339184727),(1597,8966153550553756868782),(1599,124806650757288),(1600,8412557571359201657000),(1602,106115422871725),(1603,133605830647955),(1605,8043694750228364476572),(1606,8670843516337842946223),(1612,8412557571358731862166),(1613,8412557571358731853959),(1614,9335151512112900571313),(1617,15791237168294584082458),(1619,842270998598623371),(1625,70729023424472431063023751),(1626,9298240006267967250602),(1627,1121528814138876109),(1628,70729798237268071574225031),(1630,8523422685585472848022),(1633,563016481593065532),(1634,601692661014597148005957599258),(1635,8671010152272834715817),(1638,11437499272096421175318),(1639,1139513522210095258),(1641,100617059377302),(1642,846779546028318867),(1646,113261778665640),(1651,100617462005907),(1652,9187564043226314096814),(1653,1139544861982597307),(1655,16711065705),(1657,1974501),(1659,70730203930466475263279151),(1660,117659959230487),(1667,1035926881885814886),(1671,133603750527158),(1673,1288061932712206361),(1674,8966176069101918019757),(1676,130304678666394),(1677,7932973744041330139274),(1679,932341891634348167),(1680,1103488573884522677),(1681,70729761343779924155121798),(1682,16711065689),(1683,1558296054712647739),(1687,138555110088899),(1693,127005875183751),(1694,837770148085809267),(1695,1040455772629491847),(1697,9187573055923462799541),(1698,13208337187768711438383),(1699,1135035763588415581),(1702,1914089222441812010),(1703,932341891634380939),(1706,16913227900),(1708,136905574195431),(1709,132506923409584),(1710,9187573052624927580329),(1714,1085496716705767594),(1715,132506923163821),(1720,9187527987488173162550),(1721,1022423230030520473),(1722,14698594390),(1724,1837523629521952834),(1727,8523413689380864647334),(1729,113813010628679),(1735,532540),(1736,9187523509178924023961),(1738,981884782445805633),(1739,14362034262),(1741,1121528813870096557),(1742,11807033199947460640833),(1743,127008962429102),(1746,932341341543014539),(1747,1135007167763120182),(1750,8707921672960839467182),(1752,136355549544630),(1758,12885639232),(1759,1121529914053157045),(1760,136905372475561),(1766,1116991675178483841),(1768,9150670534185087017089),(1770,16644964374),(1772,136354072633434),(1775,136905507012789),(1776,93698687838172068329078806),(1778,990912328102002771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c09f81f517d1 0x13840988ceb005e 0x2ab41318aae8263 0x33e400f8063056a) (w 0x4c409d801f005e 0x2abc3518be88263 0x378209dc2b5003e 0x21042ce81810b12)) (q (w 0x9020fac1510236 0x33e210dc51b0422 0x6c46d4221803e 0x3e40fa87d70037) (w 0x2dbc03182b50242 0x7c03281311812 0x1a52113c221005e 0x18c15a822703ea))) (q (q (w 0x1c7a110c221005e 0x235c3418073085e 0x88400f813100ca 0x88600f82210e36) (w 0x31bc44684970bd9 0x187421c87290812 0xad4457811b0fde 0x300c11081c3005e)) (q (w 0x7c396857500ca 0x89e00f8cf90262 0x6e00d847d0f75 0x195c00d84470d1d) (w 0xbc032812101f2 0x89c110845d003e 0x86c00e81311812 0x6c44683828037)))) (q (q (q (w 0x7c67c82210386 0x6c67c8dd48037 0xad4172801f0262 0x1c4a00dc02f0002) (w 0x18c352872706ae 0x29cc2708a50805f 0x18c4b9813180c6 0x4c42b881868387)) (q (w 0x1bc2098c1c701a6 0x21ac5e381878ae2 0x86e0698a4f09c2 0x34c10d8b6f1801) (w 0xb9c05d8aae8437 0x290447b82b513d6 0x34c00f81310436 0x9c557421b8302))) (q (q (w 0x23dc15a801b13d6 0x604069801f1482 0x1a0414442218262 0x4c40c086e703fa) (w 0x89e05a821b01a6 0x2fa40f78c5f092d 0x1f346008af714e2 0x99c05a821b0302)) (q (w 0x34c110813116be 0x15c43ec4227844e 0x61c0a8830b047f 0xacc17181ef0b16) (w 0x2d7c11384e10242 0x4c4110821b0302 0x822113c0b501a6 0x89c06981c70002))))) (q (q (q (q (w 0x9061578186844f 0x7c46b85710269 0x434f413581a6 0x754406424d8ae2) (w 0x132409080c50782 0x27e4119840901fe 0x2fa40f78383092e 0x13845388af716be)) (q (w 0x93406982b5115e 0x27c0328091011e 0x86c1108135044e 0x34c00f81c70302) (w 0xac412040ff8262 0x824069412181a6 0x20bc3fa856a8263 0x7c2b8872e826b))) (q (q (w 0x25ec09a41d581a6 0x82604f81d4826b 0x74104802700c9 0x16dc2c4824b026a) (w 0x8fc0ea882f02a2 0x30040c382351ab2 0x7b40f781fd003e 0x4098420981a6)) (q (w 0x235c0e380910437 0x886069801f09c2 0x9c2258c9d152d 0x3ec1108208844f) (w 0x71c0e1422181fe 0x3ec104801b01a6 0x70e11080d301fe 0x373411a801f044d)))) (q (q (q (w 0x34c0f781ed09c2 0x17140a888ed0386 0x82427088d70442 0x3fc0e3801f01f6) (w 0x1c3a0e1c0d303fa 0x29d4032420988b6 0x89e0e18a408443 0x297a119c6a30439)) (q (w 0x27ac5578b37001a 0x2ec069801f0c0e 0x7c47b80bb0466 0x89c0e181c701a6) (w 0x70c17180d28387 0x89e2ba87488387 0x7c67b842d0441 0x9f42ec88a501a6))) (q (q (w 0x7f40e1829301fe 0xb2427088d7044e 0x70c069801f056a 0x5446cd823e8443) (w 0xa4c139892d05a6 0x1d2a119c1d51802 0x24412642418ae2 0x223411f877304ab)) (q (w 0x3fc0e380d30242 0x95e0ea81c303fa 0xb1411f888d030d 0x904496823302a2) (w 0x34c11081d504ae 0x70c118829303fa 0xa7c63f422181f6 0x1fc2898b630c8a)))))) (q (q (q (q (q (w 0xad41638aff043a 0x34c00f88f71482 0x70c110807f8462 0x33a46ef844a8387) (w 0x137a10ec01f0902 0x9542c540b7816e 0x1af2110c1d5038e 0x54411042318ae2)) (q (w 0x33a410e80b68443 0x2de069801f0902 0x2dc11f81511081 0x2440e380ff1802) (w 0x93205bc1d50262 0x2de0e380b7016a 0x45a10ec4fd0039 0x15d43c242338186))) (q (q (w 0xb1c1618dcc849b 0x3fc4b9425581a6 0x138400f88d70122 0x409880d3016e) (w 0x32c45a40b7838e 0x34c00f8b51005e 0xbe0e180ff038e 0x290212bca8515ed)) (q (w 0x3fc2c34259816e 0x192c27f813484b7 0x28bc2394135887a 0x26c40d6813084c7) (w 0x33c35b80ff01a6 0x71c0e182570e8a 0x80c22180b701a6 0x2ec00e80ff0e8a)))) (q (q (q (w 0x71c0e18257016e 0x2ee06982e301a6 0xba12bc14f0eed 0x2ec394402f81f2) (w 0x2ee05b80d3003e 0xb2400f802f0d49 0x1efa017c0d30176 0x230400e81351b3e)) (q (w 0x7c22a87c10e7e 0xad40e180ff038e 0x4d601780d30176 0x23042898a2303f1) (w 0x80c12d827c83f3 0x4d40fc801d0e8a 0xa4c05b81c301fe 0x2ec15a82c3058e))) (q (q (w 0x23da017c02f01a6 0xbe12c802f016e 0x208a05bc3650391 0x24cc0c340bb95ce) (w 0x130c4b340ff8176 0x150c2b28567065e 0x4d606982c30a42 0x11da0e1c8590039)) (q (w 0x8fc42e850d12da 0x13840ea814b02a2 0x15c43de41c981a6 0x96e2b8878684b3) (w 0xbc1e78ab901fd 0x116c06984e104b6 0x11246d682e281ff 0x14540f684c116be))))) (q (q (q (q (w 0x123405d830f030e 0xbc0e3848b0902 0x34c22d84e104b6 0x7242c540bb8a8e) (w 0x14fc5508131012a 0x3fc03280bb072a 0x138412d81d5003e 0x8fa05dc45b01a6)) (q (w 0x13840ea84810442 0x2ec25f84d901a6 0x3fe2a180bb805e 0x48411e83971129) (w 0x92c0fe82030482 0x71c1e8860d0b92 0x2ec6ac823f02a2 0x12340c3848b03aa))) (q (q (w 0x3fc1e080d309c2 0x7f44f041c9873e 0xe3423184fb0c66 0x7c20088950876) (w 0x8fc0a8802f038e 0x13840ea80bb1ab2 0x3fc245847b01a6 0x964217862a8443)) (q (w 0xe7c110801d0392 0x7d20e4c0d309c2 0xbc0e38c4b0242 0x8fc271844903aa) (w 0x138407f848d1ab2 0xbc25f80bb01a6 0x886013801c83eb 0x72403283cf03ea)))) (q (q (q (w 0x34c270825b003e 0x22520e4c0ff08ae 0x71c07f848b0612 0x229c048813083eb) (w 0x138405d81d503ea 0x4c20fac1c901a6 0xf3c5508065012a 0x75400f81c903ea)) (q (w 0x115c06984e104b6 0x24cc05d854501fe 0x90a05dc02f01a6 0x3fe2e0854702fa) (w 0x116426284c3079e 0x2ec3be8a41005e 0x3fe07f8a408393 0x231419985eb0e89))) (q (q (w 0x6042cd84b10276 0x15a420489730236 0x2440178a41038e 0x34c00f80bb0e52) (w 0xed40df413b8262 0x312c07f80a30892 0x4ec16382c3056a 0xbc52080d30392)) (q (w 0x71c00080bb0f6e 0x1d1207fc431004e 0xad4057811b0186 0x1ca40488a410592) (w 0x4c4069801f0176 0x9c00e80ff05c6 0x10b406981c70002 0x3fe05d8ad08187))))))) (q (q (q (q (q (q (w 0x27c1b680bf0191 0x1ca4421859b01ba 0x6c3a2801f00ca 0x1edc0698a410186) (w 0x20ac42140bf8176 0x11ec0a884630c66 0xfec55d87d30876 0x1edc05f801d1186)) (q (w 0x7c032802f0e52 0x2904061801b0e8a 0x2ee07f80bb01a6 0x235c0e381ad0435) (w 0xd3c2588181003e 0x22bc5fc8399061e 0x5d412a8569049a 0x300447b84bd01a6))) (q (q (w 0x12f44ab802f0176 0x2ec47b802f1802 0xffc1f88dd8817f 0x16d445a88c50196) (w 0x7bc41782091896 0x1a45fc840903da 0x7c46b81c70ad2 0x2fc47684bd01a6)) (q (w 0x216c19989430302 0xbc05d8c0111ee 0x30c15a86548187 0x23dc01781c701a6) (w 0x21e2061c0bb1802 0x23dc0178c0104ba 0x32606180d30176 0x32403486bf1ba1)))) (q (q (q (w 0x12f405f80c30892 0xbc05d88f71802 0x22fc47b402f81a6 0x2ee069802f00c6) (w 0x78c2ee89eb0485 0x2ec270802f00c6 0x2fe06982e301a6 0x22bc05d81350b81)) (q (w 0x2ec270877d017e 0x13842ee824301a6 0xbc03180d30176 0x40c1a780508177) (w 0x71442684b10ad2 0x226c0f18193098a 0xbc03180bf0176 0x1a447b405181a6))) (q (q (w 0xb2404086b68177 0x138402882b50e8a 0x230c4a240bf81a6 0x254c140801d0302) (w 0x1adc06780bf0bb2 0x2ec27087290e8a 0xad41648293003e 0xbc03180d300a2)) (q (w 0x2fe0f583148177 0xb1c01780630176 0x2ee06980510586 0xb1c01780bf00c5) (w 0x2fe06980510586 0x2fc47b81f704a9 0xad405d802f00c6 0x4c205fc0d300a2))))) (q (q (q (q (w 0x27a46898065114e 0x13ac27f80d3003e 0x17642ea88a5120e 0xb2435b829312a6) (w 0x2ffc3e9843d0406 0x3ec01780630896 0x90c0a081f9003a 0x2fc270807f058e)) (q (w 0x34c05d80510586 0x2fc27086b7019e 0x1fe06980510592 0x7c46b84e10e51) (w 0x1d1203fc07f01a6 0x14415a807f09c2 0xad403f822701a6 0x72028c0d300a2))) (q (q (w 0x144600407f9852 0x2fe27c801c8177 0x18c0f5801f1229 0x2ec4d780d3005e) (w 0x34c017806303d6 0x2902061c0511482 0x2af406940c980a2 0x61a067c02f00c6)) (q (w 0xb8c2a28ab90472 0x3240f580bb00a2 0x3ee069802f00c6 0x80c13e86eb0bb1) (w 0x1440ea80c30302 0x1445f8812081ff 0xbc03180d303d6 0x6cc07d41038176)))) (q (q (q (w 0x34c06488bf0186 0x22fa07dc02f00c6 0xbc03180d30366 0x18e40c341218186) (w 0x48426f82e3091a 0x34c47f83df071a 0x48605d80fb00a2 0xa4c08180eb0481)) (q (w 0x47c04f82e30462 0x324067812103aa 0x194061818100a2 0x2902061c0d3003e) (w 0xbc03180c983d6 0x9c061805101a6 0x26bc6ad81248187 0x30fc07d801f079e))) (q (q (w 0x18c171810304b6 0x2ec02880d3005e 0x2ec07f80648177 0xb8c14981030482) (w 0x7402880d3003e 0x3240288a410186 0x34c017806300a2 0xb72028ca8d005f)) (q (w 0xa3454a87630526 0x127459440bb80a2 0x1440ed8bcf0ec6 0x369402b86290f9a) (w 0x1eaa061c02f129e 0x92a064c09f0862 0xa440fe80c91346 0x55439680510296)))))) (q (q (q (q (q (w 0x27c05d40c38186 0x1cb4064c4310f56 0x30c02882910426 0x353c02b813880a3) (w 0xa3462b81b9129a 0x1440618785140a 0x326408287aa819f 0x6e405d808f0862)) (q (w 0x14451f80c30f9a 0x30c06440d38f0a 0x1f34640872d0193 0x33c06982890186) (w 0x2d740738a8a81d7 0x1eec41b8a65003a 0x10c4217872d0f56 0x6f405d80c9011e))) (q (q (w 0x30c069828901d6 0x1440678a3f0196 0x19da028c02f0f0a 0x24604880bb805e) (w 0x72061c02f0b41 0x27c05d40c99606 0x27c559872c819f 0x10c43d580bb011e)) (q (w 0x15c314805103ae 0x57a069c79900aa 0x10da073c0611a86 0x1aa46de802f081e) (w 0x28ea013c0270ea6 0x1e403240eb805e 0xadc63f40fb80a6 0x1c6222807081ff)))) (q (q (q (w 0x72081c20d0039 0x145c00e41058422 0x49628d801c8243 0x72098c4f70039) (w 0x111400e413589f6 0x506425801c8277 0x720a8c4e30895 0xbc21c415f89e6)) (q (w 0x61e289801c82eb 0x14da0d6c02f0a75 0xbc2ab41b3805e 0x71610a801c837b) (w 0x720e4c5150039 0x85c00e41d58432 0x7b6454801c83c7 0x266a0f7c4e30891))) (q (q (w 0x264400e41f5805e 0x826500801c83f3 0x205a106c02f10e5 0xbc40e4211805e) (w 0x85e017856c842b 0xca210cc02f0ce5 0xbc41e421b805e 0x8c60178674844f)) (q (w 0x7211cc02f1035 0xbc4e840e581ca 0x8fe367801c847b 0x72120cac70039) (w 0xbc12442439586 0x93658b801c8493 0x16ba12ac4e31231 0x2e8400e4259805e))))) (q (q (q (q (w 0x99663d801c84b7 0x72137c8370039 0x34bc00e4275951e 0x9f655d801c84ef) (w 0x72140cacf0039 0x72141c02f198a 0x29b400e42879a2a 0xa4650f801c851f)) (q (w 0x7214ec8b10039 0x357400e429f9186 0x20e01780828543 0x2632153c02f12c1) (w 0xbc0d742ab805e 0xac60178608835f 0x72039c02f00e5 0xfa400e42b396e6))) (q (q (w 0xb160178a388583 0x72163c4e30a4d 0x20c400e42c98c9a 0xb760178a3685a3) (w 0x223a16fc4e30b55 0x321c00e42e1805e 0xb9e21a801c85cb 0x72180c02f1b39)) (q (w 0x184c00e43079716 0xc36687801c8617 0x720b3c4e302cd 0x138c3f043158946) (w 0xc660178a8a862f 0x7218fc97d0039 0x87c00e40df81be 0xc8e32f801c843f)))) (q (q (q (w 0x72193c8cf0039 0xbc1d64329922e 0xcc60178886865b 0x7219ac02f0949) (w 0xbc09341f183e2 0xb6601782d8824f 0x7201ec02f0079 0x9ec00e43379b7e)) (q (w 0xcfe017867084f7 0x721a0c3550039 0x166400e4237846e 0xd3601785be868f) (w 0x72084c4e30211 0x25c00e404b8096 0xc7618e801c812f 0x24ea079c4e301e5))) (q (q (w 0x17c00e434f805e 0x3de07b801c80bf 0x720ccc1990039 0xbc2d84353983a) (w 0x5160a2801c86ab 0x6aa0aec15d0039 0x6320d5c4e3005e 0x4b400e418d89c6)) (q (w 0x1e603c801c825b 0x7ea015c02b0039 0x1afc00e402f805e 0x39e073801c83f7) (w 0x72080c1010039 0x3ec00e4027804e 0x76038801c81f7 0x1c61268ad90519)))))))) (q (q (q (q (q (q (q (w 0x308a1abc5a90709 0x51c2b485670992 0x8c421e8d4c828f 0x1eea1adc7910f26) (w 0x227c111436f878a 0x21c40fa4377811e 0x1c7c20781f486f7 0xdfe35283c1085a)) (q (w 0x1a921c0c3c103e9 0x332093c713024e 0x20ac38b86c30e42 0x1a941bf8065042e) (w 0x33e405d40cd8702 0x36e06d811886ff 0x2740fa82050af6 0x89c45284470132))) (q (q (w 0x1b0c39080650707 0xe1e38f83c10e2e 0xb821c4c1fd0269 0x249c575438f99f2) (w 0xe5609d815a8723 0xe5e3a4810f083d 0x5d21ccc3c503e9 0xe04019439b8782)) (q (w 0xe7631882308703 0xea63a4873906f5 0x353a1d6cb670d75 0x63c42a41918322) (w 0xb2c2fe43b1827a 0x1b6c42386c88767 0xc9e2438326876f 0x8f2195c32b169d)))) (q (q (q (w 0x13fc1c443b9811e 0xf8c2908d588713 0x12040a882631622 0x1c6457e89af00c2) (w 0x1ca42d2872f0e46 0xeee039806484c7 0x1c8c5508683079e 0xe2c12c43bd8e32)) (q (w 0x47420c825986d2 0x98c3948afd077a 0xf3c03285a50e5e 0x1c8c38c87170e42) (w 0xf040fa80cd01f2 0x98e1b68af281f3 0x1f4408f8abf07c1 0x198439780f9019a))) (q (q (w 0xc02066c3c10e3e 0x1c541c18065101a 0x84407c85e1019a 0x1b0c39083c10e3e) (w 0x2b5439187190e2e 0xc0c55f83de819b 0xf7207cc0cd0612 0xe1a066c0cd157e)) (q (w 0x3e406683d715aa 0x3e660c835c819b 0x95a180c9070431 0x1cba12bc2fd0932) (w 0x234a181c71510a6 0x32321b4c9a5070a 0x25943b243878416 0x1994017438b80ba))))) (q (q (q (q (w 0xefe67987c4877b 0x1fb21e4c08f0175 0x17439843cd95be 0xce41be405d8716) (w 0x11a45c343098612 0xefc1874339877e 0x4e1df8012861f 0x22007c3bf001d)) (q (w 0xefc1e74009877e 0xe2e1df8afc86fb 0x296a1e7c3bf1541 0xefc57c43d7877e) (w 0xf861df8b8687bb 0x318a1f2c3bf1935 0xefc65e43e9877e 0xfce1df8ac887df))) (q (q (w 0x19aa1fbc3bf1931 0xefc48043fb877e 0xffe1df855887fb 0x285a185c3bf0615) (w 0xefc4b54401877e 0x10461df85d6880b 0x37a1aec3bf06b9 0xefc0f840df877e)) (q (w 0xd9e1df836683e3 0x292036c3bf00d9 0xefc3fc40a5877e 0xd061df83408827) (w 0x5120cac3bf0329 0xefc0ae4145877e 0x10661df8d9082bb 0x39a015c3bf0055)))) (q (q (q (w 0xefc07c40e7877e 0xefe067806481f3 0x224a1a0c3410c89 0x1d9c218876b013e) (w 0xce2212c2270b86 0x6d60f581b5144a 0xe1a051c50b0145 0xbb40b5433987d2)) (q (w 0x5ae113861505de 0x2eb40708413188d 0xe540ce829f051e 0xc0427740e18276) (w 0xa7e2178766851f 0x8fa176c1e903bd 0x5ac39943018486 0xe561e982d482d7))) (q (q (w 0x1c5c0e283c904a1 0xa7c3b7816b084a 0xbbc178828e82d7 0x2a0460f416b82d6) (w 0x10c4410876a851f 0xa7e04782ef05d6 0x1c5c14f8a2902d5 0x3c20b5c767084a)) (q (w 0xadc60d429f85ca 0x2e5415d8cd485d7 0x349422342ef85d6 0xd8423b42f1869a) (w 0xd34242875e869b 0x4cc1e982ef02b2 0xbb2177c05700aa 0x204c1a442ed82b2)))))) (q (q (q (q (q (w 0x7ec1e289e90eca 0x120426b87530ec6 0x32c19084770862 0x41415b828b05ce) (w 0x1d3c0f081df172e 0x1d540e3817f0e2a 0x2ec407f417f85da 0x5fc0b283d300e2)) (q (w 0x1d7c177874f05da 0x3fe07f830a80e3 0x1d120bfc2210865 0x148c18740ab8156) (w 0x65c1f2812e83f7 0xd0c0b741978342 0x25412441a1905a 0x1a3c3aa871f121e))) (q (q (w 0x926541873a812b 0x9f43de84df04ca 0x1234110879d012a 0x1c043db8dc10eaa) (w 0x72444a40958002 0x2ae40a981790656 0x254246822109be 0x2563db827f0f6e)) (q (w 0x8fc0be8341036d 0x61c13e83d90646 0x1f9a0a9c221053a 0xf0404a81798cc2) (w 0x7260f4817d0a8e 0x4360ac810d0549 0x55412781c50149 0x1c62052c13d027e)))) (q (q (q (w 0x27fc397423f94ea 0x93427f829314ea 0x50409b80bf05ca 0xf040bc423f847e) (w 0x347c11f41798a8e 0x5e40bd81b7182a 0x84433280fb012a 0x19145f88227114a)) (q (w 0x294110817f021a 0x29600081530392 0xf6c1e7833b1389 0x151c0aa8157061a) (w 0x5fc60c81df0686 0x43600080a50542 0x2f4c1c383950259 0x54e09e813f0416))) (q (q (w 0x211c389873506e5 0x14c11388a514ea 0x54e110809502a6 0x1fbc0f6861d0735) (w 0xb4c4ad80fd1176 0xba41718065023e 0x4f409f8153003e 0x15402b80a5012a)) (q (w 0x5fc086835f0442 0x109c1bd410d8002 0x15942b1829307ae 0x22ec10f81810952) (w 0xf641ed832303b6 0xa740c382d10782 0xa84110827f021a 0x5e2086c001014a))))) (q (q (q (q (w 0x4340f4817d062a 0x25400080a50542 0x23c1298cf8814b 0x54e00f837e821b) (w 0x7c11080a506fd 0xb2420a827c82af 0x87a0bcc221014a 0x1c520dbc2210486)) (q (w 0x1c520e4cb3506d2 0x35c20efc75b1a8a 0x18bc0ef869904be 0x4fc03281c90432) (w 0x394211847b027a 0x7f413e82d103b6 0xa440e184a90526 0xc141c9838d1306))) (q (q (w 0xc540db843b02ae 0x30940bc838b02ba 0x61c1918221014a 0xcbc13e40e5853a) (w 0x88414e80e507be 0x88418040e5814a 0x5e61e08da682bb 0x1a7a0dbcadb0129)) (q (w 0x5e40db876517e6 0x25405280e502ae 0x1a7c039809482f3 0x39411087ad014a) (w 0x6de0aa841a80e7 0x55c0f180b104a6 0x5fc01f8221014a 0x6dc12740b182f2)))) (q (q (q (w 0x2c60bc81570162 0x5e634485ff0f0d 0x14c0bc83730835 0x151c0f6817d04ea) (w 0x29404a813d0442 0x39605880e502ae 0x1920abc623044d 0x2ae434c82210bfe)) (q (w 0x1cc05280b101ca 0xe143b24073812a 0x18b41a48da704c2 0x89c3118065078a) (w 0x102c28740958442 0xf7426340a582d6 0x21440a28645065e 0x12c13d827d053a))) (q (q (w 0x88c05d40b1830e 0x51653a871a81cb 0x5e610b882b085e 0x51610b882b0289) (w 0x39c4bb417d80ca 0x5d41e08c0900e6 0x10341f3822102ae 0x86c451802e81cf)) (q (w 0x3ec4c983c70d0e 0xf0400f864500f2 0xa0a07dc2211812 0xa1c5cf82930196) (w 0x228c0178993038a 0x1cc06f840d0436 0x30241e0824107ce 0x5c43a9402f8442))))))) (q (q (q (q (q (q (w 0xf9c11080fb005e 0x328a017c40d003e 0x1c6c00f80c10102 0x10b4029808f013e) (w 0x10bc5c086ad0e6e 0x2062178b81047a 0x8ba049c0930175 0x34f2060c54702f6)) (q (w 0x20640d640fb99ce 0x8c444181ca82af 0x61e067872882e3 0x18e0b5835500c5) (w 0x5d41a482290149 0x1fbc401861d035a 0x27a444880a58b3a 0x45c052841c836f))) (q (q (w 0x70e0b58582814b 0xbea0e4c16b1419 0x5ac45641cb82d6 0x7b60b585f683bf) (w 0x6ba10fc16b0af5 0x5ac6bc41af82d6 0x5de0b581768453 0x6ea001c16b0005)) (q (w 0x5ac10241bb82d6 0x5ae0b58382840b 0x8be10a83891349 0x96016802506c5) (w 0x14a016c27300a5 0x88419442318b22 0x5de2278176847f 0xaca04bc125012d)))) (q (q (q (w 0x1746c742438442 0x61e0c3806480bb 0x151c07d847b16d9 0x2ce40e0833c81f7) (w 0x99610f81de84bf 0x90410483791611 0x9ee1ce8c2a8413 0x9840d684e7048d)) (q (w 0x92612487bc835b 0x4ba13ec19d1695 0x37436d427f861a 0x92c04f8053085a) (w 0x60419682190b12 0x11e40a586c90406 0xa0e099812f05e6 0x6a2143c40d0561))) (q (q (w 0xa0c38c8a6915ca 0x4bc17a82f30266 0x6a416081a28507 0x4cc141827f14d2) (w 0x68e09782f505e6 0x4cc1798a6902e1 0x27aa0d4c12f0302 0xae4179885d04fa)) (q (w 0x5a424c847484fb 0x153a0b4c19d10b6 0x5a40d2847903ae 0xbd40d4813f04fa) (w 0x4cc09782fd05e6 0x104a0b4c1a30286 0x53c23c818f02f6 0x5a40bdc2f31696))))) (q (q (q (q (w 0x6a40d1812f0266 0x69621786d282d3 0xcc41e08a1310cd 0x252c280816d083e) (w 0x16417982f70f0a 0x1034099823f00da 0x11ec0a581d1027e 0x5ec5a5814f08f2)) (q (w 0x68c09782f30266 0x69436d81a90d8a 0x5c202cc16910fa 0x6c07b406d8302) (w 0x63c0a4807304ee 0x37411c41498442 0x7f411a81490d92 0x10bc10e81310db6))) (q (q (w 0x4bc17b81330302 0x4c6097876900da 0x1da20a4c40d0631 0x1df20a7c12f085e) (w 0x82c0c7891109ba 0x53c36d834f0e6a 0x1b409781d305fe 0xa2c1f583ec829f)) (q (w 0x10f406582bf066a 0x2cc400b81190c4a 0x1cd445289070416 0x1b6c1a782270432) (w 0x1642fc81310302 0x10bc0a7812f00da 0xbcc1b1812f0ed2 0x5e097876905ea)))) (q (q (q (w 0x1660d881b90519 0xdf42388cb702a1 0x10c40bf850d076a 0x1b6240885d085a) (w 0xd5c68d83d50189 0x8ec0a38aad17c2 0x33740a68751136e 0x31cc3b481e903d6)) (q (w 0xafc53f8409147a 0x103c356842d0136 0x466218839f09e2 0x12e40a3849f07c1) (w 0x4be5c6818106b6 0xafc2b484b70232 0x26c2078c730d5a 0xe7c27887690812))) (q (q (w 0x10b4218817f02a2 0x5443b4812e8233 0x31cc216843102fe 0x282a097c569096e) (w 0x5343a88aad17c2 0x4bc0f481eb19ba 0x1d42097cc730862 0x4bc14982b51b1e)) (q (w 0xe143a8412f8862 0x10f40108177036a 0x1ab41eb84b90f22 0xab41e5862f01d6) (w 0x5fc3cc81f50432 0xe7c2788769085a 0x4bc1c084310f1a 0x1e4c216817f02a2)))))) (q (q (q (q (q (w 0xb72010c1190862 0x284427f81ed06d6 0x363c1c2806b0a8a 0x86410d83c10c5e) (w 0x1b43c8843d03ea 0x1b443c6842d02fe 0x69c3a881190f26 0xe7c27880210f36)) (q (w 0x104607406b8862 0x29fc1b8818319ba 0xa4c13c84b7067a 0x59c0448cc30316) (w 0x69c3a8806b0f32 0x5fc08c80210f36 0xe7c2788769085a 0x28d457540218862))) (q (q (w 0x119c0d7829306d6 0x1ae10886650936 0x1ac27f854502cd 0x1e6c04d86610782) (w 0x27e4051406b8f1a 0x6744a184bd03de 0x5fc010806b1ace 0x10c41cf84f1085a)) (q (w 0xe7c1a784f08043 0x1e5421880210e6e 0x1ae24880218862 0x1a2c03580910e35) (w 0x8621880210002 0x1cc2035c0c11261 0x2b2036c75501ba 0x27c1704089814e)))) (q (q (q (w 0x9c40e585cc8137 0x8ac11681bc8147 0x5d40b983c30146 0x1874666824b05b2) (w 0x16743f788a30b12 0x1512051c2030b36 0x194029876d1a42 0xcc60441198042)) (q (w 0x16ec4bb83c10042 0x10bc34540338042 0x1a3433e81c8825f 0x1a4411480350042) (w 0x103418c836d133e 0xcc11388a50d1e 0x328a01ac0210d1a 0xa6c4ca8615011e))) (q (q (w 0x2a7a098c0dd1a4e 0x39c017414783b2 0xd4019868f06fe 0x265a017c12f0042) (w 0x100461e403391ca 0x1db402980650462 0x3ac4cb40358042 0x194219803f006a)) (q (w 0xbc1e381190f3a 0x16ec01083c11812 0x8c401940e78042 0x1db40298147173e) (w 0x84032801f0ea6 0xfc3c440338a96 0x19436b80e70066 0x841e08c090232))))) (q (q (q (q (w 0x13c2019c02f078e 0x30401983e7085e 0xf041e3806500a6 0xbe01780211812) (w 0x1512019c0210865 0xf443dd40c193ee 0x9b405e87ac81cf 0x1e743a9866103ea)) (q (w 0x7d2075c0210f56 0x26643d680bd817a 0x843d5875304da 0xdfc0178093003e) (w 0x102420b41198042 0xc1a0a3c36d0562 0xbc075414f857e 0x2554075c093003e))) (q (q (w 0x8542a88b3482cf 0x35520b4c26d03ea 0xbc1368169017a 0x10bc00f81670ea2) (w 0x841dd80eb81d6 0x59c048871e82cf 0x2dc117409181d6 0x2b5404840b7844e)) (q (w 0x99c05b416781d6 0x33e4032802f12aa 0x3ac08c80210122 0xaec185409182ce) (w 0x29c14740eb81fe 0x1fec0658685057e 0x16a4306882b022e 0x1a74344814707a2)))) (q (q (q (w 0xaac33d80210d1a 0x53a07fc091005e 0x13fc0ab4117814e 0xa340fe8243048e) (w 0x192405280cb10ca 0x1a1415f81170d06 0x1a2434880ff05c2 0xaac33d86870d3a)) (q (w 0x296048802f0d1e 0x1a7c07fc8150691 0x244347802f014a 0x53416f8062814b) (w 0x83433d8409156e 0xbc34280dd058a 0x1a341b6867d0d22 0x2792031c0210122))) (q (q (w 0x84c1f78975032e 0x9440318255014e 0x2440478689021a 0x244343802119f2) (w 0x7141a7868480c7 0x24467c808f04a2 0x1a7a031c0630042 0x10cc05280630cc2)) (q (w 0x2443478021005e 0x222c0d683aa80c7 0x1674052c8030b12 0x4bc03140a794ea) (w 0xe3c34740638122 0x1a1400f868b085e 0x24401080630036 0x1a3c67c80fe821b))))))))) (q (q (q (q (q (q (q (q (w 0x43434f868b085e 0x2440178063003e 0x5ac34740638042 0x1a44017868b085e) (w 0x244010868d0cfa 0x8e40c4821e81ff 0x27414b81290afe 0x3743fd833f0132)) (q (w 0x103c33d81990d0a 0x16a41358269114a 0x2f458c81f504c2 0x1a2433e8691005e) (w 0x1a5c010868d0d3a 0x10bc347868701fe 0x18e048868b00c6 0x1a2c21786610d1d))) (q (q (w 0x244031869f005e 0x1aa031c02102a6 0x30f415f80350076 0x103c55686af0462) (w 0x10cc0fa803f0812 0x194031802f0f3a 0x35d4010876d00a6 0xbc1a440358042)) (q (w 0x89c31180210f5a 0x24c01080351b2e 0xee0108208806b 0x1d2a01fc4090095) (w 0xd72031c73b050e 0x1ae5e9835f0686 0x76c0a081b90511 0x812048c18f0ac2)))) (q (q (q (w 0x7d42e182630bde 0x22c6274093844e 0x814167821e817b 0x81406d821e81ff) (w 0x7d404c809d1056 0xbc34780bb042e 0x84346867d0d22 0xbe01a812f006a)) (q (w 0x408d808f168d 0x22942288035805e 0x16b454f40db844e 0x363c1498d3b049e) (w 0x14c3b6875302c6 0x436017802100ca 0xbc000802101b6 0x89c452803481b7))) (q (q (w 0x40868145006b 0x1340174117805e 0x27c049871e809b 0x8410d891f031a) (w 0x10bc05d808f009a 0xbc000810d022e 0x2502026c0db08ba 0x840be40db8bca)) (q (w 0xe4407e410d806a 0x229406180cb01ae 0x8a2061c09f044e 0x30c39382cf0386) (w 0x26404e82230d86 0x63405d83a3013e 0xf044e4810d085e 0x1854026802f0002))))) (q (q (q (q (w 0x19410d891f044e 0x88a026c021006a 0x10bc0c680bb0126 0x86c48f804d021a) (w 0x1174010803500ca 0x14c22f8194806b 0x29a026c02f0042 0x222c1fc4093813e)) (q (w 0x27c53a80930b3a 0x27c0a380628127 0x1d24398810f0e26 0x84032873b1676) (w 0x38c1d680b880c7 0x34405c40a78196 0xbac66786bb1242 0x2b6462b820f014e))) (q (q (w 0xdb43c28051031e 0x22841b783c5013e 0x194217802f0002 0x29407340a78042) (w 0x29644583f91116 0x2943dd80db0ea9 0xb6016809f0cc6 0x76c0f0835f0309)) (q (w 0x32d407640a58326 0xd7c4a640c3975e 0x10ec1d740d19206 0xdb442180370b3a) (w 0xeca01bc203013e 0x38c17540d787ae 0x84026806481b7 0x2e140aa8d3c809b)))) (q (q (q (w 0x10440508cd281c7 0x39e01780411692 0x5417a80170969 0x16cc02d80e701fb) (w 0x1340a28c35005e 0x842198c351ace 0xbc000803503de 0x122c0fd405b8f2a)) (q (w 0xf3c5c284190a8a 0x436017873506b2 0x89c4528a750e49 0x2e00580fc822f) (w 0xfca07eca831aa9 0x39a08cc4bd14b2 0x12f442d882506be 0x10407140e7833e))) (q (q (w 0x1bc2071c02f0e6a 0xb7c017887d1212 0xffa08dc02f0b66 0xbc3b8804105be) (w 0x242409880668253 0x8420682df07fe 0x4a41b680e3005e 0x39c08d804d085e)) (q (w 0x2f6c02d819f0b66 0xbc000803503de 0x1c7c130853c80cf 0x26cc3aa836f0f76) (w 0x31427f808f072e 0x2bd4165808717f2 0x101408c83fd0812 0xccc1c5836704ba)))))) (q (q (q (q (q (w 0x12f44a1885b104a 0x2f6c0268a99085e 0xd40f7805b033e 0x38e033802f0002) (w 0xc6a031c42f00c5 0x39e45083cd013e 0x3740168bbf0419 0x1c7a08cc36d01ce)) (q (w 0x18c08c836f005a 0x2f6c026842f0042 0xd40f7805b033e 0x38c033802f0002) (w 0x80c04f82f0805b 0x1c5208cc36d0e5e 0x349c04f860f077a 0xdb408c840d0636))) (q (q (w 0x16c0cf8bdb009a 0xbc000803503de 0x19c020806a8233 0x2f6c02d819f0016) (w 0xbc000803503de 0xc3c57380f480cf 0xd641e78aa50232 0x10bc071802d021a)) (q (w 0x16c54c819f0016 0x401a81ef17b6 0x332016c067005e 0x21c06283c10126) (w 0x1064079802300a2 0x1ac1af81f30342 0xb40ce8bd3052a 0x2a645ed804d00ce)))) (q (q (q (w 0x67c005842f0042 0x7bc017800100b6 0x64c0614023806a 0xe41af835c805b) (w 0xbc020806b05be 0x1c4a005c19f0016 0x19e1a78039819e 0xb4005819f009a)) (q (w 0xd40f7805b0046 0x84072802f0002 0x8c016800b085e 0x401a81ef00b6) (w 0x194c076400b805e 0xb4005819d00d6 0xbc000805b0046 0x1082005c03503de))) (q (q (w 0xf143ef825103fa 0x87a011c02100a6 0xc405d8099013a 0x10416c825903be) (w 0x1e4c66e8799087a 0x1e443b4878d0da2 0xbc00082df00a6 0x2c01082110c3a)) (q (w 0x22c4de402d806a 0x2f412940418a8e 0x86431780bb011e 0xe84521854480b7) (w 0x964132406b8782 0x1ac05d81f50132 0x1e4c369843d0062 0x16c189878d0da2))))) (q (q (q (q (w 0xb41ff89090f22 0x416f85b300a6 0x8410d891f005e 0x1e42016c0350016) (w 0x24146154031806a 0x34f40a580310f26 0x4016814303ca 0x2c10c862f005e)) (q (w 0x9440a687d8805b 0x8340478409081a 0x4c2018c0dd0cc6 0x1704464805b881a) (w 0xf041e287d70a8e 0x237c3a08d070062 0x84029875b0f66 0x8c04787fc8063))) (q (q (w 0x2294029836f078a 0x8410d891f044e 0x30ac29883848047 0x24843168d470356) (w 0x94c0a681fd0296 0x23c10c862f04a2 0x7d420480530176 0x416f80310046)) (q (w 0xd4016842f005e 0xeda011c00b0042 0x4e217800f0026 0x4443da8d470105) (w 0x1042e0806b087a 0x86c48f80530782 0x10601082190c5e 0x1ae23d8c2b1a8d)))) (q (q (q (w 0x94c627814d0296 0x7d4047840904a2 0x4c01180410176 0x89c10c88a50c5e) (w 0xb421780310b66 0x2c017800105be 0x2eac3ec4023806a 0x1ecc46f874100b6)) (q (w 0xd401780010eb6 0xb4217802100a6 0x2f643ef40318046 0x137c23d827b0f6a) (w 0x2ce45f1814b0dea 0x79421780531756 0x89c452802f0002 0xdd2020c00b0042))) (q (q (w 0x1d0c39a842103fa 0x16e0108053005e 0x13a2045c4ab0105 0x22c21e8c2b19de) (w 0x84029836d00b6 0x864317821b123e 0x16e0a18d3d0296 0x3ec23d83d91369)) (q (w 0x1dc43da86db1856 0x10469e814b00b6 0x16cc00582190c5e 0x7940c88143085e) (w 0xbc000802d0046 0xf240ca40238062 0x12ec016c02f0002 0x2812018c02f0002))))))) (q (q (q (q (q (q (w 0x3694007808f0226 0x97c02681950336 0x843b68227114a 0x21f40a487708083) (w 0x132c065833d19aa 0x23c426e8d190382 0x224020802d03ca 0xbc0008031085e)) (q (w 0x1512011c00b0046 0x1e6455c800f14ce 0x19401783c1078a 0x14011800d0166) (w 0x10246f2402d8042 0x12401681f5011a 0x170c0118065008a 0xb60198021044e))) (q (q (w 0x1e6455c8207001d 0x2cc03283c1078a 0x840028023001a 0x36019802f0102) (w 0x7740f081e902dd 0x10241b284070086 0x3a400681f5011a 0x4002802d0102)) (q (w 0x170c0118065005e 0xcc0108035044e 0x3e0b78d22801b 0x7da014c0291965) (w 0x27c066402d83d2 0x31401080650063 0x3c0048081010e 0x3405d808f005a)))) (q (q (q (w 0x8c01780010066 0xdba006c00b006a 0x10bc03188a11086 0x2712007c02100ca) (w 0x22941e0800f154a 0x2c2c0248011044e 0xbc000803500aa 0x46011800d000a)) (q (w 0x1240088d830551 0x400280551616 0x170c0118065005e 0x10bc0108035044e) (w 0xf240624005801a 0xbc00983b7010a 0x462178227114a 0x31c06280870245))) (q (q (w 0x2ae400880090052 0xbc00083c1001e 0x3411388a50046 0x42007c00b000a) (w 0x3403280bb0062 0x140118021005a 0x4601780010016 0xd44323806b09b1)) (q (w 0x240a580250696 0x102401680111972 0x3c05d81f5008e 0x18bc006842f000a) (w 0xd401780010432 0x8401180650016 0x794632812a800b 0xbc0008005027a))))) (q (q (q (q (w 0x5f2002c023006a 0xec2006c0210046 0x1144032400f83ca 0xa008c227114a) (w 0xf8c21082cf044a 0x26404e86c30e4e 0x2ec1d18223013e 0x8403280111572)) (q (w 0x247c113861504e6 0xe1e0842f0436 0x26436180ff0e4d 0x170c0328b7f0446) (w 0xaa418983a70c2a 0x45c00180bb03ea 0x194006842f031a 0x8c0178001001e))) (q (q (w 0x247c11385c3000a 0x2c01080350436 0x422002c7950007 0x2ec047825103fa) (w 0x14217821b123e 0xd4010800b0006 0xc0108186800b 0xe9405d4003800a)) (q (w 0x864317854108f6 0x13fc63a40058782 0x33c08e80050e3e 0x19410d891f0022) (w 0x832002c42f0042 0xdb4450806912b6 0x84001801f00ca 0x365dc80b88017)))) (q (q (q (w 0xdb4005809f0466 0x84001801f00ca 0x8cc39d400b815e 0x2bc005871f0446) (w 0x7ac14283390102 0xbc01081b5124a 0x192005c003003e 0x7c394401180ce)) (q (w 0x32011c0030027 0x27645c2400d815e 0x2894234811f1ae6 0x8c04f8037001a) (w 0x1941b681c7005e 0x360108003003e 0x1ec6458b0d06c5 0x331c6b983fb055e))) (q (q (w 0x82c0ad819d101e 0xc01780210036 0x8c00687b68047 0x2c24d80210866) (w 0x242098324801b 0x11a408f8d73181a 0x260178021144a 0x2e0058ad10019)) (q (w 0xdb410680e71675 0x28c4f4400d80ca 0x1c7c111873b0f7a 0x364ad800d0f5e) (w 0x2d445f89250586 0x8400f806505ae 0xc01781b5015e 0x184163800c8047)))))) (q (q (q (q (q (w 0x2d4057802307c2 0x6d400f806505ae 0xa1400181eb005e 0x58455e400d8042) (w 0x7ac142800d0047 0x44072400d8006 0x460108003003e 0x1adc05382a71b4d)) (q (w 0xc00d801f00ca 0xf0406040258042 0x27c05c82b10196 0x1941b680250026) (w 0x1edc0018021003e 0xc00d895b0866 0x321400140138042 0x199c00983fa804b))) (q (q (w 0x35fa009c003005e 0x94009815903ce 0x10cc69f800d0022 0xc00581510042) (w 0xc00480808017 0x7ac1428023085e 0x2c21787950006 0x3372004c02f0002)) (q (w 0x2894234811f181a 0xc008842f0102 0x34a005c02f0002 0xc5c26f80f90732) (w 0x256c1748161027e 0x7c03281b503d6 0x9401080030036 0x7d2006c02f0002)))) (q (q (q (w 0x6c0ad8117000a 0x34017800103de 0x194004800b0866 0x160108003003e) (w 0x6c002866712b5 0xbc001800b0042 0x10bc00f817c800b 0xe0108003000a)) (q (w 0xc0b18103049d 0x8f404f8126800b 0xcda004c0af00a6 0xee45a3400b8006) (w 0x36057802f0002 0xcfa008c0030055 0x3400440138532 0xf24080400d8042))) (q (q (w 0x841d440238006 0x31a40508016804b 0xbc669887b17d6 0x1fc0f18138802f) (w 0x191405682770322 0x37c6b38bab03ca 0x5e0018021002e 0x5c05780130d6d)) (q (w 0x960178001004a 0xc39a80b100b9 0x2c435e40298042 0x8435886ab007a) (w 0x37c01480130006 0xc011802500e6 0x24057802100a6 0x9c0bf8021001a))))) (q (q (q (q (w 0x2ac000400d8006 0x78c1bb4013805e 0x1541db88470176 0x8405280a9015a) (w 0xbc00081630006 0x29ba012c227114a 0xc01280df0402 0x1400880130042)) (q (w 0x89c452802f0002 0x5c1a78012800b 0x5c3db802f0002 0xc0bf80050046) (w 0x2aa008c02f0002 0x13fc08584b71672 0x103433083c10a8a 0x1cec39a80b10e96))) (q (q (w 0x1cc06f802f0002 0xd3c001803b0042 0xc0bf80050022 0x1dc405882488027) (w 0x8403980df0026 0x5fc00280110076 0x4c3aa40058006 0x27c05b4005800a)) (q (w 0x1c4c3a4810f1676 0xd3c01080530006 0x1eec13081ce8023 0x1d5438f82230e76) (w 0x2352008c0210022 0x42009c2ed06c2 0xe40294011800a 0x18406f40178042)))) (q (q (q (w 0xc03980210016 0x11ac4b48b2c8017 0x48400e815d0a86 0xc00581430482) (w 0x1cba00ec02f0002 0x8e01e8083007e 0xb341eb83cf064d 0x96001802f0096)) (q (w 0x8e001809b0045 0x8c3aa8a830f79 0x14c00e80df004a 0x5c039830d0042) (w 0xc00680050022 0x9608a8302803b 0x1b643d7821f0375 0x37406c80d50e22))) (q (q (w 0xc4400c802500da 0x13740e98363138a 0x359419d84bf0302 0x150c06b8645092a) (w 0xf041ed83cf02ba 0xbc00082410242 0x1cc186802100a6 0x39200cc0170006)) (q (w 0x7400c80df0046 0x140088073002e 0x5fc0108053001a 0x289400440058006) (w 0x1400f8021005e 0x7c0108008801b 0x303406f4009800a 0x340048469023e)))))))) (q (q (q (q (q (q (w 0xbc00080030042 0x58c13a4005800a 0x7c421540098006 0x8411f82b9024a) (w 0x1ec0ee400d8006 0xfec0c781e5057a 0x1aea008c013001a 0x22841e2882b1352)) (q (w 0x1940fa821706de 0x2400cc95b002f 0xc0bf80110042 0x460178001000a) (w 0x8409f800d0031 0xbc00080050012 0x2401082a28033 0x440178001000a))) (q (q (w 0xfc428286168023 0x76032836f1142 0x200c1f881b30f75 0x5d430e86210c1e) (w 0x1424397401d803a 0x6cc13086590e3e 0x7449083c50a7a 0xd2c184813509fe)) (q (w 0x135c23d83630666 0x15c5ea816508ee 0x29fc17380cb0642 0xbe4038813b01d6) (w 0x41406d800d056e 0x140048065047e 0x5fc00980110042 0x3601780010006)))) (q (q (q (w 0xf14065894b036d 0x33542ef86db0d8a 0x914028830b067a 0x100406f818f0576) (w 0x240328013001a 0x4002800302fe 0x360088021005e 0x11dc24c81cd06c5)) (q (w 0xb9c190805702ca 0x4fc15b825714fe 0xc00480e108ba 0xaec12282e68027) (w 0x8412b80df031e 0x4e009845d0006 0x7619081bf07e9 0x1f9404a8d950ea9))) (q (q (w 0x564473801d063a 0x24008800d0026 0xbc000800302fe 0x1bf412d4009800a) (w 0x25c1e08b0912b6 0x8414082410242 0xc0058027000a 0x1bc582400d8012)) (q (w 0x2e7c6538c5d01e2 0x244235854302be 0x37c0c7824505f2 0xc0bf80730042) (w 0x240178001001a 0xb940644011800a 0x2cc03b40138006 0x1cc06f818f0026))))) (q (q (q (q (w 0x1401780010006 0x63c12280110042 0x840bf800d01be 0xbc002800103fe) (w 0x36001800900e6 0xa0406d8b090481 0xd12008c0030042 0x63c0bf800b048a)) (q (w 0xbc00082bb0616 0x14006801101be 0xc00480730042 0x3c41fb81068013) (w 0x24dc09a807d0792 0x8fc08286450c02 0x2e001813f0286 0x1e413780d10c89))) (q (q (w 0x360c780030042 0x1640dc8cd501e1 0x63c006810710aa 0x2c001802101be) (w 0x4e00183528023 0xb5403e855d0269 0x4dc0968141117a 0xd0c02b835f00f6)) (q (w 0xc17c8645033a 0x4c083813d0016 0x3dc09b401d8022 0x1fa011c0030042) (w 0x93405f83710aba 0x7a41fa802303aa 0xa8c0018013020e 0x4c083801d053e)))) (q (q (q (w 0xc0bf800b0022 0x84002802f0002 0x440bf401d8012 0x1401780010006) (w 0xc00e80730023 0xadc16d401d8012 0x96001823f020a 0x3c0658075044d)) (q (w 0xaec006830b00ca 0x74012802101be 0xbc00080050012 0x4b2006c00302fe) (w 0x19141a1805707a6 0x7a46d8400f85f2 0x41c039802307ea 0x240bf800d0026))) (q (q (w 0xbc0008003000a 0x75418e807e8047 0x3c0118007002a 0x340398013020e) (w 0x74012800302fe 0xbc00080050012 0x17c0908018800f 0x2600380050006)) (q (w 0x2406f8073002d 0xbc0008c85003e 0x1c00d895b0006 0xba004c021000a) (w 0x1c004800d8cce 0x13c0624009800a 0x317403e806f026a 0x50403f8645126e)))))) (q (q (q (w 0x79c13b83f5026e 0x41c008800b00e6 0x7c001817f0012 0x1c00680210036) (w 0x160178001000a 0x84217814500a5 0x2eac07e4007800a 0x1e543a8873719ba)) (q (w 0x14217802f0002 0x2ec0478cd30202 0x1c01780010006 0x7e4201831e800f) (w 0x260018133046e 0x2e7400480a1068d 0x400181c501de 0xefc000c005005e))) (q (w 0x14217871b0042 0x12000c0070002 0x400f806502f2 0x42) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h48 h55 h59 h61 h79 h92 h95 h112 h119 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u39 := (R u48 (R u40 (R u8 Z2020 8) 40) 48)
  have u38 := (R u48 (R u40 (R u8 Z2026 8) 40) 48)
  have u56 := (R u48 (R u40 (R u8 Z2031 8) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1247,(R u111 Z2313 111),Z3670⟩,⟨(R Z484 u2 2),(R (R Z1471 u31 31) u61 61),Z2678,Z3922⟩,⟨Z710,(R u98 Z1732 98),Z2966,Z4024⟩,⟨Z1023,Z2117,Z3325,Z4098⟩⟩,⟨⟨(R u1 Z104 1),Z1286,Z2374,Z3760⟩,⟨Z541,Z1510,(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z1791,Z3004,Z4042⟩,⟨Z1069,Z2172,Z3465,Z4117⟩⟩,⟨⟨(R u65 Z232 65),Z1343,Z2512,Z3816⟩,⟨(R Z613 u68 68),Z1538,Z2783,Z3982⟩,⟨(R u82 Z909 82),Z1892,(R (R Z3118 u123 123) u128 128),Z4059⟩,⟨(R u82 Z1120 82),Z2223,Z3559,Z4144⟩⟩,⟨⟨(R u1 Z417 1),Z1401,(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨Z638,Z1646,(R (R Z2911 u104 104) u128 128),Z4006⟩,⟨Z960,(R u111 Z2002 111),Z3223,Z4076⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2272 u112 112),Z3614,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1262,Z2329,Z3719⟩,⟨Z498,(R (R Z1495 u95 95) u125 125),Z2682,Z3927⟩,⟨Z719,(R u98 Z1739 98),Z2977,Z4029⟩,⟨Z1043,(R u34 Z2131 34),Z3333,(R Z4103 u39 39)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R Z2378 u112 112),Z3765⟩,⟨Z548,Z1515,Z2733,Z3946⟩,⟨(R u18 (R u1 Z838 1) 18),Z1796,Z3015,(R Z4046 u56 56)⟩,⟨Z1075,(R (R Z2191 u47 47) u59 59),Z3493,Z4121⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2538,Z3833⟩,⟨(R (R Z617 u68 68) u92 92),Z1542,Z2793,Z3986⟩,⟨(R u82 (R Z916 u66 66) 82),Z1901,(R (R Z3123 u92 92) u128 128),Z4063⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2233,Z3579,Z4148⟩⟩,⟨⟨(R u1 Z424 1),Z1407,Z2623,Z3875⟩,⟨Z653,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2933 u59 59) u61 61),Z4011⟩,⟨Z964,Z2067,(R (R Z3227 u125 125) u128 128),(R Z4080 u39 39)⟩,⟨Z1215,Z2283,Z3619,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1268,Z2339,Z3735⟩,⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),Z2693,Z3932⟩,⟨Z723,Z1746,Z2991,Z4033⟩,⟨Z1052,(R u98 Z2151 98),Z3341,(R Z4108 u39 39)⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R u127 (R u111 Z2425 111) 127),Z3789⟩,⟨(R Z560 u79 79),Z1528,(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1850 u68 68) u104 104),Z3086,Z4050⟩,⟨(R u82 Z1103 82),(R u111 Z2197 111),Z3525,Z4126⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨(R u15 Z622 15),Z1548,Z2802,(R Z3993 u39 39)⟩,⟨Z935,(R u98 Z1937 98),Z3196,(R Z4067 u39 39)⟩,⟨Z1156,Z2253,Z3589,Z4153⟩⟩,⟨⟨(R u65 Z440 65),Z1420,(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1669 1) 34),Z2946,Z4016⟩,⟨Z970,Z2083,(R u63 (R u48 Z3267 48) 63),Z4084⟩,⟨(R Z1229 u72 72),(R (R Z2300 u47 47) u61 61),Z3635,(R Z1229 u72 72)⟩⟩⟩,⟨⟨⟨Z88,Z1280,(R Z2354 u38 38),Z3745⟩,⟨(R u15 Z525 15),Z1503,Z2699,(R Z3936 u56 56)⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z1778,Z2997,Z4037⟩,⟨Z1059,(R u98 Z2160 98),Z3460,(R Z4112 u39 39)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3803⟩,⟨Z592,Z1533,(R (R Z2776 u38 38) u56 56),Z3958⟩,⟨(R u82 Z902 82),Z1880,(R Z3093 u59 59),Z4054⟩,⟨(R u82 Z1113 82),(R u111 Z2207 111),Z3540,Z4130⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1397,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u15 Z632 15),(R (R Z1628 u24 24) u31 31),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3997⟩,⟨Z950,(R u98 Z1950 98),(R Z3201 u61 61),Z4072⟩,⟨(R Z1176 u95 95),Z2265,Z3595,Z4157⟩⟩,⟨⟨(R u65 Z447 65),Z1455,(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),(R (R Z2960 u123 123) u125 125),Z4020⟩,⟨(R u82 Z997 82),Z2096,(R u63 (R u48 Z3274 48) 63),Z4094⟩,⟨(R Z1233 u72 72),(R u111 Z2306 111),Z3642,(R Z1233 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1248,(R u111 Z2315 111),Z3697⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),Z2679,Z3923⟩,⟨Z712,(R u98 Z1735 98),Z2968,Z4026⟩,⟨Z1025,(R u34 Z2119 34),Z3327,Z4099⟩⟩,⟨⟨(R u65 Z125 65),Z1287,Z2375,Z3762⟩,⟨Z542,Z1512,(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1792,Z3007,Z4043⟩,⟨Z1070,Z2174,Z3467,Z4118⟩⟩,⟨⟨(R u65 Z233 65),Z1349,Z2513,Z3817⟩,⟨(R Z614 u92 92),Z1539,Z2787,Z3983⟩,⟨(R u82 Z910 82),Z1894,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4060⟩,⟨(R u82 Z1121 82),(R u48 Z2224 48),Z3572,(R Z4145 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1402,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z650,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2912,Z4008⟩,⟨Z961,(R (R Z2007 u104 104) u119 119),(R (R Z3224 u125 125) u128 128),Z4077⟩,⟨Z1210,(R Z2274 u112 112),Z3615,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1264,(R u48 Z2330 48),Z3722⟩,⟨(R Z509 u66 66),(R (R Z1496 u95 95) u125 125),Z2690,(R Z3928 u39 39)⟩,⟨Z720,(R u98 Z1740 98),Z2978,(R Z4030 u56 56)⟩,⟨Z1044,(R u34 Z2134 34),Z3335,(R Z4104 u39 39)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),(R Z2379 u112 112),Z3773⟩,⟨Z554,Z1516,Z2736,Z3948⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z3016,Z4047⟩,⟨Z1076,(R (R Z2193 u47 47) u59 59),Z3495,Z4122⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u59 59),Z2539,Z3835⟩,⟨Z618,Z1545,Z2794,Z3987⟩,⟨Z917,Z1903,Z3177,Z4064⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u48 Z2235 48),Z3582,Z4149⟩⟩,⟨⟨(R u1 Z426 1),Z1412,Z2624,Z3879⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨Z965,Z2070,(R Z3229 u128 128),Z4081⟩,⟨Z1217,Z2294,Z3620,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1273,(R u48 Z2341 48),Z3737⟩,⟨(R u15 Z519 15),Z1500,Z2694,Z3933⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z1766,Z2992,Z4034⟩,⟨Z1053,(R u98 Z2154 98),Z3412,(R Z4109 u39 39)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3792⟩,⟨(R Z564 u79 79),Z1529,(R Z2751 u125 125),Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z3087,Z4051⟩,⟨(R u82 Z1107 82),Z2200,Z3536,Z4127⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z628,Z1551,Z2804,(R Z3994 u39 39)⟩,⟨Z937,(R u98 Z1938 98),(R Z3198 u61 61),Z4068⟩,⟨Z1158,Z2257,Z3591,(R Z4154 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z1447,(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨(R Z667 u79 79),(R u98 (R u65 Z1689 65) 98),Z2947,Z4017⟩,⟨(R u18 Z972 18),Z2086,(R u63 Z3268 63),Z4089⟩,⟨Z1230,(R (R Z2302 u47 47) u61 61),Z3637,Z1230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z1282,Z2361,Z3756⟩,⟨(R u15 Z529 15),Z1504,Z2700,Z3937⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),Z1779,Z2998,(R Z4038 u39 39)⟩,⟨Z1063,(R u98 Z2161 98),Z3462,(R Z4113 u39 39)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1334 82),Z2488,Z3805⟩,⟨Z598,Z1534,(R (R Z2779 u38 38) u56 56),Z3959⟩,⟨(R u82 Z903 82),Z1881,(R Z3094 u59 59),Z4055⟩,⟨(R u82 Z1114 82),(R u111 Z2209 111),Z3542,Z4131⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1398,(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨(R u15 Z633 15),(R (R Z1629 u16 16) u31 31),(R (R Z2907 u119 119) u128 128),Z3998⟩,⟨Z951,(R Z1955 u104 104),Z3220,Z4073⟩,⟨(R (R Z1177 u95 95) u119 119),Z2269,Z3596,(R Z4158 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z1464,Z2647,Z3918⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),(R (R Z2961 u123 123) u125 125),Z4021⟩,⟨(R u82 Z1000 82),Z2106,Z3317,(R Z4095 u56 56)⟩,⟨(R Z1234 u72 72),Z2307,Z3644,(R Z1234 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1256,(R u111 Z2317 111),Z3704⟩,⟨Z488,Z1478,Z2680,Z3924⟩,⟨Z713,(R u98 Z1736 98),Z2969,Z4027⟩,⟨Z1037,(R u34 Z2125 34),Z3328,Z4100⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R Z2376 u112 112),Z3763⟩,⟨Z546,Z1513,(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z1794,Z3010,Z4044⟩,⟨Z1072,Z2179,Z3488,Z4119⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),Z2525,Z3823⟩,⟨(R (R Z615 u68 68) u92 92),Z1540,Z2788,Z3984⟩,⟨(R u82 Z912 82),Z1898,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4061 u56 56)⟩,⟨Z1126,(R u48 Z2229 48),Z3575,(R Z4146 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),Z1403,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨Z651,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2921,(R Z4009 u56 56)⟩,⟨Z962,Z2064,(R (R Z3225 u125 125) u128 128),Z4078⟩,⟨Z1212,(R Z2275 u112 112),Z3616,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,(R u48 Z2332 48),Z3724⟩,⟨(R Z510 u66 66),(R (R Z1497 u95 95) u125 125),Z2691,Z3929⟩,⟨Z721,(R u98 Z1742 98),Z2989,Z4031⟩,⟨Z1046,(R u98 Z2145 98),Z3337,(R Z4106 u39 39)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),(R u127 (R u111 Z2420 111) 127),Z3774⟩,⟨Z558,Z1525,(R (R Z2747 u119 119) u125 125),(R Z3949 u39 39)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z3017,Z4048⟩,⟨(R u18 Z1081 18),(R (R Z2195 u47 47) u59 59),Z3496,Z4123⟩⟩,⟨⟨Z281,Z1381,(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u15 Z620 15),Z1546,Z2795,Z3988⟩,⟨Z922,Z1904,Z3194,Z4065⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u48 Z2242 48),Z3585,Z4150⟩⟩,⟨⟨(R u65 Z434 65),Z1413,Z2630,Z3880⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨Z966,Z2076,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4082⟩,⟨Z1223,(R (R Z2297 u47 47) u61 61),Z3632,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1274,(R u48 Z2342 48),Z3739⟩,⟨Z522,Z1501,Z2696,Z3934⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R Z1768 u36 36) u39 39),Z2994,Z4035⟩,⟨Z1057,(R u98 Z2157 98),Z3434,(R (R Z4110 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),(R u48 (R u40 Z2446 40) 48),Z3799⟩,⟨Z565,Z1530,(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,Z3091,Z4052⟩,⟨(R u82 Z1108 82),(R u111 Z2201 111),Z3538,Z4128⟩⟩,⟨⟨Z342,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R u15 Z630 15),Z1552,Z2805,Z3995⟩,⟨Z948,(R u98 Z1948 98),(R Z3199 u61 61),Z4069⟩,⟨Z1161,Z2258,Z3593,Z4155⟩⟩,⟨⟨(R u65 Z443 65),Z1452,(R Z2643 u119 119),Z3884⟩,⟨(R Z668 u79 79),(R u98 (R u65 Z1692 65) 98),Z2948,Z4018⟩,⟨(R u18 Z974 18),Z2088,(R u63 (R u48 Z3270 48) 63),Z4090⟩,⟨(R Z1231 u72 72),(R u111 Z2303 111),Z3639,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1283,Z2363,Z3758⟩,⟨(R u15 Z530 15),Z1507,Z2706,Z3938⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z1780,Z3001,Z4039⟩,⟨Z1064,(R u98 Z2163 98),Z3463,Z4114⟩⟩,⟨⟨(R u65 Z227 65),(R Z1337 u92 92),Z2499,Z3806⟩,⟨Z604,Z1535,Z2781,Z3960⟩,⟨(R u82 Z906 82),Z1882,(R Z3096 u59 59),Z4057⟩,⟨(R u82 Z1115 82),(R u111 Z2214 111),Z3543,Z4132⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1399,Z2594,Z3860⟩,⟨(R u15 Z634 15),(R (R (R Z1630 u16 16) u24 24) u31 31),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4003⟩,⟨Z952,(R u111 Z1995 111),Z3221,Z4074⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2270 u112 112),Z3602,Z4159⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2656,Z3920⟩,⟨Z698,(R u98 Z1730 98),(R (R Z2964 u123 123) u125 125),(R Z4022 u39 39)⟩,⟨(R u82 Z1009 82),Z2112,Z3318,(R Z4096 u56 56)⟩,⟨Z1235,Z2309,Z3651,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1259,(R Z2327 u125 125),Z3716⟩,⟨Z497,(R Z1494 u95 95),Z2681,Z3925⟩,⟨Z718,(R u98 Z1737 98),Z2972,Z4028⟩,⟨Z1038,(R u34 Z2126 34),Z3331,Z4102⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1296 18),(R Z2377 u112 112),Z3764⟩,⟨Z547,Z1514,Z2732,Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z1795,Z3013,Z4045⟩,⟨Z1074,Z2185,Z3489,(R Z4120 u56 56)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),Z2537,Z3830⟩,⟨(R (R Z616 u68 68) u92 92),Z1541,Z2789,Z3985⟩,⟨(R u82 Z914 82),Z1900,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4062⟩,⟨Z1129,(R u48 Z2230 48),Z3578,Z4147⟩⟩,⟨⟨(R u1 Z423 1),Z1404,(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨Z652,(R (R Z1656 u95 95) u128 128),Z2922,(R Z4010 u56 56)⟩,⟨Z963,Z2065,(R (R Z3226 u125 125) u128 128),(R Z4079 u39 39)⟩,⟨Z1213,Z2276,Z3618,(R Z4164 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1267,(R u48 Z2333 48),Z3733⟩,⟨Z512,(R Z1498 u125 125),Z2692,Z3930⟩,⟨Z722,(R u98 (R Z1745 u66 66) 98),Z2990,Z4032⟩,⟨Z1051,(R u98 Z2148 98),Z3339,(R Z4107 u39 39)⟩⟩,⟨⟨(R Z139 u68 68),(R u18 Z1306 18),(R u127 (R u111 Z2422 111) 127),Z3787⟩,⟨(R Z559 u79 79),Z1527,(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z3071,Z4049⟩,⟨(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),Z3517,Z4125⟩⟩,⟨⟨Z293,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨(R u15 Z621 15),Z1547,Z2799,Z3992⟩,⟨Z934,(R u98 Z1936 98),Z3195,Z4066⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2252,Z3586,Z4152⟩⟩,⟨⟨(R u65 Z437 65),Z1418,Z2636,Z3881⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),Z4014⟩,⟨Z967,Z2077,(R u63 Z3265 63),Z4083⟩,⟨Z1226,(R (R Z2299 u47 47) u61 61),Z3633,Z1226⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1277,(R u48 Z2345 48),Z3741⟩,⟨(R u15 Z524 15),Z1502,Z2697,Z3935⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1769 u36 36) u39 39),Z2995,Z4036⟩,⟨Z1058,(R u98 Z2158 98),Z3456,(R Z4111 u39 39)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1331 82),(R u48 Z2447 48),Z3800⟩,⟨(R Z588 u16 16),Z1532,Z2753,(R Z3957 u56 56)⟩,⟨(R u82 Z901 82),(R (R Z1875 u38 38) u39 39),(R Z3092 u59 59),(R Z4053 u39 39)⟩,⟨(R u82 Z1109 82),(R u111 Z2203 111),Z3539,(R Z4129 u56 56)⟩⟩,⟨⟨Z345,Z1395,(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u15 Z631 15),Z1606,Z2898,Z3996⟩,⟨Z949,(R u98 Z1949 98),(R Z3200 u61 61),Z4071⟩,⟨Z1167,Z2259,Z3594,Z4156⟩⟩,⟨⟨(R u65 Z446 65),Z1453,(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R Z670 u79 79),(R u98 (R u65 Z1694 65) 98),(R (R Z2959 u123 123) u125 125),Z4019⟩,⟨(R u18 Z985 18),Z2093,(R u63 Z3271 63),Z4092⟩,⟨(R Z1232 u72 72),(R u111 Z2304 111),Z3641,(R Z1232 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1285,Z2365,Z3759⟩,⟨(R u15 Z531 15),Z1509,(R (R Z2721 u55 55) u61 61),Z3939⟩,⟨Z815,Z1781,Z3003,Z4040⟩,⟨Z1065,Z2170,Z3464,Z4116⟩⟩,⟨⟨(R u65 Z231 65),Z1341,Z2511,Z3808⟩,⟨(R (R Z612 u68 68) u92 92),Z1536,Z2782,Z3981⟩,⟨(R u82 Z907 82),Z1886,Z3111,Z4058⟩,⟨(R u82 Z1119 82),(R Z2220 u123 123),Z3553,Z4142⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1400,Z2598,Z3861⟩,⟨Z637,(R (R (R Z1631 u16 16) u24 24) u31 31),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4004⟩,⟨Z953,(R u111 Z1999 111),Z3222,(R Z4075 u56 56)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2271 u112 112),Z3613,Z4160⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R (R Z2673 u36 36) u56 56),Z3921⟩,⟨Z701,(R u98 Z1731 98),Z2965,Z4023⟩,⟨(R (R Z1021 u68 68) u92 92),Z2114,Z3323,Z4097⟩,⟨Z1236,Z2311,Z3661,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
