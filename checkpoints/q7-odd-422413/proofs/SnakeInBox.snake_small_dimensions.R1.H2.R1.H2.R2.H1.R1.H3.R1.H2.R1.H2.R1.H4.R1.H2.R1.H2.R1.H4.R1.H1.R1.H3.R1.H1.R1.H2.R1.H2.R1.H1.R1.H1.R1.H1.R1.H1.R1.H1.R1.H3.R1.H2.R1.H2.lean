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
private def s2577184 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1581121) (lf 3482023) (lf 9518817198302440800262)) (node (lf 1269787) (lf 7852466261) (lf 3391851) (lf 1269787)) (node (lf 7046897705) (lf 1859683) (lf 13825851438) (lf 7046897705)) (node (lf 7852236853) (lf 16175145137) (lf 16644685944) (lf 7852236853))) (node (node (lf 11208417415) (lf 178127595274306) (lf 3408175) (lf 11208417415)) (node (lf 981870491076804746) (lf 118761685926038) (lf 3408255) (lf 981870491076804746)) (node (lf 129205167022219) (lf 1612345848116297798) (lf 16107618358) (lf 129205167022219)) (node (lf 12282380454) (lf 68727597867123) (lf 1966181) (lf 12282380454))) (node (node (lf 5570453523) (lf 118211393151111) (lf 3375425) (lf 5570453523)) (node (lf 319523) (lf 977398781112287384) (lf 13087506460) (lf 319523)) (node (lf 97318524510375) (lf 9150634525732254580904) (lf 13825998912) (lf 97318524510375)) (node (lf 1414163272302936090) (lf 9298276040562678857908) (lf 136355683172466) (lf 1414163272302936090))) (node (node (lf 5838921751) (lf 1728595) (lf 3490139) (lf 5838921751)) (node (lf 1368103) (lf 6241869853) (lf 1597603) (lf 1368103)) (node (lf 102816485367955) (lf 139104127639757) (lf 1876163) (lf 102816485367955)) (node (lf 95509714816837451367415836) (lf 139104597409980) (lf 95509714816837451367415836) (lf 95509714816837451367415836)))) (node (node (node (lf 1597575) (lf 12953551024) (lf 3178773) (lf 1597575)) (node (lf 3959644179) (lf 14832836821) (lf 3424627) (lf 3959644179)) (node (lf 1400875) (lf 133606435250403) (lf 136351119769646) (lf 1400875)) (node (lf 12685058197) (lf 1666395641519816754) (lf 16107880534) (lf 12685058197))) (node (node (lf 5033385995) (lf 1745097) (lf 3277107) (lf 5033385995)) (node (lf 121508719730843) (lf 5973401685) (lf 3539327) (lf 121508719730843)) (node (lf 4094009387) (lf 15504007367) (lf 13087752250) (lf 4094009387)) (node (lf 35737953558581) (lf 112434676543674628493180980) (lf 16644874360) (lf 35737953558581))) (node (node (lf 12013756563) (lf 15638143177) (lf 3178821) (lf 12013756563)) (node (lf 1368227) (lf 1558296054712647706) (lf 126454307012636) (lf 1368227)) (node (lf 106114751783081) (lf 58830516477995) (lf 15369502784) (lf 106114751783081)) (node (lf 103916399583387) (lf 136905574121688) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 118207768879239) (lf 133605092925651) (lf 3440993) (lf 118207768879239)) (node (lf 56628540203047) (lf 121510733455517) (lf 14630469667) (lf 56628540203047)) (node (lf 133602945163411) (lf 1974507) (lf 1966275) (lf 133602945163411)) (node (lf 139101174472891) (lf 8658067577) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1335443) (lf 1597507) (lf 3440927) (lf 1335443)) (node (lf 6107389979) (lf 14832803989) (lf 3424633) (lf 6107389979)) (node (lf 32438747488267) (lf 827491) (lf 13087719478) (lf 32438747488267)) (node (lf 31339772796951) (lf 134706483716275) (lf 15369715802) (lf 31339772796951))) (node (node (lf 11476885643) (lf 1876181) (lf 3522871) (lf 11476885643)) (node (lf 8117414157133615939724) (lf 8120901657) (lf 117657945423896) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 66527500754985) (lf 12483076154) (lf 15906250925)) (node (lf 66524816023607) (lf 136905641320629) (lf 136354877866086) (lf 66524816023607))) (node (node (lf 99516339658901) (lf 129207314800843) (lf 3342661) (lf 99516339658901)) (node (lf 10773348927599370633250) (lf 120960977617098) (lf 138548935098396) (lf 10773348927599370633250)) (node (lf 1080961229026328744) (lf 15906726059) (lf 133053792796736) (lf 1080961229026328744)) (node (lf 103366643761306) (lf 2072701) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 819738705199775878) (lf 133605092909203) (lf 3342691) (lf 819738705199775878)) (node (lf 100616656707719) (lf 139103053717661) (lf 15704809578) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 1925351) (lf 14362984534) (lf 8929043885775664726162)) (node (lf 139100906021037) (lf 1056833) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 2617434119) (lf 1630403) (lf 3178789) (lf 2617434119)) (node (lf 120407060603019) (lf 1540279456911376406) (lf 3391869) (lf 120407060603019)) (node (lf 102815948431499) (lf 1908965) (lf 12214640694) (lf 102815948431499)) (node (lf 1396146674501828630) (lf 134156727763122) (lf 136354072559706) (lf 1396146674501828630))) (node (node (lf 1812127763) (lf 118211393167559) (lf 3506491) (lf 1812127763)) (node (lf 2342938) (lf 119311441666201) (lf 138548666662936) (lf 2342938)) (node (lf 166029410254886) (lf 136904835915945) (lf 16107651130) (lf 166029410254886)) (node (lf 33539064422427) (lf 139104933028021) (lf 138554169589866) (lf 33539064422427))) (node (node (lf 3691192343) (lf 14832738507) (lf 3342675) (lf 3691192343)) (node (lf 1482925) (lf 120410617757850) (lf 12482723875) (lf 1482925)) (node (lf 63225878470707) (lf 1062978719843958954) (lf 1687747) (lf 63225878470707)) (node (lf 68723839311931) (lf 139104664527069) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 119307817394327) (lf 5973385299) (lf 3178857) (lf 119307817394327)) (node (lf 8486285992611741450374) (lf 1135028616763703452) (lf 16643981347) (lf 8486285992611741450374)) (node (lf 3557187605) (lf 1892527) (lf 15436726374) (lf 3557187605)) (node (lf 139101174472861) (lf 3293443) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 1138823) (lf 1441222253865304120) (lf 3514795) (lf 1138823)) (node (lf 3959660571) (lf 14564368595) (lf 3285391) (lf 3959660571)) (node (lf 11879653543) (lf 63229100089443) (lf 117659421818926) (lf 11879653543)) (node (lf 12685058227) (lf 132506990739632) (lf 16913121404) (lf 12685058227))) (node (node (lf 13355901063) (lf 1646787) (lf 3440943) (lf 13355901063)) (node (lf 1286173) (lf 118761685827734) (lf 3441023) (lf 1286173)) (node (lf 8633913991695816810658) (lf 1612345848116297766) (lf 136351656640566) (lf 8633913991695816810658)) (node (lf 12282380438) (lf 66528306159669) (lf 1966309) (lf 12282380438))) (node (node (lf 10403111059) (lf 8486430125394151096454) (lf 3506497) (lf 10403111059)) (node (lf 352291) (lf 1117012018828214424) (lf 13825703964) (lf 352291)) (node (lf 11879702699) (lf 1925227) (lf 117660629778496) (lf 11879702699)) (node (lf 1414162721943142426) (lf 2039929) (lf 138554706460786) (lf 1414162721943142426))) (node (node (lf 100615582834835) (lf 63228026216531) (lf 3539291) (lf 100615582834835)) (node (lf 30239724216359) (lf 68725718605853) (lf 1687587) (lf 30239724216359)) (node (lf 133603213615283) (lf 139104396091597) (lf 15436636262) (lf 133603213615283)) (node (lf 106115557187765) (lf 139104597278908) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1204363) (lf 12953551008) (lf 3424537) (lf 1204363)) (node (lf 6107127827) (lf 16443449557) (lf 3277173) (lf 6107127827)) (node (lf 32438747504683) (lf 8634112179769926238370) (lf 102266795671606) (lf 32438747504683)) (node (lf 16443220149) (lf 1666395641519685682) (lf 136353804124246) (lf 16443220149))) (node (node (lf 11476770955) (lf 1876169) (lf 3359031) (lf 11476770955)) (node (lf 121508719763613) (lf 8120901719) (lf 100065759117336) (lf 121508719763613)) (node (lf 11879686315) (lf 15504007335) (lf 13825949754) (lf 11879686315)) (node (lf 66524279136309) (lf 112434676557187076642734132) (lf 16913309820) (lf 66524279136309))) (node (node (lf 14161240211) (lf 1663051) (lf 3195205) (lf 14161240211)) (node (lf 1400995) (lf 121510733439179) (lf 128653330300956) (lf 1400995)) (node (lf 132504104607919) (lf 1630362445917470762) (lf 126456722931776) (lf 132504104607919)) (node (lf 102816351084699) (lf 16712106216) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 118209782161559) (lf 133605361361107) (lf 3490145) (lf 118209782161559)) (node (lf 56628003266567) (lf 139103053766861) (lf 14631067738) (lf 56628003266567)) (node (lf 133603213598867) (lf 1974503) (lf 16241942642) (lf 133603213598867)) (node (lf 103916399665309) (lf 1056893) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1597587) (lf 581699) (lf 3473695) (lf 1597587)) (node (lf 102814874558611) (lf 1761367) (lf 3449251) (lf 102814874558611)) (node (lf 58827831894059) (lf 860261) (lf 13825916982) (lf 58827831894059)) (node (lf 31339772698647) (lf 134706483585203) (lf 126458467762266) (lf 31339772698647))) (node (node (lf 13624369291) (lf 1026937276964864194) (lf 3359035) (lf 13624369291)) (node (lf 8117414155484147122316) (lf 136903762043093) (lf 126454038577176) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 1621353597059760168) (lf 15369453626) (lf 15906349229)) (node (lf 66524279136281) (lf 139104664576213) (lf 138553901154406) (lf 66524279136281))) (node (node (lf 954862087250813074) (lf 120410416439435) (lf 3162439) (lf 954862087250813074)) (node (lf 1417385) (lf 120960977617050) (lf 11678277678) (lf 1417385)) (node (lf 1466419) (lf 15772442795) (lf 136352327729216) (lf 1466419)) (node (lf 102816283967642) (lf 14020102025498824900700) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 963853893275631750) (lf 133605361344659) (lf 3408231) (lf 963853893275631750)) (node (lf 127005875314855) (lf 139103053652125) (lf 1966115) (lf 127005875314855)) (node (lf 8929061900174174208146) (lf 1925327) (lf 14631419994) (lf 8929061900174174208146)) (node (lf 139100906021021) (lf 3162371) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 4764917767) (lf 1663171) (lf 3260709) (lf 4764917767)) (node (lf 120409073885339) (lf 119311441748119) (lf 3416479) (lf 120409073885339)) (node (lf 129205167038635) (lf 1941733) (lf 15369420854) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 1099011914909499570) (lf 138553095848026) (lf 1396146674501730326))) (node (node (lf 3422740499) (lf 127008023060679) (lf 3522875) (lf 3422740499)) (node (lf 2342934) (lf 136903762043033) (lf 10469269532) (lf 2342934)) (node (lf 20267261994) (lf 136905372803273) (lf 136351925076026) (lf 20267261994)) (node (lf 32439015923739) (lf 9298276040563618513076) (lf 16242311282) (lf 32439015923739))) (node (node (lf 5838675991) (lf 15906480331) (lf 3424599) (lf 5838675991)) (node (lf 1876141) (lf 1810525) (lf 12483584058) (lf 1876141)) (node (lf 92484965266054652776169490) (lf 1941613) (lf 14362894422) (lf 92484965266054652776169490)) (node (lf 68723570860085) (lf 139104664527037) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 119307817394325) (lf 6241820755) (lf 3211625) (lf 119307817394325)) (node (lf 1384489) (lf 1135028616763637916) (lf 16644333688) (lf 1384489)) (node (lf 7852171315) (lf 1695919) (lf 15705161834) (lf 7852171315)) (node (lf 139100905971869) (lf 3326211) (lf 139100905971869) (lf 139100905971869))))) (node (node (node (node (lf 1204359) (lf 175930450911292) (lf 3547567) (lf 1204359)) (node (lf 6107144219) (lf 14832804051) (lf 3482023) (lf 6107144219)) (node (lf 15637749927) (lf 106993846205060452603936802) (lf 15369355310) (lf 15637749927)) (node (lf 12148170901) (lf 1990771) (lf 126458199326806) (lf 12148170901))) (node (node (lf 13356032135) (lf 1745091) (lf 3457327) (lf 13356032135)) (node (lf 51131384569877) (lf 118211594469526) (lf 3473791) (lf 51131384569877)) (node (lf 8633859947400709554314) (lf 1612345298024710182) (lf 138550679928886) (lf 8633859947400709554314)) (node (lf 12282282134) (lf 68727329415221) (lf 16242221170) (lf 12282282134))) (node (node (lf 12013723795) (lf 14564270279) (lf 3522881) (lf 12013723795)) (node (lf 417827) (lf 1794139) (lf 119857237147676) (lf 417827)) (node (lf 792729753094504590) (lf 59930565173323) (lf 119859653066816) (lf 792729753094504590)) (node (lf 103916399648939) (lf 13872528070710125199416) (lf 138555109113976) (lf 103916399648939))) (node (node (lf 118207768879251) (lf 102157552558725185994768402) (lf 3318163) (lf 118207768879251)) (node (lf 56628003282983) (lf 8389369885) (lf 1687715) (lf 56628003282983)) (node (lf 102816619585683) (lf 139104396091565) (lf 15705071722) (lf 102816619585683)) (node (lf 106115557187757) (lf 139104060407996) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1335435) (lf 106115489988768) (lf 3359007) (lf 1335435)) (node (lf 3959644171) (lf 14564368533) (lf 3309941) (lf 3959644171)) (node (lf 58827026571307) (lf 8929260084949279064226) (lf 105565330604086) (lf 58827026571307)) (node (lf 1499191) (lf 1666395090623021106) (lf 138552827412566) (lf 1499191))) (node (node (lf 10403045515) (lf 1745101) (lf 3424567) (lf 10403045515)) (node (lf 121508719730837) (lf 5973401625) (lf 105563317338136) (lf 121508719730837)) (node (lf 12684992683) (lf 1044962122311188646) (lf 117660227125306) (lf 12684992683)) (node (lf 35737953558569) (lf 139104933028083) (lf 128658296356966) (lf 35737953558569))) (node (node (lf 14161436819) (lf 120410416455883) (lf 3260741) (lf 14161436819)) (node (lf 1466531) (lf 121510733439131) (lf 16107405340) (lf 1466531)) (node (lf 132504104607917) (lf 1630361895557480490) (lf 128655746220096) (lf 132504104607917)) (node (lf 103366643826858) (lf 16712106200) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 118209782145171) (lf 133605361377491) (lf 3514795) (lf 118209782145171)) (node (lf 56628540137479) (lf 121510733389981) (lf 15435874339) (lf 56628540137479)) (node (lf 6863008549520194945170) (lf 1974479) (lf 16643981379) (lf 6863008549520194945170)) (node (lf 139100906021045) (lf 1056889) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 873787397950750854) (lf 680003) (lf 3490079) (lf 873787397950750854)) (node (lf 120407060603027) (lf 48934106587207) (lf 3187075) (lf 120407060603027)) (node (lf 58827026554891) (lf 958565) (lf 117659958689846) (lf 58827026554891)) (node (lf 30239992635415) (lf 134156727894226) (lf 128657491050586) (lf 30239992635415))) (node (node (lf 13624500363) (lf 1630279) (lf 3391803) (lf 13624500363)) (node (lf 19193348118) (lf 119311441764505) (lf 16107372568) (lf 19193348118)) (node (lf 1433647) (lf 1621361843598295080) (lf 126456320278586) (lf 1433647)) (node (lf 66524816023577) (lf 139104664576181) (lf 16108044394) (lf 66524816023577))) (node (node (lf 954862087519248530) (lf 8634004080183119200394) (lf 3162451) (lf 954862087519248530)) (node (lf 1482921) (lf 120960977551514) (lf 12214255651) (lf 1482921)) (node (lf 32439284441139) (lf 15772246187) (lf 138551351017536) (lf 32439284441139)) (node (lf 1548349) (lf 14020102025498824769596) (lf 1548349) (lf 1548349))) (node (node (lf 963870385950048390) (lf 8043744303020015894674) (lf 3424615) (lf 963870385950048390)) (node (lf 100617059360903) (lf 1135028616763703500) (lf 1966243) (lf 100617059360903)) (node (lf 3825639475) (lf 1925295) (lf 1687653) (lf 3825639475)) (node (lf 139101174472885) (lf 3187075) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 10134610055) (lf 1728707) (lf 3309861) (lf 10134610055)) (node (lf 120409073868947) (lf 118211661586583) (lf 3359103) (lf 120409073868947)) (node (lf 102816082649227) (lf 2007269) (lf 126456051843126) (lf 102816082649227)) (node (lf 1396146124410372118) (lf 133605831098546) (lf 15435874405) (lf 1396146124410372118))) (node (node (lf 5570224147) (lf 118210990497927) (lf 3277117) (lf 5570224147)) (node (lf 106113677893785) (lf 136903762026649) (lf 100066027552796) (lf 106113677893785)) (node (lf 20267261990) (lf 136905372803241) (lf 138550948364346) (lf 20267261990)) (node (lf 1414163272303001642) (lf 9150688575524852891828) (lf 16644964472) (lf 1414163272303001642))) (node (node (lf 3691175955) (lf 15906611405) (lf 3359067) (lf 3691175955)) (node (lf 1876149) (lf 6241869909) (lf 12885426211) (lf 1876149)) (node (lf 102816619602099) (lf 68726792478765) (lf 14631329882) (lf 102816619602099)) (node (lf 68723570860077) (lf 139104664395965) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 118757524684948) (lf 7852433491) (lf 3309929) (lf 118757524684948)) (node (lf 3825541159) (lf 1135028616360984732) (lf 16912769148) (lf 3825541159)) (node (lf 4094107701) (lf 1080992568866095278) (lf 1966286) (lf 4094107701)) (node (lf 139100905906333) (lf 3350935) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 1335431) (lf 175930450911288) (lf 3383707) (lf 1335431)) (node (lf 50031738724379) (lf 16443416787) (lf 3391859) (lf 50031738724379)) (node (lf 15637815465) (lf 106994141370980030466244642) (lf 16107552814) (lf 15637815465)) (node (lf 16443154611) (lf 1666395641519816786) (lf 128657222615126) (lf 16443154611))) (node (node (lf 2885902347) (lf 1679561) (lf 3522863) (lf 2885902347)) (node (lf 121506840682651) (lf 1777753) (lf 3506559) (lf 121506840682651)) (node (lf 1417261) (lf 15638257891) (lf 105565599039546) (lf 1417261)) (node (lf 100617260679318) (lf 112434528969722038816768052) (lf 16643981413) (lf 100617260679318))) (node (node (lf 14161207443) (lf 15638012103) (lf 3547567) (lf 14161207443)) (node (lf 811043) (lf 1558296054712647754) (lf 10469810204) (lf 811043)) (node (lf 106114751783085) (lf 59930564976683) (lf 12885729344) (lf 106114751783085)) (node (lf 103916399648923) (lf 13872528070710125068344) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 100615582834823) (lf 120410953392339) (lf 3375457) (lf 100615582834823)) (node (lf 30239724199943) (lf 139103053766869) (lf 14362632278) (lf 30239724199943)) (node (lf 133603213631667) (lf 8855504637150434525356) (lf 1966147) (lf 133603213631667)) (node (lf 106115557187741) (lf 3129472) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1597579) (lf 12953452704) (lf 3408159) (lf 1597579)) (node (lf 6107127819) (lf 16443482325) (lf 3375481) (lf 6107127819)) (node (lf 58827831877675) (lf 8929278099347788546210) (lf 12214362166) (lf 58827831877675)) (node (lf 31339772796967) (lf 134706483716307) (lf 14630559834) (lf 31339772796967))) (node (node (lf 11476787339) (lf 1876173) (lf 3506487) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 66526426882073) (lf 13825671192) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 1908841) (lf 119859250413626) (lf 12685025453)) (node (lf 35737953558553) (lf 136905641320661) (lf 16108011622) (lf 35737953558553))) (node (node (lf 10182981059645553156114) (lf 120410282221707) (lf 3293509) (lf 10182981059645553156114)) (node (lf 1859747) (lf 121510733373595) (lf 136349911810076) (lf 1859747)) (node (lf 132504104607913) (lf 15906726091) (lf 16107700288) (lf 132504104607913)) (node (lf 103366643826842) (lf 16712007896) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 118209782145159) (lf 120410953375891) (lf 3539297) (lf 118209782145159)) (node (lf 100617059377319) (lf 139103053766813) (lf 15436374118) (lf 100617059377319)) (node (lf 8929061901273753084066) (lf 1974447) (lf 16644595832) (lf 8929061901273753084066)) (node (lf 103916399599773) (lf 8658034753) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 581639) (lf 811075) (lf 3522847) (lf 581639)) (node (lf 102814874558603) (lf 1540279456911474710) (lf 3219847) (lf 102814874558603)) (node (lf 102816082665643) (lf 1876195) (lf 119858981978166) (lf 102816082665643)) (node (lf 1396146674501828646) (lf 134156727894194) (lf 16107913306) (lf 1396146674501828646))) (node (node (lf 95667109314694) (lf 1468229558381068294) (lf 3440955) (lf 95667109314694)) (node (lf 19193348118) (lf 136903762043081) (lf 136349643374616) (lf 19193348118)) (node (lf 166029410254886) (lf 136905372803303) (lf 128655343566906) (lf 166029410254886)) (node (lf 1531963) (lf 139104933028053) (lf 136355146301546) (lf 1531963))) (node (node (lf 1237015) (lf 8634058123378647646346) (lf 3277139) (lf 1237015)) (node (lf 1876137) (lf 990912328639266970) (lf 12215148598) (lf 1876137)) (node (lf 63225610018867) (lf 129207851638955) (lf 1687619) (lf 63225610018867)) (node (lf 35738222026781) (lf 14020102025498287898684) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10330573028832560988180) (lf 8929188018558074372242) (lf 3457383) (lf 10330573028832560988180)) (node (lf 127005875298439) (lf 995415378645057692) (lf 16241680498) (lf 127005875298439)) (node (lf 4094074931) (lf 1892559) (lf 1876174) (lf 4094074931)) (node (lf 139101174472877) (lf 3260675) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 11208351879) (lf 1859779) (lf 3326245) (lf 11208351879)) (node (lf 120409073868939) (lf 118761685926086) (lf 3383707) (lf 120409073868939)) (node (lf 129205167055019) (lf 1892455) (lf 128655075131446) (lf 129205167055019)) (node (lf 100617327796375) (lf 2007157) (lf 15705350250) (lf 100617327796375))) (node (node (lf 5570256915) (lf 127008023109831) (lf 3350935) (lf 5570256915)) (node (lf 10805805208) (lf 136903761928345) (lf 105563585773596) (lf 10805805208)) (node (lf 166029410254886) (lf 8855486620552901755048) (lf 13087801408) (lf 166029410254886)) (node (lf 1414163272303001626) (lf 9298262528114529304756) (lf 16913399932) (lf 1414163272303001626))) (node (node (lf 3691175943) (lf 113813011087502) (lf 3391835) (lf 3691175943)) (node (lf 1026919682631073954) (lf 8389369947) (lf 12886237248) (lf 1026919682631073954)) (node (lf 133602945179827) (lf 139104396091627) (lf 1597541) (lf 133602945179827)) (node (lf 35738221977629) (lf 139104597410012) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 118757994471572) (lf 5704933397) (lf 3342697) (lf 118757994471572)) (node (lf 7046766631) (lf 193522637176920) (lf 13087653934) (lf 7046766631)) (node (lf 7852204085) (lf 16175177905) (lf 16242032754) (lf 7852204085)) (node (lf 9298023808193998979228) (lf 3449251) (lf 9298023808193998979228) (lf 9298023808193998979228))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10322e3c26d053d 0x1726220840d893e 0x124c21145cb816e 0x11022e6c4750847) (w 0x172410245cf893e 0x16f415884b48ba3 0x175604880b68ba7 0x11122ebc02f006d)) (q (w 0x124c2484445880a 0xae615c82328bb3 0x11a6248849308d1 0x12462c980910a69) (w 0x176e05d840d08cd 0x101e203849d07cd 0x119c2eec49f0939 0x127c21945df87ce))) (q (q (w 0x11de20084768867 0x177424745e1864a 0x178e20284168bbb 0x7422f2c0e90271) (w 0x179e09d80810212 0x7322f4c1670345 0xb8426645eb82ce 0x129c1f345ed8b2e)) (q (w 0xf9c20284a88bdf 0x12142094417882e 0x1a415145f1884a 0x17d604880b88be7) (w 0x17de2d780f30a41 0x522fcc1130275 0x65a2fdc0cd02d6 0xaec1e745fd8362)))) (q (q (q (w 0x18061d683988bff 0x172610285c90175 0x139e2ad84e70029 0x110c235c46d08d5) (w 0x180e0a7820e8887 0x521ffc3ff0859 0x117204ac0950132 0x126c21a445d893e)) (q (w 0x14ba303c40f0c0b 0x25629484db012a 0x13ae2ae84eb0029 0x25404d8093012e) (w 0x14fc26f8014812b 0x14a426d801489bf 0x128e25183e689b7 0x936175824d05a9))) (q (q (w 0x109215ac2b50571 0x87416842b98802 0x127c215452f8436 0x100c217442b8882) (w 0x116a0cdc4150336 0x116e208842f8926 0xffc20842998532 0x144426b8014893f)) (q (w 0x109424284a489af 0x157609e848587ce 0x8ca213c405084d 0x126c24c460985d6) (w 0x100e20184148c17 0x37a306c2bb0799 0xc741f0460f820a 0x13f406f46118636))))) (q (q (q (q (w 0xff420f44fd8b56 0xeb41e643fd81a2 0xc741d8860e883f 0x16ae06483cd079e) (w 0x812307c1e9039d 0x87415244438886 0x52c10446138432 0x185e1d683968c2b)) (q (w 0x2d230cc49b08bd 0xcdc2df40b5893e 0xeb41e4461b8b66 0xfc41f685528c3b) (w 0x18861f685228c3f 0x832211c4230859 0x152216c1f7029a 0x1560c48291015a))) (q (q (w 0x109420084130175 0x6260c181a0815b 0xb42148c2990175 0x173c24e429984a6) (w 0x52200c3e7040a 0x52212c4d309fe 0x16c224ec55909ca 0xc741ca44d387da)) (q (w 0x2b409e44e5862e 0x3e606480f8815b 0x105620a846d094d 0x16f2253c4170175) (w 0x5740e645cf87da 0xc741e5462383c6 0x124c24446258632 0x189e1c484370913)))) (q (q (q (w 0x164a314c09b017d 0x4fa315c51701d2 0x4b409244238846 0xfca316c1cf03a6) (w 0x420c862f892a 0x43408a863181a2 0x18ce24d8486821b 0x11ca31ac113027d)) (q (w 0x2239c4870936 0x10821f9c3f507e6 0x12da1fac4350936 0x142221ac1af0362) (w 0x10ea243c53b0226 0xe841ea4405880a 0x33c18b830c8877 0x14fc0d8856e861b))) (q (q (w 0x182617386088a13 0x10ac0cc463785a2 0x2d605a81988857 0x6fa31cc18707c5) (w 0x126c240463b82b2 0x18f614382768903 0xb6231fc28f07c9 0x1152320c21b043a)) (q (w 0xe842c14455892a 0x74c065862c8c87 0x19160f483e28c5b 0x11d2323c26d05b1) (w 0x9415244758926 0xa2411946498042 0x193612282a08c97 0xb4a120c2410549)))))) (q (q (q (q (q (w 0xc0c2a6464f84b2 0x41c1e746518a96 0x195615c813a8ca7 0x884000862f0891) (w 0xde41ba830a8893 0xf740c583c08c5f 0x19660b381a68caf 0xc8c32dc32f0795)) (q (w 0x197e0b381d28cbb 0x672330c1e503a1 0x62c0ff44238846 0xc5c185466387ba) (w 0xfac1f885548617 0x110e22182fe8aab 0xbe617c822d05f5 0x17ca17dc26d0541))) (q (q (w 0xa3c1ca42b5856a 0x193632682a48be7 0xe72327c64f05b1 0x126c207466582ce) (w 0xf9c2ee83c68ccf 0xbfa334c3a10bbb 0x1864250466b8bbe 0xfac16f83e7058e)) (q (w 0x19b630381c0858f 0xb4c168803304a9 0x66424f80ba8cdf 0x61c1c983bc893f) (w 0xd5e1ab81d28ce3 0x117a339c0bd0415 0x62c0e646678cce 0x105405c4675830e)))) (q (q (q (w 0x59c1cb441587ce 0xa5c22d80ba8cef 0x105e20b80b688b7 0x88233cc1210cbd) (w 0xb6c335445188a2 0x19f608180f88cf7 0x126c250c4a107cd 0xb9433544998932)) (q (w 0x1a0616f866a8cff 0x12a2339c1e70ce5 0xf9c0e18683880a 0x10c622384308d0b) (w 0x8e14f80230541 0x822223c3af0799 0x90c14f4687829e 0x8407c46898046))) (q (q (w 0x1a360d081a30d17 0x1a2a252c4a507cd 0x1a2e0d081a301aa 0xf32347c061016d) (w 0x11942464691873e 0xea611083a9089e 0x68a349c2830799 0x1840cc4695808e)) (q (w 0x1a661d683de8d2f 0xcfa34dc0910385 0x1ac161469d820a 0x88234fc29f054a) (w 0x61c1e0444f889e 0xcd2350c395073a 0x3fe190832501fe 0xb62230c46d08c1))))) (q (q (q (q (w 0x1a0c1f3446d813e 0x1a8e153866a8d07 0xf7a352c2890799 0x1a0c0df46a785ce) (w 0x1aa60f381ce8d07 0x117c24d840f0171 0xc3610f830c88bf 0x5ca185c0cf0615)) (q (w 0x87413a4173819a 0xef618e83bc84eb 0xc3a1dfc31d077d 0x3340b8430f819e) (w 0x48e065812282e3 0x9da092c0cb0249 0x8641214277843a 0xeee18e83ba8487))) (q (q (w 0x5b20b7c0cd02dd 0xc741e0416d819a 0x95e10d82568783 0x9521b3c31b06cd) (w 0xc6419f42558436 0xc6618c8340867f 0x18ba1a0c21d0c79 0xc74338449b819e)) (q (w 0x18f614786568c5f 0xcd2199c3130665 0xc541d543358626 0xe9e18a83a68757) (w 0x9920adc0c502b5 0x84c11b4265842a 0x8de06383048427 0x432182c0c7060d)))) (q (q (q (w 0xfc4221410d8186 0xfe61fc8000860f 0x21fdc3fb0001 0x1064068400187ee) (w 0x106620d80d087ef 0x882068c41d01a1 0x1134110441b8896 0xf9e25483e68443)) (q (w 0x114a205c4930815 0x125c20d441d892a 0x624180008837 0x88220cc4830831) (w 0x11941fc42218906 0x110e232844e87f3 0x521fdc43f07f5 0x33c00a40c98192))) (q (q (w 0x32e0658014819f 0x52066c0cd0029 0x13dc00a443f89de 0x113627a80148897) (w 0x52227c4fb0029 0x1c06f401589e2 0x3600680de800f 0x37a008c01101bd)) (q (w 0x85c11b40df89c2 0x85e10b8304846f 0x85a11bc311046d 0x87c18542178622) (w 0xc2e18b830e860b 0x18ba187c3170935 0xc7431e4311850e 0x33e10f80ce88a7))))))) (q (q (q (q (q (q (w 0x10fa06fc56101bd 0x15ac225443f8ac6 0x11362b4844c8897 0x52227c56f089d) (w 0xfac34040158aca 0x3400380cc88cb 0x124e0eb82028907 0x127a24ac6190941)) (q (w 0xc4092449780b2 0x12a601880a08937 0x101c22044e1839e 0x17bc20185f489df) (w 0x13d614285f289e3 0x13de1cb82870739 0x13ee1f1813306cd 0x81a2b0c04704e9))) (q (q (w 0x1c212456b89de 0xe62212c00d0022 0x18be0a985f384c2 0xf9231ec4030171) (w 0x96c1f2465783d2 0x1a0608181a08ce3 0xf52355c2710549 0x13bc10146ad8932)) (q (w 0xabc02d845a89df 0x1ac604180b88d5f 0x83c105812f02a1 0x5340f2820c8d67) (w 0xedc27d83de8d6b 0x1ade1db83de89f7 0x1a5235cc2610541 0x14142124695809a)))) (q (q (q (w 0xbc41798232884b 0xecc13483948a0b 0x1aee1da839684d3 0x9920c8c19102b5) (w 0x1af61c483870082 0x74235fc23b053d 0x18405d46c183d2 0x1a2e34583c08d87)) (q (w 0xbfa362c1d7060d 0x60c0b846c785ca 0x662364c1d303a2 0x25c0e8419982a6) (w 0x12c13b46cb8242 0x4ac24d46cd85aa 0x15c35c46cf839e 0x1b4e130838a8da3))) (q (q (w 0x18f62f780810c79 0x68236ac25505a9 0xba411946d782ce 0xacc11946d985da) (w 0xaf411942b3856e 0xcec1e742bd857e 0x1b3636682d08db7 0xf8a36ec1f907c9)) (q (w 0x5c236fc3b903da 0x1b860e681d10092 0xe1a186c3710619 0x105a371c4a30912) (w 0xcf41e746e58102 0x1ba61d883cc8dcf 0x2da375c13307c5 0x96c16846ed80b2))))) (q (q (q (q (w 0xbac34c46ef84ba 0x9b437782b28de3 0x1bce0b381ce8ddf 0x1bbe15986ef0de1) (w 0x1a641f081f305ed 0xd941f046f1875a 0x8cc1b186988deb 0x82237bc26b0c12)) (q (w 0x59c34646f983ca 0x1bf6083833e8df7 0x141a27dc4fb0465 0x1adc11946ff86da) (w 0x1bfc28046b78c12 0x1b6636c82d48dff 0xbda234c46905fd 0x7a40e647018452))) (q (q (w 0x110c24683a68e07 0x110e12c864a874f 0x6060c08281074d 0xa06138806d0541) (w 0xf4a1d3c3af0729 0xf3a0c0c3d70302 0x60c0b643af866e 0x56e214815a87a7)) (q (w 0xf5e11c8271053d 0x98e02d826308b5 0xf8222dc1d50801 0xa2c1df448d8262) (w 0x542383c3cb0e0b 0xb22384c0d501b2 0xb84362470b810e 0x1c36084813a8d8b)))) (q (q (q (w 0xfea0dac1b50a45 0xfe2387c089011a 0x74a045c08b011e 0x135a047c1d10306) (w 0x1c28d8011001a 0xa2c141839489af 0x1c4e14182748e23 0x1582148c05b0521)) (q (w 0x58c0e642838506 0x135e28d84d68ac3 0x8ca28dc16b039d 0xec41cb47158492) (w 0x109c09d471782c6 0x1c6e30482d28e33 0xe1a070c0e10279 0x61c0b8447388e6))) (q (q (w 0x1c7e02280cc8e3b 0xe741ca818702d9 0xa8412282428e43 0x9b41ce4243854a) (w 0xe540c3839c8e47 0x4a4318472584da 0x1c940b6839c8253 0xfd40de472784da)) (q (w 0x1cae11d82328e53 0x39607580e50c61 0xf8c1f0825d05ed 0x1cb631285a88c63) (w 0x1be2397c6330715 0x91c1514731829a 0x1ca409f47338492 0xd4418883e08e53)))))) (q (q (q (q (q (w 0xe52188c1d1039e 0xa1416a4351875a 0x9da39ac46d04ee 0x76c0de4737850a) (w 0xc0c2ca415582aa 0x1ce6181838883b7 0x5b238ac7150795 0x9640c18359038a)) (q (w 0xd861b083df07c2 0xf8416581c506b1 0x87438a42cb87be 0xe5c1ca804d06c2) (w 0x1bc238ac711075a 0x37418d816d0596 0x1341b087110e2a 0xf341d68397072a))) (q (q (w 0x16425342cb875a 0x4e6242813886c3 0x1572242c3730af9 0x20c261455d81d2) (w 0x20c26646f18a56 0xda424247158a72 0x34003844a8e77 0x51c241444b8b4a)) (q (w 0x1c26d45a58292 0x136e0088533001a 0xf941f0828f0779 0x3400884de8e7b) (w 0xf1a39fc549000e 0x7c4370446988d2 0x18fe31f83bc8e83 0xeea375c6eb07bd)))) (q (q (q (w 0xb8426843bb8c7e 0xc3c1cb44d185be 0x1cce39983188c7f 0x95616c864f04a9) (w 0x166a07ac0f5034d 0xb9626884c505ca 0xf82268c6430afd 0xdac182459b86fe)) (q (w 0xeb41f0464386d2 0x1d16181851c8e87 0xd9a3a3c1e30415 0xf8408f874984ba) (w 0xe7c2f9411f87c6 0xf843a483e28be7 0xa8401180708e93 0xf34124869c8e97))) (q (q (w 0x1a741e7474d8796 0x1d341df828b0452 0x5d401d81908d3b 0x6460f4820882eb) (w 0xc623a7c33b0705 0x3fa18cc38306d6 0x6bc2b540ff852a 0x1d460a78190852b)) (q (w 0xd2a1afc35f07c1 0x1d4e08984a10902 0x1712190c4730641 0xcfa239c3eb07da) (w 0xa5219fc36d06ee 0x1784252429587e2 0xab425b45c58606 0xac425845e18556))))) (q (q (q (q (w 0x1a222f0c5e10b16 0x8223aac29f048e 0x5ca3abc14703ee 0x1d660d281a1008a) (w 0xc3a185c21f0615 0xa6c141430f843e 0x110e10d84428507 0x120a353c3b30d4d)) (q (w 0xfa421d44838022 0x3d603780f48877 0xad23adc3f10405 0x14bc33742b58012) (w 0x19be27286a08a5f 0x1d32350c21d0ded 0xfa433446f78c4a 0x39606080e48cd3))) (q (q (w 0x95a241c0df0905 0x136a12bc033059e 0xf041cb44db8a66 0xb6c169453389ee) (w 0x1d7618183228e9b 0x5ce0b9800501f1 0xe5a3afc01d0349 0x44227432b8656)) (q (w 0x113e2d48007001a 0x73a2d4c02d03a1 0x126c0e747618086 0x78c06c86230937) (w 0x1d8e1b283e48c47 0xeee1b283bb0de9 0x1c0068011019d 0x5742414317862e)))) (q (q (q (w 0x3400880c88ecb 0x51c37c476781be 0xa1e14383be8ed3 0x1dae2df83a10b75) (w 0x148a21ec4190879 0x524104476d8742 0x1dc6025839c8edf 0x8a3b9c26d0729)) (q (w 0x7bc3b2477584da 0xd623bbc1d303a2 0x840d1430d861a 0x68a3bcc1670dae) (w 0x8601080f10eca 0xa9430982450c95 0xedc35240f18542 0x7e00f875e8c97))) (q (q (w 0xefe0b3815d077d 0x68a021c04303a5 0x9843a646a580da 0x69407987648e9b) (w 0x714104475f8346 0xfa424c843a838b 0xb242f983d487d3 0x126638383ce8877)) (q (w 0x7b40e745f3867a 0xc401a86468e0f 0x3400380148ef7 0x32a00ac59f0022) (w 0x12722cfc011000e 0x15dc008800d000e 0x15e407485128efb 0x1e0621385f88eff)))))))) (q (q (q (q (q (q (q (w 0x17d4262c0830989 0xee43be47838172 0x5341c0836d0796 0x1ca23bec6870412) (w 0x5407487298226 0xdac1b48425087e 0x136c0ea815906de 0x120c30b844b03d2)) (q (w 0x440068007062e 0x7d40fb83c30e5a 0x68426b44258efa 0x4400380c9084a) (w 0xf0c396800d0906 0x1df40fa81f701be 0x44c04184ca884b 0x103c30281bd037e))) (q (q (w 0xf6c1c1443f8f06 0x53c3be833d0796 0xeb41e54425884a 0x131604884c48897) (w 0x12c226dc1e907c1 0x1452258c06100b2 0x16e25884ab00b6 0x12c609d85f10be9)) (q (w 0xf9a396c0e90159 0x3a409c477d8f02 0x148c07485b08f03 0x12c608984b08f0b) (w 0x9b432780f105a5 0x91c12485c68f0f 0x1e2604186ec848f 0x80a3c5c1630d75)))) (q (q (q (w 0x5fc0684203835e 0x104a0bfc31501fa 0x3a42d643158caa 0x195609e85f90a3e) (w 0x15aa3c6c3ef0b79 0x59c1cc478f8362 0x1e4e02282a08f23 0x1e5618783530249)) (q (w 0xf2a3cbc08d07e5 0x13dc13a4337866e 0x186421d44f7873a 0xfac278443b8c16) (w 0x1e6e1b785888f33 0x1e3a1f9c05f07e5 0xb8438543ef87de 0x10061f8840085c3))) (q (q (w 0x18e21d5c27d0755 0xe7c36946398306 0x1e3e1d683e28da7 0x18ea341c1590d05) (w 0xcd4191479d8c0a 0x1e7e1b98570866b 0x38c1fb80890f2d 0x55409f81dd01ce)) (q (w 0x10142138685037a 0x1741f940e787ce 0x7761f884ee82ab 0xeae1c483ab0719) (w 0xf2a165c3090595 0xecc1f143098672 0xfde08985e487e7 0x1722277c1130379))))) (q (q (q (q (w 0x61c34e468580ae 0x92437e469d8dee 0x1aea37ec41f0896 0xfc43be415f82be) (w 0x12041a6452d8a5a 0x1aee181834d8942 0x161c296879b0a05 0x1b32296c5430f3e)) (q (w 0x1dda1dbc3b7069e 0x4b40ff4543812e 0x4fa2c3c1cf03a6 0x1b0a2f8c0bb0be2) (w 0xaa422846cd862a 0x11460d682068553 0x19820f0c43d03c1 0x16f221ec6f90256))) (q (q (w 0x3823bbc2ff0556 0x15c25281a50572 0x29c0e740e1894e 0xa3c1df47978156) (w 0xa2412482c0877f 0x1ab23cfc3cd0796 0x6d425546ad85be 0x342cf41b5886a)) (q (w 0x3405044ab81be 0xd8c1f2459f8022 0x7323d0c5050466 0x126c0e6470d8e1a) (w 0x1e8e1f885408937 0x6823d2c1f10ec5 0x1c00680c98192 0x133404285968f4f)))) (q (q (q (w 0x77e0ef83fc8f53 0x130a3b1c1fd0ec5 0x1a323d5c573010e 0x1405047ad8eca) (w 0x1d9438347af8006 0x27424e4707801a 0x1b6c119449d813e 0x1e9e24187a68db7)) (q (w 0x14602881fb015d 0x16da057c0cd0191 0xae438640c9890e 0x13c20fdc41302a6) (w 0x6c42c044878c3e 0x44226461f8a26 0x112a386c00d000e 0x54c0ce47b1867a))) (q (q (w 0x1ed61d883ca8f67 0x1a6a3d9c7b30399 0x10942be469b8226 0x1ee609584aa8f6f) (w 0xeea3aec0e90eb9 0xfac2c147bb83ee 0x17d62fa85368f7b 0x16da3dfc1090dc1)) (q (w 0x1f062dc85b5084a 0x1d223e1c3ed0b01 0x16fa3e2c0d903ea 0x44c2da47c787d6) (w 0x443d347c98a72 0x1e7420740df81be 0x17d62fa85948f3b 0x13aa3d3c14d0411)))))) (q (q (q (q (q (w 0x36008800d000e 0x1602275c5a30e19 0x32158c4af0562 0xac417f400d8b22) (w 0x164625587028563 0x16ba386c5d305fd 0x120c30b47cb86ee 0x1eee06c87ba8f9b)) (q (w 0x15f23e7c7110cdd 0x1bc06747d186d2 0x44c2dc47d380da 0x1cc43d645b98a7a) (w 0x57431147ad8c4a 0x1f5606a85f28c47 0x1e9a11fc23f0545 0x5341c147a783ee))) (q (q (w 0x68a3ecc3650faf 0x190c0af87d90906 0x57e1b584250e66 0x91419482690585) (w 0x1d22399c2a1054a 0xa0c1ca448d891a 0xb0a3edc3ad083e 0x91615082a5048a)) (q (w 0x1d923eec3ad0ded 0x6440d181a50206 0x5423efc1e90c22 0x9407c41518262) (w 0x1a340b98758804b 0x16d43b5873882e7 0xa9c33d476b8b76 0x1f8615585888cf7)))) (q (q (q (w 0x82c1e780790fbd 0x94c05747e383d2 0xab42c447e58436 0x96412b42ad896a) (w 0x5fe060817e84af 0x1d823ddc4250f75 0x10943ea4761808a 0xeee06c83ba8fab)) (q (w 0x1ab2320c6410db1 0x189434e46ad87d6 0x1b6612f837c8d3b 0x1dae2de876b0b5d) (w 0x9dc142822d0da9 0x120c2c8422d84aa 0x7d438482088b23 0x1f963f282d48dab))) (q (q (w 0xe523f3c12b0249 0x100c3c147e9843a 0x21c2c947eb8bde 0xdec2be47ed8992) (w 0x3843f8c5070fdf 0x56e000815a8fe7 0x3843fac36f0dfd 0x89434f47f78fe6)) (q (w 0x40c35942258432 0x6fc317870a8d3f 0x8ca0dfc43308ba 0xa9c35c44338d7e) (w 0x1a06340868c8c5f 0x82a359c7e10b79 0x59435246b983d2 0x6840a081cc8d4b))))) (q (q (q (q (w 0x88c10e82248283 0x5063b28140844b 0x1b41cc828b0489 0x916138828102d2) (w 0x1902145c2530af9 0xf7416a40998132 0xc1401a867709ee 0x190633c81cf03a6)) (q (w 0x1afe0e881f10e0d 0x27c2cf80ef0dad 0x17ac0e981ed03e2 0x19022cfc167023a) (w 0x464383464182ce 0x2c32041198d7e 0x8e412682328c83 0x2be11280ae8d7f))) (q (q (w 0x139a112c2ef05a5 0x1243b840af815e 0x1b6036878689cf 0x1c1e0b482710739) (w 0x1c2e005809f0e69 0xa7a127c24f05a1 0x1aaa14fc21d0432 0xb4618580cf0fa6)) (q (w 0xc82127c24f0a5d 0x534255430b8606 0x12ae07485fc8643 0x1caa0e0c7ab0381) (w 0x1c822fec5c7053e 0x1aae10f821d0026 0x1432090c1210195 0xb22395c54b0e5a)))) (q (q (q (w 0x1754333872d8122 0x54258800c8bab 0x1642e5400d829e 0x8a417a40158406) (w 0x12543964203844e 0x172e14783cc8963 0x145e28b81130f01 0x199e2c187990ae5)) (q (w 0x5b2219c4e50865 0x194c10744e584e2 0x1cd63c6854e8ca7 0x81a11ec23d0569) (w 0xb8426141b5836a 0x1141ce42b58ae6 0xc14170c2a10e42 0x984150843300d6))) (q (q (w 0x1864235870d0e5a 0xb6c0db84a10bde 0x11ae33382f105e6 0x1c020cdc19b016d) (w 0x121c2b94701844e 0x1dc61f8854e890f 0x121a3c6c33b0af9 0x70a243c667083e)) (q (w 0x178c20285f50226 0x6dc04882c908c6 0x1e0c30381c288c7 0x118c2ca8113098a) (w 0xe5c1ca815304c2 0xdbc37f836b060a 0x173c3f544c585b6 0x13941ca44c5898a))))))) (q (q (q (q (q (q (w 0x13961bc83050c7e 0xe54219c4330609 0x164a2fac229044e 0x118439685950a2e) (w 0x3841b584618bde 0xb6c1b786ff0f86 0xc6c28285f504c2 0x199c24381f907c2)) (q (w 0x173c2354517898a 0x1652235c517098a 0xe5c180846b0ea6 0x1fdc272816d0dfe) (w 0x9c428b87c50b9e 0xc6c1ad85050bea 0x199c26281f907c2 0x113a0b6c1b7090e))) (q (q (w 0x534006430187da 0x5b41da84530412 0x121c333836f0dfe 0xc6e24a82b4801b) (w 0x15c227c5cf094d 0x98418d446b8542 0x3600685cf08d6 0x15ca170c43305c1)) (q (w 0xfb4064431b8962 0x1662235c1b70867 0x1864396849587da 0x3a4235813f0842) (w 0x1bfc23084d30c42 0xc6a09fc36f06d6 0xb84130813f0b9e 0xbcc1d981b705b6)))) (q (q (q (w 0x360b68667001a 0xe743aa87d70905 0x175424a413f86d6 0x57c02b813f04c2) (w 0x1fdc2e786430d0e 0xf6422983b5001a 0x121c16d816d063a 0x1c32006c7d10cce)) (q (w 0x3209fc5df0b9e 0x132a006c667083e 0x320afc54d0d8a 0x1bfa0b6c7c30cf6) (w 0x54c130836f08c6 0xdac1828617072a 0x5b433383ad05b6 0x11bc20281c085c3))) (q (q (w 0x1dc417f41c18226 0x57e0e0815e8637 0xc141ca82610569 0x11740af86ff06f2) (w 0xa9c170831b08ce 0xeb4144863103aa 0xb6c333800d02da 0x6fe04381be82bf)) (q (w 0x57a0e0c3090609 0x15cc0b686670f6e 0x57c312850482bf 0x340b682b70cce) (w 0x6fc18384be82bf 0xa9c1b4831b08ce 0x15cc3db81d5075a 0xeb414482db0c62))))) (q (q (q (q (w 0x57c006816d0cce 0x7e4183854882bf 0x57c282861103aa 0x34153816d056e) (w 0x362ac82db0cce 0x57e33b81670d15 0x1d2a0b6c0850dd9 0x3429541bf8f26)) (q (w 0x16041f78512856b 0x1bc32c42e18a82 0x24c06540f781ee 0xc6e2f586f30062) (w 0x14ac182815f05c1 0xc1427a800d06de 0xa5425743b386d6 0x1e0214ac5410a26))) (q (q (w 0x1a2413082c7068e 0x19ac30582a70302 0x15ec2bc85130942 0x15542ba85570b06) (w 0xb6c37f83c3070a 0xdbc1b583b30406 0x117614181a2868f 0x199422e86e70df5)) (q (w 0xdbc15a834702ce 0x15cc1b583050766 0xae42f382c8868f 0x1bfc25084a50c32) (w 0x13d4337826108e6 0xad40f3836b060a 0xbe41a3836f05b6 0x144c1b084ae8767)))) (q (q (q (w 0x3429586730f7a 0x1eb21b0c34705f2 0x14ac0f383610d0e 0x341b783b306d6) (w 0x362b9834705f2 0xd1e0b3845d0cc9 0x32a006c00d0af9 0xe4c1e64361823a)) (q (w 0xfbc29043b38d12 0x32230c5bd0a9e 0xa24344446386ea 0xda4006446b850a) (w 0x7ac1a98532890f 0x15aa0e9c1cf03a6 0x121c2a784730c3e 0xb6c339813e83d7))) (q (q (w 0xad40f5848708e6 0x8c417a413f85f2 0x2a42f541eb845e 0x11ac0af81d306a6) (w 0x341b8820305f2 0xa3c3c8415f82ce 0x57c09f41d3850a 0x4e209fc2b508c6)) (q (w 0xe3c1ac81090efe 0x57e2aa8689079a 0x8be2d780e90a41 0x155416d86a302bd) (w 0xe3c1e6415f8dfe 0x57c09f438f8d12 0xbd41ba825904ba 0x34101837108d6)))))) (q (q (q (q (q (w 0x29c329800682bf 0x7340e780cb0236 0xf341d982710762 0x1e0f386cb0d12) (w 0x1c15387c70cd5 0xb6c0af82b506d2 0xdc4101813f05f2 0xd62003c1eb001a)) (q (w 0xe3c140806f0242 0x2a432f411b8bd2 0x46c1a383530bd6 0x96412e820305f2) (w 0xdc400381d305ea 0x1e15a800d027e 0x32a006c1bf0739 0x1c0c0e7811d0f5e))) (q (q (w 0x2a60f482710726 0xe740b585a50321 0x11ac3c586310152 0x7a43088379061e) (w 0x2a600382b505c2 0x7a43a4848d0df1 0x4861b5857c8237 0x8240a7814d0b21)) (q (w 0x1844182837d0f16 0x2a4090800703d2 0x1c0a054c2b505c2 0x2a209fc1e909c2) (w 0xcb2054c7d10e02 0x6fc03882490c92 0x73c1c883930e66 0x46c10580a70a36)))) (q (q (q (w 0x19cc1b5823b03d2 0x46e0f486110a0a 0xe4c26d837f0321 0x120a006c305001a) (w 0x3412487d90ea2 0x29c0e786110a0a 0x7a4182878b0416 0xb8415a80a90236)) (q (w 0x50c0c8400d800e 0x29c360800d06fa 0x2a408d81e90416 0x3615a800705c2) (w 0x2ec20684670561 0x29c18880f100ae 0x341b485cf0416 0xb6c05482f30ce6))) (q (q (w 0xad417081e90c22 0x53c190400d800e 0x7a43cb820a8153 0x50e14485ca8237) (w 0xc1430b87b10905 0x7b40f8857d06d6 0xad431281430c62 0x50e003800d075a)) (q (w 0x50a0afc3170f99 0x1e341e441438fa2 0x14141d682f30566 0x340a181f30c22) (w 0x17aa006c007056a 0x19dc22986f30952 0x17aa0a1c6430e0e 0x1b5a018c6f30062))))) (q (q (q (q (w 0x2bc01883dd0656 0x59c003829301ee 0x2ba07bc00d056a 0x19dc07a84530062) (w 0xa4c07b830506fa 0x3415a814302ce 0xb4419482428063 0x91413880630e0e)) (q (w 0x3401880050016 0x7cc3bc831a8063 0x3400382b50062 0x18e2e880b68063) (w 0x1cd43fb40af8a82 0xc6006803106d2 0x46c0b386a5027d 0xad40b380070062))) (q (q (w 0x117420f4031801a 0xad41d681670f22 0x1564003800d0062 0x362688580800f) (w 0xfac2dd84250b85 0x3d610f87e88063 0x67207bc0e90845 0xfd4277411b8efe)) (q (w 0x78c3b0413f8bf2 0x68401080730022 0x1f5431287650346 0xc5405d40118e62) (w 0x9ec01f84488287 0x6407e8128807f 0x4f409d8039004e 0x178c21380bb0172)))) (q (q (q (w 0x1114103820502fa 0x61403d80528033 0xac05980b1051a 0x25c00581d1039e) (w 0xfb401885c08057 0xe60b280428063 0x10e0b281cb0459 0x13dc0ff80ab05a9)) (q (w 0x1bcc0b383050c82 0x97c1b9825680a7 0x1f6c377841e80f7 0x2ce09d86fe8163) (w 0x1dc2094c1090285 0x1c2a0a1c7a306da 0xc120bec125006a 0xda42b241bf864e))) (q (q (w 0x48e0be8122839b 0x5f617582e70db5 0x195429a855d0a15 0x7ae0a184a683a7) (w 0x80e1c484890945 0xc0c1b7868d02a6 0x1b9c2bc83690af6 0xf341d6857f073e)) (q (w 0x8ee1b6814306d6 0x12240ac86910711 0xdb411d85130946 0x1efc1a542438286) (w 0xf92122c35b07b6 0x1284240824508b6 0x50c1dc82430a56 0xdb42bf85410476))))))))) (q (q (q (q (q (q (q (q (w 0x14040848780848b 0x9141ee836f0dc2 0x144c0a185790772 0x90c295836b0476) (w 0xc0c1e6836d0afe 0xdb42bc841f0afe 0xda42bd423b86d6 0x10ea11dc36d0476)) (q (w 0x50c2f7424385c6 0x95e00c83e6848b 0x82213dc72f0941 0x78c3b4876f0282) (w 0x50c10340dd81ba 0x94416c41418402 0x94616f82fe840f 0x1d22140c711088d))) (q (q (w 0xf82146c0d90772 0xcd20f6c1ed0cea 0x1c141d74293831e 0x15742c242b1866e) (w 0x162428a850306d6 0xfb42c542b58f36 0x16241f5858d084a 0x9d215ac2b50286)) (q (w 0x12e14282cd0096 0x113213ac0830829 0x15aa049c093012e 0x15c0f542d18286) (w 0xb8e0a1841685c3 0x149a173c079017d 0x14e217ac53b0362 0x49217cc5970122)))) (q (q (q (w 0xc3e0e887e70df2 0xc4624c833d0fdd 0xda18ac7c7094d 0x1da40f2812b0b52) (w 0x740ae84830df2 0xb4360431b8c4a 0x15c18a85d7006e 0x59c00e831b0faa)) (q (w 0x5240c88310803b 0x5740b3831b003a 0x80a01bc2e1003b 0x97c2ac42038606) (w 0x33401b821b0432 0x1f543d6403782ca 0xc3c314820a8623 0x382187c1eb03d2))) (q (q (w 0xefc3cf43158f8e 0xc860ea86ac8637 0x9da18ac3150a0d 0x105a193c2870d26) (w 0xb4c04080570f8e 0x59c0b2815d064e 0xdc033806f0636 0xca400882e28653)) (q (w 0xc6c19382d30102 0x15c0ae816502ce 0xc6e01b806700de 0xb541a0834f07bd) (w 0xd5416c432785a6 0x1e7c1ee827703a2 0xc3213bc3270c96 0xb3e3cf83d9059e))))) (q (q (q (q (w 0xb3c1f283b707c5 0xc3c13b81c70396 0x15c0b281670636 0xdc09a806f00ce) (w 0x19ac3a6829684ef 0x51214bc4a3085e 0xdd42d2837b0086 0x141c0ae816502ce)) (q (w 0x67c0b380110c4a 0x1bc033801f0012 0x8b2021c277006e 0x5940b3837b0dca) (w 0xdd40a1806f00ae 0xdc13b80430dfe 0x16940e281448087 0x16241568262828b))) (q (q (w 0x38401884b50b2e 0x59c00880430dfe 0x18940a2806700de 0xdc004801f05c2) (w 0x260b2815d033e 0x4602b842503d5 0xc615982bd00e5 0x44158831105c1)) (q (w 0x461b7816702ba 0xaa01bc7390995 0x442be402b85e6 0x51400883148087) (w 0x240078625003a 0x19e0ae8165033e 0x1e4380833f079d 0x54404f80bf07ca)))) (q (q (q (w 0x189408c87b90a86 0x4660f4820b0322 0x1f8c018802b017d 0x4640698107079e) (w 0x644312800f0006 0x51403381e90416 0x67c0ae8165003a 0x10c0088009001e)) (q (w 0x27c3f240098c4a 0x2417040118006 0x1a7200ec1a50013 0x50c070402b8ebe) (w 0x17cc01581a48087 0x240ae81670906 0x37407780de8057 0x3761f6846880cf))) (q (q (w 0x37e3e184250f79 0x1ea08cc36b0ad1 0x19f40128657003e 0x7e21e81030262) (w 0x83a012c3ad0919 0xa04160407b8d3e 0x35c1b983050162 0x92419c83ad01ea)) (q (w 0x41c20f820f00f2 0x3540d287590896 0x54c31384ee8163 0x16ec18182e70346) (w 0xf3c0ea81f9073e 0x1ec10486f70fba 0x3cc08285f70dfe 0x16d405880ef0206)))))) (q (q (q (q (q (w 0x6342be853906e6 0x1fdc2e787f70f8e 0x2c62e787f680f7 0x5cc0fb86fd0411) (w 0xddc3e386d509d6 0x1ec3fb857d06f6 0x2c61b6807b8162 0x382077c4730fed)) (q (w 0x1ec37f80b101be 0x1f7a03dc07b06de 0x1a0400481a5003e 0x173c104857d06ee) (w 0x1ec0f487ef0fe6 0x68200fc3150013 0x7c3b4802b00ce 0x1ec00480ef0c4a))) (q (q (w 0x7600e81a08013 0x12742b880df052d 0x190c33282830536 0x68c02b802106da) (w 0xa9c31284250056 0x24398801d0b56 0x1854311401f80f6 0x1f543b381e306d2)) (q (w 0x743988021003e 0x76004807b0c4a 0x743fb836d0f85 0x34c34640098012) (w 0x760b3836f06d6 0x126c0ea86850345 0xdbc1b68541003a 0x59c004814306d2)))) (q (q (q (w 0xe40968760803b 0x33c10e8664803f 0x1e5433240218196 0x2c01c8047003e) (w 0xd6436c401f8bd2 0x15cc3bc849c8057 0x160c05b840f0486 0x2040ea81430986)) (q (w 0x7c40b381ef0b0e 0x1a3201cc00901b2 0x15c01c837b06ee 0x3e201cc16701a6) (w 0x62407a863f0656 0x137a023c0d50316 0x15c00481430b92 0x17242a04067803e))) (q (q (w 0x13dc182837300f7 0x240a18067013e 0x17a40ea8057003e 0xdcc057406782ce) (w 0xaa057c143060a 0xa7418e83db0b3e 0x7fc0578665072e 0x2404b8033005a)) (q (w 0x7401c81d500ae 0x7240408167008e 0x137a015c5e900ce 0x50c040802b00c6) (w 0x17a402b801f0012 0xa7412f402b83aa 0xc403f402d80e6 0x114c331805505da))))) (q (q (q (q (w 0x1ac02984f70022 0x19941cb831d005a 0x19e408e830506fa 0x840178035001e) (w 0x7c004802b0cbe 0x11c00e85e90072 0xddc03d400f82ce 0x15c0048143001e)) (q (w 0x3e3bc85e903aa 0x20402b800905c5 0x3e2f4800f0de6 0x15342a582030aa1) (w 0x109411d40118286 0x7e06c8740803b 0x1c6a010c2ab05fd 0x50a015c22904ce))) (q (q (w 0xfac363402d81be 0xce1f582508063 0x8f201ac299049d 0x8c40154039844e) (w 0x11e10c86be8057 0xfa029c3eb0cfd 0xfc42b5403f842a 0x8040a1820480c7)) (q (w 0xe6115803880cf 0xe62035c2bb0ee9 0x7a40e786450096 0x1ce15580dc8097) (w 0x37203dc3130645 0x1c0418c40978366 0x1ac4041866c815f 0x7a430885908163)))) (q (q (q (w 0x1bfc00480428197 0x37620182448087 0xb2206fc6390905 0x5ac1ce40e188be) (w 0xbd428540ef84e2 0x1e3c099869881e7 0xb5439b82d881f3 0x26612980988207)) (q (w 0x41629680090569 0x13c109841d0811 0x102c03b827f02f2 0x2ec35784110082) (w 0x16424b8017055e 0x3f419140178366 0x9d4266404f8202 0xbc41f940fd8f8e))) (q (q (w 0x14dc18185348203 0x4b63a2851e823b 0xe5414282cd05ed 0x78c2b0413387c6) (w 0x57637e8190828b 0x15340a1877d0a4d 0x10e1bd804282e7 0x50c1f683eb0f81)) (q (w 0x8e3e7802282f3 0x6262dd836d0afd 0x39a018c2ab0061 0x1c8c0c441138226) (w 0x12dc21284b48317 0x67e1f584b907da 0x32c0a283b5023d 0x6440a58149028e))))))) (q (q (q (q (q (q (w 0xdd43a4411f83d2 0x1a3a0a2c14b03d2 0x173c2f785210806 0x61c1dc81cf0102) (w 0x52c0a480cb028a 0x82400482b503d2 0x45c00f414583d2 0x45e004811f028a)) (q (w 0x1bfc290822f0845 0x7c0958208823f 0x127a0a2c1e90012 0x1dda0a4c0bb03f6) (w 0x2e420684670b9e 0x195c3a1808105b6 0x1e9c09581310cc2 0x7a400482b50322))) (q (q (w 0xb2c0ae412b828a 0x7a400483ad0e92 0x47a098c4250256 0x29c1b8860f02a6) (w 0x45c02d8425017e 0x24370820b0212 0x47e1dc81e90262 0x126c092800b02e1)) (q (w 0x241dc86e1023e 0x4c4095811703d2 0x64408383ca823f 0x516095811f0196) (w 0x51406a81510321 0x109408f84db022e 0x1b7c09486e081ab 0x16c00486ff03d2)))) (q (q (q (w 0x3540988009022e 0x3a40d984b281ab 0x2405681490f0a 0x7a437f805b0a42) (w 0x47e00480d5022e 0x104408483ff0f65 0x4a607480bb0be2 0x12e1da81630095)) (q (w 0xa42098c00900b5 0x28c09485b1002e 0x1ae437f81e9017e 0x2415a80d50bc2) (w 0x12ca00bc131022e 0x1bfc0f480170252 0x47a00bc131022e 0x2400b851306da))) (q (q (w 0x16c227401786d6 0x5e00480d5002e 0x104c15c822f0279 0x16e37f80090172) (w 0x16c05fc3770af9 0x7b202dc1170102 0xdfc065849b0396 0x32e0f4814f06d2)) (q (w 0x45c095819100b6 0x24366852080b7 0x35636081090dfe 0xbdc03a828900f9) (w 0xd8c3f381230006 0x5840c284db06be 0x2a406f804b030e 0x1b0430780d5029e))))) (q (q (q (q (w 0x5c339819100b6 0x7a430881170256 0x1f2200bc009056a 0x12e37f8433084a) (w 0x50c02583eb0b71 0xfac27e404b826a 0x1094301874700b7 0x11ca03ac1430d6a)) (q (w 0x1d60a180750d72 0xa3410680250dc1 0x1d43e385cf03d2 0x4240a180090096) (w 0x4cc0df861c80eb 0x3d412e80a70566 0x1b841d687430f1e 0x5c360828d0c22))) (q (q (w 0x243e385cf03d2 0x12c03a81090286 0x1f61f585b280eb 0x1d4212836d0f79) (w 0x32c0c840a78286 0x29c23986c10e62 0x12c03a8109026a 0xc2c0c4404b8286)) (q (w 0x16c13082350e2e 0xa84151839f060a 0xdac197833d0c36 0x17fc15d860d0e62) (w 0xfac23981430972 0x29e0cf814280eb 0x2a62f285cd0eb9 0x50c00483eb0a49)))) (q (q (q (w 0x2a632d80a88197 0x2a40c483810f69 0x61c19b807d0196 0x5340a7847300b6) (w 0x5e42cd805b8286 0x109418081870096 0x534025817900b6 0xad202dc143029e)) (q (w 0x16c3e340a98d86 0x37e384816e81ab 0x1b8438e800b0fcd 0x50c004848d051a) (w 0x173c01280df004a 0x16c09a81430012 0xdb4003405b81aa 0x8240a140d58b8e))) (q (q (w 0x14ea02dc05b01bf 0x1e1c054411787da 0x100c0a18009087e 0x75402581bd0872) (w 0x35c08b815300b6 0xc0431080450092 0x7dc21283d302de 0x50c00481e903f2)) (q (w 0x1f2024c05b0306 0x75439480e906d6 0xfac29e40a98196 0x18403a82b4823f) (w 0x1f407b805700b2 0x12c0a1800906d6 0x1d6065817902a6 0x12403a80a9023d)))))) (q (q (q (q (q (w 0x1260bc805b02a6 0xd441828309062d 0xf4c0b7804d075a 0x173c3e381e903ee) (w 0x1d60c181430012 0x622024c05b0092 0xdb4016405b873a 0x1f63678702805b)) (q (w 0x20c2cb82250999 0xe2c04082610d36 0x62429c81590386 0x5e42e78521004a) (w 0xb4246839f0012 0x4ec21086330c0a 0x12406f807d0096 0xb43e38143026a))) (q (q (w 0x12601687c6804b 0x7e4266804b0161 0x50c02481e90a72 0x96016802503aa) (w 0x185c1d681c102bd 0xb601685ce8097 0x9203ec6010311 0x941b9857d06d2)) (q (w 0x1bfc30a85ce804b 0x13aa054c143004a 0x1bfc0a3876f051a 0x50c0548425004a) (w 0x1bfc1ba81430412 0xdd437f40a9804a 0x183405340b1804a 0x243478789056a)))) (q (q (q (w 0x12241c4839f0286 0x18ec21c84370806 0x5640fc84cd03aa 0x1bfc1bc85af0606) (w 0x12c0c48179004a 0x1d40fb84eb01ae 0x2a40fa802d084a 0x133404181430162)) (q (w 0x2a40fc802d084a 0x109429040258286 0x940a180090c42 0x942128538804b) (w 0x45c0a180a903d2 0x50c05481e9004a 0xb62998188804b 0x12e35880830f39))) (q (q (w 0x18f4012c0250091 0x1d601284a68093 0x9420a408380b2 0x2a60308074814f) (w 0x622058c26d0311 0xe6c0c440cb8732 0x37e1c283bc81af 0x5c207bc5fb0311)) (q (w 0x9417f4117870a 0x48e1d68188823f 0xf12094c025078d 0x9ac0c4412b804a) (w 0x4ce13981888263 0xf520a1c3930311 0x59c0c44145804a 0x52e0b581888293))))) (q (q (q (q (w 0x6220a7c1690311 0x9433541518c8e 0x57e134818882bb 0x17720b0c025080d) (w 0x941f34163804a 0x5a601284a282cf 0x17ba0b5c0250941 0x94252416f804a)) (q (w 0x5e627a818882e3 0x105a0c1c6a70311 0x940c04185804a 0x61e35081888303) (w 0x6220cfc6e90311 0x1c9c0c441a187ae 0x69639281888347 0x6220dfc0250b89))) (q (q (w 0x9437141c18a36 0x71630b81888387 0x6220e4c7750311 0xe141dd41cb8ee6) (w 0x7ae3a1818883c7 0x6220f6c3850e79 0x1dec0c441ef8e42 0x7ee3c3818883eb)) (q (w 0x6220ffc2470311 0x107c0c442018f1e 0x39e01280e68407 0x4e2102c0250d75) (w 0x942ae4139804a 0x83601284508417 0x1eea107c0250d05 0xe143b54213870a)))) (q (q (q (w 0x89601287f6842b 0x622036c06d0311 0x9400a422789ce 0x1e0038188802b) (w 0x6d2114c0250f01 0x17f40c441b5804a 0x8b635581888457 0x1f52006c3850019)) (q (w 0x9400c4231870a 0x74e01281d28033 0x62211dc3510311 0xe1414340f581ea) (w 0x90e0128492847b 0x82123c0250699 0x9414b4021804a 0x3e00781888493))) (q (q (w 0x622008c3850021 0xe14364424f8bd2 0x1ae035818884a3 0x7a12ec02504f5) (w 0xe9c0c4401f870a 0x40e1c2810284c7 0x13c207cc0f90311 0x3bc0c44267804a)) (q (w 0x406080818881df 0x62212bc02504ad 0x8c0c4426985f6 0x44e01281128047) (w 0x622012c0250ef9 0xd840e840d581aa 0x2c412a41898382 0x14d43ae850a8383)))))))) (q (q (q (q (q (q (q (w 0xb6c0ae42558a6e 0x14340ac801084d7 0x15343ae850c84db 0xa9c0ae42718a96) (w 0x9d61b4852084e7 0x143c26a851904ad 0x77a13dc50d04ef 0x154c1548067041a)) (q (w 0x15b42d384f9099e 0x5840ae84410556 0x9fe1b6858083bf 0xad413f82ab02b9) (w 0x6d213fc2db031a 0x33401c84350856 0x1ee40e8809f0e56 0x114c0a981ef0dfe))) (q (q (w 0x1143ec838306de 0x72c0c5836b00ae 0x9fc05880f103fe 0x3640c686090c86) (w 0xbac1b280db01a6 0x3a4284819a8073 0x2042b1842d09fe 0xb0c1b5807906de)) (q (w 0x3c414f815100ae 0xbac1b2818301b6 0xe410d821d0446 0x35c0f883d280f3) (w 0x4c10e821f0dea 0x5c284807281af 0xad406b839f045a 0xb6c01c856f00f2)))) (q (q (q (w 0x89c1694039831a 0x6c42a0407383de 0x63415a82ab02c6 0x1e1431a853a80f3) (w 0x59c213818d0b6e 0x2c41b786ff00f2 0xdb41b4864300e6 0x1e94375839f03ee)) (q (w 0xd9401c83e5031a 0x1d3c35b403986d6 0x7ac17580f5025e 0x36c01c80f90246) (w 0x1d3c304403986ca 0x1bd4097836501b6 0x1304025852880e7 0x1bd40ea81f100e6))) (q (q (w 0x1af2025c2ef0072 0x106c22b847b01fe 0x12240e182790442 0x5a4181815d08ea) (w 0x157c08c81cd0ac6 0xe7c0be83c30422 0x36c16282db0096 0xa9c08f404b8072)) (q (w 0x58423382db0096 0xb5c040820e8097 0x1ce10e821b0a52 0xe2c04082610e35) (w 0x1bfc12a8159041e 0x634197833b06de 0x122423a839f01b6 0xdac1b4807302d2))))) (q (q (q (q (w 0xd941f281d50dd6 0xe0c01c804b0f4a 0xd9402583e5025e 0x149c07981dc8097) (w 0x153425585ac80e7 0x5640de813f0192 0x59c218840500e6 0x6341b783690dfe)) (q (w 0x78c0f881d50426 0xe61b580390096 0x12e06c81f103d9 0x1d8c16d82730039) (w 0x740fe81e2803b 0x1c11c80d480e7 0x57401082a7056a 0x40406d853f0f42))) (q (q (w 0xf9416d816108ce 0xe40fe836500e6 0x782010c3ef031a 0x50410681a907ee) (w 0x59c222842700ce 0x13e42a985b70b62 0xdbc37f80210b4e 0x74051812707a2)) (q (w 0x763d3836906d6 0xd9406980af07c9 0xe40fb814d084a 0x1c640b34021803a) (w 0x11fc14983aa80e7 0x6b420c83fd0916 0x136403180798352 0x11d409383d10a62)))) (q (q (q (w 0x1ea031c1690912 0x3141688079031e 0x7c41f0839f0712 0xd9409383d100c6) (w 0x840b4848908ea 0x7c084813880c7 0x4741b786ff01d2 0xda41e1818d00c6)) (q (w 0x18e1b68540803f 0x149a00fc021003e 0x12c07981d503ba 0x15e2025c36503c6) (w 0x634025801f06da 0x75c107401f8042 0x12e3f684c90a96 0x163c1b481db00f1))) (q (q (w 0x6f40d880870186 0xf440eb82430c76 0x10142228159024e 0x5a4244847502ce) (w 0x74010801f0096 0xe7c136407b8072 0x83c0ea836907c2 0x63403d8545010e)) (q (w 0x7c01c802106ca 0x21e18184ca80f7 0xf841cf8369006d 0x21c03c403786ca) (w 0x7540ee83690362 0x12ec25f84c7006e 0x11d4244804b00f6 0xf4400f815902d2)))))) (q (q (q (q (q (w 0xe4010801d024e 0x1004031401f86d6 0x77c15a40378042 0x7ac16d836d000e) (w 0x7c01b81d507ca 0xd9401c801d0042 0x7ea00ec18d024e 0x68c0c58227008a)) (q (w 0x861b68520803f 0x144a01bc0570309 0x182c0b540398042 0x18e1bd86fe8097) (w 0x1e62d1836d0aed 0x74a03dc05700e9 0xacc3a54087884e 0x1e411940a380f2))) (q (q (w 0x31603c8608815f 0x61a064c07909f5 0x1e415e40d380f2 0x35e03c863681ab) (w 0x3c206cc0790885 0x1e40fd40db80f2 0x1b603c806c81e3 0x8aa023c079008d)) (q (w 0x1e404c40f380f2 0x7e03c801e8133 0x8fa03cc0a90569 0xdb42b340f580f6) (w 0xbf429740f98aae 0x3e416e83a881ff 0x14841f785bc8203 0x476076865c8233)))) (q (q (q (w 0x178c091c6c30a25 0x16ba097c2b502ce 0x27c226413f8416 0x1fbc316409d813a) (w 0xadc04b85bc8283 0x15f204bc2db054e 0xa3c05780970342 0x11425a80cb073e)) (q (w 0x193c00980f100ca 0x116099804905a6 0x148402280a90b11 0xe7c0258144808b) (w 0x53c2a780cb03b2 0x14e42df81330012 0x1f4359815c8097 0x1b416982db0096))) (q (q (w 0x4cc022814f0092 0x3dc1ab805a808b 0xb640228013000a 0x12e00580490266) (w 0x16c18283790c59 0x4c00280f70096 0x2c0248133008a 0x193c06d82d2808b)) (q (w 0x1400580130e3e 0xfe2009c04d0092 0x1a5c0ce817f01da 0x18a025c0f900c2) (w 0x16d42d782050f92 0xb641258045040e 0x15f41bb8049009a 0x5c415c80b2808b))))) (q (q (q (q (w 0x1b60548520809b 0x4c022858902ca 0x2c24281408027 0x1b2009c0490026) (w 0x11613785890d2a 0x81c37f87c90099 0x4c1bd8049008a 0x5ec08040138afa)) (q (w 0x119c094811f0066 0x2d4208840d0bb2 0x1941504033816e 0x13607c810c808b) (w 0xfe2000c0f90001 0x3e41fd406581f2 0x2d607c818080fb 0x1c3a045c0f90115))) (q (q (w 0x3e407240b781f2 0x39607c80e681b7 0x62073c0f902a9 0x3e412b401981f2) (w 0x40607c815a81db 0x153a07cc0f90225 0x7cc0f485ed060e 0x9ac100410d83aa)) (q (w 0x119416285bf021a 0x1bfc10587ca821b 0x148408384eb028e 0xc8410441078012) (w 0x16fc1cf857d020e 0x67c1e78203079a 0x3c2083c10d054e 0x17b40704113813a)))) (q (q (q (w 0x572094c5970f52 0x4ce2f681290c5e 0x50603d81130ce6 0x54c37f822f0339) (w 0x13340f386a90312 0x50425a805902da 0x100c2cb85210ad2 0x44c0b3843102de)) (q (w 0x4ca0a0c00900f6 0x1ec08981410126 0x9042be4093817e 0xdc04980b1017f) (w 0x24c00280030142 0x6cc01940378102 0x168408385bd0ba6 0xce25a80090a42))) (q (q (w 0x165c33984b500b2 0x2429080370136 0x19cc09440378102 0x1a42be824104c2) (w 0x54c24f40a18126 0x16401987a90d52 0x165c08385bd0366 0xdc0048521096a)) (q (w 0x10c40cc40338142 0x47c1cf846f0196 0x12d42de81b3012e 0x1a416d80d90146) (w 0xb4c32782a700ae 0x2c40e482d901e2 0x24c00280370066 0x162b480090a42))))))) (q (q (q (q (q (q (w 0x15c16d85db023d 0xa9c05880f105a6 0x29408f40338392 0x1034205846700ee) (w 0x16400a86ed0822 0x1bc0d34015835e 0x1a405f40378292 0x26c2668015096a)) (q (w 0x142a780330102 0xdc29081c9054e 0xb6200ac0b10c92 0x5404e844d0516) (w 0x2d2009c0130162 0x16fc16f82c7068a 0x4641e1810d0406 0x8bc19283730b6a))) (q (q (w 0x5a437f860b08ea 0x3c2d7837b02d6 0x165c2a785a101ea 0x15f411a80050026) (w 0x5615082a304c2 0xa9c086800f08c1 0x140098597002a 0x6e409d400580f6)) (q (w 0x111421380b900ce 0x4e12281670806 0x11c04c80fd0a71 0x40c142825f0472) (w 0xdb416a82d90016 0xdec059401584a6 0x9440848167084e 0x56112800b002a)))) (q (q (q (w 0x2c4019c06d0569 0xb64112836d002a 0x21c0b3401584a6 0xddc1b98251006f) (w 0xdec37f82250016 0x94c0a88015005e 0xbe01b86fe802b 0x1484030822f0159)) (q (w 0xdec37f836d06ee 0x12400a8225056a 0xde05882d2802b 0x1ca023c0ef003d) (w 0x35403f40678212 0x33c066802c80db 0x184c32680ae805b 0x61436880e080df))) (q (q (w 0x16d41b6857a80e7 0x1fe040824880ef 0x9e0138029048d 0x144a014c13104c5) (w 0x30409b40878012 0x2429040938186 0x2660548104812f 0x85c03ec07d08e1)) (q (w 0xdbc00986fe813b 0xb6c04080368143 0x412051c15d030a 0x1fc0c240a581e2) (w 0x14ac133857280ff 0x286050852a8153 0x2b6087835d0695 0x29201fc03f07d1))))) (q (q (q (q (w 0x332052c05700c2 0x3c202dc05b006a 0x24c00c407b80f6 0x2842be40af884e) (w 0x8dc088807c8143 0x3407c80e50712 0x56427185750b06 0x37a006c1690912)) (q (w 0x2f417783e300a2 0x204378802b03f2 0xde437f800d014e 0x17c02c8105095e) (w 0x2a418f806100ba 0x3603a852b0ab2 0x34054804901e1 0xae02b8061020a))) (q (q (w 0x3ca028c2ab00fd 0xdc32782a705d2 0x14408280b10146 0x16040c280810de2) (w 0x36054800d0056 0xaec30686d30541 0x18402c8105095e 0x1d4295815900ae)) (q (w 0xae00681690912 0x41425782bb04d1 0x1d402b806100b2 0x21c054800d0056) (w 0xbbc36e400d86ee 0x1bfc01280768057 0xe2413e8264804b 0x4740004051871a)))) (q (q (q (w 0xe7c13e826508ae 0x2b41c683890096 0x13cc2df82150606 0x11d41ff81590b5e) (w 0x5ac24081690912 0x2240468091001a 0x12c00f80988097 0x25c03b83050012)) (q (w 0x100c05c82f9001a 0x1d5c1b3401f82de 0xbbc01582d504b6 0x2e417c80810e2a) (w 0x940b78403003e 0x262012c375003f 0x82c11b402b80f6 0x2dc238845900a2))) (q (q (w 0xd0c044804b8126 0xb140b384270912 0xdcc08d806100be 0x5a41ff8159003e) (w 0x2400680250dfe 0x7e0b784030172 0x1bfc028c20b0921 0x100c00f80b9001a)) (q (w 0xaa00fc02502de 0x142015c0a70102 0x31c04e4051801a 0xac02880b880ef) (w 0x5bc20186ff003e 0xdbc0048521004a 0x2941148592803f 0x2401740258102)))))) (q (q (q (q (q (w 0x12a015c01f001a 0x224048815900be 0x59c21381690912 0x1bfc1b9811a805f) (w 0x12c030802e8097 0x1bfc1a1816907fe 0xac00f80a702b2 0xcd2017c009001a)) (q (w 0x65c02780d10356 0x11e40b483ff08ea 0x19403b81bb0216 0x164c2c7802501ce) (w 0x234052862b09d2 0x17c02e80810122 0xd0c0068009014e 0x7c01780750dfe))) (q (q (w 0xac00482750056 0x7c1bd852a803f 0x341058534804b 0x9437f80090a16) (w 0x9bc022400d803e 0x9609a8124803f 0x7a015c13506f9 0x34050401f8576)) (q (w 0x1160068172805f 0x12e062824d0191 0x1161b9804500c5 0x14c426c80ed00c5) (w 0x18c0068012809f 0x80a009c045009e 0x4c01740458e26 0x340098540805f)))) (q (q (q (w 0x14c2c1400d805e 0x11411d40138986 0x1160db800c805f 0x32027c3ef0b61) (w 0x27c006405181ee 0x18e04d800c80a7 0x32032c1c70019 0x73c006407783a2)) (q (w 0x1f60f4800c80f7 0x3203fc1e50019 0x11404a40818296 0x22632b800c810f) (w 0x32046c46d0019 0x64400640918d82 0x25602281748127 0x3204bc6730019))) (q (q (w 0x93c006400f801e 0x26e307800c8133 0x32022c0450201 0x23c0064017802e) (w 0x16002800c811f 0xec01e812d0719 0xc425e400d80ba 0xb2018c5230a4a)) (q (w 0x2c402381a50046 0x31433880d68047 0x802016c64d00de 0xd201dc065059a) (w 0x2c401183c102f2 0x1b2011c1a50396 0x1c402a80ff0156 0x3c401b864f0006))))) (q (q (q (q (w 0xe05880770382 0xe1a01ac7f50fe1 0xde09685250eda 0xee0e2803b0475) (w 0xf6153808500e5 0x11e01a813f0a41 0x45c1b4800b0049 0x2e048809b0426)) (q (w 0x42012c369008d 0x17c02681570746 0xcc409c8075001a 0x151c2a6827101d2) (w 0x11dc2a585530a1a 0x460b4848902e2 0x13601a820b009d 0x13426a85190031))) (q (q (w 0x44026c03502ce 0xd4023800b004a 0xcd407384788023 0x4e407d8075022a) (w 0x1944074801d0e7e 0x152c28684dd0a9a 0x6200ec17108ee 0x59c10584ed0b3a)) (q (w 0xf0c1b4801d0072 0x11c01a800b0022 0x4610580348017 0x11f422a808b04c9) (w 0x97413c833308f2 0x64c0ca86690256 0xe840b0848f01c6 0x2e4006813d00be)))) (q (q (q (w 0x5bc20180750d86 0x5a424481710572 0x442d885b309da 0x5dc01f4019806a) (w 0x6fa00ec041008a 0x9c00e80eb0036 0x5bc20180750172 0x147c0b484890712)) (q (w 0x149409685230eda 0x135428c851d006e 0x940b484890032 0xf3200cc00b006a) (w 0x12cc15d82a1047a 0x1b0c02b8059056a 0x440b7840300ea 0x1ea008c0190016))) (q (q (w 0x5dc3ad850d00fe 0xe941c48153012a 0x110428c812701b6 0x10a40b4848902c2) (w 0x626a80eb0002 0x135c11880af0a19 0x34013813d0002 0x149428c80750172)) (q (w 0xae40b7840302ce 0x14740b4848902e2 0x441b4851f025a 0x11c01a800b0032) (w 0x4033808e8003 0x484000c049006a 0x6112800106ee 0x262005c20b0965)))))))))) (q (q (q (q (w 0x3600080bb00ae 0xa52005c0590015 0x20c2864011844a 0x4200cc00f095a) (w 0x400c401186ee 0x6e00080048033 0x760b385a1015d 0x9dc01a800b00e9)) (q (w 0x64000800f006a 0xdfc049400b8022 0x20c257400f8112 0x4600580090a26) (w 0x5c002c36d0009 0x960a183cc8033 0x441b680830969 0x2c00880090042))) (q (q (w 0x89400d80328017 0x7600e80348023 0x8602582bf0049 0x8ec10182bf01a5) (w 0xad2012c0010016 0x1d402b806101e2 0x6c03c402780c6 0xac01a401b86d6)) (q (w 0x4010800a8067 0x71411d803b0066 0xbf2010c3050002 0x14402d808d04b2) (w 0x1ac058801f0316 0xce00080290016 0x6c010830500f2 0xa010c001004e)))) (q (w 0x21c028801503ea 0x1ac00f818b0066 0xc1401482c50016 0x8401280790002) (w 0xe439d801b060a 0x7 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,115),(1,136903896088758),(2,14430101618),(3,995415378846400626),(4,1581239),(5,152),(6,2343095),(7,139104395952321),(8,240),(9,138552290803800),(11,16980295873),(12,139102114029682),(13,15503638583),(14,1966145),(17,5111781309110205857634709642068082),(21,1080992568866095151),(22,626463856500081150324123336854),(23,76473745587107379572523122),(24,106394770402093290603864118),(25,623997044066196829638093193372),(26,46),(30,968324503527170077),(33,1695927),(38,136354878373953),(40,873796743262683250),(41,14698111115),(58,22),(60,14362787895),(62,16980123837),(64,12013690994),(72,139101174317210),(75,12953297049),(88,120410953375858),(110,2351296),(144,1892558),(145,157243988688983),(151,14362984630),(175,1139534964968824946),(176,413),(180,420),(183,428),(184,424),(197,1017933926738837618),(226,1139547610090455154),(250,986406527370879090),(257,139104932790386),(315,100059920646191),(317,105565330522159),(346,14362787926),(348,3481903),(355,68725584314442),(370,138553096110173),(386,15705358563),(513,3514655),(570,3449191),(865,19193847863),(925,235),(959,1035941176207073319),(1000,1925326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577184,get4 s2577184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x20401782bb0405 0x560058001038a 0x4da00ec01d0a9d 0x1dfc19282c70692) (w 0x160c2bc85730af6 0xa8c150823504c2 0x2c15d807500ae 0x5c415c816908ea)) (q (w 0xc1400a836d006a 0xc00d873b003a 0x9dc01a400380f2 0x72001c0030a1a) (w 0x1415a401586d6 0x42a0807500c2 0x9ec0018015009a 0x3740064003806a))) (q (q (w 0x7d404840038006 0xc00b800100a6 0xb40348050800b 0x2c05880050316) (w 0x5c000815f00fa 0x1c00740058006 0x1f44182802b000a 0x400b80350242)) (q (w 0xc00080190006 0xc04b800a800b 0x25c019812e800f 0xc1400280090016) (w 0x3600187d10242 0x1c20186c30061 0xad40b0816f08ce 0x484182800d0046)))) (q (q (w 0x2400287d10002 0xf42b940018006 0x25c26182e50026 0xc00580050002) (w 0x409182b48003 0xc004816f0806 0x41b680108003 0x2001c21d0003)) (q (w 0x15c15240058432 0x14001855b00ea 0x156400040038002 0x1b0c0218510800b) (w 0x14001816f0806 0x2 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2577184 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1606,Z3335,(R (R u1 Z18 1) u2 2)⟩,⟨Z618,(R u34 Z2131 34),Z3803,Z618⟩,⟨(R u18 Z985 18),Z2488,(R Z4022 u39 39),(R u18 Z985 18)⟩,⟨(R u18 Z1306 18),(R u119 Z2892 119),(R Z4112 u39 39),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),Z3538,(R u65 Z128 65)⟩,⟨(R Z666 u79 79),(R (R Z2219 u111 111) u123 123),Z3882,(R Z666 u79 79)⟩,⟨Z1069,(R (R Z2615 u55 55) u59 59),(R Z4046 u56 56),Z1069⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2966,(R Z4145 u56 56),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),Z1790,Z3614,(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2271 u112 112),Z3948,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1156,Z2697,(R Z4067 u39 39),Z1156⟩,⟨(R (R Z1471 u31 31) u61 61),Z3017,Z4165,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z531 15),Z2064,Z3739,(R u15 Z531 15)⟩,⟨Z917,(R u48 Z2333 48),Z3992,Z917⟩,⟨Z1267,Z2787,Z4090,Z1267⟩,⟨Z1525,(R (R Z3225 u125 125) u128 128),Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3412,(R u65 Z27 65)⟩,⟨(R u15 Z630 15),(R u98 Z2154 98),Z3837,(R u15 Z630 15)⟩,⟨Z1023,Z2525,Z4032,Z1023⟩,⟨(R u82 Z1331 82),(R (R Z2934 u59 59) u61 61),(R Z4120 u56 56),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1736 98),Z3559,(R u1 Z212 1)⟩,⟨Z707,(R u48 Z2224 48),Z3886,Z707⟩,⟨(R u18 Z1081 18),(R u119 Z2632 119),Z4052,(R u18 Z1081 18)⟩,⟨Z1395,Z2990,Z4150,Z1395⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),Z3632,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2299 u47 47) u61 61),Z3955,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1213,Z2719,Z4072,Z1213⟩,⟨Z1481,(R (R Z3118 u123 123) u128 128),Z1481,Z1481⟩⟩,⟨⟨Z547,Z2093,Z3760,Z547⟩,⟨Z935,Z2362,Z3997,Z935⟩,⟨Z1277,(R u127 (R u119 Z2834 119) 127),(R Z4096 u56 56),Z1277⟩,⟨Z1530,(R u63 Z3265 63),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1659,Z3463,(R u65 Z31 65)⟩,⟨(R u15 Z634 15),(R u98 Z2161 98),Z3860,(R u15 Z634 15)⟩,⟨Z1037,(R u34 (R u18 Z2551 18) 34),Z4037,Z1037⟩,⟨Z1344,Z2947,Z4126,Z1344⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1742 98),Z3579,(R u65 Z237 65)⟩,⟨Z721,(R u48 Z2242 48),Z3929,Z721⟩,⟨(R u82 Z1115 82),Z2656,Z4057,(R u82 Z1115 82)⟩,⟨Z1401,Z2995,Z4156,Z1401⟩⟩,⟨⟨Z497,Z1892,Z3641,Z497⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2323 u111 111) u125 125),Z3960,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1231 u72 72),(R u119 Z2730 119),Z4076,(R Z1231 u72 72)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3177,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z559 u79 79),Z2106,Z3774,(R Z559 u79 79)⟩,⟨Z951,Z2374,Z4008,Z951⟩,⟨Z1285,(R u127 (R u119 Z2843 119) 127),(R Z4103 u39 39),Z1285⟩,⟨Z1535,(R u63 (R u48 Z3274 48) 63),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 (R u65 Z1689 65) 98),Z3488,(R u1 Z102 1)⟩,⟨Z653,(R (R Z2195 u47 47) u59 59),Z3874,Z653⟩,⟨Z1057,(R u98 (R u82 Z2583 82) 98),Z4042,Z1057⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2961 u123 123) u125 125),Z4131,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),Z1777,Z3595,(R u1 Z417 1)⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z2258,Z3939,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2682,(R Z4061 u56 56),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1455,Z3004,Z4161,Z1455⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1936 98),Z3706,(R u15 Z518 15)⟩,⟨(R u82 Z910 82),(R (R Z2328 u111 111) u125 125),Z3985,(R u82 Z910 82)⟩,⟨Z1248,(R Z2751 u125 125),(R Z4080 u39 39),Z1248⟩,⟨Z1504,Z3220,Z1504,Z1504⟩⟩,⟨⟨Z598,(R u34 Z2119 34),Z3793,Z598⟩,⟨Z966,(R Z2378 u112 112),Z4013,Z966⟩,⟨(R u18 Z1296 18),(R u127 (R u119 Z2850 119) 127),(R Z4108 u39 39),(R u18 Z1296 18)⟩,⟨Z1542,Z3325,Z1542,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1629 u16 16) u31 31),Z3337,(R u65 Z24 65)⟩,⟨(R u15 Z621 15),(R u98 Z2145 98),Z3823,(R u15 Z621 15)⟩,⟨(R u82 Z997 82),Z2499,Z4023,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R Z2911 u104 104) u128 128),(R Z4113 u39 39),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1730 98),Z3539,(R u65 Z129 65)⟩,⟨Z671,(R (R Z2221 u111 111) u123 123),Z3883,Z671⟩,⟨Z1071,(R (R Z2616 u55 55) u59 59),Z4048,Z1071⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2969,(R Z4146 u56 56),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1795,Z3618,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2275 u112 112),(R Z3949 u39 39),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u119 Z1159 119),Z2700,Z4068,(R u119 Z1159 119)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3071,Z4166,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z541,Z2076,Z3741,Z541⟩,⟨Z922,Z2339,(R Z3993 u39 39),Z922⟩,⟨Z1268,Z2793,Z4092,Z1268⟩,⟨Z1527,(R (R Z3226 u125 125) u128 128),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1655 u92 92) u95 95) u128 128),Z3434,(R u65 Z28 65)⟩,⟨(R u15 Z631 15),(R u98 Z2157 98),Z3847,(R u15 Z631 15)⟩,⟨Z1025,Z2537,Z4034,Z1025⟩,⟨(R u82 Z1332 82),(R (R Z2935 u59 59) u61 61),Z4122,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1737 98),Z3572,(R u65 Z226 65)⟩,⟨Z713,(R u48 Z2229 48),Z3923,Z713⟩,⟨(R u82 Z1103 82),(R u119 Z2633 119),(R Z4053 u39 39),(R u82 Z1103 82)⟩,⟨Z1398,Z2991,Z4152,Z1398⟩⟩,⟨⟨(R u65 Z450 65),Z1852,Z3633,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2307,Z3956,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1217,(R (R Z2722 u55 55) u61 61),Z4073,Z1217⟩,⟨Z1490,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1490,Z1490⟩⟩,⟨⟨Z548,Z2096,Z3762,Z548⟩,⟨Z936,Z2363,Z3998,Z936⟩,⟨Z1280,(R u127 (R u119 Z2837 119) 127),Z4098,Z1280⟩,⟨Z1532,(R u63 (R u48 Z3267 48) 63),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R u1 Z1663 1) 34),Z3464,(R u65 Z32 65)⟩,⟨Z650,Z2170,Z3861,Z650⟩,⟨Z1038,(R u34 (R u18 Z2557 18) 34),(R Z4038 u39 39),Z1038⟩,⟨Z1349,Z2948,Z4127,Z1349⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R Z1745 u66 66) 98),Z3589,(R u65 Z238 65)⟩,⟨Z722,Z2252,Z3934,Z722⟩,⟨(R u82 Z1120 82),(R (R Z2670 u36 36) u56 56),Z4058,(R u82 Z1120 82)⟩,⟨Z1404,Z2997,Z4157,Z1404⟩⟩,⟨⟨(R Z509 u66 66),Z1893,Z3642,(R Z509 u66 66)⟩,⟨(R u82 Z906 82),(R (R Z2325 u111 111) u125 125),Z3982,(R u82 Z906 82)⟩,⟨Z1235,(R u119 Z2739 119),Z4077,Z1235⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3198 u61 61),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z560 u79 79),Z2109,Z3786,(R Z560 u79 79)⟩,⟨Z952,Z2375,(R Z4009 u56 56),Z952⟩,⟨Z1286,(R u127 (R u119 Z2846 119) 127),(R Z4104 u39 39),Z1286⟩,⟨Z1536,Z3317,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 (R u65 Z1692 65) 98),Z3493,(R u1 Z103 1)⟩,⟨Z654,Z2200,Z3875,Z654⟩,⟨Z1058,(R u98 (R u82 Z2586 82) 98),Z4043,Z1058⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2963 u125 125),Z4132,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),Z1780,Z3596,(R u1 Z420 1)⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),Z2259,Z3941,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2690,Z4063,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1464,Z3013,(R Z4162 u56 56),Z1464⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z1937 98),Z3719,(R u15 Z519 15)⟩,⟨(R u82 Z912 82),Z2329,Z3986,(R u82 Z912 82)⟩,⟨Z1256,Z2753,Z4082,Z1256⟩,⟨Z1507,Z3221,Z1507,Z1507⟩⟩,⟨⟨Z604,(R u34 Z2122 34),Z3794,Z604⟩,⟨Z970,(R Z2379 u112 112),Z4014,Z970⟩,⟨(R u18 Z1297 18),(R u127 (R u119 Z2852 119) 127),(R Z4109 u39 39),(R u18 Z1297 18)⟩,⟨Z1545,Z3327,Z1545,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1630 u16 16) u24 24) u31 31),Z3339,(R u65 Z25 65)⟩,⟨(R u15 Z622 15),(R u98 Z2148 98),Z3830,(R u15 Z622 15)⟩,⟨(R u82 Z1000 82),Z2511,Z4027,(R u82 Z1000 82)⟩,⟨(R u82 Z1322 82),Z2912,Z4118,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1732 98),Z3540,(R u65 Z130 65)⟩,⟨Z690,(R (R Z2222 u111 111) u123 123),Z3884,Z690⟩,⟨Z1072,(R (R Z2620 u55 55) u59 59),Z4049,Z1072⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2972,Z4148,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1827 98),Z3619,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2276,Z3951,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),Z2706,Z4069,(R Z1176 u95 95)⟩,⟨Z1478,(R Z3093 u59 59),Z4167,Z1478⟩⟩,⟨⟨Z542,Z2086,Z3756,Z542⟩,⟨Z924,(R u48 Z2345 48),(R Z3994 u39 39),Z924⟩,⟨Z1273,Z2794,Z4094,Z1273⟩,⟨Z1528,(R (R Z3227 u125 125) u128 128),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1656 u95 95) u128 128),Z3460,(R u65 Z29 65)⟩,⟨(R u15 Z632 15),(R u98 Z2158 98),Z3848,(R u15 Z632 15)⟩,⟨Z1027,Z2538,Z4035,Z1027⟩,⟨Z1341,(R (R Z2938 u59 59) u61 61),Z4123,Z1341⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),Z3575,(R u65 Z231 65)⟩,⟨Z716,(R u48 Z2230 48),Z3925,Z716⟩,⟨(R u82 Z1107 82),(R Z2644 u123 123),Z4054,(R u82 Z1107 82)⟩,⟨Z1399,Z2992,Z4153,Z1399⟩⟩,⟨⟨(R u65 Z452 65),Z1880,Z3637,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2309,(R Z3957 u56 56),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,(R (R Z2726 u55 55) u61 61),Z4074,Z1223⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z554,Z2102,Z3763,Z554⟩,⟨Z937,Z2364,Z4005,Z937⟩,⟨Z1282,(R u127 (R u119 Z2840 119) 127),Z4099,Z1282⟩,⟨Z1533,(R u63 (R u48 Z3270 48) 63),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 (R u1 Z1668 1) 34),Z3465,(R (R u65 Z34 65) u66 66)⟩,⟨Z651,Z2172,Z3866,Z651⟩,⟨Z1039,(R u34 (R u18 Z2561 18) 34),Z4039,Z1039⟩,⟨Z1355,(R (R Z2959 u123 123) u125 125),Z4128,Z1355⟩⟩,⟨⟨(R u65 Z239 65),Z1746,Z3591,(R u65 Z239 65)⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z2253,(R Z3936 u56 56),(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨Z1129,(R (R Z2673 u36 36) u56 56),Z4059,Z1129⟩,⟨Z1413,Z2998,(R Z4158 u56 56),Z1413⟩⟩,⟨⟨(R Z510 u66 66),Z1901,Z3697,(R Z510 u66 66)⟩,⟨(R u82 Z907 82),(R (R Z2326 u111 111) u125 125),Z3983,(R u82 Z907 82)⟩,⟨Z1236,(R u119 Z2742 119),Z4078,Z1236⟩,⟨Z1500,(R Z3200 u61 61),Z1500,Z1500⟩⟩,⟨⟨(R Z564 u79 79),Z2112,Z3787,(R Z564 u79 79)⟩,⟨Z960,(R Z2376 u112 112),(R Z4010 u56 56),Z960⟩,⟨(R u18 Z1290 18),(R u127 (R u119 Z2847 119) 127),(R Z4106 u39 39),(R u18 Z1290 18)⟩,⟨Z1539,Z3318,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1694 65) 98),Z3495,(R u65 Z125 65)⟩,⟨Z663,Z2211,Z3880,Z663⟩,⟨Z1063,(R u98 (R u82 Z2587 82) 98),Z4044,Z1063⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2964 u123 123) u125 125),Z4141,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),Z1781,Z3602,(R u1 Z421 1)⟩,⟨Z815,Z2265,Z3944,Z815⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2691,Z4064,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3015,(R Z4163 u56 56),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z524 15),(R u98 Z1948 98),Z3733,(R u15 Z524 15)⟩,⟨(R u82 Z914 82),(R u48 Z2330 48),Z3987,(R u82 Z914 82)⟩,⟨Z1262,Z2762,Z4084,Z1262⟩,⟨Z1509,Z3222,Z1509,Z1509⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R u34 Z2125 34),Z3799,(R (R Z615 u68 68) u92 92)⟩,⟨(R u18 Z972 18),(R Z2381 u112 112),Z4016,(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),(R u119 Z2855 119),(R (R Z4110 u39 39) u56 56),(R u18 Z1299 18)⟩,⟨Z1546,Z3328,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1631 u16 16) u24 24) u31 31),Z3341,(R u65 Z26 65)⟩,⟨Z628,(R u98 Z2151 98),Z3835,Z628⟩,⟨(R u82 Z1009 82),Z2513,(R Z4030 u56 56),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),(R (R Z2933 u59 59) u61 61),Z4119,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1735 98),Z3543,(R u1 Z211 1)⟩,⟨Z701,Z2223,Z3885,Z701⟩,⟨Z1076,(R u119 Z2621 119),Z4050,Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),Z2989,Z4149,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1828 98),Z3620,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2297 u47 47) u61 61),Z3953,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1210,Z2710,Z4071,Z1210⟩,⟨Z1479,(R Z3094 u59 59),Z1479,Z1479⟩⟩,⟨⟨Z546,Z2091,Z3758,Z546⟩,⟨Z934,Z2361,Z3996,Z934⟩,⟨Z1274,Z2802,(R Z4095 u56 56),Z1274⟩,⟨Z1529,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1657 u92 92) u95 95) u128 128),Z3462,(R u65 Z30 65)⟩,⟨(R u15 Z633 15),(R u98 Z2160 98),Z3858,(R u15 Z633 15)⟩,⟨Z1032,Z2539,Z4036,Z1032⟩,⟨Z1343,Z2946,Z4125,Z1343⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1740 98),Z3578,(R u65 Z232 65)⟩,⟨Z720,Z2233,(R Z3928 u39 39),Z720⟩,⟨(R u82 Z1113 82),Z2647,Z4055,(R u82 Z1113 82)⟩,⟨Z1400,Z2994,(R Z4154 u56 56),Z1400⟩⟩,⟨⟨(R Z484 u2 2),Z1887,Z3639,(R Z484 u2 2)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2311,Z3959,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,(R u119 Z2729 119),(R Z4075 u56 56),Z1226⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z558,Z2103,Z3764,Z558⟩,⟨Z948,Z2365,Z4006,Z948⟩,⟨Z1283,(R u127 (R u119 Z2841 119) 127),Z4100,Z1283⟩,⟨Z1534,(R u63 Z3271 63),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u34 (R u1 Z1669 1) 34),Z3467,(R u4 (R u1 Z92 1) 4)⟩,⟨Z652,(R (R Z2193 u47 47) u59 59),Z3868,Z652⟩,⟨Z1051,(R u98 (R u82 Z2577 82) 98),Z4040,Z1051⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2960 u123 123) u125 125),(R Z4129 u56 56),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z1769 u36 36) u39 39),Z3593,(R (R Z347 u72 72) u79 79)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2257,Z3938,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2678,Z4060,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩,⟨Z1447,Z3003,Z4160,Z1447⟩⟩,⟨⟨Z512,Z1903,Z3703,Z512⟩,⟨(R u82 Z909 82),(R Z2327 u125 125),Z3984,(R u82 Z909 82)⟩,⟨Z1239,Z2745,(R Z4079 u39 39),Z1239⟩,⟨Z1503,(R Z3201 u61 61),Z1503,Z1503⟩⟩,⟨⟨(R Z588 u16 16),Z2114,Z3789,(R Z588 u16 16)⟩,⟨Z963,(R Z2377 u112 112),Z4012,Z963⟩,⟨(R u18 Z1293 18),(R u127 (R u119 Z2849 119) 127),(R Z4107 u39 39),(R u18 Z1293 18)⟩,⟨Z1541,Z3323,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1695 65) 98),Z3496,(R u65 Z126 65)⟩,⟨Z664,(R (R Z2217 u111 111) u123 123),Z3881,Z664⟩,⟨Z1064,Z2594,Z4045,Z1064⟩,⟨Z1381,Z2965,Z4144,Z1381⟩⟩,⟨⟨(R u1 Z424 1),Z1789,Z3613,(R u1 Z424 1)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z2269,Z3946,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2696,Z4066,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3016,(R Z4164 u56 56),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z2006 u104 104) u111 111),Z3735,(R u15 Z529 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u48 Z2332 48),Z3988,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1265,Z2781,Z4089,Z1265⟩,⟨Z1512,(R (R Z3224 u125 125) u128 128),Z1512,Z1512⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R u34 Z2126 34),Z3800,(R (R Z617 u68 68) u92 92)⟩,⟨(R u18 Z974 18),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z4021,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),(R u119 Z2889 119),(R Z4111 u39 39),(R u18 Z1303 18)⟩,⟨Z1552,Z3333,Z1552,Z1552⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
