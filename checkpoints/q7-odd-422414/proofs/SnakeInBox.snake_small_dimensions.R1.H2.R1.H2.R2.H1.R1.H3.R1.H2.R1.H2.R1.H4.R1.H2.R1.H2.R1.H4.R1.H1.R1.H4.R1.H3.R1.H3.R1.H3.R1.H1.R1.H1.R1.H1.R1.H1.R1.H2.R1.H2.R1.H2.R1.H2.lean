import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2485004 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 190221686292506) (lf 1335392) (lf 9518817198302440800262)) (node (lf 483355) (lf 68727060930605) (lf 138552827412566) (lf 483355)) (node (lf 66524279136309) (lf 3326211) (lf 66524279136309) (lf 66524279136309)) (node (lf 1504246261309063182) (lf 3457383) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 2885787659) (lf 14967029966) (lf 15704342574) (lf 2885787659)) (node (lf 10773348927599370633250) (lf 203417436438578) (lf 128658296356966) (lf 10773348927599370633250)) (node (lf 614467) (lf 3490079) (lf 614467) (lf 614467)) (node (lf 712787) (lf 3219847) (lf 712787) (lf 712787))) (node (node (lf 12013723795) (lf 1892455) (lf 12482797626) (lf 12013723795)) (node (lf 58827831894059) (lf 136905574121688) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211393151111) (lf 3473723) (lf 118211393151111) (lf 118211393151111)) (node (lf 48934106587159) (lf 12482723864) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 5838659591) (lf 66528037642281) (lf 16643981379) (lf 5838659591)) (node (lf 102816619585683) (lf 3129472) (lf 102816619585683) (lf 102816619585683)) (node (lf 99740291179273090748661770) (lf 3359055) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 53332287348761) (lf 14362001436) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 1204363) (lf 6510321749) (lf 917539) (lf 1204363)) (node (lf 1812127759) (lf 138554371768524) (lf 15704342624) (lf 1812127759)) (node (lf 11511025036863824265240) (lf 3482023) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122059683872966) (lf 3375473) (lf 122059683872966) (lf 122059683872966))) (node (node (lf 11476885643) (lf 1585337444088873040) (lf 102266795671606) (lf 11476885643)) (node (lf 30239724216359) (lf 112434676557187076642734132) (lf 15704391786) (lf 30239724216359)) (node (lf 1679561) (lf 3309861) (lf 1679561) (lf 1679561)) (node (lf 1744981) (lf 3539325) (lf 1744981) (lf 1744981))) (node (node (lf 14161436819) (lf 131407277777063) (lf 12483076154) (lf 14161436819)) (node (lf 7315234829) (lf 16980599019) (lf 7315234829) (lf 7315234829)) (node (lf 5973286983) (lf 3350935) (lf 5973286983) (lf 5973286983)) (node (lf 119311441748119) (lf 786456) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 100065692762246) (lf 1630362445917470794) (lf 13825253454) (lf 100065692762246)) (node (lf 837769598262853778) (lf 16779165918) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436448843) (lf 3424599) (lf 5436448843) (lf 5436448843)) (node (lf 66526426865689) (lf 917532) (lf 66526426865689) (lf 66526426865689)))) (node (node (node (lf 1105927) (lf 8389369885) (lf 16912769148) (lf 1105927)) (node (lf 157231907782670) (lf 62129722695761) (lf 15435874405) (lf 157231907782670)) (node (lf 1414162721943142426) (lf 3244301) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53331750412365) (lf 3391859) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 3154239495) (lf 827491) (lf 12214599734) (lf 3154239495)) (node (lf 127005875298439) (lf 1135043461982748852) (lf 16912449648) (lf 127005875298439)) (node (lf 125358554317000) (lf 3457327) (lf 125358554317000) (lf 125358554317000)) (node (lf 7852433429) (lf 3441023) (lf 7852433429) (lf 7852433429))) (node (node (lf 1677910035) (lf 1071984270166999206) (lf 138550948364346) (lf 1677910035)) (node (lf 166029410222094) (lf 2072701) (lf 166029410222094) (lf 166029410222094)) (node (lf 15638143177) (lf 3227973) (lf 15638143177) (lf 15638143177)) (node (lf 999917878962176198) (lf 15704342552) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 1946378251) (lf 138004616012003) (lf 138552290541646) (lf 1946378251)) (node (lf 16443154611) (lf 8658034801) (lf 16443154611) (lf 16443154611)) (node (lf 5436448781) (lf 3490139) (lf 5436448781) (lf 5436448781)) (node (lf 66526426767385) (lf 1335342) (lf 66526426767385) (lf 66526426767385)))) (node (node (node (lf 11208417415) (lf 14832795852) (lf 14362001454) (lf 11208417415)) (node (lf 1368227) (lf 1657395039200673872) (lf 1876080) (lf 1368227)) (node (lf 137451504222362) (lf 3359007) (lf 137451504222362) (lf 137451504222362)) (node (lf 62128917192777) (lf 3375481) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 5570224147) (lf 1876195) (lf 128655075131446) (lf 5570224147)) (node (lf 1400875) (lf 66527500640313) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 3522871) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832836821) (lf 229400) (lf 14832836821) (lf 14832836821))) (node (node (lf 47832447000599) (lf 66528037642343) (lf 1876035) (lf 47832447000599)) (node (lf 3691405331) (lf 139105000128748) (lf 3691405331) (lf 3691405331)) (node (lf 7181279307) (lf 3342663) (lf 7181279307) (lf 7181279307)) (node (lf 1777753) (lf 376860) (lf 1777753) (lf 1777753))) (node (node (lf 3959644179) (lf 1941613) (lf 126458199326806) (lf 3959644179)) (node (lf 100617327796375) (lf 3187075) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906611405) (lf 3490145) (lf 15906611405) (lf 15906611405)) (node (lf 136354006204616) (lf 13825761358) (lf 136354006204616) (lf 136354006204616))))) (node (node (node (node (lf 1138823) (lf 190221686226970) (lf 1876003) (lf 1138823)) (node (lf 10403070090) (lf 110016382146554406048989228) (lf 827488) (lf 10403070090)) (node (lf 66524279136297) (lf 3350935) (lf 66524279136297) (lf 66524279136297)) (node (lf 1504246261309030414) (lf 3391851) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 1812062219) (lf 12987084341976316444752) (lf 917550) (lf 1812062219)) (node (lf 1876149) (lf 203416228479026) (lf 15435956326) (lf 1876149)) (node (lf 680003) (lf 3522847) (lf 680003) (lf 680003)) (node (lf 679955) (lf 3375485) (lf 679955) (lf 679955))) (node (node (lf 14161207443) (lf 1612345848116297798) (lf 113262180548666) (lf 14161207443)) (node (lf 58827026554891) (lf 16712106216) (lf 58827026554891) (lf 58827026554891)) (node (lf 127007486173319) (lf 3506491) (lf 127007486173319) (lf 127007486173319)) (node (lf 1540279456911474710) (lf 548888) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 5838921751) (lf 128108541542600) (lf 16912449603) (lf 5838921751)) (node (lf 837769598330101922) (lf 2056431) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 129206509478091) (lf 3457359) (lf 129206509478091) (lf 129206509478091)) (node (lf 66526426882073) (lf 786460) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 1335435) (lf 6510321741) (lf 1335408) (lf 1335435)) (node (lf 19193348118) (lf 16040943847) (lf 917600) (lf 19193348118)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963)) (node (lf 130855776895174) (lf 3408241) (lf 130855776895174) (lf 130855776895174))) (node (node (lf 1207006484530044938) (lf 7181492323) (lf 12214362166) (lf 1207006484530044938)) (node (lf 56628540153895) (lf 139104933028053) (lf 136355146301546) (lf 56628540153895)) (node (lf 1745097) (lf 3326245) (lf 1745097) (lf 1745097)) (node (lf 5973385299) (lf 3359103) (lf 5973385299) (lf 5973385299))) (node (node (lf 1220629) (lf 128108608413863) (lf 15369453626) (lf 1220629)) (node (lf 25841409253391) (lf 16980598971) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028807) (lf 3547567) (lf 7047028807) (lf 7047028807)) (node (lf 119311441649815) (lf 827416) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 117657878806662) (lf 1630362445917470762) (lf 15369617486) (lf 117657878806662)) (node (lf 1482805) (lf 8658067577) (lf 1482805) (lf 1482805)) (node (lf 6241755211) (lf 3490135) (lf 6241755211) (lf 6241755211)) (node (lf 66526963769417) (lf 16643981340) (lf 66526963769417) (lf 66526963769417)))) (node (node (node (lf 1543626759) (lf 68725987057749) (lf 12482723886) (lf 1543626759)) (node (lf 319523) (lf 13577380161132188991568) (lf 15436914790) (lf 319523)) (node (lf 102816283967642) (lf 3391773) (lf 102816283967642) (lf 102816283967642)) (node (lf 53331750412361) (lf 3424627) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 5301723143) (lf 860261) (lf 12214640694) (lf 5301723143)) (node (lf 100066766635142) (lf 1117027413064843444) (lf 138555109113976) (lf 100066766635142)) (node (lf 1630279) (lf 3506479) (lf 1630279) (lf 1630279)) (node (lf 14564368595) (lf 3473791) (lf 14564368595) (lf 14564368595))) (node (node (lf 1677910023) (lf 1071984270166769830) (lf 13825065027) (lf 1677910023)) (node (lf 1360112928808026126) (lf 14020102025498824900700) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1663051) (lf 3293509) (lf 1663051) (lf 1663051)) (node (lf 999917878962176150) (lf 917528) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 3959660571) (lf 138004481728715) (lf 14362083414) (lf 3959660571)) (node (lf 134152566751380) (lf 8658034785) (lf 134152566751380) (lf 134152566751380)) (node (lf 7315628109) (lf 3318163) (lf 7315628109) (lf 7315628109)) (node (lf 136903762043093) (lf 12214255651) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 13355901063) (lf 16913244372) (lf 786478) (lf 13355901063)) (node (lf 1400995) (lf 7852417075) (lf 16643981413) (lf 1400995)) (node (lf 68723570860061) (lf 3408159) (lf 68723570860061) (lf 68723570860061)) (node (lf 12396716465226540220488) (lf 3424633) (lf 12396716465226540220488) (lf 12396716465226540220488))) (node (node (lf 3422773267) (lf 1908965) (lf 12214730806) (lf 3422773267)) (node (lf 32438747504683) (lf 13872528070710125199448) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211393167559) (lf 3211577) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443449557) (lf 286744) (lf 16443449557) (lf 16443449557))) (node (node (lf 3691175955) (lf 62129454243913) (lf 15435874371) (lf 3691175955)) (node (lf 102816619602099) (lf 139105000128732) (lf 102816619602099) (lf 102816619602099)) (node (lf 7181295691) (lf 3162443) (lf 7181295691) (lf 7181295691)) (node (lf 53332287348821) (lf 12214255644) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 221203) (lf 68727060930667) (lf 128657222615126) (lf 221203)) (node (lf 12282380454) (lf 3195139) (lf 12282380454) (lf 12282380454)) (node (lf 129757137707210) (lf 3514795) (lf 129757137707210) (lf 129757137707210)) (node (lf 6241804315) (lf 14362001443) (lf 6241804315) (lf 6241804315))))) (node (node (node (node (lf 1204359) (lf 190221015138330) (lf 15435874339) (lf 1204359)) (node (lf 10478164998020038606868) (lf 139104127639757) (lf 1876064) (lf 10478164998020038606868)) (node (lf 66524279119897) (lf 3416479) (lf 66524279119897) (lf 66524279119897)) (node (lf 1504245711217672206) (lf 3457387) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 5033287691) (lf 1585337444088905816) (lf 16643981358) (lf 5033287691)) (node (lf 15302295714) (lf 2007157) (lf 136354877866086) (lf 15302295714)) (node (lf 811075) (lf 3178789) (lf 811075) (lf 811075)) (node (lf 14228807826) (lf 3391869) (lf 14228807826) (lf 14228807826))) (node (node (lf 12013756563) (lf 1612345848116297766) (lf 117660227125306) (lf 12013756563)) (node (lf 129205167022219) (lf 16712106200) (lf 129205167022219) (lf 129205167022219)) (node (lf 127008023044231) (lf 3522875) (lf 127008023044231) (lf 127008023044231)) (node (lf 1540279456911376406) (lf 13825064984) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 118209782145171) (lf 136355080077512) (lf 117661569302606) (lf 118209782145171)) (node (lf 819754100241744018) (lf 2056415) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 129206509461643) (lf 3490127) (lf 129206509461643) (lf 129206509461643)) (node (lf 66526963769429) (lf 15435874332) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 1335443) (lf 8389402717) (lf 16643981347) (lf 1335443)) (node (lf 19193348110) (lf 16040943823) (lf 16643981408) (lf 19193348110)) (node (lf 1414163272303001626) (lf 3547567) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 130856783569098) (lf 3457393) (lf 130856783569098) (lf 130856783569098))) (node (node (lf 3154239499) (lf 126459139874978) (lf 113261912113206) (lf 3154239499)) (node (lf 56628540203047) (lf 139104933028021) (lf 138554169589866) (lf 56628540203047)) (node (lf 1745101) (lf 3359023) (lf 1745101) (lf 1745101)) (node (lf 7852466261) (lf 3383707) (lf 7852466261) (lf 7852466261))) (node (node (lf 14228299922) (lf 131407143297191) (lf 12483166266) (lf 14228299922)) (node (lf 166029410254886) (lf 16846250171) (lf 166029410254886) (lf 166029410254886)) (node (lf 5973352521) (lf 3178821) (lf 5973352521) (lf 5973352521)) (node (lf 118211661586583) (lf 1875992) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1269787) (lf 1630361895557480490) (lf 13825343566) (lf 1269787)) (node (lf 7852171315) (lf 8658067569) (lf 7852171315) (lf 7852171315)) (node (lf 7315497035) (lf 3359067) (lf 7315497035) (lf 7315497035)) (node (lf 53332287234073) (lf 16912449564) (lf 53332287234073) (lf 53332287234073)))) (node (node (node (lf 2617368583) (lf 53332555767837) (lf 548910) (lf 2617368583)) (node (lf 352291) (lf 1657395039200706664) (lf 15705350250) (lf 352291)) (node (lf 137451504287914) (lf 3490077) (lf 137451504287914) (lf 137451504287914)) (node (lf 62128917192783) (lf 3309941) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 5301985295) (lf 893029) (lf 15369420854) (lf 5301985295)) (node (lf 126455045701766) (lf 1135041811574325428) (lf 126455045701766) (lf 126455045701766)) (node (lf 56630687883271) (lf 3522863) (lf 56630687883271) (lf 56630687883271)) (node (lf 14832804051) (lf 3506559) (lf 14832804051) (lf 14832804051))) (node (node (lf 3691192343) (lf 1071983720075411622) (lf 14362001475) (lf 3691192343)) (node (lf 1466419) (lf 14020102025498824769596) (lf 1466419) (lf 1466419)) (node (lf 5302231115) (lf 3342661) (lf 5302231115) (lf 5302231115)) (node (lf 999917878962077846) (lf 16643981336) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 237595) (lf 9224444023324234498218) (lf 14362124374) (lf 237595)) (node (lf 1396146674501828646) (lf 8657969249) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 7315496973) (lf 3375457) (lf 7315496973) (lf 7315496973)) (node (lf 136903762043081) (lf 12482723875) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 13356032135) (lf 16913244364) (lf 827438) (lf 13356032135)) (node (lf 1466531) (lf 203417436569682) (lf 16644874360) (lf 1466531)) (node (lf 11658900734476825231388) (lf 3440927) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1728595) (lf 3449251) (lf 1728595) (lf 1728595))) (node (node (lf 10134659219) (lf 1941733) (lf 136351656640566) (lf 10134659219)) (node (lf 58827026571307) (lf 13872528070710125199416) (lf 58827026571307) (lf 58827026571307)) (node (lf 127008023060679) (lf 3359035) (lf 127008023060679) (lf 127008023060679)) (node (lf 14564368533) (lf 1335320) (lf 14564368533) (lf 14564368533))) (node (node (lf 5838659603) (lf 66527500754985) (lf 15704342595) (lf 5838659603)) (node (lf 100617462112403) (lf 139105000063196) (lf 100617462112403) (lf 100617462112403)) (node (lf 5302214667) (lf 3244363) (lf 5302214667) (lf 5302214667)) (node (lf 53332287348809) (lf 12482723868) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 3959644171) (lf 68726792478765) (lf 14362214486) (lf 3959644171)) (node (lf 12282380438) (lf 3227907) (lf 12282380438) (lf 12282380438)) (node (lf 1695823) (lf 3539297) (lf 1695823) (lf 1695823)) (node (lf 6241738779) (lf 14362632278) (lf 6241738779) (lf 6241738779))))) (node (node (node (node (lf 1335431) (lf 1810525) (lf 15704342563) (lf 1335431)) (node (lf 10478164998020038606860) (lf 130307833233612) (lf 15435874400) (lf 10478164998020038606860)) (node (lf 66524279021593) (lf 3449251) (lf 66524279021593) (lf 66524279021593)) (node (lf 1071978770998051014) (lf 3309933) (lf 1071978770998051014) (lf 1071978770998051014))) (node (node (lf 5033385995) (lf 1585337444088905808) (lf 16912449582) (lf 5033385995)) (node (lf 1368103) (lf 8389599349) (lf 138553901154406) (lf 1368103)) (node (lf 11953940565911115726914) (lf 3195173) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 14363025554) (lf 3416479) (lf 14363025554) (lf 14363025554))) (node (node (lf 14161240211) (lf 1612345298024710182) (lf 12483035194) (lf 14161240211)) (node (lf 128654337392778) (lf 16712007896) (lf 128654337392778) (lf 128654337392778)) (node (lf 1035941177416278150) (lf 3178813) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1540278906820018198) (lf 14362001432) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 118209782145159) (lf 1925227) (lf 13825212494) (lf 118209782145159)) (node (lf 837768498751226002) (lf 1958111) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 128656552321162) (lf 3244369) (lf 128656552321162) (lf 128656552321162)) (node (lf 53332287332377) (lf 15704342556) (lf 53332287332377) (lf 53332287332377)))) (node (node (node (lf 89070240874630) (lf 6510321693) (lf 16644333688) (lf 89070240874630)) (node (lf 19193315342) (lf 16040911055) (lf 16912449632) (lf 19193315342)) (node (lf 1414163272302936090) (lf 3383707) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 130856783569094) (lf 3482023) (lf 130856783569094) (lf 130856783569094))) (node (node (lf 5301723147) (lf 128658163130530) (lf 117659958689846) (lf 5301723147)) (node (lf 56628003266567) (lf 136905641074869) (lf 16643981424) (lf 56628003266567)) (node (lf 1876181) (lf 3408175) (lf 1876181) (lf 1876181)) (node (lf 7852499029) (lf 3408255) (lf 7852499029) (lf 7852499029))) (node (node (lf 1237015) (lf 1071984270166999238) (lf 136351925076026) (lf 1237015)) (node (lf 166029410254862) (lf 138555311341754) (lf 166029410254862) (lf 166029410254862)) (node (lf 14564270279) (lf 3195205) (lf 14564270279) (lf 14564270279)) (node (lf 122609976533143) (lf 15435874328) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1946378259) (lf 131407546245291) (lf 136353267253326) (lf 1946378259)) (node (lf 4094107701) (lf 8658067553) (lf 4094107701) (lf 4094107701)) (node (lf 6241787981) (lf 3391835) (lf 6241787981) (lf 6241787981)) (node (lf 66526963769369) (lf 376867) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 4764852231) (lf 68725987057693) (lf 13825065006) (lf 4764852231)) (node (lf 811043) (lf 1657395039200706640) (lf 917605) (lf 811043)) (node (lf 137451504287898) (lf 3522845) (lf 137451504287898) (lf 137451504287898)) (node (lf 62128917192781) (lf 3252619) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1543675923) (lf 958565) (lf 126456051843126) (lf 1543675923)) (node (lf 3825541159) (lf 2039929) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 3424567) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443416787) (lf 3539327) (lf 16443416787) (lf 16443416787))) (node (node (lf 5838675991) (lf 1908841) (lf 786499) (lf 5838675991)) (node (lf 3959873587) (lf 14020102025498287898684) (lf 3959873587) (lf 3959873587)) (node (lf 58829174317131) (lf 3211591) (lf 58829174317131) (lf 58829174317131)) (node (lf 999917328870719638) (lf 16912449560) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 3959660571) (lf 9224444022773874507946) (lf 15369683030) (lf 3959660571)) (node (lf 1396146124410372118) (lf 3162371) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15906480331) (lf 3408225) (lf 15906480331) (lf 15906480331)) (node (lf 119311374647496) (lf 13825064995) (lf 119311374647496) (lf 119311374647496)))) (node (node (node (lf 1006739467) (lf 14967038159) (lf 15435874350) (lf 1006739467)) (node (lf 1859747) (lf 203417436569650) (lf 16913309820) (lf 1859747)) (node (lf 581699) (lf 3473695) (lf 581699) (lf 581699)) (node (lf 696403) (lf 3187075) (lf 696403) (lf 696403))) (node (node (lf 10403111059) (lf 2007269) (lf 138550679928886) (lf 10403111059)) (node (lf 32438747488267) (lf 13872528070710125068344) (lf 32438747488267) (lf 32438747488267)) (node (lf 127008023109831) (lf 3391803) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443482325) (lf 12214255640) (lf 16443482325) (lf 16443482325))) (node (node (lf 3691175943) (lf 66528037642313) (lf 917571) (lf 3691175943)) (node (lf 102816485367955) (lf 139104597410012) (lf 102816485367955) (lf 102816485367955)) (node (lf 7181262859) (lf 3342667) (lf 7181262859) (lf 7181262859)) (node (lf 66526963769431) (lf 13825064988) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 221195) (lf 68727060930637) (lf 136353804124246) (lf 221195)) (node (lf 12282282134) (lf 3293443) (lf 12282282134) (lf 12282282134)) (node (lf 1504246261309063238) (lf 3424615) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 190221686292554) (lf 786467) (lf 190221686292554) (lf 190221686292554))))))
set_option maxRecDepth 65536 in
private def p2485004 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d608f81250485 0x12de04980970489 0x123218cc3ad0631 0xf3a25cc48704b2) (w 0x7bc1e944bb83de 0x22a25ec4af0916 0x12ec24344bf8102 0xe741cd44bb894a)) (q (w 0xcb61d6832c8737 0xdd2260c2590575 0x131604784c38632 0xc3e18783ab05c1) (w 0xeaa263c3ad06e9 0xb841ba84c9875a 0xcf2266c2290997 0xc241c0433d875a))) (q (q (w 0xe62268c247099f 0x134e17084c98992 0x13561d583ad0711 0x33226bc30d0645) (w 0x83c1f444d9815a 0x13761da82e089b7 0xc8c170830d076d 0xcc41c7831e8647)) (q (w 0x1386040808c89bf 0xa52271c0c1019d 0x137c04644e584c2 0x13a602a808e89cf) (w 0xde2275c2cb022d 0xe3c1b1437986f6 0xd961bd836486c7 0xc1c19b44ed8666)))) (q (q (q (w 0xcde2618226860f 0xcfa1b6c3ad06d9 0x13be18d833f874e 0x3a278c411001d) (w 0xc0c1aa44018802 0x61a181c32b024e 0xec4170432b827e 0x13ce18483308763)) (q (w 0xc741b4c39d06d1 0xe3c1d941c5838a 0x13d61708331063b 0xc3419a44f781a2) (w 0x13e61d383a4866b 0xcca27dc30b0641 0xc2e19080d10616 0xff623b83fd0149))) (q (q (w 0xb6227ec34d024d 0x29227fc23d047e 0xa82208c49f0822 0xba2182c3050722) (w 0xa408a45018596 0xcb41ba4503822e 0xd861d68360865b 0xe9c1b7450586ea)) (q (w 0x142609f818e8a0f 0x123209dc13b031d 0x1232285c2ef05d6 0x23a286c2f105ea) (w 0xcc61988309063e 0x3a1f8c3f1001d 0x8ac24443f987f2 0x144603a83e28a1f))))) (q (q (q (q (w 0x2d2198c33101a1 0xdec1da40b58132 0xc8c04743218642 0x122c17984ae876b) (w 0x36c08a450d8a1a 0x8ec11f82c28a27 0xc26184838c8a2b 0xe3620c81df0849)) (q (w 0x145e1f18211091d 0x43a0a1c143031d 0x111a28cc11b0182 0xe741c9451b822e) (w 0x147615382d48727 0xc9428fc39f05ed 0x30c290c0a10002 0xe9c1c84523817a))) (q (q (w 0xbe417b80008723 0xbe627c838a85ef 0x10921c5c4f30199 0xd12292c44f0182) (w 0x2b4123430d861a 0x27c11c822c868b 0x149e06b82a2845b 0xe12294c0f105b5)) (q (w 0xe9c1c14385871e 0xe3e13c82dc8707 0xd6a0dfc1bf05b9 0x53c0a342dd873e) (w 0xdfa0a3c1d703a6 0xa3c195435b873a 0x6400e81d68657 0xe760dc813086ff)))) (q (q (q (w 0xb1a1cfc14103ad 0xef4007452b84ae 0x428f834c877b 0x11c0d2434d824e) (w 0x7540d981a4808f 0xc0e18180a08367 0x87228fc07707c1 0x89210dc21b025a)) (q (w 0x22a10ec08b0986 0xe9c18d44c380ae 0xb8426482be8a5b 0x132c11242bf854e) (w 0x14be28383ae8993 0xbbc10682e103fe 0x5540ae834c8a63 0x57613d826882ab))) (q (q (w 0x12fc134c52d06dd 0x80a1b7c0810406 0x452296c15b00ea 0x1cc045453381e2) (w 0x14de10682028a6b 0xd417083210119 0xc041a4835e8643 0xa4a1afc00102c2)) (q (w 0x83c2644539832a 0x18c0e2808a8a77 0x14f60f78224838b 0x132229fc3af05c1) (w 0x8342644541842e 0xe941d383ae8a87 0xebe16983a585c2 0xe021aac355024d)))))) (q (q (q (q (q (w 0x96412182e1063a 0x131c111431d8846 0xdec1b542238756 0xe0618683b686d7) (w 0xce2263c2e10222 0x46c08643398696 0x134e26984c08a8b 0x3ec07e80190169)) (q (w 0x1526031808a8a8f 0x90a26ac4d505c1 0x10c07e454b84b2 0xd461a881268a9b) (w 0xa4e14982f905a5 0x442132c265049d 0xdd411342f98102 0xeae17083ab075a))) (q (q (w 0x20410143ad841a 0xd4e1a981268a9f 0xdc2111c22305c1 0xe04170437186f6) (w 0xc7618e841e8703 0x8021c0c3810219 0x742297c2e10a5e 0x4cc0c14551827e)) (q (w 0x3f400c80fa8aa7 0x39e04e80e68aab 0xaca059c0990165 0x8fc15a42b3847e) (w 0x27e04f822e856b 0x31a072c09d01c9 0x27407440c78136 0x8be11f82b081d3)))) (q (q (q (w 0xa1a071c09d01c5 0x8ec1314287847a 0xa2611e82888563 0x1302195c21f0655) (w 0x4840b044c185e2 0xaa611b82a882c3 0x4e2141c2350505 0x47c09b4139823e)) (q (w 0xe7e10f839e826f 0xd7a272c2f109c9 0x254291435f8242 0x55609081548a47) (w 0x217fc2ff0001 0xbec00043018602 0x617e800085f7 0x28217ec3250141))) (q (q (w 0xca40504325864e 0x49e1a781268143 0xb82193c3b705c1 0xe9c18942e18766) (w 0xc561bd83148627 0xbea18bc34b062d 0xe8419242fb8742 0x49e1d08126864b)) (q (w 0xd42000c3970001 0xdcc17f4329872e 0xd2e1b9835285ff 0x3a180c3490601) (w 0x26c00740998132 0x27604e800e8137 0x3a1a4c40b001d 0x1c052400f881e))))) (q (q (q (q (w 0x2e00580a4800f 0x27a006c00d0149 0xbbc2a1409f8472 0xd3e17783ac814b) (w 0x12fa1a8c0770a89 0x1c04e435389ae 0x20426143738016 0xe5e01480c686f7)) (q (w 0xba2134c2690119 0x17418043a1851e 0x14fa030c08f00c2 0x84429643a78a0e) (w 0xece13d8422875b 0xede26e84fb0115 0x552205c3a505a9 0xa2c17441558346))) (q (q (w 0x150e0dc82c4881f 0x8022a2c27b075d 0xa6e16a83510536 0x70a297c1a10a5d) (w 0xd2c1c3455780b2 0x9fc18142838506 0xa9416243878502 0x156e15582c48ab3)) (q (w 0x4e618083590271 0x84610880770535 0x75a14dc0490a99 0x6541114359834a) (w 0x68404082048447 0xebe15383ae8a9b 0xb4a14cc2610531 0x83c1ec455d84f6)))) (q (q (q (w 0x13741bc822707b3 0x10c0d2455f832a 0xba22b0c1d503a2 0x157c2114563859a) (w 0x1596027808a8abf 0x7522aec2a70ab9 0xcdc0454145828a 0x15a61cb81168acf)) (q (w 0x4f6095813d0ac1 0x2ca2afc55f0835 0x15ae128824f003a 0x4c22b6c1d90589) (w 0x5122b7c1f503e6 0xad4162414580ce 0x15ce0ca84cc8ae3 0xb6a2bac2ad0585))) (q (q (w 0x1140724577855a 0x103a022c1150232 0xab416245798592 0x15f629582428af7) (w 0xba20aac19f02a9 0x89420d419f8592 0x15fe0ec830f06ea 0xb622c0c3930761)) (q (w 0x154045458384f2 0x84608d82108b0b 0x161e147813f049d 0x90a2c4c28d033d) (w 0x162e099841f0456 0x7422c6c1870656 0x162e0ce85510b16 0x14c62c681530a62))))))) (q (q (q (q (q (q (w 0x163e2af818d082d 0x163c0a980810a6d 0xdc416684130b23 0x1084174859389ba) (w 0x95c2af84170a62 0xa52298c3b106b6 0xa34210842304f6 0x105c18783890a62)) (q (w 0xb12298c2570abe 0x5040c74595855e 0x14c629884268283 0xba413d85930841) (w 0xc3c1d182d30846 0x109c29882c1054a 0xa341d984208b27 0xc3c1d182d30b26))) (q (q (w 0xa94213855f082e 0x7fa1d9c5310582 0x14c62c681530b16 0x105c0cf84210a56) (w 0x13741b883b30abe 0x15f20cfc3b106b6 0x8ac2ad85610266 0xa341478421083e)) (q (w 0x105c1d8835b033e 0x106c2bf83b30abe 0x13f416e8160833f 0x95c09a824285bb) (w 0xa9401d82c105ee 0xee115829d0546 0xa7415180ed0551 0x7fc0a9858e81db)))) (q (q (q (w 0x4d60d084dd06e2 0x107c0ac803b09f9 0x4d4146828f0842 0xe4c0ff8201004e) (w 0x7740ed837106b6 0x107426484dd0762 0x157c20b83ef082a 0x106c0cf84190342)) (q (w 0x7842ab403b8afe 0x5661c684c8826b 0xb242098591084d 0x157c20b828d059a) (w 0xa3417484dd06e2 0x67e20d855f082e 0x157c20b828f0a11 0xa7601d841b02b2))) (q (q (w 0xb8c0da81b705b5 0x14c4213856103a2 0xc7412c855d0266 0x8ac2af84170846) (w 0x13741b8830f0746 0x76420f83b106b6 0x10840ac84250992 0x49e093835682b3)) (q (w 0x106c0cf829d02b1 0x2ac122403b8076 0x18c04740ab84ba 0xb0c12b829482b3) (w 0x13741b88202833f 0x58e0b1818c83a3 0x8040b4807f05b9 0xdd411383a703fe))))) (q (q (q (q (w 0x13240ee81db061e 0x157c20a841d04ce 0x5c0e3425d8342 0xd5403083010112) (w 0x8040cb815f00f6 0xdac1b8822703fe 0x7740ed837509f6 0x1084264830f09ba)) (q (w 0x6841f78415083a 0x87c20c825d0846 0xec20d855f082e 0x142201dc41b07b2) (w 0x544132425d843e 0x4b4143429d849e 0xaa60d081c28547 0x108a18ec2ad05b1))) (q (q (w 0xeb21c6c41b05ea 0x14b21d3c07504d2 0x43a134c07504d2 0xe3401d43ad861a) (w 0xb0c0dd82b48077 0xece03b8200871b 0xe1a1ecc55303a9 0x10f212fc25f04c2)) (q (w 0x1f41804261854e 0x1fc17f407980f2 0x941af407d80f6 0xd7e282818085ff) (w 0x14621f7c36b0551 0x1d4046441380ee 0xcd405380d0882f 0x107607880e48833)))) (q (q (q (w 0x95220fc0410139 0x35c07a44218166 0x111c06084888a0b 0x50e14781428a33) (w 0x1082295c13f04a9 0x5e410c4421827e 0x14c614685628a5b 0x4da2a9c5150939)) (q (w 0x332093c11f024e 0x161c2494557866a 0x14822afc2390476 0xaa290c1250462) (w 0xa82015c0010622 0x7e40e943118ab2 0x15f605684868ab3 0x9da2bfc22b053d))) (q (q (w 0xed20bbc27502ee 0x15f42184277806a 0x6541af82288afb 0x1cc1ef435f85ea) (w 0x1d41f445878886 0x14e617a85388b17 0x6fe11781bf0565 0x8be106820f07d9)) (q (w 0x16361f581ef0771 0x5fa2c7c04901cd 0x86c0bd459182b6 0x4b40d2855882f7) (w 0xb3406345598252 0x165e11584368b27 0x145a0bcc179050d 0x5e416d4517845e)))))) (q (q (q (q (q (w 0x98a2ccc2d902f3 0x166e16182c502a2 0x6ec0958263058d 0xa52131c59b056a) (w 0xa408b459d85da 0xa617280f10a66 0xa52299c195044d 0xb2c18e459f84b2)) (q (w 0x1686060826a863b 0x6260c482e70315 0x142c24782f30965 0x8ac26882e08317) (w 0x74603b81d085e7 0x134624281df0aa5 0x78e0ef81e30791 0x78c1ea81e10919))) (q (q (w 0x11cc0f783c683c7 0x163e078858e8a17 0x78e0f1850b08fd 0x142e1e281e108c9) (w 0x39a2d1c0f101f5 0x169607f80fb0082 0x78a2d3c28705bd 0xa5a2d4c1d9058e)) (q (w 0x654216438f871e 0xd421645ab8876 0x35415280f28b5b 0x21408682d50096) (w 0x46c189833f09f2 0xd5401683008097 0x15de16585768627 0x5022a8c21f0aa1)))) (q (q (q (w 0x341b94141843e 0x1476175851c86e7 0x1482295c28f0a55 0xbd42994521812e) (w 0xb7609082dc8a67 0x166a210c28f0841 0xbc4269459b8a2a 0xafe17582be89a7)) (q (w 0x88a149c2ed0525 0xbc414c422385ea 0xe1e11a83868533 0x157212fc23304bd) (w 0xa3c12e455d85e2 0x16be115824484bb 0x426192833b0211 0xc9616180f101f9))) (q (q (w 0xa2219dc11b0a39 0x3a0bbc27502ee 0x1274003800b001a 0xa26153848084eb) (w 0x20a2d8c15b04d9 0x7cc1624083807e 0xe361c682c68b67 0xfc0898593022d)) (q (w 0x15a4289403f8012 0x41e08383028a27 0xc0e24e82a7093d 0x3400782a709e1) (w 0x127e18180070016 0x2622b4c0db06e5 0xad22c9c00b001a 0xa9c25842b5836e))))) (q (q (q (q (w 0x16de12c82bc8b6b 0x1c6038806f0601 0xb622dcc56901f9 0x6fe0df85bb8596) (w 0x5e616581790b75 0xb2c0df82a30565 0xaac2a1417982f2 0xa8e03280fc837f)) (q (w 0xace17583a50a39 0xf34005800d0779 0x26a1d2c3cd000e 0xfe21dec00d000e) (w 0x11ac006800b000e 0x1de03b81108a3b 0x4522a1c0dd01f5 0x1541e345bd8596))) (q (q (w 0x1c20045bf80c6 0xf722e0c00b001a 0x171604085c380ea 0x16fc1df8057085d) (w 0x33c26f84e0885f 0x16fe24285c089bf 0x602196c32d019d 0xc9a276c0cf09da)) (q (w 0xd426245578aae 0xbb417044c58a66 0x171e01a81848b83 0x64014803f0131) (w 0xa607880fb01fa 0x87c2e4c03508cd 0x173601a83308b97 0x143417682ad091d)))) (q (q (q (w 0x2041db85cf8916 0x111c07880fd009e 0xd404740298052 0x1b4040851a8ba3) (w 0x172c239451b85ca 0x13ec1db8063011a 0x106c078851b09ba 0xa62e780290862)) (q (w 0x89428dc2a50ad9 0x8ec160456d85aa 0xe1413542c1847e 0xa2614484d28b97) (w 0x170613d85cb0b81 0x2421d6c3ad064d 0x85c1d5409189de 0x173e02f82f689df))) (q (q (w 0xdc009814d0699 0xb540b8801f0362 0x2340458225044e 0xde41d18087010a) (w 0xd0c19e831509f6 0x46c0398217021a 0x8342b3401f85de 0xe0201bc2ef0102)) (q (w 0x35c1c0408580e6 0x5c617885b6821b 0x6c6112835306f9 0x3d218ac05f011d) (w 0x173a054c1030152 0x83416a40f580b6 0xcf628f844485ab 0x1e21c0c581053d)))))))) (q (q (q (q (q (q (q (w 0x8ac2e0451f80a6 0x166c07882628acf 0x160610384c884c7 0xb121a9c353064d) (w 0x15d415682b102a2 0x14fc1c1826c8b6f 0x173e01a84e08b83 0x5d401080c90055)) (q (w 0x43c16b805100a6 0xc3427c8535010e 0xdf41bb84d7062e 0xfb2010c0730236) (w 0x684150402b854e 0x32601382dc810f 0xdd418d84f90ad9 0x4cc0c4410f8632))) (q (q (w 0x87603a821c82eb 0x1f2150c2e50a05 0x9dc237407d8062 0x13e6176848a862f) (w 0xb0c0dc815103ed 0x83420541f7858a 0x140e03580fe8817 0x21a1dec00b0779)) (q (w 0x16ea043c53f0722 0xd522b6c23f047a 0x70410045d380e2 0x2b427b41c186e2) (w 0x5a4018831289ef 0x80c20b81a30356 0x141c0a684d70402 0x14fc1d583270992)))) (q (q (q (w 0xeda0d1c075041e 0x70626484dd0382 0x70a10ec20f0439 0x13241db836b03f6) (w 0x26407d41c389ba 0xc4e00381fb8016 0x9a22eac2e509fd 0x106407f4269841e)) (q (w 0x11a40d183de8833 0x7022ebc45307ee 0x161c1db45d98102 0x13c20c45db84ee) (w 0x70220cc3b5064e 0x131a0e0c3dd00ea 0xd420c45dd8182 0x8dc11982ba8833))) (q (q (w 0x178619185ce8bbf 0xeac28381690405 0x10fa2f1c20b0a7e 0x20421445e5814a) (w 0xc4e1b983128bcf 0x34a292c5250955 0x24c06944f589ea 0x10642334093812a)) (q (w 0x80c0aa820081a7 0x1c006834882ab 0x14dc08e40078016 0x80e06082f8823b) (w 0x57e03f815f0409 0x16ba17cc0d70405 0x1cc0464537815a 0x83c19b84168bd3))))) (q (q (q (q (w 0x12cc20983ea866f 0x12c2209c44f0956 0x12a22f5c2f505de 0xc4a2f6c44d0182) (w 0xd4221400d801a 0x161e01a85868627 0xf7219bc195066d 0x138627085ef882e)) (q (w 0x89c103838f09b5 0xc7c18c830906ea 0x17640e0438f85ca 0xab40fb82da8383) (w 0x17c61a983c08bb3 0x17ce1e285cf0781 0x70e0f080570385 0xfaa2ecc5d90019))) (q (q (w 0x70c2f845f5843a 0xee410781c08be3 0xf822f8c5f100ae 0x14ee0f185f10a76) (w 0x45c150808301f9 0x14ec041c2e50ad2 0x87c17285d90baa 0x1264003453b8baa)) (q (w 0xf140f7846e800f 0x11bc01a833688df 0x89219bc58d097a 0xe3c1ba819509b6) (w 0x175c01a84e10632 0xcde2ea8083066e 0xb6c16c81f30a59 0xb9400682ad058a)))) (q (q (q (w 0x88611083370baa 0x88219bc1ef089d 0xef42de42218a76 0x138610f8442871f) (w 0x147628e821f07f9 0x12ca270c4e10889 0x17ba296c3d703de 0xcdc1e0453b8626)) (q (w 0x2ec14182d6866f 0x4840ad8237035a 0xeb41d1814d032a 0xeac0e885e30816) (w 0xcdc040811b061e 0x1634296821f08de 0x11c20d6c51703c6 0xfa20e8c3df042e))) (q (q (w 0x12fa141c4b1042e 0xf7c238811b021e 0x8bc19885cd0626 0x7041b784e0821f) (w 0x43c0be818902a6 0x151c053824b009e 0x3407880fb01fa 0x6b416082c7058a)) (q (w 0x43e117822503b2 0xf7c23883f70041 0x48c1be84d70b9e 0x17cc29d80810402) (w 0xdb41be84d7045e 0x12c28e402186ea 0x138424083e1067a 0x5f410f822f0382)))))) (q (q (q (q (q (w 0x43e08783770042 0x20c23585330931 0x12020d6c10f045e 0x11da0e0c3d703c2) (w 0x8bc041822509a2 0x132c08781ad043e 0xd403a83de8107 0x12f2087c08f0116)) (q (w 0x894113846f032a 0x3f418d8564835b 0x20a025c0730096 0x8340d840838442) (w 0x8062a983728363 0x158a110c1b10885 0x15a42a3422f8516 0x75c00e814685af))) (q (q (w 0x9340eb414781fe 0x161c045424d81fe 0x7d41584331811e 0x13120fac2c50586) (w 0x14f4209433d841a 0xc6c18c833f06ea 0x11bc110436d8a2e 0x14d42c6422188e2)) (q (w 0x145c1b684c9066e 0xdde14e81d486db 0x654125818708c9 0x54c112847d0b52) (w 0x83418c836f06ea 0x12042228037097e 0xfe419e8348806f 0x594195418789e2)))) (q (q (q (w 0xa8c2ed80998132 0x70c041828b006e 0xf7a01bc54701f6 0x110c23881d10096) (w 0xe84124838d0b9a 0x29c2a3808305d2 0x6401b82cf01f6 0xf8201bc04f01f6)) (q (w 0x115423a8445003e 0x7d2025c48107f6 0x9c40bd42a3881e 0x145412a856f04e6) (w 0xa8c0fa82e3058a 0xb14041804b0396 0x145c010822482f7 0x7d416281d90a56))) (q (q (w 0x3c40bd809f0096 0x35402080f901ce 0x6c201bc1c3006e 0x3e6240844503c6) (w 0x29c04c85cd0441 0x19c03280fb0a8e 0x70c027803701f2 0x5ee13b846e8133)) (q (w 0xe820d8c04f0bb5 0x20c2a381b1059e 0x65414140998132 0x6b40bd81d10452) (w 0x5ee198831906ea 0xa340c681650139 0x20c07c806702f6 0x10401b804f0386))))) (q (q (q (q (w 0x13c01b836d0132 0x12c0f98358806f 0x37419282c50496 0x3f406a80ff01e2) (w 0x1240eb804a8133 0x2641c680e70496 0x35407f851504c6 0x155a025c08301fa)) (q (w 0x266222847b0182 0xfaa07cc1b306fd 0x103424d84b3003e 0x3fa00fc44f08c2) (w 0x78c0524165806e 0x840d6417b8902 0x70c01b804b0a2e 0xa74139832a8043))) (q (q (w 0x8409f855f03aa 0x90414582e902f6 0x70c01b804b0106 0x11f41448478831b) (w 0xd7a0d9c47f03c6 0x3e40d941cb806a 0x63405a8005003a 0xdc025808302ca)) (q (w 0x85c1f040f98386 0x59624081e30992 0x63609f855f06ed 0x20c1208021051e) (w 0x12c07c8165013e 0xf92010c1c3006e 0x12b2015c02b0982 0xac10b84510182)))) (q (q (q (w 0xec42ab839b0bda 0x764265801f044a 0x29c05a801d03aa 0x20c07e80ff01aa) (w 0x12c07c81650042 0x99200ec1c3006e 0x4fc2af829d027a 0x9040c6401f8482)) (q (w 0xae06d85128043 0x8941be84d7021d 0x16e201bc04f0a2e 0x8741f0404b8a2a) (w 0xdc07cc28f0a12 0x12e041804b009e 0x1262087c56903f5 0x3f42b4846b0ae6))) (q (q (w 0x5ea01bc01d006e 0xa3c117809f003e 0x20c0258037027b 0x3ea01bc01d0386) (w 0x15c2025c5150ad2 0xe34158812b02a2 0x124a095c54701b6 0x9d42b4849f0982)) (q (w 0x4ac2a380db000e 0x7401b830f0732 0x5a4013834c806f 0x75409981850306) (w 0x13c0288053011a 0x7642378317006a 0x11840f181ed03ce 0x9e0f7849b081a))))))) (q (q (q (q (q (q (w 0x1204285833d08f9 0xabc125856082cb 0x14542b4800b01f6 0x1940c382c5058e) (w 0x20c0278165028a 0x2e28a85b903b2 0x6b20a2c33d0a59 0x60c1b08375041a)) (q (w 0x51402781d50266 0x12bc2378035032a 0x20c005852d03c6 0xdc0f781d9003a) (w 0xc4180400b8386 0x22c047807b00fe 0xea40cb84d706aa 0x9ec10682d30526))) (q (q (w 0x115423a847b08fa 0x15820a2c48107f6 0x59609f8551036e 0x5940a2804f0b71) (w 0xb141178257054a 0x5160418515058e 0x4f20b4c13f03a9 0x74041800b028a)) (q (w 0xdc0f681e703b2 0x65c093400b8386 0x9ac0658247052e 0x5da09ec22b04f6) (w 0x12ac166828d018a 0xed40078031027a 0x126c027806700ca 0xe0c1878389095e)))) (q (q (q (w 0x5f41d8835b0a7e 0x13ec1b280270b72 0x78c25d849d09ba 0x2c116812b0a5a) (w 0x7b40f3801d0106 0x2e0e1803703de 0x11ec232815b0395 0xcb4114400f88fa)) (q (w 0x11940608035032a 0x7623e844508f6 0x7e2013c21d07c9 0xde0e981d7029e) (w 0x6c4041804f01f1 0x16cc0d240f98386 0xdca09ec0490b1e 0x4f40eb824b0aea))) (q (q (w 0x51628a80ff01fa 0x70c0418579003a 0x11920a7c0f90016 0xb7a0bbc47d0ae6) (w 0x15640d28287036a 0x169a0bdc0490b1e 0xdc09681bb0372 0x53c0bd857903a6)) (q (w 0x15e400e80f901fa 0x760e180830016 0x80c060838b0681 0x15e40a2844508f6) (w 0x3fc05380fd01aa 0xdc0108098806f 0x15e404f80ff014e 0x70c07c801d051e))))) (q (q (q (q (w 0x142a00ec0830016 0x29c12585610b9a 0xaac01b85a5009e 0x76416382c5055a) (w 0x23c28f808c8043 0xccc0ab84fb06aa 0xd40ca84e309da 0x103424d85250956)) (q (w 0x12f419b846f08c2 0x7b40f385790042 0x5941fe402183de 0x78a01bc2c5055a) (w 0x15e404f8037003e 0x74010828f03b2 0x7600581c30106 0x13c07e813d028d))) (q (q (w 0x39a010c0830bb6 0x51c14d85810a52 0x20c16481b101fa 0x3f40bd8146806f) (w 0x8401b85db009e 0x39a010c1770106 0x169405a8547000a 0xf6201bc2c5055a)) (q (w 0x65426e804f06ca 0x78c237803504ee 0x76401b81d9097a 0x2c0e180830042) (w 0x8540934021803a 0x91412183e1015e 0xd6c0cb85a10522 0x132411581990706)))) (q (q (q (w 0x11ec29f83b1099a 0x11d423c847d088a 0x7d415680e68133 0x2d2057c0650a8e) (w 0x166c2c780b5873e 0x26405780fd01fe 0x2be0be80830b12 0xd5403c807107b9)) (q (w 0x134c25b84b5035e 0x9c2ef819904b2 0xed401885f509b6 0xd6c1878399076e) (w 0x1334264816f0762 0x3fc0bd80b4804f 0x264013804f01fa 0x2bc0be80830b12))) (q (q (w 0xed40188078804f 0x6740e9804f076e 0xd2c1aa839501da 0xe442d0826d02da) (w 0x12ac29f822b0706 0x1184206849b0a4a 0x16240f183370976 0x79c0f681ef006e)) (q (w 0xb44041802703b2 0x2c0e1801d0042 0x20c117800e803b 0x19c032810e801f) (w 0x86041822f0056 0x3f412680e10349 0x1664155800f0042 0x1404117856d0596)))))) (q (q (q (q (q (w 0x8bc01581790106 0x12a007c2cb0106 0x7640bc82c70492 0x8bc280802b001e) (w 0xb5a007c2cb0106 0x3e00780218ada 0x3a013c56d0b71 0x3e005801d0386)) (q (w 0xe4414f80d50a8d 0x11e423d853f0456 0x1942b6810e806f 0xb2c298802b00ce) (w 0x16641528037004e 0x20c29882cb0742 0x2c007801d0386 0x12a42da857e8017))) (q (q (w 0xeec1e581a2801f 0x2e00583b90786 0x111200ec4e7019d 0xfaa013c3c103c2) (w 0xde22784b30422 0xfa032c28d02c5 0xbc42cf403f8082 0x1e628a826280cf)) (q (w 0xb5200fc21f003d 0x3c251408385de 0xdcc1c7400f895e 0x2be13d84888133) (w 0x13ec1e485110985 0x2d6005847309ba 0x19e13d84d500cd 0x123424785170565)))) (q (q (q (w 0x39e10883e281c3 0xf5a076c0b50075 0x14d207cc3b90676 0x13741f1844709f6) (w 0x123c0338488821f 0x2c2458487091a 0x14c406940678076 0x19e01d800b00ce)) (q (w 0x19c223800b0075 0x38608d80e0824f 0x39c11281ef01f1 0xdd4193830d0a2e) (w 0x14fc283830f0746 0x2c24740e7824e 0xda073c0e70076 0xc3c1d18327061a))) (q (q (w 0x39c033853f0a0e 0xa9c28b8544806f 0x19e005822f0912 0xda00fc28f003d) (w 0x109a033c03b00ce 0x7c03384710832 0x3b401b822f013e 0x108c005848a806f)) (q (w 0x3842234037806e 0xec005848f07c6 0x123201bc03700cf 0xde01b84250016) (w 0xda070c02b02f1 0x1cc2ee40218042 0xf8c223848901aa 0x8401d800b0a8e))))) (q (q (q (q (w 0xec00580d28043 0x8601b80210b12 0xff413a81df0b7d 0xb2c2bc80e081a7) (w 0x119a070c021006e 0x111c04f801f0bc2 0xec05a803b0016 0xdc010857901c2)) (q (w 0x860778386803f 0x81201bc1950b21 0x2b427a40b58072 0x2be057848a81c3) (w 0xf7a073c0750b09 0x2bc24740ed882e 0x3e602a85d0815f 0x49e2f584f9091d))) (q (q (w 0x4f604584bf0b85 0x5160f381ed06a9 0xa5a0a3c5a30589 0xdd41c4822702e6) (w 0x82c113414f832e 0x14418041578322 0xc004806a82c7 0x2de05b80cc82cb)) (q (w 0x71a0b4c21f02d1 0xb9408b416d86d6 0x5ce182853e82df 0xf842178075076d) (w 0x3920bbc47305ea 0xab42cc40498092 0x5de0bb847c81cb 0x45608b83970229)))) (q (q (q (w 0xe40d580250699 0xdc42f183b30a9e 0x137427d808d0026 0x13240a68073076e) (w 0x7741aa40398756 0xbbc277417b83b6 0x61607885988307 0x131a0c3c06301ed)) (q (w 0x1cc048418d81ae 0x143c243407386a2 0x64628a85688123 0x2a0d1c56f00d5) (w 0x15b41b941a585ea 0x2c2df41ab81b6 0xec0d5818b01b6 0x6941f841ab8322))) (q (q (w 0xa8401f83490802 0x6960d5855501fa 0x320d5c21f08e5 0x6aa006c2b70aa6) (w 0x173c25f846700ae 0x2c22383c90646 0xec006850d00af 0x6fc10c41ab834a)) (q (w 0x39416c82db050a 0xb942868127055a 0x2c08741ad8356 0xac2087c04f0076) (w 0xb0c094816504ba 0x16940a380f10346 0x3ec0208515083e 0x123c08d80848083))))))))) (q (q (q (q (q (q (q (q (w 0x1da042c3e30af2 0x304066832f067e 0x2c1f180850912 0x3f415b820080ef) (w 0x166a042c01f021e 0x29c04280f100ee 0x43c07e80d501fe 0xec0058447003e)) (q (w 0x6f401e804c80ef 0x164c156857b01e6 0x3ec07e8019024e 0x3fa00cc0770a2a) (w 0x50c0c7824b0082 0xf603b850d08ce 0x63c125813f0a05 0xf417a846d0286))) (q (q (w 0xac42bc80e505c6 0x3742ba857b02a2 0x1dc2868019024e 0x143400c851506e6) (w 0x62c00f401980ee 0x6b402b803a807b 0x8bc2a340198032 0x36c16581a50056)) (q (w 0xa9404883808057 0xa342a3859901aa 0xba400584670742 0xec00c82cb034a) (w 0xe840c885468083 0xb2c0d28467009b 0x13423640578032 0x104286805705ea)))) (q (q (q (w 0x10600c81a50596 0x69401e83a10255 0xfc284806a809b 0x4ac07d80fd0162) (w 0x119c02682e30322 0xf4093803b0016 0x6600c81a50082 0x151201fc2f5029d)) (q (w 0xbbc2a0404185da 0x15e17583ae809b 0xa203bc2f50ae5 0x19a042c2db0016) (w 0xf60c5803d034a 0x7c0d580850075 0x7a01ec03d0a1a 0xf4033c2e50a1a))) (q (q (w 0x6c0e7806a807b 0x29c129854301fe 0xa5406882570972 0x17a418f830909e6) (w 0x19c16c8279006a 0x122c1f1801905ce 0x2c22381ab0052 0x143400f81a50076)) (q (w 0x26200dc03d0436 0x16dc2df401f8ada 0x3400d40298036 0x49c01585be807b) (w 0x138c20d406785ea 0x111c01485790912 0x111c2f4831f09e6 0x19c17a81ad024e))))) (q (q (q (q (w 0x6401a841a8053 0xac00f406785ea 0xa603380288057 0x19e00c80350075) (w 0x16dc2bc82690951 0x6424581ad007a 0x49c01480670036 0xf617a83e28053)) (q (w 0xa601483e90052 0x12240cf82c90b05 0x137c18f80c10612 0x6c15685cf006a) (w 0x2c223848b0032 0x6c00680290076 0x1e42a3400d8056 0xf8a015c00d0036))) (q (q (w 0x111c027803500e6 0x3ec02580ff01aa 0x2c247801b0032 0x6e00680290076) (w 0x6401a830b0bd1 0x2c1f18447014e 0x6e014801b0076 0x123c00c8035074d)) (q (w 0x2c0d2822f0912 0xac014800d0076 0xec00583e30036 0x14a41b9400b8052) (w 0x661078038801b 0x41a00dc03508d9 0xa60f481f1020a 0x7940f580210105)))) (q (q (q (w 0xae00581768043 0x10e201cc043034d 0x83402b404b8b2e 0x84c0f2822280cf) (w 0x1ac12f829680d7 0xaec1c48101032a 0x101a039c30f0732 0x1e604a80970b62)) (q (w 0x1334104819306a9 0xde40ab81450992 0x2d41db408389ba 0x21626e837100f6) (w 0x13f2048c1630289 0xf4a04bc2090416 0xbd4218409985ea 0x2641e440b18876))) (q (q (w 0x7dc156801e8133 0x2d42bb801e816b 0x13ac2c0800c816b 0xb2c1db806d0a22) (w 0x2d428681e30ada 0x1462006c00b085e 0x2d601d85ed05ea 0x143416580e50089)) (q (w 0x2d405c800b024e 0x107400480c6816b 0xb2c2cc80e5008a 0x108418940098016) (w 0x71419f81770222 0x7409e81330636 0xac42e2805504aa 0xb0c04c81d902a2)))))) (q (q (q (q (q (w 0x1417180b3058a 0x38c07482ad01ca 0x1434058809f0012 0x49c06a80b50016) (w 0x261658114800b 0x7622682f5088d 0x16fa01ec03d07d1 0x72003c00705ea)) (q (w 0x11600280090102 0x13ec01e80e70131 0x35c02281110686 0x1400480b5003a) (w 0x1400580b0800b 0xa141ce4005824e 0xb0c16c82db02a2 0x15ec003401d855a))) (q (q (w 0x74003403d824e 0x49c1648515007a 0x15ea002c50d000a 0x1401d40078ade) (w 0x9da00ec321000b 0x1426e403d800a 0x26600283b4808b 0x1a00fc01f0625)) (q (w 0x39418e800d050a 0x174a003c0a30596 0xedc0f381ed007e 0x2c6002804d061e) (w 0x2c423880070bb5 0x11b41ef83c500aa 0xc4229846907ee 0x2c2d685c9006a)))) (q (q (q (w 0x39c1e24007800a 0x137427d803507be 0x2c6002800b0b5a 0xa52059c0050579) (w 0x1426440b5800a 0x31e002830e8183 0xec2066c005064d 0x1429f40d1800a)) (q (w 0x37600282e081b7 0x1332071c005076d 0x1417940e5800a 0x3ce00283aa81d3) (w 0x13da07dc0050aad 0x142f140fd800a 0x41600281c281ff 0xd4a083c0050219))) (q (q (w 0x14070410d800a 0x43e002815681c3 0x632088c0050a5d 0x142e04115800a) (w 0x6600280188237 0x21a093c00502e5 0x140414087800a 0x1ce00280728107)) (q (w 0x342002c0050109 0x172a042c0f7060e 0x61a094c0dd0456 0x9642d7412b81ae) (w 0x50e10380c0827f 0x764218820f0181 0xfbc022414787b6 0x5461b180dc829f))))) (q (q (q (q (w 0x55e0278169085d 0x10c207dc0ad01f5 0xe4c06841638bca 0x5b60b6804482cb) (w 0xf320adc15b0b8d 0x3440d08369026a 0x28c005843507fa 0x11ac0998036826b)) (q (w 0x8e4249855f049e 0x152c24e40378476 0x4bc2b082c10266 0x8fc0a182de825f) (w 0x8ac09781d9047a 0x125406e8363006e 0x3441ad82e30592 0x13fc09a82e50932))) (q (q (w 0x10428a849e806f 0x14c42ae84948083 0xb0424e80d3043e 0x30429981d908d6) (w 0xdd405180370822 0x104410680c70746 0x34e24c80a3006e 0xdc208820d0081)) (q (w 0x82020c0a30932 0xe641d180b30206 0x31c12c84d300ae 0x10d422c84030abe) (w 0x1454181849d0932 0xdc208820d0016 0x21c1fe40218146 0x10d406b80a30042)))) (q (q (q (w 0xdc28a83030896 0xafa010c00b01a6 0x10d422c840300e6 0xc0c24e80a30822) (w 0x11ac00580370a2a 0x14e202bc4990042 0x100c08082b9070e 0x1044035843508b2)) (q (w 0x31c1c482990146 0x11ac0ca800b006e 0x15c0f584990042 0x942010c515093a) (w 0x141424980a70516 0xe6419c802102e2 0x127418180c7019a 0x112c02084950a2a))) (q (q (w 0x8ec11c849901a6 0x121401b800b086a 0xde099815a8043 0xa34005814100d1) (w 0x1a2020c0390086 0xe00580430006 0x4b400181670311 0x87c0e481cd0ac2)) (q (w 0x3a2001c0410072 0x840984039815a 0x10e01083728083 0x5a2010c0210779) (w 0xf0a001c5510006 0x4942934057820a 0x5442e340698246 0x1a60b2806880d7))))))) (q (q (q (q (q (q (w 0x1ae090811f00d5 0x1a4220407388a6 0x49408f834480d3 0x116c01c845c810f) (w 0x1ac229828f051a 0x87c2804039823e 0x117201cc039001a 0x21c0ae845b045e)) (q (w 0x34406e835b070a 0x118c22f81250242 0x15c22b40398072 0x105401c821f08aa) (w 0xe6034841500e6 0xe601c800b0855 0xbe017807f0119 0x15e093851b029d))) (q (q (w 0x1a61e4805501c5 0x22a035c25d02ed 0x1ce01c808f00fa 0x8c03d80170271) (w 0x264071816d03ba 0x1f601c81a1029e 0x64c01780f5012d 0x11407280c109f6)) (q (w 0x8ac254407f8072 0xd9c017819a810f 0x82404b832901ea 0xe4291408b8072) (w 0x601c8000811f 0x182051c0390601 0xe41aa40618072 0x2ce01c82f6814f)))) (q (q (q (w 0x1c2069c03905f5 0xe407a40718072 0x40601c814481eb 0x62081c03902f5) (w 0xe401440198072 0x20e01c80828053 0x24204bc039012d 0xc405140398072)) (q (w 0x41605982fc8123 0xe208fc06d02dd 0xb406080e301fe 0x3b410780750062) (w 0x13ec1fb846907be 0x119c01d83c5008a 0x28c0414039843e 0x14c02883f30866))) (q (q (w 0x13ec017803d01f2 0xe4005803b008a 0x234019815480a3 0x30603a83b880a7) (w 0x304071808b00a5 0xeec1e581950326 0x43c022837109f6 0x14e1df80c706ea)) (q (w 0x25a045c01d0075 0x60400b81490166 0x25e03d81fd02fe 0x14c07980e50116) (w 0x11427d8365005e 0x25a029c3cb0776 0x2c029408b805e 0x10c2028c03900a2))))) (q (q (q (q (w 0x15401e40538016 0xe401d83c900a6 0x8dc17e403980a2 0x2ec05f829f0166) (w 0xf6290809501ae 0xd5a028c57d0109 0x39c1f3405381a6 0x2c02284fb0872)) (q (w 0x1ec071408587a2 0x5400b80e880f7 0x78c15683a4802b 0xb141e480390382) (w 0x5e01c81d903c6 0x15c01380d5022d 0x1b4005842f0102 0x8340f182e50222))) (q (q (w 0xf1c0d080170792 0xe401540178072 0x5a013c01703c2 0x11cc02284fb06f6) (w 0x1a204bc039004e 0x15c22380d5023e 0x1640f180970342 0x11cc00b800b0862)) (q (w 0xdac1548039004e 0x2941eb4017808a 0x10bc00b8176804f 0x39200bc0390016) (w 0x641ed40398332 0x10c421983f30852 0x16600b857880af 0x1a611982350a71)))) (q (q (q (w 0x153402e816b05fd 0x102009c0130222 0xc52020c0170276 0x9c1e440338066) (w 0x674188402783b2 0x3441c9802703a6 0xea013c017009e 0xf1402284fb0b9e)) (q (w 0xf0202ec10d00aa 0x112403d80a30106 0x11427d802f07ea 0x1ee02a83c0805f) (w 0x111c2218033005e 0xbe02284fb00ba 0xbc019c00b00ad 0x15e02a83c4805f))) (q (q (w 0x176031825d0055 0x4f2041c017031d 0x11427d802f00ba 0xbc0a3815680bb) (w 0xf6a017c05d0016 0x11427d802f0a6a 0xbe005805d0852 0x33418682f90065)) (q (w 0x9a019c03b010a 0x15a013c0d700aa 0x5c01980270b12 0x640b0811c804f) (w 0x66257849b007e 0x9c00c80a90079 0x14141a3835d01de 0x2ec06580b30002)))))) (q (q (q (q (q (w 0x17c016802b012a 0x1524083811500b6 0x20400e80e3011a 0xec019826701ae) (w 0x1141b884fb018e 0x60688393060e 0x9c17e80a90919 0xb407780bb01ea)) (q (w 0x740468107022a 0x1414028802b0102 0x11427d80d70256 0xffc24180d1060e) (w 0xbc01d80010afa 0xad416240018016 0x5c2ca81d30ab6 0x9e0f580388033))) (q (q (w 0x29c16e80050145 0x6a400c843d004e 0x3fc009802b0082 0xc4016828d00ca) (w 0x38c046842d009e 0x13ec1b885e7003a 0xec1338147008a 0x2c21d83f30866)) (q (w 0x2c0008431002e 0x14c09b40018066 0x16031805f00b6 0x4005807b0851) (w 0x11427d813c8003 0xd3c21f40018002 0x6600b81d48027 0x1402013c01703a5)))) (q (q (q (w 0x5c298402b802e 0x5e00b822e805f 0xce11b8231053d 0x11c201cc0870945) (w 0xf623383df009a 0x4a2020c10b0001 0x1462448487015e 0x2029c0df0001)) (q (w 0x3140004057859a 0x17608c800080b7 0x202fc1170001 0x44c00040658596) (w 0xae015800080f7 0x2017c02f0001 0x16ec000408182f2 0x2562758000810f))) (q (q (w 0x200bc0170001 0x10400f400d801a 0x60048000803f 0x2621b8567087d) (w 0x4a020c06908d1 0x1e404540138b56 0x135c0ca80770a66 0xd940638375019a)) (q (w 0x10406e8385008a 0x11a020c0c70712 0x182023c0270ab6 0x444081815f0112) (w 0x10e4004843a80c3 0x84021807a8013 0x9f401281048043 0x384094811b002a))))) (q (q (q (q (w 0x5040584015811e 0x34043826f019e 0x1c408040258172 0xf942c2804d007e) (w 0x128c25383cf090e 0x13ec06380fb080a 0x3441c98033008a 0x3c404e80250022)) (q (w 0x2e402d80d500a6 0x13cc010805d00be 0x4602b803b01ba 0x9fc14080290211) (w 0x5c426980b70b3a 0xfcc21e826104b2 0x9421f82c50866 0x16c02980f10136))) (q (q (w 0x3ac02e805f0172 0x13cc06383990712 0x10ec0a3805701ba 0xec0108011086e) (w 0x1940c280008023 0x21409f83d48003 0x1ec06a80f700aa 0x133c27984d90172)) (q (w 0x2b4068830701ba 0x3640188014804b 0x12a400780fd0156 0x125c25784b10072) (w 0x133c07580250812 0x4068839301ba 0x9ec0338050801f 0x5625184a70942)))) (q (q (q (w 0x28417e80f500e5 0x139400a80bd0186 0x128425384a504f6 0x3c20284910946) (w 0xe2402284fb01d6 0x20a007c001018e 0x1c099805d05c6 0x136407e80e90172)) (q (w 0x2440804007815a 0xfc274802300de 0x121c1f28585009a 0x124425184a7079e) (w 0x3c0428007080a 0x11427d80c70002 0x12003c0dd09e6 0xb14130400f8296))) (q (q (w 0x1ec06a80f1053e 0x421f80090172 0x12c0a380d10726 0x8401d8011000e) (w 0x15401783c4800f 0x1c03680e3003a 0xbc21640118076 0x1c01d806d003a)) (q (w 0x1541e740118022 0x91200ac06d01c6 0x102401c8345001e 0x3e05680dd099e) (w 0x3a412d83bb0009 0x2b402a80850a6e 0x7406e84cf001e 0x13ec046802d01c6)))))))) (q (q (q (q (w 0x4400a806d008a 0x202002c03b000e 0x51c0068001008e 0x1b400280e3009e) (w 0x91a007c011000e 0x574065815302ea 0x3441ad843b0012 0x10dc02580db0706)) (q (w 0x10b4007843f0872 0x135c002801d011a 0x1c008806d019a 0x152403540058076) (w 0x7a003c0cd09ae 0xec015828f0002 0x1fc1e44009800a 0xcc01381d9078a))) (q (q (w 0x404a80d50092 0x2340bb806d04ba 0x13c02a80630126 0x26419a84d70726) (w 0x2401d80cd01a2 0xdc00c4001800a 0xd94027800d0076 0x51c21680450132)) (q (w 0xa3c01540098872 0x40028009001b 0x2400685ac8013 0x164002803b0002) (w 0x5c0024001800a 0x162c02083c88013 0x15402284fb011a 0x1541e280090132)))) (q (q (q (w 0x65c080400d8132 0xf42c280710306 0x11c41e283df0b92 0xd400d846907ee) (w 0x13ec000800d0062 0x1aa006c03b008a 0x3e02284fb02b2 0x46003807507d9)) (q (w 0x31c1c4827b0169 0x102403e848a802b 0x9042b58257002a 0x224042828f02fa) (w 0x27c12e8177000e 0x34008800f0012 0x10c2003c0050002 0x2600080070026))) (q (q (w 0x4440ed80c903fd 0x2940d0814d032e 0x5f4219834f041a 0xc0bb804506e2) (w 0x10fc0a380050012 0x10c41338001000e 0x65c030400d800e 0x58c10681a100fa)) (q (w 0xfcc1208431069e 0xdc427d817d0866 0xc0bb843b008a 0x3421c843f028e) (w 0x1400480010876 0xb000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2485004 : (runProg 5 (evenMask 217) (s2485004,get4 s2485004 0) p2485004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h72 h79 h92 h94 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u76 := (R u96 (R u80 (R u72 Z820 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u72 Z1216 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1222 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1225 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1228 72) 88) 96)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2485004 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u45 Z2299 45) u47 47) u61 61),(R Z4000 u112 112),(R (R u1 Z18 1) u2 2)⟩,⟨(R u45 (R u15 Z634 15) 45),Z2768,Z4123,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1398,Z3327,Z1398,Z1398⟩,⟨(R (R Z1982 u47 47) u55 55),Z3789,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z2430 u79 79) u109 109) u112 112),(R Z4029 u87 87),(R u1 Z200 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4153,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3465,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u57 (R u45 Z2076 45) 57),Z3868,(R u57 (R u45 Z2076 45) 57),(R u57 (R u45 Z2076 45) 57)⟩⟩,⟨⟨(R u65 Z446 65),Z2594,Z4051,(R u65 Z446 65)⟩,⟨Z1038,(R (R Z3118 u123 123) u128 128),Z1038,Z1038⟩,⟨Z1790,Z3594,Z1790,Z1790⟩,⟨Z2174,(R Z3924 u76 76),Z2174,Z2174⟩⟩,⟨⟨(R u15 Z530 15),Z2665,Z4099,(R u15 Z530 15)⟩,⟨Z1273,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1273,Z1273⟩,⟨Z1875,Z3680,Z1875,Z1875⟩,⟨Z2230,(R Z3950 u78 78),Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z2330 45),(R Z4009 u120 120),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),(R (R Z2805 u86 86) u120 120),(R Z4136 u112 112),(R u15 Z735 15)⟩,⟨(R Z1415 u32 32),Z3335,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2006 u71 71) u104 104),Z3826,(R (R Z2006 u71 71) u104 104),(R (R Z2006 u71 71) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2460 u16 16) u47 47),Z4034,(R u65 Z237 65)⟩,⟨Z922,Z2991,(R Z4158 u120 120),Z922⟩,⟨(R u98 Z1735 98),Z3495,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2117,Z3879,Z2117,Z2117⟩⟩,⟨⟨(R u65 Z452 65),Z2627,Z4057,(R u65 Z452 65)⟩,⟨(R u18 Z1095 18),(R u127 Z3152 127),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u34 Z1801 34),Z3613,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨Z2200,(R (R Z3931 u76 76) u112 112),Z2200,Z2200⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z2721 u55 55) u61 61),Z4106,(R (R Z559 u76 76) u79 79)⟩,⟨(R Z1287 u121 121),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R Z1287 u121 121),(R Z1287 u121 121)⟩,⟨(R u34 Z1906 34),Z3719,(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2239,(R (R Z3957 u78 78) u120 120),Z2239,Z2239⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z2339 45),Z4016,Z88⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2871,Z4141,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3375,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2013,Z3835,Z2013,Z2013⟩⟩,⟨⟨(R u15 Z317 15),(R u34 (R u18 Z2551 18) 34),(R Z4041 u112 112),(R u15 Z317 15)⟩,⟨Z963,(R Z3013 u121 121),(R Z4164 u120 120),Z963⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3540,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,⟨(R u34 Z2137 34),Z3883,(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩,⟨⟨(R u15 Z513 15),(R Z2642 u123 123),Z4064,(R u15 Z513 15)⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z3177,(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R (R Z1154 u24 24) u31 31) u55 55)⟩,⟨(R u98 Z1839 98),Z3635,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R Z2217 u123 123),(R Z3935 u76 76),(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨(R u15 Z620 15),Z2731,Z4113,(R u15 Z620 15)⟩,⟨(R u82 Z1323 82),(R u63 Z3269 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1918 34),Z3739,(R u34 Z1918 34),(R u34 Z1918 34)⟩,⟨Z2243,(R Z3982 u87 87),Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z2377 u78 78) u109 109) u112 112),(R Z4023 u87 87),(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2884 u24 24) u55 55),(R Z4146 u120 120),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1497 u94 94) u95 95),Z3460,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2028,Z3858,Z2028,Z2028⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u82 Z2577 82) 98),Z4045,(R u1 Z421 1)⟩,⟨Z1023,Z3091,Z1023,Z1023⟩,⟨Z1769,Z3579,Z1769,Z1769⟩,⟨(R u98 Z2154 98),(R (R Z3918 u76 76) u78 78),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨Z522,Z2652,Z4088,Z522⟩,⟨(R u57 Z1251 57),(R (R Z3225 u94 94) u128 128),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u45 Z1860 45),Z3651,(R u45 Z1860 45),(R u45 Z1860 45)⟩,⟨Z2223,(R (R Z3943 u78 78) u87 87),Z2223,Z2223⟩⟩,⟨⟨(R u15 Z630 15),Z2753,Z4118,(R u15 Z630 15)⟩,⟨Z1381,Z3318,Z1381,Z1381⟩,⟨(R u98 Z1948 98),Z3762,(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨(R (R Z2275 u76 76) u112 112),Z3994,(R (R Z2275 u76 76) u112 112),(R (R Z2275 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u45 Z2300 45) u47 47) u61 61),Z4002,(R u65 Z24 65)⟩,⟨(R (R (R Z666 u78 78) u79 79) u109 109),Z2776,(R Z4133 u112 112),(R (R (R Z666 u78 78) u79 79) u109 109)⟩,⟨Z1403,Z3328,Z1403,Z1403⟩,⟨(R (R Z1983 u47 47) u55 55),Z3803,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R Z2456 u47 47),(R (R Z4030 u87 87) u120 120),(R u1 Z205 1)⟩,⟨(R u82 Z914 82),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4154 u120 120),(R u82 Z914 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3467,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R u57 (R u45 Z2083 45) 57),Z3873,(R u57 (R u45 Z2083 45) 57),(R u57 (R u45 Z2083 45) 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2615 u55 55) u59 59),Z4053,(R u65 Z447 65)⟩,⟨Z1039,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1039,Z1039⟩,⟨Z1791,Z3595,Z1791,Z1791⟩,⟨(R (R Z2193 u47 47) u59 59),(R Z3926 u76 76),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2696 u84 84) u120 120),Z4101,(R u15 Z531 15)⟩,⟨(R Z1283 u121 121),(R u127 Z3254 127),(R Z1283 u121 121),(R Z1283 u121 121)⟩,⟨Z1881,Z3684,Z1881,Z1881⟩,⟨Z2233,(R (R Z3952 u78 78) u112 112),Z2233,Z2233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z2331 45),(R Z4010 u120 120),(R u65 Z29 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u127 Z2843 127),(R (R Z4137 u112 112) u120 120),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1447,Z3337,Z1447,Z1447⟩,⟨(R (R Z2007 u71 71) u104 104),Z3827,(R (R Z2007 u71 71) u104 104),(R (R Z2007 u71 71) u104 104)⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R u57 Z2499 57),Z4036,(R (R Z270 u2 2) u8 8)⟩,⟨Z926,Z3003,Z4160,Z926⟩,⟨(R u98 Z1736 98),Z3496,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u34 Z2119 34),Z3880,(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩,⟨⟨Z459,Z2630,Z4058,Z459⟩,⟨Z1141,(R u127 Z3154 127),Z1141,Z1141⟩,⟨(R u34 Z1802 34),Z3620,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨Z2205,(R Z3932 u76 76),Z2205,Z2205⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z2722 u55 55) u61 61),Z4107,(R (R Z560 u76 76) u79 79)⟩,⟨Z1288,(R u63 Z3265 63),Z1288,Z1288⟩,⟨(R u34 Z1910 34),Z3722,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨Z2240,(R Z3959 u78 78),Z2240,Z2240⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2341,(R Z4018 u87 87),(R u1 Z99 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2880 u55 55),Z4142,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1494 u94 94) u95 95),Z3452,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2016,Z3837,Z2016,Z2016⟩⟩,⟨⟨(R u15 Z318 15),(R u34 (R u18 Z2557 18) 34),Z4042,(R u15 Z318 15)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z3015 u121 121),Z4167,(R (R Z964 u84 84) u87 87)⟩,⟨Z1746,Z3542,Z1746,Z1746⟩,⟨(R u98 Z2145 98),Z3884,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R u15 Z517 15),(R Z2645 u123 123),Z4079,(R u15 Z517 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z3198 u61 61),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1852,Z3639,Z1852,Z1852⟩,⟨(R Z2219 u123 123),(R (R Z3936 u76 76) u120 120),(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨(R u15 Z621 15),Z2743,(R Z4115 u112 112),(R u15 Z621 15)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u63 Z3270 63),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u34 Z1922 34),Z3756,(R u34 Z1922 34),(R u34 Z1922 34)⟩,⟨Z2252,Z3983,Z2252,Z2252⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z2378 u78 78) u109 109) u112 112),(R (R Z4025 u87 87) u112 112),(R u65 Z129 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u57 Z2922 57),Z4149,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1510,Z3462,Z1510,Z1510⟩,⟨(R Z2034 u8 8),Z3860,(R Z2034 u8 8),(R Z2034 u8 8)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 (R u82 Z2583 82) 98),(R Z4046 u120 120),(R u1 Z423 1)⟩,⟨Z1025,(R Z3092 u59 59),Z1025,Z1025⟩,⟨Z1777,Z3582,Z1777,Z1777⟩,⟨(R u98 Z2157 98),(R Z3920 u76 76),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u15 Z524 15),Z2653,Z4091,(R u15 Z524 15)⟩,⟨Z1262,(R (R Z3226 u94 94) u128 128),Z1262,Z1262⟩,⟨(R u45 Z1866 45),Z3661,(R u45 Z1866 45),(R u45 Z1866 45)⟩,⟨Z2224,(R Z3944 u78 78),Z2224,Z2224⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z2755,Z4119,(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3319,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R (R Z1955 u70 70) u104 104),Z3763,(R (R Z1955 u70 70) u104 104),(R (R Z1955 u70 70) u104 104)⟩,⟨(R u45 Z2283 45),Z3995,(R u45 Z2283 45),(R u45 Z2283 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u45 Z2302 45) u47 47) u61 61),Z4005,(R u65 Z25 65)⟩,⟨(R Z694 u16 16),Z2787,(R Z4134 u112 112),(R Z694 u16 16)⟩,⟨Z1410,Z3331,Z1410,Z1410⟩,⟨(R (R Z1984 u47 47) u55 55),Z3806,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z2458 u16 16) u47 47),(R Z4032 u87 87),(R u1 Z207 1)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z2965,Z4156,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3488,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R (R Z2115 u97 97) u109 109) u121 121),Z3874,(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R (R Z2115 u97 97) u109 109) u121 121)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2616 u55 55) u59 59),Z4054,(R u65 Z449 65)⟩,⟨Z1069,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1069,Z1069⟩,⟨Z1792,Z3596,Z1792,Z1792⟩,⟨(R (R Z2195 u47 47) u59 59),(R Z3928 u76 76),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨Z554,(R (R Z2699 u84 84) u120 120),Z4103,Z554⟩,⟨(R Z1285 u121 121),(R u127 Z3255 127),(R Z1285 u121 121),(R Z1285 u121 121)⟩,⟨Z1894,Z3686,Z1894,Z1894⟩,⟨Z2235,(R Z3955 u78 78),Z2235,Z2235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z2332 45),Z4013,(R u65 Z31 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u127 Z2846 127),(R Z4139 u112 112),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3339,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2008 u71 71) u104 104),Z3829,(R (R Z2008 u71 71) u104 104),(R (R Z2008 u71 71) u104 104)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z2538 u97 97) u121 121),Z4038,(R u15 Z314 15)⟩,⟨Z935,Z3004,Z4161,Z935⟩,⟨(R u98 Z1739 98),Z3536,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u34 Z2131 34),Z3881,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z2639,(R Z4061 u120 120),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u127 Z3165 127),(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u34 Z1810 34),Z3632,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2211,(R Z3933 u76 76),Z2211,Z2211⟩⟩,⟨⟨Z618,(R (R Z2726 u55 55) u61 61),(R Z4110 u120 120),Z618⟩,⟨(R u18 Z1297 18),(R u63 Z3266 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u34 Z1911 34),Z3733,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨Z2241,(R Z3960 u78 78),Z2241,Z2241⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2342,(R Z4020 u87 87),(R u1 Z100 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2881 u24 24) u55 55),Z4144,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1495 u94 94) u95 95),Z3456,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2019,Z3848,Z2019,Z2019⟩⟩,⟨⟨(R u15 Z320 15),(R u34 (R u18 Z2560 18) 34),Z4043,(R u15 Z320 15)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z3016 u121 121),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1766,Z3543,Z1766,Z1766⟩,⟨(R u98 Z2148 98),Z3885,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R u15 Z518 15),(R Z2646 u123 123),Z4081,(R u15 Z518 15)⟩,⟨Z1235,(R Z3200 u61 61),Z1235,Z1235⟩,⟨(R u45 Z1854 45),Z3641,(R u45 Z1854 45),(R u45 Z1854 45)⟩,⟨(R Z2221 u123 123),(R Z3938 u76 76),(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z2748,Z4116,(R u45 (R u15 Z622 15) 45)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z3272 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 Z1924 34),Z3758,(R u34 Z1924 34),(R u34 Z1924 34)⟩,⟨Z2257,Z3985,Z2257,Z2257⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z2379 u78 78) u109 109) u112 112),(R Z4026 u87 87),(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4150,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1526 u32 32),Z3463,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2064,Z3861,Z2064,Z2064⟩⟩,⟨⟨(R u65 Z434 65),(R u98 (R u82 Z2586 82) 98),Z4048,(R u65 Z434 65)⟩,⟨Z1027,(R Z3093 u59 59),Z1027,Z1027⟩,⟨Z1780,Z3589,Z1780,Z1780⟩,⟨(R u98 Z2158 98),(R Z3921 u76 76),(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩,⟨⟨(R u15 Z525 15),Z2656,Z4093,(R u15 Z525 15)⟩,⟨Z1264,(R (R Z3227 u94 94) u128 128),Z1264,Z1264⟩,⟨(R u45 Z1867 45),Z3665,(R u45 Z1867 45),(R u45 Z1867 45)⟩,⟨Z2228,(R Z3945 u78 78),Z2228,Z2228⟩⟩,⟨⟨(R u15 Z632 15),Z2762,(R Z4120 u120 120),(R u15 Z632 15)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3321,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z1958,Z3764,Z1958,Z1958⟩,⟨(R u45 Z2285 45),Z3996,(R u45 Z2285 45),(R u45 Z2285 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2329,Z4007,(R u65 Z26 65)⟩,⟨(R Z695 u16 16),(R (R Z2802 u86 86) u120 120),(R Z4135 u112 112),(R Z695 u16 16)⟩,⟨Z1414,Z3333,Z1414,Z1414⟩,⟨(R Z2005 u104 104),Z3816,(R Z2005 u104 104),(R Z2005 u104 104)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z2459 u16 16) u47 47),(R Z4033 u87 87),(R u1 Z212 1)⟩,⟨Z917,(R u57 Z2966 57),Z4157,Z917⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3489,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R (R (R Z2116 u97 97) u109 109) u121 121),Z3875,(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R (R Z2116 u97 97) u109 109) u121 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2620 u55 55) u59 59),(R Z4056 u112 112),(R u65 Z450 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R Z1795 u97 97),Z3598,(R Z1795 u97 97),(R Z1795 u97 97)⟩,⟨(R (R Z2196 u47 47) u59 59),(R Z3929 u76 76),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨Z558,Z2700,(R Z4105 u112 112),Z558⟩,⟨(R Z1286 u121 121),(R u127 Z3260 127),(R Z1286 u121 121),(R Z1286 u121 121)⟩,⟨(R (R Z1903 u97 97) u109 109),Z3691,(R (R Z1903 u97 97) u109 109),(R (R Z1903 u97 97) u109 109)⟩,⟨Z2236,(R Z3956 u78 78),Z2236,Z2236⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u45 Z2333 45),Z4014,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u127 Z2849 127),(R Z4140 u112 112),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3341,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2009 u71 71) u104 104),Z3830,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z2539 u97 97) u121 121),Z4039,(R u15 Z315 15)⟩,⟨Z936,Z3007,(R Z4163 u120 120),Z936⟩,⟨(R u98 Z1742 98),Z3538,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨(R u34 Z2134 34),Z3882,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨Z512,(R Z2641 u123 123),Z4063,Z512⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R Z3175 u109 109) u121 121),(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R (R Z1153 u24 24) u31 31) u55 55)⟩,⟨(R u98 Z1827 98),Z3633,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2214,(R Z3934 u76 76),Z2214,Z2214⟩⟩,⟨⟨(R u15 Z619 15),Z2730,Z4112,(R u15 Z619 15)⟩,⟨(R u18 Z1299 18),(R u63 Z3267 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u34 Z1916 34),Z3735,(R u34 Z1916 34),(R u34 Z1916 34)⟩,⟨Z2242,(R Z3981 u87 87),Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2345,(R Z4022 u87 87),(R u1 Z101 1)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2883 u24 24) u55 55),(R Z4145 u120 120),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1496 u94 94) u95 95),Z3458,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2025,Z3854,Z2025,Z2025⟩⟩,⟨⟨(R u1 Z408 1),(R u34 (R u18 Z2561 18) 34),Z4044,(R u1 Z408 1)⟩,⟨(R u18 Z972 18),Z3071,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1768,Z3575,Z1768,Z1768⟩,⟨(R u98 Z2151 98),Z3886,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u15 Z519 15),Z2647,(R Z4085 u112 112),(R u15 Z519 15)⟩,⟨(R u57 Z1248 57),(R Z3201 u61 61),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1855,Z3644,Z1855,Z1855⟩,⟨(R Z2222 u123 123),(R Z3939 u76 76),(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u45 Z628 45),Z2752,Z4117,(R u45 Z628 45)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3317,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1937 98),Z3759,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨(R (R Z2271 u76 76) u112 112),Z3993,(R (R Z2271 u76 76) u112 112),(R (R Z2271 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u127 Z2425 127),(R Z4028 u87 87),(R u1 Z195 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4152,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3464,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u57 (R u45 Z2070 45) 57),Z3866,(R u57 (R u45 Z2070 45) 57),(R u57 (R u45 Z2070 45) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u82 Z2587 82) 98),Z4049,(R u65 Z443 65)⟩,⟨Z1037,(R Z3094 u59 59),Z1037,Z1037⟩,⟨Z1789,Z3591,Z1789,Z1789⟩,⟨(R u98 Z2160 98),(R Z3923 u76 76),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R u15 Z529 15),Z2664,(R Z4095 u120 120),(R u15 Z529 15)⟩,⟨Z1267,(R (R Z3229 u94 94) u128 128),Z1267,Z1267⟩,⟨(R u45 Z1872 45),Z3670,(R u45 Z1872 45),(R u45 Z1872 45)⟩,⟨Z2229,(R Z3949 u78 78),Z2229,Z2229⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z2767,Z4122,(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3325,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3787,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,⟨(R (R (R u45 Z2297 45) u47 47) u61 61),(R Z3999 u112 112),(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R (R u45 Z2297 45) u47 47) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2485004 ok2485004)
