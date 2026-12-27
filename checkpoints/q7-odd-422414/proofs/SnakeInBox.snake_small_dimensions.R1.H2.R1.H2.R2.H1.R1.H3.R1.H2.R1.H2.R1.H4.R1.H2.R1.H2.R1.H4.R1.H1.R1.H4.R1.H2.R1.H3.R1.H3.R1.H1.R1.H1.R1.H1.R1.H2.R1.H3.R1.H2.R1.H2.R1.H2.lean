import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15705350250) (lf 548883) (lf 548883)) (lf 12685058227) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 14429905047) (lf 68723570860061) (lf 128658297356515) (lf 3539297)) (node (lf 811043) (lf 13490512009) (lf 8389500973) (lf 102264245534736)) (node (lf 3288702989) (lf 114912858284177) (lf 68727329366077) (lf 128654538260526))) (node (node (node (lf 1663147) (lf 138555109113976) (lf 1663147) (lf 1663147)) (lf 100617327796375) (lf 12765570287955625000986) (lf 3473729)) (node (lf 1270064574820999186) (lf 4094107681) (lf 1612345848116297798) (lf 3441003)) (node (lf 56628540137479) (lf 129207314800843) (lf 64329148555315) (lf 102264782405656)) (node (lf 1360113478899417102) (lf 133055538430163) (lf 2064632) (lf 12482797626))) (node (node (lf 13892722831) (lf 94300641405253634983526424) (lf 8389369933) (lf 3293515)) (node (lf 103914386186389) (lf 1745101) (lf 66527500755017) (lf 3424627)) (node (lf 7046897705) (lf 14832771277) (lf 68727597867123) (lf 10469531676)) (node (lf 401453) (lf 16443482325) (lf 3211535) (lf 15435874371))) (node (node (lf 5570224147) (lf 1414163272302936090) (lf 6376087631) (lf 3490135)) (node (lf 1318945) (lf 127007486189767) (lf 1630362445917274154) (lf 3391869)) (node (lf 10994736881380184383522) (lf 936862535504150670) (lf 9298276040562678857908) (lf 14362001443)) (node (lf 92487031319405306755432466) (lf 118761685926086) (lf 3326247) (lf 15369683030)))) (node (node (node (node (lf 4764852231) (lf 16644874360) (lf 4764852231) (lf 4764852231)) (lf 12416622741) (lf 119311441666201) (lf 3326265)) (node (lf 48932092846101) (lf 8389107757) (lf 827491) (lf 3342691)) (node (lf 1876137) (lf 15638012041) (lf 130307900154029) (lf 119856431841296)) (node (lf 12684992683) (lf 63228026200147) (lf 1711436585662906428) (lf 102266795671606))) (node (node (lf 11611021453) (lf 100617260679318) (lf 120960977617098) (lf 3178821)) (node (lf 12550643867) (lf 175925887434784) (lf 128108608643271) (lf 3178861)) (node (lf 100617059377319) (lf 1679437) (lf 1666395641519816754) (lf 119856968712216)) (node (lf 96768768688294) (lf 6241820755) (lf 3260675) (lf 12483076154))) (node (node (lf 13892968591) (lf 136901614297241) (lf 139103053766869) (lf 3408207)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 136904835915977) (lf 3309941)) (node (lf 15637749927) (lf 15906480269) (lf 68727597867093) (lf 10469810204)) (node (lf 97318524526737) (lf 48934106587207) (lf 3277083) (lf 16912449603))) (node (node (lf 99516339658901) (lf 102816351084699) (lf 6241787937) (lf 3391835)) (node (lf 270365) (lf 126457663258823) (lf 129207851638955) (lf 3359103)) (node (lf 12550774955) (lf 1712209) (lf 66528305946681) (lf 16241279011)) (node (lf 133603213631667) (lf 118211594469526) (lf 3309867) (lf 136353804124246)))) (node (node (node (node (lf 109962438312073) (lf 133056342933606) (lf 109962438312073) (lf 109962438312073)) (lf 31339772796967) (lf 1117012018962530504) (lf 3473723)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 1876195) (lf 3457383)) (node (lf 125356406571176) (lf 58829979639883) (lf 7315529777) (lf 128652524994576)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 16980549821) (lf 119858981978166))) (node (node (lf 43431850270727) (lf 3825655833) (lf 120410617757850) (lf 3293509)) (node (lf 1794203) (lf 614467) (lf 127558852821158) (lf 3375473)) (node (lf 100067236446375) (lf 6241787981) (lf 134706483716275) (lf 128653061865496)) (node (lf 1450033) (lf 5973385237) (lf 3326211) (lf 133053390143546))) (node (node (lf 114910844690577) (lf 1116994424628740264) (lf 139103053766813) (lf 3539279)) (node (lf 10805797007) (lf 56630687948871) (lf 1117020815994978472) (lf 3408249)) (node (lf 15637749897) (lf 43435743043599) (lf 112434676557187076642734132) (lf 133051376877596)) (node (lf 1466419) (lf 12617996333166656897094) (lf 3178789) (lf 15369617486))) (node (node (lf 1237015) (lf 846779546229620890) (lf 1585318752055590944) (lf 3342685)) (node (lf 10805813401) (lf 5973286983) (lf 1062978719843958954) (lf 3473791)) (node (lf 15772016811) (lf 5436465225) (lf 1693419988130136120) (lf 102266258800686)) (node (lf 3825639475) (lf 8120901719) (lf 3440943) (lf 126458467762266)))) (node (node (node (node (lf 1400975) (lf 136355146301546) (lf 1400975) (lf 1400975)) (lf 1396146674501730326) (lf 1794139) (lf 3350935)) (node (lf 1269787) (lf 139100905906333) (lf 1892455) (lf 3309929)) (node (lf 56628540153895) (lf 120410416455883) (lf 202317387923504) (lf 85772107743256)) (node (lf 26941189349391) (lf 133605361361107) (lf 139104664395965) (lf 128655075131446))) (node (node (lf 1187983) (lf 8120639541) (lf 8389369947) (lf 3293511)) (node (lf 33537319477275) (lf 696393) (lf 1908841) (lf 3506545)) (node (lf 3288670247) (lf 100344827939109294114947084) (lf 134156727894194) (lf 10469269532)) (node (lf 3288719377) (lf 16443416787) (lf 3514795) (lf 14362001475))) (node (node (lf 7674638256168252833928) (lf 33539064422427) (lf 778331) (lf 3359063)) (node (lf 10738679958) (lf 98530627489893313900199942) (lf 59930564976683) (lf 3506553)) (node (lf 58827831877675) (lf 12322848423038629232654) (lf 139104664576213) (lf 12214255651)) (node (lf 32439284424723) (lf 119311441748167) (lf 3309861) (lf 136353267253326))) (node (node (lf 10256777027746147745798) (lf 4094124077) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 88521156264080) (lf 7047159881) (lf 7315742797) (lf 85771570872336)) (node (lf 3288703019) (lf 663629) (lf 16711884985) (lf 119858445107246)) (node (lf 3825639445) (lf 5973385241) (lf 3277107) (lf 138553095848026))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16241279077) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12148170901) (lf 136903762043093) (lf 3506487)) (node (lf 117659959230615) (lf 4094074909) (lf 133056343867619) (lf 3162467)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 110016824868412175078228012) (lf 9664225296)) (node (lf 7315267629) (lf 114912656949392) (lf 68726792364093) (lf 133052584837166))) (node (node (lf 909820593553129612) (lf 101167352135846) (lf 12765570287955624935450) (lf 3506497)) (node (lf 1286299) (lf 4094042145) (lf 1612345848116297766) (lf 3457387)) (node (lf 88858040197222780681601030) (lf 14698537163) (lf 64329148424243) (lf 10201096216)) (node (lf 1360113478899384334) (lf 133055538446547) (lf 3162371) (lf 113262180548666))) (node (node (lf 113811198713999) (lf 136901614297269) (lf 6241755165) (lf 3342667)) (node (lf 121506840682637) (lf 1876173) (lf 8121032777) (lf 3539315)) (node (lf 11879653543) (lf 15906513101) (lf 66528306159701) (lf 113260167282716)) (node (lf 3288670225) (lf 16443416725) (lf 3457297) (lf 15704342595))) (node (node (lf 5570256915) (lf 1414162721943142426) (lf 6376054863) (lf 3539287)) (node (lf 2214830105) (lf 127008023060679) (lf 1630361895557480490) (lf 3416479)) (node (lf 102816082665643) (lf 114363102478478) (lf 2039929) (lf 1876003)) (node (lf 102816619602099) (lf 118761685926038) (lf 3162411) (lf 126458199326806)))) (node (node (node (node (lf 2617434119) (lf 16912449637) (lf 2617434119) (lf 2617434119)) (lf 16443187381) (lf 136903762043033) (lf 3359035)) (node (lf 101715631349911) (lf 8389107741) (lf 860261) (lf 3359079)) (node (lf 1482925) (lf 1663051) (lf 1135037413527748780) (lf 9664503824)) (node (lf 15906218155) (lf 63228026216531) (lf 1711436585126035516) (lf 12214362166))) (node (node (lf 11611119757) (lf 1515577) (lf 990912328639266970) (lf 3195205)) (node (lf 14698127515) (lf 175925887369248) (lf 128108608643239) (lf 3244397)) (node (lf 127005338443943) (lf 5436448843) (lf 1666395641519685682) (lf 10201374744)) (node (lf 96768768688270) (lf 7852433491) (lf 3285391) (lf 15369453626))) (node (node (lf 13892968591) (lf 136901614280857) (lf 121510733455517) (lf 3440975)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 136904835915945) (lf 3342709)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 68727597867061) (lf 15369207836)) (node (lf 97318524493969) (lf 48934106587159) (lf 3326235) (lf 117661569302606))) (node (node (lf 117108525703317) (lf 103366643826858) (lf 5973352481) (lf 3440987)) (node (lf 2214797329) (lf 126458200129735) (lf 129758144512202) (lf 3383707)) (node (lf 129205167038635) (lf 5436465229) (lf 66527500640313) (lf 16643981347)) (node (lf 102266796671155) (lf 1777753) (lf 3326251) (lf 138552827412566)))) (node (node (node (node (lf 1400973) (lf 136354877866086) (lf 1400973) (lf 1400973)) (lf 30239992635415) (lf 977398781112287384) (lf 3506491)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 1908965) (lf 3506535)) (node (lf 1368103) (lf 12175256455500821782594) (lf 7047094321) (lf 133050571571216)) (node (lf 15906218125) (lf 102158438020455122562727954) (lf 16980484317) (lf 12214640694))) (node (node (lf 43433863553039) (lf 8120639543) (lf 1810525) (lf 3342661)) (node (lf 14698373275) (lf 680003) (lf 1044962122311188646) (lf 3441009)) (node (lf 126455515512999) (lf 7315529805) (lf 134706483585203) (lf 133051108442136)) (node (lf 3288719405) (lf 7852499029) (lf 3350935) (lf 136351925076026))) (node (node (lf 6493974569610265067656) (lf 1531963) (lf 1135028616763703500) (lf 3162451)) (node (lf 10805764239) (lf 47834057990151) (lf 1925227) (lf 3424633)) (node (lf 1400875) (lf 12322848423588720623686) (lf 139104933028083) (lf 136349911810076)) (node (lf 32439284441139) (lf 12617996333166656897046) (lf 3195173) (lf 126457662455886))) (node (node (lf 47832447000599) (lf 102816283967642) (lf 1585318751787155488) (lf 3318163)) (node (lf 10805813393) (lf 7047028807) (lf 129207784521898) (lf 3506559)) (node (lf 15772115115) (lf 663631) (lf 1693419987324829752) (lf 11677491246)) (node (lf 4094074931) (lf 5973401625) (lf 3457327) (lf 128657491050586)))) (node (node (node (node (lf 1663119) (lf 138554169589866) (lf 1663119) (lf 1663119)) (lf 1396146124410372118) (lf 51133398278219) (lf 3375425)) (node (lf 50031738724379) (lf 1135011022429913260) (lf 57731273482311) (lf 3342697)) (node (lf 30239724199943) (lf 129206509478091) (lf 202317119488048) (lf 10200834072)) (node (lf 26941189316623) (lf 133605361377491) (lf 1139544861982818492) (lf 133053121708086))) (node (node (lf 11745239183) (lf 3825541145) (lf 6241869853) (lf 3342663)) (node (lf 33537319477261) (lf 11953940565911115726914) (lf 8121032807) (lf 3539313)) (node (lf 3825541159) (lf 14027432139) (lf 134156727763122) (lf 95667980976156)) (node (lf 401455) (lf 14295916693) (lf 3547567) (lf 14630469699))) (node (node (lf 5570207763) (lf 32439015923739) (lf 778327) (lf 3408215)) (node (lf 10738679950) (lf 98531217785703672605851654) (lf 58830516477995) (lf 3187075)) (node (lf 58827831894059) (lf 114912858300615) (lf 139104664576181) (lf 12482723875)) (node (lf 63225878470707) (lf 119311441748119) (lf 3326245) (lf 138552290541646))) (node (node (lf 12282175639) (lf 4094124061) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 319523) (lf 14027399367) (lf 7315742765) (lf 9663963152)) (node (lf 4094009387) (lf 663625) (lf 1121530463204868280) (lf 11677769774)) (node (lf 7852204085) (lf 8120901705) (lf 3359031) (lf 15435874405))))) (node (node (node (node (node (lf 1543626759) (lf 16242221170) (lf 1543626759) (lf 1543626759)) (lf 16443154611) (lf 119311441764505) (lf 3522871)) (node (lf 31338296188951) (lf 8389107765) (lf 133056612303075) (lf 3260771)) (node (lf 1417385) (lf 15638077641) (lf 139104127639757) (lf 113259361976336)) (node (lf 7315365933) (lf 1728595) (lf 1711436585663037532) (lf 136351119769646))) (node (node (lf 1155085) (lf 101167352135830) (lf 12765570287405265141786) (lf 3522881)) (node (lf 12550643867) (lf 3825606689) (lf 1612345848116068390) (lf 3506539)) (node (lf 88859811084653856798556166) (lf 15772278987) (lf 63228563054643) (lf 113259898847256)) (node (lf 1360112928808026126) (lf 1744981) (lf 3187075) (lf 117660227125306))) (node (node (lf 1433743) (lf 101717107875993) (lf 8389369885) (lf 3375437)) (node (lf 121508719763613) (lf 125358554317000) (lf 8121032745) (lf 3178869)) (node (lf 12416524455) (lf 15906611405) (lf 66528306159669) (lf 117658213859356)) (node (lf 401449) (lf 9003002018649834406036) (lf 3277077) (lf 16241279043))) (node (node (lf 5570453523) (lf 103916399648939) (lf 6241853521) (lf 3211609)) (node (lf 2214830105) (lf 127008023109831) (lf 130307900334283) (lf 3441021)) (node (lf 11745468587) (lf 114363102445710) (lf 66528306077785) (lf 15435874339)) (node (lf 133602945179827) (lf 972895731106496662) (lf 3195179) (lf 128657222615126)))) (node (node (node (node (lf 4764917767) (lf 16913309820) (lf 4764917767) (lf 4764917767)) (lf 16443220149) (lf 136903762026649) (lf 3391803)) (node (lf 119307817394327) (lf 95509714816837451367415836) (lf 893029) (lf 3408231)) (node (lf 1876141) (lf 50033081294923) (lf 7315726417) (lf 15369109520)) (node (lf 12685025453) (lf 50033618214931) (lf 16980549869) (lf 113261912113206))) (node (node (lf 918828892453732493) (lf 3825655861) (lf 120960977617050) (lf 3227973)) (node (lf 120409073885339) (lf 175925618933792) (lf 127008828350631) (lf 3342701)) (node (lf 127005875314855) (lf 6241755211) (lf 1666395090623021106) (lf 15369175064)) (node (lf 96768768655502) (lf 6241853525) (lf 3293443) (lf 126456320278586))) (node (node (lf 44532435656719) (lf 136901614182553) (lf 139103053766861) (lf 3457359)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 128108608430249) (lf 3252619)) (node (lf 15637815465) (lf 1695823) (lf 112434528969722038816768052) (lf 126454307012636)) (node (lf 97318457409704) (lf 48934106488855) (lf 3490077) (lf 119860592590926))) (node (node (lf 116560313385109) (lf 103366643826842) (lf 1585318752055656528) (lf 3490139)) (node (lf 270361) (lf 1646665) (lf 129758144512170) (lf 3408255)) (node (lf 12550791339) (lf 5436465229) (lf 1693419988130267224) (lf 16912449571)) (node (lf 133053122248883) (lf 5973401685) (lf 3359023) (lf 14630559834)))) (node (node (node (node (lf 1663117) (lf 138553901154406) (lf 1663117) (lf 1663117)) (lf 1396146674501828646) (lf 1117012018962432152) (lf 3522875)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 1941733) (lf 3539303)) (node (lf 30239724216359) (lf 12175328513094859710530) (lf 202317388120144) (lf 136349106503696)) (node (lf 1433647) (lf 120410953392339) (lf 16980484285) (lf 15369420854))) (node (node (lf 43433863536647) (lf 66524279136281) (lf 6241869909) (lf 3162439)) (node (lf 14698373275) (lf 811075) (lf 127558852591782) (lf 3457393)) (node (lf 126456052383911) (lf 5436448781) (lf 133605898215603) (lf 136349643374616)) (node (lf 3288719401) (lf 14564368595) (lf 3449251) (lf 138550948364346))) (node (node (lf 7674638247921714299016) (lf 33539064487979) (lf 1135028616763637916) (lf 3277139)) (node (lf 10403111055) (lf 56630151012359) (lf 59930565173323) (lf 3449251)) (node (lf 32438747504683) (lf 12322848423588720623630) (lf 136905641320661) (lf 138548935098396)) (node (lf 63225610018867) (lf 12617996333166656798742) (lf 3227941) (lf 128656685744206))) (node (node (lf 47832446984211) (lf 1548349) (lf 1859683) (lf 3375457)) (node (lf 10805780625) (lf 5973352521) (lf 1941613) (lf 3539327)) (node (lf 1053944579064430763) (lf 5436465169) (lf 16712114409) (lf 113261375242286)) (node (lf 7852171315) (lf 66526426882073) (lf 3506479) (lf 133055537627226)))) (node (node (node (node (lf 1400987) (lf 136355683172466) (lf 1400987) (lf 1400987)) (lf 101717107957927) (lf 50033349713947) (lf 3408193)) (node (lf 50031738707987) (lf 1135011022027194524) (lf 57731273482279) (lf 3359083)) (node (lf 56628540203047) (lf 13893214411) (lf 1990771) (lf 95667712540696)) (node (lf 25841409253391) (lf 119861130461395) (lf 3129438) (lf 136351656640566))) (node (node (lf 13892722831) (lf 8120639529) (lf 8389369941) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 7047274569) (lf 3359091)) (node (lf 3825606697) (lf 14832738507) (lf 133605831098546) (lf 100066027552796)) (node (lf 3288719377) (lf 14832836821) (lf 3383707) (lf 827459))) (node (node (lf 1812127763) (lf 1414163272303001642) (lf 778319) (lf 3424599)) (node (lf 10738647182) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 3219847)) (node (lf 10994520702001000833058) (lf 113813078204559) (lf 9150688575524852891828) (lf 548899)) (node (lf 63225610002451) (lf 119311441649815) (lf 3162407) (lf 119861129461846))) (node (node (lf 14429659287) (lf 8389107771) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 352291) (lf 14564270279) (lf 68726792478765) (lf 95667175669776)) (node (lf 7315234859) (lf 663569) (lf 2072701) (lf 15369355310)) (node (lf 7852236853) (lf 5973286937) (lf 3408183) (lf 15436914790))))) (node (node (node (node (node (lf 2617368583) (lf 16643981413) (lf 2617368583) (lf 2617368583)) (lf 12685090997) (lf 136903762043081) (lf 3211577)) (node (lf 48930482233367) (lf 4094009373) (lf 1876069) (lf 3309923)) (node (lf 1482921) (lf 15638143177) (lf 139104127639725) (lf 117657408552976)) (node (lf 11879686315) (lf 50033618231379) (lf 1711436585663037500) (lf 138550143057966))) (node (node (lf 10537279629) (lf 101167352037526) (lf 121510733439179) (lf 3547567)) (node (lf 14698127515) (lf 175925887434800) (lf 1612345298024710182) (lf 3539307)) (node (lf 88859811120682653817520134) (lf 15772377291) (lf 1666395641519816786) (lf 117657945423896)) (node (lf 792729753094504590) (lf 5973385299) (lf 3195139) (lf 119859250413626))) (node (node (lf 1695887) (lf 136901614297257) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 8117288054694580748428) (lf 1630279) (lf 108807751456828358694338600) (lf 3277173)) (node (lf 11342766217) (lf 14832738445) (lf 68727329415221) (lf 119857237147676)) (node (lf 401425) (lf 1761367) (lf 3162391) (lf 16643981379))) (node (node (lf 10182981059645284720658) (lf 103916399583387) (lf 6241853473) (lf 3359067)) (node (lf 2214830097) (lf 117661570236615) (lf 130307900334251) (lf 3506557)) (node (lf 129204361732267) (lf 113813011087502) (lf 66528306077753) (lf 15704342563)) (node (lf 133603213615283) (lf 118761685827734) (lf 3244331) (lf 133055269191766)))) (node (node (node (node (lf 4765048839) (lf 128658296356966) (lf 4765048839) (lf 4765048839)) (lf 1499191) (lf 136903761928345) (lf 3440955)) (node (lf 101715094462601) (lf 139100906021045) (lf 958565) (lf 3424615)) (node (lf 1876149) (lf 58829174317131) (lf 7315726385) (lf 126453501706256)) (node (lf 15906250925) (lf 63227757748243) (lf 16980549853) (lf 117659958689846))) (node (node (lf 1171471) (lf 3825655849) (lf 120960977551514) (lf 3260741)) (node (lf 1532059) (lf 581699) (lf 127558852821190) (lf 3285391)) (node (lf 127005875364007) (lf 7315497035) (lf 134706483716307) (lf 126454038577176)) (node (lf 96218677297294) (lf 7852466261) (lf 3318163) (lf 128655343566906))) (node (node (lf 82209907429036952849072140) (lf 833265998702641304) (lf 121510733389981) (lf 3490127)) (node (lf 10805797015) (lf 56629748359175) (lf 1049465172316979368) (lf 3375481)) (node (lf 15637881001) (lf 44535523139655) (lf 112434676543674628493180980) (lf 128653330300956)) (node (lf 97318323159184) (lf 47834326425623) (lf 3522845) (lf 13825253454))) (node (node (lf 116560313417877) (lf 103366643761306) (lf 1585318752055656480) (lf 3244381)) (node (lf 270353) (lf 5436416071) (lf 129758144315562) (lf 3441023)) (node (lf 129205167055019) (lf 5436465225) (lf 1693419988130267192) (lf 100067235512366)) (node (lf 133053390684339) (lf 5973401673) (lf 3408175) (lf 15369715802)))) (node (node (node (node (lf 1269903) (lf 133056611369066) (lf 1269903) (lf 1269903)) (lf 1396146674501828630) (lf 1117012018828214424) (lf 3277117)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 2007269) (lf 3211625)) (node (lf 56628003282983) (lf 12175328519691929477186) (lf 202317388120112) (lf 138548129792016)) (node (lf 26941189349415) (lf 133605092925651) (lf 16980353213) (lf 126456051843126))) (node (node (lf 1216014781417381894) (lf 3825639449) (lf 6241869901) (lf 3211591)) (node (lf 1286173) (lf 630857) (lf 127008761233574) (lf 3482023)) (node (lf 1384489) (lf 7315628109) (lf 134156727894226) (lf 138548666662936)) (node (lf 3288719401) (lf 14832804051) (lf 3482023) (lf 13825065027))) (node (node (lf 7674638256168252850312) (lf 33539064487963) (lf 1135028616360984732) (lf 3342675)) (node (lf 87971266216078) (lf 56630687883271) (lf 59930565173291) (lf 3473785)) (node (lf 58827026571307) (lf 12322848423588720590862) (lf 136905641320629) (lf 11677319203)) (node (lf 63225878454323) (lf 12617996332616565440534) (lf 3260709) (lf 133054732320846))) (node (node (lf 47832446984199) (lf 4094124085) (lf 63229100089443) (lf 3408225)) (node (lf 88521223381137) (lf 7047094345) (lf 8389501035) (lf 83572547584016)) (node (lf 1417261) (lf 5436465169) (lf 16712114361) (lf 117659421818926)) (node (lf 4094107701) (lf 8120901717) (lf 3522863) (lf 136354072559706)))) (node (node (node (node (lf 1663131) (lf 138554706460786) (lf 1663131) (lf 1663131)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3440961)) (node (lf 1270046982634954770) (lf 4094107697) (lf 56631493189671) (lf 3391851)) (node (lf 56628003266567) (lf 129207314784459) (lf 64329148555347) (lf 100065759117336)) (node (lf 1360113478899417126) (lf 133055269994707) (lf 2072825) (lf 138550679928886))) (node (node (lf 11745239183) (lf 8120639513) (lf 6241820701) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 7047274537) (lf 3391859)) (node (lf 7046832169) (lf 15906480331) (lf 2007157) (lf 102265050841116)) (node (lf 3288702993) (lf 16443449557) (lf 3162383) (lf 1876035))) (node (node (lf 3422740499) (lf 1414163272303001626) (lf 6376087639) (lf 3473751)) (node (lf 10335993998) (lf 118211393167559) (lf 1630362445917470762) (lf 3375485)) (node (lf 10994736874783114616866) (lf 114363102478534) (lf 9298262528114529304756) (lf 13825064995)) (node (lf 63225878437907) (lf 118211661586583) (lf 3309863) (lf 14362124374))) (node (node (lf 118209782161559) (lf 68723570860085) (lf 133606435250403) (lf 3514795)) (node (lf 417827) (lf 15638012103) (lf 8389501005) (lf 100065222246416)) (node (lf 4094042157) (lf 114912858316945) (lf 68727329366109) (lf 126455514972206)) (node (lf 12416622771) (lf 8120901657) (lf 3424567) (lf 15704342629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140a411c39b07c1 0x6ec37e4825891a 0x60c2814827838e 0xd4a414c5150a36) (w 0x20b61b9882b88ba 0x20a628a848d1051 0x20be15782b50941 0x20c607d81010945)) (q (w 0xc6c419c3030589 0xd8a41ac36706ca 0x1c5241bc36705f6 0x209c28d4839838e) (w 0x20f6375868a9077 0x14bc41fc07d07c5 0xb7c162831b09d6 0xfac2c684970ab2))) (q (q (w 0x32c1bf80f89083 0x4c036836301b6 0x1cba421c019003a 0x1bac30d484587fe) (w 0x21261bf8362908f 0x16ec312484b8086 0x204a426c2ad0c4b 0x21044214845908a)) (q (w 0xb7c162831b09de 0x16442c7858d092e 0x1b4a420c55b0ab2 0x214630f884f8daa) (w 0x214e36986d50d65 0x14bc42ac32509d5 0xfac42083e110af 0xc0c20b48418b1a)))) (q (q (q (w 0x13ac1af852f07c2 0x21662ac858d0b3e 0x13ba42dc47f095d 0x20d4162831b0032) (w 0xb1241ac3e10812 0x215c41a44098812 0x20d62ac858d092e 0x19e242bc6eb0bd9)) (q (w 0x217623986d30daa 0x167242fc4bb0ad9 0x1ba42ce46f38de6 0x218e36788618b7a) (w 0x2162432c6eb0d9d 0x19d241ac835064a 0x1bac37448598dd6 0x11cc433c59d0cea))) (q (q (w 0x21ae3fb845910d3 0x1284436c83d0d9d 0x182a437c4bb10be 0x21c633a860b8dd6) (w 0x116413d847304c2 0x21ae437886a90e7 0x1fc43d688730e99 0x384078809910d6)) (q (w 0xda403e80dd01be 0x1c3a435c59f06c6 0x64435487386fa 0x21ae0a982e5058e) (w 0x40c31886730bb1 0x15c243bc2bb10eb 0x21ac421487990c6 0x11d427785910a7e))))) (q (q (q (q (w 0x163c214858d09d6 0x125c16f82c50636 0x21ae2db86909087 0x5cc421487b894e) (w 0xb7c162831b09de 0x892421c58d092e 0x14bc421487d828a 0xb7c162831b09d6)) (q (w 0x163424b8841106a 0x217a41ac55b0ab2 0x211c2f6484190c6 0x219643285fa9087) (w 0x89242ac58d10a9 0xffc115872700f6 0x218c25d885f0ade 0x2206190842890ff))) (q (q (w 0x220e11988630add 0x1164441887f0f1d 0x1f8c25d88810fba 0x215423f852f0a62) (w 0x167c29f88350fd2 0x11409948358b1e 0x51425282c706ce 0x126411482250226)) (q (w 0x215634580810976 0x15bc43fc22b0449 0x21542de86cf0102 0xc1426848558976) (w 0x12dc257835f025a 0x125c42a880f05ca 0x21562cf88190a7e 0xc14442c14909a1)))) (q (q (q (w 0xb9425b84af06be 0x220c3cc48878b3e 0x206425d853f10aa 0x1f94443880f0b3e) (w 0x215641a8459092e 0xc0c441c07d082d 0xf841f4888986be 0x1cc403f87989117)) (q (w 0xfac1ff823307c6 0x223625d885f0ade 0xd8c447c0410e21 0x1aa4414836906fa) (w 0x128423e86830b4a 0x16f42da868b0d66 0xca444686cf0da6 0x222c16382df058a))) (q (q (w 0x147429f88550a66 0x1f0c3b385590afa 0x167c40c84bb0ffe 0x125c3f28887101e) (w 0xe6c2144829906a 0x163c41487f310ab 0x20ca414c8350fca 0x222e1b288878676)) (q (w 0xb12446c3e10036 0x224e16f8891863a 0x1f942ac8497111a 0x1ac244ac829106a) (w 0x226637488978dd6 0x226e25d859d0a36 0x1c4425781c7101e 0xd941b48381060a)))))) (q (q (q (q (q (w 0x224c18e82c50036 0x22541cd87f308b2 0x20642ac84971052 0x20a641a87e50b3e) (w 0x2222449c01b06c9 0xb941f083e9111a 0x1f9441484810a5e 0x15642cf8497106a)) (q (w 0x4bc0d187809053 0x12e43cc84b50226 0x15c42b6880f0466 0x16d42f686d310be) (w 0x11cc33a86790b7a 0xb122f6c0ef038e 0x1c4441ac37f0702 0xd7c01783690bda))) (q (q (w 0x17b629f849706ce 0x176408881770205 0x18c411385af025a 0x8e426182bb0f32) (w 0x203c0a0822b0466 0x15c42b6838700e2 0x1b4c1e883d510be 0x19e42de85b50cb2)) (q (w 0x1c4407784730cea 0xbec162832906fe 0x1d9c29f849706d2 0x116c1f887ff0f86) (w 0xd2c16245af858e 0x13c407802505c2 0x16dc36985c310be 0x11cc33c867b0b6a)))) (q (q (q (w 0x14fc24b80ef038e 0xbc22d83f1111e 0x941be888e804b 0x1fcc2f685af06c6) (w 0x15642c7858d0852 0x167c40c83f10ab6 0x2242012c82908b6 0x217c027c80f05c2)) (q (w 0x14fc24b86cf0697 0x11f4437804e8b5f 0xaec31485a50d06 0x14fc24b837b06f2) (w 0x1ffc3e187670a3a 0x1b4c1a5404f858e 0x13c23986790b6a 0x16f432c83d1070e))) (q (q (w 0x156429f84970b5e 0x116c2cf881907e2 0x13e16380251052 0x3841a5c01f01b5) (w 0xd7419187f3009e 0x3bc434404f804a 0xb141b483810e22 0x125c00d831d06ca)) (q (w 0xfc42ac8025009e 0x20a422d859f1032 0x13e058842e804b 0x941ce835d8646) (w 0x20a41e385590b1e 0xd9c41b82ea804b 0x13ac00c847f0b1f 0x1aaa2d7c32509de))))) (q (q (q (q (w 0x140c2ea85c38d9a 0x170c31645ed8206 0x67a281c2bb0a06 0xda443445c3823a) (w 0xf1c2d780249113 0xab2012c58d1052 0x16ec37a458d8376 0xb1c1b345af8b3a)) (q (w 0x116422d87dc9053 0x222e4458366911b 0xc8c1b38017085d 0x12d40a78222911f) (w 0x12ec41d4891825a 0x22560ad81a09077 0x11cc44ec56b0a35 0x186c33a86b1055a))) (q (q (w 0x1f7417287f0913f 0x228e04080de9143 0xa9a452c2330429 0x82c2b048a784fa) (w 0x152c13f85868417 0x6dc26285169153 0xbec18183e6836f 0x145444b868a9157)) (q (w 0x22be0ff81ea915b 0x221a458c60b0c35 0x4bc2584887876a 0x1b8437186769167) (w 0x22de03e80dc916b 0x1ddc45cc07d01b1 0x1ec03e878e9177 0x12c06d48bd81b2)))) (q (q (q (w 0x2306022876e917f 0x188c461c67f0cf9 0x1932463c471118b 0x19fc32748c98d6e) (w 0x17fa2fac5f50c9f 0x1bac33345b58b6a 0x184a465c6750bff 0x1b8c30648cd8b72)) (q (w 0x2336466866c919f 0x175a468c8c70555 0x19c08185c50d5e 0xaec2d9863280cf) (w 0xb941af45c58bb6 0x2356377859c91a7 0x10ba2d7c5af0c09 0x102246bc44d0632))) (q (q (w 0x12c3e64409880a 0x11c3e648d98ef2 0x23762db85f291b7 0x1fba46fc6210346) (w 0x1bac2fd48e188b2 0x864472c61b11c7 0x16e62dc860291cf 0x1962474c6d50cb9)) (q (w 0x23b636788eb8dd6 0x17cc477c6b70de1 0x23c60d185f38b3a 0x1fa22fbc5bb0bed) (w 0x8a2479c78f0466 0x113416248f5825e 0x1e3c1f8879c91ef 0x23ee475867491f3))))))) (q (q (q (q (q (q (w 0x89247ec6e30dc1 0x11c06d48ff8492 0x6aa481c0af1203 0x16ac2fc49058096) (w 0x4420f0c5d703c2 0x18a415d45ab8fc2 0x241e40681108bf3 0x16ce08185b30bb5)) (q (w 0x176e15d81f910e9 0x36a43ac323085d 0x125c29c4909808a 0xd9a486c4911217) (w 0x9aa487c43107be 0x9ca488c26d003a 0x231415549138032 0x245e05980de922b))) (q (q (w 0x246602380450ee9 0x2bc48dc04501bd 0x247e02580de923b 0x11c2490c47f09d9) (w 0x1bac323492388b6 0x19a2493c675124b 0xc8c21449298dc6 0x24b609781ae9257)) (q (w 0xd8c175892f8042 0x1fc2498c04906ca 0x1d52499c8110716 0x1ba249ac27d04f6) (w 0x211e2ce82ab108e 0x9ec3a649378516 0x9ec3d849398f5a 0xa2c3c3493b8ea2)))) (q (q (q (w 0xa2c40d493d8e76 0x12ec252493f8e9e 0x124424b85369283 0x25160b681aa9287) (w 0x16dc35a49478092 0x1ddc1f887849293 0x12541a1850a9297 0xafc1608382929b)) (q (w 0x25462a08570929f 0xab234ec6eb0d39 0x237c15649538372 0xe1421848df8372) (w 0x1b0636a86c092ab 0x36235ec6eb0d79 0x256603e895781e2 0x946082810b04a1))) (q (q (w 0x1c22361c5bb0d85 0x2364020811d11be 0xbc22e84590f9a 0x1e4408e87f091b3) (w 0x256e0e8826a91bf 0x9b24aec6cf0ae5 0x1b424afc1ff040e 0x186c154496191fa)) (q (w 0x2596458825e92c7 0x1b6c2d149678552 0x40c00185d112d3 0x1c024b6c15712d7) (w 0x15c24b7c7a30082 0x1b8c35f497187fe 0x219643282148d7f 0x20624b9c15b0349))))) (q (q (q (q (w 0x168c00149758466 0x233c34645a38b4a 0x183437185ee8b4b 0x1a361db84568bdf) (w 0x25de11882330e69 0x1e12458c8b104c1 0x1dba4bcc7b302b6 0x11743eb497b8466)) (q (w 0x25fe22e878c92fb 0x1f6a4c0c45d0fb1 0x11743e6498388ba 0x47410c498588b2) (w 0x26260ed8262930f 0x18524c5c11d0349 0x15042c445bb8b76 0x25c611a8970931b))) (q (q (w 0x120a4c7c11d094d 0x16dc30044838922 0x7400f84f29323 0x265600d84f29327) (w 0x116c3e549978032 0x266e11982ac9333 0x15ca4aec4bb12b9 0x225c323499d8976)) (q (w 0x16de2db8620912f 0x259a4cfc153035d 0x16dc35a496784f6 0x268601781a08b6f) (w 0x36a4d1c1db0a59 0x112447b49a58032 0x10c24d3c42911ef 0x11744cc49a98162)))) (q (q (q (w 0x26ae47282169333 0xb7c47b49ad8552 0x1a8e35b86a2935f 0x6340d549b18c22) (w 0x50c0d549b38312 0x26464c88690936b 0x56c25385a51311 0x97a2d2c477023a)) (q (w 0x56c270498983b6 0x1a7e371869e936f 0x26c613089b109bd 0x25fa4dcc5bb04b9) (w 0x11743d149bb808e 0xd3422c88da937b 0x11643d348db930a 0x270622c87f0937f))) (q (q (w 0x1f4a4e1c4590fe5 0x8cc4c049c588ba 0x194e36d8652938f 0x1b6c31e49c98c52) (w 0xaec18986290c7b 0x273627b858a9397 0xba24e7c8eb0d61 0x27461f483e305fa)) (q (w 0x10c24e9c2df07cd 0x13dc28c49d58736 0x276636a868e93af 0xd9a43ec87d0265) (w 0x7406d49db85ca 0xef416249dd8356 0x2786025836293bf 0x11dc30286c30a59)))))) (q (q (q (q (q (w 0xcf421646c38436 0x279608581ce93c7 0xb12443c88707cd 0x1b8c32d49e7876e) (w 0x27ae47186b093d3 0xd9a4f6c171035d 0x51409949ef8096 0x21f643e822893e3)) (q (w 0x27ce2de86df0b15 0xaec00189690c51 0x74c0ec896a8c53 0x27d601c80da92d3) (w 0x8a24fbc4750a71 0x7a413949f983d2 0x1dd4231877693f7 0x204408e878293fb))) (q (q (w 0x17ec10b821903b6 0x16f6156861b0b7a 0x27fe3bb845f0ef1 0x28062cc820d0539) (w 0x1f52240c4910901 0x11743ba4a0388ba 0x281e17e82e6940b 0x11ca48ac91508dd)) (q (w 0x19fc35c4a0986fa 0x28361cd83e29417 0x10b4507c3c10a6d 0x25941554a118732) (w 0x2394156496584f6 0x78408148e5842e 0x278e4f1843083c3 0x120a509c1e90a79)))) (q (q (q (w 0x150443c4a15895a 0x2866433846e942f 0x107c50dc9290dd9 0x116421c8a1d8b3a) (w 0x28861868628943f 0x288e18282fb0969 0x10a2512c47f0a6d 0x28a62168a27803e)) (q (w 0x1572515c28b0551 0x9b22aec2050a66 0x27cc3334a2d8166 0x14fc2b649f3883e) (w 0x28be25785370972 0x11ca518c4f709b9 0x18a247dc3d511f6 0x48a519c38d070e))) (q (q (w 0x28d625384a1097e 0x12ec1ff885d0ae5 0x28de17283e890bb 0x6ba51cc4390845) (w 0x5c1b149b5936a 0x1bb42ce4a3b803e 0x1084465846e947b 0x178430c86ca9197)) (q (w 0x8f411c81230a9e 0xe1c1f8885f0ae6 0x28fe25d877b0eae 0x1c74520c23f0ae5) (w 0xfa41f0807f07d6 0xb1c0078a3f0eee 0x1b3c34784a10946 0x1ba437786eb0daa))))) (q (q (q (q (w 0x11fc3bf84bb0b3a 0x1474012853708ea 0x167c3c28781070a 0x28fe107878708b2) (w 0xd92521c50509d5 0x291e1638a458082 0x1bac37e865907a2 0x2174367836906fa)) (q (w 0x12ec11f80ed0ae6 0x292e07a80dc9493 0x282c33e4a4d8082 0x3bc504883b1417) (w 0x163a527c6fd06fa 0x10407a80db003e 0x294e18c884894a3 0x12fc52ac1c50a2d))) (q (q (w 0x18c433985d90206 0xebc0fe82890576 0x1ac436f85850b16 0x29660f4853894af) (w 0x296e14281fb0551 0x2976020832306c5 0x297e23882a30b15 0x296e1428a5b0b0d)) (q (w 0x298625e837b0a29 0xab2531c0a501b5 0x186c0e285170282 0x29743bc4a658d62) (w 0x295c2378a5d88b2 0x18c426382bb087a 0x176436e86730d2e 0x7dc14481030ba6)))) (q (q (q (w 0x1dd437e82ad0556 0xdcc1bc837d06f6 0x1dcc28b851906d2 0x16842b1877b0eae) (w 0x299435886750c36 0xebc2e246978afa 0x1dcc532846f0206 0xde433a877b0eae)) (q (w 0x10453145c586f6 0x17142c24a6381c2 0x1bf452e86df0f0e 0xda41b9877506fa) (w 0x40c2628a548b8b 0xaec31886730bb2 0x17142cf878507ee 0x1ac43bd87570ee6))) (q (q (w 0x19d4237837b06f2 0x1dd41be86fd14ba 0x36a2e2c36906e6 0x29760798a55814e) (w 0x162c3bc8041127a 0x29963c38459140a 0x11c42e282850b15 0x1e1c34b882714ca)) (q (w 0x13422e2c6df0cea 0x16bc10b46978aaa 0x11cc49383528b5f 0x16e62dc866094cb) (w 0x1672533c0ef0df9 0x193435b8a698de2 0x29b613a826e94d7 0x2862537c3730a29)))))))) (q (q (q (q (q (q (q (w 0x3a439d4a718876 0x29d60b989fa94e7 0x11ca53bc36f08e5 0x1ba4375867506e6) (w 0x11f42504a798b3a 0x111450c4a7b8d0e 0x1e1c14a873a94fb 0x28f253fc4390876)) (q (w 0x2a0e3708a818dc6 0x10e450c4a858b0a 0x2a265058514950f 0x2a2e37086e30dd9) (w 0x1c72319c6330575 0x24e04280e10126 0x15c423783d50456 0x1b8c36886770cb6))) (q (q (w 0x1e1c21c85850dc2 0x14fc1df85590786 0x1b844f483d4951b 0x10e4546858500e2) (w 0x27a629f85590f0e 0x167c2858105099d 0x14ec1f1821f0af6 0x2a3616085550806)) (q (w 0x101438e823f10b9 0xd8c1f180e106d2 0x1164023808101ba 0x23bc3484a8f8efe) (w 0x23be25d84a10b3a 0x1e12548c07f0e39 0x2a363be8a8d151e 0x22bc08384cf0af5)))) (q (q (q (w 0x23c0294a8f83d6 0x5c12783830116 0x133c137857b1476 0x4140c781910326) (w 0x2a3c0f3859f0a16 0x14dc29d83e309ce 0x14e16085550806 0x25c4045c07d0e39)) (q (w 0x161437086e30da2 0x14fc3b784f50872 0xefc1f185590f0e 0x12844368572811f) (w 0x17ea273c77f0976 0x11c06f45fb90b2 0xfa416384e68da3 0x11c1b34971846a))) (q (q (w 0x1c744b883dd1527 0x11d43b783eb080a 0x139a1eec08f0a6e 0x1dbc03e871d046a) (w 0x8d61f183e1058e 0x8d4045c3ff0115 0x14dc23a83dd07c6 0x1df40298785011e)) (q (w 0x1282029c779151a 0x1041c1408f915a 0xf7613e8770846b 0xf72456c34d1231) (w 0xd9a1eec27504d6 0x14c1758971915a 0x11840768a7880a7 0xf841f584050e3a))))) (q (q (q (q (w 0x2a5607080d8951b 0x1ac436f8a5f0a31 0x167437486eb0cea 0x167c3c3843914bf) (w 0x2a5e23084f506e6 0x10e4374885908d9 0xdcc04748598b3a 0x19fc3304a998976)) (q (w 0x1674545858a8cc3 0x14dc23a8a989517 0x13d423082d113d2 0x1e143bb894b13d3) (w 0x1dd41748a8d152e 0x14e3bf877900a6 0x167413185bb0de9 0x14e4d48052951b))) (q (q (w 0x2a5e1f0832505d1 0x27a454dc3250ee9 0x139429b85550f0a 0x15544a587790efe) (w 0xc9c3bb84e50a6e 0x139429b83bf152e 0x38406d405380a6 0x1816313860489cb)) (q (w 0x252a4f4c0ed1431 0x10e45424a9d8b3e 0x2a7e2ac87870a7e 0x19f433f86e70b15) (w 0x1454505846c8dcf 0x2a8e0c5850a9543 0x1b8437186491059 0xc2c27a84390b0a)))) (q (q (q (w 0xb943ba8aa309e6 0x1df416083e1058e 0x15643c383bf0a7e 0x2a8e029847f0a6e) (w 0x13cc257832505cd 0x4140c58697154b 0x1de4551850b08fe 0x14dc2ac877d0582)) (q (w 0x284234bc05308fe 0x14dc1e08697144e 0xf82029c05308fe 0x10437e469785d2) (w 0x11b4513c37d1423 0x167437486eb0cea 0x2a9e5308a569547 0x2a8c37486eb0d62))) (q (q (w 0x1dec3ab87730b3a 0x11b2551c3630efe 0x1bac33a86b1154e 0x1d5c3b9859d0dd2) (w 0x1dd41b9877f0ef6 0xbac1af4aa39546 0x2aa60238362954f 0x13d421c84591545)) (q (w 0x1e1c1a1833f0652 0x1df402982c50a0a 0x2ab61b985189557 0xcfc55584290ef1) (w 0x1df402982c5068a 0x4b40b981ea9557 0x15842658aaf8962 0x14f427982050222)))))) (q (q (q (q (q (w 0x1424555847f0a6e 0x14c162833f0a0a 0x13d455140538efa 0xd0c3c384391547) (w 0x2aae22c83290a0a 0x13cc29a83dd1515 0x1e1c28584390316 0x13d43be8aab0b3e)) (q (w 0x16821eec45900a6 0x2ac61ee8aab8a0a 0xb4428a89cf07a1 0x1c404949cf86e6) (w 0x15cc1e984730456 0x1adc36b865f0cf6 0x2a9c1b485150d6a 0x1ddc4a589cf0eea))) (q (q (w 0xb141cb83bb076a 0xf743c284bb1562 0x14c1c284f50efa 0x1cea049c4590efe) (w 0x9d404c80b90192 0x287c3c340b981c2 0x32602983850b3e 0x252c25d89cf1535)) (q (w 0xe1427a80c90f0a 0xe5c3bb830b08b2 0x14c3be833f058a 0x1cea049c0930efe) (w 0x2a8c22280c9814e 0xca41a2842f08b6 0xd0c2828787067e 0xe64162839b0eee)))) (q (q (q (w 0x1df402980930ef2 0x1bac3678a408127 0x16721eec59d0dd2 0x19cc36448999132) (w 0x290625d84a0939f 0x8762bd821d115d 0x155c16285090221 0x4b425845098772)) (q (w 0x79429c4a9b8996 0x16437e4aa38aae 0x11b4237837d01c2 0x161437086e30cee) (w 0x10ba02cc4590872 0x1643bc86e1803a 0x12c427981470286 0xcfc1a283430692))) (q (q (w 0x142416287870996 0x1df429f83b90aa6 0x24c23f805309ea 0xf640b9821c80b3) (w 0x2a8425c84af0962 0x234c279877506e6 0xb141ce833f0686 0x16429c84f50efa)) (q (w 0x166029809308fe 0xb6c2a689cf0c71 0xdcc1bd81fd001a 0x11b42c283d107a6) (w 0x1b8c33a86df0cb6 0x27cc33386690dd6 0x62c279830b083e 0xe941cb850b0eee))))) (q (q (q (q (w 0x116421c80590582 0x1df43bd87730832 0x14c1c284f50a3a 0x158c049847f0932) (w 0x1b8427940598afa 0xe64162833f068a 0xd263bc847f043b 0x167c3c3809300b2)) (q (w 0xaea02cc77d00a6 0xdcc52f45098c5a 0xcfc1a188d30eea 0x24c27a82c5073a) (w 0x1e1c21c84590832 0x154e029877d0b3e 0x2ec07080cd0e75 0xaec1bc833908e2))) (q (q (w 0x153436386af0c5e 0x19d436f858503fa 0x27cc33386eb0c8a 0xfbc279830b083e) (w 0x1ddc0c581910326 0xe5c1dd83b70a16 0x10e42a982c1074a 0x14743bd877308b2)) (q (w 0x24c23f838509ea 0x167c3c380590ac6 0x1de202cc77d00a6 0x14c3be8059043a) (w 0xb1202cc09308fe 0x2ee02c877d1556 0x4140c584d11549 0x12c40f28130819b)))) (q (q (q (w 0x2aba10ec4d10222 0x11b219cc10708fe 0x2aa437583690cea 0x12dc16383d10cb2) (w 0x1df410e83390292 0x154e23f84f308b2 0x12e4316c2e7095d 0x19163ba83731542)) (q (w 0x13d432283250aa5 0x252c3bb8459070a 0xe5c06683b90a72 0x11fc02c80530176) (w 0x11ca2a9c77d0126 0xda4063867501c2 0xd8c00e80130dd6 0xb1c1e880190cb2))) (q (q (w 0x13cc19c8149096e 0x11fc10e832508fe 0x1adc32f83d0843b 0x145425b86b5058e) (w 0x18b425c84d10292 0x1cec10e877506e6 0x14e406685530876 0xee41db87771296)) (q (w 0x1df405d83970776 0x11fc029838509ea 0x16622c80590126 0x2ee2578885096d) (w 0xd22066c4b90a29 0x1df4049805300b2 0x166540860c80a7 0x834136409384c2))))))) (q (q (q (q (q (q (w 0xce600c8362843b 0x9721a4c32509e6 0x219c236455384fa 0xdf450883628c1b) (w 0x167c3c3464586d2 0x2aa41bf8a668cb7 0x1bac33a864508e2 0x116421c859d0dd2)) (q (w 0x2162322c65b0636 0xfac3ba837308b2 0xb14322865b0d2e 0x2c44f146458efa) (w 0xb1432286678ef2 0x19d449146458efa 0x1ba437e86eb01de 0x2a9c2ce836906fe))) (q (q (w 0x1ad63bb845b0636 0x28cc510807507ad 0x1a1c23e84a70242 0xfb415d86310ce6) (w 0x1934236882d07de 0x1adc33a865d0d1e 0x1bbc37886eb0daa 0xdcc168845b0dd2)) (q (w 0x1ad43ba86e18b3a 0x134c3bd87570ee6 0x1dfc3be82c50652 0x10e43bb845b0ede) (w 0x199e3be82c50cce 0x288406c80990845 0x191428e866690b3 0x219c49146678cb6)))) (q (q (q (w 0x28d400384a6910b 0x19cc34385df08fa 0xfbc1f682bb0c62 0x1a3c326846d06ae) (w 0x1bac36a86b70cea 0x1dcc37486ef0de2 0xb4422d877b0eae 0x19cc53d492386e6)) (q (w 0xc51985ad097a 0xf441ea838d000a 0x1a4c323865906ae 0x19f433a867f0dd6) (w 0xdcc168845b08da 0x19660a484ce8c8f 0x1ad43ba89230b39 0x1dfc19484d30a3a))) (q (q (w 0x10e43bb845b041e 0x1ddc22d859c8d6b 0xd0455387751246 0x1de418f84290866) (w 0xca4269851d0d6a 0x19143bb877d058a 0x1916333820f0efe 0x199e2ab81e50a75)) (q (w 0x1dba322c6450cb5 0x1dec3ab87730dc2 0xf8444183e88cb7 0x1b5434784a1058e) (w 0x13ac23a859d0dde 0x14c3be82c50636 0xfa403f84168d6b 0x116435a46e187c2))))) (q (q (q (q (w 0x220e3c284bb0d6b 0x220c3bc801d13c5 0xb14029831b09de 0x18c415d48838efa) (w 0x128433982cb0c63 0x14dc08184750bb2 0x14fc2a4854b027a 0x1ae442f85730a36)) (q (w 0x19f433f86d90d26 0x12ec550846d0a02 0xc7c214454b86e6 0x152c21984390ef2) (w 0x1dd4502869707d6 0x1dec3ab87731106 0x1df416283290efe 0x14da349c6450f0a))) (q (q (w 0x217c250853f08ea 0x1bac36a86cf0d1e 0x1ae625d86e90dde 0x2a9c36cc3690c19) (w 0x10e42a587750636 0x1dec3ab87731296 0x117c3bf87850652 0x1df432282c50eee)) (q (w 0x252c2a548838d26 0xd04553877513fa 0x1de418f84290866 0x1d5c3b986931106) (w 0xb14194877f0ef6 0xca632287850efa 0x11643bf86b90b39 0xb1c03e83e88d27)))) (q (q (q (w 0x1a5c1f584170d26 0x19143c284bb0d6a 0xc7c4d344178efe 0x2a9c1bf8a4e8d6b) (w 0x1a4a35cc77f0636 0x1ae43ba869385a2 0x1de43c2877f1296 0x1e1c35a89ff0eee)) (q (w 0x1ad43bc84170efa 0x1df416283290f0e 0x60c28143298c8a 0x102c4f4871c882f) (w 0x3bc508464587d6 0x22ec051873a8d6b 0x1ae61e380e101d2 0xe1c038800b10b1))) (q (q (w 0xf54253836f071a 0x1974347846d07a2 0x1b8c36a86750cd2 0x1bb437780e10dd6) (w 0x1dcc2ce8a190dd2 0xb4422c877b0eae 0x272415d48599296 0x20454748838726)) (q (w 0xf8c54b84ef02e6 0x19b2491c77d0806 0x298c39d466d8cfe 0x11c42a980e90ee2) (w 0x1bac31386750c2a 0x10e42ce86e90dea 0xda41c1859f0f0e 0x269e20c89ff154e)))))) (q (q (q (q (q (w 0xb44416830d0cb5 0x1dc40f489a70eea 0x147427781530aa6 0x10e40e8805309a6) (w 0x193437a86270c2a 0x1ddc2ce86f10d6e 0x27fc2cf87870efe 0x143452b46158832)) (q (w 0xfbc1e483790942 0x1bac33a8a1908e2 0x1bbc36a868f0dd2 0x27d437e465b8b3a) (w 0x196c07080ef0dd3 0xc2c51c841f0132 0x1bb437186690c2a 0x167c3c384390b3a))) (q (q (w 0xb043bd87570ee6 0x1dfc3bb841913fe 0x14dc23a80531246 0x185619485550a76) (w 0x10c232dc0b50861 0x100c54b84ef003a 0x9a454687708cd3 0x10c40a9809904d3)) (q (w 0x20b2371c1d109de 0xc843ba82d114d6 0x155429d86e30616 0x1de4334877708b6) (w 0xca43bf80530c2a 0x10e427f86468c2b 0x19a6477877e8c8f 0x2a82376c8410efd)))) (q (q (q (w 0x1ac1e248ef89fe 0x269e02c825e9247 0x1ddc3bf843910b1 0x29448c80da90b3) (w 0x2a9c11a83669233 0x1bf4526871c846b 0xf541be808500e2 0x19d432f846d08de)) (q (w 0x1a2c34886eb0d6e 0x1dfc25d84e70942 0x1a2e1b48aa689cf 0xda412e887108d9) (w 0xc942778aa702a6 0x9ba348c77104fa 0x29448c80c502e6 0x74402984550d22))) (q (q (w 0x2a1a22ac7750afa 0x2a1a348c73b01d2 0x1ac375c71d01da 0x252c22a83c50d22) (w 0xca416088590872 0x11d429d84190c2a 0x1a4c3bf44558a6e 0x8fc076885c8d23)) (q (w 0xb1c1b2871d06d2 0x1ddc273804114a2 0x2922349c77f149e 0x1ac0f5871d147e) (w 0x166c39d820314fe 0x1a4c219843b078a 0x1e1c4a586910eea 0x14dc29d847508aa))))) (q (q (q (q (w 0xca43bf805309a6 0x80e3bb86150f0a 0x13b422ac02109d5 0x1dcc32387748d27) (w 0x191e269877b0eae 0x11bc51c80b90b11 0x10e433c866b0dca 0x19ae29886928173)) (q (w 0x2e4236830b0d15 0x1c72345c4390cf2 0x25ec11f822500f6 0x1b5436985710456) (w 0x2a7c323866b0d16 0xf0c1e087871296 0x1474101853f0ab2 0x18543c2832900a6))) (q (q (w 0x1dd2101c7770efe 0x1054527869114a2 0x1e143bb820307d6 0x154a101c77f0c2a) (w 0x11b433e867f0c26 0xda403e871d07fe 0x5cc00c877106c6 0xf8c54b84ef02a6)) (q (w 0x18543c280530d2e 0x23ba20ac53b03a2 0x152e25d854b06e6 0x10541f584090dd5) (w 0x10e419482c10efa 0x8fc54844158406 0x1ad41b1455392f6 0x11bc18583690c8f)))) (q (q (q (w 0x1b5433c80b908da 0x22c2a985710da6 0xf0c1e0869707c6 0x10e420a853f077e) (w 0x80c30a87850652 0xf8416386688117 0x11d430a87850406 0x22c3c385590a6e)) (q (w 0x214415440b98652 0x9d411f80ed0ae6 0xef4204859b0e3a 0x156425d80b907d6) (w 0x1df4101808b0f0e 0x1e1419482c100a6 0x21ba045c77f0c2a 0xb442a58a990afe))) (q (q (w 0x139c16382348173 0x1dd444083210866 0x1dec3ab87730172 0x14dc23a877f0582) (w 0x22c3bc87771296 0x2e630a83290f0a 0xdcc39d80e914c9 0xc2c3ba80c105a2)) (q (w 0x10a421688810b36 0x2e43c38449078a 0x1ddc4a5877f00a6 0x1854194808b0ef2) (w 0x13041b588828173 0xf44250835300c2 0x1974347864d07aa 0x1bbc37886d50d6e))))))))) (q (q (q (q (q (q (q (q (w 0xc2c060c59d05a2 0x14743bd87730dc6 0x302101c779074a 0xe9428e877b0ee6) (w 0xc2c30a87850652 0x9a2060c08b0efe 0x14f427681d102a6 0x1dd44a580c108ea)) (q (w 0x10a421688810132 0xca402980b90782 0x1ddc04587790c2a 0x11d410187748173) (w 0xef429b853b1102 0x1ddc05c83eb077e 0x1e14194877f00a6 0x2e604587790c2a))) (q (q (w 0xef4060c3270851 0x22c3bc80b90d2e 0xc844d440b98652 0x22c3bc80b90407) (w 0x116410187788117 0x11c2045c08b140a 0x286c21040b990ce 0xb441a942038b3a)) (q (w 0x9a6168882c846b 0xf82194c4b90ad9 0x11fc22a43a585ca 0x14c04583c39242) (w 0xf1605782728117 0x105606c801701b9 0xab2224c2c706ad 0x125c2af44558462)))) (q (q (q (w 0x82e24b820a8983 0x133a273c4970ac1 0x124c26844cf8926 0x142e24a850a89a3) (w 0x57a2a5c4970ab9 0x123c2a7415f81fa 0xb7615782dc8a9f 0xc5218bc2b1062d)) (q (w 0xac418943158562 0x58607e81608627 0x1542263c48b098d 0x123c2a64551891e) (w 0x48e07d81228a9b 0xe421c9c2b30725 0x3f40ae43918566 0x49e07d812682bb))) (q (q (w 0xb6a092c0fb0249 0xabc16c42db855e 0x11ee080847a85b3 0x11f223cc10108f1) (w 0x1144f6447d8202 0x157e22c8a388abb 0x23ea2b0c0fd12d9 0xac4510461588b6)) (q (w 0x197622e8a648c9b 0x28ca335c459150d 0x1164465467d8566 0x16b62d680028d17) (w 0xa2d8c5b10005 0x16a400145a78b4e 0x16a62e881028007 0x40a2e8c5d30205))))) (q (q (q (q (w 0x175c08145d38baa 0x40e2ec81028bab 0xaea2ebc62b0575 0x1bd42ce42bb8c5e) (w 0x173633f85cc8b3b 0x1a0a2e7c6270b9d 0x1b6c31a45d98db6 0x16fe36d85be8c4f)) (q (w 0x17722e3c6db0b8d 0x1b6c2f145dd8db6 0x179636e85e48bc7 0x17422d3c6dd0b4d) (w 0x1b742eb45d18dba 0x174e36685d28baf 0x1a12284c6cd0a11 0x1abc001462b8d5e))) (q (q (w 0x175635785d48007 0x18e215dc6af0575 0x19cc320462f8ce6 0x16b633985ac8c6b) (w 0x172a318c6730c61 0x18642f045cb8c32 0x17ae30c85ea8bc3 0x16c2304c6190c11)) (q (w 0xad423d45b18c32 0x11e615a847888f7 0x11ea23ec2b508f9 0x122423c447b8912) (w 0x11f6244847c88f3 0x152a242c4910909 0xb1c1af454b8772 0x8d618882348c33)))) (q (q (q (w 0xaa231cc21f115d 0x62414e464184f6 0x19fe430861a8ce7 0x1462341c8990a31) (w 0x11c1b246858b6e 0x1a4618c8aa68d1f 0x14f2357c3b7141d 0x146235bc5390772)) (q (w 0x2740ae46cd838e 0x18c42fc85e90b46 0xb4c164817d066e 0x1374271841f084a) (w 0x2324351866d06a6 0x1dcc3bd8a690de6 0x16ca369c3110eae 0xe5c1d246d58512))) (q (q (w 0x1b7644c85148db7 0x15ca371c67f0559 0x14ea372c2ad10a2 0x56443b46eb870a) (w 0x1bc60e889f68ddf 0x1bd63c084f71515 0x1a0a428c1d110fd 0xe14216468389ee)) (q (w 0xc416a835690b3 0xb5616383528063 0x162242ec6250551 0x148c2c4486f9506) (w 0x106c16a83e090e3 0x62c28542d5870a 0x220e27584f310ff 0xf4a44cc0bb0efd)))))) (q (q (q (q (q (w 0x18c434c48cb80e6 0x23ee059842e91df 0x226248cc3951451 0x22663be82c705a2) (w 0x25b628084ff10ed 0x272604c807101b1 0x10a24e7c4f70a29 0xf5c1a983850616)) (q (w 0x235437988e90c9e 0x220e190888293db 0x28724f9c27d108d 0xb4c33e49f78622) (w 0x1dec18886d3105a 0x1bcc32783730eae 0x27f61c283e08da7 0x22624ffc77d0221))) (q (q (w 0xf44168877f08fe 0x11b244cc08b070a 0x230c1e8841f069e 0x28f437988e91252) (w 0x2416e434f91aa 0x283e1aa882d05bb 0xdcc3064a1b86e6 0x28861c5834e943b)) (q (w 0x11c2519c385107d 0x14b251ac3730d72 0x126c28a4a3988ea 0x1ac426e8a1b105a) (w 0x1bcc430869f0c9e 0x14c3c08311147a 0x286e1f883fb09ea 0xd541a9863705b9)))) (q (q (q (w 0xb761fd84650bae 0x15ba51fc0ed0551 0x2926262851b027a 0xffc527c6b90e39) (w 0x1e1450e84711296 0x1c420a4a5186e6 0x1ae43bb838b07a6 0x1ae623980ed0e3a)) (q (w 0x8e429581f30551 0x7040e281030a8a 0x119c16a8631113e 0x1ae41f5894b07f6) (w 0xdcc5288437086a 0x230c330864f10c2 0x1b042ce86250de6 0x1dcc3ab878511aa))) (q (q (w 0x209c44f42d58ef6 0xffc39d871d01ee 0x38423884730876 0x230c43082d501ef) (w 0xb563c283730de6 0xf8235cc1390205 0x3d437e4a518742 0x297e070847106ea)) (q (w 0x12ba527c0ed149d 0x1f41f34a6385c6 0x28d2535c2c714cb 0xffc38e86f31186) (w 0x28d650e87851296 0xf54253800b0b45 0x18c42fc868708fa 0x2764461846d06d6))))) (q (q (q (q (w 0xe3446a86f311d2 0x1dfc168834f070e 0xf54002835894f7 0xdbc1b5867d05a6) (w 0x23a432788c308da 0x1e0418888d50de6 0x29fe42d878085a7 0x1dfc16e82e30622)) (q (w 0x252428a84b90976 0x286c3798a690c9e 0x175c31b846507e2 0x10dc3b9877b07f6) (w 0x35a50dc4f5086a 0x11fc2754a8180fa 0xc2c18887811507 0x1dcc3bd877f05ba))) (q (q (w 0x2a1e1f88435086e 0x28cc21280991501 0x20941888355005e 0x12ec28a851b0306) (w 0x230c4a480f7150e 0x29a443089290c9e 0xfac21c8a3d0de6 0x1aac1ff871d08ca)) (q (w 0x1dcc3bd83fb0a12 0x1e0c50d8435086e 0x28d43c282d51296 0x15cc0fd854e81ef) (w 0x286e52784728307 0x3dc1b986f31186 0x60e0c1856c9467 0x2a061e8841b1059)))) (q (q (q (w 0x1dfc23d86d314fd 0x1dec31886870f06 0x60c25c82d10ee6 0xb1c16482bb0d8e) (w 0x23a4427864f1502 0x1dcc3bd88d50de6 0x1ddc21a8439086e 0xb5451a87851466)) (q (w 0x156c29c40f781ee 0x154c096822685ab 0xa5c15489ff0456 0x1b822a9c2750532) (w 0xcb41a9455b8a5e 0x142d846d38662 0x8f40814a3386ae 0xf54030839294ff))) (q (q (w 0xe3c5194a8187a2 0x142416483d107aa 0x19c6223866f0ce2 0x195a543c0a701ad) (w 0xf5403083931466 0x6c217439387a2 0x29c547c0db1517 0xdbc16483929523)) (q (w 0x2a66053842c952f 0x1c4070802f150d 0x2a7e053842e950f 0x2a1c1aa8aa58616) (w 0xbb415d4aa787a6 0x2a041c286550116 0x1e0c3b9877b07a2 0xb141cc808a8cab))))))) (q (q (q (q (q (q (w 0x5fc2c34a818efa 0x7c408185010a32 0x18c434384790a52 0x285c524856d0986) (w 0x235442786c10a82 0x29a44a48a3d11fa 0x14542bf856c9493 0x1954163885a9553)) (q (w 0x1dec2698a490f06 0x235447487570ee6 0xa9450b4a498efe 0x40c454815c9557) (w 0x2aac23d84df02f2 0x29243c084f70a32 0x23f434f87570ef6 0x1a1c5348949147a))) (q (q (w 0x142431885e70976 0x2aa425c84c50986 0x1dcc3bd8441087a 0x29a44a488d5109e) (w 0xdcc37988c308e6 0xcdc15285189153 0x1dec07486711493 0x2aa61b987570ee6)) (q (w 0x1dcc3bd80e90ce1 0xe1406046718eae 0x1cec1aa8a8707a6 0x19c42198443065a) (w 0x193c46a88e90ef2 0xdcc37988c308e6 0x8ac04a871c8183 0xf4c2b98071010a)))) (q (q (q (w 0xe1425c8309060e 0xb1c44c8a2f095e 0x3043c1839308fe 0x213c47487570ee6) (w 0x11cc070864f11aa 0x22a41b986f31186 0x3dc3c287771296 0x2a1c28f83d2810b)) (q (w 0xcb439d835509ba 0x21e43388443066e 0x235447487791552 0x25243278a3d0d3e) (w 0x1bcc461847314d2 0x19bc22340c186e6 0x3a452484478a12 0x111a337c7730ef6))) (q (q (w 0x19c63b9877b01d2 0x11d41e983850a6d 0x1cec1aa84dd150e 0x19c42218337065a) (w 0x2a5c33788790a7e 0x2143c080c10f06 0x23a43ab87730efe 0x193c51e869f11aa)) (q (w 0x230c2398a691292 0x252c45483730de6 0x3dc3bc87850eee 0xf4428f8392810b) (w 0x1264168885f0cd2 0x1e143ab8773010a 0xdcc4a5877701ee 0x193c46a884f11d2))))) (q (q (q (q (w 0xc2c02740858de6 0xea4553873a8183 0x230c2398085087e 0x235437988e90c9e) (w 0x1de43bb894b06e6 0xe42042c43301ee 0x196294852700ca 0xd4a337c39b1451)) (q (w 0xe6c54c4671862e 0x2266222873b0866 0x230c04283731435 0x2a9416e48a98de6) (w 0xfdc1e387730ef6 0xc9c54f4a1b8866 0x286c23b8781145f 0x1cec22087790866))) (q (q (w 0x1b043278065088a 0x17e432988d50de6 0x1dcc3bd84410a82 0x286e1fb83fb078e) (w 0x142416e863f062d 0x1cea18bc3f707f6 0xc9c18b8443153e 0xf1c3b9877b09a6)) (q (w 0xb7218bc4330ef2 0x10cc3b9877b0182 0x1bcc32783f7078e 0x40c0eb815c8183) (w 0x18bc0bc852b0bca 0xe142b284c50c6e 0x145428c8a0f09c2 0x30419b832d1452)))) (q (q (q (w 0x1d5c3bd83170f02 0x1b0423283fb078e 0x193c51e869f11aa 0x22a453489490de6) (w 0x1de421980850f0a 0xcdc20b40c181ee 0xb7625d85150a36 0x1e143b9877b09a6)) (q (w 0x105e16383e6862f 0x179619b832d09b9 0x145428d84fb0d71 0x1942a285650946) (w 0x179431885f90ca6 0x30418b878108ee 0x2764360869f1292 0x286c46a8a3d14d2))) (q (q (w 0xf1c3ab87730ef6 0xfdc1fd80f7010a 0x1e0c3c288a908ca 0x1de421980850cde) (w 0x16cc34d408581ee 0x3de18f8a808183 0xc5e4ea80ab08ad 0x15962c488b508dd)) (q (w 0xaa4329c8c508dd 0xaf415f83168d73 0xc5e1cd808b064e 0x10ba042c0851469) (w 0xaf428548a9864e 0x2a0c27980530316 0xbfc25848b588fe 0x8040f64a1b896e)))))) (q (q (q (q (q (w 0x29261398a3584de 0x2a1e0b980a904dd 0x1dfa54cc2d107a9 0x13fc28a4a9f90b6) (w 0xb8c5284aa586da 0x1c454c4aa7857e 0x2aa60f482229533 0x35a555c5b30d95)) (q (w 0x11c401784450192 0x2324461807106ae 0xb4453486f313da 0x146409f84c68193) (w 0xe14293857f0a2a 0x1a64064842d08f2 0x18c407880a70bb2 0x110438e873b0bf2))) (q (q (w 0xfcc1f683ef088a 0x2524461847308e2 0x235453486f30d82 0x158c3b9877b06e6) (w 0x1e0c3c384d3010a 0x27b6517873a8193 0x3260648aaf81d2 0xb12442c3731109)) (q (w 0x27d2227c44f0896 0x1cec37e8ab1814e 0x2ace07080e901de 0x13ac279834510fd) (w 0x10cc559888490ff 0x179c0af40c98192 0x11144f645e78ba6 0xdcc37988c308e2)))) (q (q (q (w 0x2e2442caaf0f0e 0x221421989ed86e6 0xe407586fc910b 0x38445d80db0e3a) (w 0x32444280b11177 0x22162cf80848193 0x2abe338863d0bf1 0x9a41f782d1065a)) (q (w 0x322559c3ad06e6 0x131a064c779110a 0x10f422088ef91de 0x11c4239813f05f2) (w 0x252446185150a32 0x146255aca690de6 0x13dc55a4897912e 0x1dcc3bd849906e6))) (q (q (w 0x1e1c3c080850ac6 0x2ade2bf84dc956b 0x2a3e05380f3151d 0xe141858ab70a4d) (w 0x1cec053842d085e 0xdcc2384ab7888a 0x1a7c4618ab71573 0x235451e86f30d82)) (q (w 0x1de455a877f08ee 0x11c255ac7870f02 0xa0622282810dce 0x1b9e0648ab50f05) (w 0x29ce0708a9114e5 0x36a548c02f06ad 0xd5c55ac0b1005e 0x145425c84af058e))))) (q (q (q (q (w 0x384464894909ee 0x1de453986e6956f 0x29ce09884b08dcf 0x8a411381ff03dd) (w 0x2142cf86e69577 0x230c55b84708dcf 0xdcc3c08a690de6 0x36255bc7870866)) (q (w 0x1cec05388bb1532 0x2a66070846b01d2 0x22ec06d82d11521 0x27b454c80b101c2) (w 0x235453488e91192 0x22142198ab70efe 0x1de406484850dce 0xf9c01784488193))) (q (q (w 0x100c162444981be 0x132453146e7880e 0x10f41f6846c9177 0x12bc17e862c93db) (w 0x103c20682c48c5b 0x12fc0e085b294c7 0x296c28a85190c66 0x1d5c3b9877b14c2)) (q (w 0xef41a0883294b7 0x2a461cf84289067 0x23ba54cc27d0551 0x146417c8ab7827e) (w 0x9f41554abd8a2a 0x290e18f8a42957f 0x162a560c1ed04d5 0x178c0ae4ac38a22)))) (q (q (q (w 0x1b04293415d8b52 0x2643744ac591aa 0x11c452f842101de 0x218437986750cda) (w 0x28841f9871d06e6 0x1e1c21c87830716 0x293c05c4a218192 0x2b1e3bb8a5f86e6)) (q (w 0x3243c384391442 0xf961c283e48193 0x322106c20d0981 0x293c23840c9910a) (w 0x2b2646684209443 0x27fa565c30b09e1 0x19aa14bc2970532 0x102c38e829981da))) (q (q (w 0x2b36076847293ff 0x22a326c0750c99 0x11fc17e862d07b2 0x3dc45a43d990b6) (w 0x282c23840f78992 0x153415c84c68c5b 0x2b3e1a082c48573 0x92438e83f31599)) (q (w 0x2b460f4826c959b 0x102c38e83eb0531 0xfac4ff80848533 0xc1c04582d293ff) (w 0xe1406487570ef6 0x10e44ff8777069e 0xbb453d4ad387d6 0x1dec269808b07b2)))))))) (q (q (q (q (q (q (q (w 0x14741a687570ee6 0xfac1a783850192 0x1ddc1a78ad305a6 0x1d5c3bd843913fe) (w 0x22644f442d387d6 0xfac042840b0e3a 0xd3e06482d30ef2 0x21ac250847509d5)) (q (w 0x1dfc16883d10cbe 0x2a041c2831f1506 0x197e3bc808b00a6 0x1ac444cc373139d) (w 0xc1c32f878110c2 0x32416983eb0972 0xe4a32fc34f0eee 0x28743278661087a))) (q (q (w 0xe4e1b982d10de6 0xfac28e87570ee6 0x197c1ec877f05a6 0xd3c3bb834d0192) (w 0x110454b8ab687b3 0xe4c50e89ed0a32 0x19d41b984f71132 0x198432788610d62)) (q (w 0xf643c0865f8de6 0x1e1c169834f0eee 0x158c3ab87730ef6 0xfac04280c90a3a) (w 0x13d41e142d3910a 0xdcc44c85150f02 0x32425c88610d62 0x146c1518470869f)))) (q (q (q (w 0x10e456343d986e6 0xc3431848858f0e 0xf4420f83ef07da 0x11f429b8687070a) (w 0x273e23a851d09a6 0xdbc1b580070c51 0x8d41ac8387071a 0x193c21c831113ee)) (q (w 0x16221acc2d10de6 0x1e044e7853f07b2 0xb4425084a506b2 0x1b7c330866d13b2) (w 0x23543bf86750d62 0x12e41a788610de6 0x3243ab87730ef6 0x7ac375434f8872))) (q (q (w 0x27d404c80a50842 0x1c7437e873b0496 0xfcc07080ef01d2 0xdcc50e8471159a) (w 0xb4c04280c90af6 0x1bcc33688610cea 0xa8c25f851a86b3 0x11c44f683ef12da)) (q (w 0x1dfc1b98a1d050a 0x1d5c3b9877b0786 0x162435886750192 0xd6429f858509ea) (w 0x10e443086df069e 0xe1c27b8780870f 0x1b7c1ac853f0b0a 0x22141a7843910c2))))) (q (q (q (q (w 0x2ac439d434f8f0e 0xd66070882701d2 0x19c416880f70efd 0x27b41f785090c7e) (w 0x134c1b98a1d154a 0x1e1c04287730ef6 0x19d4064834f0ef2 0x1bcc32788610d62)) (q (w 0xe1e25c8a5f0eee 0x12e41c388990f01 0xe1e43086b10f0e 0x3bc3b880ad0dd1) (w 0x8ac15388a7127a 0x3843c3857b06b2 0xb1c1688a9e86b3 0x161427f8aae871b))) (q (q (w 0x27b41f783590a7e 0x1dec1b98a1d08e2 0x1e1c16980850ee6 0x19d430d834f0ef2) (w 0x1bcc32788610dbe 0x1ddc1c3838d09a6 0xd621e1c0c914be 0x13dc23885850a7e)) (q (w 0x1e1c169808506e6 0x19d430d834f0ef2 0x1e041c388610dbe 0x2acc1c942d38786) (w 0x22643c080f70efe 0x14743ab87730ef6 0x193c43086b10f0e 0x10cc33787770de6)))) (q (q (q (w 0xd3c3bc808505a6 0x142207bc4b90192 0x19c432a863f07de 0x1dcc3bd84d3071a) (w 0x119c52d43598a3a 0x1e0427b865f157a 0x1dcc3bd837306b2 0x186c28e85630eae)) (q (w 0x193c43086df0d62 0x110421e86f30cc2 0x10cc33787770f0e 0xd3c3bc808505a6) (w 0x36a064c0f70192 0x384074873b015a 0x2142cf80c881ef 0x3261ce8536810b))) (q (q (w 0xf44169c30b0c31 0x36a1a7c38b143e 0x107a1acc04101e6 0x23ac2ff83d105a6) (w 0x21fc1608a9085a7 0x272421043879106 0x384330866d07a6 0xe2c33586f3071b)) (q (w 0xc6432343938eee 0xd3a1e1c40d058a 0x19d4330846d06d2 0x12ba1a7c8610de6) (w 0xa641c943d985ca 0x10406d429987d6 0x1cec37e80a70727 0x39607080e501d6)))))) (q (q (q (q (q (w 0x39438e840f0785 0x286404287750efa 0x218433a846d06d2 0x1e0c3c382990ef2) (w 0xfac4f440e587d6 0xe3450c42998e3a 0x1ddc1c6c38b0de6 0xf0e1f587830c8a)) (q (w 0x23dc16283191521 0x191414c840f081a 0x1dd43be83c30ef2 0xab2072c0e5010a) (w 0xc941b342998a26 0x29444a7803d0787 0xc52207c41905ca 0x154218ac5f90c7a))) (q (q (w 0x119e293852d03ea 0x186607086b501b5 0x16c2314c3f31195 0x18ec296876f03ba) (w 0xf9c16c838500fe 0xb1c178800f07c2 0x1d5c3b984a10946 0x224c469463b8eee)) (q (w 0x2524066463d85ca 0x121433d84f707b2 0xda420784710f02 0x1e02066c7790c7a) (w 0x295c27a84f70d26 0x19d4238837b06f2 0x1dfc241866b10c2 0x1dcc3bd8a4f019a)))) (q (q (q (w 0x39404287750eae 0x3363bc859f0f0e 0x191c23883790629 0xfbc1f686750616) (w 0x1dec1a78861143e 0xe2c04287750ee6 0xc56115857a81cb 0x134c072434f8a7e)) (q (w 0x1712072c59f0f0e 0x287c144830b0c8e 0x1e0437a84f710c2 0x1e1c042877501ca) (w 0x1862072c38b0b3e 0x19d421084710132 0x1dd451e88611252 0x28c06d440f810a))) (q (q (w 0x1ad4074873b0c33 0xda4207464581c2 0x3343bb838b01ca 0x2e2066c7830ef2) (w 0x289c23840e586d2 0x1dd41b188610cea 0xc841c34647810a 0xc843228646870f)) (q (w 0x3da323c0850eea 0xa243b885c50d6a 0x1bd427b886104fa 0x1e1c04287750f02) (w 0x1914072864681ef 0x1dd42cf80cd01ee 0x113c21740cd810a 0xf4400682da81cb))))) (q (q (q (q (w 0xfac306400d87a6 0xafc16f8a5081ef 0x21431e877485b7 0x294401e894e8b8b) (w 0x1dd407b860d85ca 0x3de2e28369010a 0x1dd407b832513b5 0xd243ba40f7810a)) (q (w 0x28822e2c483010a 0x1bcc46185c506d2 0x11c4ed40f781ee 0x171604287750642) (w 0x293c316464781ee 0x13d43bf84bb0a2a 0x120c275834906d2 0x1e1407b83210c8e))) (q (q (w 0x3de0428775019a 0xb4c33a864508dd 0xb4e04287750716 0x191e1908a3b085d) (w 0x150435a893d0ac9 0x191c47b844f0f0e 0xc841af836305c2 0x1e0c3be82d30ef2)) (q (w 0xb4e3bb80850eea 0xe141e880471051 0xb4a2b2c3211102 0x12ec55042d38db2) (w 0x13ac27a834906d2 0x120c1c687790642 0x1ddc4a582d30efe 0x1e0c042877501ee)))) (q (q (q (w 0x234a07bc0cd0f0a 0xc1405d42d38646 0x1df417283d90c7a 0x1dd43228a18871b) (w 0xe344a58645810a 0x121406680850eea 0x18dc16c438d81ee 0x150c25185d7001e)) (q (w 0x1bb425d837b06f2 0x2143b9877b0cd2 0x195646a89d90efe 0x13ec28b817909bd) (w 0x128c318813b0206 0xde42a185450ae6 0x1dec37684bb06f6 0x1ac423b87570ee6))) (q (q (w 0x23544ec88610d9e 0x197e3bf8a3d0d3e 0x218433a865508d9 0x1ad62eb86368cab) (w 0x1dfc04284bb0c75 0xfac46a86c113b2 0xf1c32a83ff0e3a 0x252c32f846c8c77)) (q (w 0x11dc43086750c76 0x3dc3c0838d0efe 0x3363c180cd0f0a 0x3de0e081c50b65) (w 0x287c01e830b06c5 0x1a3c16f808b070a 0x18ee16f808a871b 0xae232ac32506c5))))))) (q (q (q (q (w 0x5fc2d9869b0d96 0x7f428a8519027e 0x18c4364854c8573 0x102c36d82c48d37) (w 0x1bf438e837f0702 0x1df407780ed0c7a 0x1b6e19e89de8db3 0x2202374c3690c79)) (q (w 0x28da18bc39b062e 0xde434d46ed8102 0xae62c282b903fa 0x18f41b486d908e1) (w 0x1dc619288b48db3 0x218435886df0571 0x1dc43c084f70dea 0x14743ab87730ef6))) (q (q (w 0x1ddc1f683ef0932 0x1e143c388670db2 0x1a6a15cc0850eea 0x195236cc1fd075e) (w 0xdf437e8771807a 0x155429b482986d2 0x162c36c8584910b 0x18ee31d83e08db3)) (q (w 0x299c3be88350719 0x18ec1cb882908e2 0x1dd43bb83170ef2 0x19141f580cd010a) (w 0x287c3bc43178f0e 0xf241af830b0642 0x1a1c23e84a1058e 0xde436c86310a1a)))) (w 0x134c3b9877b06d2 0x1c6c3ed07de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(6,6937391252185562137352696987500616),(18,1139545412208287850),(24,100949106390483070995275783),(39,14765744330),(41,8966185102140568354862),(44,2580574),(50,916177787583101432530488442964),(51,2028448950009426134912252296470546),(66,95663820496942),(69,8966176081197418266670),(71,3984965150913935835206),(73,423371354281426970),(92,51683221176352),(93,9150625517433353994438),(96,13318999609771288756258),(100,9003105606939157643476),(102,1089966773644263470),(114,8412701696994047139994),(123,1842027226665984034),(129,14905419600110310195234),(145,10846928735012546469894),(146,10847144907794660253702),(147,10847144912192706764806),(174,247605539200129040543652315170),(175,1342130966160048171),(176,1342130966965354539),(193,931043344219167655751412547668),(219,1657391190573965353),(240,2312442300355490579888528234397714),(257,423388948615282714),(261,1135043461982617785),(262,1135041812513849533),(270,1103484725191131290),(282,826976288808761382545797021775),(296,136351858475181),(308,1504258906229694538),(320,37782916783059432370339869),(331,9334903777295393333294),(332,1441209610555293728),(348,5111768928801199731814432567402542),(349,14794739153262386675778),(361,1040451924875935951),(362,1139544311555596466),(364,12027664488512367419398),(365,8929206035155875651785),(366,500916249595990120877827675837286534676546),(393,1486237360290627659),(394,1121530463204868153),(395,871585958654296827828862894126),(404,1693481561117065304),(412,114363102478507),(420,129207784571087),(421,13624410254),(423,1121523865060548665),(428,113809990828177),(430,14765744335),(451,76171255918323485374070991),(454,284382462278855094258906991342050931602698176853319726),(456,12470404365078758055954),(457,113810192154769),(466,1040450275608510671),(481,129206509420686),(482,12550815914),(492,1044962122311327951),(494,544992735825428505),(498,972895730300797011),(516,1026940026482163865),(519,52591741555503425496154158),(522,1310870),(523,118761685434439),(547,2515266406971510306941989988876316),(548,827009236169686802115452338255),(551,1026942225773822109),(554,1441182120549810201),(563,921139219441970303187357958226),(572,194620672491619),(573,194621209362531),(574,194621209395299),(576,15705358563),(577,16242229475),(578,16242262243),(608,1135041812513849524),(611,13282196222757367775272),(615,128108541313192),(616,136355079848104),(626,10335928353),(627,1135043461982617780),(641,2515288693821595292415957181939756),(644,14647165200672710262850),(645,138554371571884),(677,136355885244595),(678,13724918087124272185396),(679,13724936101522781667380),(680,13724936103172250435636),(681,435603471179936920986525930695827493601312),(685,5030644245775483433262286930231479),(686,15772016806),(687,1558314196654440474),(688,2170465435547780508135207559380998),(690,846822019380656262051374235735),(710,175925618925600),(711,1035945575932575886),(718,3539038),(721,1751936541212688390),(722,284758551601656718154589921306),(723,1769950939722170374),(724,14315123789751604543522),(725,963869287847886934),(726,1823994135250616326),(727,423369154989801494),(728,1842008533760098310),(729,15089887040847405711394),(730,3449143),(731,3023169),(732,2810167),(733,3547451),(734,4908912629092225638790574159167510),(735,3186959),(737,11142297321521979711530),(738,71032915284528045398671406),(739,3186967),(741,3350811),(742,3514653),(743,3547421),(744,14499591230488700059682),(745,14647165183078376472610),(746,14794739135668052885538),(747,14499591248083033849922),(748,3187043),(749,16617053857906804222971012032785301525),(750,3186983),(752,3350823),(753,3186987),(754,1630361895557636173),(755,262473513392659557448776220706),(757,3350827),(758,2515288693821595256373964144181282),(759,2580783),(761,2482270),(762,2744623),(763,3547439),(764,14315123807345938333762),(765,2892087),(767,3383643),(770,3547447),(772,3350841),(773,3383611),(774,599232802523960109754419372175),(778,3247018814125625311254),(780,10738704526),(786,3547457),(787,3187015),(788,12617996332616565317657),(789,3285347),(790,1661879945720889376),(791,3318087),(792,14942313105852063088706),(793,15052993570294320398402),(794,3318091),(796,102266997989527),(797,601709891454559002290013192238),(798,127008023118031),(800,1441184320109936669),(802,783678018383708206),(803,1058466873409667279),(806,136128068501605072126751667837006543773702),(807,3514703),(809,1445707163607171104),(810,129206576603278),(812,1049465172316979367),(813,120410617757883),(814,3246987288378746650656),(815,4665385048547804786259861504139310),(816,3514711),(819,1121529911972389045),(820,69519654639768265759965230),(821,68725584363552),(822,3514715),(823,133605428519127),(824,6775141880085588885621298107613254),(825,1135011022027186332),(830,247615514129579597174357114886),(831,2629726),(833,563008783602286640),(834,176478864670768),(837,3394610785512663023642),(838,1135028616293875868),(839,13960339654),(840,69521315265630145689002184),(841,15839617250),(843,8486475169637500305608),(845,2434178864865468816033824912195636),(846,3383659),(847,3416427),(849,3481963),(855,133605831188693),(858,12064621030353373036610),(859,133605831123122),(860,3468402265405652402208),(862,3383667),(863,3416435),(864,3449203),(865,284758551601710759150759493654),(870,202317387923473),(872,13892796566),(873,12322848430735546228806),(874,123617277192007761833295906),(876,517249969341432039186687935647780430217282),(877,1026942225639629000),(878,59380607991888),(880,74961333870937287085834423),(881,51680804995104),(882,4464580488581228134432),(883,1121521666105204940),(884,127008023109713),(885,134156727500883),(886,1040449725517127863),(887,145657470096019569166547312004427082432546),(888,134156726853683),(889,3506270),(890,70728580477395094286598190),(952,129206576603281),(1041,1094495120471548102),(1042,13429788191944845393964),(1043,11678122033),(1044,1058459723563147310),(1045,1504246261309063238),(1046,183623744045126),(1047,196819561537603),(1048,196819561537571),(1049,125359158403281),(1050,1026937277300465809),(1051,113813011112078),(1052,136349106503729),(1053,13577587343758350671952),(1054,3383655),(1055,118761685926041),(1056,544999333499224152),(1057,2629935),(1058,1117019161626460249),(1059,51681073430560),(1060,932357836364718222),(1061,932357836364963985),(1062,238048025903136),(1063,3449209),(1064,100615380738099),(1065,3088753),(1066,1094495670428688586),(1067,3383599),(1068,120960977158227),(1069,1094503917638443206),(1070,238048294404128),(1071,1693419988130259032),(1072,3383390),(1073,3088478),(1074,1697887849535651878),(1075,2891870),(1076,51682952740896),(1077,3481959),(1078,3088743),(1079,563013731404709948),(1080,114852565067372739238002739),(1081,126453501706321),(1082,120960977592474),(1083,2028448957264014187371642338213922),(1084,544999332895195192),(1085,1914086473058533414),(1086,1035928531555958934),(1087,1135036313882042570),(1088,1058466873409683663),(1089,9298217483321558556876),(1090,1121529913046376658),(1091,68916704768359992030445718),(1092,114905274056736),(1093,8412692695292820635790),(1094,14631485535),(1095,120960977592518),(1096,1040440377856114857),(1098,11142315338119512449038),(1099,184175446065200),(1100,1657393389530579023),(1101,544992186069549104),(1102,13577348622738778431536),(1103,15200662103973997969440),(1104,8043712770668483002454),(1105,118209782169742),(1106,1396182408629731366),(1107,1441220604195176496),(1108,129207382007962),(1109,118211527385238),(1110,13892706350),(1111,102266998014131),(1112,1445688469694529562),(1113,1044962122311065775),(1115,118208238657678),(1116,118208238665881),(1117,1121523315976626377),(1118,720660613042978870),(1119,113811198836890),(1120,100065155137582),(1121,3514721),(1122,2892097),(1123,1445707163607105568),(1124,3481935),(1126,2842939),(1127,3416379),(1128,3468402261007605825568),(1129,1040449725382910154),(1130,3440734),(1131,1139531116141191322),(1132,65891733401725363133276192),(1133,14630903903),(1134,3481903),(1135,8486484158686758821927),(1136,15369715807),(1137,3383607),(1138,2066283061725987340310),(1139,1445686270402805782),(1140,3449175),(1141,3383639),(1142,3088727),(1143,2434149150677748508063339809095720),(1144,423364756406321166),(1145,1117010367546572857),(1146,1040432131183337622),(1147,1139536064883155144),(1148,1117010367546597430),(1149,120960977551547),(1150,3416445),(1151,1121496924475826326),(1152,13892845722),(1153,13893066912),(1154,113811266068650),(1155,1135006073687965820),(1156,11745362074),(1157,133606032556210),(1158,16309330098),(1159,66196621656208826298458254),(1160,12617998514),(1161,102816283836559),(1162,3468402265405652336672),(1163,120409073827982),(1164,120960977658069),(1165,11745312918),(1166,12550791318),(1167,113811198787734),(1168,1094504467595583658),(1169,73752592536779443454320793),(1170,3383631),(1171,2892111),(1172,3416411),(1173,120960977617103),(1174,1040432130981970062),(1175,1040443126635159694),(1176,7896143326083057901743),(1177,8929260079443331440723),(1178,138548934582331),(1179,563001633689305117),(1180,1035930179346415677),(1181,1089973374874959933),(1183,1135035759427665981),(1184,1612355193964904486),(1185,16309330130),(1186,102816149790862),(1187,113812004274351),(1188,3481969),(1189,1117010367009726510),(1190,138554371612844),(1191,14295900304),(1192,13872514559911175847992),(1193,1441182670238515217),(1194,120410080493651),(1195,86321998798998),(1196,118208037339289),(1197,103366643761203),(1198,1855549573843058744),(1199,102816753819802),(1200,3121529),(1201,226503422312480),(1202,2176941007069522403354),(1203,2176968029766798254106),(1204,2028404386284037923462673126932486),(1205,247607957051759260403119570950),(1206,2535571101611267883558907536539682),(1207,837748151007264784),(1208,113813011087406),(1209,11142315338119445266446),(1210,1117021357562339383),(1211,136349642858551),(1212,9150422825756194070571),(1213,819750797813686318),(1214,133054732320863),(1215,113261912252470),(1216,136353267253343),(1217,138552290541663),(1218,14631419999),(1219,11437445227251558113302),(1220,11585073225236054728730),(1221,11142297321521912561678),(1222,14020088512500852293692),(1223,13208332681418425950255),(1224,2941239),(1225,15772434587),(1226,129207784259727),(1227,15772434575),(1228,14362984543),(1229,1441218404903419936),(1230,1693419987257720888),(1231,96218408665131),(1232,1360165705768886314),(1233,13651108582383788974135),(1234,11476926618),(1235,423371354281492506),(1236,14698561738),(1237,1445686270402904086),(1238,2213861520664204410902),(1239,76472970801338835457925319),(1240,32644945174212514352021530),(1241,103915594293390),(1242,96218677321870),(1243,13355929156954310008879),(1244,1950091627960090666),(1245,100065155473462),(1246,113262180687930),(1247,119859250454586),(1248,126458467762271),(1249,128657491050591),(1250,126457662455903),(1251,1117005963661353015),(1253,247615211787421711076870914114),(1254,1711436585058926652),(1256,1035946125889749142),(1257,972895730905194646),(1258,1094495120404332698),(1259,1657393389530382384),(1260,3449191),(1261,1040449725315760270),(1262,96768768606350),(1264,114363102478511),(1265,120410617782426),(1266,99517681959056),(1267,1026942225236984008),(1268,51683221241881),(1269,3023159),(1270,12987070829527831322704),(1271,113813011087535),(1272,126456253759655),(1273,563001634427633696),(1274,10738679953),(1276,1094477526070509718),(1277,1094477526070542490),(1278,118761685827667),(1280,1103503417425625244),(1281,128656685744223),(1282,113261375381550),(1283,119311374598343),(1284,1585318751786762257),(1285,3023201),(1286,1094495120471548054),(1287,6775131975356348764950071230414920),(1288,932340789974253584),(1289,1094498968359362743),(1290,133056142303399),(1291,4612231017210527285304),(1292,51683221241888),(1293,127008761258150),(1294,51683221241935),(1295,68725584314442),(1297,127007620407462),(1298,1099011915513651410),(1300,14765744338),(1301,1441220603993653277),(1302,120409141239986),(1303,129207382007965),(1304,1630371791766306890),(1305,67963555842068352477073370509482319890),(1306,8929066404873313271962),(1307,1040449725517127830),(1308,1666456664415027250),(1309,13960339611),(1310,3407966),(1311,175925887434777),(1312,1612355193965133894),(1313,1139539913509396685),(1314,114363102445713),(1315,114363102011463),(1316,1089973926376063130),(1317,84122707042446),(1318,113809722359953),(1321,986402131606118542),(1322,120407261945998),(1323,560806112063896010167168761293248286703650),(1324,1099011914909311159),(1326,120407060521102),(1328,202317388111945),(1329,1121521666105114777),(1330,118761685827737),(1331,95667175669793),(1332,3473502),(1333,118761685459015),(1334,102815746965565),(1335,202317388120143),(1336,423388398657732637),(1337,8560329705972183711912),(1338,1094503914618151066),(1339,12986931214640310984736),(1340,51682952732704),(1342,563001636373659677),(1343,122105972343534686665277474),(1344,73450914497703847856029742),(1345,1094504467595583690),(1346,563013732344250460),(1347,129205234262173),(1348,194071050911824),(1349,120960977158287),(1350,423370803921633306),(1351,120960977182865),(1353,13893189830),(1354,10335993889),(1356,1441220604195176480),(1357,1121523315976364201),(1358,1139528365146578990),(1361,1121529913046130869),(1363,8929264583050610270409),(1364,1094477526137757862),(1365,13761721467540317995042),(1366,202317387915312),(1367,3724368744495445259213762556098501381221564482),(1370,14698151951),(1372,1585318752055582752),(1373,1089973376687325334),(1375,1441220604195110944),(1376,8929070911221921120426),(1377,14020088496555651727409),(1378,522480785271013458),(1380,11621872155385632800794),(1381,1062978719843696715),(1383,1026942225304133832),(1384,1094478076094898330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a1e4c3810ee1 0x1dd41e4808b070a 0x22e07786fd010a 0xf241b1837f1501) (w 0x22c3bc8321007a 0xe3423880ef0dfa 0x218446a86df13b2 0x2143ba877f0a3a)) (q (w 0x1e1c15c8867062e 0x1752045c0cd0c8a 0x146436384bf02fe 0x7f41bc854d0a2a) (w 0x29842c286d9075e 0x218437a86b10dbe 0x1dfc045878109ee 0x1dcc3bd87870572))) (q (q (w 0x1914066851d0eae 0x2992045c7850b3e 0x252c1ff871d05ca 0x2143ba83eb0ac6) (w 0xfc443383168573 0x295a18bc6450116 0x2184358851506f2 0x1e1c18b878109ee)) (q (w 0xfec3ab87730ef6 0x191415c877f0976 0xc6c42443178116 0x1df41e4803d058a) (w 0x20ec077862c86ff 0xe5c414837f0dfa 0xdfe04287750c76 0x19a4251800f05b1)))) (q (q (q (w 0x20fc1c2841f09aa 0x145427c85d70c6e 0x1dfc25d87730ef6 0x1bcc33688610d62) (w 0xe3604288d513b2 0xc2c1b083df01bd 0x108420f803d0132 0xdf437e883f070a)) (q (w 0x1e041f8838d06d2 0xfec1fb877f06fe 0xffc38e86f30cda 0x1dd41f585631296) (w 0x19ba15cc2b9010a 0xdfe3be8823135e 0xc5c1bf82b90ef1 0xfac04585631296))) (q (q (w 0x33404287750c8a 0xe9429783d88117 0xae64268680819b 0xc5e15e82c10821) (w 0x1a3a1bfc34b06cd 0xcf44f3438d85be 0x103e43185728793 0x11ca208c6310d91)) (q (w 0x23ac2b2462d9416 0x191c1b484730cea 0x2143ba808b0866 0x18ee03886d08acb) (w 0x1dd2322c381104d 0x1cec053808510ea 0x1e1c21c84450ef2 0xe8237ac08b0866))))) (q (q (q (q (w 0x167c05d43a1876a 0x19d437484728f0f 0x1ddc042877510c2 0x2143b887748dd3) (w 0x282437e847306d2 0x1e12414c8610cea 0x20fe32f883b8b3e 0x11cc41f88290f01)) (q (w 0x1ba437a88610cea 0x18341e146e98f06 0xf0e1f582e50c7a 0x20ec23283fb05b9) (w 0xf0c3bf88610d62 0x15f43b9877b09a6 0x1dd40458779086a 0x2a9c3c343c3810a))) (q (q (w 0x18361f5877d05ca 0x11dc37a86691075 0x27f423347878efe 0xb6400784a30976) (w 0x17e431886270d92 0x1dec3c382c705e2 0x10dc37a857d0ee6 0x2143bb808b086a)) (q (w 0x28f435f847707d6 0x119e3bf88d513b2 0x1e1e1ff8a650e39 0x1e04242860d08cd) (w 0x1dd43bb86e90786 0x1de43c186f5010a 0x12bc18380ba8787 0x18362cf86f488cf)))) (q (q (q (w 0x1ba62fc86270019 0xf441b48a470df9 0x19d433084731412 0x2143ba88610de6) (w 0x1de43c183c30716 0x11cc1bd86e89053 0x218437986750cc2 0x1ba604287730ef6)) (q (w 0xf1c414860d1295 0x20409843c38786 0xc64549460d946e 0x1df43068395058a) (w 0x18f40a4830505ca 0x171424283d9096e 0x2143ba83c305ca 0xf0c54e85648b8b))) (q (q (w 0x15962e287770dea 0x10cc306c3851451 0xca2414c3c30116 0xb1c37484af0a86) (w 0x198423983d10662 0x218437986750d9e 0x22c414859f0f0a 0x17143bb84990dea)) (q (w 0x2a743c18565090a 0x2a22194c6f50b8a 0xda4275847309ea 0x21a22b2c6470642) (w 0x12ec2b287810cbe 0x2143ba859f0f0a 0x1bd41e1808b0866 0x1e0c194877f0906)))))) (q (q (q (q (q (w 0x17161a182c48acb 0x290c162807d1155 0x1dd4219877d0c8e 0xb1c4474647810a) (w 0x191c3c084770cd2 0x252c1ff89190e3a 0x1e0c219859f0f0a 0x1bd41e180850eea)) (q (w 0x159419484830efe 0xcfc46943298116 0x224414b859b0686 0xb0405d86e10a6a) (w 0xb942cf877d057a 0xb143228518852f 0x1bb42cd839709ea 0x19ec31289490aa6))) (q (q (w 0x18f41b484730d02 0x1cec219877d052e 0x1e1404587790876 0x2143ba83290b3e) (w 0x156c05d42978dea 0xc0c18280cc8787 0xa5c2ac83c30c7a 0xca4172859f0efa)) (q (w 0x33604287750dea 0x186c23982990ae5 0x235443088c3109e 0x3344bd82978de6) (w 0x33637a859f0f0a 0xb9406683eb0f0d 0x167c3c280850eea 0xc9454140cd8dea)))) (q (q (q (w 0x9406482bf00a6 0x1372029c4d308fe 0x1b2423d81830a1a 0xdec2fc86310bb2) (w 0x230c427869f08e6 0x1bcc46a8a3d0836 0x252c02987810dd2 0x1dec24c80cd0eee)) (q (w 0x15f404287750ee6 0x10d421b83290a3a 0x167c3c2808b0ef2 0x218c0c140538dea) (w 0x11cc1bd86310d92 0x7f42b740c990ce 0x16cc11c82a9019b 0x186c44f81c1038a))) (q (q (w 0x18cc46a8861109e 0x10d421b846507f6 0x1dfc25d80c90976 0x10d42cf878500a6) (w 0x1dcc3bd8779086e 0x14742be808b0eae 0x19ba029c6f50652 0x14c194808b0866)) (q (w 0xa6651d88d68193 0xd944338a091421 0x1df414c82c505c2 0x2143ba80530dea) (w 0xa641cc892a8533 0x14c194808b0866 0x2a7444480850eea 0x146a14cc0c90dea))))) (q (q (q (q (w 0xdf450483c39416 0x156e37e88270aa7 0x294c1628323106d 0x24ac3be8399007a) (w 0x167c3c284bb0ab6 0x1bd4194808b0866 0x1dfc042877500a6 0x1bd40648a9d0532)) (q (w 0x3261c583d280a7 0xb9414cc40914c9 0x156e1c583d08653 0x1cec2b2c0a306b1) (w 0x2143ba808b0876 0x2a3c3bc805314ce 0x3a439d808b0866 0x14e0298a6700a6))) (q (q (w 0xf72042c86112b9 0xc2c134408b8976 0x191603d80dc87bb 0x1082323c15309bd) (w 0x178c0b0465f8136 0x29c43c846698b52 0x19be05180b10e7a 0x10bc1918a790f19)) (q (w 0x9ba370c66f0866 0x1b8450c46e98b2e 0x9d413787888dc3 0x1dbc46081aa8ddb) (w 0x282237ac1b10376 0x1bf601c86ff10ce 0x282439e80f30dfd 0x218450c86750876)))) (q (q (q (w 0x1b843c886fd01b6 0x243c06f466f8cde 0x1e443c780b10646 0x26ec4bf845908b6) (w 0x9ba337c66f0dc3 0x16c03346fd82da 0x60404483b103f2 0x2fc05e8421027a)) (q (w 0x173c2ff82a90556 0x9ec34086750c4a 0x19e1b9878c80b7 0x16c23883691476) (w 0x1e243c8843b0cde 0x28c05780b10e7a 0x1b843c987590132 0xcd41d885da8113))) (q (q (w 0x2fc05e813d0302 0x2fe01c8618817b 0x3bc07486ff0e7a 0x13bc3cc418181c2) (w 0x1bb20fcc4f509ee 0x19ba19ac2ab157e 0xec60c083c711f2 0x1e7c0fc86850669)) (q (w 0x6040dc83b10b3e 0x54c0d041f986ea 0xec631285f7066a 0x10cc21c842f0f21) (w 0x6400b81f88b9f 0x218444f41f98036 0x1a1613d88468bb7 0x7e60fc80470f19))))))) (q (q (q (q (q (q (w 0x7e60fc80390dfd 0x1bb614584451229 0x23023abc59f11f1 0x8fc3ce41f983f2) (w 0x1a042e784708ef7 0x1c7a1d8c1810762 0xffc22485cf80fa 0x227c337892507d6)) (q (w 0xec43cf859f0f3a 0x7e43c7802f0302 0x6e400b801b1376 0x1bfc023878d06ea) (w 0x5bc13941f98072 0x1e062cf879e8efb 0x2afa0fcc1f91181 0x173a3c3c439118e))) (q (q (w 0x173e3ce88f907fe 0x13ca044c1810111 0x6e44eb482988fe 0x5cc0b687990ede) (w 0x5cc139483b84de 0x1bd433f8334907f 0x19bc2e7859f0f3e 0x38406f86e10042)) (q (w 0xd8c0fc808901b6 0x384337433583f2 0x1bd60fc808901b6 0x1cf40e3844511a1) (w 0x38407a80f10dfe 0x8dc4b6858a9093 0x23f415482ab027a 0x11c434086770c4a)))) (q (q (q (w 0x3843c987590f16 0x22406d88490e3e 0x21d43c8467783f2 0x213604484330872) (w 0x1c7c1fe83f90ced 0x2240fc80db1092 0x3cc41d86fe8cef 0xa2c13e873d0f12)) (q (w 0x19ec4a4867704ea 0x38437a884d08e2 0xda40fc808901b6 0x173c3374335866a) (w 0x1e7c37ac59f0b9f 0x36c07080df066a 0xcd637081f90112 0x36c07085cf01bd))) (q (q (w 0x275a2e7c08903f2 0x1e6415585b78b6e 0x10bc37f8327038e 0x10e439e879101e6) (w 0x1b8433b8433088a 0x22406d80e10cde 0xcd43c6837303f2 0x37a2e7c5cf0f02)) (q (w 0x22406d80e10dea 0xcc1d8466f83f2 0x5b41ba876f0372 0x3cc13786ff0042) (w 0xa2c13e873d0f12 0x173c13a866f0f3e 0x36c37083350f1a 0x1ae2044c1f90112))))) (q (q (q (q (w 0x16220fcc3ff047e 0xcd614282a903f6 0x6ce0d981b50b51 0xec613b82370551) (w 0x9ca2e7c31b1095 0x19de137866f8402 0x16ca35cc7950221 0x10ec34546e1847a)) (q (w 0xefc1da85368d17 0x1bd614a826e877f 0x1dbe07781b90f0d 0xe721dfc47f077d) (w 0x4d40d743b5876a 0x4ac258483b936a 0x212e02583649093 0x6b20c1c4110305))) (q (q (w 0x12ec37244118086 0x21b425246e58376 0x155c29c484d8ae6 0xb8416241e783ce) (w 0x219e47b842c90c7 0xef616283bd0859 0xd9c41980170855 0x15ea215c32306be)) (q (w 0x174c31f48338a7e 0x21b64c884a68c7f 0x682444c113035d 0x22c4155488f8bee) (w 0x3840d889649127 0x22d611889ac9163 0x23060c682010539 0x9cc13a81d11169)))) (q (q (q (w 0x88413948c784de 0x8c447248cb835e 0x235e47382ac91a3 0x10c421783b7159d) (w 0x278448cc2fb11cb 0x8140f5492b93de 0x20ea49ec53d0a6e 0x92407c494b803a)) (q (w 0x259600e81ae92bb 0x9ec11888e70551 0x27bc172883a91cf 0x25ee06d801f003a) (w 0x26144c8c0b101b5 0x81429e49ad808a 0x25aa4d7c39b0a6e 0x7ac29e49bb82f6))) (q (q (w 0x259a4d7c39b135e 0x8a411381d10456 0x27260b68a4892cf 0x1c403e88d10e49) (w 0x6bc0d8801d01be 0x116c22e87cb035a 0x76c02289ad01c2 0xbf41de49cf92fa)) (q (w 0xef61f483e313c6 0x273c3d180b31391 0x273e107898508ba 0x275400d8021035d) (w 0x11743e58985139e 0x2c44c249cf88b6 0x71c2db8abe93bf 0x279e070837d0b6f)))))) (q (q (q (q (q (w 0xffc4c089c712a1 0x279c38249519302 0x280c22e87a3135a 0x3cc473874293cf) (w 0x6c40d549f781c2 0x238c010861b055a 0x8c42288219085e 0x44c4d680e101f2)) (q (w 0x1f43928071139e 0x1f2c4ef804501be 0x1f6c4c2845d08b6 0x1c943d189f713ce) (w 0x1c422d87cb00fa 0x273c089804501be 0x279e22e89ad13be 0xd140c780c30059))) (q (q (w 0x13bc0d5842f0046 0x27dc4f3832702e2 0x44c4d689850f46 0x1f43928071139e) (w 0x1f2c4ef804501be 0x231a016c45d08b6 0x1f4392802d02da 0x277c02280df00e2)) (q (w 0x38422d845d0f96 0x114451402d935a 0xb44bf89df0187 0xb622d845d0f96) (w 0x24aa4d6c12f044d 0x1f84472492b8646 0x37c1ef843091cb 0x239419189ef0096)))) (q (q (q (w 0xc8c4f789e105f6 0xbee058802d08b6 0xb4025801f01bd 0x2640e888b091cb) (w 0x28c3a380af0f4e 0x37c00e80dd0356 0x116417d802d0096 0x186c41e89409163)) (q (w 0x8ac4ae87f7055a 0x6c402888b1044a 0x6bc41d81ab0226 0x228417280a3003a) (w 0x23944f789e1058e 0x12c06e80df01c2 0x116417d845b0fba 0x8441d48b1805a))) (q (q (w 0x23961b2836305ca 0x76c4aec53d0fe9 0x1ca403888d103a2 0x5b43d3879100fa) (w 0x27bc1ef81710902 0x12c040883b0042 0xbec3ee88b1005a 0x6c4070845b08b2)) (q (w 0x235e11888d6939f 0x27bc01081af0226 0x12c0d889cf05ca 0x1e4403e872900e2) (w 0x116c3ee88b10102 0x384016845905f6 0x129c23b895c939f 0x8c410c860110d6))))) (q (q (q (q (w 0x1e4403e872900e2 0x228416387f30226 0x7ac0b8848107be 0x27bc1728135020e) (w 0x12c0d681ab0042 0x20401689cf128e 0x116417d87dd1162 0x21b410d413588b6)) (q (w 0x4d44bd486d88ee 0xbec3ee88b10102 0x116c22c802d0096 0x4d6023837e805b) (w 0xbee446898505ca 0x12bc25b81490261 0x22c646d80dc86ff 0x2234118872900fa))) (q (q (w 0x1e9c473874691b7 0x1f405787290146 0x236406e80db00e2 0x2364076872891b3) (w 0x47446d88b100fa 0x27040168779111a 0x20445842fb85f6 0xbec3c848b1911a)) (q (w 0x138a17dc4591162 0xd1428548b188ea 0x17be2f7825c91b3 0x7440ed82730f45) (w 0x239e4ef80d891b7 0x25f446d81b911a1 0x6438289d501d6 0x22439280390036)))) (q (q (q (w 0x239c038808100fa 0xb43e5877513be 0x3ae22e845b05f6 0x3aa468c2e5096d) (w 0x24641b140eb808e 0x264417d48db86ce 0xb8c16240eb81d6 0x239e172837e85f7)) (q (w 0x1de42d284f30fe5 0x8922d2c02d08b2 0x4cc083814503de 0x16943c889199576) (w 0xb1c45082e50906 0x7404c83c706ce 0x2bc22c87a7003e 0xb407580cf0162))) (q (q (w 0x9ec13045a58a3a 0x25ee0dd819e92bb 0xb43bc861111ba 0x1fcc0ad895d08b2) (w 0xb422c87790132 0xf8c20187f6939f 0xb1404783970976 0x13bc23a84f50686)) (q (w 0x4744e7808f89e6 0xda445582c71142 0x23841e38a3b06ce 0x1d1c3bc801f003a) (w 0x2c422c87a70146 0x2bc01680eb019e 0x22ac1b4808e93cf 0x273c0898966811f)))))))) (q (q (q (q (q (q (q (w 0xd9c16388a1011e 0x2641e380e11476 0x1d1c00f801d11c2 0x1e4405787a70146) (w 0x3ac06780b113ce 0x11642d287f508b2 0x45c4b5408f8162 0x178c2d445a5823e)) (q (w 0xabc35a82d89143 0x23860dd88d68d6b 0x2224b3c3410705 0x14aa4b5c08f1146) (w 0x38447049cf8d7e 0x23c191890e91c3 0x279e2fb819e921f 0x474075807111c1))) (q (q (w 0x116439448e192d6 0x1de622c877892d7 0xb4487896b11c2 0x76c10a48e180fa) (w 0x23c47080de921f 0x124c1ec87fc91c3 0xc8c4ed49f78922 0x6ec11885bc93fb)) (q (w 0xd9c1ef865b0f5a 0x1dfc3cb807101c2 0xc8c4ea807d0e5e 0x37c01688a313fa) (w 0x16f604780eb11c2 0x1152463c0e1118d 0x1a9c31284558376 0x231c4df815b09c6)))) (q (q (q (w 0xca44b5830b01c2 0x1c44fb83650676 0x270c23a802101d6 0x23c451837f064a) (w 0x27044ed802d05ca 0x1e42194c8e10b7a 0xb43bc496b88b2 0xca44438a368ef3)) (q (w 0x276c1b2896b0ef2 0x27dc2de89c105ca 0x23e04788a311c2 0x1f42194c843033d) (w 0xbfc1f345bd88ba 0x21944ce4779860e 0x37a421c981138e 0x208a432c08f13be))) (q (q (w 0x15c416283eb05c6 0x74429d853f0782 0x16f44c089c7042e 0x10b4040897f00e2) (w 0x33c047898513c6 0x15ea443c0eb10ca 0xb141e0853b115e 0x1b9c41184a905c6)) (q (w 0x1a84302884f110e 0x11d424084e30d4e 0x10b404085bd135e 0x56c129830b13c6) (w 0xc9c501802d140a 0x219407580cf0862 0x1c921e0c08f130a 0x13dc27046a188ba))))) (q (q (q (q (w 0x8c410b86010d46 0x261417188671306 0x1a8407580cf00e2 0xb4502815b00fa) (w 0x2044bf897d03b6 0x16f437383e110ca 0x4744364887811e 0xf841638887138a)) (q (w 0x16f40168a050dce 0x25fc4be81db00e2 0x21b604788650102 0x261443389511305) (w 0xb8c1bf48678b7a 0x138c23b89c510ce 0x180447186a30d9e 0x76c43689c7042e))) (q (q (w 0x56c1e0897d090a 0x25fc038802d140a 0x278c03e86a10102 0x10c41938a030616) (w 0x261443280eb019e 0x231c4de43c1811e 0x261421880210782 0x25fc07580cf00e2)) (q (w 0x219403e86a10102 0x47436143c1811e 0x1b0c1bf89c48d87 0x5cc361ca03090a) (w 0x7440f6820104de 0x33c038802d140a 0xe14040897f01d6 0xe6c4be886507be)))) (q (q (q (w 0x7b604789850782 0x3ac07088e312c5 0x1334088486784ea 0x15ba266c8f7051e) (w 0x260c2a0898d12c2 0x44c25984b9099a 0x26044e388670432 0x10cc13a85bd130a)) (q (w 0x8362cc820c8967 0x12cc43389871389 0x12ce0168a05138e 0x41c10384cf0af5) (w 0xaf4259837f053a 0x314106859708ae 0x840b48485085e 0x7b4139826d02e6))) (q (q (w 0x3ac0678071005a 0xf7c1ed808112fe 0xe6c4be839510ca 0x7b604789850782) (w 0x281421783270d85 0x3ac0678071005a 0x26f40ed83df070a 0xf041cd897d03da)) (q (w 0x2194040897f130a 0x64c01140cf811e 0x11dc50141938316 0x164c1bf84eb138a) (w 0x14b42a084751306 0x85c2fe86bf0a56 0x1c40168981138e 0x26f40ed83df070a)))))) (q (q (q (q (q (w 0x25fc1cd897d03da 0x33c21388650102 0x33e04789850782 0x167c4c1827d1169) (w 0x76c06780eb01c2 0xe6c4be81ed137a 0x25fc03889850782 0x219403e86a10102)) (q (w 0x15e44c0408f811e 0xe142a0822707c6 0x69429685290226 0x184430788dd0d82) (w 0x23c069802f04ba 0xb4502815b01d6 0x74443e40cf84fa 0x23c069802d019e))) (q (q (w 0x33e4e2847701d6 0x25fc4c581db0bdd 0xbc0ad827d019e 0x27140168a05011e) (w 0xf9c20580f8819f 0x263415e898105d2 0x10bc21980c508ae 0xe5406880390036)) (q (w 0x23c07580d313a2 0x9bc13a89851306 0x260c06789bd01a2 0xe1429686bd0dbe) (w 0x23c07580d313a2 0x644be89c508ee 0x74448941ed811e 0x25f406789bd03da)))) (q (q (q (w 0x260c075808f01a2 0x7b643f842e819f 0x13c2106c019011d 0xf0618f842f068a) (w 0x13b4213c1910a15 0x344106826f0782 0xe6c0678a030906 0x23c07580d313a2)) (q (w 0x2654501420d930a 0x27441cd8483019e 0x3ac04780d3130a 0x54c2f781a4819f) (w 0x25fc08e81db019e 0x8344de827d1232 0xb4502802f1306 0x27441cd897d138a))) (q (q (w 0x261404780eb01a6 0x12941f58416819f 0x180443584bb1086 0x4744c089c7042a) (w 0x25fc0ed8a05138a 0xe6c4be802d1232 0x23c07580d313a2 0x33c2cf89bd130a)) (q (w 0x64374842e841b 0x23c07580d10036 0x33e1068985019e 0x26f2106c45d0e09) (w 0xaac13a8abf04de 0x6407580d101c2 0x281401c820d0372 0x12e428b43c1805a))))) (q (q (q (q (w 0x280c24284f70962 0x1b9c17183e6882f 0x105c2778345058a 0x215c4a481a30226) (w 0x16841e0861b0c42 0x16f4069802f0afa 0x6f44ea8019019e 0xb45028039041a)) (q (w 0x3442188395085e 0x3ac04789850036 0xb8c14c80f8805b 0x260c47b844d08a2) (w 0xe406785bd005a 0x261407580d1085e 0xe32016c08f0036 0x11c01640cf9156))) (q (q (w 0x7cc43b402d811e 0x29c228842e811f 0x34e0a9802281a3 0x236a075c3690a31) (w 0xedc217420d8646 0x223214cc65b073e 0x26821c6c02d0162 0xedc1cf43c182a6)) (q (w 0x1f8402388da873f 0x2664446838d0646 0x972016c02d08b6 0xbaa13fc1d304fe) (w 0xcfc27942eb85fe 0xb441ab433f89da 0x6962f981a4871b 0xd5220bc02d00a5)))) (q (q (q (w 0x6ec28b444d86e6 0x1336059826e8967 0xcfc276842704dd 0xc0c182857a884f) (w 0x15e64dc859c8607 0x225c416459784fa 0x13cc276830b09ea 0x2cc139459986e6)) (q (w 0x17be00b81aa8b7b 0x9ba2f9c0af04dd 0x176423e45fd8bde 0x14e435b820a8c1f) (w 0x184650d82e68417 0x12c2350c47f096d 0xa4c56046bd88fe 0x59c28384ec8d87))) (q (q (w 0x58c4d9826e8dd3 0x52c0a281a682c7 0x10e421d8754834f 0x1d4c1ff87189087) (w 0x219e21d873e90cb 0xd4a436c68908f5 0x2bc06d43538622 0x221e05788a290ff)) (q (w 0x2236040801901bd 0x210c3a384450ff1 0x36c00c826e9087 0x11dc3cb4897815e) (w 0x22be186867c9157 0x20b245ac28f04d5 0x5bc27948c79192 0x1bae29f86ea91c3))))))) (q (q (q (q (q (q (w 0x6ec47bc4bb0a2d 0x1b7627b86dc92a3 0xbf618382fd10b5 0xd8a4b0c5f50345) (w 0x8c437149638642 0x21ec534496b81da 0xc14268487b88ee 0xfc41f9873492fb)) (q (w 0x26061ff872692ff 0x14ce102853303dd 0x26064bf89810fd1 0x1f2a4c1c3111035) (w 0x1a5a4c2c72507e6 0x1cc24c3c3e105fe 0xfcc399498b87e6 0x265600c81a8931b))) (q (q (w 0x23924ccc1ef0445 0x26540d648e58092 0x5340a481ac932b 0x26860228944933b) (w 0x23ba4dcc2d10c29 0x23be24582af0592 0x104a034c069012d 0x1962209c2bd0582)) (q (w 0x117c06446598926 0x8d623082348193 0x1a6a4dec45b13d9 0x3a4376469b891e) (w 0x1dbe22c876e8ddb 0x1a42477c2d111dd 0x12344b64691857a 0x1e1e22c878692db)))) (q (q (q (w 0x18a22d2c0fb0b49 0x117c2ad462988b6 0xb6e20382da8ab7 0x2ae2226c45d0899) (w 0x117450e49bf88ba 0x7e607681f89383 0xd5a02dc09b00b5 0x116c16883750066)) (q (w 0x1adc27385389387 0x2716219842c89cf 0x128a4e3c18510ed 0x3c09149df88ee) (w 0x27f616884a493db 0x27fe3ed82d11029 0x17ba501c0210b1d 0x286c26845ef803a))) (q (q (w 0xdcc4dc4a058962 0x205425d88209423 0x277602289dc943b 0x131a510c07b01b1) (w 0xb3433e40c18182 0x13b419f850a859b 0x204425d881c8cfb 0x203c25d8818944f)) (q (w 0x290e4048110946f 0x163a308c611096d 0xc442714a47864a 0x26e61ba89b8949f) (w 0x892528c3090021 0x7a41054a5380fe 0x295e1c585268417 0x44252dc4910221))))) (q (q (q (q (w 0xee42604a5f83c6 0x29960bd815c8773 0x15ba30bc5d50c2d 0xe6c29b4a678976) (w 0x29c6056842e8a6f 0x9ba32dc3270cb5 0x29ee1398a5f0522 0x26ca540c0f70c65)) (q (w 0x9ae1358273002e 0x2a2633e818f09d9 0x88a547c14d1409 0xe144e24a91825e) (w 0x10843758588952f 0x1bcc430866d0dbe 0x1bae0ed82168b13 0x90e121824714b5))) (q (q (w 0x296254ec28f04d9 0x844ea421d843a 0x1cb40884a9f803a 0x2a963e881109543) (w 0x2ac63e9811d0f19 0x2ace3c4815b0f31 0x138255bc7fd0221 0x279c2ce4ab98616)) (q (w 0x1e7408e881293cf 0xef61cd83bc957b 0xbfe17f83071045 0x208c2548323130d) (w 0xbfc16286db0d5e 0xe6c21689e313aa 0xc1e4dd819e85ff 0x2294251853f0de1)))) (q (q (q (w 0x213c2da89d90ade 0x82c2bb8a588d5f 0x15de0a9819e8417 0x86a378c1bb0555) (w 0x57c12e498783b2 0xb44188880e82bf 0x1b8a4ddc35706aa 0x26ac22a46e38466)) (q (w 0xb443049ab8462 0x135427587e49583 0x2b1e185847509ea 0x54c26d84f30fc9) (w 0x220a566c30b08ea 0xda41b987cb0d22 0x1ec01c80dc8d23 0x372569c0e1159f))) (q (q (w 0x18c256ac07b0096 0x8fc51f4ad7887a 0x2b6e19087dc95b3 0x1c1a36ac2850da9) (w 0x2b4e077872715a6 0xa9c1558ad911e6 0x2b7e2be85a095bb 0x1e940b78a890bf9)) (q (w 0x2b862be827504fa 0x3843938ad50f95 0xaac56c837311e6 0x2524312851b054e) (w 0x2b563f48a690b3a 0x10d420f838908f9 0x1aac3ee85d90a12 0x13ac41283210d52)))))) (q (q (q (q (q (w 0x13d456381850f96 0x145c1bd837906e6 0x1bcc4a4866d0a36 0x11d43ef87b914d2) (w 0x18621c4c02d0fca 0x1c1c3a28509807e 0x1aa607080ef01d2 0x146c28b8379138d)) (q (w 0x2b8e560861a95b3 0x2b960778acf0e0d 0x2b763f48ae315b9 0xe22573c0e1112d) (w 0x1fa425d8add15be 0x2b960708ae495d3 0xb42ce86a910b9 0xde416e847095d7))) (q (q (w 0x2bb61fb83fb0c66 0x150c1bd83790c65 0x213c576885f10d2 0x1bcc46a89491186) (w 0x11f456f802d14d2 0x8e415280f70d12 0x1d843ef87b915d6 0x2ba40dd87770fd2)) (q (w 0x2bb40fe85b295d7 0x230c42785730ade 0x29a437988d51292 0xa8c14f8ae1005a) (w 0x1d843ef87b915d6 0x1fa425d87e508ea 0x6ec3bb81c50382 0x16542fe4ae995d2)))) (q (q (q (w 0x18c2575c16f09da 0x17f2576c3f707f6 0x13b433e8a890322 0xfc0d5419182de) (w 0xd8c0a98ab895df 0x286255cc0430356 0x2b641fb885f0766 0x2b5415681f7047a)) (q (w 0x1d843ef87b90d52 0x2354427859d0c4a 0x1fa425d851b06f6 0x15ca56aca691292) (w 0x2bce1568af188d6 0x8fc113807b0e4d 0x4743c78af30456 0x2b543bb819f0226))) (q (q (w 0x12ec28b851b09ae 0x29a446e89490fd2 0x2354427859d0c4a 0x1b2a26bcae9005a) (w 0x7f42a78af581ee 0xaa42b9856f07ee 0x21a427c8aec95ef 0x2bb653489490a2a)) (q (w 0x14441b98ab90f95 0x8e40818aed06d2 0x1ddc38386a915ee 0x6ec0e381c1038a) (w 0x189442784d70362 0x29a42ce88d50d46 0x11dc3b087df0f72 0x15f43f484bb15d2))))) (q (q (q (q (w 0x2b9a26bc5a1005a 0x2b9e15382ad04ea 0x7a4574c5911221 0x1e9257cc8f314b2) (w 0x27d257dc8a715ce 0x3a457ec745014a 0x67a57fc2a901c2 0xd2c2794b0182c2)) (q (w 0x67c0d18153005e 0x1e3c08e859d0bee 0x1aa4393877715ca 0x1fac55f80e101da) (w 0x2c0e27a869295cb 0x218435884750a2e 0x157c56d4b05805a 0x109c2cc80990f96))) (q (q (w 0x67c0a98acd09e6 0x1ddc3f5849b093a 0x11d426b859f0322 0x1bcc2fb866d160a) (w 0x2b943d2802d0b3a 0x167c5718475005a 0x2e2566c7e509ae 0x2b0e43086df1586)) (q (w 0xbc42cb81d712d9 0x2b1c276882d02a6 0x11d43b087b909ea 0x1fac0168a691192) (w 0x2aba563c4d70b3e 0x2b1c28a8a610936 0x1ee43f383870f96 0x29a446489490fbe)))) (q (q (q (w 0x1f943ee8691005a 0x11d424c84d70b3e 0x3dc0f8815e870f 0x147423e86890bd6) (w 0x1f743488869070e 0x2b0c21c8441087a 0x1d843ef859d0b76 0x7140e0802d0932)) (q (w 0x2b8c15481910f4a 0x6ec3bb8ae10d52 0x135c2cf87eb159a 0x27321c3c4750fca) (w 0x186c13e8abf08d2 0x126e35889d70dbe 0x2ae40e481cb0b55 0x1b64150866a8d23))) (q (q (w 0x2b1e27b8439139a 0xd8c56383230fb9 0x1a443bb81a3005e 0x1c1c24d87a503ce) (w 0xdcc1be849d0f96 0x145c530836906f2 0x17dc3518afb13ae 0x29a430d86b10dbe)) (q (w 0x1f7c3dc88610b3a 0x13dc016856308ea 0x1f9c26b859f0fd6 0x2b4a348c38708ee) (w 0x7ec34d4ac781da 0x161c1548441087a 0x18ca566c4f7139a 0x1a6a569c441087a))))))))) (q (q (q (q (q (q (q (q (w 0x2a1450c8379075e 0xa1407b8ad30172 0x1ac436f8a61159a 0x2b3627b88610c36) (w 0x2ae63e583691571 0x2b6e0fd8af50a99 0x6ec3bb86a91599 0x1ee41c384770d22)) (q (w 0xb42b187610fbe 0xe1e26b859f0fd6 0x5dc26bc1530cf9 0x29de1fd8a768d23) (w 0x22f2566c44115ad 0x55404c85b3045e 0x151c2908597134e 0x2c0c2c34ad784fa))) (q (q (w 0x10f4581858a960b 0x2c140fd8ad70a9a 0x1f7c2b188610dbe 0x1a243f284750ec2) (w 0xe1c23c862b0d8e 0x22f2315c27d005a 0x1fa411988bd8146 0x1c9c3bb87450c56)) (q (w 0x38407686a901d2 0x18ae5718afb157e 0x7ac0a9810b0cf9 0x2b5e29c81d104ba) (w 0x1c1a315c62b0f49 0x38407780e915fa 0xa2c543874495fb 0x2c1e57e82ab04ea)))) (q (q (q (w 0x18ae3f2862b15c6 0x2c260c881bb0eed 0xaa40f8805902bd 0x70407b87770d52) (w 0x1d843ef802d0376 0x265202cc27d0bd6 0x2c2e479815f825e 0x1a243158ae300b1)) (q (w 0x1e92586c38708f2 0x15f423a8b0d1612 0x2662315c62b0fca 0x22f43a24b098a3a) (w 0x2c36560849a917b 0xbe44344b0f8c56 0x3dc569837b0dba 0x27342c382a903f6))) (q (q (w 0x2b0401686df0d52 0x13dc3b087df0f72 0x2c3c588c1bb0eee 0x1e9413e8ae30c56) (w 0x2bf458882aa961f 0x2c3c571862b1627 0xdec0a080c0962b 0x1f7c57d89d70a2e)) (q (w 0x11c258bc4f70ec2 0x1f7255cc9bf1572 0x2ae4219843914e2 0x17f40a984e10616) (w 0x6ec0e387770e0e 0x29a43518b170362 0x19d43588afd09ee 0x2c5e2b18ac1005a))))) (q (q (q (q (w 0x57c459812f151d 0x1d1458b85a0951f 0x9d414282890516 0xe1c5718b0f162a) (w 0x49a315c62b0afa 0x49e0cf81a1000e 0xe1c3f18475151d 0x2b8c1564b0f8b3e)) (q (w 0x167c58788f3162b 0x2c5e31587eb0d52 0x21b258cc00b0249 0x9dc08980f7121e) (w 0x186c0d882a9132a 0x235443086e30b6a 0x1aa4587878f11e6 0xb41c387610fbe))) (q (q (w 0x18ac3f5859f0fd2 0x22f4393486d8f4a 0x6ec2cf8adc8e4f 0x18ac3f5886d0eee) (w 0x16cc2628388917b 0x1a2445e827904ee 0xe1c3b087df08f2 0x6ec3d2859f0fd2)) (q (w 0x18ac3f5886d0eee 0xd8c00a80548713 0xdcc1be87cb0e0e 0x5340a8851b06d2) (w 0x44c2588a050972 0x17dc44a819f005e 0x56c430859d0d62 0x21b43bb81bb0712)))) (q (q (q (w 0xe1c3f184750f4a 0x18ac3f5859f005a 0xdcc1a487ca8713 0x2b041a4c89f06d2) (w 0x167c3f4802d08ea 0x18ac3f5838915fa 0x2bac3bb486d8fca 0x1f9443681b10376)) (q (w 0xe2431587eb08ea 0xfdc2a1856c90db 0x28ec13748bd95b2 0x12c4089819f02a6) (w 0x16742fb88bd0972 0x8f413a87cb0fce 0xdec1b98af90472 0x227c57382ab06d2))) (q (q (w 0x2b0430d86b10d9e 0x1f7c3dc8b170eee 0xe1c3f184750ec2 0x2bf42cf87e9005a) (w 0x2b6631587eb0712 0x229410b85dd1631 0x15bc0fe85210b52 0x7140dd81c115ee)) (q (w 0xfdc04788a495bb 0x13844348113065a 0x143c28984b11572 0x1a8c56e84b90986) (w 0x1ee42ce8a690c0a 0x2bf401687610fbe 0x1e3c0e281c110da 0x17f40a986cf0cea)))))) (q (q (q (q (q (w 0x2b0430d8aff04ea 0x1f8c54788f30fd2 0x1c1c2cf8475070e 0x1ddc1c481b1038e) (w 0x18ac3f58ad90376 0x3a40768726811f 0x9dc370438781c2 0xaac2c6838984f2)) (q (w 0x2674502462b8376 0x1a4458046e18962 0xfdc3184691833e 0xb457088468e4f) (w 0x21b6354859f0fd6 0x1a74024899f09bd 0x12e428b86b10c22 0x272a4cfc8b3025e))) (q (q (w 0x10e4220843d06e6 0x28c44e689d714c2 0x188434e88fd1292 0x9f455f849b0c3a) (w 0x12fc0ae449b89ee 0x145c26f82850512 0x186c35886a30556 0x57627b886114d2)) (q (w 0x572135c16d04d5 0x13dc4cf87e30936 0x1fac354886d0fca 0x1f7c3dc859f005a) (w 0x5760ca808f0ec2 0x2b5224dc4290fb9 0x57454787e3005a 0x167c58687ea82bb)))) (q (q (q (w 0x8bc1168a648d3b 0x1a8c57d82ab09be 0x1f7c4308a690c36 0x1a7427b808f0ec2) (w 0x1fac354886d0fca 0x1e3c0ca859f005a 0x21b601686e28d3b 0x1e3c34e87e90d52)) (q (w 0x14a43f3415d82ba 0x88c55481d10d3b 0xaac089822b0b02 0x1afc30d819f15f6) (w 0x29a451e886111ba 0xb44f987a5011e 0x13b40a9820f070e 0x28624cfc77709ea))) (q (q (w 0x2b34318824107f2 0xa242e881030c0e 0xbdc1bc8141050a 0x145c28c8afb0556) (w 0x29a443089490c36 0x158c3b087df0f72 0x267c303c387005a 0x157c3ee499f841e)) (q (w 0x109c1858099015a 0x1682056c57d09e6 0x267e2be815d133e 0x2642cc83590f95) (w 0x76c2cb825f02a6 0xb1c29f8ad70fce 0x2b943f1837f160a 0x3a43d287070e8a))))) (q (q (q (q (w 0x16ec1558afd01de 0x21842ce861b0dbe 0x1666016878f0afa 0x41408985770cf9) (w 0x1a722bbca730962 0x145c2d5858103ce 0x1f8c2bb84b90996 0x2b408e821102d6)) (q (w 0x17dc49486bf0d22 0x15f4047859d147a 0x2b04358802d0f1e 0x178c3bb87e50f4a) (w 0x186c57d822f0b52 0x1e3c3b087df1582 0x1d1413e8289050a 0x16843f285990516))) (q (q (w 0x15f40ae87e5133e 0x15f430385a0815b 0x15de10780ad09ee 0x18c454283af1431) (w 0xde41bd8103159a 0x275c117822d0512 0x1ac457e8afb1626 0x2b0401687a50c36)) (q (w 0x1d843ef87b9161a 0x1e3c056858189ee 0x286c16240ad8aee 0x83c1c383488aef) (w 0xd262cf87e9005a 0x50c0a3804100ad 0xdcc2588a730f96 0x14643f184b906d2)))) (q (q (q (w 0x1fa43bb89510a2e 0x3bc3838b030b3e 0xd24479858d01c2 0x1ddc560861b0d62) (w 0x2b43f5859f02ba 0x177409343498fca 0xe6416245998b52 0x49c1d9885e8cfb)) (q (w 0x17dc1fb85dd1432 0x9e42ce86330b52 0x8e4155815b0c56 0x126a093c58d047a) (w 0x10cc1c2841b0616 0x1afc50c852709ba 0x15ac2b3850d0d46 0x1f9c45e8a69147a))) (q (q (w 0x1ee409387a515f2 0xb404787610fbe 0x163411e82390556 0xde42cf87e9070e) (w 0xb41c3889f06f6 0x1ac430d859f0fd2 0xbc30c449b8d9e 0x17dc286c89509bb)) (q (w 0x3a43d287450b3a 0x8cc1568ae701c2 0xd24560861b0936 0x1fac2cf802d0fd2) (w 0x2b60ae8777015a 0x10c49684e906c5 0x5761b4837d0e0e 0xdf41b280430e0d))))))) (q (q (q (q (q (q (w 0x10c4b1434986d2 0xdcc1be87cb0e0e 0x5743e5449b86d2 0x9d4488415d86e6) (w 0x26b2315c1e90556 0xb84498469180f6 0xdcc3e583690692 0xbc08d81a28693)) (q (w 0x18c08180db0b5a 0x269c29681550132 0x17dc13e81db0b2e 0x1a7651e86bf0b3a) (w 0x1f8c08e84dd0345 0x17dc34e87e708fe 0x1d14116822f0b3a 0x1aa407483870eee))) (q (q (w 0x2afc45380e1005a 0x23c3b087df0f72 0x1fac560861b015a 0x186c58387e48d3b) (w 0x1a743d287eb1582 0x18ac479469d8fca 0x171c2d4462b855a 0x2c030811500f2)) (q (w 0x14a429681fd04f2 0x76c15386eb121e 0x3b41c387770466 0x23c3b087df0d52) (w 0x2b141d48a1880f3 0x40c2b3856b0c62 0x7dc13c823d117a 0xaac156837906f6)))) (q (q (q (w 0x181435f8079113e 0x1f7c3dc859d147a 0x1ac430d808f0ec2 0x9e42f640798d9e) (w 0x8e411e8ac70556 0x145c1bc8af311e6 0x11fc3f184bb0a36 0x1d843ef80790fce)) (q (w 0x1b3c358861b015a 0x1fa4016857d1582 0x1e63f2869d0b3e 0xdf43e587710e0d) (w 0x2bf444f836906e6 0xb43f480790f4a 0x1f94560869d0b3e 0x13dc2c0860680f3))) (q (q (w 0x1d121c3c59f0fd6 0x1aa407487770a1a 0xd243bb450d81c2 0xde41bd88f3024e) (w 0x143444f82ad0dc6 0x1ee43d2859d0bee 0x1b3c30d87610fbe 0x2b426984811582)) (q (w 0xb403c83870fd2 0xd260f48910824f 0xe1c0938afd0c55 0x134c2428ac10c36) (w 0x1f9a03cc0ad00f2 0x1942e788810cfa 0x1454338857f0f96 0xbb443482f905e2))))) (q (q (q (q (w 0x18cc32186570936 0x110421e80590fba 0x189435f84330872 0x28f456189491192) (w 0x1ee413e8a690b3a 0x1c1c04787e10fbe 0x167c3f5802d038e 0x1e40dd87770d52)) (q (w 0x5bc57740598fca 0x1ddc0d880590f4a 0x1e40e387070376 0xfc06d40598fca) (w 0x384056c09900cb 0x29044f684a2824f 0x1642d042ed8976 0x44c20887ca870f))) (q (q (w 0x23c52084a30596 0x177409244118976 0x243c13b800b0b52 0x16bc31286050552) (w 0x1f2a24dc1db0b3a 0x7443698539004a 0x44c1fb88a50c66 0x12c443480b9058e)) (q (w 0x144c26180f7095e 0xaa457b82770972 0x189430288c9109e 0x1ee42ce8a6911aa) (w 0x126c3f3857d0fd2 0x164547878f11e6 0xb43bb86a90932 0x7040dd81c5070e)))) (q (q (q (w 0x14363ef876100f2 0x6aa281c3370a05 0x15fe4cb856b82e2 0x21a42c0c3f70a05) (w 0x1f2c1b98a6f137e 0x104408981ad0086 0x19d4358886b0946 0x1f7c3dc886114d2)) (q (w 0x1c1c0e081b1011e 0x1aa4016857d038e 0x1e40dd8777070e 0x171e02c87e90976) (w 0x15cc28a858108e1 0x213c4a488c30822 0x187c3108623107a 0x12ec3ef87b90c36))) (q (q (w 0x171e2e387e28b03 0xcb4226450d8a1a 0xfdc1fd87cb0c66 0x21a405c802f0086) (w 0x4bc0ae80f7035a 0x126c154878f04ee 0x6c43b087df0f72 0x71c38381c50382)) (q (w 0x1e40dd87770d52 0x23242ce86250932 0x2c2c23f87e714d2 0x1e40dd87770362) (w 0xdcc16c415d8fd2 0x14340ae85c685b3 0x5763f28059005a 0x1f8c479858115fd)))))) (q (q (q (q (q (w 0x1f2c095812906e6 0xa4c14780430b56 0x17f40d481ab04ea 0x1aa40ae87a502de) (w 0x1fa41c3857d005a 0x1ddc0e081b100b2 0x1e40e387070376 0x10c17340598fca)) (q (w 0x5760d68a1b096e 0x137c142827d14c9 0x29a430d86a31622 0xb43f584f71582) (w 0x23c3b087df0b3e 0x16403c81c50376 0x2bb21c3cadf05cf 0x3c2ef862f05b2))) (q (q (w 0x290420882ed0946 0xb453486a910d6 0x6c404787df0f72 0x1640e38707038a) (w 0x2a3c3f184bb041e 0x1fa403c81bb0eee 0x49c42e42d985ce 0x54c26f89b10d4e)) (q (w 0x13dc13e803f0356 0x6ec3bb81b1011e 0x23cc03c81c70e0e 0x49e02c82e705b2) (w 0x2bdc12a850f09bd 0x213c24d82a9114a 0x1aa431286050d46 0xb42ce8a6911aa)))) (q (q (q (w 0x1f8c0ae8113024e 0x6c404787610fbe 0x6ec3bb81c50382 0x1fa403c81c70e0e) (w 0xb9c16c88f30f1e 0xde4576412780b2 0x150c07b81030c66 0x2bdc2b7827705db)) (q (w 0x21ac42782a90822 0x29a446a86a90c4a 0x12ec1c3802d0b3a 0x1d843ef87b9024e) (w 0x1ddc0e281c10362 0x1e40e387070376 0xb6447987e900b2 0x10ec05c412785ce))) (q (q (w 0x14360e889108937 0x181457f88a504ea 0x1e3c3f4859d0c4a 0x1e9417382d911e6) (w 0x1c1c0ae8113024e 0x1ddc01681b1038e 0xbb2093c0790376 0x104457b856f0a8a)) (q (w 0x2354312886b109e 0x1f7c3dc859d14d2 0x7140e081b10ec2 0x23cc02c81c70e0e) (w 0x49c3f184bb05b2 0x1aa401682e70fd2 0x1e40dd8777070e 0x21a42f28726824f))))) (q (q (q (q (w 0x144c26181031572 0xaa457b82770a1e 0x23c3b087df0f72 0x1c1c0e281c10362) (w 0x147417387e9038e 0x1aa42698127090a 0x189403c81bb0eee 0x213c53486a30b3a)) (q (w 0xb437988c311aa 0x6c45858059070e 0xb9c03c81bb0eee 0x16426981270902) (w 0x143c32385fc82bb 0x1f7c57f8af704ea 0x1c1c0d8808f0ec2 0x147417387e9038e))) (q (q (w 0x1e942698127090a 0x6ec3bb86a902ba 0x1a8c2ce862500f2 0x16446a884f14d2) (w 0x2aa2047c387005a 0xb6611588f3025e 0x23a176c03b1289 0x12040ae87a505b2)) (q (w 0x1ddc1738127090a 0x16426980790376 0x1e635184de80b3 0x1bf2047c43908e1) (w 0x1e45344127814a 0x26448f415d89ee 0xb9e56086de85b3 0xe721c3c4f70b0e)))) (q (q (q (w 0x23a208c53d0d6e 0xde4540408f86fa 0x171e21d865e8b03 0x16a22efc3ab0aa1) (w 0xb42ce46078bba 0x18ae1be85188b3b 0x264317c02d134d 0x197e57182a88c8f)) (q (w 0x262233ec1db134d 0xd8a34ec61b0c16 0x27ca353c83712ce 0x4544b446a98376) (w 0x15e235bc1550236 0x177c296457982b6 0x1b2c23c85df8a52 0x1c1e2d485b30bb2))) (q (q (w 0x2a52393c155033d 0x1dde04c876180e2 0x156623f85590aed 0x236a2bbc47f0c21) (w 0x1e3e2798997003a 0x10062eb86650801 0x175e0c3818f09dd 0x27ca332c15b04b9)) (q (w 0x11dc29647e9805a 0x217657b82ac907b 0xb5233fc67f0b19 0x156216ac47f03ca) (w 0xebc2a745058a0a 0xd822acc56f0ae6 0x81c11148bd8616 0xc444db42018402)))))))) (q (q (q (q (q (q (w 0x2516094899891e7 0x9ba4b1c2330e79 0x10e43fb49679182 0x19cc13949999042) (w 0xacc1eb467384da 0x6b4029499f855e 0x6c401781130336 0xa3630b828c8337)) (q (w 0x1d0a30bc0491369 0xb444c749b18516 0xfbc1b78614936f 0xdcc38242c98592) (w 0xdf4238461586fa 0x12d626584b49397 0x254e430861b12a5 0x1c7a437c43910dd))) (q (q (w 0x211a3bdc9770ef6 0x47447849ed8376 0x27ce4a1880491e3 0x286e38a82330dfd) (w 0x13ba532c1bb1559 0x282c4df4aad864e 0x10e43844a0b94ca 0x23142c64ab98e2e)) (q (w 0x18ca563c9bf1587 0xaa221fc443087e 0x25841c642838506 0x26c3a14443823a) (w 0x10d443b49618f9a 0x123c245856c95ab 0x44c11582268adb 0x108a56bc1a3055a)))) (q (q (q (w 0x28f405c89290656 0x297c54e4ad9886e 0x1b545694a9d8222 0x2b7e335879e95bb) (w 0x2062570c43710ed 0xbdc34d497992f2 0x1b8e0dd86e295cb 0x24da573c3730d05)) (q (w 0x3bc37c493781d2 0x44c4f34aeb81d2 0x27f2576c153044e 0xfc42b949fd823a) (w 0xb442534af38466 0x2be627b87d495ef 0x1f624b1c9630ea5 0x290a57dc78d0466))) (q (q (w 0x16ca35cc6b90466 0x3a43424afd845a 0x2c0e074874295ff 0x1314261843715a9) (w 0xe2c2964ad59382 0x2b5428d4b0583b6 0x10e43f94ad586e6 0x2742d64b079036)) (q (w 0x2c360a380949617 0xb361e982cd07a9 0x4421f2c3eb07c9 0x4744ef4187830e) (w 0x1eb453387b2961f 0x1ecc0ad88189623 0x1c941ff87d89627 0x2c6e3f78110962f))))) (q (q (q (q (w 0x1bda58ec3ff0f65 0x1c340884b1f87fe 0x20a40c58a828e1b 0x2c7658e87209507) (w 0x2c863a184450fb5 0x2c8e39b83f30fd5 0x11bc2388373162d 0x2c9e1f9872e964b)) (q (w 0x2ca63e680330e11 0x162a595caf90fb5 0x60a596c7db15f2 0x56c40d41838766) (w 0xb4c5534b2f8f6a 0xf6423380bb12fa 0x2ee24c82e513ee 0xf9a169c94d09dd))) (q (q (w 0x10ec3a1446785ca 0xb94445497d8f9a 0x219e43387a69117 0x1b3c1bc837b0305) (w 0x21844348a191082 0xdf44eb41838976 0x6f60de8552954f 0x1c522a9c4f71509)) (q (w 0xdf437c462b8c56 0x262e4c587e4950b 0x1e92480c0a31201 0x2642598c72107e6) (w 0xe41a54b338072 0xe404080dc8697 0x2c44a183bc966b 0x54452849438736)))) (q (q (q (w 0xbfe24982fe94a3 0xd4a1c6c4630719 0x11642e3435388c2 0x2fe07980be88c3) (w 0x29da10ec1e30439 0x1164047445d88ba 0x30624580c0811f 0x1ada231c48d0a05)) (q (w 0x125c282450381fe 0x171e22f89ba8a0b 0x272a07fc0ff12d1 0x117c166445b88b6) (w 0x116622c886e859b 0x1be222fc01b0531 0x44235bc7090876 0x26c345418b8316))) (q (q (w 0x21be0e8825e8d17 0x28724b4c09b0ea9 0x1fc24ddc40f142e 0x267c3dc49cb85a2) (w 0x1e961f887a4933f 0x26ee20789bb144d 0x1faa53bc049148d 0x3c35a4b3787e2)) (q (w 0x12f443b400f8946 0xdf455c46b5897e 0x251608389449673 0xf6446881490175) (w 0x1fc447b87f68177 0x16ac1f88a428293 0x290e3d287b291ef 0x250259dc43b0fed)))))) (q (q (q (q (q (w 0x13dc3154b3d8226 0x1952315c8211032 0x2652169c32505a6 0xec2b541298252) (w 0x2d061b9838c967f 0x1c82561cac308e5 0x8742734b4381da 0x2d160f48a750902)) (q (w 0x13bc1b1818f1299 0x5c419280490356 0x1fc40458728831f 0x1ec02280dc8117) (w 0x1f0c4b6494d81c2 0xfc5254b478ece 0xaa413e87b09497 0x191602086449693))) (q (q (w 0x2d2e13782931539 0x247405780451195 0x5a454e48cb82da 0x8fc37b4a9d9696) (w 0x6f625d86e5037a 0x1cbc439823f1585 0x13d42cd41bd837a 0x14fc219827512a2)) (q (w 0x210450c88470d62 0x19fa372c1bb10c2 0x14c372872f047e 0x9d44f64ac38b42) (w 0x2d3604089809697 0xe400c86f501f1 0x2d3405780df01b2 0x225a37ac5a11586)))) (q (q (q (w 0x3b438c8ac3852a 0x168437a80e101d2 0x2bb6576826e8deb 0x6ec576822b0cfd) (w 0x1bd4029807b1696 0x288437a467f815e 0x19fe057867f01c2 0x27b2194c3290555)) (q (w 0x2fc37286f59272 0x16840408981037a 0x6f603d867f00a6 0x11c30a88270bb5) (w 0x2462372c0df0072 0x18b428d49398a3a 0x8e424689c68c5b 0xde44178831047a))) (q (q (w 0x227c4ec858d12a2 0x23544f6861b0d62 0x271e25d81bb10c2 0x1b922edc1bb0bb5) (w 0x27d437b41bd837a 0x38407780ed1442 0x21020dec1bd0dcb 0x12341fb81830a86)) (q (w 0xdec4a8882f138e 0x235444d86b113b2 0x150e25d81bb10c2 0xdec3188a7f0b19) (w 0x186c13c8277086a 0x27b450c886915b2 0x1d9404c87f110c2 0x150c3d687fb0f82))))) (q (q (w 0x16842be8053037a 0x2ac37a482f8cfe 0x19fc0de8543105e 0x1bd62d0857d00a6) (w 0x14dc1318ac90fe1 0x24640ad81d10a96 0x1dc4240880f10fa 0x11941f187d3070a)) (q (w 0x1fc1b4837310e6 0xfc442285db00b2 0x150c3d686f507d6 0x6f404c80530afa) (w 0x29c5a10cfe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(6,6937391252185562137352696987500616),(7,487301631484064890391735115939970007236679),(18,1139545412208287850),(22,95),(24,100949106390483070995275783),(39,14765744330),(41,74961887142635312666886176),(44,1753174),(45,58654213787730314096133783631901753373),(50,96218006110353),(51,113261912137782),(52,65288783476248604570755208),(60,1914089222441812010),(66,544992186069614648),(68,1490998),(69,69521278092870985032876120),(71,1585335794418319377),(73,423371354281426970),(86,96218006036507),(92,51683221176352),(93,9150675058678522634447),(94,212523165492200682788326650029407069528578917757329434),(95,1286289),(96,297137347494716228791800496162),(97,118209782341786),(100,12618090910408166268950),(102,13872496536163193389109),(103,118211393167510),(104,139102919409821),(105,909811796654784555),(114,8412701696994047139994),(117,202324166148144),(123,1842027226665984034),(127,247607957310063223078939590662),(129,14905419600110310195234),(145,10846928735012546469894),(146,10847144907794660253702),(147,103366643802269),(148,100617126535337),(154,13893157024),(164,111230326025554212321706032),(174,563008783870836778),(175,127005875372207),(176,1342130966965354539),(177,842269349196808334),(192,12214255649),(193,2515318406800500533303746083962912),(195,1026919682966642856),(197,1067478468093370536),(199,138554237378735),(200,1135036313881764015),(201,1067464173972308110),(205,51680335159311),(210,423364206314962958),(211,833262149740863630),(217,14315123789751940145186),(219,1657391190573965353),(222,74961887142635314881699934),(240,2312442300355490579888528234397714),(243,1121529913046163637),(246,9298217483321558515866),(252,544987238132842521),(256,103916131229862),(257,423388948615282714),(261,9298253512116429856951),(262,1026941125456511118),(270,8966135536155247419546),(282,100949254004974105169363023),(289,1121521114201645228),(296,136351858475181),(308,1504258906229694538),(309,102816284008621),(319,11585118260682304167978),(320,37782916783059432370339869),(321,1441182670641168413),(326,2515266397298923014271456770277404),(331,544987237864374304),(332,8929210537655118815386),(348,194067560792096),(349,14794739153262386675778),(356,391856603189739542),(358,56826586155609843855182518111602655238),(361,9298217472873043673230),(362,9335147005214604058805),(364,113811198754843),(365,9187568539678377894089),(366,500916249595990120877827675837286534676546),(371,381),(373,128108541427911),(374,102816149790865),(381,8523422700980582056135),(382,1094503917571219657),(383,1094502817254269082),(385,1121530461661241528),(387,3367548648892260790728930442054176270729756678),(393,1486237360290627659),(394,1121530463204868153),(395,136354006221005),(404,2213825487468602114080),(410,14020966716625668972576),(412,114363102478507),(415,129207784546474),(420,133603280773303),(421,13624410257),(423,1121523865060548665),(425,12322906976431257542726),(428,113809990828177),(430,14765744335),(447,1040455772025569454),(451,68727262240828),(452,123617129618055172626784290),(454,12322888959833724805134),(456,12470404365078758055954),(457,113810192154769),(463,133055739773139),(464,133055538471123),(466,1040450275608510671),(472,1441184319908610073),(474,119861331804371),(476,1135041812513841332),(478,8966144560948835467414),(479,1094503917571219669),(480,1360181105307025455),(481,194070782279728),(482,12550815914),(484,1026942225236975816),(492,1044962122311327951),(494,1504313882884890703),(498,968382781602865235),(512,2434136767347830231678982132613144),(516,1026940026482163865),(519,544992735825428536),(520,1094498968896454834),(521,119311374590104),(522,1310870),(523,1425454),(531,9298217483319410770074),(533,8412701705241055846598),(543,15052993575241854238749),(545,2089320948200596116642836349575182),(547,2515266406971510306941989988876316),(548,827009236169686802115452338255),(550,183623744045070),(551,1026942225773822109),(554,1441182120482701337),(556,68727262109756),(557,1585317652208025617),(558,1585333594590093344),(559,8929210537654111912079),(560,1558295504352665629),(561,307042076882487431396084695084),(563,1040450275608486038),(572,194620672491619),(573,194621209362531),(574,194621209395299),(576,15705358563),(577,16242229475),(578,16242262243),(589,423388398120861725),(601,202317388120111),(602,1121523314097201318),(608,1135041812513849524),(611,13282196222757367775272),(614,120409141239978),(615,128108541313192),(616,136355079848104),(619,1135036313881641003),(622,10738704399),(626,10335928353),(627,9298276039463032750258),(641,247607957310063223079140941863),(642,76473598089726430331855014),(644,96218006134929),(645,138554371571884),(646,12617998387),(665,134704335896755),(667,1099011914909573335),(678,13724918087124272185396),(679,13724936101522781667380),(680,13724936103172250435636),(681,563013732277141596),(684,931043344219167655751412285492),(685,12618090910408166268998),(686,15772016806),(687,1558314196654440474),(688,2170465435547780508135207559380998),(690,13892821137),(693,129204428857486),(694,206716307021912),(699,8966176092743230144678),(700,3948026603128125538351),(703,129207784308911),(704,247613398287984797593985490978),(708,601692660903777071975251804186),(710,175925618925600),(711,1035945575932575886),(715,563001634427650090),(716,411078048925814595148352666896638757109794),(718,432),(721,1751936541212688390),(722,255045873673483133110347685906),(723,1769950939722170374),(724,14315123789751604543522),(725,963869287847886934),(726,1823994135250616326),(727,423369154989801494),(728,1842008533760098310),(729,15089887040847405711394),(730,3449143),(731,4612167947571941343249),(732,2810167),(733,3547451),(734,120409074057386),(735,3186959),(737,11142297321521979711530),(738,1067478470241165512),(739,827014676888993628745944915982),(741,3350811),(742,3514653),(743,1058459725644292241),(744,14499591230488700059682),(745,14647165183078376472610),(746,14794739135668052885538),(747,129206173704365),(748,3187043),(750,3186983),(751,921139219441970303187357696050),(752,3350823),(753,3186987),(754,1630361895557636173),(755,262473513392659557448776220706),(757,3350827),(758,2515288693821595256373964144181282),(759,11812593819),(761,12617998506),(762,2744623),(763,3547439),(764,14315123807345938333762),(765,2892087),(766,846779546095444138),(767,3383643),(770,3547447),(771,10884029392041627942946),(772,3350841),(773,3383611),(774,14765744211),(775,213862662881379),(776,1040455773099507878),(778,13825605713),(779,113811198918825),(780,10738704526),(786,3547457),(787,3187015),(788,1540278906819895321),(789,111230473680580393799974960),(790,3837346154080440287264),(791,32989308665882),(792,14942313105852063088706),(793,15052993570294320398402),(794,3318091),(796,102266997989527),(797,13892796439),(798,127008023118031),(799,12212194965348715659298),(800,1441184320109936669),(802,932345738918305937),(803,85216178167858),(806,136128068501605072126751667837006543773702),(807,3514703),(809,1445707163607171104),(810,129206576603278),(812,128108541313191),(813,129207314825403),(814,3246987288378746650656),(815,4026990624),(816,3514711),(818,11585037196439035723823),(819,1121529911972389045),(820,262473513614047507931055063074),(821,68725584363552),(822,3514715),(823,851283146058317978),(824,6775141880085588885621298107613254),(825,9298001285247925452954),(827,102816485294234),(830,4243174508307478405146),(833,563008783602286640),(834,423370803787333661),(837,3357703783266283421725),(838,1135028616293875868),(839,13960339654),(840,1040432681274695833),(841,15839617250),(843,8486475169637500305608),(845,297140974714950986839901093940),(846,11843327642267988451354),(847,3416427),(848,1094503917571063974),(849,3481963),(851,995409330659524750),(852,563001634427625504),(855,1042418959786412277014991396902),(858,2129908054257763068531062230843426),(859,981870490338172944),(860,9150404814659709632569),(862,1094503917638443174),(863,3416435),(864,3449203),(865,76473487157030168680571050),(870,202317387923473),(872,13892796566),(873,12322848430735546228806),(874,15089999657227509891106),(876,517249969341432039186687935647780430217282),(877,1026942225639629000),(878,563008784273490000),(880,9150625516330419536014),(881,544987235649708064),(882,12282183713),(883,1121521666105204940),(884,1139539913509036205),(885,11437499272096421175318),(886,563001636373790749),(887,145657470096019569166547312004427082432546),(888,175925887361056),(889,3506270),(894,103366643802266),(899,4125806661722910743014263376384913609589063714),(902,810742502202146832),(915,11142099159290017587238),(939,1139528365683449910),(944,10335035415),(951,4612095889977903538193),(952,129206576603281),(955,2214813719),(956,128107534688406),(957,136351656902713),(958,1058448728716075162),(960,136901412487222),(963,4612095889977903546400),(967,8670996659618042208458),(978,963872582959571002),(1012,68723436552224),(1041,1094495120471548102),(1042,13429788191944845393964),(1043,11678122033),(1044,1094503917571096746),(1045,1504246261309063238),(1046,183623744045126),(1048,196819561537571),(1049,1121523865061097589),(1050,1026937277300465809),(1051,113813011112078),(1052,136349106503729),(1053,1035927981598785678),(1054,13651108587333000773682),(1055,129205167079578),(1057,138553096110173),(1058,1117019161626460249),(1059,51681073430560),(1060,1044962122311000233),(1061,114363102445743),(1062,36573843430029008950460454),(1063,3449209),(1064,100615380738099),(1065,3088753),(1066,1094495670428688586),(1067,3383599),(1068,120960977158227),(1069,1094503917638443206),(1070,62480206480009918516158323807469453344),(1071,1693419988130259032),(1072,3383390),(1073,8523422699330979070151),(1074,1116978479696125980),(1075,981886983817895994),(1076,51682952740896),(1077,3481959),(1078,66524144861216),(1079,1414228693312036890),(1080,114852565067372739238002739),(1081,126453501706321),(1082,120960977592474),(1083,2028448957264014187371642338213922),(1084,544999332895195192),(1085,4243233078744483151910),(1086,1035928531555958934),(1087,12550668430),(1088,1058466873409683663),(1089,9298217483321558556876),(1090,1121529913046376658),(1091,118210050842766),(1092,96218677100583),(1093,69823878775441777262977166),(1094,118209782309018),(1095,1950085030084952078),(1096,1040440377856114857),(1097,2213875027614258954266),(1098,11142315338119512449038),(1099,12617998496),(1100,1657393389530579023),(1101,544992186069549104),(1102,13577348622738778431536),(1103,15200662103973997969440),(1104,11031603344631304355874),(1105,118209782169742),(1106,1396182408629731366),(1107,1441220604195176496),(1108,129207382007962),(1109,8486321992267675230262),(1110,13892706350),(1111,2028466291749516073564784185065478),(1112,1630427866859126826),(1113,1044962122311065775),(1114,1139513522210095274),(1115,118208238657678),(1116,118208238665881),(1117,1121523315976626377),(1118,936862535235256395),(1119,113811198836890),(1120,1135011021960126620),(1121,3514721),(1122,2892097),(1123,233651523108934),(1124,3481935),(1125,12550856879),(1126,2842939),(1127,3416379),(1128,1040455773166624934),(1129,1040449725382910154),(1130,3440734),(1131,2029358041783033077782),(1132,138554371711148),(1133,8412701699742960402574),(1134,3481903),(1135,8486484158686758821927),(1136,1058470170803527855),(1137,3383607),(1138,968388282986971311),(1139,8523413693780991590574),(1140,3449175),(1141,3383639),(1142,3088727),(1143,297137346941367964621597106216),(1144,3800452647788931833870),(1145,109411771653779054783848495),(1146,1040432131183337622),(1147,9150548929847785488473),(1148,1117010367546597430),(1149,120960977551547),(1150,3416445),(1151,1121496924475826326),(1152,13892845725),(1153,13893066912),(1154,113811266068650),(1155,1135006073687965820),(1156,11745362074),(1157,133606032556210),(1158,16309330098),(1159,11437499272096421175334),(1160,12617998514),(1161,102816283836559),(1162,3468402265405652336672),(1163,120409073827982),(1165,11745312918),(1166,12550791318),(1167,113811198787734),(1168,1094504467595583658),(1169,73752592536779443454320793),(1170,3383631),(1171,2892111),(1172,3416411),(1173,1026941125456683162),(1174,1040432130981970062),(1175,1040443126635159694),(1176,7896143326083057901743),(1177,8929260079443331440723),(1178,138548934582331),(1179,68725785362461),(1180,8486340044054076768371),(1181,1089973374874959933),(1182,1094498968359354550),(1183,1135035759427665981),(1184,1612355193964904486),(1185,133605361377430),(1186,8929061902373466005673),(1187,113812004274351),(1188,3481969),(1189,1035927981598662798),(1190,100617059246113),(1191,14295900304),(1193,423369154452783121),(1194,120410080493651),(1195,86321998798998),(1196,118208037339289),(1197,103366643761203),(1198,1414162721406165018),(1199,102816753819802),(1200,8043708243427744768027),(1201,1116992773615460380),(1202,96218408771726),(1203,76169226524246856866955418),(1204,9297861642867312123931),(1205,51680737886233),(1206,309517956149306867213540851746),(1207,837748151007264784),(1208,113813011087406),(1209,11142315338119445266446),(1210,1117021357562339383),(1211,136349642858551),(1212,9150639005139001606187),(1213,166029410254886),(1214,981897978934173774),(1215,136349643120727),(1216,136353804386393),(1217,9298212923638247186507),(1218,963883580156223566),(1219,11437247068317056942099),(1220,11585073225236054728730),(1221,1053959970750283865),(1222,1089954680358510679),(1223,13208332681418425950255),(1224,14698152078),(1225,15772434587),(1226,11812593830),(1227,15772434575),(1228,1135043460169924701),(1229,1441218404903419936),(1230,128104850071694),(1231,1540348726613663766),(1232,12550799535),(1233,13651108582383788974135),(1234,11476926618),(1235,423371354281492506),(1236,14698561738),(1237,2029367053930090143766),(1238,1040432681274695830),(1239,8966135553749580988598),(1240,927827293534535741),(1241,103915594293390),(1242,96218677321870),(1243,108202661326189092844003375),(1244,31133086873890274567962641),(1245,623996742129907791674471022648),(1246,1585335794150318160),(1247,193520221151264),(1248,6174736463),(1249,12322888959833657434129),(1250,120410617364573),(1252,1089973926376104090),(1253,8486484108109022879815),(1254,1711436585058926652),(1255,1878064824006098994),(1256,1035946125889749142),(1257,972895730905194646),(1258,1094495120404332698),(1259,1657393389530382384),(1260,3449191),(1261,1040449725315760270),(1262,11812593824),(1263,13208386729564038815782),(1264,114363102478511),(1265,120410617782426),(1266,99517681959056),(1267,423364756406353958),(1268,51683221241881),(1269,3023159),(1270,51681073422368),(1271,113813011087535),(1272,126456253759655),(1273,15369650290),(1274,10738679953),(1275,125908511481958),(1276,1094477526070509718),(1277,1094477526070542490),(1278,108202698242195238399959087),(1279,9298194954321929101383),(1280,1103503417425625244),(1281,1035945575932321934),(1282,1117019716348870822),(1283,119311374598343),(1284,1585318751786762257),(1285,486439342592876576),(1286,1094495120471548054),(1287,6775131975356348764950071230414920),(1288,3800425643785433907222),(1289,1094498968359362743),(1290,133056142303399),(1291,4612231017210527285304),(1292,51683221241888),(1293,1116992772810154000),(1294,1135043460975263849),(1295,68725584314442),(1296,100616052621465),(1297,127007620407462),(1298,1099011915513651410),(1299,1117025763930816617),(1300,14765744338),(1301,1441220603993653277),(1302,120409141239986),(1303,129207382007965),(1304,1630371791766306890),(1305,67963555842068352477073370509482319890),(1306,8929066404873313271962),(1307,1117021365884239977),(1308,1666456664415027250),(1309,13960339611),(1310,3407966),(1311,175925887434777),(1312,1612355193965133894),(1313,1117010367815032890),(1314,114363102445713),(1315,1058472370632253582),(1316,1089973926376063130),(1317,96217536315537),(1318,113809722359953),(1319,13355924648408021327914),(1320,15637610633),(1321,968375087236792473),(1322,120407261945998),(1323,13651113095330339184727),(1324,1099011914909311159),(1325,124806650757288),(1326,120407060521102),(1327,8412557571359201657000),(1328,202317388111945),(1329,1121521666105114777),(1330,202317387915311),(1331,1693419988130259000),(1332,3473502),(1333,118761685459015),(1334,102815746965565),(1335,202317388120143),(1336,990912328102273181),(1337,8560329705972183711912),(1338,1094503914618151066),(1339,1058472370632253615),(1340,51682952732704),(1341,68915671624569631903293594),(1342,563001636373659677),(1344,247613398103517356856889974818),(1345,1094503917571096749),(1346,85771571306524),(1347,129205234262173),(1348,1135036313881682090),(1349,120960977158287),(1350,423370803921633306),(1351,1117019716348993711),(1352,1040432681274720431),(1353,13893189830),(1354,10335993889),(1355,120406858768467),(1356,1441220604195176480),(1357,1121523315976364201),(1358,9335079424828693086362),(1359,133605361377451),(1360,810742502202212376),(1361,1121529913046130869),(1362,927840490828922958),(1363,1657393389530120209),(1364,1094477526137757862),(1365,13761721467540317995042),(1366,129758144454826),(1367,3724368744495445259213762556098501381221564482),(1368,8486430115490425069607),(1369,8633913996085943459883),(1370,14698151951),(1371,1035926881885814886),(1372,1135026962529230864),(1373,1089973376687325334),(1374,9150620988537844391975),(1375,1441220604195110944),(1376,413),(1377,139100771582109),(1378,522480785271013458),(1379,414374600185864224),(1381,1062978719843696715),(1382,14942425704639981224002),(1383,100616052613265),(1384,1094478076094898330),(1385,15053106169082238533698),(1386,500915750709523957122264988177760199737378),(1387,792372905794208177751364730894),(1388,423388397919535130),(1389,297140974715023048830978760738),(1390,309515236398254127625273671714),(1391,9297978718315480530976),(1392,16617236436735065265426545372020670498),(1393,321),(1394,2434178864865653283477311055216692),(1395,563008783602278448),(1396,139104664117426),(1397,10470162465),(1399,96768768688273),(1400,13872496536164535566369),(1401,1693419987324821559),(1402,1679897640080646178),(1403,13208332681419566997542),(1404,1053955570891857998),(1405,1117005969499996217),(1406,123616354661145993307029538),(1407,51681006321693),(1408,747805852612901954708832616486),(1409,113260167282721),(1410,111829881506892948957519927),(1411,1135035763588415581),(1412,6863017558368784269427),(1413,122407096840672632358789126),(1414,65288783422209257534333078),(1415,108203104088588605979025455),(1416,113648177664765879021682744),(1417,9150639005135377129515),(1418,3758489632),(1419,1117005967486820430),(1420,10847144907794660253719),(1421,981883686357368922),(1422,1116994972370542650),(1423,684626316318416912),(1424,1135020366264770638),(1425,1135024764043100249),(1426,106394622638973019742765088),(1427,1035911484024758359),(1428,8043708236831480209423),(1429,1135035762783133774),(1430,114857251076358489888112700),(1431,9298212957725321977899),(1432,963872585039945786),(1433,14698152081),(1434,118209782218897),(1435,1135024762164027481),(1436,1135026962529230929),(1437,1117012562409136157),(1438,1612380483940573254),(1439,129204428857489),(1440,1504258906229694478),(1441,102264782405665),(1442,76171477315283363783172250),(1443,579393721339288561628003860520),(1444,96722994631040267217993760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150e051807b0e31 0x3b407480e101ba 0x14e0de801700a6 0xb1c0c1884b0fa5) (w 0x15b44cf83d50192 0x29e4367866106d2 0x6f643086f310d2 0x10cc045885907a5)) (q (w 0x1bcc50c81bd0cc2 0x1ec4c080590afa 0x11406f88a300e2 0x2862045c0530b42) (w 0x1d320deca7912fa 0x44c0d8894115fe 0x8416381af0356 0x219c024836306ca))) (q (q (w 0x286446a89d9037a 0x15620dec86906d2 0x8ac42e454b95ea 0x122455d82270a3a) (w 0x20c44a08a410226 0x186c36789d90976 0x11c22edc86111aa 0x3d421d887300b6)) (q (w 0x1eb4422874d0fe2 0xb1c2ed87650ff6 0x16404080dd07ce 0x2c40de83eb07e2) (w 0x15f400b80af0146 0x22e04580530b42 0x22c02980e11211 0x3a40768718837b)))) (q (q (q (w 0x6f44a680a30bb7 0x34a029c0530116 0x28c426f803d0616 0x13dc57384770fb2) (w 0x2a1c3158819004e 0x1ac434f82750ea6 0x218451e89ed126e 0x204c4108b45103a)) (q (w 0x13ec55540278376 0x206423b84df0bbe 0x7a40a98173103a 0x9b413781f703a2) (w 0x1a7c35f82750b1a 0x218451e89ed0c36 0x2a7409b88070ed6 0x204c40480270afa))) (q (q (w 0x1aa441040278f0a 0x12fc25e8ae081a7 0x282428d80b9075a 0x2184358867506fa) (w 0x1c5407989f4826f 0x1f1c3b587f7026e 0x27b413b8279100e 0x6ec3d98aff0ea6)) (q (w 0x127c4f341378f0a 0x20644bc882d09c6 0xc2c19183270fb2 0x1d4c09b8451085e) (w 0x28f457f864f0d3e 0x1ecc3c281bb0de6 0x1ecc3c2881301a6 0x232c013c053004e))))) (q (q (q (q (w 0xe9c0f88a8081a7 0x286456c89a706f6 0x26c24d84610552 0x186c13d843b15fe) (w 0x4de379866d10c2 0x3c438a89811411 0x218433a890906b2 0x1ecc3fb81370ea6)) (q (w 0x228c3b587c7100e 0x14c06980270092 0x10dc21a86b4837b 0x1f641b989bf0a36) (w 0x211c13c8277037a 0x19d440387c70ed6 0x1ecc40988610d62 0x6f602987f701a6))) (q (q (w 0x71c0f8c0bf0e29 0x1fdc09b8753037a 0x1ecc40387c70ed6 0x24aa069c05301a6) (w 0x34c02980271012 0x9a44518058804f 0x10cc217830b0036 0x34c01387d9137e)) (q (w 0x218437986750c9e 0x2bc013c0531026 0x4dc051875281a7 0x201c3e3876b0fee) (w 0x9c06980b10f66 0x7c43a9402780a6 0x14c01380e901de 0x14e0788a20804f)))) (q (q (q (w 0x20f2069c0210671 0x2a242bf41bd8716 0x8414c41f182e2 0xc9c14c4339899a) (w 0xba618082e8874f 0x163a180c08100b1 0x2cd224dc01f002e 0x3b437b449f81e6)) (q (w 0x3b42a1462b81de 0x38400b80dd01d2 0x223426645438dca 0x214412f467f8672) (w 0x184e31186130552 0x199235ac32111b5 0x2c436846f5926a 0x20be04089d08f0b))) (q (q (w 0xa62418c06d0195 0x2a2c06f4299816a 0x195241ec0810162 0x2bc4894655808e) (w 0xa62420c88703d2 0x13ec43b42998646 0x212e27b8b46908b 0x22a2428c07d1495)) (q (w 0xbec41148598162 0x208e4cb80da85f7 0x24404a820900dd 0x1c84071873e80df) (w 0x21764b487f881c7 0x1c22430c0ef0e09 0x3bc388487381de 0x221e0168a1890ef)))))) (q (q (q (q (q (w 0x223603e80a301b1 0x223431548a981e2 0x692446c0bf01c2 0x35a0d2c02d023a) (w 0x92452948cb8072 0x1bcc4618b249227 0x24ae07487469233 0x24de3e684610e85)) (q (w 0x2c0a4a6c1bb054d 0x25460168a191382 0x211a4b4c77b0559 0x26c43ed4847805a) (w 0x267e118872892fb 0x269e387811d0dfd 0x25624d8c0bf0e01 0x4ac25a49c7814a))) (q (q (w 0x3b43298454896b 0x194e016878d0e4a 0x17f2013c02d004d 0x17f615481b104ea) (w 0x2352357c2330d5d 0x22e439648d5805a 0x17f62fe82ac9173 0x80a48cc02d1231)) (q (w 0xb41e84203805a 0x11ce016847287a3 0x108a237c02d08dd 0xb42104423805a) (w 0x107e016841e8843 0x11b2238c02d08e1 0xb41ea446d805a 0xf5e01683d687ab)))) (q (q (q (w 0x10921e9c02d07a5 0xb444f4425805a 0xd560168354913f 0x24521abc02d06ad) (w 0xb45044915805a 0x28260168a1693a3 0x21e22d7c02d0b5d 0xb451e4879805a)) (q (w 0x1bce01686f2942f 0x19c250cc02d14d1 0xb45074671805a 0x28ce0168a32941f) (w 0xc251ec02d1519 0xb43694031805a 0x112601684488da7 0x2aba140c02d0501))) (q (q (w 0xb402d4a53805a 0x7e601681f880b7 0x21a2006c02d0019 0xb42cb4869805a) (w 0x1bb601686ec8b2f 0x21ea36ec02d0db9 0xb4562487b805a 0x27a601689e894d3)) (q (w 0x1a124b5c02d12d5 0xb405c4685805a 0x162601685888173 0x15e20aec02d02b9) (w 0xb43414579805a 0x1aa601686a88d07 0x23c24f3c02d13cd 0xb422148f1805a))))) (q (q (q (q (w 0x66e016819a8887 0x2bfa049c02d0125 0xb43714a7f805a 0x27b601689ec8dc7) (w 0x60a33ec02d0cf9 0xb44dd4183805a 0x21601680849377 0x103a2a9c02d0aa5)) (q (w 0xb453e440f805a 0x18b6016862c94fb 0x22a4a9c02d12a5 0xb453c408b805a) (w 0xa5e016829694f3 0x4da44dc02d1135 0x6ac20b402d805a 0x2a0633083d4826f))) (q (q (w 0x1f92543c1ad082d 0x3022e3c3110b8e 0x1f9628d8519030a 0x2a261fc83fd0c65) (w 0x105a545c8c508e5 0xaac37881b102be 0x11c419b8518951b 0x2aae1bc86750d62)) (q (w 0xdae1b5843708e1 0x8941f182050771 0x1de426742058b3e 0x4ee09d819e8773) (w 0x2092267c92708e1 0x3023bcc15b157e 0x167c40f48258282 0x1662557c583124f)))) (q (q (q (w 0x17dc56b413b8276 0x8142bd4ac58c4a 0x8b413b82a6840b 0x46c0aa85ad0206) (w 0x17dc0d181a1022a 0x2b0433a4ac98c4a 0xc9c0684ad788da 0x1d4405f871295b3)) (q (w 0x2b5a570c0e901de 0x2bc41f4ad787e2 0xd0e1a184ee907f 0x1e6a571cae3054d) (w 0x9d45714ae78466 0x2bd60ad8a3c95db 0xb257fc28b0de1 0x10e420f402d81d2))) (q (q (w 0x2c961ba84709607 0x5b40b189b50221 0x2cd6028838282c7 0x80a460c8c10355) (w 0xe2c2124b458716 0x5d40248a02968f 0x934125811082eb 0x9360578a9c8497)) (q (w 0xf5a210c38b0841 0x8ac58a4a9d8716 0x2d3646284709697 0x23525a7c3690171) (w 0x2b043584b518d82 0x8fc3924b538a36 0x17f60b785fc96ab 0x22725abc6610de5))))))) (q (q (q (q (q (q (w 0x227650c8b151292 0x12c25accb510a59 0xf5a5adc11308ea 0x18142ce4b5d8cc2) (w 0x2d860dd8b1496bf 0x285a2e3c5c706a9 0x232450c49cf939e 0x2d960dc884696c7)) (q (w 0x736083810b0399 0x197a5b3c6a31431 0x21ac50c4b6984ea 0x2db607a887e96d7) (w 0x218a5b7c27513d9 0x20d41b183650632 0x218e1be84708633 0x8640f9805f03c1))) (q (q (w 0x189430282a9042a 0x2c542ce81c50382 0x7860f981e096e3 0x2a9a0f9c37308e5) (w 0xda44344aa7838e 0x2dd6173858a96e7 0xc4a5bbc0e1108d 0xfbc319432b8656)) (q (w 0x2d8c11a4b7987da 0xdc41b68632846b 0xdc622280b886db 0x1a125bdc1c7108d) (w 0x2a0437940e781ce 0x9f45ba4a8185a2 0x69c00b827296eb 0xec0e741a782da)))) (q (q (q (w 0x138a5bec995035e 0x8cc3d94b6796ce 0x20fc0b98a3496ff 0x2e060ad8b66946b) (w 0x15325c1c1db1479 0x9f45ba85870766 0x13ca5c2cac10dbe 0x1e3a5c3c32502e2)) (q (w 0x5cc2f9478f8642 0x2e2611882188be7 0x2e2e0d881bb150d 0x10c25c6c44d0fb5) (w 0x1a0a346c42f0d1a 0x6f43e54b8f86e6 0x1f343eb87d50fa6 0x2e4e1f986f69723))) (q (q (w 0x23a44438a9707a5 0x6ec4eb4b9591aa 0x1fe459180c8972f 0x2a761688a9c8193) (w 0xf4a1a1c33b0685 0x162540ca811266 0xd925ccc2c707aa 0x23544748b9916e6)) (q (w 0x2bc02380db01c2 0x24ca5b9c0710102 0x24ce294852b08ee 0x23543608059131a) (w 0xda436e4b999316 0x12e41758b2306ca 0x2e6429f857b0b3e 0x7441f580471316))))) (q (q (q (q (w 0x7a4040807b043e 0xa407c42eb96e6 0x259c02a40298056 0x2bc52880db01f2) (w 0x2bc2498a7a8057 0x8c1ad802b02d2 0x93408881690052 0x12dc2588a9b0926)) (q (w 0x78c02380db05d6 0x1214057807b0442 0x2a0402c402983d2 0x235433086c11722) (w 0x2264591402b8de6 0x14fc49941e39316 0x26340f184b90af6 0x262c1f5859f00b2))) (q (q (w 0x2b0436086b11722 0x1214308802b11aa 0xa403d808100e2 0x7440f4821f0442) (w 0x9d431589ec8053 0x3844fa402b8be6 0x2bc20b802b13da 0xa42ae85f304ea)) (q (w 0xce2014c07b0442 0x117c06d80e116de 0x2bc04081e90052 0x1dfc1f98a108057) (w 0x6bc308871d0eea 0xa64070802b00b2 0x1214132845f01b6 0x2bc01483a70672)))) (q (q (q (w 0x1c40f4808100f6 0x10ec05c40298442 0x276c19284848057 0x2d443a41e391a2) (w 0x5be0b784ec843f 0x442132c2f71049 0x1842175c14512be 0x5c44964339825e)) (q (w 0xd6e025808114ee 0xe9e00e892d0935 0x117e2f780511475 0xd92094c1290221) (w 0x273219dc3670676 0x10c1b2471d9086 0x1dfe01482268eeb 0x7a429c8ae90415))) (q (q (w 0x24ce0f483c490eb 0xca44afc0e11349 0x99c0b684170376 0x44c13a893302a6) (w 0xf524b3c1e91222 0xb1c04087cb07ea 0x120430d889111d6 0x257c20b88750de2)) (q (w 0x1c943ec81a702e6 0x6245528245048e 0x9d4103893304ce 0x27e455480711222) (w 0x2da20d3c1e912ce 0x139455483490456 0xf141a482670032 0xf7c509424583d2)))))) (q (q (q (q (q (w 0x99e1b3858f0902 0x14e410e84970221 0xd9c133812d095a 0x29d40c480190042) (w 0x7a412280af13f6 0x296c485421d8692 0x7a44fd818905d6 0x82a122c207028a)) (q (w 0x82e0f485390b22 0x12b452d826b13e1 0x7c00b83670416 0x8940a28207048a) (w 0x7a41a4821d0452 0x91456841a7834e 0x81e0f482250452 0x217a105c10b0d85))) (q (q (w 0xfc4237421d87e2 0x88e3bf8222848b 0x179a0c5c4950315 0x5c1d3426781fa) (w 0xbae057867e84d7 0x1de20b1c0af02c5 0x158c01343a782fa 0x58e0228162878b)) (q (w 0x26ea045c5630115 0x29c4ab43f58ac6 0xa4c1478a5a8b23 0x20dc2e28362851f) (w 0xd5c4e587dc8b8b 0x44c11145c78b8e 0xdcc27b82808bcf 0x18e631c853a8503)))) (q (q (q (w 0xfcc59184390e51 0x19fe1e3847308e2 0x1b0e040839707c5 0x1a4a3bcc2310cbd) (w 0x8fc3d9477f8a16 0xa5409347dd8e42 0x1c5c3c38708824f 0x10ec0fc48378e02)) (q (w 0x217e4c187f883f3 0x227243ac7db171a 0x2dfc3c44891838e 0x244653c87d89217) (w 0x20da499c2331531 0x10e43ed48378c2a 0x257e4b5872492af 0x24d439f828b0f69))) (q (q (w 0x255e4ab87cc926b 0xab24b3c2d107a1 0x18cc08180f70476 0x10c24c1c4010c62) (w 0x6921cfc42f073e 0x62c27941a5805e 0x23445f418b89d6 0x1cc397408d923e)) (q (w 0x269619388549317 0x20ac19682b114a5 0x272e0b88b7c9377 0x211a4f8c0f114a9) (w 0x5e413349f9904e 0x204112417984ba 0xbd405e4a118456 0xbd603885ae817b))))) (q (q (q (q (w 0x2d12509c8cd1311 0x110c3824a518132 0x206252dc6ff0e1e 0x2424cdc7991336) (w 0x1d0a048c0950412 0x56c3ea420984f6 0x29ee0ad809294ef 0x1462540c3770d99)) (q (w 0x3c2504aa58376 0x2b460778714801f 0x2ba63a980f30e29 0x290427c82f10c65) (w 0x299c23b8515075e 0x177409280850976 0x9dc00580f70b52 0x1674302890f0dd6))) (q (q (w 0x1ac446a89d9109e 0x4960e281c11582 0x8bc0d987270b51 0x1d44c341b3845a) (w 0xe5c20283e28bbb 0x1cd44bb8a3e880b 0x261e07487188e4f 0x299e3d784770f59)) (q (w 0x21a2455c8ab0f31 0x12c41d4b7387e2 0x2dfe0ad85c296fb 0x24a5c6ca3b0da1) (w 0x27ba281c62f0a06 0xbf416249ef864a 0x18fc18942fd877e 0xcbe246832f030a)))) (q (q (q (w 0xefe40a828b0e99 0x1fb44018a570fbd 0xf4231fc48f0912 0x209c58a47df87e2) (w 0x209e461867e8fdb 0x39a52bc0e11629 0x6ec31640e7838e 0x2e660f484108c5b)) (q (w 0x1fa405c851116e9 0x3b451089869737 0x29b44e64a2181c2 0x2b045ba86df0e7e) (w 0x210c2cf875509ee 0x1d3c1b1832314db 0x1dc451d80d3007a 0x1dc62cf8369150a))) (q (q (w 0xc941918a6d0e9d 0x28ee2cf801f0042 0x251c46d89350e39 0x105c37c803b0bde) (w 0x6c40dd81c70dbe 0x1d543a586831582 0x1c7651d87710b3e 0xe4e070839315d5)) (q (w 0x236e219842f1085 0xe4e2cf83930172 0x13d42eb8aa5026d 0x7400b84ef05a6) (w 0x1d3c56086b10726 0x1dc42cf8a3b0e3a 0x3841a58aea85a7 0x261c01c88b68697)))))))) (q (q (q (q (q (q (q (w 0xe4e07080ed15d6 0x1c76219804f1085 0x21bc2c447718b3e 0x26405789350e7e) (w 0x2ccc01c874701b6 0x2e42dd80e115d6 0x167c3aa87710b3a 0x1626169874306e6)) (q (w 0xb4c3a183730171 0x6ec09b434b8696 0x1d3c34187718362 0x6c1a58843064e) (w 0xdcc2cf87550042 0x1c741a5c2d30e86 0x29443a3471d8b3e 0xe4599874501b6))) (q (q (w 0x2e40708aeb0726 0xd2c2c487510e3a 0xb4e169874306e6 0x6c40dd89dd082d) (w 0x197c31280e1054e 0xd2e16989630b3a 0x58a2c4c10713c9 0x1c760b680af0cee)) (q (w 0x5c0d88a21108d 0xf14097892d132a 0x5e16987530696 0x28840978b8b108d) (w 0x6400e834b078a 0x5e00b82d30ea6 0x20a42ca801f04dd 0x2b3c38c45959242)))) (q (q (q (w 0x21be07080ed15d6 0x5c20b834b13da 0x2b043588ad4802f 0x1cfc1f8827904ee) (w 0x2ccc44b87450e8e 0x1b8c0708aeb0726 0x1d4c3a087390e92 0x1cf40dd801704ea)) (q (w 0x2274434434b85a6 0x21bc45bc1bb113b 0xdcc16987530696 0x1c763a5871c8697) (w 0x1d143a383f115a9 0x2bac1c986b11666 0x9dc4368ac101c2 0x1d2438e873f04f2))) (q (q (w 0x1cf43a987410e72 0x5c1a5873b05a6 0x215421b87468e3b 0xfec219863300b2) (w 0x3dc3a883f707e2 0x9dc09288690172 0x1dc439f874f0042 0x1be401d82ed167e)) (q (w 0x1c740d881c70546 0x1d2439e896306e6 0xb4c3a987410e72 0x5e1a5873b002e) (w 0x4bc4ca81b11139 0x1d4c4378373078a 0x5c1a5873b05a6 0x2bac54288b6802f))))) (q (q (q (q (w 0x1d4c024803d082e 0xee00b874305a6 0x2c544358b3d1715 0x163c4b183931432) (w 0xb4c3a9874d004e 0x5c3a18367058e 0xf540388a4c807b 0x21a42ed88e915d6)) (q (w 0x276c3a283f111aa 0xd9c1b482c7007a 0x1d0c169875306c6 0x146a01dc03b002e) (w 0xf1439e403d8ee2 0x44c0d78417023a 0xda41b282c71282 0x2864358886b007a))) (q (q (w 0x1d4c3a684bb1582 0x18ec1ea403d85a6 0x7c169875307e2 0xd9416388d511d2) (w 0xf41b4863d0e8a 0x1d0c01d80210036 0x139444f4017802e 0x1d4c56080170ee2)) (q (w 0x6c010801f05a6 0x53c50240178076 0x544268403b8962 0xfc4042403d8612) (w 0x21e41d68584824b 0xa9c36a86330a92 0x130c56086df0c36 0x53e56086b10a2e)))) (q (q (q (w 0x5462c688c503e5 0x232a169cac50b39 0xf7c49e42ed8146 0x5b4337430986fe) (w 0xb120b1c6fd02c6 0xe5c34b434b8676 0x222a268c2bf0806 0xbb2272c491008e)) (q (w 0x71c38b42ed81e6 0xb944fb834a8a93 0x16161d283970697 0x1c0231cc6390af5) (w 0x18ee07080f5164a 0x11c220ac07b0829 0x1b2c5c243c38786 0x165c07b85210cdf))) (q (q (w 0x1a8c27b827f09be 0xe1c2ce85bb1432 0x3dc337469784fa 0x148457285168cdf) (w 0x9fc26f85970d2e 0x16ec50c86a31292 0x9f41c383b30b3a 0x9fe27b8b750662)) (q (w 0xcc413f82f70ddd 0x229c3418517045e 0x16743128a191292 0x2dd413e83870766) (w 0x2ec02c427f89ee 0x147c41583d10fb2 0x1474330864f09b6 0xd5c00283d485ef)))))) (q (q (q (q (q (w 0x18c18983910b5a 0xbdc2968a310836 0xbcc17c84bd1026 0x201c3e3876b0c66) (w 0x1a8c37986610c9e 0xecc50b86bf1432 0x13dc5ba827d070e 0x18e32b86430f66)) (q (w 0xadc2f284770181 0x2864351851300c6 0x13dc33780f716ea 0x1dac0e081030f66) (w 0x1f62031c807038a 0x18c36e836d120a 0x14740ed8989090a 0x3dc337841702a6))) (q (q (w 0x9fc0d881bb0d2e 0x16ec40387c70ed6 0x9f41c383b30b3a 0x1ecc40c84f716ea) (w 0x85c3bb862e80c7 0x18c11681d31532 0x9f42ce86050c4a 0x54c57740638f66)) (q (w 0x6c45bb80648183 0x96404c87150182 0x211a060c9790f66 0x6aa15bc1b101de) (w 0x54c06082b7008a 0x3063d9825912f2 0x1e0a12cc03910fd 0x1ccc11f80ed16c2)))) (q (q (q (w 0xc8c2288a70856f 0xa243a887b1103e 0x260c3eb828704f2 0xff430d8aab06e6) (w 0x2e411b83f9131a 0x2d844f688871582 0x200c3e287690376 0xadc39980ed0f06)) (q (w 0x3b455f8926850f 0x1f5a179c59d0c4a 0x10cc5578a65043e 0x87e3c18a191292) (w 0x27b410f82f30f61 0x1ccc07687830376 0x87e14382b7103a 0x1e0c143c23116c1))) (q (q (w 0x25ea15bc73301da 0x9e40bd87b10bce 0x207431985b305e7 0x10d421b88dd06f6) (w 0x8ac11d823f046e 0x27b44438a1910d2 0x200c3e2876916c2 0xbde3fa80ed0f06)) (q (w 0x186c55582f31305 0x2b04115823711ba 0x6ec5b089ed1432 0x1e0c40187c50ed2) (w 0x20741fe83f901da 0x1ccc17b898d07fe 0x87e15b879b043e 0x21a421a836f0c65))))) (q (q (q (q (w 0x230c1b58a89110e 0x8ec58a42378de6 0x167c40e423b836a 0xbe40a08844856f) (w 0x28644a48b53154a 0xbde07a8b3285e7 0x3c444b4313843e 0x9f414587b10ea2)) (q (w 0x1c4a1b6c21f04ea 0x1e0c05f836f96ca 0xdb4423439195c2 0xdb41c843f995c2) (w 0x1e0c189836e8723 0x2f2189c36d15c2 0x29f41b8865f0b9a 0x26c05ec4450de6))) (q (q (w 0x1c4c07a82590f62 0xc4c3fa83f90372 0x1da41b683910ea2 0x2b843c188030f8a) (w 0x2b844f6409b843e 0xfec40e43138f06 0x614231836d8b3e 0xc4c04d881f0f8a)) (q (w 0xeb4179409b875a 0xdf4555886313a2 0x2b0433a89530372 0x2fc12c893a85e7) (w 0x87e189821f01ea 0x205c4a981f705e5 0x1e0c40187c50ed2 0x87c389831315c2)))) (q (q (q (w 0x1ac404d8aa484b3 0xdf456080b910d2 0x87c389825909a6 0xada04dc78315c2) (w 0x87e1be88691122 0x9d405f85f31275 0x96410f871284b3 0xa7c2a5421f95c2)) (q (w 0x242212cc8030ed2 0xc4e07882f38146 0x20140b1436f8136 0x1e6a1c8c0af0136) (w 0x197c0d8823302be 0x207c13e809b0fd2 0x4fc2ac43f98f62 0x5fc13e82770b52))) (q (q (w 0x2354436865f109e 0x5fe36288030ed2 0x1cca26dc37306e1 0x8fe40e823f06de) (w 0x20aa28fca270a35 0xf341ab441b8836 0x148653c837306af 0xaa0ffc1ff11e9)) (q (w 0xffc15b402b81d2 0x207c434836f0e66 0x2e421d87510872 0x44c4ca42b795c2) (w 0xdbe04d84d50946 0x29bc1b78a6b1059 0x23544ec8811144e 0x28644648ac10d62))))))) (q (q (q (q (q (q (w 0x1ccc1f887e707d6 0x2b84434881d07fe 0x66c0bf8b7086df 0x1da4507844d0c4e) (w 0xfc450c88c91006 0x2b8444f886907f6 0x10ba0bfc2331582 0x1e6c0bf830b0bde)) (q (w 0x26c1b78499151e 0x205c24280b90866 0x167c40e82b70fea 0x8e4141417f95c2) (w 0x13e431884470206 0x289c28a81c1038a 0x5fc3eb80bb0a3e 0x20741f883fb0fce))) (q (q (w 0x200c3e287690b3e 0xeb456086b10c36 0xadc57088690172 0x5fe2be8817090a) (w 0x1b541c381fb0cbd 0xbe4569819b81ee 0x4fc3e280b910d2 0x2b0435889d70dba)) (q (w 0x2b8440b817f103e 0x1d4209fc7691006 0x10cc40f8371145e 0x1fd409f8ae10172) (w 0x2a34573417f856e 0xb74408821f0cbe 0x200c3e2859f103a 0x2b04358861b15c2)))) (q (q (q (w 0xeb41b6857d09a6 0x5fc57088690172 0x17f45a4413f827e 0xf120bfcae10136) (w 0x1e6c115807f135a 0x6c404d886d162a 0x1ccc1f887e7027e 0x2074570886907fe)) (q (w 0x207c2c18518843f 0x6c410f88470b3e 0x1ac457080b9027e 0xe443d8413f9582) (w 0x2b0430d881f157e 0x24ec11f859f15c2 0x2b8458a88470722 0x26c0af83c4843f))) (q (q (w 0x57e40e821f0362 0x144c066851304b1 0x57c3cd82330552 0x186c46a884f15c2) (w 0x15f410f813f1582 0x1dd438940cd903a 0x26c1b9837d0fae 0x167c066415f86d2)) (q (w 0x8e609783c4819b 0x8b43d883f90cdd 0x4bc0bf81910f36 0x12942708811102e) (w 0xc2c0898a1502a6 0x10c1b181ad0356 0x57c3eb8713058e 0xdcc1be85110a26))))) (q (q (q (q (w 0x87c0d880cd103e 0x2b8404d88030ed2 0x2b0430d88d513b2 0x4fc1b48a190d46) (w 0x3365b183528137 0x225209fc04b0c21 0x143c4f3415f8376 0x5fe50c886b13be)) (q (w 0x19420c8c541070d 0x36422480e1158a 0x1a8404d41ab8102 0x10d421b85f8843f) (w 0x96620d846c847f 0xa0e31580bf130d 0x20d416282df1489 0x243c0cb825c856f))) (q (q (w 0x14f404d419783b6 0xdbe07f825c86db 0xe1423a852506d9 0xe46360870686db) (w 0x86a1fcc0b11211 0x1b7c438441b96be 0x80e560862f0406 0xa0a217c97d1659)) (q (w 0x2e3c3d1444981da 0x5e2251c7b50f5e 0x4f609e81db045a 0x5e64d380331561) (w 0x26a26ac9210135 0x14740f7439b8736 0x7960f2809a83df 0x26a289c5570135)))) (q (q (q (w 0x14ec04d45158a72 0x11fe23f809a8a3f 0x1212260c51d0981 0x14c404d44858a3a) (w 0x14c629a809a8a4b 0x26a297c52f0135 0xe5c04d4025804a 0xe661cc809a872f)) (q (w 0x26a1d1c51d0745 0x155404d41e983d2 0x14e64ea809a8a6b 0x26a241c51d0905) (w 0x199c04d453b94ea 0x152e42d809a8a7b 0x26a16dc51d05b5 0x147455d4555935e))) (q (q (w 0x79e0f3809a8aaf 0x26a2e6c51d1391 0x14dc04d44e789ce 0x179e52c809a8a6f) (w 0x26a2fecaa90135 0x2a7c04d4657927a 0xbfe17f809a8ccf 0x26a1dec3bd0135)) (q (w 0xb5404d46979546 0x1046208809a85ab 0x26a350c8290135 0x2a0c04d45058a0a) (w 0xfd628e83f48d7f 0x26a05dc51d0175 0x250c04d46c5944a 0x1bf628e89448ddf)))))) (q (q (q (q (q (w 0x26a175c51d05d5 0x147414c47139082 0xd261a4809a8533 0x26a17dc2fb0135) (w 0x27ec04d46af8d5e 0x81628e82048e3b 0x28d235ec6bd0135 0x69c04d47338a3a)) (q (w 0x1ce628e8b90834f 0x2922103c2070135 0x14741d0473b8a3a 0x1b0e361809a8743) (w 0x26a0f1c51d03c5 0x14741054745921a 0x1d46442809a8417 0x26a1cfc51d073d))) (q (q (w 0x165404d4769934a 0xbf617e809a8b2b 0x26a28ec51d0c7d 0x18e404d43098612) (w 0x16162c2809a8c73 0x26a31fca0d0135 0x134404d4405880a 0x1dd65cc809a89a3)) (q (w 0x170a04dc5770135 0x1a6408184c702fa 0x146c19b82f90c62 0x1dac4a488dd154a) (w 0x5f60dd88070f8e 0x58a19bc3eb0af5 0x30c2e6839b13e6 0x26d40e74577815e)))) (q (q (q (w 0x9bc14880bf1342 0x23040b68045015e 0x5b41378273008a 0x7e45504291815e) (w 0x26d40b188091636 0x49c149859f002e 0x19dc2bb82750522 0x2bc022816d04de)) (q (w 0x4420fcc91d00fa 0x20ea0e5c1cb0392 0x246a148c04502e2 0x2d7c48742938146) (w 0x276c01089048aef 0x2d7c10c45cd8096 0x6c42f7891b00e2 0x38a33bc113162a))) (q (q (w 0x374179807d0aee 0x1140fc867701c2 0x295c48440e38226 0x26540d781b1003a) (w 0x2c52071c04501c6 0xdcc5a942f38ef6 0x12e407182310e4a 0x106a2bbc91b00fa)) (q (w 0x1c403e872103b6 0x1c8453f87188837 0x99c06687468cef 0x1e0e5c1820904f6) (w 0x1e0c3d188670c75 0x230c358851b0916 0x5dc3798ac1108e 0x19dc4288615039e))))) (q (q (q (q (w 0x6c407081f9032a 0xa4c04c80b10bde 0x44c20d80df01ba 0x8c4116822f058e) (w 0x12bc42484b107b2 0x106e0fc804501c6 0x23440d8801d0aed 0x86c0898995035e)) (q (w 0x11420d81db16be 0x1f403882310e42 0x1e2071c0e303f2 0x1f5403cca1908ee) (w 0xfc43fb441b8fa6 0x18ee2fb859c8aef 0x11c233bc11313cd 0x1d4c21d868b00b6))) (q (q (w 0x16e3d988070ed6 0x1a2e3d7887b0f59 0x75c33281fd139d 0x145a3c1c59d0b76) (w 0x1e22132c51904ca 0x1e6e3d787ad161e 0x10d42c0c37b0b01 0x197c434888704ee)) (q (w 0x1b1c2ef47b1962a 0x1f1653c87a28bbf 0xa6a3ebc1db15e9 0x54c3b8418d831a) (w 0x9f43f480930537 0x1f9e21c80b88ee3 0x9723fac14115b9 0x6e422140c18182)))) (q (q (q (w 0x201607487529007 0x204a408c0e90e7d 0x16ba40bc7b316fe 0x2cec3a9481d83b6) (w 0x241240fc0b916e6 0x2c6410a482982ca 0x1142b54841842e 0x1d322b5c1070262)) (q (w 0xe2c006484581d2 0x18bc0fe85509093 0x14ae0ef809d0a56 0x8522a8c99d0221) (w 0x2e0c15081531112 0x233c46a85b51312 0x1e3242ac1db142e 0x1c1a42dc18114f2))) (q (q (w 0x284c230486784f2 0x21be0198ac488c3 0x1b82438c38b0c51 0x8cc154413f827e) (w 0x21fe5ae86f28dc3 0x22163c8899f0431 0x22263cf8b890e6d 0x1e2173c2e71399)) (q (w 0x10cc2cd488b89ee 0x23061e28808913b 0x1d2a462c0991145 0x1d12465c72d138e) (w 0x1cb2468c10f03d6 0x264076879500a6 0x29ec423874b03b6 0x243620b8a7f0af2))))))))) (q (q (q (q (q (q (q (q (w 0x124c24886770961 0x2c2c3f746778376 0x47c2cd84510206 0x9dc13c874b022e) (w 0x29fc57a89e704ea 0x56c33b8ab70af2 0x125c24886931002 0x1efc3b18495090e)) (q (w 0x6ec3a281d10f56 0x4340878109082e 0x124c45988c08cef 0x167c46888c18922) (w 0x8ac58446778cee 0x167c4048239024a 0x124408788b3156e 0x19dc249810d0212))) (q (q (w 0x8cc1f882968473 0x1c340538064923b 0x38407480ef0e96 0x2486086810f0212) (w 0x21b4493c5810171 0x9d413b859b0866 0x125c14b865f07ee 0x1efc3b18495090e)) (q (w 0x42408786b91012 0x1c3249dc10d041e 0x424077844910a2 0x24ea49ec10d021e) (w 0x167c460493b8b3e 0x1f8449e893b0f2a 0x167c40448c18f56 0x1424386493b923a)))) (q (q (q (w 0x38407480ef0e96 0x42411c87951276 0x8e6460810d021e 0x1fbc0de82571689) (w 0x12c42198451156e 0x9d436081130b36 0x243446a89e70e96 0x124c24b849114fe)) (q (w 0x43c08481bb092a 0x6f620b815b021a 0x4743ca859f004d 0x56c0dd849913ce) (w 0x17d41a94257882e 0x44c163837312f6 0x27dc25884af0fa2 0x12443f782570ffa))) (q (q (w 0x1f8420b815b0926 0x11442cd41bd837a 0x29fc486874b04ea 0x1a4c0dd8801037a) (w 0x125c2488239082e 0x6f633b87ab092a 0x2643a589590891 0x10e4101802d1736)) (q (w 0x9f43df8763090e 0x4343d581bd120e 0x22e211cc10f0212 0x1e5212bc0e101da) (w 0x7bc112872d0462 0x10b42bd83db0816 0x2e6c54c84330456 0x241c249849704ae))))) (q (q (q (q (w 0x186c087810d0212 0x6f42d087ab1582 0x8ac06a822484af 0x1cb40768a3f0ee2) (w 0x18bc3ca81d11226 0x168412b80990cfa 0x4240de890704fa 0x2b0430d810d021e)) (q (w 0x35611c87ef0f56 0x13dc0cd8a6115a5 0x7143df8763090e 0x62c1ee87d08473) (w 0x1fbc11c88011106 0x12445cd8abf0872 0x1bcc32787ab0586 0x43408481bd120e))) (q (q (w 0x2b41014239821e 0xfc4f887ef0872 0x3840de890704fa 0x3a43a580ed0e5a) (w 0x16ac11c80ef0e1a 0x2b0430d86b101aa 0x4340848ab70f56 0x124434940ad821e)) (q (w 0x243440080d5892a 0x9f405684170376 0x43c08481bd120e 0x165a056c7ab021a) (w 0xcdc239420389ae 0x85449085810456 0x1e5408981db04fe 0x125c24888b30962)))) (q (q (q (w 0x1efc3b18493090e 0x202437988c3015a 0xe1c2a3843d0322 0x10e43f7859d0c0a) (w 0x9f406a880105ce 0x4240de89070f56 0x2432056c10f021a 0x200405684170376)) (q (w 0x6f4483827d01aa 0x1eac086810f0212 0x3840228a54815b 0x105c4598ab70472) (w 0x1d142d581d10af2 0x1fbc3a5853711a2 0x10e4222861b0d62 0x125c24882e71582))) (q (q (w 0x6f4483827d0926 0x1eac086810f0212 0x74410140d5815a 0x2b406a88010e8a) (w 0x4240de89070922 0x2b63d5810d021e 0x2b407680e91195 0x10e427b8a0a81ab)) (q (w 0x6f60fc80ac8323 0xf64404808b0d71 0x26fc1f587d10af6 0x124c24b8491110e) (w 0x43c0848b610456 0x2b0433a80d5021a 0x1fd20fcc1bd082e 0x160c552851706f6)))))) (q (q (q (q (q (w 0x6ec3df8763090e 0x1ac406a8b6113da 0x7e40de84171582 0x80c2cd880c8407) (w 0x27b413a81f90866 0x125c06a81bd082e 0x22cc04540d5892a 0x24744f68795082e)) (q (w 0x167c3a5880901d2 0x12442cd8275052a 0x2b424a8493092e 0x43c08680d50b56) (w 0x2de4434408b8212 0x211c0fd858101ee 0x1efc3b184870cbe 0x110421e80d50b56))) (q (q (w 0x43c0868109120e 0xe1c49084330116 0x1254248816f1002 0x241c21c87ef015a) (w 0x43408484330116 0x2fc386416f821e 0x105c4f680ef037b 0x241c222874b02de)) (q (w 0x43408484330116 0x8447d416f821e 0xdf436641f9899a 0x5bc13a81f883f7) (w 0x22c48384390fde 0x43c08680ad0866 0x16045a5408b8212 0x23dc1f683350af6)))) (q (q (q (w 0x2e430d86df07d6 0x121c24b8ac1110e 0x16ac3df87630926 0x424087810d01aa) (w 0x167c47b40ad8116 0x3540868109021e 0x22c056880d110e 0x3bc0de874a8117)) (q (w 0x43c084808b01d2 0xa641d1408b821a 0x1612056c34d034e 0x35624c81e31446) (w 0x31e00a801f018d 0x2082084c3691135 0x2ae4238410d966e 0x5be163887e821f))) (q (q (w 0x5d20dec35d0745 0x24140d68829025e 0x8341ce41758096 0x2cd449841e38116) (w 0x5d40f182bf0582 0xd6c056826b01b6 0x188a0bac0810096 0x176c1b486f1104e)) (q (w 0x16c3fb41f9926a 0xe140fc859f16e6 0x2b41b484170602 0x1ec05f85db0102) (w 0x22c41a839902ea 0x20d41db8081037a 0x2c40f1405b8116 0x20402d894f073a))))) (q (q (q (q (w 0x5bc1b2405b808e 0x11c180838500e2 0x1c443f405b80b6 0x167c44440ad870a) (w 0x864442877b143e 0x1cba0bac38500e2 0x5d60ba811d08aa 0x2d8450f87810ef5)) (q (w 0x16d41c281750f22 0x5d6560861b11aa 0x5d40dec83b082d 0x24220bac04700b6) (w 0x239c18285cd166a 0x17ec23841e387b2 0x32c4bb84330432 0x93c03689b30606))) (q (q (w 0x16240e780f90112 0x11c2e689b51212 0x25a20fcc39706d2 0x2b040a2861b0606) (w 0x7e420b81310376 0x14bc1cb8585056e 0x35408981e3090a 0x1c40ba84990c7a)) (q (w 0x22c02383db00b6 0x7c18e80150042 0x20c1858323064a 0x10ec43140d580b6) (w 0x4c637f87910e7a 0x210c232859f103d 0xb1c1e9868f169e 0xe14379887f0cc2)))) (q (q (q (w 0x16403880db01e2 0x35403e801f008e 0xf5c02c40d58646 0xe1403882c707be) (w 0x16416380ac82eb 0x2b606a8a9307be 0x31a06ac66102e9 0xe0415b83c90776)) (q (w 0xd9419d862b0bb6 0x16c04183df06ce 0x22c02380ad01c2 0x5bc070813480b7) (w 0x1f402c838500e2 0x43202dc0ad00b6 0x2b62b785730a82 0x279c2ce8179111d))) (q (q (w 0x43604582c4818f 0x44209ac08b0811 0x22c37341118116 0x78e045844e82f3) (w 0x10aa0fcc08b14c5 0x22c36d42038116 0x8e60458a5e841b 0x392127c08b0779)) (q (w 0x22c17d40e58116 0x92e045824a84af 0x61a126c08b0499 0x22c41a41878116) (w 0x4a6045812884d7 0xc6213fc08b0b89 0x22c35a42958116 0xade04582fc8533))))))) (q (q (q (q (q (q (w 0x1e3a0b1c08b02c5 0x22c0e542c38116 0x22e04585508397 0x2b6a162c30b13c1) (w 0xb9c32f88470766 0x2e0420b42fb870e 0xbf63d082b50562 0xc061d2805b08cd)) (q (w 0x287c3dd430382f2 0x4f455f43058f92 0x268a18cc27d1532 0xcd65a882b3056a) (w 0xcde15982b11605 0x10921a9cb5707a1 0xb6615982b105b2 0x4741adcb6b094d))) (q (q (w 0xd763e082b5055e 0xe5e15a82af131d 0x225a1d1c95b1149 0x8cc0708ae304ea) (w 0x1f242cf87c70dc6 0xac450c86a31462 0x14b21d2c1bb056a 0xad446a86c10a1a)) (q (w 0x1f1c1198aed0566 0xf0414c43b78376 0x1eec3db80b30b7a 0x167c3e48337105a) (w 0x2324336852d03a2 0x286437986c10bee 0xac415788d50b3a 0x6ec1db82b3056a)))) (q (q (q (w 0xa663b983a50f86 0xe8a1dbc17b0cd1 0x25342e1827502a6 0x1a5431285f70c0a) (w 0xad4157811d1482 0x15ba1ddc2330376 0x12e40fe851710a6 0x44c08a86bd0b52)) (q (w 0x15a1dec75d0f7a 0x1af45398143028e 0xda402684b90e06 0xbc4a485190a2e) (w 0x83c1d181a30c02 0x13d4070847f0376 0x1dcc1dd87c109aa 0x8540db81e08287))) (q (q (w 0x17c442b85b50d62 0x13d42f183bd0286 0x54c0bd84d502c2 0x94c000875d0f7a) (w 0xeec3e082330376 0x613a87730f86 0x29cc39181451619 0x12e41f580870d7a)) (q (w 0x145429f856f0ae2 0x86410a807103a2 0x213c070847f041e 0x2bc428d41438b6a) (w 0x50c08986bd0972 0x17c442b884f0d62 0x85c0438722836f 0x14540ba81d1012a))))) (q (q (q (q (w 0x15cc29f83eb0d8a 0x213c2da88e90ade 0x1c0a043c0e108fe 0x146c1b4804d00ae) (w 0xf40a680870d66 0x1af4502803b0972 0x684089802f043e 0x6ec00081b7033e)) (q (w 0xeec3e0847f0466 0x3843e187730f8e 0x12e401e80868003 0x44c10f86bd0076) (w 0x4153861f0286 0x1f0423f82330376 0x1f0c3b987c70776 0x63b985630dc6))) (q (q (w 0x13d426a816b0221 0x79c25c84cb0a2e 0x135c4f3404d88fe 0x1af45398113020a) (w 0x43e3859f009a 0x6ec1078ac10d62 0xd743e1847f0ee6 0x63b983a50532)) (q (w 0xabc026c8c71431 0xcd43d040578562 0x1f7a0a1c001010f 0x1ee40a6c2b3055e) (w 0x5d623f82c282d7 0x11fc2cf82c30609 0x23544ec83970f82 0x1edc3b982b30562)))) (q (q (q (w 0xbf43e1814300ae 0x11fc473419f8002 0x1f1c0a687b906ba 0x50c5ab87c3033e) (w 0x43b9820f05fa 0x1f0a000c0570f6e 0x20ec0a98b670522 0x83c15a82b10096)) (q (w 0x15c3db41438002 0x3a426741438286 0x11443a0882d06e6 0x67e15882af0866) (w 0x1edc18082e50405 0x50c15882af105a 0x1f1a0b5c16b0736 0x193c330816b0b3e))) (q (q (w 0x2d43dd416b8de6 0xac43be8099084a 0x22d408841b78566 0x28c43e486170416) (w 0x2d9c50c81530d46 0xad415881b70f86 0x4379866d041e 0x7860e88b58836f)) (q (w 0x21c15982b5036e 0x6de41687b6810f 0x193c15882af010e 0x2e1c00040878de6) (w 0x6dc0a1808708fe 0x1bcc32782b1055e 0xb6411982f48287 0x1d0409387a104b6)))))) (q (q (q (q (q (w 0x1f1c416843b0f6e 0x1eec212841f0b3e 0x1a8c51887c902d6 0x50c3e18b671432) (w 0x1bcc327866d010e 0xacc15a82b1055e 0xabc1a940018002 0x167c3e440878566)) (q (w 0x44435f87c2824f 0x89c1918a31025a 0x23fc12487c903ca 0xfcc3e387230b3e) (w 0x23a403883d1029a 0x286446a887f0d46 0xacc15a82b1055e 0x1c8a0a1c0010f16))) (q (q (w 0x44c1f982270492 0x290425383d10f8e 0x21fc43588e900e2 0x50c3e08a1911aa) (w 0xad415780570f6e 0x1ee4000878b0566 0x2a6c193818a8287 0x1e2c1cd853d08fe)) (q (w 0xe6c417416b8002 0x50c000878b0317 0x28c409341b7869a 0xad40db816b0f86) (w 0x20b4324869f0286 0x28a20b5c2af0562 0x1f0c51887c9033e 0xac441686490d3e)))) (q (q (q (w 0x50c1cd82b5055e 0x199c19386a0833f 0x1f1c52087c1033e 0x20b432589d902d6) (w 0x50c15a82b1055e 0xc8c058853882d7 0x50e0a1816b0f6e 0x16420b5c0810ddd)) (q (w 0x1340d3419f80f6 0x43c582b1055e 0x5365ab814c809b 0x24a42cf83370f91) (w 0x1f1c0a187bb142e 0x49a0a6c7b9029a 0xda413587030ede 0x1e840a187bb06c6))) (q (q (w 0x1eda093c7b7009a 0x100c36141b7808e 0x49a0f3c0010f16 0x79c3db81b7064a) (w 0x23142124127829a 0x138c0db86a50cda 0xac409387c302b6 0x1343d082b3056a)) (q (w 0x1e2c0a681430f76 0x9ec30941278002 0x264070866d0e82 0x30c06e82d90526) (w 0x1eec02687a10102 0x1e2c0a687b70286 0x49c3b981438002 0x1edc09387730092))))) (q (q (q (q (w 0x1edc0248142824f 0x13602682fc8093 0x276c1b181090f81 0x1edc02687c3064a) (w 0x6ec09387c7029a 0x1edc02380490ee6 0x6e40d5404980ae 0x19741f580c30ee6)) (q (w 0x384079870306ea 0xabc45180d9005e 0x43c580810562 0x6e4169404d8146) (w 0x1343db804b0ee6 0x1c0c07088a3005e 0x20405180d901e6 0x1ee2026c0010f16))) (q (q (w 0x23fa02bc04d010e 0x1f1c391807b03c2 0xad402b83f107e6 0x1ee4000878b0566) (w 0x2d62026c049009a 0x74402482b3056a 0x1c8c03d88ff0093 0x21c1f883f30f8e)) (q (w 0xd6a02bc0010f16 0x1dca043c2b5055e 0x21c3e088f516c2 0x894114822b0226) (w 0x15c3dc80810092 0x1e2c026874101d2 0x115c51440018002 0x1364ab86528093)))) (q (q (q (w 0x19d42398b39110d 0xdf45c940579582 0x2b0433a80570cfe 0x3bc15c8862810f) (w 0x415189268187 0x7040e2828d0876 0x49e23f84e68213 0x11fc4cb899301bd)) (q (w 0x53657d8b608287 0x1e743cb83731135 0xeb40be41ab8376 0x8bc4888373137e) (w 0x2d840fb81ab0dc6 0x27b437988c31432 0xd42d1417d829a 0xda445e41ab8002))) (q (q (w 0x2c406f41b78846 0x2c326812283c3 0x128425384bf01f6 0x18c42f0868708fa) (w 0xc3418882d10c66 0x14fc28a400b8002 0x2bdc3b2412383a2 0x1f8a0f3c0fb0202)) (q (w 0xfc42394203964e 0x87e5b987d88417 0x2ea114c3f308e5 0x109a135c3010816) (w 0x5cc350847f003e 0x3d402080d68533 0xa9e07980648083 0x1582157c3851471)))))))) (q (q (q (q (q (q (q (w 0x400142b18002 0xace00085ac8007 0xb7215ac0010b61 0x422342b98002) (w 0xaee00082ba85a7 0x17e216cc0010c61 0x431942dd8002 0xbf600085a285eb)) (q (w 0x28ca182c0010b4d 0x436c43258002 0xcde000869a866b 0x25b21a9c00114a5) (w 0x42d2435b8002 0xe5e0008acc86bb 0x2b4a183c001060d 0x407f43a38002))) (q (q (w 0xe96000846281ff 0x2c2a1ddc001087d 0x40c143bd8002 0xb6000802c8307) (w 0x10021e0c0011591 0x45bc43c98002 0xf66000858087a3 0x8da1edc0010a05)) (q (w 0x40a742378002 0x2f600080bc829f 0xdba1eec00115b9 0x411f436f8002) (w 0x600087b0847f 0x6b20b1c0af02c5 0x1652200c4170362 0xbac1a4417382e6)))) (q (q (q (w 0x77e0ef8af485d7 0x2c43c2805b0861 0x71c50d43238646 0x167431288470552) (w 0x1e7c2db86fe8553 0x1bfa204c7990f12 0x24cc40c442390c6 0x109640d87990f5e)) (q (w 0x682213c39b0859 0x3920dcc1b90066 0x2da41a440ab8156 0x197a072c7b50456) (w 0x94c072442b8456 0x105c0dd832881cb 0x2bc139815302da 0x17f41a4811304ea))) (q (q (w 0x1cda072c1e901ca 0x394103807b01da 0x29407487548653 0x26e2052c0e50652) (w 0x1cc072c7eb1646 0x200a194c7eb0e6e 0x2c442f443f8066 0x10fc20b80db0522)) (q (w 0xbc107849906ea 0xdd45b1838d1056 0x1fe2223c7eb05a2 0xdd407887550056) (w 0xd1c0b680228057 0x8e05988fb0d1a 0x6fc0e18afd07a1 0x1a14187865f10d2))))) (q (q (q (q (w 0xdd43b6880b1036 0xcb405c40b38f6a 0x202c1f783ed06a6 0x21a43f582d11056) (w 0x8c49a80b309a6 0x20ac185802b0832 0x105c078875505a2 0xdd41948447087e)) (q (w 0xe32011cb630fd6 0xdd4011802f16c6 0x238442f40238fd6 0x105c017830b122e) (w 0x2d8c4e1838d1056 0x12641ba80a50906 0x8c3cf87eb05a2 0x2960f0885e8057))) (q (q (w 0xaec00586c70a55 0xfbc1f683cb064a 0x21a41e8886b0d82 0xc3450c88d516e6) (w 0x20ac01781e10ff2 0x1ed45b189c3071a 0x1db440580710056 0x2e3f582d106ea)) (q (w 0xbc1a984d30149 0xc441586d3115e 0x2d8c05c887f071a 0xb244dc807b07da) (w 0x8c3cf800b01ca 0x1fac3b6880b05a2 0x1b4c1e8400b86ea 0x8e03a83cd064a)))) (q (q (q (w 0x8cc2b88523042d 0x2bc05189348057 0x29643187168063 0x1d540578a7f0f69) (w 0x2ce2f781b10146 0x11ba072c69d0555 0x23ac46183d3152e 0x16a20b6c61b0c46)) (q (w 0x12c38241bf85fa 0x11fc32b404b807e 0x1bac150825c8387 0x23542ce85b50b76) (w 0x233421042bb83b6 0x1c410d426184c2 0x5fe0bf80788593 0x2f614580bd108d))) (q (q (w 0x23620b8c1711559 0x2c402281930b26 0x64e42c8171064e 0x2092194c3eb10d1) (w 0x7cc0fb832d85f2 0x186c33a82ab055a 0xd4e24e8528868f 0xd1a0ffc1ff1359)) (q (w 0xe3628d8519030a 0x97c049815501fd 0x43212fc59d0b76 0xe5c08142e385c6) (w 0xf2e0778716872f 0xe861f383a107d1 0x13c21e6c0ef0e1d 0x52c0c343e982a6)))))) (q (q (q (q (q (w 0x19f20d6c1ad035e 0xfac180443f926a 0xe4e4468392888f 0x2072031c0631041) (w 0xf82227c67d0542 0x10c20b445180b6 0x119e2d982f488c7 0x6cc0aa821104b9)) (q (w 0xa841e081ab0b52 0x17dc152822f045a 0xf6c150821688df 0xe4c02c85dd03b2) (w 0x1d3a0ecc59d0c0a 0xf6e43b80e9017e 0x16ba10bc605042d 0xb64364854f03ea))) (q (q (w 0x1c004887a88e7 0x1d1c37687f8800f 0x12461688202890f 0x1de2249c4b5082d) (w 0x7441b6449584fa 0xdb608e89b70436 0xaaa24bc2790275 0xac1e9449d84f2)) (q (w 0xae42785b511d2 0x1d421e9c27d1519 0x189c11f44a18732 0x19842ad82ef1092) (w 0x8fe379888710d2 0x1e9a177c339082d 0x14a429381db0716 0x4f614f813c8673)))) (q (q (q (w 0x9a2253ca790fa5 0x15dc3ec88190622 0xdec434431187e2 0x2b0430d8318895f) (w 0x1aa418cca17119e 0x12d647c885a8963 0x26b2265ca430f89 0x9f417d41ad835a)) (q (w 0x20641b98234899f 0x8d63ec87f71026 0xdcc4b382d104b1 0x9663ec87f71026) (w 0x1e6226bc2490d21 0x139e5b38b1512ea 0x1e2439e82810f31 0x9143ec42818f1a))) (q (q (w 0x181c42044f1937e 0x11f415a86888a07 0x68e0dd81a2856b 0x6b2284c56d100d) (w 0x155a0d6c12f03fe 0x111c02c41ff80fe 0x7fe0ff8b16888f 0xd94089802f12e5)) (q (w 0xdf444f44b7896e 0xc04521450d838e 0xc0402c452387d6 0xa5a293c3eb07e2) (w 0x148c295c7b31216 0xdcc1a3851a8a5f 0x6b60d68416868f 0x14de081843505b1))))) (q (q (q (q (w 0x1546245848d0a2d 0x4440a9850709a9 0xb54089812d12f6 0x141e15985e885ab) (w 0x1622adc6b1068d 0x7fe3ec83f103fe 0x2c2437e810b1395 0x4bc0ff82970456)) (q (w 0xdcc45b41ff8fb2 0x9dc0e285028ac3 0x12742ad456d84f2 0x264449449d8c36) (w 0xb841c0835e8ae7 0xe062b087a285c3 0x1586245848d14dd 0x25ea2b6c56d0dc1))) (q (q (w 0x1aa43ed457781f6 0x10e02182948b03 0x4222c1c23300c5 0x1b8458883f70a8a) (w 0x1e24485852b10da 0xfdc1fd82b88213 0x71c06145858d62 0x11741fb82b88187)) (q (w 0x15841b98a79137e 0x1ecc08487a68573 0x1b3c30d87a90eb6 0x1b8c2b641099582) (w 0x1e5c0ed886d0466 0x2b0430d87fb0eca 0x1c5a1fbc8d50b6a 0x13f426f445d8016)))) (q (q (q (w 0xf14410415982b2 0x2b403883e4878b 0x8cc2d7852d052e 0xb1c1e2879f03b6) (w 0x206c23b8a1d1482 0x2b0436788151042 0x2b646a86c113b2 0xf162d986cb0ab1)) (q (w 0xf964df84330ed1 0x13f6247848d0b0d 0x156609a89d30219 0x2b0453c85850171) (w 0x204c54e87f68adb 0x6de0db8ad68b0b 0x1ed2156c1c50559 0x1e8a2c3c7a70fce))) (q (q (w 0x8bc156459386e6 0x2a6425c834e855b 0xd3e13e86dd070e 0xaf415f840704ad) (w 0xafe12386fc84af 0xe6c4df84331451 0x1ffc18c881a870f 0x16562cb8814880f)) (q (w 0x2b04358838d108d 0x1d9c0ae876c871b 0xb8a2cdc0fd0202 0xb8e1f183e7072a) (w 0x126418084030695 0xade18b82b68697 0x1e7a18bc89507b5 0x22ac3cc8ab302ba))))))) (q (q (q (q (q (w 0xe561bc833482bb 0x12ba080c1010569 0xb5c15842b587f6 0x12fc0ee81d502fe) (w 0x4743cd821b0d16 0x1ebc3c487ad0f52 0xfee46a89d90b6a 0xb7c09a84510ab1)) (q (w 0xc142e04135821a 0xc1600282df806e 0x914223405d80ba 0x91637988c3110e) (w 0x1ed41b482c50abd 0x287a162c7a70b0e 0x23c40a44038716 0x195a223c11d134e))) (q (q (w 0x745be445180b6 0x23c3da401d917e 0x98a047c7a70e02 0x16ec0eb8783083a) (w 0xef40ef41d78b3a 0x13ec0eb810306ba 0x1e4c455807909c6 0x45c50b869f0eb2)) (q (w 0x185203cc797023e 0x45e48c80b910a2 0x26fc16885611375 0x75e1f783ed06e6) (w 0x1f120efc9931045 0x164c2c34263963a 0x2c4193839e86bb 0x10d415a800e873f)))) (q (q (q (w 0x1f6423b84bb086e 0x27643e987cf0f9a 0x75c02c400f91aa 0xdb443f43e587ca) (w 0x26dc2ee810100ee 0x1814269811d05a2 0x107646a89d90b3a 0x1bcc4618843137d)) (q (w 0xb6e16d834a895f 0x14b22acc9e1082d 0x21c43fc455f88f2 0xdd41b845878e6e) (w 0x1ed4380873f0f46 0x243c1a9856e86eb 0x14521a9c1db0a82 0x13d4565454183d6))) (q (q (w 0x59e0b384168adf 0x105a0d4c1a9082d 0x4bc20b41af835e 0x1160228416825f) (w 0x105a01fc03f082d 0x72420b412b8256 0x5960b284168393 0x29ca2aec55d082d)) (q (w 0x173c20b45a3832a 0x169e0ca89388b4b 0x105a2d5c19510f9 0x252c20b45ad91ca) (w 0xdfe0ca837e8b63 0x105a2dbc19511cd 0x247c20b45c1932a 0x173649684168b8b))))) (q (q (q (q (w 0x105a2bfc57f082d 0x242420b418f831e 0x178648d84168b9f 0x105a0f8c1f1082d) (w 0x654099406580ca 0x178e48284168267 0x105a2f4c8bf082d 0x2e1c20b45ef8dd2)) (q (w 0x7360ca81cc8be3 0x105a2fac851082d 0x4a420b445f88be 0x17e654884168253) (w 0x105a2fdca4b082d 0x6544fc408d811a 0x181e0ca87ec8c03 0x105a0cac1950611))) (q (q (w 0x58c20b430996fa 0x4fe09f841682c7 0x105a189c313082d 0x22c20b461390aa) (w 0x38e07184168117 0x105a0e5c1cb082d 0x27bc20b46179052 0xa4614884168c4f)) (q (w 0x105a149c293082d 0xa9c20b463192ca 0x2ce0598416854f 0x105a26bc4d7082d) (w 0x5c420b41938326 0x12e025841682e3 0x105a08bc117082d 0x24bc20b42bf857e)))) (q (q (q (w 0x7600e84168c67 0x105a0ffc1ff082d 0xb1420b43f987f2 0x10e0218416858b) (w 0x291a20bc39300b1 0x2ad45a0463d808e 0x2202324c7ad0f46 0x78a157c2c3055e)) (q (w 0x78e157832105c2 0xe4c070808301b1 0x11d4582847e855f 0x192e05985e885c3) (w 0x15b2326c075037d 0x2a1a2b6c125082e 0x2294089811d115a 0x21b41fb86050362))) (w 0x4240ed820f0b3a 0x109841e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,30226503194136351066046496),(1,220454363217926),(3,517972787932028935),(5,76170222400688169639215121),(6,846849518089030855946956030024),(7,41210733363345352995584553241390202912),(11,1277980),(14,1035941725963812910),(17,55497297295264351977437296352259489815),(18,1139545409791606890),(19,16644882615),(20,1121499123834839191),(21,127243907144467899847467030),(22,450409994475814941),(24,16912703549),(29,1117019716349010086),(30,16644907145),(31,9731956782),(32,932329795529916561),(33,8523382166934332252206),(34,1171502),(36,9298145418030335230108),(37,78620316254224),(38,623987673857878952908486721583),(39,14765744330),(41,100615851294873),(43,1135026962529189920),(44,1753174),(45,14161666199),(46,2877845212730971258895),(49,9298276034512545579063),(50,87971266175022),(51,113261912137782),(52,65288783476248604570755208),(55,65289816399338940839149704),(60,318542514434560524548827519485558183510055),(66,66527366414392),(67,9298140881440928882720),(68,1490998),(69,1049437680767713326),(70,977394928928890926),(71,106394770266987500000460832),(72,7969808679346279465096),(73,32989308600346),(77,8671010163818981802098),(82,12987642814170781155360),(85,120410080870557),(86,623996741834759888145794687008),(89,138548867989550),(92,6174670880),(93,9150625516333104226419),(94,4612136397083970347034),(95,1286289),(96,6369290704535133238451958136061979),(97,6174474257),(99,69520835506133846121111594),(100,6937208072123024176724667607474198),(102,481935193277063238),(103,118211393167510),(104,139102919409821),(105,13960339627),(106,235859405758615),(113,69823804979423092287135790),(114,34758831188952051725107226),(115,3959660561),(117,202324166148144),(123,1842027226665984034),(127,30225322453892447099748358),(128,513468638280433670),(129,14905419600110310195234),(132,41210733363345657846553691954214264864),(134,14228750536),(135,106394770266964405961097232),(136,12081004712),(139,9150553447735694311456),(145,124252666609715),(146,66527366406200),(147,76171477279255116050219122),(148,824257699667869742),(149,127004935774254),(151,127005875298350),(152,106393515726244408491163680),(153,126455112851503),(154,968390482010407065),(155,96768432914478),(157,411078048925822023393198867443441444667426),(158,6368961373795883984928796530057262),(159,9150625516333036781614),(161,129208119640178),(164,111230326025554212321706032),(166,9150512902143968927776),(167,2535600814590652685734022853492770),(168,396360201676382240),(172,13356005718149585920045),(174,623992510446619157856239665199),(175,1360145915297783822),(176,1342130966965354539),(177,1531950),(178,11611234350),(179,129204227498030),(181,120410953146482),(182,97024377391581003019190294),(183,109407246106646),(184,129758144454702),(185,1139539913844678770),(186,1058472920723611762),(188,136903762043084),(190,9150621001736144674848),(191,4243233078741328805926),(192,12214255649),(193,37481165033586331208056864),(195,98967926169768),(197,8486488680436113793138),(198,1135011022429913265),(199,138554237378606),(200,4612167953620597596192),(201,15772377134),(202,571996610391591634843256897583),(203,6369444173129812637842476311650351),(205,1012672735015357640706493792288),(207,120408805449881),(209,166029410222094),(210,644071375254183978),(211,102816619053134),(212,96768433111086),(213,14351922699557398528015),(214,1040432129304018990),(215,93469629595694),(217,7870322672225898957079418149060642),(219,7018226289886809605346773397331994),(220,1360130521329647633),(222,1035927981263011886),(223,30225064149929771279728646),(225,8671010161618616500338),(228,97318390079534),(229,98967925956654),(230,12148154415),(235,61151628041262602118852817595830755360),(236,247605841542268906194375720979),(239,15772434592),(240,14698070158),(241,7505073454993128874570249447301170),(242,100617462112370),(243,1612415116274950179),(244,102816619585650),(246,9298217483321558515866),(247,102266662445171),(248,138554237534254),(249,193519952715808),(252,136903761952921),(253,24696946705),(255,41210834807579814895136504257551122464),(256,103916131229862),(257,1035945572240769113),(258,616564265231618840321659682931),(259,842273745968218226),(260,927827290380279867),(261,1585333595127021600),(262,121510599155912),(267,1950089428668399638),(270,1693419988130259031),(271,9150512849917301080096),(273,1121499123901980838),(276,1585314902959194137),(282,74962034928281279789989975),(283,15052993574142812094489),(284,842273747646120104),(285,25841274978329),(287,284757040333796326963105349664),(289,1121521114201645228),(290,1040445321496985632),(293,136901614207129),(294,139100771770536),(295,986406526230118514),(296,136351858475181),(299,9187519000632232583282),(300,58492969225639655408986803136633700439),(303,247606143921333798935885725702),(304,284754017687187867269845041178),(305,9150512904347958329376),(306,7464223872398003729398358012690466),(307,32040223802814887383883816),(308,1504258906229694538),(309,8523413693780991352947),(319,1067469673812541582),(320,579418204928276658377718153248),(321,10200817688),(323,30239724142617),(326,2515266397298923014271456770277404),(327,1139535512979595432),(328,129208052793390),(329,10537320494),(330,8523382166934332252302),(331,66526359519264),(332,1135036314217308274),(333,9529860139),(339,86321998733358),(340,1116992772810178592),(342,175925551767584),(343,100065894137889),(344,264949393471234821048244518918),(345,222653386473478),(346,8120770592),(347,9150643533480527052914),(348,911230258961503493809039335456),(349,4243016879570600337430),(351,9187316318854703898670),(353,129207784661199),(354,7018337710537372757089523494813722),(356,1396198901304148006),(358,56826586155609843855182518111602655238),(361,307039356319764441765379637276),(362,747792256957470458108305096751),(364,1824012830304206920),(365,75264155648675650097758323),(366,1747451636638908488),(367,2877845207782699163654),(368,916146661986501892092209881143),(369,8523382169133892862102),(371,68726658138172),(372,126457663250569),(373,120409141239991),(374,10537320593),(375,8523413693231168675886),(377,1116992773346951200),(378,1837523629186318408),(379,14698094737),(381,309521281802273096545536852000),(382,213857293451270),(383,1049459124130234482),(384,127008090284239),(385,1121523315238363340),(386,2877845210531612459023),(387,411077715827796721407849408258558233034758),(388,1035941725963894830),(392,827018908277508255112894292055),(393,10537345070),(394,1121530463204868153),(395,91282532722869768208785422),(396,309519770349819125342000234528),(401,1794255),(402,1012735900393213761052850970642),(404,14563278880),(405,1486237360491970635),(406,297137347494792792734781767714),(407,269898132273184108093777444898),(410,63140865398124028221031242144504447048),(411,36272091640008665385730100),(412,916141522391061676920597569591),(413,113813212414094),(415,129207784546474),(417,129206643695786),(419,8357263916844940334589267069386784),(420,103366643867762),(421,9187518998432672448654),(423,792356888744470835226753851424),(425,62481221061005004897964556338986418231),(426,1504246261309063182),(427,100948589850123809736286222),(428,113809990828177),(429,37782953631507184999530530),(430,9298140911130561167392),(437,1585317101915709472),(438,7261870192064704909931283600498710),(439,6368924221690545846916723656425478),(440,68724845707293),(442,76169927532035308603785248),(447,1040455772025569327),(448,7600896294423372357664),(451,12987494234415069519904),(452,123617129618055172626784290),(454,36271538084561316110155808),(456,4694475664285441633123424192337446827991564322),(457,1761313),(458,63140865398124028221031242144504488008),(459,309515236398254119927551426594),(460,120410819158130),(461,120410953375858),(463,129207314858099),(464,981902929555538035),(465,1837537374155546696),(466,37480722275694266527842348),(467,7383589410300383433029353218596896),(472,1441184319908610073),(474,119861331804371),(475,262473513724754998369123106850),(476,1049465171444301974),(477,1837523629790265373),(478,14942272559708702466054),(479,1135033560404377661),(480,8782530964222715566986650928168974),(481,468424944150511648),(482,511805285337479959051515517612377982173218),(484,297135835857889432578000748568),(485,138548129792033),(486,126453501706273),(488,1837523629521952844),(489,11806956639301738651680),(490,1540279456911376406),(491,1540278906820018198),(492,3689727161644320432162),(493,15704342561),(494,37782621630646255477915682),(498,4103816289602295071928419933927376026834952224),(500,1062978719843958827),(506,9298194907592080949304),(507,69519949787682791498407968),(508,14698151982),(509,4746653355894327899014987094810646),(512,91268994965550),(513,563013181447528522),(514,968391028141899890),(515,623992506203507665308861448224),(516,623992508823287644078219903008),(519,66527433523256),(520,1017933376915914866),(521,119311374590104),(522,12282232985),(523,704545),(525,70730646877534465519370282),(526,581866276650408881920485548079),(527,1558296054712647754),(528,12765664863547799822362),(529,12987327562194717425696),(530,792357796619918102712984354848),(531,990912328974418034),(533,12415631392),(535,114857251076358494183194702),(543,76169189527141825707958298),(545,255041945181199821217651351566),(547,58491143551263848137853888474871291936),(548,1245217),(550,183623744045070),(551,4243016879569996300310),(552,8338860668706379456626),(554,1441182120482701337),(556,68727262109756),(557,1585317652208025617),(558,76170222490771708669714464),(559,932333643954790446),(560,284753715123569972545816076314),(561,113809185431598),(563,247613398103517349159771635746),(566,193520221225040),(567,589421233734336549391709442841101262397458),(568,193520221159456),(569,20605407258870378477400997210175758358),(572,194620672491619),(573,194621209362531),(574,194621209395299),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(579,9298140883636328267824),(584,69521130518900802700566599),(585,1121523314097201198),(586,562982392705581081),(587,3367551376800415157656411500290138221190660130),(589,126458200187035),(590,1020098863909233393238244868128),(591,118209782194321),(592,1121520566727778418),(593,9298212968724599095344),(595,1035941170838700064),(599,1135026963334422560),(600,37783175091530654948974624),(601,202317388120111),(602,1117010369157972022),(603,6125859696912937899834266526113839),(608,1135041810500321395),(611,13282196222757367775272),(613,9150548944142375272480),(614,120409141239978),(615,309521281802273096545469743136),(616,9187514494833447780466),(618,1062978720179241074),(619,1121523313090437166),(621,68724778598429),(622,10738704399),(626,8523418198480667705551),(627,614088988361052308435596820512),(632,12987624833854984609824),(638,208915598712892),(641,421967084667289578646179748031015021772834),(642,76473598062703732787036274),(643,164379270201350),(644,206724829847640),(645,138554371571884),(646,226507515756561),(649,136905640812658),(650,134155586650226),(654,1666451723256750181),(655,134154512908402),(656,12322816897838418681870),(657,9150625505885796638778),(658,134705409581170),(659,127007485534297),(661,9150422830152092696608),(663,74961924144216452305993760),(664,124808731189362),(665,134704335896755),(666,136905641074802),(667,2028471244718340748745637368234018),(668,986406529451376754),(669,1058448729051447410),(670,1121511768218574962),(672,9003029023752843591794),(673,1499169),(676,138548129792049),(677,1058473471284658290),(678,13724918087124272185396),(679,13724936101522781667380),(680,24696889392),(681,68727262240860),(682,8338914727845095194738),(683,837770147146154099),(684,114363102478382),(685,1020098863909233387190662479904),(686,15771942958),(687,111838699127129623132520498),(688,24696889423),(690,13892821137),(693,1058445980138340519),(694,307045703659991320076512518200),(695,1058470168655405131),(697,5718760911266417819680),(699,166029410254883),(700,481918149437308975),(703,129207784308782),(704,9298086797557765627936),(705,9298276034512545062967),(706,6937198172229634782358807857717270),(707,846827157241300861127171432503),(708,12148154512),(710,175925618925600),(711,1035945575932575886),(712,120407060586646),(713,113262180573242),(714,9298194897142962077738),(715,68723436568618),(716,411078048925814595148352666896638757109794),(717,16913350691),(718,432),(721,8560329705972183662639),(722,1058459725644046382),(723,8486340044052465868847),(724,14315123789751604543522),(725,1035928531555762223),(726,968388282986971182),(727,30790016974870),(728,1035927980256378926),(729,15089887040847405711394),(730,3449143),(731,8523413693780991590447),(732,2810167),(733,3547451),(734,120409074057386),(735,3186959),(736,11812519982),(737,11142297321521979711530),(738,113809789468718),(739,827014676889565655717609332750),(741,3350811),(742,1040432130646196270),(743,10738679854),(744,14499591230488700059682),(745,14647165183078376472610),(746,14794739135668052885538),(747,129206173704365),(748,3187043),(749,10470228001),(750,11437373171306787553299),(751,990463861641951598581708652594),(752,10335993902),(753,113811266027566),(754,1630361895557636173),(755,1099002566443196530),(756,113810192154670),(757,3350827),(758,2515288693821595256373964144181282),(759,1139539913509019694),(760,129207784562734),(761,15772123323),(762,118207768829998),(763,3547439),(764,1040432681274720302),(765,84122707042350),(766,842274297670320242),(767,3383643),(768,79168864116768),(770,3547447),(771,79168595681312),(772,3350841),(773,3383611),(774,14765744211),(775,213862662881379),(776,1040455773099507878),(777,42921109613198906570842138),(778,13825605713),(779,113811266052142),(780,10738704526),(786,3547457),(787,129206509420590),(788,1540278906819895321),(789,10201727009),(790,468422745127247904),(791,32989308665882),(792,91269868142638),(793,1040443126634889262),(794,3318091),(796,616567892599378012461369319538),(797,303),(798,129208053055695),(799,986407080079573106),(800,1441184320109936669),(802,932345738918305937),(803,85216178167858),(804,827013467557863612883502030906),(805,1135020916289273902),(806,2028456378556651377827750640541702),(807,3514703),(810,15772287183),(812,128108541313191),(813,129207314825403),(815,4026990624),(816,3514711),(818,11585037196439035723823),(821,68725584363552),(822,3514715),(823,2535598340524258100388636762972194),(824,827043686533867342118183862342),(825,9298001285247925452954),(830,517946946456313882),(831,106394770266968804477763616),(833,68726658039856),(834,32438814507037),(841,15839617250),(843,1121520564311597170),(847,3416427),(851,995409330659524750),(852,68723436544032),(855,127243907139973097386860582),(859,981870490338172944),(862,1058473471284396146),(864,3449203),(866,1099007517198532722),(872,13892796566),(874,15089999657227509891106),(878,68726658236496),(880,1441218405239021600),(881,66524144853024),(882,12282183713),(885,11437499272096421175318),(888,175925887361056),(889,428),(890,94909974701381909530165295),(899,4125806661722910743014263376384913609589063714),(905,118210050842738),(910,842273747041992818),(915,11807033183452638183479),(921,1058448728984338547),(924,7505070978810781986970028349177906),(925,842273197286178931),(939,1139528365683449910),(944,10335035415),(954,8338910223695779127410),(955,2214813719),(956,32989040082969),(957,136351656902713),(959,1135036313881903276),(963,4612095889977903546400),(973,7261682063565781206096727329161263),(978,963872582959571002),(1003,4243233054552609906714),(1006,1116994972370288697),(1010,61146921947822517541241761887934545954),(1011,68725584298016),(1012,68723436552224),(1026,136349911810081),(1032,102265050841121),(1035,6125901788082387373775800200724527),(1048,544757697290793402271590973580),(1049,1121523865061097589),(1051,623987673857896962906264961040),(1052,136349106503729),(1054,120960977658039),(1055,15772115122),(1057,138553096110173),(1058,126454307012641),(1059,4026925088),(1061,70726772624412777812230184),(1062,36573843430029008950460454),(1067,3383599),(1069,113261912195126),(1070,9298140883638609731611),(1071,9298212975317508284491),(1072,113259361976353),(1073,193520220766225),(1074,1116978479696125980),(1075,33798608172834084806772845579677294219875745857570),(1076,5906235424),(1078,66524144861216),(1079,1072111387911765720222245584913),(1081,119856431841313),(1082,100954604150796859099545614),(1084,66528238829624),(1087,47834259308566),(1091,6174736416),(1093,563013182521401386),(1096,544984488548237329),(1097,2213875027614258954266),(1098,11142315338119512449038),(1099,12617998496),(1100,1657393389530579023),(1102,1139544861982556253),(1103,1855549572299227168),(1104,11031603344631304355874),(1105,118209782169742),(1106,1396182408629731366),(1107,1441220604195176496),(1108,14429692057),(1109,8634112154473641828406),(1110,13892706350),(1112,1630427866859126826),(1115,66525822574624),(1117,1121523315976626377),(1121,3514721),(1124,3481935),(1129,1040449725382910154),(1130,420),(1131,2029358041783033077782),(1133,1135018167242014813),(1134,3481903),(1135,8486484158686758821927),(1137,3383607),(1140,3449175),(1142,3088727),(1143,297137346941367964621597106216),(1144,463901001410535438),(1145,109411771653779054783848495),(1150,3416445),(1152,13892845725),(1153,13893066912),(1157,1116994974383554617),(1159,11437499272096421175334),(1160,1117005965339328544),(1161,1121514516997619865),(1162,414379548256632864),(1166,66526292402208),(1169,73752592536779443454320793),(1170,3383631),(1173,119857237147681),(1178,138550948626493),(1179,104580127104908851625443387),(1183,1135035759427665981),(1188,3481969),(1190,175925887434799),(1191,14295900304),(1192,113260167397464),(1194,120410080493651),(1195,1135026966689980494),(1198,1414162721406165018),(1199,927825091356975152),(1200,8043708243427744768027),(1201,1116992773615460380),(1204,11807033199947459985440),(1205,3691380761),(1207,837748151007264784),(1208,113813011087406),(1211,136349642858551),(1213,166029410254886),(1214,1135020366264647741),(1215,136349643120727),(1216,136353804386393),(1218,963883580156223566),(1220,11585073225236054728730),(1221,8486186877130685997079),(1223,13208332681418425950255),(1224,14698152078),(1225,15772434587),(1228,1135043460169924701),(1229,96723216208173269390852128),(1231,981868287690743863),(1236,14698561738),(1237,2029367053930090143766),(1240,102265117949968),(1243,108202661326189092844003375),(1246,1585335794150318160),(1247,193520221151264),(1248,6174736463),(1250,120410617364573),(1255,63779392602162),(1256,193519952330769),(1259,1657393389530382384),(1260,3449191),(1265,120410617782426),(1267,26391433527334),(1268,6174736409),(1269,3023159),(1270,4026916896),(1272,120407060586638),(1274,10738679953),(1278,108202698242195238399959087),(1279,9298194954321929101383),(1280,1103503417425625244),(1281,1035945575932321934),(1282,1117019716348870822),(1283,119311374598343),(1284,563016481593032760),(1288,118209782366265),(1291,416),(1292,424),(1293,1116992772810154000),(1300,14765744338),(1301,1441220603993653277),(1302,120409141239986),(1304,1630371791766306890),(1307,1117021365884239977),(1310,32438948806682),(1313,1117010367815032890),(1314,114363102445713),(1318,113809722359953),(1319,13355924648408021327914),(1322,120407261945998),(1325,38219483505848382429570116017480400910),(1326,120407060521102),(1328,202317388111945),(1330,202317387915311),(1331,8634112156672665083962),(1332,63779392733266),(1339,8634004010904221769771),(1340,5906227232),(1343,3959816221),(1344,202317387915281),(1347,96768164479022),(1349,176477522493472),(1354,10335993889),(1356,1441220604195176480),(1362,202317387923503),(1363,202318528995345),(1365,226504563097632),(1369,8633913996085943459883),(1372,1135026962529230864),(1374,9150620988537844391975),(1375,1441220604195110944),(1376,413),(1377,139100771582109),(1378,130872972157180921396854798),(1379,414374600185864224),(1384,136349106503713),(1388,139103993290909),(1391,9297978718315480530976),(1393,4026990640),(1396,1116981226327212048),(1397,10470162465),(1401,1693419987324821559),(1402,481917599077490714),(1404,1053955570891857998),(1407,1441220603389673501),(1408,747805852612901954708832616486),(1411,1135035763588415581),(1415,108203104088588605979025455),(1417,9150639005135377129515),(1418,3758489632),(1422,1116994972370542650),(1423,684626316318416912),(1424,1135020366264770638),(1425,1135024764043100249),(1427,1035911484024758359),(1428,8043708236831480209423),(1429,1135035762783133774),(1431,9298212957725321977899),(1432,963872585039945786),(1437,1117012562409136157),(1441,102264782405665),(1442,517964540790104090),(1443,12765664862997775466522),(1446,176477790928928),(1449,6979977264),(1450,927825094242844729),(1453,127558851780647),(1456,3758481440),(1459,58830449360938),(1462,102814606041230),(1463,12683960352),(1465,66526292607008),(1469,4026794001),(1471,91277847448039477437923375),(1473,517946396431958042),(1477,11141234737),(1478,13960339606),(1479,68726658031664),(1482,8080367507011749019670),(1483,1657393389530382383),(1485,68725651234848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x522329c1250f59 0x13cc27a830b168e 0x26240a982a309da 0x1c454a80991706) (w 0x16bc358866d0b76 0x120c56086f30b3a 0x5260ed84170466 0x8cc08484170ca6)) (q (w 0x1002084c3230afa 0x18144878b150226 0x3c448044018b3a 0x22b420089770caf) (w 0xdc27a81fa8cbb 0x140a985bf09da 0x23c42e1821b0366 0x19740dd858d023a))) (q (q (w 0x1ac430d81db069a 0x167430285f71582 0x13b432b844889db 0x1fdc409802d0ea6) (w 0x4243d9876b100e 0x1e8a084c4830646 0x1ea43d685930ada 0x5f414844ed8466)) (q (w 0xe4c1cf456d841e 0x5242b646678ada 0x15f426984ed0cce 0xfc38a41498212) (w 0x13b658a8401038e 0x146413c84bd0749 0x13b409e884716a6 0x5f448880b9075a)))) (q (q (q (w 0x204c40384d3041e 0x2b0435887d906e6 0xc922b6c59d0b76 0x161418683d100ea) (w 0xc2c06887f704b2 0x105c402826905a2 0x19d432786610ada 0x204c56083730de6)) (q (w 0x1ecc3b588070fb2 0x4262be81090292 0x1b8c0a4c5f50e01 0x105c02c850d163a) (w 0x1eb43298ac1010a 0x216107890b0f66 0x187a12cc20f0521 0x83c485858d0d5e))) (q (q (w 0xc9608e87b30976 0x25241b283690a35 0x25bc42686d7058e 0x105c07787a515e6) (w 0x4740dd83250726 0x1ecc48584bb04b2 0xd34084820f0f5a 0x70413b83c4864b)) (q (w 0x21b432f86cf038a 0x9621e2c2331582 0xeac006456d8dc6 0x174436386370a9e) (w 0x9e413b800d8baa 0x130c262894d0eca 0x49624583f1024a 0x15b42a7c3930c79))))) (q (q (q (q (w 0xe9c0fd80368b0b 0x86c2df86ab000a 0x9e412a81b30ba6 0x1ac455585f70c0a) (w 0x279c117822d0c36 0x2b042ce89ed11e2 0x1dac1a681bb16c2 0x96455e854f100e)) (q (w 0x83c19285851026 0x16160c283a4864b 0xc942e8c20f02f9 0xecc1d245d384b2) (w 0x49413c8a651382 0x1ac41f884c3129a 0x103c43c86610c36 0x8cc04286f31582))) (q (q (w 0x105c2be83a587e2 0x134c08482590ba6 0x177408089b68ba7 0x167446a860513b2) (w 0x174420b8443006a 0x204c55e83730376 0x9642e987b30fb2 0x424269820f064a)) (q (w 0x54c0d885e2806b 0x42613a88468203 0xa441d2827d1299 0x134c10783f107ea) (w 0xd42b68233082e 0xc96560861b010a 0x2e6c15482f71331 0xe96410827d041e)))) (q (q (q (w 0x4744a685dd08dd 0x105c31e87d90522 0x16ec39383a50726 0x167413e861b0c0a) (w 0x201c41088131582 0x83c19287b30ed6 0x101409a4035806a 0x11f44c741358636)) (q (w 0x96c0d280d68523 0x1dc0da825f0132 0x864571821500e2 0x8520d2c59d0c0a) (w 0x167c01a41238246 0x1cc2fd8720836b 0x1c04089821900e2 0x2c540d881c7150e))) (q (q (w 0x127212dc59d0c0a 0x1dc183425f827a 0x170c10d85dd01fa 0xedc2e14325823a) (w 0x1c1a1d2c75b0f5a 0x76c13c83250eca 0xab45b081f7074a 0x2b0430d81bb13da)) (q (w 0x1b042ce86050bee 0x122429443b791aa 0x17c28343f5891e 0x1407e817b02c2) (w 0x170c48782150432 0x1c1a0b0c11d11e2 0x9e44878277022a 0x5843d6876503b6)))))) (q (q (q (q (q (w 0x2532244c1bb129a 0xb7a0b0c1bb02c2 0x1d7c16b85dd01de 0x26dc4c788f10f46) (w 0x27642ce8605023a 0x1c0216bc41711aa 0x2c5412d81c7007e 0xab411683a484b7)) (q (w 0x1ea45b081bb13da 0x16742fb8ac10c36 0x86c00282fc874b 0x16a408e88f10bba) (w 0x97407e81550e0e 0x1224150822f045a 0x76c1fa84170376 0x273c25c8832800b))) (q (q (w 0xf8c1638385094a 0x181410d807107ce 0x123e46a89d90b3a 0x2c5439f81c71361) (w 0x141e560861b1456 0x211c2b6c6571269 0xc6409e82310e6e 0x123a2e8c8ad0802)) (q (w 0x474247c0590816 0x8ac40a83b70e6e 0x158c5b086a908aa 0x1b041fa8ac10c36) (w 0xe942e9c1db11aa 0x6d401a84d304b2 0x10a61c284288c3f 0x3bc38080a3054d)))) (q (q (q (w 0x26430946379022 0x38445685e90c27 0x26f425e835a8ca7 0x1e8c2c989fd14ca) (w 0x584117822d0c7a 0x134c3ad87ad0f6a 0x187c20b8393036a 0x2b0435886750c36)) (q (w 0x27642ce86050bee 0x12333c25911aa 0x18142fb8ac10c36 0x2354360859d0b76) (w 0x1a241c7855e8cd3 0x157e2d985a905fa 0x8bc116811d0236 0x2643b085af0436))) (q (q (w 0x165c33e80fd02aa 0x76c1fa866904fa 0x235430286c10cce 0x187c20b82590b3a) (w 0x187e01a856309a6 0x86c2ee807705f9 0xf9453c42fd8366 0x19d426988150fb6)) (q (w 0x1bcc3278ac10d62 0x26405e43e58832 0xb1c0178366817b 0x20540dd898f11e2) (w 0x1aa420cc8d513b2 0x6d4161832108ea 0x199e2698259074a 0x6d433386a907c9))))) (q (q (q (q (w 0x134c12c83a50c3e 0x1c409a841887cb 0xc9410d847d00b2 0x8b439b82550bb2) (w 0x11544f682ad0366 0x6ec08e897b16c2 0x134c3b6880b102a 0x18142fb8ac10c36)) (q (w 0x2ae209ac6a90b3a 0x26fc3aa8033017e 0x1f6c3fc802d11e2 0x1db440588150376) (w 0x4d43548ac10cea 0x134c12c83a507ca 0xfe209ac61f036a 0x384324432581c2))) (q (q (w 0x105c19186f30c9e 0x10743ed43a5826a 0x183c16b43e5902a 0x6943af82a50366) (w 0x384269811d083a 0x9f427e859d0bee 0x96419183a507ca 0x6d430f8135082e)) (q (w 0xf5216bcac10dbe 0xd6c477807505f2 0x13fc117822d08de 0x29944a689bd0a36) (w 0x1d943e981bb06e6 0xf9413e84fd05ae 0x6d42b18323074a 0x186c09a84170c3e)))) (q (q (q (w 0x2b0436f86b10cea 0x1bcc330859d0b76 0x4d216bc259006a 0x2414843a58a9e) (w 0x3f40d982df0bb2 0x69415285c311e2 0x105c070811d0bba 0x27642ce86050bee)) (q (w 0x11d41f4400991aa 0x26dc4bd84f50616 0x1e8c08e8a6504d2 0x17dc56086b10f5a) (w 0x2764379864f0b3a 0x4d420b83a511aa 0x107400441a584b2 0xcda004c41709a6))) (q (q (w 0x11b427f822d07de 0x253421c8459137a 0x1fc43e9837314ca 0x105c2b180ef0012) (w 0x13f435886750c36 0xf9456086df04fa 0x96416b83a5034a 0x105c30f81b5006a)) (q (w 0x16ec2e84009826a 0x1b040ed83f50b3a 0x1cc10b403591aa 0x161c39b86630462) (w 0x1d5442e8460826b 0xe2c09a8657126a 0x4d63da81db0ff2 0x6963da84030f4d))))))) (q (q (q (q (q (q (w 0x6ce2c885fb06e9 0x1b041fa83190fb5 0x16ca0dac1db11aa 0xec448782790232) (w 0x186c11b82310ef2 0xfd42ce86051582 0x4660ed88d50d82 0x85e3f4896b0e6d)) (q (w 0x1dc05080030b91 0xe2d7862f00ea 0x189a050c9350ef1 0xfc411f423785ca) (w 0x4f453f8962847f 0x1b0428e865d0802 0x134c2ce88d50b76 0x1fda12cc8ad041e))) (q (q (w 0xc8c12c4291923a 0x8dc10780090a5e 0x22440a442378012 0x1ecc29582630996) (w 0x71c58f42598b26 0xc4c3bd82f309da 0x185405f820f10d2 0x39c00b4263817e)) (q (w 0x39e30a80b90d6e 0xfc2fa877b0801 0x9640c9826301ce 0x13b2073c237041e) (w 0x87c5b9876b04be 0x16ec560849909a6 0x235436083f50b3a 0x83c11b825903b6)))) (q (q (q (w 0x8dc30a81938012 0x11941198910843f 0xfc27884010326 0x964560821f0cea) (w 0x39c02c8237041e 0x4e407d850281cf 0x2c54487827904ee 0xfd42ce86050cbe)) (q (w 0x4e60ed88d50d82 0x181445281130ab9 0x1920c9c1db0b3a 0x64c568803f0c26) (w 0x39e073863701c2 0x39c0c9c6e30f65 0x8de37180e6843f 0x8bc11682790721))) (q (q (w 0x2d8435489ed11aa 0x134c11b876b100e 0x76c07380090932 0x2d143d3421f843e) (w 0x1e8c234805d03c6 0x84c5328aa50342 0xa34183818502f6 0x7f4262807700ea)) (q (w 0x1ac42fb86c10056 0x2b8c3808879081e 0x3a4560859d11aa 0x20440dd8a0901de) (w 0x243ad87a91486 0x87c20b839301ce 0x6741e0405d8466 0x2643178b830546))))) (q (q (q (q (w 0x243c1fa80fb152a 0x1814360807100ea 0x105c2ce88d50b5e 0x39c02e818583b6) (w 0x229a02ec233043e 0x189430285bb032e 0xe3c296419784fa 0x176408d84790566)) (q (w 0x1d8408185a90436 0x18bc12e809902aa 0x8b430285bb0d82 0x167446a82a1045e) (w 0x1dac40381db030a 0x87c20b805d0f66 0x39c004849909a6 0x1dc08d821a80bb))) (q (q (w 0x6760aa855e81cf 0x12e410c89eb0a2d 0x152c08981b109ea 0xf7c2ae857f0d26) (w 0x1c403e81c30ef6 0x17423f820f0286 0x3d404141e38012 0x264c0ef81cf0bc2)) (q (w 0x4fc09581110ad6 0x240f1847f0bde 0x1952095c05d041e 0x6540a1413f86d2) (w 0xb1c1bf419588fe 0x4aa0efc07107aa 0x2d8409541e38dc6 0x9e42f682648427)))) (q (q (q (w 0x27b43588aab043f 0x6ec403876b1582 0x1ecc109822f045a 0x15f424c84d303c6) (w 0x7c20f1c0090256 0x5443d141f188fe 0x17437181f08427 0x208211bc1e30012)) (q (w 0x7c411b87b30d52 0x78e004805d03c6 0x48a093c1eb024d 0x48e2ce88790c0a) (w 0x103c08984b90d79 0x168a091c47f0246 0x11fc01e86bd028e 0x9440a28110807b))) (q (q (w 0x862048c0950122 0x24403881df0b72 0x77a0a2c20f0226 0x12e404a8af311da) (w 0xa0c0a286bd0076 0x38423f80ed07e2 0x8cc107803d082e 0xdfc06a86028077)) (q (w 0x24403882190386 0xf40f180e10226 0x2402e812b08fe 0x14142a04091841e) (w 0x24450281070d26 0x83c004805d08fe 0x2444c081228123 0x78c1c982b70466)))))) (q (q (q (q (q (w 0xe7204ac05d0012 0x25c03581c315b2 0x3b414180910456 0x38415b8095100a) (w 0x4ac01e81e30726 0x1ae107800900ba 0x78c1c982b70075 0x2402e806b03e2)) (q (w 0x8ac03481268077 0x9f4141875315c6 0x20840dd80ed01d2 0x38401e803b0f66) (w 0xe4c15b806b03e2 0x174107800903c6 0x235436083388077 0x1762cf803a807b))) (q (q (w 0x264c0f640698efe 0x174034831f00d7 0x14b404c895480d3 0x235436081db1706) (w 0x15ec25483e08123 0x14b4115853f070a 0x11d40ed86eb0a52 0x2354360859d0c0a)) (q (w 0x1742858170812b 0x3560dd838c812f 0x48e3ad87a30b26 0xb8c0388097012a) (w 0x12641c9830302f2 0x1a4004803b0ac6 0x54c2748090812f 0x25c1cf409188ea)))) (q (q (q (w 0x136c055873e812f 0x17404887b50f46 0x13bc191839f0726 0x25c18f82bd00d2) (w 0x1a41a2804e80d3 0xd2034c097063e 0xd6329805d09a6 0xd7c1b384630705)) (q (w 0x14fc2bd84c90952 0x11d40fc824b007a 0xc2c31484eb0e42 0xd43d381a50716) (w 0x142c03486f30cc2 0x24181805900ba 0x1c41f140358076 0x14b41c28179012a))) (q (q (w 0x235436081db08ea 0xe2c18c87f8807b 0x11d4296803d00b2 0xfd402e800909a6) (w 0xec0ed88d50d82 0x1a41ae805d0efe 0x24aa01ac03500ba 0x1a4c1708873017e)) (q (w 0x235436084170012 0x18dc02e850b00d2 0x15b41554035806a 0x1a0411886250e42) (w 0x10e404780c3038e 0xf63da87a70e02 0x24d44218261090d 0x104c04686570132))))) (q (q (q (q (w 0x52c260857b07d6 0x2a1c0d881cf0b12 0x13ac0a984a9095a 0x15644b885a50686) (w 0xb04456827f05b6 0x22b416d80590636 0x1a402e803b007a 0x23600480350b4a)) (q (w 0x234315865715d5 0x1272046c0350b4a 0xfd418c813d0eda 0x6d409c85bb0d82) (w 0x76c560859d11aa 0x1264269835d0123 0x17401d85630012 0x21cc32382a6812b))) (q (q (w 0x25e3fc892b04fa 0x3841e580b300c9 0x165c0a9833e8157 0x1b0404b82e10156) (w 0x18dc0ed841711aa 0x2401a808d012a 0x1f9a01ac06900ba 0x1743da87a7027e)) (q (w 0xab41168866811b 0xfd43b68b6113da 0x1b04061c6a903b6 0x134c56088d50c36) (w 0x2404685630932 0x5ba046c05d0076 0xc2c06b836700e2 0x25bc5a281a50132)))) (q (q (q (w 0x1e9c07784390716 0x105c070834d0f6a 0x97407e819c824f 0x614150822d045e) (w 0x16ec36080e707ea 0x105c2ce88d50c0a 0x234093812b83b6 0x174004849909a6)) (q (w 0x134c061835c811b 0x1742b180090932 0x23543608ac10c36 0x131a061c03b011a) (w 0x17ac34c8b01022a 0x14041f783d105b2 0x26f42368b53061a 0x6940dd843914ca))) (q (q (w 0x1ed43d387a30b26 0xe4c20b851d0256 0x1ac42fb86c10186 0x2b042ce88d50cea) (w 0x12642698035011a 0x17401d85630012 0x175c2f1403580d2 0x1a601a81670642)) (q (w 0x17401e81c90bc5 0xf6034803502ce 0xec00488ad05b5 0xb242e2413d80d2) (w 0x39430d809911c6 0x9f40d88113157e 0x22b409a85e3035e 0xf40ed813d00b2)))))))) (q (q (q (q (q (q (q (w 0xd402e816700d2 0xf4191808c807b 0x29c1538700807b 0xe3439f81bb038e) (w 0x1ed43d1859309b6 0xbc433840698eb6 0x242072c64305ea 0x1db43ed837301aa)) (q (w 0x1264269809081ab 0x134c06a86a90ac6 0xf424c856300d2 0x1a6004803b00ba) (w 0xf403480c30129 0x3bc17b8700807b 0x3f42af40699686 0x8bc07383f504ba))) (q (q (w 0x16ec36082a1045a 0x167446a81850c0a 0x76c20b84d3064a 0xd40bb849900d2) (w 0x18da034c009007a 0x1a4046803d0ca6 0x107c170856e811b 0x9f421c838b0b16)) (q (w 0x25c36f866d0d82 0x2b0437988d50156 0x59c31b81db082e 0xf401a805d0012) (w 0x774296409180d2 0x168c2e58475013e 0xc3421084b907a2 0x10e41c5846d0a36)))) (q (q (q (w 0x164c0d281bb01d2 0x14743da87a70f46 0x1ac433686c10256 0x2b0437988d50cea) (w 0x1264269820f0122 0xd4082805d0012 0x1a401e84170726 0x11fc2f84035811a)) (q (w 0xfb41ad8264807b 0xa24117837b0d62 0x1f9c560866b050a 0x1e9c0dd89ed16c2) (w 0x158c24c875b0f6a 0x176004803b0b3e 0xab45558277043d 0x202c0dd89ed16c2))) (q (q (w 0x2b04358861b0eda 0x16402e80698d52 0x134c191803d032a 0xec2cf85630932) (w 0xf601a820f0012 0xec01a859f03e1 0x1a4091405d8012 0x1264269803d00ba)) (q (w 0x2401d859f0ac6 0x42c160877e807b 0x70c20881eb073a 0x167c193806a80bb) (w 0x11fc02e406988fe 0x167c01e839300d2 0xd410780090076 0xd653083968013))))) (q (q (q (q (w 0x6f201dc59f0109 0x222c3808153007e 0x1ebc01d87b5154e 0x2b04358820f0f5a) (w 0x9ec00b403b8012 0xf604c80a70cfa 0x280c03e859f0ef5 0x2642e280710dd6)) (q (w 0x22b418481531706 0x1762ce8605041e 0x20643ea82b9101d 0x1a656086b10cea) (w 0x16201ec03d0859 0xf2035c11709e2 0x2354360852d070a 0xfdc409403d83b6))) (q (q (w 0xf4219806a811b 0x83c034808d08ee 0x1742be8ac10cea 0xf62cf80090076) (w 0x1840e08277037d 0x2c5432f80fb0242 0x1674302890f0dd6 0x235436081db07ea)) (q (w 0x186560861b055a 0x1fdc1e482cb0199 0xdcc03085690462 0x2b0433a800f03e6) (w 0x14a429683ab07ea 0x17940ed88d50d82 0x23423b8a170d3e 0x247411a400f841e)))) (q (q (q (w 0x2b0433a806b001e 0x17401e859f00d2 0x3e01d80090afa 0xf604c80a7087d) (w 0x2b4046835300c5 0x2b04367820f0b06 0x2354360859d0c0a 0x27144df405d8012)) (q (w 0x14b41c28ac10cea 0x76c46a86c108ee 0x2e6c2a3803480c3 0x1843ed815909ee) (w 0x1a7c35884770a52 0x1b040ed83f5142e 0x2b0430d82ad11aa 0x22640e0832c806b))) (q (q (w 0x1f4c40a849d045a 0x166c01a8139094e 0x158c2038ac10d62 0x3c01e832300ba) (w 0x1b201ac03b0012 0x253c35380cb0b12 0x16b40108013150e 0x1c410d8a030226)) (q (w 0x24d42e28657054e 0x2e0c12e809904ea 0x83c456830902a6 0x76c2ce85bb0c0a) (w 0x1cda01ec00f0076 0x1fe425781190626 0xa9a02ec8150fb6 0x2ae433e88430132)))))) (q (q (q (q (q (w 0x174553827d1736 0x101c56086b10b36 0x240078035007a 0x1c4227400f8076) (w 0x38406e80db0132 0xfc30a85c6806b 0x193c39c8035005e 0xe4c46a86c10de6)) (q (w 0x18dc00e832503b6 0x24107800f01c2 0x1b84060867c801f 0x16742dd8ac10c36) (w 0x177a01dc1db0012 0xf615885d503ba 0x68c4bd817b000e 0x12ec25f86f1045a))) (q (q (w 0x1e6c3d78b61023a 0x1d6c3d487ad14ce 0x17dc560861b041e 0x235436089d90b3a) (w 0x123a02ec00f0012 0x1cc41db811d0456 0x2b0430d880f0912 0x1b040ed83f50c0a)) (q (w 0x17dc46a800f00ba 0x20642b180090b3a 0x2b0430d86e308aa 0x243a030c009001e) (w 0x15e408e8b7f053e 0x167c046406383b6 0x83c02e806100c6 0x3c2ce86050bee)))) (q (q (q (w 0x7d4534405d8afa 0x25ec1e782b10a5a 0x263c25f807700ea 0x1e6c3d783fb023a) (w 0x83c3d487ad14ce 0x1b044ec859d0bee 0x186007800911aa 0x203c002823302c1)) (q (w 0x18142fb8ac10c36 0x2354360859d0b76 0x1842be800f0012 0xaea002c05d082e) (w 0x140ad87d70eee 0x3c02e841700c2 0xbc1b087a2800b 0xb1c185835106d2))) (q (q (w 0x263c5188b970346 0x299c3d787b5023a 0x17dc56086b10f5a 0x1a7c46a89d90b3a) (w 0x140078009142e 0x83c2e9842480bb 0x3c0048ac10c36 0x1652030c05d000a)) (q (w 0x18e0ed815b00c6 0x65c08e82fd082d 0x1d9c40d880f00c2 0x1740ed83f500c6) (w 0x1814360800f000a 0x242ce88d50bee 0x16405d8258800b 0x1214107890b04b6))))) (q (q (q (q (w 0x3e2cf80050012 0x25dc13d83130ea5 0x126409c82330076 0x118c4e886f68077) (w 0xc04135834b07d6 0x167c01d405d9176 0xd2007c005001e 0x3c01ac637008a)) (q (w 0x2c4162835c801f 0x1c8407a80650132 0x141c55382310e02 0x1bcc3368ac10d62) (w 0x3c3da80090f5e 0x12742fa854880c3 0x1782031c7db0e6e 0x18c13e867d0132))) (q (q (w 0x8c41198ac10b36 0x19d402e80e30272 0x126409c82311582 0xa6c2cb405d890a) (w 0x22b419181350fd2 0xeec3aa406583b6 0x127418983ef01ee 0x1f6c39b81f3137e)) (q (w 0x148410d40698cea 0x4dc089802f0096 0x6c40e381530352 0x19403487e90b2e) (w 0x16743028ac10b36 0x76c1fa86f30c9e 0x8cc00488d50d82 0x16409c8231045a)))) (q (q (q (w 0x1424c803b00ba 0xd40308009001e 0xd607e8576801f 0x186c2c6859f1215) (w 0xa24132403b9582 0xec3da804b89ee 0x16344f686e3045a 0x83c3ad87af0376)) (q (w 0x1ac430d80050932 0xee004800f1582 0x77a02ec1bb1335 0x3c406d406187a2) (w 0x22544b48963005e 0x2b0430d81bb0b1a 0x27b413d859d0bee 0x1743eb8099041e))) (q (q (w 0x196560861b041e 0xec004800f0b3e 0xfd4258881a811b 0x24646a86c103b6) (w 0x9ac06b806100b1 0x2aac10b87db01e2 0x83c0328563068e 0x1ac40028499090a)) (q (w 0x16ec37a86f30cc2 0xab42d987d70132 0x1b041fa8ac10c36 0x15e413c827711aa) (w 0x6ec44a802f006a 0x2440ed815b0b2e 0x16742fb803b011a 0xc12002c00f0012))))))) (q (q (q (q (q (q (w 0xac427d81a114ca 0x151403b8075051a 0x25342b8802b098a 0x1ecc4858a4315e6) (w 0x1ac430d88d5041e 0x16742fb8ac10d9e 0x6ec00487af0f52 0xe4c07480ef0b3e)) (q (w 0xd4002857d082e 0xae007859d0bee 0x9e403a8115037d 0x15e415d897b04ee) (w 0xfd42fb83db02b6 0x76c07388d50d82 0x105c004859d0c0a 0x17dc01a802b0077))) (q (q (w 0xae002800f0b3a 0x142518323024d 0x24007802b0376 0xd401d80048057) (w 0xac007859d0bee 0x290c0a48b1c800b 0x2b043d9852b0a1a 0xae107859f001f)) (q (w 0x154c44383af0a99 0x21a417c86dc8077 0x1b2c01d83dd06f6 0x158c17d82850daa) (w 0xab43d4875b001e 0x141078ac10c36 0x243d7802b0f6a 0xb9419d8302801f)))) (q (q (q (w 0x3a01dc8ad0057 0x139418040618326 0x1862cf806080cb 0x8b414486b104c9) (w 0x6ec5b089ed1582 0xcd444340778dc6 0xde411786df07ba 0x2d844f68ac106f6)) (q (w 0x13dc37181bb0d06 0xb0427285b6811b 0x1ed2048c3030602 0x1d6c0028061011a) (w 0x3c00487af0f52 0xc12030c637001f 0xa8410c821500be 0x2e5c5c7846905ce))) (q (q (w 0x23c44f3859f165e 0x1d6c3d6811d010a 0x1ac407780610376 0x1ebc2ce86051582) (w 0x137a02fc00f0012 0x55c27d897b16b6 0x53a042c57d051a 0x1ed427b868306f2)) (q (w 0x12e426281fd010a 0x290c5798ae310f2 0x1d6c10787b31216 0x1840dd83930f52) (w 0x17dc56086cf01d2 0x1ebc50b869f0b3a 0x17c00784170012 0xf54038804080bf))))) (q (q (q (q (w 0x11ac52282c70146 0x1ed4251868306d2 0x1bcc330805f0b3e 0x2d0c40880ef0e02) (w 0x3c20b80090f5e 0xd52007c0610376 0x2a04019837709b2 0xd6438040418372)) (q (w 0x18625d83c480bf 0x1d9c51b83c51031 0x11442e240858ffe 0x120410788ad0b62) (w 0x1bec03040958012 0x21b40e3870f0e16 0x21943a4818280c3 0x1842fa80bf0e9a))) (q (q (w 0x2b0430d82330c82 0xf240e3896a80c3 0x33405f82cb0e2a 0xdcc1b584350ea6) (w 0x1fdc3ec8117005a 0x201c409876b1222 0x1642aa809500c2 0x12040428ac10cea)) (q (w 0x14007857d041e 0x71c4b440618012 0x25605b865715d2 0x9ec15480f50e4d) (w 0x7448e80950ea6 0x3c560861b041e 0xc2c214887e812f 0xb4413484330046)))) (q (q (q (w 0x1f64188806b06e6 0x201c409876b1222 0x19d40308097123a 0x24379864f1582) (w 0x2140dd881680c3 0x15f400780050dc6 0x184004859d0bee 0x14fc10e884480c3)) (q (w 0x744208851514aa 0x120400282330b5e 0x105c1c98ac10d9e 0x11406e80710012) (w 0x295411a406b81c2 0x11400e806b100a 0x105c0708009041e 0x13d444e401d80c2))) (q (q (w 0x49413a8a651382 0x8cc43c894d0a7e 0x6ec40b8af307e2 0x1ac430d857d000a) (w 0x16742fb8ac10d9e 0x7420b86f30cc2 0x2403083db001e 0x1bdc1ff8296803b)) (q (w 0x71c00b8313017e 0x186c119886d0c82 0x20e44b440619582 0x1c9a035c313017e) (w 0x1d4c13d82a90bea 0x2b0430d820f00d6 0x22b404a861880d7 0x24441898980810b)))))) (q (q (q (q (q (w 0x3d44c84085810a 0xaa43938291007e 0x2143a9827b005a 0x201c3b5806b00b2) (w 0x83c560861b00c2 0xef4197402d801e 0x84423d8af509ce 0x99408186890236)) (q (w 0x9e42d9849d12f6 0xab44038b13045a 0x1b8c5b089ed00ba 0x1ac42fb80350376) (w 0xb4560859d0c36 0x3c0028009041e 0x2542016c01d0932 0x10ec1f884ad036e))) (q (q (w 0x5c402892b0822 0x264410d80a303a2 0x1c404c86310226 0x7402280dd01b6) (w 0x105c1c980e1000a 0x1bcc336859d0c0a 0xc3c169405d805a 0x1860ad88f309c2)) (q (w 0xb7444a80750355 0x18427c850f08e6 0x103c43c84c30766 0x285c34f859d0bee) (w 0x21e4261800c80c3 0x1b3c1f88af30a12 0x8cc37986611582 0x17dc0ad897b022a)))) (q (q (q (w 0x253413c82770b3a 0x36560861b0466 0xfc42b080611381 0x9ec0068ac10d62) (w 0x15f401a8233129a 0x2b0430d84170932 0x361ed859d0bee 0x34401b8a4f0fed)) (q (w 0x16fc23d84e30616 0x9e42d985a90d12 0xde3b5880704ee 0xdc4a682110cc9) (w 0x3bc44a81150236 0x3440281bb12f6 0x16ec34f805d02b6 0x167450b861b0bee))) (q (q (w 0x7424c800f1582 0x2401683db000a 0x102c180400d8b3e 0xb600685a0803b) (w 0x112c20683991245 0x10e02180378a6a 0x203c09082cf0949 0x99c1b7884b0a1e)) (q (w 0x70433784cf087a 0x16742dd859b1736 0x13f43f488d513b2 0x8bc11686df04fa) (w 0x176560861b1532 0x7041d883fd08cd 0x85c39b83ad086e 0xda403e80b910d2))))) (q (q (q (q (w 0x2cc2d685e10ff2 0x3c002820f0aaa 0xab4405876d0902 0x340048ac10c36) (w 0x1c5c0e382aa80c3 0x1ae07880f5126a 0x18a411483a907b1 0x1cdc59189e90762)) (q (w 0x1ae02c806b042e 0x186c007864b00c2 0x1bcc3308ac10cea 0x186006880b0eda) (w 0xc4c05f8549042d 0x141078555095e 0x1f6c0048481001e 0x217a03ac00d00c2))) (q (q (w 0x9a4011887f0c1a 0x10cc03a805913fe 0x1f6c53c8373137e 0x20543b6880b00c2) (w 0x1bcc3278ac10cea 0x1402e8009001a 0x158c004800d001e 0xec035405d805a)) (q (w 0x174016800f0c96 0x19d430d880b0eda 0x3437986611582 0x18c05f80a08077) (w 0x862030cac10eda 0xfcc0348023045a 0x2a1c089806100b2 0x6c40e38717007e)))) (q (q (q (w 0x29e41b9849d137e 0x1814327803b0fb6 0x2b042ce86f30cea 0x34007876d1016) (w 0x17424c802d0ac6 0x10c0728af88047 0x1d3c398871110d2 0x10e42208511160e)) (q (w 0x3dc2678445087a 0x166c5cd8b7b0cde 0x1bcc32787e90ac6 0x9f456086df09fa) (w 0x1424a865f045a 0x1740168009001a 0x8e007802304fa 0x1aa440d8b7f1029))) (q (q (w 0x3c2ce85f70376 0xee0048023001a 0x138c1de832b10d1 0x16423d8a3d07a2) (w 0x18d42ec811b0422 0x16a42d9897b003a 0x202c59787db0206 0x9dc13c822f1036)) (q (w 0x2aac2fb869f093a 0x27b45b086a9042e 0x2b042ce8a170b36 0x158c006800f000a) (w 0xec24c8009005a 0x1d5200ec0230376 0x74c00140238626 0x10e434182a50cde))))))))) (q (q (q (q (q (q (q (q (w 0x166c27b82e708d2 0x1b7c13e84fd01d2 0x8c001c4171582 0xf6c07680e90506) (w 0xde01b82948047 0xb7c038809d03b1 0xd3401b87f905da 0x16ba01bc02f1016)) (q (w 0x3fc15082770c9a 0x1f6c53284fb06de 0x45408d8815006e 0x1d544bd831716fe) (w 0x56c40581bb0796 0x16ec56086b107b6 0x105c2ce85f7006a 0x3401685630046))) (q (q (w 0x3bc0048005001e 0x74076828301d2 0xb42b183db0006 0x240068005001e) (w 0x1aa440d4003803a 0x206c0208716800b 0x1e4421c8b9a8013 0x3600187890f3e)) (q (w 0x3e00180270111 0xaaa00ec0030111 0x1b406582751516 0x3e43538589129e) (w 0x6c44c0836900a2 0x1ec00980d30bd2 0x18c43198a870102 0x7409781ad0b9a)))) (q (q (q (w 0x32011c00f115a 0xb6191800d8b3e 0x8c01bc59f031d 0xd8c0d880ea8077) (w 0xc2c3808463026e 0x222c5188aa702a6 0x1eb43da8a6709ee 0x1a7c56086b10f5e)) (q (w 0x2c1c5cd4043942e 0x404049405d9036 0xa4c04c8935108e 0x18645680811146) (w 0x1c403d87e90191 0x842f185c50362 0x18402c858f0936 0x22b437980430cc2))) (q (q (w 0x8c191803b0b3e 0x29841ca403b803a 0x13dc21c87e70cd6 0x1ebc3d687b50f4e) (w 0x2b0436f86b10f52 0x18630b81288087 0xf8c32c85330af5 0x92403f840b044e)) (q (w 0x2a9c38440639226 0x18c07c40698fe6 0x37414980cf08be 0x18e45680811146) (w 0x3e429a84531061 0x16c03d82210a3e 0x17140c681cb035e 0x1840108015063a))))) (q (q (q (q (w 0x18c2c7849b0b9e 0xc8c01b84810d2e 0xec456801d0b3e 0xdf420440158046) (w 0x32a01bc0030dfe 0x1a9c07c806d031a 0x4c028894f0b12 0x2a1c31985e901a6)) (q (w 0x22b426b8631035e 0x5400e812f0b3e 0x126c2e740158046 0x8e00a839301c2) (w 0x4bc02286310bd1 0x5407081810046 0x2042d340158006 0x2640e88af48047))) (q (q (w 0x204451803b8b56 0xee01d80de80a3 0x2e32030c02f02bd 0xccc1d3406380e2) (w 0x14a42b384b316a6 0x95434486ad08f2 0x17dc36085990b66 0x9e411e861b0d62)) (q (w 0x2b042ce88d504ee 0x1ae0dd89ed16c2 0x2d842fb8277092d 0x1b60dd859d13da) (w 0x234c25b830b1161 0x1e2203ac15b05ca 0xc3c9875900d6 0x8f4198853680ff)))) (q (q (q (w 0x22dc122815504ee 0x1b44f68b61056a 0x126403f81750f22 0x1e4c3ac878909a6) (w 0xc3ce80150006 0x2934380407f801e 0x21a43ee837d00f6 0x3c00a852316c2)) (q (w 0x149c09f8868810b 0x264c3684093801e 0x168401286c500b6 0x9600784d308fe) (w 0x1c1c029823b0e69 0x1d4c36082550146 0x2354036827704f2 0x6ec35489ed14fe))) (q (q (w 0x21404988070ed6 0x134c24c80150006 0x9603f800f004a 0xf5202dc0a300a5) (w 0x18e02c82c700c6 0x27b421a838905e9 0xcc43f982b50002 0x16742fb803510d2)) (q (w 0x1d403183648003 0xda4284800100c2 0x198436785f70d3e 0x167450b824510d2) (w 0x5404286f31582 0x149c191801d004a 0x2c4c0364001801e 0x43d988070ed6)))))) (q (q (q (q (q (w 0x3c24c80150006 0x19142ed4001804a 0x38448080e115d6 0xc00080258302) (w 0x18e354879e8003 0x42b1859f0085 0x12e0fb804a80eb 0x167c49a8565011d)) (q (w 0x203fc0010586 0x28c02f40858b3e 0x2143da8935154e 0x230c358807f0f5e) (w 0x6ec3798ac1108e 0x202fc483002a 0x3624182c3001a 0x3400a80230c79))) (q (q (w 0xc2c0688790801b 0x279c5b3873d00f2 0x2acc3cc81bb0d0a 0x5400188ab02ba) (w 0x2c8c08f82cc8047 0x25ec03683790ff2 0x16742fb86610d52 0x147437988c30cfe)) (q (w 0x164038807b0646 0x1840ad80510076 0x17dc3608035000a 0x54001859d11aa) (w 0x21402f800d0046 0xc0318788801b 0x11c01888a28047 0x21401189ed0c7a)))) (q (q (q (w 0xb4000403b802a 0x341918074805b 0x2c8c02b400d8076 0xc405f805100a6) (w 0x1435480470646 0x544f68935001a 0x1601d802d010a 0xc405f8053010d)) (q (w 0x16419189ed126a 0x400280470056 0x60168085002a 0x600080030049) (w 0xffc37f85f50e3d 0x12d4560885b0a1a 0x1600080030f3a 0x204006c12f0aad))) (q (q (w 0x7fc0134015804e 0x211a012c0050002 0x71c0fd87e90b0a 0xfbc03d85fb0e2a) (w 0x2dcc4c08a4307da 0x13c4012837314f2 0x456086750d62 0x134c002801500b2)) (q (w 0x12141778026804b 0x1400a80250002 0x1e7c3f38790800b 0xdc05f8280802b) (w 0x9600080030f3e 0x71c24f883d021d 0x8ac32f8b15126a 0x19d41f58433040a))))) (q (q (q (q (w 0x20456088690172 0x142cf82bf0772 0x204006801d0102 0x2f43a1400d803a) (w 0x1f6c01f849f1146 0xdcc30a875f0f9e 0x142cf8001001a 0x67c590400d803a)) (q (w 0x1c5a016c98512ae 0x1cdc005807b0bf6 0xc4c593400b902a 0x1f9c1b881d70e9a) (w 0x2e4114802d0016 0x2b04358867510d2 0x2c82018c6f30c9e 0x2e6c01f895714ba))) (q (q (w 0xdcc2c986150fb6 0xf4c59840378002 0x21a401884d71646 0x4560861b006e) (w 0x167c006803b80b2 0xfe00e800509a6 0x21a405c859f0059 0x167c01b40518002)) (q (w 0x14006801d00a2 0xe8c0e2819a80a3 0x167c018800b171e 0x26fc2b0822907de) (w 0x1441b981e714f2 0x235433a86b113b2 0x3402c82ef1582 0x14000803f090a)))) (q (q (q (w 0x4cc1134005803a 0x360408b610456 0x22dc1c083730411 0xe8425684f31626) (w 0x34058801f0146 0x25ec0a981ef020e 0x89c01781131146 0x8ac50885f7158a)) (q (w 0x45b089ed0b3a 0x140dd801d0102 0x7e0838132801b 0x48c2ad80a30411) (w 0x7bc0bd801f0932 0x894451811312f6 0xd4115802f044e 0x6ec5b089ed158a))) (q (q (w 0x14560859d0bee 0x158c00e80810002 0x29dc3d1400d801a 0x824449401f8002) (w 0x43d18961003e 0xe1449b87a2807f 0x17fc46183e3137e 0x245430d862307d6)) (q (w 0x442189350de2 0x56c03540518376 0x1f643af87cf00da 0x14e00080030f46) (w 0x6ec45b876b0719 0x1264029805786e6 0x1602029c005001e 0x17e00087a30b3e))))))) (q (q (q (q (q (q (w 0x18241204061800a 0x8a41c683d1097e 0x2aac1b98a7916a6 0x15445b089ed03ee) (w 0x18e0dd8ac10d62 0x230c2fb803500c2 0x14c2b186f30b3a 0x14001800d00b2)) (q (w 0xbc0dd8ac4800b 0x1140d6400d8102 0x186040802700a7 0x167c421849f011d) (w 0x143d189bf070e 0x1ae0008ac10cea 0x167c31f80370651 0x1400e80610102))) (q (q (w 0x2e4149884280eb 0x20403a859f006e 0x2d52030c01d00c2 0x25fc58a891114f2) (w 0x1140d68b8b00f6 0x74097806100b2 0xea03ac001001e 0x7403a859f09a6)) (q (w 0x6cc390403b80c2 0xfac016800b069e 0x21a405c80310452 0x2b0401b861b0cea) (w 0x1d42cf800100b2 0x2a03cc061003a 0x8a41f5802d069e 0x186c33a88690172)))) (q (q (q (w 0x2b0401b804300ba 0x167c000856300b2 0x14030801d00ea 0x2c8a005c0790076) (w 0xc41f58b31069e 0x2b0401b861b10d2 0x1d42cf800100b2 0x74005807b00c2)) (q (w 0x18e450384928017 0x14c429281870116 0x59412185f903ca 0x184402285c10b9a) (w 0x1d4005812f00a6 0x140008061003a 0xb6000818a8017 0x1ac2ce886f0b01))) (q (q (w 0x204028849f106e 0x3c01680010b3e 0x2c0dd8005003a 0x21a43ab8022801f) (w 0x2c000800300ce 0x18a00ec027001e 0x167446185f7006a 0x158c02f80030de6)) (q (w 0x3c02c801d0047 0x22dc3ce400f8016 0x76000800300ce 0xfc1048573049d) (w 0x7c45b8615093e 0x6ec00087a30fb2 0x2c00e80810286 0x2c02b800f000a))))) (q (q (q (q (w 0x92016c00f0932 0x3c01681950b3e 0x1a2012c0050016 0x1aec43a808f0f0e) (w 0xcc56286510d02 0x167c028849f106e 0x5ac0a1805f06e6 0xb40dd80250102)) (q (w 0x1400780010016 0x7600e800a804b 0x1e8c001801f00d9 0x7e00087cf0ebe) (w 0x404d863b05a9 0x143d18581003e 0x1c0200fc4990002 0xbc01980dd01ea))) (q (q (w 0x1f741058681158a 0x43d987a50426 0x7c1b981bb00b2 0x2c0078025003a) (w 0x2ba404c895c805b 0x6e401780dd01be 0x127442b860b112a 0x2dcc3b58b131032)) (q (w 0x1272018c3730376 0xde1b9889f0ed6 0x42d082d50135 0xb401b88570062) (w 0x6ec02c8499000a 0x3c012801d003e 0x2dcc40c40018016 0x4ec0a9815b09aa)))) (q (q (q (w 0x29940fb827909ea 0x17dc4a486f1006a 0x1a0433d848b0c4a 0x5440f9862d0fba) (w 0xdcc000807b12fe 0x14001801d003e 0x9402c800f0932 0x164011800b0376)) (q (w 0x1052000c00b004a 0x4001818101c2 0x1600080bf0bb6 0x604575805b0c55) (w 0x600280030002 0x2052001c05b0891 0x94c000400588ba 0x3e05a80008017))) (q (q (w 0x200ec0af0001 0x9bc000401f8152 0x9613880008047 0x2016c26d0001) (w 0x7a4000403184e6 0xee0b48000806f 0x201fc53b0001 0x225c0004043899a)) (q (w 0x14611c8000808b 0x2029c65b0001 0x17f4000405b8bce 0x2e0058b0080bb) (w 0x202fc6730001 0x20fc00040618e3a 0x1a6126800080c7 0x2035cb6d0001)))))) (q (q (q (q (q (w 0x17cc000406d8e66 0x1e60d3800080eb 0x203fc28f0001 0xa400040858446) (w 0x21e10380008053 0x2045c3490001 0x28b4000408f8e76 0x2560b980008127)) (q (w 0x204bc1630001 0x1c4c00040998eea 0x27656180008137 0x204fc5bd0001) (w 0x240c00040a185d6 0x614c80008147 0x206c3a784db0fa9 0x1600287da814f))) (q (q (w 0x2a63cb888b0f3d 0xcd200ac0670029 0x1e4c3cc837909ee 0x2ae595841a80cf) (w 0x21fc5ca84911309 0x2a43cc40ad80b2 0x9d40a980228153 0x25f43bc8724815f)) (q (w 0x2ce22388de8163 0x2e0bd88a10015 0x2d60ea822d0429 0x25ea057c0af13cd) (w 0x27b42c6822f0016 0x2de08e800b8376 0x2ee50c88dd0341 0xf205ec36d07ad)))) (q (q (q (w 0x6644368b150282 0x276458786c1000e 0x2d40bf815711aa 0x68c2ce8605023a) (w 0x1e08e859d0bee 0xf6123812d0109 0x2d844f686b10095 0x2d63ea804b9582)) (q (w 0x30621880210061 0x30e245848d0965 0x54c00b801f0045 0x9d4042811312f6) (w 0x2d844f68aff0456 0x744fa40c9812e 0xe404180de8197 0xdfa066c9f501ea))) (q (q (w 0x2c2067c9a907be 0x210c00a80b906e6 0x12140478021019e 0x25c01c80df00d6) (w 0x16403680bf0b3e 0x1ac1e380cc80d7 0x14641c68b2a80d7 0x2b044f386b101f6)) (q (w 0x23c0a986150376 0x25c2cf84990ac6 0x26fa035c06d00d6 0x54c01080ab11b6) (w 0x230c2cf808f017e 0x2ae035806d0de6 0x31c058c153011d 0x25c05581bb00d6))))) (q (q (q (q (w 0x27b44df897c80d7 0x2ae42186f31186 0x31e00780b9803e 0x1ae2cf809700d6) (w 0x1674006c00d1145 0x804089897a819f 0xc4016805f02a6 0x2fc01c80df0052)) (q (w 0xb401d80508053 0x6ec15582750046 0x1ac01e859d0c4a 0x324002402d812e) (w 0x18942fb80cf0052 0x167c035802d0b3a 0x25c2cf80c7012e 0xae023802a8053))) (q (q (w 0x21fc1c588630e11 0xdfc4618843058e 0x20c24286f301e2 0x28c19180cd00e2) (w 0xac02c86d100da 0xae014859f012e 0x8c439b8aff0e31 0x2cc4f3402d8b1a)) (q (w 0x2a401680f30376 0x28c191815300fa 0x25c04786d100da 0x167431286f31186) (w 0xc62cf802b0052 0x108c0038aff002d 0xefc49f884308ee 0x28c191808301e2)))) (q (q (q (w 0x33430086d100da 0x17dc35880350186 0x167456088c30c4a 0x25c2cf80310de6) (w 0x1e00e802b0052 0x8844bd81530049 0x8ac04286d10226 0x25c4f68b6104ea)) (q (w 0x1c014859d0bee 0x2c405d4007803a 0x38406d802f0376 0x150c0038025812e) (w 0x532003c007003a 0xa60be849900ae 0x2d82015c097000e 0x25c368807d0ef6))) (q (q (w 0x116a018c02b000e 0x258c50d86e31676 0x6ec0788b150262 0x1b4405180cd0106) (w 0xc8c37988c300b2 0xac00380970062 0x11c445b8b3a8057 0x1bcc4618b6112c6)) (q (w 0xae00e802a8063 0x25c4f682750141 0x8fc3e540398056 0x126402b87d90f9a) (w 0x2b0435880c3004e 0xac0038097019e 0x34c01140278072 0x1ec4c0886906d2)))))))) (q (q (q (w 0x27b413a800d0da2 0x9c00380970b3a 0x54c02140078056 0x17dc37881a104ea) (w 0x74003400d8c4a 0x1c00e8024800f 0x1e003801d0dca 0x80c1f9836d0e3d)) (q (w 0x1640568b95130a 0x23544ec859d0c0a 0x9616880bc8047 0x1f6a013c0e10145) (w 0x9439740098012 0x23a42da80970462 0x7c066402593b2 0x13a015c5db0c56))) (q (w 0xe6c02940398866 0xe4c5b780748077 0x1c0004047812e 0x3c011809680a3) (w 0x1c400782af0047 0xa7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,138554237575282),(1,12282208289),(2,76170813101879124019871776),(3,115),(4,7464753769373254943909445559615535),(5,53175245381570451223987359618831761440),(6,15975866682542299283470),(7,1794203),(10,9298140911130292699168),(11,1277980),(14,155),(15,1286299),(17,569518614656033132537597657110),(18,1042415031921120087652428079126),(19,1695777),(20,1117005969499742240),(21,117659959230497),(22,96723363430828592035389472),(24,74961444416264045653778464),(26,20267261987),(27,12282388594),(28,14698496093),(29,129207314866290),(30,136904701305001),(31,129204898447474),(32,111233499189733038693408785),(33,14698381482),(34,1540256),(35,1925335),(36,9298145418030335230108),(37,309521281543996132927291539488),(38,623987673857878952908486721583),(39,14765744330),(40,16913359079),(41,69521315265629044499218583),(44,1753174),(45,134155586691186),(46,101167352037490),(48,100616723710066),(49,1925298),(50,1040456322922479823),(51,517268081330411242400018062347705837486134),(52,16980041896),(55,65289816399338940839149704),(59,37782916819074484688666656),(60,12281856078),(63,139103456174248),(67,100615649935474),(68,1490998),(69,12617965682),(70,309519468155257707632565436448),(72,9187518998432672301103),(73,14698381490),(74,139103993389170),(75,46),(76,1017933376915955826),(77,14429905010),(78,16979853469),(79,14698299562),(81,1695904),(82,12987642814170781155360),(83,9298212968722586222624),(85,9298140911128547811360),(87,693587880941314086),(89,58491143551274729872421660519620206624),(90,38884097362608422885964295446104129568),(91,53175245381571359578572550772837597216),(92,9298140911128480702496),(95,1286289),(96,120410617561242),(97,24696889391),(101,1310865),(102,117659959246993),(132,12683968544),(134,14228750536),(135,106394770266964405961097232),(136,12081004712),(152,106393515726244408491163680),(159,15772278865),(168,396360201676382240),(182,97024377391581003019190294),(190,9150621001736144674848),(192,12214255649),(200,4612167953620597596192),(230,12148154415),(240,14698070158),(249,193519952715808),(262,121510599155912),(276,1585314902959194137),(285,25841274978329),(289,1121521114201645228),(299,9187519000632232583282),(323,30239724142617),(342,175925551767584),(372,126457663250569),(381,309521281802273096545536852000),(383,1049459124130234482),(394,1121530463204868153),(401,1794255),(427,100948589850123809736286222),(428,113809990828177),(454,36271538084561316110155808),(457,1761313),(460,120410819158130),(461,120410953375858),(465,1837537374155546696),(474,119861331804371),(479,1135033560404377661),(481,468424944150511648),(485,138548129792033),(486,126453501706273),(488,1837523629521952844),(493,15704342561),(514,968391028141899890),(523,704545),(531,990912328974418034),(533,12415631392),(535,114857251076358494183194702),(545,255041945181199821217651351566),(548,1245217),(550,183623744045070),(554,1441182120482701337),(568,193520221159456),(575,129208120270962),(576,15705358563),(592,1121520566727778418),(601,202317388120111),(616,9187514494833447780466),(622,10738704399),(649,136905640812658),(650,134155586650226),(666,136905641074802),(668,986406529451376754),(670,1121511768218574962),(710,175925618925600),(718,432),(731,8523413693780991590447),(749,10470228001),(763,3547439),(768,79168864116768),(771,79168595681312),(778,13825605713),(786,3547457),(798,129208053055695),(821,68725584363552),(831,106394770266968804477763616),(833,68726658039856),(862,1058473471284396146),(874,15089999657227509891106),(881,66524144853024),(882,12282183713),(957,136351656902713),(1010,61146921947822517541241761887934545954),(1011,68725584298016),(1057,138553096110173),(1067,3383599),(1072,113259361976353),(1108,14429692057),(1121,3514721),(1124,3481935),(1131,2029358041783033077782),(1134,3481903),(1150,3416445),(1170,3383631),(1183,1135035759427665981),(1188,3481969),(1199,927825091356975152),(1218,963883580156223566),(1221,8486186877130685997079),(1231,981868287690743863),(1236,14698561738),(1237,2029367053930090143766),(1256,193519952330769),(1259,1657393389530382384),(1265,120410617782426),(1270,4026916896),(1272,120407060586638),(1280,1103503417425625244),(1292,424),(1293,1116992772810154000),(1300,14765744338),(1325,38219483505848382429570116017480400910),(1376,413),(1379,414374600185864224),(1391,9297978718315480530976),(1397,10470162465),(1407,1441220603389673501),(1411,1135035763588415581),(1418,3758489632),(1424,1135020366264770638),(1428,8043708236831480209423),(1446,176477790928928),(1456,3758481440),(1469,4026794001),(1483,1657393389530382383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xdcc011835703e5 0x34340865100b2 0xbc04b80e10376 0x14c00780d903c2) (w 0x3b40b684548047 0x1c943c6898500e6 0x25c00780510046 0x14e023859f00b2)) (q (w 0x19e431280250b19 0x25c00a867f0b3a 0x262a012c44906e6 0xbc1b980150886) (w 0x1c406c80df01c2 0x9604b81bb004a 0x2aa026c9850099 0x134012801f0bb6))) (q (q (w 0x1642cf80530002 0x604b8007008e 0x25a023c0070129 0x11c224804d82fa) (w 0x600085a10002 0x83429a8315158d 0xbfc4f1810d0866 0xe6c29c8257084e)) (q (w 0xe4c0038097001e 0x2fc020810e80a7 0x215c49289491186 0x18843118b071086) (w 0xe4c2c68ac70c36 0x8c400a404186e6 0x64439440578726 0x10402b87370e62)))) (q (q (q (w 0x167c1c9809700a6 0x2c8421740538002 0x25244eb8615017e 0x115430e862111fa) (w 0x1c943c687db0faa 0xe4c000859f00a6 0x36a029c0970376 0x6c0248043018a)) (q (w 0x14e421389e30042 0x1cda00dc00f0736 0x104118899f0fce 0x6c4af839306e6) (w 0x14c268859f0112 0x1c00080970376 0x1e644eb879e8037 0x54433d82311292))) (q (q (w 0xdcc0dd83f30452 0x10438d838c8083 0x1f6a020c1bb06e6 0x6ec020875f016a) (w 0x8c05c80248083 0xac2cf80410932 0x16404b80010ac6 0x2343ea40238036)) (q (w 0x8c3e7875f0fb6 0x6c015859f0112 0x60008097000e 0x25c0dd83931629) (w 0x2d8200dc0010ef6 0x43bd801b0056 0x2d8404b4001812e 0x4b4215805c8037))))) (q (q (q (q (w 0x152011c00700d2 0xd0408381cd0022 0x8c22b829d057a 0x3e4500805b0902) (w 0x13c06d8399018a 0x6400982750182 0x1b9401f81890042 0x25c007809f0126)) (q (w 0x3e0038001006e 0x1c000803700c5 0x1c04d80008023 0x22c096807e8027) (w 0x12045b0822b00ba 0x25c00880130132 0x4600780070002 0x7c1158843158d))) (q (q (w 0x25c0408087044a 0x4e0038079006e 0x144c29e83b50af5 0xf402e81110956) (w 0x6242d080990486 0x7403180610902 0x4400980990116 0x3c0038001006e)) (q (w 0x3c00185da801f 0x15d435e40018002 0x235c0e881130a2a 0x11fc04b81bb1356) (w 0xf42001c073000e 0x19ac27f822f0daa 0x1ca403b8b6113da 0xc395871b0e6e)))) (q (q (q (w 0x167c24c80970646 0xa1c04b400380b2 0x1cc40dd804a801f 0xc007871b0e6e) (w 0x2442cf85630932 0xd3403c8089012e 0x6a001c0070002 0x1e4001800f8ef6)) (q (w 0xe0038001069a 0x181c059822d0015 0x30c01a801f06b2 0x19d435885f7005a) (w 0x134c560859d0c36 0x1c1a680790112 0x41918003012e 0xc8c000400b8b3e))) (q (q (w 0x6ec05786008023 0xb400f83590166 0x186c003834d00f2 0x167c0088ac10cea) (w 0x4e00180970002 0x2b7c25e83a300cd 0xbec5cb84b30daa 0x1e7c3cc823b09ee)) (q (w 0x4c38f87970f22 0x1b7c2fb80c3006a 0x1e4560859d0d62 0x1c04b8563069a) (w 0x4001859f0022 0xd3403c800f0016 0x401380070002 0x11145a68afe8003)))))) (q (q (q (q (q (w 0x26a419e84568007 0x1c250839b1452 0x3e2cf80508017 0x1134238830b0071) (w 0x6ec00686510d02 0x1682006c37d0066 0x19d40524011808e 0x4e4f68ac10516)) (q (w 0x25c0dd81090089 0x232434180088033 0x286405386b111ba 0x3c430a81bb1582) (w 0x25c000801901ea 0x26007859f0646 0x3e4218013002d 0x25c00c80f501e2))) (q (q (w 0x262cf80090002 0x11200bc01d0199 0x1942db401b81e2 0x25c03e84050052) (w 0x7e0048001000e 0x8600080f50089 0xdf44e883ef0fc9 0x1b8c156822d1436)) (q (w 0x19d430d81bb16c2 0x2240108ac10d62 0x27b446e8275006a 0x126400f80591432) (w 0x5a004c0970012 0x18545cb401f8726 0x2b04358801f0796 0x144010c3db012e)))) (q (q (q (w 0x8e00480270b3e 0xe4c04e801715d5 0x44010800901c2 0x2600480270046) (w 0x4600080f10139 0x862cf80090099 0x8e00080f50195 0x181c018837d1435)) (q (w 0x4401180210646 0x1ba008c0970b3e 0x102c26883e705d2 0x3d4003807d1152) (w 0x3d405180170002 0x2dc04440178002 0xaac01a83bf03ee 0x122c31285f70b1a))) (q (q (w 0x25c23883c30d02 0xec42180011152 0x1c26980011152 0x25c00480110376) (w 0x1d0c00686f88043 0xbc5bd8a5a801b 0x3c402289f104ea 0x25c0018001001a)) (q (w 0x2ca422187cc8007 0x1f9c00180150fe2 0x6ec0108059000a 0x4400b8615012e) (w 0x4fc010400d8012 0x34004863d001a 0x62006c0110b42 0x3a00ac00101ea))))) (q (q (q (w 0x404b88a90016 0xc3f9400b8902 0x16400286830fce 0x4400486150016) (w 0x25c00a81bb001a 0x4c04687548007 0x1c421893f0262 0x30c56086750c02)) (q (w 0x1604b8a191292 0xd4002801b0001 0x286430088dd04ea 0x25c00a800d0022) (w 0xc8c001817c800b 0xe0048097000a 0x13742214005803e 0x6ec57588610c2a))) (q (w 0x6040138005079a 0x25c00180e1082e 0x7404340038012 0x4003800300f6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h69 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4144,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1319 82),Z2247,Z3577⟩,⟨(R u79 Z557 79),Z1510,(R (R Z2537 u81 81) u97 97),Z3764⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R u56 Z2768 56),Z3902⟩,⟨(R u18 Z1088 18),Z2044,Z3195,Z4029⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4167,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1381,(R Z2299 u61 61),Z3617⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1618 32),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨Z937,Z1892,Z2921,Z3924⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z4051⟩⟩,⟨⟨(R u79 Z335 79),Z1418,(R u48 Z2343 48),Z3668⟩,⟨Z703,(R u98 Z1739 98),Z2655,Z3837⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2966,Z3947⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u98 Z2160 98),Z3384,Z4091⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3722⟩,⟨Z777,Z1778,(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R Z1048 u5 5),(R Z2006 u111 111),Z3017,Z3995⟩,⟨Z1260,(R (R Z2217 u111 111) u123 123),Z3506,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4150,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1328 82),Z2258,Z3587⟩,⟨Z581,(R u32 Z1515 32),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z2789,Z3908⟩,⟨(R u82 Z1107 82),Z2070,(R (R Z3200 u61 61) u64 64),Z4034⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u69 Z652 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2623,Z3810⟩,⟨Z948,Z1905,(R (R Z2934 u59 59) u61 61),Z3930⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3323,Z4057⟩⟩,⟨⟨(R u69 Z342 69),Z1430,Z2361,Z3682⟩,⟨Z720,Z1751,Z2681,Z3848⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2977,Z3953⟩,⟨Z1211,Z2172,Z3446,Z4101⟩⟩,⟨⟨Z497,Z1490,(R u48 Z2450 48),Z3735⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z1795 u67 67) u97 97),Z2745,Z3880⟩,⟨(R u69 Z1057 69),Z2011,Z3087,Z4011⟩,⟨Z1274,(R (R Z2222 u111 111) u123 123),Z3524,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4155,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1343,(R Z2270 u112 112),Z3594⟩,⟨Z613,Z1534,(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1866,(R u56 Z2875 56),Z3913⟩,⟨(R u82 Z1120 82),Z2086,(R u128 Z3216 128),Z4040⟩⟩,⟨⟨Z307,(R u32 Z1400 32),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u79 (R u69 Z659 69) 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1916 34),Z2947,Z3935⟩,⟨Z1182,(R u34 Z2132 34),Z3327,Z4062⟩⟩,⟨⟨Z399,(R Z1442 u96 96),Z2365,Z3688⟩,⟨(R u79 Z752 79),Z1763,(R Z2699 u120 120),Z3859⟩,⟨(R u82 Z1012 82),Z1971,Z2991,Z3958⟩,⟨Z1235,(R Z2191 u59 59),Z3488,Z4107⟩⟩,⟨⟨Z512,(R Z1498 u125 125),(R (R u48 Z2459 48) u64 64),Z3749⟩,⟨(R u79 Z804 79),(R u34 Z1801 34),(R Z2751 u125 125),Z3884⟩,⟨(R u69 Z1065 69),(R u56 Z2017 56),(R (R Z3094 u59 59) u64 64),Z4018⟩,⟨(R u18 Z1290 18),(R u48 Z2229 48),Z3539,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4160,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R (R Z1366 u31 31) u59 59),Z2276,Z3613⟩,⟨Z618,Z1546,Z2594,Z3799⟩,⟨Z926,Z1880,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3918⟩,⟨Z1132,Z2096,Z3222,Z4045⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u32 Z1407 32),(R u48 Z2332 48),Z3649⟩,⟨Z674,(R u34 Z1720 34),Z2647,Z3831⟩,⟨(R u18 Z971 18),Z1929,(R (R Z2960 u123 123) u125 125),Z3941⟩,⟨(R u32 Z1190 32),(R u98 Z2151 98),Z3337,Z4081⟩⟩,⟨⟨Z405,Z1455,(R u63 (R u48 Z2385 48) 63),Z3716⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1768,Z2710,Z3863⟩,⟨Z1032,(R Z1984 u55 55),Z2997,Z3983⟩,⟨Z1247,Z2198,Z3495,Z4112⟩⟩,⟨⟨(R Z534 u15 15),(R u32 Z1502 32),Z2511,Z3760⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1813 34),(R u56 Z2756 56),Z3896⟩,⟨(R u18 Z1077 18),(R u56 (R u48 Z2025 48) 56),(R u128 Z3116 128),Z4024⟩,⟨(R u18 Z1302 18),(R u48 Z2236 48),Z3559,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4147,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1322 82),Z2252,Z3578⟩,⟨(R (R Z562 u67 67) u73 73),(R u32 Z1512 32),(R (R Z2538 u81 81) u97 97),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),Z2778,Z3904⟩,⟨(R u18 Z1089 18),(R (R Z2063 u112 112) u120 120),Z3197,Z4031⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3618⟩,⟨(R u79 (R u69 Z646 69) 79),(R u32 Z1620 32),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z938,(R u69 Z1893 69),Z2922,Z3926⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2116 u73 73) u97 97),Z3317,Z4053⟩⟩,⟨⟨Z336,Z1424,(R u48 Z2344 48),Z3670⟩,⟨Z712,(R u98 Z1740 98),(R u56 Z2664 56),Z3841⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2968,Z3949⟩,⟨(R u32 Z1199 32),(R u98 Z2163 98),Z3395,Z4093⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3724⟩,⟨(R u32 Z789 32),Z1780,(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨Z1051,(R (R Z2008 u111 111) u119 119),Z3071,Z4002⟩,⟨Z1262,(R (R Z2219 u111 111) u123 123),Z3517,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1329 82),Z2259,Z3589⟩,⟨Z597,(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u82 Z910 82),Z1852,(R Z2805 u120 120),Z3910⟩,⟨(R u82 Z1109 82),Z2076,(R (R Z3201 u61 61) u64 64),Z4036⟩⟩,⟨⟨(R u69 Z281 69),Z1394,(R Z2324 u111 111),Z3633⟩,⟨(R u69 Z653 69),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2624,Z3813⟩,⟨Z950,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z3932⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3324,Z4058⟩⟩,⟨⟨(R u79 Z346 79),Z1436,Z2362,Z3683⟩,⟨Z722,Z1752,Z2682,Z3849⟩,⟨(R u82 Z1007 82),Z1955,Z2978,Z3954⟩,⟨Z1214,Z2174,Z3449,Z4103⟩⟩,⟨⟨Z498,(R (R Z1495 u95 95) u125 125),(R u48 Z2453 48),Z3737⟩,⟨(R u48 Z795 48),(R (R Z1796 u67 67) u97 97),(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨Z1058,(R u48 Z2013 48),Z3091,Z4013⟩,⟨(R (R Z1282 u73 73) u81 81),Z2223,Z3525,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4156,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1355,(R Z2271 u112 112),Z3595⟩,⟨Z614,Z1535,(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨Z917,(R Z1874 u5 5),(R u56 Z2878 56),Z3915⟩,⟨(R u82 Z1121 82),Z2089,(R u128 Z3217 128),Z4042⟩⟩,⟨⟨Z310,(R u32 Z1401 32),Z2329,Z3641⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3828⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1917 34),Z2948,Z3937⟩,⟨(R u32 Z1184 32),(R u34 Z2134 34),Z3328,Z4063⟩⟩,⟨⟨Z400,Z1447,(R Z2376 u112 112),Z3697⟩,⟨(R u79 Z755 79),Z1764,Z2700,Z3860⟩,⟨Z1023,(R Z1979 u55 55),Z2992,Z3959⟩,⟨Z1236,(R Z2193 u59 59),Z3489,Z4108⟩⟩,⟨⟨Z522,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2460 48) u64 64),Z3756⟩,⟨(R u79 Z805 79),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3885⟩,⟨(R u69 Z1069 69),(R u56 (R u48 Z2019 48) 56),(R (R Z3096 u59 59) u64 64),Z4020⟩,⟨(R u18 Z1293 18),(R u48 Z2230 48),Z3540,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4161,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R (R Z1367 u31 31) u59 59),Z2281,Z3614⟩,⟨Z628,(R Z1548 u96 96),Z2597,Z3800⟩,⟨Z934,Z1881,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3920⟩,⟨Z1135,Z2102,(R Z3228 u125 125),Z4047⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1411 32),(R u48 Z2333 48),Z3651⟩,⟨Z685,(R u34 (R Z1729 u2 2) 34),(R u56 Z2652 56),Z3832⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3943⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u98 Z2152 98),Z3339,Z4083⟩⟩,⟨⟨(R u1 Z415 1),Z1464,(R u63 (R u48 Z2388 48) 63),Z3718⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1769,Z2719,Z3866⟩,⟨Z1038,Z1985,Z2998,Z3985⟩,⟨Z1248,Z2200,Z3496,Z4113⟩⟩,⟨⟨(R u79 Z544 79),(R u32 Z1503 32),Z2512,Z3761⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R u56 Z2757 56),Z3898⟩,⟨(R u18 Z1081 18),(R u56 (R u48 Z2028 48) 56),(R Z3121 u123 123),Z4026⟩,⟨(R u18 Z1303 18),(R u48 Z2240 48),Z3572,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1323 82),Z2253,Z3579⟩,⟨Z571,(R u32 Z1513 32),(R (R Z2539 u81 81) u97 97),Z3771⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2787,Z3906⟩,⟨(R u18 Z1094 18),Z2064,(R (R Z3198 u61 61) u64 64),Z4032⟩⟩,⟨⟨Z247,(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3619⟩,⟨(R u79 Z647 79),(R u32 Z1623 32),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨Z940,(R u69 Z1894 69),Z2932,Z3928⟩,⟨(R (R Z1155 u31 31) u55 55),Z2117,Z3318,Z4054⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1428,(R u48 Z2345 48),Z3671⟩,⟨Z713,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2665 56),Z3842⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2969,Z3950⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2166,Z3417,Z4097⟩⟩,⟨⟨(R u1 Z426 1),Z1478,(R u48 Z2446 48),Z3726⟩,⟨(R u48 Z790 48),Z1789,Z2732,Z3876⟩,⟨(R u69 Z1052 69),(R (R Z2009 u111 111) u119 119),Z3085,Z4005⟩,⟨Z1265,(R Z2220 u123 123),Z3519,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1332 82),Z2265,Z3591⟩,⟨Z598,Z1525,(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u82 Z912 82),Z1854,(R u56 Z2871 56),Z3911⟩,⟨(R u82 Z1113 82),Z2077,(R u128 Z3214 128),Z4038⟩⟩,⟨⟨(R Z299 u66 66),(R u32 Z1395 32),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z654,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2636,Z3817⟩,⟨Z952,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z3933⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3325,Z4059⟩⟩,⟨⟨Z362,Z1440,Z2363,Z3684⟩,⟨Z723,Z1754,Z2683,Z3854⟩,⟨(R u82 Z1009 82),Z1958,Z2989,Z3955⟩,⟨(R (R Z1230 u96 96) u120 120),Z2179,Z3456,Z4104⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1496 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3739⟩,⟨(R u48 (R u32 Z796 32) 48),Z1799,(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨(R u69 Z1063 69),(R u56 Z2014 56),(R (R Z3092 u59 59) u64 64),Z4015⟩,⟨(R (R Z1285 u73 73) u81 81),(R u48 Z2224 48),Z3536,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4157,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1363 u31 31) u59 59),(R Z2274 u112 112),Z3596⟩,⟨Z616,Z1536,(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨Z922,(R Z1875 u5 5),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3916⟩,⟨Z1129,Z2091,(R u128 Z3218 128),Z4043⟩⟩,⟨⟨Z319,Z1404,(R u48 Z2330 48),Z3642⟩,⟨(R u69 Z664 69),(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1918 34),Z2958,Z3938⟩,⟨(R u32 Z1187 32),(R u98 Z2145 98),Z3333,Z4064⟩⟩,⟨⟨Z402,Z1452,(R Z2379 u112 112),Z3703⟩,⟨(R u79 Z761 79),Z1765,Z2706,Z3861⟩,⟨Z1025,(R Z1982 u55 55),Z2994,Z3960⟩,⟨Z1239,(R Z2195 u59 59),Z3491,Z4109⟩⟩,⟨⟨Z528,Z1500,Z2488,Z3758⟩,⟨(R u79 Z808 79),(R u34 Z1810 34),Z2753,Z3886⟩,⟨(R Z1071 u81 81),(R u48 Z2020 48),(R u128 Z3108 128),Z4022⟩,⟨(R u18 Z1297 18),Z2233,Z3542,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4165,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1369,Z2294,Z3615⟩,⟨Z637,(R Z1552 u96 96),Z2598,Z3801⟩,⟨Z935,(R u69 Z1882 69),Z2912,Z3922⟩,⟨Z1141,(R (R Z2112 u73 73) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4048⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1412 32),(R u48 Z2341 48),Z3661⟩,⟨Z694,(R u98 Z1735 98),(R u56 Z2653 56),Z3833⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z3944⟩,⟨(R u56 Z1192 56),(R u98 Z2154 98),Z3341,Z4087⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3719⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1770,(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R Z1044 u5 5),Z1997,Z3015,Z3989⟩,⟨Z1251,Z2205,Z3498,Z4114⟩⟩,⟨⟨(R u79 Z545 79),(R u32 Z1504 32),Z2513,Z3762⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2762,Z3900⟩,⟨(R u18 Z1083 18),(R u56 (R u48 Z2031 48) 56),Z3177,Z4027⟩,⟨(R u18 Z1306 18),(R u48 Z2241 48),Z3574,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4149,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1325 82),Z2257,Z3582⟩,⟨Z572,(R u32 Z1514 32),Z2541,Z3773⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2788,Z3907⟩,⟨(R u82 Z1103 82),Z2065,(R (R Z3199 u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1392 u95 95) u123 123),Z2307,Z3620⟩,⟨(R u79 Z648 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨Z941,(R u69 Z1898 69),(R (R Z2933 u59 59) u61 61),Z3929⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),Z3319,Z4055⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1429,Z2354,Z3680⟩,⟨Z719,Z1746,Z2671,Z3847⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),Z2972,Z3951⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2170,Z3422,Z4099⟩⟩,⟨⟨(R Z483 u2 2),Z1481,(R u48 Z2448 48),Z3733⟩,⟨(R u32 Z791 32),(R (R Z1794 u67 67) u97 97),Z2733,Z3878⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),Z3086,Z4007⟩,⟨Z1268,(R (R Z2221 u111 111) u123 123),Z3521,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1341,Z2269,Z3593⟩,⟨Z599,Z1533,(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u82 Z914 82),Z1855,(R u56 Z2872 56),Z3912⟩,⟨(R u82 Z1115 82),Z2080,(R u128 Z3215 128),Z4039⟩⟩,⟨⟨Z300,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨(R u79 (R u69 Z658 69) 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨Z961,(R u34 Z1911 34),Z2946,Z3934⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3326,Z4060⟩⟩,⟨⟨Z377,(R Z1441 u96 96),Z2364,Z3686⟩,⟨(R u79 Z751 79),Z1756,(R Z2696 u120 120),Z3858⟩,⟨(R u82 Z1011 82),Z1959,Z2990,Z3956⟩,⟨(R (R Z1234 u96 96) u120 120),Z2185,Z3458,Z4106⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1497 u95 95) u125 125),(R (R u48 Z2458 48) u64 64),Z3745⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨Z1064,(R u48 Z2016 48),(R (R Z3093 u59 59) u64 64),Z4017⟩,⟨(R (R Z1286 u73 73) u81 81),(R u48 Z2228 48),Z3538,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4159,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1364 u31 31) u59 59),(R Z2275 u112 112),Z3602⟩,⟨Z617,Z1545,(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨Z924,(R Z1877 u5 5),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3917⟩,⟨Z1130,Z2093,(R u128 Z3219 128),Z4044⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u32 Z1406 32),(R u48 Z2331 48),Z3644⟩,⟨Z671,(R u34 Z1719 34),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨Z970,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3939⟩,⟨(R u56 Z1189 56),(R u98 Z2148 98),Z3335,Z4079⟩⟩,⟨⟨Z404,Z1453,(R Z2381 u112 112),Z3706⟩,⟨(R (R u79 Z772 79) u111 111),Z1766,Z2707,Z3862⟩,⟨Z1027,(R Z1983 u55 55),Z2995,Z3981⟩,⟨Z1242,(R Z2196 u59 59),Z3493,Z4111⟩⟩,⟨⟨Z532,(R u32 Z1501 32),Z2499,Z3759⟩,⟨Z814,(R u34 Z1811 34),(R u56 Z2755 56),Z3895⟩,⟨Z1076,(R u56 Z2021 56),(R u128 Z3110 128),Z4023⟩,⟨(R u18 Z1299 18),(R u48 Z2235 48),Z3543,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4166,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1370,(R Z2297 u61 61),Z3616⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1617 32),Z2610,Z3803⟩,⟨Z936,Z1886,Z2920,Z3923⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3291 127) 128),Z4049⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1413 32),(R u48 Z2342 48),Z3665⟩,⟨Z695,(R u98 Z1736 98),(R u56 Z2654 56),Z3835⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2965,Z3945⟩,⟨(R u32 Z1196 32),(R u98 Z2157 98),Z3382,Z4088⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3721⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1777,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R Z1046 u5 5),(R (R Z2005 u111 111) u119 119),Z3016,Z3993⟩,⟨Z1254,Z2211,Z3505,Z4116⟩⟩,⟨⟨Z548,Z1507,Z2525,Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R u56 Z2767 56),Z3901⟩,⟨(R u18 Z1087 18),Z2041,Z3194,Z4028⟩,⟨(R u82 Z1316 82),(R u48 Z2242 48),Z3575,Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
