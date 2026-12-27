import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2569440 : Store4 := (node (node (node (node (node (lf 90119) (lf 12282388631) (lf 136904835915945) (lf 3416479)) (node (lf 3422740499) (lf 125358554317000) (lf 1085498367919390896) (lf 16241279006)) (node (lf 1368227) (lf 132505178579089) (lf 1056889) (lf 16241279043)) (node (lf 1360112928808026126) (lf 6241820701) (lf 3244363) (lf 1360112928808026126))) (node (node (lf 13355786375) (lf 2039977) (lf 130307900137643) (lf 126453501706256)) (node (lf 30238650343447) (lf 14027399367) (lf 68727597867123) (lf 15704342563)) (node (lf 30239724199943) (lf 1089988771796639890) (lf 3457297) (lf 16242221170)) (node (lf 97318524493969) (lf 1859683) (lf 3342685) (lf 97318524493969))) (node (node (lf 2885902347) (lf 102816351084699) (lf 68727060930637) (lf 126454038577176)) (node (lf 1253401) (lf 6241787981) (lf 139104664330421) (lf 126455514972206)) (node (lf 15637749927) (lf 122060220809414) (lf 3195179) (lf 138554572243056)) (node (lf 63225878470707) (lf 1941733) (lf 3178857) (lf 63225878470707))) (node (node (lf 25840603750411) (lf 16980091061) (lf 16040943791) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 183623811153990) (lf 14020102025498287898684) (lf 138550679928886)) (node (lf 129205167022219) (lf 12691900401952093700120) (lf 3522871) (lf 129205167022219)) (node (lf 4094074931) (lf 1071983720075411622) (lf 3391859) (lf 4094074931)))) (node (node (node (lf 1335431) (lf 12282405017) (lf 9150666052578913616040) (lf 3408255)) (node (lf 5570453523) (lf 6912925767) (lf 1666395641519816786) (lf 11678277678)) (node (lf 434221) (lf 63227757764691) (lf 3195139) (lf 126458199326806)) (node (lf 1071953480082866342) (lf 12839492372788570325020) (lf 3457359) (lf 1071953480082866342))) (node (node (lf 11208417415) (lf 1531963) (lf 1071986469458690250) (lf 136349106503696)) (node (lf 47830836371475) (lf 1663051) (lf 68727329415221) (lf 16241279011)) (node (lf 96218610196615) (lf 761941) (lf 3490077) (lf 16913309820)) (node (lf 132503030849681) (lf 106994141370980030466244642) (lf 3490145) (lf 132503030849681))) (node (node (lf 10403045515) (lf 102816283967642) (lf 110016824881924623227781164) (lf 136349643374616)) (node (lf 32437673631771) (lf 14027432139) (lf 9298276040562678857908) (lf 136351119769646)) (node (lf 1400875) (lf 122060220711062) (lf 3440943) (lf 1400875)) (node (lf 92487031301390908245950482) (lf 1612345848116297798) (lf 3457387) (lf 92487031301390908245950482))) (node (node (lf 2080497671) (lf 12617908384) (lf 62129722695729) (lf 286750)) (node (lf 157232243359758) (lf 183623408467982) (lf 139104127525053) (lf 15369453626)) (node (lf 3288703019) (lf 14832722075) (lf 3506491) (lf 3288703019)) (node (lf 12685058227) (lf 62129454243881) (lf 3178869) (lf 12685058227)))) (node (node (node (lf 89070240874630) (lf 2039991) (lf 1630362445917470794) (lf 3539327)) (node (lf 14161207443) (lf 127008023044231) (lf 134706483716275) (lf 12483584058)) (node (lf 1482921) (lf 12470512450370236071954) (lf 3326211) (lf 136353804124246)) (node (lf 1450033) (lf 14832738461) (lf 3277139) (lf 1450033))) (node (node (lf 92918464454791) (lf 32439015923739) (lf 1071985919098699946) (lf 10939990040)) (node (lf 47832447049751) (lf 15772262603) (lf 139104933028083) (lf 16912449571)) (node (lf 6715398561535624495238) (lf 16443416787) (lf 3473695) (lf 136354877866086)) (node (lf 16174686353) (lf 1089999767986790562) (lf 3309923) (lf 16174686353))) (node (node (lf 13624369291) (lf 33539064438813) (lf 139104396091597) (lf 10940022812)) (node (lf 10404224881745549475850) (lf 14832771277) (lf 16712114409) (lf 117659958689846)) (node (lf 32438747488267) (lf 991319) (lf 3178801) (lf 32438747488267)) (node (lf 102816619585683) (lf 128108608643271) (lf 3244397) (lf 102816619585683))) (node (node (lf 1187857) (lf 811075) (lf 13577380161132188794928) (lf 12482723870)) (node (lf 10805813401) (lf 663625) (lf 139104060407996) (lf 133053390143546)) (node (lf 7315267629) (lf 122060556353738) (lf 3178821) (lf 7315267629)) (node (lf 2007221) (lf 66528037642281) (lf 3375481) (lf 2007221)))) (node (node (node (lf 4764852231) (lf 1482905) (lf 131407546245347) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 598087) (lf 134156727763122) (lf 1876003)) (node (lf 1368103) (lf 16309215443) (lf 3514795) (lf 15705350250)) (node (lf 62125695688721) (lf 1135028616360984732) (lf 3473751) (lf 62125695688721))) (node (node (lf 5033271307) (lf 1414162721943142426) (lf 62129722712109) (lf 10201096216)) (node (lf 118207768879239) (lf 1679437) (lf 139104664576181) (lf 11677491246)) (node (lf 7046766631) (lf 5839052823) (lf 3227941) (lf 136355146301546)) (node (lf 63225610018867) (lf 893029) (lf 3424615) (lf 63225610018867))) (node (node (lf 17043571204103) (lf 12685107357) (lf 16175194347) (lf 10469531676)) (node (lf 12550627475) (lf 5436432455) (lf 68726792364093) (lf 128655075131446)) (node (lf 90067113590792198824411146) (lf 696345) (lf 3408183) (lf 90067113590792198824411146)) (node (lf 8929061901273753084066) (lf 1071984270166999206) (lf 3375473) (lf 8929061901273753084066))) (node (node (lf 7674638256168252850312) (lf 1876169) (lf 132507057856721) (lf 1875998)) (node (lf 319523) (lf 7583965201) (lf 8658067577) (lf 1876035)) (node (lf 25841409253391) (lf 120960373571738) (lf 3342661) (lf 25841409253391)) (node (lf 170427993702438) (lf 136905372803303) (lf 3187075) (lf 170427993702438))))) (node (node (node (node (lf 9518817198302440800262) (lf 12282290327) (lf 136905372803273) (lf 3539325)) (node (lf 5570224147) (lf 1630279) (lf 1085498367650955440) (lf 16643981342)) (node (lf 1400995) (lf 132505178546321) (lf 1056881) (lf 16643981379)) (node (lf 131403519221931) (lf 8389369933) (lf 3342667) (lf 131403519221931))) (node (node (lf 10134610055) (lf 2039961) (lf 131407411962059) (lf 128652524994576)) (node (lf 47830836387863) (lf 15638012103) (lf 66528306159701) (lf 15704809578)) (node (lf 56628540203047) (lf 696403) (lf 3211543) (lf 16643981413)) (node (lf 132503030849705) (lf 63229100089443) (lf 3318163) (lf 132503030849705))) (node (node (lf 5033385995) (lf 103366643826858) (lf 68727060930605) (lf 128653061865496)) (node (lf 1269787) (lf 7315529805) (lf 9298276040563618513076) (lf 128654538260526)) (node (lf 1450153) (lf 999917328870719638) (lf 3309867) (lf 136355683172466)) (node (lf 63225610002451) (lf 2007269) (lf 3309929) (lf 63225610002451))) (node (node (lf 2080497675) (lf 16980091037) (lf 16040911023) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 1504246260973486094) (lf 139104664527069) (lf 12482797626)) (node (lf 837765199679471754) (lf 14967087315) (lf 3359035) (lf 837765199679471754)) (node (lf 7852171315) (lf 1908841) (lf 3424627) (lf 7852171315)))) (node (node (node (lf 1204363) (lf 16711606453) (lf 1925227) (lf 3441023)) (node (lf 12013707411) (lf 6912794631) (lf 1666395641519816754) (lf 12214255651)) (node (lf 10773348927599370633250) (lf 63227623530515) (lf 3227907) (lf 128657222615126)) (node (lf 1071953480082866318) (lf 16980353237) (lf 3490127) (lf 1071953480082866318))) (node (node (lf 13355901063) (lf 33539064487979) (lf 1071986469458690218) (lf 138548129792016)) (node (lf 47832446984211) (lf 7181279307) (lf 68727597867061) (lf 16241680498)) (node (lf 127005338443943) (lf 958549) (lf 3359007) (lf 128658296356966)) (node (lf 11879653521) (lf 133606435250403) (lf 3514795) (lf 11879653521))) (node (node (lf 11476787339) (lf 1548349) (lf 139104396091627) (lf 138548666662936)) (node (lf 32437539397643) (lf 14832738507) (lf 2039929) (lf 138550143057966)) (node (lf 32438747504683) (lf 999917328870719638) (lf 3457327) (lf 32438747504683)) (node (lf 100617462112403) (lf 1612345848116297766) (lf 3506539) (lf 100617462112403))) (node (node (lf 3154370575) (lf 581699) (lf 62129454063665) (lf 1335326)) (node (lf 157232243326990) (lf 1712209) (lf 139104597410012) (lf 126456320278586)) (node (lf 4094009387) (lf 14967005387) (lf 3522875) (lf 4094009387)) (node (lf 12148170901) (lf 66527500755017) (lf 3309941) (lf 12148170901)))) (node (node (node (lf 1105927) (lf 12282306713) (lf 1630362445917470762) (lf 9663922192)) (node (lf 12013756563) (lf 117661167575174) (lf 134706483585203) (lf 1335363)) (node (lf 1876137) (lf 14430150867) (lf 3350935) (lf 138552827412566)) (node (lf 26941189365777) (lf 16980353181) (lf 3293523) (lf 26941189365777))) (node (node (lf 110511187435657) (lf 1414163272303001642) (lf 1941613) (lf 95667712540696)) (node (lf 84023517438318590189256710) (lf 13758980235) (lf 136905641320661) (lf 16912769148)) (node (lf 8486322021408760414342) (lf 16443482325) (lf 3490079) (lf 138553901154406)) (node (lf 1080961229026295952) (lf 1876069) (lf 3342691) (lf 1080961229026295952))) (node (node (lf 13624500363) (lf 68723570860077) (lf 1080994218402152652) (lf 95667980976156)) (node (lf 10537361555) (lf 15906513101) (lf 16712106216) (lf 12214640694)) (node (lf 58827831894059) (lf 712729) (lf 3244337) (lf 58827831894059)) (node (lf 133603213631667) (lf 127008828350631) (lf 3309933) (lf 133603213631667))) (node (node (lf 10035389073414974177288) (lf 11953940565911115726914) (lf 13577380161131920359472) (lf 548894)) (node (lf 10805813393) (lf 7583965257) (lf 3129472) (lf 136351925076026)) (node (lf 7315365933) (lf 999920077649821850) (lf 3195205) (lf 7315365933)) (node (lf 16443220149) (lf 108807456308923179341512744) (lf 3408249) (lf 16443220149)))) (node (node (node (lf 4764917767) (lf 2039989) (lf 131407546245323) (lf 102264245534736)) (node (lf 86321931657363) (lf 7047028807) (lf 1099011914909499570) (lf 1335397)) (node (lf 30239724216359) (lf 14430134419) (lf 3547567) (lf 16107044965)) (node (lf 11215841098488869093392) (lf 1827031) (lf 3490135) (lf 11215841098488869093392))) (node (node (lf 1812062219) (lf 103916399648939) (lf 68726792478797) (lf 117657945423896)) (node (lf 118209782161559) (lf 5436448843) (lf 139104933028053) (lf 117659421818926)) (node (lf 7046832169) (lf 47834326425623) (lf 3309861) (lf 138554169589866)) (node (lf 63225878454323) (lf 958565) (lf 3457383) (lf 63225878454323))) (node (node (lf 25840603766799) (lf 16980091067) (lf 16175194343) (lf 117658213859356)) (node (lf 12550627467) (lf 5436432399) (lf 14020102025498824900700) (lf 131953610063926)) (node (lf 90068884532266470469812234) (lf 991305) (lf 3424567) (lf 90068884532266470469812234)) (node (lf 8929043885775664726162) (lf 8781695141208057757862) (lf 3408241) (lf 8929043885775664726162))) (node (node (lf 1204243) (lf 1745101) (lf 132507057856689) (lf 15435874334)) (node (lf 352291) (lf 5436448785) (lf 8658067569) (lf 15435874371)) (node (lf 1360113478899417126) (lf 122059885199514) (lf 3211591) (lf 1360113478899417126)) (node (lf 170427993702422) (lf 132506789404873) (lf 3219847) (lf 170427993702422))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 136905372803241) (lf 3359103)) (node (lf 3422773267) (lf 5839069255) (lf 1085497268139327664) (lf 16912449566)) (node (lf 1466531) (lf 114912656949392) (lf 3162371) (lf 14362124374)) (node (lf 131403384971407) (lf 6241755165) (lf 3359055) (lf 131403384971407))) (node (node (lf 11208351879) (lf 16711491737) (lf 131407411765419) (lf 131951059927056)) (node (lf 47832447000599) (lf 13490512009) (lf 66528306159669) (lf 16107044899)) (node (lf 56628003266567) (lf 6241820755) (lf 3293463) (lf 16644874360)) (node (lf 11879702673) (lf 106993846205060452603936802) (lf 3375457) (lf 11879702673))) (node (node (lf 5033517067) (lf 103366643826842) (lf 110016382146554406048989228) (lf 131951596797976)) (node (lf 17044376608787) (lf 5436448781) (lf 9150688575524852891828) (lf 131953073193006)) (node (lf 15637815465) (lf 122060220809366) (lf 3326251) (lf 138554706460786)) (node (lf 63225878437907) (lf 1892455) (lf 3342697) (lf 63225878437907))) (node (node (lf 3154239499) (lf 1548465) (lf 1080995317913796782) (lf 136349911810076)) (node (lf 17044242358287) (lf 183623811153934) (lf 139104664527037) (lf 117660227125306)) (node (lf 1053937981793255562) (lf 14832787659) (lf 3391803) (lf 1053937981793255562)) (node (lf 7852236853) (lf 66528037642343) (lf 3473779) (lf 7852236853)))) (node (node (node (lf 1335435) (lf 1499305) (lf 59930565173323) (lf 3473791)) (node (lf 10403111059) (lf 98531217821732469624815622) (lf 1666395641519685682) (lf 12215148598)) (node (lf 1384611) (lf 63227757748243) (lf 3260675) (lf 131955757547606)) (node (lf 1071953480082833550) (lf 14832803997) (lf 3539279) (lf 1071953480082833550))) (node (node (lf 13356032135) (lf 33539064487963) (lf 1071986469458493610) (lf 10200793112)) (node (lf 30238650327047) (lf 7181262859) (lf 112434676543674628493180980) (lf 16643981347)) (node (lf 127005875314855) (lf 7852433429) (lf 3408159) (lf 131956831289446)) (node (lf 16174686377) (lf 1053968771944571042) (lf 3539297) (lf 16174686377))) (node (node (lf 13624270987) (lf 33539064504349) (lf 132507057873101) (lf 10469228572)) (node (lf 32437673615379) (lf 15906480331) (lf 8121131113) (lf 102266795671606)) (node (lf 58827026571307) (lf 712789) (lf 3506479) (lf 58827026571307)) (node (lf 102816485367955) (lf 1612345848116068390) (lf 3539307) (lf 102816485367955))) (node (node (lf 96216999387275) (lf 614467) (lf 13577380161132188991568) (lf 11677319198)) (node (lf 1288046537603203086) (lf 663629) (lf 139104597409980) (lf 128655343566906)) (node (lf 7315234859) (lf 14967005339) (lf 3350935) (lf 7315234859)) (node (lf 16443154611) (lf 66527500754985) (lf 3342709) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 16711606441) (lf 1630362445917274154) (lf 10939924496)) (node (lf 14161240211) (lf 126457260597382) (lf 134156727894226) (lf 14362001443)) (node (lf 1876149) (lf 133605092925651) (lf 3449251) (lf 15435874405)) (node (lf 62125695688749) (lf 139103053717661) (lf 3342675) (lf 62125695688749))) (node (node (lf 1138699) (lf 1414163272303001626) (lf 68727060930667) (lf 100065759117336)) (node (lf 84023517546404981246148614) (lf 15772246155) (lf 136905641320629) (lf 100067235512366)) (node (lf 1384489) (lf 1761367) (lf 3522847) (lf 131957099724906)) (node (lf 1466419) (lf 827491) (lf 3359079) (lf 1466419))) (node (node (lf 9887797121271134789642) (lf 68723570860061) (lf 1135037413930598604) (lf 100066027552796)) (node (lf 10537361547) (lf 15906611405) (lf 2072701) (lf 15369420854)) (node (lf 58827026554891) (lf 8120885273) (lf 3277107) (lf 58827026554891)) (node (lf 133603213598867) (lf 131407143297191) (lf 3342701) (lf 133603213598867))) (node (node (lf 114910844559501) (lf 1679561) (lf 132507192107241) (lf 14362001438)) (node (lf 10805780625) (lf 925777) (lf 1958111) (lf 138550948364346)) (node (lf 1433647) (lf 122060556353690) (lf 3227973) (lf 1433647)) (node (lf 1499191) (lf 108807751456828358694338600) (lf 3424633) (lf 1499191)))) (node (node (node (lf 4765048839) (lf 16711590041) (lf 131407546245291) (lf 9664225296)) (node (lf 1237015) (lf 663625) (lf 133605831098546) (lf 15435874339)) (node (lf 56628003282983) (lf 133605092909203) (lf 3383707) (lf 16108003440)) (node (lf 11216124826914660876304) (lf 761937) (lf 3539287) (lf 11216124826914660876304))) (node (node (lf 2885804043) (lf 103916399648923) (lf 68726792478765) (lf 10201374744)) (node (lf 118209782145159) (lf 6241755211) (lf 139104933028021) (lf 11677769774)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3326245) (lf 133057014022256)) (node (lf 63225475784723) (lf 1876195) (lf 3506535) (lf 63225475784723))) (node (node (lf 2080514063) (lf 139100906021045) (lf 16175194287) (lf 10469810204)) (node (lf 10478164998020038606868) (lf 5436399631) (lf 14020102025498824900668) (lf 133053121708086)) (node (lf 102816082649227) (lf 598041) (lf 3473719) (lf 102816082649227)) (node (lf 8929061900174174208146) (lf 1044962122311188646) (lf 3457393) (lf 8929061900174174208146))) (node (node (lf 1543675923) (lf 1876173) (lf 1085498367919587536) (lf 15704342558)) (node (lf 417827) (lf 7583965257) (lf 1056893) (lf 15704342595)) (node (lf 1360113478899417102) (lf 1810525) (lf 3293511) (lf 1360113478899417102)) (node (lf 170427993604118) (lf 132506789404841) (lf 3375485) (lf 170427993604118))))) (node (node (node (node (lf 1204359) (lf 1499317) (lf 8855486620552901755048) (lf 3383707)) (node (lf 5570256915) (lf 6912811079) (lf 1990771) (lf 11677319203)) (node (lf 1859747) (lf 1728595) (lf 3187075) (lf 15369683030)) (node (lf 792729753094504590) (lf 8389369885) (lf 3440975) (lf 792729753094504590))) (node (node (lf 13355835527) (lf 1116992775226982552) (lf 129207851638955) (lf 133050571571216)) (node (lf 30238650327059) (lf 15638077641) (lf 68727329415253) (lf 16107462768)) (node (lf 56628540137479) (lf 7852433491) (lf 3244315) (lf 16912449637)) (node (lf 16174686383) (lf 106994141352965631956762658) (lf 3408225) (lf 16174686383))) (node (node (lf 13624254603) (lf 103366643761306) (lf 110016824868412175078228012) (lf 133051108442136)) (node (lf 17044376608779) (lf 7315628109) (lf 9298262528114529304756) (lf 133052584837166)) (node (lf 1908905) (lf 118211594469526) (lf 3408175) (lf 138555109113976)) (node (lf 92484965266054652776169490) (lf 57731273482311) (lf 3391851) (lf 92484965266054652776169490))) (node (node (lf 25840603750407) (lf 1548449) (lf 1974385) (lf 138548935098396)) (node (lf 157232243359766) (lf 183623811121166) (lf 139104664395965) (lf 12483076154)) (node (lf 1053944578863022218) (lf 14832787611) (lf 3473723) (lf 1053944578863022218)) (node (lf 1482931) (lf 62129454243913) (lf 3539315) (lf 1482931)))) (node (node (node (lf 1335443) (lf 1499289) (lf 58830516477995) (lf 3506559)) (node (lf 12013723795) (lf 127008023060679) (lf 1666395090623021106) (lf 12482723875)) (node (lf 1482915) (lf 12470386349580669698066) (lf 3293443) (lf 133055269191766)) (node (lf 1071952929991475342) (lf 16980353229) (lf 3162451) (lf 1071952929991475342))) (node (node (lf 22541666230281) (lf 33539064422427) (lf 1062978719843958954) (lf 10200834072)) (node (lf 47830836371463) (lf 12175328511995280900106) (lf 112434676557187076642734132) (lf 16644333688)) (node (lf 127004935774343) (lf 14832804051) (lf 3440927) (lf 133056342933606)) (node (lf 132503030800529) (lf 1089997568963535010) (lf 3162467) (lf 132503030800529))) (node (node (lf 11476885643) (lf 68723570860085) (lf 139104127639757) (lf 10469269532)) (node (lf 32437673615371) (lf 13758980237) (lf 1693423836756607080) (lf 12214362166)) (node (lf 58827831877675) (lf 712777) (lf 3522863) (lf 58827831877675)) (node (lf 133603213615283) (lf 1612345298024710182) (lf 3178861) (lf 133603213615283))) (node (node (lf 96216999387271) (lf 680003) (lf 13577380161132188991536) (lf 12214255646)) (node (lf 88521223381137) (lf 7583965261) (lf 139104597278908) (lf 131953878499386)) (node (lf 4094042157) (lf 14966939803) (lf 3547567) (lf 4094042157)) (node (lf 1548469) (lf 66528037642313) (lf 3252619) (lf 1548469)))) (node (node (node (lf 2617368583) (lf 16711606425) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 14161436819) (lf 1646665) (lf 134156727894194) (lf 14362632278)) (node (lf 125356406538402) (lf 16309199059) (lf 3482023) (lf 15436914790)) (node (lf 62125695688745) (lf 139103053652125) (lf 3424599) (lf 62125695688745))) (node (node (lf 1006739467) (lf 1414163272302936090) (lf 62129722712141) (lf 102264782405656)) (node (lf 118207768879251) (lf 128656552321162) (lf 139104664576213) (lf 102266258800686)) (node (lf 3288670247) (lf 5839151175) (lf 3178789) (lf 133056611369066)) (node (lf 32439284441139) (lf 860261) (lf 3408231) (lf 32439284441139))) (node (node (lf 1171471) (lf 12685107381) (lf 1135039063399366860) (lf 102265050841116)) (node (lf 12550643867) (lf 14832738445) (lf 68727329366109) (lf 126456051843126)) (node (lf 58827831861259) (lf 991317) (lf 3309875) (lf 58827831861259)) (node (lf 6863008549520194945170) (lf 1071984270166999238) (lf 3285391) (lf 6863008549520194945170))) (node (node (lf 7674638247921714299016) (lf 1745097) (lf 132507192107185) (lf 827422)) (node (lf 88521156264080) (lf 663569) (lf 1949918) (lf 14362001475)) (node (lf 26941189349415) (lf 122060556288154) (lf 3293509) (lf 26941189349415)) (node (lf 30239992635415) (lf 108807751488355205353373736) (lf 3449251) (lf 30239992635415)))) (node (node (node (lf 10134560903) (lf 1384601) (lf 130307900334251) (lf 117657408552976)) (node (lf 17044108140563) (lf 860233) (lf 2007157) (lf 15436374118)) (node (lf 56628540153895) (lf 16309182611) (lf 3326221) (lf 16241279077)) (node (lf 11879702697) (lf 193522637176912) (lf 3211609) (lf 11879702697))) (node (node (lf 5033287691) (lf 103916399583387) (lf 59930564993069) (lf 15369175064)) (node (lf 819738705199775878) (lf 7315497035) (lf 136905641074869) (lf 15369355310)) (node (lf 1384615) (lf 118211661586583) (lf 3162411) (lf 136355548954736)) (node (lf 32439284424723) (lf 1908965) (lf 3539303) (lf 32439284424723))) (node (node (lf 3154255887) (lf 12685058205) (lf 16040943847) (lf 15369207836)) (node (lf 10478164998020038606860) (lf 5033746447) (lf 14020102025498824769596) (lf 136351656640566)) (node (lf 129205167055019) (lf 991257) (lf 3506487) (lf 129205167055019)) (node (lf 1482805) (lf 1071984270166769830) (lf 3482023) (lf 1482805))) (node (node (lf 1812127763) (lf 1876181) (lf 1085498367919587504) (lf 16107044894)) (node (lf 811043) (lf 5436416017) (lf 8658034801) (lf 16107044931)) (node (lf 1360113478899384334) (lf 8389369941) (lf 3162443) (lf 1360113478899384334)) (node (lf 1396146124410372118) (lf 136904835915977) (lf 3391869) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a3a4c3190681 0x1d2e236847302e2 0x1d2a3a6c2f505c1 0x181c295474b8772) (w 0x1d3e2fb85488a57 0x1d4639f835f0c89 0xf5a2fac5f70be9 0x14ac2d247538756)) (q (w 0x13ca3abc0eb0eab 0x181228ec51d0c0a 0x1d6627985a50c0e 0x16ea2b1c6070ac5) (w 0x1d6e1e785bb8a2e 0x17623aec5f1099d 0x1d86302875f8c0e 0x17423b1c51b0a69))) (q (q (w 0x9cc22385750bde 0x1d960af818e888f 0x13ca3b3c12302f5 0x146c30847698c1e) (w 0x14c229ac53509e6 0xd223b5c54b0bbe 0x54c0be476d8172 0x4140ea80108edf)) (q (w 0x1dce0f884c88ee3 0x13e4255824f09b9 0x16d63af85b48eeb 0x75a3afc0a101d5) (w 0x112c23e477783ce 0x1dee25884988ef3 0x45a3bec44b0851 0x1a5c008477f8432)))) (q (q (q (w 0x16a62d585a88f03 0x162a3c1c5df0b11 0x1e162a6858b8b56 0xe7a3c3c5150ab5) (w 0x18042b247558eaa 0x1a4634880108f13 0x14f413985130af1 0x1e3630584f28f17)) (q (w 0x152a3bfc21f0efd 0x14642af478f8a2e 0x1e4629981fd0abf 0x1e4e1e083c309d5) (w 0x14bc2cbc5f70b2d 0x1e5e3c3852e8f2b 0x157e299855f03fd 0x18323ccc68d0021))) (q (q (w 0x152e279854b0bbe 0x146c2a7479b82fe 0xe3e1c782808a9f 0x1b7a3cec3510d05) (w 0x17fa3cfc6d106a2 0x146429947a18c02 0x95c0cf81168a33 0x1b9438386970d76)) (q (w 0x1ca4359877e8f47 0x1a343bf47a584b6 0x1a5c08b468d8daa 0x15c413946978e0e) (w 0x40c08282428f4f 0xf041e184ec8f53 0x1dfe3d4877f0f57 0x1ace39486b3022d))))) (q (q (q (q (w 0x1ea610c821f0efe 0x144e08585130a79 0x14f61de83c3092d 0xd123d6c25b0489) (w 0x12c424b47af8636 0x1ece1d5842a8f63 0x16942c2c6070b09 0x1ede2dc83cc8f6b)) (q (w 0x14c23dcc4b109a5 0x14543db47bb8f06 0x1c341fc87088a2b 0x1ef628086828f6f) (w 0x156a3dfc5010dbd 0x1a24008455b8e9e 0x1f061d1867c8e9f 0x12523e1c5010e61))) (q (q (w 0x62a3e2c3bd0786 0x32433047c782ba 0x183a3e4c6eb0cf6 0x3aa299c5330b56) (w 0x140439f460f8a6a 0x145c2ee47cb8a06 0x1aec1a886c88a2f 0x178e2fb85e28bbb)) (q (w 0x90a3e6c43308fd 0xf0422a47cf836a 0x79c0f782448fa3 0x17ce3d085f28fa7) (w 0x14122adc55b0301 0xc29b87d58bf2 0x5340aa87d78216 0x1f6e1f184ce8fb3)))) (q (q (q (w 0x17823eec4a10d05 0x54c0c045e18c02 0x1f763ee86848fbf 0x141628385050005) (w 0x1232283c7a10bb5 0x18042a345db8942 0xe622b2c5650fc3 0x54c36447e3865e)) (q (w 0x146c2b547e58de6 0x15ae09183ce8a37 0xebe08383bd075d 0x10aa3f3c38709b5) (w 0x127c27547e98896 0x1fb622584ea8fd7 0xdea1c7c38b071d 0xd0a3f7c0d90636))) (q (q (w 0x10cc3f547f1816e 0xd9c12347eb8912 0x1fce06c837486cf 0x13aa2e4c5df0b91) (w 0x8d23fac4f103e6 0x18042e347f78382 0x6323fdc5590ff3 0x10cc27847fd8342)) (q (w 0x200628d82328fff 0xf6a401c3fb08f9 0x1f842e343db8232 0x1f8609181f88b8f) (w 0x163a402c33309e1 0x201e2b8858f8bf2 0x1382404c5f90afd 0xc641bd480b886a)))))) (q (q (q (q (q (w 0x16e62fb85b8901b 0x131a2fbc051056d 0x1042407c4d303e2 0x127c26947eb8fd6) (w 0x101a409c3e31023 0x5f2203c4d3028e 0x18c400848158f1e 0x205e0f782688c63)) (q (w 0x9cc00187d50ae1 0x118c23083ac8fab 0x6dc0df87d69033 0x139c0f984c89037) (w 0x4360868010903b 0x42a0e9c1d30491 0xef41d6478b8f16 0x207e18c8344875b))) (q (q (w 0xdd4410c3330929 0x51c2694823862e 0x1ad402d8618904b 0xb4416b8076904f) (w 0x1ece22f87b285af 0xb2e1bd82cb06e9 0xf7a414c0a301cd 0xdc2415c2a70542)) (q (w 0x3aa2fbc3750bee 0x1152416c1fb0f2e 0x6b423f445585aa 0x20c621a8410905f) (w 0x90a419c45508f9 0x39a41ac1ed03e6 0x14cc07448378192 0x20e6035853389e6)))) (q (q (q (w 0x11b241dc44f0851 0xb821f3c3e705fa 0x79c08b483d8f6a 0x1a242598499104a) (w 0xe6c2ee483f8d7e 0xbd4236483f907e 0x210e30484f29083 0x13cc2ff86010c11)) (q (w 0x9ca300c4db0bff 0x17f426e45798af2 0x2116175839e8c13 0xbd423685b50791) (w 0x16ac2cd45b587ca 0x211e0b087708b37 0x21260eb800b02c5 0x8e4425c51b0c21))) (q (q (w 0xa541a0423989e6 0x15862b78560909b 0x15be27981fb0c22 0xae1a0802b0689) (w 0xccc24a841909ed 0x13da20cc83f06e2 0x106641f84190836 0x213241fc24102c5)) (q (w 0x13c41f484d8056 0xf2241fc49d0862 0x13cc1f1860b0b72 0x1afc24884068c17) (w 0xd4c11286328923 0x126425a8117109f 0xe842da86c90922 0xe6c35d8289107e))))) (q (q (q (q (w 0x1a241b8837909ea 0x13ec16a82cd0866 0x1b0422786cb0d8a 0x1afc20c8281089a) (w 0x4b442388488923 0x10041eb83d9005a 0x10c40f681170992 0xeac22f8495093a)) (q (w 0xa04166844f0922 0x4b635f86890832 0x45a20cc2170c65 0x101c31984b5044a) (w 0x113435f868906a6 0x1aec35f83170502 0x39a227c12d0632 0x113c2ee44918162))) (q (q (w 0x13ca227c12d0632 0xf941e445b58ec2 0x20fe09f83d88ec3 0x106435a48478802) (w 0x15d62ba82728833 0x211c319821d022d 0x1a2418c86bb06a6 0x117c1d5812d0d7e)) (q (w 0x141c26d444f889e 0xb4149450788da 0x1772424c3d707b2 0x4b6227812d0632) (w 0x13aa227c3f909a5 0xe6c42648518962 0x181c2d2839e90a7 0xbd4302c4f30c0a)))) (q (q (q (w 0x21561d083c88c0f 0xb9c2bf803f055d 0x15c42c485f90e9a 0xd3430682730bbe) (w 0x1ae417a84f3069e 0x1b14281840b0d7a 0xa0415c86c10512 0x15c642986bb0d7e)) (q (w 0x13222bbc57704e5 0x15fe24a849d03da 0x111a429c84d0bb9 0x4e41fb444782e2) (w 0x18ca09cc3c9079e 0x215e1af8345016e 0x7a423e8405022d 0x214424c84ed05a2))) (q (q (w 0xe7a428c4590962 0x1743dac2e50f6a 0x216e30684f290b3 0x3a242ec60b08f9) (w 0x217e2c485df0a62 0x185c061805d05ce 0xbac168830106f2 0x19b414484fd10ba)) (q (w 0x1b2c27b839b0d76 0xe8435f868910a2 0x214622c82b10852 0x13da403c80704e5) (w 0x21862b8885d88b2 0x21841cd83510d75 0xa042b888510d92 0x15c6360812d0d7e))))))) (q (q (q (q (q (q (w 0xdea428c459080d 0x212c279486181b6 0x1afc42884f69097 0x45a428c5710966) (w 0x1b2c27681e9104a 0x126435f868909fa 0x2c40fd48638966 0xa2430584d290cb)) (q (w 0x2144431839b0d76 0x4b425984950742 0x214c2b8c5710d82 0x21461c584ea8c17) (w 0x1772429c84b0469 0x15c6305839b0ae2 0x1d32305c2590489 0x23c00848638512))) (q (q (w 0x17741cd83450056 0x125425980530d12 0xeac21487b3093a 0x1a262b8845f025a) (w 0x1afc34482b10501 0x15c41d5845f0852 0x1740744571825a 0x162414182e68d13)) (q (w 0x183404e85df0692 0xeb22c4c4f30c1e 0x4140ee43ad820e 0x4c6080813083bb) (w 0x131a262c3c30989 0x41c1d844c78786 0x76e08281da8763 0x59a0b1c10302c5)))) (q (q (q (w 0x40c0b241678206 0x4ce080813282cb 0x762261c3c30985 0x4140eb41d9820a) (w 0x18361e1877283af 0x114a264c3c30991 0xefc20444538782 0x115e1e084568813)) (q (w 0x20323b9c1050eed 0x41c40c47778736 0x2066199881c901b 0x12b21f9c3b707e5) (w 0x9ac14644ad8776 0xabe13682ae851b 0xfd20adc0fb02b5 0xedc1fb43f5876e))) (q (q (w 0xeee1dd84ae87ef 0x71a0e4c0fd0391 0xee422440fd81fa 0x11161dc8444838f) (w 0xc3a188c26f0621 0x3ec0ac430f84de 0xe9e07f83a682b3 0xea21d2c0ff0749)) (q (w 0x83c34643a981fe 0x12be3d287a88893 0xa346c0fb0fb1 0x1444001450f8a1e) (w 0x142628480028a23 0xa285c50b0005 0x14dc08540038a1a 0x14de29c810a8a1b))))) (q (q (q (q (w 0x9ca085c53b0215 0x184427942738ae6 0x14862ef852089e7 0x16ba294c5ab0a51) (w 0x17e429f45398bf2 0x14fe2fd85408a77 0x9ca284c5fb0a11 0x17bc28542738bf6)) (q (w 0x14de2f785368a17 0xa2a0c5ef0ae9 0x168c29240038bae 0x15ce2d1857c8a4b) (w 0x143a2bac5a30b25 0x168c2bb450f8b46 0x147e2b6851e8aef 0x14422a2c56d0a89))) (q (q (w 0x40400845118ada 0x43e08780108203 0x42083c1070021 0x41400841038206) (w 0x15b63498010820b 0x422bec69b0021 0x1a7c00845938cd6 0x16ae35580108b47)) (q (w 0x422d7c6a70021 0x1abc00845d78ca2 0x17be35180108bbf 0x45a008c6150021) (w 0x3408b40098012 0x3e0078116801b 0xe9208bc271074d 0x9c41d443a584e2)))) (q (q (q (w 0x45e1da8116874f 0xe9a1d2c3b50749 0xef41d843a7876a 0xec61de880c8753) (w 0x1dfa2fcc3c31031 0x8043b945fb84b6 0x185628e875c8c23 0x194600680090209)) (q (w 0x922335c04f02c9 0x1a4e005809502ca 0x208234dc5b508e1 0xcc424e469f865e) (w 0x116c27b46a3892e 0x1aae3e8847c8d4f 0x1b1441885c910b5 0x2a428846af8d86))) (q (q (w 0x16ca3aec0eb015e 0x16523bfc1170a22 0x243a747a98a22 0xb923ecc00d001e) (w 0x17417c880d90be 0x20761fc88329033 0x1a6a410c25b09e1 0x35c35b469b886a)) (q (w 0x1da428c80e69067 0x86c11087d890bf 0x1d413448678d7e 0x19b203ac25901c6) (w 0x2741a440e381ce 0x21ae012810090d3 0x170a436c49f0911 0x15dc2e9486f8aee)))))) (q (q (q (q (q (w 0x1d3a438c173088a 0x21ce1a2802b011a 0xdd404680510e9d 0x21d61a2802b06e2) (w 0x2e43a748778626 0x11043c547f18fe2 0x16d423648798886 0x21f621a846c90f7)) (q (w 0x106243fc0c306ed 0xaa41b844198922 0x220e11f81629103 0xd12442c3f91091) (w 0x127c28348878406 0x22260f984c48a0f 0x13c2445c19104d1 0xa32444c4eb1112))) (q (q (w 0x1afc3ec488d8af6 0x223e00c828c8fb3 0xa02448c0690fa9 0x17521cac395072e) (w 0x6bc3ec43978a26 0xb842bd888e9127 0xd6c1ce827305ca 0x225e21a84da912b)) (q (w 0x111209bc1370215 0x111626d84df02e6 0xa3c22d83fb07ad 0x226e05d81309133) (w 0x11f244ec1b104d1 0x11fa44fc2a30542 0xb82450c481054e 0x1db2447c2e5111e)))) (q (q (q (w 0x117c3a948a38522 0x22960d884828ea7 0x1252453c3ab0851 0x125a18ac4b7062a) (w 0xaf417048a98972 0x11642fb42c18582 0x224c18248ab89ea 0x1442456c47d08fe)) (q (w 0xb9c170803f002a 0xa0418b8570915f 0x6c430b48b18d7e 0x22d63ba81589167) (w 0x122c2448089061d 0xdd415a8872916f 0x10a2439c39b06e2 0x2222226c44d0562))) (q (q (w 0x22e61cd844b10ee 0xddc18d80d50e9d 0xaba45dc39b06e2 0x22f617382e1007e) (w 0x12123bcc4590ef1 0xa3c3b648bf8362 0xac415a82810e9e 0x22ea460c39b0d7e)) (q (w 0x1b0444a82a91146 0xe6c19a86b90d7a 0xdf41af863306ae 0x1db418d874e9147) (w 0x230e15a839b10e6 0xd2446180b91175 0xe8c36188bd0506 0x16041ce839b1146))))) (q (q (q (q (w 0xd5c35c86bd0a82 0xdf41af863306b6 0x22dc1c386530706 0x1e343b485e30b16) (w 0xe0c25087a70b1e 0xd6c19a86b90d7a 0x226414048a386ae 0x22e444483a908a2)) (q (w 0x414648c58d7e 0x15ec2c082af117a 0xd6c1398541112a 0x22ea000c39d06ae) (w 0xb0432982830eda 0xc6c4608001070a 0x1ae435e840b10e6 0x21dc1af8633066a))) (q (q (w 0x61be839b0d82 0x8e2071c09d01c5 0x22bc0e2848f081e 0x36c33686b710be) (w 0xd2414182910e9e 0xc1c18d80c301c6 0x2254154837106ee 0x1a1c35c86bd0af2)) (q (w 0xd6c1cd833506fa 0x13cc3b1839d06ae 0x1da42c5878d0bc6 0x6ec0ac41c58d82) (w 0x5a4246853f0216 0xfc42bd8573007a 0x223c20a8307099a 0x17dc236847105ca)))) (q (q (q (w 0x71415c82c7057a 0x231436280010d86 0x1a1c35e86c110ee 0xe741ad839b066a) (w 0x210c3fc878d0bc6 0x216c28b87690b16 0x121c36488a30d96 0x111a000c37d0bba)) (q (w 0x7162368473058e 0x220c1ba440f87ca 0x10a42158331056a 0x112c3f6888909e2) (w 0x102c20786c508b2 0xdf436486b90d7a 0x111e1e283af0d96 0x14fe1e482830691))) (q (q (w 0x122406184cd01c6 0x17dc154830706ee 0x222421984510822 0x121c1cd86c910ee) (w 0x10422b9c6c30746 0x15ca439c2c7057a 0x178c2dc84f30ec6 0x15ce42187f90f1a)) (q (w 0x11b42398439026d 0x13341e585730d8a 0x1e9c2c788b7094a 0x1b0c1d188730aee) (w 0x1fe428b8001088e 0x210c42d85b90bc6 0x121c45186cb0f1a 0xdf434386b90d7a)))))))) (q (q (q (q (q (q (q (w 0xd6c2ee839b066a 0x6364839d06ae 0x4de1cd831910e9 0x177409b80010d8d) (w 0x144c2e2400186fa 0x15ce15888b0888f 0xe6243ac39b0d4d 0xd02447c77701aa)) (q (w 0x194a44ac571051e 0xa04282838d018a 0xd41ba82cb00d2 0x1d3c33680c305d2) (w 0xd0401580e30506 0x1ae435f8857068a 0x13da071c39b0d0e 0x174c22248a38736))) (q (q (w 0xbb41cf44458aee 0x1ae435e840b088a 0x1284233835706b6 0x10ec40388b6888b) (w 0x136c22286c30746 0x1da42f187a10b52 0x21d4360878d1086 0x1ae435e86c70942)) (q (w 0x11161ab835106b6 0xad413a8277111d 0x38a2e9c3190ae2 0x2741cf80eb05b6) (w 0x1e9c336839b068a 0x1ae435e84db0876 0x13cc3b1835706b6 0x16a42c588430f42)))) (q (q (q (w 0xe6c1a0828f0ed2 0x12640da856e81c7 0x1a7c2bf443b893e 0x1b0c21d80e3075a) (w 0x2ec3a786b50ba6 0x215c1a2802b013a 0x13542228319026e 0x17741cd80010d7e)) (q (w 0x38e364835f0c66 0xd241ef813d1135 0xa3c1fd88a10eda 0xe6c35f88b9071e) (w 0x13c21efc44b08b2 0xd0a21dc3751106 0x10ec1c7889f0fe2 0x22221a1c39b0d7e))) (q (q (w 0xad41a1831306ca 0xf7c1d784290856 0x23121a1c4590896 0x1afc44c838f10ee) (w 0x2243d443df8736 0x49c244848b116e 0xf241e78035099a 0x2ec141874f0d6a)) (q (w 0x215c1a283410056 0xd5c1a886870d72 0x10ee1af86330736 0x1434155843f0821) (w 0xd428885050af2 0x1ad43a781c3023e 0xa2c1a480bb0172 0x12941e483cb0506))))) (q (q (q (q (w 0xc6c244848f099a 0x1ae435e843b060e 0xe6c1ab835b0d0e 0x1b041d1835f0c66) (w 0x16e42f187f907be 0x1b0c1d4878d1086 0x18cc2ee86c70686 0x38c36586c906be)) (q (w 0x1744598484806b 0xeb424a860f09c6 0xa8c336828f0ef2 0xd041c7809d0542) (w 0xd418c8137068a 0xe6c35f80e30d96 0x128444b40358bba 0x1d341c788808177))) (q (q (w 0xe6c1a08283051e 0x35606a877681c7 0xd41a1c6070d89 0x117c27b40018002) (w 0x4b413a8456806b 0xf62096c45f114e 0x91a13ac3e10546 0xa441a443df84b6)) (q (w 0x10fe0f481da8877 0x1f52222c249048e 0x17760748063070a 0x1d3a3aac75501cd) (w 0xc823b6c0b9016e 0x133a04ac377012a 0x25c34947f188d2 0x201e33582448d27)))) (q (q (q (w 0x11b23a9c7530d81 0xdda42bc2ef0882 0x6443e648818552 0xe441c682809107) (w 0x1f64201882e871b 0x12ec25e82b10502 0x112c22c87ed0852 0x20243d348898d7e)) (q (w 0xa2415e888f917a 0xca417a8863069e 0xe0c43783f4912f 0xe7c09d829f06fe) (w 0x145c2d4846d08e2 0x4c21fac85b0ed2 0xaa43f5402d805a 0x1fae1ba8377060e))) (q (q (w 0xb61ec802d07ad 0x1b1440ec45b1039 0x226635f82eb05ea 0x100c26984e3117d) (w 0xbd417b86c50c2e 0x41be839f05d6 0xcf2271c7690b52 0xe7a186c30d0152)) (q (w 0x216c3c1840b112e 0x226e17a87690b52 0x1e9c24681c30a09 0x2f41ac84d70d6a) (w 0xc1c18d874f073e 0x230c1a083490c66 0xa0c145828700c6 0x22f419b8488817b)))))) (q (q (q (q (q (w 0x1e9c29c8809074a 0xe7c1a6834f09ae 0x178c3c185a90882 0x1e3442d876907ea) (w 0x213c3ec433785ea 0x113c40784bf09af 0x213e35d86bf07f2 0x1af442783370d89)) (q (w 0x1b2c20584cb0d72 0xe6c35d8001078a 0x1b1219bc6c7006a 0x1ae435e889b10ba) (w 0xb9405e82e0909f 0x1ae435e82a9056a 0x8dc41940bd8d0e 0x30c1c384d90ca6))) (q (q (w 0xddc2178149073e 0x11b442b8433017a 0x1b2c35f880f07c6 0x210c3c4878d0bc6) (w 0x16a442d85170f06 0x1b1417a86c70ed2 0x1aec000887710ba 0x1b041d7866d109e)) (q (w 0x18c44840bd866e 0xa2418682e9069a 0xaba26cc2ed05e2 0x3a4021875d0b06) (w 0x1af417684d905b6 0x1aec20586870d72 0xe0c1cf48338736 0x1a42858581117a)))) (q (q (q (w 0x1ae441982e700c6 0xa24186840b0d0e 0x2f4186c39b0d76 0x165c3c185190b52) (w 0x1b043c6885b0ed2 0x1b2c33686c7066e 0x113c199880e817b 0xcde00086bf07f2)) (q (w 0x20ce13b8403101d 0x213e1be885d0685 0xcde1be83370685 0x1e0c28c85a90619) (w 0x1e3442d87690b2e 0x2f442783370d82 0x2f633686c70d96 0x11fc25e81430fb1))) (q (q (w 0x117c22587ed07f2 0x25604a8370861b 0x12f419bc2250fb1 0x18cc0e283e309a6) (w 0xe7c1948353069e 0x1aec26a86b90d7a 0x16a401a83438736 0x102c42d87690a2e)) (q (w 0x418686c505ea 0xd61cd8034861b 0xf8c1e3886d09a5 0xc1c1cf8359038a) (w 0xa1c46183410c66 0x1af415482e10506 0x71617a840b0d72 0x173c14f874b07cd))))) (q (q (q (q (w 0x22f42c088090a82 0xca41a482830582 0xbd4073839f013a 0x1aec0e283770186) (w 0x102c35c86bd1136 0x1e0c3c685e309aa 0x16a428c885b0a2e 0x444486c50ed2)) (q (w 0x216c28b840b0686 0x1b1417a87690b52 0x1b041d780011112 0x2f433686c7061a) (w 0xc36271838e838b 0x2f635f80bd038a 0xb4189839b110d 0x211c407884907b2))) (q (q (w 0x71622d83f91066 0x132c35c86bd07e9 0x34c1ba4343878a 0x22ec159874f0636) (w 0x10d41a143f58736 0x71436282f50687 0xea400086cb0d7e 0x1f4445644e38d86)) (q (w 0x9ec19884bf1156 0x1afc419880f09a6 0x2140318504897f 0x1e9c042c60f10be) (w 0x123c15c84a70e97 0xc1c140809d0912 0xe6c1a088770692 0xa2414582870d76)))) (q (q (q (w 0x12fc1f183c90506 0x1ae435e86bf1066 0xe8c36580010d0e 0x1b043c685e30b72) (w 0x12fe36186c709c6 0x56425481bb0915 0x1a1c35e85450a26 0xdfc25384da8a8b)) (q (w 0x5a41f485450af2 0xf9c209846d08e2 0xbd421a82ad0556 0x1ae435e86c50d5e) (w 0x14742fe85d90746 0x210c3fc878d0bc6 0x1b0425f85458d86 0x19b436386cb09c6))) (q (q (w 0x12f43ec44bf817a 0x116c227884709c7 0x162c26c82e0889f 0x106226cc2890b36) (w 0xaa41bc80c31052 0x127c244830709b2 0xa241e483e309a6 0x146434386b90d7a)) (q (w 0x122440983c88833 0xd141a483070506 0x1fac061885f013a 0x420c86bb0736) (w 0x1e342f185b90ed2 0x1b041d188430ff2 0x113e000844f0833 0x11b421984e309d5))))))) (q (q (q (q (q (q (w 0xbd4200c3e30802 0x134c0f8833689c7 0xd4c319800109c6 0x113c36285d90d76) (w 0x1b1c33683a9097e 0xcde05e86c30a3a 0xa409f82030261 0x1772101c34907ba)) (q (w 0x194c0e180c3053e 0xfd435a837708da 0xa0410282a9081a 0xa3c1ea833f0e9a) (w 0x6d410182830522 0x13dc24f8489091a 0x1a4183840109a6 0xe6c43b858901c6))) (q (q (w 0x1afc1cf8329066e 0x169434386b90d7a 0x162c28c851d0bb2 0xbd43c685e30ed2) (w 0xea425f844f0d8a 0x1b1c33680bd0d86 0x19b436384190002 0x38e25f80bd0d86)) (q (w 0x1b12102c26309e1 0x1afc44c81c50686 0x1b2c36183a90002 0x15dc2e18138838b) (w 0x1364155834f069a 0x1a1c35c86bd0512 0x27404241398746 0x1e9c141828b0692)))) (q (q (q (w 0xf8c15c82f10792 0x203c140839f094e 0xc1c1978489091e 0x1aec1cd8833109a) (w 0x16942dc85e30272 0x14743b4878d08ce 0x71436083a30a8a 0x1a1c35c86bd0d7e)) (q (w 0x1b0c36380010996 0x80a042c6cb06fa 0xc340424139851e 0x19b435f80bd01c6) (w 0x2f6158883a810b 0x90c123809303b5 0x71622f83ae81c7 0x1222101c2a90129))) (q (q (w 0xf32155c78d0bc6 0x131a158c4d307c6 0xbac24041f383e6 0xcde1518340861b) (w 0x8543ec433f8ae2 0xf56423802c8687 0xcfe18c839b067d 0x4b61ff85730259)) (q (w 0x39a1eec31f0939 0x10d428343f58142 0xfe41e886c5092a 0xf8c151884d1132) (w 0xd041be86cb0d86 0x1006168828087a3 0xe3a20cc28f103a 0x4dc18c839b066e))))) (q (q (q (q (w 0xbd443e43378d7e 0x12d40e78498889f 0x8042b786b4894f 0x12144498616897f) (w 0xf4226cc2eb05ee 0xe6c18c8137067e 0xd64093874a867f 0x7ec0fe82ed0cda)) (q (w 0x1b0435a839f0c66 0x22541a1876d052e 0x1ae435e85d30ae2 0x4dc3c687870d0e) (w 0xc641cd8345013a 0x169419f84d3096a 0xd0e00080850a3a 0xeb424e81b5097d))) (q (q (w 0x1b0c21a86c50832 0x127c25984db0686 0xd1404e833f09a6 0x4dc18c839b0682) (w 0x21436580010d7e 0x113219fc51d0bfa 0x1b04458828910aa 0xf8c1fc840308b2)) (q (w 0xa2409686c08687 0xd3c2a08581117a 0x1b1417a8857069a 0x1ae435e840b0686) (w 0x176404286cb0002 0x16e43b4858b0a3a 0xf8c19f86bb0f1a 0x125c0f387d887a3)))) (q (q (q (w 0xeb42688419810a 0x113c36283f9080a 0x41f183d10d86 0xf4628e85d90d96) (w 0x12ce14182890ea5 0x127c26d8441111d 0xbd41a6834f09a6 0x1b2c00086b90d7a)) (q (w 0x1da42c5851d0bfa 0x1aec1e884b30816 0x11f219fc085067e 0x127c26d8433108a) (w 0xcfc362845909a6 0x17f42d286cb0002 0x136a19fc3d10a3a 0x1b2c00084351022))) (q (q (w 0x1b0c1e8851d0bfa 0x13641cf433f867e 0x127c25a84db0866 0xf4419f86c509a6) (w 0x21428e85a50bfa 0x1b0219fc6cb0002 0x113c361812d112e 0x1b2c35c86bd08ce)) (q (w 0x1da42c5851d0bb2 0xcfc1be81370d76 0x4b61f180850002 0xeb420c84b50fb1) (w 0xfe43c685b90686 0xdf409b86bb080a 0x4b43628085067e 0x12d426b412d8002)))))) (q (q (q (q (q (w 0x4dc35d812d09a6 0x214000833f06fa 0xd4c1118632825b 0x12c426983370d76) (w 0x6000812d010a 0x21613b84bb080d 0x122424781e30775 0x4de10b83d4825b)) (q (w 0x122a19bc38d06ed 0x137a19fc4a90372 0x9843ec43438942 0xfb408f83ca87a3) (w 0xfb605880ea87ab 0x20ba203c1e903ad 0x754124441987fa 0x3f62aa80fc8953))) (q (q (w 0x4de27a83f9026d 0x7e2259c27b08a5 0x28441644bb8ac2 0x135e25c84ec897f) (w 0x8da26cc58b0b95 0x8841e844e38a36 0x219c36443d189de 0xc82000c0010a02)) (q (w 0x5240be4507812e 0x15560af82488a8b 0x13822b8c3ab0861 0x5240c5457384aa) (w 0xfbc1f888788b03 0x33406785108b13 0x91c0f482488b87 0x3c00687988b97)))) (q (q (q (w 0x35c12345d38daa 0x174e00485d28bbb 0xc3230bc15f048d 0x73c121430d8866) (w 0x174e36a85d28c67 0xf72329c1d50489 0x125a1eec7990ee2 0x622336c1cf096a)) (q (w 0x95c2e946878256 0x91c04982428d5f 0x1b0616483048d7b 0x1002361c08f0209) (w 0x10061bd8377065e 0x1272362c43d09b9 0x7b424e46c98632 0x1272365c319092a))) (q (q (w 0x1d2e18c86cb03ae 0x4c23a7c15d0889 0x5061eb83e10282 0xa022b2c5650465) (w 0x4743eb4753851e 0x1784246476d824a 0x203e2a7817a8fd7 0x1f5a408c1c103f1)) (q (w 0x16da1dac271076a 0x139c0f945b78ff2 0x139e2b2818083e7 0x1596012802707c1) (w 0xc822f9c5f309b9 0x93c1194321865e 0x10d426e432f836e 0x20761d1848a9027))))) (q (q (q (q (w 0x13b41b2823b085d 0x13a41b3436589d6 0x10c427a837686cf 0x106c1b584f689d7) (w 0x13bc11e84ea86d7 0xd8c277423d86ce 0x8f420e823b09ee 0x25c3b9836506d6)) (q (w 0x8ee2588497092a 0x8f621582cd0861 0xd8e02f806b0c25 0x11ca1b2c28905cd) (w 0x1ac307436785ea 0x19fc064866286d7 0x79c328441b8dde 0x25c26983bf104a))) (q (q (w 0x125220ec497092a 0xbd417244eb8632 0x20a628188408c27 0xa2443185150b0d) (w 0x161e40084f28a2b 0x5660ac850f0a85 0x1c8400680090b55 0x20ee0cf86509003)) (q (w 0x1ba400680090d21 0x61c23181328d23 0x4040c448418316 0x211600680090206) (w 0x22423c6790019 0x211c2c9484f8cf2 0x1244354847909e 0x1a42024c18b0312)))) (q (q (q (w 0x1af40244691801e 0x211600788448093 0x211a024c049048d 0x1312423c679001e) (w 0x213e27884ed0666 0x18322f9c5f3099d 0x622306c4970d46 0xb4c3e8485588ba)) (q (w 0xa4a169c47f0906 0xeac1f0485784ea 0x21b60f7824290d7 0x50c43bc13f0311) (w 0x201640284c490f3 0x61a436c1e710d9 0x130a43ec143027e 0xec424b44c3900a))) (q (q (w 0x221e225847e900b 0xd12444c5b3022d 0x21f4420488f863a 0xdec16582b69083) (w 0x86c110800890fb 0x1f4c0ed82449123 0x116422d83ac9127 0x225e25884ec912b)) (q (w 0x114a44cc3a30dad 0x11843b242d585aa 0x226e0af84308ecb 0x227e27682d509dd) (w 0xac05f48a783e2 0x1bc0c348ab868a 0x632037c1a10252 0x13c2456c0230052))))))))) (q (q (q (q (q (q (q (q (w 0x9ec18248b1871e 0xd4433a48b384ee 0x22ee17a839e9173 0x12e0c6804b02cd) (w 0x21e60a1813f10f2 0x200a45ec1af108d 0xe4c07b480388b6 0x12f412e84ec81ef)) (q (w 0x19ae33587d2917f 0x13ba460c44b09d9 0xa02461c4bd03de 0x10d443d48c58606) (w 0x54c209487b89f6 0x23261cd8344918f 0x211a22bc23d08ad 0x14043a348cb828a))) (q (q (w 0x1d6c42d48cd89fa 0xd4c324475b8746 0xd7c31d48cf86a2 0x124c04b81dc91a3) (w 0x234438841dd83da 0xa8c4264493919e 0xd4c32142a38682 0x234e1a98646919f)) (q (w 0xd2246ac46109ed 0x86c42348d78736 0x101416948d98442 0x3400785ee91b7) (w 0x88410d87191122 0xf0c1df84d29123 0x237e23184f691bb 0x2386281878310b5)))) (q (q (q (w 0xabc3c7804502f9 0xd343d3880910b6 0x11c41db844104da 0xa142da850308e6) (w 0x140c47082e505ce 0xbd436d428585ea 0x11ce0d585d288e3 0x11520f9c33303e5)) (q (w 0xe6c3a444558782 0x113622c844c8b6b 0x10623a4c35111a1 0x12dc428441988b6) (w 0x194600786509013 0x202a1a1c4f90685 0x118c343480b89f6 0x214622c88868d0f))) (q (q (w 0xed2419c2791065 0x140c45d43b581fe 0x15fe3e2857e910f 0x113a042c27f0109) (w 0x3ec0ac427f8a06 0x113e1db858882b3 0xf9a2c4c0f90ed9 0x13fc05d43e78a06)) (q (w 0x1d3e005874e8177 0x219a03ac0f300e9 0x13fc207476d834e 0x1a463748690881f) (w 0x219e35184c9092d 0x1ade33888390d6d 0x1f6245dc3a30795 0x234624183bf108a))))) (q (q (q (q (w 0xe9a025c04b0311 0xf0423f43a78b66 0x9d420448e1877e 0x14c0b1440987b2) (w 0x13b2471c42b0852 0x115c21548e584ca 0x1cbc1f2874288af 0x3400785de91cf)) (q (w 0xf82474c7250012 0x1284389485790ae 0x57c02448eb8e1e 0x23be04680be91db) (w 0x1c9439084a10e51 0x3400781068e53 0x131a478c3bd0012 0x128439e44c78662))) (q (q (w 0x128436f48f38e82 0x23de1f284ce91eb 0xaa2eec2590bb9 0x31428848f98632) (w 0x35c1bb40c5818e 0x23f615a886091f7 0xaa421681c5085d 0x10be1cd834a838b)) (q (w 0x227c42784b30989 0x1316154837a8967 0xd0e27c85ff0685 0x92c23f843309c1) (w 0x1e8412b8847035a 0x13f4175839f0b4e 0x193412d8685070e 0x228c45c45a784b2)))) (q (q (q (w 0x211c2d384050d06 0x51c24145a784ae 0x95c42381ad0b4e 0x1a0c255810a8b4f) (w 0x127c19588250aee 0xbb427084df087a 0x147430285fd053a 0x19cc2d384590cfa)) (q (w 0x4d412586770cd2 0xe1c27e8257108e 0x964326825b0d0a 0xe1c27e8606826b) (w 0x193412d86850657 0x4d609a867f04b2 0x23c2255c1c103f5 0x1dda2d3c2210436))) (q (q (w 0x18c2027c04f00a6 0x2431f800d001e 0x242f740538c7e 0x17be38c800f001a) (w 0x181e00780090205 0x622318c8f110cd 0x4a60d6845d0252 0x48c1e585b7118d)) (q (w 0x213e18082808b6f 0x90c1e885b70d21 0x40c2198267108a 0x11ec1f182110ba6) (w 0x168c1d1847509a2 0x3c00485ab07f2 0xf0432887b1001a 0x86c22585ef11e2)))))) (q (q (q (q (q (w 0x1fec0fc43d18442 0x704268c123118e 0x10cc12d869111a2 0x11d423d82110ba6) (w 0xfe42d183a308f2 0x3400780090b56 0x23c41e086510f62 0x88410d844b0bde)) (q (w 0x11ec1e8826888eb 0xf04201838f08ea 0x1f643b6885487a3 0x3400481030202) (w 0x88410d83c1001e 0x7041d184d088eb 0x134622d802c88f3 0x1a442dbc25b0485))) (q (q (w 0x5d426885a308f2 0x16ac08183d108ea 0x3c00485ef0f62 0x174c478800d0ca2) (w 0x86c1e084330896 0x21ba1e8c2210422 0x4ec1fb82bf064e 0x105c247848b0536)) (q (w 0x11e40bd83cb079e 0x16ec3c783a302a6 0x15642f0855d0b92 0x11d609181c103f2) (w 0x224423cc4590fd1 0x16dc348855988ea 0x15b42d187b11002 0x119c08281030afa)))) (q (q (q (w 0x23c410885d30996 0x20022b6c21b0442 0x1dcc0b187b10ab2 0x174c26584670452) (w 0x86c11088f10422 0x96c276416382ea 0x1c5c0b186e90ab3 0x241e183b30df2)) (q (w 0xf44110821b0ada 0x2244472885082c7 0x1dcc3d8880108ea 0x1be438b85590d22) (w 0x341e183b3077e 0xf44265846702c6 0x88447882110ba6 0x237400741638436))) (q (q (w 0x58e10d822102c6 0x58c1e8c3f909a1 0x884478821102ea 0x238442241638436) (w 0x58c3ec81a708ba 0x18ea0b1c2210436 0x18122acc0b10142 0x59c0c5456d8a02)) (q (w 0x59e0998005004a 0x156431a80a30da1 0x48c05086408ab3 0x3c00485a28afb) (w 0x20423b6c717001a 0x3c40047d98246 0x5f43c282e48ff7 0x10cc154841490ab))))) (q (q (q (q (w 0x203e40784f290df 0x224636f81230e61 0x207a468c45b07b1 0xa842da48e58736) (w 0x221c035875691ff 0x240627d885a8eaf 0x7f2481c06b05d1 0x1ac07549058162)) (q (w 0x1b64091872a920f 0x231a484c17f0ede 0x694134490b886a 0x16e02d8674921b) (w 0x15e2487c37f0aed 0x243a488c38306fe 0x16c408b490f8706 0x1e0615a87809227))) (q (q (w 0x1fca48ac8eb099d 0x15941494917863e 0x1f1a149c27507c2 0x1724209406d80da) (w 0x202c1c3865a8acb 0x14123e3c24b04b2 0x15944804919819e 0x13ca48ec4351237)) (q (w 0x68c34b44e389c6 0x1f361f187cc923f 0x1812409c49f1025 0x196c1c3892185ee) (w 0x1c34409870a9247 0x204e22e8461100a 0x3a411b80570b01 0x86410f86968b03)))) (q (q (q (w 0x1e8440984f6924b 0x117427b48139086 0x204c27d870d124f 0x8642ac860e9027) (w 0x69430f869700ba 0x4fc34b419f833e 0x63430f80f3102e 0x183c494c05700ba)) (q (w 0x196c0cf89250ab2 0x13f427a86e50192 0x24b627e819e9257 0x24b429a884b0b01) (w 0x204c27a84fd1256 0x42a2c0c6e50cea 0xf9c1f48813921e 0x145c300843504fe))) (q (q (w 0x127c27d8901086a 0x1184402870d0e16 0x237c27b870908ba 0x145e34a87050dee) (w 0xbc039803900a9 0x24441c1810b0a3e 0xd741cf82e5121e 0x14843c185a505ee)) (q (w 0x18ec298852b0c3e 0x9a449280e901e6 0x13f4495819f1252 0x1c1437b851709ea) (w 0x94c125865b0d2a 0x16043728255049e 0x4640c3402f8cea 0x156427e856e8073))))))) (q (q (q (q (q (q (w 0x1c3c0e08675124a 0xbe01786e50da2 0x141202ac0ad0a09 0x1ce06680cf00d2) (w 0x1f400a829d0fa9 0x137c1628037065a 0x37407480e7073e 0x14642d485fd01be)) (q (w 0x8d42b485630a52 0x13f412a80c9070e 0x13f42b786d0806f 0xbc0da89250ab2) (w 0x127c3ed402f8cea 0x13a4450838e80fb 0x37e116856e81bb 0xeea0cfc13b099d))) (q (q (w 0x15c0c5429d864e 0xcb625884ee858b 0x206228bc9250925 0x214443c451f8552) (w 0x124a290c14708ba 0x13fc47b4529843e 0x15a622e882e8ac7 0x14d628185350d11)) (q (w 0x9842c0c2210d2d 0x1f6e01787130a2e 0x1c3c2ac81c10add 0x19d43ed832d0446) (w 0x1c3428186e50da2 0xbc389851702c6 0x32417a87548fb7 0x88c2ac83930cb6)))) (q (q (q (w 0x58c38686e50a06 0x1f6c33a837d0a2e 0xfda017c02f0e26 0x1d561e583cf0536) (w 0x7e23edc1b10c3d 0x249431d48058236 0x1aec368806b0ebe 0x13f43b48519005e)) (q (w 0x3940ff48198e26 0x206433a484b8302 0x21e606689189033 0x94c090811b0a1a) (w 0x8e4119832f1096 0x13cc28d85610a9e 0x1560538054865f 0x544090811b1035))) (q (q (w 0x54c2c349018296 0x14441d383d48b0f 0x1c321d3c1bf1036 0xa74247485190a2) (w 0x14e42f683a50916 0x8ea14ec50d0a26 0x19440d423b8756 0x125c03e83d88bdb)) (q (w 0xc3a03ec45f0756 0x123c25189198106 0x15d442185e10916 0x10541c987fe8aeb) (w 0x39433a47ff8086 0x196c06486749253 0x60449481fc9257 0x24be091892d846e))))) (q (q (q (q (w 0x6441f183e510a1 0x5400d817f079a 0x5440a583a703fa 0x1c1437b870b125e) (w 0x24b21d3c1230d2a 0x7041d343cd82a6 0x15842dc83cd0fc2 0x13cc3c687890a9e)) (q (w 0x1e021d3c1231086 0x1a5c13a812f063e 0x5242b8823d0502 0x22a424e86a3125a) (w 0xeac22f8707036a 0x1e242a783cd0e16 0x1c2427985611086 0x15840fc8501074e))) (q (q (w 0x200a097c50109e6 0x1c341ca845b1056 0x231c219843909e2 0x143c40d85b1022e) (w 0x1c2c49582630ffe 0x6fc480807d046e 0x1c1c38286f7036a 0x46438484870d2a)) (q (w 0x1c321cac11b0242 0x1fa421983e308de 0x117c1d587b307b2 0x1c2c0a48177079b) (w 0x4641ca85870466 0x1e241d38709025e 0x1e342fa88430ff2 0x4be280851d0bb2)))) (q (q (q (w 0x42c1d284a50915 0x33433a43958b62 0x204409083950a1e 0x8cc40281510296) (w 0x1c3c0e087f70b0e 0x1e242f08561025e 0x1bdc1d3884309e6 0x1b4437286950e0a)) (q (w 0x140440c802f0d76 0x2024427412f8e22 0x112c22c84811142 0x6540c9870d0c3e) (w 0x19d21d3c1910e0e 0x3b433a443980ce 0x19400a881a88df 0x1a5438286f703fa))) (q (q (w 0x1a8e07a80788ae3 0xe9c2f684390d75 0x1c1437b818102f6 0x1aec36886e50d2a) (w 0x16021d3c819005e 0x25c3b944398436 0x1e062d387b08bdb 0x1ece27985611021)) (q (w 0x10e409747e18a06 0x19c030850e825f 0x5bc0a5817a80c3 0x17ac1ab84ac8fd3) (w 0x19409d850f099e 0x5ec0fe80150ae2 0x6dc0df822b0302 0x121c26a86950dee)))))) (q (q (q (q (q (w 0x1fa42fa87110a02 0x153c2b081f90246 0x1c4428084f30f1a 0x25c0eb40658246) (w 0x1b9421c8064895b 0x1aec368812f1032 0x14043d94065805e 0x1f8438644398e22)) (q (w 0x194387843902c6 0x1aec36886e50246 0xe9a032c819005e 0x125c24f84cf0276) (w 0x6d43c685f50756 0x153c01786bb02f6 0x127c0cf43a789e6 0x10cc01f84ed1036))) (q (q (w 0x2ca0cfc8c7082e 0x149403080b386be 0x1c2c0cf81170b62 0x5ec0fe8015074e) (w 0x1bdc0df822b0302 0x1fe412586950e0a 0x1e342fa85611086 0x1404279854f0fd2)) (q (w 0x1c2421c870f0e22 0xbc35d812f00ca 0x7e440c86e50da2 0x140427985610da2) (w 0xfc3bf419f8e22 0x5cc3b78415118e 0x127c3f8417382de 0xfc27681c70ede)))) (q (q (q (w 0x231c20b8433057e 0x144c29c85d5022e 0x1c2c0b9881b0a1a 0x6dc0df822b00fa) (w 0x1a5438286f7036a 0x464384824b09aa 0x1f6243811b0242 0xe3c14084b709dd)) (q (w 0x117c1d58275017a 0x11a40e340bd8e0e 0x144424f85d5099e 0x10cc15f804309da) (w 0x9d626a88c7082e 0x32e06587ff0cb5 0x5cc288888904e9 0x7ec494807f0ede))) (q (q (w 0x92c06586950dee 0x92c11c80bd0e16 0x153c42187f90e12 0x1e342fa84f30ac2) (w 0xf3438540bd890e 0x2f40a4815302ee 0x210c3fc870900fa 0x1e342fa84f30a9e)) (q (w 0x48408c851d0bb2 0x143c06780b280fb 0x5f40b783950a4a 0x1c1437b892900fe) (w 0x153c42185e10d2a 0x14040e0823909e6 0x70411c840b01be 0xd5c18740b38a02))))) (q (q (q (q (w 0x165428681e5091a 0x1dbc288850502de 0x1bdc255892900fe 0x210c2f086950e0a) (w 0x140427985610a9e 0x2cc38580cb0382 0x210c3fc824b0472 0x2ce38781c10a02)) (q (w 0x12342d984a50a25 0xe542ba8083074a 0x143c23788430bc2 0x52c1178179072a) (w 0x704059815302a2 0x48408d807d0e1e 0x210c28c85e1033e 0x1bdc38885010ed2))) (q (q (w 0x1b4437286950e0a 0x4bc40c802f0d76 0x1e04387407d80ca 0x2ce36881b50382) (w 0x2f644b82d50659 0x58c097824b0476 0x194384807d1032 0x140c25d84f28197)) (q (w 0x19d4111855882e7 0x2cc368823901be 0x144404184aa81bf 0x122c24683a50b66) (w 0x5440a5829d03ca 0x48408d80df02a6 0x2cc065870f02e6 0x210c27985e10ac2)))) (q (q (q (w 0x1b9434a87050dee 0x132c09784d50da2 0x140c01786bb00ca 0x206403e81630e1a) (w 0x112c22c8480805f 0x1f62ac867480cb 0x82c059c2150d2d 0x9cc2cf83608197)) (q (w 0x4be18088c481bf 0xb820a5c1af0d2d 0x15e4157828705e2 0x68c29041518b06) (w 0x32e065802e82e7 0x5de01782090925 0x5dc34b82130925 0x187a065c0cb005e))) (q (q (w 0xe5c0e3405b80b6 0xfec181848282ef 0x210c3fc841682f3 0x1d520d1c3a3033f) (w 0xd443a3423b8b8a 0xa1e1a8862884eb 0xe7a14ec35111d1 0x149c06842d585ee)) (q (w 0x1ac1f640d18a16 0x3ac3b5818086c3 0xe9e17b8618872f 0xf36135826f0679) (w 0x10e6031806901a1 0x11be058806b1059 0xdaa240c05d0c1d 0xb54143448d8162)))))))) (q (q (q (q (q (q (q (w 0xb561a88664850f 0xa1c16a838704e9 0x233407a80f10eb2 0xbd431242758446) (w 0xce4173428785ee 0x1da4307858b05ab 0x142e035866e8977 0xcd42ac80a50c59)) (q (w 0x28e05189068a43 0x1e6a292c00d0c0d 0x6bc32845278246 0x15c63e28720835f) (w 0x1d6a2a2c5450485 0x90a2bac1230512 0x1c843fd459f900e 0x1b7c1b086828b8b))) (q (q (w 0x1494124436186a2 0xe141c085788bab 0x1d741a685788703 0x31c17882ed0a32) (w 0x1a3c35b84bb0ed2 0x19c403586e70dc6 0x54c27140c78002 0x12ee0a48180870b)) (q (w 0x136c26f82c310e1 0x1944292824289b7 0x73c2cf44e38f56 0x17d60f686508bd7) (w 0x2d2303c7e50e71 0x1e3c2a240b58a46 0xfb44168531036a 0x156c0ff45238162)))) (q (q (q (w 0x130e0f884c28a8b 0x156e27a8147107d 0x1a6a34ac1c110a5 0x221c36d46b785ea) (w 0xa4e27a82928e43 0x9123aac289079d 0x3c2eb4759839e 0x16ba2ebc00d0012)) (q (w 0x1dae0068009001e 0x1a9438d86ff0f15 0x1e0627a88e28eff 0x17b624a85ed092d) (w 0x125e24a84ad092d 0xde2261c4c309d9 0x48c3ef478b860e 0x1b74397873700d6))) (q (q (w 0x22ea3cdc6f10d02 0xe6c01747b38246 0x19c43f0c0b10f8b 0x1fa6091881103fa) (w 0x1b7c1cd8351005d 0x1f8425547e98fd2 0x1fa4375867b0dae 0x13cc3c3854f0f36)) (q (w 0x96c271479b8f1a 0x1d0c23a86f289c7 0x140438187230e72 0x1e6c3df85030f86) (w 0x88c10f821909c6 0xe6c40c44758002 0x1f86246867c8e47 0x1fa636c839b0e16))))) (q (q (q (q (w 0x1f9c38688830a4d 0x23ac38983e500d6 0x13d438886750cb6 0x17f42ba839b07c6) (w 0x201c07145758a3a 0xf2c0da857504b2 0x16e43c3812303f2 0x1e6c3f483a30f1a)) (q (w 0x423a82230432 0xe6c38445758892 0x88c2ba873106a2 0x1c3c05886808aeb) (w 0x1e343c381fd0736 0x15d436e872f0246 0x88c46645758002 0xba23ac4750aea))) (q (q (w 0x15d636c839b0fc2 0x1a423cdc06b1195 0x644016879b0ede 0x3c41318269043e) (w 0xba3cdc4f50432 0x31e32b839b018e 0x211c32bc0c90bad 0x87c10c802d077e)) (q (w 0x31c0a981c10472 0x11d41d484f50f36 0x4279854f0aea 0x1fa606480e8818f) (w 0x19bc035879b0caa 0x11d41d480c70d9a 0x13cc3b1854f0aea 0x1f8440c40c78002)))) (q (q (q (w 0x133a2bac6d90736 0x1c8a3cdc6830fba 0xb41f1879b0162 0x13d4111821f0956) (w 0x1e343c3851d0be2 0xe6c1f688188e47 0x4391867100d6 0x11d406384f30ec6)) (q (w 0x1a8c1d347238752 0xa0c01082e705d6 0x4641f088570526 0xe6c0be81810322) (w 0x1b34337815300d6 0x153c3c185750e46 0x427a84f310b6 0x8606384750752))) (q (q (w 0xb407183bf0a49 0xb627a821f0432 0x87c063c29d0d2d 0xe6c12b82230527) (w 0x248c389402d805a 0x9d41d3c39b0c3e 0xb401043e181ea 0x1a02010c4750752)) (q (w 0x41cd870f091a 0x1ce2010c0210dba 0xb639d873502c6 0xff42bac2190011) (w 0x151408c83d910ae 0x7041cd802f0162 0x1f2c39287e500d6 0x88c3de86df0de6)))))) (q (q (q (q (q (w 0x13f4016800109ea 0x11d401085030a02 0x4dc3a046a38752 0x4de27e8503119a) (w 0x1a8c39e81630e85 0xea42818501026e 0x4da351c02108ea 0x11d435180210bf6)) (q (w 0x241434140218752 0x1e1c1a888910dbe 0xba09bc7c50f1a 0x13cc3b1839b06c2) (w 0x88c09b800086c3 0x86410f88e8826f 0x4de11181370a02 0xa7223ac26111e1))) (q (q (w 0x58c017821f0432 0x864478429d8736 0x2409846a3843e 0x17b420483c30263) (w 0x13d4111821f0432 0x4de14e81370042 0x4c627a81310811 0x227a09bc6a3026d)) (q (w 0x19442cf429d84c2 0x4da391c5eb035a 0xf0c32841378bf6 0x864478860d0bda) (w 0x4dc0108223043e 0x140c27e87408bdb 0x1bbc0a987348c1b 0xefc18286aa8f37)))) (q (q (q (w 0x1c8a13ec27904fa 0x1aae40b811504ae 0x87c318c6510c61 0x1942391c4f511c2) (w 0x6c4478886704fa 0x88c27a8723035a 0xe6c34b427d8d56 0x88c46683a68d57)) (q (w 0x9f413a80f501e2 0x9f62f681370042 0x202a1d3c6b70e39 0x197c38e85fd070e) (w 0x1e942f786310a3a 0x9a41258259043e 0x1ade10c860d0446 0x17bc35983a70c61))) (q (q (w 0x64410c821f0c1a 0x17b413e82230d6e 0xf82010c021026e 0x9f4306802101e2) (w 0x1ac3384021826e 0x9f60a984e6826f 0x821d3c3870ead 0x1a8c3c04021841e)) (q (w 0xf0429243e18896 0x23c43c0845709cf 0x2c41d345ed89ea 0x3c24b8800874f) (w 0x11d43c083c109ca 0x32428f449784c2 0x88c466836089cb 0xd8601083e10002))))) (q (q (q (q (w 0x1e0434a83c10cad 0x125c34885d3108e 0xf86125826308ea 0x8407a82690bda) (w 0xd843e58219043e 0x139400844978446 0x342eb84310b5e 0xf042928009001e)) (q (w 0x1a4442388f111c6 0xf8413480f109ea 0x1f2c10c821f0042 0x17b424b822306c2) (w 0xd8410c821f0042 0xe6c28a802e8023 0x16bc154812307ca 0x3409884310b46))) (q (q (w 0xf042928009001e 0x11cc47888e911c6 0xd8400881b309ea 0x84111821f0432) (w 0xdbc2ea400f8002 0x23c429286510862 0x6c410f821911c2 0x9d434b401189ea)) (q (w 0x1aaa098c39b04d2 0x4c42248135091a 0x88c10f8219119a 0x148c34b41318bf6) (w 0x99422488470736 0x6440d683630432 0x401080110262 0xe9c32f4011801e)))) (q (q (q (w 0xe6c29286970e3a 0x1abc47886b308ae 0x13d412d8257026a 0xa1438e413184b2) (w 0x1ac1cd85250d2e 0x12bc478884708ae 0x86420584f50bf6 0x6cc13a888a8367)) (q (w 0x4c42fd839b0d2e 0x3c00080210432 0x602007c21f0022 0x83c00740118a96) (w 0x8625c889e801f 0x1daa098c44b0831 0xa2439641b38e3a 0x9d61c3866484cb))) (q (q (w 0xa1632583530e25 0x190213ac2750e8d 0x3cc44e436186a6 0xe9e32887b086df) (w 0xf8622c844b11c5 0x23a222bc2f70c4d 0x846108820706be 0x11ce37a81530e75)) (q (w 0xb4a108c20d0421 0x19fa246c1ad07fa 0x23cc40e449785ea 0x14a257c73d0e6a) (w 0x844107820d040e 0x83621a8600840f 0x1c32107c275110d 0x1c2a108c64506a6))))))) (q (q (q (q (q (q (w 0xd4c3724275919e 0xe6c47c44e58c6e 0x7d60fa85208a2b 0x5e228fc1ef114d) (w 0x13f43f3417988b6 0x5de1dc81768a43 0x1a6a291c4f90be5 0x12bc396454b89f6)) (q (w 0x35c30544af8e7e 0x1756144867a8b47 0x1bda2ebc25711d1 0x24443e45ed879a) (w 0x3f600180fc8123 0x10aa107c20f0e7d 0xa0c43445f388c2 0x195e18c83708c63))) (q (q (w 0x19c639f83510e19 0x16ba348c40d0791 0xdd234dc0db01b2 0x50c29246a38726) (w 0x1abe0c6818f0d57 0x25235bc2b306e1 0x11f204ac27b059a 0x1fca13dc3bf0782)) (q (w 0x1adc2fb43c18636 0x1f60fa807c88fb 0x10222fbc1b903f1 0x16d2080c101021a) (w 0x4f446d410d8ea6 0x10261e883f911a2 0xd2235bc2a10681 0x18fa013c0270046)))) (q (q (q (w 0x18aa31fc6d50142 0x1743af462b80ba 0x4609180108dcb 0x11642418405108d) (w 0x834266887a8e47 0x23c308475385ea 0x5e60d481788c23 0x1dae22584591141)) (q (w 0x6b43c0c50111d1 0x181e28086068f4b 0x18623e2c0f31219 0x1942310c6210246) (w 0xbdc42c47e1839e 0x1f863f082448fcb 0x19ea3f3c7bb0ebd 0x1b6a2bec1230afa))) (q (q (w 0x241a3f8c72d0246 0x1fce05087918f22 0x22c23fbc1ad0a49 0x1ffe3d587fb8896) (w 0x1f121d3c8f1074d 0x58c3a247c584c6 0x200628184fd0e7a 0x1f62ac807d0cdd)) (q (w 0xcf22a2c1230a89 0x9409945598f2a 0x88410d8844804b 0x201602e80ea8f2b) (w 0xb9a403c39b11bd 0xd742bc46318c62 0x1ac173435d86b2 0x205e17a873c9013))))) (q (q (q (q (w 0x144204fc09f0a21 0xe7c17289110086 0xc9404387d49033 0x87c10c85c4864b) (w 0x3b606180ec8fab 0x1d0a40dc1530471 0x242400c5011002 0xe8c39c409181b2)) (q (w 0x7bc4128524903b 0x20fe43680e2905b 0xf6a3c2c7850301 0x149c366484f8506) (w 0xe7a428c9090dd6 0xa841eb485786fa 0x166c19e48499092 0x1fae3f5884290b3))) (q (q (w 0x21a633a805b01d1 0x57c48f86870d2d 0xff422d848290e3 0x222612c82469107) (w 0x10d438988bf0d2d 0x95c34b488b8866 0x52448d87129123 0x12d42338243113e)) (q (w 0x1c2c44583a1039e 0xbc088866d0756 0x1474304411183de 0x222e21a84fb0c13) (w 0x160244ec2f50a95 0x15ba088c5170222 0x940c4458180fa 0x16ec42d40258316)))) (q (q (q (w 0x9643b80249143 0x1e4243bc09703b5 0x86c292479180fa 0x1e4433a48a78442) (w 0x24943a447918da2 0x22a445387109153 0x48c3848111107e 0xbc35d87070da2)) (q (w 0x229e03e81fc8223 0x1aec49281110f21 0x229e2b088a68223 0x44444882210a2d) (w 0x249403e4111805e 0x22fe07a890c9153 0x1e1c36888a903f9 0x19d2462c5030f1a))) (q (q (w 0x14d433a48c781d2 0x69430b861f0186 0x57c23081890f46 0xbc08881750452) (w 0x217a088c8c50232 0x30c33a85031152 0x249427f85808a6b 0x1b443f082210e22)) (q (w 0x14d412281b50e0e 0x8842924581805e 0x185e44f81ed0966 0x19d611087d30d2d) (w 0x2ec2ed837d0f15 0x105415486750e22 0x178c30b8713086a 0x216c3c685fd0b92)))))) (q (q (q (q (w 0x160438785030a3a 0x91412381b50292 0xbc23387070a6a 0x1c4a05dc1110e16) (w 0x444385825b0f8e 0x13ec2ff802f0176 0xbc05d825b0e26 0x44625e889e8177)) (q (w 0x13b229ac0c3118d 0x1d2212ec25d106a 0x1c322c0c02f0bf6 0x160438880bb02c6) (w 0x117441988848b03 0x2ec38685810e22 0x11740d384828bff 0x148a30bc0bb0e1a))) (q (q (w 0xf8c23d80490496 0x2ec386845d005e 0x212430b40498866 0x12405d870d08ba) (w 0x1174017815f0856 0xb4a024c0bb0e1a 0x69c386447b88ba 0xf8c30a45238176)) (q (w 0x124291861585a6 0x11742ff84f911d6 0x160438980bb0e1a 0x11740af86148093) (w 0x17fe0d3871309f2 0x69c012c45d0049 0x2ec386802f0bfe 0x1e52024c0490b02)))) (q (w 0x17fe0d3845d0e0e 0x2ec38680490e22 0x2ec2ff870c8093 0x1c4c02484a10e22) (w 0x21c2024c70f0b02 0x2ec38683af10da 0xbc02483a902be 0x93)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,125356406538375),(6,125356406538379),(7,14966702233),(8,4722830383870988599310),(16,9335147007963584495797),(18,8892366571509669814442),(19,122060220260487),(21,122060220809351),(22,1053910490579599466),(23,117660227911766),(26,15772475607),(27,309515235402071392051897032733),(28,792729753094307879),(36,1089988769783078998),(37,8781704123664945242278),(39,133605092581515),(41,98967322034200),(42,117570471175457090184601610),(45,963849490866233359),(48,122406174417886809864421391),(50,1139543212648169648),(54,8781492448984833335435),(55,788223404620783751),(57,117570471193471488694116367),(58,8117508747569197695121),(62,117659959230487),(66,1139547611030405333),(72,8634076128427818246282),(74,8929291606847666176205),(79,1012654900665982928595003195398),(81,1288077325338140697),(89,1121513967241822294),(90,118477903405421912725274630),(93,117659958911062),(94,9335174031211019190460),(98,123615100178952994481725446),(99,136353804615848),(101,14362820694),(104,163425615864559321056148537350),(106,1094492920508293259),(110,76473450493250893776396464),(111,297135835747199956538173702168),(113,8929070911221921120426),(118,1288114707659669518),(123,1139532212565377168),(126,1338782651207984607975840436797446),(128,614090803816416128954730102918),(129,94018043199622),(130,98416089710726),(131,124804368777350),(133,14905419600110310195234),(134,8966158076695520379084),(135,99515601338502),(136,9335174029561348718773),(139,194621209362531),(148,1085463728873611399),(150,921139219441970303187357958226),(151,1085492868750647441),(152,1139543212648358057),(153,1035927981128999046),(154,12685107230),(155,102258474082319),(156,70126220951346121952272558),(160,71939609680754869359984774),(165,8892294512816187121750),(168,8276050094276458866467115763253258),(172,163425616307353245215308726278),(173,10994736881380184383498),(177,16980582641),(178,128654538793098),(179,4827792911127580755256597045117095),(185,1139543209359564969),(187,307042983687456028022492430370),(188,1085494517279613073),(207,576519582752784426),(209,4722884455657577725994),(215,8892357563211104788625),(217,131953476305008),(226,1090000867967713355),(227,13429788193594314162220),(228,11289920813158069854226),(233,1094477526070542490),(235,837769598330101906),(236,1089973376620331187),(237,1089971177462849682),(238,134704335896755),(249,134706416558269),(250,83568722632727),(257,8929224051753341321291),(258,139104060407965),(259,183),(262,4722929496602325114972),(263,12987642871353170952312),(264,131955757875312),(284,576493191252230170),(285,1010267275345448851108805279782),(286,1071985919098724522),(302,1139540460647653546),(306,1080990361923018823),(313,14499591248083033849922),(314,128657222991978),(317,132507124932816),(318,32340979549720044529565710),(319,1657393389933256808),(322,138552827641980),(323,16107307089),(326,12027736550504451858438),(329,136353804615833),(334,1139544862251368629),(337,1049465171914449106),(341,576524531696156754),(343,1486246156249423882),(344,13208990287230585585702),(352,183624683593798),(354,1071953480082866191),(357,122059885224090),(361,9298244511517399384240),(362,1504250109666451470),(363,8154384215269987958920),(390,1085498363892047953),(391,1522263958689046546),(392,1522279351851835410),(394,1139544311555875029),(400,1089992620221554834),(402,16617236416925606785221221818539524102),(405,8389533725),(406,1139547611231649980),(407,174245343079359018887799839951105105870879),(411,8412715207792929251482),(415,13651153627726985224245),(417,563016481593065532),(430,1837523628649365529),(432,126454038577239),(433,9664061455),(434,1504258906229702670),(435,1657395039200673840),(437,70371898548246),(439,132503768899729),(448,15052993575241854238749),(450,4722848401019082498074),(454,125359158263965),(455,139103523545288),(458,549957784193497929607120731413282958934050),(459,1734183115005848895502),(466,194620672491619),(467,9335174031210213441704),(468,16242262243),(470,15705358563),(471,16242229475),(472,16040878255),(474,29922832695026112912244742),(477,13724936103172250435636),(480,999920077985243283),(486,188022327369750),(488,75264524642109965081100456),(490,13208413748962376736809),(493,8781695141208057757735),(494,73450582312183234219262006),(495,139100771664026),(496,9335137998015013798062),(499,1657386792527913033),(502,1288077325875011598),(505,13282160193960348811304),(506,1288059732078313497),(507,13282196226605859799080),(512,8412715211641354518682),(515,851282596369686674),(516,5111783787106347402141422176354478),(519,4103505916690493054526937070523963172245274690),(524,132506990731433),(525,1080966175620202523),(526,136905574211810),(535,118211594469526),(540,163425615864572832405390508047),(541,1040453574142902407),(543,1089975025887764626),(546,8929066404872709161106),(547,13318999609771288756258),(548,1253430),(550,132506923581645),(551,2535600816102142132265419658395682),(553,131957302051020),(554,138554371817693),(555,133050571571281),(567,391843407506825247),(568,131953609809974),(569,9298212957725321977899),(570,139103456174248),(572,1139543212648317098),(573,9298244509318241452207),(574,1053964373361049739),(576,70370824732689),(582,9298244511517399376041),(584,1288077325875011610),(585,16644751512),(587,16106790942),(595,1121529911972421813),(596,1094477525197996179),(597,1396179110363324438),(598,950361788171845811),(599,7505115550093248009750285254524978),(601,76473708765688922161774772),(605,1360181098864492558),(607,247725469376651278),(609,1139547061408858300),(610,122059884806219),(611,1135041812513841332),(612,1135043461982617780),(616,72846340961487379959759016),(619,1139544312226742453),(620,2974031),(621,4237315833064222388369022851401518292576829506),(625,139100771745960),(626,117660227665978),(627,130304208887976),(629,134156727894231),(633,3539072),(642,14351864145614343323654),(643,1089988771796639923),(644,14499438098204019736582),(645,100059182391311),(646,14315123789751604543522),(647,14942159955973048975366),(648,15089733908562725388294),(649,15089887040847405711394),(650,16309215367),(651,16644751446),(652,3514655),(653,3547451),(654,3383424),(655,139104328958133),(656,1711436585663037469),(657,963870387695116374),(658,125356406562984),(659,4722830383871055749134),(660,16644751529),(661,3383583),(665,70370824765454),(666,1288147151574712334),(667,14647165183078376472610),(668,3187043),(669,3186987),(670,16309330098),(671,108207052178234428414025826),(672,14647165200672710262850),(674,31131869222130632009891854),(677,563012083009585200),(679,3547439),(682,1058448728716075162),(684,1292580927314640918),(685,127008761438377),(687,1292563332980850710),(688,3547447),(689,1693419988130340967),(690,1914089222441812010),(692,1085497268139057321),(693,13208332681418425950255),(694,8120926288),(695,70372435574806),(696,15369650290),(697,114852675792881974466011165),(698,125355601109127),(699,14942313105852063088706),(700,15052993570294320398402),(702,8486186851289478258711),(703,9298276039463033012434),(704,139102583701590),(706,3383631),(707,4722848401019082522671),(708,2089335797133173826439968242941962),(709,3514703),(711,3187027),(713,80273610948638),(715,3449175),(717,3514711),(719,1053945679448522926),(721,12550815901),(723,2040035),(724,3514721),(725,1089951383434608754),(727,1080944184179867760),(730,16309215430),(731,139100771729578),(732,3449191),(733,3481959),(737,123615100291544634567647238),(738,133052987932786),(739,2973999),(740,3481963),(741,102816485294234),(745,100067639099446),(746,126449676247070),(747,1116996623987441784),(749,13651153631026661179442),(750,12550750365),(751,1116972981198831736),(752,3416435),(753,3449203),(757,8966171565502290632878),(758,188030850195478),(759,128654941421674),(761,1062978719843737770),(762,134705476690088),(763,1396179110094872614),(764,136355885326525),(765,16980074649),(768,576529479565672540),(770,8590688336),(771,9150639005139001679915),(772,576529479565672508),(773,102816283861146),(774,16913399937),(775,70370824732686),(776,12483715223),(777,183626025746446),(784,8486322008206566809616),(789,1134986279256317967),(792,12323424958558125613070),(793,1094478076094881962),(799,1031424380426772503),(808,125356406628520),(809,1094478076094660755),(811,1094496770007425226),(821,1053945129290023083),(822,1121529913046163637),(824,136355549724784),(835,1040428282691272873),(836,157232243359761),(838,2170465435547780508135207559380998),(840,108202882727659721464569926),(841,1053958323832209555),(842,4722884429816101527578),(843,117659825143894),(845,1080966725309087856),(847,133605831188693),(849,1139532765609566362),(851,16175128798),(853,125356406612139),(855,8781677098768578953358),(857,138550546071676),(859,999917328870809801),(862,103366643761299),(864,114912589840528),(865,98416425255046),(866,114852675792886373519163437),(868,133605831139506),(869,133605831139509),(882,1288059732078305297),(912,1585399022444314678),(913,75264524660114467851730974),(916,1135043461781430389),(933,8966135551548611543186),(934,183626025746502),(935,8929066404873044705419),(936,136355549216880),(937,4722929499351104184412),(938,1612345298024849446),(939,508957338582114326),(940,1094478076094881946),(941,4722884455657577693222),(942,1012721393541574235948121702410),(943,1288059732078305294),(944,13208413754460270772294),(945,3547423),(946,1058448728514674830),(947,11142297321521979711530),(948,3506304),(949,1139543212648112304),(950,126455918166118),(951,11142315338119512449038),(952,1094477525801844870),(953,102266796662930),(954,14020088512500382261301),(955,133605092835482),(956,1139543212648366288),(957,1139547611231568050),(958,9335137999664885547210),(959,594245071879327059109264850984),(960,136351522816129),(961,3481935),(962,1508731716511252494),(963,3449143),(964,3416379),(966,3440768),(967,3481903),(968,7896026202248524980262),(969,16980418780),(971,2547999),(972,819735405792378934),(973,8855491099955487432747),(974,16643711006),(975,136353804632118),(976,3416445),(978,1117025210820075649),(979,14315123807345938333762),(980,12507189738243388162054),(981,16980418748),(982,139100771729562),(983,122060220317843),(984,1139547611231699122),(985,108203104088588605979025455),(986,576511335207616526),(987,9187528005075795230806),(988,139104933011688),(989,2744607),(990,16644055070),(991,136351656714294),(992,1053905541636317214),(993,136354877939814),(994,139099966251153),(996,1035930179346415643),(997,16644964481),(998,1085498363892047977),(999,103366643761203),(1000,138554371817676),(1001,12550840474),(1002,16241598578),(1003,2028404384168011861222355525255174),(1004,11437499296285878313007),(1005,1085485169819435024),(1006,1135043453391888414),(1007,11142315338119445266446),(1009,1135028616293875868),(1010,576511334804611089),(1011,1508736113819459598),(1012,1288061931101593614),(1013,576524531696025650),(1014,1139544862318485724),(1015,999917328333758611),(1016,8855473083357954695207),(1017,247723820579020825),(1018,139104060407989),(1019,1085492866602901675),(1020,3416427),(1021,9335137998015148130492),(1022,8781438401940410212494),(1023,1139543212648104124),(1024,16241401970),(1025,1085497268072218825),(1026,157232243326993),(1027,15503909039),(1028,1504246260704862239),(1029,14020088508102268911676),(1030,360328654200455182),(1031,576487143736950822),(1032,1396179110363324454),(1033,2535548816574497813501294384840738),(1034,1914056233065988110),(1035,133057014022225),(1036,32156760419973361893939387923024259356179958972422),(1037,4722848400468722704410),(1038,9150638968851158327395),(1039,133605562704022),(1040,139104060407995),(1041,1094498969164882074),(1042,16712106153),(1043,6715398548333900587023),(1044,202317723697256),(1045,1071983718934585510),(1046,1121530462936211627),(1047,1085498367919587497),(1048,13356005721448725102666),(1049,1135044011537342665),(1051,1288061931101593622),(1052,70371898548250),(1053,8412526043962652614802),(1054,194069171617862),(1055,1089974476467519658),(1056,6715407572583371096198),(1057,3408000),(1058,8781677098768646135976),(1059,12080971806),(1060,8781695141208057888977),(1061,6288294709540321106910483858055195),(1062,1035949974516023496),(1063,8781695141208056717351),(1064,6125867125761287662362824324538382),(1065,576493741612089370),(1066,2951812344557387202574),(1067,193528878596176),(1068,1932092074401251350),(1069,3473536),(1070,16175161566),(1071,70370824765462),(1072,999914579554689163),(1073,1504264404861640778),(1074,1396163716932059167),(1075,9298276039463032750258),(1076,10552501459652729757722),(1077,8966189605742276296870),(1078,12550840490),(1079,1630433370859986986),(1081,1630361895557636173),(1082,16175128791),(1083,1089987120515678387),(1084,117570471193471488694116358),(1085,563012083009781840),(1086,1053964372689502346),(1087,122060556288027),(1088,122060555894859),(1089,1085494517749383337),(1091,23623245916),(1092,102815746990234),(1093,563013732679901244),(1094,14462706768234112671750),(1095,1094496769671348371),(1096,963874236656844886),(1097,8929070911221920907410),(1098,16175194339),(1099,1139547611231781052),(1100,8486321992267675230262),(1101,8781708649256550097071),(1102,68727060914224),(1104,2941056),(1105,1949911),(1106,1085498367650955409),(1107,15975844238218488111142),(1109,8191322758107861549202),(1110,1071953480082710663),(1111,1012735900393173226457181380626),(1112,1139540463399272636),(1113,14295900304),(1114,63144374267366975972841018894749884426),(1115,111838108835827811588161620),(1116,14362288158),(1117,13208386729564038815782),(1118,1085466478122246174),(1119,103365838315665),(1120,1139544862318485692),(1121,139104932823221),(1124,14430126230),(1126,16913465473),(1129,133051108442199),(1130,15772401839),(1131,14430027926),(1132,2039838),(1134,2040037),(1135,15503966383),(1136,132507124932784),(1137,8781713157805590397102),(1138,16309215382),(1139,9150675058121249792105),(1140,136351522816120),(1141,9298249001915302977622),(1142,8781708628364822446255),(1143,819740354534367366),(1144,15235186856),(1145,9298249016208954138736),(1146,9150404784419448447030),(1147,13872528070710125273191),(1149,999920077112828061),(1150,1058467972317143179),(1151,133605092892873),(1153,1504242962169978911),(1155,157233317142550),(1157,109412398870107956040917039),(1159,14942425704639981224002),(1160,15053106169082238533698),(1161,222109000056931),(1162,931007080798429660734693376086),(1163,1094496770007195795),(1164,1522263958689046551),(1166,563012083009732650),(1168,8590688273),(1170,14362550358),(1171,16175055023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569440,get4 s2569440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c0b1825b0985 0x2ec38683a9005e 0x132c10c84928987 0x185606188688bff) (w 0x17fe2ff821b0e21 0x38c20f84190d2d 0xebc05d870d0bfe 0x18222ffc02f0752)) (q (w 0x10cc38888eb09f2 0x92c44884190442 0x2ec386802f0bfe 0x130e2618713075e) (w 0x17fe0b185fb0925 0xe1c32d80d700e9 0x18141be85ff0e26 0xbac05d870d005e))) (q (q (w 0x914283837880eb 0xe1c32d825901ae 0xbac459860506fa 0x17c17282a90e26) (w 0xbac3b4858b0c3e 0x1c22283c70d0bfe 0x1d428343db87b6 0x12435d80bb005e)) (q (w 0x5f402f87da8a0f 0x1940a485ff8322 0x130c05d870d08f2 0x1c4223cc0490d76) (w 0x51c34b821b122a 0x185e241860987c6 0x153c28e85f10bfe 0x2ec386814909e6)))) (q (q (q (w 0x1aec279854f08f2 0xf6a32dc5070092 0xba4141817f0a4e 0xf6c452805a87b7) (w 0xaa430484830322 0x162c23c865b0862 0x13cc3b485f10a9e 0x2ec38686d10a3a)) (q (w 0x12435d85070986 0x176c043886880b7 0x1a341e881c30e22 0x149c08d81210e12) (w 0x1a5c02f81df02fe 0x6c40d685ff0c3e 0x1b4437b87050322 0x130c38780bb0e1a))) (q (q (w 0x178c27987630a9e 0x48602486bb0f1a 0x2ec38687130c2e 0x14742f8870b0a0e) (w 0x19ac11341df80b6 0x120c2fd883f028e 0xf7a113c25b02c6 0x6c42ff81490c2a)) (q (w 0x1c3401781df044e 0x1d8c2a785070176 0x12435d805b09e6 0x1c2c45087b280b7) (w 0x115404a41df8e1e 0x1c3422c84f50fa2 0x121204ac05b0176 0x1c2c38980950242))))) (q (q (q (q (w 0x116c38481df07c6 0x1c3422c86d10d76 0x25602d80490176 0x52430f825d0295) (w 0x11dc293817b00be 0x116c38481230322 0x52e29a83768243 0xb640a5837d0c09)) (q (w 0x10cc20882a905be 0xbc04a8121090a 0x1c2c3ad83a309ea 0x77c1f1870f0246) (w 0x1b4435d845b0e12 0x172427987630a9e 0x2ec386845910b6 0xe6204ac05b0092))) (q (q (w 0x100444483df04ee 0xaa40a5861505a2 0x17c00882e50292 0x25417580750c3e) (w 0x13cc3b487630b16 0x16c27a845b0e12 0x1c3438386d1005e 0x12602486bb0176)) (q (w 0x1c4c0b185010e21 0x12405d870d09fa 0x3ac05680c48093 0x51c448405b81d2) (w 0x12d434b4075805e 0x16fc11188a6812b 0x25420e83a10796 0x1c3420283e30092)))) (q (q (q (w 0x145c3db86d10246 0xeb433640958176 0x422e88ed0d2e 0x145c20283f9012a) (w 0xbc02480bb0e1a 0x146430a407580ea 0x486091817b0a9a 0x1d404a81a70001)) (q (w 0x1a5a03ac0bb0e1a 0x1c340d688910bd6 0x148c01780490176 0x1c241d584d0812b) (w 0x90c12281490242 0x6c44488697039e 0x1c3402486d1035a 0x64403a802f0176))) (q (q (w 0x25604a85230d76 0x1b4409189250f21 0x51e1d588488243 0x1c2422d848305a6) (w 0x160403a80950242 0x48605d870d0092 0x1d423d815f0049 0x25405d870d0b02)) (q (w 0x51c01781210d76 0x1aec22e848308f6 0x160403a80950242 0x9605d870d0092) (w 0xf400a814f0fad 0x146442f80e9046e 0xbe42187890ed2 0x1261a6834f0af1)))))) (q (q (q (q (q (w 0x1d617982ef0af1 0x25618d831903b5 0x1b8205dc6ab04d1 0xe1c302412182c6) (w 0x1284300414789fa 0xbec17f87a68297 0x73e10981b282f7 0x147c25941df8412)) (q (w 0x84e2fc83748413 0xc42113c1c10471 0x21f211bc33d0646 0x97600580d90d26) (w 0x19603281450ef1 0x21520a2c8d50001 0x4f43b242778292 0xb460af84610316))) (q (q (w 0xb4e058855907d9 0xb661bb87e306f5 0x1a12177c4611135 0xbce33e867f04fe) (w 0x240a17dc17508c9 0x17ca17fc9070f76 0xe6c063439982be 0xf6e17a821087a3)) (q (w 0xb9a200c4fd0d09 0x1cc42f42f985f2 0x140431440738c1e 0x36406d85aa883b) (w 0x11960d4848288ab 0x1262010c2610041 0x195a18bc4b7062e 0x12c424a44778736)))) (q (q (q (w 0xf061cd83c088f3 0x24223dc45b0919 0x1eac45840918016 0x83627d820c891b) (w 0x1d4a192c26f0649 0x13f440c44958a02 0x57c230818a896b 0x118646e882c82bf)) (q (w 0x10220a5c4f90295 0x87c2ba440988b6 0xa2402e82d28987 0x13ee46f800089f3) (w 0x1a12283c2530d89 0x75424e45178c56 0x23dc341431d863a 0xa84182451f8cf6))) (q (q (w 0x11fc2418451025e 0xc1626c82e48543 0x26226cc06b0cfd 0xc841bd4099816e) (w 0x2c4065432186ee 0x35615a80d48a47 0x127229ac2f50ddd 0xdd4361808d020e)) (q (w 0xc6401582b5068a 0x7122a6c39b08ee 0x12c441241c58292 0x223a2acc3a70963) (w 0x121c41945758736 0xaec16184108b03 0x23740f783a68577 0x23c2161c32d0962))))) (q (q (q (q (w 0xe8c375432d88f6 0x226436c43a78dda 0x17ae22f886a8963 0x15520adc54302b5) (w 0x95c3ac45438ee2 0x17fe12b86328be7 0xb228fc7dd0a3d 0x176a016c50109fa)) (q (w 0x24640fd4601860e 0x81c0f086550bb6 0x222c2a5816f0a26 0x15842f188b7074a) (w 0x23dc1f884f30f1a 0x163c28e85f1099e 0x244448787a70b62 0xe0c1a8835b073a))) (q (q (w 0x1964327865d06fe 0xdfe33284a109fe 0xfc422781e10729 0x128427f84cf11ee) (w 0x178c22085770886 0x19743c683430296 0x83427f86590c9e 0xd6c28e85f10942)) (q (w 0xdfc33284ff06ae 0x1d9c030891286ff 0x45a1cac1530ede 0x42c29c80610022) (w 0xe540ca81970a1a 0x21321cac1531216 0x864422439d8d6e 0x21e2220c45d11c2)))) (q (q (q (w 0x16607580e700b2 0x3ec02288b50a6d 0x14ec08b84130822 0x66c2a885530a72) (w 0x5bc09d83b707ca 0x152c43d85c90f42 0x11621a885b1086 0x1b1a08bc39b10b9)) (q (w 0x1b7432380a106d6 0x1a043ea8801040e 0x2ee10d80ba8337 0x241a221c25906dd) (w 0x2204309444f8142 0x2c41cb44ff86fa 0xaa41be87b48a6f 0xdc229cc37b06ea))) (q (q (w 0x14ac15485a510ae 0x14e406180e9101a 0x14ee46a819a8a73 0x152e22282010491) (w 0x5742a5800508a9 0x10fa22ac19b0016 0x924123808f0402 0x200404e885f0186)) (q (w 0x152e04885aa8403 0x6a439e455388aa 0x66c3028457110e 0x115e400851d0b4a) (w 0xaa420a84331041 0x30c22b837d06ee 0x27442d885f0b92 0x8040a487371002))))))) (q (q (q (q (q (q (w 0x66c2a988ad0d02 0x10d40d3873c8aef 0xddc3a282a9082a 0x1724061837d0aee) (w 0x22b442d885f08ae 0x200404e819b0aa6 0x1a0410081490e6e 0xb3c164807688af)) (q (w 0x7c1bb82c9856e 0x1204313885f0186 0x152c1be809d1002 0x147439e85a5110e) (w 0x115c0c1818508ba 0x1a04400819b0402 0x8c3b2418388aa 0x2342aa40238052))) (q (q (w 0x60c01185ab0d86 0x1a02011c19b08aa 0x1fea0c1c09d01d6 0x234c38741858ed6) (w 0xb52100c7d50736 0x27c1ae42cf85ea 0xa7c34883e6813f 0x1a4073809f01be)) (q (w 0xab41bb80c30d02 0x1d3417382c10552 0x1c7c38086a90506 0x14742ec878d0b72) (w 0x1da428c885b0f06 0x2004302832906fa 0xb5639784cb0402 0xb0443983c71051)))) (q (q (q (w 0x1cc34043c7886e 0x1aa414c87a700e7 0x274194871f0e02 0x115610080230de2) (w 0xddc061885f0d01 0x27422a874d0552 0xdf438782d50692 0x13dc231872f078e)) (q (w 0x80430287370336 0x176442d87830b92 0x218a16ac8010a3a 0x21416a83350406) (w 0x66c27b84630e5e 0x18141be885b0f06 0x21623388010402 0xa0c16f81830691))) (q (q (w 0x60e100840d0792 0x27401180730de1 0x60c3a682830692 0x239c1e388290f4e) (w 0x1c7c38086a90e5e 0x14742ec878d0b72 0x146442d85c90f06 0xd6c30283290ed2)) (q (w 0x20043a183510e1e 0x1cdc0cd88df0402 0x1712011c201010a 0xf8c26981f10442) (w 0x1cdc011874510f6 0x1a0402e82f880e7 0xf5c4458283008a 0x1d0c47384cd08c6))))) (q (q (q (q (w 0x1d1443d83e300e6 0x5d41d487370046 0x200442d87830336 0x13da011c2010a76) (w 0x1cf40cd845d0402 0x249c40b40238046 0x8e01182010336 0x123a022c595046d)) (q (w 0x14142a081bd0616 0x71c0bb85cf0ba2 0x640b8813b08d2 0x604407829b007e) (w 0x16ec279854f1176 0xafc42185e110b6 0x2012039c3a3033e 0x8a042c05d0c62))) (q (q (w 0x54c19741718bd6 0x6dc0df839482ef 0x5dc2a785c90382 0x8a0c1c4f310b6) (w 0x58c322419b8d92 0x192c28085030c92 0x17430c41b789fa 0x6fe28186da837b)) (q (w 0x71e10d822109c5 0x1e6a100c5fb0926 0x430381630a06 0xb6281802c8407) (w 0x5d410184fd08e5 0x8de27e86b28407 0xb560b182210436 0x9a4436814309c5)))) (q (q (q (w 0xbe616a88cd04b6 0x96c08880bd01c5 0xbe405ec60d0f96 0xbe60a482070406) (w 0x52405ec2070179 0x13f4399430b8406 0x9ac1368902865f 0x99c3e781fa872b)) (q (w 0xbe40a482030f0e 0x95e12b823684cf 0x99e133852f120d 0x81c3df84fd0241) (w 0xbe6111864a8243 0x3a21e3c4fd119a 0x48c03581f90f2e 0x30c1cd86a70f86))) (q (q (w 0x16dc1ef8163036a 0x2c401280a1078e 0x524185812104ce 0x1ef4090c203040e) (w 0x58c09084008407 0x1b82090c30b0406 0x1ef2101c20709fa 0x99e10387bf0162)) (q (w 0x1ef2185c3c30be9 0x1e3c0c0840d80d6 0x1f0c09181f90aba 0x115610387bf08b6) (w 0x228c012846f0f79 0x81c0b187bf08aa 0x9222ac1b50242 0x15840fd80a51192)))))) (q (q (q (q (q (w 0x11e41d084130b9a 0x2f43088773012e 0x6d444b843309ce 0x81c0df802d03ce) (w 0x1f2c11181b70442 0x29427181d8814b 0x81c22a87cb0442 0x12fa052c1e70242)) (q (w 0x6dc200820300d6 0x2940da88cd0446 0x2f60b1840c814b 0x2f605e806b0801) (w 0x1bd20dfc5010de5 0x2841e341fb89fa 0x95c23d832f0a8a 0x80c05281b50242))) (q (q (w 0xcbc23d823684af 0x95c0fd827d0246 0x2f422a82030802 0x2940f4824b036a) (w 0x169c23c40bd805a 0x96c20381d9012e 0x7a410387cb0c1a 0x6da052c0a5017a)) (q (w 0x48c20082230fe6 0xcb205ec8cd0406 0x7a610384090436 0x23340f480bd065d) (w 0x127401140bd82ea 0x98426084ee83d3 0x58c22887810502 0x1fd43c041fb8f26)))) (q (q (q (w 0x80e0fd81630832 0x1e0211bc25b0b3d 0x228c100425784c2 0x6dc3f987bc865b) (w 0x1f0c197c123043e 0x81c0b187bf0832 0xcbc3df43c7817a 0xcbe10380bd02c6)) (q (w 0xe5a182c3050829 0x23fc08c802504ce 0xc5c3de82811056 0x2940908207081a) (w 0x116c1e384510226 0x58c19787c31106 0xb9a18bc1ad017a 0xbac206827d109e))) (q (q (w 0x1f0c22d83fd1106 0x1e0c2e484130746 0x6fc0e082330ace 0x58c3df824b04b6) (w 0xde2119c1ad040e 0x1ef419880a101da 0x87c2778763036e 0xa84173838b0b1a)) (q (w 0x81c0b187bf0506 0x104a076c1ad0226 0x48c1d181810b8e 0xc1415480ec836f) (w 0xff444183d705d6 0x10340db87c308b6 0xc5c01183a90466 0x4840d683c70866))))) (q (q (q (q (w 0x2f40b187bf005a 0xe3c0fd40ed840e 0x58c12b87ab091a 0xea426887c283f7) (w 0x1efc0ba8487036e 0x58c0168121040e 0x1ef2119c0bd01da 0x1efc41581190a6e)) (q (w 0x9f610388ff004a 0x1f0c091878506c9 0x8c47f802504fa 0x7ec10387bf0466) (w 0x3b40b1812105d6 0xc1c27c427d817a 0x23fc24e87bd004a 0x22543e182330046))) (q (q (w 0x1074153827d08b6 0x1efc05281fb0606 0x2f40b180ed040e 0xc1c133833c83f7) (w 0xa243c084b90936 0x15242cb86c9004a 0x48c0db81810046 0x29409083ad0f86)) (q (w 0x3b410387bf005a 0x1342052c0bd02c6 0x151c3fc84130742 0xfec241819102fa) (w 0x81c016812102ea 0x29422d81fb01da 0x2f41c78202805b 0x116c13d802d01da)))) (q (q (q (w 0x1e02016c1fb014a 0x58c12b84ed03e2 0x3b4206802d0866 0x1f2a016c0bd02c6) (w 0x6ca052c02d0442 0x29401680bd8a06 0x183401687cb0222 0xb430640a5805a)) (q (w 0xb411080bc81db 0x29605280ed04c2 0x5f431081990fe1 0x2943e540ed8302) (w 0x86c05e402d805a 0xaa413b40a58442 0x8a05ec4290856 0xb5405241118ef6))) (q (q (w 0x4c412b87fe8243 0x484466802d0f96 0x5f40e282e48333 0x179c2f2854f0f06) (w 0x103440182eb0322 0x6143c084d70332 0x4c412b844b0f56 0x4843e588cd005a)) (q (w 0x6fc01a820082fb 0x81c3df848b0382 0x135c01188c1093e 0x112c09882570f02) (w 0x4843e5802d119a 0xe8405e403582fa 0x200c175840d006a 0x1eac0c281910332)))))))) (q (q (q (q (q (q (q (w 0x112c22c813104ae 0x4843e5802d119a 0x238c1b487ac806b 0x61446081ad0616) (w 0x112c0ba87ab09e2 0x23343e584590efa 0xf8205ec02d0242 0xb40ba80bd04b6)) (q (w 0x2f609088cd0f96 0x11d40d683bd01b9 0x2f43e5802d08b2 0x10b206ec121119a) (w 0x1074360805f0976 0x3743f684b7025e 0xf8c1e585bf0a9e 0x6b4032882f0ed6))) (q (q (w 0x2334225845908ea 0x1f0c09187cb005a 0xe8410381210f7e 0xd405e83af077a) (w 0x61426b87a480bf 0x2f41de83af00be 0x1f2c466844b006a 0xe3a016c02d0242)) (q (w 0x40d3845d11c2 0x3da01ac7cb005a 0x69c134803502f2 0xb400087810432) (w 0x1e040f884ef0f96 0x81c0b3804a806b 0xd4196802d0002 0x11740d388e1030a)))) (q (q (q (w 0xd63e5802d0002 0xb4000845d0659 0x43e5803502e6 0x58c0524035805a) (w 0x1f2a01ac0350097 0x4025878102e6 0xd412d8261005a 0x1c42016c121119a)) (q (w 0x62201ac0b10eee 0x172c12484a91076 0x157c402404b8e4a 0x1a0c12481b5006a) (w 0x62c02681190dbe 0x4cc09e806d0c52 0xd602581d3000a 0x13d427580950425))) (q (q (w 0xc1c42c404b8762 0xf7c016857f0ed2 0x1c4405882891046 0x172c12487310096) (w 0x13d412381d30dbe 0xd634180350762 0x4a40378287028d 0x96c2eb86650e8e)) (q (w 0xd43b8824704b2 0x81c21f40358492 0x12e1238007006a 0x17e02586bd0bbd) (w 0xe6c38888650d05 0x1b7c04b81b510fa 0x158402585df03a2 0x1d1a032c02d09e6))))) (q (q (q (q (w 0xf041be84e909c2 0x15c17482890e22 0xaa421988e905a2 0x17f403282ef0732) (w 0x1cc43b4851d0b16 0x177c0e68035075e 0xb402f824b0096 0x12c103874e8097)) (q (w 0x14ca01ac249006a 0x12a4011404b805a 0x1962ba802280bf 0x8a036c02d1071) (w 0x1264011406f8632 0x2961d58022812b 0xea205ec7710045 0x121c0ed40dd890e))) (q (q (w 0x48601684ce81ef 0x11b2094c31f0045 0xb426e412f805a 0x4ce016839e8263) (w 0x76209ec02d09bd 0x7540114163890e 0x5ce016860e82cf 0xeba0bcc7770045)) (q (w 0x208c011417d890e 0x666016856e8313 0x14720d6c3150045 0xb427941b7805a) (w 0x716016878c837f 0x1da20e6c02d1085 0xb442d41d5805a 0x76e016823883b3)))) (q (q (q (w 0x217a0f8c69f0045 0x16d401141fb805a 0x84e3a580228407 0x8a119c6cb0045) (w 0x121c22242398cda 0x95e243874e848f 0x7ca130c3dd0045 0xb43ad41f3890e)) (q (w 0x9a6329802284cf 0xaaa13bc4871125 0x1ec4011427b805a 0xa1e433802284fb) (w 0x8a150c5150045 0xb430242a789d6 0xb4624387288557 0x12ca16ac48711e5))) (q (q (w 0x129c01142ef890e 0x13e0278022860b 0x8a185c02d10a5 0x2394011431591fe) (w 0xc660168586862f 0x68a18fc9170045 0xb429341a3805a 0xcc601684da865f)) (q (w 0x38a1b2c02d06d5 0xb434a40e3890e 0xe2e24384ae86d7 0x421cbc02d0ae5) (w 0x11dc0114011805a 0x43608680228733 0x8a1cfc02d0fc9 0xb442841d383a6)))))) (q (q (q (q (q (w 0xea623c80228743 0x131a1d5c7b90045 0xb411343af890e 0xbe016802e844f) (w 0x1faa0cfc02d033d 0x14f401143c1805a 0xf5e0168506878f 0x8a190c4870641)) (q (w 0x153401143dd8ab2 0xfee016881a87c3 0x8a06ac0d50045 0xb41b3431d863a) (w 0x10062f9802286cf 0xe12203c5ff0045 0xb44904385805a 0x104e016851e881b))) (q (q (w 0x8a161c2c30045 0x207c01144198a86 0x10a62438876883b 0x1ca215c02d0a71) (w 0xb40bb4073805a 0xb6016818282ef 0x8a0c1c4870411 0x1bc43e40218042)) (q (w 0x6860d0800c8047 0x8260ec83a30ac9 0x10fe37682670dd5 0x1b32222c3e51175) (w 0x112e37686eb0f66 0xd02228c1c107f5 0x87c00643418736 0x87c42344558432)))) (q (q (q (w 0x66c047831688af 0x1da109c21308d3 0xbdc36d8619035e 0x4ca03bc6d505ea) (w 0x1340238077107a 0x80c3cc8283054a 0xdf415483150542 0xdd40bc82cb0502)) (q (w 0x8cc037839b0312 0xeb4109819b02ce 0x4343cc88fd0daa 0x1bc1cd82cb0542) (w 0x1b54109819b02ce 0x36c1508260808f 0x11a086c21300ef 0xdd2023c10d03e2))) (q (q (w 0xe6c109804700ee 0x23420e404780de 0xdd402882a10f32 0x146037839b0732) (w 0xe5c37087790e41 0x14b429587a10b4a 0x195421688370866 0x35402786cd0cde)) (q (w 0xda4046879911fa 0x274150805106fa 0x2941ce82a3083a 0x1de037839b008e) (w 0x1a4031851106b9 0x1e0c17082e905da 0xd6419840d58a62 0x16942fe8133110e))))) (q (q (q (q (w 0xe4c37081b7021b 0x106436688370caa 0x1b4c06a89070d6a 0x1441be86cf0d16) (w 0xa5c205809d0506 0xaa410180a5052a 0x19bc05b863500f6 0x25424f8047020e)) (q (w 0x1dc0bc82b50d86 0x1bc150839b083a 0x1d8c41b866e80ef 0x2741be813d0c06) (w 0x195412a839b083a 0xa3c1c786e1071a 0x1b541018047075a 0xdc33740d580a2))) (q (q (w 0x35424f8095036a 0x1b3c34586d30d9a 0x1b841c6865500de 0x11c1d6828f071e) (w 0x1dc02886d50406 0xbfc0c786b4806f 0x218402782a9009a 0xdc048866f0f32)) (q (w 0x1bc03b83ad07a6 0x80c14182a1008e 0xde1cd841d013a 0x1b6c35a87570cdd) (w 0x27401b88950762 0x11c028837d083a 0x22c07b40378736 0x11e12280e103d6)))) (q (q (q (w 0x822028c0c90cf1 0x6d41e34077886a 0x2461b280008117 0x13dc08a811307a1) (w 0x12b42b840d591ba 0x221a070c115078e 0x14432f418986fa 0x70412582630616)) (q (w 0x1ba436a80e10f56 0x44c08a820709c6 0x6dc2d2888680a3 0xa9c4328696831f) (w 0xf0c1de80f1008e 0x6d406b82070daa 0x44c12c88470b46 0x18fc0cc40f1822a))) (q (q (w 0x168c0da884701e2 0x63c1be83870cbe 0x81c36a81bf0ac2 0x45408980510d66) (w 0xf5c40940f18e3a 0xb4424a877507de 0x1be434c83b30e4a 0x20a444e813b0bfa)) (q (w 0x38437481b70bb2 0x1acc21a820701e2 0x1c7408a811300a2 0x6be31f8678831f) (w 0x15840c782230956 0x38437486d5037e 0xf620c7c20701e2 0x204438b811908be))))))) (q (q (q (q (q (q (w 0x6fc2f885610ac6 0x237439282d1036e 0x1ba4070818f0e32 0xefc1de871d01e2) (w 0x38602882070daa 0x21341d1830704f5 0x1acc13c84a1018e 0x116438c84f500a2)) (q (w 0x38406a845b0eda 0x14626581150226 0x1584028808b03f1 0x116c3b68123037e) (w 0x81c36a81150226 0x38406a845d0002 0x7f2028c2230e4a 0x6fc2b08123035e))) (q (q (w 0x454089845b0eda 0x38406a845d0d7e 0x14602882070daa 0xa02045c85903a9) (w 0x1441c740c780a2 0x36028800c81ab 0xe32004c0510011 0x14432840e180a2)) (q (w 0x44e028883a81e3 0x149208ac0511089 0x14419b418f80a2 0x7ae02886ae835f) (w 0x130a101c0510fed 0x1441ee425580a2 0x616028818484c3 0x68205dc0510175)))) (q (q (q (w 0x14422a41a180a2 0x9e60db85d880a3 0xc8c04387a90621 0xec03482890116) (w 0x115a01dc17303f6 0x51c34240878432 0x162c1ca867284f7 0xd5431c428183aa)) (q (w 0xa0435c81a70882 0xe6c10086f708f6 0x22a140c40b0d4e 0xe6c11186f703ea) (w 0x9ac14087030d4e 0x54c0cf408b84de 0x1b8c138826d0002 0x52416282e883eb))) (q (q (w 0x69c0ea819f0b16 0x9b4135808b03ea 0x1bda045c45b04e2 0x240c33941f58736) (w 0xa562fc80948503 0xa8e0d3821f0881 0xbdc37287bb05c5 0xa96136826b00ba)) (q (w 0x15a4343841f0ab5 0xdbc12f811507fa 0xa8c31c82a50c3a 0x22c37e845b034e) (w 0x20dc0af86e2822b 0x167430e87630352 0xb4c1e6805700ba 0x7d4137826b0162))))) (q (q (q (q (w 0x22c37e81150cb2 0x240c3f38638822b 0x45435c800f00d6 0x1bf442e826d04d6) (w 0x1872007c6730116 0x17417583e308ca 0x16ec17482e10792 0x2c42f685990f06)) (q (w 0x1bdc138826d04d6 0x22e339800f0df6 0x16f42c5826d0501 0x9c435c8123079e) (w 0x3e00786fb04d6 0x3c22e88a30115 0x7643c1874c801f 0x3c37f826d04d6))) (q (q (w 0x3c10386ce801f 0x1162888044801f 0x123c1418307068d 0x4dc000408b8792) (w 0xa44037834a822b 0x10402a415f8736 0x7f20d4c00f00da 0xf22093c0ad024e)) (q (w 0x6620fac3eb0532 0x1d5434e425f836a 0x1c22135c0f901fe 0xb3c0b9426d86c2) (w 0x9c61a9862c84df 0xba428482f11119 0x5cc2c580ad05ca 0x1eba140c00f03aa)))) (q (q (q (w 0x5c2152c0b70736 0xa60af80290522 0x1414286811f1021 0x7ec3f480ad007a) (w 0x14643c38251049a 0x7540e2830b044e 0x1c6c352807b0382 0x364377867f0186)) (q (w 0x1b6c39680d30cc6 0x19208fc00f040e 0x1a40224065811a 0x14bc2cb826500c6) (w 0x19438680b10922 0x19fc06186a500f6 0x3c08f82070db6 0x11633f80c30096))) (q (q (w 0x14643f484d909f5 0x364377867f03aa 0x11602280d30cc6 0x7ec05882070db5) (w 0x19fc022839b0e1a 0xe6c01140458186 0x6dc08687408047 0x21f420587510222)) (q (w 0x127c19980c7052e 0x2dc0478645012a 0xb2c38d800b062e 0x4a4022837506fa) (w 0x196108804b801e 0x166007805902f5 0x1e410e81430365 0x16431280ef0066)))))) (q (q (q (q (q (w 0xd3402b841b01c2 0x5cc0fd851905d6 0x1c6c35281d50556 0x2c433f86ef06fa) (w 0xdd4025870d0cfe 0x1b6c0328129008a 0xcc02586708067 0x109c1244033840e)) (q (w 0xcc00380bd03d2 0x2c022812906f6 0x4a4022800b10fa 0xe6c11182108067) (w 0xcc1cd86710066 0x19fc058825e8067 0x842025c39b0e1a 0x12c36d81cb039e))) (q (q (w 0x79c0b1404b8736 0xd1410881df0066 0x25c003800b0d86 0x1b0c1a240598096) (w 0x12c04b800b000e 0x19fc26c83ec800f 0x4032c1d50a32 0x235438681d10db6)) (q (w 0x11404b800b10fa 0x1e00380590096 0x92412284610ce1 0x12e00380450736) (w 0x91202cc3510e7d 0x16203cc045000e 0x28c36d8645042e 0x274464870d0162)))) (q (q (q (w 0x75428c867f06ca 0xd3415c857880b3 0x1a421c82b7018a 0xfb4248834f06f2) (w 0xe6c025870d03e6 0x155436d887d0cfe 0x146402c8001040e 0x1a9403d800b03aa)) (q (w 0x1e411480330e36 0x1e2025c00f008a 0x1ff202cc1b303de 0x15c31284630256) (w 0x1940b988050002 0x19fc05881d50a32 0x2c419e826500b2 0xc1c33f82070db6))) (q (q (w 0x166c025831b0e1a 0x1cd2025c00703aa 0x7040cc40598746 0xcc02586ef00cb) (w 0x1e633f870d0162 0x84403c81df0db5 0x1914050819880f3 0x1ee36d81c10cfe)) (q (w 0x1894000824b117d 0x106c344806d0616 0x70403d80990136 0x75428c82070db6) (w 0xcc02586ef008a 0x1e418d80070cfe 0xce007868c800f 0x143a001c00f0005))))) (q (q (q (q (w 0x3c2884045801e 0x1e6007875c8097 0x1e9a03dc00f081d 0x3c2bc408d801e) (w 0x25e0078272812b 0x142204cc00f0a09 0x3c457409b801e 0x2de00785c28147)) (q (w 0x1622062c00f02b1 0x3c48740d3801e 0x3be007891081c3 0x182086c00f02a1) (w 0x3c02a4061801e 0x446007887880ab 0x34208fc00f0701 0x3c25a40d1801e))) (q (q (w 0xbe007802e8257 0x37a02dc00f00b5 0x3c02440df801e 0x1d600780748093) (w 0xb207ec00f01f9 0x3c039402d801e 0x27e007809e80e7 0xea0a1c00f02ed)) (q (w 0x684420400f801e 0xa0c17f80010b96 0x19fc1cf86250682 0xaa4026837d03a6) (w 0xdec1ba809d009e 0xa8434d83170b5e 0x1e003806f0736 0x91a01dc39b0fdd)))) (q (q (q (w 0x9ec326404d840e 0x566037837482a3 0x3120afc31d0425 0x30c036416382da) (w 0x5c6160804882db 0x2ae05583390146 0x10aa0bbc0990a19 0x1cc104417b85ea)) (q (w 0x68617682aa80e7 0xbb417282bd0555 0x2d20d9c1d50b16 0x2841b2409b8136) (w 0x199c1bf8662816b 0x73e04e81fc8397 0xa1a0e8c28f018d 0x20e9c107020a))) (q (q (w 0x43c0e94187830e 0x87c10c85ee821f 0x1400f82c883bf 0x1d341418349017e) (w 0xddc1ba82a90636 0x15c31180c3034a 0x2843af86e503f6 0x14642c5837d0cfa)) (q (w 0x1cd417a81d50556 0x9d410386d9124e 0x2da00fc1df0c86 0xe6c13a41ef80d2) (w 0x19f200fc1df003e 0x1b640ea8519089e 0x40ef8643040e 0x64133401f803e))))))))) (q (q (q (q (q (q (q (q (w 0x10c0cf4017802e 0xce405140198082 0x4fc0f540a38152 0xd940b9800100ae) (w 0x18b403e813f89ea 0x124c25e8053042a 0x14a0efc39b050a 0xaaa0f5c8251186)) (q (w 0x134c06a840307b6 0xa140ef81eb06fa 0x12aa0efc39b0926 0x1584103863500fa) (w 0x14a0f5c39b037e 0xe6c249820b042a 0x14e09f805283e7 0x1f424880c30fa6))) (q (q (w 0x7ac27281f30c6a 0x18ec31681d50a32 0x68404a413f8736 0x5cc03480b701de) (w 0x18dc103807d03f6 0xd3c1a6862f0c7a 0xe6c31681df0c76 0xc141b687d28343)) (q (w 0x6840f9807d00a6 0x4fc1cd84930c5a 0xe6c105802480a7 0x124c1a980250166) (w 0x352029c0530736 0x2ce16183ab07fe 0x20c209fc11903f9 0x5c444341a185be)))) (q (q (q (w 0x3e40c041718146 0x125c0a841df81f6 0x1ab4007873083d7 0x28c02441f386a2) (w 0x14c10c82928147 0x14e02982230736 0xc5c065420b91aa 0x2172108c09d0162)) (q (w 0x1842ab421580a6 0x14c49340618392 0xbb41c18132842f 0x1d8c2c58084843b) (w 0x21602981bf03aa 0x13da122c20b0001 0x93622f824b80a6 0x169405b821d0091))) (q (q (w 0x5cc0db81fb00d2 0x1bbc17a856c84a3 0xbdc042425f8de6 0xedc1dc8828810b) (w 0xd6c1ab809484cb 0x14c3534095843a 0x9d602988de84e7 0x2b4075427b8002)) (q (w 0x5cc0f781fa850b 0x5660ac80ca83df 0x1ea01cc0390001 0x97c2ec835706b6) (w 0x1bbc17a86e7036e 0xaec21b812e80f7 0x8b43008374825f 0x12840a5813106fa))))) (q (q (q (q (w 0x2116c0530186 0x11f40824217842e 0x5ea082c05303d2 0x84c291417b80a6) (w 0x221c1be83e083d3 0x99613c826484bf 0x34a034c0690509 0x3aa069c0cf019a)) (q (w 0x16142d687630c62 0xdca075c0530b4a 0x14c09c427986fa 0xa1640380008273) (w 0x87405780b70091 0x1a9438d874104a2 0x14c189884c850f 0x7542c5826e8527))) (q (q (w 0xeb4150810484df 0x1bc443825f06fa 0xa240b8800e820b 0x1b9c37586ef0a6a) (w 0x7542c581b70b4a 0x5c60e285b904d6 0x3fc350891d0d61 0x87405140ff81f6)) (q (w 0x1a2c370847104a2 0x6dc2d286d30d9a 0x18d2051c1d50b16 0x229430c42518446) (w 0x11c417b845b07f2 0xe2212fc20705d6 0x99401688870652 0x1dbc08d816f033a)))) (q (q (q (w 0xa0415783190fbe 0x33c2c185a10aa2 0x6cc3f480b70222 0xa1403581df00da) (w 0x169428c854f005b 0x6dc0ea81bf010a 0x29c05883c50382 0xf8c090416f815a)) (q (w 0xbac29a845b114a 0x1a3c37384a10256 0x354440412b86b6 0x14c141828f1206) (w 0x30c09586f50692 0x9d4000813700da 0x16942f8858b0c36 0x29c0db81d5010a))) (q (q (w 0x5bc379809d015a 0x4ae02980b10196 0xd141a4831303a1 0x4fe09f818c82df) (w 0x430d8463034a 0xd943c3805700ba 0x5ba02ec1c502e6 0x19402e416f80a6)) (q (w 0x2c406583170256 0x9d4048405d813a 0x704016405d80ba 0x153c0db85a5078a) (w 0x75428c8069037e 0x18da016c0cb010a 0x28401680658446 0xb602e80b1014e)))))) (q (q (q (q (q (w 0x14c016836509f5 0x403581730422 0xdda016c05311be 0x1fa406186550722) (w 0x9d4000850b00da 0xd1418d87990566 0x75428c843b02de 0x176029809d040e)) (q (w 0x1b3402e844900f9 0x1b8202ec02d040e 0x6f404a86550f8a 0x5cc0f788370002) (w 0x169428c805d06ca 0x1b4c36f81b703aa 0x81c016868b0d9a 0xdf443f80e880d3))) (q (q (w 0x3ac2c681330ec6 0x201c000850b1012 0xa0c18d87990566 0x10ec0b78349068a) (w 0x216029825f040e 0x3041468013017d 0x25c06f831b0af6 0xa0c14c82bd0682)) (q (w 0x1e0c194880905ca 0x241c07585310266 0x21440380010a16 0x132c36983c5066a) (w 0xb4103806904be 0xd4c128401380ba 0xb403480130196 0xe4c1024013840e)))) (q (q (q (w 0x84c05180ca805b 0x9f409481d680bb 0x1a61a886df0752 0xe4c016886f06ed) (w 0xc1c13c408580a6 0x8bc154848f1016 0x12c403b88310462 0x17402980c30dae)) (q (w 0x6dc2fe86db003e 0x7343fc81c50bc6 0x81c3708013075a 0x18d411186de8123) (w 0x9fc10e809f07ca 0x1b5c00f807702ae 0x81c36d868b0da6 0x4c0db85d90b4a))) (q (q (w 0x7ec074805d002a 0x75428c86e10122 0x1760098207075a 0xf040cd827d0f3d) (w 0xc1c118849f03ba 0x98c351808509de 0x30c06486550726 0x14c10381cd0ff2)) (q (w 0xfc02580488123 0x25e10481a3057e 0xcec0f287610775 0x8d4247848b0612) (w 0xfa409780488147 0x17a405181bb0a1a 0x55c0a780990096 0x6dc2ec80a9012e))))) (q (q (q (q (w 0x146c0e285e30b72 0x13540e687f9037e 0x75428c80e9002a 0x27c04d409783f6) (w 0xafc040803f0137 0x1b4c10481db082e 0x7343fc82070d16 0x75428c80e9002a)) (q (w 0xfa40bb409f83f6 0x122c045808303ca 0x178c2dc8235091e 0x2740df851b038a) (w 0xbc1f4853e8117 0x22c04081bb0456 0x32c04f8157029e 0x4c36b84b1012e))) (q (q (w 0x16e4103868b0da6 0x3a400a809d038a 0x14c0fd81d50a32 0x8403480ca805f) (w 0x174048802f0426 0x1b6c009801f075a 0x88c3984021840e 0x190421a822d005f)) (q (w 0x6dc2fe80130e66 0xc3a02ec1c50bc6 0x1a6247848b064e 0x2dc2ca805d0746) (w 0x178c05880ad0142 0x3fc0e080cd038a 0x1760e287870956 0xc3c2c881270005)))) (q (q (q (w 0x123c2458865064e 0x17439686a50746 0x7142f187870382 0x17606680cf0026) (w 0x22e009802f0c81 0xa1c05880ff001d 0x32c1a883530116 0xeb4103805d0426)) (q (w 0x840db85a5003e 0xfc4090405d8026 0x93c286802f0942 0x1cb438a87330c82) (w 0xc2c880690746 0x5ac07d81570132 0x84c1b581c1044e 0x178c0db85f1040e))) (q (q (w 0x221a017c0cb038a 0xba045c04b01de 0x7ec05380ad0142 0x7c1d6805d0922) (w 0x4c01081d50a32 0xddc1668452805f 0x1f24016c393005a 0x17602980c30026)) (q (w 0x123c183818906e9 0x6dc2d281c10746 0x24602981c50bc6 0x25e07d80850c9d) (w 0x84c06580b1001d 0x32404b82070122 0x3e0e687f90186 0x174007802d0835))))))) (q (q (q (q (q (q (w 0x14c0618013075a 0x86410f876c801f 0x164403483a30c82 0x89c07d81570006) (w 0x178c10382130382 0x2b405080cb038a 0x3c24881fb014e 0x840ea8519005e)) (q (w 0xe00f8013075a 0x1f641d2400f8416 0x2dc2d9859500d2 0x102c06680e503be) (w 0x2b40df854f0bc6 0x70400183650162 0x3c00081c50f0e 0xe007800100da))) (q (q (w 0xc010c21106c9 0x221a001c00f0002 0x4061850b09fe 0x16942c5806d00a6) (w 0x1b6c00081b703aa 0xe0078003040e 0x822007c053124e 0x214399402d8f9a)) (q (w 0x48c38a87c90286 0x704061884b01f2 0x7143c3815308a2 0x7343fc81bf0a9e) (w 0x8600080210026 0x4103850b0fbd 0xd94024809a805f 0x1b4c06780cd016e)))) (q (q (q (w 0x1b5c10482bf0d16 0x1b4009820702a6 0x67c2a7802f024a 0x40a984b1037e) (w 0x81c00980210dae 0x4f41c18048805f 0x34c127831903c6 0xe843ef80790326)) (q (w 0x1b5c0008619104e 0x17f4067868b0da6 0x153c0ea8519036e 0x72418c4049837e) (w 0x155c0ce810904a6 0x444022811d0aa2 0x39405783a10fbe 0x334067868b0dae))) (q (q (w 0x6fc2a780370196 0x7343fc80850dc2 0x30c06486550026 0x1c4483820702a6) (w 0x1fe404286e10092 0x32c0ea81cd0a32 0x30c0648655006e 0x54c0098467040e)) (q (w 0x12601780210002 0x2040f0806101d1 0xfec1c281fb0a32 0x1a2c017804903aa) (w 0x7c00780010042 0xc42e8003040e 0xa6408f400380a6 0x14d444380d105ce))))) (q (q (q (q (w 0x162c0db85a50dce 0x12c07286ef03aa 0x6436680a7015a 0x3e34786ed074e) (w 0x67c20881c302c5 0xddc18382a9091e 0x1b34443837d06ea 0x7142f181b70b4a)) (q (w 0xe9c37781cd0ff2 0x1bb41038173002e 0x14c00980030dd6 0x1bb41d38019001e) (w 0x5d40018013040e 0x5c40ac400f8186 0x6dc2d2888706fa 0x3c02980c30dde))) (q (q (w 0x1bca007c0030026 0x154111808d06b6 0x221c031832910e6 0x1694376868f0dce) (w 0x1bbc0e687f9036e 0x18dc0ea851901d2 0x1b3400781fb0142 0xc00983a7040e)) (q (w 0x3c24880cb0426 0x75428c83ad0d9a 0x3e0018013040e 0xca010c07700e5) (w 0x7fc03381c30372 0xbe0e2878702e6 0x8401780a100c9 0x10fc22283e90de6)))) (q (q (q (w 0x1bb434786e70896 0x1b3409181c50b72 0x8600986eb040e 0x1b3400983ad03d1) (w 0x4010802f840e 0x7f400186ef001e 0x1bac00780010246 0x81c0e287870d9a)) (q (w 0xba007c0030026 0x1bac09181fd0006 0xc0e287870d9a 0x3c10b8013040e) (w 0x67408f840c8043 0x4ec068804b0aa2 0xcbc00c814d0352 0xa6c09b806d0022))) (q (q (w 0x1b9c091844b087e 0x16e437686eb0d1e 0xe9c0078467038a 0x29c05680130042) (w 0xbe10380030d9a 0x18dc01782a30001 0x3c10386cd0142 0xb445d402f8006)) (q (w 0x6340c581190292 0x4dc000845d034e 0x84017817300ae 0x7142dc86ed0dd6) (w 0x3e00780130006 0x1040b4804502b5 0x2b40728011065e 0x12c0864021814e)))))) (q (q (q (q (q (w 0x184c0d983290086 0x1a3c37380e5110e 0x1bbc007840b0dd6 0x7542c581b70b4a) (w 0x1b3405380ad0026 0x1ea016c2070006 0x12c11186f3012a 0x1b9c01680e900c6)) (q (w 0x3c20586eb0d1e 0x75428c81b70b4a 0x18dc05380ad0026 0xc10386cd0142) (w 0x3a402186128027 0x4dc0a2402d80c6 0xc007801302e6 0x45c007401380a6))) (q (q (w 0x1b3405880cb0026 0x4fa017c003040e 0x4c22c86cd034e 0x15c0e28787001e) (w 0x81c001802f02e6 0xc0178173022a 0xd7c043862c8007 0xc46c400f8d06)) (q (w 0x4c001800e8027 0xc1c262819e8007 0x14c0e285e3091e 0x4e0298376801f) (w 0xb2a017c05306e1 0x14c455404180a6 0x126029887c8087 0xc7a02ec05311f9)))) (q (q (q (w 0x14c0d7406180a6 0x196029847c80c7 0x23ea013c053004d 0x14c12e406780a6) (w 0x1c602982d880d3 0xaa039c0530641 0x41c080402b80a6 0x1e60ba816480a7)) (q (w 0x203dc15d0001 0x5d40a0408584ae 0x2360898000810f 0x1a2048c1750811) (w 0x5d411b406982ea 0x601a8000812f 0x31a01ac1750271 0x1cb204cc5810526))) (q (q (w 0x111c1fb405980b2 0x27e21e877e8137 0xd2051c06f02f5 0x8a4001403587fe) (w 0x2be19680028153 0x2de001825b0305 0x221c16f805b023d 0x2de12280b68183)) (q (w 0x10541be82a900cd 0x1cc439984350296 0x6d41c5800f0746 0x7642e480d70b46) (w 0x32600181c50bc6 0x32e39880770e8d 0x1b8434286b10181 0x1dc0cf87610772))))) (q (q (q (q (w 0x6dc2d283a30412 0x7642dd81bf0ec6 0xcac39940c186b6 0x16a060c0c1019b) (w 0x2540a3819f05b6 0x1c6c33f874100b2 0x169406086db0d4a 0x16e0df8763036e)) (q (w 0x72c02d80cb0e7d 0x2560a4801f0192 0x312060c5dd0005 0x3a40b9807f0032) (w 0x6440b4818700ae 0xbcc1b38119003a 0xe8c1f284450ec2 0x6fc3b181b70bb2))) (q (q (w 0x33405481d90b76 0xd5c04f401d80b6 0xd6c1ea81b90a42 0x1641c582d5043a) (w 0x7436d872d0e82 0x16ec0db85fd0b4a 0x83c0e285e303b2 0x169400f80c10396)) (q (w 0x91405b8095036e 0x9b41d1800e803b 0x35c11185a3036a 0x71c001405b8006) (w 0x12418d8276812b 0x7c06b825900b6 0x16e001807b0292 0x2ec28b80f50c95)))) (q (q (q (w 0x30c11f80e907ea 0xdf40cf82a90026 0x1b8439988870746 0x6fc3b181b70b4a) (w 0x198204fc0030292 0x27c05bc0770656 0x1d7c322409f8292 0x67c0a382db0446)) (q (w 0x1b6c3a080590cc6 0x52404a805b013e 0x91400f81bf0ec6 0x17a202cc01d11b2) (w 0xc1c0fd812d00aa 0xaa4009802f0186 0xe8c1be8329033e 0x1ac43998887005a))) (q (q (w 0x1d8c0db85a50dc2 0x178c0ec8783037e 0x122017c0b7038a 0x172c12480850852) (w 0x28417c40498006 0x29c04540558dc2 0xcac00a86550cba 0xbf40a38660802b)) (q (w 0xf421a801507ce 0x17642d2802f01f6 0x88c3224015836e 0x15400a86db0142) (w 0x12406180e903f6 0x7c02c80c1012a 0x9140df876311b2 0x1a1200ac01d0996)))))))) (q (q (q (q (q (q (w 0x584001401d80ee 0xbe05e8002803f 0xa01ec0db0005 0x35c001404981b2) (w 0x166120800280ab 0xa02dc2590005 0x92400140778486 0x1ee03d8002810b)) (q (w 0xa045c25b0005 0x17c001409582ce 0x27e410800280bf 0xa05bc2390005) (w 0xf7c001404d809a 0x2f613480028177 0xa062c7d30005 0x4d4001405d80ba))) (q (q (w 0x18603080028193 0xa065c0a901a1 0x38c001406780ce 0x33e3058002819b) (w 0xa034c0690005 0x110c00140d1848e 0x35e200800281a7 0xa06cc4070005)) (q (w 0x2a407e40db8f5a 0x38e100800281bf 0xa04bc0970005 0x11c00140018002) (w 0x3962fd8002808f 0xa01dc03b0005 0x2a40104003800e 0x20c258848e800f)))) (q (q (q (w 0x8a010c0a70102 0x7ca02cc19b00b2 0x943cf879d0162 0x5403d80590103) (w 0x63a02cc245075a 0xeb405b807b8442 0x16600a824500b2 0x57c119802b03a5)) (q (w 0x1694082402b80de 0xeb4001815f036e 0x20405b82608107 0x5412283ad0106) (w 0xe602b80388103 0xac26481f100c9 0xae11982a700de 0x1405f822501e1))) (q (q (w 0xba002c023062e 0xac002803d0542 0xeb40af819b0466 0x160408015048a) (w 0x7aa000c3510001 0x406180550922 0x940df879f0ec6 0xfb401c81fe8003)) (q (w 0x8e2b087630162 0x1b6c370832b0ca9 0x2364060808d0046 0x8e042805f036a) (w 0x2364073822300f9 0x8c06181bf0ec6 0x405b81bf004a 0xeb402c8081000a))))) (q (q (q (q (w 0x61038015048a 0x12c437088f50911 0x610b8000800b 0x19f200ac81d0e61) (w 0x3da00ec67b003a 0x7433f402383ce 0x613d8000803b 0xae094829500c1)) (q (w 0x7643c7836301d9 0x10a404788c88073 0x15e06d80e301ee 0x1c4009802705ad) (w 0x40c067803100e6 0x6ac212801f01ee 0x40a480570072 0x124a009c24b031e))) (q (q (w 0x63c10f80130076 0x92c17d824b084a 0x14a2009c07b0002 0x344042808f1192) (w 0x4c04280f10852 0x21411080f0804f 0x662009c013004e 0x7143c381f90afa)) (q (w 0x5cc00380e8804f 0x6140058078800f 0x36c045820301ee 0x854009400b8176) (w 0xe611286408063 0x201dc76d016a 0x1a005c0130016 0x1e3c0ea851903be)))) (q (q (q (w 0xedc085400783b2 0xe8c3d9804507aa 0x840568155029a 0x5cc0ef8011000e) (w 0x178c0ec85bb0f1e 0x7143c381230bee 0x8ea022c00100d6 0x2b409d81550096)) (q (w 0x5cc19780110042 0x48c1e581c50bc6 0x1ac025c1d90b76 0x11435680150e72) (w 0xc3a00ac00108ce 0xa7c1f985c10b1e 0x7dc09083c10646 0x12840db85f10236))) (q (q (w 0xcc09d8120808b 0x1142fb817f0302 0xfb401080ad008b 0x17c40ea851902e6) (w 0x1e1c0ec878f036e 0x1cac38a81c50bc6 0x1cc4399806b0942 0x562338001002a)) (q (w 0x5c21e803f02ed 0x5e0088209033e 0x70c00b828b0065 0xf542b5848b0bee) (w 0x19f434287c10246 0x19dc33d87dd0d06 0x7642dd80150cd2 0x40e285e30f0e)))))) (q (q (q (q (w 0x4c41638324802b 0x22406f81e10686 0x49400d8266802f 0x5cc0748019002e) (w 0x122c2fe81d50a32 0x16ec0fa81c50bc6 0x1b6428581b703b2 0x1b8425886df11ea)) (q (w 0x1b4c36b866f000a 0x7142f180150d16 0x2c00980010062 0xebc14182b0800b) (w 0x2c401288c911ae 0x7f40008123013a 0x7143c381d90b76 0xe200ac0010246))) (q (q (w 0xea00bc1730142 0x140058001002a 0xbac15482e4802b 0x6440a487230862) (w 0x19ec22c832f0022 0x26405580248033 0x22f439182eb0556 0x19dc334844d06c6)) (q (w 0x540ea858b0032 0x5f4009800b000a 0x108403140218002 0xbac1818151010a) (w 0xd8c45e872308fe 0x6401081ff036a 0x7540e2858b0f0e 0x19ec4238123080a)))) (q (q (q (w 0x5f40008459002a 0x5600980050016 0x77c00383a30095 0x119c03581d90f1e) (w 0x1db2003c0010996 0x40358007002e 0x4ec0a6809a800f 0x26200bc32f0022)) (q (w 0x104421984850602 0x175445e82df004a 0xa6c19f801706c6 0x1f043d9856b07c6) (w 0x19dc33d867d0d0a 0x17242f180070cd2 0x540ec81c50b76 0x132c00584670002))) (q (q (w 0x174a003c013000a 0x31400280070442 0x25c0f6829c800b 0x2e40a81d8800f) (w 0x12009c06d0cdd 0x104a00ac00102da 0x17c400a867f0436 0x104a00cc215036e)) (w 0x17c433f818f0442 0x21836e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(1,131955824672880),(2,126456052269171),(3,1139542662825025583),(4,12080971911),(5,26391433527310),(6,12080971915),(7,5682115147490138669098),(8,463901001343385614),(9,100059182391322),(10,126456051949599),(11,1338197176192772320601281808523540557876969486),(12,9298217485518098571379),(14,76171182126845782951018526),(15,15771984011),(16,76171182108803900409536542),(17,100067571810419),(18,14362787926),(19,1035911480870322223),(20,1058472920454586482),(21,1116996623383289970),(22,1504359513288073227),(23,98415552807026),(25,264949393471234821048244518918),(26,9187519004480523280431),(27,118209714733110),(30,1269899),(32,14094540954),(33,968389380820631698),(34,1267245035125516594835816994298077087404946724019906842426029639843846),(35,66497856874319423049252979),(36,1269907),(38,93468824322163),(39,118208976740466),(40,1253515),(41,74962256325246104122769542),(42,1286299),(45,1548445),(46,15772303499),(51,14765605021),(52,15704678447),(55,14430134386),(58,1837530777085706321),(59,12617924778),(60,128654337196079),(62,117659959230487),(67,71939609680754869359657007),(69,2072765),(72,623997044324487282064853745711),(74,12013690994),(75,139103925846063),(79,16980476124),(81,968336599630995470),(82,129208120270962),(87,2072814),(89,139104932913266),(93,16979935386),(94,103364428980338),(99,14228750536),(100,1548318),(101,1254504712646430900230),(102,846776797584769139),(105,16174522513),(106,16980353224),(107,12147966066),(108,12148097138),(110,15705333875),(112,1824026575273435208),(113,2072790),(114,2072729),(129,94018043199622),(133,14905419600110310195234),(135,9298275986130812846194),(153,23623073872),(163,8389263389),(168,138548934737950),(183,127008023085206),(185,2080555022),(188,118211057238130),(189,115456304472078),(199,12080996520),(205,124259243802738),(208,109412398870107956041015311),(214,1139534964968824946),(219,413),(223,432),(226,420),(231,170434436194342),(234,428),(236,424),(239,166029410197518),(259,183),(262,563013732679901276),(266,1974507),(286,1071985919098724522),(293,238),(294,1925351),(298,1253511),(307,517972787932479526),(311,62128245694478),(312,10201260062),(313,1974503),(336,14429511794),(338,14429659283),(362,9298239943588489093232),(375,76473708756678421285077107),(390,1085498363892047953),(395,14429634674),(405,8389533725),(407,463901001410535438),(415,13651153627726985224245),(433,9664061455),(434,3154370582),(470,15705358563),(474,29922832695026112912244742),(480,63779392602162),(490,13208413748962376736809),(496,129207381975154),(502,1288077325875011598),(535,118211594469526),(564,124259243548786),(568,131953609809974),(587,16106790942),(627,130304208887976),(645,100059182391311),(649,15089887040847405711394),(652,3514655),(656,1711436585663037469),(679,3547439),(688,3547447),(709,3514703),(713,80273610948638),(724,3514721),(733,3481959),(740,3481963),(751,1116972981198831736),(753,3449203),(777,183626025746446),(939,508957338582114326),(945,3547423),(963,3449143),(985,108203104088588605979025455),(992,1053905541636317214),(1006,1135043453391888414),(1028,1504246260704862239),(1082,16175128791),(1091,23623245916),(1116,14362288158),(1124,14430126230),(1132,2039838),(1143,819740354534367366),(1155,157233317142550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x5401080c90199 0x1a0a00cc2150032 0x86316835f11b2 0x6600c801501ca) (w 0xf5424581c30065 0xcfc00880170942 0x99c14d81c50bc6 0x7642dd87b30246)) (q (w 0x11ac07081328023 0xa6c0ea85a9065e 0x534085812304ce 0x1f0419f8677003a) (w 0x19a40e285e30d0a 0x19f43d9867f07d2 0x19ec00c81d90b76 0x193200bc001002a))) (q (q (w 0xd8c16e80d3028e 0x19dc33484670022 0x409182670516 0x19fc0d080168023) (w 0x1f040ec85c90022 0x6433e82670d0a 0x400a867b0246 0x25c04980228023)) (q (w 0x6400080050022 0x400280c30026 0x139c06a809e800b 0x33417780350442) (w 0x14071808b000e 0x12003c00101ba 0x14126800704e6 0x461268004800f)))) (q (q (q (w 0x1a4026821b031d 0x3a406182210027 0x400881d50a32 0xb9200ac00100d6) (w 0x144c1da8075055a 0x3c1e084a50946 0x6040cb819503ee 0x1040a483070016)) (q (w 0x162c034816f009a 0x6fc2a781df03aa 0x1d043a3809d0002 0x2b4053873b0e4e) (w 0xcac01680ca8017 0x3e0ea858b0a32 0x29c0df854f03be 0x14640748173015a))) (q (q (w 0x11200bc00103aa 0x1c6c39a873f05aa 0x17c42b0800b002e 0x6fc2a783c5036e) (w 0x940b980ad014e 0x146407480c307da 0x54035800103aa 0x40088007000a)) (q (w 0xfb443a80248017 0x2c03581d50a32 0x542005c001000a 0x4009849700aa) (w 0x19a009c0070442 0x125c30981510552 0xdf433f81d50b16 0x19fc00987dd041a))))) (q (q (q (q (w 0x1c34280110cfa 0x21d445c40138016 0x1400980910d06 0x1c008800101ba) (w 0x15402340138016 0x5441be805b01e6 0x16a433f8497110e 0x4c1b1800703aa)) (q (w 0x51a00ac0010016 0x6dc2fe8521061a 0x1f740d880d30c9a 0xd8c00a845b0122) (w 0x37400586850026 0x1c00280010022 0xdf403386548017 0x184c44383870552))) (q (q (w 0x2022008c5ad0b1a 0x754007858b0036 0x1d8c48380e900fe 0x434584710022) (w 0x142c13986e10db6 0x2c33780050002 0x21a002c207000e 0x422f80a5051e)) (q (w 0xd940004007800a 0x2ca007c0a10017 0x1ac0bd4011800a 0x2322009c0010cf6) (w 0xdc0098123039e 0x854001800100de 0x117c07181bf0ac2 0x4e00280af040e)))) (q (q (q (w 0x81c034806f0085 0x5e42118468802b 0xc5c150804311de 0x92c002806f040e) (w 0x940058270802f 0x2e103801700fa 0x403580050145 0x5c1378024802f)) (q (w 0x1914000806b040e 0x3e125845b001e 0x2c00280150001 0xd4c01b8024802b) (w 0x840078635000a 0x1f41b2400f840e 0x560008207002a 0x7f40da819b00f9))) (q (q (w 0x48c1d68005004e 0x19bc33d81c50f0e 0x3c00a8001040e 0x364004400b8016) (w 0xdf43ab85928013 0xc1f0805d013a 0xa840378317054a 0xe002800b0002)) (q (w 0x14c063801f0479 0xa423481ad000e 0x1e22f8005014a 0x14081802f00ed) (w 0xf402780ba801f 0x10ba00ac0e3000a 0x5400780b90522 0x2c000806900de)))))) (q (q (q (w 0x9cc00880070116 0x1e0718207000a 0xba001c2150005 0x540cd88c90172) (w 0x38c002800b00de 0x1e0038013075a 0x32007c2230015 0x36002803d01ae)) (q (w 0x3408780790011 0x2c0028001043e 0x14028810e8013 0x3c004400d8016) (w 0x25401580bc8013 0x9540054005800a 0x2c002800c8017 0x2c1a885de800b))) (q (w 0xf40248207004a 0x1c0078003000a 0xc03480088007 0x70002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h31 h39 h44 h48 h55 h59 h61 h79 h86 h92 h95 h96 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569440 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u92 Z1370 92),Z2682,Z3875⟩,⟨(R u1 Z420 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2909 u128 128),(R Z3978 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,(R u63 (R u48 Z3270 48) 63),Z4097⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2342 48),Z3665,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1438 92) 96),Z2736,Z3912⟩,⟨Z518,(R u98 Z1826 98),Z2966,Z4007⟩,⟨Z934,(R Z2114 u97 97),Z3395,Z4148⟩,⟨Z1214,Z2488,Z3749,Z1214⟩⟩,⟨⟨(R u1 Z211 1),Z1490,Z2767,Z3934⟩,⟨Z565,(R u34 Z1916 34),Z3010,Z4028⟩,⟨(R u82 Z1000 82),(R (R Z2217 u108 108) u123 123),Z3519,Z4164⟩,⟨Z1248,(R u98 (R u82 Z2586 82) 98),Z3793,Z1248⟩⟩,⟨⟨Z314,(R u96 Z1539 96),(R u127 Z2847 127),Z3955⟩,⟨Z720,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3201 u61 61),Z4049⟩,⟨Z1069,(R u44 Z2247 44),Z3579,Z1069⟩,⟨(R u18 Z1293 18),(R Z2646 u123 123),Z3835,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1423 92),Z2699,Z3882⟩,⟨(R u1 Z426 1),(R u39 Z1763 39),(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨(R u18 Z894 18),Z2067,Z3319,Z4118⟩,⟨(R Z1177 u95 95),(R Z2354 u45 45),Z3684,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z128 65),Z1447,(R Z2747 u125 125),Z3916⟩,⟨Z525,Z1852,Z2972,Z4011⟩,⟨Z949,(R u44 (R u34 Z2128 34) 44),Z3456,Z4152⟩,⟨Z1218,Z2513,Z3762,Z1218⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1499 u95 95) u125 125),Z2779,Z3938⟩,⟨Z621,(R u98 Z1932 98),Z3017,Z4032⟩,⟨Z1023,(R (R Z2221 u108 108) u123 123),Z3539,Z1023⟩,⟨Z1259,(R (R Z2615 u55 55) u59 59),Z3806,Z1259⟩⟩,⟨⟨(R u39 Z318 39),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2872,(R Z3961 u79 79)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3223,Z4058⟩,⟨(R u18 Z1077 18),(R u109 Z2311 109),Z3595,(R u18 Z1077 18)⟩,⟨(R u82 Z1319 82),Z2654,Z3842,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 (R u92 Z1427 92) 96),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u65 Z447 65),Z1792,Z2947,Z3986⟩,⟨(R u82 Z907 82),(R Z2089 u45 45),Z3327,Z4122⟩,⟨Z1182,(R u109 Z2364 109),Z3703,Z1182⟩⟩,⟨⟨Z173,Z1464,(R Z2752 u125 125),Z3921⟩,⟨Z531,(R u109 Z1886 109),Z2992,Z4015⟩,⟨Z964,(R u98 Z2151 98),Z3464,Z4156⟩,⟨(R u96 Z1228 96),(R Z2539 u97 97),Z3773,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1508,Z2793,Z3942⟩,⟨(R Z643 u45 45),(R u98 Z1942 98),(R u92 Z3112 92),Z4039⟩,⟨Z1037,(R u48 (R u44 Z2229 44) 48),Z3545,Z1037⟩,⟨Z1273,Z2623,Z3813,Z1273⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1669 1) 34),(R Z2883 u55 55),(R Z3965 u79 79)⟩,⟨(R u96 Z815 96),(R u48 (R u39 Z2016 39) 48),(R (R Z3227 u125 125) u128 128),Z4062⟩,⟨(R u18 Z1089 18),(R (R u109 Z2323 109) u125 125),Z3632,(R u18 Z1089 18)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2665,Z3858,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u92 Z1432 92) 96),Z2727,Z3901⟩,⟨Z455,(R u44 (R u34 Z1801 34) 44),(R (R Z2961 u123 123) u125 125),Z4002⟩,⟨Z917,(R u109 Z2102 109),Z3337,Z4144⟩,⟨Z1192,(R Z2381 u112 112),Z3721,Z1192⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1473 u31 31) u61 61),Z2757,Z3926⟩,⟨Z547,Z1905,Z2998,Z4020⟩,⟨(R u18 Z974 18),(R u44 Z2179 44),Z3491,Z4160⟩,⟨Z1239,(R u34 (R u18 Z2560 18) 34),Z3787,Z1239⟩⟩,⟨⟨Z305,(R u96 Z1529 96),(R u127 Z2834 127),Z3947⟩,⟨(R u109 Z663 109),(R u39 Z1959 39),Z3197,Z4045⟩,⟨Z1044,(R u48 (R u44 Z2236 44) 48),Z3574,Z1044⟩,⟨Z1283,(R Z2642 u123 123),Z3826,Z1283⟩⟩,⟨⟨Z404,(R u98 Z1737 98),Z2897,(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2021 39),(R u63 Z3265 63),Z4088⟩,⟨Z1141,(R (R u109 Z2327 109) u125 125),Z3641,Z1141⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z2678,Z3866,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 Z1375 92),Z2690,Z3879⟩,⟨(R u1 Z421 1),Z1746,(R Z2910 u128 128),(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2056,(R u63 (R u48 Z3272 48) 63),Z4099⟩,⟨Z1159,(R u48 Z2343 48),Z3670,Z1159⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1439 92) 96),Z2738,Z3913⟩,⟨Z519,(R u98 Z1828 98),Z2968,Z4008⟩,⟨Z935,(R u44 (R u34 Z2119 34) 44),Z3424,Z4149⟩,⟨Z1215,Z2499,Z3756,Z1215⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1495 u95 95) u125 125),Z2768,Z3935⟩,⟨Z618,(R u34 Z1917 34),Z3013,Z4029⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2218 u108 108),Z3524,Z4165⟩,⟨Z1251,(R u98 (R u82 Z2587 82) 98),Z3799,Z1251⟩⟩,⟨⟨(R u39 Z315 39),(R u96 Z1542 96),(R u127 Z2850 127),Z3957⟩,⟨Z721,(R (R u39 Z1980 39) u47 47),Z3220,Z4051⟩,⟨(R Z1070 u86 86),(R u109 Z2303 109),Z3589,(R Z1070 u86 86)⟩,⟨(R u18 Z1297 18),Z2647,Z3837,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z1424 92),Z2700,Z3883⟩,⟨(R u65 Z440 65),(R u39 Z1765 39),(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨(R u18 (R Z900 u2 2) 18),Z2074,Z3321,Z4119⟩,⟨(R Z1179 u95 95),(R u109 Z2361 109),Z3686,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),Z1452,(R Z2748 u125 125),Z3917⟩,⟨Z528,(R u39 Z1855 39),Z2978,Z4012⟩,⟨Z950,(R u44 (R u34 Z2131 34) 44),Z3460,Z4153⟩,⟨(R u96 Z1225 96),Z2525,Z3763,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1500,Z2781,Z3939⟩,⟨Z626,(R u98 Z1936 98),Z3071,Z4033⟩,⟨Z1025,(R Z2222 u123 123),Z3540,Z1025⟩,⟨Z1264,(R (R Z2616 u55 55) u59 59),Z3808,Z1264⟩⟩,⟨⟨(R u39 Z320 39),(R u34 (R u1 Z1663 1) 34),Z2878,(R Z3962 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2011,(R (R Z3224 u125 125) u128 128),Z4059⟩,⟨(R u18 Z1081 18),(R u109 Z2313 109),Z3596,(R u18 Z1081 18)⟩,⟨(R u82 Z1322 82),Z2655,Z3848,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1428 92),(R (R Z2722 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u65 Z449 65),(R (R Z1794 u97 97) u103 103),Z2948,Z3991⟩,⟨(R u82 Z909 82),(R u109 Z2091 109),Z3328,Z4123⟩,⟨Z1185,(R u109 Z2365 109),Z3704,Z1185⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u61 61),Z2753,Z3922⟩,⟨Z534,(R u109 Z1887 109),Z2994,Z4016⟩,⟨Z967,(R u98 Z2160 98),Z3465,Z4157⟩,⟨(R Z1231 u86 86),Z2541,Z3774,(R Z1231 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1509,(R Z2802 u86 86),Z3943⟩,⟨(R u109 Z651 109),(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4042⟩,⟨Z1038,(R u48 (R u44 Z2230 44) 48),Z3547,Z1038⟩,⟨Z1274,Z2636,Z3816,Z1274⟩⟩,⟨⟨(R Z375 u16 16),(R u34 (R Z1729 u2 2) 34),(R Z2884 u55 55),(R Z3967 u79 79)⟩,⟨(R u96 Z817 96),(R u39 Z2017 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4063⟩,⟨(R u18 Z1094 18),(R u109 Z2324 109),Z3633,(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),Z2670,Z3859,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 (R u92 Z1433 92) 96),Z2729,Z3902⟩,⟨Z486,(R u34 Z1802 34),(R Z2963 u125 125),Z4003⟩,⟨Z922,(R u109 Z2103 109),Z3339,Z4145⟩,⟨(R Z1203 u32 32),(R u127 (R u109 Z2420 109) 127),Z3722,(R Z1203 u32 32)⟩⟩,⟨⟨(R u1 Z205 1),Z1478,Z2761,Z3929⟩,⟨Z548,(R u34 Z1906 34),Z3003,Z4023⟩,⟨(R u18 Z983 18),Z2185,Z3495,Z4161⟩,⟨Z1242,(R u34 (R u18 Z2561 18) 34),Z3789,Z1242⟩⟩,⟨⟨Z308,(R u96 Z1530 96),(R u127 Z2837 127),Z3950⟩,⟨(R u109 Z664 109),(R u39 Z1962 39),(R Z3198 u61 61),Z4046⟩,⟨Z1048,(R u48 (R u44 Z2240 44) 48),Z3575,Z1048⟩,⟨Z1285,Z2643,Z3827,Z1285⟩⟩,⟨⟨Z406,(R u98 Z1739 98),Z2898,(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2026 48),(R u63 Z3266 63),Z4091⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u109 Z2328 109) u125 125),Z3644,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z2679,Z3868,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),Z2691,Z3880⟩,⟨(R u1 Z423 1),(R u39 Z1751 39),(R Z2911 u128 128),(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2059 u103 103) u112 112),Z3317,Z4116⟩,⟨Z1171,(R u48 Z2344 48),Z3680,Z1171⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1440 92),Z2742,Z3914⟩,⟨Z522,(R u98 Z1829 98),Z2969,Z4009⟩,⟨Z936,(R u34 Z2122 34),Z3428,Z4150⟩,⟨(R u96 Z1216 96),Z2511,Z3758,(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1496 u95 95) u125 125),Z2776,Z3936⟩,⟨Z619,(R u34 Z1918 34),Z3015,Z4030⟩,⟨(R u82 Z1009 82),(R (R Z2219 u108 108) u123 123),Z3525,Z4166⟩,⟨Z1254,Z2594,Z3800,Z1254⟩⟩,⟨⟨(R u39 Z316 39),(R u96 (R u92 Z1643 92) 96),(R Z2855 u103 103),Z3959⟩,⟨Z735,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3221,Z4054⟩,⟨(R Z1072 u86 86),(R u109 Z2307 109),Z3591,(R Z1072 u86 86)⟩,⟨(R u18 Z1306 18),Z2652,Z3839,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u92 Z1425 92) 96),Z2706,Z3884⟩,⟨(R u65 Z443 65),Z1770,(R (R Z2935 u59 59) u61 61),Z3984⟩,⟨(R u82 Z901 82),Z2080,Z3323,Z4120⟩,⟨(R Z1180 u95 95),(R u109 Z2362 109),Z3688,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1453,(R Z2750 u125 125),(R Z3919 u79 79)⟩,⟨Z529,(R u39 Z1868 39),Z2990,Z4013⟩,⟨Z952,(R u34 Z2137 34),Z3462,Z4154⟩,⟨(R u96 Z1226 96),(R Z2537 u97 97),Z3764,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1506,Z2782,(R Z3940 u79 79)⟩,⟨Z630,(R u98 Z1937 98),(R u44 Z3085 44),Z4034⟩,⟨Z1027,(R u48 (R u44 Z2224 44) 48),Z3542,Z1027⟩,⟨Z1267,(R (R Z2619 u55 55) u59 59),Z3809,Z1267⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1666 1) 34),(R Z2880 u55 55),(R Z3963 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u48 (R u39 Z2013 39) 48),(R (R Z3225 u125 125) u128 128),Z4060⟩,⟨(R u18 Z1083 18),(R u109 Z2315 109),Z3613,(R u18 Z1083 18)⟩,⟨(R u82 Z1323 82),Z2656,Z3849,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 Z1429 92),(R (R Z2724 u55 55) u61 61),Z3899⟩,⟨(R u65 Z450 65),(R (R Z1795 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3995⟩,⟨(R u82 Z914 82),Z2093,Z3333,Z4141⟩,⟨Z1186,Z2374,Z3706,Z1186⟩⟩,⟨⟨Z194,(R (R Z1470 u31 31) u61 61),Z2755,Z3923⟩,⟨Z536,(R u109 Z1898 109),Z2995,Z4017⟩,⟨Z970,Z2170,Z3467,Z4158⟩,⟨Z1235,(R u34 (R u18 Z2551 18) 34),Z3784,Z1235⟩⟩,⟨⟨(R Z272 u2 2),Z1510,(R Z2804 u86 86),Z3944⟩,⟨(R u109 Z653 109),(R u98 Z1948 98),Z3177,Z4043⟩,⟨Z1039,(R u44 Z2233 44),Z3559,Z1039⟩,⟨Z1280,Z2639,Z3817,Z1280⟩⟩,⟨⟨Z395,(R u98 Z1735 98),Z2886,(R Z3970 u79 79)⟩,⟨(R u96 Z820 96),(R u48 (R u39 Z2019 39) 48),(R u127 Z3260 127),Z4064⟩,⟨Z1129,(R (R u109 Z2325 109) u125 125),Z3635,Z1129⟩,⟨Z1341,Z2671,Z3860,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u92 Z1436 92),Z2730,Z3904⟩,⟨Z512,(R u44 (R u34 Z1810 34) 44),(R (R Z2964 u123 123) u125 125),Z4005⟩,⟨Z924,Z2106,Z3341,Z4146⟩,⟨(R Z1208 u32 32),(R u48 (R u44 Z2446 44) 48),Z3724,(R Z1208 u32 32)⟩⟩,⟨⟨(R u1 Z206 1),Z1479,Z2762,Z3932⟩,⟨Z558,(R u34 Z1910 34),Z3004,Z4026⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3496,Z4162⟩,⟨Z1245,(R u98 (R u82 Z2577 82) 98),Z3791,Z1245⟩⟩,⟨⟨(R u39 Z309 39),Z1533,(R u127 Z2841 127),Z3953⟩,⟨(R Z694 u16 16),(R u39 Z1965 39),(R Z3199 u61 61),Z4047⟩,⟨Z1063,(R u48 (R u44 Z2241 44) 48),Z3577,Z1063⟩,⟨Z1286,(R Z2644 u123 123),Z3829,Z1286⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1740 98),(R Z2906 u128 128),(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2028 48),(R u63 (R u48 Z3267 48) 63),Z4093⟩,⟨(R (R Z1153 u31 31) u55 55),Z2329,Z3649,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z2680,Z3873,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u92 Z1421 92) 96),Z2696,Z3881⟩,⟨(R u1 Z424 1),(R u39 Z1752 39),Z2912,Z3981⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3318,Z4117⟩,⟨(R Z1176 u95 95),(R u48 Z2345 48),Z3683,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1444 92),Z2745,Z3915⟩,⟨Z524,(R u98 Z1837 98),Z2971,Z4010⟩,⟨Z937,(R u34 Z2125 34),Z3445,Z4151⟩,⟨(R u96 Z1217 96),Z2512,Z3759,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1497 u95 95) u125 125),Z2778,Z3937⟩,⟨Z620,(R u34 Z1922 34),Z3016,Z4031⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2220 u108 108) u123 123),Z3538,Z4167⟩,⟨Z1256,Z2597,Z3803,Z1256⟩⟩,⟨⟨Z317,(R u96 (R u92 Z1644 92) 96),Z2859,Z3960⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3222,Z4057⟩,⟨(R Z1074 u86 86),(R u109 Z2309 109),Z3594,(R Z1074 u86 86)⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2653,Z3841,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u92 Z1426 92) 96),Z2719,Z3885⟩,⟨(R u65 Z446 65),Z1780,(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R u82 Z903 82),(R Z2086 u45 45),Z3325,Z4121⟩,⟨(R Z1181 u95 95),(R u109 Z2363 109),Z3697,(R Z1181 u95 95)⟩⟩,⟨⟨Z158,Z1455,(R Z2751 u125 125),Z3920⟩,⟨Z530,(R Z1877 u45 45),Z2991,Z4014⟩,⟨Z953,(R u98 Z2148 98),Z3463,Z4155⟩,⟨Z1227,(R Z2538 u97 97),Z3765,Z1227⟩⟩,⟨⟨(R u65 Z237 65),Z1507,Z2787,Z3941⟩,⟨Z632,(R u98 Z1938 98),(R (R Z3093 u28 28) u59 59),Z4036⟩,⟨Z1032,(R u48 (R u44 Z2228 44) 48),Z3543,Z1032⟩,⟨Z1268,(R (R Z2620 u55 55) u59 59),Z3810,Z1268⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1668 1) 34),(R Z2881 u55 55),(R Z3964 u79 79)⟩,⟨Z814,(R u39 Z2014 39),(R (R Z3226 u125 125) u128 128),Z4061⟩,⟨(R u18 Z1087 18),(R u109 Z2317 109),Z3620,(R u18 Z1087 18)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2664,Z3854,(R u92 (R u82 Z1325 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 Z1430 92),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨(R u65 Z452 65),Z1799,(R (R Z2960 u123 123) u125 125),Z3996⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u109 Z2096 109),Z3335,Z4142⟩,⟨Z1189,Z2375,Z3719,Z1189⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1471 u31 31) u61 61),Z2756,Z3924⟩,⟨Z542,(R (R Z1901 u97 97) u103 103),Z2997,Z4018⟩,⟨(R u18 Z971 18),(R u44 Z2172 44),Z3488,Z4159⟩,⟨Z1236,(R u34 (R u18 Z2557 18) 34),Z3786,Z1236⟩⟩,⟨⟨Z300,(R u96 Z1527 96),(R Z2805 u86 86),Z3945⟩,⟨(R u109 Z654 109),(R u98 Z1949 98),Z3194,Z4044⟩,⟨Z1043,(R u48 (R u44 Z2235 44) 48),Z3560,Z1043⟩,⟨Z1282,(R Z2641 u123 123),Z3823,Z1282⟩⟩,⟨⟨Z402,(R u98 Z1736 98),Z2889,(R Z3973 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u48 (R u39 Z2020 39) 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4081⟩,⟨Z1130,(R (R u109 Z2326 109) u125 125),Z3639,Z1130⟩,⟨Z1355,Z2673,Z3861,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 (R u92 Z1437 92) 96),Z2733,Z3907⟩,⟨Z513,(R u44 (R u34 Z1813 34) 44),Z2965,Z4006⟩,⟨Z926,(R u109 Z2109 109),Z3380,Z4147⟩,⟨(R u96 Z1213 96),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3726,(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1481,Z2763,Z3933⟩,⟨(R Z559 u79 79),(R u34 Z1911 34),Z3007,Z4027⟩,⟨(R u92 (R u82 Z998 82) 92),Z2211,Z3517,Z4163⟩,⟨Z1247,(R u98 (R u82 Z2583 82) 98),Z3792,Z1247⟩⟩,⟨⟨(R u39 Z310 39),(R u96 Z1538 96),(R u127 Z2843 127),Z3954⟩,⟨(R Z695 u16 16),(R u39 Z1971 39),(R Z3200 u61 61),Z4048⟩,⟨Z1064,(R u48 (R u44 Z2242 44) 48),Z3578,Z1064⟩,⟨Z1288,(R Z2645 u123 123),Z3830,Z1288⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1742 98),(R Z2907 u128 128),(R Z3977 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2029 48),(R u63 Z3269 63),Z4095⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2341 48),Z3661,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2681,Z3874,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
