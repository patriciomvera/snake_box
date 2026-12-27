import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2451796 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14027415695) (lf 3539325) (lf 141838208024582)) (node (lf 120407060603027) (lf 68725987057755) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737416572945) (lf 15906709713) (lf 35737416572945) (lf 35737416572945)) (node (lf 103366643826842) (lf 3195139) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 13624270987) (lf 1712329) (lf 1982578) (lf 13624270987)) (node (lf 6509830173) (lf 139103053717661) (lf 6509830173) (lf 6509830173)) (node (lf 16443154611) (lf 68727329415221) (lf 16443154611) (lf 16443154611)) (node (lf 103916399599773) (lf 3178789) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 14161207443) (lf 14564368595) (lf 14161207443) (lf 14161207443)) (node (lf 1008911880453062800) (lf 1013431976714764448) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1107986125593821334) (lf 16712130743) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 106115490054304) (lf 3522881) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 100615582834823) (lf 136904298930329) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416524455) (lf 1908937) (lf 12416524455) (lf 12416524455)) (node (lf 136902151184565) (lf 2072701) (lf 136902151184565) (lf 136902151184565)) (node (lf 15638077641) (lf 3408225) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 2617368583) (lf 14966907023) (lf 1245208) (lf 2617368583)) (node (lf 981870491076804746) (lf 68725987057749) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 102816619602099) (lf 1900752) (lf 102816619602099) (lf 102816619602099)) (node (lf 35738222026805) (lf 3547567) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1171471) (lf 123709085556881) (lf 138553095848026) (lf 1171471)) (node (lf 4362346513) (lf 1843423) (lf 4362346513) (lf 4362346513)) (node (lf 16443220149) (lf 136905641320629) (lf 16443220149) (lf 16443220149)) (node (lf 139101174472885) (lf 3424567) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 15944596496403) (lf 16443449557) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482925) (lf 15638225063) (lf 1482925) (lf 1482925)) (node (lf 35737953558553) (lf 2039929) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745097) (lf 3293509) (lf 1745097) (lf 1745097))) (node (node (lf 84628054252200188107194376) (lf 1558296054712582170) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550774955) (lf 16712016041) (lf 12550774955) (lf 12550774955)) (node (lf 136902151184537) (lf 1711436585126035516) (lf 136902151184537) (lf 136902151184537)) (node (lf 8560262142083443769480) (lf 3539297) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11208417415) (lf 122059750949006) (lf 123155772080156) (lf 11208417415)) (node (lf 121506840682651) (lf 123709890977949) (lf 121506840682651) (lf 121506840682651)) (node (lf 102816619585683) (lf 1666395090623021106) (lf 102816619585683) (lf 102816619585683)) (node (lf 68723570860061) (lf 3424537) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1171591) (lf 1522266157712302098) (lf 1171591) (lf 1171591)) (node (lf 88521223381137) (lf 1585320401323032608) (lf 88521223381137) (lf 88521223381137)) (node (lf 1396146674501828630) (lf 139104933028021) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 139100905971869) (lf 3440955) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 117110136283283) (lf 66526963769417) (lf 117110136283283) (lf 117110136283283)) (node (lf 11342766215) (lf 16577519783) (lf 11342766215) (lf 11342766215)) (node (lf 66524816023577) (lf 13872496542763149099064) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630343) (lf 3342675) (lf 1630343) (lf 1630343))) (node (node (lf 3959660571) (lf 122610245066907) (lf 3959660571) (lf 3959660571)) (node (lf 3288702989) (lf 892971) (lf 3288702989) (lf 3288702989)) (node (lf 9150418326558640242840) (lf 139104597409980) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5167996941) (lf 3424633) (lf 5167996941) (lf 5167996941)))) (node (node (node (lf 2885804043) (lf 1513254010118275088) (lf 1572928) (lf 2885804043)) (node (lf 1318945) (lf 139103322218709) (lf 1318945) (lf 1318945)) (node (lf 1482805) (lf 1108019114164240562) (lf 1482805) (lf 1482805)) (node (lf 106115557187741) (lf 3408159) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 5570453523) (lf 119860996235410) (lf 5570453523) (lf 5570453523)) (node (lf 123708011454621) (lf 123710025179345) (lf 123708011454621) (lf 123708011454621)) (node (lf 100617327796375) (lf 1135041812513849524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1441187618913452064) (lf 3375425) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 3691192343) (lf 123709622493337) (lf 3691192343) (lf 3691192343)) (node (lf 1499303) (lf 135255501095078) (lf 1499303) (lf 1499303)) (node (lf 106115288719529) (lf 1121531563521933496) (lf 106115288719529) (lf 106115288719529)) (node (lf 5436416009) (lf 3490139) (lf 5436416009) (lf 5436416009))) (node (node (lf 3959644179) (lf 999919527894007962) (lf 3959644179) (lf 3959644179)) (node (lf 11476983951) (lf 16980484301) (lf 11476983951) (lf 11476983951)) (node (lf 1414163272303001626) (lf 2023647) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832738507) (lf 3219847) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1204363) (lf 14966988999) (lf 3383707) (lf 1204363)) (node (lf 102814874558603) (lf 53332555816989) (lf 102814874558603) (lf 102814874558603)) (node (lf 1466419) (lf 15839592656) (lf 1466419) (lf 1466419)) (node (lf 103366643761306) (lf 3326211) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11476885643) (lf 1843409) (lf 2031736) (lf 11476885643)) (node (lf 2214797329) (lf 139103053652125) (lf 2214797329) (lf 2214797329)) (node (lf 12685090997) (lf 13724918087124272185396) (lf 12685090997) (lf 12685090997)) (node (lf 139100906021037) (lf 3309861) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013756563) (lf 14832804051) (lf 12013756563) (lf 12013756563)) (node (lf 160532187676712) (lf 1013431976714698912) (lf 160532187676712) (lf 160532187676712)) (node (lf 1515577) (lf 2023667) (lf 1515577) (lf 1515577)) (node (lf 12953551008) (lf 3178821) (lf 12953551008) (lf 12953551008))) (node (node (lf 83573018345606) (lf 136903761928345) (lf 83573018345606) (lf 83573018345606)) (node (lf 15637749927) (lf 1908905) (lf 15637749927) (lf 15637749927)) (node (lf 136901614280857) (lf 1711436585663037532) (lf 136901614280857) (lf 136901614280857)) (node (lf 14027399305) (lf 3440993) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 10134610055) (lf 122059750981830) (lf 123155503644696) (lf 10134610055)) (node (lf 1286173) (lf 68725987057741) (lf 1286173) (lf 1286173)) (node (lf 133602945179827) (lf 1990771) (lf 133602945179827) (lf 133602945179827)) (node (lf 35738222026797) (lf 3211535) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 1215980696489771014) (lf 14027399313) (lf 138553498501216) (lf 1215980696489771014)) (node (lf 6510092321) (lf 1827035) (lf 6510092321) (lf 6510092321)) (node (lf 9002857885867424759956) (lf 139104664576213) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 106115557073053) (lf 3506487) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 46731190542357) (lf 16443482325) (lf 46731190542357) (lf 46731190542357)) (node (lf 12081004712) (lf 16577798343) (lf 12081004712) (lf 12081004712)) (node (lf 66524816023607) (lf 1693419988130267192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745101) (lf 3342661) (lf 1745101) (lf 1745101))) (node (node (lf 6789122479188201341064) (lf 1558295504352788506) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102815948431499) (lf 15638012073) (lf 102815948431499) (lf 102815948431499)) (node (lf 136901614182553) (lf 139104664527037) (lf 136901614182553) (lf 136901614182553)) (node (lf 14698520779) (lf 3285391) (lf 14698520779) (lf 14698520779)))) (node (node (node (lf 110511187435657) (lf 122059348295822) (lf 138548935098396) (lf 110511187435657)) (node (lf 157232310468630) (lf 139103053766869) (lf 157232310468630) (lf 157232310468630)) (node (lf 133603213631667) (lf 135806129692883) (lf 133603213631667) (lf 133603213631667)) (node (lf 68723839311901) (lf 3391773) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 936836693155233928) (lf 1522279351851835410) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106113677893785) (lf 1585320401054597152) (lf 106113677893785) (lf 106113677893785)) (node (lf 1396146674501730326) (lf 139104664330421) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 139100905906333) (lf 3506491) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1237015) (lf 66526963769369) (lf 1237015) (lf 1237015)) (node (lf 1384615) (lf 135255501324486) (lf 1384615) (lf 1384615)) (node (lf 106115288719541) (lf 136905641238745) (lf 106115288719541) (lf 106115288719541)) (node (lf 1646665) (lf 3293529) (lf 1646665) (lf 1646665))) (node (node (lf 6107144219) (lf 999920078253867210) (lf 6107144219) (lf 6107144219)) (node (lf 12684992683) (lf 811051) (lf 12684992683) (lf 12684992683)) (node (lf 9150449853405433495704) (lf 139104597278908) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7315529805) (lf 3449251) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 5033287691) (lf 15101206733) (lf 123158187999296) (lf 5033287691)) (node (lf 2214830105) (lf 139103322218701) (lf 2214830105) (lf 2214830105)) (node (lf 7852236853) (lf 2007157) (lf 7852236853) (lf 7852236853)) (node (lf 139101174472891) (lf 3440927) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10403094675) (lf 5973385299) (lf 10403094675) (lf 10403094675)) (node (lf 106113677861009) (lf 123709890896033) (lf 106113677861009) (lf 106113677861009)) (node (lf 1107986675685277862) (lf 1135043461982617780) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1441187618913386528) (lf 3408193) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 3691175955) (lf 136903762026649) (lf 3691175955) (lf 3691175955)) (node (lf 1368199) (lf 135255098441894) (lf 1368199) (lf 1368199)) (node (lf 106115288719513) (lf 1121531563521802424) (lf 106115288719513) (lf 106115288719513)) (node (lf 14027399367) (lf 3539291) (lf 14027399367) (lf 14027399367))) (node (node (lf 3959644171) (lf 1810525) (lf 3959644171) (lf 3959644171)) (node (lf 1392806) (lf 16980484269) (lf 1392806) (lf 1392806)) (node (lf 1414163272302936090) (lf 2015454) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14832771277) (lf 3375485) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 9799024774) (lf 14027382927) (lf 1179664) (lf 9799024774)) (node (lf 120407060603019) (lf 68725718605909) (lf 120407060603019) (lf 120407060603019)) (node (lf 32439284424723) (lf 1933544) (lf 32439284424723) (lf 32439284424723)) (node (lf 102816283967642) (lf 3449251) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13624369291) (lf 15101206673) (lf 2064508) (lf 13624369291)) (node (lf 4362346521) (lf 8265136760400524181660) (lf 4362346521) (lf 4362346521)) (node (lf 12416622741) (lf 139104933028083) (lf 12416622741) (lf 12416622741)) (node (lf 139100906021021) (lf 3359031) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14161240211) (lf 16443416787) (lf 14161240211) (lf 14161240211)) (node (lf 1417385) (lf 1013431976446263456) (lf 1417385) (lf 1417385)) (node (lf 35737953558581) (lf 16577880247) (lf 35737953558581) (lf 35737953558581)) (node (lf 12953518240) (lf 3195205) (lf 12953518240) (lf 12953518240))) (node (node (lf 100065692762246) (lf 1008925627771322520) (lf 100065692762246) (lf 100065692762246)) (node (lf 15637881001) (lf 16712016073) (lf 15637881001) (lf 15637881001)) (node (lf 106115288604825) (lf 1711436585663037500) (lf 106115288604825) (lf 106115288604825)) (node (lf 15638143177) (lf 3490145) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 11208351879) (lf 114362766901390) (lf 1277980) (lf 11208351879)) (node (lf 85837127663781805736280084) (lf 68725987057693) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816485367955) (lf 1666395641519816786) (lf 102816485367955) (lf 102816485367955)) (node (lf 35738222026781) (lf 3178773) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1187983) (lf 1728595) (lf 1187983) (lf 1187983)) (node (lf 53330676293661) (lf 1843297) (lf 53330676293661) (lf 53330676293661)) (node (lf 11437233557518980268054) (lf 139104664576181) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 139101174472877) (lf 3359035) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10182981059645284720658) (lf 1777753) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1368103) (lf 16577798311) (lf 1368103) (lf 1368103)) (node (lf 66524279136281) (lf 1693419988130136120) (lf 66524279136281) (lf 66524279136281)) (node (lf 14228750536) (lf 3211601) (lf 14228750536) (lf 14228750536))) (node (node (lf 7969714099905612644488) (lf 121510733439131) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550758539) (lf 893027) (lf 12550758539) (lf 12550758539)) (node (lf 9150449853405433594024) (lf 139104127525053) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 119860459298954) (lf 3359091) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 900812294115631238) (lf 1712209) (lf 1490998) (lf 900812294115631238)) (node (lf 157232310468622) (lf 139103053766861) (lf 157232310468622) (lf 157232310468622)) (node (lf 133603213598867) (lf 1108019665061036210) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115557187765) (lf 3490077) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1204243) (lf 133605361361107) (lf 1204243) (lf 1204243)) (node (lf 106113677893777) (lf 123710025212121) (lf 106113677893777) (lf 106113677893777)) (node (lf 1396146124410372118) (lf 1135043461982863540) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9298010295745849426076) (lf 3522875) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1677910035) (lf 12691900403601361141784) (lf 1677910035) (lf 1677910035)) (node (lf 12282306727) (lf 135255501324454) (lf 12282306727) (lf 12282306727)) (node (lf 101717107974297) (lf 136905641238713) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973352521) (lf 3359067) (lf 5973352521) (lf 5973352521))) (node (node (lf 50029725442067) (lf 999920078253867162) (lf 50029725442067) (lf 50029725442067)) (node (lf 15906218155) (lf 614443) (lf 15906218155) (lf 15906218155)) (node (lf 9150449853405299277976) (lf 139104060407996) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 5436448781) (lf 3539321) (lf 5436448781) (lf 5436448781)))) (node (node (node (lf 10403045515) (lf 1712333) (lf 1785946) (lf 10403045515)) (node (lf 2214830097) (lf 123709890863261) (lf 2214830097) (lf 2214830097)) (node (lf 12416622771) (lf 68727597867123) (lf 12416622771) (lf 12416622771)) (node (lf 103916399665309) (lf 3490079) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 10403111059) (lf 7852466261) (lf 10403111059) (lf 10403111059)) (node (lf 123708011454617) (lf 123709622460577) (lf 123708011454617) (lf 123708011454617)) (node (lf 1107986675685277846) (lf 16712130803) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1441187618644951072) (lf 3440961) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 3691175943) (lf 136904298930377) (lf 3691175943) (lf 3691175943)) (node (lf 1384489) (lf 1908841) (lf 1384489) (lf 1384489)) (node (lf 136901614297257) (lf 1121531562716496056) (lf 136901614297257) (lf 136901614297257)) (node (lf 14564270279) (lf 3318163) (lf 14564270279) (lf 14564270279))) (node (node (lf 6107389979) (lf 53332555817045) (lf 6107389979) (lf 6107389979)) (node (lf 1392782) (lf 15906480301) (lf 1392782) (lf 1392782)) (node (lf 1414162721943142426) (lf 3162371) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906513101) (lf 3391869) (lf 15906513101) (lf 15906513101))))) (node (node (node (node (lf 1543626759) (lf 14966988943) (lf 105563317338136) (lf 1543626759)) (node (lf 120409073868947) (lf 68725718605853) (lf 120409073868947) (lf 120409073868947)) (node (lf 63225878470707) (lf 1933520) (lf 63225878470707) (lf 63225878470707)) (node (lf 1548349) (lf 3514795) (lf 1548349) (lf 1548349))) (node (node (lf 13624500363) (lf 1712273) (lf 123159932829786) (lf 13624500363)) (node (lf 6509830169) (lf 15101321435) (lf 6509830169) (lf 6509830169)) (node (lf 16443187381) (lf 136905641320661) (lf 16443187381) (lf 16443187381)) (node (lf 106115557138589) (lf 3408183) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 14161436819) (lf 14832836821) (lf 14161436819) (lf 14161436819)) (node (lf 1482921) (lf 1982691) (lf 1482921) (lf 1482921)) (node (lf 35737953558569) (lf 2023607) (lf 35737953558569) (lf 35737953558569)) (node (lf 178126521466952) (lf 3260741) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1253401) (lf 1558296054712647706) (lf 1253401) (lf 1253401)) (node (lf 1400875) (lf 16712016041) (lf 1400875) (lf 1400875)) (node (lf 136902151184553) (lf 1711436585662906428) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638012041) (lf 3514795) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 13355835527) (lf 122059750981774) (lf 119857237147676) (lf 13355835527)) (node (lf 85837127663781805736280076) (lf 139103322218715) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 133603213615283) (lf 1666395641519816754) (lf 133603213615283) (lf 133603213615283)) (node (lf 68723839311931) (lf 3277077) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1171595) (lf 63228026200147) (lf 1171595) (lf 1171595)) (node (lf 53330676293657) (lf 1585320401323098144) (lf 53330676293657) (lf 53330676293657)) (node (lf 1396146674501828646) (lf 139104933028053) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 139101174472861) (lf 3391803) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 10182981059645553156114) (lf 66526963769429) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12282306727) (lf 15637995687) (lf 12282306727) (lf 12282306727)) (node (lf 35737953542169) (lf 1693419987324829752) (lf 35737953542169) (lf 35737953542169)) (node (lf 1646791) (lf 3162451) (lf 1646791) (lf 1646791))) (node (node (lf 1269787) (lf 121510733373595) (lf 1269787) (lf 1269787)) (node (lf 102266125508746) (lf 893003) (lf 102266125508746) (lf 102266125508746)) (node (lf 9150449853405433594008) (lf 139104597410012) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 5436448843) (lf 3309941) (lf 5436448843) (lf 5436448843)))) (node (node (node (lf 1006739467) (lf 53331750395921) (lf 1523770) (lf 1006739467)) (node (lf 157232310435854) (lf 139103053766813) (lf 157232310435854) (lf 157232310435854)) (node (lf 1089973376486105234) (lf 1108019665060905138) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 106115557187757) (lf 3359007) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1543675923) (lf 133605361344659) (lf 1543675923) (lf 1543675923)) (node (lf 123705863938193) (lf 123710025212065) (lf 123705863938193) (lf 123705863938193)) (node (lf 101717107957911) (lf 1117027414004367540) (lf 101717107957911) (lf 101717107957911)) (node (lf 1581121) (lf 3350935) (lf 1581121) (lf 1581121))) (node (node (lf 1677910023) (lf 136904298930389) (lf 1677910023) (lf 1677910023)) (node (lf 12282290311) (lf 127558517047462) (lf 12282290311) (lf 12282290311)) (node (lf 136901614297269) (lf 1121531563521933528) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047094345) (lf 3391835) (lf 7047094345) (lf 7047094345))) (node (node (lf 50031738724379) (lf 999920078253801626) (lf 50031738724379) (lf 50031738724379)) (node (lf 15906349229) (lf 1941613) (lf 15906349229) (lf 15906349229)) (node (lf 1414163272303001642) (lf 1139544861982818492) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14027432139) (lf 3187075) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 11476787339) (lf 15101206729) (lf 1835104) (lf 11476787339)) (node (lf 4362346525) (lf 139103322218653) (lf 4362346525) (lf 4362346525)) (node (lf 12685058227) (lf 68727329415253) (lf 12685058227) (lf 12685058227)) (node (lf 139100906021045) (lf 3522847) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013723795) (lf 7852433429) (lf 12013723795) (lf 12013723795)) (node (lf 1008894837687255184) (lf 1013431976714764496) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1107986675685179542) (lf 2040055) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12953551032) (lf 3506497) (lf 12953551032) (lf 12953551032))) (node (node (lf 100615582834835) (lf 123709622395033) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288670247) (lf 2040041) (lf 3288670247) (lf 3288670247)) (node (lf 106115288703129) (lf 1121530463204868280) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564335817) (lf 3375457) (lf 14564335817) (lf 14564335817))) (node (node (lf 102814874558611) (lf 53332555817037) (lf 102814874558611) (lf 102814874558611)) (node (lf 1360014) (lf 138554371571884) (lf 1360014) (lf 1360014)) (node (lf 103366643826858) (lf 3187075) (lf 103366643826858) (lf 103366643826858)) (node (lf 15906611405) (lf 3416479) (lf 15906611405) (lf 15906611405))))))
set_option maxRecDepth 65536 in
private def p2451796 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a216c1df0399 0x24c1dc83978806 0x10c603e8092885f 0xfc21e0c3890781) (w 0x10d61de843387e6 0xfcc1f144378696 0x2ac15943e387e2 0x10ee1cb83de8873)) (q (w 0xfc61c283f10699 0xe8a1d6c4030759 0x71c06183c907ba 0x7de0fb842c887b) (w 0x5fa1cfc389073d 0x1f404a443f8226 0x110e08a80048883 0x25a19dc1270675))) (q (q (w 0xee2222c0a700b2 0xb7c1824447875a 0xb0c12081f68893 0xa9c13b82750582) (w 0xb0606c82d483ef 0xf1a225c15f0195 0xf921c7c38f07d6 0xf961df83c787ce)) (q (w 0xac21c2c3850751 0xffc1dd43a98876 0x100c1ea43eb87fa 0xeca226c3df07ab) (w 0xffc1d7444f870e 0x113e22783d8875f 0x132228c3d507f5 0x732026c1c7071e)))) (q (q (q (w 0x112a14cc29b0532 0x86c0e6438f82ca 0xe9620183a48437 0x5e2225c4350699) (w 0xe1c1d544538206 0xe6a1d5c39d0266 0xf40324455870a 0x10540a5842288af)) (q (w 0x3640a044598832 0xa5614a81cc88b7 0xe721fec3ff07f9 0x5940654387870e) (w 0x11761a2837a873b 0xe9a22fc32506b5 0x11860bc83a7875e 0xf5a231c2a906f5))) (q (q (w 0xc941ab446587fe 0x2f40e24467867a 0x3ea0adc15b08d3 0x3b407e446b81ea) (w 0x794184446d805e 0xa1c21341df83be 0x7a20f2c4110856 0x5ba0f4c22105c2)) (q (w 0x5c20b7c173018e 0xfb20b9c0c50192 0x7f417f42878806 0x3940fec309060a) (w 0x314064816c85ff 0xd9c1f581b882db 0xfb609181b487d7 0x602201c3430841))))) (q (q (q (q (w 0x5e2208c11d0246 0xfdc1be4427888e 0x111e16e834a8857 0x1082237c33f0845) (w 0x2238c423067a 0x11c21bec37f06fa 0x4cc09a814d020e 0x5dc1d3813486ff)) (q (w 0x88611081cc826b 0xa521c4c3890769 0xe9c0bb42938526 0x3cc07e429586fe) (w 0xed61258374874f 0xf3e1e183f7079d 0xafa1fbc31b0699 0x66c1b942bf8446))) (q (q (w 0x11ce12381cc88e3 0xc1a0f5c1eb0399 0x9740e644758446 0x86e10f821a84bb) (w 0x87e0e281230385 0x71c000842b0785 0x107403b840c8787 0x44c1a281408857)) (q (w 0x117e19e845e88ef 0xd6a23cc28f06e5 0xaba23dc35701ca 0x11f6049843b8876) (w 0x25a23fc3ff0731 0x6e2240c13108aa 0x112c0dc41938326 0x120e16f83088897)))) (q (q (q (w 0xf5a242c0b30381 0x1f4134843108fe 0x11fe19f835887af 0x96612f82590399) (w 0x73212bc25704b9 0x9760ef830505fa 0x97e090812902fd 0x9a217ec0710125)) (q (w 0x113415744878502 0x1154098444d84ce 0xb8c16a44558126 0xf2c0e3448981aa) (w 0x122e10a82b08797 0x12361f483c10325 0x3e107800f0415 0xd5a247c0410279))) (q (q (w 0x42c18b449185be 0x1f4134410b8652 0xf261e481c68927 0x71a24ac2ab06f5) (w 0xf9c1ec43cf879e 0x123624682ae87b3 0xafa24bc29906dd 0xd0c1bd42bf8552)) (q (w 0x126e10a82b28933 0x124224ec2df0605 0x73c0f44491867e 0x7a60518430839f) (w 0x21c1c3830001 0xe8406140018702 0x30e1d180c28703 0xe4a0e3c3c5038d)))))) (q (q (q (q (q (w 0xfcc1c8439387fe 0xe561f383948723 0x71a000c3f90001 0xf741e941c787f2) (w 0xe8e1ee83c88743 0x5e21c1c3b70705 0xc621dbc399075e 0x7b21e2c315048a)) (q (w 0x86108820b0042 0xa7411480b70585 0x82e1168316816f 0x99a108c3c10371) (w 0xcfc1bd422988a2 0x8a61148366853b 0x121e4c10708a9 0xd1c1bd400d801a))) (q (q (w 0xf760cb81c287a7 0xdbc1ba8129066d 0xfce1e7823287cf 0xa8615082a30399) (w 0x78618381e10609 0x8c2151c0b50385 0xe6187830d0072 0xc360dc83e5055d)) (q (w 0xe2108c21107d1 0xea40494039879e 0xf3e04181828753 0xf9a1f2c2e10611) (w 0xc6c23f43e785f2 0xff40dc83670286 0xac41f483e10782 0xf0616f8483042a)))) (q (q (q (w 0xf86131825b0399 0xfe612381fb0859 0xdca040c08104e9 0x5021ffc331033e) (w 0x55c1ad442d8222 0x674084818088a3 0x127e174830488ab 0xca619e832908a1)) (q (w 0x24a228c0f706e5 0x7ec0e644a180b2 0x129608981808947 0x10f2253c2fb06e1) (w 0xf8c15740df81be 0xe8c1f7832287c7 0xfbe0fc84728647 0xd8c08d823d0645))) (q (q (w 0x874110411b86d2 0x7460e882128443 0xf9a040c2370101 0xc7422541cb8396) (w 0xc8e2218180846f 0xdba1b1c0590901 0xc0e17c830306a6 0xce61ac82490671)) (q (w 0x99a1a9c34106f5 0xd041ae407780ee 0x110e146848c87cf 0xc32239c0e701f9) (w 0xe0a186c25302a2 0x6e203cc07900f6 0x32a03dc189029e 0xb3407d414f8352))))) (q (q (q (q (w 0x9061208238891b 0x70216ac0d305a9 0x602254c1a702be 0x2dc12c44ab822a) (w 0x96601680fe816f 0x69e0d581a70195 0x5fa256c0d301f5 0xcda021c1830086)) (q (w 0x12122c313048a 0x90c2514313807e 0xd2a13cc27904ee 0x36409f44a38866) (w 0x12c614b840c895f 0x84c10781db04f1 0xdc40ff82a483b7 0x41c097427986e6))) (q (q (w 0xb0e1f782c28967 0x12603a80490119 0x3f407d801d0019 0x3a402180e9001b) (w 0x3203ac0e90306 0x32a006c1830086 0xf1419d404381d2 0xf8c1a6433b862a)) (q (w 0x6140798180869b 0xfbe091817e87c7 0x8e225ac0e101f5 0xed419b42438486) (w 0xed6228836e866f 0xcd21f7c11d07dd 0xa0c2094335866e 0x86c18443378502)))) (q (q (q (w 0x103c14684288827 0xc941b84337866e 0x82e18d820a881f 0x7120f2c33703c9) (w 0xd0c18b433782ce 0x114625580450853 0x3fa121c26d0485 0x4407f426d81b6)) (q (w 0x12ae189800b8016 0x12de1bc813f0276 0x7ec14c82930549 0x6020fdc24b0542) (w 0x484094825f0046 0x3fc00f80ee8497 0x38406284b504bf 0x72410d83e4854b))) (q (q (w 0xdc40fd83748393 0x86e174830883f7 0x88418443f987f2 0x12e60ae83e6896b) (w 0xc2216ac2e705a9 0xb410744bb85c6 0xdda107c2a9044a 0x10221bbc2a10366)) (q (w 0x108c129c41f04a6 0x7e00f80fa897b 0x4fc09d803f022d 0x7e00f80fe822f) (w 0x7f225fc0e301fd 0x26c25044c185d2 0x12a605984a88943 0x1302085c3410215))))))) (q (q (q (q (q (q (w 0xaac0ed44c1818a 0x45608a845083b7 0x7b2057c0af0619 0x3ba012c02504de) (w 0x9be07d801f01ea 0x1092186c347095d 0x1146210831d863a 0x2fa257c03d0111)) (q (w 0x32a113c2270446 0x6020cac197032a 0xbec1ba4197807a 0xbec19a84a68987) (w 0x42608480ca866b 0x7461bc803103a1 0x3ea262c345062d 0x741d344c781d2))) (q (q (w 0x61200ec17f030a 0x36409d403d807a 0xd9a0c2c34702ff 0xc22105c2670416) (w 0x88c1844227844e 0x11a60b284688993 0x602265c1070261 0x6b40a744cd833e)) (q (w 0xc941ac414f837e 0xf841af44cf867a 0xc2410e830506d6 0x6fc19b81af017e) (w 0x89a05fc14f05d2 0xcdc05f80bb035e 0x2ee0df814f05d2 0xc241b582bd06bd)))) (q (q (q (w 0xba419b80bb060a 0x32a05dc1bf029e 0x59c0b080bf85f6 0x584065414f8176) (w 0x3ea0b0c0bb02ce 0x129a0b3c0cd01ce 0x6b405d830506aa 0x105205dc14f02c2)) (q (w 0x10220a7c40906c6 0x128202cc41500b2 0x184189416180e2 0x52405281b880c3) (w 0x5fe1bc817e843b 0x4a412581970009 0x49c09d813d0022 0xdca008c12106f2))) (q (q (w 0x109420e840d052e 0x89e08984c48243 0x502125c07d0839 0xeb4049805308a6) (w 0x5d41dc80e1072e 0xde408c818900f6 0x6dc033816f014a 0x76402780688233)) (q (w 0xe0c1be83cb071a 0x2540bd82b30032 0xe5c1d68391078e 0xefc141827f04fa) (w 0x6e405783b9077a 0x13e02b8055014a 0x5d40eb80dd0879 0xdcc18d812706a2))))) (q (q (q (q (w 0xacc13d827f04fa 0xefc21983c7055e 0x6dc1a48143077a 0x9ec1fb837280d3) (w 0x40401540dd8286 0xdf400083810716 0x124c02a80570036 0xe7c1ea8093012a)) (q (w 0x29415783e907be 0x38401480fe8003 0x49c1cf8175012a 0x9ec06e837307ea) (w 0x109403481bd0002 0x50c0c3818f0316 0x29403381b70692 0x6e4027842e8003))) (q (q (w 0x29420f841d0002 0x92c08c806704a6 0xf22000c3490286 0x11aa015c41500b2) (w 0x34407f404f81b2 0x15e07b800c80ab 0x1a614582890795 0x72068c10d0301)) (q (w 0x1fc002401d81da 0x376016840480ff 0xa3420e80810819 0x12040c27b0502) (w 0x35c07f400f801e 0xa1c01c41198062 0x93c12882810516 0x6e411b83eb0772)))) (q (q (q (w 0x6de155841c8073 0xeb40bd81d780fa 0x8de16f847e83b3 0x1072125c463083d) (w 0x2404b424f892a 0x5ec03c805d0266 0x1a41cb83a5075a 0x6e41f582510772)) (q (w 0x105421184590896 0x2620c80ab031e 0xb7c22480f503f9 0x9dc042800e80d3) (w 0xa0420e827b0102 0xaa411282c4801f 0xbc40ec837a8103 0x7ac0074085831e))) (q (q (w 0xaac11a822107ca 0xa04146841d081a 0xc6c18b808506d2 0x3e1858403031e) (w 0x63c1b282f10011 0xeec1fe800f0832 0x10640c780ab0372 0x2618584030496)) (q (w 0xaa404082c3041d 0x107c20281c90446 0x21604c80ab0152 0x884037823504e9) (w 0xbdc178849d02f6 0x3c1b240978556 0x9ec140841d012e 0xeb4042818f0782)))))) (q (q (q (q (q (w 0xeec00483fd0496 0x100c0c781b90772 0x2620c80850616 0x8dc16f83270969) (w 0x26004814308b2 0x101420680b70101 0xf4418f8230801f 0x1f403c830f0622)) (q (w 0x5e402d805d05e6 0xeb414384cb02ee 0x63c0dc83b9074a 0xa041274079820e) (w 0xd74130841f0782 0x52419f82df0812 0x21403c814308b2 0x10542108419031e))) (q (q (w 0x2620b800900f3 0x9ac1e882850465 0x6417a838304d2 0x11040bd805b00ba) (w 0xe5c1d683d50862 0x3c20f408180fa 0x26405580a9013e 0xdea007c0a50812)) (q (w 0x7541f940978806 0x99c1b3823d013f 0xa0415782b1042e 0xaa4016841f080a) (w 0xff41ef8179020a 0xe641cb83af08ca 0x1f418580290882 0xc6c114402d883a)))) (q (q (q (w 0x2de18c8315045a 0x3fc10a82c90611 0x2dc04083df0562 0x92c03e830b0502) (w 0xaac1bc841d005a 0xb620a84170932 0x206140843b03d1 0xac40f7823b013d)) (q (w 0xf7c2438267055e 0xe641cb803508ca 0xbc0188441000a 0xd6140807d0052) (w 0x16424281690675 0x99c1ed839f0862 0x1f41b08319045a 0xb240b981fc813f))) (q (q (w 0x3f407f80b300d2 0xd404f81bf0386 0xd84154841f0502 0x107424c83790616) (w 0x64420684990556 0x2420b802d030e 0x16405981c2805b 0xff4232820a806b)) (q (w 0xd601a843080d3 0x2540bd802908e5 0x7140d5839c813f 0x2ce05984a90386) (w 0x103414880b903ed 0x3ea05bc06f00e2 0x59c0994105819a 0xe6c1d7838502f6))))) (q (q (q (q (w 0xe2404f41698732 0xbbc1b4417b873e 0xeb41ec83fb090e 0xa0403e81790766) (w 0x5f417a84868357 0xd41cc83af08ca 0x6ac0c38191081a 0x76603e8415020e)) (q (w 0x2cc0e283a707d9 0xa405e81e98386 0x10c422081eb80b2 0xd840bc83b3070e) (w 0x107c03e8415020e 0x70a0fbc41703b2 0x61c0c8840d0172 0x105c0ec841f03ee))) (q (q (w 0x5dc0b3837e83b3 0xe641cd83af070a 0x39c066829482cf 0x111401480fd01fe) (w 0x1054204805902ce 0x7cc01b804c82cf 0x24c0ea831f0642 0xabc1b38369011a)) (q (w 0x10041ca83870562 0x5e40bd83b307d2 0x2cc2068071051a 0x59c24a404d80ce) (w 0x1054083804d02cf 0x24c0f58094809b 0x2dc0bc83b3070e 0x41c1b0804d083e)))) (q (q (q (w 0x76420e8417082a 0xd240b9404d8842 0x9c1bd80ef08de 0xa407e81db0556) (w 0x50c015814f00de 0x108408381bf0166 0x6442068417082a 0x76420e804d030e)) (q (w 0x4d2013c421082e 0x3f407f80e7019a 0x4bc0798104809b 0x70c0e2814307da) (w 0x24016802681df 0x10340598408805b 0x372082c0a1014e 0x2cc0f4840d013a))) (q (q (w 0x38412c40dd8132 0x26c202840d034e 0x71406e84090146 0x118206ec0990386) (w 0xd8420680ef00e2 0x3be0e18187082e 0x24016836101b9 0x1f405b841c8013)) (q (w 0x2de05980ee805b 0x6ac20e82ab0931 0x10640c780090206 0xa424040dd882e) (w 0x102402c8149009a 0xaa424c404d882a 0x105c03c80dd083e 0x1c0ea83c280f3)))))))) (q (q (q (q (q (q (q (w 0x7d400b823f006e 0x24c15782b106ce 0xfec047808d012a 0xeb41ca8387078e) (w 0x1c414681790766 0x59c20e40078322 0x1c20680b30356 0xbbc08d4037820a)) (q (w 0x7bc0ea825307fa 0xf5c04083990752 0x107403e80350502 0x1642048105055a) (w 0xa8c20240358166 0x61c24c82ab006a 0x414003840d006e 0x105c00481030616))) (q (q (w 0x1e4082802700f2 0xb41db8092800f 0x1640e18187004f 0x40c20b80b30172) (w 0x1c20f80790012 0x47c1d381b4806b 0x16401480bd0386 0x1e41b08027012a)) (q (w 0xecc1c38007083e 0x10340c8807102f2 0x240818417006a 0x2cc02c8130804f) (w 0x2dc2044035882a 0xe1401a840d0136 0x50c01681790762 0x2640e181c5030e)))) (q (q (q (w 0x1054003841f004e 0x1e40048103082e 0x6c40d980ca800f 0xe5c1d6809e8013) (w 0xdd40f082a0804f 0x9ba01ac2fb005b 0xb6016803781a6 0x1e607f820905b5)) (q (w 0xa841b7832b0441 0x20601b830703c2 0x27e0f381e30611 0xa8405bc1df039e) (w 0xd4065832d06e6 0x1c21280810012 0x37601383b88103 0x50c22c82df099d))) (q (q (w 0x3bc06e81b881df 0x1c40c68007084a 0x20420c8417081a 0x4e00980328103) (w 0x1dc0f8804b07e5 0x1194047808d0092 0xcc406540338726 0x2422c8121006a)) (q (w 0x3ec06680d30966 0x9c0bb807d01ce 0x41c21283a5075a 0x9e04584150842) (w 0xdcc1b780370011 0x241b5849e8093 0xd401680ca8013 0x116402483310012))))) (q (q (q (q (w 0x105c01383b90372 0x2620c8007084a 0x32c19980b70399 0x109417d803705f2) (w 0x9e1b98375000e 0x61c016c007084a 0xf82004c0810012 0xa741bc835b05f2)) (q (w 0xd6003842506de 0x32c07980f506e9 0x34c07e80350662 0xa4003842501fe) (w 0x6e404a814308b2 0xecc1c383ad0772 0x1054210810702f2 0x1064206818d00e2))) (q (q (w 0x260408009082e 0x105c08380810841 0x61c0134035882a 0x109420b8009009a) (w 0x2601a8419000e 0x9e11d81ef0785 0xac402d805d0036 0x11042498267055e)) (q (w 0xe1c1ec83c70862 0x107c03e81790766 0xa8414f841d03a6 0x109a024c27b052e) (w 0x5c1be404b80e2 0xbf404a805b00ba 0x23c078838100e2 0x5e41d98395070e)))) (q (q (q (w 0x6ec0dc8147028a 0x1c413d8419082a 0x1054024840d0096 0x17400c8026802f) (w 0x99c15782b100b6 0x24c04a817d0926 0xe5c1d683d5078e 0x9e03e83b9077e)) (q (w 0x6c0be844f0925 0x16c02e837d0032 0x6603e8093012a 0x99c157822f04a9) (w 0xe641cb846507be 0xe8422f84210032 0x51c13183810186 0x10540a184590296))) (q (q (w 0x106403e81d300ce 0x2c411580128037 0xa41c08101080a 0x4e03e80950032) (w 0x30c1e681010431 0x8ec0f783a3038e 0x124c13382af0562 0xe641cb846507be)) (q (w 0x9c00d81bd0026 0x10740e9841f00fa 0x103414b82a1053e 0x5c0c5818d0312) (w 0x4e13d8419082a 0xabc0c5823b01bd 0x6f40f78267025a 0xe141ef821d00f6)))))) (q (q (q (q (q (w 0xe5c01383a908ca 0x10c41eb83990736 0x10740e9841f00fa 0x9ec14b82a1053e) (w 0xedc0b040178292 0x5c206818d00e2 0x24009840900b2 0x109420a8417006a)) (q (w 0x10640428419000e 0x70405e84088013 0xdca009c143029a 0xa940654017824e) (w 0x2cc0df8173002e 0x240038425035e 0x6a400b81be8033 0xfa42458306802f))) (q (q (w 0x1c4141817b006e 0xdc1b7401b882e 0x9cc10084be804f 0xdac1228305060e) (w 0xdec00d841d004e 0x32c0c3841f020a 0x642068017035a 0x9e00384250012)) (q (w 0xb201ac2a5017d 0x97c07d4027804e 0xe1409980cd006f 0x105c03884a10736) (w 0x5340d7840d00b2 0x6b406584690812 0x9c00384250352 0x12620a84230012)))) (q (q (q (w 0x109400b82a502e1 0x70c05e81bf000e 0x5e01380090092 0x78400d82930839) (w 0x6bc1b680cb081a 0x10940c381a9035a 0x107c0828017000e 0x12c420e40278012)) (q (w 0xfa41cf843102c2 0x102402c84bd055e 0x12620f827b082a 0x12e0f081fb060d) (w 0x57c0b280cb05f6 0x9c0df8049009b 0x1c2128417020a 0x9e20f80170012))) (q (q (w 0xe641eb802b0065 0x105425080590136 0x10240a6840904f6 0x6a40d680cb08d2) (w 0x108c0048415030e 0x107414c81d3081a 0xa7c20b828f0856 0x5c0038425004e)) (q (w 0x2f401580968067 0xcc0e180130132 0x9c14f828f0856 0x109420a8417002e) (w 0x4e2118009000e 0x61c082801b036d 0x5e0d681a90196 0x64016840d084a))))) (q (q (q (q (w 0x107c00380090026 0x5340b481608033 0x1034234840900b2 0x6a40d681af0196) (w 0x6200dc415030e 0x103200cc0130552 0x6fa00bc0b3002e 0x4140248017009a)) (q (w 0x109400480130032 0x5e20f8417000e 0xadc215801b0385 0x6400b82a7053e) (w 0x109420b84230026 0x109405d8009000e 0x1242003c009000e 0xd9421c831b049a))) (q (q (w 0x112418482f7042a 0x92412e400985be 0xb7c11b81fd06ba 0x111a009c34908de) (w 0xcac1b940178866 0x6e22e80068033 0x6dc140807d00d1 0x9e0038345082e)) (q (w 0x9c08181d702f1 0x6c1dc83ad0776 0x107c0c780ab0372 0xd9200dc425082e) (w 0xe41dd83fd05da 0x63c21080ab0372 0x6c2288417083e 0x18200dc423084a)))) (q (q (q (w 0x364186813b003e 0x5442048007068e 0x6e211801b0286 0x9e0ab815d0195) (w 0xefc1fe83c70011 0x260c7841f0776 0x240dc81430025 0x6c20b8425031e)) (q (w 0x4ec00f84aa8013 0x1062009c0d9061a 0x107c20c80ab0012 0xc1c10380fe8013) (w 0x55406582fb0037 0xaac06c80010812 0x1c20b837b054a 0xd1c00380130846))) (q (q (w 0x48c1b84001800e 0x7c25b402b824e 0x240008418805b 0xac413d83b48003) (w 0x6340dc83bf078e 0xd5410a8377081a 0xd4182830703c2 0x105c0a18157004e)) (q (w 0xd040094027800e 0x107c0008027000e 0x1222000c0090832 0x2ac0004009868e) (w 0x11d2000c419083e 0x400380d904de 0x3e154800e8003 0x40ac81a70385))))))) (q (q (q (q (q (q (w 0x9e00081c5000e 0xb2019c0e903f9 0x3b41e7403581ae 0x126018826c8073) (w 0x11f2026c0f70891 0xb9c16c405b80e6 0x16e141805a80bb 0xc22030c1a30985)) (q (w 0x3ac0c1406785d6 0x1c6041807e80d3 0x32a034c1a100d1 0x32a03bc19f0346) (w 0x6b419a407b833a 0x47c094831480fb 0x29c203408186f2 0x133c08b40858156))) (q (q (w 0x22e1bc80d505ce 0x9a03ec0c900f9 0xb8c0fe4027816a 0x7e4012408d818a) (w 0x1a60418068804b 0x1f2013c0270001 0xfc0cb407d8176 0x22e0ae808a8107)) (q (w 0x4a047c3470581 0x31c0454013868e 0x16e050805a8117 0x32a04bc0ad0885) (w 0x44400240a781ea 0xfe01f8062815b 0xda00ac09f0029 0x2b40c0403781c6)))) (q (q (q (w 0x884033409f834a 0x11c2474067839a 0x2c61d58092808f 0xc8a021c10f0085) (w 0x10c0c040b58072 0x8c03f40438306 0x17205bc43f094a 0x1fc05a405d81a6)) (q (w 0x1a4065407f8072 0x6e40c3800c80d3 0x2f6251839a816b 0x6fc05fc075071d) (w 0xc0c12b40c38336 0x376197841281af 0xd5a01ec1110079 0x35a06ec2e901ba))) (q (q (w 0xde406e82b50572 0x41ff80ca81af 0x37e14d81ca81bb 0x29604280a50835) (w 0x342073c2b1083d 0x1022068c00500e2 0x3ae20681650136 0x1022055c0ab083d)) (q (w 0x28404d841f02b6 0x9e013840d000e 0x3aa04dc099043d 0x32c0e181c50332) (w 0x26401383dd0136 0x9c0078418804f 0x3e01384190156 0x101405480b30831))))) (q (q (q (q (w 0x2742064027801e 0x9e0078405004e 0x101401380a30811 0x68403d400f801e) (w 0x86c126849a804f 0x3c03080dd08ce 0x136026807480c3 0xf1402282710471)) (q (w 0x43c04081810632 0x3c0378094808b 0xc2410282d680f7 0x32c17180d301fe) (w 0x2660e482988103 0x26e1f4839f0941 0x20404c812708e1 0x103204ec19b037e))) (q (q (w 0x9ec04882af0136 0x107c129806f08e2 0x20404e8411024e 0x66c0e181bf0812) (w 0x1054007807d0186 0xb44109407d800e 0x1b2048c37901f2 0x24412c80c1002a)) (q (w 0x115c0438279048e 0x11b40e8800501a2 0x1c0cf8373018e 0xb3c101830880db) (w 0xb4c180820c810f 0xdec03c80f9010e 0x4941b9802500da 0xac1f78411024e)))) (q (q (q (w 0x5bc0b68081033e 0x1dc0fd4025800e 0x3e4006402b8602 0x7b4040820d033e) (w 0xac18382f905f6 0x34c04382d305c2 0x11b41bd849500f2 0xccc028812a8057)) (q (w 0xbec040819f021a 0x1418483050442 0x14623680db059a 0xe6c18d825307e1) (w 0xec03d812b00d6 0x54060818108ae 0x31c0cf80d1021a 0xa40188081000a))) (q (q (w 0x3ec07f825901d2 0x11b422c802500a2 0x5600383490056 0x84124819f08f1) (w 0xb2c15f80a7039a 0xc1c25d82e1091a 0x37c11184c90132 0x1c0158379002a)) (q (w 0x99200ac07d0692 0x58c15a81dd048e 0x32c198847f0922 0x1341bd82d301ba) (w 0x2ec19f82d505be 0x5600380150846 0x3f2010c0c903f9 0x20424180e9040a)))))) (q (q (q (q (q (w 0x108c16f846f05a6 0x1c21182df0042 0x15c0fe4021802a 0xe40684025860a) (w 0x10d405a402b804e 0xb7420c84590696 0x342568025032a 0xe61a48007001e)) (q (w 0x106422c84370325 0x1ea01dc349001e 0x6fc0c08143017a 0x1c014803b032a) (w 0x164058404d884a 0x6540df814302be 0x125420e80730076 0x13407f80cd059a))) (q (q (w 0x1054007802b081a 0x43416e808d084a 0x3b40038049000a 0x3a404680cb03fa) (w 0x842288039000e 0xef200ac2c7002a 0xe7c2224017802e 0x107c25e82b307d2)) (q (w 0x860148409001e 0x8420982bb0031 0x2ec07f8309042a 0x38407281650386) (w 0x1054065819b037e 0x1d200cc007002a 0x90a010c0070336 0x13342388429022a)))) (q (q (q (w 0x8400c810f065a 0x6600380150336 0x43c02182430851 0x152010c115018e) (w 0x3407680050062 0xdcc08a80210196 0xcac17c8066801b 0x3419680cb0096)) (q (w 0x11ea006c007002a 0x844030402187f2 0x35c0108143083e 0xcf4174837b099e) (w 0x6da010c419001e 0xae00782b10506 0xc0401584c9083d 0x69420684bb042a))) (q (q (w 0x6e41df83c7000e 0x1064007818708b2 0x841b784990032 0x640c38007002a) (w 0x85424b80e68057 0x9ec1b6830703c2 0x6e41df83c70056 0x54007802108b2)) (q (w 0x1c0c380190832 0xc1400b81b88043 0xc941b5842308b2 0x67c06580210636) (w 0x3c003800d030e 0x3600c8419002a 0x1c00681a300e9 0x1c1718194801b))))) (q (q (q (q (w 0xda41778268802f 0x125420e81e500e6 0xf541fe840308c6 0x109418583b90776) (w 0x8dc22c4019881a 0x9c00c81b90286 0x3400a800f05c6 0x5c20c8007030e)) (q (w 0x9c01d840c802f 0xb7c1718423032a 0xb740068425000e 0x2fc00bc0170636) (w 0x2e40444019800e 0x12f408a8499054e 0x24c1cd8433069e 0x1044093806f0046))) (q (q (w 0x6402c817107de 0x3c0e181bf0286 0x5c16e8007002a 0x12403f40198846) (w 0xe5c1dc8193081a 0xb2407f8029012a 0x1bc1a18499008a 0x116403a80430196)) (q (w 0x5400780190832 0x5c003800d084a 0x9200ac2df05c6 0x1c00680150066) (w 0x361a3845a800f 0x561a0833907cd 0x2b200bc139003d 0x102a00cc137006a)))) (q (q (q (w 0xd4a010c085014a 0xb200bc0170032 0x6a00cc0cf02b2 0x5fa00dc04f01b2) (w 0x640658153023e 0x32c0a981bf0036 0x661e9801b0032 0x20a00bc017027d)) (q (w 0x4ea00dc03d01e6 0x17200bc341002e 0xde403c4023867e 0xdcc0ff840e804b) (w 0xb9c1728077039a 0x640034027864a 0xc9423d40018002 0xae06a80168053))) (q (q (w 0x422016c1190009 0xc609f814101ca 0x32019c0c5006d 0xd1c2164035823a) (w 0x364032403781b2 0xe0248003003e 0x36404784c70061 0x6420c401f868e)) (q (w 0xe618b84208063 0x108201dc30b058d 0xc9c210403d8226 0x11623b84208087) (w 0x1082024c10b0841 0x89c210404b8652 0x13e2678420809b 0x52028c0b70841))))))))) (q (q (q (q (q (w 0x9c21040158616 0xa60148420804f 0x112202ac0c505fd 0x104016405785f6) (w 0x2c03240038006 0x52001c0030082 0xca005c2e702ba 0xa4027825b004e)) (q (w 0x56260816b06f2 0x86a013c2e7009d 0x3941bc82d90406 0x9e02a802701c2) (w 0x10c13281dd0045 0x9c1bc82e706b2 0x86a00ac0150552 0xde423d80430442))) (q (q (w 0x38c00b4015802a 0x200bc15d0972 0x11c120402380e2 0x9e025804902ae) (w 0xaa014c0350619 0x2e005808b02ba 0xae093811d0071 0xd6a016c46d0159)) (q (w 0x1c1bc81570022 0x1a404f40118002 0xce00080070046 0x7404484af006d) (w 0x406583e3000e 0x46401683e30046 0x400880170196 0xaac25e824d000e)))) (q (q (q (w 0xec00440118552 0x401184550066 0xc74140834c8013 0x242064017884a) (w 0x107420f811900b6 0x14c01d801e8013 0x420e80170012 0x107c00c841902a2)) (q (w 0x1c00884230556 0x6940284009801e 0xa4001802a801f 0xde400982a502ea) (w 0x132001c0090032 0xd34226831b045a 0x2ba009c28300e6 0x14421281870502))) (q (q (w 0x544009840d001e 0x46400c8419083a 0x4400484230006 0x64010841f0556) (w 0xe20482a9000e 0x8c0a180970819 0x107c01683e3027a 0x441bc82a90232)) (q (w 0x262128001000e 0x612007c379004d 0x55c08c8029007e 0x2c06540118006) (w 0x18a005c0030022 0x15c00440118036 0xc400580110006 0x2600380010232))))) (q (w 0x46400680110195 0xc00a803d001e 0xaac0048001000e 0x36401d80248007) (w 0xbc0024009800e 0x46402280ff00be 0x1c004800301b2 0x383d30002))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2451796 : (runProg 5 (evenMask 217) (s2451796,get4 s2451796 0) p2451796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h15 h23 h43 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u53 := (R (R (R Z4119 u43 43) u107 107) u117 117)
  have u56 := (R u63 (R u55 (R u53 Z2808 53) 55) 63)
  have u51 := (R u63 (R u55 (R u53 Z2817 53) 55) 63)
  have u115 := (R (R (R Z4118 u43 43) u51 51) u107 107)
  have u120 := (R (R (R Z4120 u43 43) u56 56) u107 107)
  have good : Claims4 f s2451796 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u103 Z1988 103),Z3879,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z651,Z2332,Z651,Z651⟩,⟨Z1199,(R u120 Z2897 120),Z1199,Z1199⟩,⟨(R (R Z1496 u95 95) u125 125),Z3319,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R u120 (R u103 Z2043 103) 120),(R (R Z4121 u43 43) u107 107),(R u65 Z233 65)⟩,⟨(R u15 Z781 15),Z2374,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u82 Z1323 82),Z2972,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1534,Z3488,Z1534,Z1534⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2145 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z827 u79 79),(R Z2484 u128 128),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R Z1393 u95 95),(R u127 Z3051 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3619,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z546,Z2268,Z546,Z546⟩,⟨(R u82 Z998 82),(R u120 (R u115 Z2679 115) 120),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1433,Z3177,Z1433,Z1433⟩,⟨(R u98 Z1837 98),Z3759,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u103 Z2002 103),(R (R Z3929 u43 43) u107 107),(R u1 Z100 1)⟩,⟨(R Z666 u79 79),Z2341,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1262,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z1262,Z1262⟩,⟨Z1501,Z3339,Z1501,Z1501⟩⟩,⟨⟨Z300,Z2052,Z4132,Z300⟩,⟨(R u15 Z785 15),(R u127 (R u103 Z2416 103) 127),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u82 Z1332 82),Z2995,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1539,Z3575,Z1539,Z1539⟩⟩,⟨⟨Z460,(R u98 Z2157 98),Z460,Z460⟩,⟨(R u82 Z910 82),(R u115 Z2624 115),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1400,Z3071,Z1400,Z1400⟩,⟨(R u98 Z1736 98),Z3639,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z591,(R (R Z2300 u47 47) u61 61),Z591,Z591⟩,⟨(R u87 Z1051 87),(R u120 Z2691 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1439,(R (R Z3201 u61 61) u64 64),Z1439,Z1439⟩,⟨Z1850,Z3764,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u103 Z2009 103) u119 119),Z3952,(R u65 Z128 65)⟩,⟨Z701,Z2359,Z701,Z701⟩,⟨Z1273,(R (R Z2938 u59 59) u61 61),Z1273,Z1273⟩,⟨Z1510,Z3434,Z1510,Z1510⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R (R Z2086 u33 33) u43 43),(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,⟨Z814,(R (R Z2459 u47 47) u64 64),Z814,Z814⟩,⟨(R (R Z1364 u31 31) u59 59),Z3004,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1545,Z3593,Z1545,Z1545⟩⟩,⟨⟨Z495,Z2240,Z495,Z495⟩,⟨(R u87 Z949 87),(R u115 Z2640 115),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1413,(R Z3097 u64 64),Z1413,Z1413⟩,⟨(R u115 (R u103 Z1791 103) 115),Z3706,(R u115 (R u103 Z1791 103) 115),(R u115 (R u103 Z1791 103) 115)⟩⟩,⟨⟨(R u15 Z621 15),Z2315,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u18 Z1088 18),(R u55 (R u53 Z2704 53) 55),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1444,(R (R Z3225 u125 125) u128 128),Z1444,Z1444⟩,⟨(R u34 Z1912 34),Z3860,(R u34 Z1912 34),(R u34 Z1912 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z2034 u39 39) u56 56),(R (R Z4068 u43 43) u107 107),(R u1 Z206 1)⟩,⟨Z777,Z2367,Z777,Z777⟩,⟨Z1288,(R Z2964 u125 125),Z1288,Z1288⟩,⟨Z1529,Z3462,Z1529,Z1529⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z2112 u97 97) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z819,Z2466,Z819,Z819⟩,⟨Z1381,(R Z3016 u114 114),Z1381,Z1381⟩,⟨(R (R Z1629 u31 31) u64 64),Z3614,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),Z2262,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u115 (R u87 Z961 87) 115),(R (R u115 Z2645 115) u119 119),(R u115 (R u87 Z961 87) 115),(R u115 (R u87 Z961 87) 115)⟩,⟨Z1425,(R Z3119 u128 128),Z1425,Z1425⟩,⟨(R u34 Z1812 34),Z3739,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨(R u15 Z630 15),(R Z2328 u125 125),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u87 Z1167 87),(R u120 Z2793 120),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u127 Z3258 127),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z1936 98),Z3868,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u103 Z1989 103),Z3881,(R u65 Z28 65)⟩,⟨Z652,Z2333,Z652,Z652⟩,⟨Z1235,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z1235,Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),Z3327,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R u120 (R u103 Z2045 103) 120),(R (R Z4122 u43 43) u107 107),(R u65 Z237 65)⟩,⟨(R u15 Z782 15),Z2375,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u82 Z1325 82),(R Z2989 u50 50),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1535,Z3495,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2148 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2485 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1394,(R u127 (R u115 Z3055 115) 127),Z1394,Z1394⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),Z3632,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z2269,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z1000 82),(R u120 (R u115 Z2680 115) 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1436,(R (R Z3198 u61 61) u64 64),Z1436,Z1436⟩,⟨(R u98 Z1838 98),Z3760,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u103 Z2005 103) u119 119),Z3931,(R u65 Z125 65)⟩,⟨Z671,Z2343,Z671,Z671⟩,⟨Z1265,Z2912,Z1265,Z1265⟩,⟨Z1502,Z3384,Z1502,Z1502⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u120 Z2056 120),Z4140,(R (R Z323 u23 23) u39 39)⟩,⟨(R u15 Z787 15),(R u127 (R u103 Z2422 103) 127),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1337,Z2997,Z1337,Z1337⟩,⟨Z1540,Z3578,Z1540,Z1540⟩⟩,⟨⟨Z472,(R u98 Z2160 98),Z472,Z472⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u115 Z2628 115),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1401,(R (R Z3093 u59 59) u64 64),Z1401,Z1401⟩,⟨(R u98 Z1739 98),Z3641,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z612,(R (R Z2302 u47 47) u61 61),Z612,Z612⟩,⟨Z1057,(R u120 Z2692 120),Z1057,Z1057⟩,⟨Z1440,Z3221,Z1440,Z1440⟩,⟨(R u103 Z1880 103),Z3823,(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩⟩,⟨⟨⟨Z185,(R (R u103 Z2010 103) u119 119),Z3960,Z185⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2361,(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1274,Z2941,Z1274,Z1274⟩,⟨Z1516,Z3452,Z1516,Z1516⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z2088 u33 33) u43 43),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z815,(R (R Z2460 u47 47) u64 64),Z815,Z815⟩,⟨(R (R Z1366 u31 31) u59 59),Z3010,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1546,Z3595,Z1546,Z1546⟩⟩,⟨⟨Z512,Z2242,Z512,Z512⟩,⟨(R u115 (R u87 Z950 87) 115),(R (R u115 Z2641 115) u119 119),(R u115 (R u87 Z950 87) 115),(R u115 (R u87 Z950 87) 115)⟩,⟨Z1421,Z3111,Z1421,Z1421⟩,⟨Z1799,Z3730,Z1799,Z1799⟩⟩,⟨⟨(R u15 Z622 15),(R Z2323 u125 125),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u82 Z1107 82),(R u55 (R u53 Z2713 53) 55),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1445,(R (R Z3226 u125 125) u128 128),Z1445,Z1445⟩,⟨(R u34 Z1917 34),Z3861,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u103 Z2039 103),Z4070,(R u1 Z207 1)⟩,⟨(R u15 Z778 15),Z2369,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u18 Z1306 18),Z2965,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1530,Z3463,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z2119 34),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z820,Z2476,Z820,Z820⟩,⟨(R Z1389 u95 95),(R Z3017 u114 114),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z1630 u31 31) u64 64),Z3615,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z524 15),Z2265,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u115 (R u87 Z962 87) 115),(R (R u115 Z2646 115) u119 119),(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩,⟨Z1426,(R Z3120 u128 128),Z1426,Z1426⟩,⟨(R u98 Z1826 98),Z3741,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u15 Z632 15),Z2329,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u120 Z2794 120),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z1942 98),Z3873,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u103 Z1991 103),(R (R Z3907 u43 43) u107 107),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z653,Z2335,Z653,Z653⟩,⟨Z1247,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z1247,Z1247⟩,⟨(R (R Z1499 u95 95) u125 125),Z3333,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R u103 Z2046 103),(R (R Z4123 u43 43) u107 107),(R u65 Z238 65)⟩,⟨(R u15 Z783 15),Z2377,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u82 Z1328 82),Z2992,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1536,Z3572,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2151 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z906 82),(R Z2486 u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1395,(R u127 Z3057 127),Z1395,Z1395⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),Z3633,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z2271 u107 107),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z1011 82),(R u115 Z2681 115),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1437,(R (R Z3199 u61 61) u64 64),Z1437,Z1437⟩,⟨(R u98 Z1839 98),Z3762,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u103 Z2007 103) u119 119),(R (R Z3950 u43 43) u107 107),(R u65 Z126 65)⟩,⟨Z694,Z2345,Z694,Z694⟩,⟨Z1267,(R (R Z2933 u59 59) u61 61),Z1267,Z1267⟩,⟨Z1503,Z3412,Z1503,Z1503⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z2064,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,⟨Z793,Z2435,Z793,Z793⟩,⟨(R Z1362 u31 31),Z2998,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z1541,Z3589,Z1541,Z1541⟩⟩,⟨⟨(R Z483 u2 2),Z2223,(R Z483 u2 2),(R Z483 u2 2)⟩,⟨Z917,(R u115 Z2629 115),Z917,Z917⟩,⟨Z1404,(R (R Z3094 u59 59) u64 64),Z1404,Z1404⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3690,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z613,Z2309,Z613,Z613⟩,⟨(R u87 Z1063 87),(R u55 (R u53 Z2701 53) 55),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1442,Z3223,Z1442,Z1442⟩,⟨(R (R Z1903 u97 97) u117 117),Z3833,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z2011,(R (R Z4039 u43 43) u107 107),(R Z190 u66 66)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2363,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1280,(R Z2960 u125 125),Z1280,Z1280⟩,⟨Z1527,Z3456,Z1527,Z1527⟩⟩,⟨⟨Z406,Z2096,Z406,Z406⟩,⟨Z817,Z2462,Z817,Z817⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3013 u114 114),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1551,Z3596,Z1551,Z1551⟩⟩,⟨⟨(R u15 Z513 15),(R Z2247 u43 43),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u115 Z952 115),(R (R u115 Z2642 115) u119 119),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1423,Z3112,Z1423,Z1423⟩,⟨(R u34 Z1810 34),Z3733,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z625,(R Z2325 u125 125),Z625,Z625⟩,⟨(R u82 Z1109 82),(R u55 (R u53 Z2716 53) 55),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1446,(R (R Z3227 u125 125) u128 128),Z1446,Z1446⟩,⟨(R u34 Z1918 34),Z3864,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u120 (R u103 Z2040 103) 120),(R (R Z4114 u43 43) u107 107),(R u65 Z231 65)⟩,⟨(R u15 Z779 15),Z2370,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u82 Z1316 82),Z2966,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1532,Z3465,Z1532,Z1532⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z2131 34),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z822,Z2479,Z822,Z822⟩,⟨(R Z1390 u95 95),(R u127 Z3045 127),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3616,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z529 15),Z2266,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z970,Z2647,Z970,Z970⟩,⟨Z1429,(R Z3122 u128 128),Z1429,Z1429⟩,⟨(R u98 Z1827 98),Z3756,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u15 Z634 15),Z2330,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R u120 Z2795 120),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3317,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u98 Z1943 98),Z3874,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u103 Z1993 103),Z3925,(R u1 Z99 1)⟩,⟨Z663,Z2339,Z663,Z663⟩,⟨Z1248,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z1248,Z1248⟩,⟨Z1500,Z3337,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z239 65),(R u120 (R u103 Z2047 103) 120),Z4124,(R u65 Z239 65)⟩,⟨(R u15 Z784 15),(R u127 Z2411 127),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u82 Z1329 82),Z2994,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1538,Z3574,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2154 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z907 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1399,(R u127 (R u115 Z3062 115) 127),Z1399,Z1399⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3637,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z565,(R (R Z2299 u47 47) u61 61),Z565,Z565⟩,⟨Z1023,(R u115 Z2682 115),Z1023,Z1023⟩,⟨Z1438,(R (R Z3200 u61 61) u64 64),Z1438,Z1438⟩,⟨(R u98 Z1841 98),Z3763,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u103 Z2008 103) u119 119),Z3951,(R u65 Z127 65)⟩,⟨Z695,Z2358,Z695,Z695⟩,⟨Z1268,(R (R Z2934 u59 59) u61 61),Z1268,Z1268⟩,⟨Z1504,Z3417,Z1504,Z1504⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z2070,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,⟨Z796,(R (R Z2458 u47 47) u64 64),Z796,Z796⟩,⟨(R (R Z1363 u31 31) u59 59),Z3003,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1542,Z3591,Z1542,Z1542⟩⟩,⟨⟨(R Z484 u2 2),Z2235,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u87 Z948 87),(R u115 Z2630 115),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1406,(R (R Z3096 u59 59) u64 64),Z1406,Z1406⟩,⟨(R u115 (R u103 Z1778 103) 115),Z3697,(R u115 (R u103 Z1778 103) 115),(R u115 (R u103 Z1778 103) 115)⟩⟩,⟨⟨Z618,Z2311,Z618,Z618⟩,⟨(R (R Z1074 u81 81) u117 117),(R u55 (R u53 Z2703 53) 55),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z1443,(R (R Z3224 u125 125) u128 128),Z1443,Z1443⟩,⟨(R u34 Z1906 34),Z3848,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2026,(R (R Z4054 u43 43) u107 107),(R u1 Z195 1)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2365,(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1286 u81 81),(R Z2961 u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z1528,Z3460,Z1528,Z1528⟩⟩,⟨⟨(R u1 Z408 1),Z2109,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z818,Z2465,Z818,Z818⟩,⟨Z1370,(R Z3015 u114 114),Z1370,Z1370⟩,⟨Z1606,Z3613,Z1606,Z1606⟩⟩,⟨⟨(R u15 Z517 15),Z2261,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u87 Z960 87),(R (R u115 Z2643 115) u119 119),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1424,(R Z3118 u128 128),Z1424,Z1424⟩,⟨(R u34 Z1811 34),Z3735,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z628,(R Z2326 u125 125),Z628,Z628⟩,⟨(R u82 Z1120 82),Z2753,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z3229 u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z1932 98),Z3866,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u103 Z2042 103),(R (R Z4115 u43 43) u107 107),(R u65 Z232 65)⟩,⟨(R u15 Z780 15),Z2371,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u82 Z1319 82),Z2971,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1533,Z3467,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z2137 34),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z825 u79 79),(R Z2482 u128 128),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R Z1392 u95 95),(R u127 (R u115 Z3049 115) 127),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),Z3618,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩⟩,⟨⟨Z541,Z2267,Z541,Z541⟩,⟨(R u18 Z971 18),(R u120 (R u115 Z2678 115) 120),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1432,(R Z3123 u128 128),Z1432,Z1432⟩,⟨(R u98 Z1836 98),Z3758,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z650,Z2331,Z650,Z650⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R Z2804 u114 114) u117 117),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3318,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1948 98),Z3875,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2451796 ok2451796)
