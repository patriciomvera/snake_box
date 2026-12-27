import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2049255 : Store4 := (node (node (node (node (node (lf 155655) (lf 96218677297294) (lf 9003002018649834406036) (lf 3309867)) (node (lf 122887) (lf 16443154611) (lf 1843297) (lf 131951865233436)) (node (lf 102814874558611) (lf 35737953509409) (lf 58830449360938) (lf 102814874558611)) (node (lf 1384489) (lf 15906480331) (lf 68727329415253) (lf 1384489))) (node (node (lf 11208351879) (lf 106114751783081) (lf 14430036119) (lf 3178845)) (node (lf 7674566190327676371080) (lf 101167352037526) (lf 63229100089443) (lf 136351656640566)) (node (lf 990879889489035404) (lf 5839069255) (lf 13429788191944845393964) (lf 990879889489035404)) (node (lf 1400875) (lf 1712209) (lf 1117027414004367540) (lf 1400875))) (node (node (lf 5033287691) (lf 8855301943827497320592) (lf 1117015867454554312) (lf 95667175669776)) (node (lf 10403111059) (lf 136902151184553) (lf 128108608413863) (lf 136352327729216)) (node (lf 53330676293661) (lf 5973352521) (lf 1974385) (lf 53330676293661)) (node (lf 1053937981860438154) (lf 1008921229187940496) (lf 136905574121656) (lf 1053937981860438154))) (node (node (lf 86321394720907) (lf 102816619585683) (lf 8389369885) (lf 1572928)) (node (lf 10256777044238822162438) (lf 12550750362) (lf 136904835915977) (lf 131957099724906)) (node (lf 56628003266567) (lf 876619) (lf 63779392733266) (lf 56628003266567)) (node (lf 1062946280693907596) (lf 133055269986450) (lf 3187075) (lf 1062946280693907596)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 47834326425623) (lf 3277107)) (node (lf 79174434898054) (lf 1098979476296319124) (lf 53332488683600) (lf 105564793733166)) (node (lf 102265051635850) (lf 35737886392352) (lf 129207851638955) (lf 102265051635850)) (node (lf 7046832169) (lf 14027432077) (lf 13724936101522781667380) (lf 7046832169))) (node (node (lf 13356032135) (lf 132504104607919) (lf 66526963769431) (lf 3211625)) (node (lf 7674638256168252833928) (lf 66524279136309) (lf 133606435250403) (lf 123157785346106)) (node (lf 1812127759) (lf 5839052807) (lf 132507057873069) (lf 1812127759)) (node (lf 10994736874783114616842) (lf 7584096337) (lf 66528306077785) (lf 10994736874783114616842))) (node (node (lf 10403029131) (lf 32439284441139) (lf 5570650139) (lf 117657408552976)) (node (lf 14161240211) (lf 1116998273120780456) (lf 127558852591782) (lf 133055269191766)) (node (lf 123708011454609) (lf 14564270279) (lf 62129386946608) (lf 123708011454609)) (node (lf 3288703019) (lf 1728595) (lf 68727329366077) (lf 3288703019))) (node (node (lf 112711552835723) (lf 837769598330101906) (lf 139103322218701) (lf 1917034)) (node (lf 117657878806662) (lf 35738222026781) (lf 136905372803241) (lf 133057014022256)) (node (lf 127005338443943) (lf 15705145547) (lf 134706483716307) (lf 127005338443943)) (node (lf 216198623455920142) (lf 6241853525) (lf 3326211) (lf 216198623455920142)))) (node (node (node (lf 4764852231) (lf 62126769446957) (lf 47834259308566) (lf 3195205)) (node (lf 1187857) (lf 30790016876566) (lf 15101305049) (lf 131953073193006)) (node (lf 3394471143134332141580) (lf 12953452704) (lf 129207784521898) (lf 3394471143134332141580)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 139104664576213) (lf 15637749927))) (node (node (lf 110512261177481) (lf 132503030833297) (lf 12691900403601495457864) (lf 3285391)) (node (lf 5570224147) (lf 66524816023605) (lf 1892455) (lf 136351925076026)) (node (lf 1745010702) (lf 118210990497927) (lf 139104396091597) (lf 1745010702)) (node (lf 102815948431499) (lf 132506252353741) (lf 66528238960728) (lf 102815948431499))) (node (node (lf 11476787339) (lf 11289668611578937106450) (lf 5503533082) (lf 131951059927056)) (node (lf 98966516703378) (lf 33539064422427) (lf 66527500755017) (lf 131956428636256)) (node (lf 434221) (lf 15638077641) (lf 132506789224625) (lf 434221)) (node (lf 7315267629) (lf 5839151123) (lf 68727262117948) (lf 7315267629))) (node (node (lf 112711552966797) (lf 3825639475) (lf 139103053652125) (lf 2064508)) (node (lf 3959660571) (lf 35738221977629) (lf 1117024664621465768) (lf 138555109113976)) (node (lf 100617059360903) (lf 5436448843) (lf 134156727894226) (lf 100617059360903)) (node (lf 25841342136334) (lf 14832804051) (lf 3277079) (lf 25841342136334)))) (node (node (node (lf 10134560903) (lf 91882494582086001678942224) (lf 14564384967) (lf 3162439)) (node (lf 114909770817679) (lf 101717107859607) (lf 15101272225) (lf 126456051843126)) (node (lf 8117288054694580748428) (lf 1745097) (lf 68726792478797) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 5369315398) (lf 139104933028021) (lf 12416524425))) (node (node (lf 1138699) (lf 132504104607889) (lf 136903762043081) (lf 3187075)) (node (lf 10134659219) (lf 106115288719529) (lf 57181517430822) (lf 126456722931776)) (node (lf 6509830173) (lf 126457260597382) (lf 1135039063399416012) (lf 6509830173)) (node (lf 129205167055019) (lf 123709085524113) (lf 136905641238745) (lf 129205167055019))) (node (node (lf 13624500363) (lf 100617462112403) (lf 8389402717) (lf 1277980)) (node (lf 5838659603) (lf 32438948806682) (lf 13282160193960348811304) (lf 131956831289446)) (node (lf 1482925) (lf 15638012041) (lf 132506722107568) (lf 1482925)) (node (lf 15906218155) (lf 133605092925651) (lf 16980541676) (lf 15906218155))) (node (node (lf 3154255887) (lf 7852204085) (lf 1135030266232406172) (lf 117658213859356)) (node (lf 221203) (lf 68723839311901) (lf 1925227) (lf 221203)) (node (lf 819750800968704134) (lf 7315628109) (lf 133605831098546) (lf 819750800968704134)) (node (lf 792729753094504590) (lf 16443449557) (lf 3309861) (lf 792729753094504590))))) (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 1761367) (lf 3326251)) (node (lf 385039) (lf 12416622741) (lf 53332555800657) (lf 133051376877596)) (node (lf 102814874558603) (lf 35738154893360) (lf 130307900334283) (lf 102814874558603)) (node (lf 3288670247) (lf 13758980237) (lf 68727329415221) (lf 3288670247))) (node (node (lf 13355835527) (lf 97318524493969) (lf 972895731106496662) (lf 3318163)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 194620672491619) (lf 138550679928886)) (node (lf 2214813719) (lf 6912811079) (lf 13429788193594314162220) (lf 2214813719)) (node (lf 58827831877675) (lf 6510223437) (lf 1135041812513849524) (lf 58827831877675))) (node (node (lf 2885902347) (lf 8855301943827497287824) (lf 6241804363) (lf 100065222246416)) (node (lf 12013723795) (lf 864792845495992488) (lf 127008828350631) (lf 138551351017536)) (node (lf 106113677893777) (lf 7047094345) (lf 62129655578704) (lf 106113677893777)) (node (lf 1053944578930204810) (lf 1080978823225868432) (lf 136905573990584) (lf 1053944578930204810))) (node (node (lf 95117487743115) (lf 133603213631667) (lf 105181121531399715324264476) (lf 1753174)) (node (lf 118209782145171) (lf 102816283967642) (lf 136904835915945) (lf 133056611369066)) (node (lf 10847144912192706764806) (lf 614411) (lf 63779392733234) (lf 10847144912192706764806)) (node (lf 1433647) (lf 1744981) (lf 3227907) (lf 1433647)))) (node (node (node (lf 9799024774) (lf 62126769446959) (lf 48384350765126) (lf 3309875)) (node (lf 95667176464522) (lf 1499191) (lf 53332488683552) (lf 123156980039726)) (node (lf 102264984453258) (lf 106115288670369) (lf 129758144512202) (lf 102264984453258)) (node (lf 11879653543) (lf 15906611405) (lf 139104933028083) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 66526426882121) (lf 3178861)) (node (lf 1204243) (lf 35737953558569) (lf 15705358563) (lf 126456320278586)) (node (lf 2147696662) (lf 6912794631) (lf 139104127639757) (lf 2147696662)) (node (lf 102816082665643) (lf 6510223377) (lf 66528306077753) (lf 102816082665643))) (node (node (lf 11476770955) (lf 63225878454323) (lf 6174687306) (lf 123154966773776)) (node (lf 14161436819) (lf 1116998273120764072) (lf 127008761233574) (lf 138552827412566)) (node (lf 123156108116112) (lf 15638012103) (lf 132507057856721) (lf 123156108116112)) (node (lf 4094009387) (lf 5839167571) (lf 68726792364093) (lf 4094009387))) (node (node (lf 95118293082253) (lf 1089971177462849682) (lf 123709890863261) (lf 1966192)) (node (lf 117659959222418) (lf 68723839311931) (lf 132506789159081) (lf 136355548954736)) (node (lf 100616656707719) (lf 13691871370) (lf 134706483716275) (lf 100616656707719)) (node (lf 26391433527334) (lf 7852466261) (lf 3350935) (lf 26391433527334)))) (node (node (node (lf 2617434119) (lf 35737416572945) (lf 14564384979) (lf 3227973)) (node (lf 26939175854093) (lf 30239925518358) (lf 15101305041) (lf 102266795671606)) (node (lf 121506840682651) (lf 106115221553312) (lf 1941613) (lf 121506840682651)) (node (lf 12416589993) (lf 5436432399) (lf 139104664576181) (lf 12416589993))) (node (node (lf 92368641532038) (lf 106114751733905) (lf 136903762043093) (lf 3309941)) (node (lf 3422773267) (lf 66524816023593) (lf 56631493189671) (lf 138550948364346)) (node (lf 1318945) (lf 127008023044231) (lf 139104396091565) (lf 1318945)) (node (lf 129205167038635) (lf 123709085556881) (lf 66528238960696) (lf 129205167038635))) (node (node (lf 13624270987) (lf 11289920813158069854226) (lf 1810525) (lf 133050571571216)) (node (lf 116560313360530) (lf 32989308665898) (lf 66527500754985) (lf 136354475212896)) (node (lf 160532187676712) (lf 14027399305) (lf 132506990739664) (lf 160532187676712)) (node (lf 7315365933) (lf 63227757748243) (lf 68726725247036) (lf 7315365933))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 1135030266232471756) (lf 100066027552796)) (node (lf 237595) (lf 68723839311925) (lf 1080992019110232232) (lf 237595)) (node (lf 127005875364007) (lf 6241755211) (lf 134156727894194) (lf 127005875364007)) (node (lf 97318524510375) (lf 16443416787) (lf 3178789) (lf 97318524510375)))) (node (node (node (lf 11208302727) (lf 106114751783085) (lf 14564384919) (lf 3342663)) (node (lf 114908697043081) (lf 100617327796375) (lf 15101206689) (lf 128655075131446)) (node (lf 990879889489084564) (lf 1745101) (lf 68727060930637) (lf 990879889489084564)) (node (lf 15637881001) (lf 5369315342) (lf 136905641074869) (lf 15637881001))) (node (node (lf 1006739467) (lf 7084346957107568115856) (lf 136904298930389) (lf 3219847)) (node (lf 10403094675) (lf 136902151184567) (lf 56631426072614) (lf 128655746220096)) (node (lf 4362346513) (lf 126458200121478) (lf 1080994218401956012) (lf 4362346513)) (node (lf 129204361715851) (lf 132505178546321) (lf 136905641238713) (lf 129204361715851))) (node (node (lf 7453250302387237781643) (lf 133602945179827) (lf 6510321693) (lf 1425454)) (node (lf 3691175943) (lf 102816351084699) (lf 136905372803303) (lf 133056342933606)) (node (lf 12081004712) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 12081004712)) (node (lf 11879686285) (lf 133604958691475) (lf 16980541660) (lf 11879686285))) (node (node (lf 139279) (lf 7852236853) (lf 1135028616360984732) (lf 123155772080156)) (node (lf 3959644171) (lf 1581121) (lf 59930565173291) (lf 3959644171)) (node (lf 1035927981531660455) (lf 3984911095072614334476) (lf 2007157) (lf 1035927981531660455)) (node (lf 96768768688294) (lf 16443482325) (lf 3326245) (lf 96768768688294))))) (node (node (node (node (lf 1138823) (lf 35737416622125) (lf 48934106587207) (lf 3244337)) (node (lf 96216999387275) (lf 16443187381) (lf 53332555800609) (lf 136349911810076)) (node (lf 85772310036618) (lf 35738154893344) (lf 130307900334251) (lf 85772310036618)) (node (lf 3825541159) (lf 14832771277) (lf 68727597867061) (lf 3825541159))) (node (node (lf 11208417415) (lf 132503030849705) (lf 1777753) (lf 3309923)) (node (lf 7674638256168252850316) (lf 1515577) (lf 194621209362531) (lf 105565599039546)) (node (lf 2214813711) (lf 56630687899719) (lf 139104396091627) (lf 2214813711)) (node (lf 58827831894059) (lf 6510223433) (lf 1135043461982617780) (lf 58827831894059))) (node (node (lf 5033517067) (lf 8855301943827363070096) (lf 6241804315) (lf 102264245534736)) (node (lf 14161207443) (lf 1116998273120780468) (lf 127558852821190) (lf 128657222615126)) (node (lf 123705863938193) (lf 7047159881) (lf 62129655578672) (lf 123705863938193)) (node (lf 1053944579064422538) (lf 1080987069898653840) (lf 136904768684216) (lf 1053944579064422538))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 139103322218709) (lf 1835104)) (node (lf 118209782145159) (lf 35738222026805) (lf 128108608430249) (lf 136355146301546)) (node (lf 100617059377319) (lf 7181262859) (lf 63779392602162) (lf 100617059377319)) (node (lf 26941189349391) (lf 5973385299) (lf 3260675) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 48384350765078) (lf 3350935)) (node (lf 95667176464518) (lf 30790016974886) (lf 53332488618016) (lf 126455514972206)) (node (lf 1286173) (lf 12953518256) (lf 129758144512170) (lf 1286173)) (node (lf 12416524455) (lf 14832738445) (lf 136905641320661) (lf 12416524455))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 66526963769429) (lf 3244397)) (node (lf 1812127763) (lf 66524816023607) (lf 16242229475) (lf 128655343566906)) (node (lf 2147696654) (lf 12027736550504451858438) (lf 139104127639725) (lf 2147696654)) (node (lf 96218878664843) (lf 7583965201) (lf 66528305946681) (lf 96218878664843))) (node (node (lf 13624254603) (lf 32439284424723) (lf 6174687258) (lf 126453501706256)) (node (lf 1243039680132456466) (lf 1531963) (lf 1908841) (lf 126458870415456)) (node (lf 123158188531868) (lf 13490512009) (lf 132507057856689) (lf 123158188531868)) (node (lf 7315234859) (lf 7718215763) (lf 68727262249052) (lf 7315234859))) (node (node (lf 112710479126669) (lf 1089973376486105234) (lf 139103322218653) (lf 1982578)) (node (lf 117659959222406) (lf 68723570860085) (lf 136904835670185) (lf 138554572243056)) (node (lf 127005875314855) (lf 15705137290) (lf 134706483585203) (lf 127005875314855)) (node (lf 26391433527310) (lf 7852499029) (lf 3244301) (lf 26391433527310)))) (node (node (node (lf 4764917767) (lf 62126769446953) (lf 119311441748167) (lf 3293509)) (node (lf 88520417992845) (lf 101717107957927) (lf 15101304993) (lf 105565330604086)) (node (lf 121506840682645) (lf 178126521466952) (lf 68727060930667) (lf 121506840682645)) (node (lf 11879653513) (lf 5436399631) (lf 134706483601589) (lf 11879653513))) (node (node (lf 109960827576454) (lf 132504104607913) (lf 123709622509769) (lf 3342709)) (node (lf 5570256915) (lf 106115288719541) (lf 57181517660230) (lf 117660629778496)) (node (lf 2214830097) (lf 126458200129735) (lf 132507057627309) (lf 2214830097)) (node (lf 129204227498123) (lf 132505178579089) (lf 66528238829624) (lf 129204227498123))) (node (node (lf 11476885643) (lf 11289920815357093109778) (lf 6510321749) (lf 136349106503696)) (node (lf 1237015) (lf 32989308665882) (lf 66528037642313) (lf 138553498501216)) (node (lf 1417385) (lf 15638143177) (lf 132506990739632) (lf 1417385)) (node (lf 11879686315) (lf 7718199315) (lf 139104664527069) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 4094107701) (lf 1008927826794610844) (lf 102265050841116)) (node (lf 3959660571) (lf 35738221912093) (lf 1117020816129196200) (lf 3959660571)) (node (lf 127005338427527) (lf 6241787981) (lf 134156727763122) (lf 127005338427527)) (node (lf 97318524477583) (lf 14295916693) (lf 3195173) (lf 97318524477583)))) (node (node (node (lf 13355786375) (lf 97318524526737) (lf 14430134471) (lf 3162451)) (node (lf 114910844559501) (lf 101167352135846) (lf 1013430876934635680) (lf 131953610063926)) (node (lf 990879889489084556) (lf 14228750536) (lf 68727060930605) (lf 990879889489084556)) (node (lf 15637749897) (lf 5369282574) (lf 139104664330421) (lf 15637749897))) (node (node (lf 1812062219) (lf 8855301943827497320616) (lf 136904298930377) (lf 1179664)) (node (lf 12013707411) (lf 136901614297257) (lf 128108608643271) (lf 131954281152576)) (node (lf 6509830161) (lf 1646665) (lf 1135037413930401964) (lf 6509830161)) (node (lf 129205167022219) (lf 132506252353681) (lf 136905641107641) (lf 129205167022219))) (node (node (lf 9887652997286160605194) (lf 133603213615283) (lf 8389369941) (lf 1490998)) (node (lf 5838659591) (lf 12550815914) (lf 132506789404873) (lf 136354877866086)) (node (lf 1368103) (lf 1663051) (lf 1990771) (lf 1368103)) (node (lf 15906250925) (lf 133605092909203) (lf 16980476124) (lf 15906250925))) (node (node (lf 3154255887) (lf 12416622771) (lf 1843415) (lf 126454307012636)) (node (lf 221195) (lf 35738222010417) (lf 59380809351242) (lf 221195)) (node (lf 1035923583082487942) (lf 14027432139) (lf 68727597867123) (lf 1035923583082487942)) (node (lf 96768768688270) (lf 14832803989) (lf 3211559) (lf 96768768688270))))) (node (node (node (node (lf 1204359) (lf 35737416622121) (lf 48934106587159) (lf 3162419)) (node (lf 96216999387271) (lf 16443154581) (lf 53332287299617) (lf 138548935098396)) (node (lf 102265051635858) (lf 35738154827808) (lf 130307900137643) (lf 102265051635858)) (node (lf 3825606697) (lf 15906513101) (lf 13724918087124272185396) (lf 3825606697))) (node (node (lf 13355901063) (lf 106114751783057) (lf 66526426882133) (lf 3342691)) (node (lf 7674638256168252850312) (lf 35737953558581) (lf 194621209395299) (lf 117660227125306)) (node (lf 2214780943) (lf 6912925767) (lf 132507057873101) (lf 2214780943)) (node (lf 10994520702001000833034) (lf 7583965257) (lf 2039929) (lf 10994520702001000833034))) (node (node (lf 9597722763) (lf 1466419) (lf 6241738779) (lf 105562780467216)) (node (lf 12013756563) (lf 1116994424628740264) (lf 127558852821158) (lf 131955757547606)) (node (lf 123708011454621) (lf 14027399367) (lf 62129655382064) (lf 123708011454621)) (node (lf 1417261) (lf 1080987069898621072) (lf 2072701) (lf 1417261))) (node (node (lf 112710479093899) (lf 133603213598867) (lf 123709890928797) (lf 1884262)) (node (lf 100065692762246) (lf 35738222026797) (lf 136905372803273) (lf 138554169589866)) (node (lf 96218610196615) (lf 129206375243915) (lf 63228495937586) (lf 96218610196615)) (node (lf 26941189316623) (lf 6241820755) (lf 3293443) (lf 26941189316623)))) (node (node (node (lf 1543626759) (lf 35737416605713) (lf 48384350666774) (lf 3178821)) (node (lf 95667109314694) (lf 30790016974870) (lf 53332220182560) (lf 128654538260526)) (node (lf 3394471143134332141588) (lf 12953518240) (lf 129758144315562) (lf 3394471143134332141588)) (node (lf 11342766217) (lf 15906480269) (lf 136905641320629) (lf 11342766217))) (node (node (lf 110512261111943) (lf 132504104607917) (lf 66526963769417) (lf 3309933)) (node (lf 3422740499) (lf 66524279136297) (lf 16242262243) (lf 131953878499386)) (node (lf 2147663886) (lf 127008023060679) (lf 130307900154029) (lf 2147663886)) (node (lf 129204361732267) (lf 62128917192721) (lf 66527500640313) (lf 129204361732267))) (node (node (lf 10403045515) (lf 63225878470707) (lf 6174621722) (lf 128652524994576)) (node (lf 117108525670547) (lf 33539064487979) (lf 66528037642343) (lf 128657893703776)) (node (lf 123158188531856) (lf 14564335817) (lf 132507057660081) (lf 123158188531856)) (node (lf 4094042157) (lf 7718232147) (lf 68727262249020) (lf 4094042157))) (node (node (lf 112711552868493) (lf 1482805) (lf 139103053717661) (lf 2031736)) (node (lf 1269787) (lf 68723570860061) (lf 1117024664621465800) (lf 138554706460786)) (node (lf 127004935774343) (lf 1679437) (lf 133605898215603) (lf 127004935774343)) (node (lf 26391433494542) (lf 14564368595) (lf 3227925) (lf 26391433494542)))) (node (node (node (lf 9597689991) (lf 62126769446929) (lf 119311441748119) (lf 3342661)) (node (lf 114908697059469) (lf 101717107957911) (lf 15101272273) (lf 123157516910646)) (node (lf 720662262378037388) (lf 1679561) (lf 62129722712141) (lf 720662262378037388)) (node (lf 15637815465) (lf 5033746447) (lf 139104933028053) (lf 15637815465))) (node (node (lf 109962438189190) (lf 132503030800529) (lf 136904298930391) (lf 3252619)) (node (lf 5570453523) (lf 136901614297269) (lf 57181517660198) (lf 123158187999296)) (node (lf 4362346525) (lf 117661167575174) (lf 139104127393965) (lf 4362346525)) (node (lf 102816082649227) (lf 132506252353737) (lf 66527433523256) (lf 102816082649227))) (node (node (lf 13624369291) (lf 102816619602099) (lf 6510321741) (lf 138548129792016)) (node (lf 3691175955) (lf 32989308600346) (lf 66528037642281) (lf 128658296356966)) (node (lf 1482921) (lf 14564270217) (lf 132506990543024) (lf 1482921)) (node (lf 11611234445) (lf 12470512451469814947858) (lf 139104597410012) (lf 11611234445))) (node (node (lf 1171471) (lf 3825639445) (lf 1135030266232471708) (lf 105563585773596)) (node (lf 3959644179) (lf 68723839311917) (lf 1117024664621220008) (lf 3959644179)) (node (lf 127005875298439) (lf 7315529805) (lf 1099011914909499570) (lf 127005875298439)) (node (lf 96218744414351) (lf 14832836821) (lf 3227941) (lf 96218744414351)))) (node (node (node (lf 10134610055) (lf 132503030849709) (lf 14430134423) (lf 3211609)) (node (lf 6493974569610265067656) (lf 101167352135830) (lf 1859683) (lf 133053121708086)) (node (lf 990878240020267148) (lf 1630279) (lf 13429734148749316948012) (lf 990878240020267148)) (node (lf 8560118009301034123400) (lf 4966629390) (lf 1135043461982863540) (lf 8560118009301034123400))) (node (node (lf 2885804043) (lf 8855234388183685070992) (lf 1008925627905638600) (lf 85771570872336)) (node (lf 14161191059) (lf 136902151184565) (lf 128108608643239) (lf 133053792796736)) (node (lf 6510092321) (lf 5973286983) (lf 1135039063399170220) (lf 6510092321)) (node (lf 837765199746654346) (lf 1080987069898653896) (lf 136905574121688) (lf 837765199746654346))) (node (node (lf 9887797121270329483274) (lf 133602810945683) (lf 8389369933) (lf 1523770)) (node (lf 5838921751) (lf 12550815898) (lf 132506789404841) (lf 138553901154406)) (node (lf 56628540203047) (lf 630859) (lf 63228563054643) (lf 56628540203047)) (node (lf 15906218125) (lf 117661972979858) (lf 3162371) (lf 15906218125))) (node (node (lf 122891) (lf 12148170901) (lf 1835222) (lf 128653330300956)) (node (lf 483355) (lf 35738222010401) (lf 59380809154602) (lf 483355)) (node (lf 1035927981128999046) (lf 14832738507) (lf 66528306159669) (lf 1035927981128999046)) (node (lf 96768768655502) (lf 16443416725) (lf 3244331) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a2e325820d0d15 0x1a2610682170d11 0x1a24320820b0c8d 0x1a261d483988c83) (w 0x12d2379c34f0639 0x1e40f646f5863e 0x1b3426786d28def 0x1bee26786668df3)) (q (w 0x2a37ec0ff0255 0x3bc16f46ff837a 0x1c0e25484c48e03 0x1c1636c83af0c99) (w 0xa8c383c18d053d 0x1c2e132800a8e13 0x13da386c2a5053d 0x64427b470f86a2))) (q (q (w 0x1c4e1c8831c8e23 0x18b238ac0ff0259 0xc5429086130c6e 0x184e0dc82008a43) (w 0x7b407781a105c1 0x1c662b4850a8e2f 0xc2238dc0ef05c1 0xb2c14f471d8416)) (q (w 0x1c860c5817e8e3f 0x1c52391c0d5053d 0x6940f64725827e 0x4fc09d864a8e4f) (w 0x1cae2d785488e53 0x181a396c2670015 0x54c12985f30c72 0x181e156828c84a7)))) (q (q (q (w 0x1cbe1a584c109e9 0x1692398c2eb0605 0x6c01b4733850a 0x1cde1a383388e6b) (w 0x14a40fe80530a1d 0x4b239cc1af043e 0x9f413447018e02 0x1cf617583048e77)) (q (w 0x17ba39fc5250aa5 0x131a2f7c5ed0c6e 0x162c2ba474182e6 0x1d1611a83128e87) (w 0x1d1e08081030015 0x17ec18a85eb0c2d 0x11a4232831c8e93 0x1d360ee83108e97))) (q (q (w 0x5cc0fd474f8bba 0x42400481068ea3 0x42612382d4820f 0xa8a3a9c21b0621) (w 0x6440ad475582e6 0x1adc15686d28eaf 0x8840ad47598d2e 0x1d7610d815a8eb7)) (q (w 0x17ea3afc60f0629 0x8022f5c1530bd6 0x162c2e145fb809e 0x1d76110875c8ec3) (w 0x170c2e2858f0ead 0x17d62fa81528eaf 0x1d8e16f805505b9 0x143a3b2c1b903f5))))) (q (q (q (q (w 0x8a418647678372 0x1dae131866c8ed3 0x2a3b6c58b0ae5 0x12a4286476f84c2) (w 0x1dce0b981fe8ee3 0x1dd636f84db0dd9 0x13223bbc58b0b7d 0xc423bcc16909be)) (q (w 0x1df60ad877b845e 0x802397c1910e5d 0xf3c36d477f82e6 0xbac17486868f03) (w 0x1e161e786be8f07 0xb823c3c4cf0971 0x19ea2fdc1b70bf6 0x1cdc2ac478981e6))) (q (q (w 0x15541a884f48e6f 0x95c16e478b8aae 0xd3c1aa85588f1b 0x15c28784ae8f1f) (w 0x19ec23086d48f23 0x1e561c3853e8f27 0xb1616481570589 0xb260aa8159058d)) (q (w 0x9aa3cbc2090611 0x1e6616e82e1018e 0x1e6e0258051013d 0x15642aa83870a79) (w 0x15623cfc19b0f3b 0xc5c1c387a189ea 0xb7a3d1c78b0a7a 0x7540ad47a584fa)))) (q (q (q (w 0x1ea60c9815a8f4f 0x1eae0ff82010356 0x17cc3d6c6390bbd 0xa3d7c1530006) (w 0x15922efc5e10bbe 0x7540e145e18afa 0x19ba3d8c20103fe 0x8d418647b3855a)) (q (w 0x12ee0af84ba8f6b 0x1ede02a80570a21 0x1ee60d085130a19 0x1eee02880530a21) (w 0x176a3dec5250a19 0xebc2a447bf8af6 0x1f0629285d6875f 0x16823e1c18b02f9))) (q (q (w 0x114c3df47c587f2 0x1f260d284fe8f8f 0x14ea3e5c2b90619 0x144c2ee47cd8a9e) (w 0x1f461ab819e8f9f 0x154a3e9c15f0519 0xfec2ee47d58a26 0x183c31c861c8faf)) (q (w 0x1f6610185468c3b 0x1f6e1a6834b033d 0x1a4634882090ca1 0x1a423eec1e30416) (w 0x14542e946918c82 0x1f862d285728fbf 0x19da3f1c5150a8d 0xfdc18e47e585de)))))) (q (q (q (q (q (w 0x9160ac82448fcf 0x154c2ab819709e9 0xfe41ab831c89eb 0x1fae21e831c8fd3) (w 0x168a3f6c1550595 0x1fbe2df85c5050a 0x90612181550481 0x13ca121c27d0585)) (q (w 0x1fc62df85c30336 0x64c3f9c1970b89 0x1d363a687948feb 0x1fde14f818d02f9) (w 0x1eb430747f98546 0x1eba307c3150006 0xb1a124c249049a 0x936188830f0326))) (q (q (w 0xa8a1dbc3b70639 0xee418e47ad84c6 0x1ff613182e28ff7 0x175a3a4c74902a5) (w 0x162c2eb47ff87f2 0x200e0af86669003 0xcda018c0310639 0xc6c23c48058692)) (q (w 0xfec2b8447788ee 0x13c010800a88f3 0x13b421c85be900f 0x16fc0cd85c29013) (w 0x38c072800a9017 0x203e1318578901b 0x16d2408c2b50eb9 0x116422548138afa)))) (q (q (q (w 0xd7c1b1860e902b 0x20661c5853c902f 0x13f240dc2350aa9 0xd3401b481d8a2a) (w 0x136c2ac481f803a 0x208e07f844e9043 0x20961e883cb0c1d 0xeda3f5c43b0fd5)) (q (w 0x3cc22743b78762 0x77440c482786c2 0x140240cc5590aa6 0x6b40ad482986c2) (w 0x5d40b4800b1057 0x20be14082dc905b 0x1962418c07b0259 0xda419c63d026a))) (q (q (w 0x5e05480a5002e 0x15ca41ac459089d 0x187c218483784c6 0x10c618a86110c76) (w 0x1846142827d0ae9 0x150a30fc2c102b5 0x6f43fe48398752 0x20ee26f84c68ffb)) (q (w 0xe94247483d82da 0x21060ec81be907f 0x122a421c3390845 0x185c18a484588b2) (w 0x211e15c815a8c2f 0x56c29f816f1075 0x21262a585be9077 0x14fc425c1d90a21))))) (q (q (q (q (w 0x213e06f840e909b 0x6fa428c1bd0e59 0x215613488538012 0xb5242bc2ef0ba5) (w 0xea42a3485985de 0x2176012817c90b7 0x217242fc29d053e 0x169414e829f02ae)) (q (w 0x37c095485d8e66 0x218e15e815a90c3 0xa82432c4cf0969 0x31414f48678326) (w 0x21ae1ae851090d3 0x21b626580270545 0x131c437c18d0b89 0x96c2b9487189c6))) (q (q (w 0x1419b48738b1e 0xa419b487586d6 0x21e62628877898e 0x1c4626287110995) (w 0xa7a43dc4db0b7d 0x3fc16c487d8b7a 0x220618f842290ff 0x1742441c19109e5)) (q (w 0x185418a48858af6 0x221e24f85708c2b 0x15c42bc82810b49 0x161e31985869113) (w 0xc3a319c07b0735 0xf2c40b488b8932 0x187418a488d87a2 0x187606f828e862b)))) (q (q (q (w 0x1434285805906d5 0x164423285d6911f 0x8dc118815a9123 0xc7c06a84229127) (w 0x225e22c848c912b 0x175a44cc19b0619 0xc9c1cc489b8e96 0x227e061800a913b)) (q (w 0xa72450c4db0aa5 0xdaa451c29f004a 0xaec2e148a580ae 0x1cd60c78734914f) (w 0xa348c2fb0d21 0x17a400145e78bce 0x178e2f180028bd3 0x54a001c5e50005))) (q (q (w 0x17dc0a945e58be6 0x54e2fc81528be7 0x17d22fbc6390c31 0x18dc2f145f58c76) (w 0x17ce31b85f28bc7 0x179a001c6310005 0x188c30a45e78c46 0x180e30686028bf3)) (q (w 0x1f322f4c60d0bd1 0x1543c8460d870e 0x186609e88308c2b 0x11442088129073d) (w 0x18c62c7815a8c47 0x1e8231bc3611139 0x13d429e81dd02aa 0x18ee07a88588c73))))))) (q (q (q (q (q (q (w 0x5f23c8c2970e75 0xba418247a18036 0x21661c585568f9b 0x134626884d30e91) (w 0x1fe2269c0550381 0xb7a44ec007018a 0x8d40ad48a9820a 0x22b62f3860a9157)) (q (w 0x13d2457c0f310c1 0xfc423c48b18a62 0x15cc1f9857888f3 0x15640ee853c87e7) (w 0x11842e948b38aa6 0x163443d48b585de 0x22e62308826916f 0xf7a443c3c9110d))) (q (q (w 0x32c1ef48bb818a 0x22fe2f48626917b 0xc22460c0510381 0xf242ba48c38406) (w 0x231e1598252918b 0x1eb414f816d0595 0x1ec1d6839a9193 0x170425f829c9197)) (q (w 0x233e26d8818919b 0xb7a386c2470e19 0x10ec45b48d184c6 0x235626f815a91a7) (w 0xc3a1eac3d5102d 0xd8422548d7854a 0x187e15f861e91b3 0x64c46dc22d02b5)))) (q (q (q (w 0x23761878311056a 0x1c8a3ecc5130fb1 0xc8440b4723848e 0x223a470c32911bf) (w 0x17e431748e38a4a 0x13620e9c1d30a3e 0x128a26cc5f50c52 0x146c3a44629917e)) (q (w 0x80c2a4451d8a3a 0x22fe193839c8c5f 0x5600a80d911bd 0x150a472c0ef0235) (w 0x165c2ed48e78a2a 0x23ae26d887891d3 0x23b607984610899 0xb7a44ec0cb1139))) (q (q (w 0x23c607788ef848e 0x48408e80bb01a5 0x23d61bf850a91e7 0x148e27e81cd0a45) (w 0xf5a47bc8f5111d 0xf5e1d18315862a 0xcb247cc59302b5 0xea4244432d8022)) (q (w 0x11bc238831c91f7 0x1ffe1fb87fe88df 0x135c2a481870b65 0x23fe20e871091fb) (w 0x147a480c5150b99 0x1374262451f8c5a 0xa0416f462d865e 0x24161e4844c9207))))) (q (q (q (q (w 0x1312483c2390621 0xd1c2a94909865e 0xd442aa490b8696 0xcb41cc490d8aae) (w 0x8e42ac432d8736 0x24462548888921f 0xca4207800f073d 0x2456254850a9227)) (q (w 0x245e2c883d90ae1 0xe6248cc5930ae5 0x56a1b9c37506e6 0x1894251437584b6) (w 0x2476140815a9237 0x131a48fc35d0735 0x5e2490c4cb0696 0x1c643e0492382aa))) (q (q (w 0x1fc30747198a4a 0x24541bf888e8f83 0xcc418e49258952 0xd3c1aa873e924f) (w 0x24ae08182e09253 0xacc398492d837a 0xbac183492f842a 0x24ce193840a9263)) (q (w 0x14fa49ac5ad0ba1 0x24de288850b0366 0x22ca49cc1b305c1 0x12b249dc31709ba) (w 0x149439f888f09ba 0x24fe131829c927b 0x6a24a0c3a10919 0x12320d4c5f30bfe)))) (q (q (q (w 0xaec18645ff8752 0x251611c85569287 0x131c262802902f1 0xa8413e826c928f) (w 0x36420849498546 0x139c18e43d387a6 0x10e4219831c9297 0x24262708908929b)) (q (w 0x253e262834910f1 0x1bce1fb83850de5 0x17724a8c5270aa5 0x14ac18e49538a5a) (w 0x166415b85c092ab 0x25662cc85da92af 0x1fba4adc52b0bb9 0x205a4aec31906a2))) (q (q (w 0x984151495f81f2 0x258e15b85c292c3 0xb7a4b2c3c90845 0xaf42e2496784ae) (w 0x3824b5c4e312d3 0x1712070c0030be2 0x16640ad45f18326 0xe9e1d3881692db)) (q (w 0x25be27981570b45 0xf524b8c3b70e7d 0x95c0ad43cd879a 0x20124b9c16d07ab) (w 0x10642624975804e 0x25e61e7893292ef 0x15ca4a8c3b712a1 0xe842ab487d90fa)))))) (q (q (q (q (q (w 0x258e2c7896292f7 0x47a4bec80b02b5 0x9742ba497f81a6 0x1ac04f49818b1e) (w 0x26162c585d89307 0x15ca4c3c5330bb1 0x217a45ec571117a 0x12a4484498984c6)) (q (w 0x263600280e69317 0xc724c7c19709e5 0x165c3f849918a4e 0x136c0be49938632) (w 0x14b42ec499589d2 0x23a6474831c932f 0x17aa4ccc31908e9 0x4ba108c211042a))) (q (q (w 0x50c187499b81be 0x267e15d830e933b 0x1f9a2c3c5f90b0d 0x133426447e786fe) (w 0x9ec1f585869343 0x26962c685709347 0x268c2e649a787b2 0x1ffc18e49a38ba6)) (q (w 0x15623ffc5251252 0x37c37e49298326 0x26ae399830e9353 0xb8a40dc4df1035) (w 0x97c2ba49ad84ce 0x18263048250935f 0x26c626283550e21 0x5e24d9c5310bb9)))) (q (q (q (w 0xe1c18e49b58316 0x26e618d853a936f 0x102a4ddc3cf0819 0x1cb416f49bd879e) (w 0x270630f830e937f 0x175a4e1c5990b85 0x164c2ed49c58a56 0x272611788aa938f)) (q (w 0x154a4e5c5330c3d 0x273629885d70b72 0x168a4e7c1dd0bb1 0x274e2e089d187f2) (w 0x13da4eac23311b5 0x11324ebc355032e 0x12a438849d981ea 0x27760dc82e293b7))) (q (q (w 0x14724efc4a90a21 0x56a26ac4d509ae 0xbcc18244d784ba 0x9e42e849e18562) (w 0x179213cc2f3060a 0x179a4f1c205040e 0xc724f2c0f901fa 0x54a4f3c46b08ce)) (q (w 0x26d2102c205040e 0x15c2103c02103ea 0x7fa4dac3f907de 0x127c26249e9810e) (w 0x27b60dc82e093d7 0x7f24f7c4a91369 0x5a40ad49f1843e 0x27d60b484c693e7))))) (q (q (q (q (w 0x22ea4fbc51312f5 0xe041b543ef87de 0xc4245dc5110a1a 0x99c16f49f9845a) (w 0x47405d812093f7 0x6741ac80168177 0x7742ee49fd8152 0x28060c8817e93ff)) (q (w 0x213648a84a91099 0x27bc4a783550639 0x163c2b94a038952 0x16a42e64a0584ba) (w 0x221e443881c8b53 0xb72503c16903f5 0x4b2504c2e1018e 0x5740f74a0b81e6))) (q (q (w 0x1fbc4b787f0941b 0x283e289854692df 0x14f42a781d903f9 0x55410f878a8a7b) (w 0x15c414082689423 0x7640ad4a138af2 0x285e0e587ae942b 0x155250cc1730541)) (q (w 0x6440bc4a1b83b2 0xcbc50ec4c50996 0x1444420850a943f 0x17641c584749083) (w 0x8343224a218bb6 0x289612785649447 0x1762513c5130a1d 0x8bc1864a298502)))) (q (q (q (w 0x8401184ca9457 0x28be10581ec945b 0x131a518c15f0d99 0x14dc2ee4a3389b6) (w 0x26463c78990946b 0x173a51bc1e102b5 0x12842b14a398a2a 0x28ee2c588368ac7)) (q (w 0x22f251ec52b0bb1 0x26d42c58a3d129a 0x28fe4cb815a947b 0x28f42e1880b04fa) (w 0x144251ec58b0ae6 0x19821c0c50d0702 0x122c3324a418416 0x29161d685489487))) (q (q (w 0x4ba523c15f03e1 0x57c0f74a498106 0x28c651886969497 0xc1a526c3a9091d) (w 0x37c2064a4f8416 0x294e03b812c94a3 0x198252ac1210209 0x20c1cd47298e52)) (q (w 0x296622c867094af 0x26d42b884131179 0x2976294850c94b7 0xe0428888a505c1) (w 0x56c52fc1b3114b 0x170c39d880b04fa 0x15c452d85730196 0x4cc054872894b7)))))))) (q (q (q (q (q (q (q (w 0x298e1d4839a94c3 0x1b64532c327073d 0x29a617582d294cf 0x18060d385e70c01) (w 0x201e0fe880703f5 0x6ac535c2e11412 0x29be1d687e294db 0x29c62ec83fb0b41)) (q (w 0x201a539c1ab02b5 0xfcc3994a75843e 0x248419b47338ae6 0x29e625484ca94ef) (w 0x29ee35c83270d69 0x7ea53ec4a9098d 0x254a53fc193031a 0xf7a538c52d14e2))) (q (q (w 0x1f5c2d04a8187e2 0x8040d787b08faf 0x2a162998a109507 0x6bc543c52d0a19) (w 0x2a2e0d582e09513 0x167a546c27d05b9 0x116c343459f8fae 0xad40ad47d788b2)) (q (w 0x2a461db8558951f 0xe62549c5250aa9 0xd841cd4a9586c2 0x2a6618f839e952f) (w 0xb8254dc1710545 0xae45474a9d8362 0x2a7e13582e2951f 0x1d2550c1930f4d)))) (q (q (q (w 0x2a8e04f80a70712 0xb1a552c38b0a75 0x6e445d4aa784fa 0x2aae546830e9553) (w 0x56a462c57b1189 0xd543e84aad94fe 0xc5c18c847a8fa3 0x1e4e3eb8792955f)) (q (w 0x15d2558c2c10625 0x176a559c9fb0192 0x1e72552c5d9154a 0xf7a55ac1fb0372) (w 0x5d40ff4ab788fa 0x59c4f44ab9945a 0x6dc005815b1577 0x2140054abd8356))) (q (q (w 0x2af40fe8087157f 0x2b0604381f8957b 0xefa3fdc3b30ff5 0x2b0e1c383510a96) (w 0x2b1600f802503fd 0xa8414e889f913e 0x2b2610f815a958f 0x1d2c23a4acb844a)) (q (w 0x2b361fd846f070a 0x2972567c1dd14d9 0xd544414ad1835e 0x1712569c5c10b86) (w 0x168c1fc83191106 0xc5c1e34ad595a6 0xc6c1e043c5878a 0x27ae18f89ea878f))))) (q (q (q (q (w 0xa04417805505bd 0x7640ee81fa95af 0x7fc02881c295b3 0x6340aa8a7f15b7) (w 0x133c2a24add8326 0x2b862b584ac95bf 0x24ee18c83b71275 0x1772571c5250bb9)) (q (w 0x1552566c5d9159a 0x106c1504ae589b6 0x2ba629285d895cf 0xc72575c361089d) (w 0xd243814aed8776 0x138c263434986aa 0xcdc00383de95df 0x149c26e831c95e3))) (q (q (w 0x2bd6270831c95e7 0x113a57bc0570215 0xf3c4ec4af981ea 0x2bf615d85c495f7) (w 0x10a633784290cc9 0x2bfe11082b90625 0xa042b680cb04d9 0x13cc2a881fc9603)) (q (w 0xc6c1e14b0386a2 0xf242bc4b058632 0x10a62148662960f 0xa72584c3610dcd) (w 0x38c0054b0b8502 0x2c3e3ae830c961b 0x56c588c21b0619 0x2c5602881fa9627)))) (q (q (q (w 0xa8414e80c304d9 0x2c660b2815a962f 0x1ca58acb1503fd 0x17740248b1b871e) (w 0x264258ec11b0242 0x17143ce85c107f2 0x65c0c881fe9323 0x2c86274879c963f)) (q (w 0x1d24f9c9f30955 0x167418e4b23809a 0x18360ee860c8b3b 0x2a6a1f7c41707dd) (w 0x564538441781ca 0x2a6e0aa8b2094e3 0x22e04580050119 0x236075800701d9))) (q (q (w 0x24f2075c2671565 0x76429d40ed862e 0x2ace164830c927b 0x25223f0c3f30fc1) (w 0x12a443b4b2182e2 0x2c7c0ad48778e06 0x12de25084b6964b 0x2c9e01484c11401)) (q (w 0x195a594c2b50619 0xeac31f4b2b8756 0x2c540ec81c2965b 0xc9c25c4b2f83f6) (w 0x2cce31384a69663 0x5f259ac37d06d5 0x1b7a136c26d000e 0x7c1504b37864e)))))) (q (q (q (q (q (w 0x2cee15b88629673 0x2a59ec17315a5 0x2cf41504b3f835a 0x131c49084f6967b) (w 0x1b7c26786f09683 0x142c02c81be9687 0xffc0694b458a1a 0x2d261d6864a968f)) (q (w 0x2d2e2e08281053d 0x14fa5a6c25b0539 0x1b925a7c50d0702 0x132a5a8c6d7099e) (w 0xd842284a7794ee 0x154c1c788b296a7 0x18e61d086389167 0xda5aac0c10209))) (q (q (w 0x4040054b5786b2 0x2d6e117894296b3 0xb7a5aec0c105bd 0x5643c684d389a6) (w 0x1f2e11a87ca96bf 0x17725b0c2630e65 0x76416e4b638a66 0x26240c5893e96cb)) (q (w 0x2da61d6865296cf 0x2dae376857d0dd1 0xc3228bc5170c1d 0x1a823c6c78d03e6) (w 0xc325b6c69f0afa 0x2dc61608b6f8442 0x282417080570209 0x2dd626785b296e7)))) (q (q (q (w 0x170a5bbc1b914d5 0x8ac0fe4885910a 0x8b411983d496f3 0x2df613182dc96f7) (w 0xa7a5bfc1430621 0x2e06131893f004a 0x940b583d5053d 0x2e162cf85d89707)) (q (w 0x1762586c4171619 0xb1c18b8285127a 0x4125c3c19b09ee 0x26e42d04b8988da) (w 0x13224dccaa5170a 0x2ce25c5c4ab0666 0xd3c2e24b398042 0x95c2d14b8d86a2))) (q (q (w 0x5c41004b8f84c6 0x2e4e060829e9723 0x2e125cac7bb0c25 0x14325cbc9b903ba) (w 0xa7a5cccb4f03ba 0x5cc14e4b9b81c6 0xa7c4b982a0973b 0x113446285d092e7)) (q (w 0x274e4e98afc918b 0x27442e24b9f89d2 0x10ac2d84ba18b82 0x2225d1c51d09aa) (w 0x14cc29e83110132 0x242aa83870a52 0x5e4073822f0ab2 0xa64012815b0586))))) (q (q (q (q (w 0x21ec2648285031a 0x136c20d84210b8a 0x14f65468aac8533 0x170a556c5150cd1) (w 0x1ec38a4ba58586 0x2ea60d58a08974f 0x197a5d5c0df0cb9 0x15342e04bad85c2)) (q (w 0x1ed44b6830d0bb2 0x17023dac30d045e 0x272c3da496d8b16 0x2ebe1b088229397) (w 0x261a30fc61f0f69 0x8bc3da85550b76 0x198a30fc9cb0c3e 0x12403947b581be))) (q (q (w 0x19d24e5c1210236 0x1ed432e4bb181e6 0x2ece54b869a8f6b 0xe7a5dac0790c79) (w 0x37c1484bb78106 0x7ac01f8a169773 0x97448c4bbb83de 0x2a1e0d98a869233)) (q (w 0x14fa5dec1b316f9 0xaec14e4bbf871e 0x2b5c5ae800a9783 0xa1414e829f004a) (w 0x20c0f74ad78502 0x28961e78a249787 0x11e0288047146d 0xe6c19383610dad)))) (q (q (q (w 0x190435e4a37873a 0x57c36b46418fba 0x1f760f787270d36 0x9a25e2c1930479) (w 0x65411e4bc78012 0xc225e4c0a50142 0x1e3414e4bcb855a 0x2c44110815b07aa)) (q (w 0x89c188478d861a 0x7ea5e7c149179b 0x15d25e8c2dd052a 0x5643f64bd384c6) (w 0x2f560b98ad88fdb 0x7fa5ebc4530239 0x1e40964bd982ce 0x21c3964bdb81fe))) (q (q (w 0x18d25eecb1503fe 0x22741ef46358422 0x2f86111815a97bf 0x10bc41f4be3843a) (w 0x2f962ae8b16907f 0x2f9e2638b1f1681 0x17aa2d4c5a90911 0xb72154c2af0552)) (q (w 0x17242a242af836e 0x248418e45eb8b66 0xde61bc852097d3 0x29da290c1bb03f9) (w 0x5c40ff4beb945a 0x3ee07d85de97db 0x2bba5f7c4db0b81 0x2fc62548aef82d2))))))) (q (q (q (q (q (q (w 0x4ba28fc5f30a3d 0x2bcc2ab4bf381aa 0x2fd609f830495e7 0xf7a5fbc2171489) (w 0x12325fcc57907e6 0x5741494bfb8756 0x2ffe46983b697fb 0x281a600c07703fd)) (q (w 0xafc2e14c0395b6 0x36c2ef4c058b1e 0x302613e8768980f 0x11ba605c3150899) (w 0x303629985dd121a 0x2802482c9050ae9 0x162c2ed4c0f8042 0x66c5498adc9823))) (q (q (w 0x305622d848c9827 0xc7260bc1590585 0x30662ab878f0716 0x3ea60dc9fd0ab5) (w 0x14542a240f781ee 0x307607b85e481f7 0x1222603c0d7180d 0xafc1874489885e)) (q (w 0x11642e84c1f82b6 0x308e152828e9843 0x155a612c0cb04d1 0x16445f44c278a4a) (w 0xfdc60c4be98952 0x116407f88c49833 0x30ae399829e9853 0x30a2616c4a914ed)))) (q (q (q (w 0x143a614c0ff0212 0x252a617c1d503ba 0x252e2ab85590a6a 0x252c576c3b515d9) (w 0x20ae41581fc9863 0x286414e8b15113d 0xa0456a489f82e6 0x8946094c3395a6)) (q (w 0x30d614285d89827 0x159a563cb15158d 0xd544c74c378942 0x11ba4c7c76112da) (w 0x1d844b68c1106aa 0x13cc1aa85c29873 0x12e24abc9570b32 0x14ac5f44c3b82ba))) (q (q (w 0x16dc1f5858897d3 0xeec2ac45898b66 0x12842804c3d89ba 0x310619184b4987f) (w 0x1c52621c19b0aa9 0x13ac18e4c458106 0x1f261b087c8988f 0x7b2624c165162d)) (q (w 0x14c6174c4b8106 0x26464c88554989b 0x952627c9f902b5 0x2c6c08f4255915a) (w 0x2c6e4f28152915b 0x24aa628c171158d 0x179c1024c53836e 0x315e0ec82e098ab))))) (q (q (q (q (w 0x79c62cc1ff0cb5 0x316e101807702ba 0xe02059c0b304a9 0x14bc2874c5d8952) (w 0x12ee19384ba98bf 0x1792630c4e91321 0x15bc52d4c63854e 0x6cc62f4c658ada)) (q (w 0x31a6524865a98cf 0x1942630c23518c1 0xb82635c3ab0752 0xa82636c30d03aa) (w 0x138c2644c6f8322 0x31ce08982de98e3 0x7f263ac07b025d 0x31e60d58c77843a))) (q (q (w 0x198263dc7b30cb9 0x6cc52e47b38f66 0x88c0b281fe98fb 0x59443381fe98ff) (w 0x320e2c588bc9903 0x1762642c58b12f9 0x134c16e4c8795ae 0x13a411b855489a7)) (q (w 0x322e10486f69913 0x323632a82ad0c85 0x1f1e2da87c70915 0x216a647c4eb0ab1) (w 0x315c5c2485b8416 0x324616f815b04c6 0xd8441a4c9382aa 0x325e22c8656992b)))) (q (q (q (w 0x326634082f90dd9 0x326e051804f0209 0x108a64ec3ab112d 0x28341504a999532) (w 0x3286595848c993f 0x328e09780d5193d 0x2c5a11dc1970475 0x79438a4ca582da)) (q (w 0x3fc175893105ae 0x329e418864a83cb 0xa82654c18b0aa9 0x7bc184815d054a) (w 0x32b626d85c49957 0x74a657c0f90c1d 0x74e2e685d106ee 0x134a1bbc9030b85))) (q (q (w 0xdc4227490384ba 0x2a658c457091a 0xf5442f4cb39702 0x32de035811c996b) (w 0x32e600280070209 0x3266182871d1931 0x45a65dc3d505bd 0x42a65ec2e103ae)) (q (w 0x154a65fc005000e 0x28d211dc5570476 0x64458b4cc188e2 0x176a661c5c50ec2) (w 0x82c5e54cc5923a 0x1d8c451800a998f 0x332e26a85489993 0x143a666cb8f0b85)))))) (q (q (q (q (q (w 0x6cc2968ccf86d6 0x141416e4cd19982 0x66c0c684c699a7 0x28a65148b8499ab) (w 0x1132244c3a50911 0x170a1e6c44f079a 0xf3c2b34cd78b1e 0x63e0c787a099b3)) (q (w 0x1cea3d0c4590dcd 0x336e2b885730196 0x30962b88c250ae5 0x337616e856b0bb1) (w 0x170266fc5131141 0x21441c04ce18b1e 0x339618b89da99c7 0x21fa673c1390ced))) (q (q (w 0x116c33b4ce9834a 0x33b622d882699d7 0xf3c4dd81230899 0x3f41b2845099df) (w 0x33c60cb87a686cb 0x232a679c0f10259 0x2dd437248cb86c2 0x1ac267ac6d70dc2)) (q (w 0x33de35586af16ea 0x1b8267cc1591549 0x1aca67dc6af034a 0x288c3574cfd8e2a) (w 0x5642c98aa49447 0xb7c3b1810499ff 0x340e09f86609a03 0x21c2682cc450cbd)))) (q (q (q (w 0x1e4651497792ee 0x34260a188dc9a0f 0x342e09e88db0c79 0xc441878193056a) (w 0x4e432c4d0d8266 0xc3411c814a9a1f 0xc9c36c4d11861e 0x34562bd85b49a27)) (q (w 0x3bc68bc0830259 0x1dea648cc911a33 0xad46484d1b8226 0x27e2648c2b90576) (w 0x3fc3584d1d8286 0x32466488d049a3f 0x348624683ab0c79 0x328e10180831945))) (q (q (w 0x34346488d23861a 0x31ac2474c918cc2 0x349e05e80d29a4b 0x34a64ef81d91229) (w 0x2f6c0ad8d1d0c79 0x19625edc2b50cbe 0x2514335485790ae 0x12342ff85130742)) (q (w 0x19c432f88571a42 0x215e5ed84810f26 0x215c0998d0b0621 0x11646904857856a) (w 0x328a5edc671128b 0x215c186830f0266 0x328e1198bda90af 0xae4187830d0266))))) (q (q (q (q (w 0x2d5c64d485790ae 0x7640ef8cb91412 0x243c2ab815b18ae 0x123433588db0742) (w 0x2f6c68487d70bfe 0x1f5e69182b510ae 0x4b242bcbb50259 0x328c1864bb581de)) (q (w 0x1f5e68687d70572 0x326e32c80f10cbd 0x2ac2651c4250915 0xc4a684c2330286) (w 0x19aa685c2330286 0x348e2468d0d8752 0x1d12695c13d0c79 0x1e9c17047458572))) (q (q (w 0x34be47d866a9a5b 0xd741b08d290d75 0x4741fe80d29a63 0x1f5c3304117822e) (w 0x8bc63547d79922 0x50c4834c91845a 0x34d600f87ac9a67 0x34de18681db023d)) (q (w 0x11ca69cc0ff0d65 0x3bc0954d3b870a 0x1acc0d286e69a7b 0x32960ab8ca49a7f) (w 0x32d615d8b5b1969 0x2e7a5afc25716bd 0x14425cfc2b902ae 0x273c5524d41837a)))) (q (q (q (w 0x217c0c5830c939f 0x62c1ea4aa5853a 0x350e186829f0542 0x8d46a2c4df0f39) (w 0x77411f4d4782aa 0x352e17d87d69a93 0x2912665cccb0a8d 0x133c2a44a45841a)) (q (w 0x217c1368b169a9b 0x194428a8ade84db 0x158a56fc6570c9e 0x2dae37486e116d6) (w 0x1f8a6a7c8c50cd9 0x68462547058e0a 0x354e10681ec9aa3 0xb826aac4530bfd))) (q (q (w 0x355e0ec8d199a32 0x27c0528353006d 0x2d5e0ce8b5686a7 0x19025dfc1df177d) (w 0xa2c5d5464183c6 0x2a760818a9c9757 0x2d2a4bbc4e312ed 0x30c5ae4b4b856e)) (q (w 0x324e0ac8c9296bb 0x2e7a668ca9d19a1 0xaf46614b9f8c3e 0x274e15d89d29987) (w 0x15c2630c61f18c1 0xd3c4ae4d598952 0x330e0ab8cc292bb 0x282a618c2311861))))))))) (q (q (q (q (q (q (q (q (w 0xeac1cd41398272 0xf1e18c83c69ab7 0x2dae3758b6b0db1 0x356a538ca7102b5) (w 0x70203ec64500fa 0xad41874d5d83aa 0x350e4238d429abf 0x1b3a6b0cd5f02b5)) (q (w 0x352c3324d638a2a 0x215e64d88569acb 0x193a6b3c0d51491 0x33ee0d28cfb041a) (w 0x274a09ac1351415 0x22fa4e9c157032e 0x20c1ce4d69875a 0x2df43d383109ad7))) (q (q (w 0x5943b24d6d9abe 0x35be0b98b408ecb 0x196a001c0030c11 0x29cc0fd4609913e) (w 0x35ce11483109ae3 0x204618788110621 0x1f826bac20d14dd 0x2d7e13184ab16be)) (q (w 0x35de36c820d0c99 0xa7c15082571631 0x68416b4d799622 0x35966b2865a9af7) (w 0x7f26bec7530cb5 0x91c31d4d7f835e 0xbbc23080f5118a 0x18ee0ab8c4881eb)))) (q (q (q (w 0x1bda624c2b91949 0x3bc09846f7841a 0x360658a880c994b 0x9426b0c7451ac1) (w 0x24ec18e42518b06 0x360e23c88888b07 0x94c2fe800102c5 0x73c13981830bea)) (q (w 0x1c9c67482d703e2 0x4cc5244001834a 0x4aa129c65b02c7 0x16844e742738266) (w 0x17f6423830e8beb 0x197a674c57b0b65 0x341432d4d858e2a 0x236e46d88329b0f))) (q (q (w 0x56a56dcadb03f5 0x36263a98aff95fe 0x31d257fcd5f15fd 0x1d744154d8b81aa) (w 0x2e5c15c8d6c9057 0x2e5e6af8311061e 0x35c26c6c2611735 0xebc56f4d71852a)) (q (w 0x1c1436b43af899e 0x2c521d7c3af0dbe 0x9945cd470582ca 0x2e6e44b867095bf) (w 0xd4a290c0850a41 0x7c26c7c1fd03ae 0x1fdc3d64d918106 0xfec2ba4d9384c6))))) (q (q (q (q (w 0x365e526866a9b2b 0x32ea3fbc7f712c1 0x17fa6ccc2e10362 0x1bf432f445b88b6) (w 0x162631a85889b37 0x339a31ac3d90ae9 0x4fc35c4ce7827e 0x367e0a086589b3b)) (q (w 0x19c26d0cb530d75 0xa946834da3908a 0x2de23cbc2090f2e 0x9843fb4b79810a) (w 0x30de1e78c368fef 0x197a683c6fd0d49 0xd845db4da581fe 0x23643344da7864e))) (q (q (w 0x22c6458831c9b53 0x17e42d682050611 0x2054246837103a6 0x10bc216845913c2) (w 0x816112870483a7 0xdc6112816503f5 0x21a22d6c5291421 0x1ec6ad45f98196)) (q (w 0x176a434c6450e0b 0xc41ad4a118502 0x53c4e54d5b89d6 0x31c06485789b57) (w 0x36be23c84729b5b 0x30a2583c247160d 0x14ac44d4c2985d6 0x164431a489b862e)))) (q (q (q (w 0x36c61ee85788c6b 0x1fb41504db384ca 0x8f611e80a29b6b 0xf0a6dbc1fd0cb5) (w 0x82c0f74db992ba 0x36f65b985109b77 0x36fe1bf838b0a15 0x15641ad81950065)) (q (w 0x202c12185728067 0x1e0c32f42438b86 0x166c16185c49b83 0x370e43d887109b6) (w 0x15de1f883fb0aed 0xda26e2c7b30d29 0x145445a436986fe 0x1af433b86bb0d86))) (q (q (w 0x371e07f844c916b 0x19926e4c3c71a75 0x34ac3324dcb9a42 0x37360418a4a9a57) (w 0x1aea6e7c69b0dae 0x19926e8c6cf027e 0x31ac2464dd39a06 0x1b3a6ebc6cf1bab)) (q (w 0xb443ef4dd9975e 0xb4628a84ff15d6 0x23126edcaeb0cd1 0x11e423d41098212) (w 0x11ee49284a90716 0x11ca462c1490621 0x21ea6eec3170632 0xf2446c4ddf8b1e)))))) (q (q (q (q (q (w 0x378e11a8ab09bc3 0x379635b8bfb0c8d 0x114c084c0ff0211 0x24d45fa4de785d6) (w 0x21c38549358916 0xe2c6d7470b8546 0x161a5fac9250952 0xfac1d183a504f2)) (q (w 0xfae6108845091a 0x208a2c3c13f0cc9 0x225c610c7150726 0x11f435b84531b5f) (w 0x379c35b8d031bce 0xa944424de788fa 0x21661c28858910b 0x34aa6c1c49f1b05))) (q (q (w 0x22dc69d4de9920e 0xf246e34d3b919e 0xe141c584f49bd7 0x37a60998de89bdb) (w 0x34cc3254def9b5e 0x11dc6f480ff1062 0x114c6f7847d1bce 0x56a6f3c47d1bce)) (q (w 0x8d4117830b19ae 0x30c4214cd790b2 0x50c60d4def800e 0xe341c583850472) (w 0x37c627489689837 0x19c239dcdef0e75 0x1cec2e14de79bce 0xfc41fd8575114e)))) (q (q (q (w 0xb461b082d08e77 0x18f26f9c6bd0d76 0x14543354df58276 0x19a4168866a9bef) (w 0x23f2168cde708a6 0x20e4216851d0b92 0x133c1d488fb0912 0xbb435e86b90d6e)) (q (w 0x2fd4337810905d6 0xb446f3845308fa 0xbb61ee82688213 0x4cc0a18bdb194d) (w 0x64c308815a8a3b 0x1474188830f185e 0x113422783c906ba 0x42407f847708a6))) (q (q (w 0x1b82084c2d108fa 0x174c55685d31bee 0x379c2298df305d6 0x11ec4f38bf48a3b) (w 0x11ee084851d1316 0x2dc18a83451881 0x371c47d82d907ca 0x1adc24f81a101fe)) (q (w 0x142c28786bd0d72 0x144c175836f06fe 0xfec2e685d108e6 0x11f46ee87f10af6) (w 0x114c201847b0a3a 0xdbe0848de70aba 0x15c223dc0c30f21 0x19a228ec5bf097a))))) (q (q (q (q (w 0x37622e4c453175e 0x174609981431baa 0x172623e8bf50b91 0x15c42b982bf05d9) (w 0x196a176c8a70b86 0x1fcc55846118106 0x2ebc6e747918582 0x1d4c188865b0406)) (q (w 0x1e442798afd02b6 0x30bc18845d18ba2 0x329a3f9c79102b6 0x50c09980ff1b5e) (w 0xdfc2e887f308a6 0x1fc439d831d0b1e 0x172423e84771bba 0xdbc6f382cd08a6))) (q (q (w 0x19621b7c6710212 0x358c36845c9826e 0x1cee1108ab08ba3 0x1ada3f9c3611039) (w 0x340c24548a794d2 0x15d412388a711fb 0x109422985530b72 0x143c0d086f30922)) (q (w 0x262e6978664914f 0x4242128453114e 0x377420987e705a2 0xfdc24884730716) (w 0x312c32d410986de 0x262c60c82030452 0xb4428781a10212 0x11cc37987e70716)))) (q (q (q (w 0x109422984911bba 0x426338836f07ee 0x19ea168cde11111 0xdbe67386b7026e) (w 0x113c24683930e29 0x114c07f8dd9114f 0x2ab611581fe94d3 0x2432534c47d14d1)) (q (w 0x11f43324afd8456 0x29a4620cd03175f 0x231e15688c694d3 0x1622653c5251219) (w 0x80c65386d10df2 0x171c182830905ca 0x245c23a45898da6 0x339e49284a90716))) (q (q (w 0x43c1828277118d 0xb5c18380af0392 0x19ec174812b05aa 0x3562057c55d08a6) (w 0x114c49285d51bd6 0xab407041c98212 0x162405883630102 0x4ac6e388230e2a)) (q (w 0x3fc057846f0392 0x100c23e86d30d6e 0x29a4084855d08a6 0x38618b8998815f) (w 0x72622980ff114d 0x1bf406a89651b8d 0x31040e480ae84ef 0x162618486b6815f))))))) (q (q (q (q (q (q (w 0x11ee20f847b0e85 0x261228ec51d0845 0x38467387f10a4a 0x9da3a1c47d0b16) (w 0x1d0c237834b1ba6 0x162c2df847d14d2 0x9de0848453015e 0x3fc3a1c0830261)) (q (w 0x231e6f78578914f 0x25962928acd09e9 0x11f43328d0f0391 0x4cc0a18dca8393) (w 0x114c11483111333 0x29a613b81c908fa 0x30c40d85d50ae9 0x132401280e702f2))) (q (q (w 0x206e26e832f0846 0x1754061890b0845 0x12ac2b88a130af2 0x29a46f5846f1036) (w 0x72413b810908a6 0x2f34695490b859a 0x348c3324a698266 0x33fc12681331ac7)) (q (w 0x9dc23e84531216 0x8bc47c490b8212 0x149465385d9046a 0x80c5078c3491f3) (w 0x19ac188830f049a 0x348c6978133090e 0x23e423e84530cca 0x724485810908de)))) (q (q (q (w 0x1f5c332490b84ee 0x30340ad4daf8cb6 0x1f2e3e582291652 0xbec22987d71bb1) (w 0x242c3e5865b08fa 0x1f2e08482770392 0x1f2c47cc8f908dd 0x1f2e0e482770212)) (q (w 0x192a5e6c1431799 0x37545e68a69174e 0x36bc2298a69179a 0x9dc48581c905f6) (w 0x108a0e4c47d0f96 0x12f418e83f108f6 0x2614255838b09c2 0xbb415f815b132e))) (q (q (w 0x162c3b085bf1016 0x42416682770392 0x9de21a874a8393 0x1992176cc7b0611) (w 0x9de08481c904ee 0x10942298de90915 0x2bc13b81c90902 0x72421284531a5e)) (q (w 0xfdc51040af84ee 0x2bc21b81090b16 0x10e4084846f0392 0x20c2057c1c9015e) (w 0x209c33b410981e6 0x172433041c98d76 0xbee24f87f284ef 0x240446c857b110d))))) (q (q (q (q (w 0x11f423b443586c2 0x10e6057865e886f 0x1b0a23bc0ef0899 0x196223dc687026e) (w 0x22e437045c99416 0x221e0418a468f97 0x20c35c8a470d29 0x119c23585829217)) (q (w 0x265e12e8a728b07 0x291e0898c7305c2 0x1aa4606c3610e09 0x137c52386ad0c8a) (w 0x35126d7cdc91032 0x314c4df4d4582aa 0x36561f88d949b97 0xe8c18a80f915d5))) (q (q (w 0x123446c842d085e 0x35454c4dd9908a 0x1ec46c8c750792 0x2a66367864b06c2) (w 0x32743278dd90ca9 0x161458d8aea9bb3 0x16d4107821301b6 0x2a645e58c75084a)) (q (w 0x1b3c32586970eb2 0x100c6f28dd90da6 0xb844cb82de841f 0x1574229820e8427) (w 0x14f22c2c4370b06 0x38c00587ed036e 0x5cc20b82a3127e 0x328436a453d84c6)))) (q (q (q (w 0x160c229853d0b0a 0x372446784370872 0x84a2c2c4370b06 0xfaa4cbcdcb1576) (w 0x5d44f443eb926a 0x2a663a38dca93d3 0x161458dc22b13d2 0x1ca22c2c4370872)) (q (w 0x160c21c85851636 0x83c6504585886e 0x233c3798d3a9637 0x3f413c8c54919f) (w 0x292409680b501b6 0x1a5c0418bcb11b2 0x315636786b70da6 0x23641cf83c91101))) (q (q (w 0x10b418a488186c2 0x220437281d31943 0xe8c06a812d01f2 0x123452484250682) (w 0x20c2ae84030916 0x18403581c083a7 0x196c2a081d29a77 0x160c32d8c5508a6)) (q (w 0x198422984370b0a 0x2c421783d698ab 0x122c2468a4907ca 0x1b9c36a86f111b2) (w 0x1574229840318aa 0x161421b865b0b06 0x5dc07287ac87af 0x234402a8b588b0b)))))) (q (q (q (q (q (w 0xf5c2c28c5596fa 0x160c4678439086e 0x160c33243d7886e 0xf5e21b83d71a06) (w 0x12ac44483c91b51 0x372e255847908a6 0x8ac4344dd987ae 0x11f423986a910b2)) (q (w 0x11e405786ad06c2 0x2162434c3d70956 0x281423e84731596 0xf5c255847910d2) (w 0x236436748699bb2 0x1b346e686969bc3 0x224c0a781169b9b 0x2bac2bc80ef1bde))) (q (q (w 0x122c6d484250792 0x80c6e68dcf0956 0x377450284530aae 0x11cc1c6838b070a) (w 0x10dc6ec843908fa 0x196c1eb84ab08f2 0x36a623e8dd310d2 0x206243ec3ef10f9)) (q (w 0x21f46f889890b76 0x36a4131880f106e 0x10e423e8473070a 0x12ac23c8dd910d2) (w 0x36bc3a943d787ae 0x30246a3815b1a3a 0xfec23c85750956 0x11f442c847307e2)))) (q (q (q (w 0x13f240cc0af0452 0x11e418a849f0a32 0x8e442c847307c6 0x2bac244807d016a) (w 0x100c2c186a9102a 0x206432d855d08a6 0x1ab41b0843707ae 0xb4203ec0af0d66)) (q (w 0x1ac403e84ab08f2 0x1f605784530d5a 0xb2205ac4d709a5 0x1dec186811311a2) (w 0x12266a380b5045e 0xc3c11a8aa70e65 0x113226bc1470622 0x80c32d80830e2e))) (q (q (w 0x11cc1c2838b0aae 0x11e444483c909ae 0x1f424484ab16be 0x10dc1eb881908a6) (w 0x12262c188ce80fb 0xeac06a88810c9d 0x122c2468a49084a 0x135e0418d2b0cca)) (q (w 0x11cc60d84530cb6 0x1224255847908fa 0xf5c21b807d1032 0xf5e523831080fb) (w 0x1fca244c13d17f5 0x1abc46c83c91b06 0x1c5e22986ad0d66 0x13da399c6411aa1))))) (q (q (q (q (w 0x108c5c5801f163e 0x375a40cc33302ea 0x21c0d087291052 0x15bc27b8b1f05ba) (w 0x2a640ba88191716 0x206638b8453093e 0x1ca41078b1b0da9 0x2e2c4eb89e8841f)) (q (w 0x83c40c8a9902ea 0x114c2ae87170a7a 0x11e447f8888841f 0x10d4368420f841e) (w 0x1af229ec6d50d9e 0x1c5e36186bb086a 0x340c2ff81d30dd9 0x74e32d853d0e2e))) (q (q (w 0x74a38bc41f0f59 0x11f46ee820f08a6 0x74e057843700fa 0x129431382110fc5) (w 0x1f7c1d482f3103a 0x1a9435786a906c2 0x83e25886ad0d66 0x7c2718a730401)) (q (w 0xccc0ba84230992 0x19a240cc9811532 0x127c16e81a11052 0x294a40cc8190ade) (w 0x87407782010e52 0x56c10981ab03c2 0x2a640ba8b8b09c6 0x21f60b48c7090d3)))) (q (q (q (w 0xe2c1c6898110d1 0x83c40c894d0826 0x2066229855d08fa 0x21a619981750995) (w 0x114c10788191532 0x11f403e80af0aba 0x1aba107c43703a6 0x206635686b30fe6)) (q (w 0x40c08b81331485 0x11da467c4250016 0x305c2e1447788a6 0x11dc16f48ff9016) (w 0x17462e886d488ef 0x15ac02588cf0a39 0x2c073825d0ade 0x1d1c4fd82df05c2))) (q (q (w 0x190462548cf98aa 0xe3405087329313 0x11cc63982dd070a 0xb0c2e183fb0ad6) (w 0x7c01284c909c6 0xccc4c084230032 0x2bc24f88190b0a 0x23fc26947338cb6)) (q (w 0x1614399856f0ad2 0x1cce057849f1032 0x1ccc21288fd0cc9 0x83c24f8819119e) (w 0x1f421b81d308fa 0x1322107c453015e 0x2a740ad4733831a 0x233e3a389be9033)))))))) (q (q (q (q (q (q (q (w 0x108c1e4856d08ed 0x16142658243004a 0x2064467865f0666 0x23f632f8a0512ee) (w 0x11f422984251315 0x2bc0e9820f11fa 0x1aba0e9c07d086e 0x83e35686b3086a)) (q (w 0xc3c3a387a50499 0x2c01c81a691fb 0x21a431383dd0c06 0x12940e584791112) (w 0x1f7c40e84ff093e 0x1acc35783610a2a 0x12c42ae84530d5a 0x88444c403983c6))) (q (q (w 0xccc0ba84c909ee 0x14f201cc0391532 0x23f409981431a42 0x1f423e820f18aa) (w 0x10dc0e98453015e 0x64c16480b4834f 0x31b205ac311061e 0x44c17081c10592)) (q (w 0x69c0028585016a 0x11f46ee8039041e 0x1f421b80af08a6 0x1d4c4e0403983a6) (w 0x2d65b882130226 0x45c0d3c14309ad 0x27ec16f804b04ba 0x196c3a388cf05c2)))) (q (q (q (w 0xb846958bb48397 0x69e22981a6841f 0x376c0778d5d05c1 0x72c00281a70622) (w 0x2d40d3c65b08a6 0x74c01c847d0cbe 0x1b8201cc437015e 0x372a05acdcf0416)) (q (w 0x2d435d41cb8072 0x74e21a866a816b 0x374429ec3a9112d 0x88c4cb46038dc2) (w 0x1c1407786510426 0xd8421a86d1106a 0x10d430186ce886b 0x180e09f85fe886b))) (q (q (w 0x20d636186ed0daa 0x2bc32f847d086a 0x10d6229843700fa 0x196c41a81d30169) (w 0xe423e8453086a 0xf2423b407d80fa 0x197c03e8263101e 0x1f601c84ab015e)) (q (w 0xf5a05ac1130621 0x1f40d38b710eba 0x2bc32f8a0508fa 0x72c01c84ab086e) (w 0x1f61018a6a8073 0xdfc3b341a79796 0x37242ac41cb8716 0x59c0058a01010a))))) (q (q (q (q (w 0x56c11281fb03fa 0x4fc0d341d38b5a 0x1bac35e86d10d3a 0x219444a828e87af) (w 0x10d636686970eb2 0x1ca4267862f1579 0x10d41d485ff1b3a 0x1b0430186d2886b)) (q (w 0x29aa1ebc3d7086a 0x99c0e983d70eba 0x15d424f824704ba 0xfec23c83f717a6) (w 0x2fd40e5847307e2 0xe422981b908fa 0x200c14641d38872 0x1f4a1ebcc7b0cba))) (q (q (w 0xf5c35c86951b8a 0xfec2ba824707af 0x196c6f6847307e2 0x11f45fa8ddd03a6) (w 0x141427a44358072 0x44c0a182e11b92 0x11e42ba825d049a 0x37b423983f107f6)) (q (w 0x377421c8437086a 0x10d601c847d17ea 0x3405b836304a9 0x3bc3a3844d089e) (w 0x91c2ae82f305be 0x82c68186d0816f 0x31ec05b8303060a 0x196c1eb88350cc2)))) (q (q (q (w 0x10e421b80af08a6 0xe423e8bf503a6 0x1a2c6e640b7886a 0x4cc0a1866b1a46) (w 0x3bc142890484ab 0x31cc16f824d061e 0x954126447788a6 0x196c229847704ba)) (q (w 0x10e421b8435016e 0x11f401c8bf503a6 0xfc41fd8bd2816f 0x10d65e4898884ab) (w 0x6846c987ad0042 0x37b4633850f083e 0x377421b8c730cb6 0xdfc1c6838b070a))) (q (q (w 0x95442e8bd308e6 0xe36131803917ea 0xe345de8a8f1991 0x95442e8bd307ba) (w 0x11f45fa80b704c6 0x2de01c843903a6 0x1a720e9c13b1061 0x1b421c6c6d9110e)) (q (w 0x2dfc34544779a5e 0x11dc6978dcd0406 0x155c15588c288ef 0x1abc4d185130a3e) (w 0xe8c1d282f305ee 0x12341f585ff0742 0x1a94354813f0916 0x32f209fc6b30d26)))))) (q (q (q (q (q (w 0x99c523815b14ea 0xfec4c085751016 0x11cc4a683f107fa 0x2e92179c1b90396) (w 0xfc41fd89811016 0x143c1018d5087d7 0x11cc1c5837f10b2 0x32240ad43fd87d6)) (q (w 0x319c1c589810476 0x1f9c4a686f30826 0x10dc179865b07fa 0x169c23e813f1bba) (w 0x2bc01c84f9016e 0x1fc211dc4530aba 0x3774239894d07f6 0xe34301866485e7))) (q (q (w 0x143c32d81a11216 0xbcc1c5837f0396 0x1574229813f0476 0x2dc2d384f9015e) (w 0x4fe23e803917ea 0x319c66b8235183d 0x24e211dc37f10b2 0x26044be43fd9a36)) (q (w 0x8ec23983f107f6 0x30644c088aa8477 0xff411d86f30826 0x56c63987908477) (w 0x10943f8858f15c2 0x142c633865b08ee 0xbcc1c5837f0396 0x114c09f84390476)))) (q (q (q (w 0x2fd46ee80b7086e 0x1bfa09fc03908fa 0x319c59d8b811b1a 0x11cc1c5837f0a1e) (w 0x11f405b843904aa 0x19da01cc13f0072 0x209c37240b79416 0x35c605413f8d0a)) (q (w 0x4ac6588341085a 0x17a211dc48d0916 0x185c03f808101ae 0x21641018bca85e7) (w 0x4c01e860087fb 0x20a457582f503ce 0x2c418286071102 0x23645e5828f01aa))) (q (q (w 0x20c09c41e7855a 0x6042f986050432 0xbd4178898702b6 0x3cc4188309060a) (w 0x91c12e81e70d9e 0x11e431a83f7093e 0x15041fe847507f6 0x32820f3c2ad08a6)) (q (w 0x122c07c83a3074a 0x19ec46c823b091a 0x114c20181e70cfe 0x724229813f0aba) (w 0xe41b78453015e 0x20a2057c47d0872 0x127c0d3813f8342 0x72646c83c90ae2))))) (q (q (q (q (w 0x79e33d88270d9d 0x12341d488270d01 0x8642ff86e08433 0x2bc1b7821983ce) (w 0x2be32e847d08a6 0x8ee01c847d19cd 0x331c178c5ff0da5 0x1a5c2ff869c85eb)) (q (w 0xe4070896487f7 0x1f603e830887fb 0x7f20d3c1b9034d 0x1dc32a8c7917c2) (w 0x1b4c07981391062 0x18d412e81a70d0a 0xe40dc81cb08ea 0x69e17a866a8273))) (q (q (w 0xfec22981390cb6 0x8ec21c845307fa 0x1992057c47d015e 0x198423e80af1b3e) (w 0x4e6663866a815f 0xfea178c2f10dd5 0x337209cc2f10272 0x33fc0ad81ab15b2)) (q (w 0x21a45c584dd09ca 0x135a178ca9902ea 0x31ec1848203187a 0xbc432d865d034e) (w 0xbd62468de0834f 0x2b141d084230792 0x13ac11285590f1e 0x24642298a8502b6)))) (q (q (q (w 0x7221fdc3310956 0x1d6436886f919d2 0xfec69186cf0da6 0x11b423781a71532) (w 0x114c21c80af0072 0x2c1c1eb41c98cba 0x196c255866911b2 0x11b422981a70392)) (q (w 0xe4057843908de 0xe4057846d0b0e 0x88c39482ec834f 0xb74101825d02b6) (w 0xbb20e4c1b914d6 0x161c09c8ca70406 0x69c66881c90cb6 0x10e4237846d08a6))) (q (q (w 0x2be3308039015e 0x190a09cc1331a45 0x15b468041a79062 0x35ac32d41c987ba) (w 0x26418f81ff07f7 0x63448784c90742 0x18d412e815b09be 0x52c185885908ea)) (q (w 0x240a1fecd110592 0xff4188824d0452 0xb2623e8d110592 0x33fc126813903cd) (w 0x10e405784530592 0x86209cc47d0072 0x9341c281331162 0x12ac48b891908ea))))))) (q (q (q (q (q (q (w 0x10e405784530272 0x4e623e80e10072 0xe8423e845305e9 0x56c1e484eb0ab2) (w 0x2a143c784231232 0x8a41988ac50956 0x11f454c82f114d2 0x10e4057813908de)) (q (w 0x8d43c741e78072 0x15bc2ec881b142a 0x31cc170825d0ad6 0x240a10cc62d0226) (w 0xbd2164c24d0ef6 0x15c42ac83c90742 0x243416385d509d6 0x97425589c9061a))) (q (q (w 0xb240998c730432 0x11bc23e845303ce 0xe421c80af0272 0x33fc4cc824c83cf) (w 0x4e423e845303ce 0x210a09cc039015e 0x110465c83dd16ba 0x79e31a82df1a02)) (q (w 0x13c1c583bf0145 0x2dcc08280490a1e 0x176210cc0e105c2 0x11d2164c56b0a0a) (w 0x862178c9171b7e 0x28fc4ea830d0332 0x9342b582c90296 0x3840f3825d04ce)))) (q (q (q (w 0x8ec4b2847d05e2 0xe421c80af01c2 0x1d6a0f3c13908fa 0x6e416e8a6b04ba) (w 0x24642828c348433 0x31cc187824d0477 0x64401542f185ba 0x15c4209841f06b6)) (q (w 0x22c164888f0baa 0x44c0a182e1078a 0x56c1268331005e 0x11f4178825d0e5a) (w 0x24b447c846f08e2 0x4e40f38cd10432 0x2be01c8439015e 0x192a089c193131d))) (q (q (w 0x4e636786d11196 0x162c51083f707d5 0xe4057843908fa 0x147465c80e683cf) (w 0x38451087f107e2 0x28541708a0908fa 0x25343b0880b057e 0x79c30f85d90716)) (q (w 0xe4057858b0872 0x1384255824283cf 0x90e2c5894d0b7e 0x14b42828a8d02b5) (w 0x30e44048243147a 0x90e237858b08e2 0x28544e780b505c1 0x139c12182bf147e))))) (q (q (q (q (w 0x253461c88090b7e 0x79c238898508de 0xe421c80af0b16 0x7043f68b80815f) (w 0x234402a8b7c816b 0x90e2c2800b03cf 0x412164c2631191 0x79c4df82c901c6)) (q (w 0x11d41c58585190e 0x412164c25508fa 0x12ac6d988d103ce 0x2bc21c80390592) (w 0x79c20b80b48593 0x98c1648c5516fa 0x364a05ac0af0872 0x56c40687ad02d6))) (q (q (w 0x72c2878c87037a 0x339c23a838b06fe 0xe40578bbd04aa 0x8ec16541cb88fa) (w 0x3945c087ad02d6 0x10e40e58c5516fa 0x2d60578039016a 0x12ac26184410845)) (q (w 0x7240718db312c2 0x98c51080e11a02 0x1d146b640e184aa 0x11f40708c73172e) (w 0x10e41318039016a 0x3946a140e1815e 0x72c6398c551abe 0x10e413180e1177a)))) (q (q (q (w 0x90a05ac0af016a 0x3862c58bd307ba 0x2cec3b083ef053d 0x2f4c07084ab177a) (w 0x10e42c58a3b04c6 0xe601c80af016a 0xc12057cb0d0545 0x38650c80b5854a)) (q (w 0x56c1ea8a8d053d 0x59453f82a081c7 0x7c5c841c981c6 0x8ee4e687ea8397) (w 0x2be2121c7ab0cb5 0x8bc4a5425588c2 0xbc631888bc8593 0x202a17acddf02b5))) (q (q (w 0x282c33a43858b1a 0xfc6010817e87d7 0x5fc58a808903fd 0xec42a5888e87ef) (w 0x10de24c85c287fb 0x7f221cc3cf0821 0xff2238c1fb181e 0x155c5728555095a)) (q (w 0xd8451b86c488e7 0x1bf45d844758736 0x2d7407444778256 0xf5414f8bc11706) (w 0x135e15d8b5b173e 0x22fa272c1590f31 0x1ba436d8b6900f6 0x35a228ec6530d92)))))) (q (q (q (q (q (w 0x6e46de451f80f6 0x16b614282c28b0b 0x2a421bcc45506f1 0x187c2cb82c30326) (w 0x80c30445f3850a 0xc1c5278305054a 0xadc58585c28c07 0x286401383368c0b)) (q (w 0x25ac15e887d087a 0x28c035814c8c13 0xe8c22b848c8c5f 0x18c61be83be8747) (w 0x3a231dc1930c75 0x285a33bc0050012 0x2b40218013030a 0x4bc09681ef03da))) (q (q (w 0x18bc053401384ea 0x22840ee88208087 0xc240098306815b 0xc3c3d483108027) (w 0x98406082e2830b 0xaba13ac261053e 0x1a2e2fd862f852a 0xf540fd8c4d0401)) (q (w 0xa7a364c1b70536 0x1f5c35b46eb857a 0x1be61e7844c8de7 0x16165548c530b09) (w 0x90a37fc17710d9 0x29ea121c0770106 0x17123a2c31f098a 0x13a44b485bf0be6)))) (q (q (q (w 0x124424b823a8be7 0x3fc16b423b8be6 0x254426f88b08be7 0x1d6e18b831b0762) (w 0x35aa3d4cc4712e1 0xf3c22847d3863e 0x1f9e660815a8faf 0x154c2aa84970be1)) (q (w 0x11f433145f189d2 0xdfe1bf836a9007 0x206e10f8a1b13e1 0x371241ac3cf0d8d) (w 0x16454f484398f6 0xe841cd48598012 0x1aac525869290db 0xc2433047dd8fba))) (q (q (w 0x2b3244ac1331103 0xdf444748998a4a 0x87c53648ab8a16 0x233e2dd885e9193) (w 0xaf447cc165158d 0x21e41a384c491fb 0xcdc011861291ff 0x22f2481c4c3068e)) (q (w 0x11f449284650baa 0x27ac4de49058952 0x13342d585af0ac2 0xdfa2d5c3cf0a92) (w 0x30bc4a9893900ae 0x13c60cb84f08b5f 0xc22486c2170a8d 0x12a42c2472b8e56))))) (q (q (q (q (w 0x2fac58f84c6921f 0x6bc63b49199682 0x25463ae81fe924b 0x1272445c88b0b89) (w 0x27143f549658266 0x11324b5c5c30922 0x2e4c659497188a6 0x5746c8497d84c6)) (q (w 0x4c4204839e930f 0x1b9c09f82dc9317 0x5740f4413f893e 0x34c43d680830416) (w 0x2e5c5aa86e10d1e 0x6840d58aeb089e 0xb74229849508da 0x1d8c5b285dd130a))) (q (q (w 0x98c16f80ef027e 0x36b45fc413f8956 0x98c16f813f03d3 0x19040f5413f88fa) (w 0xaec052865b03d7 0x6840ea81d7011e 0x2ea45c28493092a 0x1c5b285dd1412)) (q (w 0xa8c0ae829f0012 0x1f5a052c2df0182 0x1b9c377868f86c2 0x11f405286ef8d96) (w 0x1bba052c2df01de 0x1bbe16f80ef08fa 0x1d8c5b28b890bb9 0xb7c09f80a50dde)))) (q (q (q (w 0x11b40a3874e814b 0x265e0998bb48ddf 0x26662ee874f18ae 0x26624d1c99f172d) (w 0x268c24a865b0106 0x17740ee830d1ae2 0x266605289a3092a 0x138449082950b89)) (q (w 0xb601680a89347 0x196c04181ed0c82 0x6840d581d503ae 0x26fe005810505c2) (w 0x2bac36286f90dc5 0x1d2c4df8d9901de 0x114c249849508da 0x4fc052826108fa))) (q (q (w 0x2960aa81590b8e 0x4cc24e83a108e9 0x26fe041813f825a 0x168432d87eb1346) (w 0x56423e831914d6 0x21e409f49c1895e 0xfe432d84f70106 0x11f418e88e914d6)) (q (w 0x77429b85db095e 0x3bc0ac8155142a 0x159209fc5dd18ae 0xd9465749c5879e) (w 0xc8422f845d08a2 0xd8431188d90652 0x188e0a488dc86cb 0x1e624e4c2b916dd)))))))))) (q (q (q (q (q (q (w 0x254c0dc882f0432 0xf3c1b242198bb6 0x27360a38d5e86cb 0x10424eac7430cb5) (w 0xe5e2288131072e 0x17124ebc8ed0cb1 0x15624bac2a112ea 0x86c53549eb89be)) (q (w 0xafc6704a018356 0x16fc2d685c4940b 0x9740f482de8b5b 0x7f41f881fa83d3) (w 0x1f60dc807c87e3 0x32b20c4c18909b1 0x15d226ccbef13a2 0x3ae075825d1502))) (q (q (w 0x15624e8c36109fd 0x36b41ef4a0995da 0x23fa50bc2df0af2 0x1e146d04a1b8952) (w 0x1a7c347869a8f0b 0x7c467d8a228d3f 0x1043074a2183de 0x276441180b107ca)) (q (w 0x4ac096800f1962 0x1234245834101e2 0xf9643286b88083 0xfc00781a30f5d) (w 0x3e095812d05ae 0x68e1888aa1061d 0x1732307c327081d 0x12a445d47af8afa)))) (q (q (q (w 0x28de1b086329447 0x28ee33f81370d75 0x28f635882ad0d49 0x1aba05bc013016d) (w 0xb1c1864a3f81fe 0x29ce15a878c948f 0x2c4410d81ab17a1 0xb541728152950b)) (q (w 0x36c03f82490bce 0x54e095812d01ae 0xaac1738c1d0259 0xc2418380db054e) (w 0xb942f240db825e 0x4a60948c0705aa 0x4ac14780f718c5 0x1fc04082490252))) (q (q (w 0xc2406d82e70556 0x73c00740db860e 0x35c06d815302a2 0xb3c182400f8256) (w 0x35e0c18187051a 0x1cfa07bc3f5023d 0xb82094cc27032e 0x62c3094151820a)) (q (w 0x1e620a9c1b903fa 0x9262ed8187905e 0x21450384ad1551 0xa9e0a981b90446) (w 0x1b52155c0531669 0x13c17042cf94c6 0xc641aa8ccc85cb 0x95c1318ba109e6))))) (q (q (q (q (w 0xdc456481fa86ab 0xea43f1473f84ae 0x2a3e5cf8cb4951b 0x1d2c2ee83ad141d) (w 0x34ac63a443f887e 0x19ac1fc843f087a 0x18f42e285c11742 0x1e9c63f8197044a)) (q (w 0x98c62881cb0406 0x39459c80d504ae 0x11fa1fcc2970ede 0x127221fc76f01ca) (w 0x2a1c4cc80a504a6 0x13842e3815b095a 0x17145c784ed09ce 0x2e3421f87eb0b86))) (q (q (w 0x95c13183170632 0x2961fc829701aa 0x4fe4a98b63027d 0x4cc13b88e50261) (w 0x94e32d8a490106 0x10fe18681971115 0x23a418d80d304a5 0x1d2c09f815b087e)) (q (w 0xa5c06a825704c2 0x1e54455425384c6 0x2e3c18d807489cf 0x29c0518437028a) (w 0x22ec0d0898909ce 0x65c27184e9095a 0x95c1318ba102aa 0x3540b1488b8cb6)))) (q (q (q (w 0x20c38d813091cb 0x64445815b0366 0x294129865b1672 0x1dbc14b825707f2) (w 0x12b449b471b81aa 0xc6c0ad836b09c6 0x10dc0828b8f18da 0x1c6c26b899f028e)) (q (w 0x94c5d080e504c2 0x98c3b783f9014a 0x29ba38dc257052e 0x1b7c36c864d1aee) (w 0x282c31f488b8dae 0x1bb43e58680926f 0x20c49b8a450f97 0x4cc0a381490cb6))) (q (q (w 0x1e0226bc4d7133e 0x15ec1d08565117e 0x26ec21285c3093a 0x1b6c6d386e2926f) (w 0x9dc33189e7126e 0x196c0b18a490106 0x1c6c25784cb09ae 0x91c1298ba1099a)) (q (w 0xa6c06a825704c6 0xa5c3b7802701ca 0xc4a052c0a507f2 0x4cc6958dd316f6) (w 0x196c14b8d6701cb 0x4aa052c3f9014a 0xc9c21c425384ee 0x135e1c18b2287f3)))))) (q (q (q (q (w 0x1b6e05181d70381 0x256a38dc4691469 0x20c009493788d2 0x283e2a4866a9333) (w 0x3bc081861f04a5 0x1ca2129c1551b32 0x193211dc61f0476 0x1e432786530ac6)) (q (w 0x8ee11b823b025e 0xd429883b50ab5 0xd60cf83570fd2 0xd4112823b0cb5) (w 0x13a46f885c10af6 0x98c123825302b6 0x1414d80d504ae 0x1cfa01ac297014a))) (q (q (w 0x28cc01a423b836e 0xd614d8263095e 0x12b41b387ff1959 0x6f43de85250a1e) (w 0xa5c0528263006a 0x94e4a680e8806b 0x196c06a82771491 0x56c0d8892b151e)) (q (w 0xd426c8ba109d2 0xa5c11d826304ae 0x19fa01ac29b014a 0xed607986830ac6) (w 0x4ac1da80f30cf9 0x19343078648876b 0x183c3c0840c8ab7 0x1dd431b86e68ac7)))) (q (w 0x2fdc326461f8d96 0xed62bd83b48ca7 0x273a341c1970b82 0x314c3418355076a) (w 0x354123877f03f2 0x2940db82970536 0xfcc03504c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282282671486142927112155381774),(1,17531416866987303042629638),(7,32341164017163529934340122),(9,292760367212527630),(10,391859352103346199),(11,62871522110316105037914252),(22,62871559003799853403832455),(24,954875282531164297),(25,596757224603021240072737521798),(26,9187564019034172579991),(28,16309264599),(32,436899745349500957),(33,554660008826812776828265152648),(35,8707673947492133757067),(62,8670811983985437507616),(69,11678122127),(70,14362787991),(82,9187320822455002652810),(86,1121528813870252205),(87,7932924208295196278922),(89,34456525915544701768908806),(90,101709188136992),(91,7084252312237771063310),(93,990879889489027212),(107,19647221532263342242340896),(109,292766415063482400),(112,69822218379288215059660832),(113,6899906536868590977174),(114,8264983619319549550625),(117,9003105604190109917365),(118,9335142504913780211913),(122,133599051866141),(123,8117526775161846710412),(125,563012083009781808),(131,12483526811),(132,2147721233),(137,76473745663680668939722921),(139,6641548528797816602764),(148,1139543212648169641),(154,1946296334),(156,1080992568462934112),(159,76473487328187846583869613),(168,842266599276822666),(169,1058448728514699406),(177,10804912150),(194,106114953085088),(195,1103514962163581098),(196,33853797224871843798065196),(199,126455515504777),(209,106114953076896),(211,819734300642770970),(212,32038452888361113923944458),(228,6899906538517992652950),(229,824254950485975175),(233,4362289169),(242,562985691509022752),(243,133603213631627),(244,1094498968627798197),(245,8855301925677031571494),(252,5050899403771685875086960675110944),(258,1085468127255666827),(259,100067437764751),(263,1008909132277874702),(264,1842034374364004401),(265,1094477525533655194),(268,76473229051237972233863343),(285,72844680538322124993249419),(286,39881059090166605439738300584648867976),(288,1080969475564880016),(289,842274847224807439),(290,8855301946026721869968),(292,9335142493365686681770),(294,1116998822675251360),(296,757657087291571744494617780242),(297,9187455941986816770182),(298,68724443275293),(310,599232499111769452597506064552),(313,10804740118),(314,842274297670353043),(315,12886179873),(316,563000535318700064),(332,1121528813870309527),(339,8929282580403937681553),(340,1842038771873669164),(341,14027415695),(343,102816284008587),(354,136352328261814),(356,9187564032779745763501),(359,9298167887643449835534),(360,76171477315281166437015644),(370,102815746875531),(374,1116992767508480032),(376,75264598406561666725937320),(377,3099395317540994605071),(378,75264598474125007253766312),(381,124802959286379),(394,34457559077345613054541842),(406,12027736550504988753992),(420,1094503917571219657),(425,53198934889708114599313542),(426,5111783786803820587637561634480296),(434,68727195131991),(436,15705284811),(439,123158188490785),(440,1085468127255675049),(441,6241755206),(442,1094475326778867880),(443,9187451429043555442842),(444,37480722275696466155077676),(447,14832722058),(448,129207784546474),(450,1121529912375287977),(454,8855473083357954695210),(459,47834258948118),(465,6510190624),(467,4169342507562312024070),(471,5111761502069724527681246396686384),(475,132506252378321),(482,131956429430928),(483,123159598211216),(486,517964539514535942),(489,63227757641747),(490,842273747646120104),(491,9150620994039563305007),(498,69520318722563165909467200),(501,837755296490455054),(503,14564352151),(504,8486322025807343861928),(505,133605831123122),(507,69519950035413760782499974),(508,63228831522838),(509,11677597766),(510,8892389117548709028049),(523,968374537145409671),(532,136354475982937),(536,4427619445341766123592),(538,39881059090166605439702270138227482666),(539,1121530462734844065),(540,63227757641750),(543,1121520015226896553),(557,62128916791325),(567,139103053611165),(568,8597218666330316988586),(569,75264561580639609889235120),(570,1053968771003842574),(571,102265050628118),(572,133605831188693),(573,1135012669683630113),(580,6510313489),(603,517972787999858726),(605,463924643527843887),(616,36573880323514957748928556),(617,1053945129088696492),(618,37783396483989687744757812),(619,111611974221965),(620,76171514204273961841655988),(626,1089973926376087722),(627,9298240006267967512748),(632,1117024664621465777),(634,9150670557827942711496),(651,279807396055062014498382626822),(654,8929305122044191572082),(655,62129319895057),(656,1058442681200550027),(657,901257829432717505183217172523),(670,68727060832288),(685,8486466123397393989648),(689,1089997559567147030),(699,1094498969097773234),(705,76171219020334487509377181),(706,129207784399023),(707,15032918049),(708,8265006088930650882080),(718,1139545409590984885),(719,1117027414004564148),(724,37783396461469490047844432),(725,571964872399149121081144975408),(726,9187523502581048852648),(727,1139539910891806893),(740,10469244942),(744,9298240005718076661856),(751,213856219643910),(752,563016481592983602),(753,218254266155014),(754,213308745809960),(755,222652312666118),(756,224851335921670),(757,37783396483986936012668976),(759,2269453),(760,1121528814205935785),(761,4027015210),(762,626472622208523650350869545137),(763,3187015),(764,116010826260627),(765,102816082608267),(766,869295345477451936),(767,62128917282848),(768,17531121683048928624328710),(769,8523219982912391184416),(770,1121515066753458342),(771,544971292731129894),(772,75264155680200296123195561),(774,130307833077937),(775,56630755123222),(776,1425423),(777,1058448728514674830),(778,1090000867430719627),(779,224306009833544),(780,6509772817),(782,47832514355250),(783,623997044066228352080598138960),(785,123708011634833),(788,3911169165215450349574),(790,1085494518957662409),(791,6899915550115495207051),(792,1080987069898645704),(793,5369315345),(794,1139544310817661106),(795,58830785011792),(796,623996742093032377856328007761),(797,8929061901823307538601),(800,1080969473349263407),(809,8486150854382122221633),(827,14362534027),(836,62128917135430),(837,842274847426207883),(839,63229099958298),(840,1080959577744744497),(847,8929278074049624719386),(868,581888342498510284646044065931),(877,4746598883509989897574609851596936),(885,1121496924475957398),(887,1139534413736288413),(889,1008911881928704047),(890,109408387129442),(891,62125561430033),(892,63228093325338),(893,126451958292585),(894,3959685142),(895,1040455771018903687),(896,102816282837006),(897,1094503917638443206),(898,6510166033),(899,824256599686439062),(900,100617260703894),(901,601694173906050288695307788426),(902,100615380738099),(903,1117024664621293736),(904,9150666051479267770566),(905,71334740879533037279838348),(906,3959685134),(907,8966086009753754329254),(908,76473524293741835720483018),(909,139103322087597),(910,508942495779250208),(911,74960485190089013101658262),(912,1035927981732978822),(913,101167351095319),(914,53330676506638),(915,481917598943272974),(916,123158188392481),(917,36574175408367542557081632),(918,1094477525801844870),(919,136355079839911),(920,562985691509096496),(921,1044962120432033961),(922,13423141001),(923,8892375605098747134086),(924,1085496714558021771),(925,1121502421832769696),(926,562985691509096480),(928,1044962122311065775),(929,3154329622),(930,8560307181377647337536),(931,102814874558598),(932,3099395317540793450536),(933,139103322218696),(934,9298240007366338158752),(935,1139531664957218976),(936,1040432131049119914),(937,106114617548960),(938,1040432131183337622),(939,9187573042176412975271),(940,9150593972441799458873),(941,76473708761182573151494313),(942,106114953126063),(943,213310893555784),(944,1139547611231617208),(945,12550815883),(946,8670811988390934077609),(947,1062978718233223343),(948,132504104665263),(949,102816619585650),(950,1139547611231699122),(951,842273747645841542),(952,1094504467595583658),(953,1040432131049119886),(955,1139547611231748312),(956,1085494517078286505),(957,132504104575136),(958,1085473625149341856),(959,1040432130981970062),(961,1134992872366907451),(962,8929278079547182940186),(963,544997684231585830),(964,123155772080155),(965,9150670557827942449320),(966,869297544769233071),(967,132505715417264),(968,1121515067424448672),(969,138553498763357),(970,1135039063399211180),(971,824194469091082257),(972,1089973926376145066),(973,6494024117452704669832),(974,9298244509318241452204),(975,76171219020309195453202601),(976,1135035756072149085),(977,623996742093032377854448730280),(978,102816753819802),(979,98967926169768),(980,76473450479738445022986409),(981,6899915548466227757198),(982,1094477526070509718),(983,563016481593196636),(984,8633913992245169733770),(985,136352327213111),(986,14362787863),(987,129207784136843),(988,129207783759915),(989,129207784038539),(991,16980344949),(992,3099395317538511511558),(993,1035925232752582790),(994,1117027414004408500),(995,9334597490184164933664),(996,59380809031727),(997,1135039063197450352),(998,292766415130460189),(999,16980344941),(1000,8006792252681929171110),(1001,13355319343),(1002,132506722107501),(1003,63227757674522),(1004,130304007086160),(1005,7416487435123968778406),(1006,70730646787499302584705038),(1007,563012083009683516),(1008,9298276039463032750258),(1009,563012083009585200),(1010,7084252354570109820987),(1011,1139523417747554461),(1013,136904298930380),(1014,136352328261805),(1015,9298280542513307254996),(1016,9187577558973267247304),(1017,68727060914274),(1018,136903694622889),(1019,69520134534379144305860742),(1020,8486326530506415587462),(1021,123709286916241),(1022,8966176068551893532811),(1024,1139547611231781084),(1025,1843286),(1026,119311374540934),(1027,792729753094414482),(1028,1121530462063894697),(1029,136905573990569),(1030,118209782145162),(1031,1094498968359362743),(1032,106115154436256),(1033,563016481593032760),(1034,68725986967626),(1035,378343605217148934),(1036,842272097640358027),(1037,1085495065290580110),(1038,563012083009732682),(1039,13356040329),(1040,1121528813870252208),(1041,6174621755),(1042,3210107309380807507974),(1043,7181402141),(1044,7181451306),(1045,7121253956603356496011),(1046,8523206506205483950226),(1047,134702725243050),(1048,2147696657),(1049,10470162465),(1050,1080981566031528019),(1051,1099011914909311159),(1052,62129655578721),(1053,623993417178057513059625566343),(1054,1085494518957400233),(1055,66526963638304),(1056,8670987639222433071242),(1057,136352328237113),(1058,68725987016736),(1059,869296445190471852),(1060,9187577559523492823249),(1061,1067482319471329453),(1062,76171292834334579537576138),(1063,48384350666807),(1064,8966176068551625236614),(1065,837765199746654355),(1066,56221766037669437796352171),(1067,837755302261940256),(1068,73147502307052189104947339),(1069,508966138030858287),(1070,623996742240588306150480822446),(1071,8486331036855090659496),(1072,47832447057946),(1073,1121498024323219628),(1074,544997684231815238),(1075,824256049930616982),(1076,1040455773166362759),(1077,129207784259659),(1078,14026358798),(1079,1121523865060974759),(1080,1121523315976634537),(1081,1121529913046130869),(1082,963882484068057287),(1083,8966176093294126874824),(1084,1044962122311319752),(1085,1121530463808970968),(1086,1121523314097250473),(1087,3959832618),(1088,105556874756128),(1089,1080992019110232231),(1090,9187451394952519974969),(1091,56628540203050),(1092,9298276039463033012434),(1093,76171182126845784897667119),(1094,391858802347540486),(1095,129758144512204),(1096,1139544312227045589),(1097,132503232192657),(1098,105563921252400),(1099,68725986951200),(1100,1139543212648177864),(1101,1139544861915750605),(1102,1035943925054292115),(1103,1040432681274704047),(1104,1121528814205984976),(1105,101167352135815),(1106,129207784399018),(1107,3959808022),(1108,842270997323333770),(1109,129758144512209),(1110,586850075887736166076705276042),(1111,47832447057949),(1112,76473708761179823500034248),(1113,9298244509318241714317),(1114,76171182126824894981734459),(1115,9187573055923462799573),(1116,8389484573),(1117,129207784259722),(1118,1099011914909532372),(1119,56630687957006),(1120,1053937981860438159),(1121,97311141593120),(1122,123708011577489),(1123,601708380666223871826343821459),(1124,132503701938349),(1125,7584178193),(1126,75264635322574957228515506),(1127,616568194867789439816921628840),(1128,133603213631642),(1129,9187573055923462873301),(1130,1085495618804547756),(1131,12953321529),(1132,7181402194),(1133,7121253957702868238369),(1134,106115154313361),(1135,3210111812430612021254),(1136,391859352103346194),(1137,1139543212648317132),(1138,10805764143),(1139,563012083009781840),(1140,1139547609688015048),(1141,9187564043226314358984),(1142,8389279773),(1143,12550619187),(1144,12549775387),(1145,8117522254519990460556),(1146,1062978719844114637),(1147,129758144512221),(1148,828762948562706601),(1149,62128917282904),(1150,1121496924341788841),(1151,1044962122311319761),(1152,563013732679901276),(1153,581901642305997168734142685359),(1154,9335147005214604402909),(1155,132504104468625),(1156,1121523315976626377),(1157,8486367065094702358570),(1158,508966136890007569),(1159,1094503917570973871),(1160,76171477315286115515269330),(1161,48384350699527),(1162,1094504467595583690),(1163,1139544311555875029),(1164,74962256293718162515812518),(1165,222108463186019),(1166,134702188298408),(1167,13623754766),(1168,127008761258150),(1169,819750801304248454),(1170,1058442131310518414),(1171,968390481809039495),(1172,1085495067505270953),(1174,129205166907531),(1175,4612231016109069262889),(1176,562985691509030944),(1177,56630755123282),(1178,37783396411922745173442592),(1179,139103993340109),(1180,129205167038618),(1181,9298244509318174744777),(1182,1080994218401956011),(1183,1094477526137757862),(1184,114905475416096),(1185,136902151168176),(1186,79173226602528),(1187,8560329705972183711912),(1188,8929061901822569136274),(1189,9187564032779745624237),(1190,136903762043084),(1191,1044962122311344342),(1192,869293695874416782),(1193,139103993299117),(1194,1139541013624946888),(1195,626472924366146514227314466984),(1196,139104932823221),(1197,139103993299149),(1198,1135044011537080521),(1199,378343605217222662),(1200,842273746773524627),(1201,1121529912375042229),(1202,1013430876934635553),(1203,102816619602074),(1204,1121523865061089449),(1205,9335174031760439386296),(1206,1139547611231748280),(1207,623997044361407791259610415304),(1208,14831730714),(1209,8523238036351483216022),(1210,75264192524140601371189414),(1211,1121523315976626345),(1212,63228831531095),(1213,132506990280785),(1214,8965959894120512315530),(1215,66498742309026112384155788),(1216,1121529911972421813),(1217,53199119357155448965939336),(1218,139104933011692),(1219,11207565354),(1220,1080969473349247018),(1221,391858802280054798),(1222,100065692762251),(1223,76473745663680668939780273),(1224,76171514199765411257778348),(1225,9335174029561080512725),(1226,9187564044322335940742),(1227,10805796878),(1228,35737349513248),(1229,47832447057934),(1230,106115221397649),(1231,136902151168160),(1232,127006881923177),(1233,75264155684704996470218931),(1234,1121529913046376658),(1235,1121529913046393045),(1236,47832715681824),(1237,9298276040561604960416),(1238,1094477525197996179),(1239,1099011913835520147),(1240,9150666051479267909830),(1241,139104395952333),(1242,133605831155925),(1243,130306356682952),(1244,76473708765688922161709228),(1245,63227824889878),(1246,63227824889926),(1247,579425459922211553679272960026),(1248,183352873208546570882327801678572723538465261727596570),(1249,1139547609419415733),(1250,63779392643122),(1251,139104530170037),(1252,106115154436265),(1253,66498447125093785481150608),(1254,1013416031312847005),(1256,7248633898),(1257,76171514204247570341306537),(1258,11677155350),(1259,10470006866),(1260,50583038287901),(1261,74962367014719950362837190),(1262,1058448728716075162),(1263,1094503917571096746),(1264,563016478237302816),(1265,1747432393037717551),(1266,27179311110),(1267,123709890822301),(1268,1040428282691068039),(1269,1085494517749383337),(1270,129205167055002),(1271,1094503917571219669),(1272,1085463729074946190),(1273,8634098642579275219111),(1274,1044962122311000233),(1275,132502963200081),(1276,106114483224721),(1277,133603213394067),(1278,8597119583838905966732),(1279,139102986313901),(1280,106115422871725),(1281,8966176092743431536844),(1282,1121529913448865973),(1283,1040428282691272873),(1284,1085495067773632657),(1285,2147721230),(1286,91812442529806),(1287,131948375310384),(1288,139102986346675),(1289,8966135548799832473746),(1290,130304208887976),(1291,8966135551000600600754),(1292,1040432681274695830),(1293,8966176093294126874833),(1294,8523413684433464967302),(1295,69823804979450584575099014),(1296,72544183090852945235066894),(1297,1094503917570834570),(1298,522480784532529207),(1299,129206173646957),(1300,1139547061408858291),(1301,132504104665261),(1302,127008760782983),(1303,508942495175229454),(1304,8486511180284925698087),(1306,139102986543277),(1307,7181303825),(1308,563013732679901244),(1309,1053947876390813729),(1310,9150449853946866901047),(1311,131953878499355),(1312,105560699969583),(1313,123151477047328),(1315,9150454355355659272360),(1316,3154378774),(1317,463901001410535438),(1318,62128917250080),(1319,508942496047685664),(1320,48384350765111),(1321,9596829722),(1322,66496823735047507567280266),(1323,5369315375),(1324,16912228445),(1325,9187577560622870315190),(1326,1085496717980573866),(1327,129207784399021),(1328,67707520608741791831752737),(1329,62128917135374),(1330,56630687907854),(1331,8855473044873370222606),(1332,123158255755297),(1333,102816149790890),(1334,102816149790893),(1336,9335169527061300019368),(1337,869297544702107823),(1338,8892118868581959295122),(1339,1040455773099180166),(1340,1094503917571063974),(1341,1035945574924869696),(1342,1094503917638443174),(1343,101716571013289),(1344,121510397894802),(1345,6862977020473640075402),(1346,869297544702058669),(1347,1139539913509134509),(1348,1139539913509036205),(1349,102816082665626),(1350,563012083009724464),(1352,1085495068646342832),(1353,1139543212648366256),(1354,7181303878),(1355,7181303822),(1356,1094477525533565062),(1357,9298280541963685331113),(1358,102815948316811),(1360,101716906614955),(1361,435806883542358030672054009992),(1362,8486371569801828384942),(1364,1058470169796796554),(1365,869297544567799968),(1366,1085463728604979342),(1367,138553297805468),(1368,1121502421899878560),(1369,1116998822675218605),(1370,623994626140594960057253593254),(1371,123709286932626),(1372,1040455770549117063),(1373,792729753027223687),(1374,6899893028269067485329),(1375,788210208870621318),(1376,6494042137350181625991),(1377,130307766091985),(1378,96768768532615),(1379,828762948562706598),(1381,132503232192687),(1382,139104060317896),(1383,130304678682797),(1384,1085496717980590253),(1385,9187577558973266985127),(1386,623997044361407791257462669479),(1387,134702725259445),(1388,130303873360038),(1389,8633913992795529773222),(1390,1053944579802652841),(1391,1094492919300546707),(1393,139104396075228),(1394,1121528814205984944),(1395,977399328988913830),(1396,139104597450987),(1397,7181402138),(1398,132505379938449),(1399,1121523315976298665),(1400,963886882651439303),(1401,72846451650961772264423600),(1402,1121524415823773900),(1403,111612913737874),(1405,517964540521439261),(1406,1085497266058682513),(1407,869295345141907616),(1408,134704335896755),(1409,70428415436174596618125454),(1410,131955691233424),(1412,138554169589835),(1415,106115221586095),(1416,106115221545133),(1417,869295895233290408),(1418,96768768655499),(1419,8929061902373466046630),(1420,824257699600760999),(1422,76472675432724834878128272),(1423,128104850071694),(1424,73146875099735434166681735),(1426,1049437680969285774),(1427,128106460790951),(1428,106115154485424),(1429,1134986279256858705),(1430,702640713217220636),(1431,8744810635517526139046),(1432,57181517570086),(1433,224308023345251),(1434,14027415690),(1435,1135033558256771143),(1436,101167351849095),(1437,136901614297260),(1438,75264635363083714307678358),(1439,788225054022451334),(1440,9150666051479267508390),(1441,9298276032309361516649),(1442,8707921672960638042284),(1443,134702255218834),(1444,1008885488952279121),(1445,1121523862846480534),(1446,1094475876803190950),(1447,9298240006267967209642),(1448,9150639029324163661929),(1449,7181320218),(1450,85772310077578),(1451,15637487750),(1452,842259452384067718),(1454,12550594707),(1456,76171477315281164759933111),(1457,139104395952301),(1458,130304678707373),(1459,73450729886136926427553966),(1460,1089950282312196177),(1461,623996742129952889802278699058),(1462,9150675031733708955702),(1463,106115221545129),(1464,136902151102633),(1466,544999334170386488),(1467,129205167063215),(1468,1085463728873414795),(1469,7121285486199533084817),(1470,133603213631658),(1472,1094477526137757831),(1473,6899911046515666509959),(1474,1139547061408858292),(1475,626472622134709651906699378859),(1477,8634121186418619629703),(1478,136903225057464),(1482,8670987630975357599883),(1484,9298240006267967250602),(1485,138544975314976),(1486,1040432681274720431),(1488,9298280542513306992820),(1489,2535600817008984088945030200721448),(1491,3959685137),(1493,5838921751),(1494,11409768506),(1495,1761376),(1497,1053942373731975182),(1498,10402136078),(1499,4966629423),(1500,47832514355238),(1501,151044402599570505968350543878),(1502,1094503914618151085),(1503,138554573168781),(1504,1121502422369714342),(1505,3221610534),(1506,8855301948225745174700),(1507,837769598330101899),(1508,4868293345967603203088656224075916),(1509,544971292731113504),(1510,106114617417873),(1511,123708011569297),(1513,1099011913835569335),(1514,1067480117562171565),(1515,720662262377971805),(1516,792729753027199111),(1517,138548129570848),(1518,73449143430113391803678865),(1519,8486466160789045043374),(1521,98967926202513),(1522,6863017558368784269427),(1523,74962256293718159898493070),(1524,76473598089726430331855014),(1525,1040455773099180175),(1526,824255500577259655),(1528,9187573052624927580329),(1529,10133700622),(1531,62129386823697),(1532,1094498968627724434),(1534,91812912316438),(1535,9187573055923462873297),(1536,96768768655375),(1537,579425760714622238660811366566),(1538,1121529912375124149),(1539,213858702778378),(1540,1085473625216540847),(1542,7181443089),(1544,139104933011676),(1545,9335137971074227364009),(1546,53331682918429),(1551,1121502421631434912),(1552,50582971179040),(1553,101708516966422),(1554,9003105606937009897652),(1556,1094443435437858875),(1557,76171477315281164491440278),(1558,8966176092743229816966),(1559,129206173704365),(1560,1121528812594897041),(1561,623997044361407791257462661287),(1562,139104060121269),(1563,517972787932618802),(1565,91816201084998),(1567,517972787932512298),(1568,14429978657),(1569,1085497264984948905),(1570,3959808032),(1571,1085495617529675945),(1572,8929264569304701395113),(1573,3221610538),(1575,869293695404605585),(1578,1094477526070435974),(1579,130304678666394),(1580,96768164479022),(1581,3288653839),(1582,1094503917571121322),(1583,1058458625931321514),(1584,9187564022332774514857),(1586,9187573052623585460403),(1587,1058458625931436205),(1588,11677204502),(1589,131951059804241),(1590,869297544769151130),(1591,1049439880529387670),(1594,2147663889),(1596,842269349196734606),(1598,1085496717980688557),(1599,824254950418817166),(1600,824254950418858126),(1601,9335174031210079502548),(1602,9335174031209408135340),(1605,35737282363409),(1606,9150404794861318774800),(1607,1085481872895901865),(1608,869292046472192081),(1609,9335169496821240537242),(1610,68726658179098),(1611,1134986277444886544),(1612,76171181775474298347446304),(1613,12483526683),(1614,68725986557969),(1615,6789226060323517489166),(1617,119303521927200),(1618,10402054158),(1619,1139543212648112304),(1620,1085497268139008167),(1621,55313890563351764820819982),(1622,1121528813870317752),(1627,8117346603139205382289),(1628,10470252679),(1629,842273747176325274),(1630,6899861494274374975636),(1631,12483518599),(1632,139101979648157),(1633,9335174016363987919017),(1634,1139531664017686696),(1636,842274297670418578),(1637,37783396483975942171426864),(1639,1062978718367301770),(1641,1067482319538315442),(1642,127008761127081),(1644,63228495978546),(1645,9003105606937009922230),(1647,1121528813870252141),(1649,73450914529229594131062918),(1650,74962367014719950362878150),(1653,864776896872423488),(1654,7181443101),(1655,517964540588777505),(1656,128105185681579),(1657,32437740740622),(1658,74962256307231153843945528),(1659,74962256289192566078259256),(1660,1139544862251368629),(1662,1135009369000509454),(1664,102816283852946),(1665,12885696545),(1666,12482633760),(1667,864793387331747862),(1668,1121502421430018193),(1669,869295894494945425),(1670,16106922065),(1671,10469777441),(1673,1080990361923018823),(1674,134698295296056),(1675,3154378778),(1676,102815746088992),(1678,106114483200145),(1679,136351925075995),(1681,131947905646624),(1682,1080943081916399648),(1683,116560313606293),(1684,1094503917571096749),(1685,15033565217),(1686,842272098244427930),(1689,132504104444049),(1690,8965959893569615552647),(1691,66498041350774506225090708),(1692,138550948364315),(1693,8633859946850014077069),(1694,10402136086),(1695,9298212957725321977899),(1696,1058470170803527819),(1698,9298244509318174343337),(1699,9298244509318174482601),(1700,8855504605810728960144),(1701,106115153797167),(1702,544997684231667760),(1703,6567603902872358977562),(1705,508932599234830350),(1706,121503618965536),(1707,1067455927634223136),(1708,1099011915513651410),(1709,4888595568657767060404891605606545),(1710,1053939631262097546),(1711,106115154485408),(1712,1085473625350701216),(1713,131956428472352),(1714,123158255820974),(1715,10133823520),(1716,508963388580306958),(1717,5369282607),(1719,74962256293718160435437736),(1721,132504104591520),(1722,563012083009314833),(1724,7121285486749557317782),(1725,94012271190042),(1726,106114483224622),(1727,1058442681200779406),(1728,7932924207195684651159),(1730,12482510862),(1731,12483674144),(1732,869295345477476512),(1733,10133700625),(1735,435807790716392139002450395270),(1736,3154460710),(1737,73450729886136376067539078),(1738,133605495578802),(1739,131947905613856),(1741,12482510870),(1745,138544975380512),(1746,1523739),(1749,554663636047065535529905979536),(1750,133605830647955),(1752,1094498968694833299),(1753,1094498968694874259),(1754,9150449852305317871766),(1755,96768432914478),(1756,76171514204273410609610896),(1757,508942495175196686),(1758,1058470169796755612),(1760,1135009371148263485),(1761,616566985868164852638690050230),(1763,6174687291),(1769,15033958433),(1770,1080943081916432416),(1777,1121528811319795872),(1783,69521204589670402100715667),(1784,1121528812863414441),(1786,9664208929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049255,get4 s2049255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e41dac077025d 0x21f425641f981aa 0x98c3648b950842 0x7e2341c0a50536) (w 0x3a4341829701ca 0x11f413080a5000a 0x984052800501d2 0xe3c49e40e98cb6)) (q (w 0x40c2ee811d05c2 0x29413b892d08da 0xa5c099830f006a 0x94c6dc849c83f3) (w 0x279c08e806700c2 0x19e13b80050206 0x19a081c13309da 0x2e84081835509c2))) (q (q (w 0x95c130826303f2 0x4cc1878035014a 0xd614b80e5052e 0xd601a8d6701d1) (w 0x782033cca30b85 0x108426540a58362 0x1bb410586c281cb 0x31ac5a486d081d3)) (q (w 0x7e61a886308207 0x94e099809f0e51 0x19a4338820b01f5 0x1edc17040fb8cd6) (w 0x18c1a94631837a 0x13640be4063800a 0x13a45d044d98542 0x1441724683857a)))) (q (q (q (w 0x1b2618486f280a3 0x2de1018083016d 0x2ed462b473f84ee 0xf8420085bb0aaa) (w 0x1fac23e84930106 0x2923bac3b1076e 0x18c1e0853500d2 0x257439f8775029a)) (q (w 0x34413b815b00a2 0x98415d865b1032 0xd4002868309b2 0x155a028c25704c6) (w 0x2dc15d82771aae 0x56c40c827700a2 0xd426c82bb0cb6 0x98c12b8683000a))) (q (q (w 0x192c3c4883080a3 0xe841b78793091a 0x29423e8474814b 0x315c03b85570742) (w 0x29d410f873913e2 0x20640b982951456 0x6dc5bc823b0392 0x984131868300a2)) (q (w 0x2b52028c03504ae 0x98c2fd868b02e6 0x218c15040a584ae 0x30ca068c03504ae) (w 0x98c068829512e6 0x11f437940d1806a 0x3ec32d41c98d6a 0x1aec1b281c881f7))))) (q (q (q (q (w 0x133407d86bf0d86 0x95c1318ba10cb6 0x80c5e1865a81f7 0x18c407d830d0477) (w 0xa540be8ba1097e 0x1412b826302ba 0x14405280d102aa 0x136664c866081f7)) (q (w 0x196c54e8277054a 0x34407d82a10576 0x14601a8051014a 0x3592052c6f90cd9) (w 0x1e45f940d1950a 0x2dec0c5864b0542 0x34412b8d4b02b6 0x1e61878133061a))) (q (q (w 0x1e603c878d0cb5 0x1e207dc1b90a19 0x1e60688257108e 0x2a068ca731631) (w 0xa7c3b1853596ba 0x56a03cc0791146 0x359415c82b5150a 0x89c6ea407980f2)) (q (w 0x30d459481330ed2 0x1a0e2ee84531abe 0x10a458982a51a29 0x1774341859f0072) (w 0x22f2214c9c90bb2 0x27240ad459f88f2 0x89c0998dd48d07 0x114c3b48d5f1652)))) (q (q (q (w 0x1a2e15a829d1422 0x2e414485d51159 0x96414f814b0182 0x31ac2a340b98016) (w 0x1da459482270406 0x144c4e4815b056a 0x47c0a542598852 0x12b428887b7009a)) (q (w 0x1ce62ed8593050e 0x175414481150295 0x114c6ea41158e72 0x45609981151422) (w 0x33e41408d8b053d 0x2e412c8651022a 0x1a2c0b8817303e6 0x2ca40998769044e))) (q (q (w 0x27240ad8d5f056a 0x1dc6c240b98852 0x764099811583fa 0x10a405c87530436) (w 0x204205cc66f00f2 0x196212cc65b0266 0x89c18881430082 0x96407f88310c7a)) (q (w 0x196c05c8a590cb6 0x31aa020c0790cbe 0xa261d082598aae 0x78c020821b1285) (w 0x2a5c36740418cca 0x142c1ae82548853 0x2d3c1d78b6a84ab 0x19bc101822703e6)))))) (q (q (q (q (q (w 0x2cf459484ad0172 0x91c604828104b6 0x104150829f1432 0x366a05cc2b50cca) (w 0x4cc05c80d500f2 0x2e62128d2480f3 0x1e615a8079061d 0x10603c80410d05)) (q (w 0x1e60c58113162d 0x1aea020c0411ac9 0x150c074820b0a2a 0x136432d41138a92) (w 0x2ffc056422784ee 0xebe1d6839c856b 0x2a0a341c145014d 0x5cc53b8005145a))) (q (q (w 0x56c0b28ada8d17 0x1cfe0a3899e8e73 0x250a3b4c0ef0231 0x33cc32c422d845a) (w 0x1c8c16a47758cbe 0x274c1aa47238256 0xaec4a18aa516ce 0xd4068829c86ab)) (q (w 0x34615d8b111af2 0x2f043c0c0350541 0x8469a478d8576 0x1fa638e866a8f7b) (w 0x1ae435a8c370d7d 0x30dc33447ff8d76 0x218e27688ce908f 0x14ea467cc471521)))) (q (q (q (w 0xa72272c93d09ca 0x13a42ac47818f02 0x5ac15e87809257 0x24f6142824c925b) (w 0x167a4e4c58b0ae1 0x79c29a459f8072 0x1fde00387f68a6b 0x3ea46dc8db04ed)) (q (w 0x55403140fb959e 0x273e1608c6080c7 0x37ba42cc05710b1 0x138443140cb8196) (w 0x274e18c8d5a90c7 0x363a2bbc577142d 0x6e40fe4a1782aa 0x273e0aa89ce9457))) (q (q (w 0x274a4abc2b712ad 0x87450b43bb8776 0x1f7e22c87de93a7 0x13ba000c0ff0001) (w 0xe2c4c24a17862e 0x162c270831d0bb6 0x28ce045802a8717 0x25b2522c2031801)) (q (w 0x16842ed47338e66 0x12ce259882894df 0x4cc50581470cb1 0x1a14084865494e7) (w 0x20c6bf865a8213 0x283414e4a7580ee 0x2a3e5398040950b 0x524547807b0c79))))) (q (q (q (q (w 0x1dec6b08a8f8082 0x362432d4a9d951e 0x2bfc32d4a9f9abe 0x196c3a98a8f0106) (w 0x1b92552ca8f0106 0x17841ae83610a1e 0x19b433883cf08a2 0xb7407782470cc6)) (q (w 0x7745c2847d05c2 0x1040d1831116fa 0x357c2fe8a8f1abe 0xf3c4eb45e1951e) (w 0x17f6020847d0cc6 0x2f5a4ebca8f061d 0x2a9e228844b01de 0x2a9c1ae850f0cd1))) (q (q (w 0xc440d181dd03b6 0xd942fe89cd02b6 0x11f43318a8f079e 0x19b44eb82b90082) (w 0x1bdc25487b88bfb 0x353433486670a8e 0x19ac1d6820d1aea 0x17f454e863d0cde)) (q (w 0x196c54788108bfb 0x17f654788dd0bfa 0xae44eb47b98ce2 0xf3c22989d88573) (w 0x1ab433f86c50e9e 0x357c538815b0dc6 0x11f42f08a8f0f72 0xc42408c2b90082)))) (q (q (q (w 0x56c3a784650bea 0x10454e8a8f0f72 0xae44088d5f09f2 0x12cc0f842b9951e) (w 0x1142000c1a50002 0x19d407981310812 0xe7c1b080010d4e 0x1784552828b06c2)) (q (w 0x10415c855d08fa 0x2a9409a40018cd2 0x12a40d0886a8967 0x353433e86f70736) (w 0x1a1434083ad041a 0xae454e8aa50966 0x20cc38a40018002 0x178455280010c8a))) (q (q (w 0x454788dc8003 0x612000ca8f153e 0x17f454786710dde 0x60208001139a) (w 0x55c00082bb00f1 0x138c4b68c4880f3 0x1e603c80010576 0x6161898d5f02b6)) (q (w 0x2106c9430001 0xaec0c242b9933e 0x35244c241858002 0x2c441168b17061a) (w 0x1e3415d815902aa 0x183c333422d8002 0x178606a84768967 0x195c07882ef0e45))))))) (q (q (q (q (q (q (w 0x51c099877481e3 0x1912177c2b900f6 0xaec177863f01e2 0x51c0a481330002) (w 0x6cc45d40f18572 0x196c0418a0c85df 0xaec078878102e6 0x17d610682030002)) (q (w 0x3c400080d106a9 0x2c4413640d18bea 0x263c03c895702b6 0x1f0a078c0010576) (w 0x1e9c58882e11972 0x2b4c0c5859902b6 0xaec10680f10f02 0x3c600080d10e7e))) (q (q (w 0x5246a484950bb9 0x1e044cf818b02e6 0x3c406880010576 0x8361018bc281e3) (w 0x8fa11dc15d0475 0x1e411d822d0c46 0x10da116c0d101e2 0x2c440c2815b0b32)) (q (w 0xaec0788079045a 0x44a180d10002 0x239432d40418082 0x327c02082b90452) (w 0x80c114865b0106 0x250c02080010576 0x13c03140018002 0x1e604184748083)))) (q (q (q (w 0x46a068ca370c95 0x311435240f1829e 0x8a60008660830b 0x423e836f1b09) (w 0x8ee6878664845b 0x209c334426d9b0a 0x11f411d848a8573 0x2aa43dd81528577)) (q (w 0x56c26f89f486ab 0x2f1c3f0459995a2 0x6bc07d8a891446 0x12a42cc815b1ade) (w 0x15542828a7e81f7 0x17f659a850e8beb 0x14c439686350639 0xcbc1998b2f162a))) (q (q (w 0x1de40b485551a8a 0x223a311c4df044a 0x2e640fe46358a7e 0x154a342c7bb0cfb) (w 0x149c455855719e2 0xe846b546a78702 0x1c0c0c5831f13d6 0x196c0ad84df14fa)) (q (w 0xc6c44785990a52 0x1bde11d8d048ddf 0x18c407d811f0cb6 0x2efc1b581550f6e) (w 0xe4377884d0a7e 0xffc23e8917134e 0xc6c44783d90ae2 0xdc5308a488ddf))))) (q (q (q (q (w 0x108c32d800101aa 0x18c419c81fd04d2 0x76445d80050f76 0xefc5df815503ba) (w 0xf6423e89170a7e 0x1bbc065831b111e 0xefe4da831907e6 0x1419c8d670845)) (q (w 0x6fa3a7c8bb0e7f 0x161c0f1874f0e7e 0x1cfe000847d0de6 0x2c14b80230845) (w 0x59410281ff158e 0x98c39f865b044a 0xfcc37780cb07b2 0x14a40ad89b50632))) (q (q (w 0x1cfe18d888f077e 0x1d3e099811b04ed 0x173422c8a3103e1 0x22940d080830ce2) (w 0x56c1aa865b0a26 0x1cfc509888f0a52 0x11f437780cb077e 0x245c4da831b0632)) (q (w 0xf642b8857b07e6 0xefe22c86648197 0x29aa377c6710b9a 0x1c860db85fb0e42) (w 0x348a1dfc3bf0ce1 0x340a31cc48d0c72 0x18e439fc133049a 0x269c18d83bf0cca)))) (q (q (q (w 0xc6448b80cb08fa 0xbac07f82d48eeb 0x1b5435486b70ef3 0x340c52c86388f1b) (w 0x1dd400082630f1a 0x269c18d831908fa 0x245c06583f3048e 0x1dd6035811e8c73)) (q (w 0x224c37789f70919 0x348c5ed83bf1a06 0x15c42bd847d077e 0x1bbe681891707b2) (w 0x42c08380490241 0x1ee6041822c820f 0x311435947c38cb6 0x156459389509023))) (q (q (w 0x34ac1e380891a46 0x291a435c75d0002 0x2376000895102d2 0xc4a472c47d04d9) (w 0x34740a1815b15ba 0x21ac46e807711ca 0x34aa435c47d0eba 0x33546918d0f1a16)) (q (w 0x34dc37b48dd9a8e 0x196c46e815b058e 0x269c01c83bf10d6 0x32c2b883ff08fa) (w 0x2400389170c72 0x284c06184231b5a 0xf641f986ef0002 0x1bbe23e8665136a)))))) (q (q (q (q (q (w 0x31e44f88c6b112d 0x81c3ae836f02b6 0x17ec5358a9902d2 0x81e39681b704c6) (w 0x1b9c6768a990d0d 0x32c434847d040e 0x245c1f986ef0c72 0x24d43304207975e)) (q (w 0x346237bc6710cde 0x94211486b8362 0x351246ec3330996 0x21aa4a1c1790316) (w 0x137c0ad82630e7e 0x1cb46918943098e 0x196c1df873f11ba 0x1bbc1318baf040e))) (q (q (w 0xfcc4d380cb0c72 0x11f41ec89b5122e 0x1e4c4648d228197 0x28740b4815b1032) (w 0x2224396841d0996 0x98c39f80cb08fa 0x137c65484c6840f 0xefe5b1853102b6)) (q (w 0x56c18e8355143d 0x98c0658a8719c6 0xcbc4d884228c73 0xe42ed831d0ada) (w 0x19ac1b086888ddf 0x1c4418f86898cd2 0x98c07386ef062e 0xefc18e486b84ce)))) (q (q (q (w 0xe431c886b0c5a 0x108a103c2070196 0x170a1dfc5710b72 0xb0c1df84130ada) (w 0x56c2628a1d1402 0x99c13180e712ee 0x1f2c3c985fe8c73 0x16b2435c4db1a1e)) (q (w 0x272443589471402 0x338c31c8419083a 0x56c396831d1032 0x11f410389771212) (w 0x11f433282630196 0x18e65da82e0840f 0x83e03581d7041d 0x83c08f89970241))) (q (q (w 0x83c68785c8841f 0x32c06980390106 0x5bc0ad866504ce 0x21a432d83330996) (w 0x2d4a0b7c47d040e 0x1132103c2df01de 0xb7c07782070f42 0x83e5b285dc840f)) (q (w 0x83c2bc83c9040d 0x6cc51142078072 0x2d4c36745c98f6e 0x3bc2e4820710d7) (w 0x132c0c8815b05be 0x15e41e4841d098a 0xe420b7c47d02de 0x201c10e81dd078a))))) (q (q (q (q (w 0x42c50e81ad0092 0x195a103ccbf15ee 0x172632286471262 0x8743948c6b0c66) (w 0x14c41581fd0406 0x150c51f405386ba 0xc34394812d18d6 0x2141e283910a26)) (q (w 0x14c02d807703ea 0x13340028069143a 0x132c262819102b6 0x4cc08c8d0e80a7) (w 0x2884037812d00b7 0x1ab2034c4db0106 0x34e407f845911b2 0x2a034c76d00d2))) (q (q (w 0x1db4434882d00a6 0x15cc2dd829f040e 0x32c484831d083e 0x13140c8815b09b6) (w 0x15e41ee841d0996 0x14e23e803902de 0x14c32d80d300d1 0xa7c103815d0792)) (q (w 0xc7420f85730b76 0x56c26d80cb1212 0x107426584c50322 0xe40b7857907ba) (w 0x1a44625405388fa 0x6c68181850086 0x2c32d830d145a 0xd9c0d081af03aa)))) (q (q (q (w 0x14c6948c5d06fa 0x242418e85730b76 0x6440ad84db0196 0xf7420e84cb098a) (w 0x14e23e816f0af2 0x9541c1897f0cf5 0x3fc4358d290a5e 0x81c02986a90daa)) (q (w 0x136c2dd831d053e 0xe423e89090eda 0x107c1e4816f0196 0x6440ad857307ba) (w 0x15e420e84cb098a 0x1a6000871e80a7 0x1b3c042c0ff16a5 0xde441c41858d52))) (q (q (w 0x7d604286e11b8e 0xea419682a90c35 0x1a4c35783610b66 0x13740fa86ad0d62) (w 0x7d626684b1067a 0x100c0fa8a350639 0x56c0c285c7038e 0x107426584c50322)) (q (w 0x644034847d0792 0x107c20e84c50996 0x56c02987e112a6 0x15ec26284cb0322) (w 0xe42bc8573083a 0x53a029c16f0196 0x47c090804f0146 0x77c56187c300d3)))))))) (q (q (q (q (q (q (q (w 0x423e803903ba 0x15410681e0830b 0x196c01c8185023e 0x46a0c2c7c300ca) (w 0x71e0998d2b0082 0x34c5ab815d0309 0x56c0bb800b0196 0x9a4265817302da)) (q (w 0x14c20e84c507ba 0xa6c377418582de 0x55429985371682 0x7d601c858b0bba) (w 0x132c2dd84210541 0x13042e24207898e 0xefc26242558832 0xa6c14a82550553))) (q (q (w 0xa82103c571040e 0x56c66a816d01ca 0x32c10385a503ea 0x3960c2857100a6) (w 0x17720fac6890cc9 0x56c26f81f517d2 0x28d4265831f098e 0xe423e8921063a)) (q (w 0x81e0c285710196 0xd9e31689b30639 0x6fc18f8a2303e9 0x5540c88169098a) (w 0x56c51a86ee83eb 0x162c103836703ea 0x15c4065803908fa 0x39450980c30012)))) (q (q (q (w 0x7d6029816f030a 0x782103c07711c9 0x25604481f7012a 0x1acc35687df0d5d) (w 0x19d2169c2d30d52 0x21fc1b3c6ad104e 0x6840eb811f0f26 0x11f401c809503fa)) (q (w 0x7f408f8206812b 0xc4404a8a1503be 0x5e401c82c30436 0x22d43c18304812b) (w 0xde63c9836f06ce 0x2541dfc1af1445 0x198204ac17904aa 0x1d3c16983eb0f06))) (q (q (w 0x2640d081a30232 0x1bc10e839103f6 0x2b643d880770112 0x1be1b6803908fa) (w 0x19aa04cc08311c9 0x1c408f41198226 0x1bc32d809904ab 0x10c4c4406f8072)) (q (w 0x196c047830d006e 0xefc0fc81a103aa 0x16ec0378d291446 0xaa404a84c709b6) (w 0x25dc484815b063a 0x2f406181f51112 0x284c00380091b5a 0x91c0c2857101ca))))) (q (q (q (q (w 0x32c23e816f00a6 0x1eec1298d04806f 0x77c18688bb0c62 0xd6444781dd142a) (w 0x196c0aa84f3062e 0x1d41c7850a8087 0x26244fe879b09ae 0x65c0ce81a1029a)) (q (w 0x2d3c273865b061a 0x16ec021815b032e 0x14e23e803714b6 0x19940998ab11a05) (w 0x1b34443869680df 0x2540378d22812b 0x2efc44740e588fa 0x354c64b416f80da))) (q (q (w 0x7b422c80e8830b 0x20e20c2c1851a12 0x7d61ae850b0a26 0x20c335818501c9) (w 0x6840cb8053012a 0x196c0218b4f02b6 0x296c2dd847d006e 0xea40fa839a8087)) (q (w 0x14e23e866b0cca 0x3960ad81af07e1 0x33c45cc418580de 0x1abc39286bc83eb) (w 0x2c7c03b805283f3 0x133402181f501ca 0xe0c2854043806e 0x2a845cc4053871e)))) (q (q (q (w 0x171405c866483eb 0x1d7411181f50e52 0x2e623e8b990f4e 0x10940c28d970cc9) (w 0x231a154c47d0b8a 0x1e4c24642d387ba 0x34c085811f0983 0x18d418b805305a6)) (q (w 0x16f40c286651a1a 0x5545a781bb0552 0xe42c280b901ca 0x296c23e80370196) (w 0x242c38e838c8173 0xa940fa82c100de 0x5545a781a108fa 0x1e4c02d848a83eb))) (q (q (w 0x99c16d80d3023e 0x1094209857910aa 0x14c04a81f50b8a 0x5545a786350342) (w 0x11f401b80cb0072 0x298a02dc0b90cb6 0x196c33581f58106 0x6d404a884106ba)) (q (w 0x11f401b81a10366 0x1992154c15b0cb6 0x14441ae866b03ea 0x2e432d805b0552) (w 0x348a021c47d0086 0x14c08f805b8f26 0x34c04a86350e7e 0x196c0d081b305b6)))))) (q (q (q (q (q (w 0xf7431885851176 0x1f842d28889184a 0xdc06580390086 0x24b40ad404388fa) (w 0x2c42e81b30173 0x18c413188371176 0x47c0a6843483eb 0x6fc02987b70f76)) (q (w 0x196c01c84e70c6a 0x7d423e80d30002 0x32c01b80431b66 0x5c4c442a98342) (w 0x22ac447814d062e 0x75c0ec810b023e 0xaa40aa81d5036a 0x432d80390342))) (q (q (w 0x36cc0fa847d01a6 0xaa606580370086 0x4b43c4885b147d 0x144c3a7811f0106) (w 0x144428687b7009a 0x1bcc0fa82a91176 0x32c01c865b01a6 0x46d9847d006e)) (q (w 0x6bc33e41f58086 0x35403b8c8102b6 0x161402184771b0a 0x1edc08542a983ea) (w 0x53c0b7811e85a7 0x1d3c154416f8236 0xe423e80d302de 0x16146d982d30196)))) (q (q (q (w 0x10e021800103ea 0x16920b7c6851175 0x36cc41b800b125a 0xe844e584c083eb) (w 0xeec1ad8d03029e 0x25340178331012a 0x1c06989cf063a 0x196c23e80370072)) (q (w 0x22ec0df81f50342 0x14a40ad84e90196 0xbe02186a7111e 0xaa61ee82670af1) (w 0x2541dd873f17b5 0xc7444483310826 0x7d4154800b005e 0x32c45d81bf0342))) (q (q (w 0x223c294815b006e 0x10c32d847d0d4e 0x1d3c6d58856805f 0x104c20e89cf0776) (w 0xe46128a130b4a 0x196c447852902b6 0x10c353831d0f6e 0x11f4065800901a6)) (q (w 0x215a0fac02f037a 0xe36209841d0776 0xe34444894d12d1 0x41c6c74f023e) (w 0xe40de804b03ea 0x2406987b70cb6 0x32c017831d09d6 0x1a9c447852902b6))))) (q (q (q (q (w 0x1ff41c641f58086 0x1edc32d80390002 0xc74275800901a6 0x223c294815b0196) (w 0x144402680430d4e 0xca1c6c02f03ea 0x10741dd808310da 0xc74275865b0826)) (q (w 0x223c294815b0196 0x14441ae80430d4e 0xce017800503ea 0x171421181930e6d) (w 0x39c0198889129a 0x2418e84eb071a 0xdc065802f000a 0x1a9c447852902b6))) (q (q (w 0x45c260402f8086 0x1cc0a78007197e 0x19940dd81ff0112 0x29fc0c683a115da) (w 0x273c2e2892b030a 0xc742d284eb0f1e 0xdc065847d184a 0x56c0178355044a)) (q (w 0x10c353888f0a52 0x34ac5ed878c8067 0x2c0578087048e 0x41028db308fa) (w 0xcc0b281ff06aa 0x14a40ad802f044a 0xbe02186a7111e 0xaf46f8818b15cd)))) (q (q (q (w 0x62c43340339536 0x1e740cd8c6e8087 0xcc444841f0086 0x1bc524403382aa) (w 0x35420f865b1112 0x11f449f82a10e72 0x616065802f02aa 0x340c041871d03f1)) (q (w 0x91c32d878d0de6 0xaf45b087e10e72 0x7d60aa8001054a 0x1d3a0fcc1f90da1) (w 0x7e2102c133020e 0x196c37980831b76 0x364a1c6c00108fa 0x5941c6880f083e))) (q (q (w 0xcc01b815d02d6 0x203a1c6c0cb005e 0x65c0c244358e2e 0x15e444482970b8a) (w 0xe34065841b083e 0x10c0fa82a0830b 0x11f4019838d030a 0x1a2019c02f0196)) (q (w 0x2c19c8065068e 0xcc412a831c80d3 0xdc01c8069197e 0x32c069847d0002) (w 0x108c019881f1b66 0x22240ad85bd06f2 0xbc065847d0ae2 0xa9421a80330002))))))) (q (q (q (q (q (q (w 0x3c411640698542 0x2c0858077010e 0xe423e8b1503fe 0x1dd411640f18002) (w 0x32fc01580770116 0x1c740fc41858072 0x1ee400081c70106 0x196c37981850016)) (q (w 0xd64069815b01e2 0x32c01c85bf0fe2 0x46d9847d006e 0x104c15082a50066) (w 0x10d40348b01083a 0xd6c38940698546 0x403482ca81e3 0x9b2034c2a10066))) (q (q (w 0x42c03b81d7023e 0x61658a81ff03f6 0x8b40e3c1070235 0x196c618814f0106) (w 0x56c16580d3030a 0x11f4065803900d2 0x10d401980011b66 0x48411640698542)) (q (w 0x196c0a78083030b 0x11f410f81db0462 0x7d606980010072 0x423e86c90cb5) (w 0x1dc0a781848463 0x8141188201043a 0x401c847d01a6 0x6160ea81db0406)))) (q (q (q (w 0x56a027c04f0215 0xa841528069030a 0x10d40198db30196 0x13c1008c6880d3) (w 0x81408f810b00aa 0x42c08d41858002 0x8c60358065029e 0x401c847d030a)) (q (w 0x36cc06980d5086a 0x1a4065803302b6 0x1ec40d6820080d3 0x1f0c1168077030b) (w 0xbc21a815b00d2 0x107c2bc40698066 0x1e0c18342558536 0x7f41b38203116a))) (q (q (w 0x40b88b3f13e2 0x8b403b815b0c22 0x1a40198db3005e 0x11f4000836f0f26) (w 0x1ab439286ba852f 0x47c0d6810a8537 0x8c410e833183fa 0x5c4090814f157e)) (q (w 0x47a1b3c0010462 0x8c41b3817d197e 0x11f401b803902b6 0xa5c03480330002) (w 0x8c66d980cb01a6 0x5c40d08d910cb5 0x20640058b7d052f 0xabc0be436782ba))))) (q (q (q (q (w 0x23441b381051972 0xcc034823104c6 0x1b0a019c0371b66 0x162418486bd0a7a) (w 0x108c2b685c3054a 0x1a623e8729129a 0x2224278841306b5 0xf141c8831d00d2)) (q (w 0x80c0ed81dd05ba 0x29b40d58c791192 0x1a601c847d1402 0x77410e83c501e1) (w 0x5542d6423183b6 0x34742608664855f 0xf1404f8133055e 0x7640eb80f10742))) (q (q (w 0x11f440d823107e2 0x1302078c1550072 0x1994198823198d6 0x2c44129803901a6) (w 0x75c051847d0b76 0x3c4441835107e2 0x16940038a130826 0xdb40128069184a)) (q (w 0xbc0bd8029000a 0x5fc00d80210196 0x94e0aa80370066 0x34c332811f0461) (w 0x94c0ed821d0e52 0x2c4465f803908fa 0x284c20980f10b76 0x1a461285a5000e)))) (q (q (q (w 0x6c014800506da 0x84065802f004a 0xdc019817b02fe 0xcc4260423182aa) (w 0x1ca401c80d30cca 0x16ec588847d1862 0x1c509841301e2 0x252c1d089f103ae)) (q (w 0x30942d28231043e 0xa4002836d00d2 0x5fc012801b0042 0xdc017815502f6) (w 0x1b3a00dc0cb0066 0x239c334406981a2 0x1334017866b0ce2 0x3c622c8cfc81a3))) (q (q (w 0x1dc04181850cb5 0x1a424680f102f7 0xbc23e80d11862 0xcc61285a50036) (w 0x123c33240d18196 0x13a0bfc47d084a 0x5ec13641859b5a 0x8c600d802f08fa)) (q (w 0x94e03b89510c21 0x9b623e8d2b1ac5 0x3474695848d00d1 0xe8423e802f0462) (w 0x8c468e826d0592 0x32c0198c250b4a 0x9b4078866484db 0x3474695802f02f6)))))) (q (q (q (q (q (w 0x3c623e801b0462 0x5ee00380090111 0x9b606980bd1b61 0x53c08d8dad020d) (w 0x9b407882310072 0x342083c0cb08fa 0x4cc332866b0752 0x2d5c27983510142)) (q (w 0x61450984130b5a 0x55401b8cbf1b5a 0x1694618847d01e2 0x1ac01980cb184a) (w 0x16b2157c231020e 0x19ac1d480d102fe 0xabc08d81330cca 0x3c413681071862))) (q (q (w 0x11f461285a50462 0x55401980cb0072 0x53c3ba814c81a3 0x1f2c2ff809481e3) (w 0x47c3c9814b1862 0x6ac0eb82c70cb6 0x3c41708c6d0342 0xdc01c847d0266)) (q (w 0x3440aa8033005e 0xc72078c0cb04da 0x155c1c88c6b005a 0x3cc339402d8742) (w 0xdb4016848c820f 0x75c0d8800b012a 0xb8432d81a103aa 0x8ec3c981550426)))) (q (q (q (w 0x11f462b80f1197a 0xcc01780370072 0x32c13680d10552 0xbe449a8108805b) (w 0x2cb459586611296 0x340c1d0804118d6 0x41405b847d0f26 0x344154802d0196)) (q (w 0x76c12c40959a06 0xe84090806b03be 0x3c66488310816f 0x3c42fd80950cb5) (w 0x6c01c80b7020a 0x32c13680d10552 0x4842604095805a 0x27e41888d2b03b6))) (q (q (w 0x196c0d58200816f 0x4b4078c0770106 0x25405b8d030213 0x6c01c847d0cca) (w 0x3bc065826d01a2 0x4cc0844095805a 0x6c01680ef012a 0x17444e8401b81a2)) (q (w 0x2c24167402d8d9e 0x122432740958dda 0x4f444b40b78f42 0xd84092839a81a3) (w 0x325c246810995d6 0x195a068c0b701a2 0xb42092cb090e0a 0x56c64b82251256))))) (q (q (q (q (w 0x49406883a10756 0x88c55e40b7816e 0x19ac54d8888824b 0xd8440a8a630792) (w 0x4f652582030cd2 0x4f2059c2710165 0x4f633886670106 0x32c092865b0cba)) (q (w 0xcc00d815b0552 0x190a092c037005e 0x19c20a6c6a3193a 0x196c05b8c6b01a2) (w 0x494695814d027a 0xdc065847d02b6 0x199400d8033005e 0x11f403740b788fa))) (q (q (w 0x340c6858d0e80df 0x11f403781931a56 0x34629e867080df 0x1b8437680ff1929) (w 0x56c03780d10d5e 0x196c5b886b680df 0x274451c81a505d6 0x1b3c35485d10da2)) (q (w 0x11f4037815b0daa 0x196c04187dc80df 0x56c54d8203044a 0x30942bd85a500de) (w 0xbc019801b016e 0x114200dc0370196 0x5ea017c3611b4a 0x8940fe84711412)))) (q (q (q (w 0x197c3e787c88067 0x240e180330cb6 0x19a401783c91426 0x6c065815b0072) (w 0x6c01c8b63006e 0x7d4400878a805f 0x32c01c81550a66 0x1be6d9801b006e)) (q (w 0x2bb405bcd2b1a09 0x323a068c5570cb6 0x8b2092c31d15da 0x401c80831b56) (w 0x14c40ad812508fa 0x1ce432d826d01a2 0x1bc23e801b0196 0x2c7411640d1805e))) (q (q (w 0x196c0a7808304da 0x32c01c8225046e 0x1bc23e80010036 0xbc03780d102b6) (w 0x6c01c85da805f 0x19ac6e98a4e80df 0x341a068c0010de6 0x34ac06a8125860e)) (q (w 0x1ce411182030086 0x55400080d10cb6 0x4f60418caa81a3 0x4f417e8c4519ed) (w 0x10c39c865b0de6 0x11da09ec1550002 0x1ce4111814f163a 0x4f406a8a490cb6))))))))) (q (q (q (q (q (q (q (q (w 0x1bc2bd80d1040a 0xbc00d80370072 0x5540008db308fa 0x330a068c0cb04da) (w 0x6c06889c90826 0x32fc08f87b881a3 0x7f432d817d04da 0x77c50a80370196)) (q (w 0xe40ad85dd03ba 0x8b209ec01b01a2 0x77c065826d023e 0x34401c815b0bba) (w 0x5f60c280770036 0x40be813d1b69 0x34401c8c1102b6 0x814634413d8036))) (q (q (w 0x35412a826d165e 0x56c2ee81dd027a 0xe40008db301a2 0x16ca068c01b0196) (w 0x19ac337813d8df6 0x15ec0bfc84302fb 0x30942c58037030b 0x696068802f0036)) (q (w 0x2ae18a80ab1425 0x1bf20d8ca3d0d25 0x1a641d1871505e6 0x1b345ba86d283eb) (w 0x3fc2428aea845b 0x2dd4217842d03ea 0x115c05541f58b6a 0x2bac1e483e70646)))) (q (q (q (w 0x1b7407f8085152a 0x157411683a903ea 0x2ae67a8cf70cd6 0x7d62ee87d90619) (w 0xe433282a50752 0x162c20180ab0cd6 0xdc0d2847d0af6 0x6c01780d1184a)) (q (w 0x343460a8658805f 0x7d433540ab9a1e 0x2ac068c99d18d6 0x5f2055c01b0072) (w 0x30942bd80ab054a 0x61461240ab806e 0x11f433280370156 0x61635388e28157))) (q (q (w 0x69603b80d51901 0x1dc06a8c810c21 0x340c32f87150dfa 0x196a0fac0010cca) (w 0x7d40ad422d9902 0x256c23e888f0a5a 0xbc0c280390156 0x6c01c8c110036)) (q (w 0x2ae01c8c10805f 0xaa468041f58036 0x1fa43304231805e 0x199212cc84304ab) (w 0x2d4c37242718e7e 0x196c1aa866b027a 0x36aa157c84304b2 0x554298831d0776))))) (q (q (q (q (w 0xb2413882ae8593 0x9c616f80ef0bba 0x8840c581951465 0x664529802a832b) (w 0x50c0ca830d031a 0x2c138824d0266 0x8c416f876301de 0x32c01c847d04da)) (q (w 0xbc154801b006e 0x107420f83c903ea 0x656037856d0af6 0x15b40ca87070f59) (w 0x1be017841f00de 0x14c457683470781 0x14ea0cac5550ab2 0x1419c83170c62))) (q (q (w 0x9c601b817c8463 0xa942b8857b03ea 0x6c065847d032a 0x7d41528270855f) (w 0x6140e08d1884e3 0x196c126813304e2 0x203c2bd8ac5058a 0x15c400d81f5005e)) (q (w 0xaa407382af0846 0xabc211802f101e 0x66c1578423131a 0x203c0aa82a90326) (w 0x14ea138c02f00de 0xb845aa82c9142e 0x952157c1550382 0x61445282db0e9e)))) (q (q (q (w 0x210c32d85dd055e 0x11f418681ff033e 0x7d42bc801b0072 0x9b42108271006e) (w 0x7c01280050196 0x1bc40780e70032 0x22020c2c02f0552 0xbc45282db0e9e)) (q (w 0xe410180cb04da 0x2f220cfc1f51086 0x22c41c78241112a 0x67c306835b063a) (w 0xdc0fa80cb1086 0xe400d85dd0406 0x67c0b1824c833f 0x108406a81f502aa))) (q (q (w 0x203c0738019003e 0x6140cb802f0552 0x58e03785790cb6 0x210c0cfcd2b1101) (w 0x80c0b189510446 0x39c012801f030a 0x1bc40782a908fa 0x67a073c1f5005e)) (q (w 0x8c5ec82030446 0x17740aa82310e5a 0x13ac0ca41639086 0x6162988225063a) (w 0x17740c28b0f02c5 0x15e400d803908fa 0xdc0fa802f101e 0x1bc073842304e2)))))) (q (q (q (q (q (w 0x249c42841638196 0xbc06588a50a56 0x61601c801b0bba 0x8c40418d5d0c71) (w 0x93418682350266 0x196c2ee818507ae 0x55400d803902c6 0xbc4078579048e)) (q (w 0x108c138803703ea 0x1c82037c06f01ce 0x1e3a073c1051972 0x110418b853b044a) (w 0xbc065847d06aa 0x1774037815503ea 0x962082c0390036 0x19ba0b1c65b0e9e))) (q (q (w 0x58c18682a50b6a 0x1e3c29d88a505b6 0x15c42bd842502aa 0x6c2ee802f101e) (w 0x9b420985790072 0x32c0828441062e 0x58e037847d03ea 0x2144015807703d9)) (q (w 0x55429d88a50342 0x6160c582030cb6 0x58c0c2823507ad 0x196c220831706ae) (w 0x203c12385dd020a 0x104c20d84190af2 0x32c01c847d00de 0x7d4017801b006e)))) (q (q (q (w 0x32e107815a80df 0xf5a082c9ff02b5 0x98c163865b061a 0x32e08280cb048e) (w 0x98c2ee81dd07e1 0x32c0ad820f0356 0x6c01781f500de 0x48200dc039006e)) (q (w 0xdac18d80d3029e 0x12344188c96805f 0x12343198c96806f 0x1ca401b406f86c2) (w 0x56c10e813918d6 0x39c02b802e806f 0x76c01b84a9185e 0x29b450088c9043a))) (q (q (w 0x98c133815b08fa 0xe400d856b0bb6 0xdaa017c2e101de 0x77c024850f0706) (w 0x20c695812c806f 0x4cc4fc8d028093 0x199423e80491a2e 0x3bc017865b08fa)) (q (w 0x2e6a017c15b05c2 0x155c33283a10e7e 0x116404a404995ca 0x11f433580830bfe) (w 0x340c4fc8d2a812b 0x199423e80950266 0x1e9c255865b0092 0xbc0d981ab03b2))))) (q (q (q (q (w 0x176c131815b08fa 0xbe01c801b0ad6 0x15d2024c1ab05b9 0xb7204ac5bd0826) (w 0x4cc68180cb8346 0x12468b865a81cf 0xbc16f80ef01ce 0x108a017cbaf02b6)) (q (w 0x130c00583dd0bc2 0x52c4a8882b13d2 0xc4403b82c7012a 0xbc00088e51622) (w 0x6c255815b0436 0x3fc356404988fa 0x25631e8619181a 0x1260178049179a))) (q (q (w 0x1992072c4a901c9 0x11f410d80e50092 0x126000801b02b6 0x252073cc450d51) (w 0x311404183eb1a3a 0x1246c3409581ce 0x34746954049805e 0x11f4024823b020b)) (q (w 0x11f411d404982b6 0x4160ad847d020a 0x108c21282bb0cc9 0x12ac10389510986) (w 0x15bc0ad821b01ca 0xbc13480c30036 0x11f43c980490002 0x30e082802f1b0e)))) (q (q (q (w 0xdac32d850f0129 0x75c0ef807103fa 0x47c69b817b0616 0x4140618d1d0236) (w 0x9a400480c7017a 0x56c01c847d0092 0x291a024c001005e 0x1242ee8c1103ba)) (q (w 0x1260ad80390002 0x1ec0fc87e30535 0x2563948c6b0b92 0x254037c06f0dcd) (w 0x874394813918d6 0x1ba04ac203043e 0x4e2037c289112e 0x1a6037806912f6))) (q (q (w 0xe842ab85d109f9 0x7f2037c6cf06c2 0x1bc21480771af6 0x1aa435b82eb01fe) (w 0xd8427e406f8daa 0xe6c5318b488187 0x143c1ae807b03f2 0x1e9c0ee80950b92)) (q (w 0x31e695815b043e 0x3940348a150229 0x31e69580c700d3 0x6c06380b70cb5) (w 0x2de23e8049005e 0x11f4695802f1a09 0x31c034865a818f 0x11f469580b70406))))))) (q (q (q (q (q (q (w 0x3612034c02f0036 0x2c2453140b7805e 0x19c429e866a818f 0x12fc0ec881b00de) (w 0x2dc03b81ff03fa 0xbc024849f08fa 0x56c10e80e50956 0x3412034c01b00d2)) (q (w 0x1a4037c65b1ba6 0x11f40248dd3005e 0xe44a984aa80d3 0x3c06b8500816f) (w 0x19bc1b08bcb01fe 0x19a4330865d0cbe 0x374c24f80b70952 0x1a400d815b1822))) (q (q (w 0x11f401c802f0092 0x12ac44f8c6880d3 0x374c2ee852d03ba 0x15ac14f80d508fa) (w 0xe460887ed0bb6 0x24c41018a74816f 0x198432f86710e4a 0x2dc23e8dd30cca)) (q (w 0x1dcc32d40d78956 0x1c9410180770106 0x300409640e59262 0x196c07f8173012a) (w 0x22da072c0e50392 0x392082cc310866 0x1912072c47d0806 0x14f460686af020a)))) (q (q (q (w 0x12a407286ad0d62 0x1dc06386ec81cb 0x5cc04a81ff15ca 0x2044378865b17aa) (w 0x31e254847d01ca 0x2a32072c095113d 0x20c14d81f90416 0x1fb4072806e820b)) (q (w 0x12a46e980c70b4e 0x2546c040c788fa 0xbac32d80e102e6 0x1b5435486b701ce) (w 0x2dc06b84a9018e 0x124034847d1ba6 0xbe00d815b005e 0x59463f880d0e15))) (q (q (w 0x88c55d4049805e 0x2563ed833880d3 0x25421187d10881 0x88c034847d058a) (w 0x3546e9812e812b 0x20042eb8591012a 0x7ec0ff850500ee 0x124254803908fa)) (q (w 0x6c034800b07ba 0x25601782230a42 0x2a4c01c87bf02fd 0x2540c8818d12da) (w 0x1484024801b0952 0x3612024c02f0446 0x26b204ac36f16ee 0x361205bc1b90e8e))))) (q (q (q (q (w 0x25405b847d1ba6 0x1484034800b08fa 0x197a04ac02f0446 0x199433086711852) (w 0x25403b8a2b08fa 0x126024802f0446 0x155c2ac850508e1 0x2de2198384812b)) (q (w 0x200405b880912a9 0x2de01780390b16 0x31e3238ba70d49 0x1abc0d882170611) (w 0x2dd206bc0c7174e 0x19543268651191a 0x141416e80c701ae 0x17742b5857b0952))) (q (q (w 0x6c01c80b70bb6 0x35e024847d0e52 0x38635b88970d85 0x20c435480ef13d9) (w 0x2e6c325807b0e2a 0x35c23e80490e52 0x1d940c9893e81af 0x2e9c31e40e582ca)) (q (w 0x39432f847d0e52 0x124017810301ae 0x141462140d788fa 0x8940b28371158e) (w 0x1c6444b8cfc822b 0xe424784250846 0x6e40a5c47d0e52 0x58c38a86a882c7)))) (q (q (q (w 0x22403b8ac50046 0x2c540ff81b90a12 0x58e23e872903f6 0x1d6438a807d0d51) (w 0x108c06a829280fb 0x52a0bfc2470ade 0x5fc4ee8575083e 0x1dc1a7807d029a)) (q (w 0xcc0fe83c1100e 0x169428285030a4e 0x2a4c2aa873701c2 0x58c0ae819102ce) (w 0x45404a83c70e52 0x12a401780d7044a 0xce23e80490036 0x13a405b85f51321))) (q (q (w 0xbc11281550036 0x1241d080328093 0x35c1128115012a 0xce00d84a9005e) (w 0x374c024cb9b0cc9 0x11f401c8ae300fb 0x155c0cb855281af 0x11f46e98a48822b)) (q (w 0x199c37a84228297 0x3543388845084a 0xc7433283d90296 0x12a424f84cd09d6) (w 0x11f40198dd30cb6 0x454293801b0252 0x45601780d70742 0x374c0a5cbdb0cc9)))))) (q (q (q (q (q (w 0x4a408a8559046e 0x11f401780d70742 0x1f4686866481af 0x2dc12c407d88fa) (w 0xcc6e9865b00fa 0x341203ec0d708fa 0x1c741528a8504c6 0x374c041866b0416)) (q (w 0x1f406b847d0de6 0x2042019c0330cb6 0x176c03ec0e7020a 0x35c2ed8d4481af) (w 0x15ac39c865b0de6 0xe402182a30f5a 0xcc255816d02aa 0x11f40178dd30036))) (q (q (w 0x15ac06b86f281cf 0x2c5414e893f0cb6 0x132426f81970336 0x374c0738421101a) (w 0xbc01c847d02da 0x35e00d80330956 0x138c43e84190b89 0x19a407f800e81cf)) (q (w 0x604330865d0cbe 0xcc017847d1ba6 0x2fdc325400f81ae 0x40c24786b70da2) (w 0x348c1848cea820b 0x2e2c54c81391086 0x3c06b8203032e 0xcc2558c4102d2)))) (q (q (q (w 0x35e23e801b005e 0x15a42ed8b9b0059 0x2241998ac50846 0x2c5450381ff0342) (w 0xe423e810301ae 0xcc2558c4102d2 0x1b3a016c01b005e 0x1dc38040d79052)) (q (w 0x3c1118bdd03fe 0xcc2558c4102d2 0x412081c01b005e 0xb421284191342) (w 0x5a423e8c410206 0x6c01984ab005e 0x11f46e98700805b 0x5a407387ab00ee))) (q (q (w 0x1064405856b001e 0xbc01984ab10fa 0x4a007c01b005a 0x374c330802d8416) (w 0x3c32d866b08fa 0x3e007865b0106 0x12ac00786230c21 0x39e01780330036)) (q (w 0x40e2ed856b09a5 0x374c6a282370295 0x15ac2ed410588fa 0x11f40828dd30e02) (w 0x6c255800f0072 0x1bc073802f0066 0xbc007862308fa 0x3e019801b0956))))) (q (q (q (q (w 0x40c6c381330621 0xe42558d450c46 0x6c017823502aa 0x329c44c4033801e) (w 0x122037c2350252 0x4cc0cd85590742 0x8d423e8311061a 0xbc037800f005e)) (q (w 0x300a019c033001e 0x1260aa84ab13e6 0x1be0178b6f001d 0x1bc53f85050bb9) (w 0x1be00d802f0072 0xa94096813d1a3d 0x19ac332808301a2 0x9342ed81330af6))) (q (q (w 0xcc23e80390132 0x196c00d84a9016e 0x1be037800f0002 0x176c2ee856b19a5) (w 0x1be00d803900de 0x132418f868901ad 0x281c18681a1170e 0x40c2c5822113e6)) (q (w 0x127c01c847d0bb6 0x3c000802f02aa 0x6c03784ab0066 0x2de11080488133) (w 0x304412681331b0d 0x1bc04c80b70002 0x3c017801b0072 0x34ac11983108037)))) (q (q (q (w 0x11f4017800f0266 0x19c401984591a46 0x3e23e86650036 0x1d54142841f0ae9) (w 0x6e007825b173a 0xbe01c85db0ce1 0x3c01785930ce1 0x50c11c805a805f)) (q (w 0xa14186830f0266 0xc3c09985c7128a 0xbc5d7847d050a 0xf244764033801e) (w 0x50c13e86590aea 0x16e11c8907061a 0xc4421682031995 0x19ac09983a911f6))) (q (q (w 0x1164137805b1a46 0x34ac5ed405b8cde 0x211202dc5c700b6 0xafc212830f0266) (w 0x3c23e805b180a 0xbe019802f175e 0xce00783dd135d 0x19c432c82f90cc1)) (q (w 0xbc1b78baf0dee 0xe44e3847d0f26 0x2d42e1405b801e 0xbc1b785750826) (w 0x11f402d800f0b1e 0x1bc13e806680df 0x163c017836f175e 0x16c0558793001e)))))))) (q (q (q (q (q (w 0x974680406788fa 0xcc05580671b82 0x1984007805b0b1e 0x30a43494033805e) (w 0x19e303805b8d46 0x1a9407084591841 0x30a4358406f8d86 0x19e03780670de2)) (q (w 0x19c2e184251b45 0x271c0178baf08fa 0x97414082470072 0xbb2033c00f04fa) (w 0x1ac204ccd8518b6 0x262055cbcb1262 0x9f442284250b86 0x97403780670502))) (q (q (w 0xbc01c800f138e 0x36a04cc47d175e 0x2643598cfd18b6 0x271c12e806f00ce) (w 0x11f45d78039001e 0x974037805b005e 0xbc01c800f138e 0x71c099847d175e)) (q (w 0x3c12e827f04be 0x113a019c0390066 0x2964096848d0726 0x271c01982df01de) (w 0x16e5d78039001e 0xe400789c714b1 0x8ac04a4067975e 0x1ab451f86450952)))) (q (q (q (w 0x113446c85ff0756 0x15cc2ba83c91b8e 0x622037c48d0742 0x10b42d981d109a2) (w 0xe8c2ff85cd0156 0x1a4c35981b10d62 0x15ec2c78c210d4a 0x122c246834104de)) (q (w 0x2540378d86812b 0xe44e3803300ce 0x16c0078baf005e 0xbe23e802f1ba6) (w 0x55c071829718a9 0x107c151815d02b2 0xce007802f04b6 0x105c00588c30a41))) (q (q (w 0x197c39280830cb6 0x12ac15283dd1ba6 0x107c14f82850ae6 0xbc000800f04b6) (w 0x43308baf08fa 0x8342ac405b805e 0x196c379807d15da 0x16c00d84a9097e)) (q (w 0xf6423e80011ba6 0xe42ed82a302ba 0x107c14f82850ae6 0xcc007802f04b6) (w 0x11f401981c7029e 0xa7c14183dd0002 0x3c017825b083e 0x6c3e140338072))))) (q (q (q (w 0xbc12d80331a02 0x2f6a00dc3dd001e 0xcc680801b00b6 0xf7414f82850bb6) (w 0x96c5d78039083e 0xbc000800f1ba6 0x374c5ed401b88fa 0x18469e811e8067)) (q (w 0x354406803308ee 0x164c56f829f1992 0x6c2ba8285050e 0xbc000825b1ba6) (w 0x11f401c800f175e 0x142c50a8510801f 0xbe47b849c8037 0x12b42b382470ea9))) (q (w 0x1a62019c55d093e 0x1fac2e2403981be 0x12a4438801a80b7 0x163c4398a5a80cf) (w 0xdf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,17531416866987303042629638),(7,1990871),(9,292760367212527630),(10,391859352103346199),(11,62871522110316105037914252),(13,1058470170803470504),(22,508942495175147534),(23,71335294344914990137999520),(24,954875282531164297),(25,8375646064413279936594),(26,1121499123834839191),(27,1058441031597645965),(28,1035927976699158551),(32,6494033124652630548619),(33,100617193595030),(35,8707673947492133757067),(36,70730536107033769406750889),(39,102264984453263),(40,9298280512273448853643),(41,129207784546445),(45,1121523865665241272),(49,6494033124651959435403),(51,75264598447103409489789108),(52,96218610016391),(55,1121529913650462901),(60,1053968771003842607),(66,7181320251),(69,11678122127),(70,14362787991),(82,133047081689114),(86,1121528813870252205),(87,7932924208295196278922),(89,34456525938062699905761286),(92,9187320822455069933703),(93,990879889489027212),(97,7248633954),(99,864793392700719136),(101,869297544500756640),(113,6899906536868590977174),(114,8966176068551893704873),(116,9298239982621621100591),(117,9003105604190109917365),(118,9335142504913780211913),(120,102815948390415),(122,133599051866141),(123,8117526775161846710412),(125,74962366992199749779972264),(131,100066027552795),(132,58830046756897),(137,623994323982949516053553217583),(139,6641548528797816602764),(140,76171182126824891492204591),(146,7084387426823729053718),(154,1946296334),(159,76473487328187846583869613),(168,842266599276822666),(169,1058448728514699406),(183,9298240006267967234218),(189,9866182799),(190,1117024664419205176),(195,1103514962163581098),(199,126455515504777),(209,106114953076896),(210,824254950417817615),(211,819734300642770970),(212,32038452888361113923944458),(227,8117405149934361149586),(229,824254950485975175),(233,4362289169),(242,562985691509022752),(243,133603213631627),(244,1094498968627798197),(245,8855301925677031571494),(258,8117432185825172537377),(262,11878653990),(263,1139531664554606765),(264,1842034374364004401),(265,1094477525533655194),(268,76473229051237972233863343),(275,9298239982624977420344),(276,1499200),(278,824251650608840750),(285,15033663521),(286,39881059090166605439738300584648867976),(288,1080969475564880016),(289,842274847224807439),(290,8855301946026721869968),(292,9335142493365686681770),(294,1116998822675251360),(296,757657087291571744494617780242),(297,106114953035791),(313,10804740118),(314,842274297670353043),(315,12886179873),(316,563000535318700064),(332,1121528813870309527),(339,8929282580403937681553),(341,14027415695),(346,9187573055923462873261),(348,15704227869),(361,1058470169729523858),(370,102815746875531),(375,1058470169796780170),(376,75264598406561666725937320),(378,75264598474125007253766312),(381,124802959286379),(406,12027736550504988753992),(420,1094503917571219657),(425,53198934889708114599313542),(426,1058470169796796585),(434,68727195131991),(436,15705284811),(440,1085468127255675049),(441,6241755206),(442,1094475326778867880),(443,9187451429043555442842),(447,14832722058),(448,129207784546474),(453,9335174031210549403860),(459,47834258948118),(465,6510190624),(467,4169342507562312024070),(471,62127104729102),(474,9596829718),(475,132506252378321),(479,8966176092740612628618),(486,517964539514535942),(489,63227757641747),(490,842273747646120104),(498,69520318722563165909467200),(503,14564352151),(505,133605831123122),(507,69519950035413760782499974),(508,63228831522838),(509,11677597766),(510,8892389117548709028049),(536,4427619445341766123592),(539,1121530462734844065),(540,63227757641750),(543,1121520015226896553),(557,62128916791325),(567,139103053611165),(569,75264561580639609889235120),(570,1053968771003842574),(571,102265050628118),(572,133605831188693),(573,1135012669683630113),(580,6510313489),(601,126449743486998),(603,517972787999858726),(605,463924643527843887),(617,1053945129088696492),(618,37783396483989687744757812),(620,76171181937653912711847968),(626,73148867591322213893497014),(627,9298240006267967512748),(634,9150670557827942711496),(651,279807396055062014498382626822),(654,8929305122044191572082),(655,62129319895057),(657,901257829432717505183217172523),(666,1094477526070386822),(670,68727060832288),(685,8486466123397393989648),(689,1089997559567147030),(699,8966135554849025515698),(705,76171219020334487509377181),(707,15032918049),(716,8892389116449197031599),(718,1139545409590984885),(719,134156727894237),(724,37783396461469490047844432),(725,571964872399149121081144975408),(726,9187523502581048852648),(727,1139539910891806893),(751,213856219643910),(753,218254266155014),(754,213308745809960),(755,222652312666118),(756,224851335921670),(757,37783396483986936012668976),(759,2269453),(760,1121528814205935785),(761,4027015210),(763,3187015),(764,116010826260627),(765,102816082608267),(766,1062978718702846090),(767,62128917282848),(768,17531121683048928624328710),(769,8523219982912391184416),(770,1121515066753458342),(772,75264155680200296123195561),(775,56630755123222),(776,1425423),(777,1058448728514674830),(778,1090000867430719627),(779,224306009833544),(782,47832514355250),(783,623997044066228352080598138960),(788,3911169165215450349574),(790,1085494518957662409),(791,6899915550115495207051),(794,9298240006267967471788),(795,58830785011792),(797,8929061901823307538601),(800,1080969473349263407),(809,8486150854382122221633),(827,14362534027),(833,68009751991577410062631048),(837,69823804974938738677637293),(839,63229099958298),(840,1080959577744744497),(847,8929278074049624719386),(877,4746598883509989897574609851596936),(885,1121496924475957398),(892,63228093325338),(894,3959685142),(895,1040455771018903687),(897,1094503917638443206),(900,100617260703894),(902,100615380738099),(903,1117024664621293736),(904,9150666051479267770566),(906,3959685134),(909,139103322087597),(910,508942495779250208),(913,6789226010846232313882),(915,481917598943272974),(917,36574175408367542557081632),(918,1094477525801844870),(919,136355079839911),(920,562985691509096496),(921,76473745663676270960492713),(922,13423141001),(925,1121502421832769696),(926,562985691509096480),(928,1044962122311065775),(929,3154329622),(930,8560307181377647337536),(932,3099395317540793450536),(933,139103322218696),(934,9298240007366338158752),(935,990897481473753121),(936,1040432131049119914),(937,106114617548960),(939,9187573042176412975271),(941,76473708761182573151494313),(942,106114953126063),(943,213310893555784),(944,1139547611231617208),(945,12550815883),(947,1062978718233223343),(948,8117288054694178029595),(949,102816619585650),(951,842273747645841542),(952,1094504467595583658),(955,1139547611231748312),(956,68723839295538),(957,132504104575136),(958,1085473625149341856),(959,1040432130981970062),(960,1121499123901980838),(962,8929278079547182940186),(963,544997684231585830),(968,1121515067424448672),(970,1135039063399211180),(971,824194469091082257),(972,1089973926376145066),(973,6494024117452704669832),(975,76171219020309195453202601),(977,623996742093032377854448730280),(978,102816753819802),(979,98967926169768),(980,76473450479738445022986409),(981,6899915548466227757198),(982,1094477526070509718),(983,563016481593196636),(984,8633913992245169733770),(985,136352327213111),(986,14362787863),(987,129207784136843),(989,129207784038539),(990,1094477526070321287),(991,16980344949),(992,3099395317538511511558),(994,1117027414004408500),(995,9334597490184164933664),(996,59380809031727),(997,1135039063197450352),(998,292766415130460189),(1001,13355319343),(1002,132506722107501),(1003,63227757674522),(1009,563012083009585200),(1010,7084252354570109820987),(1011,1139523417747554461),(1013,136904298930380),(1014,136352328261805),(1015,9298280542513307254996),(1016,9187577558973267247304),(1017,68727060914274),(1018,136903694622889),(1019,8486344547653704138899),(1020,8486326530506415587462),(1021,123709286916241),(1023,73148646198857136064692274),(1024,1139547611231781084),(1025,1843286),(1026,119311374540934),(1029,136905573990569),(1031,1094498968359362743),(1033,563016481593032760),(1035,378343605217148934),(1036,842272097640358027),(1037,1085495065290580110),(1038,563012083009732682),(1040,1121528813870252208),(1041,6174621755),(1042,3210107309380807507974),(1043,7181402141),(1044,7181451306),(1046,8523206506205483950226),(1047,134702725243050),(1048,2147696657),(1049,10470162465),(1050,1080981566031528019),(1051,1099011914909311159),(1053,623993417178057513059625566343),(1054,1085494518957400233),(1055,66526963638304),(1056,8670987639222433071242),(1057,136352328237113),(1058,68725987016736),(1059,1053905541636218930),(1060,9187577559523492823249),(1061,1067482319471329453),(1062,76171292834334579537576138),(1063,48384350666807),(1065,837765199746654355),(1068,8929138465216331677835),(1071,8486331036855090659496),(1072,47832447057946),(1073,75264672225056010184048814),(1074,544997684231815238),(1079,1121523865060974759),(1080,1121523315976634537),(1081,1121529913046130869),(1082,963882484068057287),(1083,8966176093294126874824),(1084,1044962122311319752),(1085,1121530463808970968),(1086,1121523314097250473),(1089,1080992019110232231),(1090,9187451394952519974969),(1092,9298276039463033012434),(1093,76171182126845784897667119),(1094,391858802347540486),(1095,129758144512204),(1096,1139544312227045589),(1097,132503232192657),(1099,68725986951200),(1101,1139544861915750605),(1102,1035943925054292115),(1103,1040432681274704047),(1104,1121528814205984976),(1105,101167352135815),(1106,129207784399018),(1107,3959808022),(1108,842270997323333770),(1109,129758144512209),(1110,586850075887736166076705276042),(1111,47832447057949),(1113,9298244509318241714317),(1116,8389484573),(1117,129207784259722),(1118,1099011914909532372),(1119,56630687957006),(1120,1053937981860438159),(1122,123708011577489),(1125,7584178193),(1126,75264635322574957228515506),(1127,8892344070006086434985),(1128,133603213631642),(1129,9187573055923462873301),(1130,1085495618804547756),(1131,12953321529),(1133,810745250981314593),(1135,3210111812430612021254),(1136,391859352103346194),(1137,1139543212648317132),(1139,563012083009781840),(1140,1139547609688015048),(1141,9187564043226314358984),(1142,8389279773),(1143,12550619187),(1144,12549775387),(1145,8117522254519990460556),(1146,1062978719844114637),(1148,828762948562706601),(1150,1121496924341788841),(1151,1044962122311319761),(1152,563013732679901276),(1153,581901642305997168734142685359),(1154,9335147005214604402909),(1156,1121523315976626377),(1157,8486367065094702358570),(1158,508966136890007569),(1159,1094503917570973871),(1160,76171477315286115515269330),(1161,48384350699527),(1162,1094504467595583690),(1164,74962256293718162515812518),(1165,222108463186019),(1166,134702188298408),(1167,13623754766),(1168,127008761258150),(1169,819750801304248454),(1170,1058442131310518414),(1172,1085495067505270953),(1175,4612231016109069262889),(1176,562985691509030944),(1177,56630755123282),(1179,139103993340109),(1180,129205167038618),(1181,9298244509318174744777),(1182,9150688548583932084384),(1183,1094477526137757862),(1184,114905475416096),(1187,8560329705972183711912),(1188,8929061901822569136274),(1190,136903762043084),(1191,1044962122311344342),(1192,869293695874416782),(1193,139103993299117),(1195,76473745650164369345388712),(1196,139104932823221),(1198,1135044011537080521),(1199,378343605217222662),(1200,842273746773524627),(1201,1121529912375042229),(1202,1013430876934635553),(1203,102816619602074),(1204,1121523865061089449),(1205,9335174031760439386296),(1206,1139547611231748280),(1207,623997044361407791259610415304),(1208,14831730714),(1209,8523238036351483216022),(1210,75264192524140601371189414),(1212,63228831531095),(1214,8965959894120512315530),(1216,1121529911972421813),(1217,53199119357155448965939336),(1218,139104933011692),(1219,11207565354),(1220,1080969473349247018),(1221,391858802280054798),(1225,9335174029561080512725),(1226,9187564044322335940742),(1228,35737349513248),(1229,47832447057934),(1233,75264155684704996470218931),(1234,1121529913046376658),(1236,47832715681824),(1237,9298276040561604960416),(1238,1094477525197996179),(1242,133605831155925),(1243,130306356682952),(1244,76473708765688922161709228),(1245,63227824889878),(1246,63227824889926),(1247,579425459922211553679272960026),(1248,183352873208546570882327801678572723538465261727596570),(1249,1139547609419415733),(1250,63779392643122),(1251,139104530170037),(1253,66498447125093785481150608),(1256,7248633898),(1257,6457139636504540332166),(1258,11677155350),(1261,74962367014719950362837190),(1263,1094503917571096746),(1264,563016478237302816),(1265,1747432393037717551),(1266,27179311110),(1267,123709890822301),(1268,1040428282691068039),(1269,1085494517749383337),(1270,129205167055002),(1271,1094503917571219669),(1272,1085463729074946190),(1276,106114483224721),(1277,133603213394067),(1279,139102986313901),(1280,106115422871725),(1281,8966176092743431536844),(1282,1121529913448865973),(1283,1040428282691272873),(1285,2147721230),(1287,131948375310384),(1288,139102986346675),(1289,8966135548799832473746),(1290,130304208887976),(1292,1040432681274695830),(1293,8966176093294126874833),(1294,8523413684433464967302),(1296,72544183090852945235066894),(1297,1094503917570834570),(1298,522480784532529207),(1299,129206173646957),(1300,1139547061408858291),(1301,1058448728581857422),(1302,127008760782983),(1303,508942495175229454),(1308,563013732679901244),(1309,1053947876390813729),(1312,105560699969583),(1313,123151477047328),(1314,96218407903247),(1316,3154378774),(1318,62128917250080),(1320,48384350765111),(1322,66496823735047507567280266),(1323,5369315375),(1325,9187577560622870315190),(1326,1085496717980573866),(1327,129207784399021),(1329,62128917135374),(1330,56630687907854),(1331,8855473044873370222606),(1332,123158255755297),(1333,102816149790890),(1334,102816149790893),(1335,9335169527060293648564),(1337,123708011454478),(1339,1040455773099180166),(1340,1094503917571063974),(1341,1035945574924869696),(1342,1094503917638443174),(1343,101716571013289),(1344,121510397894802),(1345,6862977020473640075402),(1349,102816082665626),(1352,1085495068646342832),(1354,7181303878),(1355,7181303822),(1356,1094477525533565062),(1357,9298280541963685331113),(1361,435806883542358030672054009992),(1364,1058470169796796554),(1365,869297544567799968),(1366,1085463728604979342),(1367,138553297805468),(1369,1116998822675218605),(1370,623994626140594960057253593254),(1371,123709286932626),(1372,1040455770549117063),(1376,6494042137350181625991),(1378,96768768532615),(1381,132503232192687),(1382,139104060317896),(1383,130304678682797),(1387,134702725259445),(1388,130303873360038),(1389,8633913992795529773222),(1393,139104396075228),(1394,1121528814205984944),(1396,139104597450987),(1397,7181402138),(1399,1121523315976298665),(1400,963886882651439303),(1401,72846451650961772264423600),(1402,1121524415823773900),(1405,517964540521439261),(1406,1085497266058682513),(1409,70428415436174596618125454),(1410,131955691233424),(1412,138554169589835),(1418,96768768655499),(1422,76472675432724834878128272),(1423,128104850071694),(1424,73146875099735434166681735),(1426,1049437680969285774),(1427,128106460790951),(1432,57181517570086),(1433,224308023345251),(1434,14027415690),(1435,1135033558256771143),(1436,101167351849095),(1437,136901614297260),(1440,9150666051479267508390),(1441,9298276032309361516649),(1442,8707921672960638042284),(1443,134702255218834),(1445,1121523862846480534),(1446,1094475876803190950),(1448,9150639029324163661929),(1452,842259452384067718),(1454,12550594707),(1457,139104395952301),(1460,1089950282312196177),(1462,9150675031733708955702),(1464,136902151102633),(1466,544999334170386488),(1467,129205167063215),(1470,133603213631658),(1472,1094477526137757831),(1473,6899911046515666509959),(1478,136903225057464),(1484,9298240006267967250602),(1488,9298280542513306992820),(1489,2535600817008984088945030200721448),(1491,3959685137),(1493,5838921751),(1494,11409768506),(1495,1761376),(1497,1053942373731975182),(1499,4966629423),(1500,47832514355238),(1501,151044402599570505968350543878),(1502,1094503914618151085),(1503,138554573168781),(1505,3221610534),(1506,8855301948225745174700),(1508,4868293345967603203088656224075916),(1509,544971292731113504),(1511,123708011569297),(1513,1099011913835569335),(1517,138548129570848),(1519,8486466160789045043374),(1521,98967926202513),(1522,6863017558368784269427),(1523,74962256293718159898493070),(1524,76473598089726430331855014),(1525,1040455773099180175),(1526,824255500577259655),(1528,9187573052624927580329),(1532,1094498968627724434),(1534,91812912316438),(1535,9187573055923462873297),(1539,213858702778378),(1544,139104933011676),(1545,9335137971074227364009),(1546,53331682918429),(1551,1121502421631434912),(1553,101708516966422),(1554,9003105606937009897652),(1557,76171477315281164491440278),(1558,8966176092743229816966),(1559,129206173704365),(1560,1121528812594897041),(1563,517972787932618802),(1565,91816201084998),(1567,517972787932512298),(1570,3959808032),(1573,3221610538),(1575,869293695404605585),(1578,1094477526070435974),(1579,130304678666394),(1580,96768164479022),(1581,3288653839),(1583,1058458625931321514),(1586,9187573052623585460403),(1587,1058458625931436205),(1588,11677204502),(1590,869297544769151130),(1591,1049439880529387670),(1594,2147663889),(1596,842269349196734606),(1598,1085496717980688557),(1599,824254950418817166),(1600,824254950418858126),(1601,9335174031210079502548),(1602,9335174031209408135340),(1605,35737282363409),(1606,9150404794861318774800),(1609,9335169496821240537242),(1613,12483526683),(1618,10402054158),(1622,1121528813870317752),(1627,8117346603139205382289),(1628,10470252679),(1629,842273747176325274),(1631,12483518599),(1632,139101979648157),(1633,9335174016363987919017),(1634,1139531664017686696),(1639,1062978718367301770),(1642,127008761127081),(1644,63228495978546),(1645,9003105606937009922230),(1647,1121528813870252141),(1650,74962367014719950362878150),(1655,517964540588777505),(1660,1139544862251368629),(1662,1135009369000509454),(1664,102816283852946),(1666,12482633760),(1668,1121502421430018193),(1671,10469777441),(1673,1080990361923018823),(1675,3154378778),(1678,106114483200145),(1681,131947905646624),(1683,116560313606293),(1684,1094503917571096749),(1685,15033565217),(1686,842272098244427930),(1689,132504104444049),(1692,138550948364315),(1693,8633859946850014077069),(1694,10402136086),(1695,9298212957725321977899),(1696,1058470170803527819),(1703,6567603902872358977562),(1706,121503618965536),(1708,1099011915513651410),(1710,1053939631262097546),(1716,508963388580306958),(1717,5369282607),(1721,132504104591520),(1725,94012271190042),(1726,106114483224622),(1730,12482510862),(1731,12483674144),(1736,3154460710),(1737,73450729886136376067539078),(1738,133605495578802),(1750,133605830647955),(1754,9150449852305317871766),(1755,96768432914478),(1758,1058470169796755612),(1760,1135009371148263485),(1761,616566985868164852638690050230),(1763,6174687291),(1769,15033958433),(1777,1121528811319795872),(1786,9664208929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b203ec4cd1875 0x7045be409586ea 0x2e0462a409983ce 0x2d611288f88157) (w 0x46c16f83ff1a4d 0x3460d089d0816f 0x35e13b87b508ed 0x1a7432188cb0d35)) (q (w 0x11a42328af481b7 0x39e07986f881c3 0x40e0ee89850cd9 0x11b42298afb0cb1) (w 0x2eb2082c10313fe 0x7541e7844d01de 0x40c08289ff08a6 0x3402081c47d0cc6))) (q (q (w 0x1e94696410596ba 0x3bc07980ff0cea 0x40c12641158326 0x40e00081590622) (w 0x198c4b883cf0cd9 0xc44187811508fa 0x25c2094c46d092a 0x45409485750792)) (q (w 0xa1413e831108da 0x93208ac495061e 0x454000815b0f22 0x40e24a84910206) (w 0x200c33680e70cb1 0x326a073c46d08a6 0x78208ac0ef1516 0x24e40d985af006e)))) (q (q (q (w 0x45409540378a5a 0x9dc08aca490cb6 0x11b42bb82630f6a 0x4a623e810301ce) (w 0x25f208ac7b50229 0xb2c08a8c9303ce 0x13843bb411584ee 0x11b409484ab022a)) (q (w 0x56c01b874b0922 0xde23e80e70206 0x197c33087cd0cb1 0xdc081811584ee) (w 0xdfc287403788da 0xa7c42f8677035e 0x26142ec82cb0ad6 0x14b401784a90a5a))) (q (q (w 0x11f40ad84950926 0x124415287611086 0xde01b810301ce 0xdc094c2b90cb1) (w 0x4a201bc46d08a6 0x202a094c46d08a6 0x3143d641398b16 0x4f65e9816d07be)) (q (w 0x41468084a90fed 0x124c23685d5005e 0x39c0728491092a 0x2f7a0a5c129006e) (w 0x3940a58bd3027a 0xdc073846508fa 0x29fc2fc40e58252 0x24141ef8505113a))))) (q (q (q (q (w 0x11f445e85750bb2 0xdc09480e708ca 0x2b1419d835a827b 0xa8c0cc81930336) (w 0x1d2c6c38165053a 0x4f42ea802f0952 0x40c13b849501ca 0x1244073847d08da)) (q (w 0xbe24980370252 0x196c09581a51b09 0xbc1318c9b1a0a 0x39c236810304ee) (w 0x9dc23b402f806e 0xbc08187b508da 0x27b432d403788fa 0x4ac52480ef01cb))) (q (q (w 0xbc3da8037027b 0x40c13b847d0252 0x9dc09e402f88da 0x11f43da846d0206) (w 0x164c076874a806f 0x3b6017849315d2 0x57432d8bc903d5 0x6840dc8075011e)) (q (w 0xb743b18cb90546 0xdc12b82df020a 0x124c234846d01da 0xbc0ac8103092a) (w 0x144c4e8869a806f 0x91c4218a29051e 0x3b43d289c281db 0x3bc16f82e10342)))) (q (q (q (w 0x3b613b87b50256 0x29433c88270d89 0x3b412b82df01de 0x40c248845308fa) (w 0xde01b802f08da 0x11f401b859301d5 0xa9408a4037805e 0x96c2ba83df0bf2)) (q (w 0x11b423e80d70b26 0xdc017810308ca 0x1c343da402f81ce 0x4ac08a82d501aa) (w 0x196432f82e904ee 0xde64d847d0cc2 0x2192052c2a50e45 0x10ac35040d7864e))) (q (q (w 0x37406c829f102e 0x10441f480d501be 0x20c6db40e78816 0x28540ee80ed80ee) (w 0x37c0d3410382b6 0x14c446741298256 0x40ee8ab2827b 0x11da0a5c02f0bba)) (q (w 0x418887b50266 0x29ca0a6c03708fa 0x64c32d830f0106 0x52c0ad814d0442) (w 0xdc2c5802f138e 0x2d140b48918829b 0x1fac09c414f8952 0xbc0a685da8273)))))) (q (q (q (q (q (w 0x19b43df8a24829b 0x11f4331814d005e 0xdc000865d0cbe 0x71c060811a806f) (w 0x176c1428287053e 0x274a060c15b198a 0x31fc0608cb7197e 0x1dc041863d0cb6)) (q (w 0x1bf409881330276 0x306000866101fe 0x53601b802f0cba 0x25e40b1c4a30ac1) (w 0x189423183ed07d2 0xd8c2ef85e70c42 0x2142288dc706be 0x36433680ff079e))) (q (q (w 0x12042e3814d01ba 0x11f43318037021a 0x536000824c821b 0x2141b081031315) (w 0x56c4a986690bba 0x8b2081c0ff138e 0x59638a8c4500ee 0x176c102859101a5)) (q (w 0x40c0b2870904ca 0x197400080c101aa 0x4344e3847d0cc6 0x532060c02f006e) (w 0xbc4e381471822 0x196c3e486688207 0x144c148815d15b2 0x30444a987b30bba)))) (q (q (q (w 0x198c0608bab005e 0x43601b810308fa 0x1fc04083731049 0x4c45758345080a) (w 0x3fc04285b30b6a 0x2eac3d986690cde 0xc7c39941658f7e 0x1094255840f09c6)) (q (w 0x5942c5880b184a 0x4e20b2cbab0516 0x4e601788010a56 0x15ec0a787b302f9) (w 0x4e43ad889b0a56 0xbc4e3847d02b6 0x1ea20b3c0370206 0x199a0bfc5251122))) (q (q (w 0x309424f866b01ae 0x5fc3d9817d0af6 0x59409c866f02ce 0x271c086815b0516) (w 0x30401b8103005e 0x29220bec47d0cc6 0x64432d88ff12ca 0x53c6128be902d2)) (q (w 0x5fc0be84a91406 0x56c0b2813902ce 0xbc4e38103021a 0x3045d5828b006e) (w 0x19b2086c47d0cc6 0x1ecc09cc28f049e 0x11f43318bab021a 0x24f42ed414f8182))))) (q (q (q (q (w 0xbc0a78147061e 0xde060828b006e 0x198c5d582a50271 0x198c512866c8273) (w 0x15ec08680c108fa 0x10944dd866c829f 0xdc0a781390b86 0x198c0608bab021a)) (q (w 0x1c5201bc65f08fa 0x35a435586b90276 0x4ec32140c180f6 0x2c7c32d410d8d2a) (w 0x29ec3298d128273 0x31bc2e2414f864e 0xb743cc8035057a 0x198c4e2851c806b))) (q (q (w 0x15ec2e284e309d2 0x22b20b2c2471016 0xaf41358009017a 0xb6c05b814502ca) (w 0x9cc58e40bd9016 0x1fec24e4165805e 0xaf43da8165028a 0xb7c08080d301de)) (q (w 0x11f42ee8035017a 0x56c4058597190a 0x406017803712b2 0x127409981450251) (w 0x64414e8663136e 0x3bc08085c509da 0x177401a80bd05be 0x202c2cb8c8508fa)))) (q (q (q (w 0xbc01b895902b6 0x2f603b8138806b 0x1ed4080c12f1492 0x11f40cd81910f02) (w 0x4ba09cc277006e 0x17140c681658486 0x9dc09c89690f6a 0xdc4ac815b08fa)) (q (w 0x10fa01ac035005e 0x16f42ed41398582 0xe2c2554167805e 0x162c641896d12d6) (w 0x1ed42b1417d88fa 0x138c0c887810cc6 0x19b44bc866682ff 0x109421d817d0cc6))) (q (q (w 0x12ba0c0c16708fa 0x60443c87eb0a56 0x10ec0be817f087a 0x11f401b842502ce) (w 0x4e401a802f0bba 0xd6017895902b6 0xc7c33583af0c79 0x5a450381970992)) (q (w 0xd540a984ad00ee 0x132209cc1b9054e 0x23c59c80230336 0x1444256816d05ca) (w 0x4e403b839f06ba 0x13242564167806e 0x2ce40b588bb0336 0xb94047417d800a))))))) (q (q (q (q (q (q (w 0x4e40b3831f02fa 0x19dc4b94167806e 0x5f623e80370336 0xbc19b831914dd) (w 0x9d4005417f88fa 0x5b4264819b02fa 0x12b4452417d806e 0x56c01a817f02fa)) (q (w 0x1f4c264417d806e 0x1d20bfc543099a 0x1d605180a7028a 0x1d45b48cd90c91) (w 0x9c3848043048e 0xe84002847d003a 0x151403a86408303 0x13242668197033a))) (q (q (w 0x5fc1d083ad0302 0x5ac1b5850f0a26 0x1445d84ad093e 0x196c0b3817d126e) (w 0x92401b815b0272 0x282a0b3c037005e 0x59c335417d826e 0x59c000824882cf)) (q (w 0x1d20b3c037005e 0x5fc00e81970742 0x1c4443c8beb14ee 0x82c625401d88fa) (w 0xe9a0bfc90b00eb 0xf4c5db839d02c2 0x1afc04187450d72 0x7427780750d6a)))) (q (q (q (w 0x11f44c48d9102ba 0x168418c83e30cd6 0x176c289852b0a0a 0x4e432d81bd0bba) (w 0x68401b802f02b6 0x5f200ec03502ce 0x1d635e86810106 0x196c09987b51491)) (q (w 0x59c00e80010346 0x11f401b815b0272 0xc3c0a4823e803b 0xa740bf4139861a) (w 0x19ac6c8815d1682 0x6e428281390cb6 0x176c16e82850342 0x740ab85dd1422))) (q (q (w 0x7601a8037005e 0x114209cc9d10dc1 0x1be41e7832701ce 0x274436286e30dae) (w 0xb7c27b80ef10f2 0x55c50883170342 0x144c29d8285105e 0x12bc2ee85db1372)) (q (w 0xd400e847d006e 0x26fc32d401d805e 0x1f141b8883d01de 0x20bc3cc82e102b6) (w 0xbc2ed84af006e 0x34423e8035003a 0xbc33485dd0a26 0x76017801d15c6))))) (q (q (q (q (w 0x292406f81070259 0x22ba068c0830cc6 0x30c33f869b026e 0x25440c6830c8187) (w 0x1dc041865b0442 0x91c0bd88a881cf 0x63414789510bf6 0x884081830d054a)) (q (w 0x176c2c9815b179e 0x37c0178037003a 0x2312081c47d0cc6 0x29cc18741078466) (w 0x308c18641378326 0x40c2698247026e 0x176c2c9815b01ce 0x37c0178037003a))) (q (q (w 0x233a073c47d0cc6 0x532081c531046a 0x176c2c98035028e 0x36a09bc02f003a) (w 0x16442ee80e70206 0x164c0ad81070002 0x39e017801d0bb6 0x40e32181350ce5)) (q (w 0x4d616e856b1b79 0x4cc000899b0205 0x196c04181350346 0x41c09b80e70432) (w 0x56c23e80010cc6 0xdc00e85db0b26 0x41438440e7805e 0x28bc335410384c6)))) (q (q (q (w 0x6840dc865b0106 0x177407386610a4a 0x2292082c02f006e 0x414083c2dd0ad6) (w 0x7401785db006e 0x4d64c58450820b 0x198c09bc08306c2 0x1a6c156861c8293)) (q (w 0x52633181490dca 0x4a20b0c0df0261 0x1dc3318161021a 0x29ac111818b0402) (w 0x91c23e81490cb6 0x198417080ef05ba 0xbc2ed859302b6 0xd400e80e7020a))) (q (q (w 0x2744327410d806e 0x4e42a383ad02c3 0x24320b3c203044a 0x4f42ee417b875a) (w 0x176c2c9815b0b22 0x58209ec01d005e 0x4f40bdc13902f6 0x19842ee851302ce)) (q (w 0x414269810d0342 0x742ed859302b6 0x59e073802f006e 0x2c6d6849f0185) (w 0x134c0b380691532 0x177428982db00aa 0x176c2c9815b0cc2 0x740738105005e)))))) (q (q (q (q (q (w 0x43423e8663006e 0x6dc034800a8187 0x4cc421871c82cf 0x14ec09c838f1792) (w 0x4f209cc65b0a26 0x176c2c9815b046e 0x230409c802f003a 0x16442ee87fb02ce)) (q (w 0x176c2c9815b0cc2 0xd40738105005e 0x744fd810d0342 0x58201ac0370186) (w 0x89409e40c39916 0x742ed859302b6 0x30c32d817b005e 0x144c08681a1006a))) (q (q (w 0x41401786610bba 0x64c562403581ce 0x26408180ab18aa 0x41401a82630e12) (w 0x742ed859302b6 0x4fa00ec037005e 0xdc00e820f04c6 0x2b3c2ee4035805e)) (q (w 0x26600e802f006e 0x52c0a481370d75 0x198c2728c110cb6 0x254c5b1871b08fa) (w 0x315c077820f048e 0xdc00e802f0bba 0x270401a40998132 0x764077809904c6)))) (q (q (q (w 0x1c6c2ee8c5703ba 0x742ed8953041e 0x151a00ec02f006e 0x23c42b2402f8416) (w 0x90201ac3cf0df2 0x1b1a01bc1db0142 0x82c37486e106ca 0x75c5be409981d2)) (q (w 0xb8412e81a28143 0xe1c41040ab85be 0x128435540c395ca 0x23d447140e78d5a) (w 0x4ec32840e98a4a 0x37d433041038d7a 0x4362bd8900820b 0x4de4f783490639))) (q (q (w 0x13fc61f85150dbd 0x4f66ae86da8273 0x4fe3268c370c9d 0xa84151819b07a9) (w 0x415087ed0293 0x58634883088297 0x23420b3c0071641 0x98c4078bf90192)) (q (w 0x6ac10f81fa82f7 0x1854667417d82e2 0x5fe29487030366 0x6062e7892f1745) (w 0x2f9a0c2c1570489 0x2d020c4ca2d02ea 0x13da0cac4c70336 0xc120cec359033a))))) (q (q (q (q (w 0x117c30b419f9b82 0x13a449485c48347 0x18942c08162834b 0xd8c1b085e7102e) (w 0x69e12d8bf882c7 0x1f8c54b820301d9 0x6e45cc8b768363 0x4ac0588450836f)) (q (w 0x6e441740b181f2 0xf4406c8396837b 0x5060a08c148393 0xd04216827b0e91) (w 0xc142db85b3039e 0x79e2c687fa83ab 0xe6a0f5c0ff0261 0x1dc433641f5888e))) (q (q (w 0x3044070877683f3 0x85c09d893081c3 0xbac442873c840f 0x86625087f2841f) (w 0x1d7a110ca790cd9 0x199a116c45508ae 0x13542d44231917e 0x16cc2438485085a)) (q (w 0x307a11ac57d1026 0x198211bcd091a3a 0x190a11cc58714d2 0xac005423f80f6) (w 0x90e2bc866c8483 0x9161e4849f0abe 0x13ca124c4a91731 0xf24206424d8952)))) (q (q (q (w 0x95654b86e4849f 0x19b212cc9ad0cd9 0x2b417a425d801e 0x114c086859e84c7) (w 0x6840d883a1093a 0x14543f989d1093e 0x3342f7805e821b 0xf2c0e8803b0126)) (q (w 0x44408785d304f2 0xbe423088ed060e 0x3cc09580d91416 0xec1af844e8077) (w 0x1b9c01dc46101e6 0x19c202fc67f0d8a 0x17c32c801d1172 0x7413b800f0cc2))) (q (q (w 0x1e9c15b8b4c80bf 0x18240b9877f03fe 0x3c03b80830cb6 0x3c01d86628127) (w 0x196401dc66104ee 0x3bc0728c9a819b 0x19cc06f812b1492 0x198c02f82770076)) (q (w 0x22bc351403b801e 0x7413b803b0d0e 0x326a01dc00f0cc6 0x39601d80ef11a2) (w 0xec02f81b916f9 0x43c29a8d92821f 0x43e01d88d11972 0x1acc052c0a50609)))))))) (q (q (q (q (q (q (q (w 0x9dc066810f1b82 0x39401d801d0cc2 0x56c12d86fe8077 0x1a2c6168beb163e) (w 0x345c32d81730e82 0x3c13b817b1936 0x33602f803b0952 0x62418d854d111d)) (q (w 0x284c53e8c6507be 0x1c55c817517f2 0x7f2072c4a9001e 0x1eec388888f0a9a) (w 0x2c18c831b0376 0x3ec140825f117a 0x30b459381690952 0x6bc0b740fb801e))) (q (q (w 0x3ec52d84db123a 0x3c61681690952 0x166450a816e821f 0xc6444788bd0502) (w 0x12a40878877062e 0x43e0078c2d02d2 0x21dc54883170c69 0x446254801d001e)) (q (w 0x5be2548ce50c69 0x2c9c0b783fd15e5 0xefc0f982f10222 0xfcc5fc80091446) (w 0x3946168169021e 0x3c64d8d170cb6 0x2352072c4a9003a 0x12a400781e918fa)))) (q (q (q (w 0x196c00780d0821f 0xec06680e5121e 0x34aa007c27700be 0x12040998d0f046e) (w 0x19c0f387f08077 0x11ea02fc3b9077a 0x345c0178a3b0a2a 0x198c64d80750f0a)) (q (w 0x193c45c863e805f 0x196c40d861f00f6 0x11d403b808302b6 0x742a083a108fa) (w 0x7f40eb812080cf 0x22ac03c407582b6 0x3361d0847d095a 0x3c40ae828d047d))) (q (q (w 0x15e4509824708ea 0x3461d0847d11fe 0x11d2072cbb9047d 0x11f403b82ab0036) (w 0xf3c2b040f18742 0xb0a0c4c66d0223 0x202c0ad849b13f2 0x24c39341b1892e)) (q (w 0x196c2a486e10d5e 0x32fc03189d30406 0x2ec08e804f0216 0x1fc424d84930742) (w 0x16fc26683bd0772 0x4007806b092e 0x2f4c1fa81208377 0x4007806b0376))))) (q (q (q (q (w 0x1634405815b0362 0x1fec24b849b0926 0x1fc412483528363 0x1402c858d1016) (w 0x2cd4155804d063a 0xee41d981b100be 0x125c24d801d077a 0x6c63bd82c280bf)) (q (w 0x78408e81b50215 0x1942fe41b58176 0x3c5de81b503ae 0x154429481b10002) (w 0x17c24d8493160a 0x125c405815b0b7e 0x22f41db824c8363 0x16fc40583510362))) (q (q (w 0x196a0d8c49708fa 0x30bc10d835d14ae 0x126c1d0800f0622 0x2cd402b811c836b) (w 0x126c2498c2f03b6 0x15c032811c8377 0x77c2874057966a 0x6d402b88f303ae)) (q (w 0x41a02bc49b0926 0x163402b40658366 0x1cc00480d280af 0x41e47983891396) (w 0x15c0ad8791001e 0x126c24981b10b1a 0x41a02bc05f092e 0x6c600784930936)))) (q (q (q (w 0x56c3c8880b0b1a 0x6d602f84970936 0x12ac5ff8b0511e5 0x3c161817b0142) (w 0x17c24d849308fa 0x2860da815500ae 0x125c068856b0b7d 0x13342a487ca81a3)) (q (w 0x76c55b88f301a2 0xc4458282670406 0x284000877b0196 0x124c1d0801d036a) (w 0x15c02f82a50936 0x32e0ed88f28143 0x29246be40d18622 0x126c24980d11066))) (q (q (w 0x6d6000847d0f6a 0x163446984ab19b5 0x17c00081b5160a 0x19a20dac0a100ae) (w 0x24c54b41df8c6e 0x3fc0e940938c9a 0x77c049865f0cc2 0x5540da82c30cd2)) (q (w 0x198c02b805f0742 0x41a02bc47d0142 0x1e44405800f0b1a 0x124c02f805702b6) (w 0x2a5a02bc4970936 0x1a2c334865b0106 0x17e23e83a11156 0x6bc049c8f3044d)))))) (q (q (q (q (q (w 0x56c02f84af18be 0xf0c1c3837d0712 0x66c1db87f10586 0x126c24987ef0b46) (w 0x744ae82a5092e 0x33c085405f80ae 0x1d40d681d7023a 0x11d4041865b1606)) (q (w 0x124c1d0847d01e2 0x19c2a881550936 0x21242a884ad08e6 0x15c24b85bf10f6) (w 0x2860aa805f160a 0x3c423a881b0c21 0x12b40aa847d0742 0x14a445540cf80ae))) (q (q (w 0x33e02b84ad019e 0x33c47f849f0311 0x15c050857b0b76 0x17c582847d0cc6) (w 0x740cf86608143 0x202c1ff89cb1066 0x17c18d80a102b6 0xa9424b849b0926)) (q (w 0x141465282e280bf 0x2c42c8d408143 0x2846e183350056 0x11f43da808d04d6) (w 0x1da413b402b8be2 0x24039812f0262 0x22c32d80830056 0xc6c5828ab51536)))) (q (q (q (w 0x25a43f783ff0f6a 0x6340c981991016 0x124c23e81550336 0x15c4ae849b092e) (w 0x12ba015c05f003a 0x1fe44ca88ff02fe 0x2d7419b82df12c2 0x257423e800704c2)) (q (w 0x12ba039c3b1003a 0x22e4758ae50a52 0x22c2568c7d00f1 0xf0c1c4809280f3) (w 0x257424d8493160a 0xffc52a408b803a 0xb8416e85bf00a2 0xedc3d381db0aa2))) (q (q (w 0x196c045807300f2 0x126c24983a108fa 0x1ce00e895d092e 0x27c40fd862f0111) (w 0x1e60d5817d043e 0x5cc3bf84af17d5 0xf0c4b7837d18ce 0x11f40d58079160a)) (q (w 0x1cc00e895d092e 0x17c01582c302b6 0x2922015c057054a 0x196c58280d11066) (w 0x126c249821b045e 0xc4423e80010f6a 0x1e440ad802b0936 0xae24d84970056))))) (q (q (q (q (w 0x17e59a82ab00c5 0x125c24d8791189d 0x2fb44e940638056 0x75c16e802e80e7) (w 0x1cd414a809f1306 0x196c1de83a108fa 0xbe00e849b00e6 0x6415182db197d)) (q (w 0x260c08e81e106a6 0x55424d849300d6 0x126c039802f044e 0xecc00e8539054a) (w 0x74113402f877a 0x1cc0d5811480e7 0x2c37f87f080e7 0x48402782db07fe))) (q (q (w 0x1cc47980bb023a 0xbc04b804703c2 0xa9424b849b0926 0x14e425781550586) (w 0xac03183bd0766 0xbe02b801d12ba 0xffc2df84cd141d 0x124c1d088f30242)) (q (w 0x874113849b092e 0xa940178203013a 0x18c01583bd003a 0x196c46d84d8805f) (w 0xef400e821d0376 0xa94113404782aa 0x159c2a18834809f 0x78416e8513048e)))) (q (q (q (w 0x42c2df81b3099a 0x474090804107fe 0x11f4027806b0176 0x19b424983a1003a) (w 0x6c3fd849f077a 0x15c031804700be 0x554017849b054a 0x1d42020c02b092e)) (q (w 0x6c2568041035e 0xb0c017804700be 0x15c152849b02aa 0xfea017c0630056) (w 0x132418f833713d2 0x3162020c47d095a 0x21c423a80770106 0x6340c980410c6a))) (q (q (w 0xecc017815b0336 0x15c4ae802b077a 0x125c1d0801d08fa 0x7408c865a8057) (w 0x1b841b286ec805f 0x1a8c1b2869a8083 0x2ae453b815d0522 0xbc02085490406)) (q (w 0x1ed4331866d095e 0x902017c01d08fa 0x18404b809b0192 0x48408d84bf097a) (w 0x124c00785730aea 0xb7c23b40478936 0xf84064811b0e9e 0x1fc402387fb0802))))))) (q (q (q (q (q (q (w 0xafc24d8493077a 0x1ed4046828304fa 0x16fc1a8847d056e 0x11e24b802b050a) (w 0x196c25f83b503fd 0x3c01784d909ce 0x1fc41c481211066 0xe8400e81850786)) (q (w 0x564152849b0926 0xadc3da8283057e 0x16fc1a884cd08fa 0x11c24b802b050a) (w 0x1c1fb865a809f 0x100400783e1019a 0x21241db85511396 0x11c02783b110f6))) (q (q (w 0xa1414182b70b7e 0xac0ab8159057e 0x126c24b849308fa 0x20c03a865a8057) (w 0x11d424d849300ee 0x16341ff847300ce 0xe8423e83b70b36 0x152c65683bd0b86)) (q (w 0x125c2e2855109d2 0x34c0e340478056 0x264417801a809f 0xe6c0f781a106ba) (w 0x20c00e847d03e2 0x44c28988aa80af 0x196c02b86bd0a86 0x6444418173097e)))) (q (q (q (w 0xe8400e878102ba 0x17142668b8d0b86 0x15e02384970056 0x1aec24f8a5f09cd) (w 0x1b0c1e783650ac2 0xac2e1857b003a 0x198c3368047092e 0x218434f405f88fa)) (q (w 0xb7c01780ef0602 0x13340c88883123a 0x11d2017c47d0cc6 0x11f40ff807717d6) (w 0x61c0d5802e80c7 0x144c32d88ab00c6 0x15242a182030416 0x13345c685c30742))) (q (q (w 0x11c24b802b0b8a 0x11c335805f00ae 0xbc24f8110805f 0x170c2bd847d0cc6) (w 0xbe33684970056 0x196c3358a410a91 0x92c0d44057899a 0xb5c16a87d7008a)) (q (w 0x19c417588e701fe 0x15c0f1866d0cbe 0x198410a854303a2 0xac2e284cd0a92) (w 0x7433583a1092e 0x11c23e802f0cc6 0xbe015849b061e 0x116015849b061d))))) (q (q (q (q (w 0x23cc038806b0785 0x2e3424d849302b6 0x170c2c6858f008e 0x11400784970056) (w 0x35ac05e4057805e 0xe8423e814f073a 0x15c2718045099a 0x11c24b802b0b8a)) (q (w 0xba022c47d0cc6 0x125c01585c303ce 0x316c098402b808a 0x19145dc873101fe) (w 0x37c09d8c8d0cae 0xbe23e8663003a 0x1942022c73d0c89 0x1abc0818047974e))) (q (q (w 0x31d437e864480af 0x17e12d829f01aa 0x1a4a022cc8d0089 0x11403d82071336) (w 0x11633181291a72 0xa0c09083891395 0x11f402f804480c7 0x11602b8661003a)) (q (w 0x4340608a1b0d75 0x125c00e86c30c8e 0x17e23e86630936 0x15c03180451bea) (w 0x6c40ab83b70e1e 0x3c015849b0926 0x12a43f186ac808b 0x20c438a80c11a72)))) (q (q (q (w 0x4ec331821700f6 0x7423e83a100ae 0x17e02f86bc80cf 0x193c25480d70c99) (w 0x19543288657021a 0x1c3c24f805f00ce 0x5542d283b7117a 0x126c24b804502b2)) (q (w 0x7423e86630056 0x92c22e8180808b 0xbac07f85650df2 0x194432b86450afa) (w 0x17e1e786550c8e 0x1c5418485ab0d61 0xac1d082170182 0x4ec03d847d0cc6))) (q (q (w 0x11f4331805f00ae 0x19b4330801d0056 0x11da022c045076e 0x11202bc7b51066) (w 0x15a02fc49b061e 0x56402f805780c6 0x126c02280010926 0x1324333406388fa)) (q (w 0xac163819b031a 0x104418f83270002 0x11f402280630cc6 0x147c254803880c7) (w 0x1a74321823f1766 0x8fc0f5406781be 0x15d4123828f0d26 0xe8403380630792)))))) (q (q (q (q (q (w 0x22f41db80010cc6 0x126c01580451356 0xc3c152847d003a 0x15a031c49b008a) (w 0x10e202bc00102b2 0x1ed4033c4c9063e 0x11f4000819b031a 0x3940f5869280e3)) (q (w 0x57403340738522 0x19e23e866300e6 0x1a8c1e78b6d0ac1 0x1c4387806701be) (w 0x127c256805f054a 0x18c33683b70cc6 0xac23e80450002 0x8fc5d9405f803a))) (q (q (w 0x94c23a406781be 0x15c039815d032a 0x22ac0338493054a 0x126c1db874d00be) (w 0x114000801d0056 0x15e23e83a10cc6 0x23fc5a1836516a1 0xc4c1018549099a)) (q (w 0x17c455804100ae 0xac23e86630742 0x126c02283b70e9a 0x116031866d003a) (w 0x195c69c81d30d85 0xe6c06e88de80af 0x3fc09881c9073a 0xf8c31e866300f6)))) (q (q (q (w 0x17e23e83a1008a 0xe741cd8015025d 0x1914352807b0276 0x198c1d0800100be) (w 0x5602283e308fa 0x17e07f81c9102d 0x1a4c06f895f0261 0xe6c190832900be)) (q (w 0x11f4331807b073a 0x5402283e30742 0x196c6b9864680bf 0x37c4d488a7005e) (w 0x5402f86450c86 0x11f43318045160a 0x42200ac02b0936 0x193c5e589d10b96))) (q (q (w 0x80430983030342 0xab4072815d18b6 0x190c32b847d0cc6 0x74041865b00ee) (w 0xd94086866c805f 0x11f4331849b092e 0x28ac555875c808b 0x1944022864f0372)) (q (w 0x196c01786471ae6 0x126c1d080770106 0x195c0158655002a 0x109c206402f803a) (w 0xca422480f9102e 0xe6c022c1310642 0x19541d0802f073a 0x198c32180df0056))))) (q (q (q (q (w 0x237c1cd402f88fa 0x3741db83e3073a 0xeda02fc3a101b2 0x4c407c881707c6) (w 0xe6c02f83290642 0x112420883a10cc6 0x1ec02f81310736 0xe8423e8663005e)) (q (w 0x74694816e80bf 0x5640d9879880c7 0x127c477856680e3 0x74336807109ce) (w 0x109c40b4071802a 0x103403880630dba 0x4c4077844901f2 0xc7c02f88bf06ba))) (q (q (w 0x1ec1ce83290642 0x198c1d0802b005e 0xbc03d839b08fa 0x18c33640718742) (w 0xc84204835d02c6 0x1a8c1ce839b063e 0x36406f80dd0072 0x1ec45f805f00e2)) (q (w 0x11f4331802b005e 0x11201cc01d0742 0x9541ce839b00ce 0x11f433183a10072) (w 0xbe017807b0056 0xbc1148df5025d 0x240c257403980f6 0x1eb40a587410992)))) (q (q (q (w 0x5cc00a802b08fa 0x35401c4015805e 0x1ec1d08231002a 0x37d43cb865b0cc6) (w 0x18f423e802f0452 0x179c4f281c8802b 0x6844e884a70c4a 0xbe03f808101da)) (q (w 0xd74455884b09cd 0x7423e839b08ea 0xe600a83bd0742 0x139c36c86370dc1) (w 0xbc101821d0a8e 0xe4041865b0742 0xbe00e8015077a 0x18dc36f810d0db1))) (q (q (w 0x126c24b83a1003a 0x1b82022c015077a 0x144c017405f96a2 0x11402f802f9156) (w 0xac23e84cd11fe 0x18e2ae8015077a 0x12e2017c55d005d 0x1b5c2a4832718b6)) (q (w 0x11401784750dc2 0x541de83a108fa 0x24641fd402f80c6 0x13dc3888191063e) (w 0xe8423e802f11fe 0x541de83b90056 0x6c076891e805f 0x5640aa81d903ba))))))))) (q (q (q (q (q (q (q (q (w 0xe8400e88ab09ce 0x1b9a031c015077a 0x21416b878505d6 0x7f407381a101fe) (w 0x196c5f18c790ea6 0xe40788083079e 0x5640aa870f11fe 0x18c015849b08fa)) (q (w 0x541de802f0cda 0x2cc436b4067803a 0xd8409c407180be 0x1c462d854880e7) (w 0xe8401c807300be 0x19b403180410056 0x17e00e8015077a 0x1e6c55189191a75))) (q (q (w 0xcdc0118197013e 0x1c4427b819d0e5e 0x11f40d0805f11fe 0xee41de802b0936) (w 0xe72038c063002a 0x13dc18f819701da 0xe8423e88ff0e22 0x541de83b90056)) (q (w 0x152427d8b5080e7 0x17c07682030a8e 0x19c03880730072 0xbc33680630082) (w 0xef401583a1003a 0xbe23e8663002a 0xe61e7857d0ac1 0x11436e86df0cda)))) (q (q (q (w 0x3b4111870f11fe 0x20a404181a10cb6 0xe8423e8637152e 0xbc00a83bd0056) (w 0x18c334801d1006 0x117c28d85cc805f 0x209403f839a8083 0x1161948321111a)) (q (w 0x17e07e836308a1 0x172031c0f90391 0xdec2a380f3039e 0x117c28d844f0ba6) (w 0x17a42f186170bda 0x18c40b839b00fe 0xe433684a90db2 0xca41908327093e))) (q (q (w 0x17a40d1844a80bb 0xf3c031805f102e 0x17436e84a90cda 0x17619383210652) (w 0xb5c1758bcf0d81 0xac00a86b101fe 0x1c61f286bc80cf 0x1ce35788650d55)) (q (w 0xef41758bcf00e1 0x17cc017849f002a 0xe433684a900e6 0x6843b3849f00ce) (w 0x196c49287950a1e 0xd741ce80771ad6 0x1fec1f1805d0732 0x5404883bd005e))))) (q (q (q (q (w 0xae00e83a10056 0x19c202ec8e10735 0x11f4331801d0056 0x125c08686688057) (w 0xbc01584af0936 0x18c28c87c080cf 0xc8419484fd0736 0x19c3708a9506c2)) (q (w 0x1fec1f1849f1006 0xe8400a83bd005e 0x1fc28b40678056 0xca454b806309fa) (w 0x1b9c5848a950642 0xac03386cb0dda 0xbc3fd83e3093e 0x11f41d08015077a))) (q (q (w 0x16546ac4015803a 0xa1467c402b9222 0x19e254806e805f 0x19b2038c25b0cd9) (w 0x163c336407384be 0x1e62b8866c80eb 0x19b203dc5750cd9 0x1cb433640858952)) (q (w 0x22e2ae84ae8113 0x19b2046c56b0cd9 0xf6c336409187b2 0x25e1ee866c8127) (w 0x19b204dc56d0cd9 0x994336409d8b1a 0x2863ab866c813f 0x1fba05dc55d0959)))) (q (q (q (w 0x222433640bd8aba 0x3363d6866c8183 0x19b2067c9110cd9 0x1c0c33640d191a6) (w 0x35e23c866c81a7 0x19b2072c3f30cd9 0x22f433640e7922a 0x3c64b1866c81db)) (q (w 0x19b2083c9db0cd9 0x15744a44109936a 0x43652d866c8217 0x19b2088c84d0cd9) (w 0x21dc336411393f6 0x46641b866c822b 0x19b208ecb7d0cd9 0x2f4c3364121927e))) (q (q (w 0x4e64c0866c8253 0x19b20a5ca130cd9 0x2fe4336414f90e6 0x5fe4ef866c82c7) (w 0x19b20c0cc2b0cd9 0x36b4336418597e2 0x62654c866c830f 0x19b20cecc550cd9)) (q (w 0x3d4336419f8426 0x68e632866c81eb 0x19b20d6c55d0c75 0x243c33641af85e2) (w 0x6d6502866c8363 0x1ffa075c0eb0cd9 0x167c33641bb8aba 0x73e2ae8ba08393)))))) (q (q (q (q (q (w 0x19b20e8c2b50cd9 0x269433641db8f7a 0x77e1df866c83bb 0x19b2037c06f0cd9) (w 0x157404c40ab8156 0x69e0d3866c8133 0x59a09bc1370cd9 0x5ec33641678aba)) (q (w 0x7866ca866c82f7 0x19b2070c0e10cd9 0x3ec33641e784c6 0x5be0b7866c81f7) (w 0x19b2087c10f0cd9 0x194336400f801e 0xae015866c80cb 0xa72033c0670cd9))) (q (q (w 0x5640ab8285123a 0x7ae6fa830883d3 0x1e7a0fdc0831441 0x14c42ce41fd82aa) (w 0x255a103c5dd0bb6 0x204098421382ae 0x3260648ab68263 0x251a10ac24700f5)) (q (w 0x50c05541b7836e 0x2fe05f82428287 0x12d210ac57b0429 0x22a10dc343064a) (w 0x64c66a8a070372 0xc6427080bc8373 0x37043f286c2817b 0x87c6e086a4843f)))) (q (q (q (w 0x13f40e68600843f 0x5860b08660839b 0xe720fec1fd0f45 0x2e0c3c0405d80ba) (w 0x4ba117c159056e 0x2e2118c309148a 0x19413440b9845e 0x2102117c281123a)) (q (w 0xc6c083836b021e 0x58c11780ed0632 0x34c0c8808504ba 0x1c110817502ee) (w 0x8bc0b14107800a 0x214083810d08fa 0x5dc00380d30322 0x68c07d41078442))) (q (q (w 0x3ee042814b02c6 0x19c0728af302dd 0x22ec0ad81f300e6 0x6c407d800903be) (w 0x287412e8015003a 0x8840698191010a 0x2fc08f4067820e 0x2c029809f030e)) (q (w 0x5ec420836b06fe 0x2a0407b40bf84ba 0x2d1c08f40f7956e 0x279c27085a481f7) (w 0x3dc03c80fb01ae 0x1edc0d3801b009a 0x7400780bf0012 0x34c0c8808504ba))))) (q (q (q (q (w 0x19c0b98001020e 0x14b4067401b8442 0x5b414a891d00b6 0xe0418e892103f2) (w 0x79c0db404d810a 0x52c00e80cf10e2 0x240b183df009a 0xd2c197836b01da)) (q (w 0x4dc0bf831d068e 0x13600d80850702 0x4169811f001d 0x68c1fa8119177e) (w 0x77404e80e10126 0xe0409b81f901a2 0x21402680d701ca 0x55427b811480b7))) (q (q (w 0x24443a40678a7e 0xc6400d838102fe 0xcda048c085009a 0x7e452e883b04ba) (w 0x13418c801b0702 0x16c048802b010a 0xac12e80668057 0x13418c838103f2)) (q (w 0xae00e805b010a 0x452026c41515e1 0x1e4067847d0b72 0x7400d8085009a) (w 0x16ec1508268809b 0x90c0038029004e 0x2bc419b811500ca 0x21c423e815b01da)))) (q (q (q (w 0x13400d808500de 0xccc04b800a804f 0xc5c01380cf15e2 0x7400d8085111e) (w 0x2e01580e700b2 0x214005831b111d 0x43c0ff88408017 0x1451680290a9a)) (q (w 0x6c12e8337022a 0x7418d81110632 0x214015800b0a0e 0x33c12e8af0809b) (w 0x13400e801b004e 0x58c0bd8852804f 0x62c0f9891d128e 0xcbc0888a9101da))) (q (q (w 0x21418b89210696 0x764283801d0036 0x9c026802b0016 0x7040bd89228017) (w 0x2014438401b838a 0x45a013ca1d02f2 0x400780fb092a 0xa04060882d004e)) (q (w 0x154025816307be 0xae07680050012 0x12e0bd81730389 0xe44026c9e7001d) (w 0x13842dd831d18da 0x5540ec81d7128e 0x12c00a80ed0382 0x5a40cf40558016))))))) (q (q (q (q (q (q (w 0x3040a582db00aa 0x12c1b6816307be 0x44a02ac00b0056 0xc340074059830e) (w 0x21e41c885bb13ce 0x104202dc015063a 0x36a032c3c90f6a 0x90c12387b5051e)) (q (w 0xd3415280a300ca 0x138426285c5063e 0x1694450805b087a 0x70c0ac81d903ae) (w 0x6c0f981f700b2 0x540258055000e 0x198c005802b06da 0x13842d6401b81da))) (q (q (w 0x210a015c09f063a 0xa94262830f09c2 0x37c2088bb9063e 0x21e2025c9e70cba) (w 0x2abc18789ab0b76 0x72424a825d001e 0xdc05381fa80ab 0x218c0d784c5069a)) (q (w 0x5b40c0865b011e 0x24ec025800102e6 0x6c12c805513ce 0x1c0048a7702ba) (w 0xf7c04d80c50192 0x125400a80d70792 0x2c0e4825d0cc6 0x1d4c235802a8013)))) (q (q (q (w 0x27c53b802700aa 0x56c24a825d000e 0x21c40e482430502 0x124406b80090182) (w 0x75c490805a804f 0xb8462b801b0f4e 0x32e200dc15b04ba 0xae4908a7713ce)) (q (w 0x279c2dd830f001d 0x72424a825d10f2 0x13140148088806f 0xdc55784e11032) (w 0x724140825d0056 0x52c00d849110e2 0x724121828106d2 0x24060849110e2))) (q (q (w 0x6e013800b01ae 0x6c00089a30099 0x124400482430182 0x3f4096400981ae) (w 0x97423f401b80fe 0x198c3478668804f 0xae10e8ac08053 0xc2201bc1d30c99)) (q (w 0x2ca025c2170276 0x266c1498bb9007a 0xeb42ad403d90c2 0x205c02e84c914ce) (w 0xf2c18f83290642 0x20c206840f07a2 0x62c0cb865b0f6a 0xc4c119873b084a))))) (q (q (q (q (w 0x41608de30f22 0x13612e86630266 0x10ec3f5806d11e5 0x55c3fa80558922) (w 0x15202cc1050266 0x184047405582ae 0xd6c05380a90046 0x11ac4f3803109da)) (q (w 0x154405849d013a 0x41402c800f002a 0x374c0268133001e 0x1ed42594055809a) (w 0x1a4402887d11fa 0x198c21281050446 0x16602a804d04ba 0x61457781890091))) (q (q (w 0xc4276835b0676 0x41423589e700d2 0x54007849d0fea 0x2740ab813304ba) (w 0x21bc0ff40319016 0x1640188dd28093 0x1ed2018c04d00aa 0x404026c0d50542)) (q (w 0x9740aa80a10b8a 0x1c74118868c80ab 0x104453d8d13064e 0xa3c12382430792) (w 0xaf40c687b50cba 0x16612e84ab054a 0x1b7c1ca80410089 0x4bc206840f0db2)))) (q (q (q (w 0x5ec02740418c1e 0x3543da8709013e 0x116007815704ba 0x1244076857b0082) (w 0x15421281090932 0xc4255866300b2 0x19aa020c25d003a 0x19a41b08671103a)) (q (w 0x5b44ba84c8809f 0x13a02cc4e3057a 0x2a6c02a894f093e 0x13e12e84e3003a) (w 0x29240b28adb0cb5 0x1643da804f031a 0xc40aa81570082 0x13e00e8a9b04ba))) (q (q (w 0x1ed424c81010b89 0x13c00082c10626 0x196a027c25d0062 0x8cc39d860f1116) (w 0x13400e80410cc6 0x1264212825d0316 0x13c0c981970b8a 0xc7c427865c8083)) (q (w 0x10402c84c90cc6 0x1714212818b04ba 0x1060278193032e 0x378c45988f3001d) (w 0x1264248843b0082 0x13c0c981970b8a 0x10600a801d02ae 0x4ac07780b70cbd)))))) (q (q (q (q (q (w 0x103c53d8b371262 0x12642488663003a 0x1342e285c1084a 0x80c0c58193032e) (w 0x2c12e803102ae 0x582027c00f0082 0xcec01181ff014e 0xa940c6819906b6)) (q (w 0x12744f384ed0b8a 0x1aaa02ac015034a 0x1bf4307807702a6 0x1094524865b025e) (w 0x234022405580aa 0x2842e084910876 0x1bac15e804d0322 0x55402a80d50f6a))) (q (q (w 0x104005804f001e 0x132020c25d0062 0x9743da82bd0142 0x594322404582aa) (w 0x17140c686fd18ea 0x12640a280450202 0xc400781570082 0x31a2020c25d0cc6)) (q (w 0x10400087b516e2 0x9c018c03104ba 0x1160748ae28083 0x13e00d8c070459) (w 0x120c116833f1529 0x25a40c8878080ab 0x148c4144059857a 0x854147405b86c2)))) (q (q (q (w 0x564065405d8b6a 0x1960bb810a80c3 0x20a2033c395081d 0x1ac2037c361039a) (w 0x1e618182eb0bd6 0x3612023c0470d5d 0x45a03fc077020a 0x2260358085828a)) (q (w 0x12c322407f80fe 0xc1467e804705d6 0x195c3bc8644808f 0x2360238103075a) (w 0xa8c13e8cbf00fd 0x84085800f1672 0x1fe0008007003e 0x40c45f804b0c99))) (q (q (w 0x31c3318047011a 0x1e469f4047820a 0x19bc33381ed099e 0xdac28786610416) (w 0x6fc08b806d177e 0x11c03481450cb6 0xc426485590cd6 0x1fc0ad81930336)) (q (w 0xa94123827d001e 0x7c59c82a30216 0x403b80210046 0x7400a8007000a) (w 0x19c2011c47d197e 0x12e32f80478ef2 0x199c26785eb0ce1 0x196a034c3030cde))))) (q (q (q (q (w 0x1a4101820b17da 0xa94000866b0cc2 0x12a034c01d0046 0x1a44518247003a) (w 0x35410089d48097 0x57416c82a10342 0x1af4360878701fe 0x12c53d86a50d72)) (q (w 0x403488a3048e 0x196a025c02308fa 0x1ec416c87791a7e 0x194151800b048e) (w 0x5dc0118007000a 0x802032c01d01fe 0x19c432d82eb1af6 0x7403280d50e86))) (q (q (w 0x1a607f81770046 0x12e32f82290096 0x1a632f80690451 0x29c2668b31006d) (w 0x5740c7820d0ab2 0xde09981e3002a 0x19c4036c2470ef1 0x229c06a80798546)) (q (w 0x12c07f8d17006e 0x1a423e86630046 0xde0008661003a 0x414063893100ad) (w 0x5c40ff8aad0406 0x7400080370cb6 0x179201bc04b0046 0xc1c18482f70566)))) (q (q (q (w 0xdc32f404b93c2 0x8240f28644806f 0x514338808303de 0x19c202bc01d0266) (w 0x80c0f7406983ca 0x1a40828083014e 0x15c01180150002 0x1a202bc01d02ba)) (q (w 0x74000865f04ee 0x197c0c7805680d3 0x197c03c865b00d2 0x2541514057803a) (w 0x5c45418c8102ce 0x19432f4079800a 0x15e011807900ae 0x71c3a7821f0249))) (q (q (w 0x10dc451849104fe 0x40f482b70c0a 0xdc65f801d000e 0x56c0d6803080cb) (w 0x2a0c562820300ca 0x35401b8023000a 0xaf45f24023804a 0x19601b815b0062)) (q (w 0x228c248827f0235 0x7a415b8605086e 0x1bf201bc037197e 0xdc0328089020a) (w 0x8c32d80690cbe 0x402b80d5004a 0x222011ccbf000e 0x198201bc159000e)))))))) (q (q (q (q (q (w 0x18a2011c0010046 0x18c02f856706ca 0x9442b34057879e 0x189c30584a30ac2) (w 0x18c02f85e90bce 0xa2c02fc3cf06ca 0x12c401182cd001a 0x11f4331801d0ce2)) (q (w 0x12740998308801b 0x7a403d80eb07de 0x5456287ab0406 0x3340ed876b0452) (w 0x11f40bb8121054a 0x7aa032c00d0046 0x4f43f688210d22 0xa9403281c11aba))) (q (q (w 0x76c005811d0032 0x8a400680cd0242 0x54002800102ee 0xfe4331400d8046) (w 0x12ac0bd80658cce 0x19606a806480d3 0x7a418c8ab700f5 0x2f140c987a709ea)) (q (w 0x4ba03cc0150002 0x1e43418083020a 0x4740d985050172 0x4843b5817b001e) (w 0x9400f806900ca 0x1c00080d50032 0x78c011847d002a 0x6846c84019801a)))) (q (q (q (w 0x8c066811d02ba 0x8411e40258032 0x196000818f02d6 0x6640548145044d) (w 0xa8c1528bc507aa 0x13d44c480650542 0x4447831700a6 0x78c0118015003a)) (q (w 0x2ec45d81a10032 0x14e002800d004a 0x89c4c48bbf0109 0xf5416d80430ab2) (w 0xa8c0a482a504ae 0x7400380010542 0x640f18023002a 0x68402989870342))) (q (q (w 0x9405d80051176 0x48c0144053801a 0x7f40dd80990612 0x1a41508247054a) (w 0x38c021816b0e12 0x1400080530382 0x640f18023003a 0x14e012800d08fa)) (q (w 0x19600c80011b6a 0x1c002868302a1 0x19a2003c023002a 0x19042ac84cd096e) (w 0x20c0f881a1000e 0x63c010820d1786 0x4333806502ba 0x3401281e3002a))))) (q (q (q (w 0x8c002805305de 0x1e00680250176 0x140c780210279 0xb6c01b82268043) (w 0x8415082a3054a 0x35740ec85571312 0x5400e80010342 0x2e4177801903c6)) (q (w 0x3401280bb000e 0xa200cc0050046 0xbbc23e82e101de 0x9405d80070172) (w 0x640028023001a 0xeb409f8662800f 0x1dc1518475048e 0x19ac10081cb0056))) (q (q (w 0x196c0b8817d0356 0x8c255817b000e 0x211a00cc00d08fa 0xfe406a82a3048e) (w 0x864362402182e2 0x196c33580210d96 0x12ac0bd8667000e 0x8c00e800d08fa)) (w 0x43 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,17531416866987303042629638),(3,123707340152879),(4,9298199468923451842674),(5,129208120254578),(6,127008694001799),(7,123707944304754),(9,292760367212527630),(10,1843409),(11,62871522110316105037914252),(12,1053966020145160327),(13,262155),(14,2072801),(16,1080992568530362503),(17,123707541872775),(19,1835122),(22,508942495175147534),(23,1139542662825058485),(24,136904298537074),(25,8375646064413279936594),(26,842236909710966871),(28,563016481593114711),(29,136902150463521),(30,282276625233713352284232138758),(32,16711491698),(33,100617193595030),(34,139104396075234),(35,138542827659314),(36,75264192533135155638116494),(37,14315236417676849315872),(38,117660093562903),(39,3579087224651108319255),(40,9298280512273448853643),(42,1747455485802160217),(43,4612203988465467408390),(44,1121515067021910185),(45,13429788193594180124748),(46,63473070155292609173970966),(47,37783175073509109546795014),(48,8117522252871595458717),(49,712723),(51,396364601400410127),(54,98414679826491),(55,32342381497763845858476038),(56,100617462112370),(57,99517816004722),(58,136905640812658),(61,134154512908402),(62,128104312660038),(69,15705333875),(82,6751801097942783492122),(85,869297543158382706),(86,1121528813870252205),(87,7932924208295196278922),(88,4966318099),(90,1085468677548400809),(92,1121499123834781831),(93,15436898419),(94,9298280536464919437427),(96,9298276030116244635762),(97,1121528813870227632),(120,1121515066753458290),(122,68727127629853),(130,12886081569),(148,1098993770350174322),(152,1745010695),(154,47833722077198),(156,1121511768487010418),(160,53331683188765),(161,7121285471904203939954),(164,8597025012095827361942),(166,136352395329696),(167,1121520564311597170),(202,9150666051479267647654),(206,842273746169413746),(210,1121528812863619241),(212,32038452888361113923944458),(218,1121523863517569138),(220,8523238036900702134387),(222,1103511113872875695),(231,9298280537012527595635),(232,9187564043226246914162),(234,20106683047030483524803005841337024544),(237,842273745229897842),(240,121510330515570),(250,51132659621902),(254,623996742093032377855052742828),(258,8117432185825172537377),(259,1139543211641471157),(263,75263601827451043970506784),(264,1842034374364004401),(265,9335174029561080242357),(269,463924643528056905),(276,1499200),(278,213311766110280),(280,6457108059074372829206),(282,309521584070648508298478125089),(284,15033819169),(285,15033663521),(290,97863179329587),(295,116004383023126),(332,1121528813870309527),(381,124802959286379),(406,12027736550504988753992),(434,68727195131991),(443,9187451429043555442842),(465,6510190624),(486,517964539514535942),(490,842273747646120104),(508,63228831522838),(536,4427619445341766123592),(540,63227757641750),(557,62128916791325),(567,139103053611165),(580,6510313489),(605,463924643527843887),(634,9150670557827942711496),(670,68727060832288),(705,76171219020334487509377181),(707,15032918049),(751,213856219643910),(756,224851335921670),(763,3187015),(767,62128917282848),(769,8523219982912391184416),(770,1121515066753458342),(775,56630755123222),(777,1058448728514674830),(779,224306009833544),(790,1085494518957662409),(892,63228093325338),(894,3959685142),(906,3959685134),(917,36574175408367542557081632),(926,562985691509096480),(943,213310893555784),(949,102816619585650),(951,842273747645841542),(958,1085473625149341856),(960,1121499123901980838),(978,102816753819802),(983,563016481593196636),(986,14362787863),(995,9334597490184164933664),(1002,132506722107501),(1011,1139523417747554461),(1017,68727060914274),(1033,563016481593032760),(1036,842272097640358027),(1040,1121528813870252208),(1041,6174621755),(1048,2147696657),(1055,66526963638304),(1057,136352328237113),(1058,68725987016736),(1063,48384350666807),(1072,47832447057946),(1094,391858802347540486),(1097,132503232192657),(1099,68725986951200),(1103,1040432681274704047),(1111,47832447057949),(1116,8389484573),(1119,56630687957006),(1126,75264635322574957228515506),(1131,12953321529),(1135,3210111812430612021254),(1140,1139547609688015048),(1142,8389279773),(1156,1121523315976626377),(1161,48384350699527),(1165,222108463186019),(1177,56630755123282),(1184,114905475416096),(1190,136903762043084),(1193,139103993299117),(1196,139104932823221),(1203,102816619602074),(1212,63228831531095),(1225,9335174029561080512725),(1228,35737349513248),(1229,47832447057934),(1236,47832715681824),(1237,9298276040561604960416),(1245,63227824889878),(1246,63227824889926),(1250,63779392643122),(1264,563016478237302816),(1265,1747432393037717551),(1266,27179311110),(1267,123709890822301),(1269,1085494517749383337),(1270,129205167055002),(1280,106115422871725),(1288,139102986346675),(1292,1040432681274695830),(1299,129206173646957),(1308,563013732679901244),(1313,123151477047328),(1316,3154378774),(1318,62128917250080),(1320,48384350765111),(1329,62128917135374),(1330,56630687907854),(1334,102816149790893),(1349,102816082665626),(1364,1058470169796796554),(1366,1085463728604979342),(1381,132503232192687),(1382,139104060317896),(1387,134702725259445),(1393,139104396075228),(1406,1085497266058682513),(1418,96768768655499),(1426,1049437680969285774),(1433,224308023345251),(1436,101167351849095),(1437,136901614297260),(1445,1121523862846480534),(1452,842259452384067718),(1457,139104395952301),(1466,544999334170386488),(1478,136903225057464),(1495,1761376),(1501,151044402599570505968350543878),(1509,544971292731113504),(1517,138548129570848),(1521,98967926202513),(1522,6863017558368784269427),(1534,91812912316438),(1539,213858702778378),(1545,9335137971074227364009),(1560,1121528812594897041),(1570,3959808032),(1579,130304678666394),(1594,2147663889),(1622,1121528813870317752),(1629,842273747176325274),(1632,139101979648157),(1633,9335174016363987919017),(1634,1139531664017686696),(1647,1121528813870252141),(1655,517964540588777505),(1675,3154378778),(1681,131947905646624),(1685,15033565217),(1689,132504104444049),(1694,10402136086),(1703,6567603902872358977562),(1706,121503618965536),(1763,6174687291),(1769,15033958433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049255 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x34f2012c0871559 0xa8c16f810501aa 0x40ff822507aa 0x2b2a012c171004a) (w 0x2ce415181fd04ae 0x2e40108025003e 0x34011801d0032 0x66003865b02e2)) (q (w 0x2aa430980bb03b5 0x1c32d81710032 0x160028023001a 0x136c0e7841b1695) (w 0x24244744007995a 0x9f4057400d8116 0x30c4a68cac8033 0x862378206803f))) (q (q (w 0x8e5f2841b0c09 0x4bc37e80810005 0x22c31640258036 0x11f40138ae30042) (w 0x254c660800c8043 0x56a006c47d004e 0x2b414c8b4b0086 0xf32014c82109b6)) (q (w 0x8a015c12d0102 0x9c0b98a190f02 0x1c013402388fa 0x171c22c8d2308fa) (w 0xb6041802c800f 0x7c5c6854f1599 0x19c4016866b0052 0x8a4011865b000e)))) (q (q (q (w 0x1774229848c800f 0x56c01485330742 0x7e00382bd056e 0xadc0ad8d550019) (w 0x7c3358007057a 0x1c22d8658800f 0xa2003c01f0cd6 0x116429e866b1282)) (q (w 0x32ea003c0070ce2 0xf8c077865f1862 0x19ac0d2802b041e 0xe9421284310c7a) (w 0x211424485ff0742 0x19842d38459112e 0xe7a006c3a30002 0x18ac2ef80810656))) (q (q (w 0xd84250805b0162 0x6c33580450cd2 0x164661401f8ce2 0xcf43f3831c8047) (w 0x196421889930046 0x84c0a08455084a 0x15041d485ff149a 0xe8c0068671003e)) (q (w 0x169c00086610cce 0x9c20180070176 0x211400f400788fa 0x3633380bb149a) (w 0x144c1d08afd09e9 0x11643d7889717b6 0xe8c335801f0b8e 0x8e33380bb0cde))))) (q (q (q (q (w 0x8442bf82b116e9 0x185c01183a90e56 0xe8c333800d085a 0xca011c66f107e) (w 0xcb406a81950886 0x80c2fb8231113e 0x180c395822d05fa 0x15041d485ff149a)) (q (w 0xa60b984b1107e 0x56c05a81b91825 0x19c432c8b630042 0x123444b814108a6) (w 0x19bc01180290cd6 0x9c00380010cc2 0xb2a010c40308fa 0x227c4f58b150032))) (q (q (w 0xe841d5863d0456 0x5cc014866b0042 0x11f401384030046 0x1c33780010cc2) (w 0x660fa848c800f 0x315c0ad81910291 0x641d085590aae 0x3bc32f866b12ce)) (q (w 0x3114101820b01aa 0x20c0098a491a2e 0x433080070cb6 0xa340c181d4800f) (w 0xb7c2ac8247099a 0xe841568bcb0406 0x120c2c085cc8027 0x34289801f0862)))) (q (q (q (w 0x20842ab80bb0cce 0x19ac1d283a10746 0x196a006c66f0752 0x34101822b1332) (w 0x196469986610026 0x3bc07f80f30cbe 0xea4335865d0746 0xaa006c3ab0c7a)) (q (w 0xe94006812b009e 0x2c94024400d8cba 0x254c4ac815b17c6 0x15441f86690cde) (w 0x196c03b863d0ebe 0x345c0968831180e 0x114c00d83a30256 0x8b2009c42507d2))) (q (q (w 0xe6c008833f0bbe 0x4c07c84470732 0x225c246848f0ce2 0x1c32e801b001a) (w 0x199423e80270806 0x11f411c400788fa 0x289c017400d800e 0x6842a3835d0ce2)) (q (w 0x7b41d48a63046a 0x80c33582a504de 0xc44699830f029a 0x4cc006865b0106) (w 0x19bc0138d2b0476 0x1c23e8dd30076 0x1d403d4007975e 0x9f403d400d80e6)))))) (q (q (q (q (q (w 0x1c23f4013850a 0x7e028876e8033 0x8640c8b5905bd 0x170a011c7a506ed) (w 0x196a013c2b715ae 0x4ac52480ef1516 0xae17580a48053 0x271401280dd0005)) (q (w 0x401586608007 0x1bf407f87b5004b 0x74003865f0ce2 0x1c331402b8032) (w 0x6c4f08002805b 0x19c4330857d00c6 0xa2c000802d0cde 0x6401582cd003a))) (q (q (w 0xfe41b2891a8007 0x19bc33889e50072 0x4bc09584390022 0x7400186630f6a) (w 0x92001c0070032 0x7c010401181fe 0x4432f8059004e 0x19c41e788ed0cb2)) (q (w 0x742128005005a 0x19a2001c0030032 0x197c077865b13da 0x26a40958a4906ca) (w 0x198c3da86710cba 0x6400e80070006 0x15f401a865e8007 0x19bc33883cf1b8e)))) (q (q (q (w 0x4cc24e8453003a 0x198c00c8425002a 0x199a00fc0070006 0x19641fc89e7017a) (w 0xf3c37c88ed0246 0x198c00e801f0ce2 0x4cc24e8453000e 0x109400c80150006)) (q (w 0x1dac010800e8007 0xc4000800501e2 0x56c0778022803f 0x912010c0290256) (w 0x12ec1498023848e 0x674007402582be 0x9e0018001000a 0x1982014c0190056))) (q (q (w 0x50c0ae88430462 0x3bc32d863d007a 0x292463a86590102 0x1ed4457899b10c2) (w 0xac16680290cba 0xa600386630006 0xac00f87b50041 0x109400380290062)) (q (w 0x4c2010c0030032 0x208c6e3888d080e 0x9c32f402981fe 0x114c337842b0052) (w 0x6400a8133093a 0x1c0108663084a 0x19ac2c18658804f 0x19a424f87f31172))))) (q (q (q (q (w 0x1274001800b0012 0x19c421280150266 0xae00c801d0042 0x1ec32d81bd0b49) (w 0x304123815f0956 0x210c233828f0522 0xa432f8003001e 0x4cc24e84530856)) (q (w 0xf2432e8425002a 0xac33383270822 0x1ed401086630cde 0x6400e8007004e) (w 0x7844d5807a805b 0xb446b828f048e 0x199c19384110792 0x9c32e87b50056))) (q (q (w 0x127400386630006 0x109400a80210266 0x279a013c019003a 0x3d40148659067a) (w 0x114c00386630006 0x540108133093a 0x6400e8671084a 0x29b410e81048053)) (q (w 0x4e432d815b1402 0xc9c20883c9004a 0x1ed432e802b0cce 0xc4014865f003e) (w 0xc0108663004e 0xe00384250032 0x4ba00fc24f00b9 0x197a010c48f00ce)))) (q (q (q (w 0x1ed439e8025833a 0xfc5dd81a8804f 0x1c5416c82fd05ce 0x1dac32f80ff05aa) (w 0x13414f815d048e 0x19bc15282b30562 0x37406c87b501aa 0x2a014c0070cc6)) (q (w 0xae30786671376 0xb614f824700ad 0x25e401682a51025 0x1c331866f0006) (w 0xa4013402d8ce2 0x2ccc10d4027800e 0x22fc1b1888d0bd2 0x24cc013812714ca))) (q (q (w 0xb4005800f0cce 0x1ed406c80dd000a 0x74338802b01aa 0x1c33180030032) (w 0x11fa013c66109f2 0x198c00187b50056 0x9e0138001000e 0x156429981911989)) (q (w 0x18f450888930aae 0xeac22982a1053e 0x3543da82a50742 0x1f1c247848b0cd6) (w 0x19bc0018a4d0042 0x161c33280070cc6 0x198a010c661003a 0x9c334800706ca))))))) (q (q (q (q (q (w 0x2112014c0210ce2 0xae01086710006 0x183c37e84a500dd 0xd84489801b0162) (w 0x140088024805b 0x189c4f1802d0f6a 0x27842ef85e90096 0xd84058801b1226)) (q (w 0xc0158665001e 0x19a400386630cde 0x8433880290cc2 0x1b432f4025804e) (w 0x19aa015c12900f6 0x133451c85cf0faa 0xc2da85b105fe 0x374c00a86710cc2))) (q (q (w 0x843378669004a 0x210c147402d804e 0x1ec01582470cba 0x1984001840d0792) (w 0x1c33186710052 0x86016857b0042 0x8409181270269 0x1c331802506c2)) (q (w 0x26ea010c0270cd2 0x1c33180030f6a 0x290a012c0210002 0x196422280ab028e) (w 0x197c07780f314a2 0x198c00186fd0256 0x43da80250cba 0x7a013c0070042)))) (q (q (q (w 0x198c337800311ae 0x9c09980250cba 0x1c01080010f6a 0x53c03888cc803f) (w 0x8659d815b00ea 0x354026807d1695 0xadc00180070c1e 0x12441024025803e)) (q (w 0x3403d85c304fe 0x10341e481390026 0x56c01080750f6a 0x10400386630006) (w 0x5a006cdd3003e 0x127421e843b00c2 0x2ff4265401380d6 0x1df200bc49f0046))) (q (q (w 0x8602084db036a 0x37c06e801100bd 0x7433889bb0f6a 0xc003866312f2) (w 0x117446f40238032 0x48c6778451137a 0x26ec01180d901ba 0x1c3318003079e)) (q (w 0x8e00c801d0ce2 0x1fcc27e8cdf0cd5 0x244c2f48627094a 0x7c00180b10036) (w 0x19c400a80070cc6 0x19a41b084b1003a 0x6e00c80230016 0x74400482fb0cd5))))) (q (q (q (w 0x4cc082800d0026 0x5400586690036 0xc4007801d0ce2 0x2600f80190046) (w 0x91c00984531a9d 0xbac0238133020a 0x56c32f80ff0022 0x1ed40028025033a)) (q (w 0x2433383270c1e 0x1984011800f0062 0x1c331801f0006 0x6400e8671002a) (w 0x1fcc010866a800b 0x294432c8017028e 0x213c334831f1172 0x183c33380230016))) (q (w 0x14000865d0f6a 0x198c00c801d0ce2 0x38003003e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h31 h39 h55 h59 h61 h64 h76 h79 h94 h95 h109 h119 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2049255 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1181 u95 95) u119 119),Z2166,Z3524⟩,⟨(R u39 (R u15 Z318 15) 39),(R u82 Z1323 82),Z2435,Z3957⟩,⟨Z650,Z1623,(R (R (R Z2726 u55 55) u61 61) u181 181),Z650⟩,⟨Z970,(R u98 Z1937 98),Z2971,Z970⟩⟩,⟨⟨(R u65 Z126 65),Z1213,(R u111 Z2214 111),Z3742⟩,⟨Z401,(R (R Z1392 u95 95) u123 123),Z2499,Z4048⟩,⟨(R Z723 u94 94),(R u39 Z1751 39),(R Z2778 u50 50),(R Z723 u94 94)⟩,⟨Z1023,Z2011,(R Z3015 u114 114),Z1023⟩⟩,⟨⟨(R u1 Z207 1),Z1232,(R Z2275 u76 76),Z3900⟩,⟨(R u65 Z443 65),Z1438,Z2630,Z4077⟩,⟨Z793,(R u34 Z1810 34),Z2859,Z793⟩,⟨(R Z1072 u81 81),(R Z2059 u103 103),(R (R Z3119 u123 123) u128 128),(R Z1072 u81 81)⟩⟩,⟨⟨Z275,Z1273,(R u45 Z2339 45),(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z536 u12 12),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2681,Z4158⟩,⟨Z936,(R u45 (R u39 Z1866 39) 45),(R (R (R Z2933 u59 59) u61 61) u185 185),Z936⟩,⟨(R Z1126 u94 94),(R (R Z2116 u97 97) u109 109),Z3318,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,Z2185,Z3559⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1337 u94 94),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4019⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2745,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),(R Z2990 u50 50),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1217,Z2229,Z3794⟩,⟨Z405,Z1398,Z2525,Z4056⟩,⟨(R u15 Z735 15),(R u39 Z1764 39),Z2783,(R u15 Z735 15)⟩,⟨(R Z1046 u17 17),(R u39 Z2019 39),Z3085,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z225 65),Z1236,(R u45 Z2294 45),Z3907⟩,⟨(R u65 Z450 65),(R Z1445 u76 76),(R (R Z2645 u119 119) u123 123),Z4121⟩,⟨Z823,(R u98 Z1827 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z823⟩,⟨(R u18 Z1077 18),Z2064,Z3195,(R u18 Z1077 18)⟩⟩,⟨⟨Z283,(R Z1282 u81 81),Z2369,(R (R Z3935 u12 12) u76 76)⟩,⟨(R (R Z560 u76 76) u79 79),Z1503,Z2691,Z4162⟩,⟨Z950,(R (R (R Z1899 u97 97) u103 103) u109 109),Z2946,Z950⟩,⟨(R (R Z1150 u31 31) u151 151),(R u34 Z2128 34),Z3327,(R (R Z1150 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1197,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3633⟩,⟨Z353,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u111 Z2462 111),Z4030⟩,⟨(R Z695 u142 142),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2752 u119 119) u125 125),(R Z695 u142 142)⟩,⟨(R u82 Z1000 82),Z1955,Z2997,(R u82 Z1000 82)⟩⟩,⟨⟨Z186,Z1224,(R Z2247 u12 12),Z3823⟩,⟨(R u1 Z421 1),Z1407,Z2594,Z4063⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1781,Z2793,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1057,Z2051,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1057⟩⟩,⟨⟨(R u65 Z232 65),(R Z1256 u17 17),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3914⟩,⟨(R (R Z506 u66 66) u76 76),Z1455,Z2655,Z4137⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z2904,(R u18 Z894 18)⟩,⟨(R u18 Z1089 18),(R u45 Z2077 45),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u18 Z1089 18)⟩⟩,⟨⟨Z293,(R u18 Z1290 18),Z2375,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u15 Z621 15),Z1512,(R Z2695 u114 114),Z4167⟩,⟨Z960,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z960⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3427,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1205,(R u111 Z2201 111),Z3642⟩,⟨Z388,Z1375,(R u111 Z2468 111),Z4044⟩,⟨Z719,(R u98 Z1736 98),Z2761,Z719⟩,⟨(R u82 Z1010 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3004,(R u82 Z1010 82)⟩⟩,⟨⟨Z194,Z1228,Z2257,Z3866⟩,⟨(R u65 Z434 65),Z1425,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4073⟩,⟨(R u15 Z781 15),(R (R Z1795 u97 97) u103 103),(R Z2800 u114 114),(R u15 Z781 15)⟩,⟨Z1064,Z2055,Z3111,Z1064⟩⟩,⟨⟨(R u65 Z239 65),Z1264,(R u45 Z2332 45),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u15 Z525 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2670 u50 50),Z4154⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),Z2093,(R (R (R Z3225 u94 94) u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1303 18),(R Z2379 u109 109),Z3950⟩,⟨(R u45 (R u15 Z631 15) 45),Z1516,Z2700,(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z964 u81 81),(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),(R Z964 u81 81)⟩,⟨(R Z1176 u95 95),(R u98 Z2157 98),Z3495,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,Z2170,Z3525⟩,⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1328 82),Z2446,Z3958⟩,⟨Z652,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2732,Z652⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z2972,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1214,(R Z2220 u123 123),Z3756⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4049⟩,⟨(R u15 Z725 15),(R u39 Z1752 39),(R Z2779 u50 50),(R u15 Z725 15)⟩,⟨Z1032,(R u39 Z2013 39),(R Z3016 u114 114),Z1032⟩⟩,⟨⟨(R u1 Z211 1),Z1233,(R u45 Z2281 45),Z3901⟩,⟨(R u65 Z446 65),(R Z1441 u76 76),Z2636,Z4078⟩,⟨Z817,(R u34 Z1811 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z817⟩,⟨(R Z1074 u81 81),(R Z2060 u103 103),(R (R Z3120 u123 123) u128 128),(R Z1074 u81 81)⟩⟩,⟨⟨Z276,Z1274,Z2355,(R (R Z3929 u12 12) u76 76)⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),Z2682,Z4159⟩,⟨(R Z941 u17 17),(R u45 (R u39 Z1867 39) 45),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z941 u17 17)⟩,⟨Z1129,Z2117,Z3321,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1191,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3560⟩,⟨(R (R Z350 u79 79) u103 103),Z1341,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4025⟩,⟨(R (R Z670 u79 79) u109 109),Z1649,(R (R Z2747 u119 119) u125 125),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z2992,(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1218,Z2231,Z3810⟩,⟨Z406,Z1399,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4059⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u39 Z1765 39),Z2787,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1051,(R u39 Z2020 39),Z3086,Z1051⟩⟩,⟨⟨(R u65 Z226 65),Z1242,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3909⟩,⟨(R u65 Z452 65),(R Z1446 u76 76),(R (R Z2646 u119 119) u123 123),Z4123⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1828 98),Z2897,(R (R Z825 u76 76) u79 79)⟩,⟨(R u18 Z1081 18),(R u45 Z2065 45),Z3197,(R u18 Z1081 18)⟩⟩,⟨⟨Z287,(R Z1285 u81 81),Z2370,(R (R Z3936 u12 12) u76 76)⟩,⟨(R (R Z561 u76 76) u79 79),Z1504,Z2692,Z4163⟩,⟨Z951,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2947,Z951⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3328,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1199,(R u111 Z2197 111),Z3635⟩,⟨Z356,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u111 Z2463 111),Z4034⟩,⟨Z701,(R (R Z1657 u95 95) u128 128),Z2753,Z701⟩,⟨(R u82 Z1007 82),(R u39 Z1962 39),Z2998,(R u82 Z1007 82)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1225,Z2252,Z3848⟩,⟨(R u1 Z423 1),Z1412,Z2610,Z4064⟩,⟨Z777,Z1792,Z2794,Z777⟩,⟨Z1058,Z2052,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1058⟩⟩,⟨⟨(R u65 Z233 65),(R Z1259 u17 17),Z2329,Z3915⟩,⟨(R (R Z509 u66 66) u76 76),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2656,Z4139⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1094 18),Z2080,(R (R (R Z3201 u61 61) u64 64) u190 190),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),(R Z2376 u109 109),Z3944⟩,⟨(R u45 (R u15 Z622 15) 45),Z1513,(R Z2696 u114 114),(R u45 (R u15 Z622 15) 45)⟩,⟨Z961,(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z961⟩,⟨Z1156,(R u98 Z2151 98),Z3488,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1210,(R u111 Z2203 111),Z3651⟩,⟨Z392,Z1381,(R u111 Z2470 111),Z4045⟩,⟨(R Z720 u94 94),(R u98 Z1739 98),Z2767,(R Z720 u94 94)⟩,⟨(R u82 Z1011 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3007,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1229,Z2261,Z3868⟩,⟨(R u65 Z437 65),Z1427,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4074⟩,⟨(R u15 Z785 15),(R (R Z1798 u97 97) u103 103),(R Z2802 u114 114),(R u15 Z785 15)⟩,⟨Z1065,Z2056,Z3112,Z1065⟩⟩,⟨⟨Z244,Z1265,(R u45 Z2333 45),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u15 Z529 15),Z1490,Z2678,Z4155⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1850,(R Z2911 u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1114 82),Z2100,(R (R (R Z3226 u94 94) u125 125) u128 128),(R u82 Z1114 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u18 Z1306 18),(R Z2380 u109 109),Z3952⟩,⟨(R u15 Z632 15),Z1606,Z2707,(R u15 Z632 15)⟩,⟨(R Z965 u81 81),(R Z1929 u166 166),Z2965,(R Z965 u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3496,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1184,Z2172,Z3547⟩,⟨Z329,(R u82 Z1329 82),Z2448,Z3959⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2733,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z2978,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2223,Z3773⟩,⟨Z403,Z1394,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4050⟩,⟨(R u15 Z726 15),Z1754,Z2781,(R u15 Z726 15)⟩,⟨Z1038,(R u39 Z2016 39),(R Z3017 u114 114),Z1038⟩⟩,⟨⟨(R u1 Z213 1),Z1234,(R u45 Z2283 45),Z3902⟩,⟨(R u65 Z447 65),(R Z1443 u76 76),(R (R Z2641 u119 119) u123 123),Z4119⟩,⟨Z818,(R u34 Z1813 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z818⟩,⟨(R Z1075 u81 81),(R Z2061 u103 103),(R (R Z3122 u123 123) u128 128),(R Z1075 u81 81)⟩⟩,⟨⟨Z281,Z1277,Z2367,(R (R Z3931 u12 12) u76 76)⟩,⟨Z558,Z1501,Z2683,Z4160⟩,⟨Z948,(R u45 Z1872 45),(R (R (R Z2935 u59 59) u61 61) u185 185),Z948⟩,⟨Z1132,(R u34 Z2119 34),Z3323,Z1132⟩⟩⟩,⟨⟨⟨Z88,Z1192,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3613⟩,⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4028⟩,⟨Z671,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z671⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z2994,(R u82 Z998 82)⟩⟩,⟨⟨Z174,Z1222,Z2235,Z3813⟩,⟨(R u1 Z417 1),Z1401,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4060⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R Z1770 u33 33),Z2788,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1052,(R u39 Z2021 39),Z3087,Z1052⟩⟩,⟨⟨(R u65 Z227 65),Z1247,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3912⟩,⟨(R (R Z483 u2 2) u12 12),Z1447,Z2647,Z4135⟩,⟨(R (R Z826 u76 76) u79 79),(R u98 Z1829 98),Z2898,(R (R Z826 u76 76) u79 79)⟩,⟨(R u18 Z1083 18),(R u45 Z2070 45),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u18 Z1083 18)⟩⟩,⟨⟨Z288,(R Z1286 u81 81),Z2371,(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R Z563 u76 76) u79 79),Z1507,Z2693,Z4164⟩,⟨Z952,(R (R (R Z1904 u97 97) u103 103) u109 109),Z2948,Z952⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3375,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1200,Z2198,Z3639⟩,⟨Z381,Z1369,(R u111 Z2465 111),Z4035⟩,⟨Z710,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2755,Z710⟩,⟨(R u82 Z1008 82),(R u39 Z1965 39),Z3001,(R u82 Z1008 82)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1226,Z2254,Z3849⟩,⟨(R u1 Z424 1),Z1421,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4068⟩,⟨(R u15 Z779 15),(R (R Z1793 u97 97) u103 103),Z2795,(R u15 Z779 15)⟩,⟨Z1059,Z2053,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1059⟩⟩,⟨⟨(R u65 Z237 65),(R Z1260 u17 17),(R u45 Z2330 45),Z3916⟩,⟨Z512,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2664,Z4140⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),(R u45 Z2083 45),Z3220,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1299 18),(R Z2377 u109 109),Z3945⟩,⟨(R u45 Z628 45),Z1514,(R Z2697 u114 114),(R u45 Z628 45)⟩,⟨Z962,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),Z962⟩,⟨Z1161,(R u98 Z2152 98),Z3489,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1211,(R u111 Z2207 111),Z3697⟩,⟨Z395,(R (R Z1389 u95 95) u123 123),(R Z2487 u128 128),Z4046⟩,⟨(R Z721 u94 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2768,(R Z721 u94 94)⟩,⟨(R u82 Z1012 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3010,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1230,Z2266,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u65 Z440 65),Z1429,Z2623,Z4075⟩,⟨(R u15 Z786 15),Z1799,(R Z2804 u114 114),(R u15 Z786 15)⟩,⟨Z1069,Z2057,Z3113,Z1069⟩⟩,⟨⟨(R Z268 u2 2),Z1268,(R u45 Z2335 45),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u15 Z530 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2679,Z4156⟩,⟨Z917,Z1852,Z2912,Z917⟩,⟨(R u82 Z1115 82),Z2106,(R (R (R Z3227 u94 94) u125 125) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1316 82),(R u127 (R u111 Z2414 111) 127),Z3955⟩,⟨(R u45 (R u15 Z633 15) 45),Z1617,(R (R (R Z2721 u55 55) u61 61) u181 181),(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),Z2966,(R Z966 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3500,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1187,Z2174,Z3553⟩,⟨Z332,(R u82 Z1334 82),Z2453,Z3960⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2736,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R Z2989 u50 50),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1216,Z2226,Z3774⟩,⟨Z404,Z1395,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4054⟩,⟨(R u15 Z729 15),(R u39 Z1763 39),Z2782,(R u15 Z729 15)⟩,⟨(R Z1044 u17 17),(R u39 Z2017 39),Z3071,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z221 65),Z1235,(R u45 Z2285 45),Z3903⟩,⟨(R u65 Z449 65),(R Z1444 u76 76),(R (R Z2642 u119 119) u123 123),Z4120⟩,⟨Z819,(R u98 Z1826 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z819⟩,⟨Z1076,(R Z2062 u103 103),Z3177,Z1076⟩⟩,⟨⟨Z282,Z1280,Z2368,(R (R Z3934 u12 12) u76 76)⟩,⟨(R (R Z559 u76 76) u79 79),Z1502,Z2690,Z4161⟩,⟨Z949,Z1888,(R (R (R Z2938 u59 59) u61 61) u185 185),Z949⟩,⟨Z1135,(R u34 Z2122 34),Z3325,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1196,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3632⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4029⟩,⟨(R Z694 u142 142),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),(R Z694 u142 142)⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z2995,(R u82 Z999 82)⟩⟩,⟨⟨Z177,Z1223,Z2240,Z3816⟩,⟨(R u1 Z420 1),Z1403,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4061⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1780,Z2789,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1053,Z2031,Z3091,Z1053⟩⟩,⟨⟨(R u65 Z231 65),Z1248,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3913⟩,⟨Z492,Z1452,Z2652,Z4136⟩,⟨(R (R Z828 u76 76) u79 79),(R u98 Z1836 98),Z2901,(R (R Z828 u76 76) u79 79)⟩,⟨(R u18 Z1087 18),(R u45 Z2076 45),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u18 Z1087 18)⟩⟩,⟨⟨Z289,Z1288,Z2374,(R (R Z3938 u12 12) u76 76)⟩,⟨Z618,Z1510,(R Z2694 u114 114),Z4166⟩,⟨Z953,Z1905,Z2958,Z953⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3415,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1202,Z2200,Z3641⟩,⟨Z383,Z1370,(R u111 Z2466 111),Z4041⟩,⟨(R Z718 u94 94),(R u98 Z1735 98),Z2756,(R Z718 u94 94)⟩,⟨(R u82 Z1009 82),(R u39 Z1971 39),Z3003,(R u82 Z1009 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1227,Z2255,Z3854⟩,⟨(R u1 Z426 1),Z1424,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4070⟩,⟨(R u15 Z780 15),(R (R Z1794 u97 97) u103 103),Z2799,(R u15 Z780 15)⟩,⟨Z1063,Z2054,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1063⟩⟩,⟨⟨(R u65 Z238 65),Z1262,(R u45 Z2331 45),Z3917⟩,⟨(R u15 Z524 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2665,Z4153⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R (R Z2909 u119 119) u128 128),(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),(R Z2088 u33 33),(R (R Z3224 u125 125) u128 128),(R u82 Z1108 82)⟩⟩,⟨⟨Z300,(R u18 Z1302 18),(R Z2378 u109 109),Z3946⟩,⟨(R u15 Z630 15),Z1515,(R Z2699 u114 114),(R u15 Z630 15)⟩,⟨Z963,(R u34 Z1917 34),(R Z2962 u123 123),Z963⟩,⟨Z1167,(R u98 Z2154 98),Z3491,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1212,(R u111 Z2209 111),Z3726⟩,⟨Z400,(R (R Z1390 u95 95) u123 123),Z2488,Z4047⟩,⟨(R Z722 u94 94),Z1746,(R Z2776 u50 50),(R Z722 u94 94)⟩,⟨Z1021,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R Z3013 u114 114),Z1021⟩⟩,⟨⟨(R u1 Z206 1),Z1231,(R Z2271 u76 76),Z3896⟩,⟨(R u65 Z441 65),Z1433,Z2624,Z4076⟩,⟨(R u15 Z787 15),(R u34 Z1801 34),(R Z2805 u114 114),(R u15 Z787 15)⟩,⟨(R Z1070 u81 81),(R Z2058 u103 103),(R (R Z3118 u123 123) u128 128),(R Z1070 u81 81)⟩⟩,⟨⟨(R Z270 u2 2),Z1271,(R u45 Z2337 45),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u15 Z531 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2680,Z4157⟩,⟨Z935,(R u45 (R u39 Z1854 39) 45),Z2932,Z935⟩,⟨(R u82 Z1121 82),(R (R Z2112 u97 97) u109 109),Z3317,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u82 Z1322 82),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3956⟩,⟨(R u45 (R u15 Z634 15) 45),Z1618,(R (R (R Z2724 u55 55) u61 61) u181 181),(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z2969,(R Z967 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3521,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
