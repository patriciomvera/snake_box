import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2576071 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 12885450816) (lf 286727) (lf 286727)) (lf 7046766631) (lf 15638077641) (lf 134156727763122)) (node (node (lf 918828892453707914) (lf 16242221170) (lf 918828892453707914) (lf 918828892453707914)) (lf 792729753094504590) (lf 114912858284177) (lf 3178789)) (node (lf 30238650343447) (lf 65424767508519) (lf 103972048106303450790821912) (lf 10200793112)) (node (lf 18144022470681) (lf 4362592287) (lf 65427854876743) (lf 12885426211))) (node (node (node (lf 2617368583) (lf 14362894422) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 927853687049044106) (lf 8121147479)) (node (node (lf 113811198697607) (lf 1015920) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783085) (lf 1089987672217763986) (lf 3195205)) (node (lf 84122774184073) (lf 66524816023605) (lf 6241869909) (lf 133051108442136)) (node (lf 4362346513) (lf 12953551024) (lf 128108407095464) (lf 16644333688))) (node (node (node (lf 92919001325703) (lf 13825163342) (lf 92919001325703) (lf 92919001325703)) (lf 8633913990596238000266) (lf 14832771277) (lf 545000433883349080)) (node (lf 114910844559497) (lf 92487031301390908245950482) (lf 14832803989) (lf 3309929)) (node (lf 50029859659795) (lf 102816351084699) (lf 778327) (lf 15369207836)) (node (lf 1859747) (lf 1646787) (lf 68727060930667) (lf 133052584837166))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 8191291231262545068174) (lf 68726725247036)) (node (lf 14161207443) (lf 3825639475) (lf 999917878962176198) (lf 102264245534736)) (node (lf 103914386186389) (lf 35738221912093) (lf 63229100089443) (lf 14362001438)) (node (lf 1368103) (lf 118211393167559) (lf 62129655578704) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 12885639232) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 15638012041) (lf 68727597867093)) (node (node (lf 43433863553039) (lf 1876092) (lf 43433863553039) (lf 43433863553039)) (lf 1071952929991475342) (lf 114912656949392) (lf 3309861)) (node (lf 118207768879239) (lf 4353710854812276670486) (lf 119311441666201) (lf 100065759117336)) (node (lf 35736342749209) (lf 4228309039) (lf 531481937547149350) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 835651) (lf 13355786375) (lf 13355786375)) (lf 96218878664843) (lf 5436448843) (lf 7986896951)) (node (lf 927837190414786694) (lf 106114751783057) (lf 6241853525) (lf 3342661)) (node (lf 119307817394325) (lf 66524279021593) (lf 68725718605901) (lf 10469269532)) (node (lf 106113677861009) (lf 581699) (lf 58830449360938) (lf 102266258800686))) (node (node (node (lf 110512261243017) (lf 128656685744206) (lf 110512261243017) (lf 110512261243017)) (lf 3020251149) (lf 15906480269) (lf 136905641238745)) (node (lf 7674638247921714299016) (lf 102816485367955) (lf 65426915254343) (lf 3309941)) (node (lf 102814874558611) (lf 103366643761306) (lf 6376087631) (lf 133051376877596)) (node (lf 827445) (lf 1745097) (lf 68727060930605) (lf 105565330604086))) (node (node (node (lf 7453250302387237781643) (lf 835674) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189349391) (lf 8781650092016033906830) (lf 1958111)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 999917328870719638) (lf 113259361976336)) (node (lf 103914386137229) (lf 106115557187757) (lf 8929278099347788546210) (lf 835614)) (node (lf 88859811120682653817520134) (lf 963883583311200390) (lf 1990771) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 128655746220096) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 58829979639883) (lf 136905641320661)) (node (node (lf 43432789794823) (lf 16643981414) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622121) (lf 63228026183699) (lf 3244331)) (node (lf 819738705199775878) (lf 12282380438) (lf 977398781112287384) (lf 113259898847256)) (node (lf 4362346527) (lf 35738356260897) (lf 62129454243913) (lf 835619))) (node (node (node (lf 11208417415) (lf 1597552) (lf 11208417415) (lf 11208417415)) (lf 129204227498123) (lf 7315529805) (lf 2039929)) (node (lf 2951695242168969052168) (lf 797232803100295312) (lf 14564368595) (lf 3342667)) (node (lf 972861642219094152) (lf 2287666513556575436826) (lf 8389369933) (lf 102265050841116)) (node (lf 105563922038928) (lf 1630403) (lf 131407411962027) (lf 113261375242286))) (node (node (node (lf 2885804043) (lf 13825441870) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 423382350740144142) (lf 136905574121688)) (node (lf 1204243) (lf 133603213631667) (lf 122610110882003) (lf 3219847)) (node (lf 102265051635850) (lf 35738222026797) (lf 14967029966) (lf 1335326)) (node (lf 1482915) (lf 1876181) (lf 130307833233612) (lf 117659958689846))) (node (node (node (lf 86321394720907) (lf 16643981402) (lf 86321394720907) (lf 86321394720907)) (lf 279249018239107086) (lf 7583965263) (lf 3293443)) (node (lf 86321931657363) (lf 12148170901) (lf 8120901719) (lf 15369109520)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 958565) (lf 16643981342)) (node (lf 100617059360903) (lf 7047094345) (lf 531488535422320690) (lf 12483076154)))) (node (node (node (node (lf 873787397950750854) (lf 12885917760) (lf 873787397950750854) (lf 873787397950750854)) (lf 32438747504683) (lf 113813212455051) (lf 1103514964915290292)) (node (node (lf 96216999387271) (lf 136355146301546) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688721) (lf 133604958691475) (lf 3277113)) (node (lf 48932092846089) (lf 35737953558553) (lf 423388948615282714) (lf 15369175064)) (node (lf 4362346525) (lf 292768064666468384) (lf 108807751456828358694338600) (lf 1335408))) (node (node (node (lf 9740205152083120300038) (lf 16644595832) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167022219) (lf 14027432139) (lf 66528440295481)) (node (lf 97317584773263) (lf 1466419) (lf 14832836821) (lf 3277145)) (node (lf 32437673631771) (lf 279255615845777434) (lf 14832795804) (lf 113260167282716)) (node (lf 811043) (lf 827465) (lf 1071986469458493610) (lf 15369355310))) (node (node (node (lf 11476770955) (lf 14362132566) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 131405532717255) (lf 68726792364093)) (node (lf 10403094675) (lf 8929043885775664726162) (lf 119311441649815) (lf 9663963152)) (node (lf 3394471143134332141580) (lf 68723570860077) (lf 51683221241888) (lf 12885426206)) (node (lf 1482925) (lf 56630151028807) (lf 16040943791) (lf 12214648886))) (node (node (node (lf 95118293082253) (lf 15705350250) (lf 95118293082253) (lf 95118293082253)) (lf 97318524477583) (lf 7583965257) (lf 3260681)) (node (lf 954862087250813074) (lf 16443154581) (lf 5973385241) (lf 133050571571216)) (node (lf 8117414157133615890572) (lf 864795044384964764) (lf 2007269) (lf 12214255651)) (node (lf 819750800901554310) (lf 14564270279) (lf 134706483585203) (lf 12483166266))))) (node (node (node (node (node (lf 155659) (lf 13087801408) (lf 155659) (lf 155659)) (lf 3825606697) (lf 14027399305) (lf 133605831098546)) (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 1071953480082866342) (lf 114912791199944) (lf 3195173)) (node (lf 100615582834835) (lf 4353710855362368127014) (lf 136903762043093) (lf 10200834072)) (node (lf 35736342749213) (lf 4228341815) (lf 65427854876711) (lf 12886237248))) (node (node (node (lf 9597689991) (lf 737347) (lf 9597689991) (lf 9597689991)) (lf 90068884478223274941366282) (lf 1053954476615417994) (lf 8121147447)) (node (node (lf 783705509597364358) (lf 136355683172466) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524526737) (lf 1744981) (lf 3227973)) (node (lf 119307280507029) (lf 35737953443865) (lf 6241869901) (lf 136349643374616)) (node (lf 88521223381137) (lf 12953551008) (lf 1925227) (lf 1015843))) (node (node (node (lf 92919001391241) (lf 13825253454) (lf 92919001391241) (lf 92919001391241)) (lf 8633913991695749628042) (lf 15906513101) (lf 545000433883349048)) (node (lf 114910844690577) (lf 102816619602099) (lf 16443416725) (lf 3342697)) (node (lf 32437673615371) (lf 846779546229620890) (lf 778319) (lf 10469818396)) (node (lf 368681) (lf 1679555) (lf 62129722712141) (lf 136351119769646))) (node (node (node (lf 11476885643) (lf 14362312790) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 8781587041621250719886) (lf 974911)) (node (lf 12013756563) (lf 3557187605) (lf 999917878962176150) (lf 105562780467216)) (node (lf 121508719730843) (lf 68723839311917) (lf 106994141370980030466244642) (lf 737310)) (node (lf 56628003282983) (lf 118211393151111) (lf 62129655578672) (lf 12214829110)))) (node (node (node (node (lf 1335431) (lf 12885729344) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 8560262142083443769480) (lf 68727597867061)) (node (node (lf 25840603750411) (lf 15704342630) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 1728595) (lf 3326245)) (node (lf 118209782161559) (lf 100617327796375) (lf 136903762043033) (lf 102264782405656)) (node (lf 2214846489) (lf 4228309023) (lf 531481387455791142) (lf 737315))) (node (node (node (lf 10134610055) (lf 1597542) (lf 10134610055) (lf 10134610055)) (lf 129204361732267) (lf 6241755211) (lf 7986798679)) (node (lf 927837190347636870) (lf 106114751766673) (lf 7852466261) (lf 3162439)) (node (lf 720660063086346376) (lf 94298575369917379513745432) (lf 68725718605853) (lf 10940022812)) (node (lf 88521156264080) (lf 614467) (lf 131407546245347) (lf 105564793733166))) (node (node (node (lf 900812294115631238) (lf 13825343566) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009357) (lf 8707854109071898132620) (lf 136905574121688)) (node (lf 7674638256168252850316) (lf 133603213615283) (lf 4353854988144777773078) (lf 3342709)) (node (lf 102814874558603) (lf 102816283967642) (lf 6376087583) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 1876169) (lf 110016382146554406048989228) (lf 12214362166))) (node (node (node (lf 1155085) (lf 15704342618) (lf 1155085) (lf 1155085)) (lf 279249568330498086) (lf 1712209) (lf 1949918)) (node (lf 1220629) (lf 4094074901) (lf 1777753) (lf 117657408552976)) (node (lf 121508719730837) (lf 106115557187741) (lf 1876069) (lf 15704342558)) (node (lf 100617059377319) (lf 1646665) (lf 64329148424243) (lf 113262180548666)))) (node (node (node (node (lf 1597579) (lf 12885819456) (lf 1597579) (lf 1597579)) (lf 15637749897) (lf 99740291179273090748661770) (lf 136905641320629)) (node (node (lf 43433863667727) (lf 1015910) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688745) (lf 102158438002440724053245970) (lf 3162419)) (node (lf 963853893275631750) (lf 12282282134) (lf 1117012018828214424) (lf 117657945423896)) (node (lf 35736342732825) (lf 35738222010401) (lf 62129454243881) (lf 1335398))) (node (node (node (lf 13355901063) (lf 16241279043) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 5436448781) (lf 66528440393833)) (node (lf 97316511015053) (lf 864788446912544912) (lf 14832804051) (lf 3211601)) (node (lf 972865490711134344) (lf 279256166205636650) (lf 6241755165) (lf 105563585773596)) (node (lf 319523) (lf 1663171) (lf 131407411765419) (lf 117659421818926))) (node (node (node (lf 5033385995) (lf 14362034262) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 423382350740111374) (lf 16712007896)) (node (lf 5570453523) (lf 133602945163411) (lf 119311441748167) (lf 83572547584016)) (node (lf 102264984453258) (lf 35738222026781) (lf 6241853521) (lf 11677319198)) (node (lf 1417385) (lf 1026937276964864194) (lf 130307833233580) (lf 12214550582))) (node (node (node (lf 95117487743115) (lf 1015898) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 5436465169) (lf 3326211)) (node (lf 117108257235091) (lf 16443154611) (lf 5973401625) (lf 9664512016)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 1876195) (lf 1015838)) (node (lf 819750800968704162) (lf 7047159881) (lf 531487984525656114) (lf 15369453626)))) (node (node (node (node (lf 1105927) (lf 13825065027) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 129206375243915) (lf 1117027413064843444)) (node (node (lf 113809185431687) (lf 15704490090) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 133605092909203) (lf 3309881)) (node (lf 3246771085906328846344) (lf 66524816023607) (lf 423388948615217178) (lf 10201382936)) (node (lf 35736342700049) (lf 292768064398032928) (lf 136904835670185) (lf 16241279011))) (node (node (node (lf 9740205152083657170950) (lf 1015875) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 6862972516324592599178) (lf 14832738507) (lf 66528440164409)) (node (lf 114910844559503) (lf 32439284441139) (lf 16443449557) (lf 3318163)) (node (lf 50029859676187) (lf 103916399648939) (lf 14832730268) (lf 117658213859356)) (node (lf 1368227) (lf 827469) (lf 1062978719843958954) (lf 11677777966))) (node (node (node (lf 13624254603) (lf 128657222615126) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 122609439694991) (lf 68727262249052)) (node (lf 12013707411) (lf 8929061900174174208146) (lf 122609976631495) (lf 10939924496)) (node (lf 88521223397525) (lf 68723570860061) (lf 51683221176352) (lf 548894)) (node (lf 1876141) (lf 56630687948871) (lf 16040714415) (lf 128655075131446))) (node (node (node (lf 112710479126669) (lf 917605) (lf 112710479126669) (lf 112710479126669)) (lf 131403519221927) (lf 7583965201) (lf 3293449)) (node (lf 954862087519248530) (lf 1098981675319574676) (lf 8120901705) (lf 136349106503696)) (node (lf 17044242358287) (lf 4362592315) (lf 65427989127267) (lf 12215148598)) (node (lf 1384489) (lf 15638012103) (lf 133605898215603) (lf 133053390143546))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113262583201856) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541129) (lf 15638143177) (lf 2007157)) (node (node (lf 25840603766799) (lf 16644874360) (lf 25840603766799) (lf 25840603766799)) (lf 1071953480082866318) (lf 114912791199888) (lf 3227941)) (node (lf 118207768879251) (lf 4353710855362368126998) (lf 119311441764505) (lf 10939990040)) (node (lf 2214846493) (lf 4228341807) (lf 531481937547378758) (lf 1597603))) (node (node (node (lf 10134560903) (lf 1597530) (lf 10134560903) (lf 10134560903)) (lf 90068884532266470469812234) (lf 1053955576127045770) (lf 7986896999)) (node (node (lf 927820697673220230) (lf 16241361010) (lf 927820697673220230) (lf 927820697673220230)) (lf 106114751783081) (lf 5973385299) (lf 3260741)) (node (lf 88520954929289) (lf 66524816023593) (lf 8389369947) (lf 10201563160)) (node (lf 106113677893785) (lf 106115489988768) (lf 59380809351242) (lf 1335420))) (node (node (node (lf 110511187435657) (lf 15369617486) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 14027432077) (lf 545000433883217976)) (node (lf 6493974569610265067656) (lf 100617462112403) (lf 1761367) (lf 3244397)) (node (lf 50029859659787) (lf 103366643826858) (lf 778271) (lf 128653330300956)) (node (lf 827433) (lf 1745091) (lf 62129722712109) (lf 11677958190))) (node (node (node (lf 13624369291) (lf 827482) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 8781650092566125297806) (lf 778303)) (node (lf 14161240211) (lf 7852171315) (lf 972895731106496662) (lf 9664225296)) (node (lf 103914654638221) (lf 68723839311901) (lf 1053967672365564066) (lf 827422)) (node (lf 56628540203047) (lf 927851487757353094) (lf 62129655382064) (lf 105565599039546)))) (node (node (node (node (lf 1597575) (lf 15369502784) (lf 1597575) (lf 1597575)) (lf 15637749927) (lf 1663051) (lf 112434528969722038816768052)) (node (node (lf 43432789794827) (lf 917606) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622125) (lf 50033483997203) (lf 3162407)) (node (lf 118209782145171) (lf 100617260679318) (lf 136903762026649) (lf 105563317338136)) (node (lf 35736342749201) (lf 4228243487) (lf 1908841) (lf 1335386))) (node (node (node (lf 11208351879) (lf 15705071722) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 7315497035) (lf 7986798647)) (node (lf 1187857) (lf 106114751733905) (lf 7852499029) (lf 3162443)) (node (lf 7969714099905612644488) (lf 94300641405253634983526424) (lf 8389369941) (lf 95667980976156)) (node (lf 105563922071704) (lf 680003) (lf 131407546245323) (lf 11677491246))) (node (node (node (lf 900812294652502150) (lf 133054732320846) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 1695823) (lf 16712106216)) (node (lf 7674638256168252850312) (lf 133602810945683) (lf 4353854988144777674774) (lf 3252619)) (node (lf 85772310036618) (lf 1548349) (lf 6375989279) (lf 10469998620)) (node (lf 1384611) (lf 1745101) (lf 110016824868412175078228012) (lf 13087719478))) (node (node (node (lf 9887797121270329483274) (lf 917594) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 279249568330498062) (lf 5436465229) (lf 3162371)) (node (lf 29138736029715) (lf 7852236853) (lf 5973401685) (lf 9664413712)) (node (lf 121508719730829) (lf 103916399665309) (lf 860261) (lf 917534)) (node (lf 96218610196615) (lf 5973286983) (lf 65428660052019) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 133053792796736) (lf 1335443) (lf 1335443)) (lf 1044931881915957384) (lf 99740291233316286277107722) (lf 136905641074869)) (node (node (lf 96216999387275) (lf 15704391786) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 133605092925651) (lf 3326259)) (node (lf 963870385950048390) (lf 100617260679318) (lf 51133398278171) (lf 10201284632)) (node (lf 2214830105) (lf 35737953509409) (lf 66528037642313) (lf 15704809578))) (node (node (node (lf 13356032135) (lf 16241942642) (lf 13356032135) (lf 13356032135)) (lf 129205167055019) (lf 7315628109) (lf 66528440393817)) (node (lf 88520417992841) (lf 864788446912512144) (lf 16443416787) (lf 3162451)) (node (lf 972865490711117960) (lf 279256166205636634) (lf 8389369885) (lf 10469531676)) (node (lf 352291) (lf 1728707) (lf 1071986469458690250) (lf 11677679662))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 11611234445) (lf 423381800648753166) (lf 68727329366109)) (node (lf 3025491222364862709779) (lf 133603213598867) (lf 119311441748119) (lf 85771570872336)) (node (lf 1286173) (lf 68723839311931) (lf 6241787937) (lf 12214255646)) (node (lf 1482921) (lf 1630279) (lf 130307430383788) (lf 12214640694))) (node (node (node (lf 95118293049483) (lf 835685) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510351) (lf 62127843434513) (lf 3350935)) (node (lf 99516339658901) (lf 12685058197) (lf 66526426882073) (lf 128652524994576)) (node (lf 8117414157133615939724) (lf 864795044787683500) (lf 1908965) (lf 11677319203)) (node (lf 783718705347707014) (lf 5973286921) (lf 134706483716307) (lf 12483084346)))) (node (node (node (node (lf 2617319431) (lf 13826023502) (lf 2617319431) (lf 2617319431)) (lf 58827831877675) (lf 129206509461643) (lf 8121147507)) (node (node (lf 113811198713999) (lf 16241279088) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 1089988771796639938) (lf 3350935)) (node (lf 3246879176145877778452) (lf 66524279136281) (lf 423388398255423514) (lf 128653061865496)) (node (lf 2214797329) (lf 106115557105825) (lf 136355080077512) (lf 16241680498))) (node (node (node (lf 84122371432583) (lf 1597564) (lf 84122371432583) (lf 84122371432583)) (lf 8633913991695816810658) (lf 15906480331) (lf 66528305946681)) (node (lf 97316510998665) (lf 63225475784723) (lf 14564368533) (lf 3309923)) (node (lf 50031738724379) (lf 103916399648923) (lf 1826911) (lf 10469720092)) (node (lf 1400995) (lf 827477) (lf 1071985919098699946) (lf 128654538260526))) (node (node (node (lf 10403045515) (lf 14362214486) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 131405532684431) (lf 68727262249020)) (node (lf 10403111059) (lf 8929061901273685835922) (lf 122609976631447) (lf 95667175669776)) (node (lf 103914654638235) (lf 35738221977629) (lf 51682952740896) (lf 1597470)) (node (lf 1876149) (lf 56630151012359) (lf 131407344681134) (lf 12214730806))) (node (node (node (lf 112711552966797) (lf 1876080) (lf 112711552966797) (lf 112711552966797)) (lf 96218744414351) (lf 101553901283135817486237712) (lf 3244301)) (node (lf 1237015) (lf 1499191) (lf 5973286937) (lf 9664692240)) (node (lf 34636696870935) (lf 4362592311) (lf 65427989127239) (lf 12482723875)) (node (lf 3825541159) (lf 13490512009) (lf 134156727894226) (lf 136351925076026))))) (node (node (node (node (node (lf 1138823) (lf 117660629778496) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 14564270217) (lf 68727597867123)) (node (node (lf 43432789811215) (lf 1015909) (lf 43432789811215) (lf 43432789811215)) (lf 1071953480082833550) (lf 114912791167120) (lf 3260709)) (node (lf 100615582834823) (lf 4353710855362368028694) (lf 136903762043081) (lf 95667712540696)) (node (lf 18144022437905) (lf 4228341791) (lf 531481937547378726) (lf 13825761358))) (node (node (node (lf 11208302727) (lf 1876163) (lf 11208302727) (lf 11208302727)) (lf 102816082665643) (lf 1679437) (lf 7986896983)) (node (node (lf 927837190414786698) (lf 16644014200) (lf 927837190414786698) (lf 927837190414786698)) (lf 97318524493969) (lf 7852433491) (lf 3293509)) (node (lf 119307817394327) (lf 66524816023577) (lf 6241869853) (lf 10469228572)) (node (lf 106113677893777) (lf 12953452704) (lf 59380809351210) (lf 100067235512366))) (node (node (node (lf 110512261177481) (lf 13825261646) (lf 110512261177481) (lf 110512261177481)) (lf 4094009387) (lf 15906611405) (lf 545000433077911608)) (node (lf 7674566190327676371080) (lf 133602945179827) (lf 65426915254355) (lf 3285391)) (node (lf 50031738740763) (lf 103366643826842) (lf 6376087639) (lf 10469900316)) (node (lf 827437) (lf 1679561) (lf 68727060930637) (lf 102266795671606))) (node (node (node (lf 13624500363) (lf 1876058) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 8781650092566125265038) (lf 7919616062)) (node (lf 14161436819) (lf 4094107701) (lf 999917878962077846) (lf 13087408144)) (node (lf 121508719763613) (lf 106115557187765) (lf 1089996469384528034) (lf 1875998)) (node (lf 56628003266567) (lf 963880284776317062) (lf 62129386946608) (lf 12482797626)))) (node (node (node (node (lf 1204363) (lf 12885737536) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 50033081294923) (lf 112434676543674628493180980)) (node (node (lf 25840603750407) (lf 16241279078) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688749) (lf 63228026216531) (lf 3162411)) (node (lf 118209782145159) (lf 12282380454) (lf 136903761928345) (lf 13087473688)) (node (lf 2214846481) (lf 1581121) (lf 66528037642343) (lf 1876131))) (node (node (node (lf 13355835527) (lf 917571) (lf 13355835527) (lf 13355835527)) (lf 129205167038635) (lf 6241787981) (lf 7986667575)) (node (lf 2951695242168969052172) (lf 864788446912544936) (lf 7852433429) (lf 3244363)) (node (lf 972865490711134356) (lf 1531963) (lf 6241820701) (lf 100066027552796)) (node (lf 105563922071696) (lf 811075) (lf 131407546245291) (lf 13087653934))) (node (node (node (lf 1138699) (lf 136353267253326) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 423382350740144198) (lf 16712106200)) (node (lf 7674638256168252833928) (lf 102816619585683) (lf 4353854987594686316566) (lf 3187075)) (node (lf 102265051635858) (lf 35738222026805) (lf 14967038159) (lf 286750)) (node (lf 1417379) (lf 1876173) (lf 130307900154029) (lf 113261912113206))) (node (node (node (lf 9887797121271134789642) (lf 16241279066) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 279249568330465294) (lf 5436465225) (lf 3187075)) (node (lf 46730922074131) (lf 12685058227) (lf 5973401673) (lf 9664503824)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 893029) (lf 16241279006)) (node (lf 100616656707719) (lf 5973352521) (lf 531488535422451762) (lf 12482986042)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 129206509478091) (lf 1117027414004498644)) (node (node (lf 113809185431691) (lf 133056611369066) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 118211795902611) (lf 3211577)) (node (lf 1253401) (lf 35737953558581) (lf 423388948615282762) (lf 10201374744)) (node (lf 2214830097) (lf 292768064666533920) (lf 66528037642281) (lf 917539))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361715851) (lf 6241755149) (lf 66528440393785)) (node (lf 97316511015049) (lf 864788446778294416) (lf 14295916693) (lf 3211609)) (node (lf 1269787) (lf 279256166205571098) (lf 14832795852) (lf 13087506460)) (node (lf 417827) (lf 1859779) (lf 1071986469458690218) (lf 11677769774))) (node (node (node (lf 10403029131) (lf 15369683030) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 131405666967751) (lf 68727329235005)) (node (lf 10134659219) (lf 6863008549520194945170) (lf 122610110881943) (lf 9663922192)) (node (lf 3394471143134332141588) (lf 68723570860085) (lf 51683221241936) (lf 12482723870)) (node (lf 1876137) (lf 47834058006599) (lf 16040943823) (lf 15369420854))) (node (node (node (lf 112710479093899) (lf 1876070) (lf 112710479093899) (lf 112710479093899)) (lf 131403519221931) (lf 7583965261) (lf 3227913)) (node (lf 117108525703317) (lf 16443220149) (lf 8120901717) (lf 9664593936)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 1941733) (lf 11678277678)) (node (lf 819747502366670982) (lf 14027399367) (lf 134706483716275) (lf 128655343566906)))) (node (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (lf 32438747488267) (lf 1053955576194228418) (lf 8121147495)) (node (node (lf 113811198697611) (lf 16643981424) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446929) (lf 963886882651390098) (lf 3178821)) (node (lf 88520954929301) (lf 35737953542169) (lf 1810525) (lf 10201464856)) (node (lf 4362346521) (lf 106115489988768) (lf 136355080077480) (lf 16643981347))) (node (node (node (lf 92918464454791) (lf 117661569302606) (lf 92918464454791) (lf 92918464454791)) (lf 8633859947400709554314) (lf 13758980237) (lf 66527500640313)) (node (lf 114910844559501) (lf 63225878470707) (lf 16443482325) (lf 3211625)) (node (lf 32437673615379) (lf 103916399583387) (lf 778331) (lf 10469810204)) (node (lf 1466531) (lf 11953940565911115726914) (lf 1941613) (lf 11677859886))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 8781650092566125297862) (lf 68727262117948)) (node (lf 12013723795) (lf 1482805) (lf 118211661586583) (lf 100065222246416)) (node (lf 121506840682651) (lf 68723839311925) (lf 1859683) (lf 13825064990)) (node (lf 1026919682631073954) (lf 98531217821732469624815622) (lf 62129454063665) (lf 133053121708086))) (node (node (node (lf 918828891648401546) (lf 16241279077) (lf 918828891648401546) (lf 918828891648401546)) (lf 131403384971431) (lf 114912858316945) (lf 3293453)) (node (lf 17044108140563) (lf 65424767508531) (lf 8120901657) (lf 85772107743256)) (node (lf 1318945) (lf 4362592303) (lf 65427989127207) (lf 12483584058)) (node (lf 2751782921) (lf 14564335817) (lf 134156727894194) (lf 12483264570))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22a614c829f0f55 0x22a436e82970dc5 0x11c42a1844e9153 0xea41d785849157) (w 0x6cc0dc8586875f 0x22b61ff83d28373 0x22be23483f708c9 0x9b2458c61f0b09)) (q (w 0xa541cd48b3810a 0x22de27f871a916b 0x1c7a45cc3530731 0x28a45dc89f09fe) (w 0x11fc23248bd80be 0x22de45b8890917f 0x144a460c137068d 0x14241e948c387fe))) (q (q (w 0x163c30f86408a13 0xdfc1be87a6918b 0x23262a2855c918f 0x11ec37948cb8322) (w 0x11ec36b48cd911a 0x187c33348cf8eda 0xecc1db85b491a3 0x235621c88ac91a7)) (q (w 0x12041e948d788ce 0x112c1e948d988fe 0x1a8c36686c491b7 0xa222e6c3bf0b9a) (w 0x7c418948dd846a 0xb441a248df820e 0x238e14b839a91c3 0x239643685270e8d)))) (q (q (q (w 0x239e3a982350ead 0x1572474c1030621 0x1eaa475c47b033a 0xe2c3ac48ed870a) (w 0xdf43e348ef8f92 0x188442c48f186f6 0x18ac43048f38c3e 0x1f8247ac8f31122)) (q (w 0x1f4247bc6210c5e 0x23e647b88610c46 0x1f6246bc8d708d1 0x224247dc61f0c46) (w 0x23f647d87e10c5a 0x23fe29f85450ec5 0x1ea2480c22104d9 0x1572481c37f06f6))) (q (q (w 0x24163f687fd09e2 0x6231fc63f0bcd 0x21a2483c1bf05aa 0x1b3c34949098c3e) (w 0x1a4e0e582c10d02 0x1972485c29704d5 0x178a486c60b06ae 0x7d2487c2930b2e)) (q (w 0x163c2c44911806a 0x191a489c61f0b13 0x1842dc49158b1e 0xd344604917850a) (w 0x24661aa83969183 0xe6248dc50b0ca5 0x1e2400c491d8702 0xdec1cc491f9042))))) (q (q (q (q (w 0x248e2a2855a9243 0x62492c3830ead 0x52c3c6c8250f1a 0x62412c7ef0292) (w 0x62493c7a5107a 0x623c1c8030f06 0xdda3bfc7e90efe 0x24a61d183a704b2)) (q (w 0x1a2c1df86750d51 0x142628285089257 0x53a496c5db0cd5 0x1eaa0a7c151001e) (w 0x620a8c8050bb6 0xae419a478f8f1e 0x218c31088a6925f 0x213c31187ce9263))) (q (q (w 0xdec1c387589267 0x201c31787c8926b 0x1d543178760926f 0x1f343bd80189273) (w 0x24f611482849277 0x218249fc2a10749 0x250640387d10636 0x193a4a1c62f0fc5)) (q (w 0x8340ef49458a16 0x2526108864c928f 0x72c34b86d10d05 0xd9c15281de9297) (w 0x1f1c3eb877b0f4e 0xa840ef477b84b2 0x253644487a50f8a 0x25364a682a50f89)))) (q (q (q (w 0x1e2642b878903bd 0x77a4a7c69f077d 0x1ff23d2c8890f4a 0x1dc24a8c7ed0c42) (w 0x1dc24a9c7610c42 0x255e3aa89558c46 0x19d60e586750d15 0x1a2e119809f0511)) (q (w 0x1d524acc05d0511 0x9441a2495b86fa 0x251a4aec3690742 0x193c32985790c26) (w 0x18c1a249478376 0x1fb24b0c34712bf 0x6fc18a49638a82 0x8d414149658376))) (q (q (w 0xec41da84e892cf 0x25ae1c487aa92d3 0x20524b6c2350b71 0x205a4b7c8170c3a) (w 0x20524b8c7c90c46 0x1c7a4b9c8070c4e 0x15042ad49758bce 0x25e6247851892ef)) (q (w 0xbd4260816b01f5 0x25ee1d883e682d7 0x5aa4bec2ef061d 0x53c034416b81ae) (w 0x1d4c1c387a892ff 0xe341c287569303 0x15343a949839302 0xd4c3a649858f62)))))) (q (q (q (q (q (w 0x1a2c00c498786aa 0x26262ed875d0eae 0x262e3ac837f0ea5 0x262c1c0838d0f55) (w 0x1da42c4876c9317 0x26361c0839a8b13 0xd224a5c94b0659 0x2566334823312b2)) (q (w 0x263e3bb87af0031 0x25964b489650031 0x1e1e40e87870031 0x25a63b785610ed5) (w 0x16224c8c2f101f5 0x17f22c4c7710c3e 0xa124c9c5730af2 0x9ba4cac09f0466))) (q (q (w 0x125c2714997871a 0x6ec0fa49998a0a 0x7ac15282869337 0x18ac312885e933b) (w 0xd9c1618344933f 0x15d42bc864c9343 0x269616783109347 0x10e424449a78206)) (q (w 0x26a6233846907fe 0x4c03285b90ad1 0x1ecc27887c28ad3 0x94c13085b89357) (w 0x15dc22185d4935b 0xf241e68488935f 0x26c630386448913 0xcda4d9c365072d)))) (q (q (q (w 0x19124dac35b0442 0xafc19a49b789ea 0x16402f80c49373 0x26f62e085a69377) (w 0xd1a4dfc58f0bc1 0x170432d49c1859e 0x2716145826c9387 0x271e23d82990bc9)) (q (w 0x9c24e4c35b0cc1 0x88413849cb842e 0xd2c129823e939b 0x1b3c33649cf868e) (w 0x27460e580050d02 0x162a4e9c6070ee1 0xd3432e458b83c2 0x274e4e9877293ab))) (q (q (w 0x19b6337866d0009 0x8fc1b482510741 0x181c32f466f8486 0x27662e0866093af) (w 0x9024edc03308cd 0xa2c1cc49dd84a2 0xc6418d872293bf 0x7ce0dd81f293c3)) (q (w 0x1f0a4f1c3770741 0x21024f2c7fd0442 0x197a4f3c53f0a86 0x79413849e9869a) (w 0x7042b9856693d7 0x27b629a865a8acf 0x27be03180650b79 0x16f24f8c5bf0cb9))))) (q (q (q (q (w 0xe6a4f9c05f00c2 0x79418149f58636 0x27de23d85e68607 0x9b24fcc5bf0bc9) (w 0x79413749fb8532 0x27fe080830493fb 0x280612982590509 0xcda501c2090509)) (q (w 0xd341cc4a05869a 0x1a7c36786b4940f 0x1ab636786ac8d3f 0xd2c35ac1bd139d) (w 0x1efc14a86f6939f 0x282e13382971413 0x9aa504c8a91411 0xc7440b4a0d8442))) (q (q (w 0x7e62ed81f8941f 0x13a2508c5c10bc9 0xf4a509c031006a 0xd42304a158972) (w 0xf8c2744a17805a 0x286e11087e49433 0x190a50ec4b307a5 0x74c1594a1f8c0e)) (q (w 0x193c40b42b3856a 0x28862c68652856b 0x194a511c58f0bc5 0x17042f04a258422) (w 0x1c3c3828018944f 0x28a617783a28e0b 0x186a515c5d90ac9 0x73400c4a2d85ee)))) (q (q (q (w 0x28be20083d2839b 0x179a518c2d10629 0x16343264a338b1e 0x28de14c826e946b) (w 0xd2251cc2d10695 0x24ac0e54a3b86d2 0xe9c12c83a29257 0x28fe302865e947b)) (q (w 0x193451e82110561 0x166c3254a41874e 0x15962b985649487 0x11e0eb804707a5) (w 0x14e629c83cd0a75 0xc4229dc47b0ab9 0x12fc2fe4a4585a2 0x29262798558948f))) (q (q (w 0x292e086810f0031 0xcd2526c2d10c05 0x199a527c38706aa 0x14fc3334a518c3a) (w 0x2956238845094a7 0x1f8a52bc1a50745 0x51c28d4a5986aa 0x104409d851a94b7)) (q (w 0x16a620885a894bb 0x297e17982f70689 0x191a530c4730ab9 0x132531c58f09fe) (w 0x299606780cb0046 0xa22533c5250a35 0x1192501c5db1406 0x1eea534c06500ba))))))) (q (q (q (q (q (q (w 0xb442ff4a6b91a2 0x164423c85e094db 0x29c623885e094df 0x17f430182f30c35) (w 0x29d6292865a94e7 0x114253bc6050f8a 0xd2253cc08708e6 0x140c3274a7b869a)) (q (w 0x163c5384a7d8c22 0x2a06293855894ff 0x1efa541c18b0ea5 0x1a2542c8b10b1e) (w 0x8e451c4a8780e2 0x2a2e237855c9513 0x1562546c4ff0ab1 0x18ac3334a8f8a4a))) (q (q (w 0xe9a549c7bb1523 0x16342c24a95855a 0x2a66104899a952f 0x156254dc3db0999) (w 0x3741884a9d8a6a 0x2a860f7830e953f 0x295a551c1ef0625 0x1aa41df4aa586d6)) (q (w 0x2a9e01e812a8d53 0x1efa554c38b0f4d 0x175c3354aab918a 0x2a1654287ba955b) (w 0xe5a4ffc38b13fd 0x2ac61aa8aaf833e 0x155a559c46b0ab5 0x63c2ae4ab58a4a)))) (q (q (q (w 0x17f42d5866a956f 0x241a53bc5bf14ee 0xe2c3334ab98472 0x2af655587ba9577) (w 0x2afe1ad813d0669 0x138a560c46b0bc1 0x1562561c4e10066 0x51c5274ac5833e)) (q (w 0x1194017845e949f 0x2b26308864e958f 0x1eaa53fca7f0f85 0x158c5424acb918e) (w 0x119c35d83d50d7a 0x1b741df809b0d4e 0x11ac23c847b08ee 0x158e3db87750f5a))) (q (q (w 0x138235ecabb0ea5 0x196a3bacac307ca 0x1f142fe8a858c0a 0x117c56383e6959b) (w 0x11ec0c7855a959f 0x6404b87530dba 0x1ebc3bb8465158e 0x28d42f04ac78a7e)) (q (w 0xd40198312946b 0x2b4e542860095a3 0x1af256ac4710bc9 0x1eec3d3862d0a7e) (w 0x2b66275855695af 0x26fc3e14adb8c9e 0x153c1f38462937f 0x260c54843e78cd2))))) (q (q (q (q (w 0x2b7629f854f0f66 0x1ec42388a3514fd 0xb4456685f715ba 0x1eec3df85bf15ae) (w 0x28d653b87c50a4a 0x2b4a53bc4eb0ab1 0x1f142df8525146a 0x29fe018899a946b)) (q (w 0x1e9a566c30f0622 0x2b4e4c1838b05a2 0x162e315858b061d 0xc3c18881d514fd) (w 0x28d651a87b494ff 0x16ac2ff85f915b5 0x1ec42388a850cd6 0x1efc51a85bf155a))) (q (q (w 0x2b3c24d8ac68b57 0x14942d54ac78f5e 0x193a2d5c53f0f8a 0x1ec256bc4b1096a) (w 0x2b762eb8adb94e2 0x149456e8ac715b5 0x28d42df84430f8a 0x1efc2d587c30b1e)) (q (w 0x2b045674ac78f76 0x125453887b10bae 0x1f0c2c78ac707a6 0x1ebc3dc87bf0b56) (w 0x16ae3dd8a350b7e 0x145a560cad71469 0x158c3df4ac78a7e 0x1ec420e80190bc2)))) (q (q (q (w 0x2b043e1858f14e2 0x168c2f487770f7e 0x126425185ad0b7e 0x1ee43d7843d07a6) (w 0x1ed42d587bb146a 0x158e23a85e08933 0x134432785f90621 0x1ecc3e187a709ba)) (q (w 0x28d4315861f0c5a 0x26fa2d5c4990f76 0x149432d86050c9e 0x1ec43da84710f8a) (w 0x28d42df854f09a2 0x16b63df84990f76 0x260c1c58a450f4d 0x127c07086670ea6))) (q (q (w 0x126429e8a350f5e 0x26fe1e685ad0b56 0x5fc0c883a50f55 0x97413085591583) (w 0x14f43dc85250baa 0x1aec3644acf8ea6 0xba41df860f0d4e 0x1784320864708ee)) (q (w 0x26ac567858f14de 0x12d43da864f0f86 0x26fc1e984a30962 0x1ee43db87ad0b5a) (w 0x28d42df85e90f5e 0x16ac3df84990f76 0x16ae23885568933 0x17fa2d6c0e10621)))))) (q (q (q (q (q (w 0xefa4dfc613058e 0xb423346a38d46 0x2b3e2928ac6946b 0x2b6256bc1370a31) (w 0x14fc55a4ad988e2 0x1dd427587c5156b 0x1efc3d884710f5e 0x14942ad4adb8bae)) (q (w 0x1ed456d866a95bb 0x2b7e316866695b7 0xc42570c1470671 0x51c19c8ae38572) (w 0x1ed43a98a450f52 0x1eec31687a70cc6 0x251c1874339842e 0x193c11885f715cb))) (q (q (w 0x16e419c84d71496 0x12643d787770b6a 0x1eec31687a70cd2 0x291452d87a88673) (w 0xce4206841b1496 0x14f43d787770a4a 0x18b43d387b50ea6 0x251a19cc7c50f76)) (q (w 0xc3c4ae8ae789ae 0x260c4c582d10622 0xce455d87a70cce 0xf4c56d853d0ea6) (w 0x1af219cc7b90f5e 0x15043d387bb0c56 0x162a35ec3390f66 0x260c52682d10abe)))) (q (q (q (w 0x2b6e10685a08b17 0x162c3334ae98ca6 0x2ab43d883db0b17 0x1ecc2a087bb0c56) (w 0x180235ec6bd0672 0x2aea575c613058e 0x2bb63dd8abb8c56 0x1442549ca930f65)) (q (w 0xc44a38019134e 0x8bc11c8311061e 0x1e9c549898305a2 0x105c3a985b915da) (w 0x1ee43d783d30eee 0x19a429e87b30932 0x2aec2c587a695db 0x2bb43d883db0ea6))) (q (q (w 0x1eec19c87b30c56 0xefa19cc6bd0a7a 0x14943da458b8d4e 0x199a35ec5ab0d4f) (w 0xf6c4584abb8a96 0x2bb608583109163 0x187c55d4aef85a2 0x75401881f495e3)) (q (w 0x180430d830f0622 0x260c1c587a705a2 0x1ee43bb875315e2 0x1ed419c87c30f76) (w 0xce60c5855883eb 0x1142579c1910ea5 0x21c2294af5810e 0x1a7e34f83be95ef))))) (q (q (q (q (w 0x22aa57cca970c95 0x29f40fa4afb87b6 0x2bf63158aba94fb 0x1844300875315a6) (w 0x1eec53e87b303ea 0x26ac5554a7d8f6a 0x1eec3d78aad0eea 0x12ec3028a7d0f86)) (q (w 0x171c2f04aab83ea 0x1ec435e87be95ff 0x1af63e284eb155a 0x1ea2569cad30ea5) (w 0x163c4584b018706 0x1ec43ba87bf0f66 0x1f0c3dd87af0bae 0x2aac2fe855f14fa))) (q (q (w 0x261235ec66b0d7a 0x108235ec6bd155a 0x22c62db85b500ce 0x14a62e385290cb5) (w 0x1eea554caa90ea5 0x2bc65698aab95e2 0x1f0c30087b50ea6 0x26ac55e4b0394fa)) (q (w 0x29f43e18b030c0a 0x1f0c57886009357 0x2bb43834abd8ea6 0x16ac1c584ff0f4e) (w 0x14943a987bf1556 0x2bc61a683a09557 0x2af42fb8aab0f89 0x153c3d887b51162)))) (q (q (q (w 0x1af429e86691356 0x7d41e68a7d0f86 0x8ea0fac4990f5e 0x22aa35ec33b04a6) (w 0x4ec28c48ab87aa 0x292c1188ae49163 0x18b43e187a70622 0x1eec3d787770c3e)) (q (w 0x1ebe18c839a8eef 0x26ae1888031061d 0x2642525c3b70acd 0xec42b3499181b6) (w 0x15960e085648acf 0x185a16dc1bf05b5 0xed424f46178af2 0x18662bc8618893f))) (q (q (w 0xb621f4c3b107d1 0xed425042d9837e 0x8ee0de823a8943 0x90211ec1bd0479) (w 0x6f411f4241837a 0x10861d98420847f 0x7da24ec3b50939 0x6fc16e41f78376)) (q (w 0xf961d883e485bb 0x186a16bc1bf05ad 0x6f4121461b8af2 0x108e1d984228487) (w 0x109220fc3b3083d 0xecc46a44258766 0x167e2ba859e91ab 0x16822cec5750b39)))))))) (q (q (q (q (q (q (q (w 0x15dc2ea45a18aea 0x17462bb85d08bab 0x28222e9c5770ba5 0x6ec0fc4a09871e) (w 0x27760de89dc83f3 0x28b2515c1c11455 0x6fc35e4a2d897e 0x88e0da82228d7b)) (q (w 0x183a488c1bb1221 0xea41ef460f8ae2 0x10561d5841487bf 0x892209c3ab0825) (w 0x15b42cc4225836a 0x18362b8860c8b33 0x172a160c1b70581 0xeb424945cb8ade))) (q (q (w 0x7a60d981e88927 0x26524ccc1051331 0x153c50c49958bb6 0x29f60838aa29433) (w 0x19ba533c53f14cd 0x6dc349466f837a 0x1a4e3a88988836f 0x13322b4c1c10ad1)) (q (w 0x150c2ae49898a82 0x29862a68a609547 0x1462555c53f151d 0x153457b4abd8a7e) (w 0x16262c4876895cb 0x2ac257bc62f0ccd 0x19c40024ab186f6 0x1633980048ce3)))) (q (q (q (w 0x72a339c6810395 0x1a140e546818d06 0x1a1634381ca8d07 0xefa0e5c6890395) (w 0x1a941df46878d42 0x1a2636786aa877f 0x1a3a346c6cf0d19 0x1b44340468f8d9e)) (q (w 0x1a1e36886868d03 0x1a0a33bc6cd0ced 0x1b3435146838d9a 0x19e636386788d43) (w 0xefa342c6c70d09 0x1aec33d43bf8d8e 0x19fe35d867e8cf7 0x162a338c6bb0ce1))) (q (q (w 0x1a7434a458b8d76 0x1634e80048d2b 0x620ddc1bb0031 0x70400c41d183a2) (w 0x6f60de80188383 0x620dfc1bf0031 0x1d4400c41cf839e 0x1a8e3c980188d3b)) (q (w 0x62352c79d0031 0x1cac00c46ab8f32 0x1b1e3d080188d77 0x62366c7950031) (w 0x2c0ef40198db6 0x4600881de8017 0x77a00ac01503bd 0x209c3c741df8f0a))))) (q (q (q (q (w 0x15961db85648d9f 0x28b2368c5731455 0xedc0e046db8af2 0x77e41381de8383) (w 0x1a8a34ec75d0d39 0x20d435246a39056 0x1aae41886aa8d4b 0x1b1a35dc7370d75)) (q (w 0x20b436646c79072 0x6637380188d9b 0x29521c2c3851369 0x152c52d46e78a86) (w 0x15a603185688e57 0x298a39bc18f14c1 0x258c48247518c3e 0x133c0bd84548f0b))) (q (q (w 0x39c2ff478f8a3a 0x4400581be8f27 0x17f43c9849e8f2b 0x1e6620885168f27) (w 0xd1a3cec063047d 0x230428c47a1829a 0xd5449048278cbe 0x23060a38334905b)) (q (w 0x1472482c3770745 0x12cc52349638822 0x17fc25a8602936b 0x28b619383969457) (w 0x2972523c3630ce9 0x38424f4a558a56 0x298623a8af494b7 0x4400a800b131d)))) (q (q (q (w 0x2bd6245860094c7 0x2c0e086810f131d 0xac42fc8209061d 0x29061d38a3d1482) (w 0x1ad616886b51471 0x1462582c6290ccd 0xdac1d14b07827a 0x2c2e1b2865e9613)) (q (w 0x1752586c5bf0b69 0xb40dd4b0f84ae 0x26c630e89b09623 0x2312360c58b0d81) (w 0x170432e4b138c0e 0x2c5e208844e962b 0x2c662e485c71255 0xe9c1d182590561))) (q (q (w 0x2c7631386669637 0x193a458c52b1161 0x39c2d64b1f8c0a 0x298e3dc8a629643) (w 0x1e62249c69f0925 0x84c099469f8916 0x2b6656c87be9647 0x139c27080e10941)) (q (w 0x172e36285ca964b 0x17ba362c17f0ab5 0x122c28c4b278abe 0x2cae53587c29653) (w 0x190432382e90c1d 0x190608584e68c1f 0x2cb6217842b089d 0x1d4a597c3250395)))))) (q (q (q (q (q (w 0xdc40084ac19582 0x2cce21f80c69663 0x10ae21a842b0b49 0xe5a2d2c6750d85) (w 0x181c4e146c38322 0x2cde238855c966b 0x186a53fca7f0c35 0xc743a84b3985ee)) (q (w 0x2cee032834a863b 0x8e459ec14b0691 0x18f631e865e967f 0x16f42da822f0ba9) (w 0x4cc0b581349683 0x8bc1a4416b8746 0xb441874b4386d2 0x2d1e2088450968b))) (q (q (w 0x1b2a5a4c6210ccd 0xa2c1d04b4b8cea 0x2d3e29a855a969b 0x16d42de8447161d) (w 0x1a0c3488222961f 0x1a4631286668447 0x193a5a8c4710ab5 0x140c1e94b5389d6)) (q (w 0x13b42ab45038a0e 0x14341e94b558a5a 0x11044564b578a1e 0x186432748ad8972) (w 0x2a8e2758aa296b3 0x1382586c40d1619 0xb3c18a48ab9156 0xdb4161834696b7)))) (q (q (q (w 0x2d7e17b861896bb 0x2d863e086910f75 0x2d8e2d081d50c31 0x289a5b2c59b14c5) (w 0x2da63df8b6788e2 0x1ed456cc52515b1 0x2bac1188b6496d7 0x2d9626e8b0303ea)) (q (w 0x2db60fa83fb09c9 0x2d945b685fb0621 0x2a245814b658cd6 0x4dc0a38b6d0f52) (w 0x1d4c28b851b0916 0x7d41fd84e09607 0x2db6309864e83eb 0x10342da8b650b71))) (q (q (w 0x2b042ad4b039606 0x1efc12e826108e2 0x2c0c24c83c70baa 0x18b43d387c50a4a) (w 0x1ddc51c44998f76 0x1eec31687a705a2 0x1ea40a387528eef 0x122c28c81370eee)) (q (w 0x2dac24c866903ea 0x2cac5b087c50a4a 0x7d431587b283eb 0x2dac59586530f76) (w 0x1f120fac7b50f8a 0x1774335449995b2 0x1ea60a38a668eef 0x2b062c68b690f79))))) (q (q (q (q (w 0x1efc4e1c5251385 0x1f14560864b0c0a 0x7d424c8b2b0f7a 0x1266168834683eb) (w 0x7d633381f50f69 0x2b0630982cb0c01 0xe8256cc0790189 0xb445664b0386d2)) (q (w 0x2d9656f87a69657 0x8ea5b4c6050c99 0x25c4c74b6b84ae 0x10043254b6f8136) (w 0x11ec0cb855a96e3 0x2dd617b834696e7 0x2c925bbc0290261 0x11925bcc3c907c2))) (q (q (w 0x3cc0744b7b80be 0xa6c14e867481e7 0x2dfe206846496fb 0x18325c0c1a70745) (w 0x266a5c1c58b0d92 0xc4c09983e30086 0x142c0bf810b09ce 0x2d945c2ca830e0e)) (q (w 0x2a4c0fa87b10f76 0x15642ab847b0dba 0x2852549c7c30f7e 0x29ac5494a158876) (w 0x2d2e5a5860c9527 0xbb617684ab1705 0x2d96330865b08ee 0x138a5c3c3fb08bd)))) (q (q (q (w 0x17f25c4c49b021a 0x2e3624a8b8b8c22 0x1eac0858a4109c5 0x2a0c5798b850e0e) (w 0xbb432d4a4182fe 0xfbc5b242ed8cc2 0x1ef42e08a410ab6 0x18ac3d387b3155a)) (q (w 0x17a43d687b70c5a 0x1eec3e184eb0f7e 0x7d43d887c50cce 0x22fa3d6ca9316c2) (w 0x29ac3d64417882e 0x1ede17782d68f5b 0x287245fc2d50695 0x2bf43dd4a1d8876))) (q (q (w 0x1ed43a9854f0f66 0x7d63d681f50f62 0x17ca3d6c17f0745 0xae42ff4a418572) (w 0x7d435387c494d7 0x2a0e25884a083eb 0x183a549c6050be1 0x19aa307c58b0d92)) (q (w 0x11ac46446c98a9e 0x2bf629d86dc95e7 0x199a5b0c48f0995 0x241c1a34b6591ea) (w 0x2e3e15c830e970b 0xe9a5c8c5270a35 0x12fc5af4b938422 0x2e5e23d8b4e972b))))))) (q (q (q (q (q (q (w 0x1cb25ccc36b1305 0x2e765cc8b9b953a 0x260a5cfc4710bcd 0x5fc5ce4ba186ce) (w 0x2e8e25d8618973b 0x14d432f4ba58c9a 0x5fc0d38afc974f 0x2bf61d1817f1736)) (q (w 0x19825cccb9903e9 0x8241584b9b8a6a 0x13ac57e87be9753 0x1b740cb853a95fb) (w 0x7d45d08a63055a 0x2e6439684eb04b2 0x2e862af85869733 0x2bf45cc8b9d074d))) (q (q (w 0x1f1427587bf03ea 0x182c3048b1895fb 0x2e6621f807e9633 0x1b745cec47b0ab5) (w 0x1cb415681851757 0x260c1b3836b14c6 0x1a9c1d382590ea6 0x2eb63df81f50746)) (q (w 0x1f145d6817f0ab1 0xc3c087899a975f 0x13cc16187b30622 0x6a4155870714c6) (w 0x8442ad847b0dba 0x260c1c587a70ca6 0x1b760bf81f50ea6 0x2eaa3d3c58d0bcd)))) (q (q (q (w 0x1f0c27f87070352 0x5fc1d086dd0e0f 0x1ece58f865e8dbb 0x2ebc38386dd069a) (w 0x2bf45d6817f0f7e 0x1a9e3e286a70f8a 0x1b7623d819d0ab5 0x1c1e01880e10375)) (q (w 0x1f8a531c3e309cd 0x8cc1a44afd8a4a 0x2eae10b826c963f 0x132622984c90ab9) (w 0x2a743974bad8cce 0x2ec619387e0975f 0xd2a5d9c5270ab5 0x18c0de4bb5846a))) (q (q (w 0x2ee627f8aaa976f 0x1f4a5ddc1950ab9 0xa7c1cc4bbd8a4a 0x2f0627b892a977f) (w 0x197a5e1c2970731 0xba61af839705d2 0x2f161a7831f072d 0x2f1e14682910395)) (q (w 0x24ea5e4c1830731 0x2f2e3eb80150022 0x155a5e6c18f0a75 0x149c55e4bcf88f6) (w 0x2f2e0058bca97a3 0x2f4e25d84b10bf9 0x20b25eac099050d 0x11a25ebc1a1052a))))) (q (q (q (q (w 0x12c424f4bd9813e 0x280c0fb828897b7 0xa1c4ee828897bb 0x296e2588a5a93bb) (w 0x10825efc4390845 0x2f862de85b7087a 0xe8a5e5c7d71795 0xb541a34be386e2)) (q (w 0x2f9e1c0866697cb 0x2fa61b983711795 0x2fae0ba80d902f1 0x33c109840914c9) (w 0x26c04b893a97db 0xb2c30985fe97df 0xd24071834497e3 0x2d863138b6097e7))) (q (q (w 0x5c40b9825f00fd 0xe1609e838497eb 0x1c9a5fbc4110a35 0x8842d34bf9832e) (w 0xf8c04d846097f7 0xf8c04d846697fb 0x30060f0826e97ff 0x2d8e3298b630c9d)) (q (w 0x300e14481e10b11 0x301612c82ef06f1 0x139a603c30b0695 0x37c0df4c099506) (w 0x17f417982d69817 0x2f7c2334c0d8c06 0x303e1fc83e497bf 0x2742608c4e909c6)))) (q (q (q (w 0xa7c4164c13848e 0x6f40dd8288982b 0x306614b886c982f 0xf8c50c84b109cd) (w 0x27e623a89f89837 0x2dae2de8b6b0b69 0x193260ec0290265 0x78c4e84c1f8b42)) (q (w 0xbcc32641e783ce 0x308614c86e093a3 0x308e329858d0bc5 0x1eba612c9a31109) (w 0x16342c34c27852e 0x30ae2b085869853 0x30b620283fb09cd 0x1a2617c2210665))) (q (q (w 0x303a618c25704c6 0x303e27484e3005e 0x9b2619c2610ba9 0x7841354c35852e) (w 0x2dfe2358b7e986f 0x25ea5c7c1e1171d 0x15842f74c3987f2 0x16dc21e85bc9877)) (q (w 0x30f62688792887b 0x17f42d98c3f8cd6 0x27ac44645b397a6 0x24c36b4c418fba) (w 0x2143744c438112 0x30fa621cc430ebe 0x6b261fc5fd17a6 0x33403d87930a16)))))) (q (q (q (q (q (w 0x7d2622cbd30192 0x31146214985930a 0x11c45dd4c458106 0x30d45ddc70d0e66) (w 0x64454e4c3589d6 0x1d7c40288510e72 0x210261ac4eb186a 0x1562623c8511556)) (q (w 0x5bc225817f0a3e 0x142c07c8c3500f6 0x114a624c8ff09d6 0x31243c94c4b87b6) (w 0x31140ea85ff01ce 0xf4c2d082130422 0x17f41da8bd3080a 0x11c43744c498aea))) (q (q (w 0x179a626c5e708f6 0x22a41364c4f88ea 0x262c4c28c451892 0xf4c2d082130422) (w 0x17f41da8bd3080a 0x26146228c410aea 0xed45e983d31316 0x84410985750bfa)) (q (w 0x1f224c2c4050b42 0x2612463c8c712d6 0x16cc61f85d70b5e 0x8d41a0833b0742) (w 0x75416b8211042e 0x17f407384050b42 0x2aac43645b38bfe 0x1d524c2c8a112d7)))) (q (q (q (w 0x261261fc38d0712 0xde2622cc4714e2 0x3112624c171074e 0x111c2248c4902fe) (w 0x2cdc4c24c458b7e 0x5fc4c2c4eb188e 0x16ec21d843f1892 0x142c4f380f9188a)) (q (w 0x163427583490f26 0x75416b821103a6 0x175c2ff80e70b42 0x2f4c20283d3087a) (w 0x31162ba85fd076a 0x10f42eb89e71309 0x2f4c20283d30b66 0x26162ba85fd076a))) (q (q (w 0x29c0a6807b019d 0x1db2623c17f00ba 0x31265048191189a 0x31244098bbb1009) (w 0x33401b81cd167e 0x142c26a84d3188e 0x2f4c27583b50f26 0x39c0ea82d7067a)) (q (w 0x2eee0bf85ff0bfa 0x311e3ac818f0dc5 0x2b6c2c68bbb1309 0xcf41d085d70426) (w 0x39c0ea82d7188a 0x17642d082110bfe 0x10141e985b3087a 0x15d42fe83b517a6))))) (q (q (q (q (w 0xc0c0fa45b391fe 0x231c1c486a68607 0x1932181c62d0606 0x4e439c45b38b66) (w 0x4e43a349858ebe 0x17f25ddc7f90eda 0xc0a61ecbd3187a 0x223438f88130632)) (q (w 0x20c4638c350fba 0x2b6c10880370742 0x3e40bb803f0c9a 0xcec1a0822f0f2a) (w 0xed415c8bf11572 0x19ac2ec85ff01ce 0x17f426984d50a16 0x11041e7848713ce))) (q (q (w 0x10e42dd8217088a 0x2f4c3c984830886 0x16cc1ff8c3d155a 0xb5c0ea8c1e807f) (w 0x7d43538aca8607 0x17644f38303007e 0xffc61e866b155a 0x17fc2fe80e70b66)) (q (w 0x1f4c3178852807f 0x1da457d875e8607 0x294a220c7610eda 0xfc32745b38c5a) (w 0x11c414b8804807f 0xd224f3c5e10bc6 0x2ae621e85b71866 0x1d62565c3ff16e1)))) (q (q (q (w 0x2e4257dc8050126 0xaa440a4b718cca 0x2c3524b918df2 0x2a619c8810022) (w 0x30ca61ac2a50542 0x1e5261ec2a50542 0x902622c2a50542 0x1d9c00a4c4984a6)) (q (w 0x44005877e989b 0x2c3c64c518fe6 0x24943aa4c538022 0x2c061c48b00924b) (w 0xa0a62ac6650a35 0x4400581bd0376 0x1d9c0084c5783be 0x1d9c0054c598d3a))) (q (q (w 0xe2c626cc4d18b2 0x19942ad4c599796 0x317629387d298b7 0xa14141805d1621) (w 0x317e2478abc9623 0x31861c583870f8d 0x2492628c01518a1 0x10445b84c6198c2)) (q (w 0x2aa661f8aa898c7 0x2c4261fc1df0379 0x5462b4c6597e6 0x3196632834898af) (w 0x1d9c62b8c67844e 0xe044ad4c698eba 0x123c2f848ef91de 0x11d4508495b8ec6))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc4e9864298d7 0x190e3b8866305a2 0x2c00880150f05 0x41c18a4c6d901a) (w 0x14ac51f4c6f83e2 0x31ce29a89d698e3 0x202263ac52513b1 0x163c50f4c778822)) (q (w 0x31e6239855a943f 0xd1a631c13d18c5 0x1f9263dc34b04a6 0x2c9c2db48ed91da) (w 0xf6c4034b278cc6 0x8ac4ee4c7d901e 0x11ec4254c7f8512 0x149c3a64c8188e6))) (q (q (w 0x1d444094c838a4a 0x321e332853a990b 0x1c52644c6d10bfd 0x23b2645c87109fe) (w 0x1d443fc48ed9206 0x1f941c187c89207 0x149c398438391e2 0x323627f88ea91e3)) (q (w 0xc52647c49b1821 0x17645f04c9183e2 0x32562928abc9927 0x2a3264bc22d0691) (w 0x14d44394c998a6a 0x156464dcc830e7a 0x11d40448452993b 0x1562044c66507b6)))) (q (q (q (w 0x6545464c9f8cca 0xd9c1d14ca18cca 0xe8c3bd83a69947 0xaa45ce86de8ef7) (w 0x329e1d388ee994b 0xa84654cca31899 0x23bc5548ca7054a 0x32963328ca4994f)) (q (w 0x23bc653838b0ef5 0x1dee5548267065e 0x1a72653c2a503bd 0x2b72655c93b0716) (w 0x8d46494cad88f6 0x327e2798c9e9927 0x16f246ec5d911b9 0x181457a4caf846a))) (q (q (w 0x1f4c1be880895eb 0x20641be87e29963 0x1f741c5876c9967 0x32de2e0876a996b) (w 0x44265cc6651931 0x2f5265dc4e31586 0x6f46268bd583da 0x32f63ae82270466)) (q (w 0xa0c04c80950375 0x32f63ae8cbd050a 0x1a722b1c5c10ac5 0xd2265fc099012a) (w 0x314038805706f2 0x75404a82810416 0xa02660c2a703a6 0x330e15381ed0132))))) (q (q (q (q (w 0xa9c34e83a71981 0x10042414cc19986 0xc41434cc58886 0x302c663c6690056) (w 0x31a2664c313061e 0x9742ec81d303b2 0x31c43b14c6984c2 0x39439387730c02)) (q (w 0xd3412c836f1622 0x1d7416883450696 0x193c2028ada98e3 0xf245744ccb8c9a) (w 0x2ba666586190976 0x1d8c666c5250cbd 0xfd400e803a999f 0x7433d81ca803b))) (q (q (w 0x92605780b10492 0x121624283c7090d 0xbdc52f8063068d 0x974141448785e6) (w 0x902668c66904ae 0x288a120c28700be 0x17dc5254cd3852e 0x335e022812c99ab)) (q (w 0x114c1fa801f0075 0x7e23980b10aba 0xc4a01dc9690bdd 0x123c5834cd989ae) (w 0x33764ab866699b7 0xf922c2c6250b09 0x337e2508b250012 0x33863b68a270ed5)))) (q (q (q (w 0xa12671c5250ec5 0x33960f8869d13e6 0x118a673c06502a5 0x1dc2230c4610cd2) (w 0x13ac231c4f10ca6 0xaac1088c4c99d3 0x33b61978c6099d7 0x1c8a677c4f11849)) (q (w 0x1c4a678c4f109e6 0xa941d34cf389fe 0x17e407382da99eb 0x10042d04cf785e6) (w 0x33ee2ec866a99f3 0x33c66788cf310c1 0x226a583c527160d 0x13cc41f4cf38822))) (q (q (w 0xbcc1874cfd8e22 0x25964b2891e99ff 0xe82680c4090191 0x1dd2681c66b04f6) (w 0x180a682c4e107f6 0x27dc36b4d078aca 0x1db414582a91a13 0x14944f48d0b8742)) (q (w 0xa0a4f4c58d0c0a 0x27a43b94d0d80be 0x13fc3b8864f0ca6 0x27a63b1870109d6) (w 0x17643b589d90ed9 0xc3c06f82da9a1f 0x27a449a4d118626 0x27a61978983070e)))))) (q (q (q (q (q (w 0x12c3b0840908c5 0x4bc09a81070216 0xa841548c4d05ea 0x13ac1d183a7054a) (w 0x31141158ce488c7 0xb1c2fd876b189a 0x1d7c3b184a118c6 0xc4c334854f01ce)) (q (w 0x1d8427384e50622 0xff4329877109e2 0x1d741e484090092 0x69439384eb0ece) (w 0x1d644c18463024a 0xe1c197892506f6 0x7c4025404993d2 0x494024831303d6))) (q (q (w 0x1d644c184630352 0xcbc49289e906f6 0x153c1f24049870e 0x13c43b084e509c6) (w 0x12dc261864f0ee2 0x4c40f889910792 0x12de27583130622 0xd34631cba70ee5)) (q (w 0x16343278d0b0c0a 0x1d842788ce90ee2 0x1c9c02484b70216 0x27a42758463034a) (w 0xdec1c38759124a 0x1c9a024c32f1306 0x6a40d286d7172e 0x42c3b0446382fe)))) (q (q (q (w 0x8441048ce90626 0xe9c1b98371189a 0xdc462644b78746 0x424099492586e6) (w 0x8dc48b49e98082 0x2e5e6868286922f 0xa1a672c61f0ed1 0x22ba685c211041a)) (q (w 0x1daa457c3c70846 0xfec3294d0d8716 0x194c6784d1389c2 0x8cc6054d1589d6) (w 0x9b268bc3470692 0x1494356841500aa 0xeac5aa8557129e 0x179c2f2856d0b8e))) (q (q (w 0x150c228845307ae 0x68436b405588e2 0x8d452f43d78322 0x11c450880548aaf) (w 0x1ab60c28a808b8f 0x2d563ee84710f9d 0xf4a68cc05b0101 0xab45e54d1b8c2a)) (q (w 0x23e43334d1d8556 0xd6c09c83349a3f 0x348e07a81349a43 0xbea692c0930f9d) (w 0x197c07582b90c0a 0x3ae1ad8157066a 0x1b42691cb571a45 0xed438346d1876e))))) (q (q (q (q (w 0x349e26a8a5a8e0f 0x2b6a5ccc05b1731 0x2745b74adb8aea 0x25b62ec896c96df) (w 0x2f8a623c3d7188d 0x6a454a4d29834a 0x28561d98a149a57 0x287200ec1ff0039)) (q (w 0x153c5ff41ff876a 0x2ff62a78bfc943b 0x306a3cac0150f29 0x151c5b04bff8a9e) (w 0x306e0878c908a8f 0x29722b4c5730ad1 0x152c4584a5d8a92 0x22c62a48a548a97))) (q (q (w 0x1a9a52ac54f16f1 0xdec5e246a791fe 0x2de62a28be686f7 0x344a48bc5d9122d) (w 0x264c5394bc58a0e 0x124e1d6849294e7 0x2f722b8c5711705 0xdf46134b838bb6)) (q (w 0x309e4d18cca97bb 0x303a648c1991539 0x7746914ccb8056 0x29862a68a609a27) (w 0x2c62691c53f0ab5 0xdf43d74b198ade 0x79e0d981e68f5f 0x1e3a696c37f11c5)))) (q (q (q (w 0x150c00f478f8a9a 0x29c00380a8803f 0x16dc0338420814f 0x77c3ca40a98b6a) (w 0x29562838a548f2b 0x2cda5a8c54316a1 0x150c3334d2f8a86 0x34ce2a486669a63)) (q (w 0x1d32516c19f1459 0x1fcc6284d35830a 0x28ac30d85fe98a3 0x312662482809a6f) (w 0x2a7269cc24d1255 0x11cc37e4d3b8cca 0x12469d4d3d90a2 0x350621c84209a7f))) (q (q (w 0xf3c6a1c5770151 0x266a6a3c5731a8b 0x139a6a4c2db0012 0xac1894d4b87ca) (w 0x2b2c56d830e9a9b 0x2b2e17b82ef0c9a 0x26226a7c0e50c05 0x3546024866301fa)) (q (w 0xc4a6a9c32f1305 0x18c5884d55984e 0x3566605830e9aaf 0x2a6e33286631535) (w 0x34fa6adc3a71269 0x23ac3804d3f82fe 0x69c0d286d71abb 0x19943b98d3f0e4e))))))) (q (q (q (q (q (q (w 0x356c49a8d3f8092 0x24b26adc3870eda 0x14ac4ec4d5f8a9e 0x16d4033823a9ac3) (w 0x16942cc4d638b6e 0x35961458a108b4b 0x6ea6b3c2c50619 0xaa436b4d6983e2)) (q (w 0x356c1c3847b126a 0x27c34e4d6b9aa6 0x2844ed4d6d8142 0x19c60149db8bb6) (w 0x136434e85a10ca6 0x33b41c3810d07c2 0x176c6ad8935054a 0x1d82601c3d51aa6))) (q (q (w 0x11941ea8c03099a 0xe1c332866308ce 0x276c07e85db0092 0xb1418744cd9aa6) (w 0x313426682791ada 0x356c6a982a50542 0xb1649a8ced070e 0x35b4266c1031ab9)) (q (w 0xaa436b80490cca 0x33b41c38d5b1aa6 0x309c2c44c03926a 0xc4c18881e105e6) (w 0x356c15282a1189a 0x33b46a98935070e 0x176c23383d50b13 0x35b26b7cd53058a)))) (q (q (q (w 0xb146b782791ace 0x354c15282a1189a 0x24d467683871ab6 0xbbc69f83a2858b) (w 0xa941508c4d0622 0x24d46768d5b1aa6 0x28443b94d3f870e 0x118420e876b1acf)) (q (w 0x356c6b5828b07aa 0x300e1c38d3f1806 0x262602486631311 0x262460184cd0d39) (w 0x33b4024866503e2 0x354c49a82a90dae 0xb142a787611ab6 0x133669f80fd070e))) (q (q (w 0xc3c16385470edd 0x1d8469f80fd099a 0x124162854f0ec6 0x354c15282a1189a) (w 0x24d467683871ab6 0x133649283a2858b 0x16224c4c3db0ed1 0x16261c3876907b6)) (q (w 0xe1c2c489891aa1 0x19940858d5c8b13 0x354c15486d70092 0x33b449a83871ab6) (w 0x16243b08d3f0093 0xe1c162875f070e 0xa2c5198768858b 0xe1c3b88d5b1ad6))))) (q (q (q (q (w 0x49c02485108b13 0x33e430a865307fe 0xe8c188830f184e 0x31342c482c51596) (w 0x356c6a982a50542 0x12649a8ced070e 0x12417987a70c99 0x31346b5828b0b12)) (q (w 0x356c6a982a50542 0x1752024c935070e 0x228a162c5b7087a 0x305a21ec88f0b1e) (w 0x30d40088589802a 0x185615082a503be 0x30d400880150d45 0x1b1a49ac2a50542))) (q (q (w 0x22140058011002a 0x2b2e52585b69313 0x300e42f860710c5 0x1261c380490ed9) (w 0x2e9a1c3c0dd0299 0x132676c76f13a6 0x13c469d4d3f8812 0x354e04e80c89aa3)) (q (w 0x315a6adc05d0691 0xd1a6aec36906ce 0xe3434e4d6b81ba 0x1e763ce83469adf) (w 0x35c61b381d91342 0x317a6b7cd6f131d 0x33b43934d738276 0x159469b4ced8ee6)))) (q (q (q (w 0x2a6a6bbc2d11aeb 0x14ac62f4a9b89ea 0x175c2db4d798276 0x2cac1048b449af7) (w 0x35fe2e085e29afb 0x221444086071111 0x249c3038c329b03 0x2c00880150d8e)) (q (w 0x240a64d839b02 0x30ae2c78c2a9b0b 0x2c00880150381 0xb0c3ca4d878ae6) (w 0x362e00a81ba9b13 0x18626c6c2a11605 0x181c44e4d8f896a 0x22c444a4d919142))) (q (q (w 0x2284436884b0e8e 0x14ac4384d938eda 0x7ac6ae4d958e96 0xe826aec3a10506) (w 0xd9c4d08d9784e6 0xe8419d8d5c9b33 0x1f6a6aec1d7054a 0x198c61d4d0d9a1a)) (q (w 0x1c9c1c5872e9b37 0x19945de855a9b3b 0x1b7c23d877b02fe 0x23bc6ce81a7196a) (w 0x316a5decc610ef6 0xe2c36b847b02fe 0x1dec6ce81a7177a 0x338c4778cb518c2)))))) (q (q (q (q (q (w 0x1f4a5decbbd0716 0x1dba62dc7630716 0x2c9c3ef4d9f964e 0x316a593cd9f0716) (w 0x2c9a6cfcbbd0a56 0xe82593caa90bb2 0x1940a64da1854a 0x1d7a6d1cbf30692)) (q (w 0x2d8a6d2c7cf0716 0x297c3274b63897e 0x16842008b869b4f 0x8d42ec8c64970f) (w 0x1dec0bf8b509b53 0x36ae6cf8cb518c2 0x36b61a683a111dd 0x36b415484630355))) (q (q (w 0x31843bd8aa90cca 0x2ef40aa88ef196a 0x28746d081f6977b 0xa1c38484f30fa2) (w 0x11ec36f809d0352 0x32942ac855b08d6 0x5fc3328bbd0716 0x23bc65a8c610ef6)) (q (w 0x36942ed8d9f069a 0x292a50ecaa91b56 0x31946228bbd8596 0x23bc630834517e6) (w 0x316a652c5731552 0x32ac45f813716e2 0xa0c48b81ed1496 0xdac1ce8c591b3a)))) (q (q (q (w 0x23bc3bd836906ce 0x10342ec82350b6e 0x2dc65548c6112da 0x2c9c32a8c5518b5) (w 0xae409b8c450596 0xd145f9834918ca 0x10341d9857316e2 0x8d42ec896d0b6e)) (q (w 0x2aa42df85c11a1a 0x2c9e4778cb518c2 0xedc1d983c31681 0xdac5cd8d9c9683) (w 0x32941624b7198ca 0x2d043bd82a1073a 0x31844778aa90bb2 0x2aa42ec8b4116e2))) (q (q (w 0x2c9c50e88ef18c2 0x32d463a8c5a964f 0x2c9e5938d0d143a 0x343450e89d91969) (w 0x2dc629a8b50943b 0x318459382351439 0x35c250ecd9f1552 0xab41558c4d1b12)) (q (w 0x2dca593c7670552 0xaac6544b738cca 0x118c5cdc3a7055a 0x315602487570cca) (w 0x31543ac836513b1 0x159a62acb730dae 0x1744d78461128e 0xc3c1a2834b135a))))) (q (q (q (q (w 0x8e420e85bd0b72 0xb4452545678bae 0x13c42de87710ace 0x1a743b08239083a) (w 0x269c27581070216 0x175c0248757143a 0x13c457487708acf 0x1d9c335854f0ec2)) (q (w 0x287416182d10bae 0xc4418980490eae 0x2b2a2b3ca1d0ace 0xb12565c98b18d2) (w 0x16d262cc2d11496 0x2d0c12e80650ad2 0xb4462c8acb1606 0x1243ab8239143a))) (q (q (w 0xe841a68cce8ad3 0x2ba44cd89d30412 0x1c2b485d91316 0xb443b782c30ece) (w 0x1dac50e80490eae 0x262c23181328ad3 0x15a434e81f1004e 0x269c27586650616)) (q (w 0x1243ab8a1d0e02 0x193c302895a8ad3 0x1dc43b0876f0cc6 0xc4c085876109e2) (w 0x13ac15c82d10ad2 0x31540248757143a 0x2cac57445698e02 0x19ac10682f70bb2)))) (q (q (q (w 0xd142a88ce90c9e 0x1a7427882390ee2 0xc3c57681070ec2 0x269c2b385690622) (w 0x1dac3b38a1d09d6 0x1243ab870118aa 0x65c5cd86d68acf 0x65e0cc875902fe)) (q (w 0x1d5c33285670ab2 0x237c34e45678092 0x159c3b64569934e 0x256e5a8876c8acf) (w 0x1243498b510ebd 0x1daa565c00f000e 0xdbc4e98b3f162a 0xb0c6c4876f15d2))) (q (q (w 0x7ac603831105a2 0x52c3b3876d1596 0x287402487570466 0x36241b783489597) (w 0x52c53d8aca980f 0x29ee02487570466 0x2a242ec8a4b1571 0xe443b689d90ed6)) (q (w 0x29ec0bf84b70eb2 0x52c3808a1d0466 0x159c39380490eae 0x262c0d284b68723) (w 0x1c9c3808a1d0722 0x2a943ab43918ace 0x311c29d44b78092 0x29ee3b686650dae)))))))) (q (q (q (q (q (q (q (w 0x3304565cc070695 0x8cc0a5800f0ece 0xdb41618342980f 0x29ec0d18c0698ab) (w 0x28741c884b71316 0x1c9c38080490eae 0x15a450e43918ace 0xe4438080490eae)) (q (w 0xe44552898a8723 0x1d5c38085670e4e 0x292c2dd43918092 0x1db433286dc896f) (w 0xaac1568d888acf 0x1b5c0d3839f0dbb 0x262c3b3836b0ace 0x29ee0248757143a))) (q (q (w 0x43c603cc9f0ec1 0x36240f78c598626 0x1d9c36e83a106d2 0x6540248757143a) (w 0x1b5a62dc3910e4e 0x1c9c62d8c9f96e6 0x262c3b6839114f6 0x159c0d386d694f7)) (q (w 0x2a62dc36b074a 0xd141b383691542 0x1d9c0248757143a 0x262c34e8a7b0d3a) (w 0x1b742b386d694f7 0x28741b5814b0686 0x262c3b380490eae 0x287436e8c9e8acf)))) (q (q (q (w 0x1db43b380490eae 0x262c0248757068a 0xe4453d85670e4e 0xe745cd8c9e9543) (w 0x1d5c2b387271542 0x262c3b683910092 0x106c281456794f6 0xc4c52581130b76)) (q (w 0x193c326820d168a 0x2e9a550c013000e 0x1dc45508b9b8c0a 0x16fc2e0876b1942) (w 0xd9c626876d0ece 0x2874024875706d2 0x198408b898b069a 0xe443938a7b069a))) (q (q (w 0x316c2b3898b0742 0xe4402487570ace 0x5241a145679316 0x4346034a7b86d6) (w 0x29ec39381950622 0x1d5c50e8567059e 0x159e4c583910092 0x4343b084f31a75)) (q (w 0xdac39381950622 0x1d5c50e82cf1316 0xc4450e4a7b8092 0x2874167834701ba) (w 0xe4453d80490eae 0x654584872694f7 0x262c024875702fe 0xe841a689d89543))))) (q (q (q (q (w 0x35c44ae8c4d0412 0x1243ab8a1d061e 0x301e3b5898b0eda 0x84464384eb0ca5) (w 0x2c9c3b88d890dae 0x1dbc1d08b3504a2 0x1d5c50e82d10676 0x1db43b587670092)) (q (w 0x159c550898b180e 0xc41884b278722 0xc42603c2d1168a 0xc40f78c5b9b12) (w 0x8bc34e8c59190f 0x1d5c50e8b270472 0x29ec55087670092 0x15621c8c3910ace))) (q (q (w 0x7c434e456799e2 0x16dc6388a4a94f7 0x1243ab823518d2 0x2df43544aa18bb2) (w 0x1d9c6c4830e964f 0x2d865b0876298b3 0x1a72634c4050b41 0x359c3b64c718132)) (q (w 0x1d7c23a876b193f 0x1db414585d90bb6 0x1a72650c2a30dae 0x2fcc02e83130056) (w 0x174c11a88dd0692 0x7ac0e980490eae 0x169a652c98b11de 0x32a63b585c112d2)))) (q (q (q (w 0x1db2655c2cf061d 0x11c45084cb58b1e 0x1d5c4ea88e09983 0x17643b585c10092) (w 0x28743b949d58eda 0x34009869c999f 0x34ee0168d4c9a1b 0x353620083ff0ca5)) (q (w 0x2e926b3ca710ed9 0x1d5c5a2830f0586 0x2cf26cecccf0092 0xe4429a872706d6) (w 0x367e4c580490eae 0x18626d2c69d0ee6 0x28026d5c2d10586 0x27546d6c34b00ba))) (q (q (w 0x1dcc5d18c4d11c2 0x333c25d8dab0c0a 0x193452f80490eae 0x36746d281eb0d3a) (w 0x36760248757199e 0x36ac0ec8c87061d 0x301c32684bb1746 0x1243ab87671b3a)) (q (w 0x19945b04d9d999e 0x301c3b0876f09d6 0x309c189810f01fa 0x1243ab8ccf0c92) (w 0x158c36b4b619b3a 0xa042ec80950ed6 0x16342d082110506 0x1a4c3af876d080a)))))) (q (q (q (q (q (w 0x2d8434e8d9d0ee6 0x1a743b98d9f0092 0x52c62a456396c2 0x36743248c268d27) (w 0x328414445638ac6 0x34ec0f8828118b2 0x2d8666780490eae 0x297c1e489d50c31)) (q (w 0x194c32785a10c0a 0x1dcc66780490eae 0x31566d6834493ab 0x168262cc259172d) (w 0x36766d58ca18792 0x1a74024875718aa 0x333c2b189d516c2 0x158c32785630ca6))) (q (q (w 0x27546d38c4c93ab 0x27562b180490eae 0x7ac2b18a250505 0xea5b0c9d5199e) (w 0x176432787690c0a 0xc3c3b782b916c2 0x198c4ea81eb168a 0x158c66780490eae)) (q (w 0x1d8c295839093ab 0x8441d0836b0e4e 0x194c3b980490eae 0xe462b189d51316) (w 0x1d5c3278d9d061d 0x158c66786530092 0x238457445638722 0x158c4d08c4d06d2)))) (q (q (q (w 0x333c02487570ece 0xe461c889d51316 0x1d5c3b3836715d1 0x3741a545638092) (w 0x2d86167831113ab 0x333c02487570722 0x1d5c5b08cce8723 0xb3c1a24d9d8092)) (q (w 0x52c53d898a9b3f 0x333c024875706d6 0x1dc44eb877294f7 0x2e8469b4da58722) (w 0x1da42c78da50ede 0xd9c3b9876d0a56 0xe443b886631316 0x29ec39381e1069a))) (q (q (w 0x3674667830f0ec6 0x2e8602487570696 0x1dba6d2cb290c01 0x313452f8da513ae) (w 0x19942958d0f18aa 0x4dc1a683910ee2 0x1a743b18a7b0e4e 0xd2c6ce83110062)) (q (w 0x2e840f580490eae 0x29ee3b98ccf061e 0x1b5a5d0c5d90b79 0xa2c14f8281012a) (w 0x23742ec89f29a1f 0x369e08587009b4b 0xd34676c39119d9 0x1243ab8ccf05a2))))) (q (q (q (q (w 0x170425b876a9b5b 0x1b5c23a85e50b7e 0x1d7c6878061012a 0x1a72687cd9d1ada) (w 0xdac3ac8d0f1a76 0x1db416887731b5a 0x1243ab8ccf14f6 0x366c3b54d0f9b3a)) (q (w 0xae468788dd0ed2 0x29ec168876f13a6 0xe440248757199e 0x1da4550803a9a1f) (w 0x274c68781eb1b12 0xae41c886630ece 0x333c53d82d10ede 0x313a687c0490eae))) (q (q (w 0xdac6764d9d8532 0x29ec1688d0f1316 0xd3466780490eae 0xd3458a876c94f7) (w 0x181c58a4ced8c0e 0xe4465a87709a1f 0x1d5c53d8344996b 0x198c01d4dad8092)) (q (w 0x333c53d88e10ede 0x36b415c80490eae 0xb1412e85b69b5f 0x36ce14c86d69b63) (w 0x1d7a6daca7b0741 0x179c36b85d708ea 0x36d414586dd1b62 0x292c3b387591b5e)))) (q (q (q (w 0x1d5c6678a7b11c2 0x32d43b68dad0092 0x362465285b6996b 0x333c3b38aa10bb2) (w 0x262c53d80490eae 0xae465a838f0076 0x1dbc3318a4b1b5a 0x1d5c6678a7b11c2)) (q (w 0x1dbc4e987690092 0x333c53d839111c2 0x1a7201dc0490eae 0xc3c188803101ba) (w 0x1243ab80630682 0x1dc21c8c03b199e 0x1dcc3b7856319da 0x29ec5cd85fe94f7))) (q (q (w 0x1a7411c876b0aca 0x1dcc1a683110062 0x9fc4c5836b0e4e 0xe440248757068e) (w 0x29ee667830f0076 0x1d7c2b18a9b0ee1 0x1d842d885d7149a 0x434070823f0e02)) (q (w 0x1da453d800f134e 0x9fc07e82531316 0x1d5c1878311068e 0xe4401d8ccf0092) (w 0x94436e8ba894f7 0xcec13f898b0742 0x43c04487609537 0x175c34e87690ebe))))))) (q (q (q (q (q (q (w 0x1db454d83130472 0x34341618c450ea6 0xe8436e86d7059e 0x1d9c53d803b0676) (w 0x22666780490eae 0x85c3b98ca90ed1 0x22401d8aa18eda 0x1d5c6678a7b05a2)) (q (w 0x2e9432940898092 0x8541ed8a96974b 0x43c01289690ec2 0x345c6c487690ebe) (w 0x89c11a82770bb6 0x2a6c18980891316 0xb44167833b1a1a 0x198c3b3839114f6))) (q (q (w 0xec66780490eae 0xc3c6858d888113 0x1a7253dc1f11a76 0x333c3b38a7b1382) (w 0x262c11982270112 0xe4401d80490eae 0x1d5c4e08cce94f7 0x17ba4e0c3910092)) (q (w 0x2a5e33185ef96d2 0x1dc42c783270c85 0xc3c15c876d152e 0x25a44e0869d03e2) (w 0x15a43808a7b0ed2 0x1dbc1198759199e 0x1243ab898b046a 0x7c418746438076)))) (q (q (q (w 0x190c19d898b199e 0x270602487570076 0x29ee3318c290c99 0x1dc419384f51361) (w 0x313417b877314f6 0xc3c38081e103d6 0x89c3ac8ccf0ad2 0x190c19d876f0466)) (q (w 0x1d5c4c5823512d2 0xc4227ac03b0092 0x13d43b44569821a 0x270434e85690ec2) (w 0x8cc66786430676 0x1243ab803b1316 0xc443838d0689eb 0x8d427a82d1168a))) (q (q (w 0x1243ab898b0466 0x1c9a27ac03b199e 0xd341b5860518c6 0xc4438383470c02) (w 0x1243ab8b450722 0x13d2321c4f5199e 0x1d5c1c883470ac6 0xd1a2b1c6430092)) (q (w 0xe4602487570722 0x1d844d8c4f11189 0x7bc3b4869d0ad2 0x94c1b389d3189a) (w 0x1d5c2b187710722 0x1db401d8ccf0092 0xc3c321876f09ea 0x2d0c3374391999e))))) (q (q (q (q (w 0x13d43b38d89044e 0x333c1c8803b0682 0x13d22b1c0490eae 0x1d5c1c8833b0742) (w 0x3232321c03b0092 0x1b7436b876d0cca 0x29f4380876709ea 0x333c1c882cf0d3a)) (q (w 0x158c32180490eae 0x13ac0bf853a8cdf 0x19bc3b886530746 0xec19d876d0cca) (w 0x1b7436b85630422 0x1d9c1c884f50c86 0xe4666780490eae 0xe822b1c4710ed9))) (q (q (w 0x33b43b746438676 0xd1c6b887731aee 0x18c11984f5199e 0x1d5c1c882390ed6) (w 0xb44318803b0092 0x199666780490eae 0x1d5c1c882391541 0x1996332803b0092)) (q (w 0xc4c09384d70225 0x362410882090ca6 0x19be1a383a10746 0x1dcc5d38605184d) (w 0xcec1b5830f0e4e 0x1dc4335866f069a 0x3c11680630cca 0x22427a8391000e)))) (q (q (q (w 0x1243ab8ccf0076 0x2aac3b1403b8ece 0xe4626a8a4c8113 0x13d628c8af50cbd) (w 0xec332c8ff0ccd 0x27063b4861f0cdf 0x27043b88a3f0c99 0x1c9c1a687630a56)) (q (w 0x3134106877306d6 0x2706187836906ce 0x274e2ac84eb0f65 0x1dbc3b989d70ee2) (w 0x14d4168834d032e 0x23fc1b587270ee6 0x13c42ac41979382 0x1d54316866e9383))) (q (q (w 0x2b0a0cbc769032e 0x29ee5d18619096a 0x1c1254bcb7514d9 0x2c38c8011002a) (w 0x13b449547198e32 0x10dc125820507ea 0xe641cd88cb0ab6 0x1b32102c0af0162)) (q (w 0x21e400a80110016 0x2a6e0f5831287eb 0x2b94333857d189d 0x89c5f9457d88ea) (w 0x5400581bc9543 0x2d0e6c38d3695eb 0x1e1a5b4c54f1081 0x211400a80110016)))))) (q (q (q (q (q (w 0x211c0f287ce96eb 0x30a602483369753 0x1cf24c0c98103e9 0x1244804c638272) (w 0x32960428996991b 0x32a602483890f8d 0x1caa631c14718c5 0x18b44474cb58822)) (q (w 0x4f40a3872699db 0x36b6024826c9a1b 0x1a8a6d7c0110031 0x21dc00880150016) (w 0x30ce00a8c329b6b 0x36de11080851b59 0x54a6dcc54d08a9 0x304a6ddc013002e))) (q (q (w 0x146137826b00a2 0x9aa609c0490669 0x6241cb4dbd842e 0x321c1894dbf8632) (w 0x370e22485d49b83 0x8062bf82010b31 0x371608281090379 0x185a6e3c093132d)) (q (w 0x1ec29b46178976 0x26326e4c17302de 0xe0401d4dcb852a 0x373e1c6803a9b9b) (w 0xb0430686950d95 0x15d432542c185ca 0x22a440942e58af2 0x17045fd45759416)))) (q (q (q (w 0x192e00782d68c1b 0x32c063820f055d 0x1a5615483a4855f 0xedc1da83c514e5) (w 0x2fee16886008d97 0x374636885b1047d 0x32a6e9c2ab0749 0x5d26eac26304ba)) (q (w 0x26cc39d4dd78a3e 0x14b42c54dd98346 0x291e1af8a469bb7 0x3776190834f072d) (w 0x276257fc47715fd 0x15ec2f145558aaa 0x14c429686a88af7 0x12ae25585709bbf))) (q (q (w 0x214a535c60514d5 0x13ec5454de18a4a 0x2a2e2988dda89f7 0x7a26edc1070625) (w 0x86135826d0042 0x162a0f4c6370cb9 0x8cc62a4de389ee 0x19cc346802098ab)) (q (w 0x1a3631688588043 0xa122e6c4350b99 0x16b43014de5846e 0x27c14245ad85a6) (w 0x29c458686e69bcf 0xe5c31e8558961b 0x197c31b83969bd3 0x37ae29a89d88c6f))))) (q (q (q (q (w 0x199a6f6c1430cd9 0x1241cb4def8092 0x1a0c2e54df186aa 0x1a0e17f83348b97) (w 0x37ce3018a2b093d 0x124a6fac20903ed 0xfbc2b84df787de 0xaec2148df9894a)) (q (w 0x146432f855b0ab2 0x1494024833514ce 0x37ee1b9878894cf 0xe9a6fec68d0fa1) (w 0xa843c44dff834a 0x37fe6ff8d29054a 0x35826fdc3711bf5 0xc645574e0186b6))) (q (q (w 0x34860248d20955f 0x2b72701c1a7074d 0x2d4c2ac45458a8a 0x26e602489b89c0b) (w 0x159a341c683072d 0x2e7442e4e0791fe 0x20b25cec8530a4e 0x23fc68f4e09852e)) (q (w 0x9c40bd83089a3f 0x4fe09f8dec82f7 0x1d82184c8ff1bdd 0x22c3384ded8322) (w 0x39c16b4671811e 0x38361a68c129c17 0x13d24fdc08513f5 0x37a2707c525028e)))) (q (q (q (w 0x1243b081911bc2 0x1fb4431835511fe 0x24bc7074de190c2 0x37e2497c049028e) (w 0x197c33082e9085a 0x1cac28c85590ab6 0x207c4298525028e 0x218c1aa88ff0092)) (q (w 0x17a46f086310fda 0x1adc280442d8322 0x10b43b046b78d0e 0x94412e85b8885b) (w 0x37861638acc903f 0x197c237846d0955 0x12ae2ad855905d2 0x10541ec846f089d))) (q (q (w 0x199a1ecc6b10d52 0x216447f8049133e 0x1056403842d0fda 0x10b661382f315d1) (w 0x3322227cb2f0735 0x187442f46b1972e 0x33260248b64965f 0x36f2510c4eb1441)) (q (w 0x294442f4dbd83c2 0x38464cf88589bf3 0x207a709c1eb1a21 0xab46fd4e1580c2) (w 0x385e20a83a3074e 0x32cc70cc31b072d 0x228a659c8190fc6 0x21c270dc6210c4e)))))))))) (q (q (q (q (w 0x387e4538e1d8a4a 0x227a710c0270261 0x229c711c871195a 0xa544fa4e2589e2) (w 0x38a654788089c4f 0x21b2715c9f50fc5 0x156429d8e2d8a4a 0x340f886b09c5f)) (q (w 0x38ce29d88a09c63 0x8cc59e4e2f9c5e 0x38d60a58aca967b 0x38ba711c4f11c45) (w 0x1562712c17f1c4a 0x191632283970cae 0x2aac37646578636 0x1bec2788e3782fe))) (q (q (w 0x5da712ce250dfa 0x38e61b78acb04aa 0x195e2788657175d 0x13c418d8c910e5d) (w 0x13c447788f70c8a 0xd2c12983788c8b 0x177c4504baf868e 0xc6c46486470736)) (q (w 0x19142efc7e30ee6 0x191647788f709e2 0x227a71dc09d0aa1 0xa1411a889913b2) (w 0x1d2c29a84c51c76 0x229c1b288a70346 0x38940d186450e96 0x229c1b289df02fe)))) (q (q (q (w 0x23bc0d186450e96 0x2a72322c17f1c4a 0x206440b873309e2 0x13c432b85de93bf) (w 0x10c433045df91de 0x26cc18b8bc70b16 0x13bc27683990ab6 0x1f8429a83651922)) (q (w 0x220c3cf88a70e96 0x19140fa85df106e 0x5fc47b88ef13be 0x272a18bce250346) (w 0xc3c1a585df83c2 0x195e2788c9c8c8b 0x227a4e5cdcd0ccd 0x8e42af8899137a))) (q (q (w 0xd2c0dd8a97042e 0xb445a28c07175e 0x20e44d389cb1c36 0x5fc0d18657114e) (w 0xb4427a88709073 0x35e443849bd826e 0x20e44de8d799146 0x1d2c3b8853506ca)) (w 0x68c0bf8657114e 0x68c0bf831713be 0x21437643179c4a 0x1073)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1188999232510689289),(15,653656218798685766727946608654),(16,138851822311333313209921278889463568990242),(29,516126),(31,9187577560622870315190),(35,7822338328240803946633),(36,516155),(40,1115127104774152607910333941118177508008804358),(42,20771479608894411059501318760839897102),(68,68725382578206),(83,113261375783055),(84,8781713157805590560972),(117,3813541177563061690483935629516826),(121,64383048328715367900954771),(159,117570471193471488694116358),(167,12483526811),(168,1076465869292830766),(181,8154433764212744593544),(189,2393477854420343402980660031512603),(203,106115557187614),(219,282280554095039643588122443794),(220,64878166204451),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(243,2089335797133173826439968242941962),(244,4612231019410489835577),(249,100067236446375),(250,95663820357678),(251,100066833784966),(252,1076474122610204806),(255,1026942225236975816),(256,13282196230454150496295),(258,74837471123652865927619392418653911620386259265003534),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(285,837765199746654346),(286,1053944579064430763),(287,1053937981860438154),(288,589330187723269991831885406374),(289,1053944579064422538),(292,9135377725378476221837874714749569226125850320910),(343,515041091202301341315915432076),(345,105564995960976),(346,1098997069220085824),(352,36272091640008663909163026),(354,1071985919098454186),(363,837769598330101906),(364,1089971177462849682),(365,1089973376486105234),(366,1089973376620322962),(370,16711983320),(372,4612100385331395076128),(374,20771621605574722358532351492748804162),(385,117659958960218),(388,966715),(395,5030626908569012941651302532497495),(398,544997684231462937),(412,423388948413538329),(445,292766414929133593),(449,105565600006207),(450,4612167953619255418909),(451,85772310077578),(456,73450582447309368270971031),(471,64878166204483),(479,14794739153262386675778),(491,9664208929),(492,555358437175251528104600017716598977085450),(495,12027736550504451858438),(498,113263121064070),(499,552184129301761446926760394886),(500,117661570228358),(506,1053941280395296874),(521,12175328513094859710474),(522,117660630597718),(523,71939757236698009872507022),(527,128656686547147),(528,113263389532298),(529,128656552321162),(530,128656686538890),(533,58830449516621),(534,1121529363424501927),(542,1117025756146180201),(544,117661569204254),(551,67128468206307948623038825577316630560),(560,936862535504150670),(561,58336611337117062203686942),(578,14027440272),(579,134702725243019),(580,14295900304),(585,282280555275775397087943393298),(588,1094478076094898330),(590,133055269994707),(591,117661972979858),(592,133055135768722),(597,170161124192833460821665674616886815850528),(603,1090000867967975594),(612,35969011513278228691419150),(614,869287097797943326),(634,601692660903777071975251804186),(637,544987237260533792),(641,9187505488733838868674),(644,8412692696941886718105),(660,563013732679770189),(668,1810588),(669,508958440845213713),(674,562999986569347103),(675,517963990832963606),(677,562999986703556637),(682,4612194984014589165601),(683,1103511113872875695),(689,5436465182),(690,1917155),(691,9150548914449387585568),(692,118209782366355),(696,297140974714950986839901093940),(698,864786795630829615),(701,4390834055681307074608),(702,279805582186694723144490672145),(706,517971138665267270),(708,39549157744366023161490262293113553030),(709,14942313105852063088706),(716,13282196222757367775272),(718,16644907208),(719,16644907176),(720,15638003880),(722,2434149150677748454006948261855266),(724,481939042305957930),(725,508958441114107983),(726,133605830877331),(729,56630956245047),(739,2535581001504915419744659562684430),(741,2271899778577775211286597128749090),(742,2515288693821595332952751874785324),(744,15906717900),(745,15906717868),(746,15906472108),(751,770207349662408718),(759,9187523448699811020850),(774,4612194984015730008111),(775,168800160959828339726026707254448675684418),(778,71939498851661743459262606),(779,136355885498585),(780,134706416484532),(781,136355885252788),(795,309521584218127867704196431904),(798,4612231004565807792185),(799,4464621021529240969264),(800,8191327264457341984921),(801,869297544433631403),(802,56524034377040291841826830),(805,837769598330101899),(811,702628068632223776),(818,966718),(822,14351864145614343323654),(823,966686),(824,122406174417886809864421391),(825,14315123789751604543522),(826,15089887040847405711394),(827,3252489),(828,3285257),(829,3318025),(831,3318029),(832,14499591230488700059682),(833,294649376682155756706991439898),(834,14794739135668052885538),(835,14499591248083033849922),(836,3187015),(837,8781582527024694870155),(838,117655730831415),(839,3186987),(840,63228831580222),(841,6899906541816393212043),(842,869298093920878737),(846,80273610948638),(847,7785007935948780691535),(848,14647165200672710262850),(849,80273610948710),(850,1089951383434608754),(851,12953436206),(852,15052993570294320398402),(853,80273610948720),(854,423388398657724445),(856,71939314388726255191449766),(858,73450877460088965743984778),(859,2434136767347830231678982132613144),(861,702641815480746012),(862,851278747542053002),(864,13318999627365622546498),(865,292768064666533919),(866,88516995022928),(867,1116972981198831736),(868,15973671119),(869,16644989123),(870,1053922586415644778),(871,125903880405126),(872,16040878255),(877,136355885326525),(878,68915893003520062491336849),(883,62127709175822),(898,684627416971264024),(899,116009685147786),(908,810742502202212376),(917,414381198463688735),(923,48383813476369),(936,544997684231471129),(954,67103352950441144154128578),(955,128657760305326),(957,102816552321087),(959,837749804301860922),(961,864771402066083904),(962,9150548933140145455136),(963,927821796849270862),(964,963869287847886934),(966,80273610948698),(967,292181355543848785120500170783),(969,1099011914909532372),(970,1026919683100868776),(972,3948026620722459328591),(974,70729097265498520043225259),(976,6936818042712114741386),(978,98967590600828),(979,128100688592944),(980,562999986166915103),(982,12953550881),(983,292764215570333721),(985,1121515062860415036),(987,851282596369686674),(1039,1071985917487882413),(1042,707150362641645626),(1043,463043376503913561477931032658),(1046,562985691509030944),(1052,648567827518971919),(1108,864786795631353905),(1109,67103352950441137912012874),(1110,1026942225639678146),(1111,71939720343209862184943754),(1112,4612167953620597465117),(1113,2287612463763440263185),(1114,2398355983548618637329),(1115,136349643227225),(1116,2398355985197953187869),(1117,136349643309145),(1118,783720353071489158),(1119,1094477525197996179),(1120,3357586677581344030751),(1121,1117012018828288152),(1122,544999334170386520),(1123,105565331505215),(1124,48383880593439),(1125,48383880863775),(1126,9664512081),(1127,9664339998),(1128,66527366463550),(1129,130857723322563),(1130,1026940026280878283),(1131,4827778053430401524721642693476494),(1132,8412670175645416308881),(1133,4787213233618450788608549353701516),(1134,1058448728514674830),(1135,100617059246215),(1136,1094478076094898346),(1137,4169256928722756689952),(1138,10469900381),(1139,1058439924568932382),(1140,100617260572819),(1141,508958440845156369),(1142,105565599940671),(1143,12886392895),(1144,837755298839748666),(1145,14362288247),(1146,16644751479),(1147,136351656632407),(1148,136353804632183),(1149,12214804599),(1150,16644489335),(1151,95),(1152,3947882487389555646478),(1153,6862733787603606634521),(1154,7121280980950168371356),(1155,8965991420966902775942),(1156,8121147482),(1157,4169256928722152669222),(1158,563016481123033141),(1159,544997684566941737),(1160,109413085282471),(1161,544997684231585830),(1162,4464643552723061112888),(1163,1062978716488294539),(1164,4611978786491987329056),(1165,136904768675993),(1166,292766964349403167),(1167,963850593868234838),(1168,292766965087731744),(1169,50582903848991),(1170,869298643206905886),(1171,80273610948732),(1172,869296994744795292),(1173,2028448957264014187371642338213922),(1174,14899863727),(1175,73446855650995546530209823),(1176,136353804157047),(1177,1117005969500332110),(1178,8412584591307564245094),(1179,963875885588340800),(1180,117659958960158),(1181,819735405792378934),(1182,8781442908839042203787),(1183,869298093920985248),(1184,9150548936445525671993),(1185,100063880601687),(1186,136905573982361),(1187,1121529912374952103),(1188,136905573671081),(1189,2434136757675242939008448914014232),(1190,869293696008290350),(1191,14315123807345938333762),(1192,1117010367815278650),(1193,136353804115998),(1194,136347428249630),(1195,136351656632350),(1196,8228094636420488282251),(1197,50582836740126),(1198,106115422896301),(1199,846779546229497995),(1200,103366643826827),(1201,3948026620172099510298),(1202,67102135172563114608607318),(1203,8781708627814328426662),(1204,1089999759597133854),(1205,68726993649696),(1206,1062978718233223343),(1207,1117025761380720704),(1208,1116998272918937664),(1209,1089988770453708864),(1210,684604323334062104),(1211,50583374004256),(1212,4243174525901812195354),(1213,117661167575174),(1214,103916131229862),(1215,61057616845031901366419595),(1216,102266259095598),(1217,12483674175),(1218,927827290380263451),(1219,85766269542459),(1220,1116991675178483832),(1221,12886327359),(1222,292764765326147615),(1223,783706608773414958),(1224,116560246309013),(1225,16309330130),(1226,932347939015483531),(1227,216198623187427342),(1228,999917329071677587),(1229,95668787273862),(1230,8781519474430888452238),(1231,133055269232743),(1232,869297544702107818),(1233,2040037),(1234,102816619348115),(1235,102816619372691),(1236,71939277598834094817542286),(1237,12282380423),(1238,1071985917487980717),(1239,15906513068),(1240,544999334170386519),(1241,4611978786491785805853),(1242,133605831188693),(1243,4464643554371254550553),(1244,517946946456313882),(1245,6494024117452704669832),(1247,1121529913046130869),(1248,544987238133063712),(1249,563013732679901275),(1250,797171222059499534),(1251,62129655111697),(1252,563009333223710749),(1253,7919616065),(1254,3947882487389488463886),(1255,8633918497494601515146),(1256,136904768397491),(1257,9187041550343999029280),(1258,842270998262898835),(1259,563016481593065532),(1260,563012083009683516),(1261,8191291231260732743815),(1262,71939720181062681064751242),(1264,1116976274834137143),(1265,7121280980950436905116),(1266,9150422825756194070571),(1267,7600923311626445979695),(1268,7969961806681882173575),(1269,3800308532600788828174),(1270,68727262248989),(1271,1071985919098314891),(1272,130300517449788),(1273,1071985919098216587),(1274,4464404833902042415136),(1275,62129386684433),(1276,1067415239395770385),(1277,4169243409676597714961),(1278,3800308532600855977998),(1279,4353683833214512390169),(1280,1071960626908471438),(1281,932341341543014542),(1282,851214418393251866),(1283,851216067862069280),(1284,95667175825457),(1285,79169199677487),(1286,3947882487389555646502),(1287,9150449786876590481433),(1288,563012083009585200),(1289,999917328870465671),(1290,1026942225639629000),(1291,8191291231262544814215),(1292,968389382498336903),(1293,7084387452663326171179),(1294,12214837311),(1295,37783396506510984953520184),(1296,16710967385),(1297,544997684567400496),(1298,136903694622889),(1299,563012083009781840),(1300,106115020251296),(1301,133605831123122),(1302,544971293200973849),(1303,8597209675625951494338),(1304,1094477526070509718),(1305,544997684231667760),(1306,71939277558301698171396231),(1307,4169243409676329164814),(1308,1094477526070542490),(1309,869297544030929050),(1310,12953428128),(1311,134698563764284),(1312,806209212203679826),(1313,1121530462131003561),(1314,133603213631638),(1315,123617277192009961460531234),(1316,423388948346437657),(1317,1982691),(1318,1094498968359362743),(1319,4612095881731566354463),(1320,66528171769918),(1321,7919591486),(1322,1121529362552316105),(1323,106115489833113),(1324,819690870403457078),(1325,119311374639255),(1326,3948017612972643049501),(1327,134702725243050),(1328,508950193568473105),(1329,8191327264457945694343),(1330,515043509127709532471063355532),(1331,170161124192833460518954577342416304734234),(1332,8781650092566124912779),(1333,133605830336563),(1334,1099011914909311159),(1335,62129655570505),(1336,62129655578703),(1337,1117026313418997970),(1338,68727262249051),(1339,119303320600608),(1340,423381800648433681),(1341,9039994589287724515463),(1342,100616656593031),(1343,9150688559029158297774),(1344,423388398657732637),(1345,133055471313042),(1346,134698563895388),(1347,61057026490673648194666635),(1348,8966176068551893532811),(1349,14942425704639981224002),(1350,544987238132613145),(1351,563001636575445024),(1352,56631157776446),(1353,1103446787610001458),(1354,106114214789265),(1355,73450582312183786861117594),(1356,97318457368710),(1357,100617059377302),(1358,563001636373659677),(1359,100617260589203),(1360,846779546028318867),(1361,119302380970016),(1362,106115422724249),(1363,5903647236803349586055),(1364,12215238719),(1365,68725584363552),(1366,15772401871),(1367,292768064666525721),(1368,562985691509096473),(1369,114905274089504),(1370,68725584363600),(1371,423386748853411857),(1372,8781708649255543324826),(1373,64877293453343),(1374,50583642456090),(1375,4612095880082298912797),(1376,1121529911972421813),(1377,999917878962176135),(1378,423388948413816857),(1379,50583642456138),(1380,136905506881749),(1381,68915671624569631903293594),(1382,100617260744872),(1383,68725584314442),(1384,13356163207),(1385,1094473127419174958),(1386,62129655373872),(1387,698109625463693394),(1388,53199119357155448965939336),(1389,15638003879),(1390,563001636575379488),(1391,56631157571639),(1392,3357586677030984171551),(1393,12282150963),(1394,360331405596811281),(1395,75264598393051414915244183),(1396,1121529363424510119),(1397,1121529911972389045),(1398,118209782366361),(1399,1094492919501873305),(1400,12953452605),(1401,114904870944799),(1402,68915929865476964667949194),(1403,51682885484599),(1404,75264635254961033997729862),(1405,927847080649941007),(1406,100061799997494),(1407,68727060889677),(1408,102266258841655),(1409,106115422879917),(1410,63228227338295),(1411,423388398255300637),(1412,106115422748829),(1413,563013731270271005),(1414,71939757254660724556947470),(1415,1071985919098855626),(1416,71938244396500788295458962),(1417,4612231017211802476632),(1418,563013732679901244),(1419,3948026620171965292614),(1420,2535600817311215543840439949131810),(1421,869290396869722256),(1422,63228227543102),(1423,846779546028163211),(1424,14161469587),(1425,8597155608787634299030),(1426,8929224049554385174726),(1427,18777373889419200718953653516160606242),(1428,950311204596441114),(1429,1094477526070575272),(1430,423389497565749318),(1431,1089988765688979542),(1432,68915893012521213693763723),(1433,62871706699349633019265160),(1434,4612231017211802509404),(1435,508958440845598752),(1436,136355885252797),(1437,914333540640178315),(1438,846779546028187787),(1439,1058449279075721355),(1440,130857655886011),(1441,9150679534237381918888),(1442,133603213631654),(1443,3948026620171965292558),(1444,66526762426430),(1445,2434178864865468816020628893401122),(1446,12953550897),(1447,563001635836788765),(1448,62128581632032),(1449,16712106073),(1450,113261912137782),(1451,9187505488733100589209),(1452,1121529362619465908),(1453,842273746773524627),(1454,842273747780214938),(1455,134706416484541),(1456,102816619511955),(1457,9187582063671802265800),(1458,136353803911230),(1459,563012083009781839),(1460,122609975640142),(1461,71939757254709658328088714),(1462,136905506881717),(1463,932325396946477102),(1464,563012081130143773),(1465,508957339655839761),(1466,927840490828922958),(1467,7969889740291080093831),(1468,7919378463),(1469,71939277558301698439864459),(1470,123616834470152191827386402),(1471,8781650092012006416459),(1472,106115489833105),(1473,7637771797866612899974),(1474,73449401725068866288173190),(1475,8781699639858607767720),(1476,8966117537701804040339),(1477,1121529913046376658),(1478,1121529913046393045),(1479,12281339943),(1480,8929021365024385925136),(1481,128106058031264),(1482,134706416558269),(1483,1071953480082833547),(1484,111611974123661),(1485,134698563502109),(1486,7895629849193808633873),(1487,62129386938416),(1488,1058470170803429546),(1489,134706416525492),(1490,136905439903924),(1491,68727261855773),(1492,927841584031326247),(1493,770149624362426382),(1494,28412966854744016127524878),(1495,7084391996402779259034),(1496,9150404751430072582169),(1497,423388398120861725),(1498,1058448728716075162),(1499,873792346357121158),(1500,563016479981961241),(1501,102265051283483),(1502,124807120593075),(1503,4169256928723025002513),(1504,20106601897583516984711256178069667874),(1505,4169256928723025125408),(1506,1121518367436062921),(1507,122105197422654854925770786),(1508,2398355985747708993565),(1509,819754099772031030),(1510,508958440845205521),(1511,508958441114107921),(1512,50033282228250),(1513,133605831155925),(1514,8781442908838773792903),(1515,562985691509022737),(1516,71939277553795349765021835),(1517,119311374639250),(1518,4169256924873861890073),(1519,589330189051575192122328989834),(1520,8781708649256818393226),(1521,106115020095645),(1522,1094478076094660755),(1523,64877494804511),(1524,7121294492848293650486),(1525,8117414157133615882380),(1526,70427603630808318149271692),(1527,7637771781922016583734),(1528,1121529913046163637),(1529,103366643761299),(1530,544755278406032920444406988938),(1531,3948026620722459303962),(1532,85764121804817),(1533,1099011913835569335),(1534,7933036814230610911367),(1535,968391031765778567),(1536,752135225852944398),(1537,1089988765688963158),(1538,864795044317896860),(1539,133603213631623),(1540,73148203409443723760812178),(1541,873796744135131270),(1542,8966135548799832473746),(1543,8191322758109472145551),(1544,8191322758109472145542),(1545,32989308665882),(1546,4612194960923368357905),(1547,71938244391981243870298246),(1548,49482385727535),(1549,968374537145409671),(1550,7969889744139572134023),(1551,136905573859496),(1552,6862837375892594237487),(1553,1121515062055239728),(1554,1876088),(1555,16712106151),(1556,32989308600346),(1557,36574359992920014725111846),(1558,1049460773398061206),(1559,3947882487940049682479),(1560,8744666513181148037259),(1561,8929251051358054056050),(1562,8412584591307564245127),(1563,752135225852944426),(1564,119311374540934),(1565,4353954082181329248306),(1566,73147133340642768407642226),(1567,54408008332827574003646598),(1568,6715119280076557205518),(1569,113259361722383),(1570,564559297937638673671957897362),(1571,12886081569),(1572,579413066993516285054074077322),(1573,3800452665383265624078),(1574,98967590600734),(1575,508963937799503889),(1576,837768498281513018),(1577,8412526040113757700186),(1578,8781492450084345192587),(1579,71939498793112749145948328),(1580,8781501455634198216843),(1581,8412557571358731862166),(1582,100061799694365),(1583,517964540790104090),(1584,12483739711),(1585,85765866643483),(1586,71938244450550581296488618),(1587,71938244450550581296488621),(1588,15638143144),(1589,4612194984014454849553),(1590,864790096045736000),(1591,824256600088977543),(1592,6457018031068129869854),(1593,563016481592803357),(1594,563012083009675324),(1595,864749957629435968),(1596,423388947809566737),(1597,102816283992218),(1598,963875878675734592),(1599,71937949244090909535092874),(1600,13825089553),(1601,10469744731),(1602,7084094716488523907097),(1603,8412557571358731853959),(1604,9003105614084372316335),(1605,136349643128921),(1606,481917598943272974),(1607,73450434864344629054169222),(1608,563001636373930013),(1609,8670987641421523443850),(1610,68725584314394),(1611,846779545893945483),(1612,4612231005661493960729),(1613,1278045),(1614,85768215920672),(1615,58829241188382),(1616,15638110376),(1617,106115422920864),(1618,216198623187427345),(1619,7195099482442733838508),(1620,102266795712559),(1621,102816619479187),(1622,4612194976868434444305),(1623,8781708649256550097071),(1624,105565330817087),(1625,7084369447614490837024),(1626,3948017612972643278879),(1627,1053911039865626654),(1628,4612230988619063730201),(1629,67103352950441142543122578),(1630,589315982623528591052822945822),(1631,788210208870621214),(1632,563012083009577008),(1633,788223404620783751),(1634,130307765969102),(1635,1004399485672153223),(1636,136353803911227),(1637,8191322758109472088199),(1638,68727262109756),(1639,12214329374),(1640,1067475718978773158),(1641,4464621031976145002543),(1642,16443531443),(1643,65289410570967669760229521),(1644,1004422028345139366),(1645,34760085716187645504610333),(1646,1116992769454751774),(1647,599230082367074495295177474248),(1648,1053911039261409310),(1649,8389369886),(1650,8121147422),(1651,111612913737874),(1652,127549322223646),(1653,8597052032044659515422),(1654,133048893849655),(1655,15368659031),(1656,136353804386393),(1657,1053910488633172043),(1658,106114617516192),(1659,134704335896755),(1660,15638077608),(1661,15772401839),(1662,963883580156223566),(1663,134702456807590),(1664,70427603743407104456769676),(1665,999905232766230695),(1666,70428120319816607574114498),(1667,133606367969458),(1668,648580475728035870),(1669,1071984816164249742),(1670,85768014356507),(1671,4612231017211802509372),(1672,1089973376687440038),(1673,616555801939071663091001532552),(1674,127557711364185),(1675,58639839069350577686372486),(1676,918845935957803149),(1677,75264672202539662455619765),(1678,7121262966551994310710),(1679,136353804632126),(1680,562982392370028573),(1681,50583642439712),(1682,7600878243190485016591),(1683,14564352151),(1684,106115020071065),(1685,106114214731921),(1686,508942495779250208),(1687,62128313196576),(1688,7919493182),(1689,64877293592638),(1690,85770228736031),(1691,1117026313418735794),(1692,18112759891526742782501747786997104674),(1693,12282093703),(1694,113259362353233),(1695,1049431082355728518),(1696,114912791191690),(1697,8781708650907428307148),(1698,1071985919300223182),(1699,130857656164558),(1700,73146875086226835918618791),(1701,67103352950438944727810182),(1702,16711819465),(1703,1094498966211616915),(1704,4612231001815283662877),(1705,62871780364736984255660168),(1706,136905573720214),(1707,71938244396500787288752267),(1708,7158160950600714502278),(1709,846779545692528779),(1710,71938207552556635428085929),(1711,14430101679),(1712,4612194984015260254237),(1713,71939794188743396533059756),(1714,797205861105492048),(1715,59380607868958),(1716,7158160955549590634634),(1717,846779546229465235),(1718,932341339932188702),(1719,783706608773414975),(1720,70729281732942006387622062),(1721,4243165518152532746269),(1722,1117026313955606706),(1723,9150679563924799938740),(1724,74962329603254614212468765),(1725,1062978719843999914),(1726,1094477526070599854),(1727,563012083009781808),(1728,136355684065397),(1729,9150675030637351862389),(1730,85772309971079),(1731,124806650757288),(1732,8412557571359201657000),(1733,564559297457987292910505246854),(1734,106115422871725),(1735,134706416476340),(1736,133049028092016),(1737,128656686153840),(1738,1116978477884440669),(1739,869298093920968871),(1740,7121285486199667286183),(1741,4280162597888548397106),(1742,508963937799495697),(1743,846779546565165203),(1744,106115489980585),(1745,914334090999971996),(1746,8670987630975357599883),(1747,968374535332282392),(1748,8670843516337842946223),(1749,1103498469489172659),(1750,265738769448386574),(1751,564555065922452710034360025104),(1752,1071985919098495146),(1753,648580472037040158),(1754,98967590600806),(1755,3947868970543292342289),(1756,355825057190371342),(1757,13087752347),(1758,770207349662416943),(1759,2398355985748178755609),(1760,8412557571358731714695),(1761,15906209933),(1762,7932973744041330139274),(1763,355810761995763743),(1764,64080005136009323428872337),(1765,2398328957002045448209),(1766,532543),(1767,516143),(1768,1076485117055426698),(1769,869298093786661009),(1770,8744693534779314937998),(1771,6936696433977169379421),(1772,35560114734046167713475852530302255136),(1773,100616455266439),(1774,4464404833902310891552),(1775,15053106169082238533698),(1776,1094475326913101992),(1777,122408203798455937755840578),(1778,8781708621766947094667),(1779,8781582520977380950155),(1780,309521583295790664018718851104),(1781,563012083009421341),(1782,117653516066849),(1783,7919616059),(1784,562985691509096480),(1785,1094498968627724434),(1786,100067437764742),(1787,2312442309725920209139147519655954),(1788,8929187968522442686526),(1789,7896075762190894997590),(1790,117659958960214),(1791,7896075754493575372886),(1792,4612194984015260246045),(1793,106114684526737),(1794,1121530453942829088),(1795,1117010365533356064),(1796,4612194960923368480800),(1797,950361788171845811),(1798,103907808657434),(1799,601692660903777071423415607327),(1800,133055269232726),(1801,8929061901823508865193),(1802,8781708622316568699019),(1803,7896044221049846505558),(1804,4464404833902378016800),(1805,136355683164247),(1806,136347831435357),(1807,16643981405),(1808,7969745625103004237959),(1809,74958012925512735298682897),(1811,36572404399325531397685265),(1812,7084112725940841742368),(1813,55010700129967200618807328),(1814,8389525597),(1815,51682952347665),(1816,8781654582419776725127),(1817,558498036746289169),(1818,68915671624569631903293579),(1819,725158713233178640),(1820,4624934139773900778510925570457748),(1821,1004420376393031823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576071,get4 s2576071 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576071 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196a4dec2951239 0x377c354855b0862 0x1462218c4ef09da 0x1f724efc559098e) (w 0x68c36f817f195a 0x13144e5862f0606 0x38f657b87e29c4b 0x38967128e3f9b9a)) (q (w 0x18ac720c627111d 0x272e16889cb1c87 0x7045268e430ccd 0xc4418781070e0e) (w 0x269c6e6814b1396 0x280e04f8a029397 0xc4c1068e391b11 0x193c32681270252))) (q (q (w 0x38e40054e459346 0x1640bb4e4794fa 0x28241cc4e498692 0x83410882831b9a) (w 0xd341b7833b1b12 0x194c72381bf1c92 0x36ac5d183c501ee 0x5fc16882c31c8a)) (q (w 0x391e4d389a30346 0x194c1068011187d 0xdb41b78127020e 0xd2c1a38311061e) (w 0x269c4d189cb1c8e 0x16e24e5ce25062e 0x189c3ef45cf8b9e 0xd944e94c3f8c5e)))) (q (q (q (w 0x391e317872f1c4b 0x199a2fac5f50c9d 0x391e6e68c9b1c8e 0x274a724c3650e71) (w 0x391a725c345069a 0x391e4e5831702fe 0x2c440fa82971141 0xd341bc839904b2)) (q (w 0x391c71f4e4d868a 0x15bc33a84309c7f 0x18144e9865b06c6 0x10c62ac84eb0c9e) (w 0x193a5cdcb9b0c99 0x166c3294e4796ae 0x320c29a873c9c9f 0x394e63c86de9ca3))) (q (q (w 0x193a72acc9b0ab5 0x317c3a44e579526 0xd341b288e10e7a 0x326c0a6806313a6) (w 0x5fc62fc9a7026e 0x2aac2758e569cb3 0xb443a48627091e 0xd941a3873d0572)) (q (w 0x49c5b64e57869a 0x396e1688baf0622 0xc4417b81270c9d 0x274a72ecbaf068e) (w 0x39640bf8c9b1cae 0x4dc4bc88729caf 0x249a4bcc2d1114a 0xc441a2810700c6))))) (q (q (q (q (w 0x326c4bc4e59934e 0x297c0098e4c92f3 0x41c19f864f124e 0x5fc1888e59024e) (w 0x25e472b8dcd134e 0x35cc439433f9cae 0x393664d89798e9a 0xcfc72d88a50ee6)) (q (w 0xc5c4e58e3f1cae 0x173e11785ce867f 0x131449b88ef0ccd 0x2a4c7224937867e) (w 0x20544b9848f15ae 0x25ce26282b905a2 0x52c2438e3918d9 0x194c3278783041a))) (q (q (w 0xc3c093811f020e 0x272e4d3880d0622 0x272c40c852512e5 0x24dc18b81af1012) (w 0x35cc4044973867e 0x14d43ac82d1102a 0x272e40c81a30e66 0x41c3c180631c95)) (q (w 0x5fc4e583111cba 0x68c3998535134e 0xcfc49b89731032 0x2841444317862e) (w 0x24de64d865e867f 0x25ce0ea81d90561 0x15644e5c4c70a95 0x199c31783030e5e)))) (q (q (q (w 0x69464d8e3d098a 0x11ec6704a9382fe 0x9743b68da30b72 0x8441798c4d04a2) (w 0x13ac674864f0b1a 0x1b5c0cb85590742 0x5fc54987731ca2 0x21c256bc1a9034a)) (q (w 0x23dc3334ce19382 0x27064e088a691ef 0x284247bcad711ed 0x10240254ad788f6) (w 0x36410881310097 0x13ac674800901ba 0xe840318089029a 0x1dcc0cb8347068a))) (q (q (w 0x6a40d2817f1526 0x11ec43648f791ee 0x1bda549c6ed0ab6 0x320664086e908e2) (w 0x2874667838b0fc5 0x227247bc8f7199f 0x1be2674c7471ae6 0x33a271cc6d51ae6)) (q (w 0x2a4c71c82d1195a 0x6a40d2817f05a2 0x121e24380109527 0x6ec1a3836703bd) (w 0x193c1068487029a 0x257409381070ca6 0x269c0d28311061e 0x25e44524ce99346)))))) (q (q (q (q (q (w 0x326c67482d11526 0xc4a4bcc8f7034a 0x25e418b4a93841a 0x13c46bc874a92f3) (w 0x33a61688c9b0ab2 0xb446748e4d1149 0x21c44e5866699d3 0x35da4e5c4f10e96)) (q (w 0xc3c36581bb1512 0x326c4e585589af3 0x5fc4bc8c9b1382 0x1dba4bcc317034a) (w 0x2eda4e0c2d1163a 0xc441a38345020e 0x25e40cb875d1382 0x25e618b88f7134e))) (q (q (w 0x156423d84f1113d 0x14d45b949c18ab6 0x1bc43a0887d0f4a 0x36341618d5d1b12) (w 0xd2c1ce8b109397 0x77c0dd8233068a 0x272c18781eb1b32 0x373c35388df1b1a)) (q (w 0x69447b89a712f2 0x1f6218bc3170352 0x199c47bc62f0c56 0x272e57b86de92f3) (w 0xd1a4bcc8ef12f1 0x14e4588c16702be 0x38e625f8daa9abb 0x38e428f817f1c09)))) (q (q (q (w 0x38ba4bcc31712f2 0x388c37d4e3d89e2 0x38bc71b4e3f89e2 0x68c71f81a302fe) (w 0x38f44534e2f82fe 0x5fc7178e378dfa 0xc5c29c89790346 0x14e24bcc3171aba)) (q (w 0xc5e18b8979034a 0x21024bcc4490b69 0x15642ae852508e6 0x38be3028ccc9abb) (w 0x89c71fc2a30509 0x34066a68d009c8b 0x1542692cd250ea9 0x2ec43844e4b898a))) (q (q (w 0x283c3864bb193c2 0x2aac38a49e193c2 0x11cc3764a0f8e4a 0xa9c0f582869c9b) (w 0x77c0088af49ca3 0x395e60c839895eb 0x396600a80110299 0xc5a72dc53b10d9)) (q (w 0xc041374e5d8cd2 0x32b442e4e5f916a 0x1bac431817f1cc3 0x149c4e94e638346) (w 0x214c431873b06ca 0x398c2a7817f100e 0x398e2a78e5d10a6 0x9b2732ce610dd5))))) (q (q (q (q (w 0x389c36b4e67848e 0x199a734c7550ee2 0x37643754e6b93be 0x5fc3e889411c4e) (w 0x25064318861100e 0xd126ecc2d11bf1 0x37646f4834d1756 0x218c2928295010a)) (q (w 0x39b61b28de89bb3 0x376437581a30e76 0x5fc43185251282 0x214c3b08861100e) (w 0x262c0fa8e631cba 0x20c13849418a9e 0x1e763ce83449cbb 0x2b52619c8811865))) (q (q (w 0x25042a84ad5852e 0x1572737c4c51cc7 0x32042ad4e719902 0x213c71386e89ce7) (w 0xc3a73bc7cf1ceb 0x2c0088e798376 0x268c0838dc09cf7 0x212c66988469b83)) (q (w 0x39f63168aba99a7 0x1682691c5251a45 0x246c0e981310812 0x248a73fc5510a16) (w 0x643c3852508e6 0x42449388250d3a 0x5240ad85511cfe 0xcbc0bf81af0296)))) (q (q (q (w 0x212c14b8c229cff 0x36407d4e81900a 0x3661e480450262 0x212442585c11d01) (w 0x3642d040fb90a2 0x142c48d81d301b3 0x2472740c1d90346 0x1db43a3881306ca)) (q (w 0x34041458b511142 0x231c0fa85a101f6 0x534039805d03a6 0x68c0bf8e81020a) (w 0x1ce207dc91b0a16 0x340642888051616 0x368c16c85f70b79 0xb66334834517e6))) (q (q (w 0x68c0e981d901b1 0x26b4032814d020a 0x68c334822f05b2 0x246c32780fb03b2) (w 0x68c2a88c9b0a16 0x212a06cc9411cfe 0x2da442886e9195a 0xb6671688a081f7)) (q (w 0x2fce0fa857504d9 0x38b637e85250dd9 0x7d410b8c4317e5 0x25041b78349118e) (w 0x228206cc1af01b2 0x2fce5a887471c4a 0x204a73fc4c31321 0x2fce5f98e8196a2))))))) (q (q (q (q (q (q (w 0x193c302817f1a02 0x154464d81a30a16 0x3664a080d90346 0x2282671cce30ee5) (w 0x2de2741c74706ca 0x19e435c4e858c5a 0x1e5428081fb003e 0x2b941a284a907da)) (q (w 0x11cc0bf815d0e6e 0xd241a689bc803f 0x5fc08b8a5f003e 0x338c14a8bab052a) (w 0x310c3188e731c5a 0x3ec285864f05ca 0x7e46381f502fe 0x199c07dc62d101d))) (q (q (w 0x231c00f83ed8f92 0x36473789410aa2 0x1814680401f835e 0x139206cc50b0c9e) (w 0x2fcc06c467987ca 0x7c0d185511936 0x201200fc94102fe 0x2f1a06cc7cf1cea)) (q (w 0x27d427b835f0b16 0x1bb418d8aab0d86 0x1b9436c86ef0df6 0x13de239846f08da) (w 0x156a36cc6231575 0x1bf227bce5309ee 0x13dc45387e31c4e 0x25c455d44f79cd2)))) (q (q (q (w 0x1f4a377c7591012 0x27d629288711c4e 0xa544fa8e2b114d 0x36437784f71c5a) (w 0xc6c4d940d982fe 0x2014427873909ef 0x1cf2377c8510f9e 0x12aa27bc87109ee)) (q (w 0x1d2c1b286670c52 0x12ae27b86d9106e 0x12ac3978e6d0fc1 0xd742368bc08957) (w 0x156c2ac828d0522 0xc6c1cd8cb309f6 0x1e8c45387e30e9a 0x12ae255883b110e))) (q (q (w 0x1dcc3b88e6d0e4d 0x25c433344ab8956 0x68c64d86ef0956 0x25040bf801f01b2) (w 0x297200fc8c703ea 0x21b444a80d98a4e 0x2272255c7470eda 0xd2a27bc7dd160a)) (q (w 0x1aa236ccaf51cb2 0x9c2297c5330a5e 0x3a02299c1b50366 0x1ccc40486ef8a4e) (w 0x1f7470c889e93eb 0x1d5470c877095cb 0x3dc710899a9757 0x42c189820d0a16))))) (q (q (q (q (w 0x24442724bc19236 0x8345e084a117e7 0x246c0d782d10626 0x1544576850b0216) (w 0x2f0600f89a71282 0x39fc098803d1335 0x246c3278313041a 0x398c576850b0216)) (q (w 0x2f0600f8bc10346 0xc9433a84fb0a5d 0xe641ae83610736 0x199c31d839a86bb) (w 0x214414a8d5d06c3 0x2b72659c84f0dd2 0x229c37d887108e6 0x156431d866695bb))) (q (q (w 0x177c5184d018736 0x282468045df91c2 0xa541b0855c9a03 0x7d46808e2d08e6) (w 0xd860fa8cb315ba 0x2b765288aef1099 0x42c2ef4cb3909e 0x2f040bf83608bbf)) (q (w 0x20521b0c98b1282 0x205c18882d114a2 0x42c5e0898b06c2 0x21ca1b0c01f1cc6) (w 0x227a680c73d1cda 0x21c43a5852716a2 0x389e52887489c43 0x38ae5288b511139)))) (q (q (q (w 0x208c39e8c1906b9 0x2bbc71588650f16 0xd742938e2686bb 0x7d47108aef1c56) (w 0x262c4a0817f1966 0x68c00f8e631782 0x27d4402401f86c2 0x25041b081a3003e)) (q (w 0x20b4450401f82fe 0x39aa1aec7f90aea 0x2bdc3e34361828e 0x27d618186669283) (w 0x222577c2970ed9 0x2263b8877309e2 0x265c1af81fd0861 0x21414a89bd1b96))) (q (q (w 0x1d5c3ff84318a4a 0x1df420a817f0fde 0x7c4c086e10fce 0x2f0609d8e6a937b) (w 0x1fbc4788cb38e62 0x68c3ab841502fe 0x26f600f88ed137a 0x20e4710ce2d06c1)) (q (w 0x38843764839810a 0x81423d835c9c43 0xd3c41d88870f46 0x388414a892106aa) (w 0xd7647689811072 0x26f400f841502fe 0xd844e988729073 0x68c710cc9b130e)))))) (q (q (q (q (q (w 0x1054476817f1072 0x1db241cc9bd003e 0x5fc713c7731c12 0x7c4c089bd1072) (w 0x1b8429d87f89073 0x1cc2715c17f137b 0x13c471581a31502 0x10540bf87fd0fde)) (q (w 0x812540c839003e 0x1e7c37d808508f6 0xd3c5a488371106 0x8145a4889e840b) (w 0x2d2437d42058732 0x81610282951c57 0x1d2a45cc8b90e79 0x2d261b085271692))) (q (q (w 0x2d2460c48b99172 0x2a0410281a31172 0x1054476898102fe 0x2142102c839003e) (w 0x254c33348b9905a 0x81441c801f11da 0x20e6315880e840b 0x81420a88ed0cce)) (q (w 0x14943ff4205803e 0xc4a540c7ef18f2 0x2a043f54b499802 0x2a060bf86e10a9e) (w 0x2de2600c82d10e5 0xa5441687e31cbe 0x299e1aa8a669ca7 0x51c5bc86290dfa)))) (q (q (q (w 0x394c36f86ed0dca 0x1b96318854f1886 0xc4c67b820d17e5 0x42c576891b0c9e) (w 0x23b44c0850b0dca 0x2fce2a78e768dcb 0x1bc00e86770cf9 0x2bc137855b086e)) (q (w 0x1cdc10f82190162 0x7614a84731b5a 0x1bec037c62316f1 0x310c5f9801d0dbe) (w 0x28245a4401d8a9e 0x2a04372801d0216 0x310c476817f022e 0x55400f89810a9e))) (q (q (w 0x1fe200ec205035e 0x1fbc478815596a2 0x9a419b42198fd6 0x1ce41a982699242) (w 0xcde2a78093130a 0x34c21985ed1bed 0xcd42ad8559094a 0x149c5838b7902b2)) (q (w 0x2da44c2873906a6 0x10ce2a784c51086 0x10de39e83531cad 0x1cbc3148a670e99) (w 0x6da33bc6310e6a 0xb8c2f682ff0faa 0x55c069828d0522 0x2c1c4908397066a))))) (q (q (q (q (w 0xb8e33b83530a4e 0x1394022803d07c9 0x193c73f8cf70262 0x2de4171810b15da) (w 0x153c2858437028e 0x11b403642e39302 0xcc42ad8159043e 0x19d415c867f0a5e)) (q (w 0xa441908aed178e 0x24841cb87d3051a 0x13ec1a981391c32 0x21943c588230e7a) (w 0x1d2a036c87116d2 0x2b9210fc72f0c46 0x2de410f83531786 0x15642078de285ff))) (q (q (w 0x162a190c4fb0e56 0x13ec19085230a42 0xc846ee8bc68643 0x1cd439f87290e96) (w 0x103e15c8aec8663 0x2d241988353066a 0x51c21982ff0216 0x86419b82e300da)) (q (w 0x7c476898102fe 0x68c05682050a9e 0x20b43b9401d803a 0x1b5c3ab8981052a) (w 0x7e00f801d02fe 0x1d8c393852712b5 0x68c2a7806d8ebe 0x8140bf801d003e)))) (q (q (q (w 0x7e2928818803b 0x5fc37184730ab6 0x866404854f100a 0x8640d186ef0e65) (w 0x153c00e88051012 0x70200ec17f040a 0xb446038df312c2 0x8663ea894a840b)) (q (w 0xb9c10c830116f1 0xe640d981fd048e 0xe04137826d116a 0x21414a86310322) (w 0x272c37542e3822e 0xb8e1c081f505c6 0xe041028b1d10dd 0x247217fc853134e))) (q (q (w 0x218a198c2950322 0xbfc3338e431cc2 0xe04198834d040a 0x1bca17fc9a70322) (w 0xbfc37586670c56 0xb8e1c081f505c6 0xbfe0c88e3d10e1 0x6442928e230ab1)) (q (w 0xbfe0c882ff1c6e 0x218219bc8f917cd 0x64417f88531bb2 0xbfe1c081f5066e) (w 0x1bec2788aab0df9 0xb8c17f86eb0dda 0x6446e542e38322 0xd4e1818be685ff)))))))) (q (q (q (q (q (q (q (w 0x154c219c7a70ca5 0x7f4196443789d6 0x11dc4bb44fb85ce 0x2a3c27784ed129e) (w 0x149473581410cda 0x23c3e587790faa 0xe043f181f50116 0x2f9c31783530322)) (q (w 0x14be5f3862f0fba 0x238c4cb84fb1239 0x1a6c359847d052e 0x145c214858b0d0e) (w 0x156c27784ed098e 0x18bc0c883810ab2 0x1f543e58afd0a5e 0x45c1a98be70c5e))) (q (q (w 0x18c4056838103ea 0x1f443468be686a7 0x26321a9c2e306a6 0xd4c19b447d8322) (w 0xd4e0e08df2866f 0x31227dc2d1180e 0x361c03880430412 0x37cc27d836d06de)) (q (w 0x269c1688b45040a 0x14be7218be68a2f 0x31a2a9c0830a2e 0x4cc03c8b5708fe) (w 0x268c01e81071b82 0x38441c08aba8bdb 0x20c28b855310a6 0x247c04d85ec8a2f)))) (q (q (q (w 0x13ec5bc8e431042 0x14ba2a9c9a70296 0x14be1c0864505a2 0xb442978e1117cd) (w 0x7d428b85530c8a 0x281c10245178702 0x21ca297c1910702 0x6441c08c5f1cd6)) (q (w 0x32a2a9c1371936 0x14be297828b1566 0x13ec2f6ca890ac9 0x1d22322c2d11be6) (w 0x191458e886f1782 0x269c0c883810aa6 0xb8c19b85171936 0x38944314553803a))) (q (q (w 0x64464d85530e76 0x7417183370a2e 0x5240a584fa8a2f 0xe0470d866689f7) (w 0x19166fc88608aa7 0x13ee27d83810aa6 0xc4453e81031af1 0x34dc1a3836f1b0e)) (q (w 0x2aaa33bcb5d05a2 0x19dc2a9467d89e2 0x113e5e3844e8aa7 0xe0433b85530c89) (w 0x1c6c244fb89f6 0x14be0c8852e8aa7 0x19de64d8d0110e1 0xe0433b8e6b0c89))))) (q (q (q (q (w 0x14ba33fcc9b0322 0x269c0a6809700ae 0x13ec09b8c9b0cfe 0x7417183370a2e) (w 0x1b1c32b891e8a5f 0x12f44c8468d934e 0x26ac34dc1330256 0x37ca359c03d020e)) (q (w 0x1a344d382d10bda 0x1d2a2f6c1910d66 0x19dc09d873b0cae 0x6441c085ed0cfe) (w 0xb8c19b851709f6 0x1b62171c52f003a 0x8b45ba43378f2a 0x13ee5ae88451596))) (q (q (w 0x5ba171c2e30aa1 0x145e1b7834904aa 0x241a297c36f192d 0x36ba2f6c347167e) (w 0x1d2232bc00b002a 0x9c34d46778a6a 0x19fe08389ab0626 0xb8e171844d0aa1)) (q (w 0x1a36003800902a5 0xd84292894316f1 0x6441c089f51282 0x193a34dc2e3082a) (w 0x344c5ab80451a36 0x10ec03481ce8d67 0x5d407b85370786 0xf4128825902de)))) (q (q (q (w 0x1b6603c80c70196 0x1dfa372c4bf0c9d 0x26c28f878d06c2 0x1bbe1578175012e) (w 0x1fba394c07b02e1 0x1f9c3ff86e10862 0xe040fa835d0efa 0x38c474435d8322)) (q (w 0x5e407b83d28863 0x32c230825907f6 0x21bc2a288a48e6b 0xf4c30886670c4e) (w 0x14da39fc46b0902 0x1cfc39a877d897e 0x268c5ab86530c9e 0x39ac60087ee8e6b))) (q (q (w 0x3754145844b0a3e 0xe0439a847f0196 0x1cfc72347358322 0x6441c082af08fe) (w 0x1741ae87351346 0x10c40a98ce700ae 0x105400e81371b76 0x277a218c69b05c6)) (q (w 0x2f9c3bf8525028e 0x4c00b89270f1a 0x33a39ac191001a 0x9641e98481008a) (w 0x1e40b8817501ee 0x268c5ab864f0efa 0x25c69d81ce8e7f 0x382444e46d98db2)))))) (q (q (q (q (q (w 0x2f9c31387fb114a 0xb4c0c8838103ea 0x11fc36c81030622 0x2b3236cc7350e7e) (w 0x1cfe4d1859b0f2a 0xf4c07b84bf02e5 0xdd4329864f0e7e 0x1ace4d186b316ae)) (q (w 0x25c37781d106e9 0xbbc1ba46ef855e 0x3c40818dc90622 0xabc69d86ee8e7f) (w 0x1cfc1c087350322 0x1acc1e6847f00f6 0x10c439a835d0db2 0x1a6c1718415003a))) (q (q (w 0x10c6704884a86bb 0x39ea1aec35d0aa1 0x6fc73c469b8f2a 0xe0465987ee8d67) (w 0xe047108c9b0322 0xb8c20a835d0322 0x1fbc33e87fc86bb 0x14941b0467d8ffe)) (q (w 0x2de236cc871114e 0xe0433e86d90c42 0xa5c3fc467d8322 0x1cd64f288988ddf) (w 0x105239fc297113d 0xb8e171835d0cfa 0x211a029c0530825 0x104e3e7835d8c5a)))) (q (q (q (w 0x19f61718b790a9e 0x13ea3bec2971095 0x9c73f87870296 0x269c48d864f041a) (w 0xc4c1888133025e 0x153c00e867d0216 0x371a27dc2e30a16 0xe041cd83018602)) (q (w 0x371a3f3c1910cfb 0xd8c1cd821903fa 0x6441c0811706be 0xe645bc87e70ef2) (w 0xe040fa81910702 0x2f9c3f387e291c7 0x238e1c081f511c6 0xbb425287990b95))) (q (q (w 0x156c236846f0d52 0x20bc52385250ab2 0xa5c0c8887b0f2e 0x18a41af8291051a) (w 0x274c14b87dd16f2 0x21b445081910a4a 0x7d427d88e3052e 0x9c4cd435f8702)) (q (w 0xc4c48d8133041a 0xd7c2e5c10b09f7 0xd7e171801d0a16 0x213c39f87e716f1) (w 0xe040fa82e30a9e 0x2d22471c35f0fc2 0x247e04988e98702 0x1cfc085854f109e))))) (q (q (q (q (w 0xe040fa82e311c6 0x188c5f3435f86be 0x1df418d847c91c7 0x23846de8a3088fb) (w 0xe042a78adc9283 0x11f62a7847d0f9e 0x18ec46584710fb9 0xe041cd831b16f2)) (q (w 0x238c1af463b8322 0x11f431d82970fba 0xe040fa82e306be 0x6441c08e188c77) (w 0x25de2928de89297 0xa5c5bc861d1139 0x42c1a685df11d2 0x177e1c081f50126))) (q (q (w 0xd7c23e863b1cae 0x6441c081f505c6 0x42c52288a4930b 0x6444bb8b790c3a) (w 0x7d423e863b0bbe 0x2614171835f0702 0x2de460c87e686bf 0x1f4c5b4838103ea)) (q (w 0x11f6438850b0b96 0x2de22e5c35510a1 0x1f3c0a385cb0d06 0x153c0c883810fd6) (w 0x177e1aa88a08b97 0x7d43f382970ff2 0x29643e3463b8702 0x11f42e58b790c76)))) (q (q (q (w 0x172e00e82e306be 0xe043fc81470d05 0xb8410c463b8322 0xa341488335072e) (w 0x1de43e3891d028e 0x2f0c31d42198702 0x8640c8838103ea 0x64408b85cb16f2)) (q (w 0x74171835f08fa 0x13ea10cc38103ea 0x2bb2146c10b0a16 0x1cfc5a44291858e) (w 0x42c146884f0126 0xe040fa801d0432 0x1f4a10cc2e30a9e 0x238c3e7447d80de))) (q (q (w 0x1bc3e344fb8a9e 0x1f2c190844e80df 0x2de431187d50ef2 0x13ec0378351069e) (w 0x1be23e81910702 0xe043e7831b0d85 0xc841708bc68637 0x24740a38335072e)) (q (w 0x1f543bc87cb0f8e 0x1bc18d8b790c46 0x153c0c8838108fa 0x247a037c38103ea) (w 0xc6e5b4810b1832 0x1fac049810b11d1 0x7d403786ef0a9e 0x153c42843358702))))))) (q (q (q (q (q (q (w 0xc845e3444f86aa 0xeac6dc43218322 0x14cc19043a98752 0x2d2414b887b0752) (w 0xcd41a7844f0126 0x864037831b0216 0xe040fa82e306be 0x6445e187f88643)) (q (w 0x304a19ac38103ea 0xc8419a8147081e 0x1bc1c081f50636 0x1be171835f0432) (w 0xd144b089ab0379 0xb8e03880c68433 0xc6e1998b8f04e1 0x199a190cdab0c9d))) (q (q (w 0xcd63a9833386fe 0x1d8403787550c5e 0x19a45f0435f80de 0x864168876e881f) (w 0x269c3b0875d0c4e 0x2cbc430444f8666 0x113c3a9447d9c36 0x1bc1af875700de)) (q (w 0x113e316876886bf 0x1dba27dc7550666 0xa343b8861d1282 0x42c3ab837f0666) (w 0x1bc3a9835f09f6 0x1bc3a98aef003a 0x13ee292889286bf 0x14ce00980170d45)))) (q (q (q (w 0x172e1b7836d1899 0x18ee42485c11095 0x37f2341c94310c5 0x5435d46ef91ee) (w 0xcd239fc0110016 0x1d54227833580de 0x29143b7475380de 0x1dcc671877113ae)) (q (w 0x1f9e085834d051a 0x1d84471c62b0ed1 0x267c720885891d3 0x247e1bf839891ef) (w 0x1dc23f3c7e711d1 0x743f3494199ca 0xcd43a9835f00de 0x1aaa1afc06f0eae))) (q (q (w 0x1d4e008800b002a 0x1e5c43d882f1255 0x1f9e66a8c268f2f 0x20be44d852510d5) (w 0x21ee1ba825f02e1 0x19a42db82531ac5 0x17f470585fe9287 0x1bc471841492ef)) (q (w 0xd7e19a835f065e 0xc4a227c44f0ea9 0xa344a04985986e 0x7419a835f089e) (w 0x9842db406f80de 0x37cc0728346866b 0x231c1f6435f8c06 0x184c32643ed80de))))) (q (q (q (q (w 0x1eae57d87aa889f 0xf6c22984711025 0x201a463c06f100a 0x743d588c7051a) (w 0xa362fb864c803b 0x761f6806f0039 0x205c1f6c8d1101d 0x76037880f003a)) (q (w 0x153c4078a91100d 0x76037898b003a 0x2b82037c1850e65 0x94457a47ab8442) (w 0x1d524c8c211118f 0x1f624cfc76f0c52 0x1f7a4e5c6290c4a 0x1e724efc9cb19da))) (q (q (w 0x2e8c5af81d905e6 0x1e76329864d0a1a 0x27d6621809319d5 0x246c2c68b670fb9) (w 0x296658287da9413 0x1f3c3f18a090fa1 0x30fc30e86290fc2 0xe82504ca590cce)) (q (w 0x51c614834d138a 0x8843b7886f0126 0x21340fa801d0ff6 0x21ba4e2ca09112e) (w 0x2a943a4876f01b2 0x28244268897138a 0x23f43334749803a 0x21c431187d2938b)))) (q (q (q (w 0x6140c786d49413 0x299e6d9876c94b3 0x3142540c7951be5 0xbdc2ff4ab39bde) (w 0xe144384add85de 0x1ff444c88a70e96 0x1374268812e870b 0xfd44fa890095c3)) (q (w 0x246c1088c5116ea 0xa2c0fa8d290aa2 0x741d183a704b2 0x30405e844a93eb) (w 0x184c4a2855095cb 0x9643a489f506ee 0x1d2600e83a3074e 0x27d63f589011091))) (q (q (w 0x2252577cd350ee5 0x1bda582c7f90442 0x2c1e37a86fd1422 0x39523a4c7491389) (w 0x2d7e0d48b2f9902 0x1d245bcc17f034a 0x1e545a14749803a 0x1f8c31188a69687)) (q (w 0x2f06660887c971f 0x2f863a08deb10f9 0x154448d8211066d 0x268c55283a306d2) (w 0x744e283a71946 0x1d2600e8b790e92 0x2f9e333890112a1 0x1d142398bb310d5)))))) (q (q (q (q (q (w 0x1a6a5f9c8490dea 0x1e1234dc1df002a 0x1b5a3c2c1f51202 0x15425fcca5917f2) (w 0x2f043d24c018216 0x34a434d8b7507ea 0xa2c1d18259152a 0x1daa5e0c1a9074e)) (q (w 0x1d5a60cc8491b8e 0x283461bc7eb0126 0x25f40f08c1904de 0x9641458bc106ee) (w 0x7d40d483a3074e 0x2eb2506c01d0e92 0x21243b5885b031e 0x13ac55b8c9e975b))) (q (q (w 0x2c1c5d68be70ca6 0x824189810b1886 0xe9c58d828b0422 0x2eb664081f5034a) (w 0x1fb218dc2210635 0x199c18d87eb0992 0x30843fc44c98216 0x132418981e1139a)) (q (w 0x2d225e0cc431902 0x310c6408bc10992 0x27d462787f88993 0x1e14329858d1202) (w 0x2c1c1d1810b024e 0x13241a683a10516 0x2eb45fc8bf31886 0x2834640801d0e92)))) (q (q (q (w 0xe841458b4903ea 0x2fe45f984c9069a 0x7d45068bad1886 0x2d22264c01d0e92) (w 0xfd23c2cc431802 0xda434d87a517c2 0x2a5465183a3069a 0x20fa4facaa50352)) (q (w 0x2174431873b16e2 0x18944454a0d8216 0x21a25d6c897160f 0x1be436a862501b2) (w 0xb445d684ab0532 0xa6437444ab8622 0x78413784ab1096 0x65c3338a0d0626))) (q (q (w 0x19a41d383a1062e 0x2a944fa8bf91886 0x1e746748a0c8957 0x8245a28313061e) (w 0xda40cb82b10422 0x12ac55289f517f2 0x740fa87490992 0xc5c5068b488f3b)) (q (w 0x12ac145879d0746 0x2a944fa8c4317f2 0x1d240fa86690992 0x2d3448044ab803a) (w 0x1a9a18dc31b069a 0x7425584c99b9e 0x1d262bb89428957 0x250c162857715e9))))) (q (q (q (q (w 0x2d423cec6691b0e 0x2eca480c535030a 0x61427b89f588e2 0x199c10f89571412) (w 0xbd44a28ae10c02 0xe8c69482f705de 0x84448d89c485eb 0x12ac2a882f50f3a)) (q (w 0x2aa41d383a304b2 0xd7433342f5803a 0x2aa417a835d8f9e 0xcda17ac01d16f2) (w 0x13de6c386691a8a 0x19a42078d4515e9 0x24043a0479d9b0e 0x1e941628af510fa))) (q (q (w 0xda40cb8b751b0e 0x207a480c66906ce 0xac4570c22f1b46 0x24041d183a10352) (w 0x742558669154a 0x2fe42ad4b4985ea 0x326c6958aa51902 0xbd400e8b49154a)) (q (w 0x361c3a4879485eb 0x9642a88aed05de 0x6ea3a4c2f50956 0xc4418789ab0206) (w 0x1d245bc83a69693 0x1e144c04749803a 0xa2c1d181a91306 0x7417a87490742)))) (q (q (q (w 0xb0c57084f68e93 0xe84334855115da 0x12ac3a48aa51202 0x1dc227bc01d05ea) (w 0x2ecc376474991a2 0x2ecc43647858daa 0x32043c28a370e8e 0x5fc0d287859886)) (q (w 0xc4c0f08209074e 0x13dc69585510216 0x7417a89831302 0xe8419d82c49203) (w 0xc4c16882091496 0x74c334810b15da 0xbd427b89010aa2 0x2f3a17ac01d0956))) (q (q (w 0x338c3b886d709e2 0x1bbc33344ab8eda 0x13de17a8aa90a9e 0xe9c1d18259066d) (w 0x1cea480c9a31946 0x6a418b86eb173a 0x374a51bc66902fe 0x33343b94ae186d2)) (q (w 0xc5c1bb4b4d8ec6 0x19a41d383a1034a 0xd1c4b0814c96f3 0x2ece1b08cb2973b) (w 0x1d825e0c92514ad 0x25f2044c54f0112 0x19fc155869b1336 0x5fc5fc83a70746))))))))) (q (q (q (q (q (q (q (q (w 0x13dc5e087670cff 0x238c6f74bcf803a 0x238e2a787610eae 0x22447183171201) (w 0x19a43b08bc1179e 0xc5e00e82f50a9e 0x268c3c98d811999 0x361c2bc83d110ce)) (q (w 0xd341b987a50d36 0x274a471cd2914ae 0x218c3f68bc186b6 0x2f044394bcf8e76) (w 0x383a5f0c7ef0e7a 0x1914690835b0572 0x2ecc39d88630fda 0x2f9c670885297cf))) (q (q (w 0x13d25f3cbf91b9e 0x19141688205069a 0x214c431873b0276 0x153c471867e840b) (w 0xbd400e84f71346 0x1d1c5e087f88c8b 0x2ecc5e7467f9142 0x326c18b864517c2)) (q (w 0x153c27b8dcf11c6 0x240218bc2f5003a 0x13dc4718317146e 0xc5e00e82f50a9e) (w 0xbd42a78dcf16c9 0x24bc4494317862e 0x1916333862b0fea 0x373c3228a9110d1)))) (q (q (q (w 0x238e0c78a8e8c8b 0x191443188530dd6 0x19342758605169a 0x1d82322c54f0ca6) (w 0x23043ff44ab8956 0x38ac0c789c10a4a 0x11ec2788ab69183 0x230443688710dda)) (q (w 0x11ec0c785449183 0x218c429885d0dd6 0xae432284ab1182 0x844104830f1a22) (w 0x2a9452b83a7069a 0x7546e7854f034a 0x49c1d144ab9a56 0x2e6c3298313069a))) (q (q (w 0x1c9c5bc82110412 0x153c3b087730112 0x34ac5fc81d303aa 0x49c5a289048c8b) (w 0x194c32683131746 0x74c0ea82110412 0xe9c51b83769183 0x74c0ea88c10742)) (q (w 0xc3c6748be69183 0x74c0ea8b790412 0x19146958bf91936 0x812480c54f1182) (w 0x23044808be7134e 0x34ac2558c9b0c8a 0x7427b854f062e 0x7435382f51b9e))))) (q (q (q (q (w 0x6440c5870c803b 0x6440cf8700840b 0x1c24316871a833f 0x546c38a8085eb) (w 0x12ae00a8c52862f 0xd1c4b083870621 0xe841d181ab0dba 0x62c0c286fe89ef)) (q (w 0x1c040ca87268c8b 0x21f43a941958c8a 0xc6e18d83f48ea7 0x230638884ff109d) (w 0x22ea480cb511175 0x69c640490588e2 0x12ae43384aa92c3 0x1b4a51bc4ff0ff9))) (q (q (w 0x230423986fb09fe 0x195a540c5590ab6 0x153c3f54ab78de2 0x1b644a84b4d8fda) (w 0x1b6633384c50c42 0x2d9626285510112 0x2de639284ff114d 0x230251bca370e15)) (q (w 0x74678854f1202 0x1564480cc9b04ce 0x2da65b4883e9737 0x2ece39c853510a1) (w 0x1494431854f1a79 0x2d965b2855d0ab2 0x2de42a785251501 0x99c00e8b6519e2)))) (q (q (q (w 0x15642928d3c96cb 0x10dc4504bc18aba 0x2f04640855b0a4a 0x39944314bcf8516) (w 0x14947198e2c97cf 0x32b43694bf38ab2 0x2fcc279871f0e4a 0x2d945e7854f17ce)) (q (w 0x2da25f3c267003a 0x25841d14bf39c9a 0x99c00e8c8b0aba 0x21b24b0c3a302fe) (w 0x2fcc2ae855b086e 0x32044ba44378516 0x39c42798d150b1a 0x13141458267003a))) (q (q (w 0x69c5f38961086e 0x25861d083a302fe 0x1bb442984f31cb5 0x25842a789758e2a) (w 0x99c00e81a717ce 0x25861d083a302fe 0x23965d98b3711c9 0x2c743904b378ab2)) (q (w 0x2cdc27584f316da 0x13cc38c8267003a 0x742628b3719e2 0x3ac3a34b1d84ce) (w 0x22845dd87f90ea6 0x2c7464d8b6916a2 0x2926524885281d7 0x3ac2a787151936)))))) (q (q (q (q (q (w 0x2f82075c267003a 0xbcc5664b1d9936 0x2404172864f0d36 0x320c133855909d6) (w 0x25840d582ab01d6 0x741d183a102fe 0x2d9464540eb84ce 0x99c00e84eb0ca6)) (q (w 0x38b429d82d89203 0x84448082d98ab2 0xe8c1d0817f055a 0x392c21b40eb81d6) (w 0x99c00e82d91916 0x24060d38c9c886f 0xb9427b49618746 0x69c4b084eb1916))) (q (q (w 0x3ac133801d086e 0x2de221bc3a10746 0x2f3c4b0ca810a4a 0x2a06133801d1782) (w 0x13dc4228b5110f9 0x10dc54081a71906 0xe8c0758267003a 0x69c16c44378742)) (q (w 0x1c5442984f709e6 0x218a422c3a310ce 0x1862540c72509e6 0x33c4168864f1942) (w 0xb644ae84eb1a2a 0x153c1d089730562 0x99c00e80eb086e 0x1564677885692e7)))) (q (q (q (w 0x25cc0d38c8309ee 0xe8c21b854f108a 0x10de0758267003a 0x229a27bc2ab0ea5) (w 0x25845e048459b2a 0x74645855c90af 0x74640885704ce 0x33c416c496184ce)) (q (w 0x2e944b0854f12e7 0xab41048211168a 0x7421b81d50742 0x3ae3d680eb04ce) (w 0xc4432784d70aa1 0x1c7a21bc2ef05ee 0x2c723d6c6ff16e2 0x21424b0c0eb06e6))) (q (q (w 0x320c33f8b5113a6 0x10dc34d837312c2 0x10de075834d1346 0x99c00e8c8b1939) (w 0x19fc6418b9a8cff 0x258607583710cff 0x15dc04989430635 0x31346c38c5116ea)) (q (w 0x19fa18dc2670d36 0x10dc4b0831b06e6 0x326c702431b81d6 0xdc417b8c9b0ace) (w 0x153c0758267003a 0x274c54044378636 0xd34133801d0ab2 0x1a6c1b98c9b01d6))))) (q (q (q (q (w 0xc6c2a780eb1346 0x1b646fd4437886e 0x10dc0448cf1193a 0x99c00e831b0a9e) (w 0x3264612431b81d6 0x1a6c3d287190e82 0xc6c1b3836b06d2 0xc6e0758267003a)) (q (w 0x24941b9818b0e31 0x7418d819506e2 0x380a18dc0eb04ce 0xc6c16c8437855a) (w 0x1bb46ce886c8cff 0x13ac329858d1082 0x19fe18d84370cfe 0x193c32684d71525))) (q (q (w 0x224c14c857c9287 0x338c71688511142 0x19fc640855b0a4a 0x1bb233fc31b086e) (w 0x7464588731aba 0xc6c21b867f04ce 0x3ac1b5867f16ca 0x25d233fc31b086e)) (q (w 0x25862a78267003a 0xb64540852513a5 0x153c133801d12c2 0x2d9436c885292c3) (w 0x19fc2a789610112 0x3ac1a6836b086e 0x2d145d240898636 0x19fe0ea82090422)))) (q (q (q (w 0x210464d8b5110d9 0x36444d46d98112 0x320c4e9874d10a2 0xcec19e8cd51572) (w 0x13ac329820d061e 0x65c1a686690ab2 0x3ac0e981d506ee 0x15444a180891906)) (q (w 0x1c5236cc31b0db2 0x326c133801d1492 0x2a04717864e9287 0x326c4a1855909d6) (w 0x99c00e86d90a9e 0x3ae0758089069a 0x15642ad89051181 0x74460cc9b0db3))) (q (q (w 0x2416075808904ce 0x24142a78c9b0acd 0x99c00e808901d6 0x63c0ce87008113) (w 0x1b5c0c586d281d7 0x65421b819d81d6 0x99c00e831b0112 0x214c31588688113)) (q (w 0x159e31588928637 0x1884429490590c6 0x18ec330494390e2 0x373c044496190a2) (w 0x81471488188113 0x99c00e80890eb2 0x20142928e8092eb 0x13cc403854f1012))))))) (q (q (q (q (q (q (w 0x814386881912ea 0x99c00e80890eb2 0x5d426080f88113 0xaac64044c182de) (w 0x2926612879492eb 0x199a549c1a71ba5 0xdc42554b1d9b9e 0x14ec7164b3786e6)) (q (w 0x21b459b83a3034e 0x62c2ac85251936 0x278a59bc62b1126 0x1bca4f1c2ad086e) (w 0x13cc0c5888d0a76 0x74c0ea89e30c56 0x1ad24f1c4f3166e 0x37445f8a4d0b62))) (q (q (w 0x1ad6089800f1642 0xb44603866b0622 0x99c4f188f7166f 0x131408b838f0112) (w 0x12b430749e3963a 0x12b64628479085e 0x3042307c02b1461 0x2d9618984e9006a)) (q (w 0x2da623d82991421 0x6aa5cdc1a71c2d 0xddc1d183a1055a 0x21725d9c1d303aa) (w 0x20fc5ddc52516a2 0x168241fc85310c6 0x2f06327864d0a0e 0x194c27589011ce1)))) (q (q (q (w 0x2f0467b8bc50b42 0x2b341638795147a 0xe3c04482671346 0x98412e83a0979f) (w 0x2d425f0c2310b76 0x1e943a98be78a4a 0x6fc5f084ab16ea 0x5da5f0c267159a)) (q (w 0x2fce1b983a104b6 0xaac064825f0741 0x14dc5f981aa9803 0xf2c3ca8a3d1802) (w 0x139c28988c3078e 0x34ec1898035004e 0x31421e5c68d021e 0x1ea625587a50f52))) (q (q (w 0x14dc3d48bf31181 0x2f8420d840d19ce 0x17ec07c83cb037e 0x1b2c1338acd058e) (w 0x126c1c78089179e 0x215c64547a9892a 0x1ea242bcc810aba 0x62c4f1883f022e)) (q (w 0x2de42a28c8a8f53 0x23040d38c811ce2 0x2b341638795147a 0x2f3c3d4899304ce) (w 0x62c4f1883f022e 0x326c54683848f53 0x23060a38abc870b 0x1a2461c18b0709))))) (q (q (q (q (w 0x1ea43bb4a8d8876 0x1ea6133838f0112 0x215a549c3731525 0x39c25e7cbb3086e) (w 0xc3c4a38be189d6 0x349c3274c0183a6 0x2f842704c1999ee 0x300460c8bc507ca)) (q (w 0x2f861c78089021e 0x834600ccf70c99 0x2f84188831316ca 0xe3c0448bb3086e) (w 0xab47018bb297c3 0x1ea45f08bce9843 0x278c0c58117107e 0x13e427e84928f53))) (q (q (w 0x1eac28c855901a6 0x62c39585450852 0x216c214c1470a4a 0x21543f68aad107f) (w 0xe3c044885310c6 0x2a4c64e4bcf8bd2 0x168432984eb05b2 0xb1c3ca8c19178a)) (q (w 0xe3c0448267159a 0x2da437d4be19346 0x2de427f88bb1132 0x30fe0c5811705b2) (w 0x1e94628856b0851 0x10a63ca84ab07ea 0x30fc2148a930709 0x373c1338acd058e)))) (q (q (q (w 0x2ab42f489e30316 0x2f843d4838f0112 0x1ea46e789e3179e 0x187c44f43858316) (w 0x10a62ae853b119a 0x322c45d8cad0df5 0x15ae08b8b7909fe 0x33dc07c8bc10795)) (q (w 0xc4c4cd8a1917fe 0xe1418882d3058e 0xe3c0448267179e 0x1ea44f181171b9e) (w 0x215441f87ec870b 0x2a3a1e5c85310c6 0x20fe429886319e2 0x1ff22b5c56b05b1))) (q (q (w 0x180a42ac7f50c3e 0xc3c4a3856509aa 0xe3c0448aad03a6 0x5940ae8068951f) (w 0xe9c0e6845908ba 0x8441d8866b0742 0xb64275865309c2 0x2ab411e8a8f1832)) (q (w 0x99c0e9838f0112 0xf2c2b5810d021e 0x17a44f1818b1b9e 0x1ea41c78089155a) (w 0x45c1c28c211766 0x1bac68a88e285b3 0x1a21e5c85310c6 0x106433584e908ba)))))) (q (q (q (q (q (w 0x251c613850319ee 0x30fc00981d703a6 0xe840b2815d0796 0x7bc1048965074e) (w 0xc4418982d3041a 0x2ecc610823d05b2 0xe3c0448267155a 0x74c3d489e3022e)) (q (w 0x7546ba423d870a 0x29dc32986d885b3 0xe84106836b1936 0x2d145568b2b1afa) (w 0x43408781c0870b 0x194c6938a4c8797 0x8346bb83110aca 0xe146b88b2b061e))) (q (q (w 0x224133823d05a2 0x8f60c58117071e 0xac40d583710741 0x2b322b5c1d91636) (w 0x24042b547a984ce 0x193c27583a304ce 0x37c16d82ef05e6 0x8f40c581170f52)) (q (w 0x22dc34888a291c7 0x259608b84ff1203 0x2a3e30e861f111d 0x2292598c3731661) (w 0x1bea33bc5590cee 0x157421488cd0c3e 0x189445144298cce 0x1b644b288e49767)))) (q (q (q (w 0x23960c581171b9e 0x11941d9841d037d 0x2e40d388e50bae 0x20fc087856b0186) (w 0x45c1c7808904ce 0xe8447189e30316 0xb6c185897d0746 0x2e63d4823d01be)) (q (w 0x2e42b581a71185 0xc2c16d897d0746 0x99c47187a901be 0x1be205cc23d022e) (w 0xc4a2b5c84d08e6 0x20fe4d18311085a 0x1ff44538d210e95 0x238e05c83129187))) (q (q (w 0x217442c8c031189 0x227242cc86119e2 0x302450948e594a2 0x266c004803510b2) (w 0xe3c044826711c6 0x278c11e80b9107e 0x88444d40b9822e 0x2ba421448598ffe)) (q (w 0x62c08b8dcf1842 0x8f40ea8d1103ae 0x194c48044298172 0x13ac27f8d11041a) (w 0x373c05c81d50852 0x224205cc23d022e 0x35c2214ca8f1766 0x239444f48e38586))))) (q (q (q (q (w 0xf242028b5891cb 0x2b341618ba50b42 0x259621486669203 0x8f46e782671202) (w 0x187444f4a138172 0x18944464b59913a 0x21325e7c89d1767 0x1d0a5f0c8470c4a)) (q (w 0x19dc3128893153a 0x19fc1d0836b0cce 0x284c6e789651b9e 0x19de0c5823d0172) (w 0x218c67e8bbb10a5 0x300e25a8b249777 0x2eee2758d051775 0x197c45286251125))) (q (q (w 0x224c61d889a9813 0x2ab4604865f114a 0x12d415c8c9b1776 0xc3c1a6836b078a) (w 0x2ba41d086050c32 0x22433f86530c9e 0x75c0ea84eb071e 0x2e433b8a1312ca)) (q (w 0x62c08b8dcf047a 0x2c6c540b993c6 0x1d2a11ec01103be 0x213c44f887113ea) (w 0x13a41fc85128cef 0x240c3fa43f989c6 0x8241d049038ffa 0x235a4f1c30f159a)))) (q (q (q (w 0x23c43f748d78766 0x2e4671855891e3 0xe8c21b892493eb 0xe8c61089249427) (w 0x302630f8d309777 0x284a4adc95b0ebd 0x3ac36b8a13834e 0x14ec36b4c19832a)) (q (w 0x16345338d08987f 0x27d4275876d0ca6 0x299e05c81171832 0x2b342d08cf71789) (w 0x193c3b08a671842 0x27d427584f30ca6 0xe3c04482671832 0x72a4fac0b9022e))) (q (q (w 0xca45118a8b051e 0x191c305865508f2 0x163c462855d0ab2 0x1d3c3ad87690c3e) (w 0x1dc427f87730eca 0x2eec36b428f8eda 0xa3c0bf819501d6 0x3ae08b80b913ea)) (q (w 0xa3e56682c71899 0x187c2ae84ad0ab1 0x3745db43298b1e 0x65c1a383450622) (w 0x12b63ae82d1180e 0x1da232acb090329 0x373c256876f0d22 0x2e605c80eb095b)))))))) (q (q (q (q (q (q (w 0x3ae69483730ea5 0x1a6a348c0151cf1 0x195a4facd2906e6 0x63c52c86f11a52) (w 0x15562aa8a108caf 0x11a2378c377073d 0x2f8c38c48d791ae 0x1bfc54981a714b3)) (q (w 0x268c4fa8a5694cf 0xa2c50283a0976f 0x28160a382211b6e 0x216c3758b6910c5) (w 0x13ac2194bbb90ba 0x1c7c23d8299179a 0x1ba2219c0b90da6 0x1bdc37e86eb00aa))) (q (q (w 0x84448d8e71031e 0x6945db83a70516 0x157202acc431b9e 0x156640805517f2) (w 0x2e4e0d28b93176d 0x194c5c98bf9165d 0x224556805509d6 0x15621985a3071e)) (q (w 0x10ce6948b931749 0x2cbe4d18ae91a21 0x2b3415c8d2114cd 0x299e38587251842) (w 0x27d41bb82ef1599 0xe9c1d182ad0556 0x268c02a8a670352 0x1c6a02ac0b904ce)))) (q (q (q (w 0x2e46e7872311a2 0x1bac2e386e893eb 0x39c40c786f70dfa 0xa2c10483130216) (w 0x2ab458d83a71886 0x373c1c7808904ce 0x266a2e3c05513ea 0x2d94274831307c6)) (q (w 0x6942e34bc58216 0x1a22e3c05513ea 0xf4c20d844b0b5e 0x5a40b083e90816) (w 0x4d40858c0b01ee 0x83c189830f02d6 0x75c53e82110412 0x2c6c1d38485014e))) (q (q (w 0x6943358aad14ae 0xe3c04485c709d6 0x154365826713ea 0x2ab45fc8e70814f) (w 0x586053838f0112 0x283418981e10f09 0x2b3415c88c309e2 0x5ae5fc8dcf04ce)) (q (w 0x283415c84f11185 0xe841048313061e 0x5ac0ea81d306ee 0x27d41c78089155a) (w 0x5840538bf900aa 0x29e02a8dcf12ca 0x1a141df85c914dd 0x1824305832b0d32))))) (q (q (q (q (w 0x163c57f88c50c8e 0x1544fa41618c3e 0xcae519887682d7 0x2dd44c4879508e2) (w 0xa2c15684f7159a 0x2a4c5568d29074e 0x99c1c780890352 0xab46f0837687d3)) (q (w 0x13de1d183a7147a 0x7540e982ad0de1 0x99c1f484f68b5f 0x29c0b581a900aa) (w 0x2b346a48d10814f 0x373c053896482d7 0x281438a405580aa 0x1c743858dcf0da6))) (q (q (w 0x37ba053c0b900aa 0x299c05343e98c3e 0x21da053c0b904ce 0x13de3ca8c5107d2) (w 0x171e52b83731312 0x224c4458b690de5 0x170451145c9911a 0x1bf437a86f70c13)) (q (w 0x2b3416385c68c17 0x2eea342c267176e 0xc4c08586999522 0xe9c2e4c2090b92) (w 0x2b32342c685034a 0xe9c1568bb70b8e 0x171e0d282671a52 0x2b3416384f71491)))) (q (q (q (w 0x171c34244f784ce 0x171e05380551b9e 0x1fd44498d210e85 0x2f1467b864e8d0b) (w 0x22434c8acd0a16 0x29c02a8dcf071e 0x99c56682b90d0a 0x234446146998b8e)) (q (w 0x2b3415c86850d32 0x1a166e785c704ce 0x74c1bb85c90741 0x373c34285c983aa) (w 0x1a162e380a700aa 0xe8c1d3825909ed 0x1a140d485af0352 0x30ea27bc0a70b8e))) (q (q (w 0x171e44e88951b22 0x29c6e7843312c9 0xac41d0443389ee 0x2b340b581d905de) (w 0x1546e782670b92 0x15621984f7014e 0x16bc5668a2902d5 0x13dc21980550352)) (q (w 0x1b5a02ac267014e 0xa2c156876d15ae 0x69452b83a7124a 0x1d7c6218c4a814f) (w 0x1d843b68aad08f6 0x29c48d86d70ed6 0x1dc2053cb931426 0xe3c04480a707d2)))))) (q (q (q (q (q (w 0x1d5c3b980b90e02 0xa3a053c0550ed2 0x181412c864d0422 0x118c32f83a3074e) (w 0x1d5c393835b0a6a 0x99c053876d0e92 0x1dcc05c87011b9e 0x16820b5c0550ed2)) (q (w 0x15640bf8bf90b5e 0x193c32684eb0a1e 0x275c32f87710c0a 0x29c393853506b6) (w 0x1d5c3b9816b0ede 0x15605c80550e02 0x1cfa053caad0ced 0xe444a3416b855a))) (q (q (w 0x25741888b370aca 0xa3e1688b45070a 0x14d455689d90e39 0xdac3d686ff0e22) (w 0x1c7c33f83a1069a 0x1c94391828f1202 0x2e41c7808904ce 0x29c16c428f80aa)) (q (w 0x8341d381270ca6 0x2d145958d7d0622 0xe3c044826705a2 0x29e02a828f154a) (w 0xc4c08588f70ccd 0x268c48081d515d2 0x259402a8dcf04ce 0x29e1478dcf014e)))) (q (q (q (w 0xa3e0bf8b090c89 0xd9c1b4867f0e7d 0x2a944d183a3074e 0xac4552874a8563) (w 0x29c0bf8185051e 0x187c58e40a780aa 0x2e605380b90e36 0x39c2147c5350e81)) (q (w 0x2ab40d48a0d09e2 0x35f418882d9074e 0x22413382d11656 0x2a940538631071e) (w 0x2c72158c0550172 0x18c415882d98852 0x1d0439f40a7814e 0xa3e14789d68563))) (q (q (w 0xe1631884290cc9 0x28421c8c2390d65 0x2a945fc43e9919a 0x10ce02a80b9014e) (w 0xe9c1b3836902d5 0x61455287410746 0x2e4053817f0866 0x12b402a40a780aa)) (q (w 0x187c43b4055814e 0x1c7c279885c814f 0x5ae4ec886c8173 0x10ce446862b10b9) (w 0x118e3a1862b0e75 0x12b638584f30fd9 0x13de37f84f30e75 0x174c2e884431ba9))))) (q (q (q (q (w 0x1726481870a8b5f 0x1746434861f10e1 0x31406584030099 0x19161098d3e8807) (w 0x7233bc2631b85 0x373c569401d8a7a 0x15d613385748d0b 0x1052297c14b0a5d)) (q (w 0x12455f46999736 0x1cfe43b89348de3 0x105a3a0c549162d 0x15e424344178bae) (w 0xcfe2ed833e890f 0x35aa3a4c6691c61 0x18844db478581be 0x24061618a968f5b))) (q (q (w 0x32b2481c37d1b7d 0x19a435849358a7e 0x22d61bf88b48d63 0x17322d2c56d0b49) (w 0x14fc35645cd8ade 0xe261c489fc8d5b 0x27022a6c54d0ccd 0x268c57445418a82)) (q (w 0x10b64d1842c936f 0x171a134c04904d1 0xe340bd45c78c3e 0x270601d8baa82f7) (w 0x92229fc53f125d 0x15245fb4249836a 0x27d60248c2e925f 0x1b0a3d5c0490f55)))) (q (w 0xe342a646c38702 0x18de33186368a9b 0x15f229ec53d13a5 0x150c1ec45498a92) (w 0xac42e089ec87b3 0xfd43a987a51b06 0xe465a083908a87 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,14966702233),(15,105559358136384),(16,138851822311333313209921278889463568990242),(29,516126),(31,9187577560622870315190),(35,7822338328240803946633),(36,516155),(37,1049431081818857606),(40,1115127104774152607910333941118177508008804358),(41,12175328513094859710491),(42,106115153772591),(54,113260166905886),(55,864776894657339423),(68,1004403328526319663),(83,15368921207),(84,8781713157805590560972),(92,117657945636953),(108,481935193209561117),(117,7121294485150974025840),(121,64383048328715367900954771),(125,105561102745655),(159,117570471193471488694116358),(167,12483526811),(168,1076465869292830766),(170,837720113527865376),(176,1393961290351188456828018152536515480259936280),(181,563008783468150844),(189,292170473846255545673081675803),(202,10470228001),(203,106115557187614),(206,10201727009),(207,10201079841),(219,282280554095039643588122443794),(220,64878166204451),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(243,2089335797133173826439968242941962),(244,4612231019410489835577),(249,100067236446375),(250,95663820357678),(251,100066833784966),(252,1076474122610204806),(255,1026942225236975816),(256,13282196230454150496295),(258,105563317084191),(268,7158183480145871257746),(271,1116992773615968284),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(285,837765199746654346),(286,1026919682631073959),(287,1053937981860438154),(288,589330187723269991831885406374),(289,1053944579064422538),(292,1115158413742489773173568690765327174625009678),(308,19647258443764787920977935),(326,1121529913449144499),(327,8449311416028442288188),(328,1094492919233421465),(343,515041091202301341315915432076),(344,810742502202245148),(345,105564995960976),(346,1098997069220085824),(352,36272091640008663909163026),(354,1071985919098454186),(363,837769598330101906),(364,136355682959407),(365,1089973376486105234),(366,1089973376620322962),(369,62870046285209169762017416),(370,16711983320),(372,4612100385331395076128),(374,20771621605574722358532351492748804162),(378,100065759649816),(383,292764765259030545),(384,35968457975834282608156703),(385,117659958960218),(388,966715),(395,8966144558197707735208),(397,14362271834),(398,544997684231462937),(400,9187451442787652133043),(404,20605488388512722794080813832794030112),(405,1031390842705281072),(408,292766964282286097),(409,64877494804527),(410,8781708649255677567146),(411,8412557569709464420508),(412,423388948413538329),(415,932341341542989959),(425,8966081488009433268358),(430,927841585105322046),(431,8966135550998989988018),(432,232760536037201896823593369631),(445,292766414929133593),(449,105565600006207),(450,16241336382),(451,85772310077578),(452,463901001410535438),(456,71939757079058826493313158),(468,43435205845006),(471,64878166204483),(479,14794739153262386675778),(485,1022435325195247754),(491,9664208929),(492,67792777975494571154230079913749659658),(495,12027736550504451858438),(498,113263121064070),(499,552184129301761446926760394886),(500,5313225305311360630832),(502,864757655217373246),(506,1053941280395296874),(508,74961592138866218084008086),(513,435805674616520401644369838214),(519,8670987650768647307402),(521,113261912449102),(522,117660630597718),(523,8670969627573977489550),(527,128656686547147),(528,113263389532298),(529,128656552321162),(530,128656686538890),(532,16644980855),(533,58830449516621),(534,136905439469735),(536,62264291747488338907881504),(537,14362271856),(539,106114214764689),(542,1117025756146180201),(544,117661569204254),(551,136905507012789),(560,936862535504150670),(561,117658214129692),(574,136355683942519),(578,14027440272),(579,1103484724587069579),(580,14295900304),(585,282280555275775397087943393298),(588,1094478076094898330),(590,133055269994707),(591,117661972979858),(592,133055135768722),(597,98967590600794),(598,963872585039945786),(603,1090000867967975594),(608,465519862336850895076083253388),(612,12953436223),(614,869287097797943326),(634,601692660903777071975251804186),(635,963856092365529116),(637,6845866075),(641,9187505488733838868674),(644,8412692696941886718105),(651,6899861494274374975636),(660,563013732679770189),(663,102815948316811),(665,13087326310),(668,1810588),(669,508958440845213713),(670,9187482920149911568416),(671,8965680619808069476383),(672,1116943290961494033),(673,74962330094179964650061980),(674,562999986569347103),(675,517963990832963606),(676,279805582076014258702233362449),(677,562999986703556637),(678,64876488024095),(681,10470252679),(682,4612194984013179781153),(683,1103511113872875695),(689,5436465182),(690,1917155),(691,8322474071),(692,118209782366355),(693,1089984369185931345),(696,297140974714950986839901093940),(698,105562780344367),(701,4390834055681307074608),(706,517971138665267270),(708,39549157744366023161490262293113553030),(709,14942313105852063088706),(716,13282196222757367775272),(718,16644907208),(719,16644907176),(720,15638003880),(722,297137347494716228791800496162),(724,481939042305957930),(725,508958441114107983),(726,133605830877331),(727,1067481765285863566),(729,56630956245047),(739,8929278040516198195250),(740,1116994972370288696),(741,851283145185796126),(742,307042076882487431396084695084),(743,8781708637711678005421),(744,16643973210),(745,15906717868),(746,15906472108),(751,61577013731387),(758,601709890642780653209114591366),(759,9187523448699811020850),(762,1121529913113510099),(772,4612231016111888195632),(773,8633724811369777594384),(774,4612194984015730008111),(775,8965959893569615552647),(778,71939498851661743459262606),(779,136355885498585),(780,134706416484532),(781,136355885252788),(795,37783396511001936975593504),(797,1053955570891857998),(798,4612231004565807792185),(799,4464621021529240969264),(800,8191327264457341984921),(801,869297544433631403),(802,128103306305670),(805,837769598330101899),(810,869297543158366241),(811,58337017233056073467043871),(818,966718),(822,14351864145614343323654),(823,966686),(824,122406174417886809864421391),(825,14315123789751604543522),(826,15089887040847405711394),(827,1941645),(828,65289927305010855409795206),(829,3318025),(830,294653608033182348305372545055),(831,1121499123834822825),(832,14499591230488700059682),(833,117659959001207),(834,133602676686911),(835,14499591248083033849922),(836,3187015),(837,8781582527024694870155),(838,12483518599),(839,3186987),(840,4624869765682821461177757282156678),(841,6899906541816393212043),(842,869298093920878737),(844,963872585375948886),(845,1026921332435419304),(846,80273610948638),(847,7785007935948780691535),(848,14647165200672710262850),(849,80273610948710),(850,1089951383434608754),(851,12953436206),(852,15052993570294320398402),(853,80273610948720),(854,50033684897821),(856,8228121655819296432294),(857,873798942822842502),(858,4929217333710565580711211585167494),(859,2434136767347830231678982132613144),(861,702641815480746012),(862,851278747542053002),(864,13318999627365622546498),(865,35738154893343),(866,88516995022928),(867,1116972981198831736),(868,15973671119),(869,16644989123),(870,1053922586415644778),(871,125903880405126),(872,16040878255),(876,9150512885652368621600),(877,136355885326525),(878,68915893003520062491336849),(882,136904030486741),(883,62127709175822),(887,14362787959),(888,562999985160208413),(898,684627416971264024),(899,116009685147786),(908,810742502202212376),(916,66498483964537087903039633),(917,414381198463688735),(922,9150639005139001606187),(923,48383813476369),(927,869293696008708198),(928,481935193277063238),(932,1004403334030155911),(936,544997684231471129),(937,98967590600816),(954,67103352950441144154128578),(955,128657760305326),(957,102816552321087),(958,927784408554283055),(959,837749804301860922),(961,864771402066083904),(962,103366643605651),(963,927821796849270862),(964,963869287847886934),(966,80273610948698),(967,292181355543848785120500170783),(969,1099011914909532372),(970,1026919683100868776),(971,33853022344527157685223464),(972,3948026620722459328591),(974,71032620078056829302931594),(976,6936818042712114741386),(978,98967590600828),(979,128100688592944),(980,100617260695599),(981,3948013091778883608607),(982,544999332425170969),(983,292764215570333721),(985,1121515062860415036),(987,851282596369686674),(1011,136904432836775),(1039,1071985917487882413),(1042,707150362641645626),(1043,463043376503913561477931032658),(1046,562985691509030944),(1047,15704342621),(1052,105561102934080),(1055,136905439502486),(1058,136349911810141),(1066,136351925067834),(1067,9150512885655724081184),(1068,1053944575707963435),(1085,4462605538907061055616509398958228),(1108,864786795631353905),(1109,67103352950441137912012874),(1110,1026942225639678146),(1111,71939720343209862184943754),(1112,4612167953620597465117),(1113,2287612463763440263185),(1114,292764765259038737),(1115,136349643227225),(1116,7600409874877357883424),(1117,136349643309145),(1118,783720353071489158),(1119,1094477525197996179),(1120,414381199000559647),(1121,9150422815860588953631),(1122,544999334170386520),(1123,1026919682966642856),(1124,48383880593439),(1125,48383880863775),(1126,9664512081),(1127,9664339998),(1128,66527366463550),(1129,130857723322563),(1130,1026940026280878283),(1131,589328375662890811123247399054),(1132,8412670175645416308881),(1133,4787213233618450788608549353701516),(1134,1058448728514674830),(1135,100617059246215),(1136,1094478076094898346),(1137,8633945524040772264110),(1138,1117025756011806782),(1139,1058439924568932382),(1140,14362271774),(1141,508958440845156369),(1142,105565599940671),(1143,12886392895),(1144,102265051127866),(1145,14362288247),(1146,16644751479),(1147,16242098295),(1148,136353804632183),(1149,12214804599),(1150,16644489335),(1151,95),(1152,8966135536155247419546),(1153,292766964819157017),(1154,14362312823),(1155,8965991420966902775942),(1156,8121147482),(1157,4169256928722152669222),(1158,563016481123033141),(1159,544997684566941737),(1160,109413085282471),(1161,544997684231585830),(1162,4464643552723061112888),(1163,1062978716488294539),(1164,4611978786491987329056),(1165,136904768675993),(1166,292766964349403167),(1167,292766964349526048),(1168,292766965087731744),(1169,50582903848991),(1170,869298643206905886),(1171,80273610948732),(1172,869296994744795292),(1173,2028448957264014187371642338213922),(1174,14899863727),(1175,481935743771074586),(1176,136353804157047),(1177,1117005969500332110),(1178,563012081935450129),(1179,85770296524860),(1180,117659958960158),(1181,819735405792378934),(1182,8781442908839042203787),(1183,869298093920985248),(1184,16643973150),(1185,136353804116058),(1186,136905573982361),(1187,1121529912374952103),(1188,136905573671081),(1189,544971293066715167),(1190,869293696008290350),(1191,14315123807345938333762),(1192,1117010367815278650),(1193,136353804115998),(1194,136347428249630),(1195,136351656632350),(1196,8228094636420488282251),(1197,113255871938590),(1198,106115422896301),(1199,846779546229497995),(1200,1053955568677011516),(1201,3948026620172099510298),(1202,136355682959422),(1203,8781708627814328426662),(1204,1089999759597133854),(1205,68726993649696),(1206,1062978718233223343),(1207,1117025761380720704),(1208,1116998272918937664),(1209,9150548914452743045152),(1210,927847637990088785),(1211,9003105606937009897652),(1212,8781708649256751546509),(1213,117661167575174),(1214,103916131229862),(1215,61057616845031901366419595),(1216,102266259095598),(1217,12483674175),(1218,6752183905009883537450),(1219,85766269542459),(1220,1116991675178483832),(1221,12886327359),(1222,292764765326147615),(1223,783706608773414958),(1224,1049464069583937707),(1225,16309330130),(1226,932347939015483531),(1227,216198623187427342),(1228,999917329071677587),(1229,95668787273862),(1230,8781519474430888452238),(1231,133053121749022),(1232,869297544702107818),(1233,2040037),(1234,102816619348115),(1235,102816619372691),(1236,71939277598834094817542286),(1237,12282380423),(1238,1071985917487980717),(1239,15906513068),(1240,544999334170386519),(1241,4611978786491785805853),(1242,133605831188693),(1243,136905439477927),(1244,517946946456313882),(1245,6494024117452704669832),(1246,6862837365449247113248),(1247,1121529913046130869),(1248,9150404751430273728542),(1249,563013732679901275),(1250,136351656427582),(1251,62129655111697),(1252,563009333223710749),(1253,12214788211),(1254,3947882487389488463886),(1255,8633918497494601515146),(1256,136904768397491),(1258,842270998262898835),(1259,563016481593065532),(1260,563012083009683516),(1261,8191291231260732743815),(1262,71939720181062681064751242),(1263,16241836151),(1264,1116998270905163831),(1265,869298094457897134),(1266,9150422825756194070571),(1267,7600923311626445979695),(1268,7969961806681882173575),(1269,3800308532600788828174),(1271,1071985919098314891),(1272,130300517449788),(1273,1071985919098216587),(1274,481918149437308975),(1275,62129386684433),(1276,1067415239395770385),(1277,4169243409676597714961),(1279,4353683833214512390169),(1280,1071960626908471438),(1281,932341341543014539),(1283,851216067862069280),(1284,136351656632410),(1285,79169199677487),(1286,62266431921130044836724768),(1287,83568789553176),(1288,563012083009585200),(1290,1026942225639629000),(1291,8191291231262544814215),(1292,968389382498336903),(1293,7084387452663326171179),(1294,12214837311),(1295,37783396506510984953520184),(1296,16710967385),(1297,544997684567400496),(1298,136903694622889),(1299,563012083009781840),(1301,133605831123122),(1302,544971293200973849),(1303,8597209675625951494338),(1304,1094477526070509718),(1306,71939277558301698171396231),(1307,1116994972370542650),(1308,1094477526070542490),(1309,869297544030929050),(1310,12953428128),(1311,134698563764284),(1312,806209212203679826),(1313,1121530462131003561),(1314,133603213631638),(1315,123617277192009961460531234),(1316,810746350761476216),(1317,1982691),(1318,1094498968359362743),(1319,4612095881731566354463),(1320,66528171769918),(1321,7919591486),(1322,1121529362552316105),(1323,106115489833113),(1324,58337017233059922631131160),(1325,119311374639255),(1326,3948017612972643049501),(1327,134702725243050),(1328,508950193568473105),(1329,8191327264457945694343),(1330,515043509127709532471063355532),(1332,8781650092566124912779),(1333,133605830336563),(1334,1099011914909311159),(1335,62129655570505),(1336,62129655578703),(1337,1117026313418997970),(1338,68727262249051),(1339,119303320600608),(1340,423381800648433681),(1341,9039994589287724515463),(1343,9150688559029158297774),(1344,117657945735257),(1345,133055471313042),(1346,134698563895388),(1347,61057026490673648194666635),(1348,8966176068551893532811),(1349,14942425704639981224002),(1350,66800715464475091397607563),(1351,16241336439),(1353,106114483200145),(1354,106114214789265),(1356,97318457368710),(1357,100617059377302),(1358,563001636373659677),(1359,100617260589203),(1360,846779546028318867),(1361,119302380970016),(1362,106115422724249),(1363,5903647236803349586055),(1364,12215238719),(1365,68725584363552),(1366,15772401871),(1367,292768064666525721),(1368,562985691509096473),(1369,6862999537922155135070),(1370,68725584363600),(1371,810742502202146832),(1372,8781708649255543324826),(1373,64877293453343),(1374,50583642456090),(1376,1121529911972421813),(1377,999917878962176135),(1378,423388948413816857),(1379,50583642456138),(1380,136905506881749),(1381,68915671624569631903293594),(1382,100617260744872),(1383,68725584314442),(1384,13356163207),(1386,508966136822898735),(1388,53199119357155448965939336),(1389,15638003879),(1390,133605830926517),(1391,56631157571639),(1392,869297544030847121),(1393,12282150963),(1394,71334740848004539675189385),(1395,75264598393051414915244183),(1397,1121529911972389045),(1398,118209782366361),(1399,10469998625),(1400,12953452605),(1401,114904870944799),(1402,1026919682631098536),(1403,51682885484599),(1404,75264635254961033997729862),(1405,927847080649941007),(1406,100061799997494),(1408,102266258841655),(1409,106115422879917),(1410,1053944574902657067),(1411,128650847346794),(1412,106115422748829),(1413,563013731270271005),(1414,71939757254660724556947470),(1415,1071985919098855626),(1416,995398333932773533),(1417,4612231017211802476632),(1418,563013732679901244),(1420,2535600817311215543840439949131810),(1422,7919616047),(1423,846779546028163211),(1424,14161469587),(1425,8597155608787634299030),(1426,8929224049554385174726),(1427,18777373889419200718953653516160606242),(1428,950311204596441114),(1429,1094477526070575272),(1430,423389497565749318),(1431,1121529360605962420),(1432,8412584596254762442891),(1433,62871706699349633019265160),(1434,4612231017211802509404),(1436,136355885252797),(1437,914333540640178315),(1438,846779546028187787),(1439,1058449279075721355),(1440,130857655886011),(1441,9150679560625795203240),(1442,133603213631654),(1443,3948026620171965292558),(1444,873798944970449034),(1445,2434178864865468816020628893401122),(1446,1004404977257005114),(1447,563001635836788765),(1448,62128581632032),(1449,16712106073),(1450,113261912137782),(1451,9187505488733100589209),(1452,136355683164272),(1453,842273746773524627),(1454,842273747780214938),(1455,62266800878531166566334496),(1456,102816619511955),(1457,9187582063671802265800),(1458,8191322758109472415894),(1459,563012083009781839),(1460,563012083009314833),(1461,71939757254709658328088714),(1462,136905506881717),(1463,932325396946477102),(1464,563012081130143773),(1465,508957339655839761),(1466,927840490828922958),(1467,7969889740291080093831),(1468,136349643407449),(1469,71939277558301698439864459),(1470,123616834470152191827386402),(1471,8781650092012006416459),(1472,106115489833105),(1473,7637771797866612899974),(1474,73449401725068866288173190),(1475,8781699639858607767720),(1476,8966117537701804040339),(1477,1121529913046376658),(1478,1121529913046393045),(1479,136351656673399),(1480,8929021365024385925136),(1482,134706416558269),(1483,1071953480082833547),(1484,111611974123661),(1486,846779546229506194),(1487,62129386938416),(1488,1058470170803429546),(1489,134706416525492),(1490,136905439903924),(1491,68727261855773),(1492,927841584031326247),(1494,133056611410026),(1495,7084391996402779259034),(1496,1116992773347090489),(1497,7986897008),(1498,1058448728716075162),(1500,563016479981961241),(1502,124807120593075),(1503,4169256928723025002513),(1504,136905573982376),(1505,4169256928723025125408),(1507,122105197422654854925770786),(1508,2398355985747708993565),(1509,819754099772031030),(1510,508958440845205521),(1511,16241320048),(1512,50033282228250),(1513,133605831155925),(1514,8781442908838773792903),(1515,562985691509022737),(1516,71939277553795349765021835),(1517,119311374639250),(1518,4169256924873861890073),(1519,589330189051575192122328989834),(1520,133054732361806),(1521,106115020095645),(1522,1094478076094660755),(1523,563012081935835168),(1524,7121294492848293650486),(1525,8117414157133615882380),(1526,70427603630808318149271692),(1527,7637771781922016583734),(1528,1121529913046163637),(1529,8117436682278578372756),(1530,544755278406032920444406988938),(1532,10470162465),(1533,1099011913835569335),(1534,7933036814230610911367),(1535,968391031765778567),(1536,1121523864725569715),(1537,74055635675445591335919814),(1538,864795044317896860),(1539,133603213631623),(1540,66527366340670),(1541,873796744135131270),(1542,8966135548799832473746),(1543,8191322758109472145551),(1544,8191322758109472145542),(1545,32989308665882),(1546,4612194960923368357905),(1547,71938244391981243870298246),(1549,968374537145409671),(1550,7969889744139572134023),(1551,136905573859496),(1553,1121515062055239728),(1554,1876088),(1555,16712106151),(1556,32989308600346),(1557,36574359992920014725111846),(1558,1049460773398061206),(1560,8744666513181148037259),(1561,1089970077414260850),(1562,8412584591307564245127),(1563,927843781712404495),(1564,119311374540934),(1565,4353954082181329248306),(1566,73147133340642768407642226),(1567,5313171251669196079134),(1568,6715119280076557205518),(1569,113259361722383),(1570,564559297937638673671957897362),(1571,12886081569),(1572,579413066993516285054074077322),(1574,98967590600734),(1576,837768498281513018),(1578,8781492450084345192587),(1579,71939498793112749145948328),(1580,8781501455634198216843),(1581,8412557571358731862166),(1582,100061799694365),(1584,12483739711),(1585,85765866643483),(1586,71938244450550581296488618),(1587,71938244450550581296488621),(1588,15638143144),(1589,4612194984014454849553),(1590,864790096045736000),(1591,824256600088977543),(1592,6457018031068129869854),(1593,563016481592803357),(1594,563012083009675324),(1595,864749957629435968),(1596,423388947809566737),(1597,102816283992218),(1598,963875878675734592),(1599,71937949244090909535092874),(1600,13825605713),(1602,7084094716488523907097),(1603,8412557571358731853959),(1604,9003105614084372316335),(1605,136349643128921),(1606,481917598943272974),(1607,73450434864344629054169222),(1608,563001636373930013),(1609,8670987641421523443850),(1610,68725584314394),(1611,846779545893945483),(1613,1278045),(1614,85768215920672),(1615,58829241188382),(1617,106115422920864),(1618,216198623187427345),(1619,7195099482442733838508),(1620,102266795712559),(1621,102816619479187),(1623,8781708649256550097071),(1624,105565330817087),(1626,3948017612972643278879),(1627,1053911039865626654),(1628,4612230988619063730201),(1629,67103352950441142543122578),(1630,589315982623528591052822945822),(1631,788210208870621214),(1633,788223404620783751),(1634,130307765969102),(1635,1004399485672153223),(1636,136353803911227),(1637,8191322758109472088199),(1638,68727262109756),(1639,1491007),(1640,1067475718978773158),(1641,7600603553302110019631),(1642,16443531443),(1643,65289410570967669760229521),(1644,1004422028345139366),(1645,34760085716187645504610333),(1646,1116992769454751774),(1647,599230082367074495295177474248),(1649,761886),(1651,111612913737874),(1656,136353804386393),(1657,1053910488633172043),(1658,106114617516192),(1659,134704335896755),(1660,15638077608),(1661,15772401839),(1663,134702456807590),(1665,999905232766230695),(1666,70428120319816607574114498),(1667,133606367969458),(1669,1071984816164249742),(1670,85768014356507),(1671,4612231017211802509372),(1672,1089973376687440038),(1675,58639839069350577686372486),(1676,918845935957803149),(1678,7121262966551994310710),(1679,136353804632126),(1680,562982392370028573),(1681,68725584298016),(1682,927841582420713487),(1683,14564352151),(1684,106115020071065),(1685,106114214731921),(1686,508942495779250208),(1687,62128313196576),(1688,7919493182),(1689,64877293592638),(1691,1117026313418735794),(1692,18112759891526742782501747786997104674),(1693,12282093703),(1696,114912791191690),(1697,8781708650907428307148),(1699,130857656164558),(1701,67103352950438944727810182),(1702,16711819465),(1703,1094498966211616915),(1704,4612231001815283662877),(1705,62871780364736984255660168),(1706,136905573720214),(1707,71938244396500787288752267),(1708,7158160950600714502278),(1709,846779545692528779),(1711,14430101679),(1712,4612194984015260254237),(1714,797205861105492048),(1715,59380607868958),(1716,7158160955549590634634),(1718,932341339932188702),(1719,783706608773414975),(1721,4243165518152532746269),(1725,1062978719843999914),(1726,1094477526070599854),(1727,563012083009781808),(1728,136355684065397),(1729,9150675030637351862389),(1731,124806650757288),(1732,8412557571359201657000),(1734,106115422871725),(1735,134706416476340),(1736,133049028092016),(1737,128656686153840),(1738,1116978477884440669),(1739,869298093920968871),(1740,7121285486199667286183),(1741,4280162597888548397106),(1743,846779546565165203),(1744,106115489980585),(1745,914334090999971996),(1746,8670987630975357599883),(1747,968374535332282392),(1748,8670843516337842946223),(1749,1103498469489172659),(1750,265738769448386574),(1752,1071985919098495146),(1754,98967590600806),(1755,3947868970543292342289),(1762,7932973744041330139274),(1766,532543),(1767,516143),(1768,1076485117055426698),(1771,6936696433977169379421),(1773,100616455266439),(1775,15053106169082238533698),(1778,8781708621766947094667),(1779,8781582520977380950155),(1782,117653516066849),(1783,7919616059),(1784,562985691509096480),(1785,1094498968627724434),(1786,100067437764742),(1791,7896075754493575372886),(1792,4612194984015260246045),(1795,1117010365533356064),(1796,4612194960923368480800),(1798,103907808657434),(1801,8929061901823508865193),(1802,8781708622316568699019),(1806,136347831435357),(1807,16643981405),(1811,292766414526480414),(1814,9664438288),(1818,68915671624569631903293579),(1820,1103503417291497651),(1821,1004420376393031823),(1823,8781438404139701903502),(1825,16241320023),(1826,8781492448434943303822),(1828,7600761188634916823101),(1831,136903694819497),(1832,8781474434036165386382),(1838,644048834728902694),(1843,2287671011108687552526),(1849,927820694384508960),(1852,7158160957197448724614),(1854,463920793559425055),(1857,85769423691837),(1858,56629211357215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576071 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f644f85c71119 0x227c42e8d910f59 0x95c57a45c78e3e 0x274e09e8bd08f5b) (w 0x8fa4f6c5610d45 0xed42fe49fd84a2 0x284e6f787f8940b 0x28a63f7852b0e61)) (q (w 0x21c46ca8cdb0ff9 0x1c52519c74b114e 0x61e3b186ed030e 0x299e1b883731311) (w 0x29f61b483671311 0x1a42548c3711311 0x77c524800b0022 0x268c31883670cfe))) (q (q (w 0xa94353467f84b2 0x34ec5af81128d23 0xdac19d85db0502 0xc3c189866b059e) (w 0x5fc35381eb1a22 0x15434883a103aa 0x1ef468787c48d23 0x2a5e3e087bf0f86)) (q (w 0x2afe0f585d912cd 0x150a569c2cf037d 0x40c3d045438542 0xb0c2a147a1861a) (w 0x9cc11987a08a87 0x1bea2a1c543068a 0x1fea2a0c8610a82 0x1cc43f787ed1ae6)))) (q (q (q (w 0x326c024803b0a86 0x326c0d58541070a 0x21da2a0c2a902fe 0x36246c088811b36) (w 0x6944b945438572 0xe840bf82a90a82 0x150602a86a70d22 0x150e6c4854310f1)) (q (w 0x1fb23d0c0491379 0x1243d0887989e2 0x26f66f787fc92e7 0x176411a8b4118c9) (w 0x1a9c67d854095af 0x230c3b8454180aa 0x2ba6304873e9187 0x10f63238a510879))) (q (q (w 0xac46c18ba70f49 0xd341b5836706d2 0x1ffc6a887308c8f 0x11f433380490fda) (w 0xdcc55947ed82fe 0x11f432387ed06e2 0x229c42286608c8f 0x227c44c85c114ce)) (q (w 0x1fb61a68647114e 0x17641b482350589 0x218451988a29567 0x2acc3238a671467) (w 0x1543538a4b0fda 0x1d4a2a0c5410d22 0xfd46c187a5162a 0x2acc1a6836706d2))))) (q (q (q (q (w 0xe9c52582a50746 0x191e02a85410d4e 0x28cc5fc89730709 0x1cfa1c2c3a70552) (w 0x1d4c4c48d83118a 0xe1467883a306e2 0x1cfa348c2a1054a 0x3ac4c48d831362)) (q (w 0x1a4452b8dff1a52 0xe9c1c282a50542 0x150402a86a70c8e 0x2acc30483f481d7) (w 0x1d4c1458a4b0e7e 0xe1612c8367054a 0x23922a0cdef0fe9 0x36645a2443d887a))) (q (q (w 0xb4435386d11a6e 0x24b43f546478cd6 0x1ffc2e08a710d23 0x163c02487f70ff2) (w 0x1243fe87f90fea 0x154323898119f6 0x3ae47a866701d6 0x227c44c884513b1)) (q (w 0xca44494647914e 0xdc457483f48653 0xe8c14582a50542 0xa8454847ed874e) (w 0x21161d383a3054a 0xa9415083710ea5 0x24fa472c3a70746 0x18243de493f86e6)))) (q (q (q (w 0x1efc3e187c50f76 0x2a5a3ddc28b05b2 0x1eee3dd82d915e2 0x34da16cc2d90d4d) (w 0x1ef6168856511c6 0x1efe44682990de5 0x1ed43e2852b09e9 0xd3409b80550e5a)) (q (w 0x6ec1d08a890296 0x301c5a28d7d0ad2 0xb6416886cb0f7a 0x149459a42d981d6) (w 0x1b3449386a50d56 0x9cc1a1814b104a 0x150c60d8569061e 0x31ac37d472d865e))) (q (q (w 0x229c44f8899109e 0xaa41ce81ab0e5a 0x24b46c6828b054a 0x249c65c8704873b) (w 0xa0466180950d76 0xb3c2a1833b03d6 0x1c6465c82b08a87 0x150c18781eb0f4a)) (q (w 0x6ac323836b06ce 0xe741d0834d06d6 0x5fc16c8d8d01d6 0x150e3038c3a873b) (w 0xa944a6838514f9 0xe741d183a706ce 0x1d4a1c2c2d904ce 0xa2c39f83f50c12)))))) (q (q (q (q (q (w 0x254140439d854a 0xe76150839c8c13 0xe1621483850ccd 0x2d1413f89a11a6d) (w 0x15941c2866b05a2 0x1eea16cc2d919f6 0x3ac16c8aed05a2 0x36246158876870b)) (q (w 0x26241fa8c330ea6 0xb0c1c28d8d03d6 0x10a4085831303c2 0x3ac16c8aed05a2) (w 0x33ec58e86a6870b 0x2bb41688429070a 0x253216cc0eb05b2 0x24aa1c2c267073a))) (q (q (w 0x24aa1cec5930b22 0x29c43f5459383c6 0x43c6058b970bb6 0x1fa40f5830f0626) (w 0x1cb651486608c8f 0xd343238c5106e6 0x17042c783850742 0x260c02487ff0fee)) (q (w 0x288a075c0eb05b2 0x1cb21c2c5c10516 0xe141d0834d06e2 0x1ffc3fb85c101d6) (w 0x38b2075c2d90092 0x3ac333438588f6 0x72a075c2d90a82 0x197432d83591516)))) (q (q (q (w 0x1e4431985970b2a 0x243430f88751052 0x170430f87f50bc6 0x150630f888b0516) (w 0x27642cac52510d1 0x222c2a083a1069a 0xb64075861f1126 0x223430f8a1281d7)) (q (w 0x2722075c2d901d6 0x17043fe874b1b2a 0x1506453889f1132 0x1bec23d8d65114d) (w 0x38744ec4597913e 0x69c2cb83a1069a 0x18322cbc89f114e 0x211414589810af6))) (q (q (w 0x17043fe8597074e 0x26f42a088a7113e 0xb6407588911132 0x150649a86e081d7) (w 0x165e02a8cfb1301 0xa12075c0eb05b2 0x75470942d98456 0x18ce15083a08c1b)) (q (w 0x24fc6da464786e6 0x1cb623a8c9e8cbb 0xa0a39fc0550f89 0x21e43fe42418482) (w 0x1e8615487a08f77 0x15a209ec13d125d 0x37468b47bd859e 0xd123e2c113002e))))) (q (q (q (q (w 0x36243f4c30f04e6 0x163c4fb860a904b 0x224c1f4888a8c17 0x245c3fb43e98c16) (w 0x15a616985688c17 0x1c8243cc0951bc9 0x22dc5bc88bb143e 0x10f6214843d09fe)) (q (w 0xfe2486c1bd0589 0xb4c08686010976 0x20521fcc49b1712 0xc9c69644bb8a8e) (w 0x1e0c3558705129b 0x8140cf875892e7 0x32403881ac840b 0x2c4c40a49b1819a))) (q (q (w 0x59406449c99032 0x272440949f7819a 0xdbc1a149c9901e 0xec1c089c89427) (w 0x28a66788a1f81d6 0x272421e8327141d 0x3ac1028a2919e2 0x2d1413f8a5e887b)) (q (w 0xb443688c891a6e 0x240469b49c98d96 0x24061688a890aca 0x19ac4e486b51489) (w 0xc9c3a8443d887a 0x1fe43fa870b0d6b 0x1d4607580490fca 0x23d421e8a0f8cce)))) (q (q (q (w 0x28a61aa8a2c887b 0x206440a84ff1625 0xe04386880f1026 0x28b64b280eb0076) (w 0x28ce480814b1939 0x234445b497392e6 0xfe44c581f512e6 0x28b433582051392)) (q (w 0x1f921fcc43d01d6 0x283a21ec0491b9a 0x28a438d497387f2 0x215430f8893101e) (w 0xfe43a880eb12e6 0x1d466e6881287f3 0x163c2b083d50b09 0x2054408810b09ce))) (q (q (w 0xec1c08807101e 0x13c44c5875119f6 0xfe40758a1f09d6 0x6443b6458592ca) (w 0x25ae450896b0ea3 0x1cca4b9ca07068d 0x1e0c0c289010296 0x52c48049c98eb2)) (q (w 0x6640c8869d0e4e 0x1b2c35949c99392 0x28342788a33140f 0x52c6f98565155a) (w 0x42c4e48a071202 0x16141688a45134e 0x35ea480c3f901d6 0x161c40882170abe))))))) (q (q (q (q (q (q (w 0xa4c2df85c104d6 0x584402890f03c6 0x206430f858f1812 0x20044058781101e) (w 0x243e70488928b0f 0x161c33388550c3e 0x269e17e80eb022e 0x288c2f384791631)) (q (w 0x163c1d781b9118a 0x187c48a83250ee6 0x269c0c887690373 0x3ac08b8587052e) (w 0x240421e898105fa 0x288a192c0eb07f2 0x187c48a85c10406 0x203c40c881102c2))) (q (q (w 0x586400880b0f02 0xebe3fa8c090d21 0x199c30f85950c6d 0x6e21d7c3af06aa) (w 0x187c0c88915072a 0xca20dcc1910ed2 0x6e41d7883b110e 0xbf41928cfb02c2)) (q (w 0x161421e85e9022e 0x58607583f91202 0x3ac0b0896b1025 0xc4c0f0891282c3) (w 0xf5402487f90fea 0x21a20dcc10b09ce 0x187c31a8355199a 0x224a192c66710aa)))) (q (q (q (w 0xfb433383250c3e 0x13ac27884150372 0x3ac1fc890102c2 0x6e60f58b4482c3) (w 0xc9638583270b91 0xd241a382cf0379 0xebe19e83108653 0x25c20e85d708c9)) (q (w 0x3c40d1812a87db 0x1be037875887f3 0x11a22c2c0e3153d 0x18e42f345878bb6) (w 0x4345ad45958736 0x18d60d1816e8b93 0x18e611a82cf0695 0x1bc0cc81910e4d))) (q (q (w 0x6660c8869c80df 0x200640281910ebd 0x231640781910ed1 0x6643c148d191a2) (w 0x20244b188048333 0x11406349019022 0x10a416889729227 0x1f0c14b837f0666)) (q (w 0x38244534333913e 0x3ac40b87fd122b 0x205c199889f0f86 0x1dc2199c16101d6) (w 0x199c40b89638702 0x10a24b5c16101d6 0xccc119896b1472 0x199c3de88f492d7))))) (q (q (q (q (w 0x205c4b586c712c6 0x26f44b1c16101d6 0x2dfc491496b82c2 0x21c43fe87710e56) (w 0xd441a7839c92e7 0xcca1cec3990bce 0x1241ce49a7925a 0x13f41bd8b26873b)) (q (w 0x32c1fb83e4937b 0x1c8c08581a309ce 0xa7c37d8071137a 0x20dc3cf839d0516) (w 0x213c23888911106 0x205c2ae89bd89d6 0x1484291847101d6 0x213c5a885270e96))) (q (q (w 0x1ff44b588f5134e 0x584438889f12c6 0x1bec14f839c92d7 0x148c290896b012a) (w 0x269c427847116a2 0x220c41b879f10e2 0x3ac40b8891113e 0x58419989630ffa)) (q (w 0x25ae66487fc8667 0x25924d3c16112c6 0xccc36389a70ad2 0x5844b187fd0092) (w 0x21e62ec88788667 0x29324b1cb51109d 0x2ab44b149659652 0x199c21489650aca)))) (q (q (q (w 0x1d2c43883810a4e 0x3ac40b814b0ee2 0xccc09b8161113e 0x1ff448a87c28703) (w 0x3ac40b8381113e 0x176c4b9491582c2 0xe0402e891512c6 0x24560b0889f0666)) (q (w 0x9ac1a8834f0b25 0x1241ce826908f2 0x1cd414b8dad052e 0x220c41b879f0f86) (w 0x14843fe81371122 0xe0443889150a46 0x227c07588170666 0x11ac1ce426982c2))) (q (q (w 0xa14534828b0b27 0x220c41b879f0bb6 0x18c02e80eb102e 0x26f446447358ffa) (w 0x213c23887710ffa 0x2244134873512c7 0x205c1c0896b00ba 0x148c290889f01d6)) (q (w 0x245419985270e96 0x29a2134c16110e2 0x20dc3cf85d70b26 0xe722c9c7fd1106) (w 0xa5c2c9884f08e2 0x1ff444188370f3e 0xa2c2c989628e6b 0x1cd43e185d9050a)))))) (q (q (q (q (q (w 0x149c291874b04d2 0x224443889150a42 0xe044b5806300ba 0x227c07588170666) (w 0x1614363426982c2 0x9a6199816104d2 0x9a4199c1910ee1 0x5860758161102e)) (q (w 0x352a134c4c302ed 0xe0625083c90962 0x3042258c06716f5 0xd5431b43818702) (w 0x164e0f582828b0b 0x224a194cb1f0651 0x215430f880f0b0a 0x10f621e86668b0b))) (q (q (w 0x187c2c284fb10d1 0x18de0718d4e8b0b 0x1cd63b5892f0ebd 0x14fa3cfc19118d9) (w 0x2b8c60947c386aa 0xd541b28730906f 0x245608783129123 0x245ff84a11431)) (q (w 0x185449e801092c7 0x259624d8602927b 0xec4270496b85a6 0xfec1f24973876a) (w 0x26f660a87ee934f 0x2c3a495c5c51255 0x27264da8a7303fe 0x2a12503cb630c9d)))) (q (q (q (w 0x66c38f4a0d8b82 0x73c4864a0f8dee 0x8cc5c1490d8382 0xed400b8c0c943f) (w 0xd544ec4a23876e 0x246618c8918945b 0x1f6a519c2390379 0x27843e44a678c46)) (q (w 0x2144497887293c3 0x4f44024a699136 0x1f9440487331022 0x14640b5886a827b) (w 0x20620b5c8ff14d2 0x1ccc40488111c02 0x24bc3a24a7d9026 0x1fdc52e87308e8b))) (q (q (w 0x1d5c52ec7ef0fd6 0x214465a88729517 0x1d62548c7731136 0x34cc3af4a97982a) (w 0x187c4234a9f8ec6 0x122c4604ab3909e 0x3ee07d87c895c7 0x1d623ccc8ff0f31)) (q (w 0x15144204ae9905a 0x2bfe0c8881095e3 0x156a587c1911011 0x32d43b64b1391fe) (w 0x2c3e5878762962f 0x1d6257fcaff0ed5 0x606399870d0302 0x29da37fc1890dfd))))) (q (q (q (q (w 0x23fc2ac4a7791fe 0x299e53388989633 0x2d4258dcb1710d9 0x15cc6a14b1f8322) (w 0x2cd631686649653 0x2cde1e383c90a6d 0x2b8a5adc8ff18f1 0x32d44084b5f8a3e)) (q (w 0x156431e86c296c7 0xb4c0de463d91fe 0x37c33c46c38132 0x18b43e946798012) (w 0x2a4628f8a9096f7 0x29ae6098a6b0cbd 0x2e0e40b861f101d 0x299e4ab8cb514cd))) (q (q (w 0x2e4e44c861f1115 0xc2430f88c50b09 0x1f0c3b84585865e 0x16162c28b9b902e) (w 0x1bca5d3c2990711 0x2eae0bf81a716b6 0x2eac5f18cf50cb9 0x23fc19780551302)) (q (w 0x69c5ad86fa8cbb 0x24fc5a14bab82fe 0x26045d58be319ea 0x197430f888500aa) (w 0x14e418488fd1566 0x23fc197851f0b0a 0x21c448483088b0b 0x2d0e30f83088cbb)))) (q (q (q (w 0x1f6a2c2c5850cb9 0x1eca445c88b0c5a 0x2eae2c287b38a3e 0x2ede40287c30ebd) (w 0x2d8e3ac851f16c5 0x8dc1f283cb09c9 0x16d44c085f71836 0x1dd433480890b72)) (q (w 0x14dc223843b16be 0x23fc59b832f097e 0x18b43e48b630c9e 0x2eac1aa8759101e) (w 0x2d7e2c28309176e 0x1db25b1c18b16a1 0x69c7394bab996e 0x1ce25dbc8ff02fe))) (q (q (w 0x1ba23a2c35b0e8a 0x1f72374c84b126a 0xe9a5ddc88d0c5a 0x16843294a25944a) (w 0x2fde5db8bc5944a 0x1b7a578cc8115e1 0x2cdc5fb4bff8c5a 0x16145af851f0a72)) (q (w 0x20241aa87b296bf 0x1b123d9c58516be 0x2104238851f11fe 0x1ecc59b8bc510da) (w 0x1f8a2c2c58516be 0x6442ad46c595be 0x147c40c877308e2 0x23fc2c288511142)))))))) (q (q (q (q (q (q (q (w 0x34ac69487a48ab7 0x69c5ad86fc8f67 0x2db43d24b5f82fe 0x1bf44538a93144a) (w 0x2d7c3338b5b0c3e 0x2a4c3d94b5f91fe 0x63c0c586fd0e4a 0x14e43b9889316be)) (q (w 0x147c2c288510ab6 0x60c37f455b8092 0x161630f888c8307 0x23fc02488d11555) (w 0x197427586ff9736 0x8142ac48d18ab6 0x23fc28f8b5f89d6 0x23462ad88d10a16))) (q (q (w 0x234407589330ccd 0xc22499c8ff0092 0x2344075893314ce 0x34c2499c8ff0a3e) (w 0x3ac49988411412 0x24ce47f88d10092 0x282638883390ebd 0x299e47f84eb0a3e)) (q (w 0x2e6e47f85ab1775 0x23943a981671b41 0x1b444df85ab0c8e 0x260447f851f0cd6) (w 0x299c1848b9b00aa 0xcbc29c84eb0a3e 0x1d8a472c8ff0a16 0x24ca19cc7150672)))) (q (q (q (w 0x2396468855b11ca 0x24ce420847110d9 0x2f1647f804906b9 0x2f145cdcb9b0cc9) (w 0x23fc02a84eb0092 0x21a459a87d2978b 0x33ec5e2898097ef 0x165a5e2c8ff065e)) (q (w 0x23fc504459791fe 0x147c5e2855a9413 0x361a468c8d111ca 0x694694893f19ea) (w 0x239437f865c91cb 0x13ac2898a73003a 0x234459b84d10a72 0x2252289c55b0972))) (q (q (w 0x2c5c44a465d9636 0xce237fc8ff0b56 0x299c37f88ff0a3e 0x144c285851f09d6) (w 0x51c3ac43398ab6 0xc4c3f383108dff 0x299e5bd88688fcf 0x16d43f38b9b1411)) (q (w 0x111c289850b0672 0x264c59b8537142a 0x234433484d109ae 0x12e427580490a3e) (w 0x302444943398ab6 0xce44288049114e 0x142c56287248a27 0x13ac28f88190a26))))) (q (q (q (q (w 0x234647f855b0672 0x1cfc562c62d0fc5 0x12447f8cfb0cca 0x18b43f387e28e7f) (w 0x135c2da88930612 0x2a44449873f0cd2 0x285422388d10a26 0xce44448b370a6e)) (q (w 0x1b6219cc55b0972 0x37c301451391fe 0x2d422adc4e3181a 0x1cca36cc86d161e) (w 0x227a06cc81101b2 0x41409645858b0a 0x158c3af412d81e2 0x29e05388848ac7))) (q (q (w 0x1cfe5dd8b510825 0x17f2468cbbb0611 0x159444584130d3e 0x18b4397469f91fe) (w 0xf0c1e28536942b 0x29fa19cc3390787 0x1c9a548ca6d05a2 0x6040c187010326)) (q (w 0x60e1be86668303 0x1d5a0c9ce4910a1 0x15d4136437d8a96 0x349c1884b179886) (w 0x2dee1bf8bc29637 0x1cc25cdcaa91389 0xdf63f787ff06fa 0x27aa5e2c8b10eb1)))) (q (q (q (w 0x27ac3e44c198126 0x27ae6e78afb101e 0x1e5257dcdcf1881 0x2c441a482cb044e) (w 0x2e12610c15f02ce 0x23fc66e4b85967a 0x29e647f8a789857 0x273a42bc8ff10ad)) (q (w 0x5240de49cf920e 0x30be470849900c6 0x31063f281910ead 0xe92625c8ff06b9) (w 0x5240e04c219842 0x314e26e8a30989f 0xd1262fc4711129 0x31ae4838149037a))) (q (q (w 0x313a5c2cb3d170a 0x104462f4c4f8296 0x317e47f845508a6 0x1c7263ccbab15a9) (w 0x24bc39a889516c6 0x31ae0a58c6a9907 0x4264cc5f90c9d 0x31ac4e74c9d8a5e)) (q (w 0x2d7e2858b5e939f 0x2c6e1688b1b1499 0x1302374c6e910a1 0xd1c02c82cb176e) (w 0x31ac4e7834917ca 0x1ba24e7caa506d6 0x1d7c388818b1702 0x2eda374caa506d6)))))) (q (q (q (q (q (w 0x27f41a44b818a3e 0x2e041d28c83026e 0x147c4e780070dd2 0x1d8a374caa506d6) (w 0x273e552871516c6 0x1e643fb4b8190da 0x1f3a3ccc51f0fd6 0x60e47f88050306)) (q (w 0x23f40c188ef1a65 0x122c3cc8b85180e 0x14e42b289b514e6 0x34cc4b041838672) (w 0x1b6c53688fd0ef6 0x159428f834d02ce 0x213c31d8cd292c3 0x23f46998851100a))) (q (q (w 0x60c4c58a9103ea 0x29cc245879912c2 0x14e419c8565136a 0x333c332418391fe) (w 0x301c5dbc8fd12c3 0x1f3a5f2c36b170a 0xae46998ba902f6 0x4dc1a48347042e)) (q (w 0x333c54f81f50a32 0xdac5f28a9111fa 0xce428f87990306 0x26d4539848b0a72) (w 0x2d9a0bdc8ff0aca 0x21b443888690b1e 0x5ec420887310d6 0x1f9458f875682f7)))) (q (q (q (w 0x60e3fc87eb0a3e 0x1f1c3168c611a65 0x36840b38cf48a33 0x1544c0864718a2) (w 0x1fd40c18519137e 0x146647f85650fd6 0x15623ccc2330379 0x211c53782ed1002)) (q (w 0x206c428863b1096 0x1dd22acc8ff1086 0x2a1434f481b9932 0x23bc3328bbb0b82) (w 0x210e4458d308d3f 0x1f8c542c62d1a61 0x23bc421869f1126 0x26d429b84270ab2))) (q (q (w 0x17a40bd86310aca 0x1b1444945598a3e 0xd2a34fc8ff11de 0x306c61781630f32) (w 0x25ac3bb86c585a2 0x137452247778aca 0x156452687771087 0xce429c817b0a32)) (q (w 0x30d461045598aca 0x1dde1b58b851b42 0x14dc1e785590dd2 0x14e419c851917e2) (w 0x14660bd8565136a 0x15666588a850fa5 0x1ddc2ac896b0d89 0x21a442088670a72))))) (q (q (q (q (w 0xce428c87ef17e2 0x20220bdc56502f6 0x21cc2e0884115aa 0x21b40bd87b5139e) (w 0x146442087ef10d6 0x5ee29c83390a3e 0x23fc19c88550879 0x1d5c50e8aba887b)) (q (w 0x1d2435945198ffe 0x16fc3d089170ad2 0x1c2c60485e10316 0x3ac3ab88e5146e) (w 0x2154238858f0a32 0x10f459b89c90fea 0x5ec29c85d90ff2 0xce43fe87eb0fe6))) (q (q (w 0x2154333443d91fe 0x10f419c88ff11da 0x15465486668a33 0x10f44c0851910aa) (w 0x25b221ec8ff0672 0x271228cc4470876 0x31922acc8ff11de 0xb542ac8c4506d6)) (q (w 0x12fc5fd86010596 0x146429b8b290966 0x5ec29c82350bb2 0x12e43ba458f887a) (w 0x16c469b44b98966 0x17861a3834b06da 0x1f3c3ee8b1f0ea9 0x163c47f8b9a8ccf)))) (q (q (q (w 0xf3c1e885368d8b 0x8e41e58a448dd3 0x58c47047778b72 0x10ec3bb85e10b62) (w 0x12e429b8a91088e 0xb440bd8b370a72 0x12cc25f8bfa8bc3 0x2fec42185e08967)) (q (w 0x12fe16884b314fe 0x1b1210cc36b0431 0x10f621e858f097e 0x1fd43e3838315bd) (w 0x209a1c1c8ff0672 0x122c302869f11fe 0x12fe3ba864f1036 0x163e44681e50fb9))) (q (q (w 0x23fc28f8b5f097d 0x17862fa8774897f 0x2cdc1c184bf0879 0x1f7460c876c8707) (w 0x67c5a844bf911a 0x18b45808d308beb 0xce43f587f50f8e 0x2a34fc17b19f6)) (q (w 0x6f4117815f144a 0x126c3098345068e 0x2cfc3ba864f1036 0x2eec698415f86d6) (w 0x23fc5548a090b56 0x2a940af84eb0b57 0x147c1c18cfb0d3e 0x5ec59b843d0a72))))))) (q (q (q (q (q (q (w 0x3a143ab415f8dd2 0xe0e3fa87c70fca 0xd7647f8ccf06b9 0x1ba429b85030dc9) (w 0x27ac2fa84be8d3f 0x7d410b8ccf06ba 0x10ec28c85b9003a 0x147c1c1869f088e)) (q (w 0x19a40bd843d0672 0xe0e47f815f199e 0x1fac3fa8a850f8d 0x289225fcccf0672) (w 0x184c66a8d871622 0x173c2d584eb0c9e 0x111c21d85190b6a 0xe0c25f8aa50d3e))) (q (q (w 0x14e428f815f0cd2 0x60a0afc17b087a 0x28cc2dd41838672 0x29142f08b89021e) (w 0x23840b18a388707 0x19ac1c18b1b0b62 0x10ec2238b370a72 0x10f40af84b30a6e)) (q (w 0x1ef41c8416382f6 0x58c33485b9180e 0x12cc29b84470876 0x58e0af817b0306) (w 0x16e43f382370795 0x1a7c223843b0b6a 0x23fc02a89810bb2 0x60c16882188307)))) (q (q (q (w 0x10f40af81630ad2 0x1b620afc17b0a72 0x2e040af88410a3e 0x1fbc42085390a3e) (w 0x2d6a0afc33902be 0xa7c4c64163831e 0x60e2388aa282f7 0x1e5210cc1910ea9)) (q (w 0x104453c4339854a 0x126403188e08707 0x57e1e1815e8723 0x57c3ba84b919bd) (w 0x188c31488a28787 0x1f7c30e87e08877 0x4340de443b8876 0x157221ec3151836))) (q (q (w 0x23fc475444791fe 0x12ce47f851a8933 0x132a25cc8ff099d 0x23fc28e44bf91fe) (w 0x114647f84508997 0x1152229c8ff08a5 0x23fc29d445591fe 0x146647f8a50899f)) (q (w 0x2cb228dc8ff15ed 0x23fc5a7451d91fe 0x7d647f81f48a6f 0x260229dc8ff1921) (w 0x23fc27a455d91fe 0xd8647f836089eb 0x152044c8ff0111 0x23fc5a3405591fe))))) (q (q (q (q (w 0x16ae47f8a9c8ad3 0x3aa2d8c8ff1639 0x23fc61f40eb91fe 0x58647f81608b77) (w 0x2f322e7c8ff1201 0x2a6c62d45e191fe 0x1a7e243864e8beb 0x7ac3298211172d)) (q (w 0xa2234fc6690d3e 0xb3c18581bf0056 0x19a462c89588d8b 0x1b9609b84ca8db3) (w 0x7da374c3b71409 0x2941434777805a 0x277a3d0c1f7172e 0xc0469647b585fa))) (q (q (w 0x1c40b847e7852e 0x206e14f891c8fe7 0x209e27c84fd0d51 0x1282433ccff0c9d) (w 0x25c23348eb896a 0x15414b881491db 0x6b247fc7b50fbe 0x124a480c0c900f2)) (q (w 0x1792249c4a5098e 0x10d623b8b13086a 0x45c28086b9077e 0x644721883310fe) (w 0x1ed43ef8055102a 0x298a1dfc6310ede 0x194a252c54f021e 0x1ae6189850195b6)))) (q (q (q (w 0xc8c0e5824d1845 0x34b45bd858b063e 0x1e6c419887f086a 0x1ed43ef8055102a) (w 0x64427583bf0e42 0x1ed43ef8055102a 0x2c4a1dfc4290ede 0x22724c0c46d0a46)) (q (w 0x34e42f243bf877e 0x247418f8323086a 0x1f7a4dac191131a 0x21324e2c7b5107e) (w 0x7d42f384711abe 0x194c2c6866300aa 0x23dc3da87df102a 0xe8424c8b909393))) (q (q (w 0x205402a81f505ee 0x1c8433187b50fbe 0x2e8c27588f70a16 0x23dc28385a10c9a) (w 0x26543588d04939f 0x30f44db8b2f1b1e 0x20d4087810d0d4a 0x193c331805503ea)) (q (w 0x27143da87df0ca6 0xe8414589c893bf 0x205432789df05ee 0x18240d549c991ee) (w 0xdac0878c0b0676 0x23dc189830f024e 0xa941d3860d1b42 0x20d44e489cf03d6)))))) (q (q (q (q (q (w 0x1f7c40a805503ea 0x182621486630f6a 0x22724e4c5251969 0x153c27146098c12) (w 0x43435246798cf2 0x2c408c8446939f 0x1be42b5829f02f6 0x18240418095013e)) (q (w 0x14742c0842a8163 0x209c5be839c8233 0x11c427c8b130232 0x153c5c386528233) (w 0x21fc2758119109a 0x223c304879b1066 0xb7c033889d11ee 0x153c57984b08233))) (q (q (w 0x225c1148c330232 0xa1411987fb046e 0x22740588b9703d6 0x814087810d0d4a) (w 0x42c3908609071e 0x1ed43ef88f70ede 0xb7e23888ca82f7 0x30cc08c817b109a)) (q (w 0x8dc11487fb112e 0x2e5c0f582850466 0x43c08686a50162 0x1c84304838f040a) (w 0x1f7c47b876f0216 0x2272058c89d0f6a 0x2c42ed884d05be 0x300a08cc6090ede)))) (q (q (q (w 0x194c3278d0509be 0x19a42ed811909d6 0x271441a88f70162 0xbcc26c864e8163) (w 0x8cc03382db0b0e 0x3c2ed830f0512 0xada08cc54f013e 0x1a4232825b017e)) (q (w 0x2954281850082f7 0x20d4440817b0832 0x27c2ed8609071e 0x1f7c0f588f70a9e) (w 0x5ee05882730f6a 0x161c5c384d90ca5 0x4640f5817b00ca 0x1f7c04f88f70a9e))) (q (q (w 0x273a08cc5db0f6a 0x46447b817b821e 0x26d208cc7b50fbe 0x11c416f84f909fa) (w 0xa2c3cd883310fe 0x2134304876f0162 0x46447b810b0e42 0x20fc44e87b50fbe)) (q (w 0x1682058c7b50fbe 0x3fc0024119985a 0x1dbc102898c85b7 0xe3c3da87df0216) (w 0x6443b7439d8c12 0x2c605884288857 0xefa232c8ff1139 0x23fc251844709fa))))) (q (q (q (q (w 0x11fe23f889d07a6 0x128e003800f0225 0x9aa258c42b0c11 0x390c42f450183fa) (w 0x11ac240847e8a3b 0x1c8425888351102 0x1ed43ef851d0216 0x2c43e08093109a)) (q (w 0x13e41df447f8ede 0xefe05887c109fa 0x86c2e2857b0b4d 0xe4077811a8437) (w 0x19ec338858b0073 0xe6c18f83230396 0x111c23c84770436 0x20cc43f88ff077e))) (q (q (w 0x3f430486630f36 0x42c39080ad0962 0x11fc1f68897011e 0x1f7c28e817b0a9e) (w 0x1f04049884d0f6a 0x223c44e876f0162 0x4741758bc6815b 0x2c64290886e81df)) (q (w 0x399c48e411b8962 0xc7c1918bc70396 0xe740778396823b 0x18243cd887f023a) (w 0x42c39080b10f82 0x2b43da87df0a3a 0x198c3b784b101fa 0x162c23c889c815b)))) (q (q (q (w 0x2c64217811b015a 0x12c4419887f088e 0x2b423283be815b 0x1f7c28e810b0e42) (w 0x2b605887c10f6a 0x133c23d83bf0491 0xcc417388b310fe 0xbfc14a899703fa)) (q (w 0x2b437c80850c12 0x1dbc25880b10f82 0xcb2056c89d0cc6 0x19b434b80ff151e) (w 0x20cc43f86730d02 0x2612077c7b50f36 0x1ed43ef8663048e 0x3fe05680b10f82))) (q (q (w 0x169208dc9010199 0x1964452411d840e 0x86280802082f7 0x86e27383e10d71) (w 0x2b43da87df09d6 0x92647b854f0852 0x2b43da821b0fbd 0xbae47b854f0852)) (q (w 0x111c23c80390d51 0x19d40e580ef0cf6 0xc4c0f080ff00a2 0xe6c1cc831f0646) (w 0x198c3cd883310fe 0x2b430487b50fbe 0x1264045808f084e 0x227447f82490e42))))))))) (q (q (q (q (q (q (q (q (w 0xbac28180b10f82 0x23dc21488351102 0x15fc2f140398ede 0x198c137839902f6) (w 0x1f0444e88ff0c12 0x92458c888f0162 0x142c10d40398072 0x1ed43ef854f0072)) (q (w 0xe621488f7015a 0x194c1fd8adb0625 0x14600e850b09ce 0x1f0447f83bf088d) (w 0x227401c884d08e2 0x23dc21480510e42 0x1ed43ef80b1015a 0x199401cc6090856))) (q (q (w 0x22e456813480a3 0x2fc0bc408f82e2 0x2c622184b6815b 0x355a077c09705c5) (w 0xdfc33240ff801e 0x86e203804c82f7 0x173a124cdcf13f5 0x198c25c844d02fa)) (q (w 0xf6c2d1875902fb 0x122c5fd881485c7 0x7c43de81ba85d7 0x1f9447788031316) (w 0x2384525432d8092 0x25b42fa85bd04c2 0x10342088811046a 0xcfa1cec669101a)))) (q (q (q (w 0xdbc55081cf03e2 0x17d41dfc2270a5e 0x1243f28803101a 0xcb21fdc8ef1316) (w 0x262c02487e50466 0x1ccc6398818880f 0xd341b68817102a 0x135c26e864f17f6)) (q (w 0x101c2fa8a5f068a 0x20340f58c6d1b12 0x23bc4c580490fca 0x109e2678812880f) (w 0x25440b86e309fe 0x1e0c38682050d3e 0xa2401584d70216 0x19a44c5880d0bea))) (q (q (w 0x1f9447784070b92 0x24540de442b8092 0x101c2e4842b0466 0x262c02487e51006) (w 0xe7453c440791de 0x1e0c04c810f0dc6 0x1d642e486d90512 0x153c402866911de)) (q (w 0x1f944c58407044e 0x254722442b8092 0xe741968a790dc6 0x262c3ac80490fca) (w 0x153c402866911de 0x73a196c42b080e 0xcb4086830b18aa 0x200c203842b03e2))))) (q (q (q (q (w 0x23bc4c580490fca 0xe1c1a5432d8cd2 0x19a411383bf18aa 0xbdc5fd84ba873b) (w 0x2d2438687c509e6 0x3f40f888070e0e 0x1544185839d18da 0x1243f28809065a)) (q (w 0x23bc4c581eb1006 0x151c1758bd0877f 0xad2175c0490fca 0x4dc17584eb09e2) (w 0x121c71a834b0e66 0xc2c1ce83bf0466 0x1f94401880d01fa 0xcb42a888070092))) (q (q (w 0x23bc4c581eb1012 0x204c5b986e2856b 0x203404f85f51c8a 0x23bc4c580490fca) (w 0xfec39985270cd2 0xbac4d281ba85d7 0x1f9440181f1056a 0x1544477898b0092)) (q (w 0x12fa15ac809065a 0x2054386848f09e6 0x200c60582d111be 0x262c02487e50cc6) (w 0x3f4196880711de 0x23bc1898809061e 0xcb42a882b50d16 0x262c02487e51012)))) (q (q (q (w 0xb3c4ea42b58cd2 0x204c23a86e285d7 0x10444088abf054e 0x1243f2845508a6) (w 0x5f2196c8ef1316 0x31f4196808311ba 0x2054403848f0eb2 0x23bc4c581eb168a)) (q (w 0x161a0bec0490fca 0x32ac3c1432d97be 0xad4119832d0142 0x5f44028dcf02a2) (w 0x1f94477898b03d6 0xbac186439d8092 0xcfc5018783059e 0x1f94477898b03d6))) (q (q (w 0x20141ce833f8092 0x12e21cec3d502fa 0x1e0c167830d01fa 0x205424786630142) (w 0x262c11988ef168a 0xc321dfc0490fca 0x203c01985611482 0xefc457832d12f6)) (q (w 0x8cc11a8811073a 0x5f44028151067e 0xad46e78663091e 0x262c0f58b45102a) (w 0x201c02487e511de 0x27e4371417d9012 0x18404a828b12da 0x20140f588dd157e)))))) (q (q (q (q (q (w 0x1f9411988131406 0xc36477898b0092 0x114219fc2b50cd5 0x21c1cec47518ee) (w 0x20143ac82a70dc6 0x1f9411988131406 0x1b8a1dfc98b0092 0xa040418095073a)) (q (w 0x204c1868811077e 0x1e0c1198a03100a 0x5f43de8313021e 0x262c02487e503d6) (w 0x3584409417d91de 0xca440c8733069a 0x23bc401880d1596 0x1243f28233000e))) (q (q (w 0x2f1440c430d9316 0x1f94186814b0e66 0xc360be88090092 0x1a4c0a58a1318d9) (w 0xa221cec0490fca 0xc2c6c482831c2a 0x27ba1dfc5d90466 0x17641df834b1496)) (q (w 0x23bc406830d1022 0x1243f2823302fa 0x2d94403430d9316 0x15842f9848b091e) (w 0x1944048ba11022 0x203c22682b50cc6 0xc3418882b91496 0x1243f28233102a)))) (q (q (q (w 0x202215ac8ef1316 0x98448b8811178a 0xca440c8733180a 0x1c40182b51596) (w 0x8cc18683111b12 0x5f440688ef1316 0x13d215ac0490fca 0x2064404830d8a56)) (q (w 0xd341ce81370e66 0xad41c882d10696 0x262c02487e50466 0x15920bec17d11de) (w 0x1c1c06e8a4d0c72 0xad66038b450f06 0x2044171c48f05c5 0x292c3de8c93100e))) (q (q (w 0x1f940f88783101e 0x1134477898b0092 0x1e0a1cec81502fa 0x1243f287bd021e) (w 0x2044171880e877f 0x1243f2802b11ba 0x201c6ac88151316 0x200c15a839d077e)) (q (w 0x23bc4c580490fca 0xc44477417d82fa 0xe7418942b582fa 0x1f940be82b505a2) (w 0x5f640488ef0092 0x373c0be8151067d 0x7c416781ba82a3 0x193a0bec3130622))))) (q (q (q (q (w 0x31ac2f642b594ee 0xcfe20884ca85c7 0xe76008800b0b11 0x11421dfcbb113c1) (w 0x337c24e43fb810e 0x10ae0a384ca880f 0x1992217cdcd02a1 0x10e405444558c56)) (q (w 0x393c1e944658b6a 0x121e0c487ae88ff 0x167a24ec1eb0d61 0x18fc1cd44b18422) (w 0x12ee1158e3e8973 0x1992280c42f0cc9 0xbbc300451d91ee 0x8ac19a454785ee))) (q (q (w 0x20941d043358cd2 0x2922b5cd8d1b42 0x15ee4ce81eb172e 0x16060ee83670ad5) (w 0x1a643b081850e75 0x16240bf8ca28b13 0x162c54a87888b17 0x16260bf858915c2)) (q (w 0x16262c48ded100d 0x1624375818f0ec1 0x85403d8a2e8b13 0x184c17d458b818a) (w 0x16964788a5c8b3f 0x171642d862f0fb5 0x31922e4c47b1625 0x173e11383690542)))) (q (q (q (w 0x1d822f6cbd31591 0x2b741af45f38716 0x1ddc141435f8596 0x1bbc33245f5850a) (w 0x17ce3e885f30c73 0x18fe1a282350ac9 0x19ee024877b0f8d 0x13be27684ef0d51)) (q (w 0xfea340c3551851 0x22544258c810822 0x21f462d468b8dee 0x2f3c332469783d6) (w 0x28e435cc42f0d33 0x1a5c1b48253075e 0x7c44188328875f 0x238434c4697875e))) (q (q (w 0x5f234cc227075e 0x20c434c8d8912be 0x1a5c1d781eb10fa 0x1a5e6cb8d9e82fb) (w 0xebc0be856b085d 0xd2a0bec31310fa 0x25743a943af80ba 0x7ac2c2850106ce)) (q (w 0x2d642804699861e 0x1a64168866901d6 0x1db40c6891c8dd7 0xa2c62286f71026) (w 0xa2414186c5012a 0x1a64161830b0dd6 0xbac43e8831069a 0x174362469982fa))))))) (q (q (q (q (q (q (w 0x1402362c30b0512 0x17414086eb988a 0xd241a2887d1062 0x1b142ec857c8df3) (w 0xd1447083490572 0x1a660be88310d32 0x1aac19387bd0b8d 0x227c5a489ab0e3e)) (q (w 0x1a6411988130676 0x159452645c79062 0x8cc11a8b450e0e 0xd9c4ce839c8d8b) (w 0x89c43e88310b8e 0x171e34c817d0d8a 0x9d435880eb0a01 0x2d6441885c704fa))) (q (q (w 0x171e34c817d0d8a 0x1aac21e81030f89 0x8cc13e802b1816 0x1baa13ec17d1062) (w 0xa1c18782cf0586 0x1b145ac883110fa 0x1a642e3827d02fa 0x1aac34b850084fb)) (q (w 0x8cc2e3827d03e2 0x1a640be86c516b2 0x10bc699886c84fb 0xc3c425833b0742) (w 0x9f42ed827f04ee 0x5f434c86c516b2 0x1b1417586aa84ef 0x1aaa13ec17d180e)))) (q (q (q (w 0x140221ec10d021e 0x5f421e885d0c4e 0x1d4a13ec27d113a 0x7ac613869705ee) (w 0x20c460586ab061e 0x171e13b8d8d02fa 0x31146d0833b0501 0xac18782c31b12)) (q (w 0x36342e380090062 0x9f40be887d1062 0x369461d889484fb 0x9f44468bcf1496) (w 0x181418782b9113a 0x49c0d545c7968a 0x254280836b074e 0x193c32682110502))) (q (q (w 0x8cc0be8bcf0b8e 0x171e13b8b4504fa 0x171c6c48d8d0d71 0x171e1878b4510fa) (w 0x8cc0078bcf0df1 0xb0c5a2827d0b8e 0x8cc1d745c7861e 0x171c0be830b04fa)) (q (w 0x1d1c45888a0875f 0xd2c44a814b10da 0xa144ca85d91096 0xc2c3b6827d0466) (w 0xebe1d785c702fa 0x1d4c3498bc90e8d 0xd341d7828b04b2 0x7ac3b6827d0466))))) (q (q (q (q (w 0xd1421788130b8e 0x5f4185827d0466 0x297c3a9417d8b8e 0x7ac0be8d8d184e) (w 0x9dc13e82330b8e 0x10bc1cd875882fb 0x1cf4395873084fb 0x254c33243af8e4e)) (q (w 0x188433245c7885e 0x21b40a387f88d27 0xe8c33f83a68d2f 0x1a6631280388cff) (w 0x2e9a35cc48b0995 0xffc06446eb810a 0xea023c3d3008e 0x10e459946f98716))) (q (q (w 0x1cce0d18cd68e43 0x23723a3c2970bc9 0x8d42ec82850412 0x4c405a812e8edf) (w 0x1dde0a4816e816b 0x2e7a056c0c30159 0x6a406740c3852e 0x6945a283768f37)) (q (w 0x1ebe3d28cf503d6 0x124085845510c5 0x4e444988370ffe 0xda43b9874d0ffe) (w 0x32209cc34d06e6 0x11fa3dac64519f2 0x44c030844b0a06 0x2942e985ed090a)))) (q (q (q (w 0x33ec36885db0056 0x59c24e82830502 0x33d462287af02ca 0xddc1ba8d11086e) (w 0x1e540f5831301be 0x21ca0b2c83d1346 0x25437e84750ad2 0x20f4041802b1816)) (q (w 0x21442ec889b1142 0x84414182810bb6 0xc4c0b282d1174a 0x5964d1879503d6) (w 0x1a64407881b0de5 0x29c43af41678cca 0x10bc62381671756 0x1e0c16f869c88eb))) (q (q (w 0xac23a80950f0e 0x2d9c36642df89d6 0x49c0d580950f0e 0x163416f8cf506d6) (w 0x5f41088abf069a 0x2e9410683130056 0xdac1a68936824f 0x11d602a86a685bf)) (q (w 0xcec23a82df02c9 0xb0c0e982110742 0xb7e32786050ca6 0x94436e8d5b0145) (w 0x1e545818d8d06d2 0xac16182df08ff 0xb0c23f42df9346 0x49a23fc9a30056)))))) (q (q (q (q (q (w 0xcec0b282830bb6 0x74c23a82a51b42 0xb3c16882df08fe 0x199216fc30b0586) (w 0x17b6351847f8d32 0x2654194812702c9 0xb3c009823300ba 0xb4416181d30056)) (q (w 0x1d7c2088440824f 0x59c68287630ed6 0x2e94327834d1b1e 0x4c01582c30652) (w 0x254623842f00ba 0x369404f817d05be 0x1a7c168830b1496 0x2524093416583a6))) (q (q (w 0xb0c16881651746 0xf242028320824f 0xb0c1688ba50b42 0x32ba093c12702cb) (w 0x10bc2f641678bb2 0xca616782d105be 0x44c2a7854d0f0d 0x1a6434e898f003a)) (q (w 0x110616782d10d46 0x231c2b082110bdd 0x59c14482870d9a 0x19a435186990882) (w 0x70418582c30572 0xecc36782d10d4a 0x110619482cf037e 0x17b667d89ed0d99)))) (q (q (q (w 0x17be1678d6f0cc9 0x1a7e10b85a90f19 0xa042808d8d0671 0x1b343c385ed0d3e) (w 0xb0c2f788dd0b0e 0x1b3c16886a50616 0xb3c0df83b30762 0x14ca194c4410652)) (q (w 0x6fc16883290d32 0x10bc28e41bf859e 0xce62178b168653 0xec633489af08c9) (w 0x11063b4818b0e35 0x67410286dd074d 0x1a9c4c5451d82fe 0xa5c508453383ea))) (q (q (w 0x6fc08783288bdb 0x190c140432985a2 0x1540fa45ef988a 0xca44d185ef0c87) (w 0xc2c0df800d1a76 0x17bc26482cf0586 0xb0c16783291346 0x6fc69d800d0616)) (q (w 0x1bf45308850837f 0x10fc68c43299142 0x32412a823e8993 0x2c621c80b0847f) (w 0x1d0c37983650661 0x11fc34fc80f1126 0x38e41348daa88ff 0x1a961bf815084d3))))) (q (q (q (q (w 0x1a9a366cbe10a01 0xb0c16782df0bde 0x268c0df80130616 0xa0410881648d9f) (w 0xb0c1688ba5024e 0x49e0df82330616 0x1b3e367842f03ea 0x5bc07b81230641)) (q (w 0x1bc623814b00e2 0x6fc0bf83a30a3a 0x24bc43643219346 0x992368cb51112a) (w 0x38e415a46dd845a 0x3e215ac3210a3e 0x5d43278129097a 0xb0c167826902ee))) (q (q (w 0x9a602c83488253 0x6fc15a814b0252 0x85c4dd8338897b 0xd2409b86d08f5f) (w 0x6b464d86cd0f5e 0xe8425e866b003a 0x6fc10882130bba 0x2e9419086cf04ce)) (q (w 0x247225ec2d10586 0x64e3af88050326 0x214431d805513cd 0x326c368863b9096) (w 0x8b42c68349026e 0x1d409446cd974a 0x12f43ca86cd0296 0x6fc16182d1056a)))) (q (q (q (w 0x4a619086cf1346 0x15d40c9847f1acd 0x84410983a10192 0x12dc2df8cc502ca) (w 0xd2402e806500ae 0x16340948239167e 0x6fc16182d1174a 0x4a619086cf1b9e)) (q (w 0x178c4098e830731 0x228414b88188327 0x2a0c475864e856b 0x106e20d84b68643) (w 0x5940e9847506f1 0x1b3c09482c304ce 0x11fe671895a82cb 0x2d444028be102f5))) (q (q (w 0x212c5e7854c896f 0x1a645bd880e897b 0x149425b46cd8a9a 0x12f436688511082) (w 0x2c424144b788fe 0x1c433580cf0bba 0x5fc28e8c47003a 0x166c1098211096e)) (q (w 0x5941b58acb174a 0xcf41a689a30586 0x1b3c13381290676 0x1d62058c2d1037e) (w 0x2012094c76d16f6 0x1fca0b2c84b1786 0x5fc0378c470296 0x1d6463c8772867b)))))))) (q (q (q (q (q (q (w 0x311a25bc76d0ebe 0x326a25ec17f018a 0x17bc23a451d8296 0x6fc00989a305be) (w 0xb7e16182cf0616 0x17be00e854f0225 0x35fa366c44508c1 0x2eb44078893052e)) (q (w 0x16343328699179e 0x10bc0fa82c3174a 0x2c455682d105be 0x2c409385ef024e) (w 0x2c616781bf000e 0x19a411c89ef1571 0x1c0398402824f 0xb3e0588312837f))) (q (q (w 0x11d216fc2d1085a 0x11ec195442d9b1a 0xa9413b8885156e 0x154353856b0552) (w 0xe84145842d0586 0x21dc2a183f484ef 0x361c52482c50c3a 0x19a43ca87a51866)) (q (w 0xa942c9432b8572 0xb0c16886690656 0x10b413b833b08ea 0x7ac34d427785be) (w 0x2d040e8432b8b02 0xd9c47182390f0a 0xcac334869b1342 0x11a216c631184a)))) (q (q (q (w 0x2d8404082171cba 0x128c0d583c1078e 0x18441b585110226 0x194c32689e309ae) (w 0x7541068209174a 0x19fc3538dcf085a 0x7418881e11356 0x18c4612895d0656)) (q (w 0x1992023c277061e 0xcac23a442d8c3e 0x128e13b830f12ba 0x30cc1a6836b051d) (w 0x25740ee857314da 0x22142bc888903ae 0x7743f483a083bb 0x9dc25180550f72))) (q (q (w 0x1b240af4047808e 0xa9424e41dd8cd2 0x213c2a78e0684ef 0x69c0d286fb16b6) (w 0x21c4292884502fe 0x17ac160428f914e 0x274c32f80d3094e 0xbf4461835b0a4a)) (q (w 0x229c438828f0e96 0x2fe2147c0470ffa 0x5fc160c3a70552 0x129e0c58c4c8947) (w 0x360459486c90f25 0x33342bc83cf07a2 0x295c1a6869b0fda 0x361c33484a70e32))))) (q (q (q (q (w 0x5fc67a8be3127e 0x2f8c49f87530f4a 0x15740bf8cf50946 0x1242168db4879f) (w 0x2f8c49f83d198a2 0x1ac2253c55d19ea 0xa940f5860d0d96 0x23d21e8c3d10a23)) (q (w 0xc2430e86090522 0x22da2a1c28f071e 0x1241478b19085a 0xa3c1e783d10a86) (w 0x2322216c0470aba 0x2de43b988a1070a 0x129c69481a70a87 0xf4421685251936))) (q (q (w 0x11c2ae828f079e 0xa3c1e78b1887a3 0x15741e887ff0a4a 0x5545a6442d808e) (w 0x1ffc292842d09e2 0x157414783cf07a2 0xe0c30543d1808e 0x98450086e1014a)) (q (w 0xe9c1d087570352 0x1eec5a688df0a9e 0xa3c33484f1146e 0x149458c80470542) (w 0xf4414783cf0ffe 0x1c6a216c0470aba 0x2c6427f88cd0352 0xa3c184861f1626)))) (q (q (q (w 0x2a4c0d28542894f 0xe9c25385251936 0xf3c1e882a1085a 0xf3e023855d051e) (w 0x10b648483090fdd 0x128e0bf893f0945 0x10b6023842d051d 0x10b2253cc81088d)) (q (w 0x4e2216c267079e 0x27464d81ab0a7a 0x28041a683a70c8e 0xa8433483a10946) (w 0x150e23888a08273 0x197c2b5cb1310a2 0x309c3028c9b0b03 0xa0c251834d0c8e))) (q (q (w 0xa8433483a104a6 0x15f209cc42d0272 0xaa413982c507d2 0xe84525828f0516) (w 0xbcc17782c71aaa 0x19a418983110572 0x242433243e98272 0x1ffc2a087ee8947)) (q (w 0x150634c83090ff2 0x15045758a5b16d9 0x5fc1f482a9008e 0x1fac1c187f68a83) (w 0xc243f786e10eae 0x292c34c8273058a 0x137426b8aeb10ce 0x11c33485410a9e)))))) (q (q (q (q (q (w 0xfa421682a90272 0x1da42a2886884e7 0xaa41398893119a 0x16ac39e427382fe) (w 0x5fc429887309e2 0xdc4133828f079e 0x25f461382730742 0x150613983a105ee)) (q (w 0xf3c43989d710dd 0x326c2a3864f051e 0xbdc2a084dd09ae 0x9cc1d0834d06e2) (w 0x10b2139c3e904ce 0xe8c4be82f7184e 0x268c34d427384e6 0xfa61398139051f))) (q (q (w 0x33d4255828f07a1 0xf46139813904ce 0xddc3a484370af5 0x309434d8da1054a) (w 0x15062a786690c62 0x15041e785110955 0x9cc09c8267008e 0x5c0d28112879f)) (q (w 0x9dc1bb87490626 0xfa46d082a503d6 0x9cc1e883cf085a 0x157209cc0470272) (w 0x9ce023813900aa 0x198412784af1695 0x5640ab8b0b05d2 0x1e443b488750276)))) (q (q (q (w 0xd944d983990406 0x14ac310862b0c4e 0x55e315842f101e 0x14a0acc52506c1) (w 0x2b1c55e85c10d5e 0x13b426382ed0d42 0x2c645a8847708f2 0x1f2c31086271626)) (q (w 0x1f74292862f0faa 0x178c1f8811c80a7 0x14e3178052849f 0xb445268b211be5) (w 0x118c0f88c4e84ef 0x13142b288dd176a 0x2fea174ce4305a2 0x2a2446c87070c22))) (q (q (w 0x82c6178c4f13ee 0xc446be86f3108e 0x24c5a28c071656 0x23d42318769010a) (w 0x390c168862b098a 0x15940418573076e 0xba604182e903ea 0x13146038c4f08c5)) (q (w 0x131472182771c86 0x1b1413881f4879f 0x85c5a281e10622 0x9dc17483cf1472) (w 0x1314217805305a2 0x2aaa029c1571c86 0x14c3fa415789d6 0x198c0ac40538c56))))) (q (q (q (w 0x1992174c62b0ed2 0x326c58943cf8df2 0x36346cc8b7487a3 0x10bc1c687b103d6) (w 0xe3435343e98076 0x19aa1f8c03b085e 0xfc4216c5db0272 0x3aa1f4c3e9085e)) (q (w 0x10bc05883f184e6 0x118c1f4830e88c7 0x260c024869087d3 0xfa44c1813907d2) (w 0x3aa1f4cccf085e 0x118e2178ccf008e 0xfa423182df0621 0x10b43f543e9999e))) (q (q (w 0x10bc66783e91306 0x2c5442443e98092 0x33ec216884b10a2 0x292415083a1069a) (w 0x35540f5860505e6 0x3ac31883130622 0xae4690875e88c7 0x309c3028b14895f)) (q (w 0x33ec42484af061e 0xe844288739069a 0x1fac07582a10c8e 0xfa433244af9096) (w 0x2dd43098699098f 0x3ac0f58c27108e 0x4ed895e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,14966702233),(15,105559358136384),(16,138851822311340741454767479436266256547874),(28,16241320050),(29,516126),(31,9187577560622870315190),(35,122608500039863),(36,516155),(37,1049431081818857606),(40,16241279038),(41,58033051563499017048899616),(42,12953509935),(54,113260166905886),(55,12886179873),(68,122607827943471),(69,564567458777279922725404704904),(71,37887237383846363645360515631344091272),(83,16644874359),(84,8781713157805590560972),(86,66498631664601462463430801),(88,1121499123834839191),(90,7969682573058819367055),(92,117657945636953),(97,508963937799643183),(108,70729244699791686139117599),(117,136354341593271),(119,62871780292669494613074056),(121,64383048328715367900954771),(125,105565331054656),(127,8781523974182225010827),(140,1049460773397790870),(141,515041091276092816812334497928),(142,297137347494716231541116469282),(147,1058470172212813963),(148,864724116958347294),(150,65289927079803932852248712),(156,122608500007087),(158,70729761370807568561832000),(159,117570471193471488694116358),(167,12483526811),(168,12885426239),(170,837720113527865376),(171,119305400967200),(172,37782289562225833249341471),(175,133605495595214),(176,136354341511302),(177,50582836731921),(178,62266763611192566787465248),(179,1058470170803527855),(181,8634004018602346774554),(189,7919378479),(190,102816619552880),(192,105563586494497),(193,119304595562528),(195,83572548124705),(201,58034195212099136287801376),(202,10470228001),(203,106115557187614),(204,864771402066083873),(206,10201727009),(207,10201079841),(219,282280554095039643588122443794),(220,1094477526070583465),(221,873790146729820294),(222,873792345753075846),(223,435807186068978857755702050955),(224,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(238,133605629862103),(239,107214464712872),(243,2089335797133173826439968242941962),(244,4612231019410489835577),(249,100067236446375),(250,11677450286),(251,100066833784966),(252,1076474122610204806),(255,1026942225236975816),(256,13282196230454150496295),(258,12886147105),(268,100059920646177),(269,977373488317800582),(271,1116992773615968284),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(285,837765199746654346),(286,1026919682631073959),(287,4746598883509989897574609851596936),(288,71939720181063231424790694),(289,1053944579064422538),(292,508932599234945041),(295,19940712116484829814986598075997716514),(308,846779544618770571),(313,14966857911),(315,1094498968627798199),(318,864721918002200606),(326,1121529913449144499),(327,1121496924610199720),(328,1094492919233421465),(343,515041091202301341315915432076),(344,810742502202245148),(345,105564995960976),(346,105561438167087),(352,869290946088632353),(354,1071985919098454186),(359,1121499123834839206),(363,837769598330101906),(364,8781708621766947348622),(365,1012654900665982928595003195398),(366,1089973376620322962),(367,136901748514995),(369,73450914385105060206190726),(370,16711983320),(372,4612221996816663011360),(373,842273747041968275),(374,20771621605574722358532351492748804162),(378,100065759649816),(383,292764765259030545),(384,35968457975834282608156703),(385,117659958960218),(388,966715),(390,73448811145478948190920730),(395,8966144558197707735208),(397,14362271834),(398,544997684231462937),(400,136905439731858),(402,9150422813661632929850),(404,927820696397627423),(405,68915893003520062222860455),(406,589330189051575189372006416522),(408,292766964282286097),(409,136347495440417),(410,8670987650767506497709),(411,8412557569709464420508),(412,927847086018650154),(414,8117432186374928293921),(415,481935193411280922),(425,8966081488009433268358),(430,13825917006),(431,1094498968627798197),(432,27808651550405142558015519),(445,292766414929133593),(446,102265051037754),(448,73148203409440971760484486),(449,481935193209561105),(450,79172421263441),(451,85772310077578),(452,463901001410535438),(456,1094478076094898315),(462,589328374629706489465985630350),(468,43435205845006),(471,837755298772500508),(472,8670987650768848928940),(479,1116998272919207993),(481,67103537422388229656084674),(485,1022435325195247754),(487,966711),(488,10469638176),(491,9664208929),(492,67792777975494571154230079913749659658),(495,12027736550504451858438),(498,113263121064070),(499,552184129301761446926760394886),(500,639039),(502,8670969628123867521163),(504,16644579511),(506,1053941280395296874),(508,5792966772361025167496),(509,360331405865246737),(513,435805674616520401644369838214),(515,73148203413947874016870600),(519,8670987650768647307402),(521,113261912449102),(522,117660630597718),(523,8670969627573977489550),(525,8929287110393857392779),(527,128656686547147),(528,113263389532298),(529,128656552321162),(530,128656686538890),(531,864739511261986833),(532,16644980855),(533,409872651033993247),(534,113812406984879),(535,1572927),(536,62264291747488338907881504),(537,14362271856),(538,62127574745120),(539,106114214764689),(541,136355683680375),(542,968374535333167216),(544,10201382945),(547,5906235424),(551,136905507012789),(552,43985767317518),(553,43985767284750),(554,6912925758),(560,936862535504150670),(561,8191223664072182644814),(562,8781713157805590585550),(570,12953510062),(574,136355683942519),(575,13824688158),(578,14027440272),(579,292764215570325529),(580,14295900304),(585,294664187425529203101050404882),(588,62128312754193),(590,8228121655819296432297),(591,117661972979858),(592,133055135768722),(593,8120909886),(594,972895730905047175),(595,113259362058272),(597,98967590600794),(598,963872585039945786),(599,549707644243699978057345769550),(600,16644907185),(601,50583642390554),(603,1053955575387643934),(604,299615644945346908628552384544),(605,8781708621217057087630),(606,7084342435913606955041),(607,531473140380483606),(608,465519862336850895076083253388),(611,966734),(612,111611974221965),(613,50033282596890),(614,869287097797943326),(615,62128312811537),(630,549707644243699978057345720398),(631,15052993573043837698114),(634,73448811145479500027363354),(635,963856092365529116),(637,6845866075),(640,1572982),(641,9187505488733838868674),(644,8412692696941886718105),(649,1117005967486844960),(651,6899861494274374975636),(652,8121114686),(653,5838979127),(654,102814740209757),(660,563013732679770189),(663,102815948316811),(665,1425454),(667,68724845707293),(668,1810588),(669,68725382848541),(670,9187482920149911568416),(671,8965680619808069476383),(673,8322162767),(674,562999986569347103),(675,133604757184693),(676,279805582076014258702233362449),(677,562999986703556637),(678,64876488024095),(681,10470252679),(682,4612194984013179781153),(683,1103511113872875695),(684,16644571318),(685,601707171592830304607492587702),(686,12483674158),(689,13825089566),(690,1917155),(691,8322474071),(692,481935193277063182),(693,113258019913760),(696,297140974714950986839901093940),(698,105562780344367),(704,927805301087240224),(706,16643973232),(707,8191286724913870004366),(708,14362001441),(709,2542573546809656607102101497795490148166779016),(711,100063074705447),(714,299617459219520046110372921376),(715,1058467971176284343),(716,13282196222757367775272),(718,16644907208),(719,9187573026783048908948),(720,15638003880),(722,8634004070284359319583),(724,481939042305957930),(726,133605830877331),(727,1067481765285863566),(728,966703),(729,56630956245047),(733,648580474654162974),(738,1053959972763656298),(739,136353804714014),(740,62128581246993),(741,851283145185796126),(742,307042076882487431396084695084),(743,8781523983528879317165),(744,16643973210),(745,15906717868),(746,15906472108),(751,61577013731387),(752,62128312803345),(758,4612194984014522097711),(759,8228180197664971964550),(761,14362787926),(762,8781469930986696687784),(774,1089973376687399081),(775,8965959893569615552647),(778,71939498851661743459262606),(779,136355885498585),(780,134706416484532),(781,136355885252788),(793,106115489980589),(794,56825306493165181198278796),(795,133605830647955),(796,14362787902),(797,8634004068631602380847),(798,37783396389389903293841439),(799,1022420482056929455),(800,8191327264457341984921),(801,106115154427966),(802,128103306305670),(803,106114617548957),(805,837769598330101899),(810,869297543158366241),(811,58337017233056073467043871),(814,1053903891630514235),(818,966718),(819,927841584970997814),(822,14351864145614343323654),(823,966686),(824,122406174417886809864421391),(825,14315123789751604543522),(826,15089887040847405711394),(827,1941645),(828,65289927305007555465625747),(829,100066296062006),(830,294653608033182348305372545055),(832,562985691508981786),(833,117659959001207),(834,133602676686911),(835,14499591248083033849922),(836,3187015),(837,8634004047191662616607),(838,12483518599),(839,3186987),(841,8120885310),(842,869298093920878737),(843,102262097829915),(844,16241320039),(846,80273610948638),(847,7084252365018020306975),(849,80273610948710),(850,12885418031),(851,12953436206),(852,15052993570294320398402),(853,80273610948720),(854,50033684897821),(857,873798942822842502),(858,544997684231544857),(859,2434136767347830231678982132613144),(860,116004584243226),(861,702641815480746012),(862,851278747542053002),(864,13318999627365622546498),(865,4929105909737559610537468450955402),(866,8965959893570219761815),(867,1116972981198831736),(869,16644989123),(870,7637875395503328444557),(872,1053892895641436186),(876,8228090126223656927371),(877,136355885326525),(878,71333560175304735051579531),(882,85218258731082),(883,62127709175822),(884,16376553667),(885,4169428061659701960721),(887,14362787959),(888,562999985160208413),(892,516151),(895,864741160529649691),(898,684627416971264024),(899,116009685147786),(908,810742502202212376),(912,7564079388915934544008),(916,66498483964537087903039633),(917,414381198463688735),(918,4169446089252418076689),(921,65289410557456870878118033),(922,8634004018602950508570),(923,48383813476369),(927,927841586783158304),(928,481935193277063238),(930,4746593925703395521247078032826394),(931,508966136890007599),(936,7516725281),(937,98967590600816),(951,1058448728514699406),(954,67103352950441144154128578),(955,56826413324833400558870668),(957,102816552321087),(958,927784408554283055),(959,837749804301860922),(961,864771402066083904),(962,103366643605651),(963,927821796849270862),(964,963869287847886934),(966,80273610948698),(967,292181355543848785120500170783),(970,1026919683100868776),(971,33853022344527157685223464),(972,7158178969948368552070),(973,62871263855890825760309384),(974,71032620078056829302931594),(975,7084360466806669058079),(976,589321725094958736837717393542),(978,98967590600828),(979,128100688592944),(980,100617260695599),(981,3948013091778883608607),(982,1067478468093370536),(985,7121217917909726273660),(986,576933257241840887420572237958),(987,851282596369686674),(990,118210050842771),(991,79171682705455),(993,8965680619808405020703),(1011,294663884419202946561789394975),(1017,66496823744058005491163275),(1024,113262583201825),(1039,1071985917487882413),(1043,15052993573043099418649),(1046,562985691509030944),(1047,15704342621),(1051,824241199207899162),(1052,105561102934080),(1057,8966122040751407194295),(1066,136351925067834),(1067,1117005967487270944),(1068,1053944575707963435),(1075,1121515066753458342),(1084,1058442681200550027),(1085,4462605538907061055616509398958228),(1093,128655075237994),(1096,837755300987019325),(1108,864786795631353905),(1109,67103352950441137912012874),(1110,1026942225639678146),(1113,2287612463763440263185),(1114,292764765259038737),(1116,7600409874877357883424),(1117,136349643309145),(1118,783720353071489158),(1119,1094477525197996179),(1120,414381199000559647),(1121,1116994972639232050),(1122,12885737505),(1123,1026919682966642856),(1124,48383880593439),(1126,9664512081),(1127,9664339998),(1128,12214730811),(1129,130857723322563),(1130,1026940026280878283),(1131,589328375662890811123247399054),(1132,8412670175645416308881),(1133,4787213233618450788608549353701516),(1135,100617059246215),(1136,1094478076094898346),(1138,1022423230030520473),(1139,1058439924568932382),(1140,14362271774),(1141,134706416476306),(1142,71939277558301698171216011),(1145,14362288247),(1146,16644751479),(1147,16242098295),(1148,136353804632183),(1149,12214804599),(1150,16644489335),(1153,292766964819157017),(1154,14362312823),(1155,8965991420966902775942),(1156,8121147482),(1157,4169256928722152669222),(1158,8781708631660605554822),(1159,4169423563558438166560),(1160,109413085282471),(1161,62871558931738411075223692),(1162,118209782268039),(1164,37781330218942360132517913),(1165,136904768675993),(1166,292766964349403167),(1167,292766964349526048),(1168,292766965087731744),(1169,50582903848991),(1170,869298643206905886),(1171,80273610948732),(1172,869296994744795292),(1173,153825742750172195953045889649568328777762),(1174,14899863727),(1176,136353804157047),(1177,13825163345),(1178,563012081935450129),(1180,117659958960158),(1181,819735405792378934),(1182,589328374592813001318297878667),(1183,869290946961080477),(1184,16643973150),(1185,136353804116058),(1186,136905573982361),(1187,1121529912374952103),(1189,544971293066715167),(1190,4464621008332886638617),(1191,14315123807345938333762),(1192,1117010367815278650),(1193,136353804115998),(1194,136347428249630),(1195,136351656632350),(1196,8228094636420488282251),(1197,113255871938590),(1200,1491062),(1201,1089989321216409735),(1202,1094498968694833299),(1203,8781708627814328426662),(1204,1089999759597133854),(1205,1094498968694874259),(1207,1117025761380720704),(1208,1116998272918937664),(1209,122060287959235),(1210,927847637990088785),(1211,9003105606937009897652),(1212,8781708649256751546509),(1213,117661167575174),(1214,103916131229862),(1215,61057616845031901366419595),(1216,50033081294880),(1219,85766269542459),(1220,1116991675178483832),(1224,1049464069583937707),(1225,16309330130),(1227,216198623187427342),(1228,999917329071677587),(1229,95668787273862),(1231,133053121749022),(1233,2040037),(1235,128106930692230),(1236,71939277598834094817542286),(1237,12282380423),(1238,1071985917487980717),(1240,515041091275998237371667669128),(1241,4611978786491785805853),(1243,136905439477927),(1244,517946946456313882),(1245,6494024117452704669832),(1246,56219662807054924290195473),(1247,1121529913046130869),(1248,9150404751430273728542),(1249,563013732679901275),(1251,62129655111697),(1252,4612167953620597694495),(1253,12214788211),(1254,3947882487389488463886),(1256,136904768397491),(1259,563016481593065532),(1260,563012083009683516),(1261,8191291231260732743815),(1262,71939720181062681064751242),(1266,9150422825756194070571),(1268,7969961806681882173575),(1271,1071985919098314891),(1272,130300517449788),(1273,1071985919098216587),(1274,481918149437308975),(1278,1053939631262097546),(1279,4353683833214512390169),(1280,1071960626908471438),(1281,932341341543014539),(1283,1121529362955043016),(1285,79169199677487),(1286,1103450635766685788),(1287,684626315714240545),(1288,563012083009585200),(1290,819740902075195420),(1291,8191291231262544814215),(1292,968389382498336903),(1293,7084387452663326171179),(1294,12214837311),(1295,62568811067091976142807174),(1296,16710967385),(1297,133603750527158),(1298,1121515067424448672),(1299,563012083009781840),(1300,4612230989720588869657),(1301,133605831123122),(1302,4612194984015327404091),(1304,1094477526070509718),(1306,71939277558301698171396231),(1308,1094477526070542490),(1309,869297544030929050),(1310,12953428128),(1311,134698563764284),(1313,1121530462131003561),(1314,133603213631638),(1315,123617277192009961460531234),(1318,1094498968359362743),(1319,4612095881731566354463),(1321,7919591486),(1322,1121529362552316105),(1323,106115489833113),(1324,58337017233059922631131160),(1326,70729761343769473827946527),(1327,134702725243050),(1328,508950193568473105),(1330,515043509127709532471063355532),(1331,12214788186),(1332,1053955570824609818),(1333,73450582032910574063935514),(1334,1099011914909311159),(1335,62129655570505),(1336,62129655578703),(1337,1117026313418997970),(1338,68727262249051),(1339,14563377184),(1340,43435675607057),(1341,9039994589287724515463),(1342,1053947876390469691),(1343,9150688559029158297774),(1344,117657945735257),(1346,56630150938679),(1347,61057026490673648194666635),(1348,8966176068551893532811),(1349,8634004070284359598138),(1350,66800715464475091397607563),(1353,106114483200145),(1354,106114214789265),(1355,58033051536459823407415313),(1356,97318457368710),(1357,100617059377302),(1360,846779546028318867),(1362,106115422724249),(1363,5903647236803349586055),(1365,68725584363552),(1366,15772401871),(1367,292768064666525721),(1368,562985691509096473),(1369,136353267245134),(1370,68725584363600),(1373,64877293453343),(1374,50583642456090),(1376,1121529911972421813),(1377,999917878962176135),(1378,100063880601703),(1379,50583642456138),(1381,68915671624569631903293594),(1382,100617260744872),(1383,68725584314442),(1384,13356163207),(1385,7158178974346951868550),(1387,1058449279075877039),(1388,53199119357155448965939336),(1389,15638003879),(1393,950310105017442335),(1394,71334740848004539675189385),(1395,75264598393051414915244183),(1396,7084112706696703639582),(1397,1121529911972389045),(1398,118209782366361),(1399,10469998625),(1400,7600707145439388106783),(1402,1026919682631098536),(1404,75264635254961033997729862),(1405,819716707987046414),(1406,100061799997494),(1407,128655746220065),(1408,102266258841655),(1409,106115422879917),(1410,1053944574902657067),(1411,128650847346794),(1412,106115422748829),(1413,563013731270271005),(1414,71939757254660724556947470),(1415,12885639201),(1417,6174670880),(1420,6174736416),(1424,14161469587),(1425,8597155608787634299030),(1426,8929224049554385174726),(1427,18777373889419200718953653516160606242),(1429,1094477526070575272),(1431,1121529360605962420),(1432,8412584596254762442891),(1434,6912720951),(1436,136355885252797),(1437,914333540640178315),(1438,846779546028187787),(1440,130857655886011),(1441,8121016379),(1442,133603213631654),(1448,62128581632032),(1449,16712106073),(1450,113261912137782),(1451,9187505488733100589209),(1454,842273747780214938),(1457,508957340729597977),(1459,563012083009781839),(1460,563012083009314833),(1461,71939757254709658328088714),(1462,136905506881717),(1463,932325396946477102),(1464,563012081130143773),(1467,7969889740291080093831),(1468,136349643407449),(1469,508942496047685664),(1471,8781650092012006416459),(1473,136352327721024),(1476,8966117537701804040339),(1477,1121529913046376658),(1478,1121529913046393045),(1479,136351656673399),(1481,136355146293354),(1482,134706416558269),(1483,1071953480082833547),(1484,111611974123661),(1486,846779546229506194),(1490,136905439903924),(1492,927841584031326247),(1493,128651249950750),(1495,7084391996402779259034),(1497,7986897008),(1498,1058448728716075162),(1499,2031798),(1500,563016479981961241),(1501,12214788208),(1502,124807120593075),(1503,4169256928723025002513),(1504,136905573982376),(1509,819754099772031030),(1513,133605831155925),(1514,8781442908838773792903),(1515,562985691509022737),(1516,71939277553795349765021835),(1517,119311374639250),(1518,4169256924873861890073),(1520,133054732361806),(1523,563012081935835168),(1524,7121294492848293650486),(1525,8117414157133615882380),(1526,70427603630808318149271692),(1527,7637771781922016583734),(1529,8117436682278578372756),(1530,544755278406032920444406988938),(1531,12214550590),(1532,10470162465),(1534,7933036814230610911367),(1535,819734305005428752),(1536,1121523864725569715),(1538,864795044317896860),(1539,133603213631623),(1540,66527366340670),(1541,873796744135131270),(1542,8966135548799832473746),(1543,8191322758109472145551),(1544,8191322758109472145542),(1545,32989308665882),(1546,4612194960923368357905),(1547,71938244391981243870298246),(1549,968374537145409671),(1550,7969889744139572134023),(1551,136905573859496),(1554,1876088),(1555,16712106151),(1556,32989308600346),(1557,136351656165406),(1559,73449401725068868234485894),(1560,8744666513181148037259),(1562,8412584591307564245127),(1563,927843781712404495),(1564,119311374540934),(1568,105565598990369),(1569,113259361722383),(1570,564559297937638673671957897362),(1571,12886081569),(1572,579413066993516285054074077322),(1573,113261912113214),(1574,98967590600734),(1575,1022419930287661190),(1576,837768498281513018),(1577,73450471757835527735664806),(1579,71939498793112749145948328),(1581,8412557571358731862166),(1582,100061799694365),(1583,1053892345885933582),(1584,12483739711),(1585,85765866643483),(1586,71938244450550581296488618),(1587,71938244450550581296488621),(1588,15638143144),(1590,864790096045736000),(1591,824256600088977543),(1592,6457018031068129869854),(1594,563012083009675324),(1597,102816283992218),(1599,71937949244090909535092874),(1600,13825605713),(1602,7084094716488523907097),(1603,8412557571358731853959),(1604,9003105614084372316335),(1605,136349643128921),(1606,481917598943272974),(1607,73450434864344629054169222),(1609,8670987641421523443850),(1610,68725584314394),(1611,846779545893945483),(1612,1121529912375271603),(1613,1278045),(1614,8412557569709195894923),(1617,106115422920864),(1618,216198623187427345),(1619,7195099482442733838508),(1629,67103352950441142543122578),(1630,589315982623528591052822945822),(1631,788210208870621214),(1635,1004399485672153223),(1637,8191322758109472088199),(1638,68727262109756),(1639,1491007),(1640,1067475718978773158),(1644,1004422028345139366),(1649,761886),(1651,111612913737874),(1656,136353804386393),(1657,1053910488633172043),(1658,106114617516192),(1659,134704335896755),(1661,15772401839),(1665,999905232766230695),(1666,70428120319816607574114498),(1667,133606367969458),(1669,1071984816164249742),(1670,85768014356507),(1671,4612231017211802509372),(1678,7121262966551994310710),(1679,136353804632126),(1680,562982392370028573),(1681,68725584298016),(1682,927841582420713487),(1684,106115020071065),(1685,106114214731921),(1686,508942495779250208),(1687,62128313196576),(1688,7919493182),(1689,64877293592638),(1691,1117026313418735794),(1693,12282093703),(1696,114912791191690),(1699,130857656164558),(1702,16711819465),(1705,62871780364736984255660168),(1706,136905573720214),(1716,7158160955549590634634),(1718,932341339932188702),(1731,124806650757288),(1734,106115422871725),(1737,128656686153840),(1740,7121285486199667286183),(1744,106115489980585),(1745,914334090999971996),(1747,968374535332282392),(1748,8670843516337842946223),(1752,1071985919098495146),(1754,98967590600806),(1755,3947868970543292342289),(1762,7932973744041330139274),(1768,1076485117055426698),(1771,6936696433977169379421),(1773,100616455266439),(1775,15053106169082238533698),(1779,8781582520977380950155),(1784,562985691509096480),(1785,1094498968627724434),(1786,100067437764742),(1796,4612194960923368480800),(1798,103907808657434),(1807,16643981405),(1811,292766414526480414),(1814,9664438288),(1821,1004420376393031823),(1826,8781492448434943303822),(1832,8781474434036165386382),(1852,7158160957197448724614),(1854,463920793559425055),(1857,85769423691837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576071 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c1798c690c99 0x268c1528c450a23 0x3ac18780df103a 0x69c578875e8a57) (w 0x25f40bf885106ee 0x13b429583a70742 0x902231c463095e 0x224a120cc5703d6)) (q (w 0xba6315831b05d2 0x119a216c42d08c5 0x1dca231c4690872 0x12be42c86fd1166) (w 0x10b61f4842d0c85 0x113c187840515b5 0xe8a202c2c716da 0x244451a444f92fa))) (q (q (w 0xd6c43944ed9336 0x318c60984b3075e 0x23042f58ccc875f 0x12ce29281471826) (w 0x190a216c2730859 0xcac187452b87d2 0x268c2958d8d05be 0x11e216804701d6)) (q (w 0x1d2a075c2cf061d 0xb430742cf9616 0xbac129878485bf 0x10b65bd81f48657) (w 0x6f40e083b51499 0x150647087850a57 0x4a63ac819f0251 0x3841958dd11499)))) (q (q (q (w 0xcae522800f05d6 0x1bf436a84f30a75 0x210229dc6e30da6 0xd3439c8851061a) (w 0xb441b78baf026e 0x2b322bdc04703b2 0xb440e9857b0bb6 0x1ba4644899a8af7)) (q (w 0x15f60ea82f712fa 0xd4a2c9c94d109d 0xde21a9c32b05a2 0x11c1a985ab8296) (w 0xb44335857d0af6 0x15ec02385aa86a7 0x15ee168866b0afa 0x1c142ed81890859))) (q (q (w 0x1e0c355869d0f0e 0xfa41a9810b0af6 0x2914335832b008e 0x22cc3714353869a) (w 0x15d40ce83990eb2 0x44c26f846111b2 0x44c0858df28227 0x29342ff8a2b0af2)) (q (w 0x8cc2b281f50bba 0x17c03380131512 0xd4c51c82170a56 0xd34195804707d2) (w 0x301c168866b148a 0xe4460385408227 0x2b32089ca450226 0x7bc075432b8b36))))) (q (q (q (q (w 0x10b61c8854086a7 0x2f622a0c5770f59 0x4c07f45778bb6 0x15ee02489cc81ff) (w 0x6fa1bfc37f1215 0x25cc3ba41bf83a6 0x166e4b98d048afb 0x9c22d5c38d04d9)) (q (w 0xe2c18345dd871a 0xe2e3138664860f 0xe721c6c38d1165 0x176c196439d83be) (w 0x88e0da8222865b 0xd82073c0e70cf1 0x25cc1e143618092 0x12602485488787))) (q (q (w 0x16522a4c1510cc9 0x176414245958cc6 0x18c40b045eb846a 0x39e06f80e68c13) (w 0xe320b2c6a502c9 0x1b6c300438d852a 0x183e0f681ba8c17 0x20c04982d903e9)) (q (w 0x1e746a3801085b3 0x2b1c09b8dd68c43 0x23d433246278996 0x188633486208c87) (w 0xd9c147c28f07e1 0x33ea33ccb030742 0x144233fc4750272 0xc3c23a8b2f0c1a)))) (q (q (q (w 0xe82288c3f101d6 0x19fc61a860d9892 0x3ac3188c251a76 0xfc423a8511080a) (w 0xfc4075860c8cff 0x1a461508ca68c1b 0x14dc05281a70d75 0x1a441d3860d02fe)) (q (w 0x1acc49386ab08e2 0x1444202867f19f6 0x1134187831301be 0x11d409c83f1008e) (w 0x1aac5b886ba81bf 0x24a40bf85ad124e 0x101414786471b1a 0x7c40f583f1008e))) (q (q (w 0x101623a856501be 0x26dc61382f71a05 0x37c23a8139080a 0x11d409c8cfb07e2) (w 0x16345b3887281bf 0x13ac41786530822 0x165c3738d2f0b92 0x4e6023808707e2)) (q (w 0x113443685970d15 0x111a09cc139008e 0x1bd41f88a271442 0x1bdc023844d1902) (w 0x1543538cfb0dfa 0x338c58940558272 0x11c2268c8100aa 0x3664147404784e6)))))) (q (q (q (q (q (w 0x3ac23a8d8d03d6 0x19e2023c3f1008e 0x3ac23a81eb0552 0x25fa02ac04707e2) (w 0x194c10d80c911aa 0x184413f80730f6a 0xbdc597893d051e 0x18c46128c2703d6)) (q (w 0x37c04a8055000e 0xe9c0d481a70742 0x1ce02383f10552 0x25f4140822906ed) (w 0xe841d381a700e6 0x11c06f82a9012a 0x24f2023c47500aa 0x9ec13c820905ee))) (q (q (w 0x18c46128c271532 0x311423a4055800e 0xe9c02a830f089e 0x3094023817f0746) (w 0x3c00983f10c62 0x10e420f404781be 0x1ce02e81be80ab 0x27d444d8bd70de9)) (q (w 0x1ffc55587ee81bf 0x1fd206fc0df0273 0x2aaa0dfc62b05d2 0x4340e7421b89e6) (w 0x176c6f34273821e 0x202406c880484f3 0x29a42b28a6a81b3 0x318c06c8c9b130e)))) (q (q (q (w 0x1bc2a7806d0b4a 0x15c432f427b808e 0x13e4690835b0576 0x1cf43e9846d09fe) (w 0xfbc41188410e2a 0x9fc3a2853e84ff 0x11c5348b131632 0x318c64d85e901b2)) (q (w 0x1dc206cc1951516 0x149c4ad427f9772 0x1d8c393854f032a 0x10bc0238cce8503) (w 0xaee0ca8b18851f 0x2a21f7c1271925 0x36c414243f18baa 0x187c34f440593e6))) (q (q (w 0x13408d85b11186 0x740fa80470502 0xa140bb82d70d0a 0x1c4f989ef024e) (w 0x9741308257081e 0x1754241867703a6 0x130c5c682b903ba 0x153c05484950bfa)) (q (w 0x28ac0738669079a 0x60208dcbd30792 0x1dca0c0c17f02e6 0x9fe380876304fe) (w 0x107e0848b7709c9 0x19a44ac8df518c9 0x2e345db44398466 0x11d64e48892889f))))) (q (q (q (q (w 0x144a27fc61f1212 0x13fc43888a70a4a 0x25045598b9310aa 0x13fe2178665040a) (w 0xbc01a800713b9 0x7408584e507ca 0x113c02382d109fe 0x2f4c1e4854f0cd2)) (q (w 0x46c24a8a2b171a 0x2e3c18487fe8237 0x113c448863c889f 0x53c02b817889ff) (w 0x21ec0b9451182a6 0x153c06c82808a6f 0x69449f40d9871e 0x5fc32a8204871f))) (q (q (w 0x165e64d85128ae3 0x5da2d6c6230cc9 0x7d2306c07906de 0x3254428463d9c8a) (w 0x20b437e46479082 0x1dca32ac6e10dc6 0x201232fc75715d2 0x1faa33cc7eb105a)) (q (w 0x19fe3af8841028e 0x1a160bf81710329 0xdf219fc147067d 0x1cc29b437d875e) (w 0x812039c17f033a 0x16aa1d7c17f074e 0x64a345c5751886 0x3e40bb84bd0aea)))) (q (q (q (w 0x3c4f789f31362 0x150413183a1081e 0x2a42df826104ba 0x16841e38d4d0812) (w 0x742c6866903a6 0x2020c9cccf03ea 0x2fb44dd84c912f2 0x84c10b81ad0d16)) (q (w 0x2d445d440818422 0xdc0418afb04e2 0x137424d84db121a 0x49c5a0833b0c06) (w 0x65404083a106ee 0x7d400e8c9b0502 0x19244a383b1199e 0x84c33482c5042e))) (q (q (w 0xfc0c986210422 0xfe2a781dd0236 0x20603d86770151 0x10260418c430192) (w 0x2c34264c54f06b9 0x84401f840915f6 0xec431082170426 0x19a40fa8193058a)) (q (w 0x333c08d81dd0a9e 0x23443fc403f8b1a 0x102631683088327 0x19a42648b0d0325) (w 0x188411585f489b7 0x153c1f784da8a83 0x19a44c88db089b7 0x150633485408c93))))))) (q (q (q (q (q (q (w 0x1ffc40c829f0091 0x204a33bc5251126 0x228443687f90f86 0x21042098aba8d17) (w 0x342c04184da8d23 0x163401f86490a82 0xfe2a786691a8e 0x16d226dcbff0de5)) (q (w 0x11263348449087e 0x194c2dac4eb094d 0x9d430a82a7188e 0x19a46a38db1118e) (w 0x11c40c942758a9e 0xebc26484470c2b 0xfbc329891b09d6 0x39c30146498a9e))) (q (q (w 0x9d432440e78936 0x1926325823a84eb 0x5dc64d86851631 0xb5419d834101f2) (w 0x13ac26886030c92 0xb141f884490ca6 0x7742a7866903a6 0x192613a801d0236)) (q (w 0x312a325c6e70991 0x64c140864b0126 0x1a34342c0f902ee 0x46c0ee854f0012) (w 0x1a6e66781f5003a 0x324073819d0b69 0x1a6c055804d121a 0x1194054840d078e)))) (q (q (q (w 0x95412b8a2316d6 0x8bc12882530462 0x153c310801d0cd2 0x16c130868481cf) (w 0x3c09389ef081a 0x39c20785bd0b6e 0x740fa86490c42 0x46c0ee803f04ea)) (q (w 0xfe667854f0cd2 0x15c422481770b2d 0x8bc1a080f907e2 0xfbc20786bd003a) (w 0x29cc4bb849b024e 0x19a401f8d370c36 0xfe08d81dd0a9e 0x29fc117835315e9))) (q (q (w 0xb44536840f037a 0x19a46a381271682 0x6b4157833881cf 0x11244f789f302ee) (w 0xec41f8823b06ea 0x10bc0fa81dd0cd2 0x39c00e80f9008e 0x153c08d803f12d6)) (q (w 0x299419c4275842e 0x119405481ad078e 0x95412b815302ee 0x74c12882530462) (w 0x774334821704ea 0x3e4023842f03ea 0xfc4b580e7003a 0xca2054c54f0236))))) (q (q (q (q (w 0xa040d684030cb6 0x16fc13081771936 0x27bc4f9840d00b6 0x16dc6d881d3000e) (w 0x2a4162840f0b7a 0x153c334801d01f2 0x11c4b5811b03ba 0x196c2b540a9807e)) (q (w 0x6f40f5891481cf 0x234c11582370c42 0x19a407385bf0b6e 0x2a401f896b0a9e) (w 0x8c64f7815281cf 0xdd2073cc9b01cd 0x2040bb4237866a 0x39a040c5370362))) (q (q (w 0x77407c80810302 0x19a44b582310236 0x2a42a783ef046e 0x103a073c03f008e) (w 0x18841158231880a 0x39c08582379536 0x153c334803f0152 0xfbc11b8976807f)) (q (w 0x8c2054c669003a 0x2a6c31040e78cd2 0xfbc4bb80e70456 0x18142fe854f09ba) (w 0x65428940e7807e 0x1af41a081771936 0x8c60ee854f0476 0xdd404081810b2d)))) (q (q (q (w 0x49c4f78977008e 0xfc432784490462 0x13442ff8669058a 0x153c26e80a901f2) (w 0x39c2fe849b0236 0x2060ee803f0c0a 0x49c4cd831312ed 0x39c2fe84dd000e)) (q (w 0x2040e9803f0c0a 0x326c1be8280824f 0x1a345b58177081a 0x1af40e7822f04aa) (w 0x39c0408127081e 0x137424d80a901f2 0x17fc2fe82b90916 0x19a401f86050dd2))) (q (q (w 0xfe08d81dd0a9e 0x20624d82d50c05 0x1a2a054c4510991 0x163425b863b0186) (w 0x7d453980890ca6 0xc4c12084d709ba 0x10bc2a78669168a 0xfc0eb81d3008e)) (q (w 0x200421840c38236 0x39e0498c3710a2 0x602093c42f04dd 0x49a0c0c17f0a22) (w 0x12dc073868b052e 0x10bc0fa80890a9e 0x210c52640e7808e 0xfc0f081eb01ce)))))) (q (q (q (q (q (w 0x49e6298a4c81cf 0x29cc32982110185 0x39c08d84d709ba 0x1a2a061c0e70626) (w 0x102c46d40e796f6 0x8c602e815283af 0x1b4442c86590bc5 0x1a2c14b891d0b56)) (q (w 0x18ec04484b70126 0x18c118828903ea 0x19a40bb813702a6 0x18e0238181085e) (w 0x1f40d8815317e9 0x39a03ec07900ea 0x302c044812900e6 0x168414183c103ea))) (q (q (w 0x18c1a6825904a6 0x7742a7866900fa 0x49c023842f007e 0x264c3ca896b01f2) (w 0x180c329858d0186 0x46c26e8a7309ae 0x18e189810f0216 0x1ce4ee82290511)) (q (w 0xfc093806304f5 0xc2c26e860280c7 0x4a601f827a824f 0x21cc3ff833f1135) (w 0x25020c0c8510ee6 0x8de2088d330856 0x215211dcab30cc9 0x8de11d8d33046e)))) (q (q (q (w 0x10bc11b84a310e1 0x1fdc3e18810846f 0x8dc11dc76b10d6 0x17f424589450302) (w 0x8de023803f0a9e 0x246c2fc89a709c9 0x8dc30d8aed0a16 0x46c2a7801d03e2)) (q (w 0x280211bc063024e 0x9060bc85370462 0xa140bb822902a5 0x1f0c3bf41539402) (w 0x249c3c6869d0f06 0xa8c0a94257812a 0x13444c9426180fa 0x95c130427585ca))) (q (q (w 0x1f40f882410362 0x39c25b4241808e 0x14dc1a6817f01cf 0x266c044868d02ee) (w 0x8f403e824103ea 0x7742a7866904ea 0x30c023842f007e 0x8dc07c812900c6)) (q (w 0x39a130c96b0236 0x2243468177069a 0x1f412081f51336 0x1f6023842f0cd2) (w 0x31446368a291311 0x81403e87a50e32 0x4a411b80f904c2 0xfc08d81dd0a9e))))) (q (q (q (q (w 0x30c023842f12d6 0x18c0938a4500c6 0x140c64c84e480c7 0x12c4268840a80fb) (w 0x112c1e9807d14e6 0x96c12e8345090a 0x153c63382271c8a 0x19a450081db03ba)) (q (w 0x39e64083d08187 0x12f40ee80f902a6 0x9540648a010c66 0x2b6c20086690bea) (w 0x2460684d10ca6 0xc406189770c36 0xd42a78007084a 0x46c01f81f3001a))) (q (q (w 0x18c0fb8027005a 0x219435b412783a6 0x60433b85311046 0x191a094c4a90d16) (w 0x4a622381290cfe 0x32045898ce31c5a 0x12f40648127022e 0x18c426285f504aa)) (q (w 0xfac3348a010c66 0x13443298adb0802 0x186c0048c0d0916 0x109401880c312ee) (w 0xb401a854f000e 0x7cc0fb800d004e 0x46c01f806303a6 0x2c4c094865e824f)))) (q (q (q (w 0x131408b8c810caa 0x3034245803f0a9e 0x25dc30d86310012 0x311c1f5811b00c6) (w 0x3e40bb80e6822f 0x96c1518c47022e 0x77456d81270516 0x134432986330d1a)) (q (w 0x25dc30d8009181a 0x153c00384250186 0x340188027006a 0xb4500811b007e) (w 0x18c0f9866903ee 0xe0c533403183a6 0x1ce33480728187 0x224c3ff84090fc5))) (q (q (w 0x2c4c4178a27022f 0x1634031803f0326 0x194c2758446824f 0x18c4bb861b0253) (w 0x8c20a9c1270236 0x261c2c041818c6e 0x326c0368a5d14fa 0x181401f854f00de)) (q (w 0xe82036c06312ee 0x74150828304a6 0x1b406c81f38cd2 0x1b6018803f1936) (w 0x6740c98b510991 0x18c0f9806d1526 0x40418342378062 0x11cc0a9410183ca)))))))) (q (q (q (q (q (q (q (w 0x67411b84c91c5a 0x18c0f9806d1526 0x3c05241538062 0x14dc07c81e58012) (w 0x36c30141f38362 0x95c129849b02ee 0xa8c03c80990506 0x8de0c081dd0cd2)) (q (w 0x246c120cc81024d 0x311c03189770c36 0x1cc0c0823703e6 0x1b40a9803f0062) (w 0x1ce2a781dd0236 0x7ce07c80db12c9 0x303426882410ca5 0x311c0d885370c6e))) (q (q (w 0x25dc30d81dd0a9e 0x7cc0a9806d00c6 0x8de08d8073003a 0x64c09384710c8d) (w 0x168420080c702fe 0x122c26886530c8a 0x1a3431b8181181a 0x740e9854f026e)) (q (w 0x46c4bb861b00e6 0x1b411b807900c6 0x11c409381288303 0x5fc1a6819302ca) (w 0x1e40c0853702ee 0x740fa81f3046e 0x186c036815300e6 0x46c0ee854f12ee)))) (q (q (q (w 0x6b2036c063199e 0x312a039c1b10c1a 0x364c093cb1308e2 0xda412a81771936) (w 0x153c0bf80731476 0x18c667803f03ba 0x1ce08d81f300da 0x2c4c6c9847106b9)) (q (w 0x1cc28b8c9b032a 0x1b4031803f0a9e 0x299a039c11b03e6 0x1144332888b0822) (w 0xa22094cccf0992 0x20c62181f5044e 0x1da459a875482a7 0x21ca0c0cccf02ef))) (q (q (w 0x25d458141f399e6 0x9065dd8664846f 0x20c0a980930c79 0x312c238824082a7) (w 0x338c39a42538a9e 0x54c34842558ec6 0x4dc12a82530252 0xfc2a7866900e6)) (q (w 0x1b40188063199e 0x75c03e84b080e7 0x1214006844b0a12 0xac011802f068a) (w 0x96c12c82a3014a 0x89c21285f50512 0x1cc00e8cd10db2 0x74c0ed803100da))))) (q (q (q (q (w 0x46c0ee854f0cd2 0x1992018c063007e 0x12aa036cccf1116 0x333c5e58db50b66) (w 0x1a8c59a893a80e7 0xa1c5cb809900fb 0x2eea094cccf054e 0x1f4c04984110c96)) (q (w 0x222c2a784130eaa 0x10443738bba82a7 0x18b43b488690126 0x2584209888b02a6) (w 0x204667812903ea 0xfc031803100e6 0x602094c6690a9e 0x258420984db0186))) (q (q (w 0xfc2a7812900da 0x2b14449406d80c6 0x2eec0c189468187 0x333c33288fd0826) (w 0x231454287c88253 0x153c10483a71002 0x1cc0c8817f199e 0x153c03681290302)) (q (w 0xeba036c03100c6 0x8f410682091236 0x4b44f4825680e7 0x74021850b050e) (w 0xe9c1d78c4700de 0x652094c17f0cd2 0x246c0ce8205086e 0x1d4a094c1290422)))) (q (q (q (w 0xfd43d284ab1386 0x1ce039812882a7 0x104c094cbe714cd 0x30c33241d78cca) (w 0x90466781d703b7 0x333c2a7815300e6 0x54e00e819c80e7 0x18142bc80730c35)) (q (w 0x18c018806d12ee 0x1742018c11b007e 0x42c54d403f828e 0xfc41b4063803a) (w 0x5d4037403f8cca 0xa7c25c406d82fe 0x46e199881680e7 0x2c9a0ebcc8b1191))) (q (q (w 0x11c42f2837b1302 0x1f244ff870c8413 0x205c642870c84a7 0x10e212ac39b101e) (w 0x95e0a685530026 0x98607c81b102f1 0x307213ac54f094d 0x13ac20f84e502b6)) (q (w 0xf34130810904ea 0x14bc1718c470842 0x95c151825b103e 0x153c3348c670b9e) (w 0xb542fd8d87076e 0xb44018856503ba 0x9561df825482b7 0x8dc5498c430151)))))) (q (q (q (q (q (w 0x3e40bc817f04aa 0x1942108da3079a 0xa2c12d881f081a 0x2a61a4854f0cd2) (w 0x95412982970481 0x15c41df88fd04fe 0x740fa80a91606 0xae46c3856502b6)) (q (w 0xc414782d105aa 0x38b2054c34903ba 0x10445898ce307f6 0x16e421f842081f3) (w 0x2a202bc26300ae 0x2a601885f71782 0x15920adcabb03ad 0xc46c380a9045e))) (q (q (w 0x75e5a982ba8153 0x144a11bc5650061 0x8dc2a0801d1782 0xdbc6028c9b00de) (w 0x17dc16880a906d2 0x2a60188d870a9e 0x310c640845102c9 0x6b42a08a6503ea)) (q (w 0x186c272850b0622 0xf1c1e6860107ca 0x350421083870936 0x154c20680650382) (w 0x9644d6842f00de 0x15c1a6836906de 0x153c334822f068a 0xc46c380a918f6)))) (q (q (q (w 0x318202bc0310aca 0x8da054c42f008e 0x361c2a782a10a82 0x15320b2c0470062) (w 0x18b43fa41ad94ce 0x28543a142418f8e 0x13d426d835b1526 0x51c023852502c6)) (q (w 0x2a433282410186 0x60402381ad008e 0xc243f54253808e 0x5942ae82530826) (w 0x15c0188d870a9e 0x24fc0a94165808e 0x38320a9c17f1526 0x16940d4869518c6))) (q (q (w 0x326c2a781e501b2 0x364500863281b3 0x153c33482a10a82 0xb5c01882b91b0e) (w 0x3660b2804700ae 0x108406483c70099 0xe8412f89ad1a82 0x6ac155800f0012)) (q (w 0x7405585651252 0x361c2a7866901b2 0xb5c00780090062 0x136023805702ca) (w 0x1dcc3ab86f10e4d 0xae402b804d0ec6 0x38c06d8bf302ca 0x361c0ee816505ae))))) (q (q (q (q (w 0x13602380570062 0x8ea055c67910a1 0x366640868b1422 0x36e43980f91135) (w 0x311c0558c8101b2 0xa2c1518c470cbe 0x3e64a5887081b3 0x20243768c1510d9)) (q (w 0x1f0c40241658fde 0x348c0b241ab8fd6 0x59406d885082cb 0x6ac42840db9902) (w 0x796345876c82cb 0x21c0c0423b8dce 0x1034055823b0caa 0xa2c151881f188e))) (q (q (w 0x19a400e82370a82 0x15c0188d870a9e 0x21c32f4237809a 0x19542dc840d0476) (w 0x15cc463825d01b2 0x3660ce80ab1b0e 0x36406dc54101b5 0x58a06cc19d0cd2)) (q (w 0x199406184db0a4a 0xe243b44163835a 0x310c05481630eaa 0x153c05580d90aba) (w 0x8dc0ce80570062 0x1342ba80ab809a 0x36406d81f481b3 0x153c0ce80ab0516)))) (q (q (q (w 0x8dc02680570152 0x1c0418c8ab08157 0x1d543b987570eb2 0x21440f986e681b3) (w 0x1c5448c880881b7 0x6aa0b1c7d30fde 0x36c0b1852516a2 0x15c0f280d90152)) (q (w 0xa8c2a08237009a 0x153c01880ab1b0e 0x1c441aa890281b7 0x6ae3e787eb100a) (w 0x1c520f2c355155d 0x1f6a11dc71d18ea 0x8ec0f287d318ea 0x2f9c3f741e586aa))) (q (q (w 0x7942a288088477 0x2a40d584710476 0x21cc2d4889a83cb 0x272444a423b90a2) (w 0x6ac0f287f910da 0xa1410b80d90476 0x157c33480db0106 0x150402b8237009a)) (q (w 0x153c0558d870546 0x1f0c07d40ab8062 0x6ac0d686650482 0x36405481db0152) (w 0x15c2a780ab0aba 0x2ae0268237040a 0x1c5438587c30e49 0xa8c37e40db8e1a))))))) (q (q (q (q (q (q (w 0x21e049808703ea 0x20b4043854308a1 0x29e432a40878516 0x21c04481f50546) (w 0x19a4145881f081a 0x2d4434540878152 0x82207dc8190a4a 0x2d4427e84f90b9a)) (q (w 0x1e8c443868b1a5e 0xea42d182450f86 0x99c11141ab85b2 0xf2c15c804f159a) (w 0x6ac07d41ad8406 0x8142b280db010e 0x153c0b286690152 0x1ffc2928154810f))) (q (q (w 0x81404380fb8fd6 0x6b441640878a9e 0x30a46098df106f6 0x15942d18245106e) (w 0xf620aac35510ca 0x14f433a85310a5a 0x37c41bd882d0406 0x21c40aa814306aa)) (q (w 0x1fbc404890910d2 0x208c432884110e6 0x168c12280870f16 0x153c102856501b6) (w 0x36e0548664810f 0x11fc05480870cc9 0x2bb2043c2050a9e 0x134055808705a6)))) (q (q (q (w 0x50e0188d8700ae 0x2bb42fb8945007d 0x2ac043810b0152 0x15c0188d87009a) (w 0x2bb42fb8d54807f 0xd5401f41558216 0x229c3fe8817007f 0x13404381550ee2)) (q (w 0xc40558d8700ae 0x6ae5c180da82cb 0xfc0d6c85501b5 0x13404381550356) (w 0xc40558d8700ae 0x5561518878807f 0x1d643b6829f0dad 0x36a0edc65f0357))) (q (q (w 0x76c01f88930c3e 0x59402b804d188e 0x5546b48282807f 0xedc169803f0546) (w 0x19a400e85650456 0x2ac6c3804d010e 0xfa0b2c0570062 0x306c0a181c102aa)) (q (w 0x21c2b2801d02ca 0x361c02b804d0156 0x1b0c141403f8062 0x7ac72883cb062a) (w 0xa9c01883b70cd2 0x19a45ea404d807e 0x4141fc4057854e 0x326c0378126810f))))) (q (q (q (q (w 0x313c45f40ab885e 0x15145334127846a 0x132430a86650186 0x14220a1c42f040a) (w 0x68c5f5812d00f6 0x49c1ba81430086 0x15cc0ee854f0156 0x15c0e6804d03a6)) (q (w 0xa9c43c8031076e 0x14fc3fc40ab807e 0x22841bc8e8315ae 0x49c0c941439026) (w 0x74c055886d0286 0xedc02b81cd009a 0xfc15388790062 0x49e284812c8157))) (q (q (w 0x21e402680ab0301 0x203a026c03f054e 0x2ae3e488091cfa 0x299c5dd893509b5) (w 0x13462385010186 0x21440248892825b 0x12614f854f105a 0x127418782110519)) (q (w 0x21c20a1c1eb076e 0x55643487150d6a 0x1bec37986b50da5 0x1dc403985ba82cb) (w 0x10bc0aa81650092 0x2e0c3324049988e 0x111a0aac42f00e7 0x320462380491176)))) (q (q (q (w 0xc943fe40498a9e 0x6e40a181550092 0xc401f812d00c6 0x1f0c5bc4049809a) (w 0x56c42a84471916 0x21b45dd8aba809b 0x1c92031c0ab052e 0x1c52096c7e3090e)) (q (w 0x50e33e84871576 0x50c3e985250ccd 0x6040558063025a 0x153c2648205085e) (w 0x212c2c9871080c7 0x10bc03181f4825b 0x11fa031c049003a 0x309c66c41438a9e))) (q (q (w 0x2b9c187415b8c9e 0xc40ad85f70622 0x16120adc03f03a6 0x134096854d08e2) (w 0x1360448205085e 0x2a2411c80650b71 0x186c1e685d5009a 0x19a426e83cb0c02)) (q (w 0x8140a181d30a9e 0x10bc02481f5003a 0xc4031815b007e 0x132096c0630622) (w 0x50c0ad812d05a2 0x740fa820500c6 0x1594217854f0092 0x149442840498062)))))) (q (q (q (q (q (w 0x1db4049884a809b 0x83448d8bb680c7 0xddc11a8283008e 0x19a41d088e503a6) (w 0x7401f8049054a 0xc601885650062 0x4b602480470301 0x15c41a6853f0e15)) (q (w 0x6740c582ad074a 0xfc024803102fe 0x1cfc332415b825a 0x333c2a7852502b6) (w 0x2fda0adc049008e 0x326c5b14165808e 0x194c10883a106d6 0x1ffc18e88a70306))) (q (q (w 0x224c061818b0612 0x1f8c450872510a2 0xc42a7816502b6 0xfc0248047199e) (w 0x13741884031825a 0x1262688b6c807f 0x1ab437e81a70e99 0x13442a383a30e6e)) (q (w 0x1dcc439885109d6 0x4b6018854f16da 0xa3c0968b8f0cc9 0x5fc0d38596825b) (w 0x184c42b82f70746 0x56e17b83a302fe 0x56c69481a901cd 0xbdc1d1817f0a9e)))) (q (q (q (w 0x2d8c44f415b8062 0x213c70f87230ee2 0x59450e85ac82cb 0x1c240c58bb88307) (w 0x5960b281830fa6 0x5943af89571a61 0x5fc0ab4165943a 0x2db426885470746)) (q (w 0xc42a7812d02ca 0x4b450e866514ce 0x60e47e866482cb 0x5944a2812d143a) (w 0x56e2ac812d82b6 0x135c09a4165928a 0x137409941938256 0xbe4178860109a2))) (q (q (w 0xe620c9c0310326 0x2e3c4b8821f06ca 0xc40b286130cca 0x4b4145806f085e) (w 0x3a608280e88383 0x19a40138023050d 0x153c33481930f42 0x70400e803103aa)) (q (w 0x7da011c12d035e 0xb3a0c9c287007a 0x4f4615844f09fe 0x1594040413d885e) (w 0xbcc2a7813d173a 0x18143098c9b05ee 0x4b4037803102ca 0x4c405a8192827b))))) (q (q (q (q (w 0x4f443c85f51b8a 0x1b2c64d8b1909d6 0x8c0b2861305f2 0x754334801d0382) (w 0x8e096806f0062 0x2e3c4b889b3043d 0xefc037842f0a02 0x75a05ac023025a)) (q (w 0x326c01886130046 0xd943ff4023816a 0x21ca05ac9870e62 0x4b4280413d82c6) (w 0x30c0ab864e82c7 0xc4179816311fa 0x3e607c87d282cb 0xd5407c89450279))) (q (q (w 0x59440488730fde 0xb2c179812d085e 0x14440b9413d8062 0x5940bf813c82cb) (w 0xb2c17882ef059a 0x8e0ee80230062 0x8c615894501b1 0x4b421782f30596)) (q (w 0x10bc0bb40238062 0x136026884081b3 0xc40ad80491581 0x184c4a287148093) (w 0x1fbc1aa80f91206 0x3643e9880910e6 0x3e60248031025a 0x180424588c10481)))) (q (q (q (w 0x124096802301b2 0x184c47e402382c6 0x3e40b180310046 0x12629280c28047) (w 0x8e0b1802301f2 0x36630f84fb1211 0x8c01882c7007d 0x144c06c8e1e807f)) (q (w 0x81401f8aeb0cca 0x8c0238291085e 0x2fe2011c54f0062 0x2aac40c40319a52) (w 0x153c5c484eb040a 0x194a01fc809100a 0x11c2f940d996ae 0x11c440240f9882a))) (q (q (w 0x11c43fc412d9026 0x5fc67a8c46827b 0x111c2378dde82b7 0xc11141639632) (w 0xa9c6264003836e 0x11543b441938546 0x10c01d80870ec2 0x6be0bf8cf500de)) (q (w 0x4d20e0c193197a 0x1114241816907fe 0x6bc65f80cd018a 0x1bc02181c10bb6) (w 0x7060bf819319ea 0x26404a81af0d39 0x3c40458172835f 0x1d743b38cbd0292))))))))) (q (q (q (q (q (q (q (q (w 0x22e0c98043019a 0x4d42c580f10c1d 0x176c24183c907fe 0x31422280710116) (w 0x1bc0e081af019a 0x33d4021875d0ece 0x652045c17f0326 0x8120b9c20506d6)) (q (w 0x5ce0b9817f074a 0x5ce0b982a90409 0xe941b383691899 0x22a0d7c2a919ea) (w 0x1ba045c17303aa 0x36c20e0c17f035e 0x36a40c98345177a 0x1d7413388e70bb2))) (q (q (w 0xe4c2aa41d7865e 0x4ac07e8305072a 0x1d544cf869d007a 0xae416182c90596) (w 0x3d43ac803b02fe 0x169c4b487688077 0x167c4ab41dd8ed6 0x1a740ee866f18de)) (q (w 0xd141a382170292 0x6bc3b68bab0076 0x75c3b5877302fe 0x3d404585cb167a) (w 0x16ba01dc1730382 0x1e41328aa118e2 0xec0c98c4d044e 0x172c0eb817f167a)))) (q (q (q (w 0x1dda01dc1c10116 0xf456c408b81e2 0x126c68340998132 0x193c3b8417385a6) (w 0x4ec6868730835f 0x323a0e0cc630fde 0x179a0ebc0090046 0x15fc08e41dd87e6)) (q (w 0x125428284e283cb 0x13c425f42098046 0x28c418487e48447 0x203c403862b0056) (w 0xf3c3e4422b805a 0x201c315822b046f 0x4b4223422b901e 0x81428580728477))) (q (q (w 0x139c275823b02a2 0xbc11580230056 0x1b8c623842680e7 0x139c27580730136) (w 0xbc015822b0046 0x1ce4838bb4805f 0x4343e4862d079d 0x26e0178783101e)) (q (w 0x138c27585e11025 0xfc3e4422b8046 0x2740fa85b10c5a 0x203c0a8822b0dc6) (w 0x1e0c24d8c0f089a 0xfe04d8023005e 0x142c5c18161046d 0x126c04d84e3007e))))) (q (q (q (q (w 0x1d64011802f0f06 0x1764011866a807f 0x7d44e388128137 0x16fc37181510136) (w 0x28c45e80610b72 0xbe2eb809b005e 0xbe0178097007d 0x201a01fc2130095)) (q (w 0x26e023804b9072 0x26c0a8c44d098d 0x8ae02382048137 0x8fa11bc0470dfd) (w 0x285c189423b93fa 0x9162308033047f 0x8fa129c047188d 0x26da11fc2450056))) (q (q (w 0x3ac60389ab0586 0x91622683e90c86 0x91463f89a30015 0x176c05081f1000e) (w 0x95e64d8b1884ab 0x2d412b8bbf0171 0x1fa05ac0f90a76 0x2d42608b990d9a)) (q (w 0x2b440d883750d1a 0x11341f482551ca2 0x31fc004809b008e 0x2840f88007048a) (w 0xc3a004c22b0bb6 0x1fe0f8800913a2 0x7c40ea8c6910cd 0x7c46ed807f0012)))) (q (q (q (w 0x3e417483088013 0xf4a05ac13900ff 0x4c46a6864f0986 0x13b423189a316ae) (w 0x2400e8107001a 0x9c01a81ef005a 0xd3406f40359bb6 0x110c329826509d6)) (q (w 0x168412982b3088a 0x11c6a688d907a6 0x11341f481f5001a 0x1c2eb82431346) (w 0x13ac12280b481bf 0x5fc0638252816b 0x10fc2d08653016a 0x8fc013802d078e))) (q (q (w 0x8f44db861101be 0xae461382f31346 0x7bc01a81070622 0x7404d82451bb6) (w 0x37c11f84230012 0xbcc11e89b70c22 0xc444d18c270572 0x376c0f780350bae)) (q (w 0x1c04d8107003a 0x1fd2013c009048a 0x3e4219862b121e 0xd60df80f8805b) (w 0xc4c1888adb1801 0x12940878a190a0e 0x37e0878962816b 0x37a098c54f1559)))))) (q (q (q (q (q (w 0x54206fc245180e 0xb606f80b5005a 0x26a401b80c108cd 0x153c252810f07c6) (w 0x2840f882870012 0xb40fa40098bb6 0xb6004844d07d2 0x202411b801f1579)) (q (w 0x22434c81130fca 0x11341f4800903ea 0x28642458047101e 0x544016809b021e) (w 0x9c28584a48013 0x287a004c0090456 0x1db200fc007013e 0x1edc3054027952e))) (q (q (w 0x179c100826e805b 0x77401bc6630532 0x23043b4409b8532 0x18b44498a670a4a) (w 0x36422040b585fa 0x166c1e387690a8a 0x8c05a848b0afa 0x224c533882b10ee)) (q (w 0x18a401c862f0be6 0xbf45dd847111fa 0x299a05ac62d108e 0x2eec23884eb156a) (w 0x18b417e80b5108e 0x142c3168440816b 0xbf431785f311fa 0xbf405a80c28183)))) (q (q (q (w 0xbf432788fc816b 0x13ac0608b1881b3 0xbf4533852501b2 0x299a060c62d1126) (w 0x30430282fd14ea 0x222a060c62d1126 0x8c06085c1155a 0x2d45dd862f0be6)) (q (w 0xe417e862d1126 0x38243c140398c52 0x202205ac9270d56 0xdcc00a40c197ce) (w 0x2c0433d40d986e2 0x298444f40df8ef6 0x213c37d88710822 0x25ac363809f012a))) (q (q (w 0x228c3b885651132 0x6fe19f88708273 0x1dc43fe884f0916 0x4e416f80a11996) (w 0xa1444c88a30046 0xe6410b89e50516 0x11c40b88991852 0x6fc4274139865e)) (q (w 0x80c0db85db01a6 0xe5c10e89e505c2 0x4e46148c130732 0x1dc440b82fd1106) (w 0x1f7a09cc047085e 0x14421780470df2 0x6de10783a680a3 0x1d1c1f982071255))))) (q (q (q (q (w 0x172426784a90bce 0x22d414a847b086a 0x8d452f864c837f 0x7c616d882683df) (w 0x17c2100c46b0ad1 0xafc4eb89b90a2a 0x253a101c6230c0e 0x2962103c5210a46)) (q (w 0x59a107c4371526 0x1bea10ec3b70766 0x142115c771031e 0xaac1d342358c06) (w 0x8fe5158050846f 0x1c320ebc1d700a1 0x62c266419f833e 0x6540ce8437041e))) (q (q (w 0x1e7c0c9420f82fe 0x19920c9c2a3054e 0x38ec00e4243851e 0xa9c151839c848b) (w 0xa3c31c42538cd2 0x1d5c0cd802684ab 0x1c043ac87730dae 0x1bb44de886c804f)) (q (w 0x61e4048873030e 0x97e36b81890da5 0x97c0cd818d0e01 0x66e1aa84b2831b) (w 0x14212fc095150d 0x184c02842618596 0x996300805084c7 0x14213ac5e90c31)))) (q (q (q (w 0x17a4250427b920e 0xa0624a805084ff 0x142146c49b00a1 0x17a416e42918bf2) (w 0xab61688050853f 0x14215cc2d300a1 0x17a44b742bb928e 0xb0e5268050857f)) (q (w 0x2c92162ca8900a1 0x2db402842c78bd2 0xb3659580508597 0x2e52167c5e914a9) (w 0x17a44db42d18bd2 0xb56603805085a7 0x14216bca6d00a1 0x2d1402842d991c2))) (q (q (w 0xb762f48a7a85b7 0x14216fcc0d00a1 0x17a423e42e3937e 0xbc62f488f685cb) (w 0x2f82179c5e90851 0x291402842f98bd2 0xc1e2f48380860b 0x10ea189c63700a1)) (q (w 0x57c02843158bd2 0xc762ad805082bf 0x142192c39100a1 0x288c0284329985e) (w 0xcd62f48a068667 0x14219cca3900a1 0x17a42034317862e 0xd061af8050867f))))))) (q (q (q (q (q (q (w 0x1421a3c6c500a1 0x17a430b41138226 0xd7e2f48ba486bb 0x142190c5e90641) (w 0x14ac028430d861a 0xda6216805086cf 0x23aa1bdc5e90835 0x2e2c028437d8bd2)) (q (w 0x8e01180508703 0x1420b9c17300a1 0x6e402840818102 0xe0e3e180508373) (w 0x142016c02d00a1 0x824028407380e6 0x9de13b80508413 0x23d2017c02f00a1))) (q (q (w 0x2042028c2f30046 0x20243ac87e50f56 0xe463148664870f 0x19921c9c6b90469) (w 0xa8c00843959396 0x93c2f2439d854e 0xea63128664849f 0x14621d7c5190fc1)) (q (w 0x2c621d8c7e1199e 0x65439784eb18ba 0x1d520cac3b10a16 0x333c1c543b1830a) (w 0xeba0cac1950be6 0x147c53b43af8cf6 0xe8e1d187c88767 0x10c3cd43bf8322)))) (q (q (q (w 0x5b41b88be91a3a 0xefc38487c90dbe 0xecc0c58191031e 0x1f344568755032a) (w 0x62c3aa416d8fae 0xece0c78754832b 0x34721d8c3b10e5d 0xec410c87c91a52)) (q (w 0xf0610c87c8877f 0x3321e5c0f51a3a 0xf021dfc17f077e 0xec40bf8169073e) (w 0x8641d387c882d3 0x347205fc0bf02fe 0x2b41e083d186e2 0x1f343eb8135115a))) (q (q (w 0x3141e583b102fe 0xec40bf83bf017e 0xe7c6958be8815b 0x2b405d82190f92) (w 0x18d205dc17f0762 0xec40bf80cf07a2 0xe7c69580d8817f 0x8643e480bf0166)) (q (w 0xec43eb893b01ba 0x5fc095802b0176 0x5b40af40b3815a 0x25c02e811502e2) (w 0xac059800f00e2 0xec40bf81350256 0x5a406740ad815a 0x2ce05680bb02fe))))) (q (q (q (q (w 0x2b405983cb0761 0x2ce12c8374815b 0x10c1d88be90781 0x8641d140ad815a) (w 0x1b7a056c0ad02fe 0x1c22056c0ad0766 0xe9a05dc0ad032a 0xc540af40bf82fe)) (q (w 0x69c58440c591f2 0x5a6114827881bb 0x5b600680130331 0x62093c017024d) (w 0x1be41c84019831e 0x69e67a8c4c832b 0x4aa10ccaab1141 0x268c05340418082))) (q (q (w 0x25c0cc40a78486 0x44c0ed4229988e 0x68422683e90752 0x1da402387590dae) (w 0xac0708d6d0bde 0x76e2df85e28343 0x1d843b889530445 0x2f6c24f84b50c9e)) (q (w 0x3f6070848b01fa 0x12d40a8861d035d 0x6be07e84d50502 0x23640fa85db11d9) (w 0xfa43b681ab052e 0x6ae0538759089a 0x176c0fa8e090ee5 0x11341f488d911da)))) (q (q (q (w 0x1db42a780470eb2 0xce43ab8027014e 0x814033806504fe 0x1a740d7810b008e) (w 0x137c07084d5094a 0x6fa013c3b501fa 0x175c3b5827d063e 0x1d9436b81a108d2)) (q (w 0x369c3ac874f0eb6 0x6ac3b6810b040a 0x7d41da8047035e 0x1a742a780270aee) (w 0x137c07084d5094a 0x68622683e901fa 0x6ae04b88d908c1 0x1a740d780270342))) (q (q (w 0x3f426a84a509be 0x9e05380e1076a 0x236425a864f02c1 0x12942a783b508c2) (w 0x382449340fd814e 0x1894089877f087a 0x1c1435181890cca 0x3f404b8b6f0f06)) (q (w 0x11c070844d07d2 0x42c26a84a50a9e 0x178c2e0822481fb 0x1fd4339857f0d1e) (w 0x6260d9882d0fe2 0x175c2dc857f03b5 0x11341f484af1126 0x13c0fe82470312)))))) (q (q (q (q (q (w 0x265c2d5866505ce 0x34b45bd88bd0146 0xfa404182671416 0xadc14140a3889a) (w 0x1c1c0de81cd04e6 0x3841da85db013e 0x68626a84a5008e 0x2024017854510b1)) (q (w 0x11ac10280a30b56 0x20c08584a5008e 0xbe2a7844d0226 0x1f943718db71021) (w 0x6bc0c680a2835f 0x22a4017845f0bae 0x7d408584a5008e 0x153c226811307d2))) (q (q (w 0x1fe42ef891c805f 0x42c0178813141e 0x11c1f481f50aea 0x13542a7844d0226) (w 0xb1c01380fd0342 0xbca017c4d50a9e 0x11341f486650c9e 0xbc25a828109aa)) (q (w 0x9fc089814e805f 0x62425740a38912 0xfa4051814b160a 0x11c2ba854f089a) (w 0x1ac034818d009e 0x91c10b81fd015e 0xe34652866505ce 0x11341f480850662)))) (q (q (q (w 0x1acc023857508d6 0x1ae0c683b5094a 0x2b6c18780eb19ed 0x1bec3278d4d0ca6) (w 0xe6c03586d3064e 0x38422683e9031a 0x15d408584d5004e 0x1894089406b808e)) (q (w 0x88433280a38fca 0x1b8c40788110492 0x175c0fa806b1026 0xbc23084690b0e) (w 0x11c22683e901fa 0x44a017c54f004e 0x203c0d7806b8752 0x2e4a07ec04707d2))) (q (q (w 0x33dc32788550442 0xd340f0830f0692 0xcc41c68ca50cca 0x1bb421586e0829f) (w 0x53c035c6f300d6 0x1acc033806501fa 0x176c2eb81f50aea 0x122c1da844d07d2)) (q (w 0x1aa07ec40d008e 0x1ae206844d07d2 0x53e08980eb05e5 0x2c1c3128c8d0fe9) (w 0x179c2ca81e48313 0xa041e983eb160a 0x6d423583b50312 0x10ac3c64189814e))))) (q (q (q (q (w 0x53c0c4841d0efe 0xe34652866503c2 0x153c245844d07d2 0x92c17f82e7081a) (w 0xa542358085015e 0x153c245806b0662 0x199421580a280d7 0xfa4035880f1012)) (q (w 0x153c023848b089a 0x119c0238c47081a 0x129401780fd08c6 0x153c070802709aa) (w 0x7040d8862680d7 0x28e023848b0996 0x19943128113030d 0x153c22683e910d2))) (q (q (w 0x8f2057c0470216 0x189442a8a0105c6 0x10ac28080a30fea 0x28e053848b008e) (w 0x28c1a18a01056d 0x1594501805b015e 0x19414282890616 0xed460b841d00ce)) (q (w 0x38426a84a501fa 0x42c1f4806b03ea 0x153c017840d008e 0x1aca032c44d004e) (w 0x3841da806500c2 0x19601784d5094a 0x53c434842b0fe9 0x11341f486650c4a)))) (q (q (q (w 0x1ae140854f0916 0x1ac56d865102c1 0x12d426a84a50a9e 0xed423388d90902) (w 0x25c206854f004e 0x9e053802f00ca 0x12942a7832102c1 0x194c148832a80cb)) (q (w 0xa041e981610c9e 0x12942a783b500ca 0x106401385db014e 0x1acc01784d501c2) (w 0x3841da84d5094a 0xfa43278642804f 0x2f6c24f84b5089a 0x6aa013c0e1004e))) (q (q (w 0x68c3f9402f814e 0x127c1e4897a80cb 0x9c26f80e10066 0x11341f48639004f) (w 0x265c2f2858e8067 0x28e098803280d7 0x5c2057cd230fc5 0x6434e40fd834a)) (q (w 0xfa401381768263 0x10ac3ff414f889a 0x10ac3e3417790e6 0x272c0a841878fa6) (w 0x11ec0354189804e 0xa6404280c30b82 0x7c5dd888b03ea 0x52c032815109b6)))))))) (q (q (q (q (q (q (w 0x53c051844d07d2 0x38401380070222 0x2eec64d85c880d7 0x11341f4866509b6) (w 0x6a46028b3a831b 0x368c02280c70192 0x1064033805b07a6 0xed446c8097005e)) (q (w 0x1ac033c18d014e 0xcc26f81890502 0x38401380070222 0x19e140806680d7) (w 0x2ac332833109b5 0x2ae0fa834d06d6 0x7c055826902e9 0x3260a5844d07d2))) (q (q (w 0x19c06488d901dd 0xed4035811f0242 0x624140814f09be 0x9c00381110066) (w 0x7fa033c0a701c2 0xbc03881a31226 0x29c1da88d9012e 0x136c2e48bba80d7)) (q (w 0xfa403580c98cca 0x14e428f8281089a 0xcc26f818900ce 0x38401380070222) (w 0x9044608a6680cf 0x9c533406b8916 0x53c033806b0092 0x11341f48665004e)))) (q (q (q (w 0x16c48983d28093 0xbe04b802f0832 0x5fc6238b0917f1 0x29c46c802e80b7) (w 0xe601c8240805f 0x2ec017805b02a2 0x1c088804902fe 0x137c01380e1076a)) (q (w 0x12601981890502 0x16e00c81090339 0x19e22683e900f9 0x77401b84f90d81) (w 0x1efc46684350932 0x1b0201bc8751052 0x26c3ea87cb0a46 0x1bac2e484fd09f2))) (q (q (w 0x2eec01b849908f6 0x23ec53384db010a 0xcb40fa866505ea 0x16c033802b0212) (w 0x9c070844d07d2 0x53c05184df0a9e 0x154a01bc0330092 0xa441a5834502ba)) (q (w 0x23f4316864f030e 0x60a02dc6650916 0x1b941a582910c9e 0x16c434842b0fea) (w 0x8ec20684230e42 0x940158bfd13b6 0x9c245844d07d2 0x53c05184d50a9e))))) (q (q (q (q (w 0xed401b88d90092 0x29c01981890502 0x38422683e900fa 0x1fd2012c049004e) (w 0x8b41574027966a 0x311c038802b80d2 0xce0a5817f1612 0x1c40d180dd0055)) (q (w 0x1d436e402b8296 0xde0a58c3106de 0x5d4024c51f0191 0x16e0a580690676) (w 0x2ac1c089c10eb1 0x1dc1a483d3069a 0x8d4584805b00b2 0x166053814b0aca))) (q (q (w 0xf4c03b80490895 0x8542ce83810ba6 0x69415980370f2a 0x32ec0158059024a) (w 0x8d413d803304c2 0x159418e8ac312e6 0x11341f485db014e 0x115c22e84590bae)) (q (w 0x2b0c0fc84e107c2 0xfa41ca854f004a 0x141446b402b889a 0xce053854f09b2) (w 0x153c023802b0cd5 0x1f4c2a287e28057 0x45201bc7550176 0xae02380070056)))) (q (q (q (w 0x3f41b583950059 0xfa40d2804702de 0xb7a016c077089a 0xcc2eb83950aca) (w 0x1424016805d0296 0xfa401581230a16 0x454009844d004a 0x29c02380070222)) (q (w 0x1edc59c82648057 0xb6023815f02ca 0xb41d78315079d 0x142c0d2814b008e) (w 0x31406d402d8a0a 0xdac07e80470a16 0x142403b81a502de 0x48c01680a70026))) (q (q (w 0x1c088811509aa 0x6da016c02b008e 0x11c0038111034a 0x1260538b308067) (w 0x1c088803314ae 0x4440d28135008e 0xce0168047000e 0x5d202cc1a51479)) (q (w 0x60a02dc077151a 0x84415280df0ca6 0x6941cf80590022 0x44401980f5005a) (w 0xb60538047000e 0x320401b80390cc9 0xac1b580a9008e 0xb40248d2b005a)))))) (q (q (q (q (w 0x1e02380070222 0xae0848973039d 0x1422016c0a707a5 0x29c00a4033814e) (w 0x460538010802b 0x2d5a005c0a70015 0x29c3ca4059814e 0x1ae0538aca80cf)) (q (w 0x316a03ac0a7190d 0x29c19b4077814e 0x2160538af480fb 0xc5a04bc0a71939) (w 0x29c047409b814e 0x28e05388d8811f 0x94a054c0a701b1 0x29c1ce40ab814e))) (q (q (w 0x29e0538126818b 0x6941c78d29034d 0x65c15483a08193 0x36e0cb83a081b3) (w 0x1dac06d828b0e59 0x36436b85d90eda 0x1dac3d381ee81b7 0x1db446787731422)) (q (w 0x173c62683a10516 0x3640cb8da10eba 0x176c06d875e81b3 0xf5a06cc75701b2) (w 0x1d4075403b8076 0x134c61c40db83b2 0xeb41d58ace81c3 0x446627837881fb)))) (q (q (q (w 0x3f641180fd1075 0x45606d83530109 0xf1411f82b90375 0x8c312880e823f) (w 0x8c2a8404b8096 0x8d41da8e788247 0xab40a58149189e 0x1d40de412585aa)) (q (w 0x75a03ac239045e 0x49e14684e907c2 0xc6a079c49701e5 0x19a44b3414f8046) (w 0x53e0a7824282a3 0x33d405d80df0a35 0x8c2c4817f008e 0x8a405240df840a))) (q (w 0x2e5c1438cc7048a 0x4cc06b8669003a 0x194c1098211026a 0x74c0118a250576) (w 0x52c0df02fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,18943649122957368540276134029824450600),(2,15089733908562725388294),(3,869281049879920779),(4,136903090692231),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,5387097863744825597983),(14,14966702233),(15,932347939418136715),(16,138851822311340741454767479436266256547874),(17,14967038066),(18,14161666199),(19,102258742607927),(21,549710667369847190584061739146),(22,116561924391106),(23,524949145873950733104911097995),(24,869294244153655329),(25,977399330331181209),(26,117660227395616),(27,12214468662),(28,102266796171319),(29,842269341948059678),(31,128102769434758),(32,6235720156976914792583),(35,1581239),(36,869298643206905995),(37,122608432373824),(38,13825187918),(40,16644825207),(41,58033051563499017048899616),(42,128656887890123),(43,1004398935513636999),(44,1121515617918664857),(45,507612241893141447603477659787),(49,113257214238735),(50,66496713050082214595928203),(51,98968060395688),(53,6899906535768945041562),(54,8117432186925086769185),(55,12886179873),(57,581890458266250536891381235826),(58,71031550081333810429223058),(59,842273747176325270),(62,842272097908883612),(63,117660226904096),(64,1017931725836279922),(66,98967590625448),(67,7932807100959110078600),(68,122607827943471),(69,56826413324833400894414988),(71,4239503976261267602014413354270856),(75,842272097640358027),(76,435807790716356108556700885127),(77,963869287847886962),(81,954878033860771985),(82,9187482970182858457121),(83,64987289796530653948436616),(84,869298643206906003),(85,8228058602125911007374),(86,100065826226209),(87,819705165329645600),(88,1121499123834839191),(89,864795044787683505),(90,58033826412342143390965792),(92,117657945636953),(93,12214255649),(95,12953452577),(96,7084112736385598226464),(97,12214829175),(98,810745251450986635),(100,869290945887281182),(108,1121502421831860254),(109,1121499123834855559),(110,106115422724241),(111,1004395635837648929),(112,119311173214342),(115,113260167823392),(116,64987511238522682488291475),(117,136901748514982),(119,62871780292669494613074056),(121,64987621918987124745617555),(124,14362820694),(125,927843783927087136),(126,67),(127,1071953480082743435),(128,35667111960142563678347289),(136,562082813248615678964707582086),(137,999901933895303246),(138,9187320822454533054599),(139,12483739772),(140,1049460773397790870),(141,136352327729185),(142,297137347494716231541116469282),(143,68312167945452498931728498),(145,14966964338),(146,842273746169585778),(147,8191322753157911699570),(148,6715177858212223901728),(150,113262583226432),(152,657604719695413281),(156,2765610944640010635980450438806808339096535066),(158,102260017848378),(159,117570471193471488694116358),(161,122609975164958),(167,14966210650),(168,8670974120176542671014),(169,1004408831386820641),(170,16644571200),(171,119305400967200),(172,37782289562225833249341471),(173,96218610008097),(175,121510464962674),(176,136354341511302),(177,123315045737118949758746656),(178,66497856892333821558685842),(179,1058470170803527855),(180,932341891634405515),(181,8634004018602346774554),(182,107215269806113),(185,1053960522586808434),(187,837737705915367455),(189,7919378479),(190,102816619552880),(192,1490974),(201,7084360469555918807073),(202,942135),(204,864771402066083873),(205,4612203982416677134367),(207,105563317084184),(214,16644522042),(220,842273747377660018),(229,14905419600110310195234),(230,873791246241448070),(232,873797843311214726),(235,968387179649851506),(239,107214464712872),(243,2089335797133173826439968242941962),(244,4612231019410489835577),(248,16617155269953007911884985071055224838),(249,128651182596171),(251,100066833784966),(256,941311152100073486),(257,37783396492986988374745143),(258,12886147105),(259,14315123812294747291714),(260,968391028141899890),(263,12953255969),(268,61578758783008),(269,562999987039109145),(270,129205704024239),(271,1116992773615968284),(276,7637816817918155997217),(277,136349106503713),(280,102264984453263),(282,124258908258418),(283,106114483224721),(287,124259109585010),(289,118),(290,1004420374916636815),(295,2434168959531839468935591106019362),(298,1753270),(299,10469703712),(303,61057211016662830317445259),(304,102816485367922),(305,136905640812658),(306,134154512908402),(314,134704402956403),(315,1017931176080760946),(317,7158178972145177116786),(326,118211661160562),(327,63),(335,837769598262722675),(342,102816619585650),(344,810742502202245148),(346,105561438167087),(349,1121515066015146098),(351,1116998268691046464),(352,869290946088632353),(353,1017928977057505394),(354,8670811988389457387634),(357,136903694655602),(358,842273747310542962),(359,1121514518608420979),(360,134705007009907),(361,136901278621811),(362,102816619225202),(363,1099002566443196530),(364,846779546565165170),(365,102816619479154),(366,9039904513444537229427),(367,8338874179505261527154),(370,136353804116083),(372,963835747038093344),(373,842273747041968275),(374,20771621605574722358532351492748804162),(376,14362271859),(377,16643973235),(378,100065759649816),(380,113257684557902),(384,35968457975834282608156703),(385,117659958960218),(386,102816619348082),(387,67103316016387610712785011),(388,966715),(390,53801811172329814988398618),(393,124255217016946),(397,14362271834),(400,136903358824563),(402,846779546564911218),(404,58639839069354975934070898),(409,107214867447922),(410,1121517817747275891),(412,842273747041992818),(414,8117432186374928293921),(415,67103352936930895027830899),(416,1017931176080744562),(419,6899906538517925388402),(425,1121499123834757255),(430,136355885293683),(431,136904768389235),(432,3394610784961363705887),(435,56524034345510701504708722),(436,6936818045460558168178),(445,8707921661414691922035),(446,134704335569011),(447,508942495175229478),(449,4612199478817049763871),(450,79172421263441),(451,8633941019883402051631),(452,463901001410535438),(453,7718232126),(455,869290946961055897),(457,8338730024728659574810),(481,8191349783006375690440),(495,12027736550504451858438),(498,113263121064070),(499,552184129301761446926760394886),(502,8670969628123867521163),(521,113261912449102),(523,8670969627573977489550),(535,1572927),(538,62127574745120),(547,5906235424),(553,43985767284750),(554,6912925758),(570,3948062648968916983839),(575,13824688158),(585,294664187425529203101050404882),(590,8228121655819296432297),(597,98967590600794),(598,963872585039945786),(605,8781708621217057087630),(606,7084342435913606955041),(621,100065222778896),(631,15052993573043837698114),(635,963856092365529116),(654,102814740209757),(660,563013732679770189),(665,1425454),(668,1810588),(674,562999986569347103),(676,12885868608),(677,562999986703556637),(678,64876488024095),(683,1103511113872875695),(689,13825089566),(690,1917155),(691,8322474071),(692,481935193277063182),(701,481917598876090382),(706,16643973232),(708,14362001441),(716,13282196222757367775272),(726,8120680503),(728,966703),(738,1053959972763656298),(739,136353804714014),(740,62128581246993),(742,307042076882487431396084695084),(750,211692274780987406),(757,1058448728581857422),(758,4612194984014522097711),(761,14362787926),(762,8781469930986696687784),(772,122058072703097),(799,1022420482056929455),(800,8191327264457341984921),(811,58337017233056073467043871),(814,1053903891630514235),(818,966718),(822,14351864145614343323654),(824,122406174417886809864421391),(826,15089887040847405711394),(832,562985691508981786),(833,117659959001207),(835,14499591248083033849922),(836,3187015),(838,12483518599),(841,8120885310),(843,102262097829915),(849,80273610948710),(852,15052993570294320398402),(854,50033684897821),(867,1116972981198831736),(885,4169428061659701960721),(887,14362787959),(916,66498483964537087903039633),(917,414381198463688735),(921,65289410557456870878118033),(928,481935193277063238),(936,7516725281),(951,1058448728514699406),(958,927784408554283055),(961,864771402066083904),(963,927821796849270862),(964,963869287847886934),(967,292181355543848785120500170783),(971,33853022344527157685223464),(972,7158178969948368552070),(978,98967590600828),(980,100617260695599),(985,7121217917909726273660),(987,851282596369686674),(990,118210050842771),(1011,294663884419202946561789394975),(1024,113262583201825),(1043,15052993573043099418649),(1046,562985691509030944),(1051,824241199207899162),(1093,128655075237994),(1109,67103352950441137912012874),(1116,7600409874877357883424),(1120,414381199000559647),(1122,12885737505),(1135,100617059246215),(1140,14362271774),(1145,14362288247),(1146,16644751479),(1149,12214804599),(1154,14362312823),(1159,4169423563558438166560),(1165,136904768675993),(1166,292766964349403167),(1167,292766964349526048),(1168,292766965087731744),(1169,50582903848991),(1170,869298643206905886),(1171,80273610948732),(1174,14899863727),(1176,136353804157047),(1177,13825163345),(1180,117659958960158),(1184,16643973150),(1185,136353804116058),(1186,136905573982361),(1191,14315123807345938333762),(1192,1117010367815278650),(1194,136347428249630),(1216,50033081294880),(1228,999917329071677587),(1229,95668787273862),(1235,128106930692230),(1238,1071985917487980717),(1244,517946946456313882),(1245,6494024117452704669832),(1253,12214788211),(1259,563016481593065532),(1260,563012083009683516),(1272,130300517449788),(1280,1071960626908471438),(1286,1103450635766685788),(1288,563012083009585200),(1293,7084387452663326171179),(1302,4612194984015327404091),(1311,134698563764284),(1313,1121530462131003561),(1315,123617277192009961460531234),(1319,4612095881731566354463),(1321,7919591486),(1331,12214788186),(1335,62129655570505),(1336,62129655578703),(1339,14563377184),(1344,117657945735257),(1353,106114483200145),(1354,106114214789265),(1360,846779546028318867),(1362,106115422724249),(1363,5903647236803349586055),(1365,68725584363552),(1366,15772401871),(1385,7158178974346951868550),(1387,1058449279075877039),(1393,950310105017442335),(1394,71334740848004539675189385),(1398,118209782366361),(1399,10469998625),(1404,75264635254961033997729862),(1406,100061799997494),(1407,128655746220065),(1410,1053944574902657067),(1411,128650847346794),(1415,12885639201),(1417,6174670880),(1420,6174736416),(1424,14161469587),(1425,8597155608787634299030),(1436,136355885252797),(1441,8121016379),(1448,62128581632032),(1450,113261912137782),(1454,842273747780214938),(1457,508957340729597977),(1460,563012083009314833),(1469,508942496047685664),(1471,8781650092012006416459),(1481,136355146293354),(1497,7986897008),(1498,1058448728716075162),(1499,2031798),(1501,12214788208),(1518,4169256924873861890073),(1523,563012081935835168),(1525,8117414157133615882380),(1527,7637771781922016583734),(1532,10470162465),(1540,66527366340670),(1544,8191322758109472145542),(1549,968374537145409671),(1551,136905573859496),(1556,32989308600346),(1563,927843781712404495),(1568,105565598990369),(1571,12886081569),(1574,98967590600734),(1576,837768498281513018),(1583,1053892345885933582),(1597,102816283992218),(1611,846779545893945483),(1613,1278045),(1617,106115422920864),(1629,67103352950441142543122578),(1638,68727262109756),(1649,761886),(1651,111612913737874),(1656,136353804386393),(1658,106114617516192),(1661,15772401839),(1669,1071984816164249742),(1671,4612231017211802509372),(1679,136353804632126),(1681,68725584298016),(1682,927841582420713487),(1684,106115020071065),(1685,106114214731921),(1686,508942495779250208),(1687,62128313196576),(1688,7919493182),(1693,12282093703),(1705,62871780364736984255660168),(1731,124806650757288),(1754,98967590600806),(1784,562985691509096480),(1796,4612194960923368480800),(1811,292766414526480414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576071 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x28c06bc01702d9 0xa9c021809d019a 0x740bf812302b6 0x294286801d19ea) (w 0x2282052c17f01be 0x111c5558b19070a 0xd413b86ee819b 0x16421f8d5281bf)) (q (w 0x143404e80a307ce 0x37c332409d8a1e 0x8c14780a50aca 0x13ac04e80cc81bf) (w 0x82c0f581ed0666 0x342c143876f0ca6 0x48c052814f0cd2 0x1ca04ec01d01be))) (q (q (w 0x8740b38ad70222 0x1992039c1d303aa 0xa3c0528073006a 0x29dc15d40738046) (w 0x6941bb8c9b02a2 0x75403983a70742 0x28406f80a503a6 0x48c04e845b013e)) (q (w 0x13ac0664073803a 0x1cc15382110ca6 0x1ce052814f003a 0x159a04ec62f0485) (w 0x27e12182e900a6 0x8c050c04704a9 0x37e5558682819b 0x8c43184551125)))) (q (q (q (w 0x2aaa088c0cd085e 0x53c08884eb014a 0x1c3c10d883c8223 0xa5c41684ac82a3) (w 0x14cc0448aab0172 0x1ffc31583088113 0x54424e80891126 0xaec10882db01f2)) (q (w 0x53c0e980230ca6 0x2260888073014a 0xa3c01186830cc9 0x86c2f940b98112) (w 0x14a427741518046 0x1c7c58c8ccd148e 0x54438b87030e1a 0x17cc327860503f6))) (q (q (w 0x22407e85250046 0x29403980cd0222 0x347a039c14f0172 0x2e601180a5851e) (w 0x26a066c28f08a9 0x8c194836d06de 0x194c10680ea8223 0x21d44c08826829f)) (q (w 0x22320a8c0fd10d2 0x1c6c00281511a5e 0x89c569801d0036 0x36d4035809718f6) (w 0x3f45ae87911056 0x3ac106835e800b 0x1fd43a1800516ba 0x51c09d81450282))))) (q (q (q (q (w 0x11c3b48869118a 0x1609b82f31396 0xe2a00dcbbb0485 0x2ecc121406b851e) (w 0x3a614680e8812f 0x9b209dc28f04dd 0xa3c1354141851e 0x5461478270828b)) (q (w 0xe620adc28f0735 0xa3c1cb415d851e 0x5b61478a5282cf 0x253a0c1c28f1a61) (w 0x3f4354418781fa 0x63607e86868313 0xbb20cbc0fd0cd9 0x3f40f3419d81fa))) (q (q (w 0x68e07e86708343 0x173209fc0fd027d 0xa3c60441a581fa 0x861478020834f) (w 0x209a0d5c28f0d25 0xa3c0ac41af81fa 0x6c614785ac82b3 0x81a0b1c0fd02c5)) (q (w 0x3f40f841b781fa 0x9e147802681fb 0x85c092c1250671 0x74c1b485dd06f2) (w 0xb3418281e103aa 0x5f429982d505b6 0x5f42998063008e 0x204a031c76d0036)))) (q (q (q (w 0x44c00d41bb8ea2 0x6e0318023089a 0xd0201cc2fd0071 0x3c00340238046) (w 0x18e2ec84ba800f 0x90a0dec8e90485 0xbcc12141bf85e2 0x1f742e486de8383)) (q (w 0x76e4e58242839f 0x1eca0eec1950175 0x1bf4392881902a6 0x63c0c5819115de) (w 0x189412141538ee6 0x63e0c888188317 0x4ee2f3857f0275 0x90a0f2c047031d))) (q (q (w 0xad40ae41e78c3e 0xd3429980471032 0xb541b4831083d7 0x7ae0f581ed855a) (w 0x153c439809f10c5 0x27e02388510226 0x17ac2b281f30725 0x174439815d0516)) (q (w 0xce41758137124e 0xc440f68347069a 0x11c40c82ad05aa 0x1dca02ec09f03d6) (w 0x90a02ec05d03ca 0x144121409f91ea 0x7960d78aaa80a3 0x1dca0f5ca1b1021)))))) (q (q (q (q (q (w 0x16409a418f831e 0x4d6025824280b3 0x34bc17383f30239 0xd2208ec15d02b6) (w 0x22e20f7c25104b2 0xbe412141f18efa 0x7e62a7812303eb 0x7ee0fc8d2f0431)) (q (w 0xa6c2cc81a514e1 0x93408e41fd853a 0x7f40ae85e70bca 0x1a2435f83df0002) (w 0x2c4c0c3818d0a4a 0x13e422985691302 0x1792000c47109fa 0x179a0d2c741034a))) (q (q (w 0xf7c0d281c30b32 0x6dc0c686890d7e 0x13f427c85250a46 0x2c4c000809108e2) (w 0x3b406a418d88e2 0x65c33a8491057a 0x148c0db81af01fa 0xa6c3c880051626)) (q (w 0x234048818d053a 0x187431284710002 0x11c0258bb309fa 0x48c0a181f90486) (w 0x60fd84c50a9e 0x1f742388629015d 0x90c314800103f2 0x1894434854f0246)))) (q (q (q (w 0x62a781230486 0x15b40fc8a710f2d 0x7140e383bb0ade 0x41de83b90392) (w 0x160c5871a8003 0x269c2728b210641 0x42c46f891b0a16 0x153c0918005003a)) (q (w 0x24cc22940018002 0x4028400598be 0x18a457e87d28003 0x90c589854f0246) (w 0x43ee404b8002 0x6540fc804b08e2 0x772000c54f0246 0xa84623404b808e))) (q (q (w 0x264005408d8546 0x311c0cc819300ae 0x15e00e817f00de 0x322057c109154d) (w 0xaa40468bf90cae 0x5fc67a83a5011b 0x35601e81328193 0x48c3b486250305)) (q (w 0x153c00e80c91002 0x64409a40ed8002 0x400e80c901da 0x3b64eb811a8193) (w 0x193c08d89d702a5 0x324168851f069a 0x3f6000854f0246 0x60a024ccf50091))))) (q (q (q (q (w 0x4d6285811b0c3a 0x14e4024880101fa 0x40bf854f0246 0x21207ec0c9003a) (w 0xa140b8804301ea 0x2540bf80ff097a 0x2160378c4700e2 0x310409b89b90175)) (q (w 0xbbc1b6806515da 0x2804042819301ea 0x19a40378c47012a 0x74000854f0246) (w 0x21607e80c9069a 0x5fc04280490581 0x126064801d0002 0x5fc67a808d017d))) (q (q (w 0x80c08d4085803a 0x25140a98c410176 0xbbc17b836d15da 0x2140378b0f069a) (w 0x42a781230192 0x3c409a812e811b 0x5fc0468057020a 0x21403788010092)) (q (w 0x126000854f0246 0x124000820f0409 0x12610f82428003 0x34a45498d2b03bd) (w 0x42400381cc80af 0x2560bf8a94811b 0x3261b883730f49 0x83a07ec8c118a1)))) (q (q (q (w 0x159418940ff954a 0xbec1ae815f082e 0xcc5f5816f01c6 0x4bc05b80bd0a16) (w 0x3d40008105010e 0x159407082de817b 0x40af802f082e 0xbea070c0330a0a)) (q (w 0x2dc070829f06ba 0x4bc09581790a16 0x2f40e8800700e2 0x2be02380f5015e) (w 0x1e942928ae30469 0x12ac02580671b0e 0x3fc0578c51189a 0x2540bf820f00ae))) (q (q (w 0x8d202bc0bf0556 0x149402580fd0916 0x1edc0648d870956 0xdac1b889250152) (w 0x25405f82ab00ae 0x6146264057808e 0x5fc11b40678562 0x2546958066812b)) (q (w 0x122033c057041e 0x83c0c28047128a 0x614024409580ae 0x12402582628093) (w 0x19c02b8047012a 0x12e4aa83088093 0x14d40258a3f1289 0x83c02380bb06b6))))))) (q (q (q (q (q (q (w 0x124393875715de 0x5fc0338ca300ae 0xc610780310093 0x4c00b80190eb9) (w 0x1040054013801a 0x1c09840178212 0x1245fc820f020a 0x142c0d8822a8033)) (q (w 0x11c05d817f025e 0x6600c8049041e 0x96c0b78aa50d19 0x5fc018801706e6) (w 0x83c00c804917f2 0x6400b8373074a 0x83c0bf8bf90062 0x4409840178092))) (q (q (w 0x6c405d400b8016 0x194c0468b228033 0xa401f40418a16 0xa6000813309ce) (w 0x2c01480070055 0x428586530082 0x3c4018801302fe 0x1245fc820f002e)) (q (w 0x8ac0238018800f 0x90a003c049000e 0x1c102400b8072 0x42406a8c468027) (w 0x4e003817f0026 0x1ec0bf8d3b018d 0x46c00c8c4700de 0x34019803d0a16)))) (q (q (q (w 0x8140098007188e 0x69c08d4017800e 0x141405188010a16 0x3462382050026) (w 0x1c4628007002e 0x46c0d388c4801b 0x3d405940138a16 0x5e038806502ea)) (q (w 0x661fb800d07c9 0x200400380130409 0x43204013800e 0xa400580ba8053) (w 0x640038013040a 0x40b08bb68027 0x8142858019801a 0x42c1044029800e))) (q (q (w 0xc243168625015a 0x310406b80a3118a 0x4c0038205188e 0xae14684e28027) (w 0x31404183890a65 0x48406780c70516 0x6ea018c07101ea 0x2bfc0c7864f141a)) (q (w 0xe628f8c4707da 0xe40cc81050055 0x142c006800102be 0xcd2015c007040a) (w 0x1c102850b059e 0x42c0ee40398056 0x114053803d860e 0xac01c83c3078e))))) (q (q (q (q (w 0x311c037800d0002 0x1c0bf82050a16 0x34000803c8057 0x3044399833e8073) (w 0xe408280f11332 0x311c037800d0002 0xe600382050a16 0x138c01680e50e51)) (q (w 0x408280f11332 0xdf41ea8af8807b 0x189400084e309ce 0x59417b80b2807f) (w 0x158401f8121128a 0xfb407780cb15fe 0xf40cc822900e2 0x340008039059e))) (q (q (w 0x231406b8c4700de 0x5fc01582050a16 0xe60098019000e 0x97407b8ae50059) (w 0x5c008817919ce 0x32c02180450166 0x664114807101de 0x311c037820502fe)) (q (w 0x49c01e403f81ae 0x32a01ec001020a 0x59403280b30462 0xc405d404180e2) (w 0x5a018c17f0216 0xff406780c70462 0x10401884e707ca 0xf40cc803f00e2)))) (q (q (q (w 0x401580390596 0x35c623806f001a 0x4c102850b118a 0x4e00c800702fe) (w 0x9ec0a480f101d1 0x814009800d0332 0x5e00380d700de 0x2c3c462862d02d9)) (q (w 0x5c0a582c50176 0x66009800700de 0x33c14583891189 0x14cc09280bb02fe) (w 0x44021808304be 0x57c036836f06da 0x3c00680690452 0x1bc00b80710296))) (q (q (w 0x1c62382050026 0x6457f8b0f0402 0x1a411488010106 0x1c40a5800f001a) (w 0x1bc0098c47002e 0xdb40b7400f800e 0x27640c7402b81ea 0x1b4049834d19c6)) (q (w 0x28c400815f0282 0xa2c0dd808f01ee 0x4402189bb018e 0x8b4119805f0a66) (w 0x6457f80d7042e 0x52c62380710056 0x1c102806f002e 0x23a018c17f0026)))))) (q (q (q (q (q (w 0x31c02a80a301ee 0xf8401640398086 0x16c0af80f7005e 0x441b7817502de) (w 0xc400780610072 0x52c03880190056 0x814009817f002e 0x1c06b8c4700de)) (q (w 0x6640a58c96801f 0x5fc03c836f0116 0x1bc1028013001a 0x4a00bc007188e) (w 0x27c41bd40198692 0xbe3038d0f15fe 0x3c017864f0235 0xf3413a80070376))) (q (q (w 0xbe003800f031e 0xb4413a80f70679 0x3b2018c06f040a 0x5fc19e80590a3e) (w 0x311c102804301ae 0x275c2928b0e8073 0x46a01ec007001e 0x3dc016803d1486)) (q (w 0xa401780310072 0x35c00c834d031e 0x52c0158011001e 0x4c003820500de) (w 0x63a007c01702fe 0xa2c23581bb1422 0x17c4dd8aff018e 0x44021800f0472)))) (q (q (q (w 0x4c0bf814b0056 0x1c623806f040a 0x10c043400f802e 0x6640a4802b002a) (w 0x4c006817f001e 0x1c623806f040a 0xb24079400f802e 0x1ccc021802d002a)) (q (w 0x29c0a4810501e2 0x1c403d81990066 0x311c06b8017001e 0x1c0bf820500de) (w 0x90a003c013001a 0x2bfc00380470b8a 0x90c023888a801b 0x460008a80801f))) (q (q (w 0x90a009c20f033d 0x1c040ac804700a6 0x1c2200ac0010e26 0x1c543898015013a) (w 0x4600980010022 0xbc2009c2270a65 0x162200ac2430002 0xd94186401780d6)) (q (w 0x1544004811109ee 0x4dc02388071042 0x53c165878918f6 0x2a0407c85f3055a) (w 0x442984eb19e2 0x4600a801109e6 0x90a00cc09d0175 0x14ca014c00105ca))))) (q (q (q (q (w 0xc6c121402b82fa 0xbe1818242805b 0x90a018c9390485 0xce000886111e6) (w 0x250c4a881591261 0xe612180330002 0x17201ec0010b8d 0xcbc023894300a6)) (q (w 0x401e80390486 0xa601980470052 0xa2019c3511241 0x292014c047040a) (w 0xa601480398002 0x1ab400481110e75 0x4442980890aa2 0x208407c85f30052))) (q (q (w 0xd201ec0150002 0x44412b403f8002 0x22400885510012 0xfc13b83b70052) (w 0x14a014c0150002 0x1f4c000868302b2 0x90c01e80290c5e 0xa61028001037a)) (q (w 0x90c000804701bd 0x440148047005e 0x11c2f980190002 0x2802008c0010052) (w 0x54200cc9ad08b6 0xd82014c1b50366 0xc0c3e3872f0a4e 0x307a017c0f90c5e)))) (q (q (q (w 0xf616582630a1e 0x1fd2017c02f0485 0xfe00080f9019a 0xfe01f800100fd) (w 0x54039803d0021 0x159408f80a2807b 0x6ac08d40418196 0x10e01f800101f2)) (q (w 0x18c0b4804103ed 0x26c143809900f2 0x10c039803d0156 0x1bc62380d7048a) (w 0x4334803f02fe 0x540918011003a 0xf40238038807b 0xfe04280108073))) (q (q (w 0x4694838f0135 0xba020c0150022 0x10401f80470002 0xf400a803900e6) (w 0x11c0188011003a 0x7a017c001007a 0x394012814d00ee 0x15942ab8bb504ca)) (q (w 0x7540ec802304c2 0x642b24025802a 0x4334827705b2 0x53200cc227002a) (w 0x17d40f782591542 0x26c1138019003e 0x9400a80010cd2 0x9600a81b8803f)))))))) (q (q (q (q (q (q (q (w 0x7400a801f0245 0x144039802f0022 0xdb431f401f802a 0x8e00a802304c2) (w 0x404d801904a9 0x74017801f0046 0x600a81230022 0x401280730171)) (q (w 0x4400e8015005e 0x4606688c48003 0x229a00ac09d0b11 0x467d40198336) (w 0xafc00c87fc803b 0x455640198c3a 0x187400c8870803f 0x4742f340198486))) (q (q (w 0x84696402388e2 0x11b42988b128043 0x19d40d78162804b 0x14ca012c025063e) (w 0xcc011402f803a 0x21a2018c2970047 0xce0a3887103ce 0x4ea013c0270f8d)) (q (w 0xe612182970126 0x6b44538b431125 0xa6c14e8002807b 0x293c4168b7b05c2) (w 0x51c1aa8df11852 0x642d1889f0007 0x21c45db82fd1106 0xa01fc03d0ffa)))) (q (q (q (w 0x168c2c2861f10ea 0x90c30f886905fa 0x6401e803f035a 0xd5409c4003976e) (w 0x7a46f8403f9726 0xfc2c285c106aa 0x6b412180331726 0x27c00c8003007a)) (q (w 0x1caa001c155176e 0x4292854516fe 0xc003809e8033 0xce09e87ea8007) (w 0x75a01ec18b0fe9 0x1e44018403f821a 0xbc12186251766 0xc22018c03d0c62))) (q (q (w 0xc601e803105f2 0x90c3128475160d 0xc01881f5007a 0xc40c588688063) (w 0xa5c09d82428063 0xcc01787f9186e 0x4ec01140338fea 0xa44508471052e)) (q (w 0x18c412180930706 0x7600e853303e2 0x3e40ac89050485 0xc00e80328047) (w 0x122c455401d8062 0x34bc275800102ee 0x1972014c1f31142 0x3ec014852516a2))))) (q (q (q (q (w 0x21440268a2c8053 0x3ec01488491096 0x7600e80fb0046 0xba011c2970275) (w 0x24cc420886d0072 0x29bc0c3402990d2 0xf740024033827e 0x9438a40058122)) (q (w 0x1e2c0b388370216 0x14019835510ca 0x14b40ae829d0536 0xd5458985c10a62) (w 0x210443687ef10e6 0x21a43c588651266 0x74016802910d6 0x761c180c2800b))) (q (q (w 0xc22012ca670485 0xc40128027003a 0x1c00a4005800a 0x1c00b40158176) (w 0x7602381da802f 0x11e423b819d1555 0x14942e08037004b 0x1f743ea800f0fc6)) (q (w 0x23ec3ec86250fa6 0x5400580470612 0x348c0614029808e 0x2fba016c7d316aa) (w 0x73c460849301a2 0x64555847708f2 0x1f543f180370a4a 0xb42eb87d30fba)))) (q (q (q (w 0x11c005801d0486 0x11c00a40198052 0x11c0138019003b 0x6600580470eaa) (w 0x9e000892d0a65 0xb72014c0011975 0x4304402d8002 0xce00083068063)) (q (w 0x44a01bc0010231 0x99c4cd40018002 0xf613382cc8073 0x14ca020cc1b0a65) (w 0x36429940438f32 0xee01d8532808b 0x93a024c0070b11 0x2c62025c5c106c6))) (q (q (w 0x348c404404d833a 0x1d644a0817a80a3 0xe01380190006 0x45a02ac01903d5) (w 0x2ec3e387c91c12 0x9c00587dd0032 0x640c5880e80af 0x1fd4312817a80b3)) (q (w 0xd44010405b804e 0x1e4443a8921069e 0x2c1c31282970442 0x7c00582431766) (w 0x2e02c805b004e 0x5140d182930395 0xe1a010c1a10af6 0x20243f288c101a6)))))) (q (q (q (q (q (w 0xd641ab80210032 0x20642e085250cc2 0x3e40b98783009e 0x204402a88090c56) (w 0x1e044058813101e 0xc00480190fca 0x7c0058243004e 0x160c2d3405580ae)) (q (w 0x10d4026405986fe 0x170429285e30b22 0x1fbc14b87ff009b 0x1fc43fb87f90fea) (w 0x16e01380030c62 0x230202fc82d1135 0x11e40c48521091a 0x15fc0f186750bce))) (q (q (w 0x1641bf80210b86 0x88444387a3009e 0x24841a78351052e 0x3824013829710e6) (w 0xc0048019016a 0x17c4878173004e 0x16c0138297006a 0x7c005824300aa)) (q (w 0x1a04450400380ae 0x16c0018b050d2e 0x2c00f802700aa 0x1d5c71387588007) (w 0xe01380190006 0x122005c2e70095 0x8600c80118022 0x14440c40038006)))) (q (q (q (w 0xc00c8005025a 0x90a001c00308fe 0x8400140059282 0xa00cc32f0007) (w 0xd2c00140218472 0x12e1568002806b 0xa009c0130005 0xf4001404f8586)) (q (w 0x14616b8002807b 0xa02acaa50005 0xb6c001405785b2 0x16e3de800280b3) (w 0xa02fc3250005 0x1f400140618672 0xae015800280c7 0xa029c01900a5))) (q (q (w 0xd4c00140018002 0x19e075800280cb 0xa034c0b10005 0xda4001406b86ce) (w 0x1c628e800280db 0xa039c0810005 0x328c001407784ee 0x10e021800280f3)) (q (w 0x11203dc0dd0005 0xec00140198032 0x11606d80028077 0xa03ec1150005) (w 0x1d4001407f824a 0x17602e800280eb 0xa00dc01b0005 0xc4363400383da))))) (q (q (q (q (w 0x104c09480c28063 0x20601382431776 0x6601d80190eb1 0x17a01dc0150101) (w 0x10401f80311672 0x1dc028844d047e 0x15940e080010096 0x10a018c03b005e)) (q (w 0x224a009c01300fa 0x189417c886917ce 0xec013802b0486 0x123c208878e8057) (w 0x200400c82f107b6 0x12400688c5161e 0xbc013802b000e 0x1e018803b008e))) (q (q (w 0x4dc1a68c9b02d5 0x4c030805700fe 0x1dc027803f0916 0x4226802f0aca) (w 0x1e01d8031000e 0x17cc34180530605 0x224c37586fc801b 0x1a009c7e30ee6)) (q (w 0x18942a6401982f6 0xae3c386a3004f 0x9e40780271009 0x43c01680370c99) (w 0xbe2016c065008a 0xd4121807116a2 0xcc01580690042 0x1c0ed805b005a)))) (q (q (q (w 0xae0df81c1012e 0x11c016c0190eb1 0xac3b4862503b6 0x247c0058d2c8057) (w 0x18943c88893052e 0x18c40138243160e 0xac00381db008e 0x1dca005c0970382)) (q (w 0xac3b585630bda 0x1db40ed80470eb2 0xe2005c0070016 0x1c03382d303aa) (w 0x70400581db0012 0x4044074009802e 0x2e38687590f92 0x5e38883190f9d))) (q (q (w 0x1f24407862d0015 0x6c10280071a5a 0x18b42a4400b8012 0xae3e48027901e) (w 0xc043ec8b550275 0x6c14b80930486 0x5e00b80070012 0x5c38083190ea9)) (q (w 0x1a005c00b0056 0x2c37780178b62 0x201c060801a8017 0x440780170c56) (w 0x814005800900ba 0x54410b807e802f 0x7540e981e106f2 0x2401e80590006))))))) (q (q (q (q (q (w 0x240008093000e 0x2dec3b6402f800e 0x5c0178003069a 0x2c0038009040a) (w 0x1134000802a8007 0x1d52005c0090006 0x90a00bc70117ba 0x10d40f2400d801a)) (q (w 0xc614b891d148e 0xc2019cbdd000d 0x1c14b815b0646 0x299c01987d50ef2) (w 0x412180c305ea 0x5c0048003089a 0x1c00582550036 0x24001844d0002))) (q (q (w 0x14945b14001840a 0x90c20980c314ce 0x24000801b008e 0xe00080470302) (w 0x11c00182f50485 0x28400040038002 0x1ec3a140038006 0x55c014400b8a96)) (q (w 0x2da426d800b0916 0x18b4039876910d2 0x90c37780c31776 0x15940238007001e) (w 0x40018009003e 0x149401289228017 0x17043ea8009002f 0x1f6c3ee87d3008e)))) (q (q (q (w 0x7c00587550fc6 0xc00080470c62 0x740008047176e 0x1f9c20940018002) (w 0x6c00380270486 0x2d5401140038012 0x1f241218d250fb2 0x1c004801b0006)) (q (w 0xe00f800d0302 0x7540e9807f06f1 0x41c03687a900ea 0x1c18880670206) (w 0x2e004804b0002 0xc005802f0009 0x40c083806a8007 0x8418880010012))) (q (q (w 0x54004804b00fe 0x6a001c00300de 0x170443a8009002e 0x222c53380c30c5a) (w 0xac004801b0032 0x16001800d0c62 0x1f7414b804d0fc5 0x1f4c3ea86310012)) (q (w 0x1f243ed87d9000e 0xb2001c003000a 0xc3aa87690c5a 0x160178003976e) (w 0x1743b180530485 0x12c0008aed0ec2 0x4400180050012 0x1e411b80628007))))) (q (q (w 0xc0d48055152a 0x7407340058002 0x14001800100aa 0x251450680128017) (w 0x1402380070036 0x2400f800f0002 0x11c12a80030016 0x11c5db8c9b0006)) (q (w 0xc00080550006 0x2001c3b70003 0x13c3e64005876a 0xc00286250c5a) (w 0x441582430002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h48 h55 h61 h64 h79 h92 h95 h109 h112 h115 h120 h123 h125 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576071 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4065,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z974 18),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z298 u66 66),Z4148,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1176 u95 95),Z2044,Z3488⟩,⟨Z518,Z1350,Z2247,(R Z3919 u79 79)⟩,⟨Z778,(R u63 Z1563 63),Z2608,Z3987⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4082,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R Z1900 u109 109),(R u63 Z3024 63)⟩,⟨⟨Z345,(R (R Z4164 u120 120) u126 126),Z345,Z345⟩,Z1210,(R Z2115 u109 109),Z3633⟩,⟨Z593,Z1407,(R u48 Z2330 48),Z3937⟩,⟨(R u48 Z797 48),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2696 u115 115) u120 120),Z4014⟩⟩,⟨⟨⟨Z175,(R Z4104 u109 109),Z175,Z175⟩,Z1074,(R u98 Z1942 98),(R (R Z3092 u64 64) u188 188)⟩,⟨Z398,Z1259,(R u98 Z2161 98),Z3799⟩,⟨Z631,Z1490,(R u63 (R u48 Z2388 48) 63),Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1730 98),Z2755,Z4031⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2006,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),(R Z2217 u123 123),Z3902⟩,⟨Z703,Z1514,Z2499,(R Z3970 u79 79)⟩,⟨Z917,Z1777,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4069 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R u98 Z1841 98),Z2977⟩,⟨⟨Z310,(R Z4152 u126 126),Z310,Z310⟩,(R Z1181 u95 95),(R (R Z2063 u112 112) u120 120),Z3495⟩,⟨Z547,(R Z1367 u155 155),Z2258,Z3923⟩,⟨Z783,(R u63 Z1571 63),(R (R Z2619 u55 55) u179 179),Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4091 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1052,(R u34 Z1906 34),(R u63 Z3031 63)⟩,⟨(R Z351 u79 79),Z1216,(R u34 Z2128 34),Z3641⟩,⟨Z604,Z1414,Z2337,Z3941⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4018⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,(R u18 Z1082 18),(R u98 Z1950 98),Z3111⟩,⟨Z402,Z1267,Z2178,Z3848⟩,⟨Z650,(R (R Z1497 u95 95) u125 125),(R u63 Z2396 63),Z3958⟩,⟨(R u18 Z898 18),(R u98 Z1736 98),Z2768,Z4035⟩⟩,⟨⟨⟨Z244,(R (R Z4127 u109 109) u115 115),Z244,Z244⟩,Z1132,Z2010,(R u127 Z3260 127)⟩,⟨Z455,(R u18 Z1303 18),(R Z2222 u123 123),Z3906⟩,⟨Z714,Z1528,Z2539,(R (R Z3975 u79 79) u115 115)⟩,⟨Z941,(R Z1798 u115 115),Z2912,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),Z1866,Z2994⟩,⟨⟨Z318,(R Z4156 u115 115),Z318,Z318⟩,Z1187,Z2083,Z3521⟩,⟨(R Z559 u79 79),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2271 u112 112),Z3928⟩,⟨(R u48 Z787 48),Z1609,Z2653,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4096 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1059,(R u34 Z1917 34),Z3071⟩,⟨(R Z378 u136 136),(R Z1231 u120 120),(R u98 Z2145 98),Z3670⟩,⟨(R Z615 u92 92),(R Z1468 u157 157),(R u48 Z2343 48),Z3945⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 (R u65 Z1689 65) 98),Z2739,Z4022⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4113 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),(R (R Z1982 u55 55) u167 167),(R (R Z3121 u92 92) u123 123)⟩,⟨Z406,Z1274,Z2197,Z3868⟩,⟨(R (R Z668 u79 79) u109 109),Z1502,(R (R (R Z2430 u79 79) u109 109) u112 112),(R Z3962 u79 79)⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),(R (R Z2800 u120 120) u126 126),Z4039⟩⟩,⟨⟨⟨Z275,(R Z4131 u109 109),Z275,Z275⟩,(R (R Z1155 u55 55) u151 151),(R u48 Z2019 48),Z3325⟩,⟨Z486,(R u82 Z1322 82),(R u48 Z2229 48),Z3911⟩,⟨Z719,Z1538,(R u34 (R u18 Z2561 18) 34),(R Z3979 u79 79)⟩,⟨Z960,(R u34 Z1811 34),(R (R Z2935 u61 61) u185 185),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4078 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1025,Z1882,(R Z3016 u126 126)⟩,⟨⟨Z332,Z4160,Z332,Z332⟩,Z1192,Z2100,Z3585⟩,⟨Z585,Z1400,(R (R Z2299 u61 61) u173 173),Z3933⟩,⟨(R u48 Z793 48),(R (R Z1630 u64 64) u160 160),Z2671,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4100,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1069,(R u98 Z1932 98),Z3080⟩,⟨Z387,Z1235,(R u98 Z2154 98),Z3729⟩,⟨Z621,(R (R Z1473 u61 61) u157 157),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1721 34),(R Z2750 u125 125),Z4027⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4118 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),Z1996,Z3197⟩,⟨(R u65 Z437 65),Z1285,Z2205,Z3898⟩,⟨(R Z695 u142 142),Z1509,(R (R (R u48 Z2458 48) u64 64) u176 176),(R Z3966 u79 79)⟩,⟨(R u82 Z910 82),Z1752,(R u127 Z2847 127),(R Z4044 u115 115)⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,Z1161,(R u48 Z2028 48),Z3355⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),(R u48 Z2236 48),Z3915⟩,⟨Z723,(R Z1552 u126 126),(R u98 (R u82 Z2587 82) 98),Z3983⟩,⟨(R Z969 u115 115),(R u98 Z1827 98),Z2948,(R Z4061 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4066,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z981 18),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z300,Z4149,Z300,Z300⟩,(R Z1177 u95 95),(R (R Z2058 u112 112) u120 120),Z3489⟩,⟨Z541,(R Z1363 u155 155),Z2252,Z3920⟩,⟨Z780,(R u63 Z1566 63),Z2609,Z3988⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4083 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1046,(R Z1903 u109 109),(R u63 Z3025 63)⟩,⟨⟨(R Z347 u79 79),Z4165,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1211,Z2117,Z3635⟩,⟨Z595,Z1411,(R u48 Z2331 48),Z3938⟩,⟨Z814,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2700,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,Z1075,(R u98 Z1943 98),(R (R Z3093 u64 64) u188 188)⟩,⟨Z399,Z1262,(R u98 Z2163 98),Z3800⟩,⟨Z632,(R Z1494 u95 95),(R u63 (R u48 Z2390 48) 63),(R Z3955 u115 115)⟩,⟨(R u18 Z890 18),(R u98 Z1731 98),Z2756,Z4032⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4123 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z2007,(R u63 Z3243 63)⟩,⟨(R u65 Z449 65),(R u18 Z1296 18),(R Z2219 u123 123),Z3903⟩,⟨Z707,Z1515,Z2513,(R (R Z3971 u79 79) u109 109)⟩,⟨Z924,Z1790,(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),Z1850,Z2978⟩,⟨⟨Z314,(R Z4153 u115 115),Z314,Z314⟩,Z1182,Z2064,Z3496⟩,⟨Z548,Z1381,Z2259,Z3924⟩,⟨(R u48 Z784 48),(R u63 Z1572 63),(R (R Z2620 u55 55) u179 179),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4092 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1053,(R u34 Z1910 34),(R u63 Z3035 63)⟩,⟨(R Z352 u79 79),Z1222,(R u34 Z2131 34),Z3642⟩,⟨(R Z612 u92 92),Z1415,Z2339,Z3942⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),Z2727,Z4019⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4110 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1093 18),Z1955,(R (R Z3118 u123 123) u128 128)⟩,⟨Z403,Z1268,(R Z2193 u171 171),Z3849⟩,⟨Z652,(R (R Z1499 u95 95) u125 125),(R u63 Z2398 63),Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2776,Z4036⟩⟩,⟨⟨⟨Z247,(R Z4128 u109 109),Z247,Z247⟩,(R (R Z1151 u55 55) u151 151),Z2011,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z459,(R u18 Z1305 18),Z2223,Z3907⟩,⟨Z716,Z1529,Z2541,(R Z3976 u79 79)⟩,⟨Z948,Z1799,Z2922,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4075 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1012 82),Z1875,Z2995⟩,⟨⟨Z320,(R (R Z4157 u115 115) u126 126),Z320,Z320⟩,Z1189,Z2088,Z3553⟩,⟨(R Z560 u79 79),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2275 u112 112),Z3929⟩,⟨Z789,Z1618,Z2654,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,(R u34 Z1918 34),Z3073⟩,⟨Z382,(R Z1232 u120 120),(R u98 Z2148 98),Z3690⟩,⟨(R Z616 u92 92),(R (R Z1469 u61 61) u157 157),(R u48 Z2344 48),Z3946⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1692 65) 98),Z2742,Z4023⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4114 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R (R Z1983 u55 55) u167 167),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z426 1),Z1277,Z2198,Z3895⟩,⟨(R (R Z670 u79 79) u109 109),Z1503,(R u48 Z2446 48),(R Z3963 u79 79)⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2801 u120 120) u126 126),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z276,(R (R Z4132 u109 109) u126 126),Z276,Z276⟩,Z1156,(R u48 Z2020 48),Z3327⟩,⟨Z489,(R u82 Z1323 82),(R u48 Z2230 48),(R Z3912 u115 115)⟩,⟨Z720,Z1540,(R u98 (R u82 Z2577 82) 98),(R (R Z3980 u79 79) u126 126)⟩,⟨(R Z965 u115 115),(R u34 Z1813 34),(R (R Z2938 u61 61) u185 185),Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,Z4079,Z88,Z88⟩,Z1027,Z1888,(R Z3017 u126 126)⟩,⟨⟨Z333,(R Z4161 u126 126),Z333,Z333⟩,Z1197,Z2106,Z3586⟩,⟨(R Z587 u140 140),Z1401,(R (R Z2300 u61 61) u173 173),(R Z3934 u115 115)⟩,⟨Z794,(R (R Z1631 u64 64) u160 160),Z2693,Z4011⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4101 u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1070,(R u98 Z1936 98),Z3081⟩,⟨Z389,Z1236,(R u98 Z2157 98),Z3756⟩,⟨Z622,Z1478,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1724 34),(R Z2751 u125 125),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4119,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),Z1999,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1286,Z2207,Z3899⟩,⟨Z698,Z1510,(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3967 u79 79)⟩,⟨(R u82 Z912 82),Z1763,(R u127 Z2852 127),Z4045⟩⟩,⟨⟨⟨Z288,(R Z4145 u120 120),Z288,Z288⟩,Z1162,(R u48 Z2031 48),Z3357⟩,⟨(R Z510 u66 66),(R Z1337 u92 92),(R u48 Z2240 48),Z3916⟩,⟨Z735,(R u63 Z1557 63),Z2596,Z3984⟩,⟨Z970,(R u98 Z1828 98),Z2958,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4067,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z984 18),(R u98 Z1839 98),Z2965⟩,⟨⟨Z308,Z4150,Z308,Z308⟩,(R Z1179 u95 95),(R (R Z2061 u112 112) u120 120),Z3491⟩,⟨Z542,(R Z1364 u155 155),Z2253,Z3921⟩,⟨(R u48 Z781 48),(R u63 Z1568 63),(R (R Z2615 u55 55) u179 179),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4084 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1048,(R Z1904 u109 109),(R u63 Z3029 63)⟩,⟨⟨(R Z348 u79 79),(R Z4166 u126 126),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1213,(R u34 Z2119 34),Z3637⟩,⟨Z596,Z1412,(R u48 Z2332 48),(R Z3939 u126 126)⟩,⟨Z815,(R (R Z1656 u95 95) u128 128),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,Z1076,(R u98 Z1944 98),(R (R Z3094 u64 64) u188 188)⟩,⟨Z400,Z1264,Z2170,Z3813⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2392 48) 63),Z3956⟩,⟨(R u18 Z893 18),(R u98 Z1732 98),Z2757,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4125 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,Z2008,(R u63 Z3246 63)⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),(R Z2220 u123 123),Z3904⟩,⟨Z711,Z1516,(R Z2537 u115 115),(R Z3973 u79 79)⟩,⟨Z935,(R Z1795 u115 115),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4072,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1000 82),Z1852,Z2989⟩,⟨⟨Z315,(R (R Z4154 u115 115) u120 120),Z315,Z315⟩,Z1184,Z2071,Z3498⟩,⟨Z554,(R (R Z1388 u92 92) u95 95),Z2265,Z3925⟩,⟨Z785,(R u63 Z1573 63),Z2647,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,(R u34 Z1911 34),(R u63 Z3036 63)⟩,⟨Z353,Z1225,(R u34 Z2134 34),Z3661⟩,⟨Z613,Z1418,(R u48 Z2341 48),Z3943⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1668 1) 34),Z2729,Z4020⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4111,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z1958,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z404,Z1271,(R Z2195 u171 171),Z3854⟩,⟨(R (R Z666 u79 79) u109 109),Z1500,(R u63 Z2402 63),(R Z3960 u126 126)⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2778,Z4037⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4129 u109 109) u120 120),(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1153 u55 55) u151 151),(R u48 Z2013 48),Z3317⟩,⟨Z462,(R u18 Z1306 18),(R u48 Z2224 48),(R Z3908 u109 109)⟩,⟨Z717,Z1532,(R u34 (R u18 Z2557 18) 34),(R (R Z3977 u79 79) u120 120)⟩,⟨Z949,(R u34 Z1801 34),Z2928,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1021 u92 92),Z1877,Z3007⟩,⟨⟨Z329,(R Z4158 u120 120),Z329,Z329⟩,Z1190,Z2093,Z3561⟩,⟨(R Z564 u79 79),(R (R Z1393 u95 95) u123 123),Z2283,(R Z3930 u109 109)⟩,⟨(R u48 Z790 48),Z1623,Z2664,Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1064,(R u34 Z1922 34),Z3074⟩,⟨Z384,(R Z1233 u120 120),(R u98 Z2151 98),Z3697⟩,⟨(R Z617 u92 92),(R (R Z1470 u61 61) u157 157),(R u48 Z2345 48),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1694 65) 98),(R Z2747 u125 125),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1108 82),(R (R Z1984 u55 55) u167 167),Z3194⟩,⟨(R Z429 u137 137),Z1280,Z2200,Z3896⟩,⟨Z671,Z1504,(R u48 Z2450 48),(R Z3964 u79 79)⟩,⟨(R u82 Z907 82),Z1746,(R (R Z2805 u120 120) u126 126),Z4042⟩⟩,⟨⟨⟨Z281,(R Z4141 u115 115),Z281,Z281⟩,Z1158,Z2021,Z3328⟩,⟨Z497,(R u82 Z1331 82),Z2233,Z3913⟩,⟨Z721,(R Z1548 u126 126),(R u98 (R u82 Z2583 82) 98),Z3981⟩,⟨(R Z966 u115 115),(R u34 Z1814 34),Z2946,(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,Z1894,(R u63 Z3019 63)⟩,⟨⟨Z336,(R Z4162 u120 120),Z336,Z336⟩,Z1200,(R Z2111 u109 109),Z3613⟩,⟨(R Z588 u140 140),Z1404,(R (R Z2302 u61 61) u173 173),Z3935⟩,⟨(R u48 Z795 48),Z1646,(R (R Z2694 u115 115) u120 120),Z4012⟩⟩,⟨⟨⟨Z172,(R Z4102 u126 126),Z172,Z172⟩,Z1071,(R u98 Z1937 98),Z3087⟩,⟨Z391,Z1245,(R u98 Z2158 98),Z3773⟩,⟨Z628,Z1479,Z2382,(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1726 34),(R Z2752 u125 125),Z4029⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4120 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2003,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1287,Z2209,Z3900⟩,⟨Z700,Z1512,(R (R (R u48 Z2460 48) u64 64) u176 176),(R Z3968 u79 79)⟩,⟨(R u82 Z914 82),Z1765,(R (R Z2855 u115 115) u120 120),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z4146 u120 120),Z293,Z293⟩,Z1167,Z2034,Z3375⟩,⟨Z512,Z1341,(R u48 Z2241 48),(R Z3917 u126 126)⟩,⟨Z736,(R u63 Z1560 63),Z2602,Z3985⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4068,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),(R u98 Z1840 98),Z2966⟩,⟨⟨Z309,(R Z4151 u126 126),Z309,Z309⟩,(R Z1180 u95 95),(R (R Z2062 u112 112) u120 120),Z3493⟩,⟨Z546,(R Z1366 u155 155),Z2257,Z3922⟩,⟨Z782,(R u63 Z1569 63),(R (R Z2616 u55 55) u179 179),Z3994⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1051,Z1905,(R u63 Z3030 63)⟩,⟨⟨(R Z350 u79 79),(R Z4167 u126 126),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1214,(R u34 Z2125 34),Z3639⟩,⟨Z598,Z1413,(R u48 Z2333 48),(R Z3940 u79 79)⟩,⟨Z817,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4017⟩⟩,⟨⟨⟨Z186,(R Z4108 u115 115),Z186,Z186⟩,(R u18 Z1081 18),(R u98 Z1948 98),(R (R Z3096 u64 64) u188 188)⟩,⟨Z401,Z1265,Z2173,Z3823⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R u63 Z2394 63),(R Z3957 u120 120)⟩,⟨(R u18 Z896 18),(R u98 Z1735 98),Z2767,Z4034⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4126 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,Z2009,(R (R (R u63 (R (R Z3247 u55 55) u61 61) 63) u64 64) u191 191)⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),(R Z2221 u123 123),Z3905⟩,⟨Z713,Z1527,(R Z2538 u115 115),(R Z3974 u79 79)⟩,⟨Z936,(R Z1796 u115 115),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4073 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),Z1854,Z2990⟩,⟨⟨Z317,(R Z4155 u115 115),Z317,Z317⟩,Z1186,Z2076,Z3517⟩,⟨Z558,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2269,Z3927⟩,⟨(R u48 Z786 48),Z1606,Z2652,Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4095 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1058,(R u34 Z1916 34),(R u63 Z3037 63)⟩,⟨(R Z377 u136 136),(R Z1230 u120 120),(R u34 Z2137 34),Z3665⟩,⟨(R Z614 u92 92),Z1447,(R u48 Z2342 48),Z3944⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1669 1) 34),Z2730,Z4021⟩⟩,⟨⟨⟨Z194,Z4112,Z194,Z194⟩,(R u18 Z1095 18),(R (R Z1979 u55 55) u167 167),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z405,Z1273,(R Z2196 u171 171),Z3866⟩,⟨(R (R Z667 u79 79) u109 109),Z1501,(R u127 Z2425 127),(R Z3961 u79 79)⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2789,Z4038⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4130 u109 109),(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1154 u55 55) u151 151),(R u48 Z2016 48),Z3318⟩,⟨Z463,(R u82 Z1319 82),(R u48 Z2228 48),Z3910⟩,⟨Z718,Z1534,(R u34 (R u18 Z2560 18) 34),(R Z3978 u79 79)⟩,⟨Z951,(R u34 Z1810 34),(R (R Z2934 u61 61) u185 185),(R Z4055 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,Z1881,(R Z3012 u126 126)⟩,⟨⟨Z330,Z4159,Z330,Z330⟩,Z1191,Z2094,Z3582⟩,⟨Z565,Z1395,(R (R Z2297 u61 61) u173 173),Z3932⟩,⟨(R u48 Z792 48),(R (R Z1629 u64 64) u160 160),Z2665,(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,Z1065,(R u34 Z1923 34),Z3075⟩,⟨Z385,(R Z1234 u120 120),(R u98 Z2152 98),Z3726⟩,⟨Z618,(R (R Z1471 u61 61) u157 157),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3948⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1695 65) 98),(R Z2748 u125 125),Z4026⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4117,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z1990,Z3196⟩,⟨(R u65 Z434 65),Z1282,Z2203,(R Z3897 u79 79)⟩,⟨(R Z694 u142 142),Z1507,(R (R (R u48 Z2456 48) u64 64) u176 176),(R Z3965 u79 79)⟩,⟨(R u82 Z909 82),Z1751,(R u127 Z2846 127),Z4043⟩⟩,⟨⟨⟨Z282,(R Z4142 u115 115),Z282,Z282⟩,Z1159,(R u48 Z2025 48),Z3353⟩,⟨Z498,(R u82 Z1332 82),(R u48 Z2235 48),(R Z3914 u120 120)⟩,⟨Z722,(R Z1551 u126 126),(R u98 (R u82 Z2586 82) 98),Z3982⟩,⟨(R Z967 u115 115),(R u98 Z1826 98),Z2947,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4081,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,(R Z1899 u109 109),(R u63 Z3023 63)⟩,⟨⟨Z342,(R Z4163 u120 120),Z342,Z342⟩,Z1202,(R Z2112 u109 109),Z3632⟩,⟨Z592,Z1406,Z2329,(R Z3936 u120 120)⟩,⟨(R u48 Z796 48),(R (R Z1653 u92 92) u95 95),(R (R Z2695 u115 115) u120 120),Z4013⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,Z1072,(R u98 Z1938 98),Z3091⟩,⟨Z395,Z1248,(R u98 Z2160 98),Z3794⟩,⟨Z630,Z1481,(R u63 (R u48 Z2385 48) 63),Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2753,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2005,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z446 65),Z1288,Z2211,Z3901⟩,⟨Z701,Z1513,Z2488,(R Z3969 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1770,Z2878,Z4047⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4147,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1168,Z2041,Z3378⟩,⟨Z513,Z1345,(R u48 Z2242 48),Z3918⟩,⟨Z777,(R u63 Z1562 63),Z2603,Z3986⟩,⟨(R u18 Z973 18),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),(R Z4064 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
