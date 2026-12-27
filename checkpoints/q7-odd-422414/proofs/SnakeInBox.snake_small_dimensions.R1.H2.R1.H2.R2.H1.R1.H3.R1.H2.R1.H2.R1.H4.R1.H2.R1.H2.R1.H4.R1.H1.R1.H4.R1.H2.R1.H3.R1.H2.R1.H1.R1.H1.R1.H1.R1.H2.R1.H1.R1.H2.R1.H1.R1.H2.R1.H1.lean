import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133602945163411) (lf 53332555816989) (lf 123154966773776)) (node (lf 3422740499) (lf 1414163272303001626) (lf 1630362445917470794) (lf 133056342933606)) (node (lf 1228942) (lf 14027399305) (lf 1121530463204868280) (lf 1228942)) (node (lf 129205167022219) (lf 1744981) (lf 3162443) (lf 129205167022219))) (node (node (lf 13355901063) (lf 12685058197) (lf 778331) (lf 105564793733166)) (node (lf 116560313360530) (lf 106115557187765) (lf 15705358510) (lf 116560313360530)) (node (lf 12081004712) (lf 1679437) (lf 3350935) (lf 12081004712)) (node (lf 8707709976289488486540) (lf 12617996333166656897094) (lf 3473755) (lf 8707709976289488486540))) (node (node (lf 11476787339) (lf 828762948696850582) (lf 194621209362531) (lf 105565599039546)) (node (lf 1269787) (lf 11806492703664571351088) (lf 134706483716307) (lf 1269787)) (node (lf 819750800968704134) (lf 1504253957957566534) (lf 3326247) (lf 819750800968704134)) (node (lf 3288719405) (lf 66526963769431) (lf 3285391) (lf 3288719405))) (node (node (lf 96216999387271) (lf 106115288719541) (lf 127008828350631) (lf 119861129461846)) (node (lf 120409073868947) (lf 5839069255) (lf 134706416484532) (lf 120409073868947)) (node (lf 15637749897) (lf 63227757764691) (lf 3522871) (lf 15637749897)) (node (lf 797232803100295312) (lf 1117015867454554312) (lf 3187075) (lf 797232803100295312)))) (node (node (node (lf 9799024774) (lf 1089973376486105234) (lf 123709890977949) (lf 1179664)) (node (lf 10134659219) (lf 103916399583387) (lf 15772442827) (lf 1917034)) (node (lf 6509830173) (lf 1663051) (lf 25636634718) (lf 6509830173)) (node (lf 1417261) (lf 6241853525) (lf 3457359) (lf 1417261))) (node (node (lf 4899086345) (lf 1499191) (lf 106390194929471084095537184) (lf 126455514972206)) (node (lf 47832446984199) (lf 103916399599773) (lf 1657395038865129552) (lf 47832446984199)) (node (lf 56628540203047) (lf 7315628109) (lf 3547567) (lf 56628540203047)) (node (lf 1360113478899417102) (lf 119311441748167) (lf 3440993) (lf 1360113478899417102))) (node (node (lf 13624500363) (lf 100617260679318) (lf 16242229475) (lf 126456320278586)) (node (lf 10404224881745549475850) (lf 106115557171377) (lf 134156727894226) (lf 10404224881745549475850)) (node (lf 1384489) (lf 1712209) (lf 3408175) (lf 1384489)) (node (lf 3288719377) (lf 8120901717) (lf 3482023) (lf 3288719377))) (node (node (lf 783705509597364358) (lf 136901614297257) (lf 8121032807) (lf 136353804124246)) (node (lf 51131384602653) (lf 127008023060679) (lf 66528306077753) (lf 51131384602653)) (node (lf 58827026571307) (lf 12470404365078758055954) (lf 3522875) (lf 58827026571307)) (node (lf 32439284441139) (lf 12765570287955624935450) (lf 3408255) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 1008927827197329564) (lf 117658213859356)) (node (lf 12013723795) (lf 103366643826842) (lf 1062978719843958954) (lf 12013723795)) (node (lf 6509830161) (lf 6107521035) (lf 1056865) (lf 6509830161)) (node (lf 12684992683) (lf 16443416787) (lf 3359063) (lf 12684992683))) (node (node (lf 2885804043) (lf 1396146674501828646) (lf 123709823844560) (lf 105565330604086)) (node (lf 12282159239) (lf 864795044787683484) (lf 1657395038596497456) (lf 12282159239)) (node (lf 100617059377319) (lf 14832771277) (lf 3408153) (lf 100617059377319)) (node (lf 97318524510351) (lf 972895731106496662) (lf 3342691) (lf 97318524510351))) (node (node (lf 918828892453707914) (lf 35737953558569) (lf 1612345848116297798) (lf 117660629778496)) (node (lf 14698127515) (lf 12953551024) (lf 1099011914909499570) (lf 14698127515)) (node (lf 12416524455) (lf 6510223433) (lf 3522863) (lf 12416524455)) (node (lf 106114751783085) (lf 136903762043093) (lf 3424627) (lf 106114751783085))) (node (node (lf 792713258540826760) (lf 1116998273120780468) (lf 13282196222757367775272) (lf 128657491050586)) (node (lf 990895282651873428) (lf 126457260597382) (lf 13872528070710125068344) (lf 990895282651873428)) (node (lf 58827831861259) (lf 133605361361107) (lf 3473729) (lf 58827831861259)) (node (lf 63225878470707) (lf 120410684874907) (lf 3539327) (lf 63225878470707)))) (node (node (node (lf 10134610055) (lf 12685058227) (lf 6510338139) (lf 128653330300956)) (node (lf 14161436819) (lf 35738222026805) (lf 15906472108) (lf 14161436819)) (node (lf 160532187676712) (lf 120410282221707) (lf 3187075) (lf 160532187676712)) (node (lf 15906250925) (lf 16443482325) (lf 3490135) (lf 15906250925))) (node (node (lf 10403029131) (lf 101717107957927) (lf 123709823844560) (lf 126456051843126)) (node (lf 963870385950048390) (lf 1581121) (lf 1666395641519816786) (lf 963870385950048390)) (node (lf 127004935774343) (lf 14832738445) (lf 3309861) (lf 127004935774343)) (node (lf 11745452175) (lf 1777753) (lf 3342697) (lf 11745452175))) (node (node (lf 3154239499) (lf 4362543157) (lf 128108608643271) (lf 128655746220096)) (node (lf 14698111123) (lf 1745097) (lf 1675405039931916340) (lf 14698111123)) (node (lf 11879653513) (lf 123159329734856) (lf 3408183) (lf 11879653513)) (node (lf 106114751783057) (lf 136904298930389) (lf 3375481) (lf 106114751783057))) (node (node (lf 936845489248256136) (lf 1531963) (lf 136355079848104) (lf 128657893703776)) (node (lf 10335993998) (lf 14564270279) (lf 136904835801273) (lf 10335993998)) (node (lf 129205167038635) (lf 133605361344659) (lf 3178821) (lf 129205167038635)) (node (lf 133602945179827) (lf 120960977551514) (lf 102264245534736) (lf 133602945179827))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 51133398229021) (lf 126453501706256)) (node (lf 5570224147) (lf 1414163272302936090) (lf 1630362445917470762) (lf 136354877866086)) (node (lf 10335993998) (lf 15638143177) (lf 136904768684216) (lf 10335993998)) (node (lf 837765199746654346) (lf 5973385299) (lf 3359055) (lf 837765199746654346))) (node (node (lf 13356032135) (lf 16443220149) (lf 778327) (lf 117659421818926)) (node (lf 1237015) (lf 106115557187757) (lf 7315726385) (lf 1237015)) (node (lf 1368103) (lf 5436448843) (lf 3449251) (lf 1368103)) (node (lf 1433647) (lf 12617996333166656897046) (lf 3490139) (lf 1433647))) (node (node (lf 13624270987) (lf 101167352135846) (lf 194621209395299) (lf 117660227125306)) (node (lf 50031738724379) (lf 11806492703664571351072) (lf 134706483716275) (lf 50031738724379)) (node (lf 1035927981531660455) (lf 1504253957957566478) (lf 3162411) (lf 1035927981531660455)) (node (lf 3288719401) (lf 6510288983) (lf 3375473) (lf 3288719401))) (node (node (lf 11745239183) (lf 136901614297269) (lf 15503777959) (lf 123159664394326)) (node (lf 120409073868939) (lf 6912925767) (lf 136355885252788) (lf 120409073868939)) (node (lf 8560118009301034123400) (lf 47834460741651) (lf 3359035) (lf 8560118009301034123400)) (node (lf 864788446912544912) (lf 1794139) (lf 3416479) (lf 864788446912544912)))) (node (node (node (lf 1105927) (lf 1089973376620322962) (lf 123709890928797) (lf 100066027552796)) (node (lf 10403094675) (lf 102816351084699) (lf 15772442795) (lf 1982578)) (node (lf 35736342732817) (lf 6107537483) (lf 1056889) (lf 35736342732817)) (node (lf 4094009387) (lf 7852466261) (lf 3490127) (lf 4094009387))) (node (node (lf 92918464454791) (lf 31339772796967) (lf 106390194929471084095471648) (lf 133052584837166)) (node (lf 12282159251) (lf 106115557138589) (lf 1657395038865129520) (lf 12282159251)) (node (lf 56628540137479) (lf 14027432139) (lf 3383707) (lf 56628540137479)) (node (lf 1360113478899384334) (lf 119311441748119) (lf 3490145) (lf 1360113478899384334))) (node (node (lf 95117487743115) (lf 1515577) (lf 16242262243) (lf 128655343566906)) (node (lf 10537361555) (lf 106115490054320) (lf 134156727894194) (lf 10537361555)) (node (lf 3825541159) (lf 794705) (lf 3440943) (lf 3825541159)) (node (lf 4362477613) (lf 8120967257) (lf 3539313) (lf 4362477613))) (node (node (lf 82209907429036952849072136) (lf 136902151184565) (lf 7047274569) (lf 1753174)) (node (lf 121508719730843) (lf 118210990497927) (lf 66527500640313) (lf 121508719730843)) (node (lf 32438747488267) (lf 120410953392339) (lf 3350935) (lf 32438747488267)) (node (lf 63225610018867) (lf 12765570287405265141786) (lf 3441023) (lf 63225610018867)))) (node (node (node (lf 9597689991) (lf 4094107701) (lf 1008927827197264028) (lf 119857237147676)) (node (lf 14161207443) (lf 103366643761306) (lf 1941613) (lf 14161207443)) (node (lf 6510092321) (lf 7181262859) (lf 1056833) (lf 6510092321)) (node (lf 11611234445) (lf 14832836821) (lf 3408215) (lf 11611234445))) (node (node (lf 5033287691) (lf 1396146674501828630) (lf 15101296856) (lf 117659958689846)) (node (lf 14429642887) (lf 864795044787617948) (lf 1990771) (lf 14429642887)) (node (lf 96218610196615) (lf 15906513101) (lf 3490073) (lf 96218610196615)) (node (lf 11879702695) (lf 118761685926038) (lf 3424615) (lf 11879702695))) (node (node (lf 1171471) (lf 4362543159) (lf 1612345848116297766) (lf 119859653066816)) (node (lf 102814874558611) (lf 12953518256) (lf 133605831098546) (lf 102814874558611)) (node (lf 11342766217) (lf 6510223377) (lf 3162419) (lf 11342766217)) (node (lf 97318524526737) (lf 123709622509769) (lf 3277173) (lf 97318524526737))) (node (node (lf 936828446616682632) (lf 1116994424628740264) (lf 136904835915977) (lf 136354072559706)) (node (lf 990895282651873420) (lf 1646665) (lf 13872528070709319761976) (lf 990895282651873420)) (node (lf 10994736881380184383498) (lf 133605361377491) (lf 3506497) (lf 10994736881380184383498)) (node (lf 11289920813158069854226) (lf 120960977617098) (lf 85771570872336) (lf 11289920813158069854226)))) (node (node (node (lf 11208351879) (lf 16443154611) (lf 6510338135) (lf 136349911810076)) (node (lf 1946329107) (lf 35738222026797) (lf 1925351) (lf 1946329107)) (node (lf 1417385) (lf 129207314768011) (lf 3227907) (lf 1417385)) (node (lf 12684992653) (lf 14832803989) (lf 3539287) (lf 12684992653))) (node (node (lf 11476770955) (lf 101717107957911) (lf 1859683) (lf 128655075131446)) (node (lf 3825475607) (lf 35738222010417) (lf 1666395641519816754) (lf 3825475607)) (node (lf 100617059360903) (lf 15906480269) (lf 3326245) (lf 100617059360903)) (node (lf 11745419407) (lf 53332287348821) (lf 3391851) (lf 11745419407))) (node (node (lf 3154239495) (lf 8120639541) (lf 15638257831) (lf 133053792796736)) (node (lf 12550627467) (lf 1745101) (lf 136905641320661) (lf 12550627467)) (node (lf 15637815465) (lf 114912656949392) (lf 3424567) (lf 15637815465)) (node (lf 106114751766673) (lf 136904298930377) (lf 3424633) (lf 106114751766673))) (node (node (lf 936845489248239752) (lf 33539064487979) (lf 1925227) (lf 136354475212896)) (node (lf 10335993998) (lf 15638012103) (lf 136905574121688) (lf 10335993998)) (node (lf 129204227498123) (lf 981902380739747986) (lf 3260741) (lf 129204227498123)) (node (lf 133603213615283) (lf 120410617757850) (lf 105562780467216) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 837769598330101906) (lf 123709890978005) (lf 128652524994576)) (node (lf 3422773267) (lf 1414162721943142426) (lf 1630362445917274154) (lf 1884262)) (node (lf 2214830097) (lf 14564270217) (lf 1121530463204868280) (lf 2214830097)) (node (lf 1053937981860438154) (lf 6241820755) (lf 3408207) (lf 1053937981860438154))) (node (node (lf 7305658333200028598407) (lf 16443154581) (lf 1843297) (lf 119858445107246)) (node (lf 5838921751) (lf 106115557187741) (lf 8657936465) (lf 5838921751)) (node (lf 30239724216359) (lf 6241755211) (lf 3482023) (lf 30239724216359)) (node (lf 25841409253391) (lf 12617996333166656798742) (lf 3318163) (lf 25841409253391))) (node (node (lf 11476885643) (lf 101167352135830) (lf 133606435250403) (lf 119859250413626)) (node (lf 50031738707987) (lf 11806492703664571285536) (lf 134706483585203) (lf 50031738707987)) (node (lf 1035923583082487942) (lf 1504253957957533710) (lf 3309867) (lf 1035923583082487942)) (node (lf 35737416622097) (lf 5973401673) (lf 3441009) (lf 35737416622097))) (node (node (lf 11745222795) (lf 106115288719529) (lf 1044962122311188646) (lf 126458199326806)) (node (lf 8043618171440365453450) (lf 5839052807) (lf 2039929) (lf 8043618171440365453450)) (node (lf 1400875) (lf 63228026216531) (lf 3391803) (lf 1400875)) (node (lf 864788446912512144) (lf 12765570287955625001034) (lf 3359103) (lf 864788446912512144)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 123709890863261) (lf 102265050841116)) (node (lf 12013707411) (lf 846779546229620890) (lf 15772246187) (lf 2031736)) (node (lf 53330676293661) (lf 7181279307) (lf 8658034785) (lf 53330676293661)) (node (lf 7315365933) (lf 14564368595) (lf 3539279) (lf 7315365933))) (node (node (lf 109962438189190) (lf 31339772796951) (lf 106390194929471083827036192) (lf 1425454)) (node (lf 14429642899) (lf 106115557073053) (lf 1657384043480219696) (lf 14429642899)) (node (lf 10846928735012546469894) (lf 14832738507) (lf 3375377) (lf 10846928735012546469894)) (node (lf 1360112928808026126) (lf 119311441649815) (lf 3514795) (lf 1360112928808026126))) (node (node (lf 112710479093899) (lf 35737953558581) (lf 1892455) (lf 136351925076026)) (node (lf 10537361547) (lf 106115490054320) (lf 134156727763122) (lf 10537361547)) (node (lf 7046897705) (lf 6510223377) (lf 3457327) (lf 7046897705)) (node (lf 4362477609) (lf 8120901705) (lf 3359091) (lf 4362477609))) (node (node (lf 114908697059469) (lf 136902151184553) (lf 7047274537) (lf 123159932829786)) (node (lf 846763051944411276) (lf 127008023044231) (lf 13872528070710125199448) (lf 846763051944411276)) (node (lf 58827831894059) (lf 133605092925651) (lf 3375425) (lf 58827831894059)) (node (lf 63225878454323) (lf 121510733439179) (lf 3473791) (lf 63225878454323)))) (node (node (node (lf 10134560903) (lf 7852204085) (lf 995415378645057692) (lf 123155772080156)) (node (lf 12013756563) (lf 102816283967642) (lf 7315742797) (lf 12013756563)) (node (lf 53330676293649) (lf 12175328519691929477130) (lf 8657838145) (lf 53330676293649)) (node (lf 12685025453) (lf 16443449557) (lf 3424599) (lf 12685025453))) (node (node (lf 2885902347) (lf 1396146674501730326) (lf 15101296848) (lf 119858981978166)) (node (lf 14429905047) (lf 851282596235411612) (lf 64329148424243) (lf 14429905047)) (node (lf 100616656707719) (lf 14027432077) (lf 3244315) (lf 100616656707719)) (node (lf 11879702671) (lf 118761685827734) (lf 3457383) (lf 11879702671))) (node (node (lf 1140973575) (lf 66524816023607) (lf 1612345848116068390) (lf 123158187999296)) (node (lf 102814874558603) (lf 178126521466952) (lf 2007157) (lf 102814874558603)) (node (lf 15637749927) (lf 123709085556881) (lf 3309875) (lf 15637749927)) (node (lf 106114751783081) (lf 136904298930391) (lf 3342709) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 1116998273120780456) (lf 136904835915945) (lf 1785946)) (node (lf 990895282651824268) (lf 7047159881) (lf 136905641238745) (lf 990895282651824268)) (node (lf 102816082665643) (lf 120410953375891) (lf 3522881) (lf 102816082665643)) (node (lf 102816619602099) (lf 990912328639266970) (lf 95667175669776) (lf 102816619602099)))) (node (node (node (lf 13355835527) (lf 12685090997) (lf 794719) (lf 1277980)) (node (lf 5704491029) (lf 35738222026781) (lf 1925295) (lf 5704491029)) (node (lf 1482921) (lf 119860459298954) (lf 3293443) (lf 1482921)) (node (lf 15906349229) (lf 1761367) (lf 3359067) (lf 15906349229))) (node (node (lf 13624254603) (lf 101717107859607) (lf 63229100089443) (lf 136351656640566)) (node (lf 10330573028833030750228) (lf 35738222010401) (lf 1666395641519685682) (lf 10330573028833030750228)) (node (lf 127005875364007) (lf 5436399631) (lf 3162407) (lf 127005875364007)) (node (lf 792729753094504590) (lf 5973401685) (lf 3457387) (lf 792729753094504590))) (node (node (lf 9731956875) (lf 8120705081) (lf 15504007367) (lf 136352327729216)) (node (lf 14698111115) (lf 14228750536) (lf 136905641320629) (lf 14698111115)) (node (lf 12416524425) (lf 123159329702032) (lf 3473719) (lf 12416524425)) (node (lf 106114751733905) (lf 1008925627905638600) (lf 3449251) (lf 106114751733905))) (node (node (lf 1204243) (lf 32439015923739) (lf 59930565173323) (lf 1835104)) (node (lf 1261718) (lf 14564335817) (lf 136905574121656) (lf 1261718)) (node (lf 102816082649227) (lf 1089988771796639890) (lf 3293509) (lf 102816082649227)) (node (lf 102816619585683) (lf 1810525) (lf 117657408552976) (lf 102816619585683))))) (node (node (node (node (lf 1204363) (lf 1089971177462849682) (lf 123709890977997) (lf 136349106503696)) (node (lf 5570453523) (lf 103916399648923) (lf 1630361895557480490) (lf 136355146301546)) (node (lf 4362346525) (lf 15638012041) (lf 1056863) (lf 4362346525)) (node (lf 1053944578930204810) (lf 7852433491) (lf 3440975) (lf 1053944578930204810))) (node (node (lf 1140924423) (lf 9002857885867424759956) (lf 106390194929471084095537232) (lf 123156980039726)) (node (lf 47832446984211) (lf 103916399665309) (lf 8657936433) (lf 47832446984211)) (node (lf 30239724199943) (lf 6241787981) (lf 3514795) (lf 30239724199943)) (node (lf 1360113478899417126) (lf 12617996332616565440534) (lf 3375457) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 101167352037526) (lf 15705358563) (lf 123157785346106)) (node (lf 50031738707979) (lf 11806492703664302850080) (lf 133605898215603) (lf 50031738707979)) (node (lf 1035927981128999046) (lf 1504253957554880526) (lf 3359023) (lf 1035927981128999046)) (node (lf 4362477615) (lf 8120901719) (lf 3457393) (lf 4362477615))) (node (node (lf 11745222791) (lf 136902151184567) (lf 1908841) (lf 128657222615126)) (node (lf 1286173) (lf 6912794631) (lf 66528306077785) (lf 1286173)) (node (lf 32438747504683) (lf 63227757748243) (lf 3440955) (lf 32438747504683)) (node (lf 1466419) (lf 12765570287955625000986) (lf 3383707) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 3825639475) (lf 1008927827197329612) (lf 105563585773596)) (node (lf 10403111059) (lf 103366643826858) (lf 129207851638955) (lf 10403111059)) (node (lf 4362346513) (lf 7181393995) (lf 8658034753) (lf 4362346513)) (node (lf 11879686315) (lf 14832804051) (lf 3162451) (lf 11879686315))) (node (node (lf 1812062219) (lf 30239992635415) (lf 123709890961617) (lf 102266795671606)) (node (lf 118209782145171) (lf 864795044787683500) (lf 1657395038864932912) (lf 118209782145171)) (node (lf 10847144912192706764806) (lf 13758980237) (lf 3375385) (lf 10847144912192706764806)) (node (lf 97318524510375) (lf 118761685926086) (lf 3162467) (lf 97318524510375))) (node (node (lf 918828891648401546) (lf 3825655861) (lf 57731273252903) (lf 1523770)) (node (lf 12550643867) (lf 12953551032) (lf 1099011914909499570) (lf 12550643867)) (node (lf 11879653543) (lf 663569) (lf 3506479) (lf 11879653543)) (node (lf 4362477585) (lf 123709622509781) (lf 3391859) (lf 4362477585))) (node (node (lf 114910844559503) (lf 864792845495992488) (lf 8121032777) (lf 126458467762266)) (node (lf 990878240020267148) (lf 117661167575174) (lf 13872528070710125199416) (lf 990878240020267148)) (node (lf 58827026554891) (lf 118211795902611) (lf 3440961) (lf 58827026554891)) (node (lf 32439284424723) (lf 121510733439131) (lf 3506559) (lf 32439284424723)))) (node (node (node (lf 11208302727) (lf 12416622771) (lf 1008927826794610844) (lf 126454307012636)) (node (lf 14161240211) (lf 1548349) (lf 7315742765) (lf 14161240211)) (node (lf 434217) (lf 129207314784459) (lf 3162371) (lf 434217)) (node (lf 11879686285) (lf 14564368533) (lf 3473751) (lf 11879686285))) (node (node (lf 9597722763) (lf 1396146124410372118) (lf 15101264080) (lf 123157516910646)) (node (lf 118209782145159) (lf 864795044384964764) (lf 63228563054643) (lf 118209782145159)) (node (lf 127005875314855) (lf 15906611405) (lf 3178789) (lf 127005875314855)) (node (lf 96218744414351) (lf 118211594469526) (lf 3309929) (lf 96218744414351))) (node (node (lf 3154255887) (lf 8120639543) (lf 1612345298024710182) (lf 126456722931776)) (node (lf 12550627475) (lf 1679561) (lf 1675403390463148084) (lf 12550627475)) (node (lf 12416589993) (lf 123709085524113) (lf 3359031) (lf 12416589993)) (node (lf 97318524493969) (lf 136903762043081) (lf 3252619) (lf 97318524493969))) (node (node (lf 936845489248256140) (lf 1116998273120764072) (lf 128108541313192) (lf 126458870415456)) (node (lf 10403111055) (lf 14027399367) (lf 136905641107641) (lf 10403111055)) (node (lf 102815948431499) (lf 133605092909203) (lf 3547567) (lf 102815948431499)) (node (lf 100617462112403) (lf 120960977617050) (lf 100065222246416) (lf 100617462112403)))) (node (node (node (lf 11208417415) (lf 16443187381) (lf 6376087639) (lf 100067235512366)) (node (lf 116558702747794) (lf 33539064438813) (lf 1892527) (lf 116558702747794)) (node (lf 1482925) (lf 128656552321162) (lf 3326211) (lf 1482925)) (node (lf 15906218125) (lf 48934106488855) (lf 3391835) (lf 15906218125))) (node (node (lf 10403045515) (lf 100617327796375) (lf 194620672491619) (lf 1490998)) (node (lf 10330573028833030750216) (lf 35738221944865) (lf 1666395090623021106) (lf 10330573028833030750216)) (node (lf 127005875298439) (lf 5033746447) (lf 3309863) (lf 127005875298439)) (node (lf 1450033) (lf 53332287348809) (lf 3506539) (lf 1450033))) (node (node (lf 9731956871) (lf 8120639529) (lf 15504007335) (lf 1572928)) (node (lf 14698373275) (lf 1630279) (lf 136355885498580) (lf 14698373275)) (node (lf 15637881001) (lf 1728595) (lf 3506487) (lf 15637881001)) (node (lf 864788446912544936) (lf 1117012018962530504) (lf 3539321) (lf 864788446912544936))) (node (node (lf 1812127763) (lf 1414163272303001642) (lf 59930564976683) (lf 128658296356966)) (node (lf 1261710) (lf 15638077641) (lf 136905573990584) (lf 1261710)) (node (lf 129205167055019) (lf 1089990970819895442) (lf 3342661) (lf 129205167055019)) (node (lf 133603213631667) (lf 53332555817037) (lf 119856431841296) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x189a347c373075d 0x1882348c6010392 0x17ea349c1c9039e 0x1a4e34985f5038e) (w 0x1a561a5841d0681 0x152a34bc2fd05b9 0x11a433d46998bba 0x179c2b6469b8cee)) (q (w 0x15d629485748d3b 0x15bc34fc5dd0bb5 0x176c2ee85c48d43 0x73c16345c58962) (w 0x1a8e2f385468bb7 0x1422352c46909d9 0x1762295c52b0bca 0x179c2f246a78bce))) (q (q (w 0x1aae28485a70d53 0x179c2b146ad885a 0x1abe29285b48ac7 0x54412246b188ae) (w 0x1aa635485d88d67 0x1a9635286b58a12 0x155a2a3c69d0a8d 0x92c12246a78d4e)) (q (w 0x1ae619586968d6f 0x179435dc5e70b85 0x1afe09481a68d7b 0xb1a360c1ff051d) (w 0x17bc28446c3838e 0x1b1e0b681a88d8b 0x22275c4eb0961 0x17842a946c98406)))) (q (q (q (w 0x154e08c81f30a6e 0x138a365c0b50205 0x5c01646cd843e 0xbdc17e83b48d9f) (w 0x1b4e23183b48da3 0x15b236ac2170409 0xe3435c46d78ac6 0xfe41fb8433086a)) (q (w 0x18b403280088db3 0x16ae2d685aa8db7 0x17242c446dd8ae6 0x1b8613e82368dbf) (w 0x153c2c5c5ad0b15 0x148e291855a8dc7 0x15922cec5e70b39 0x33400446e58bc6))) (q (q (w 0x65415a46e78196 0x15fa374c2cf05a6 0x1bae29d82d50a42 0xb422f5c5eb0a11) (w 0x108c33046ed8332 0x14942a646ef8842 0x15c4379c1ab0de3 0x1bde06e80088deb)) (q (w 0x179c2ab46f981b2 0x1bee11a85578ada 0x1652293c5270abd 0x179c2c845958bba) (w 0x15342e485ec8b23 0x1bf60d5854d8a12 0x161a2a8c5290aa1 0x74416845878b2a))))) (q (q (q (q (w 0x1c062c885a68dff 0x18b4381c1d10241 0x1c140ea862c8e0b 0x1c1e2bc82d48e0b) (w 0x148608c85210a75 0x1c0a29dc06501fd 0x63c147470383aa 0xa52384c2a3059a)) (q (w 0x1c2e06d80ff0082 0x40a386c6dd0589 0x35c004470f81be 0x40a389c0db0e23) (w 0x1c5e06d871580ca 0x8dc14086e50ab1 0x1c6e37a82c48e33 0x2ac38ec0d901f9))) (q (q (w 0x1c862f385828e3f 0x167a391c3450b4e 0x1c9e2c987258bc6 0x1ca628585110cf5) (w 0x156a395c6af0b2d 0xd94337455b8d32 0x1872396c6810d33 0x1a742f2472f853a)) (q (w 0x185a2f2c509058a 0x196a34ec649053a 0x1152398c65306ca 0xdbc1d9473388d2) (w 0x17be2d685ee86df 0x1cd615081f5051d 0x126239bc5250b8d 0x47413847398666)))) (q (q (q (w 0x47c139427184ea 0x71416342758236 0x17462ee85d08e77 0x179c2e645678ace) (w 0xfec196831e8b9b 0x7f414845e787ee 0x50e0a881428e7b 0x1cfe31a81290cdd)) (q (w 0x13ca3a0c21d0569 0x2b400447438bb2 0xa423a3c0b30e8b 0xa023a4c217043a) (w 0x6b236bc2c30dae 0x6440c2474b8ab6 0x145a3a6c291052a 0x429b874f8bc2))) (q (q (w 0x5a40b787518232 0x173e2f185ce8ea7 0xb123aac16d0359 0x23abc1a90a8e) (w 0x3fa28bc5190a2e 0x1a9c279451981a2 0x63c0c346a7846a 0x1d6e1c784168eb3)) (q (w 0x19f23aec2b50599 0x37c1fb475f883a 0x14a629485688ec3 0x15722b4c12908ad) (w 0x11a43a147638a4a 0xd4c0e484b08e87 0x1d9e23484f28ecb 0x15c22c1c6bb0b05)))))) (q (q (q (q (q (w 0xa7436b45258a4a 0x14942e346bb8a0e 0x171e0f886ba8a4b 0x11435dc04101fd) (w 0x1da604980fc8daf 0x16f23b5c5570465 0x1d8c2da45bd8b92 0x1d8e0f882808b6b)) (q (w 0x16ea3b6c16d0909 0x14a413f45bb8bc6 0x1dc606f82948edf 0x163a3b9c1290461) (w 0x1354278458f8bc2 0x16062f085808eeb 0x176a3bbc30500f5 0x7c08045db8a0e))) (q (q (w 0x1dee2c885c28ef3 0xbc23bec2570cb9 0xedc1d9877f85f2 0x2d437c80fc8f03) (w 0x1e161b983fa8f07 0x5122d9c5dd0b65 0x101c16e45dd8d66 0x1e1e20383f28d67)) (q (w 0xfda3c4c39305b9 0x11c18f478b865a 0xf3c1e982dc8f1b 0x95c12386308f1f) (w 0xf6c16e47918496 0x1e5608d82768f27 0x1e5e248849b0891 0x13823ccc78f0769)))) (q (q (q (w 0x1e6e27d8503043e 0x3f23cec4050d65 0x13c23cfc3b3012e 0x46c0f147a1878e) (w 0x79c14a41e383ca 0x195c21e865883cb 0x11542da82348f47 0x92c23385028b6b)) (q (w 0x13fc0af84768f4b 0x56c28147a789f6 0x1ce40ce86ec8f53 0x17762ee82488ddb) (w 0x1ce605580fd012a 0xb423d5c4210ce9 0x7843d6c2d3043a 0x1ca3d7c11d023e))) (q (q (w 0x17403b81dd005a 0x156e2ad82348f63 0xb54000874f0af1 0x26c01480270af3) (w 0x41405e80bf013a 0x81410c82ce8137 0x1274223409d8daa 0x7bc3a840bd893e)) (q (w 0x88c27140bf83d2 0x1ece21086728e9f 0x8643dac0bd0995 0x55c13947b78f5e) (w 0x1eee16882cf0f73 0xad413a819505a5 0x81c14a87bd8f76 0x19402e80410f5e))))) (q (q (q (q (w 0xb723dfc0ff0012 0x101c3df879b05fe 0xeac21b84330812 0xdd437c80fd016a) (w 0x1efe3d5837306d6 0xb723e0c05d01fd 0x101421b83af05ee 0x1efc203878f080e)) (q (w 0xf3c16e47c38f56 0x10d4219832b05fa 0x1eac3df87c307e6 0x1ef410482488f7f) (w 0x3441b983d50f5e 0x18d23e1c0fd01be 0x1f0c3d547c58842 0x19c00d805f076e))) (q (q (w 0x40400e83b5000a 0x9223dfc7bf0166 0xcc421947c383fe 0xb6c1ef87c7886e) (w 0x23c08047c985ae 0xd5c16e47cb81fe 0x10d435c84328f9b 0x1f4600c80088f9f)) (q (w 0xb3a3e9c1ff0529 0x51412147d584ca 0xa4a3ebc11d04c2 0x1bac08c47d98546) (w 0xb4c0ca82ce8dd7 0x1f76211866a8fb7 0xbf421947bf8f7e 0x56c0f047df886a)))) (q (q (q (w 0x145432f47e18fb6 0x1f9617c82ee8fc7 0x104a3f3c70d0851 0xeca208c41105b6) (w 0xc5c1fc441386e6 0x1fae1cc84c88fd3 0x1fb627d815f09fd 0x1fbe1db82f90765)) (q (w 0x155e1198557058d 0x134a3c5c78b07f5 0xd5421a47f183fe 0x142435484f08fe7) (w 0x1aa6355842889e3 0xf943fac7250bd1 0xc442bc47f78a12 0xf541d947f98616))) (q (q (w 0xfdc3c683f28ff7 0x1ff606f82908f1b 0x1c061d287010859 0xb23c9c3d90f25) (w 0x4e03d80770026 0x16623ffc1ff0995 0x200611985278a4e 0x10a2401c1810fa5)) (q (w 0x77416948058796 0x3e602e80f8900f 0x1662404c14f0289 0x14222f7c5090bde) (w 0x15fc16a480b8bd2 0x16662d685988aff 0x17c2406c1810d91 0x203e28482850a52))))))) (q (q (q (q (q (q (w 0x17c42b0c5770ac1 0x95c2bbc5090466 0x841d94811814a 0x17b42844813875e) (w 0x8da2e4c5c90bdb 0xbc41d748158ac2 0x8412348179026 0x9a428148198046)) (q (w 0x20761ea87a69037 0x51240fc3d50861 0x20861218245003e 0x1422411c3910f4d) (w 0x11a422846bd8d7a 0x16a42ca83a2904b 0x209e13282428b53 0x132a414c0930489))) (q (q (w 0x202a415c4dd03f2 0xa0c2b2c5650bc6 0x20be1118290905b 0x205a418c6ab084d) (w 0x3041f4483387aa 0x1e1e18b8786906b 0x10ca0aac15508ed 0x15f416a48378772)) (q (w 0x20e618b83f28afb 0x1324269821b09c5 0x1ad635a84f29077 0xfea2d1c5ad0b45) (w 0xf3c40b483d81c6 0x210604a80fc907f 0x10aa2b2c5650501 0x17242c446ab8d56)))) (q (q (q (w 0x14243fa83e68b13 0x10da3fac0c30b93 0xa42421c4350726 0xd02422c0cf054a) (w 0xb8c34a484785c6 0xf9c06080fc9093 0x14242f485e30b3e 0x178e09184528b3f)) (q (w 0x17a607e803f0201 0xd12425c7c705b9 0x94c163484d85be 0x11e023831c909f) (w 0x1b3a428c26709fd 0xae434946cf82a6 0x1d3e1cc874e90a7 0x1c023c8c25d0f21))) (q (q (w 0x14543f347018836 0x147628e80008fcf 0x228fc51f0001 0x14dc08c40018a36) (w 0x46629c81188a37 0x142216ac57b05a9 0x16b429945098be2 0x14de2f085ae8a67)) (q (w 0x150a29cc5e10a79 0x175c000453d8bc2 0xb562e082d48003 0x15f228ec5a50a39) (w 0x15ac2a045438b4a 0x147e2b5851e8a83 0x211a2b5c2230f6d 0x1c942c2457b861e))))) (q (q (q (q (w 0x161611d86d48afb 0x132a00bc0170289 0x6c12445a58132 0x13242d2837a8b5b) (w 0x16be1fe84348b4b 0x18922e0c52b0e85 0xa7416145d78842 0x17c6392880a8bc3)) (q (w 0x2e23a1c30f0fed 0x1ede07f80fd0032 0x91412180b11011 0x211e02281848fef) (w 0x215600280930bb9 0x215e00380970e99 0xd1a42cc52b0ad9 0xe3c3f543478b0e))) (q (q (w 0x132c1c884d28fd7 0x1c9e39383ea90b7 0xeba42ec0c101fd 0x33c148485f88ba) (w 0x3fc01b80ee90c3 0x2ac0044863819a 0xb42433c0b110cb 0x21641634869855a)) (q (w 0x21b6049837a90d7 0x3cc04482210141 0xd0a044c0fd01de 0x10343f942218b12) (w 0x21be02081848b13 0x1a8616386a109e5 0x21c60f3835f0999 0x392439c0b50769)))) (q (q (q (w 0x14c0804875800a 0x804055824490ef 0x1ade0f386b690f3 0xdcc43dc32b07e5) (w 0xeda43ec407103e 0x2206059887f85da 0x220e02a82e70689 0xa4c14780d7040d)) (q (w 0xe641c987a6910b 0x222642c82c2910f 0xb1a445c0a50745 0xb843fc488d821e) (w 0x135425c488f85ca 0x16de2a185b69123 0x402439c2df10e5 0x37c1fc489380be))) (q (q (w 0x40244bc309112b 0x6fc25848998162 0x13a612584e905a6 0xb4c167819503c1) (w 0x176427484f29137 0x13a62ec84ed0b86 0x304276c0a301f9 0x227e14b82ce913b)) (q (w 0x12c2450c4d509fd 0x2152292c2c70a4a 0x22c05048558132 0xeda045c0f501e6) (w 0x741db48a385be 0xb7c1af83ae914b 0x20c2454c3e5114f 0x14c07d48318696)))))) (q (q (q (q (q (w 0x22a434a48ab8182 0xebc049837e9153 0xd7c1f348ad876a 0xc941a048af8182) (w 0x3428f4327864e 0x22c61a283410066 0x12ec25c808706d1 0xda61558120810f)) (q (w 0xd141a080330629 0x21fe05b887e862b 0xed2459c2f907c1 0xc9424048b585be) (w 0x14842dc43298652 0x16e617483ae8903 0x3f245bc13f0491 0x16a421448b981be))) (q (q (w 0x22ee17683b48b53 0xa4c45ec219040d 0xb72460c295117f 0x1b2414a48c385d6) (w 0x231e2b682c6918b 0x23261fc809706f9 0xb6c20383170f0e 0x233617183a09197)) (q (w 0xa4a42bc09910ad 0x22b2467c2a302f2 0x12f2456c2d905ee 0xb943fc48d186be) (w 0xc7e18f83f88ff3 0x22ea469c1ff0485 0xd2c35548d58166 0xc542c0870691af)))) (q (q (q (w 0x160617583b4862b 0xb322dbc5b708e1 0xd2c21548d984ce 0x237602980fe91b7) (w 0x92412382170411 0x2386058813f11bf 0x2132471c3b909fd 0x213608183b500a6)) (q (w 0x23961eb83d105b9 0x1e6a473c0b71175 0xcc434b48e98732 0x23241f946978726) (w 0x54411e81409193 0x5061da8465003e 0xb6411ec2ff0f35 0x17ac2e884b891d7))) (q (q (w 0x23be11184e091db 0x1382478c4751035 0x1242479c477023a 0x843f248f58612) (w 0x23361b288cc91ef 0x5e414745ef8bde 0xde426948f983fe 0x1c842ce88a891f7)) (q (w 0x23f60cb80f49153 0x133247fc1ff0521 0xb32480c4dd03f6 0x7fc41049038546) (w 0x241e17b8436920b 0x13f2484c5370a35 0x84426c490b89aa 0x222a25cc4b9097e))))) (q (q (q (q (w 0xbfc27d488b8786 0x14061258500921b 0x243e0e581cd0a41 0x1e22488c267059d) (w 0x2bc1d94789865a 0x136c264491386ee 0xde407083fa922b 0x246611d84ce922f)) (q (w 0x81248dc3770765 0x80c14a491d8432 0x24861e0842c923f 0xdfa0b8c171090d) (w 0x135425e4923871a 0x249e236812c924b 0x3f2494c3650745 0x101c464492b8156))) (q (q (w 0x90a496c79307aa 0xe6416e492f83ce 0x16fe2c585be9263 0x140a499c5610469) (w 0xe64477493584da 0x24de27f82cf11df 0x13f449cc39509c1 0x24f611184fc9277)) (q (w 0x90c12380ab0411 0x250606183e6927f 0x250e00f80930011 0x5ca4a2c0b30205) (w 0xa4a29ec51b0a7a 0xf1c31e494782fa 0x252e12e863c9293 0xa52213c723084d)))) (q (q (q (w 0x60414a472382fe 0x154e0428552929b 0x253e206840b05b9 0x254614c82590585) (w 0xa524a9c0df07f5 0x13224aac2930432 0x1aca4abc395071a 0x33c07f46b38726)) (q (w 0x21b61c6886c92b3 0xd1e17183471199 0x1c9e1b287271199 0x21a2466c1fb051d) (w 0x80c148486983b6 0x257615582ce92b7 0x1a824afc2ad06d1 0x132a350c1c708d2))) (q (q (w 0xed24b0c1fb09ba 0xa3a4b1c101003a 0x2e24b2c293012a 0x66c0274967800e) (w 0x6a2027c0ef01e2 0x23a427d40f18392 0x1e6c47987a691d3 0x25a624984ae91e7)) (q (w 0x250e1d789430769 0xfda3e8c0910fa1 0x15440d4496b8726 0x1e2c4b582dc92db) (w 0xbe61db83b305f2 0x155a4b5c23f0529 0x1bec163455784a6 0x25c649183b492df)))))))) (q (q (q (q (q (q (q (w 0x224b9c0b30011 0x86c10249758122 0xb0a4bbc4d30992 0x2b438e46fb8df6) (w 0x25e61ba87808e3b 0x134a4bdc1bf0379 0x86c269497d86e6 0x134a4bfc3730992)) (q (w 0x26061b9897f040a 0x155a4c1c17d1181 0x94c37d45578a0e 0x94c4b746fb8a0e) (w 0x2616059810092df 0x176a4c3c2530c6d 0xa841034989821e 0x12624c5c293052a))) (q (q (w 0x2b407e498d866e 0x264623b84fc931f 0x3fa4c9c2df08ad 0xba416e499581ba) (w 0x26661048244932f 0x237c0a2811d02a2 0x26760e485f89337 0x7924cfc1f10979)) (q (w 0x173c25e49a182ca 0x26962a881a69347 0x213a4d3c1f10461 0x151c0d3484f838e) (w 0xc0c17d83b48a8f 0x26ae02b81aa9353 0xedc1d9801d0efd 0x266c00d88de8eff)))) (q (q (q (w 0x22d61dc88b4935b 0x40a4d7c37d07f5 0x8ca4d8c0d90126 0xc4b349a19342) (w 0xdf41c783f892cf 0x219c08149b3907a 0x9fc091892e936b 0x24be2a88529034e)) (q (w 0x91c12180b112e9 0x26e60948676936f 0x1d7608d814f0eb9 0x90c0588145023a) (w 0x1efc3af49bb848a 0x14ce299809a8f7f 0x26f605588410489 0x1ab24dfc0cd01fd))) (q (q (w 0x183c3f1834b0212 0xb8c1a249c18caa 0x1f8c1a584b09387 0x271e1a784b0938b) (w 0xf722a6c54d0359 0x2cc43683f9080e 0x255c07e830305ba 0xa2c406848d0992)) (q (w 0xc0c23b811d040a 0x272626584c90132 0x272e07782d3056d 0x272a37ec1290df9) (w 0x18da19dc3370676 0xd3c30049b99372 0xcb419789ca939b 0xa4c050833b0922))))) (q (q (q (q (w 0x8140ad811b09f2 0x132c04c8477023a 0x13244ab830305ba 0xfbc21a83dc865f) (w 0x272e09486848677 0x172c2a889cf8356 0x27144e684b08b97 0x27142e5863e938b)) (q (w 0x17c4e088530a26 0x2402983b9019e 0xf541d58101007e 0x47410289570b4a) (w 0x18b426584c90132 0x172c1b9833a8b97 0xcbc14382cd08ce 0x132c04c811d040a))) (q (q (w 0x127427c847702b6 0x13244ab83031392 0xf5406f85a48677 0x2724197833b0ebe) (w 0xc0c23b811d040a 0x255c26584c90132 0x1acc3f48792865f 0xf6c1ea85a501be)) (q (w 0xfe219dc9570ebe 0x37c2e5c317080e 0xcbc27e86d50f26 0x1fa626484cb0132) (w 0x18e405288011115 0x18b24e0c6650cee 0x158431f87738ee6 0xee417183a10b36)))) (q (q (q (w 0x1fa424e89c10cd6 0x92c1af81e706e6 0xcbc27e86d50676 0x1fa626584c90132) (w 0x17aa4e0c0cf01f9 0x1dcc291867d0a22 0x271613681208ee7 0x1a124e4c217119e)) (q (w 0xf5424e863f0ee6 0x1b5419d87e90b4a 0x79c19784fd0496 0x255c26584c90132) (w 0xcee17e83dc865f 0xa2c102811f0305 0xccc1fc8491008a 0xcec21787930d72))) (q (q (w 0x132c264809906e6 0x126c197849d12ae 0x9602f80248677 0x55401241438286) (w 0x484015814309fa 0x132c4b0880d02f2 0x13241d483ab093a 0xccc195849106ba)) (q (w 0xcec2d283d506b2 0x126c19782fd12ae 0x1b5408e8990804b 0xcbc17e8025040a) (w 0x132c26480990936 0xa4c06d8972804b 0x9ba015c6d5033a 0x26a401581a10546)))))) (q (q (q (q (q (w 0x1b540bc849b0f4e 0x1fb427f82170242 0x13ec26584c90132 0x11c149402b804a) (w 0x5e40cc81950922 0x124401e831c808f 0xdcc023802b033e 0x5e424d87a705ae)) (q (w 0x13fc10b81210daa 0x132c26480990fda 0xd2c1a1402b804a 0xfc44e4826e807b) (w 0x11e04c86d5042e 0x6740a1c0df0525 0xac2d280470922 0x5e424d87a705b2))) (q (q (w 0x1fb436a82170242 0x132404c802509fe 0x1dbc28440258996 0x11e03381008057) (w 0x51e0de849f028d 0xdfa0cfc0db0525 0x1b320d0c3ef071e 0x22102c4cb10b6)) (q (w 0xcbe032826f80ce 0x194219dc0db0011 0xa3a1acc65705c6 0xe3c1bd435d843a) (w 0xf7604a82488753 0x6f21aec21706b9 0x18721f8c15702a2 0x1c4c32345a58802)))) (q (q (q (w 0x1dce43f877e8edf 0x19ca3f4c37301c9 0x13dc26447ed8796 0x127c3c049578766) (w 0x191c200860c92e7 0x1de63bc81469323 0xd024e4c7210685 0x32c4c749d1861e)) (q (w 0x10d419a80f493a7 0x1140c349d5881a 0x51a4ebc0ff07e2 0x35c4c749d987e2) (w 0x276e0db8294931f 0x277605980670205 0xa524e2c26b1389 0x17c00449df8132))) (q (q (w 0x25c43b949e180ba 0x36c06f8009003a 0x279605a810093c7 0x40a4f3c0b501f9) (w 0x5dc14949e992ea 0x16962d2867493d7 0x36c07f80410525 0x10cc3e3841493db)) (q (w 0xebc22e881693df 0x27ce10b828c93e3 0x1f4607f87d10521 0x1c403c833500a1) (w 0x27de08f81e093eb 0x17da3e8c9ed0fa1 0xa8416749ed80ae 0x27ee1dc843693f3))))) (q (q (q (q (w 0xd76150835d059d 0x1da600387690bcd 0x27f616b82d90829 0x1f7a4ffc5a50cf9) (w 0xd6c4214a0193fa 0x281613682d29407 0x27ea41bc3fd106d 0x1840de49fb8692)) (q (w 0x4ce0eb813300c3 0x5523e6c3550f99 0x13f427f8a078606 0xb640aa85029413) (w 0x55650484e1072a 0x886210830f0441 0x11e2505c30f07d1 0x57e27c815f0606))) (q (q (w 0x1554097811703e5 0x3c042851d0a7e 0x69c0d4827f0506 0xb042b686a30ac6) (w 0xbc141411782da 0x15b435185630352 0xbe0b682c1022e 0x6aa08bc16d0905)) (q (w 0x11cc16e41f38dc6 0xac408f82b288f3 0xace3f1867c8563 0x21aa241c2670485) (w 0x13e6089851504a6 0x14fe21e86b10bd9 0x140a2aac3c70c99 0xf0c33d46b184ce)))) (q (q (q (w 0xf2c33147e3878e 0x283e13282d2941b 0xf744954a1183aa 0xbfc49843dd8156) (w 0x24c621b87c70866 0x86c26280990411 0xb6416d835a9427 0x1f8c5068668942b)) (q (w 0x285e1878688941b 0xfd6203831907e9 0x205a50cc1b30599 0x19e250dc3af05f6) (w 0x88c50c4a1d8786 0x7f44ed81029433 0x140c50649db8156 0xfdc4ff4a1f8772))) (q (q (w 0xb842db4a2187fa 0x28960ee81209447 0x102436c4a2783b6 0x28ae3c784369453) (w 0x1aca516c7cd03c1 0xeac43646b387a6 0x68604b81a090db 0x15ea494c41f1251)) (q (w 0xbf4456457b8842 0x236e28888da915b 0x17ba470c00511c1 0x643b945ef8842) (w 0x1da606c87688ee7 0x1a92511c2e31445 0xc3d846a58a16 0x28be28888308f63))))))) (q (q (q (q (q (q (w 0x24b2393c4210e4d 0x142c274492d87b2 0x106e20d888a89d3 0x236a01ec41d0079) (w 0x1c4c1488b883a 0x213e289884e91b7 0x1d0a20ec41d145d 0x108c1a347438842)) (q (w 0x1a8628986a0868f 0x138a4c1c29d0bc9 0x138c2654a2f8542 0x644524a3190b6) (w 0x28ce09d88de914b 0xfda3bcc7790379 0x10f42294a3587fa 0x21d60018874946f))) (q (q (w 0x115251cc34d0c11 0x9840904a3b85c6 0x82251fc265147b 0x140a24a41812a) (w 0xb8c3424a438412 0x291e10c8244948b 0x91a524c2f10769 0x32c4954a4b8032)) (q (w 0x293e09e8a08949b 0x40c122821b1481 0x2946084860e9483 0x1a3223ec47d1049) (w 0x26fa529c68508d2 0xfc0044a5580ca 0x296607e810114af 0xb6c1c7835b0861)))) (q (q (q (w 0x92c44f4a5b85b2 0x15602a806a913f 0x132a238c48108e1 0x53c49f448188be) (w 0x14058899894bb 0x266649f814f028a 0x2252fc0b10011 0x402530c9b70276)) (q (w 0x1944ca4a6380c6 0x19b4494866294cb 0x29a618783ea94cf 0xb2535c30f090d) (w 0x8e41474307860e 0x29b604782908473 0x47c39a88470521 0x97c37548478542))) (q (q (w 0x8160ff820484bf 0x1bae5188137088d 0x271a537c40d0f1d 0x53c4694a7188d2) (w 0x8e40de4a73920a 0x29d60fa81208473 0xb32481c1d11205 0x6be1508735035e)) (q (w 0x2092319c9490c65 0xe644794735887a 0x29de23484ee9293 0x204a53cc3730991) (w 0xc6c41e4a7b86e6 0xa4c1548a7494fb 0x7d41464a7f852a 0x7c122428d854e))))) (q (q (q (q (w 0x912540c1ff11a6 0x2a0e00f813514ea 0x24a2542c90f0afd 0x6c5254a87878e) (w 0xbfc17e85029497 0x7fc0fa84e09513 0xa3606a828c89c3 0x29d251ac35f1469)) (q (w 0x2a2e1228247026e 0x140a358c93b0d61 0x11d449cc4fd1272 0x294353493b84da) (w 0x8ca353c257078e 0x20bc3ff4a8d83e2 0x2a3e21b875e905f 0xb02548c3d5086d))) (q (q (w 0x119c48546f58dea 0x16d609485b49217 0xd0a286c50d0d59 0x1422371c1a90dc6) (w 0x4a434149a5934a 0xdcc17c4a938c7a 0xbec181868e85f3 0xbdc17e868e85f7)) (q (w 0x1a3c22c8a1a952b 0xbec16e87890fd6 0xdcc1fb878b0f0a 0x1b361ca86cc85f7) (w 0xb1254bc01901f9 0x7bc11b4a99838e 0x52c10a811883df 0x24d623a8934842b)))) (q (q (q (w 0x238a4cfc365133d 0xc3c33f48e389aa 0x2a6e1a2834305c6 0x18ec54ec1290cfd) (w 0xb0254fc1ab0d8e 0x9544354aa18a26 0x2a8e0ec82d090d7 0x2a9615181770d81)) (q (w 0x1dae129876b109d 0x1e52553c1db05a1 0x1f4407e4795823e 0x4ba554c0cf0fa3) (w 0x4be0d381a9001e 0x4ba555c0d30011 0x3fa097c51b0a72 0x3343e04aad80c6))) (q (q (w 0x2ac600d87c2955f 0xfea559c2a51551 0x123e1bc84d1091e 0x1346219840b0f99) (w 0xdea55ac1cf138d 0x2e255bc4d310b6 0xab40904ab9811e 0x137413584fe9577)) (q (w 0x2afe135895c957b 0x2e2560c7cd086d 0x10044a04ac380ce 0xe1e1c384d8958b) (w 0x234226cc5390a35 0xe5c07a453989aa 0x2b1e0f8856491a3 0x3fc047896701c9)))))) (q (q (q (q (q (w 0x29de2858a769593 0xb3a565c4010d55 0x49405f4acd84d6 0x59c0b58127159f) (w 0x2b4e3b480b895a3 0x1d02015c16d0055 0x1e4c21b427584ea 0x10dc206879295ab)) (q (w 0x71c1604ad7886a 0x2b6e0e381a695b3 0x10fc25d8387097d 0x146c29085370baa) (w 0x10fe2e189c6870f 0x119225dc50b1015 0x9fa29bc49b0896 0x7e44104add82da))) (q (q (w 0x282410d815495bf 0x2b8621e84be8437 0x13bc279838b09ad 0x135e0e385e48717) (w 0x2b8e10c821d0485 0x24fa3b6c30f0ed9 0x1e4c2684ae58262 0x10ca573c58915ae)) (q (w 0x2ba621a83550f26 0x219c575c8930011 0x2bbe553812095db 0x64415b4af192be) (w 0x15a215bc291052a 0x131c012456985c6 0x28e44904af3898a 0x94c4a549218d1a)))) (q (q (q (w 0x1df6129877c9297 0x1b0a57ac0570bf5 0x270a57bc88b0dba 0x24fa0f9c12903e6) (w 0x92c1234af9826e 0x2bee0d582c70246 0x1aac392832307d1 0x2aaa191c3ff1016)) (q (w 0xaa44f543ff81aa 0x2aae14e85f293d7 0x2bf628781c710d5 0x135a3a5c74b046d) (w 0x138427f44d78a26 0x429a80c889c3 0x111c09f80088003 0x14d60948a3a8193))) (q (q (w 0x3ba0fdc1fb0521 0xd9425f4a3b8d2e 0x4344c14aff83e2 0x54c00b49838a2a) (w 0x54e26e84fc802f 0x183a1b0c3610af1 0x63c09045798802 0x28de0948a369603)) (q (w 0x2a9a4fbc11d13ed 0xd2c3564b038546 0x2c1e1e5864c960b 0x10ac1a683cb0c0d) (w 0x4442f94b098852 0xf2c3464b0b8212 0x2c3e51c842c961b 0x2c3a588c3c30cd5))))) (q (q (q (q (w 0x7745024b0f961a 0x56c46986b09627 0x2c56132811d029e 0x6aa58bc0570bfd) (w 0x2c5e2ff8b170392 0x24fa58cc1110c11 0xe6c0504b1b95c6 0xb2a076c0ed01e6)) (q (w 0xa8c47c40f383b6 0x2c7600c87c28737 0x91c1db80230f01 0x118e23183b6963f) (w 0x3ca18ec31d0921 0xe5426740f3855a 0xda61b482ce9643 0x1bac41340f381e6))) (q (q (w 0x117c22346eb823a 0x9143e18267040a 0x5b43444b2383fe 0x8c4cd4b258c9e) (w 0x2be2593c85511be 0x7d44234af9823a 0x169c1a689c89653 0xecc45983b69393)) (q (w 0x26464c886449167 0x2cae47c84470409 0x2cb601083ad0fc9 0x23664fb822311b1) (w 0x1af60e486bd138d 0x2082597c155127d 0x11a43b24b318432 0x77456f82b48ecb)))) (q (q (q (w 0x2b7e16782d30fb6 0x290e4108a43127d 0x482599c1f90241 0x7fc24d87091652) (w 0x28c2384c8d3026e 0x7fc4698b2908be 0x2a94090445f8936 0x1bac4238b358012)) (q (w 0x19aa423c1ff0936 0x248629585a71242 0xfea59bca390d59 0x28923adc3f90eb6) (w 0xb3c16982a10546 0x292c07289b4944b 0x91c1b981450006 0x2ce643c80b5163e))) (q (q (w 0x2cda59dc00301c9 0x2c1259bcb0b161a 0x283459ec6090222 0x287650e8666967f) (w 0x91c05a8a1f1679 0xb4c0ad8425029e 0x2c1259ec1a31136 0xf0c3214b419616)) (q (w 0x2ce43ae82469687 0x1d764dd81f9016a 0x248259cc1a30941 0x1b5c0c14b459616) (w 0x1ac446c84fc8307 0x236652580088daf 0x297c07e8101019a 0x2d1e5578a5f90f2))))))))) (q (q (q (q (q (q (q (q (w 0x2d2621289ff0839 0x26da5a5c05d1329 0x224a5a6c009027e 0x2abc0044b4f8162) (w 0x29345a9cb4f16a3 0x13f25abcb3d16ab 0x2b8c11189bb08b6 0xb4c0ed82b50432)) (q (w 0x42430e49bb9222 0x27fc50686a916b3 0x2d40048b4b084a 0xb4c0ed82b5148e) (w 0x26ec4de8b4f059e 0x26ee0d18b3d16ae 0x224f2c9e113c9 0xab451f4a47949a))) (q (q (w 0x33407f803701da 0x2cfa59eca4d04c2 0x2d5e4dd8267084a 0x48415688fd05a1) (w 0xf8405082d7081e 0x2d5c1da88a506da 0x9941338261084a 0x7407e80d1149a)) (q (w 0x2cf452380b10202 0x28345a088fd9376 0x291e4dd8267084a 0xedc45984611641) (w 0x2c8606e82f89167 0x1a259ec4c708c9 0x1fa443f4b57807e 0x40401f8b57000a)))) (q (q (q (w 0x68c52380b501fa 0x5141ee4a4791fa 0xfc0724b5b800a 0x22925aec0fd0202) (w 0xfc072800906e6 0x2d1405a80fd0202 0x68c47e8a4716b6 0x23f64dd826504ce)) (q (w 0x22523ca4d16a1 0x2d3c5afcb4b0e3e 0x10945068b4896c3 0x99c47e8b5516c2) (w 0xc040164b639376 0xf725b2c07100ee 0x8041bb89131166 0x10945b180b513ca))) (q (q (w 0x22ce47e89bb04ce 0xe45b281db0241 0x2d8e004805d01fe 0x23f45a788b316b6) (w 0x26ec13282610346 0x3f45ab81009167 0x3b25b3c0b511fb 0x33407f80371576)) (q (w 0x2d0455dca4d0012 0x68c4708b67141a 0x9941338261084a 0x4025a0c8b31376) (w 0x2d45ad8b69935a 0x68c5a08b3f16d7 0x26ec1328267084a 0x2d3c55d48b39166))))) (q (q (q (q (w 0x24ac06c8b48967f 0x98413288b3167e 0x26ec1338425141a 0x9944598b4f16c6) (w 0x109a5a0c9bb04c2 0xecc16f83b90696 0x14c4ff8097076e 0x279407e81010e3a)) (q (w 0x22cc59f8b41016a 0x10944dd826104ca 0x22ce02b8606884f 0x1a4a0b0c161060d) (w 0x3544f543078346 0x108e21189c29377 0x2ad24e1c42113a1 0x106456249d18a26))) (q (q (w 0x27ae0488a6c8833 0x20ba49dc11d1275 0x144c361482f83ea 0x1d9628587648d87) (w 0x276a52dc38d14b5 0x107c54d49db81ae 0x29b628a8af6883f 0x275a358c2670d61)) (q (w 0x111426449d78236 0x282e2108a0a9537 0x6ba17ec2fd11d5 0x143c43541af84c2) (w 0x23ae02189b290d7 0x263c07e89e30201 0xe3c16d831e9367 0x21ba18fc5e706fa)))) (q (q (q (w 0x3fc1658293031e 0xb4a165c0cf054a 0x219236bc6d70fc2 0x2d3c07f80fd00ba) (w 0x21965a787130fc3 0x278e1508b150241 0x24ac00c88eb0011 0x2ad606f80ff01fa)) (q (w 0x68c58586d71241 0x109c43284271566 0x36c40186ea8daf 0x7fc4238009120a) (w 0xb4a423c8791502 0x68c36b870914e6 0x65c0f046d7884e 0xa9452680ed05a2))) (q (q (w 0x1c261308265019e 0x1b5c13381a3168a 0x219421346d7884e 0x744b846d78dae) (w 0x26cc2134865914a 0x1c42482c6d7016a 0x2a945958291027e 0x91451f82670546)) (q (w 0x2d448281ff0f86 0x2972213c4270dae 0x237436346d793ee 0x77450747118182) (w 0x26b413289bc920b 0x248605a810116d6 0x40401f89bd11b1 0x23aa46cc0b501fa)))))) (q (q (q (q (q (w 0x160c2114971800e 0x1b7c2114583938e 0x5b40e48604935b 0x27de4de8b4c9367) (w 0x19f2507caf91135 0x280c16e4a5d884e 0x2a965008a038f92 0x297416782a5156a)) (q (w 0x13cc1a485c4958b 0xb740e483c71086 0x2804346860914a6 0x2ad4562824b0e12) (w 0x19ac52e87c90346 0x119405882ee8b8b 0x4dc0ad8a011516 0xb4c44d82cb0546))) (q (q (w 0x126c2258ab5059e 0x10dc42183de8597 0x1c24500835b05df 0x1f2455a85c50596) (w 0x226a165ca5d0346 0x68c16582d30dae 0x294c1e386b487bf 0x1b5e34685c58cd6)) (q (w 0x1b5a2aac5550c85 0x26ba1efc3df0496 0x280c03482d90086 0x238438f86f701fe) (w 0x2aec50046d78346 0x99447086d71406 0xf7c0d18a0f04c2 0x2892165ca5d0596)))) (q (q (q (w 0xb2c5818905147a 0x1b5e10c87d687bf 0x290a384c0c30c39 0x24145a781a30dae) (w 0x1b5e16582cf07be 0x1f5e15a8aaf13ed 0x126c3278b251059 0x1bc07f80c1052e)) (q (w 0x1f5c4ae8a0105de 0x65416583df0dae 0x2d7c52e82cf05a6 0xd0a037c2cb169e) (w 0x1b7c23783450ff2 0x19d41e385ed0d6a 0x1f416e83810d1a 0x14c02e83490012))) (q (q (w 0x66c5008b650026 0x1f245a7812110d2 0x984577866b0592 0xb2c482806f0496) (w 0x1be1658b6114ba 0x10ca165ca530d69 0x278a1efc40b11a2 0x56c358446f832a)) (q (w 0x3cc15a46b1823a 0xe9419e84b081e7 0x1654378866b0356 0x14ac2f585ed0b86) (w 0x9140518123037e 0x2b8c27f83b908ce 0x3cc10c822309fa 0x24440ca846f1136))))) (q (q (q (q (w 0x68c13382d30d62 0xb8c337406f80de 0x28fa079c3a51252 0x182219ec6c1031e) (w 0x1bc436386d780ae 0x1f5e32786890bda 0xf1c2fe8a710cc9 0x1fe629585c30596)) (q (w 0x22cc421c34f0845 0x19a4459c6070d06 0x126c2f686df0ff2 0x6fc51e81db0fae) (w 0xb44167824b067a 0x29ca19ec06f0faa 0xac344445f88be 0x53c41381e70c9e))) (q (q (w 0x68c03782c908be 0x2082334c33d052e 0x7e41118ae30902 0xcf416481950242) (w 0x2b8a3eac1a300de 0x12060fc82230902 0x160a334c6690fa9 0x294c3428057069e)) (q (w 0x126c482866b0c12 0x2b7a2c1c1bf0cd2 0x126c2c1889b168e 0x68c164845f0cd2) (w 0x28fa22fc33d00de 0xb4c32785838546 0xa0a334c33d08be 0x1bc43448b250e22)))) (q (q (q (w 0x19a440586e50bda 0xa5c22f82d30b06 0x8442a94711867a 0x2c943d0802b0506) (w 0x704346866b0d12 0xa5c25982290386 0x1b9429585d90496 0xcf416985831016)) (q (w 0x117c334871100de 0x10dc3bb801280df 0xb4c12585c48027 0x126c22f81c18d1a) (w 0x304505406f80de 0x8460fe80088387 0xcf632183c10c8d 0x18b222fc3c70cc9))) (q (q (w 0x170c5384553893e 0x6fc0ec852b0c12 0x127c342806f0c5a 0x704346806f0c5a) (w 0x1be037862d093e 0x6be51881af11a5 0x90a0e0c2ad0dfd 0x236403745838bc6)) (q (w 0x37c52d837e8b8b 0x3f44c789e10efe 0x1bc05a867d0202 0x190e31684270bc7) (w 0x7fc2238b291461 0x1bfe0e486028cd3 0x19a41cd8a3f108d 0x2cdc2f1439b8c86))))))) (q (q (q (q (q (q (w 0x263c07e89e5019e 0x6ba2f1c06f016a 0x111c2f1820503fe 0x2cc20d7c39b093a) (w 0xb4c1678999023a 0x2d40d988de8737 0x6bc381806f03ee 0x7dc05a824483ef)) (q (w 0x7de0d7806f0736 0x8fc04c88a308a9 0x86449f82090246 0x10f42f585b30b06) (w 0x1a2c344868514a6 0x7dc03781af059a 0x10f4439882483ef 0x16cc037868b0d12))) (q (q (w 0x92c16583b90bd6 0x7de346868503ee 0x19f2104c16d125d 0x12c41dc8349086e) (w 0x14ac2e184690b82 0x1c0c31684270d0a 0x17140df82610496 0xdb448c83b28737)) (q (w 0x1f1c21982ad082a 0x19f426a8a7905a2 0x17641dc8b0d09de 0x11a4090852b0b82) (w 0x92c0fb844700de 0xe6c2e2826504c2 0x20820fbc68d0d0a 0x53c15a8219093a)))) (q (q (q (w 0xb3c1698b1b032a 0xad21cdc1af03ee 0xb3c56f87db0f5e 0x12743ae4455893a) (w 0x7dc0d7806f0736 0x1bc24e8b6a8737 0xe6c13281f7035e 0xa04438894089df)) (q (w 0x205a2c1c5630b3a 0x2a5421b45c586da 0x205a2f1c3d31402 0x190e1b987870f1e) (w 0x17041dc85c513dd 0x1a1433e85e30c86 0x13bc24e862d084e 0x7dc037839b0496))) (q (q (w 0x13be08e8ae48737 0x19a615681d10599 0x28400e89d50f31 0x2d4526810111fa) (w 0x21a4168819707be 0x23641308a3f055a 0x18b4213867d07bf 0x7dc037839b093a)) (q (w 0x1bc24e89208737 0x2d72381c1af03ee 0x99432180b516b6 0x19ec03784550bc6) (w 0x1c0c24e862d084e 0xf7c1cd81af03ee 0x127431684270cf6 0x6be03781f70736))))) (q (q (q (q (w 0x2ca405b80af1669 0x7fc24f8b230dd6 0xdcc1f941f78936 0x1dcc49188ba84cb) (w 0x4044f280df16ae 0x6bc05a898f01fa 0x25c231439b80de 0x3f45b389e507ba)) (q (w 0x6bc1efc8e1016a 0xad21cdc39b00de 0xb3c16981950902 0x143f488a488ab) (w 0x1b342674463807e 0x244c10083b708c2 0x118c004837707ba 0x2d407e8101007e))) (q (q (w 0xe6c0fb845508c3 0x6bc24f81af00de 0x57c59e824888ab 0x22ec09f82ed08c7) (w 0x3340808009114a 0x2d446c8a4d01fa 0x133e2dc82dc8903 0x6bc03784810735)) (q (w 0x1be0d7849f08aa 0x6be46c848108c1 0x20ea1cdc26112b9 0xcf432644558fd6) (w 0x11862008672867b 0x17ea240c34b0845 0x97432f45b98222 0x1094506806f0596)))) (q (q (q (w 0x2ac4ed82408d9b 0x44c320424183fa 0x111c4178a308dd7 0x36c381c1ff1006) (w 0x1ce405a8a588e23 0x25c3bf475d8d9a 0x2d408080fd065e 0x237a366c6cd0eba)) (q (w 0xa423aec2490132 0x151c16247778422 0xd7c1fe85a88a8f 0x194a2d4c3fb07f2) (w 0x29a432945798af2 0x1b3434647998cb2 0xe0c1078a848d9b 0x1aa4191856506a2))) (q (q (w 0x30c56584190586 0x15b414e84011306 0x83e36285a30a56 0x1cea100c20111f5) (w 0xe34524432390b2 0x2b821a8c37f05b2 0x14fc32c438386ca 0x1e0220cc6570cb6)) (q (w 0x251c3bb435186a2 0x1dde04c88288e77 0x134a381c7030011 0x29aa3d0c095012e) (w 0xd9c1b047d5887a 0x1d7c1ea88e686c3 0xbac47943678fba 0xecc53d83b506d6)))))) (q (q (q (q (q (w 0x1d7c3ee80b707aa 0x258a175c6ef06ce 0x1d7c17580b707aa 0x29e41e784e285d7) (w 0xbac3af8a7b12fe 0xdac46143678fba 0x1d7c3c78813076a 0x237c06f86ca8faf)) (q (w 0x2dc002813b00ce 0xd9c3ee84a10fd3 0x57c1234367888e 0xbb41b9844b08ca) (w 0xd9c09f887f11ce 0x1f5a0afc7dd016e 0xd9e3af83730f0e 0x1f5c2e580df16d1))) (q (q (w 0xd9c002875f0fd2 0x126c3ee80b702be 0xd9e377815f82be 0x204c1da836d1185) (w 0x4023ebc75f0f1e 0x19ba3f4c367016e 0x1443247f98842 0x41c4ea85f29007)) (q (w 0x28435082af021e 0xed40fc87950772 0x7412587c30492 0x18b43f48a4b0036) (w 0x1ecc16d80050ebe 0x1efc32f8b4f05d6 0x57c1b380b70fae 0xabc03387e8855f)))) (q (q (q (w 0x402157c15f0ff2 0x2dc0af82af1006 0x10842ff42af86ce 0xc2318b4c85d7) (w 0xdfc176813f016e 0x57c3af88e7079e 0xd9c157887f000a 0xabe3978adc82bf)) (q (w 0xdcc0af80b50f01 0x21b441d43678fba 0x1492210c3d5079e 0x1bba231c46904ba) (w 0x118a3ebc367016a 0x136c40e44638a0e 0x176c55585f88fd3 0xddc52c45db8586))) (q (q (w 0x57c3eb86ef0f02 0x10141be436786ce 0xdf63af83fb07f2 0x2218cc31907e5) (w 0x1f5e0af871f132a 0x3743eb804306f9 0xd9c0af871f0012 0xd6a1bec15f0f06)) (q (w 0xe44479478385fa 0x176e28385da8723 0x25c12481bb0d95 0x1e041a8809910aa) (w 0xd9c1be86ef016a 0x10d43af41bb82be 0xdf6057897886cf 0xf7a18cc3190f19))))) (q (q (q (q (w 0x241ee898f027a 0x57c07e8101007e 0xf7e0dd87dd016a 0xfc004898f035d) (w 0x10dc07e810107aa 0x2d40af875f07be 0x295a0d7c1bb0fba 0xf7e07e8101012e)) (q (w 0xfc09e83dd0011 0x1f3407e810116ce 0x6bc0af875f079e 0xf7a0d7c1bb016a) (w 0x2d40d783b302be 0xf764f28b66835f 0x57c38f849f0fba 0x6bc377415f8376))) (q (q (w 0x48c232415f82be 0x6ee43d878c835f 0x2a321efc5670ec5 0x1e9a2b3c0a30496) (w 0x37c3e8471f9292 0xa5c397864f0faf 0x209e05988929043 0x1d7a414c7bf0cbd)) (q (w 0x2a3c1b387ab0d66 0xb6c1b8878c86cf 0x1d7c3ce8434905f 0x17ca1b3c3670dde) (w 0x246a423c107021e 0x21660048855815a 0x118a432c9670205 0x65c0284463839e)))) (q (q (q (w 0x247a03cc07300f2 0xf4c3ee448f891e 0xd9e1b3875f086e 0x1a3a438c0b901f9) (w 0x27443024873932e 0xd9c1a4846290f7 0x224e219875e88c7 0x1492451c3d50865)) (q (w 0xd2428381cf14a6 0x43c0af894b06ce 0x1f2c05c81008a4b 0xdcc3ce81ba9177) (w 0x1eac1b3875f152a 0x230e05989628377 0x23463d586d90ebd 0x28c37d81af0a49))) (q (q (w 0x1b44304810b1042 0x1f3430e82ff05ee 0x1d7c20284090f3a 0x57c31f87ab06ce) (w 0x18b406882ae835f 0x28c2b1849f01fa 0x149408785570ada 0x1f3430481cf1312)) (q (w 0xd9c3af8433079e 0x1a3412a86890f56 0x57c31f81f1035e 0x6ec225868b0c9e) (w 0xabc06f88d0855f 0x6ec22587ab035e 0x9d416841af9052 0x2a5417e41bb85a6)))))))) (q (q (q (q (q (q (q (w 0x9d63af83670f3a 0x1d7c0d783d50866 0x205a0d7c7dd0f56 0x10541c783991536) (w 0x1d7c21781af1402 0xabe37783670662 0x126c08784630ff1 0x253c1ab82eb85d6)) (q (w 0x6bc1b3875f055e 0x1e7454a87dc88c7 0x187a292c75f06ce 0x58c091896f034e) (w 0x14ec0bd812103c6 0x27c0b28009044e 0x28c05987970416 0x1b441f783ed06ea))) (q (q (w 0x10bc0af8507075e 0xbdc17f82b9035e 0x1f34423879d0602 0x1d7c2048367080a) (w 0x73c351873712d2 0x176c304856d0ae2 0xd2428387cd108e 0x57c138894b06ce)) (q (w 0x137c20482b90562 0x14943ee875f080a 0x1f7204fc8290f56 0x27e04f87ab04ea) (w 0x1d7c1e787cd05d5 0x1efc32f81af06ce 0x58e3af84330dde 0x1bbc451809f0f66)))) (q (q (q (w 0x21620bdc09f0ebe 0xc5c18d878f14f6 0x1f740d7875f04ca 0x1a2a0f1c09f02f6) (w 0x18fc30e864f0b8e 0x3441e787cd108e 0x1d7c36c84330182 0x1f7404f817b06ce)) (q (w 0x20a40af894b03c6 0x1f74451875e82f7 0x197a04fc17b013e 0x1ecc0b187bf08c6) (w 0x2a541b9881682c7 0x1b24247417b86ce 0x640bd89670172 0x3f407f849b0e9e))) (q (q (w 0x57c3af842f0fae 0x78e0d780df06ce 0xfe41b886b91125 0x58c06f81e307ee) (w 0x220b1c09f06ce 0x57c45e82950302 0x5fc03441e3835e 0x1c04882950f9a)) (q (w 0x3f407f801903c6 0xd9c3af84050fae 0x37c36c81af01be 0x1d7c0b187ab02ff) (w 0xa5c37a4163813e 0x33c4ac87d100a6 0x4a42198507055e 0x175c1ea8253038e))))) (q (q (q (q (w 0x57c37787c50ff2 0x12743df865f0936 0x6bc3af8163013e 0x1e4c0bd87dc82bf) (w 0x126c0af80df0b96 0x6bc04f875f02c6 0x1e9c1c8883282bf 0xd9c37783d505fa)) (q (w 0x5fc0d7875f0936 0x1d7c04f816302be 0x57e083860c813f 0x18c20b1c09f0a55) (w 0x282c33a417b8efa 0x1c2433a417f8d12 0x78e2f88a0a835f 0xed2105c72502fd))) (q (q (w 0xbc4113c01d0032 0x9c605a86cb076a 0x197c15981150855 0x186208ac09f0cfa) (w 0x27c2f84275820e 0xac60838612855f 0xbae04f85110d51 0xbfe40b835f0fe9)) (q (w 0xc0616b82d9081d 0xd3402b89c90855 0x43c300434d813e 0x45430443678226) (w 0x153208ac67d1472 0x19e21bac09f0252 0x1aa20f1c09f03c6 0x17c40bf43918fda)))) (q (q (q (w 0x9c459d82f087db 0x9c605a83b513fa 0x10da231c96305e1 0x11e427d44df86ae) (w 0x2b5a23cc40b081a 0x502283c81d121a 0x253a292c503093e 0x2d413883b5120e)) (q (w 0x1536048858484e3 0x118e05a84630769 0x5022abc1910305 0x11cc1748a890982) (w 0x253c23c84cf086e 0x13220a0c40b081a 0x281222cc4fb08b2 0x5022b1c26d0f52))) (q (q (w 0x11641d74141893e 0xfb21ccc38f0732 0x144c1fe849b035e 0x126c34443ed813e) (w 0x133c1af85858e86 0xff41f6840b081a 0x22a21f6c5130cea 0x44c44545c7813e)) (q (w 0x1a2418785c70b4e 0xff41f6867d0936 0x18721f6c65f0cea 0x19d41fe89fd05fe) (w 0x27c1f6865f0a26 0x274426f860885ff 0x144c529852b0b86 0x15d444645cb813e)))))) (q (q (q (q (q (w 0x18241258509039e 0x144c21b87cd1512 0xbfc4a785cb0816 0xbfe04f865f07da) (w 0x27c1fe81130d55 0x144c17f867d0696 0x1fac42542ff8cbe 0x16842de84870876)) (q (w 0x1a240bf8b25061e 0xff44fe849b035e 0x9e424f862d0cea 0xd7c285858487db) (w 0x10340a084cf0d1a 0x19d41fe83ed0816 0x245578b188283 0x169c445885511aa))) (q (q (w 0x126c344830f0b8e 0xff40a084110cfa 0xe3c42541418cea 0x27f42d0c81707db) (w 0x172e285868c8b8f 0x72426086fd0a0e 0x128402980430922 0x14ec4df80410c5a)) (q (w 0x1bb431f8009019a 0x1b4434282710166 0xddc20587cd0c12 0x253c21b82f7075e) (w 0xbfc13c85c7013e 0x4a437042718282 0x89c36d80a306ea 0x30407f80fd00a6)))) (q (q (q (w 0x1424392856107ce 0xff4231863f1016 0xd7c1bb809f0d0a 0xc0433e88170a22) (w 0x50633a814104e2 0x2792138c09f0d55 0x75450242ff949a 0x241af88a488c7)) (q (w 0x2bc22e3c09f07ce 0x176e55f85d79626 0x15bc2c1869f0ee9 0x97408382c30ada) (w 0x19d41fe872f0a1e 0x15be04f81af0c3a 0x1a340bf87250975 0x18fa25dc09f035e))) (q (q (w 0x1bc2c1c5c104ae 0x12ec24d86850a16 0x29bc346856f0cbe 0x5041dc83fd07aa) (w 0x107433e44bb813e 0x12ec1dc83fd0adf 0x201434341418282 0x1b143a185ab0cf2)) (q (w 0xe4433644bb813e 0x2dc2c04391813e 0xd9c2dc86548b03 0x27c28884288b73) (w 0x1a34287865e8853 0x27c4a588888a1f 0x1a322f8c50f0cbe 0x187e04f863f15fa))))) (q (q (q (q (w 0xc3c3e887251069 0xa5c30f86591016 0x27c28783fd0be2 0xf7405a88b68be3) (w 0x18b42f881ff131e 0xf760a0864f093e 0x2406d87c1108d 0x40402f88468be3)) (q (w 0x17c64c785f10166 0x193c1ee869f8cbe 0x3042e343dd8282 0x1c5c07e81010e4a) (w 0xddc4f784211016 0x171e250809f1076 0x143c20883dd088e 0xf761fe81410c9e))) (q (q (w 0xe3c3f583cf13e1 0xf7620889fd07ba 0x20fa355c1410c9d 0x5ec2e046db871e) (w 0x187c32e86570ddb 0x22377c09f0a1e 0x2d438881011562 0x263c4f783b90dde)) (q (w 0x1aac208849d0c5a 0x10441ee849b0db6 0x279437646ef93fa 0x183c32b81050bf6) (w 0x27bc1dc85f10cba 0x1bbc04f850f131e 0xf7424d86db0d56 0xf7633a841113fa)))) (q (q (q (w 0x11522cfc09f0b3d 0x167a22ac3af08ba 0x26822cfc35f10da 0x121c12b80c10146) (w 0x18fc0bf83b7061e 0x10ec22e868d0d12 0xff44f7859f1076 0x158440585bb0e4a)) (q (w 0x27c20881f70a12 0xe3c1e7845483ef 0x7de2e5841103ee 0x7dc22386db0b8d) (w 0x1aac4fe83fd0b96 0x7de33a841107ba 0x1f1c1dc82570b81 0x1934324862f013e))) (q (q (w 0x117604f85cb00de 0x2cc11b871303c9 0x22bc07e41e58146 0xb7c0f283b70b3f) (w 0x27c21d848b08ae 0x20ec210859e83cb 0x7943414421813e 0x1a120f2c63d1526)) (q (w 0x16cc21081e50b06 0x14242f587250ac2 0x127431683fd1016 0x10441dc85cb00de) (w 0xf7422e89ef013e 0x126c36d84150282 0x7964fe841103ee 0x8d43d880a315d5))))))) (q (q (q (q (q (q (w 0x177c2a88561162e 0x27bc1dc825709e6 0x19bc0948469131e 0x19cc31a849d0c5a) (w 0xcc419c81e50c8a 0x1b6c2e5841500de 0x5041ee81f70936 0x79604f841113fa)) (q (w 0x27bc1ea83990fd1 0x10440f283d513fa 0x180c09485f683cb 0x17ec187834c83ef) (w 0x1b243a6434d8cb2 0xf7637586468733 0x102c2068a6f099d 0x143c1fe85848823))) (q (q (w 0x3fa208c41106be 0x3ac154829510de 0x127c22a84c710c2 0x10860a081e50c9e) (w 0xc04210839307c1 0x12ea210c1e50822 0x143c33e865f0226 0x10843f5883b06be)) (q (w 0x10460f283fd0822 0x253c23982e90a49 0xf5423c84cf0982 0x3b2174c40b081a) (w 0x256a06ac00901aa 0xd12069c0d501a6 0x34a06ac09f0696 0x220447283391202)))) (q (q (q (w 0x794208864f10be 0x131c43040d38282 0x5040f2864f01a6 0x1c842d3811481a7) (w 0x131c1d782df01aa 0x14c4378aaf052a 0x19f442a80ff0012 0x10861fe81410c9e)) (q (w 0xee433e809f1061 0xaa407582b30842 0x794174864f01a6 0x127c20883fd0282) (w 0x131c45280fe8843 0x3ac21080030e9a 0x7940a0864f01a6 0x2aa432740d3893e))) (q (q (w 0x10ac386834c8843 0x19f41a585b9013e 0xa543648aaf060e 0x18b415980ff10de) (w 0x11921a6c2a9052e 0xbb4090894308ea 0x3ac154834d0006 0xba432789610842)) (q (w 0x26ec090434d87fa 0x153c2d581148843 0x11d423281230356 0xeb45578121060e) (w 0x3fc07e839900a6 0x119208ac62d12c2 0xbb409084750272 0x2aa407582a9022a))))) (q (q (q (q (w 0x34c3278961069a 0xff420882e9093e 0x222a069c1e50282 0x34c33a40eb8b56) (w 0x504559864e81a7 0x34e0f280d3022b 0x231209cc0cf1289 0x256429d80670372)) (q (w 0x50432784a1019e 0x197a069c1e501a6 0x5f4004434d8a26 0x104624e80d2875b) (w 0xe4e1c78393102d 0x252c14b83070581 0x253c5378aa909be 0x27c2e5852b0ada))) (q (q (w 0xc4404280008583 0x28c1f283e7046e 0xb9c1d783b506be 0x18c4094873305be) (w 0x16cc16086570cba 0x202c2f587250a46 0x29bc2e580e707fa 0x1aac0a0862d013e)) (q (w 0x79406984110936 0xb3c3d787b88003 0xa9426f808585a2 0x1aac537894f0002) (w 0x1c0a000c1e50822 0x253c489858107fe 0x794000849b14de 0x4e2000c6ab01a6)))) (q (q (q (w 0x122c5184139844e 0xa9e1488295054e 0x131c24881391019 0x33c1f08817054e) (w 0x103c19b832d0726 0xc0435581e50726 0x600080d30936 0xebc0c084c50529)) (q (w 0x3f400c82f700d2 0x25642838ad709be 0xf544a782e9019e 0x34c00086ab0822) (w 0xf7444542a783ca 0x14ac2d3864707fa 0x27c15382b30282 0x60409c80088283))) (q (q (w 0x1e9c1bb84c10922 0xd9c2f24139902e 0x2cc0048aaf10a6 0xa4c48f829701fa) (w 0x6a2160c09f019e 0x5944ac8053038e 0x14242a8862d0582 0x107432a42c1813e)) (q (w 0x4e41dc83fd0582 0xcdc00081e50566 0x103c0a0849d065a 0xa9c180849b0726) (w 0x144433e400181a6 0x79408a800081a7 0x27c2f540018cea 0x4e604f886a822b)))))) (q (q (q (q (q (w 0x235a0a0c09f15f9 0x27c2e441e5813e 0x23fc02286c0854f 0xb0604f83a08567) (w 0xfa2173c09f0859 0x27c21542e9813e 0xc4604f83a48603 0xe8a196c09f074d)) (q (w 0x27c1f54337813e 0xd0e04f834286cf 0xd021a2c09f0689 0x27c3544341813e) (w 0xe8e04f87e68743 0x20421d2c09f0aed 0x27c27843a7813e 0xf8604f850887bb))) (q (q (w 0x1b121f2c09f1015 0x27c2f643e7813e 0xfae04f88b087d3 0x220a1ffc09f101d) (w 0x27c193440f813e 0x104604f884c864f 0x1ab218ac09f0629 0x27c29f442b813e)) (q (w 0x115604f88ec885b 0x1a9222bc09f09f1 0x27c371445d813e 0x122e04f856488f3) (w 0xaa25dc09f0a19 0x27c2f2402b813e 0x133e04f89a48983 0x7ca278c09f0df9)))) (q (q (q (w 0x27c41641f3813e 0x141e04f8b0889f3 0x2b1a26bc09f09ad 0x27c2134509813e) (w 0xb2e04f82ca884f 0x1af2286c09f0b81 0x27c079450f813e 0x149604f8b0e81e7)) (q (w 0x1ba295c09f0d69 0x27c366406f813e 0xc8e04f83228a7f 0x1e6220cc09f0831) (w 0x27c5824565813e 0x160604f85a88aef 0x108204fc09f041d 0x1664188420f851a))) (q (q (w 0x10864008336851b 0x107e187841f0ccd 0x160e33784230cc1 0x11da2c2c2a31109) (w 0x634238459f893e 0x200a2d4c4b1095e 0x5b423c45c18032 0x1f9423245c7861e)) (q (w 0xdba2e4c47511e2 0x26a423b40af815e 0x52e0a581a68bbf 0x4ba0d3c14d08e1) (w 0x154457d412f8296 0x36c4a6414b8aea 0x1796199879688e3 0xffa2f5c57507c1))))) (q (q (q (q (w 0x16b42ee45ed82da 0x17c65a785fa8b5b 0x194a352c8430cad 0x15f41a146a99252) (w 0x1aae1a785fa8afb 0x1ab607080930bcd 0xd9a153c365054d 0xf7c4cf46b586ca)) (q (w 0x1af60d5862c87bf 0x5ea362c0a50c61 0x7c4210417b9296 0xd1c45587268843) (w 0x1b363e68434868f 0x13ea36dc49d0c59 0x25408146e39436 0x1c00280690bba))) (q (q (w 0x58c46345dd8156 0x1924278862e8dd7 0xd9419646ed953e 0x17ae2f582c28ddf) (w 0x1bd600280b111bd 0x170a37dc10f0645 0x12ba37ec4b102c6 0x1cdc2754703839e)) (q (w 0xcb2275c3e90dd6 0x71c37547098b32 0x107e20f83428e1b 0x1302388c9a307c9) (w 0x1b7c1f44727869a 0x91c47b85028e87 0x33c54b89588ebf 0x1df650a80888eeb)))) (q (q (q (w 0x24f2036c06d1475 0x47c0ef421d843a 0x9ac0a94799823a 0x1ea62de83e882a7) (w 0x81a3d5c56107c1 0xd4c18047b38132 0x1c36289870c86a7 0xb9a3d5c7ab0469)) (q (w 0x1f7c16e47b98696 0xf723dfc7f3105e 0x25c1bd47c584ae 0x15921c7c38f07de) (w 0xc3c1b347318e62 0x1f7631a863b06ca 0x6ac0d689b31339 0x1f9e41286568fcb))) (q (q (w 0x1fa61dd83bf0afd 0x18f428587670c71 0x15ee3a1857a8c7b 0xb4416781571601) (w 0x1d9e0e784c082af 0xae4085829d0e4d 0xb8c14683e68e4f 0x3be19a80ee8fd7)) (q (w 0xd323f6c0671309 0xc3c1a347db8fb6 0x1ea63d48486868f 0x22fa3fac25d0cf5) (w 0xf823fcc4710302 0x7c41ff4801902a 0x201612b86069007 0x99c488846f05a5)))))))))) (q (q (q (q (q (w 0xc442938a8c88df 0x202e1af83668a4f 0x1c07088570bcd 0x67e0c0819e901b) (w 0x8d22dac4690b69 0xf433e480f84a6 0x20465ac867c807b 0x11dc16c830309c1)) (q (w 0x127c0fa81ff1272 0xa5c26b44e18476 0xe8451a8336902b 0x1bba1d0c1150b2a) (w 0x1aa432846ef85c6 0x179240ec65b0d53 0x2c410845e58656 0x20961a683e69043))) (q (q (w 0x2092414cb110cf9 0x27fc2b7428d851a 0x5dc107856f9052 0xc25085c90242) (w 0x8fc410844b016a 0x36c29d81ff03ea 0x1dec4e8420f9042 0x1a0433786031252)) (q (w 0x14ec250477b8cae 0x1d7e06d875f0a6e 0x170c27f85cd1249 0x1cb43bd89d10772) (w 0x173632b86810c06 0x5f40de815b09c1 0x24c2270c821047e 0x2d4107875f09ea)))) (q (q (q (w 0x7fc11d823f1042 0x13fc1dc87ea841f 0x119c2e6834d041e 0x11bc11f80b50ebe) (w 0x8ec41080db0f82 0x83e0f381ff0146 0x17ea27ac84709ad 0x18b427a8163087e)) (q (w 0xa4c14b834d0d26 0x127c090817714fe 0x112c001820f0b92 0x1d7c23380db0f82) (w 0x8fc41080b508de 0x83e0ff81f50476 0x14c02b84e10c45 0xd3c2e187210686))) (q (q (w 0x19842fe830f13a2 0x119c10786670ca2 0x7fc3e0846f0ebe 0x36c05a823f0476) (w 0x242c25e420f9042 0x164c39b85cf0962 0x18a4171832d0b2e 0x1a4c2fa834f0936)) (q (w 0x18943e08365069a 0x10fe06d862b0c46 0x124c25584671271 0x170c07f80430f2e) (w 0x60406d81c702c6 0x12f221fc43f069a 0x16642e8881d11c6 0x194c1b28825022a))))) (q (q (q (q (w 0xd3421f865b0ca2 0x79c107849d08de 0x8ec05181f503fe 0x3fa0fac821016a) (w 0x2d406d81f511d6 0x7d641081fd03fe 0x2732107c1c70cbd 0x12c5b2443f8696)) (q (w 0x83c258404b8006 0xd3c1a2444b869a 0x5443a481208957 0x12f60ec82d282a3) (w 0xf0c270c0a50621 0x17263c9850289eb 0x76c4888b331635 0x120c13382d303ba))) (q (q (w 0x54c50384828b9b 0xb3a0fcc1f9157a 0x91a130c26115c6 0x99c24185f583ea) (w 0x8c01087c28bfb 0x8e00d8b1c8043 0x5463e9819102a1 0x23fa311c9eb0011)) (q (w 0x7fc122824902a2 0x17d62fa824282a3 0x37c03380b10205 0x4d413485f48c4b) (w 0x18a64f58102826b 0x2a621bec00506f9 0x27141a645138a26 0xd4e28883528c57)))) (q (q (w 0x1ee2311c2b30c45 0x1c356465b8a22 0x12e08d804a8d03 0x1ce22e6c46f0b99) (w 0xb641c946ad800a 0x1cb600387f88727 0x27a165c50b0595 0xd34162409f821a)) (q (w 0x2cb440d410d8572 0x4dc134824708ca 0x18ac2e542c588ea 0x142e285850c88cb) (w 0x25c220cc34d0831 0x14442bb40e381c6 0xb2e27282ca8a1b 0x4fc515013d))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619799),(9,8301971678660090011788),(11,126455515504777),(16,1094484123408851079),(17,1094477526070321287),(18,9187577560622870315190),(21,4722848401019082522671),(23,174243515532930815350438074963846827999279),(30,183633474830350),(35,11745280135),(37,792728651904958603),(39,66498447057536491931697290),(42,82209907429036952849022983),(48,6494042137350181625991),(54,65591937160266257146192015),(55,136352395354240),(60,62871669594184056575180936),(66,9150454358654328357008),(67,916177787583101432530488442964),(68,990908476791406732),(69,8117522258919379148940),(77,693273021172001792512732831754),(78,869296994879168658),(79,436899195996561437),(87,972895731307700371),(94,1859759),(95,17833685210871661313736710),(100,8634098644228005576842),(105,1835137),(106,183624951971854),(113,8929210537654111821963),(117,235851754471456),(118,6936786505969716838540),(119,8117508757464802345108),(120,1360112928807854094),(121,103371644061172647422779414),(124,84672462856331),(134,1441187618913386528),(138,3440768),(139,13355929156955920621615),(140,222104838832168),(151,6125540257300004097690147737665578),(153,788223404620783751),(154,1121499123834757255),(156,544971292731113504),(160,544971292731105312),(161,120409141239978),(163,55012618834602977764950150),(165,8782736489774992637541603795533838),(168,1094477526070411414),(169,1121529913448865973),(170,9187568546273367064743),(171,106115490021547),(175,837755296960430113),(176,15637487750),(177,3383424),(184,13355924648406880313355),(189,136352328237113),(191,1558374128561127450),(193,102266259734699),(207,129205234262155),(208,133055739748507),(211,36271648864101102483046444),(215,119857236893723),(221,9150454357554816745628),(224,106114617548957),(225,1558330690402746459),(241,70730425165314363635752986),(242,70375254491168),(247,11437247068317056942099),(249,31133049948863736691679246),(250,1121499123834839191),(251,8486322008206566809616),(252,9187573049873598439605),(253,1094478076094881946),(256,1094498968963309715),(258,9150679559526753444023),(260,1072111691360831840131811246127),(261,1878129702104432666),(263,12885303343),(264,842273747645841542),(266,1819518574713471015),(269,9187568546273367056551),(270,136904768463029),(272,576519582283071502),(275,118761685377159),(284,465521978879489530049099808910),(286,9187568538578664956105),(288,842274297670394003),(303,36573105438660073663922220),(304,106115154485414),(306,1094495670428688586),(311,96217066496138),(312,576514084792041504),(314,1053928081825734689),(326,864739512805802006),(339,4722884447410435317786),(343,2842752),(344,981870486714064929),(345,1094478076094898315),(347,7084391996402779259034),(352,1540279456911474758),(354,1121523315976364201),(357,126451958087736),(362,220457719136328),(371,12987084341976047943712),(372,1558296054712582170),(373,53332488683552),(375,1117016417009008840),(380,1094495120403939478),(381,1094502817254269082),(382,136905439715529),(383,118209782194321),(384,12987084341976316379168),(387,105562780344367),(392,1540279456911376406),(394,826975986097646090927729082438),(396,1053963273782313099),(398,71335294344911141041684618),(399,73148646149317537614151818),(401,4722659247634904252433),(403,183624683593798),(404,1630361895557636173),(406,1540278906820018198),(407,11745247375),(411,1540279456911474710),(413,102814740267142),(414,9150593984536695742522),(416,183623811153990),(417,183623811153934),(418,183623811121166),(419,45338961468627338333454423),(422,1572993),(424,73148498570861897797746822),(425,1585320401322639377),(428,1035945574924869696),(430,106115422920874),(432,34759827421229969580310534),(435,1558295504352788506),(436,869295894696362141),(439,972895731307430035),(442,4722830383870988599310),(446,1035948325248360595),(449,111829881547431942942285874),(451,7504788693721075031186426613301288),(453,931043344366741608341088698420),(455,121510397894811),(456,74961665939307124396605472),(457,126458670014677),(460,73450877460084016599351430),(461,106115154485405),(464,542264285573855104046893105174),(465,29319845722916825407553568),(466,576491542320398358),(467,576527278595825714),(468,995415378779332754),(470,842269349062525062),(494,576527280542253112),(495,287236849089221411937397956634),(496,3539072),(498,3408000),(499,3506304),(500,3473536),(501,15090940898555117887506),(502,1013431426690474184),(504,833262149740863630),(506,8302021236950171861131),(511,576493191252230170),(519,1504258905759424519),(520,12323397936965328486480),(521,1094495120471548054),(524,73148646198845033249505318),(525,1540284404713799735),(526,6510313560),(527,100953940049993600305070094),(528,284752808613771781502900035606),(529,1504258906229702670),(531,869295341987176495),(532,1585320401323098144),(533,576514084523606048),(534,4722884455657577693222),(543,15033565265),(549,1657430222968586287),(554,576524531696156754),(555,53330676473904),(556,75264635376620353927921863),(558,66528238952536),(559,1035945570160394329),(560,9150566911255912357917),(561,136902151102633),(562,12416548993),(567,136902151200951),(568,129205167079563),(572,2951812344557387202574),(574,108203325458526339015991366),(576,1504258906900848654),(577,1121502422369714342),(581,576493741612089370),(583,604188190085763268651303256211),(597,183623139598350),(604,112443752355270242096283730),(605,544988887132012576),(606,106115221545105),(608,576496490458251296),(615,576487143736950822),(616,1013428677441200273),(619,35738154819616),(620,162181455118376),(623,123709555286161),(624,1540279456911376439),(628,15200986377992186560592),(629,38690090740598322965643296),(630,1261591),(631,8929061902373466005673),(632,4722830383871055749134),(634,1540284404713701431),(636,576493741612023834),(640,1121530463204868153),(643,106394622359736648907587616),(644,4722884429816101527578),(645,66527366414392),(646,6510280736),(647,70375723884561),(649,1441187618913378336),(651,213856219643910),(652,14698127502),(653,213308745809960),(654,222652312666118),(655,224851335921670),(656,224853617901608),(657,3449143),(658,12987624799772540149792),(659,284752808613717738307371589654),(660,3547451),(661,576527279736946744),(665,1062179152879045114432671850506),(666,13208337187767973240879),(667,1089998668676251814),(668,1666466566462398514),(669,11745312907),(670,32038674276311596202786826),(671,9150620989088540393569),(672,3350823),(673,222656742391880),(675,316932297315451575566866890784),(678,102266997989527),(680,3547439),(681,1892398),(682,1117010367815032890),(683,103916332499115),(685,1364621477110136854),(688,3547447),(689,136903694753961),(690,104580717454782197068726298),(691,11437814574651831443511),(692,13208332681419566800943),(693,1094480825008169104),(695,123159933796508),(698,3547457),(700,8043645193034236928064),(701,4722848424660730306640),(702,190770636734478),(703,224306009833544),(704,4442347877523953975019148354519062),(705,100953792421997815033102350),(706,73147133372170714914070698),(707,2810191),(708,123708816728209),(709,3514703),(711,3187027),(712,3383639),(714,3449175),(716,3514711),(718,3383643),(719,128106527842472),(720,8486515705333084250312),(721,3514715),(722,119857237205085),(724,61147084251671837556084173546098917416),(725,3514721),(726,8486326530506415587471),(727,15101198429),(729,3449191),(730,36573806387904480635379734),(731,36271648864107700828045352),(732,123158188392481),(733,3416427),(734,3481963),(735,2974031),(736,1089990971020664967),(738,8966153566498823250120),(739,32342123342433154566053902),(740,1121523865665241272),(741,2031745),(742,1121502422369616017),(743,3416435),(744,3449203),(747,1121502422168215697),(749,136902150955153),(750,1035928531287302288),(751,1049465171444301974),(752,96718788228419618752167965),(753,1094498418939207836),(754,1090000316467355818),(755,1053962723422060682),(756,1228939),(757,576496490458316832),(758,4722848400468722704410),(759,4722884453457749278807),(760,864791742829297680),(762,1121499123901980838),(766,1121502422638190758),(783,1116992767508471840),(785,8965964399369407094918),(786,986391135013691527),(788,846779544618819726),(793,1117010367546597430),(798,113648177664763678119362614),(801,73450914547254989904601288),(813,193520556769312),(820,869295894897729693),(832,1053962721878532243),(839,1094495120471548102),(840,1008901983707070513),(841,105564794388529),(842,183624952004678),(843,14832836817),(844,8486484121853924925523),(845,1117019166458323040),(846,8486340029205837258813),(847,968379485551558689),(848,36573806468974221797482528),(849,3383599),(850,100953792304834403987759118),(851,4722911475605000609830),(852,846816881224440323224990384150),(853,105562780606528),(854,126456119541907),(855,3481959),(856,9187568525932334817449),(857,1013431426891849943),(858,12765664862997775466522),(859,100615380738099),(860,119311240405195),(861,11476877451),(862,1360182748199043086),(863,11142297321521979711530),(864,1094478076094898346),(865,1441187618644942880),(866,864791189852258327),(867,11142315338119512449038),(868,1094477525801844870),(869,118209782169742),(870,123709823811729),(871,13423141001),(872,118211527385238),(873,1040450275608158358),(874,837771247731761298),(875,9664061455),(876,123709823869082),(877,1925166),(878,2892097),(879,3481935),(880,93693927983656080322551830),(881,9187577553474769576146),(882,3416379),(883,10537361542),(884,869296995013394588),(885,576496490189815840),(886,6125867125761287662362824324538382),(887,12618090917005437362198),(888,3481903),(889,1914056233065955342),(890,1089973376687325319),(891,120406926311558),(892,14698111110),(893,576496490189807633),(894,70375724154928),(895,1035907085977919535),(896,316941969755201819257287737366),(897,13577380158381530554385),(898,106114953125934),(899,213310893555784),(900,1932092074401251350),(901,12550815883),(902,35737886384160),(903,120409073827982),(904,576524531696025650),(905,12550627462),(906,96217603424395),(907,102816082477195),(908,18136064257745605194104854),(909,316932297315451575566598406158),(910,14698602643),(911,9187568546275850387656),(912,3383631),(913,1058448728716075162),(914,3416411),(915,292766414593564689),(916,16644833409),(917,2941271),(918,8929282580404407320715),(919,85766269542459),(920,856727655831627952069055873050),(921,1612355193964904486),(922,13208413755560050876486),(923,3481969),(925,6936818045462168944774),(926,846779546565034131),(927,8486484158686758821927),(928,851282596570955932),(929,2744448),(930,118207634555014),(931,14429642890),(932,102816753819802),(933,16624574905800796888285198),(934,8633918497494601515146),(935,136355885326525),(936,1918659564040838266886),(937,32340684347767820887670790),(938,11142315338119445266446),(939,316932297315451575566866841614),(940,1053944579265749130),(941,8265127745504016564378),(942,8929174493463661822102),(944,120960977617083),(945,11585073225236054728730),(946,13577348630436500594705),(947,576496490458120209),(948,15705268371),(949,2398324455052692160534),(950,13355929156955450859567),(951,1008891537675518010),(952,120409074057386),(953,968389380887666823),(954,12550643847),(955,116010826260627),(956,6715407572583371309198),(958,8117508731076321869964),(959,1035946125889290383),(960,1035946125889290374),(961,1121529362149638288),(962,1094495120404332698),(963,1058469622188753101),(964,121510599155912),(965,120410617782426),(966,1053963273782313164),(967,123709622509772),(968,864782397987561529),(969,136904298930380),(970,136352328261805),(971,1090000867967975594),(972,105565264421038),(973,1121529363693240532),(974,123709890977992),(975,118761685434515),(976,133605830647955),(977,8634112159971199967296),(978,136903694032953),(979,1121530463070650568),(980,576519582752784426),(981,576491542320300054),(982,12953493680),(983,106115020210320),(984,7674746360701251584139),(985,1089987120515678387),(986,134156727500975),(987,117659959246994),(989,1116998823077920948),(990,9150454357554816778396),(991,8966171585845470650513),(992,10335953035),(993,1094477526070509718),(994,576527280542253111),(995,15101264077),(996,136354543091917),(997,1204366),(998,123709286916241),(999,123709823811787),(1000,12617998490),(1001,1094477526070542490),(1002,13355960682153648021546),(1003,14698381499),(1004,869297544030929050),(1005,12349448321),(1006,856725237389530740534217719834),(1007,15101296841),(1008,12282183825),(1009,136354474958935),(1010,91282533294879697443012622),(1011,108207347222540873015803968),(1012,1837521980254511180),(1013,576517383058546710),(1014,14429839495),(1015,118211594494102),(1016,1094498968359362743),(1017,123709823754385),(1018,1117015859333177401),(1019,8486331036855090684078),(1021,1121520016703504534),(1022,120409141239986),(1023,1099011914909311159),(1024,576490992228941846),(1025,4722884429266077171738),(1026,1116971876250738704),(1027,106115221495953),(1028,1035925232752582790),(1029,1558361475654434842),(1030,1053962721878720659),(1031,1396151622304055318),(1032,15033663521),(1033,118761685926023),(1034,103908211286048),(1035,1035946675981140168),(1036,109413756493959),(1039,1121520017039089872),(1041,9187514495383203635400),(1042,3506368),(1043,14429593735),(1045,1121529913046130869),(1051,15100256345),(1052,1058466873409683661),(1053,1117026313418997970),(1054,986403780672577675),(1056,12013715603),(1057,1504258906229186574),(1058,106115422896285),(1059,85771571175457),(1060,1504258906900848714),(1063,1441187618577834016),(1064,1121530462130938039),(1065,95667175825457),(1067,1053958323832209555),(1069,133605831123122),(1070,1163291),(1073,120956816359563),(1074,963870386151342219),(1075,12282159242),(1076,106114483200145),(1078,119861331779735),(1080,963870386151374982),(1081,73450766923757856256327884),(1082,981886983818403975),(1083,1228815),(1084,133603012305043),(1085,13577857559734986276929),(1086,9187573047126564462797),(1087,1040449725516931207),(1090,8929070911221921120426),(1091,1121522765885251784),(1093,193520556802080),(1095,3357699280767241740306),(1096,1666466560019808338),(1098,120960977551547),(1099,120960977428555),(1100,12282085511),(1101,869295894830579856),(1102,221207),(1103,12952510521),(1104,136903694680181),(1106,118211594018951),(1107,118761684885575),(1110,1089990971021205705),(1113,100954456558789183211757615),(1114,118207567044679),(1116,14698373270),(1117,117659959148678),(1120,8929066404872709161106),(1121,14497276039),(1124,8929215044004330766538),(1125,8929282601297611768013),(1126,1094478076094881962),(1127,1058452027854921882),(1129,1094477526137757862),(1130,127008090284167),(1133,8929066404873044705419),(1134,1261583),(1135,8929061901822569136274),(1136,1089998115900416135),(1138,136903762043084),(1140,1121529363693281496),(1143,134706416558269),(1146,1062978719843696715),(1148,8966176069101918019757),(1150,95667579125894),(1153,869297544769167533),(1156,195166803951656),(1159,224854490382385),(1160,136902151209143),(1162,1121529913046376658),(1163,1094495119531794579),(1166,851282596369686674),(1167,1094477525197996179),(1169,1089990971155439762),(1171,88859922021831174867181574),(1172,12618090910408166268950),(1173,12282183827),(1174,9187568543526937108682),(1177,1950089428668301334),(1178,1121523315305357481),(1179,9187568541327712329912),(1181,1121529363625943209),(1183,8929061902373466046630),(1191,123709890822301),(1192,11806492703664504217632),(1193,120410617757883),(1194,102816485294234),(1195,75264598406562216347639958),(1196,12550643854),(1198,106115221594269),(1199,106115557032093),(1200,1121529913046163637),(1202,103366643761299),(1203,117659959222411),(1205,6899906535768877908119),(1206,1950085030084952078),(1209,968389380350853254),(1210,98416425255046),(1211,8966135548799832473746),(1213,788223404419432497),(1214,1094498968963571890),(1216,73450582456316567458594962),(1218,14429569159),(1219,1008906378532102201),(1221,73147133372170714242826386),(1222,15906611372),(1223,14429937811),(1224,8265123232005697019962),(1225,1612398074918617126),(1229,599232499111764944048062873734),(1230,837748699420827695),(1231,111829918476942290041921591),(1235,11437499272096421175334),(1237,1360113478899384337),(1238,1914086472320417806),(1240,120410684416142),(1242,100615649869962),(1243,101167352037514),(1244,8486511180284925698087),(1246,12349530259),(1247,10537255051),(1248,12550643862),(1249,1504261105521393734),(1250,136902151184556),(1251,1657395038596235281),(1253,126447528566823),(1255,11142869278674655764494),(1256,202317119365137),(1257,14429692051),(1258,1013422628717961364),(1259,8633913997743332073614),(1260,55919534564749182701256838),(1262,118209245298823),(1263,950362337122140307),(1264,9799082127),(1266,118209782104209),(1267,14429905050),(1268,806229005225246854),(1270,819734300642893839),(1271,1013429777423040668),(1273,6936818046562083356826),(1274,53199082445646305766228104),(1275,127005942538378),(1276,106115422945461),(1277,15100223569),(1279,123159933321309),(1280,123709689503900),(1281,1117016417008943248),(1282,136902151110825),(1284,1121530463070388391),(1285,1558304301117038618),(1286,136354475982937),(1288,106115154436265),(1289,134704335896755),(1290,14295900304),(1291,15704219723),(1292,9039773892012980691111),(1293,1049465171511795922),(1294,1053965472469172313),(1295,1044958273215070297),(1296,1008921775722152029),(1297,36271648796553706417479720),(1299,106114953126033),(1300,123709756252314),(1301,123709488234700),(1302,68009899714159784504950952),(1303,9150688559029829476539),(1305,73146875099735434166681735),(1307,108203104088588605979025455),(1308,9664471121),(1312,74055635513298410416554126),(1314,15435751495),(1315,100615851221126),(1317,101167351849095),(1318,12282208403),(1319,9187577528183787217063),(1320,864776896872185889),(1321,16644882537),(1322,11745337483),(1325,123709354041488),(1327,1094475876802994314),(1328,828762948495360138),(1329,11745280145),(1330,14698274955),(1331,846818694760842776950768074774),(1333,1630361895557619754),(1334,3579082717203257483296),(1335,1013431426757615773),(1338,842273747646120104),(1339,1693419988130259000),(1342,1058466323049701515),(1344,1094477526137757831),(1345,6899911046515666509959),(1346,3099395317541665931313),(1347,12618117945200271351830),(1348,136903225057464),(1350,11437499272096421175318),(1352,136904298914000),(1353,9150620988537844391975),(1354,1094495120404390089),(1355,10335936647),(1358,8634112112688173015079),(1360,1441187618913452080),(1361,106115489980561),(1362,9150598490337225965712),(1363,106115489964177),(1364,12617998493),(1366,11745312913),(1367,10537279627),(1369,12953542813),(1371,8966135553199758000274),(1372,963870386218524806),(1374,1121529912375124149),(1375,136902151151773),(1376,123709555376273),(1377,7896026214897271586959),(1380,65894353213230434428838030),(1382,136902151209141),(1383,146093549247474162481982685190),(1384,2176963526717933445159),(1385,8634062632474423517318),(1386,136904298856652),(1387,136904298856605),(1388,11806492703664571351087),(1389,1360122824748253222),(1390,11585037196439035723823),(1393,103916131229862),(1395,136904298438801),(1396,136904298954897),(1398,100615113023626),(1401,9187573052623585460403),(1402,864770297587687439),(1407,111829881506892948957519927),(1408,98967926169768),(1409,106115422855313),(1411,1116994968679555130),(1413,85771571437601),(1416,14362091609),(1417,136902151053457),(1420,9664471073),(1423,8486470663287348846742),(1424,1094495120403906699),(1426,128655343083563),(1427,599232500034174211926862971030),(1431,75264561531072522774569140),(1436,15705358383),(1441,963872581348958266),(1445,14698029195),(1446,1040432681274458250),(1447,12282110087),(1448,86321461862534),(1449,100615851229329),(1450,12282208401),(1458,6494010598407284031622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc06c82ed0011 0x14461b98b2105f2 0x1b62037c5cb00dd 0x107c2c1451581be) (w 0xba62be82e8883f 0x152439285af1415 0x15de2e386c70692 0x19ba076c03701d9)) (q (w 0x15f633085ff1086 0x88c10e845b1411 0x11bc48886e904c2 0x116e037826701ce) (w 0x53c090839b0c39 0x1bc13382d30fb6 0x161c188458388b6 0x1a1402b8a451086))) (q (q (w 0xb142d7c6090cd6 0x18b41dc83d50986 0x56c508856309fa 0xb4c12380a30906) (w 0x18741cd893f0b9a 0x160c2fe80d308b6 0x482162c06f04ce 0x18741cd82c50fb6)) (q (w 0xb16037826708b6 0x28b43c983390f61 0x87418186cd13ee 0x484111885107b2) (w 0x244413382d3032a 0x2824527889b00de 0x65409082610446 0x1bc488826705a6)))) (q (q (q (w 0x99c4318a5e8607 0xf6c374894f00de 0xf6408e80910142 0x53c12386b10906) (w 0xc0c2b1826705a6 0x26aa0a7c06f08de 0x19f2181c6010d22 0xb140a7862d084e)) (q (w 0x1bc13389b68737 0x19a448186e888b7 0x1bc13381f90242 0xe6c24f845b0262) (w 0x55450c8a0883f3 0x116c1cd849f03f2 0x28220fcc06f04ce 0x91412387811426))) (q (q (w 0xc0378267016a 0x287c3f5424783f2 0x109c0ad86770cc6 0x3f4316889b0146) (w 0x99c06682d30a76 0x7e40a782c500de 0x2c44215414f848e 0xb163a18842848f)) (q (w 0x6ce00181b31011 0x1734130814f0569 0x244416981950366 0x7e4037826708de) (w 0x1bc24f839a80df 0x53e51c842a80df 0xb9a0d9c54d0999 0x136c22c41f98786))))) (q (q (q (q (w 0x99e12e864c84c3 0xf4173ca170ce9 0xe561ca84e2807b 0x193a1cdc5bf0685) (w 0x80c24744278e5e 0xb8c16040e181c2 0xf3412d825e8583 0x1cac196425b8792)) (q (w 0xcdc052863884bf 0xd3c0f942c18582 0x137441580248793 0xfdc0478008879b) (w 0xdcc409831b0766 0x136c16e431b84ca 0xc56192831488b3 0x1b02192c8530981))) (q (q (w 0x1342159c2b3030a 0x116e2c48a2b0f1e 0x7ca237c6330c79 0xd0a0f9c0570392) (w 0xb8c39a4483861e 0xd341578730891f 0x130e0b684f8855f 0x1c0a268c2530ca5)) (q (w 0x123c33744dd869e 0x138e33986710cc2 0x974305806f0c1d 0x64c360458384ae) (w 0x143433d41938336 0x16fe3c280008b13 0xdd22e6c26b13f1 0x7ba2fec16b00b2)))) (q (q (q (w 0x41c30a41ef814e 0x192c21e86488c57 0x18f61e0842a8c67 0x10d2334c16d0d7d) (w 0xa840fd46b1929e 0x1b0615088cc83f7 0x1b662458ad109f1 0x1c0e0688a970a31)) (q (w 0x1cae30183830c09 0xcda397c8530dd5 0x1451947318b32 0x1c9e0e787268e6b) (w 0x2adc04b809302a1 0x12ea39cc1ff0fe2 0x186a25dc1c709d6 0x1b7432d44eb8b06))) (q (q (w 0xd9421045838d86 0x3e606680f88843 0x1b761a780570905 0x136c1d981b309fd) (w 0xf442e241b386da 0x15c302436d85b2 0x2cc05686f68b8b 0x14461b985110f16)) (q (w 0x12a3afc1cf0c11 0x9841d7404b80ba 0x19da130c8e505ba 0x14ec13743af8786) (w 0x1bc05c426f81fe 0x1523bdc7cb0202 0x1a9c33d4027804e 0x274c00440558c6e)))))) (q (q (q (q (q (w 0x1ee64138aaf0d4f 0xe923f8cacd02ad 0x6ac56886d9113e 0x1fe61f085510352) (w 0xa5c12586d90469 0x6fc404c2d105a6 0x1fe61f085610ff2 0x20261f085611011)) (q (w 0x8d240dc0d11451 0xf1c270481d84ae 0x2086168834c89c3 0x1882414c71313cd) (w 0xa32310c06f093e 0x3b407f428d878e 0x20ae061860e81db 0x1e72416c7431385))) (q (q (w 0x1e0a417c001152a 0xafc26747838662 0x259c07c42bf89f2 0x20c64be868a81f3) (w 0x19dc31b81f30c01 0x212313c43f0c4e 0x11a402a408580de 0x1ca433d89b90cee)) (q (w 0xd941e3867280ab 0x1a2394c311065a 0x3f407f89670032 0x2ae447e483380de) (w 0x20d6037883310ea 0xd3241fc3d50b95 0x304174435d86ba 0xc3c02b834f1066)))) (q (q (q (w 0x774304879d0cea 0x68c16987db0242 0xf6c1fe834d0d12 0x14c2174c83f0b96) (w 0x30404d8a0b0e4a 0x29430e83210c12 0x2b5c3c98b030fb2 0x1bc31f81210cea)) (q (w 0x92c21783fd0772 0x1a240b7834d04da 0x59441f85cb0cd6 0x172c1ed879d05d2) (w 0xba61a685cb0b9a 0x19ac2d780a50c7d 0x1872298c34d00de 0x8cc07a855f0a66))) (q (q (w 0xa3c4b281e70142 0x18243c980a50642 0x2c0c16881970c7e 0xf6413681210546) (w 0x1a240b7824b0b96 0x19ac174835d0772 0x5941a6806f107e 0xd0c44b86748143)) (q (w 0xcda07ac7210906 0x11fc1b183430b0e 0x4643a984ad0a86 0x26c014824f034e) (w 0x14bc2e1802700d6 0x41419080f50a5a 0x17240528057069e 0xd34037863f0c12))))) (q (q (q (q (w 0x1134272816f02d2 0x5240ad81dd0a62 0x19ac1dc81210c3a 0xd7434481bf069a) (w 0x1f6c0b2883f05d2 0x28416782a505a6 0x1192013c5cb069a 0x1bc49b826b0b0a)) (q (w 0x18fa014c5cb069a 0x10ca035c34d00de 0x10da014c1650052 0x2aa43eb89ef142a) (w 0x158c0908b030546 0xa41a685cb157a 0x9e0698b25004e 0x1b52014c77f0205))) (q (q (w 0x26e037854d1082 0x15c0d4820b0a91 0x50c14980c107fa 0x76c304818f0136) (w 0x6fc1a682cf08ca 0xb9c23c40a1804e 0x28421a834900ae 0x76c304809b0286)) (q (w 0x6fc1678465031e 0x286069834d004e 0x208207ac06f0f75 0x3bc16e40a18142) (w 0x3be56b8a89129e 0x26a08cc7cd0025 0x281416981210546 0x26e2e58219069a)))) (q (q (q (w 0xb6c2e441438142 0x1ba404a808d01de 0x8641a6806f123a 0x158c1ea8832811b) (w 0xa1c2e581a3069a 0x4840ee815b011a 0x50c16481950b96 0x34c0508219069a)) (q (w 0x28603781ba811b 0x1212077c4d30d15 0x39407f41438736 0x5a623282ce82b7) (w 0x2b3c119416f869a 0x1e0a0cbc2e5046a 0xf5421b84330d1e 0x65a0ddc0d30b96))) (q (q (w 0xb7c0dd866b014a 0x1ac255864f05ce 0x129424241978c12 0xc4c0cb41bb8686) (w 0x92c34480270376 0x63c0ed828f059e 0x148c2c5816f0312 0x15242a5854f0b76)) (q (w 0x23401381bf0352 0x22520b7c821069a 0x63e49a83db0f3a 0x4820cbc0bf04fd) (w 0x193c15182a1031e 0x63e06985cb069a 0x6243d78a290569 0x9e414181970182))))))) (q (q (q (q (q (q (w 0xc2418982e7031e 0x1b940e4834f08f2 0xa5c01381a3069a 0x49c092868902de) (w 0x34c03581290d0a 0x1524078418f8c12 0x3c60138609031e 0xa8423288070241)) (q (w 0xb9a0c7c34d0546 0x162c23981bb0f3a 0x153c574821d0b76 0x7740d481210a92) (w 0x5bc01381bf032a 0x34c1a686890b96 0x11e42538142832f 0x4641a4840505ce))) (q (q (w 0x11940cd8ae90026 0x3c40cb82d3140a 0x9c1a681290d0a 0x34c03585cb02de) (w 0x12dc07740f18d12 0x121a0a1c35f0876 0x1d2c19b814305ce 0x16ec344806b011a)) (q (w 0x19ac1dc85950a92 0x9c0d6854b07aa 0x10dc1ed84350f3a 0x2362e580d301e2) (w 0x2340b7c0a500d5 0x172c21b83d50cd6 0xfcc173408d81a6 0x1ae419b835f0686)))) (q (q (q (w 0x172c1dc83d90d2e 0x24da0cbc34901a6 0x13fc21987c708b2 0x65c33541bb869a) (w 0x92c54481bb07aa 0x34c03585cb046a 0x1b441f68432832f 0x5bc33583d50ff6)) (q (w 0x162c04681970146 0x152c2a785230b2a 0x172c01380f1035a 0x77436b402781a6) (w 0x9b4169834d004e 0x21d2046c5cb069a 0xf541ed88bb0f3a 0x88c1508ae909fe))) (q (q (w 0x484167889b157e 0xd3407f806f08ca 0x9c02981a3011a 0x101408c408d8b96) (w 0x76c025819b01ca 0x2ba45738b03154e 0x1f2c07f80570c12 0x172c0138053069a)) (q (w 0x9e069808d0236 0xd340ed818f02d1 0x76c23283688097 0x2362e5834d1626) (w 0x56a078c5630699 0x6bc14041198f96 0x156416886e5052e 0x11944a7823303b6))))) (q (q (q (q (w 0x24dc17e835b0496 0xd3421987c7086e 0x56e345806b03e2 0x3140b3851d0429) (w 0x9fc4cf8127018e 0x173c14b82370502 0x164c16785610a52 0x1084494824b0b36)) (q (w 0x782062c1f1069a 0x30c30e808d01e2 0x2361a682d30fb6 0xa5c04688a107bd) (w 0xee40d1834d059e 0x1e5a046c06b018a 0xc240b282d10332 0x1d8c35a8285052e))) (q (q (w 0x3160f884b3069a 0x30c30e88691065 0x1b9406280c78182 0x8cc2af85590b46) (w 0x7c4046824b08ca 0x1ac01381a3069a 0xd32046c16f073a 0xf2434240c5818e)) (q (w 0xb4402b81bf0936 0xd3443482ad0c12 0xd32063c06b004e 0xe7413c81a3106a) (w 0x15a40a1832c81e3 0x157c0f386af0b32 0xb8c11a87190aba 0xa5c24d86850252)))) (q (q (q (w 0x31c07881db05a2 0xd341258465018a 0x5bc1ce806b0346 0x11da062c0270cea) (w 0x2af41e683db088a 0x31e1a6811d02a6 0x3c61dc849b0a61 0x31c090856303ba)) (q (w 0x1a2c06287db05a6 0x9c1a6839d011a 0x20bc11e408d8cea 0x10cc21b83930b42) (w 0x14d2062c3d50936 0x1ac23382e304be 0x1414477843282d3 0x158411a824b059e))) (q (q (w 0x5a4171832d0b36 0xd3401380c50cd6 0x14c20b4c06b0252 0x8d412582d30096) (w 0xee4494859b0ac2 0x1ac342812902d2 0x19ac345836502de 0x126c1a68027018a)) (q (w 0x158a0b4c675004e 0x63c151812101e2 0x1bca078c027069a 0x8cc342855d0252) (w 0x18240f380570936 0x6fc025824b051e 0x3c416882cf0fe2 0x2343278169018e)))))) (q (q (q (q (q (w 0x1ac062866b02de 0x165a025c027069a 0x18241888057135a 0x2ba41dc834905c6) (w 0x7ca046c433086a 0x137c56a86090692 0x2343ce840707b6 0x1a14062866b02de)) (q (w 0x9c025849b00d6 0xd7c39840278b96 0x9e01380d28097 0xee41ea89290cd5) (w 0x3160f387b4811b 0xb3c11184ff0b95 0x6d431640c7869a 0x1f3c49640f1804e))) (q (q (w 0x22ec43a879d0ad6 0xf641ed80f101fe 0xb3c15080c707aa 0x34c090846512ba) (w 0x1bc0ea81d103b2 0x172c1a680270c5a 0x2814037877881e3 0x172c1a680270c5a)) (q (w 0x56c1dc852682d3 0x1a143b4868b05c6 0x127c24e80bd09a6 0x28c04980ad0cd6) (w 0x172c125809b00d6 0x2441082a30c9e 0x11940b4806700ca 0x9c31680d305a6)))) (q (q (q (w 0xee41a3418f869a 0x1a14344868b02b6 0x127c24e80bd09a6 0x19d43fd866b014a) (w 0x63c07e80d9012e 0x5a403380650012 0xb4c23282a30c9e 0x34c03588210136)) (q (w 0x172c1a680270c5a 0x31c580409b81e2 0x64423282d303aa 0x26c1a680270c5a) (w 0x26c2e5834d0fe2 0xa845648100818f 0x3c61a6806f0556 0x4841ed859f02a5))) (q (q (w 0x18b40ea81d101a6 0x31c2e5834d004e 0x5a6169834c82b7 0x92c27b80c50465) (w 0xc442cd856102d2 0x1a1403582e302de 0x18b4335815b093e 0x31c1dc85cb004e)) (q (w 0x1ac1ea80d280d7 0x2082035c0c70b96 0x26c0b484650322 0x232c5328758818b) (w 0x6c403582cf01e2 0x119404d81d50242 0x34c1ea879303a2 0x18b406285cb018e))))) (q (q (q (q (w 0x1fc2035c34d004e 0x744090806b0542 0x172c04d80c503aa 0x9e1a680270c5a) (w 0x1ae0378a2713d9 0x7ca04dc0270fd5 0x9c1f040c5869e 0x1a1c1108672818f)) (q (w 0x19c38940d3804e 0x179c04c877081e3 0x56c1a780d282b7 0x127407880530372) (w 0x181c03280670012 0x247c34540f180c6 0x5a60138ad882b7 0x1bf20b7c02707cd))) (q (q (w 0x223c1a1418f804e 0x9c05183a4832f 0xa3c0f381010333 0x2c04167824b00a6) (w 0x694400419b80d6 0x6b6013880303e2 0x66e09082a30335 0x66a0d8c05703ed)) (q (w 0x17b20cdc11f0236 0x133c09280bf10ba 0x18140cd85f902da 0x6fc02b805900b6) (w 0x1ac0ed818900a6 0x1eaa02cc027023e 0x40416780a30496 0x654029849b0362)))) (q (q (q (w 0x76c08f806b00b2 0x6b202cc02700de 0x3fc08080c10146 0xdcc345406b80a6) (w 0x66e265868a8313 0x1a2a0d6c4c90d15 0x1b2434541bb899a 0x7ce263868a83ab)) (q (w 0x81a105c027058d 0x12cc1bf42078966 0x86601384f2842b 0x1a2a10ec3710d15) (w 0xddc345422186f2 0x93e262868a847b 0x12a212fc027095d 0x9c180426b804e))) (q (q (w 0x7fe0ff868a8507 0x1a2a142c4db0d15 0x9c16142038406 0xb1e01384b08587) (w 0x1122164c7850d15 0x9c38042e58966 0xc062b5868a85d3 0x1a2a184c4b30f35)) (q (w 0x9c1d243479076 0xd763e1868a869b 0x1a2a1b1c027074d 0x9c0b1436990fa) (w 0xdc601383dc82c7 0xf9208ac0270229 0x9c1f44373804e 0xde643c868a86ef)))))))) (q (q (q (q (q (q (q (w 0x1a2a1bfc02707fd 0x1a3c345439390b6 0xe9625988e08737 0xbf21d3c4b31191) (w 0x12cc45642fd8966 0xf3648b868a8793 0x25421eec0270bdd 0x9c3ab43df804e)) (q (w 0xf964c0868a87c3 0x237a1f3c4b31335 0x9434543e98966 0xfb6013842a804b) (w 0x262a1ffc9610d15 0x12cc46d44218966 0x111625988e88857 0x682224c9570d15))) (q (q (w 0x9c21641a18966 0x5562598154885b 0x271a22ac02708a9 0x9c0174459804e) (w 0x11963da868a805f 0x9c2102c2050d15 0x2a043454271804e 0x11e63ff868a88e7)) (q (w 0x2902242c8d30d15 0x12cc49d44878966 0x129e4bb868a894b 0x1a2a245c0270915) (w 0xbec34544a991f2 0xbe617c868a85f7 0xaa256c4b30f2d 0x9c260402b804e)))) (q (q (q (w 0x12c655b868a895f 0x86a1c5c0270715 0x9c267421b8966 0x130601384f0896f) (w 0x141a262c02709f1 0x9c38d44c7804e 0x132e25988848993 0x2cba266c0270a11)) (q (w 0x9c28744cf8966 0x136e2598b2689a7 0x1a2a278c6430d15 0x9c29244f38bc6) (w 0x1416013852a89f3 0x13ba283cb210d15 0x12cc07144ef8966 0xc8e013832281c7))) (q (q (w 0x14fa20cc4b30831 0x8043454509804e 0x143e01385468403 0x1702292c0270b01) (w 0x12cc3ae45278966 0xd4625983508a57 0x1a2a296c7a10d15 0x9c1ba40018002)) (q (w 0xe46013839086eb 0x1a2a132c2650d15 0x12cc38f452f90e6 0x14ce579868a8a63) (w 0x1bd21ccc3990d15 0x9c153453f8966 0x150e01385a8854f 0x1a2a29bc4b30a6d))))) (q (q (q (q (w 0x12cc18f45478fa6 0x152601386ea863f 0x1bb20a5c0270295 0x9c37d454b804e) (w 0x153e3df868a8a9b 0x1a2a2acc0270bc1 0x9c3d4415382a6 0x157e259872c8abb)) (q (w 0xe822b5c0270af5 0x9c0fc43a1804e 0x91e013824683f3 0x1a2a0a8c1510d15) (w 0x12cc2f2457b8c46 0x161625988c08b03 0x53a2c3c4b31245 0x9c388414f804e))) (q (q (w 0xb1601382c48b27 0x1a2a011c0230d15 0x245434540218042 0xabe25982ae8b2f) (w 0x1a2a0f2c02703c9 0x16fc345431b8636 0xace159868a8b37 0x1d9a192c0270649)) (q (w 0x9c2f5459f804e 0x137601384dc8b53 0x1f122d7c0270bd9 0x38434545bf804e) (w 0x64e0c9868a81c3 0x1a2a2e0c0270bf9 0x1b0434541fb83f6 0x172e01388088b93)))) (q (q (q (w 0x1b62261c0270985 0x9c0f145cf804e 0x1786013872e83c7 0x12ea130c2610d15) (w 0x12cc39a44bb804e 0x6ce0d9868a8bc7 0x1fe2209c4130d15 0x12cc3d945e5804e)) (q (w 0xdb61b6868a8bd7 0x1a2a288c5110d15 0x9c31e45ed8e72 0x17f6013882c8bdf) (w 0x1e0a311c82f0d15 0x9c15f44b38966 0x9e0138742857f 0x274231ec6930d79))) (q (q (w 0x73c2a446438d36 0x1a3e52d82148d17 0x194a230c4610cf5 0xcea349c6570faa) (w 0x2219dc0d70fda 0x94c2d446978fda 0x6e44ef89728d7b 0x1fb434b80ad0206)) (q (w 0xcee19d853b0676 0x75e0eb81d30241 0x1b064ee87150011 0x15b2364c1f10699) (w 0x10b432446d582c6 0x28dc31746d78c96 0x2d4236cc64b0c92 0x28dc31846e5904e)))))) (q (q (q (q (q (w 0x191a375c6570cb2 0x7c42d746ed8a1a 0x1bce1dc850c8b5f 0x1bd605985270201) (w 0xe361f9838d074d 0x2221d3c0670c59 0x13a1f9c2dd066a 0xf3c1cb896700da)) (q (w 0x3fc07e83f305b6 0x34420487df086a 0x1b62ca8114809f 0x2540dd43979252) (w 0x1bee0f381ba812b 0x1bf6323899104e1 0x1332380c0570981 0x118430d47118182))) (q (q (w 0x194a230c2710bde 0x30c33945ef9056 0x44c31547158c36 0x18ac52886548c57) (w 0x17fc08286128c57 0x1c6e506841c8e33 0x20c4296809105f1 0x135437d43e587ca)) (q (w 0x2941cb86748a5b 0x131e1fe84c68df7 0x1bb238fc0db0855 0x52a396c6471686) (w 0x94c191472f80ae 0x16e432a86370c02 0xd9420d86548647 0x5ba268c4d104a6)))) (q (q (q (w 0x1b5455047098e12 0x1cd6407863e8dab 0x88e16782230dd1 0x178a213c4270cbd) (w 0x1b419b40b7816e 0x178e386864080db 0x197239cc5631135 0xb64411428d851a)) (q (w 0xdee049886d06f6 0x18d4305840106a5 0x21a9c6370bee 0x6c44b64215842a) (w 0x20720d8c4b7018e 0x304261460b814a 0x65c1a24743852e 0x98c54185f4832f))) (q (q (w 0x62c29e474b823e 0x1d5e06f81508a7b 0x4d63a581350241 0x19423a5c4170f19) (w 0x74c0304759855e 0x74e02f810280c3 0xc1403c475d8166 0xc163f9878e80f3)) (q (w 0x62418d87870f1d 0x1d9e08385588ec7 0x1de60f384d50335 0xcb2332c3af0cc9) (w 0x3fa117c42d045e 0x1adc245478380d2 0x1e1649980c68d6f 0x3f23c3c1e70699))))) (q (q (q (q (w 0x14b41a6478d8166 0xee41d5837186e2 0x1bc04e452d8146 0x85610a83a8813b) (w 0x1ef21d4c06f0841 0x1c076442180de 0x1e5e0c483f681db 0x1cca013c0270079)) (q (w 0x6a23cdc50b116a 0x16a23d0c1c500ae 0x197c15987a9852e 0x127c3ca824b00de) (w 0x193c102844700de 0x240118100840b 0x11c4433815101ae 0x81632781ff040a))) (q (q (w 0x18240e280570991 0x18b400b812300e2 0x8c058849d06ba 0x7fc23880d70012) (w 0x126c2a3806f0cbe 0x5e42548297032a 0x15ec12240238326 0xed20bcc1ff08e6)) (q (w 0x8423c85ed09ee 0x36c06b80090192 0x484011835d02a2 0x9e4102826904c6) (w 0xaa406d82b68043 0x2ac058857b0012 0x82011c1ff00de 0x9a409080230eae)))) (q (q (q (w 0x8613c820504c6 0x5f4316820f0a1d 0xa5c06d829502ca 0x11cc0bc81230012) (w 0x7fc0108379090a 0x22010c06f0cbe 0x7fc1bc84730e16 0x1044ac82b68047)) (q (w 0xa540a8874910ce 0x8e011806f03fe 0x33c064c1070c39 0x1bc32f80210046) (w 0xfac19387e88043 0x150a011c0a7073e 0x12bc2e1814d0532 0x29e0b1818f0a92))) (q (q (w 0x97c0a684950b6d 0x12d4398414d858e 0x2942df834d02de 0x33430e417984ae) (w 0x109a085c10b0a76 0x2ab40c9c0db019a 0x152436a810b0c12 0x88a085c0090572)) (q (w 0x6f43828465043e 0x8d454681e70246 0x193c08080a3069a 0x14ec02280db019a) (w 0x1940d1806f0c7e 0x202a0cac1150a46 0x13340b784a70b46 0x12c20e2c64f0c7e))))))) (q (q (q (q (q (q (w 0x7fe091823f085a 0x29140ff897b095d 0x71405a866b020e 0x127c344868505ce) (w 0x304003849d017a 0x19d415c8193008a 0x33430e80db01ba 0x1bc32f80650202)) (q (w 0x8b4115873483ff 0x454085848b0a46 0x1c001865f0326 0x18fc06d864f0182) (w 0x1334180410b83fe 0x65412582cf052e 0x7fc31f864f0182 0x36c0d1870503b2))) (q (q (w 0xb340c9410b8216 0x46c17382b5038a 0x27640a380bd023a 0x30403280070006) (w 0x37433a80cd008a 0x46e24e81ff01b6 0x42e08d81bf0215 0x5c208dc25d0d19)) (q (w 0xd414041478626 0x444301403584fe 0x2a3415e827e82e3 0x45406385230a52) (w 0xbd40d3419583e2 0x434105865b0426 0x97c0c6856d0b4e 0x1b9430441a7858e)))) (q (q (q (w 0x10c00441c593a6 0x34428c870307f6 0x7120ffc71d0312 0x446084861d0222) (w 0x8da0d9c3d10365 0x2ee0f889a70176 0xd32102c4bd0c59 0x84e0f884cd113e)) (q (w 0x6ea05dc1290175 0x19f210bc21f042e 0x1f0400441118222 0x9e44c7876f043f) (w 0x5ac3a8422b904e 0x49c092864f02ce 0x8342a881a90356 0x7740ed8121018e))) (q (q (w 0x25c3fd80a1037e 0x39402980f700fa 0x18fc37c845b0232 0x3de413811100de) (w 0x209c07b874501f9 0x209c4c7800881ef 0x84c32740f781ee 0xd543c784330002)) (q (w 0xe450080a30f62 0x1f0408080c101b6 0x3dc02e8aaf1696 0x3de088806f0c7e) (w 0x8362fc81050c19 0x17cc116c0570bc9 0xdc211fc1010146 0xeac1ea8607100a))))) (q (q (q (q (w 0x28c10984330772 0x8fc082800104f3 0x404051820d0426 0x304066803f01ba) (w 0x44407b806f0c7e 0x1c640618278847f 0x1bc31f82c90b36 0x3fc021811101fa)) (q (w 0x39c1068105047e 0xf5439c427981ee 0xd3412588050553 0x414106827903e2) (w 0x68c037863f01ce 0x8fc07e80a301ee 0x95c29640e78222 0xf3c1ea83f30c36))) (q (q (w 0x166c21987df086a 0x3fc02180e701fa 0x1bc31f8111047e 0x95c154861a84f3) (w 0x8340f8834d0496 0x836037863f0346 0xaa61e78a6f0111 0x1024159c3c9129d)) (q (w 0x8341548433086e 0x28c07b80e704f2 0x3fc01b811101fa 0x95c28540e7847e) (w 0x18740828608841b 0x193a13cc0f7047f 0x261402981ab0b9e 0x154416981bf0012)))) (q (q (q (w 0x5ac05f42b5818e 0x14a414084c502ce 0x2c327816b818e 0xad413981490012) (w 0x68c042829700de 0x2c0a4816a8503 0x30415582808017 0x29bc35883f3010a)) (q (w 0x68c1e783d307aa 0x1d1c1d8416b93a6 0x253c204821505ee 0x5ac21984370816) (w 0x18fc073827913a6 0x39e07b811100de 0x3b20b5c78d0f05 0xb3c034804113e6))) (q (q (w 0x256406782a50eea 0x39c07b81a304f2 0x29544e9869681cf 0x39c316823f01ef) (w 0x1d040c889d8842b 0x2a8c0ec806308b6 0xcec10a8827097a 0x1bc08880e70c5a)) (q (w 0x137c24f85a081cf 0x76405083d515d2 0x137c2d0421588b6 0xc1421942798866) (w 0x25611e80948503 0xeda0abc55702ad 0x181a11ec3b50b0e 0x5ec282865d021e)))))) (q (q (q (q (q (w 0x16e429b83d508ce 0x39c080805f0036 0x2cc17688d50772 0x92414387d6854b) (w 0xa9409f83a501fa 0xbb40598005047a 0x3f4067869e827f 0x171a152c0b301ce)) (q (w 0x17ec3298659069e 0xaae18380530c82 0x17e42ff85770c09 0x18b418382ab021e) (w 0x4042dc805300ce 0xa9405980e7104e 0x62424d80c10557 0x4fc05982ed076e))) (q (q (w 0x3f209fc0b301fa 0x2cc1d884330342 0x1e3c20385268343 0x5942c08434856b) (w 0x154415a83070352 0x16e43c78053018e 0x14ac3b942b581ce 0x6c02980b30a96)) (q (w 0xc1c45c80670c5a 0xad406385510166 0x740d080670c5a 0x4fc073805f0b72) (w 0x414307401d8a4e 0x402033c8470bf6 0x17e200ec0b3003a 0x94c550823104f6)))) (q (q (q (w 0x68657a81a5021e 0x13040fb810f0cad 0x18fc0d881a10356 0x15842a881630ada) (w 0x59424841a1818e 0x3040d481f30556 0x16b407e8053114a 0x31c2a881a10202)) (q (w 0x9941528333027e 0xc1c368835b0656 0x7405986230c5a 0x68641380e70b72) (w 0x180c30387910a15 0x207c1dc865f021e 0x404000801b044e 0x11c0d0801d027e))) (q (q (w 0x39c41385b90166 0xf3c22383468037 0x624359876307aa 0x209c2dc801b0826) (w 0x39c059813f003a 0x102402784328037 0x10143e6823e803b 0x22027c433086e)) (q (w 0x6c027878f07ea 0x3f405a801d0e3a 0x1be2027c01b0df2 0x6c004413f8036) (w 0x211a0d2c71d0343 0x17ea0f9c1a51696 0x183c00481051696 0x1c7400d80e703e6))))) (q (q (q (q (w 0x1f7c1f986b0820b 0xdac09f81050812 0x2d2c2dc404f809e 0x13e02780e7034a) (w 0xb2082c4270999 0xb6039807702b2 0x203bc7ef05b9 0x4fe3c784330566)) (q (w 0x19a0acc0e700ce 0x13415441a581ce 0x10e4004804d819a 0x28ac00d840d13a6) (w 0x274c0d041f3834a 0x1df420681588343 0x68406689bf006e 0x44402781a503e6))) (q (q (w 0x326064865e809f 0x10dc073843514de 0x24056836e82b3 0xd543c7801b0f9a) (w 0x6e027811102b2 0x6c0738aaf0191 0xaf4364401b809e 0x6f4316404f899a)) (q (w 0x28aa073c1bf0193 0x94c3c24111827e 0x143445a8344827f 0x162c00d86550696) (w 0x1e645b2415982de 0xb6429741a1823a 0x3b20d2c8e504c2 0x10b2066c95f019a)))) (q (q (q (w 0x18b2008c00f0022 0xb8c33240ed82ea 0x8dc0f3814282eb 0x18e20a1c1290ad2) (w 0x4ba0dec63507ba 0x12c1b8412f8536 0x8742cb404b82de 0x8764ff82ea83e7)) (q (w 0x454052859501e5 0xa5c38841bd837a 0xeec1df8314847f 0x2124171888b0696) (w 0xa9619e86ec84cb 0x15aa154c3610e11 0x19cc34186870696 0x110c28f85b08557))) (q (q (w 0xad612e87668567 0x151215cc8a71385 0xf2c28642cd8a3a 0x101c359852e85d7) (w 0x78c33642f5880a 0x48c125879a83c7 0x1e041a8852b0eee 0x97410c42f7816e)) (q (w 0x14842ea838a8433 0xee41fe831a8603 0x13c2182c65b1116 0x19ca18ac1890fde) (w 0x1f9a18dc6830dde 0x734105432b8f46 0xf5c297420b84a2 0x13ba16bc2d705b2))))))))) (q (q (q (q (q (q (q (q (w 0x69c25742d984d2 0x22420d3c1630b86 0xcce40b87a706be 0xcf621984df0f39) (w 0x6921a2c16d0c31 0x1e720d2c18906d2 0xd1e19e8ae907b6 0x48c23382df0a6d)) (q (w 0x17e40d584590956 0x1f7c1ad4355933a 0x4a44c9435d886a 0x4a4370837486d3) (w 0x1924377864486df 0x192406285f88717 0x101c03c879c873f 0x1924106864c80f3))) (q (q (w 0x19cc39f860a841b 0x3f42b382ce874b 0x16bc56e80c1052e 0x8fc07e43b183e2) (w 0x8dc12580a3059e 0xb4211fc1f1134e 0x14c0df80ff0e86 0x31c2a88755096e)) (q (w 0x4a411f43bb82da 0x53c1dc82268793 0x2405988270202 0x199428643cb8e3a) (w 0xf4e1e0850c87a3 0x2b407e80970f01 0x60a1ebc6f50012 0x1bb20abc157023e)))) (q (q (q (w 0x1a9c2d24183960e 0xfae1a5846087b7 0x15841fac9cb047d 0xfee36d864f018e) (w 0x19d2202c3d30d19 0x126c1fd440b95fe 0x18b45328696881b 0x15840c183b1085b)) (q (w 0x103434480c70a52 0xb440da81008873 0x133410982970146 0x1284532831f0182) (w 0x10343b48439054a 0x24056879e836b 0xa963f6850d0772 0x14ec05180c10425))) (q (q (w 0xec431682a50bd2 0x14a42b08183054b 0xaaa0c1c689018e 0x6d40c1866b07a6) (w 0xd7c25c4183881a 0x21a0dac4e50dc6 0x6d426a84550572 0x1c1c16a858f0ba6)) (q (w 0xe24194833305e6 0x1bb41a5888b0772 0x5bc2d5858b0c66 0xdcc2dd81150ba2) (w 0x14a42b082a5073a 0x10343448183018e 0xc4c00882a8810f 0x222c1df8023064e))))) (q (q (q (q (w 0xd2c17188490902 0x16ac2c586490dda 0x108c0a641b582de 0xb4c07f81bf00a6) (w 0x2a34109824b0182 0x222c1c483bf0046 0x16ac2c5850d0696 0x170c063856102de)) (q (w 0x21c33581b502c6 0x1034344818309ca 0xec42a940238cfa 0x31c2948561010f) (w 0x14c1aa862c829b 0x2407f826f1696 0x23720c1c71d0df2 0x191437e84830dce))) (q (q (w 0x5bc2c588d50306 0x58c2e180c70aa2 0x1bb41a583b90e5a 0x21c34441838d12) (w 0x21e06385290ac2 0x19f4011840d0306 0x5bc2d583048047 0x162c132850c8307)) (q (w 0x19ac1e8816f0b56 0x8c23d83e30306 0x72402b89ce8307 0x16ac44589ff038a) (w 0x6d6063855102de 0xacc05481430e11 0xb8c2b485c103de 0x31c2b0847b0252)))) (q (q (q (w 0x1a140a1c1150b66 0x193c0da866b0393 0x8c24e862d0306 0x13820c1c49b0cfa) (w 0x6d60b782e30b32 0x131a109ca0d0a19 0x6241e583191696 0x60c109816f0b56)) (q (w 0x14443a542138046 0x7fc1f28189088e 0x21c20d9c06f0366 0x1bc0ffc70301a2) (w 0xa961a5824684df 0x60c01182130366 0x27fc3dc84f88047 0x19ac0b785ab1116))) (q (q (w 0x230c1ed4183880a 0x9c41dc8563019a 0x2afc3dc843f07da 0x16ac2d2888a819b) (w 0xd2c0fc41b382de 0x6cc066866b0427 0x8c0c1816f0b56 0x8e037863f0cfa)) (q (w 0x1792066c3c702f1 0x7bc05282b300b6 0x1ccc32687150b82 0x127431681290ad2) (w 0x4542b085b305c6 0x60e335847b018e 0x15841d88a9d047d 0x1b62154c0c70a52)))))) (q (q (q (q (q (w 0xaa4324864d08d2 0xaae08a85b300de 0x1f9215cc34f0ad5 0x31c2a883bb0b8a) (w 0xc4e2aa820c85ab 0xe2a18cc4e10d0d 0x10242794333814a 0x14d21aac76309e2)) (q (w 0x1924326838b88d2 0x1a3417184e0877f 0x5bc2cc83c78cd6 0xe2a1e5c3fb06aa) (w 0x181a1c5c1150b66 0xaca062c38b018a 0x17042b4809b0152 0xf2e1e586848137))) (q (q (w 0x27ec28243d18046 0x170c2348257058e 0x95c32643db82c6 0x28c4e5823f046a) (w 0x127431683d70bd2 0xefa1ebc0c70ac2 0x1a1424e862d0792 0x31c2b083d70cd6)) (q (w 0x221e4c1150b66 0x13406081210016 0x8340448095055a 0xcd41ca8421052e) (w 0x2141ae83b9079e 0x10cc21a87af0c5a 0xf24000849d0502 0x10ec24c831c8017)))) (q (q (q (w 0x60c2b4886901f2 0x4542d9806f018a 0x55c342866b0f92 0xf24005849d0c5a) (w 0xb52005c3d10046 0xaac21640958252 0x1bc22383e50e3a 0x3e60ec862c818b)) (q (w 0x5bc2cc80c5078d 0x102c32640c58d0a 0x19ac344843d091e 0x19d41a785fc8307) (w 0x10da0ecc609148a 0xee4156c7c706b6 0x280434682570596 0x1a12165c21501ee))) (q (q (w 0xaac31682cb0306 0x31408a85d10b66 0x6fc1ed868c8307 0x18b207bc0f70142) (w 0x83414080f7012a 0x60c00084330772 0x16641e38685018a 0x2c062c68502de)) (q (w 0x2674380400b8046 0x4a411f80f78bf2 0x158424e862d0307 0xe7a106c347018e) (w 0x1274335862d0286 0x8361a3820d06aa 0x97c1a1849311e9 0x18b40ab86ff00d6))))) (q (q (q (q (w 0x5bc2c582e5093a 0xd3c32481630b86 0x1ae10683470c06 0x18b405280c10459) (w 0xd5424e866b1066 0x834324860300d6 0x18c08c406b868e 0x12cc219411995ce)) (q (w 0x9e20abc3d51522 0x1664199866b07aa 0xe7c335420d82de 0x4a411f820d02ae) (w 0x31c2b0849d0c5a 0x76c009420d80d6 0x10540a983390242 0x280444384770f9a))) (q (q (w 0x4e5738ae91626 0x8b61ea80010865 0x3dc11681430cd5 0x83424e862d0026) (w 0x72035c68500d6 0x1ae41c6401d80de 0x3de219843507b2 0x1e7420382fd15a9)) (q (w 0x3de1a3815701ee 0xe3c07e8ac301fd 0x66c11184f70866 0x12843b4809d094e) (w 0x3dc223806f07ca 0x259a04ec06b003a 0x1bc08c8a63042a 0x76c05285ca81ef)))) (q (q (q (w 0x484338866b0186 0xeec11681530c32 0x3dc31681290552 0x2c4c50084770c9e) (w 0x3de04e806b15ce 0x118c55f81c10241 0x54e0ec86888233 0x27407b81570cd6)) (q (w 0x21d43bd419b80d6 0x14c42141c181fe 0x18b408c86090382 0x66c116866b012a) (w 0x5bc2c580f70c9e 0x256342809d00d6 0x1932005c0230016 0x276335855502f2))) (q (q (w 0x18b207bc1310c59 0x68c03441198276 0x4c60d1818480d3 0x18b209dc17d0c59) (w 0x194316413d827a 0x18e031862c80cb 0x18b20bcc1b90c59 0x744316417d836e)) (q (w 0x66e0d181de830b 0x5120dbc1a303c1 0x68c3d741458346 0x2f605e862c8373) (w 0xf9a0e8c1a310ad 0x10ac31641db8346 0x7864eb862c83bf 0x18b2099c1330c59))))))) (q (q (q (q (q (q (w 0xfc4316420d865e 0x88e530862c842b 0x136a12fca630c59 0x8e431642798346) (w 0xaa60d187f68473 0x18b2155c1a30d59 0x1cec31642cb8a76 0xb9638b862c85ab)) (q (w 0x18b200bc1a3002d 0x2a8c31642418482 0xcbe0d1874c863b 0x18b2199c1a30731) (w 0x1c8c3164339955a 0xd6e0d185dc86ab 0x18b21c6c1a31019 0x68c181438f8c4a))) (q (q (w 0xc960d183248607 0x18b21cac1a30bc1 0x68c042439994aa 0xf1e0d18626810b) (w 0x20ca078c0f10c59 0x68c31e43d18346 0xeb61d6862c87af 0x18b21edc6c10c59)) (q (w 0xcec31641d783ae 0xf9e38f862c8677 0x18b2030c0610c59 0x68c348410b8216) (w 0x11e023862c87e3 0x6820b5c1a302d5 0xb6431641a18346 0xb6617b862c8347)))) (q (q (q (w 0x18b205bc0b70c59 0x118c31642f794ca 0x101e00d866a87f7 0x26a0b8c1710ced) (w 0xefc11f81ef141a 0x31c08a85610b66 0x4a401184070036 0x26e34286db08f6)) (q (w 0x2a402d836f0bc9 0x16cc2e085690566 0x158409481ef022a 0x15841fa805b818e) (w 0x42430b40a9818e 0x60a084c6770bb6 0x13d20c1c0c70ac2 0x16a159c64705c6))) (q (q (w 0x31c2b082b3047e 0x8c20381150b2a 0x1b6c084847b0252 0x16a04dc0230136) (w 0x165423d82b30306 0x8c20386db022a 0x8c04d81710136 0x26e159864880b7)) (q (w 0x8143d681e104e5 0x42603780f900c6 0x240c8801f00c1 0x36406881010e82) (w 0xce4031831d040a 0x9bc58540d985ee 0x19f400d80d90ed2 0x76206cc05b0046))))) (q (q (q (q (w 0x101c06c86890212 0x2712084c02300b6 0x23c4b380e510d2 0xce403182050202) (w 0x4240ec801b00de 0x101c02d80d90d12 0xec404e40d98046 0x27606385290ac2)) (q (w 0x16e02d8b3901b1 0x154c02d40d98936 0x4261e186fa80b7 0x364344801b0139) (w 0x1b1a04ec02300b6 0x6c0ff405980b2 0x1bc06c80230ed2 0x60e074861c82e3))) (q (q (w 0x107407f80c10986 0x2d2c004805f141a 0x5c4327805b0036 0x36434480230ed2) (w 0x19f40b880231616 0x76600d87b68323 0xa5c167821701e9 0x1bc0ec80c10986)) (q (w 0x9e029802681eb 0xd7c07a80cb01fe 0x4542ca809d0836 0x1a24203864f0322) (w 0x19f402d802301b2 0x19f41e0841c813b 0x27fc01184070d1a 0x271204ec191013a)))) (q (q (q (w 0x130c14b82cf154e 0x2c2c03781d90182 0x5c432787690cfa 0x16c06c809d0d12) (w 0x175c58c405b8046 0x8c04e8abf0cfa 0x8c00d805b0ade 0xc4a011c06f0c7e)) (q (w 0x8a02dc00b0036 0xd7c1b8409d8796 0x117c1608257014a 0x16c36d80a90d06) (w 0x5bc2cc809d0792 0x101c00d847b00de 0x8a005c49b0016 0x2e005849b00d6))) (q (q (w 0x154c02dc023018a 0x2c043805a80d7 0x2c34440878c9e 0x14c2178078813b) (w 0x6a419e854f1696 0x28421081bf0372 0x206c2a9809d02da 0x2c02d80c70aa2)) (q (w 0x2e043864f0046 0x125c22081e91211 0x19d43b68a6b06c6 0x116c335816d0d1a) (w 0x10ca03cc3730b76 0x5ac0008111009a 0xa5c26180c107a2 0xeec0928079010a)))))) (q (q (q (q (q (w 0x18240008280809b 0x1b1c02980570382 0x27402680a1037e 0x193c043800b00d6) (w 0x113401180c70aa2 0x1640db400b80b6 0x154416881bf009b 0x9b426280c7052e)) (q (w 0x5b41e886e90182 0x5342a981a50372 0x2541a3801d013a 0x7632780230016) (w 0x31c2b085290761 0xa5c0d784c280b3 0x154436381bf05a2 0x8b40e08053018e))) (q (q (w 0x254573855300b2 0x7432780230016 0x9b40264059813a 0xa5c16882cf037e) (w 0x5b41e880c1098a 0x8b406385510aa6 0x7404e8059029a 0x2c01180950c9e)) (q (w 0xc02005c06f0c7e 0x17640e681cb0532 0x9540b181390b52 0xc14132866a803b) (w 0x136005865e8047 0x9f407d805306e9 0x1de411840598182 0x58c2ec8a77134e)))) (q (q (q (w 0x114c21d80c70ac2 0x4542d984690252 0x138202dc65702f6 0x16c320406b86b2) (w 0x1b6c114800b0282 0x1e6362866a80b7 0x16415f827b02d1 0x8c411a80a3077e)) (q (w 0x15840b1856d0252 0x95408a85b3018e 0x16c20386db009a 0x286a02cc68d0d0a) (w 0x16e28184ff0a72 0x130435f80310a79 0x50c32b40878c92 0xb3204ac00b0c82))) (q (q (w 0x340c581730102 0x269c11882350062 0xc609484c10d7e 0x269c14c8125070d) (w 0xc432481f10536 0x5a2040c1c702d2 0x21a018c1c70062 0x71c26b820b049a)) (q (w 0x15b400586410bc6 0x21e063855102c6 0x92c03c83d500b5 0x195c09489a7046e) (w 0x8dc006851680b7 0x146c09484c103de 0xd413f8167070e 0x20415e8251049a))))) (q (q (q (q (w 0x360f88407038e 0xd60b1856d109d 0x2c36d80798cbe 0x134089867c8103) (w 0x32040c081013b 0x15842a881630ada 0x4542e880c70a52 0x10cc17e8530801b)) (q (w 0x16a050c3d51522 0x2c04381f1006a 0x1584040847b0452 0x1b6c08a85d1018e) (w 0x94c018405b80b2 0x15b400586490c82 0x31c2b0855102c6 0x2c05d86568063))) (q (q (w 0x16c01880c70ac2 0xc4006847b0db6 0x139423d86db00b6 0x8c286400d80b2) (w 0x169c23d867d0d0a 0xf8c0b7858b02c6 0x7143354023801a 0x13040a1861d00ae)) (q (w 0x1a141078675013e 0x19f404380230cbe 0x3423d800b0db6 0xe6c21d83688047) (w 0x25433583d507ca 0x16cc114800b0cae 0x109c26b8059022a 0x8c36d800b1036)))) (q (q (q (w 0x8b43354031801a 0x8c36d8031012a 0x1b6a011c059001a 0x26a011c023006a) (w 0x8c203816f0b32 0x8c203800d0392 0x25436d40318db6 0x16e0118407001a)) (q (w 0x101c1cf8ae702bd 0xc4011805b0db6 0x3436d81c900b2 0x1af2006c023080e) (w 0xbac32a4023884e 0x126c00640318cba 0x19741e98654801b 0x13e060804e80b3))) (q (q (w 0x20c0e582990ea1 0x2a342a485a90256 0x82c0638561134e 0x41202dc1630ada) (w 0x20600580c101a2 0x40407f80a3009d 0x51c129805a809f 0x10f425f83730b76)) (q (w 0x1a140f881150ba2 0x34005865f0d12 0xd3c395405b8c9e 0x18c041c41f0afa) (w 0x1822043c04f00a6 0xce40298685058a 0x193c32f8081009e 0x21c005805b080e)))))))) (q (q (q (q (q (q (q (w 0x101c32781f10cbe 0x162c005805b0036 0x3408a85d102de 0x19a42518116809f) (w 0x195c32c87a30dd6 0xaec4d3405b8452 0x7c401581290cd2 0x2c02d86408057)) (q (w 0x4542d980c70aa2 0x13c00683730b76 0x16bc44e819480b7 0xac342408182da) (w 0x13c02d864f0d12 0x3406385510ac2 0x18c2dc402b8aa6 0x15b4427804c809f))) (q (q (w 0x1a2202dc02b02c6 0x13402d8081001a 0xd0a015c02b0c9e 0x137402b834f08fe) (w 0x294c00e405b8f42 0x197c327802b0d1a 0x115a00ec5530016 0xf940d987b90ebe)) (q (w 0x111c026802b0452 0x154c2868b11001a 0x71c22b40818cfa 0x27433e8081009a) (w 0x94c34586088103 0x204005802315ce 0x13401a801d009a 0x8e02d8608803b)))) (q (q (q (w 0xfbc36640878d12 0x2f41c980ef0962 0x28c047834d03ce 0x204015825f0672) (w 0x1822040c01d0036 0x94c040408f821e 0x74026808f009a 0xd3403f837e803b)) (q (w 0x157401980bf0a2e 0x148428d85b10882 0x1b1c56d800f024a 0xa6414d8b250cd2) (w 0xac0e381690d12 0x15440b1856d0c9e 0x13400e800d018e 0x1a2a006c04d04a6))) (q (q (w 0x2c32085f904ce 0x1d942f88508801f 0x2c32b865d0caa 0xae373815e803b) (w 0x1c342a88299025d 0xce0e380c709ae 0x1aa203fc29707c1 0x3431f40818786)) (q (w 0xa741a28032812b 0x30437c85648067 0x2d43c0841106be 0x5bc2d1858b016e) (w 0x2c00686310c42 0x150400889268137 0x1fa4240841908a2 0xca404d866b06b2))))) (q (q (q (q (w 0xee436d86590f46 0x9c42c585b30b76 0x5bc08a83730a1a 0x18c41a586210cae) (w 0xfa2008c00d0016 0x26e00281190162 0x27e04a85530a12 0x7b448783270afd)) (q (w 0x164c2a486d705e6 0x135412582df05e2 0xe2427d8503076a 0xfb4138858b0772) (w 0x2d43c0835f02de 0xdf437c83da8153 0x10fc05440bb816a 0xd4404b86cb00c6))) (q (q (w 0x177c29581230176 0x27c0d180110f02 0x25405a80b70db6 0xd42008c2a50aa6) (w 0x2d41f4813d0176 0x1f8c10c4097816e 0x19f204fc67b0d36 0x1bcc1da40118022)) (q (w 0x14ac36982788153 0x14341dc83b50766 0x460088095016a 0x109c28980eb0ae5) (w 0xa9205dc00b13fe 0x12ec0d340118022 0x2fe226834b038e 0x52a062c5ab0425)))) (q (q (q (w 0x2d402989e1060e 0x46008867c8197 0x1e5413b81870429 0x2d4379841281b3) (w 0xb9a075c011012a 0xed416f86950db6 0x3ac1a583ed0772 0x25405a816f0b16)) (q (w 0x3d6202866a81d7 0x72075c0eb0549 0x2a200ec1630b86 0x2d4386824b1032) (w 0x254284801d01d6 0xff41d1401d81d6 0x3442238839084e 0x2c7c22480770772))) (q (q (w 0x2c0c4841305f2 0x31a03bc36d016a 0x2ec17f86090e5e 0x25400e8077016a) (w 0x3ac02681c70022 0x21fc37c401d854a 0x1de05a818905f2 0x15c0a5858d0079)) (q (w 0x126c05d82ff0c12 0x71c04a80b500ee 0x4400e80eb009a 0xad430a4011854a) (w 0x27c300866b05fe 0x1cdc2ba85d90c86 0x19ec1bb80c702c6 0x1954323800d0c6e)))))) (q (q (q (q (q (w 0x4433e401d8016 0x1de1be80968023 0x123c054c6db0cb1 0x195c32e83770d5e) (w 0x123a05dc66b0016 0x1a2434683770d5e 0x1dc33586db0d0a 0x2ac37b40eb812a)) (q (w 0x3ee12f83390162 0x2c32b82d90cb9 0x1d9c0e785f2820b 0x92c00781050a92) (w 0x97c1a88777149a 0x25405b80b50f02 0x31c2ba83770d5e 0x123c43d400f81d6))) (q (q (w 0x1abc39b84690db6 0x21dc16240b786ee 0x2de12f80b70c0e 0x180c0e7825d0a91) (w 0x2de12f80b70d06 0xb8c18d845f01e5 0x2dc05181058e52 0x1664007866b0176)) (q (w 0x18fa007c0eb02de 0x136203bc00d00ee 0x12bc096818d04b2 0xd3c20784dd0a92) (w 0x1be419c85f9039e 0x48c228853f08da 0xb8c36d86d70c66 0x34005862f0c82)))) (q (q (q (w 0xddc35786df0e6e 0xd840518708816f 0xd04029830d0206 0x17ec1a782c5081e) (w 0x14fc23586f90672 0x1e8c091814708a2 0x2c1ac86590832 0x16f435786df0cd6)) (q (w 0xb6c1f940eb86ee 0x3441ae87df086a 0x1d7c25740d18812 0x3ac07d80d1084e) (w 0x2c05b80950db6 0x1de03b866b0022 0x2de0e7869d095d 0x195c07d860301a2))) (q (q (w 0x3400580770c72 0x42c00440778022 0x97c19c80b10156 0x2bc2ef830881a3) (w 0x68c1ea8097016a 0xee43d28548815f 0x17e41ee81cf13a2 0x170c00586410c8a)) (q (w 0x15ac05440eb82c6 0x2c32985fb069e 0x29341cc80088153 0x30c35b85588217) (w 0x30e2ff85f3053a 0x119c125848709f9 0xb144e8854900a6 0x170c2b680c3039e))))) (q (q (q (q (w 0x17fa087c0eb02c6 0x28c37786130e4e 0x2a404d810b021e 0x344057866b01d6) (w 0x3c0b78599012a 0x30a04dc0770022 0x2d4526825f016e 0x195c0068639012e)) (q (w 0x31c2ba86490016 0x12bc1858a84812f 0xd9c1ef83bd078a 0x28c060869d066e) (w 0x195c12f833915ce 0x31c2ba86490016 0x2a60b785a30b32 0x29c33f82e10bf9))) (q (q (w 0x180c0e7834f0db6 0x25c33586990152 0x1924005865709ca 0x4403b809b0cde) (w 0x85c06c400f801e 0x2c7c3bf83150a0e 0x2c31f8189016a 0x11f41a04077801a)) (q (w 0x1cdc36f86af04d6 0xd3c36d865906ee 0xd6423480fb0bf6 0x1dc00586570cba) (w 0x37419c860880ef 0x16a40e7824b0446 0x206c213804d095e 0x25405e82010016)))) (q (q (q (w 0x2204bc00f0022 0x29341cc820d1132 0x29dc14f825a8137 0x79c26a848b08ba) (w 0xd7c20180ef035a 0x183c2f785651416 0x197432986590136 0x111c00586410cae)) (q (w 0x5bc2d181630bb2 0x2a60588046814f 0x432057c1e70961 0x15d400584270ebe) (w 0x1b3c06440b7818e 0xe40228a0100e2 0x88c05b80650672 0x16a40df824b06f2))) (q (q (w 0x26c32f8427095e 0x25c00780110016 0x113c255400f812a 0x32c080404587ae) (w 0x2bd402284d2812f 0x28c14640458bf6 0x19ac1ac805d0202 0x2d3c15589e50012)) (q (w 0x197423484d30bf6 0x1a8205bc00b0cae 0x193432482670aaa 0x1c3414e84ea8187) (w 0x2abc06180c989ae 0x2d3c155800913ca 0x30e0078095016e 0x2c05a8097018d))))))) (q (q (q (w 0x25e04a800f06b6 0x1c3436f825d1165 0x25c335800f06ee 0x25400780b70186) (w 0x2c21384d6812f 0x4402680c395ce 0x134a065c097001e 0x11432b40d9889e)) (q (w 0x113c0d540458016 0x17e44e880570956 0x89427e40dd8c92 0x119c4ea83350116) (w 0x2a240c782dd129e 0x22e56b8349142a 0x12ac0d580d90d39 0xa7404585f300ae))) (q (w 0xc1c39b801101ba 0xa5c1ca824b0016 0x1bc436f8045064a 0x3c04b80cb06ee) (w 0x22c553001f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666362994),(5,1581242),(6,1523767),(7,15436562464),(8,15033909280),(9,75264118786714348398190706),(11,126455045496879),(13,1761313),(14,1117019166458986592),(16,12550856818),(17,111233499189753381537718319),(18,9187577556224219463794),(19,128657894621327),(20,1035946125889323158),(21,6862886927033837240353),(22,7674746334312771190918),(23,18943669410322057190275958781503733807),(24,1117015865775620128),(25,4746470115376754669504068011286560),(26,35737819275296),(30,1504330933436366862),(34,12482625568),(35,10067435566),(37,36574212297355938035589142),(38,1523776),(39,1008911879244202017),(42,74961887327287293757808687),(44,9150593972435423854624),(45,111233499189733037753884689),(48,6383339152709354840110),(49,9731956782),(50,9597706286),(51,105563586428961),(52,648596970684858415),(53,846820508001899170410982277175),(54,48384350765078),(55,1581239),(59,5030607102133843405062691432693806),(60,105556807639072),(63,57124143269719434202447886),(64,6937123890990615127864070573129750),(65,503673403058466311730403331116305863819278),(66,1116998823077609519),(67,111233499189802862043996207),(68,990908476791406732),(69,75263934152621730976366640),(70,103372345069028722682322966),(71,9664208929),(74,1523894),(77,12282208302),(78,15033909281),(79,113648177664786768400670785),(80,1121522766153703539),(83,5030617007165278069135029674967086),(84,12282028078),(87,8338910223693027098675),(91,9150620990741095645231),(93,74961887282253497782239278),(94,1859630),(95,1040384844598992928),(97,75263934143593085070073888),(98,235851754430496),(99,432),(100,9150287657839895109664),(102,66528171712567),(104,12282109998),(105,9150639022727563444238),(106,183624951971854),(112,9003069574291767058546),(113,8080637777418975797363),(115,765703205647949870),(118,102815948431406),(119,124258908258418),(120,1116995521522630702),(121,103371644061172647422779414),(122,136353803935776),(123,100616656707630),(124,106114751537198),(130,846825948758500391320455667734),(132,981847947195637815),(134,1441187618913386528),(138,420),(140,100616522227758),(141,16643530809),(152,1053936882281431087),(153,765704855117422638),(154,1121499123834781831),(157,102815813951534),(159,35737819201558),(162,1035920284480225327),(165,1072111387911702669827462397966),(167,79171347480608),(168,842273745968218226),(169,1053968771272802391),(170,9187514477788802637939),(171,1121520016702963827),(172,8265109724504946901006),(173,842266599142613106),(175,837755296960430113),(176,15637487750),(177,413),(180,1441187618913452079),(183,428),(186,8486511197876642308167),(188,11476787246),(189,136352328237113),(190,94019452526638),(191,1558374128561127450),(193,85768148590625),(194,106114751766574),(196,120410953375858),(201,105563519279165),(203,100948663637102303664816142),(204,83016886444082),(205,864788446778294319),(207,129205234262155),(208,58035117715956903934214191),(211,36271538161123060672233504),(216,8486322008206633984042),(218,66527366406199),(221,134154512908402),(222,8486484158688436879447),(225,1558330690402746459),(232,1053958323831988271),(233,84672462856327),(234,842271545871089778),(235,98967925956654),(236,100065894088737),(237,569508639874070957905364803631),(239,6899902023371278147630),(241,8634085152665811779610),(242,6510313504),(249,1121520566727778418),(250,1121499123834839191),(251,8486322008206566809616),(252,1585320400987488288),(253,869297544567668850),(257,102816350888050),(259,819754100241612915),(260,1072111691360831840131811246127),(262,9799065646),(263,12885303343),(264,842273747645841542),(269,9187514477788735529075),(270,8265123215509063139360),(271,84672194420870),(272,120410684416114),(273,828762946549137454),(275,118761685377159),(277,1008924526581522528),(278,1121520016904872050),(279,6936868843000473018281953585455155),(284,465521978879489530048764035118),(286,8043748798918967836787),(288,842274297670164526),(291,117654254387232),(295,134704335839346),(303,10067517486),(304,75264155635162102235725938),(307,1116994966531817529),(312,53332488618016),(314,1053928081825734689),(320,123709823836305),(321,1585320401323032608),(322,136905641074802),(339,517964540790104090),(340,8486331036855090683951),(341,126456119320623),(342,123709555277968),(343,70730204092626300297543706),(344,981870486714064929),(347,7084391996402779259034),(348,481941791085092881),(352,12618608874393092939858),(353,1441187618913452064),(355,202317119488048),(356,986406529451376754),(357,10335903790),(362,6936818045460759494702),(363,9187519000632232583282),(370,102814404665390),(372,29319698144468883111936022),(375,1117016417009008840),(378,8523409193480704680050),(380,986406526230118514),(381,1049459124130234482),(385,11142842306008380203046),(387,105562780344367),(388,1121523865061326963),(392,1540279456911376406),(396,103372308216011947134992439),(399,70730241085215083955568755),(401,8265006136215556849711),(402,648554084496171040),(405,886435798775146764197513707584),(406,1540278906820018198),(407,8633918497493259206703),(409,70729060223369592003510319),(412,10335952942),(413,14429937710),(419,136904298946705),(422,30790016974870),(425,871577495546406289803884019744),(426,1058448728715903022),(428,1035945574924869696),(441,416),(443,424),(445,9187514496482782371991),(449,111829881547431942942285874),(453,544992185599582255),(454,1053962721878499375),(455,986391135013363758),(456,9150593986729410773024),(458,648554084227735584),(459,517963990832963606),(464,66194370657973198062354454),(466,6288161064912781608001928817991727),(467,9597673518),(468,7121285479051029528691),(470,842267148361449518),(471,1035951066443358295),(483,69521499588920502886522927),(486,986399381619105906),(488,963876433465311279),(494,517970588104065111),(499,842273195205484590),(501,74961665939322517894914080),(504,1008885487811043375),(509,136902151053358),(511,1121520564580032626),(515,704545),(527,100953940049995807582715918),(531,105565599793213),(532,1585320401323098144),(543,15033565265),(546,1121523865396904051),(549,1657430222968586287),(554,63779392733266),(559,1035945570160394329),(567,113648177664781276613640246),(568,129205167079563),(577,1504261105521393678),(581,32989308665882),(594,1121523313761656947),(598,1062978718233084019),(599,35738154827808),(600,8338910223695174844530),(603,26391433527334),(613,6936818044912748806259),(615,75264118611055270562267251),(616,846818694760743697758361690167),(619,35738154819616),(624,1540297598853234743),(625,886440030163260558108099764314),(628,15200986377992186560592),(630,1261591),(640,1121530463204868153),(644,1117019163707097185),(650,123709823869115),(657,3449143),(658,542278793642921171429886263318),(664,9187514498132183941235),(665,9187537010630480781426),(676,35737886392352),(678,35737886384145),(680,3547439),(681,1892398),(685,1364621477110136854),(687,8670811987839701573747),(688,3547447),(690,104580717454782197068726298),(698,3547457),(700,8043645193034236928064),(705,3579064702804748001312),(706,6899902032168378056819),(708,1117015860943978528),(709,3514703),(712,3383639),(714,3449175),(716,3514711),(718,3383643),(719,35738154696721),(721,3514715),(722,119857237205085),(724,35738154893344),(725,3514721),(730,36573806387904480635379734),(732,123158188392481),(734,3481963),(740,869297544567799922),(742,136902151200949),(744,3449203),(755,1053962723422060682),(757,950359589014364275),(758,8338910223695779127410),(762,1121499123901980838),(783,1116992767508471840),(785,1013431426623348850),(788,846779544618819726),(789,123158188490785),(832,1053962721878532243),(839,8302016733896340799603),(841,896338109720888330699430953002),(846,8486340029205837258813),(849,3383599),(850,100953792304834403987759118),(853,105562780606528),(855,3481959),(858,12765664862997775466522),(861,11476877451),(862,35738154885152),(865,1441187618644942880),(866,864791189852258327),(869,118209782169742),(874,35738154893360),(877,1925166),(878,1504261105521123345),(879,3481935),(887,12618090917005437362198),(888,3481903),(890,119861196939379),(900,47834259308566),(902,35737886384160),(903,120409073827982),(905,12550627462),(909,1117015867252285532),(912,3383631),(914,3416411),(916,103372308143959300899389462),(923,3481969),(926,846779546565034131),(931,14429642890),(935,136355885326525),(937,32340684347767820887670790),(940,70730204191747825176412186),(941,8265127745504016564378),(942,118207835938951),(944,120960977617083),(948,15705268371),(949,2398324455052692160534),(952,120409074057386),(957,117660697346182),(963,98410049232918),(964,121510599155912),(965,120410617782426),(969,136904298930380),(971,990912328974418034),(974,123709890977992),(980,103908211359776),(988,14429692049),(992,10335953035),(996,136354543091917),(998,123709286916241),(1000,12617998490),(1002,13355960682153648021546),(1003,14698381499),(1004,869297544030929050),(1006,856725237389530740534217719834),(1007,15101296841),(1008,12282183825),(1016,136902151209131),(1018,1117015859333177401),(1022,120409141239986),(1032,15033663521),(1033,118761685926023),(1034,103908211286048),(1039,1121520017039089872),(1042,3506368),(1043,14429593735),(1044,118210050842758),(1051,15100256345),(1054,986403780672577675),(1057,1504258906229186574),(1058,106115422896285),(1059,85771571175457),(1063,1441187618577834016),(1074,963870386151342219),(1075,12282159242),(1078,119861331779735),(1080,963870386151374982),(1093,193520556802080),(1098,120960977551547),(1127,1058452027854921882),(1130,127008090284167),(1173,12282183827),(1178,1121523315305357481),(1193,120410617757883),(1194,102816485294234),(1196,12550643854),(1203,117659959222411),(1205,6899906535768877908119),(1210,98416425255046),(1219,1008906378532102201),(1222,15906611372),(1223,14429937811),(1240,120410684416142),(1242,100615649869962),(1244,8486511180284925698087),(1246,12349530259),(1248,12550643862),(1253,126447528566823),(1267,14429905050),(1268,806229005225246854),(1274,53199082445646305766228104),(1275,127005942538378),(1279,123159933321309),(1280,123709689503900),(1281,1117016417008943248),(1282,136902151110825),(1285,1558304301117038618),(1286,136354475982937),(1290,14295900304),(1291,15704219723),(1294,1053965472469172313),(1296,1008921775722152029),(1297,36271648796553706417479720),(1303,9150688559029829476539),(1314,15435751495),(1315,100615851221126),(1317,101167351849095),(1318,12282208403),(1321,16644882537),(1331,846818694760842776950768074774),(1334,3579082717203257483296),(1338,842273747646120104),(1342,1058466323049701515),(1347,12618117945200271351830),(1352,136904298914000),(1353,9150620988537844391975),(1360,1441187618913452080),(1362,9150598490337225965712),(1364,12617998493),(1367,10537279627),(1369,12953542813),(1376,123709555376273),(1385,8634062632474423517318),(1389,1360122824748253222),(1393,103916131229862),(1395,136904298438801),(1396,136904298954897),(1398,100615113023626),(1402,864770297587687439),(1409,106115422855313),(1413,85771571437601),(1417,136902151053457),(1436,15705358383),(1446,1040432681274458250),(1447,12282110087),(1449,100615851229329),(1450,12282208401),(1458,6494010598407284031622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2d34557849b010d 0x1bc413380c9149a 0xddc2c5824b0e6e 0x3c00588250e1a) (w 0x15e022804d012a 0x192a019c03309ad 0x126c01985f900b6 0xa5c12580c30116)) (q (w 0x1340e384d70e1a 0x44007844d001a 0x1cdc00588250b16 0x11402b83770de2) (w 0x2d3c284801c801f 0x3c00585b88023 0x46006863f0022 0x7600680d10c7d))) (q (q (w 0xce00680b70c7d 0xaa4121801700e1 0x5a4245824b03ce 0xac0b1856d0326) (w 0x1743e080390182 0x2d3c00582ab0012 0xcc006800f0c7e 0x23c05d4017803a)) (q (w 0x29a00ec00f0036 0x211c006863f00ee 0x18fc36d801d0136 0x5c008800f001a) (w 0x5c047800e8023 0x126c008c0110066 0x92c1048688802f 0x57c21380c70daa)))) (q (q (q (w 0x154c00b804d038e 0x440058b4f148e 0x46006800f0c7e 0x4400bc08f0099) (w 0x2d543154011801e 0x684267401d8b72 0xe402e800b0db6 0x26f45a780090f82)) (q (w 0xae006863f0022 0xce1cb8837054d 0x28c01582af0562 0x1743e081010182) (w 0x101c00589bd0012 0x2d3c04e8ae7068e 0x3c006863f0022 0xac4377869c8057))) (q (q (w 0x76c02681690146 0x3431f8b4f0556 0x58c2b6816f0b32 0x75c5b24045880e) (w 0x18c05580e50072 0x98c022825f0672 0xd1c015824b04d2 0x445a7809d15ce)) (q (w 0xae007800d0c7e 0x5841ec87cd00e5 0xb2022c4fd09fe 0x11414287cd1402) (w 0x2402e87c10072 0x2d3c5738347137a 0xa1427b8ac0805b 0xdec11d81ba8073))))) (q (q (q (q (w 0xfc15580e4808b 0x11412f80fd0202 0x6c015802d0072 0x2b9c006863f068e) (w 0xae0078011013a 0x40406080a30065 0x92c4fb805d0f82 0x15b402681690562)) (q (w 0x154c1a3840702c6 0x2b9c213800d0c7e 0x9d2019c00b013a 0x92c0af81c7005e) (w 0xcc24d802d0cbe 0xac2268553084e 0x3431f800b15ce 0x5c0078011013a))) (q (q (w 0x13b41d0400b801e 0x3e5a985b8801b 0x1ca407982e308bd 0x5bc2cc80f28023) (w 0x77c2f585e6802f 0xae0058955052a 0x2a016c2a10015 0x754005402f8302)) (q (w 0xe606f800a8067 0x2a01fc0db0015 0xa1c00540458516 0x15e067800a809b) (w 0x2a02dc0d70015 0xa4c0054071851e 0x1de148800a80e7 0x2a045c2950015)))) (q (q (q (w 0x4ec005408f81da 0x25e151800a812b 0x2a04dc2030015 0x5dc005409d83fa) (w 0x2de144800a814f 0x2a05dc7130015 0x74400540c3908a 0x32e1e6800a8193)) (q (w 0x2a067c8cf0015 0x1c3c00540d192b2 0x3660ad800a81af 0x2a06dc83d0015) (w 0xea400540dd87fe 0x39639e800a81bf 0x2a075c7d10015 0x263c00540ed8fb2))) (q (q (w 0x3ee517800a81e7 0x2a085ca750015 0x8e4005410f94fa 0x45e581800a8223) (w 0x2a071c0e30015 0xb94005412b85aa 0x4be120800a825b 0x2a09ccaa90015)) (q (w 0x2acc005413b856e 0x506197800a827b 0x2a0a1c3330015 0x132c00541479382) (w 0x56e238800a829b 0x2a0afc3550015 0x1a0400541678ec2 0x5b644a800a82d7)))))) (q (q (q (q (q (w 0x2a0b8c7d70015 0x157c0054173871a 0x6060cf800a82ef 0x2a0c3c9530015) (w 0x17d4005418b871e 0x63e0fa800a831b 0x2a0c8c6290015 0x1614005415182a2)) (q (w 0x6563fe800a8327 0x2a0cfc5150015 0x7ec00540e181c2 0x68e2e4800a8343) (w 0x2a0d2c5ed0015 0x173400541ab9052 0x3c6078800a835b 0x2a0d7c7710015))) (q (q (w 0xcec00541b3875a 0x6e61f3800a836f 0x2a0e0c2110015 0x25ac0054135826a) (w 0x86010800a838b 0x17da005c22b0015 0x6320e4c6310b3e 0x63207bc26901ee)) (q (w 0x1f5431a41cb8436 0x79c03b41cd8c72 0x484131818c839f 0x3de07b808f02fa) (w 0x5f604781350365 0x6e436d8769063d 0x3d20e8c1b70072 0xd9411740f5836e)))) (q (q (q (w 0x18fa0eac2e30706 0x7440db866b0212 0x19dc0ea866c8213 0x4542ca85d10212) (w 0x74436d86890c7e 0x22084c1b70cd6 0x165427041d5874e 0x18dc0db866b022a)) (q (w 0x75e33b82e30cf6 0x1b6c07f87690419 0x100450541db8072 0x19ac07a81d683bf) (w 0x30c58540f5836e 0xb2c1d3804f0066 0x3d4084833901fe 0x27fc0db871a8187))) (q (q (w 0x30e0ed80c300ae 0x30c33b81b50cf5 0x30e0db866b0c7e 0x6dc33185d9013d) (w 0x14240b1806f0caa 0x40a04fc0c30316 0x142407ac0b1074e 0x19840ef86108213)) (q (w 0x168c1f581b58cce 0x30402b86db02de 0x1152084c1b70212 0xd941ee845109ce) (w 0xddc0d2843d0d5e 0xb8c33684470cf2 0x19ec36d86630cee 0x30c0db809f0212))))) (q (q (q (q (w 0x3e007862a813f 0x13c05480bb01fd 0x27e061806f013e 0x6cc2f381791361) (w 0x1b6c01c802b0372 0x6dc56980d68057 0x8840d981ae8187 0x30c03285e70066)) (q (w 0xae36d80390056 0x19ac38481750741 0x179c06b835f0146 0x1b6c0158003074e) (w 0xae33e8039036e 0x10fa032c3c30379 0x58c2d381f90672 0x792061c1b70cd6))) (q (q (w 0x30c02b802b13fe 0xd9405287088057 0x19dc171866d0c6e 0xae015867c8187) (w 0x6dc33580650185 0x4261fd81208187 0x111c027809701ba 0x30c36d80ff01d6)) (q (w 0x13e04f802b03b6 0x4cc00f80610241 0x37425880450066 0x18c08086db088e) (w 0x76c06181b71616 0xfc02b809f0056 0xae33e804f00b6 0x25407b886701ad)))) (q (q (q (w 0x63c09681c0809f 0x62c02781af0187 0x5f40e28102809f 0x92c097818d041a) (w 0x23c09a40d78b52 0x35c14b80730256 0xac04f806f0cbe 0x25407b89b481af)) (q (w 0x4ae097822281ef 0xa5c0df81d50221 0x1b6c3ac85a90a92 0xfc060806f036e) (w 0x692088c24b00b6 0x4ac0be8111017a 0x6dc06b803f00b6 0x7404f802b009e))) (q (q (w 0x1962015c02b00de 0x73431d409f8d26 0x35e1ac832a817b 0x23e04781ad0211) (w 0x1ca084c297039d 0x3c2088c29702ca 0x3f407f80a30022 0x5bc2cc866b036e)) (q (w 0xc62096c1d1036e 0xd2420f833f061e 0xa9c35a83fd0862 0xac09680c10fba) (w 0x168c2cc858b0cd6 0xddc35784e302de 0x4b60db81d10db6 0xd9409683b90581))))))) (q (q (q (q (q (q (w 0xddc2cc86af09c6 0x74436d866b02de 0x294237412d836e 0x4d60b185d90cd6) (w 0x3f407f83a70171 0x4f45524175836e 0x6ea0c5c339036e 0x26c04987df0e9e)) (q (w 0x3ac07e81751406 0x19720dcc339036e 0x1dc14b82c300d6 0x4d4237823303ce) (w 0x15d42b085d902f6 0x5bc06381630b32 0xac0c581b70cd6 0x543bd406b83b6))) (q (q (w 0x97c08b80f913ea 0x6dc5008a0300c6 0x2be057819880c7 0x17640bd846f008e) (w 0x18c00481b702c6 0x111c0ed812d0056 0x16c01f80570db6 0x440dc406b80d6)) (q (w 0x5bc2cc81d902d6 0x3c41d3897502be 0xb2c07e80ff0146 0x1ac0db866b0056) (w 0x18c0bd80ae8023 0x41422380570056 0x18fc00480470146 0x16c36d816f0b32)))) (q (q (q (w 0x19ac0088039007e 0x210c2fd4011836e 0x3b409040638cae 0x1ae0d683fb011e) (w 0x94c35e81090331 0x2f404f83a70206 0x16f40c981650366 0x1ac36d81db06ee)) (q (w 0x59404f408f8022 0xa5c04581c90d7a 0x16f408181910122 0x1af405e409f86ee) (w 0x22c03b8165052e 0x20a057c3770b7a 0x14c03180af03ce 0xce4035808f013e))) (q (q (w 0x4542e8816f0b16 0x19ac00886db03b6 0xae42fd4083836e 0x23e32b86590ca6) (w 0x23e04782530331 0x36409d817901a1 0x37403581750136 0x4436d84470106)) (q (w 0x25c0c282d080d7 0x440d683fb0242 0x26e50b86b48107 0x19ac0b785a30cea) (w 0x1b6c03580390182 0x23c023409f836e 0x20c33581210266 0xcc02281e701ba))))) (q (q (q (q (w 0x111c00881b70962 0x27c02d80390db6 0x23a057c06b007e 0x54a00fc01f00c2) (w 0x19ac057801f04be 0x12c4019804503ce 0x20c04f803f00b6 0x1b6c0358039088e)) (q (w 0x107a030c63f036e 0x5c1dc84370692 0x28c0b7858b0cd6 0x244049805301de) (w 0x6dc07e80ff03b2 0x111c0ed80610056 0x234219406b8db6 0xa9c12f83fd0146))) (q (q (w 0x19ac3ac82b1108e 0x23602b80c1036e 0x4cc023801f0241 0x79c0228033108e) (w 0x23406e84b10cbe 0x15c01f805b0106 0x18fc335802b00d6 0x76c0b7859900c2)) (q (w 0x6dc36d8011088e 0x7e08c80088023 0x392015c0d70cb9 0xac423824b0f52) (w 0x6cc0a38151025e 0xce4037809510ce 0x1b6c1bb86af01ea 0xae04581b70022)))) (q (q (q (w 0x3d401582cb0381 0x2a405d402b8022 0x42015c0110056 0x3dc045802b0186) (w 0xce008802b01ea 0x7042a483a701cd 0x219c12f8249108e 0x4ac0be801f0496)) (q (w 0x15c01f805b0eb2 0x111c0d280330182 0x6dc015804f0db6 0xfda008c01100de) (w 0x154c008401f8f3a 0xae12587868023 0x7dc4dc8ae70c2d 0x12da019c0110252))) (q (q (w 0x1bc40d440458252 0x13e029804786ee 0x18633a8a870d19 0x1ae13481370319) (w 0x6340a2811d02a9 0x20e008870d0496 0x1a2046c7f10299 0x23e07f80fd0032)) (q (w 0x25632a85791115 0x56204fc2ed0479 0x14c03b829709ae 0x2b401481030132) (w 0x2a602e88648133 0xa5c023832515e9 0x81c0c9807702ca 0x1a44f440af860e)))))) (q (q (q (q (q (w 0xf0c17440bd8022 0x19541ac86c50696 0x59403f40c3873a 0x6440b2804e80ff) (w 0x6c2027c29700e6 0x261a068c19302ca 0xedc02982df01aa 0x32408180950e1a)) (q (w 0x4400480ad02e6 0x2560b785ab0b16 0x11d40b0819b00e9 0xeac1b583310612) (w 0x1d606d83f90eb6 0x3264ff81e50cf9 0x124053803b00ea 0x17408180070326))) (q (q (w 0x1d743dc8011012a 0x40a01dc66b0936 0x240488173004e 0x2a424d80110282) (w 0x4c2013c03b073a 0x64c1038049823e 0x9c00280758282 0xec1ce849b0152)) (q (w 0x2f40a040278022 0x69c57a403b8022 0x10fc18380470646 0x1134272819302ca) (w 0x9c008803b000e 0x124057403b8936 0xec00180050326 0x9e00880270936)))) (q (q (q (w 0x30c0e3804f09ad 0x3fa01dc0990cd6 0xec004804980be 0xee013801102ee) (w 0xec027cb390021 0x314335403b804e 0x22c00380bc812b 0x9c0d881650326)) (q (w 0x266008803b060e 0x264002830701a1 0x9e00880270076 0x32201dc88b0cf9) (w 0x2be01c809980ae 0x71c0a54027804e 0x14c0ac8053016a 0x2d606380b50d96))) (q (q (w 0x2b8c0918adb0cbd 0x22c03b813b02ca 0x2abc02e8103031e 0x1dc053810a80bb) (w 0x197c086829700e6 0x15442ba805d060e 0x9c0358009018e 0x1b0c32f405d8022)) (q (w 0x2ac122824b00d7 0x52c32f4073813a 0x74c081830700a6 0x15d4039805d0162) (w 0x1760138011018e 0x9c02e80830cbd 0x52c031865080e7 0x40c0e98053060e))))) (q (q (q (q (w 0x2d42c580730162 0x4402e816f018e 0x61a013c0af004e 0x24c0b981af091a) (w 0x44071800912ea 0x3f407f80190036 0x11c0b2819280bb 0x3fc029865f038e)) (q (w 0x6c040865480c7 0x1d4c50e4073880e 0x19dc53380470936 0x7ac0398113038e) (w 0xd3409281270252 0x18c03e84d1046a 0x5bc06385990ac2 0x28c31f84070036))) (q (q (w 0x17407f805301fa 0x18e013805d8022 0x18a039c0570c55 0x760138073003a) (w 0x4400e861f0061 0xc630f8010804f 0x740d580590ca1 0x2fc2844059804e)) (q (w 0x74008870d0fea 0x11a00ec059004e 0xc1c02983250222 0x2c4081865f03a6) (w 0x2bc0138011003a 0x74039805c803b 0x9c495800e804f 0x22007c01d00e6)))) (q (q (q (w 0x5dc004401d8d76 0x19ac1e183a0804f 0x176048814080b3 0x27a031c0b9000e) (w 0x1ce059805b0072 0x78c21483c30369 0x2060b785ab0b46 0x9a020c0410325)) (q (w 0x7406f408381e6 0x272c181401d801e 0x16ac4ff835304e2 0x10fc063855102de) (w 0x76079801c813b 0x2560b780950cf9 0xfc4023401d803a 0x14c11383b9029e))) (q (q (w 0x64c0b2875d0022 0x7400280b30206 0xf1a04fc00f00de 0x19ac21f849b048e) (w 0x74024809f00de 0x1403a800f0022 0x1bc008801d0006 0x27e05d801d801e)) (q (w 0xe400880570139 0x209c037801d00e6 0x19b2039c00f013e 0x202032c2a700ca) (w 0x19ac4ff80650936 0x30401c805700e6 0x76007806f003a 0x3c032c13d1021)))))))) (q (q (q (q (q (q (q (w 0x45c090400f803a 0x1d200ec1ad1626 0x279c04140418082 0x594107804680e7) (w 0x25d402980478116 0x5dc00880fd01fe 0x17ec57a86a480eb 0xa5c25780818ca2)) (q (w 0x5bc2c580090302 0x1cc008849b060e 0x1a408140738fc2 0x1f8403980070156) (w 0x207a039c01100ea 0xf542228309142a 0x213c355844a80eb 0x58c31f85750b86))) (q (q (w 0x4403a8467018e 0x92c1ca4075801e 0x1d610f80748107 0x5ec063857500d5) (w 0x1d6008807500d7 0x18fa04fc0790c7d 0x10408140ab909e 0x4403980750172)) (q (w 0x1c02e80fc80eb 0x1e03980750022 0x1f0402ec0870cbd 0x31c2a8816f0b16) (w 0x1cc00481630b86 0x1e003892b0022 0x1c0248003011d 0x33433940038022)))) (q (q (q (w 0x5bc2c581970c6a 0xd5c3e6801f0702 0x574028807b0692 0x77458982d30f92) (w 0x1f409e817700a6 0x3ac01681210126 0x9c079866b019e 0x3c07e80ff0032)) (q (w 0x9c07983d100de 0x3fc00c806f0022 0x2b4020400781fa 0x3f407f806f0022) (w 0x440038063000e 0x3f407f801900de 0x14c0238010800f 0x3fc00c87c112ea))) (q (q (w 0x22200fc00701fa 0x211c4c6849905b6 0x10c256819d0cbe 0x44034802f006e) (w 0x7c07e80ff0032 0xe003800301d6 0x20942c5801f00b9 0x58c2e180c70aa2)) (q (w 0xe00380030022 0x14c421940078176 0x19ac05180170772 0x1c02f88270202) (w 0xe402b849b1402 0x1aa00bc00f0006 0x5c0088007169e 0x15d40748aa0803f))))) (q (q (q (q (w 0x187406382a7038e 0x5ec32f82b1080e 0x5c00f80bb169e 0xe402b80c10022) (w 0x2ac04040178006 0x162c2ba80670142 0x3c24d8825018e 0x5c00180570022)) (q (w 0x197c0418a4a803f 0x1c00f80b10202 0x5c001805700ce 0x72c122401f8022) (w 0x197c08d8394804f 0x7c016c05700ce 0x5e0018011002e 0x213c41387dd0cd5))) (q (q (w 0x31c2d185750176 0x30401c865f104a 0x101c04d82b0803f 0x197c41285a3003e) (w 0x2bb402b80390182 0xc02d803f0022 0xf54409401f802e 0x15941af802f8eb2)) (q (w 0x168c2ba80ab0012 0x3040078825018e 0x5c01c805b007e 0x15c00f80670022) (w 0x2d3401340378006 0x20c001805b007e 0x1a3c05d80b1005e 0xc01c805b0182)))) (q (q (q (w 0x19c01b800f0022 0x5c0018057003e 0x5c00f802c802f 0x6f200bc0030022) (w 0x55c156866b0772 0x23200fca0100de 0x7c2528121012e 0x1bc00e81ad00ae)) (q (w 0x5c00780030072 0x5bc2cc8060802f 0x209c080866b0146 0xc01c800700be) (w 0x1bd4501401f802e 0x280400f80070072 0xc02b8039001e 0x2dc3f84003802e))) (q (q (w 0xbe40878746800f 0x50a007c0390312 0x15c05481d9000a 0xc008862b0b72) (w 0x5e0018020800b 0x6c3a388150301 0x22c029807e803f 0x14cc008810300ee)) (q (w 0x197c0e3801b0052 0x264001849b0022 0x6c32f8011003e 0x4200fc003001e) (w 0xa5c32f811309ae 0x156c56d4021832a 0x8431b89b904a6 0x197c00881af02ca)))))) (q (q (q (q (q (w 0x9e01c80588043 0x764013876b0c6d 0x197c01081e70122 0x3f405180390022) (w 0x7e00f849b0072 0x44c00880350c7d 0x26e409f40218cbe 0x4432f80210c6e)) (q (w 0x18ac064402189da 0x7c24d802100ae 0x197c00d861e803f 0x9e00f80218022) (w 0x126c02a81130061 0x197c00f80270cd6 0x1404536401f8022 0xb741fe8789050a))) (q (q (w 0xb5c3cb82fb0f16 0x4401c81890592 0x8a013c01b0006 0x1a8c39087370f72) (w 0x15b42b886890b4a 0x8e00d86c314da 0x8c014c2530c7d 0x7c33e8011004e)) (q (w 0x7c0088b390cbe 0xf0c01485828047 0x8c33580050cfa 0x8e00f80110cbe) (w 0x1438640218042 0x7c011817b0042 0x42002c65f0022 0xcc11a401f80f2)))) (q (q (q (w 0x44052854d020e 0x10940638561080e 0x126c32f801f04a6 0x21c2010c63f000a) (w 0xc432f40238092 0x16d2014c021004f 0x41c052861705c6 0xa5c5498139080e)) (q (w 0x15b42b08169046a 0x101c0528163018e 0x126c0bd865f0022 0x8631f80210052) (w 0x840b981d9013d 0x1e5a014c0390022 0x23a016c00305ea 0x70c075402f92ce))) (q (q (w 0x1b52018c2970d12 0x2ba41fe803104a6 0x197c57382b1038e 0xa4002816f0b46) (w 0x160088021003e 0x19c02b802f028d 0x4400f801b000a 0x6e01380058c7e)) (q (w 0x4e415881830061 0x58c2b68169052e 0x6c008816f0b46 0x5ec01480210cbe) (w 0x4a002c017000a 0x1e2c1304013868e 0x5e00182d70312 0x105c0d7824f02cd))))) (q (q (q (q (w 0xc5c24681f3004a 0xb8c1d7401b8912 0x16440528525065a 0x10fc1e382830b4e) (w 0x14cc0ad80090092 0x61c06583fd06be 0x4401c801b02da 0x1bc3358003027a)) (q (w 0x3c116401b800a 0x1d3c0708022803f 0xe40cf817107a2 0x14001806f0022) (w 0x169c445800a8043 0x27fc0378163013a 0x126c09e8011001e 0x272012c003000a))) (q (q (w 0x126c012801b003a 0x1409e806f0022 0x19dc1c5867a8037 0xe4006866a804f) (w 0x283424d8027043a 0x4400d80250cd6 0x5a006c005027a 0x29c07640178072)) (q (w 0x24d446a81430242 0x6e00181a10022 0x1c8407f80530079 0x6c1dc84290b4e) (w 0x6e09e801713fe 0x222c2d3859d02fd 0x5c4ff801b0182 0x3404a867d027a)))) (q (q (q (w 0x340088b39000a 0x624510803a8037 0x1b7430040258072 0x27fc1c8888b0016) (w 0x58c2d3813d004a 0x1434483770dbe 0x3400d80030022 0x29412b804a8017)) (q (w 0x283433580030b12 0xc42005c01b0016 0x280415683b9148a 0xf4405285950072) (w 0x7c3358013022a 0x1409e80110936 0x5c116400d8006 0xd1c1e840138006))) (q (q (w 0x1400980110072 0x259c00c8142802f 0xc00880fd01fe 0xb1a00cc00500de) (w 0xac038401b9446 0x6fc00d401f859e 0x25c0908149140a 0xc440368385003e)) (q (w 0x58c2e181ad09ca 0x10d41a481150b2a 0xc84052817f07fa 0x7415683b90f26) (w 0x280400c80c1000e 0x19ac1b98725002e 0x34002813d0026 0x2a4431184328027))))))) (q (q (q (q (w 0x7a00bc00307aa 0x1c258804d014a 0x19ac00c803900b6 0x340098447002e) (w 0xb2003c0050006 0x95c069400d8072 0x14c0dd81e7069a 0x3f407f80a310da)) (q (w 0x421a83490866 0x1a2424186748027 0x2ec059810100a6 0x2141a480fb0026) (w 0x10cc1408435079e 0x4424d800d0002 0x1400183770dbe 0x294c274400d800e))) (q (q (w 0x10d41dc83490d1a 0x58c00780010866 0x3400380050006 0x27d2000c00d009e) (w 0x68c00a812103ba 0x45c02f81310202 0xe405d8a011406 0x4424d8019007e)) (q (w 0x360028003027a 0x14c011807d032d 0x19ac07f83d1074a 0x1a12007c34900de) (w 0x4840d18165008a 0x544fa81bf03ba 0x280c08b805f0202 0x440028003027a)))) (q (q (w 0x240038001001a 0x3c001c03f00b6 0x4541bb85230dbe 0xe04177800d0022) (w 0x4f40108a0105ba 0x1400380010f92 0xe45008002800f 0x409e80070032)) (w 0x18fc0058001800a 0x14032800500de 0x14037863f0002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h62 h76 h79 h80 h95 h97 h103 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1277,Z2333,Z3909⟩,⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4155⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1838 98),(R Z3121 u123 123),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1069,Z2117,Z3661,Z1069⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1331 82),(R u63 (R u39 Z2396 39) 63),Z4019⟩,⟨(R (R Z509 u66 66) u76 76),Z1527,(R (R u119 (R Z2855 u103 103) 119) u120 120),(R (R Z509 u66 66) u76 76)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1905,Z3328,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1126,(R Z2191 u59 59),Z3738,Z1126⟩⟩,⟨⟨(R u65 Z232 65),(R Z1388 u95 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4050⟩,⟨Z618,(R Z1628 u31 31),Z2946,Z618⟩,⟨(R Z964 u81 81),(R (R u39 Z1979 39) u55 55),Z3506,(R Z964 u81 81)⟩,⟨(R u56 Z1186 56),Z2229,Z3823,(R u56 Z1186 56)⟩⟩,⟨⟨Z332,Z1421,Z2636,Z4114⟩,⟨Z663,(R u39 Z1751 39),(R (R Z3016 u114 114) u126 126),Z663⟩,⟨(R u82 Z1012 82),Z2067,Z3579,(R u82 Z1012 82)⟩,⟨(R Z1231 u120 120),(R Z2275 u76 76),Z3866,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1286 u81 81),Z2359,(R (R Z3917 u62 62) u126 126)⟩,⟨(R u65 Z434 65),Z1481,(R u119 Z2738 119),(R (R Z4161 u62 62) u126 126)⟩,⟨(R u12 Z790 12),Z1852,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u12 Z790 12)⟩,⟨Z1076,(R u34 Z2128 34),Z3684,Z1076⟩⟩,⟨⟨(R u12 Z159 12),Z1341,Z2458,Z4028⟩,⟨Z532,Z1534,(R u56 (R Z2880 u55 55) 56),Z532⟩,⟨Z935,(R u34 Z1922 34),Z3339,Z935⟩,⟨(R (R Z1153 u31 31) u55 55),Z2198,Z3760,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4059⟩,⟨(R Z639 u15 15),Z1643,(R (R Z2959 u123 123) u125 125),(R Z639 u15 15)⟩,⟨Z970,Z2011,Z3538,Z970⟩,⟨(R u56 Z1192 56),(R u12 Z2239 12),Z3830,(R u56 Z1192 56)⟩⟩,⟨⟨(R Z349 u103 103),Z1429,(R u56 Z2652 56),Z4122⟩,⟨Z687,Z1780,Z3086,Z687⟩,⟨Z1027,(R Z2086 u33 33),Z3596,Z1027⟩,⟨Z1236,(R Z2300 u61 61),Z3882,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R Z2378 u126 126),Z3950⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),(R Z2751 u125 125),(R u65 Z446 65)⟩,⟨(R u12 Z795 12),(R u39 Z1867 39),(R u63 (R u56 Z3272 56) 63),(R u12 Z795 12)⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3716,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1363 u31 31) u59 59),(R (R Z2482 u111 111) u128 128),Z4035⟩,⟨(R u79 Z555 79),(R Z1549 u126 126),(R u56 (R Z2884 u55 55) 56),(R u79 Z555 79)⟩,⟨Z948,(R u98 Z1942 98),Z3433,Z948⟩,⟨Z1158,(R Z2218 u111 111),Z3774,Z1158⟩⟩,⟨⟨(R Z298 u66 66),Z1399,(R (R Z2615 u55 55) u59 59),Z4068⟩,⟨(R u79 Z648 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2963 u125 125),(R u79 Z648 79)⟩,⟨(R u82 Z998 82),(R u56 Z2028 56),Z3543,(R u82 Z998 82)⟩,⟨Z1210,Z2252,Z3837,Z1210⟩⟩,⟨⟨(R Z400 u80 80),(R Z1443 u76 76),(R Z2671 u50 50),Z4128⟩,⟨(R Z720 u80 80),(R (R Z1795 u97 97) u103 103),(R Z3094 u59 59),(R Z720 u80 80)⟩,⟨Z1043,Z2096,Z3617,Z1043⟩,⟨Z1248,Z2320,Z3886,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1319 82),(R u63 Z2385 63),Z3956⟩,⟨(R u65 Z452 65),Z1501,(R (R (R Z2805 u114 114) u120 120) u126 126),(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1887,Z3318,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3722,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1369,(R (R Z2487 u80 80) u128 128),Z4044⟩,⟨(R Z562 u76 76),Z1606,(R (R Z2933 u59 59) u61 61),(R Z562 u76 76)⟩,⟨Z953,(R u98 Z1949 98),Z3495,Z953⟩,⟨(R u119 Z1171 119),Z2223,Z3800,(R u119 Z1171 119)⟩⟩,⟨⟨(R u39 Z316 39),(R u12 Z1406 12),Z2623,Z4074⟩,⟨(R u79 Z657 79),(R u98 Z1736 98),(R (R Z2991 u50 50) u62 62),(R u79 Z657 79)⟩,⟨(R u82 Z1008 82),(R (R Z2058 u103 103) u120 120),Z3574,(R u82 Z1008 82)⟩,⟨Z1216,Z2261,Z3858,Z1216⟩⟩,⟨⟨(R Z404 u80 80),Z1447,(R (R Z2699 u114 114) u120 120),Z4136⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1827 98),Z3117,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1058,Z2109,Z3632,Z1058⟩,⟨Z1265,(R (R Z2326 u111 111) u125 125),Z3902,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,Z2338,Z3912⟩,⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4156⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1070 u81 81),(R u34 Z2119 34),Z3680,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R u63 (R u39 Z2399 39) 63),Z4023⟩,⟨Z512,Z1528,(R u56 Z2872 56),Z512⟩,⟨Z917,(R u34 Z1906 34),Z3333,Z917⟩,⟨Z1129,(R Z2193 u59 59),Z3739,Z1129⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4054⟩,⟨Z628,(R Z1629 u31 31),Z2947,Z628⟩,⟨(R Z965 u81 81),(R (R u39 Z1982 39) u55 55),Z3517,(R Z965 u81 81)⟩,⟨(R u56 Z1189 56),(R u12 Z2230 12),Z3826,(R u56 Z1189 56)⟩⟩,⟨⟨(R u79 Z334 79),Z1424,(R u119 Z2639 119),Z4115⟩,⟨Z664,(R u39 Z1763 39),(R (R Z3017 u114 114) u126 126),Z664⟩,⟨Z1021,Z2068,Z3589,Z1021⟩,⟨(R Z1232 u120 120),Z2276,Z3875,(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R Z1287 u81 81),Z2368,Z3944⟩,⟨(R u65 Z437 65),Z1490,(R u119 Z2739 119),(R (R Z4166 u62 62) u126 126)⟩,⟨Z791,(R u39 Z1854 39),(R u63 (R u56 Z3269 56) 63),Z791⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3686,(R u18 Z1081 18)⟩⟩,⟨⟨Z173,Z1343,Z2459,Z4031⟩,⟨(R u79 Z550 79),Z1538,(R u56 (R Z2881 u55 55) 56),(R u79 Z550 79)⟩,⟨Z937,(R u98 Z1932 98),Z3341,Z937⟩,⟨(R (R Z1154 u31 31) u55 55),Z2200,Z3762,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z276,Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4060⟩,⟨(R u79 Z645 79),(R (R Z1653 u80 80) u95 95),(R (R Z2960 u123 123) u125 125),(R u79 Z645 79)⟩,⟨(R u18 Z972 18),(R u56 (R u39 Z2019 39) 56),Z3539,(R u18 Z972 18)⟩,⟨(R u56 Z1197 56),(R u12 Z2242 12),Z3832,(R u56 Z1197 56)⟩⟩,⟨⟨Z378,Z1433,(R u56 Z2653 56),(R (R Z4123 u62 62) u126 126)⟩,⟨Z707,Z1781,Z3091,Z707⟩,⟨Z1037,Z2091,Z3613,Z1037⟩,⟨Z1239,(R Z2302 u61 61),Z3883,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1299 18),(R Z2379 u126 126),Z3951⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2753,(R u65 Z447 65)⟩,⟨(R u12 Z796 12),(R u39 Z1868 39),(R u63 (R u56 Z3273 56) 63),(R u12 Z796 12)⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),Z3718,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1364 u31 31) u59 59),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4039⟩,⟨(R u79 Z556 79),(R Z1550 u126 126),Z2912,(R u79 Z556 79)⟩,⟨Z949,(R u98 Z1943 98),Z3437,Z949⟩,⟨(R u119 Z1162 119),(R (R Z2219 u111 111) u123 123),Z3787,(R u119 Z1162 119)⟩⟩,⟨⟨Z300,(R u12 Z1400 12),(R (R Z2616 u55 55) u59 59),Z4069⟩,⟨Z650,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z650⟩,⟨(R u82 Z999 82),(R u56 Z2031 56),Z3553,(R u82 Z999 82)⟩,⟨Z1211,Z2254,Z3847,Z1211⟩⟩,⟨⟨(R Z401 u80 80),(R Z1444 u76 76),Z2681,Z4131⟩,⟨(R Z721 u80 80),Z1799,(R Z3096 u59 59),(R Z721 u80 80)⟩,⟨(R Z1048 u17 17),Z2102,Z3618,(R Z1048 u17 17)⟩,⟨(R Z1259 u17 17),(R (R Z2323 u111 111) u125 125),Z3896,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R u63 Z2388 63),Z3959⟩,⟨(R u12 Z460 12),Z1502,(R u127 (R u119 Z2843 119) 127),(R u12 Z460 12)⟩,⟨(R u82 Z906 82),Z1898,Z3321,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),Z3724,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1370,Z2488,Z4045⟩,⟨(R u12 Z571 12),Z1617,(R (R Z2934 u59 59) u61 61),(R u12 Z571 12)⟩,⟨Z960,(R u98 Z1950 98),Z3496,Z960⟩,⟨(R u119 Z1174 119),Z2224,Z3803,(R u119 Z1174 119)⟩⟩,⟨⟨(R u39 Z319 39),(R u12 Z1410 12),(R u119 Z2627 119),Z4076⟩,⟨(R u79 Z658 79),(R u98 Z1739 98),Z2994,(R u79 Z658 79)⟩,⟨(R u82 Z1009 82),(R (R Z2060 u103 103) u120 120),Z3575,(R u82 Z1009 82)⟩,⟨Z1222,Z2266,Z3860,Z1222⟩⟩,⟨⟨(R Z405 u80 80),Z1452,Z2700,Z4139⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1059,(R Z2112 u97 97),Z3637,Z1059⟩,⟨Z1268,(R (R Z2328 u111 111) u125 125),Z3903,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),Z2356,Z3913⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u12 Z788 12),(R u98 Z1840 98),(R Z3123 u128 128),(R u12 Z788 12)⟩,⟨(R Z1072 u81 81),(R u34 Z2122 34),Z3682,(R Z1072 u81 81)⟩⟩,⟨⟨Z139,(R u82 Z1334 82),Z2435,Z4024⟩,⟨(R u12 Z522 12),Z1529,(R u56 Z2873 56),(R u12 Z522 12)⟩,⟨Z922,(R u34 Z1910 34),Z3335,Z922⟩,⟨Z1141,(R Z2195 u59 59),Z3756,Z1141⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),Z2525,Z4055⟩,⟨Z637,(R Z1630 u31 31),Z2948,Z637⟩,⟨(R Z966 u81 81),(R (R u39 Z1983 39) u55 55),Z3524,(R Z966 u81 81)⟩,⟨Z1190,(R u12 Z2232 12),Z3828,Z1190⟩⟩,⟨⟨(R u79 Z340 79),Z1425,(R Z2644 u123 123),Z4118⟩,⟨Z669,(R u39 Z1764 39),Z3071,Z669⟩,⟨Z1023,Z2076,Z3591,Z1023⟩,⟨(R Z1233 u120 120),(R Z2297 u61 61),Z3880,(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,Z2370,Z3945⟩,⟨(R u65 Z440 65),(R Z1494 u95 95),(R u119 Z2742 119),(R (R Z4167 u62 62) u126 126)⟩,⟨Z793,(R u39 Z1855 39),(R u63 Z3270 63),Z793⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3688,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1344,Z2460,(R (R Z4033 u62 62) u126 126)⟩,⟨(R u79 Z551 79),Z1540,(R u56 (R Z2882 u55 55) 56),(R u79 Z551 79)⟩,⟨(R Z938 u17 17),(R u98 Z1936 98),Z3392,(R Z938 u17 17)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2205,Z3763,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z282,Z1395,Z2594,Z4063⟩,⟨(R u79 Z646 79),(R (R Z1654 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),(R u79 Z646 79)⟩,⟨(R u18 Z985 18),(R u39 Z2020 39),Z3540,(R u18 Z985 18)⟩,⟨(R u56 Z1200 56),(R u12 Z2243 12),Z3833,(R u56 Z1200 56)⟩⟩,⟨⟨Z383,Z1438,(R u56 Z2654 56),Z4124⟩,⟨(R Z718 u80 80),Z1792,(R Z3092 u59 59),(R Z718 u80 80)⟩,⟨Z1038,Z2093,Z3614,Z1038⟩,⟨Z1242,Z2307,Z3884,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1303 18),(R Z2380 u126 126),Z3952⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),(R u56 Z2756 56),(R u65 Z449 65)⟩,⟨Z797,(R Z1877 u33 33),(R u63 Z3274 63),Z797⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3719,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u59 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4040⟩,⟨(R u79 Z557 79),(R Z1551 u126 126),Z2922,(R u79 Z557 79)⟩,⟨Z951,(R u98 Z1944 98),Z3445,Z951⟩,⟨(R u119 Z1165 119),(R (R Z2221 u111 111) u123 123),Z3789,(R u119 Z1165 119)⟩⟩,⟨⟨(R u39 Z307 39),Z1401,(R (R Z2619 u55 55) u59 59),Z4070⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2965,Z652⟩,⟨(R u82 Z1000 82),Z2052,Z3560,(R u82 Z1000 82)⟩,⟨Z1213,Z2255,Z3849,Z1213⟩⟩,⟨⟨Z402,(R Z1445 u76 76),Z2682,(R (R Z4132 u62 62) u126 126)⟩,⟨(R Z723 u80 80),(R u34 Z1813 34),Z3111,(R Z723 u80 80)⟩,⟨Z1051,Z2103,Z3619,Z1051⟩,⟨Z1262,(R Z2324 u111 111),Z3900,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1325 82),(R u63 (R u39 Z2390 39) 63),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u12 Z472 12),Z1503,(R u127 (R u119 Z2847 119) 127),(R u12 Z472 12)⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u103 103),Z3325,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2170,Z3733,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1375,Z2499,Z4048⟩,⟨(R u12 Z588 12),Z1618,(R (R Z2935 u59 59) u61 61),(R u12 Z588 12)⟩,⟨Z961,(R u39 Z1965 39),Z3498,Z961⟩,⟨(R Z1176 u95 95),(R u12 Z2227 12),Z3806,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z328 79),(R u12 Z1413 12),(R u119 Z2632 119),Z4077⟩,⟨(R u79 Z659 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2995,(R u79 Z659 79)⟩,⟨(R u82 Z1010 82),(R (R Z2062 u103 103) u120 120),Z3577,(R u82 Z1010 82)⟩,⟨Z1225,(R Z2271 u76 76),Z3861,Z1225⟩⟩,⟨⟨Z406,Z1464,Z2706,(R (R Z4140 u62 62) u126 126)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1063,(R Z2114 u97 97),Z3639,Z1063⟩,⟨Z1273,Z2329,Z3907,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1285 u81 81),Z2357,Z3916⟩,⟨(R u1 Z426 1),Z1479,(R (R Z2726 u55 55) u61 61),Z4160⟩,⟨(R u12 Z789 12),(R u98 Z1841 98),(R u63 Z3235 63),(R u12 Z789 12)⟩,⟨(R Z1074 u81 81),(R u34 Z2125 34),Z3683,(R Z1074 u81 81)⟩⟩,⟨⟨(R u12 Z146 12),Z1337,Z2456,Z4025⟩,⟨Z528,Z1532,(R u56 Z2874 56),Z528⟩,⟨Z934,(R u34 Z1916 34),Z3337,Z934⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2196 u59 59),Z3758,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4056⟩,⟨Z638,(R Z1631 u31 31),Z2958,Z638⟩,⟨(R Z967 u81 81),(R (R u39 Z1984 39) u55 55),Z3536,(R Z967 u81 81)⟩,⟨(R u56 Z1191 56),(R u12 Z2233 12),Z3829,(R u56 Z1191 56)⟩⟩,⟨⟨(R u79 Z343 79),Z1427,Z2647,Z4119⟩,⟨Z671,(R u39 Z1765 39),Z3085,Z671⟩,⟨Z1025,Z2080,Z3593,Z1025⟩,⟨Z1235,(R Z2299 u61 61),Z3881,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1290 18),(R Z2376 u126 126),Z3946⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z2745,(R u65 Z443 65)⟩,⟨(R u12 Z794 12),(R u39 Z1866 39),(R u63 Z3271 63),(R u12 Z794 12)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3697,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1355,Z2472,Z4034⟩,⟨Z554,(R Z1548 u126 126),(R u56 (R Z2883 u55 55) 56),Z554⟩,⟨(R Z941 u17 17),(R u98 Z1938 98),Z3432,(R Z941 u17 17)⟩,⟨Z1156,(R (R Z2217 u111 111) u123 123),Z3765,Z1156⟩⟩,⟨⟨(R Z296 u66 66),(R u12 Z1397 12),Z2604,(R (R Z4064 u62 62) u126 126)⟩,⟨(R u79 Z647 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2962 u123 123),(R u79 Z647 79)⟩,⟨(R u82 Z997 82),(R u56 (R u39 Z2021 39) 56),Z3542,(R u82 Z997 82)⟩,⟨(R u56 Z1202 56),Z2250,Z3835,(R u56 Z1202 56)⟩⟩,⟨⟨Z389,(R Z1441 u76 76),(R u56 Z2664 56),Z4127⟩,⟨(R Z719 u80 80),(R (R Z1794 u97 97) u103 103),(R Z3093 u59 59),(R Z719 u80 80)⟩,⟨Z1039,Z2094,Z3616,Z1039⟩,⟨Z1247,Z2309,Z3885,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1316 82),(R Z2381 u126 126),Z3955⟩,⟨(R u65 Z450 65),Z1500,(R u56 Z2757 56),(R u65 Z450 65)⟩,⟨(R u18 Z891 18),Z1886,Z3317,(R u18 Z891 18)⟩,⟨(R u82 Z1114 82),(R u98 Z2158 98),Z3721,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4041⟩,⟨Z558,(R Z1552 u126 126),Z2932,Z558⟩,⟨Z952,(R u98 Z1948 98),Z3488,Z952⟩,⟨Z1167,(R (R Z2222 u111 111) u123 123),Z3799,Z1167⟩⟩,⟨⟨(R u39 Z310 39),(R u12 Z1404 12),(R (R Z2620 u55 55) u59 59),Z4073⟩,⟨(R u79 Z656 79),(R u98 Z1735 98),(R (R Z2990 u50 50) u62 62),(R u79 Z656 79)⟩,⟨(R u82 Z1007 82),Z2055,Z3572,(R u82 Z1007 82)⟩,⟨Z1214,Z2257,Z3854,Z1214⟩⟩,⟨⟨(R Z403 u80 80),(R Z1446 u76 76),(R (R Z2696 u114 114) u120 120),Z4135⟩,⟨(R u79 Z761 79),(R u98 Z1826 98),Z3113,(R u79 Z761 79)⟩,⟨Z1057,Z2106,Z3620,Z1057⟩,⟨Z1264,(R (R Z2325 u111 111) u125 125),Z3901,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1329 82),(R u63 Z2394 63),Z4017⟩,⟨(R (R Z507 u66 66) u76 76),Z1508,(R u127 (R u119 Z2850 119) 127),(R (R Z507 u66 66) u76 76)⟩,⟨(R u82 Z910 82),(R (R Z1901 u97 97) u103 103),Z3327,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),Z2179,Z3735,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1381,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4049 u62 62) u126 126)⟩,⟨(R u12 Z590 12),Z1620,(R (R Z2938 u59 59) u61 61),(R u12 Z590 12)⟩,⟨Z963,(R u39 Z1971 39),Z3505,Z963⟩,⟨Z1182,Z2228,Z3808,Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R u12 Z1414 12),(R u119 Z2633 119),(R (R Z4078 u62 62) u126 126)⟩,⟨(R u79 Z660 79),Z1746,(R (R Z3012 u114 114) u126 126),(R u79 Z660 79)⟩,⟨(R u82 Z1011 82),Z2064,Z3578,(R u82 Z1011 82)⟩,⟨(R Z1230 u120 120),(R Z2273 u76 76),Z3864,(R Z1230 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),Z2710,Z4153⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1064,(R Z2115 u97 97),Z3641,Z1064⟩,⟨Z1274,Z2331,Z3908,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
