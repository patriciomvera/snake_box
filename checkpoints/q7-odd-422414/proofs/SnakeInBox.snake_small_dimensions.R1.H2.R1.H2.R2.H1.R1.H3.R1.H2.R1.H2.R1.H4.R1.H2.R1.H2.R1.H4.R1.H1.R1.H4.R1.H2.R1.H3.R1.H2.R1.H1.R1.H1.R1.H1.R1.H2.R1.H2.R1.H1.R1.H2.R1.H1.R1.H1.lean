import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1142521 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1414162721943142426) (lf 13429734148749316948012) (lf 141838208024582)) (node (lf 10134659219) (lf 14027399367) (lf 1139544861982818492) (lf 10134659219)) (node (lf 6912548903) (lf 132506252353681) (lf 3293509) (lf 6912548903)) (node (lf 26941189333009) (lf 139103322218701) (lf 3473791) (lf 26941189333009))) (node (node (lf 2885787659) (lf 68723570810909) (lf 132507057856689) (lf 2885787659)) (node (lf 32437539397651) (lf 120410416439435) (lf 3227907) (lf 32437539397651)) (node (lf 12416589993) (lf 7852499029) (lf 3490145) (lf 12416589993)) (node (lf 106114751783057) (lf 15101296848) (lf 131953073193006) (lf 106114751783057))) (node (node (lf 918828892453707914) (lf 139100905906333) (lf 2007157) (lf 918828892453707914)) (node (lf 14698373275) (lf 52232238784583) (lf 3309861) (lf 14698373275)) (node (lf 129205167055019) (lf 14564360392) (lf 3457387) (lf 129205167055019)) (node (lf 7717937171) (lf 128108608643239) (lf 1884262) (lf 7717937171))) (node (node (lf 11745222791) (lf 1679561) (lf 206716776906856) (lf 11745222791)) (node (lf 6509830173) (lf 62127843434513) (lf 3473719) (lf 6509830173)) (node (lf 1433647) (lf 68725987057755) (lf 3375481) (lf 1433647)) (node (lf 9002857885867424759956) (lf 59930565173291) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1105927) (lf 102816283967642) (lf 132507057873069) (lf 1105927)) (node (lf 12013756563) (lf 15638143177) (lf 8658067569) (lf 12013756563)) (node (lf 96218610196615) (lf 63228026183699) (lf 3342667) (lf 96218610196615)) (node (lf 62125695688721) (lf 139103053652125) (lf 95667175669776) (lf 62125695688721))) (node (node (lf 2885902347) (lf 139101174472891) (lf 132506990543024) (lf 2885902347)) (node (lf 50031738707979) (lf 1053962173263995018) (lf 3416479) (lf 50031738707979)) (node (lf 1400875) (lf 14832836821) (lf 3342691) (lf 1400875)) (node (lf 132503030833297) (lf 194620672491619) (lf 128655343566906) (lf 132503030833297))) (node (node (lf 43433863553039) (lf 1581121) (lf 8389566549) (lf 43433863553039)) (node (lf 85837127663781805736280076) (lf 12322848423038629232654) (lf 3244331) (lf 85837127663781805736280076)) (node (lf 1053937981860438154) (lf 12765570287955625000986) (lf 3408241) (lf 1053937981860438154)) (node (lf 133603213598867) (lf 1908841) (lf 2064508) (lf 133603213598867))) (node (node (lf 7600842263877932630150) (lf 1630279) (lf 14020102025498824900700) (lf 7600842263877932630150)) (node (lf 4362346513) (lf 123709085573325) (lf 3440955) (lf 4362346513)) (node (lf 1360113478899417102) (lf 68725987057693) (lf 3539321) (lf 1360113478899417102)) (node (lf 170427658059798) (lf 1630361895557480490) (lf 170427658059798) (lf 170427658059798)))) (node (node (node (lf 10134610055) (lf 35738222026781) (lf 1135037413930401964) (lf 10134610055)) (node (lf 3557007381) (lf 50033081294923) (lf 1056865) (lf 3557007381)) (node (lf 126455112851590) (lf 133605361344659) (lf 3162451) (lf 126455112851590)) (node (lf 62126769446929) (lf 6510338127) (lf 119856431841296) (lf 62126769446929))) (node (node (lf 11476787339) (lf 139100906021037) (lf 64329148555315) (lf 11476787339)) (node (lf 14698127515) (lf 14832738507) (lf 3383707) (lf 14698127515)) (node (lf 58827831894059) (lf 1777753) (lf 3539303) (lf 58827831894059)) (node (lf 132504104607889) (lf 16242229475) (lf 1687630) (lf 132504104607889))) (node (node (lf 9731956871) (lf 11806492703664571285536) (lf 139104664576181) (lf 9731956871)) (node (lf 990895282651824268) (lf 114363102478534) (lf 3440943) (lf 990895282651824268)) (node (lf 11879686315) (lf 121510733373595) (lf 3539313) (lf 11879686315)) (node (lf 7852236853) (lf 7584161833) (lf 131956428636256) (lf 7852236853))) (node (node (lf 936828446616682632) (lf 113812943986823) (lf 139104664527069) (lf 936828446616682632)) (node (lf 368681) (lf 132506252353743) (lf 3375425) (lf 368681)) (node (lf 97318524477583) (lf 139103322218715) (lf 3391869) (lf 97318524477583)) (node (lf 1531963) (lf 129758144512170) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355901063) (lf 68723570860077) (lf 13577380161132188991536) (lf 13355901063)) (node (lf 188435) (lf 120410416455883) (lf 3162371) (lf 188435)) (node (lf 10920940892388331929608) (lf 5973385299) (lf 3490139) (lf 10920940892388331929608)) (node (lf 132503030849709) (lf 106390194929471083827036192) (lf 138548935098396) (lf 132503030849709))) (node (node (lf 13624500363) (lf 106115557073053) (lf 1666395090623021106) (lf 13624500363)) (node (lf 12550627475) (lf 15906611405) (lf 3522845) (lf 12550627475)) (node (lf 96218878664843) (lf 6510288969) (lf 3342697) (lf 96218878664843)) (node (lf 3959857203) (lf 1612345848116297766) (lf 133054732320846) (lf 3959857203))) (node (node (lf 113811198713999) (lf 12953551032) (lf 138554908508340) (lf 113811198713999)) (node (lf 1228942) (lf 1712209) (lf 3309875) (lf 1228942)) (node (lf 15906250925) (lf 120960977551514) (lf 3473779) (lf 15906250925)) (node (lf 12685090997) (lf 132506789159081) (lf 12685090997) (lf 12685090997))) (node (node (lf 1812127763) (lf 1646665) (lf 139104597410012) (lf 1812127763)) (node (lf 1482925) (lf 132505178579089) (lf 3506497) (lf 1482925)) (node (lf 96218677297294) (lf 139103053766861) (lf 3359103) (lf 96218677297294)) (node (lf 32439015923739) (lf 68727060930667) (lf 32439015923739) (lf 32439015923739))))) (node (node (node (node (lf 1138823) (lf 103366643826858) (lf 13429788193594314162220) (lf 1138823)) (node (lf 10403111059) (lf 14564270279) (lf 1056863) (lf 10403111059)) (node (lf 3154436103) (lf 8265082710607389065360) (lf 3342661) (lf 3154436103)) (node (lf 62125695688745) (lf 123709890863261) (lf 3506559) (lf 62125695688745))) (node (node (lf 1812062219) (lf 106115557187765) (lf 132507057660081) (lf 1812062219)) (node (lf 32437539397643) (lf 129206509461643) (lf 3293443) (lf 32437539397643)) (node (lf 15637815465) (lf 14564368595) (lf 3514795) (lf 15637815465)) (node (lf 132504104607919) (lf 15101264080) (lf 113262180548666) (lf 132504104607919))) (node (node (lf 1171471) (lf 7084401006900703232156) (lf 8389566579) (lf 1171471)) (node (lf 120409073868947) (lf 12322785372643846045710) (lf 3326245) (lf 120409073868947)) (node (lf 129204361715851) (lf 52233044189211) (lf 3244397) (lf 129204361715851)) (node (lf 11289920815357093109778) (lf 15638257831) (lf 1917034) (lf 11289920815357093109778))) (node (node (lf 13892706439) (lf 1745097) (lf 206716776906840) (lf 13892706439)) (node (lf 35736342732817) (lf 62127843418129) (lf 3522871) (lf 35736342732817)) (node (lf 25841409253391) (lf 53332555816989) (lf 3408249) (lf 25841409253391)) (node (lf 20804157478) (lf 1630362445917470794) (lf 20804157478) (lf 20804157478)))) (node (node (node (lf 1543626759) (lf 1548349) (lf 139104396091597) (lf 1543626759)) (node (lf 14161240211) (lf 14564270217) (lf 8658067553) (lf 14161240211)) (node (lf 127005338443943) (lf 1522266157712302098) (lf 3359055) (lf 127005338443943)) (node (lf 35737416605713) (lf 8265136760400524181660) (lf 102264245534736) (lf 35737416605713))) (node (node (lf 5033385995) (lf 103916399665309) (lf 132506722107568) (lf 5033385995)) (node (lf 10537361555) (lf 5436448843) (lf 3449251) (lf 10537361555)) (node (lf 32438747504683) (lf 16443449557) (lf 3359079) (lf 32438747504683)) (node (lf 106114751733905) (lf 194621209362531) (lf 138550948364346) (lf 106114751733905))) (node (node (lf 43433863536651) (lf 1441187618913386528) (lf 8389566517) (lf 43433863536651)) (node (lf 846763051944411276) (lf 114912858300559) (lf 3309867) (lf 846763051944411276)) (node (lf 1053944578930204810) (lf 12765570287955624935450) (lf 3441009) (lf 1053944578930204810)) (node (lf 102266662445202) (lf 7584161895) (lf 123159932829786) (lf 102266662445202))) (node (node (lf 82209907429036952849072140) (lf 56630151012359) (lf 14020102025498824900668) (lf 82209907429036952849072140)) (node (lf 6509830161) (lf 132505178595533) (lf 3473723) (lf 6509830161)) (node (lf 1360113478899384334) (lf 68725718556701) (lf 3187075) (lf 1360113478899384334)) (node (lf 12886417588) (lf 130307900334251) (lf 12886417588) (lf 12886417588)))) (node (node (node (lf 11208351879) (lf 68723839311931) (lf 1135039063399170220) (lf 11208351879)) (node (lf 99516339626131) (lf 58829040082955) (lf 1056833) (lf 99516339626131)) (node (lf 1384489) (lf 119860996235410) (lf 3293523) (lf 1384489)) (node (lf 91882494649641645356941328) (lf 6376087631) (lf 131951059927056) (lf 91882494649641645356941328))) (node (node (lf 13624270987) (lf 139100906021021) (lf 1666395641519816786) (lf 13624270987)) (node (lf 102814874558611) (lf 15906480331) (lf 3457297) (lf 102814874558611)) (node (lf 58827026554891) (lf 6510288981) (lf 3178857) (lf 58827026554891)) (node (lf 7084346957107568115856) (lf 16242262243) (lf 119860592590926) (lf 7084346957107568115856))) (node (node (lf 96216999387271) (lf 1441222253865205792) (lf 139104664330421) (lf 96216999387271)) (node (lf 10403111055) (lf 114363102478478) (lf 3457327) (lf 10403111055)) (node (lf 12684992683) (lf 120410684874907) (lf 3359091) (lf 12684992683)) (node (lf 12416622771) (lf 13282160193960348811304) (lf 133055940280416) (lf 12416622771))) (node (node (lf 936845489248256136) (lf 127007486173319) (lf 139104664527037) (lf 936845489248256136)) (node (lf 160532187676712) (lf 123709085573265) (lf 3408193) (lf 160532187676712)) (node (lf 96768768688294) (lf 123709890977949) (lf 3416479) (lf 96768768688294)) (node (lf 33539064487979) (lf 129758144315562) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 13356032135) (lf 68723570860061) (lf 13577380161132188794928) (lf 13356032135)) (node (lf 10134634630) (lf 129206509478091) (lf 3187075) (lf 10134634630)) (node (lf 11879653543) (lf 6241820755) (lf 3318163) (lf 11879653543)) (node (lf 106114751783081) (lf 106390194929469984315408416) (lf 105564793733166) (lf 106114751783081))) (node (node (lf 15944059559947) (lf 139101174472877) (lf 16443662547) (lf 15944059559947)) (node (lf 14698111123) (lf 14832738445) (lf 3178789) (lf 14698111123)) (node (lf 129204361732267) (lf 794713) (lf 3359083) (lf 129204361732267)) (node (lf 7717953587) (lf 1612345848116068390) (lf 138552290541646) (lf 7717953587))) (node (node (lf 11745222795) (lf 12953551024) (lf 1990887) (lf 11745222795)) (node (lf 10335993998) (lf 53331750412365) (lf 3359031) (lf 10335993998)) (node (lf 12684992653) (lf 990912328639266970) (lf 3539315) (lf 12684992653)) (node (lf 12416622741) (lf 128108541313192) (lf 12416622741) (lf 12416622741))) (node (node (lf 3422740499) (lf 5973286983) (lf 139104597409980) (lf 3422740499)) (node (lf 12081004712) (lf 132506252353737) (lf 3522881) (lf 12081004712)) (node (lf 1450033) (lf 139103053766813) (lf 3383707) (lf 1450033)) (node (lf 1414163272303001642) (lf 68726792478765) (lf 1414163272303001642) (lf 1414163272303001642))))) (node (node (node (node (lf 1204363) (lf 103366643826842) (lf 139104396091627) (lf 1204363)) (node (lf 12013723795) (lf 14564335817) (lf 25636634718) (lf 12013723795)) (node (lf 6912598055) (lf 8855378520966094717072) (lf 3162439) (lf 6912598055)) (node (lf 35737416622097) (lf 139103322218653) (lf 3539327) (lf 35737416622097))) (node (node (lf 2885804043) (lf 106115557187757) (lf 132506990739664) (lf 2885804043)) (node (lf 50031738724379) (lf 981897982156300426) (lf 3326211) (lf 50031738724379)) (node (lf 12416524425) (lf 14832804051) (lf 3162467) (lf 12416524425)) (node (lf 106114751766673) (lf 1859683) (lf 1523770) (lf 106114751766673))) (node (node (lf 25839664226315) (lf 9298010295745849426076) (lf 7852679253) (lf 25839664226315)) (node (lf 8043618171440365453450) (lf 12322848423588720623630) (lf 3309863) (lf 8043618171440365453450)) (node (lf 129205167022219) (lf 52232909905947) (lf 3342701) (lf 129205167022219)) (node (lf 102816485367955) (lf 15504007367) (lf 1966192) (lf 102816485367955))) (node (node (lf 113811198697607) (lf 1745101) (lf 206716776808536) (lf 113811198697607)) (node (lf 53328528777233) (lf 62127843385361) (lf 3359035) (lf 53328528777233)) (node (lf 11142049619144025096206) (lf 51133398229021) (lf 3424633) (lf 11142049619144025096206)) (node (lf 20804157462) (lf 1630362445917470762) (lf 20804157462) (lf 20804157462)))) (node (node (node (lf 2617434119) (lf 35738222026805) (lf 139104396091565) (lf 2617434119)) (node (lf 14161436819) (lf 8560262142083443769480) (lf 8658067521) (lf 14161436819)) (node (lf 127005338427527) (lf 133605361361107) (lf 3457359) (lf 127005338427527)) (node (lf 62125695672337) (lf 9298154428528259072156) (lf 105562780467216) (lf 62125695672337))) (node (node (lf 10403029131) (lf 139100906021045) (lf 1990771) (lf 10403029131)) (node (lf 10537361547) (lf 7315529805) (lf 3482023) (lf 10537361547)) (node (lf 58827026571307) (lf 14564368533) (lf 3424615) (lf 58827026571307)) (node (lf 132504104607913) (lf 194621209395299) (lf 1572928) (lf 132504104607913))) (node (node (lf 43433863536647) (lf 1441222253865304112) (lf 13724936101522781667380) (lf 43433863536647)) (node (lf 990878240020267148) (lf 114912858267791) (lf 3359023) (lf 990878240020267148)) (node (lf 3020251149) (lf 121510733439179) (lf 3457393) (lf 3020251149)) (node (lf 133052988022930) (lf 7047274537) (lf 126458870415456) (lf 133052988022930))) (node (node (lf 97316511015053) (lf 1468216364308684806) (lf 14020102025498824769596) (lf 97316511015053)) (node (lf 6510092321) (lf 123709085573321) (lf 3522875) (lf 6510092321)) (node (lf 1360112928808026126) (lf 123709890978005) (lf 3219847) (lf 1360112928808026126)) (node (lf 12416614568) (lf 129207851638955) (lf 12416614568) (lf 12416614568)))) (node (node (node (lf 13355835527) (lf 68723570860085) (lf 1974385) (lf 13355835527)) (node (lf 117110136283283) (lf 58829979639883) (lf 8657969217) (lf 117110136283283)) (node (lf 3288670247) (lf 133055135768722) (lf 3359067) (lf 3288670247)) (node (lf 106114751783085) (lf 106390194929471084095537184) (lf 113260167282716) (lf 106114751783085))) (node (node (lf 11476885643) (lf 106115557138589) (lf 1666395641519816754) (lf 11476885643)) (node (lf 102814874558603) (lf 14832771277) (lf 3522833) (lf 102814874558603)) (node (lf 10994736874783114616842) (lf 6510288981) (lf 3211625) (lf 10994736874783114616842)) (node (lf 8855234388183685070992) (lf 1892455) (lf 123159127523406) (lf 8855234388183685070992))) (node (node (lf 11745239183) (lf 106115557171377) (lf 138554908754100) (lf 11745239183)) (node (lf 1261718) (lf 114363102445710) (lf 3522863) (lf 1261718)) (node (lf 15906218155) (lf 120960977617098) (lf 3391859) (lf 15906218155)) (node (lf 12685058227) (lf 132506789404873) (lf 138553498501216) (lf 12685058227))) (node (node (lf 936845489248239752) (lf 113263121064070) (lf 139104664395965) (lf 936845489248239752)) (node (lf 1417385) (lf 132506252353741) (lf 3440961) (lf 1417385)) (node (lf 96768768688270) (lf 139103053766869) (lf 3441021) (lf 96768768688270)) (node (lf 33539064487963) (lf 129207784521898) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 22541129293831) (lf 68723839311925) (lf 13577380161131920359472) (lf 22541129293831)) (node (lf 5972959255) (lf 129207314784459) (lf 3195139) (lf 5972959255)) (node (lf 12416524455) (lf 6241853525) (lf 3375457) (lf 12416524455)) (node (lf 97318524493969) (lf 123709823844560) (lf 1425454) (lf 97318524493969))) (node (node (lf 24740957921293) (lf 139101174472861) (lf 16309313747) (lf 24740957921293)) (node (lf 12550627467) (lf 15906480269) (lf 3195173) (lf 12550627467)) (node (lf 129205167038635) (lf 729161) (lf 3391851) (lf 129205167038635)) (node (lf 3959840787) (lf 1612345298024710182) (lf 1785946) (lf 3959840787))) (node (node (lf 13892706443) (lf 12953518256) (lf 1982694) (lf 13892706443)) (node (lf 2214830097) (lf 53331750412361) (lf 3408183) (lf 2214830097)) (node (lf 15906349229) (lf 120410617757850) (lf 3342709) (lf 15906349229)) (node (lf 16443187381) (lf 131957033337000) (lf 16443187381) (lf 16443187381))) (node (node (lf 5570224147) (lf 7047028807) (lf 139104597278908) (lf 5570224147)) (node (lf 1368103) (lf 123709085524113) (lf 3547567) (lf 1368103)) (node (lf 62125695688749) (lf 139103322218709) (lf 3408255) (lf 62125695688749)) (node (lf 1414163272303001626) (lf 68727060930637) (lf 1414163272303001626) (lf 1414163272303001626))))) (node (node (node (node (lf 9799024774) (lf 103366643761306) (lf 132507057873101) (lf 9799024774)) (node (lf 14161207443) (lf 15638077641) (lf 1056893) (lf 14161207443)) (node (lf 10847144907794660253702) (lf 1728595) (lf 3211591) (lf 10847144907794660253702)) (node (lf 62126769446959) (lf 139103053717661) (lf 85771570872336) (lf 62126769446959))) (node (node (lf 5033287691) (lf 106115557187741) (lf 132506990739632) (lf 5033287691)) (node (lf 50031738707987) (lf 1053955576194228362) (lf 3350935) (lf 50031738707987)) (node (lf 15637881001) (lf 16443416787) (lf 3309923) (lf 15637881001)) (node (lf 132504104607917) (lf 63229100089443) (lf 123157785346106) (lf 132504104607917))) (node (node (lf 25839664226311) (lf 9298023808193998979228) (lf 7852679221) (lf 25839664226311)) (node (lf 85837127663781805736280084) (lf 12322848423588720590862) (lf 3424553) (lf 85837127663781805736280084)) (node (lf 837765199746654346) (lf 12765570287955625001034) (lf 3375473) (lf 837765199746654346)) (node (lf 133603213615283) (lf 1044962122311188646) (lf 1982578) (lf 133603213615283))) (node (node (lf 13892968591) (lf 14228750536) (lf 2072701) (lf 13892968591)) (node (lf 53330676293661) (lf 62128917192721) (lf 3391803) (lf 53330676293661)) (node (lf 1360113478899417126) (lf 68725718605853) (lf 3449251) (lf 1360113478899417126)) (node (lf 20804059158) (lf 1630362445917274154) (lf 20804059158) (lf 20804059158)))) (node (node (node (lf 4764917767) (lf 35738222026797) (lf 1080994218401956012) (lf 4764917767)) (node (lf 1946329107) (lf 1663051) (lf 1056881) (lf 1946329107)) (node (lf 95668787273862) (lf 120410819158163) (lf 3490127) (lf 95668787273862)) (node (lf 35737416572945) (lf 6510338139) (lf 1179664) (lf 35737416572945))) (node (node (lf 10403045515) (lf 103916399599773) (lf 64329148555347) (lf 10403045515)) (node (lf 12550643867) (lf 14027432139) (lf 3547567) (lf 12550643867)) (node (lf 32438747488267) (lf 16443482325) (lf 3457383) (lf 32438747488267)) (node (lf 132503030800529) (lf 15705358563) (lf 119859653066816) (lf 132503030800529))) (node (node (lf 9731956875) (lf 1441222253865304096) (lf 139104664576213) (lf 9731956875)) (node (lf 990895282651873428) (lf 113813078204559) (lf 3408175) (lf 990895282651873428)) (node (lf 4094042157) (lf 121510733439131) (lf 3482023) (lf 4094042157)) (node (lf 1482805) (lf 7584161865) (lf 128657893703776) (lf 1482805))) (node (node (lf 792713258540826760) (lf 127007486189767) (lf 14020102025498287898684) (lf 792713258540826760)) (node (lf 53330676293649) (lf 132505178595529) (lf 3350935) (lf 53330676293649)) (node (lf 97318524510351) (lf 123709890977997) (lf 3375485) (lf 97318524510351)) (node (lf 12886417576) (lf 129758144512202) (lf 12886417576) (lf 12886417576)))) (node (node (node (lf 11208417415) (lf 33539064438813) (lf 13577380161132188991568) (lf 11208417415)) (node (lf 1237015) (lf 12175328513094859710474) (lf 8657838145) (lf 1237015)) (node (lf 7046832169) (lf 1744981) (lf 3391835) (lf 7046832169)) (node (lf 97318524526737) (lf 106390194929471084095471648) (lf 1277980) (lf 97318524526737))) (node (node (lf 13624369291) (lf 139101174472885) (lf 1666395641519685682) (lf 13624369291)) (node (lf 120409073885339) (lf 15906513101) (lf 3391773) (lf 120409073885339)) (node (lf 102816082665643) (lf 729173) (lf 3309929) (lf 102816082665643)) (node (lf 1466419) (lf 1612345848116297798) (lf 128656685744206) (lf 1466419))) (node (node (lf 13892722831) (lf 106115490054320) (lf 134706416484532) (lf 13892722831)) (node (lf 1261710) (lf 113813011087502) (lf 3244337) (lf 1261710)) (node (lf 12685025453) (lf 120960977617050) (lf 3424627) (lf 12685025453)) (node (lf 16443154611) (lf 132506789404841) (lf 133056611369066) (lf 16443154611))) (node (node (lf 1204243) (lf 126457260597382) (lf 139104127525053) (lf 1204243)) (node (lf 1482921) (lf 123709085556881) (lf 3473729) (lf 1482921)) (node (lf 96768768655502) (lf 121510733455517) (lf 3539325) (lf 96768768655502)) (node (lf 33539064422427) (lf 1941613) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 92368641532038) (lf 68723839311901) (lf 132507057856721) (lf 92368641532038)) (node (lf 1269787) (lf 129207314800843) (lf 3219847) (lf 1269787)) (node (lf 11342766217) (lf 7852466261) (lf 3440993) (lf 11342766217)) (node (lf 132503030849705) (lf 15101296856) (lf 123156980039726) (lf 132503030849705))) (node (node (lf 918828891648401546) (lf 139100905971869) (lf 1099011914909499570) (lf 918828891648401546)) (node (lf 14698111115) (lf 44535523139599) (lf 3227941) (lf 14698111115)) (node (lf 102816082649227) (lf 15034163412) (lf 3441003) (lf 102816082649227)) (node (lf 7718002739) (lf 15638257891) (lf 1835104) (lf 7718002739))) (node (node (lf 113811198697611) (lf 178126521466952) (lf 7852597337) (lf 113811198697611)) (node (lf 4362346525) (lf 53331750412305) (lf 3424567) (lf 4362346525)) (node (lf 15906218125) (lf 1810525) (lf 3252619) (lf 15906218125)) (node (lf 16443220149) (lf 1925227) (lf 16443220149) (lf 16443220149))) (node (node (lf 5570256915) (lf 7047159881) (lf 139104060407996) (lf 5570256915)) (node (lf 3154452519) (lf 132505178546321) (lf 3178821) (lf 3154452519)) (node (lf 35737416622121) (lf 123709890928797) (lf 3441023) (lf 35737416622121)) (node (lf 1414163272302936090) (lf 68727060930605) (lf 1414163272302936090) (lf 1414163272302936090))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166e0c481910b35 0x166c2c481870b19 0x163614282668b13 0x13422cdc57b0a55) (w 0xf2c2e645d98ace 0x17762bd84f08bb7 0x159227dc4af09f5 0x178627a85df8ace)) (q (w 0x152a2f1c25308c2 0x94a2a5c5650ace 0x15ec26645e58322 0x15942b3851e8bcf) (w 0x17a623183990a3f 0x17ae25885790909 0x1596255856508c5 0x14742f6c57b0af1))) (q (q (w 0x17c61cc85ef890a 0x14742f9c57b09c9 0x14be256852e8beb 0x11822f6c5ed0ac1) (w 0x177426645f78ac2 0x17ee14f83548bf3 0xb542fec2af0b19 0x15e42bd85468bff)) (q (w 0x180e0a081788c03 0x94a302c10502cd 0x160c2424607830e 0x36404180d68b07) (w 0x16fc1c785bc8c13 0x17fe2ff82d68c17 0x1a306c13102d1 0x84c126460f8392)))) (q (q (q (w 0x184e0ee84588c23 0x61c0b385f90c21 0x11942a584188c2b 0x152e24383f90796) (w 0x109230bc5f309e1 0xc8c2fe4619880a 0xd641ab839f0742 0x187617883a28c37)) (q (w 0x1a30fc0670b61 0x148c290462180b6 0x1432311c4f90a43 0xbec1d1450d8a9e) (w 0x143e291850e8c4b 0x13ca313c4ab09bd 0x1452314c5710ae6 0x15cc27345158af6))) (q (q (w 0x97c25385028c57 0xbb413345038986 0xe8c1c0837d0c5b 0x15fc242462f873e) (w 0xe041be82668aff 0x18c60ac825a8703 0x18ce1bc829906b1 0x134a31ac3930b79)) (q (w 0x13dc0b58637895a 0x1c02e85b48c73 0x16c402e80068c77 0x18fe1c885be8c7b) (w 0x19c2cf463d8c7a 0x19c2ce46418b6a 0xba413346438b62 0x2ec05f80068c8b))))) (q (q (q (q (w 0x136a323c3930b7a 0x178423146498af6 0x79c32484f08c97 0x134c2a785808c9b) (w 0x193e0b584d3890a 0x96a26ac4af09a9 0x99a328c23b032a 0x15cc2b8465386f2)) (q (w 0x195e03380da8cab 0x1674111819b01f5 0x35a32cc1570b4a 0x5d232dc0bd00ba) (w 0x129c261465d80ce 0x21c1ab44a781e6 0x197e31182508987 0x198605e80b9000d))) (q (q (w 0x36a331c14102e5 0x1372332c0bd00b6 0x19a60fe86678c56 0x18e4128466b83d2) (w 0x142e2bd850a8cdb 0x137a28bc5730a2d 0xf541c045d98bb2 0x8ec0d3825a8cdf)) (q (w 0x84c10885988ce3 0x9442ee85788b33 0x4fc0ba45dd890a 0xf6a33ac05f0ce7) (w 0x19de2148427050e 0x19e614282890855 0xa3233dc4ad0a99 0x104a33ec2ef07aa)))) (q (q (q (w 0x48412d467f856e 0x1a060ee81eb03da 0x7aa29dc57b0a75 0x7b20f5c1ef01ee) (w 0x94a0f7c0f501f2 0xf842354683830a 0x61431c825287c3 0x159c2ab46858906)) (q (w 0x1042344c4e90d0f 0x109c0b982b702aa 0x4142e8859f0856 0x78c1e485db01fa) (w 0x12a42b084dd08c2 0x10d42a985550962 0x173c2e683a70906 0xaa22cfc5d50886))) (q (q (w 0x154a2e6c2d7055e 0xadc20845d18af6 0xa9a2edc42b084e 0xd5c1ae868b8562) (w 0x11b4314824e8d1b 0x15542b984dc8d1f 0x147e28f839a8d23 0x7b409281270519)) (q (w 0x99c19f80cb03b2 0xb3c1658377007e 0x7bc1ae83570532 0x17406a80870102) (w 0x912146c0bb00ae 0x1584232437783b2 0xf2434ac4b10d27 0x6d40b48425099a)))))) (q (q (q (q (q (w 0xddc12d817b0242 0x82420885a50262 0xd740a482990596 0x120c043808503de) (w 0x170c02b80670086 0x16fc19d83910c86 0x18c00380bb051a 0xa360f5860b00ba)) (q (w 0x1a5e0fd85f30ac1 0x182c05d828d01a9 0xa3602e8063000e 0xd741ab80310d15) (w 0xc1c2d180c10412 0x10d421981b7037e 0xe4414685b08d17 0x30406b428d8b7e))) (q (q (w 0x1a6e1c885b08d33 0x1a762e0845b0b8d 0xb640ff85f50735 0xda407081310436) (w 0x165c2d282d50b3a 0x6400b81790b86 0x2c40f780070296 0x20c04f80c1017e)) (q (w 0x1a6c24180d901ae 0xa362df833b051a 0x17d60e981d90409 0x182a34dc6550ac5) (w 0x19aa146c5c9051a 0x25c06c469f837e 0x93c30b81fc8d43 0x1a8e09080fa8c2f)))) (q (q (q (w 0x1692077c0ef0d09 0x4a409881b70412 0x133426d816d03c6 0x1a962ec81e28d0b) (w 0x1a9e0df813102da 0x824354c1530291 0x1740318661040a 0x82401886a88d57)) (q (w 0xe4c2e546a9840a 0x1aa435580c10b6a 0x12ec2b584988b97 0x4cc354c0f30002) (w 0xf24230412d825a 0x1a9c2e585a68d5b 0x6dc0b080430ba6 0xcd422284628d5f))) (q (q (w 0x4cc1f4829304be 0x127c27f849d0002 0x9b428285070936 0xee41de827d001e) (w 0x14f426f852d03ce 0x12c425484ab0ac2 0x120c26684cf09a2 0x162a099c3a70722)) (q (w 0x1642136c5a300ae 0x824060866100a2 0x9b61c8838f04da 0x824060825d0b5d) (w 0x3bc2d28129036e 0x5ac094817b04da 0x1a9c0e0813302da 0xe3c0db8043051a))))) (q (q (q (q (w 0x16a2077c6af0b8e 0xe440df85b70d56 0x58407785cf0bae 0xcec23140ef836e) (w 0x12c422085610267 0x2ec1888685087e 0xebc02e8063000e 0x10c24185c30b62)) (q (w 0x16fc136c60b0c7e 0x3be1da81b701de 0x18ea13ec3b50b3d 0x16d42e581c900c6) (w 0x169c13e85d30c7e 0x5b40b085cf0262 0x12ac268816b02f6 0x10c07781e309be))) (q (q (w 0x1c0e485a484fb 0x18c098826d00ba 0x9b61c885c30b62 0x734149c08501a9) (w 0x1984104820703aa 0xe9c345433580c6 0x16ec2dc85b30886 0x13742548555066a)) (q (w 0x9b41c8838f0252 0x12ac268816d04fa 0x10c07781e309be 0x170c09885a5076a) (w 0x137c25584d102da 0x3be02180ef03c6 0x1902136c5730aa9 0xe44321427d8c7e)))) (q (q (q (w 0x3be077827d84fa 0xcd621a869103c9 0x3be077810504f9 0x16c42d280670d55) (w 0x6dc0df827d8722 0x25c06a449d8d3a 0x12c426d81e5093f 0x2ec24184630ac2)) (q (w 0x16c402e8063000e 0x1274305833b0722 0x172224ec0ef0b7e 0x13fe34e84df8886) (w 0x7a2077c0ef093a 0x117224ec4350d22 0x2ec0034505876a 0x5a42fc82508a0f))) (q (q (w 0x126c24c80008aab 0x126e0df869c8933 0x26a2c5c28104ed 0x15d22c8c003000a) (w 0x13fc236833b0aca 0x35a2b2c5c90906 0xcec1cd45758162 0x171421482d90b3f)) (q (w 0x15bc23783f707f2 0x59a2d1c4830a3a 0x3bc06b45a782f6 0x41434f85c68b53) (w 0x77c0ea859d087e 0xd4c0a5824502f2 0x96412e82d702ae 0x27c04b8019002e))))))) (q (q (q (q (q (q (w 0x2fc05d80070182 0x15d42cb85c90436 0x168c26785a686a7 0x139427384b10952) (w 0x168e098810503fe 0x3622d3c6550a91 0x15941da83af06a6 0x165c2e4821b06d2)) (q (w 0x16a406085a50aea 0x18fc14685bf0b62 0x36a146c0ef0c16 0x130c06d43538b22) (w 0x2fc1a944c38176 0x16a6221843686a7 0xb4a2d7c6990c15 0x52a2c5c2d70b16))) (q (q (w 0x15cc26745b382a2 0x16cc0bb45b789ce 0x168c2ce85b382f2 0xda406c80170aca) (w 0x1c2d285970426 0x2fc06080bb0162 0x3b42e485c3013e 0x3bc2df828d0b5a)) (q (w 0x4142ce428d8c16 0x35a2d1c69d0acb 0x1752077c0ef051a 0x99a146c5bb0722) (w 0x6fc10045bb85de 0x173e082816c8b97 0x11ba257c4af09d9 0xda410d83ef07ee)))) (q (q (q (w 0x9cc2e485970762 0x11b2276c48305ae 0xda410d85d38886 0x1c276828d0b2a) (w 0x3bc24180bb0162 0x13b6305842d0722 0x120c1b4821b08d9 0x2c414685950886)) (q (w 0xd4276860b053e 0x12c42b7839101de 0x25c0f2428d89ca 0x13740df828d01b6) (w 0xfba146c4e70952 0x13fc0aa8435074a 0x5b4082829f028e 0x182c32185b102c2))) (q (q (w 0x7c4094839101de 0x139c25484cf037e 0x10c27484ab0aae 0xc52146c28d0062) (w 0xd6419280d5010e 0x16c414f84ab86ba 0xa342e5809f0c16 0x10b4094839101de)) (q (w 0x139604380d4851b 0x169414f80c10955 0xe44077860b0b62 0xcec28f81328957) (w 0x10b414684aa89db 0xb4c031863c851b 0xae4209826705de 0xc3421e83ef02aa))))) (q (q (q (q (w 0xa7c1ae83590622 0x6406c42ef81de 0x2ec003806305ae 0x171c14f82ef006a) (w 0xa341c880ef0b62 0xec41fa428d8c16 0xef228fc5b9053e 0x5e4295859d020a)) (q (w 0x15bc134801b0962 0x86c031846f05ae 0xd7c2d28597000e 0x30405d80b1017e) (w 0x10f41fb835d06aa 0xa7c1fa83f3074a 0x182c28f85c90b62 0x3bc241869d076a))) (q (q (w 0x11a21dec28d0722 0x12c41ac856f06be 0x10d431e85530176 0x13fc16b81bf00c6) (w 0xec41fb83b5078a 0xa7c1fa83f3074a 0x120c2e485b10956 0x10b4146839101de)) (q (w 0x18c06c428d877a 0xa36146860a877b 0xfd21e2c1b70d49 0x16d2255c035006e) (w 0x7fa28fc29f0c7e 0xa7c16b452b8252 0x34c00c863f0b6a 0x2ec05f800701de)))) (q (q (q (w 0x16d22a9c28d0c16 0x1c2a9863f077a 0x182c14680bb017e 0xc401983f48aa7) (w 0x16e6272835c8b2b 0x16d4031829f0c7a 0x182c14680ef0c7e 0xbbc2da45d58aa6)) (q (w 0x36c043863f062a 0xd6419285d5051a 0xbbe305855306ba 0x21c1fa843d0629) (w 0xd741ac832505de 0x175406d860b01de 0xa34305851f0aa6 0xa7c2d840ef81de))) (q (q (w 0x1a4a146c63f0c16 0xf2c23242ef8796 0x147e20283f0887b 0x13da2a9c4410869) (w 0x110423c45b5895a 0x120c10886168bab 0x185e0a081748baf 0x11f22a6c5b50a99)) (q (w 0x78a2dac4410416 0x101423c463b8cce 0x175e0df85d68c83 0x16c2329c3750ca5) (w 0x6400346618c7e 0x1a2c16b86608d17 0x35c06c80bf0176 0x16e2348c60b051a)))))) (q (q (q (q (q (w 0x18c31e85b98176 0x1a44305828d0cc2 0x18f61958456851b 0x11f22eac3f70ba9) (w 0xe6c099835f0882 0x1a4619d851d0ac2 0x7ea349c0c306ad 0x153c2a046998cce)) (q (w 0x11fc0ef84788d3f 0x5540ac81748d57 0x54c0ab81748d5f 0x1abe357847f02a7) (w 0x442358c11b02e9 0x5d40bc811b002e 0x16cc01a81788d67 0x1ade0df81fc8d6b))) (q (q (w 0x80235cc5730a79 0xc341aa46bb8c76 0x10ec23c46bd86ea 0x99c1bc82b706aa) (w 0x4c435d43798d7a 0x1ad42e0859d020a 0x169400d8273037e 0x27c05f80c1000e)) (q (w 0xa342e184c306b2 0xb5c14083790b8e 0x3bc305866105a6 0xa0430580ef0ca6) (w 0xde633082d705a6 0x10ee22d83af087d 0x168a35dc423081d 0x79407e81bf0b66)))) (q (q (q (w 0xb6434845a383ce 0x120c345869185aa 0x198415085bf01de 0x136c25883790c16) (w 0x1af622081328d17 0x120c1f383f708f6 0x14f426d84b10ac2 0x1a4235fc4dd0952)) (q (w 0x4c42ce86b304de 0x130c32986bf0252 0xa3c07784830d16 0x169414685c30b7e) (w 0xde430586610b5e 0x7fa261c4db0962 0x130c254820b09ce 0x167409885a309ba))) (q (q (w 0x165c00b80e10b66 0x27c05d80b1000e 0xde4150809701ae 0x170c2df860b0cc2) (w 0x130e2d785a5051a 0x82c26dc3f708fd 0x14f427381ff07ce 0x3ec35d86aa8b47)) (q (w 0x5d400d810905aa 0x4c42ce86b50d5e 0x4ca345c5c30252 0xfdc23c84410906) (w 0x13ac256854107ce 0x158c2df820b03fe 0x1c34585a30952 0x198414c82a10176))))) (q (q (q (q (w 0x36c04f860b06a2 0x170c2d785a50986 0x3bc1bc828f051a 0x12b435e847c895b) (w 0x1a2c2d184a90ac6 0x27c05d8351000e 0x16bc2d284c301b6 0xa6415085bf0b86)) (q (w 0x182c3308379051e 0xde614680ef0906 0xf8c2ab85670a7d 0xa3c18383f70866) (w 0x12b61ac835708fe 0x1a5a261c4af03f5 0x9f40988133037e 0xd5c188808d0b8e))) (q (q (w 0x16fc31f86430906 0x1c05d828d0b86 0xde4330805d00c6 0xf5421245418c16) (w 0x13b416c82e70b8a 0x15ec342455781d6 0x170409981050ac2 0xd7c32984770aae)) (q (w 0x3bc241820b0a82 0x170c31f86430086 0x2ec02b858f051a 0x198402e8063000e) (w 0x15062df860b06f2 0x9bc1ea83b3078d 0x3f408285c108b6 0xb9c25885c50d0a)))) (q (q (q (w 0x120c09984ed0ac2 0x170c31f86430086 0x18c00380bb051a 0x163c2df80eb00ba) (w 0xd7c1bc866100ae 0x13b6077860b0ca6 0x103c1d3867d0b81 0x3dc07c84ad003e)) (q (w 0x115c2e38267067e 0x11f41678311061e 0x13b41ac835708fe 0x15c14685c30a82) (w 0x18c00380bb0c66 0x182c077837900ba 0x3f41e344ad8cc2 0x103c35383d509db))) (q (q (w 0xc3c0ae827d04ce 0xd5c23e8479011a 0xde43218043051a 0x3bc05d86330c7e) (w 0xf1a187c6610c16 0x19f41ea801f023e 0x3fc081812c803f 0x12c4266868502d2)) (q (w 0xb9c0c4839b0a3a 0x194c19f801f0b8a 0x120c187835f06ea 0x18fc321804301de) (w 0x1c05d80770b86 0x3ac305805d00c6 0xde433080570b1e 0x12b434e84470882)))))))) (q (q (q (q (q (q (q (w 0x116c1d985bf0676 0xd6200fc5c1051a 0x7c167826f0ca6 0x1c05d80ef0b82) (w 0xde4330805d00c6 0x16e4305401f8c16 0x198402e8063000e 0xa4c13e40ef86f2)) (q (w 0x16fc31f86430262 0x1c05d828d0b86 0xde4330805d00c6 0xf1421d411f8c16) (w 0x171c18881050b9e 0x190c3058043074e 0x1c14685c30c7e 0xde4330805d00c6))) (q (q (w 0x47c00f84ad0882 0x12a426785ce84fb 0x47c13e83e90a7a 0x10c00f80ef051e) (w 0x18fc321828d0b86 0x4140f1401f86f2 0x47e1fb842481df 0x144213ec32f08fd)) (q (w 0x184003428d8ad6 0xc3e24185e4859f 0x164a19fc22908f9 0xdd62c485a1030a) (w 0x11ba1bcc4830879 0xfe420d439b87f2 0xfa62b3852c878b 0xf6a21ec36f04cd)))) (q (q (q (w 0x12a621284290246 0x99a256c5d902cd 0xf1c22e44b18506 0x10f61b6843c899b) (w 0x151a288c66703c9 0x1a7c1f3452d8c92 0x150616580d68a7b 0x6d22abc2ed0c89)) (q (w 0x574318457b85e2 0x6fc28845898cfe 0x76412d45938b96 0x15bc23745a184ba) (w 0x6e40de86a88b47 0x11d40ef84588b5f 0x8a4113838c88b3 0x96409081ec88eb))) (q (q (w 0xbec13345b984b6 0x13e02780d68bb3 0xd041d182b5073d 0x16c2305c26104ca) (w 0x16dc2e546318c6a 0x140e28180f28b97 0x18ce1d08285073d 0xcac23c463586e2)) (q (w 0x190e08285c08c7f 0x19162de80a50b2d 0xe52330c0870135 0x1014182465f8cbe) (w 0x19f614f82d08ccf 0xe8233fc37108f9 0x17b4231468585ee 0x1a2e22185ed890a))))) (q (q (q (q (w 0x15f2348c5ef0729 0x12141a385178a2e 0xd5401b82a6868f 0x87c12742a786ae) (w 0x192c1274697891a 0xae4208464b8926 0x1aae0d684268d4f 0x1762357c3c90855)) (q (w 0x4e407d45d985ea 0x4e6086810b000e 0x75e0eb81df0405 0x5e235dc3610695) (w 0xbc16946b18d62 0x13bc2844037806e 0xa5e0008297094a 0x97216ec2dd0731))) (q (q (w 0x8f412c43998356 0x1af62be84848a13 0x12142b885730af9 0x15f60af80d08ae3) (w 0x1612314c62908dd 0x12be2428201095e 0x138a149c0890525 0x7942c284e389fa)) (q (w 0x3b434846bf890a 0xb4c00a82d08d83 0x1b16093825c8d87 0x1212363c1ad0856) (w 0x15cc35e45818b02 0x1b2e16c83a08d93 0x9de16886c304ed 0x139a300c6010909)))) (q (q (q (w 0x1b260ff84e78d92 0x4a4366c28f07e5 0x155c14d82768d9f 0x140412f429b84ce) (w 0x1406291851884bf 0xfc41f780390549 0x139e27381fc8a33 0x148e227837d08f1)) (q (w 0xd221cbc5ef072d 0xe8a1a4c4850a2e 0x15e22f7c3a10652 0xd2a2bcc4850d2a) (w 0x29605284850a2e 0x2bc28bc2270409 0x1b4604f80d48d2b 0x11621bac24906e9))) (q (q (w 0x12440994459865e 0xe3e1c786ba8267 0x18521a9c05d06a5 0x125c32f4615892a) (w 0x128e25180008cbf 0x2252c4a50001 0x12ec07940018942 0x12ee25e80f28943)) (q (w 0x3ca25ec4bf01e5 0x131c08c40f38982 0x12162c284848233 0x46225bc573096d) (w 0x153c25941198ace 0x12d627e84b48967 0x149225cc4fd0971 0x15b425d44bf8ad6)))))) (q (q (q (q (q (w 0x62af80008977 0x144a25ec55f0979 0x146c25144c18a36 0x97e28d825e8947) (w 0x1842252c4ef0949 0xf6c21544c7891a 0xf6e208815901ea 0xa541a344ef8952)) (q (w 0x13f601a8148868f 0x106a289c5eb09e1 0x153420d451b8c02 0x136625184d88a4b) (w 0x33a2a7c29904ed 0x35a2afc227015e 0x15ae0218567813e 0xb5416880330551))) (q (q (w 0x10ac0ac84108067 0x5742074411884a 0x2bc102456d88fa 0x161630084168ae7) (w 0x522300c51304a5 0x178423246118062 0x10940bd83c904a6 0xfe428d46bb8852)) (q (w 0xabe15783548da7 0x11b236ac2f10741 0x2e40e646d78caa 0x93a36cc2070406) (w 0x4c00346db8a26 0x12ec29a83d28dbb 0x14d606083588977 0x140a36fc1230d89)))) (q (q (q (w 0x6d21fec3ff07fa 0xffe12e825902ae 0x96a24fc09f093d 0x11e2281c1a7044a) (w 0x1024213456d8ada 0x94c2a6841c8dc3 0x1b8e0ef84568a9b 0x11fa372c17b04b5)) (q (w 0x197a371c4790dc6 0xe2413340e781ce 0xca431f4387870e 0x93a31fc6e30713) (w 0xfe4234465f81da 0x45608a80f28dcf 0x96a200c5430801 0xa1c21345438362))) (q (q (w 0x6c421546e98852 0x93c31183948dd7 0x1b9e22186e6872b 0x39a376c229040d) (w 0x7540e640e78422 0xa1414486188ddf 0x1bce27882528de3 0x1bd61ac808b0629)) (q (w 0x104a37bc5d90741 0xfbe1fa83ef027a 0x1be6112813d040d 0x1bee13083d50821) (w 0x189237ec307086d 0x102c37146ff8de2 0x17b42da824e8dc7 0x17b602180d68b6b))))) (q (q (q (q (w 0x163619482b50b19 0x93a37ac6f506a9 0x90407d47018426 0x1a1c2bf423f847e) (w 0x1c0e14286fa8483 0x99a382c45b075d 0x103423d4707856a 0x1c2e02b80d68e13)) (q (w 0x1c362fd83230de9 0x9da203c40704cd 0x1bd213bc2d10506 0xc9c2fd42998532) (w 0xc416942d1865e 0x17ee15183f5064f 0x1bd611d823701f5 0x1c3e1e681010771))) (q (q (w 0xb4a388c22904b1 0xacc21247138546 0xbae17585ba8e2b 0x10421edc2b307b5) (w 0xf6c25445bb8e2a 0x12a61eb86aa87b7 0xa5a38ac1c90411 0x99437142978556)) (q (w 0x46e08d810e8557 0xbba138c27105a9 0xdbc14c42ef8bd6 0x1b8e14180328533) (w 0x98414186f10065 0x1bc61c0839e8067 0x11ea38bc45108f9 0x23418a471988a2)))) (q (q (q (w 0x112c22483fc811b 0x886110846c862b 0xff238dc1410411 0xf3e1e7871d87a2) (w 0x93a1cac33b0729 0xdfc133421d843a 0xab420143838706 0x4c0b8811a855b)) (q (w 0x5c604f81fe8237 0x5e2201c141040d 0x1c32358c6b10222 0x2bc06b470d853e) (w 0x1c8603382d48e3f 0x1c8e1d7843f08b9 0xa922e6c5cd0e41 0x1c961fa83f10566))) (q (q (w 0x812393c2f30741 0xac425847298392 0x962158c2d305aa 0x2f40a444b1846a) (w 0x42c0b9472b8406 0x81c04482028e5b 0x33c0ad803e8113 0x6fc21a415b819a)) (q (w 0x21400880068e5f 0x1cce22183348e63 0x1a326c64d04a5 0xc943834735810a) (w 0x52a383c35d06b2 0x16cc358811101ea 0x9422d9c6b1006a 0xc3a39bc21101c6))))))) (q (q (q (q (q (q (w 0x4bc251430f81d2 0x18ee31d81fc8e73 0x16de0b485b703f5 0x10da2e5c5cb02d1) (w 0x17cc0fe46898d12 0x1cf61fb83f28e77 0x13540b3473f851e 0x1d0e0df81e28e83)) (q (w 0x78a2fcc5f902cd 0x11aa3a2c4f10c92 0xb64357469b8d36 0x6e410a81fa8d5f) (w 0xe8c2f782b08e8f 0x7c02b82f30e4e 0x10a433c84068563 0x1d262c880d8880f))) (q (q (w 0xee01d803d0d51 0xf61f882b307e9 0x5b2159c2e10839 0x41432744d389a6) (w 0xa741b783588c9f 0x1aa605780d4853b 0x81a3a5c40907e1 0x130c242474d8182)) (q (w 0x5cc01786dc8987 0x81c04486dd82ea 0x115a3a8c1370e9f 0x1d4e23f847b065e) (w 0xb3a34dc69b08c1 0x764101475580b6 0x48408e81728eaf 0x1d6e11886d88eb3)))) (q (q (q (w 0x115a189c3250625 0x74c3ab427d84fa 0x9f613e845488af 0x10aa204c4090ced) (w 0x101421344558bb2 0x1ad635a80d68cef 0x1d5e1cf833108c9 0x7362fa81cd0409)) (q (w 0x2f406b8031040d 0x35c39882048ebb 0xae420747318eba 0x11f423d81410ebf) (w 0x5da3b0c1dd08ae 0xaec01f4763823a 0x1c9215dc0cb019e 0xcc41d147258282))) (q (q (w 0x13361d984cc8ecb 0x894111875901f5 0xe261c483408ecf 0x139600284e50d19) (w 0xe261cf86330711 0x18cc13082630719 0x1a360a08758871b 0x22421f81410e09)) (q (w 0x11f2382c7290116 0x1d92394c47b0ebe 0x1d8412c475f85b2 0xd3c18947618446) (w 0x9321a7c43f0627 0xbf413347458e8a 0x5c0bb42f785ee 0x194c1c547658022))))) (q (q (q (q (w 0xcbc1c382b50702 0x4ee09d874a870f 0xc0a1c5c2d90745 0xc40a5430384ca) (w 0x47407a875902ee 0xf2c20c474b8242 0x95a3b5c1870ed3 0x176437d476d8452)) (q (w 0xe1c23f46fb84c6 0x13f42fa438788f6 0x1dc62ec839c8edf 0x99a3b9c2950695) (w 0xfe42c242ff85fe 0x8c0ff45858912 0x4c42f385f302d2 0x1dd609883e48047))) (q (q (w 0xb4a3bbc55d0899 0x180202cc2f300b2 0x1dee0768779892e 0xc1603380550609) (w 0x16fa1eec28707b9 0xc40b9477d8676 0x16c339403182ee 0x2e40e282048ce7)) (q (w 0x1e0609483f28eff 0x5a23c1c3730c35 0xbdc0da47818f02 0x114c13347858bb2) (w 0xf1624483c48f0f 0xe6a2e9c4870ba5 0xa14019439b8912 0xa16247876a8067)))) (q (q (q (w 0x1d8232fc4970cbd 0x3d4204476181f2 0x102605d84e481eb 0x153a272c4870d15) (w 0x1234347454f84c2 0xe5624883948d17 0x1b0210ec48d0439 0x124c35d468f892e)) (q (w 0x7260e487048d77 0x181a360c48f0dcd 0xe4c1a34607892a 0xe560768394868f) (w 0x17722e6c0670b99 0x87c34546e78422 0x24c05582ba8e0b 0xee2049c005046a))) (q (q (w 0x5540a542bb874e 0xeb20aac1730062 0x15406c476b8a52 0xfc401e84128f13) (w 0xc151858a8f17 0x137e26f85c68547 0x3ea2c5c2bd0081 0x8123c6c2250446)) (q (w 0x9f4384478f8106 0x4a4101427d881a 0x23c048803a8f23 0xf12047c0c9018e) (w 0x31e1cd80918b4e 0x17a21e2c67b0789 0x19542e945a785ce 0x15c42e947938a92)))))) (q (q (q (q (q (w 0xf2c1dc4571890e 0x1e5e178842a8f2b 0x792061c0c30db9 0x8b41024799837e) (w 0x1e761d1801e8f37 0x8023cfc6390499 0xd5404f83070d12 0x8a4101430786b2)) (q (w 0x1a26114847a86ab 0xfa3d0c491072d 0xb606880cf005a 0x12123d1c4910be1) (w 0x5d23d2c74309c6 0x52e00180130296 0x16023a0c7410909 0x12b40f147a78912))) (q (q (w 0x1ea62fc824c895b 0x3523d5c12902cd 0x41425647ad8022 0x7f401481348f5f) (w 0x9fc1e947b183f6 0x18a23d9c46308c2 0x96a314c4c7091a 0x69412d47b58342)) (q (w 0x1c8414183a2834b 0x155c03182708f6f 0x122417086d284e3 0x42608481768f73) (w 0x9e435e83150dad 0xd7c1bf85c504ce 0x20402a815b0d56 0x442c88007028e)))) (q (q (q (w 0xfdc0f880d501ae 0x3520a3c4870226 0x1cc605786d78e62 0x11923ddc15d0e9d) (w 0xce416e47bd8efa 0xce602a871e85bb 0x343d880f1020d 0x19243cc81bf0e86)) (q (w 0x137c23040f18be6 0x2ce0598006820f 0x1ec6118822d01f5 0x1cbe2e384df0e5d) (w 0x165a3dfc2950b79 0x82c113839b06d2 0x1f0e01b80068f83 0x1a4202fc05f000d))) (q (q (w 0x89c39846918efa 0x10fc1f6835c8f8b 0x12f4200435d8622 0x67c0cc80fa8803) (w 0x1f2603280068f8f 0x128c26284cb01e1 0xc8c1a040298052 0x1044144862481e3)) (q (w 0x119c178854f09de 0x17fc15087c88823 0x153c133828304ee 0x1640c8858e898b) (w 0xe741af834d0c52 0xc441868557098a 0xf2c34d84410876 0x123420885c507f2))))) (q (q (q (q (w 0x1662e083df0426 0xe8c1cf837f05ed 0x25c04f86568823 0x19242f9879903fa) (w 0x3401444c5837e 0x1d0c0fe81fb00f2 0x13c432485f30f32 0x131a006c1bf049e)) (q (w 0x7fc0bd85f309e2 0x27c00381290eca 0x36406b80830d66 0xa603382130546) (w 0x1ac4001801b0b99 0x159c0ff812902f2 0x17ac00f80590007 0x19c109848d0be6))) (q (q (w 0x16ca00dc0290b86 0x5ec06c80d70eca 0xa400d84f1098e 0x6e2d285ad00ce) (w 0xa6135803b00d5 0x5ec38783b70582 0x1aec21483a508be 0x110422583f7087e)) (q (w 0x1a2c23785970bb2 0xd5c1af837306da 0x1c32380770622 0x154030805b0b1e) (w 0x13cc32a859b0086 0x17ac00f84f70966 0xee246824f09e2 0x35c359809f0a55)))) (q (q (q (w 0x27c06d405981b2 0xec02c406b812e 0x17ac31885f30b62 0x1234109824f09e2) (w 0x6c2e085a50b5a 0x9ae0c882b28077 0x9ac2c7805500b1 0x19ec01d85c50796)) (q (w 0x93c27884f70be6 0x16942d68213091a 0x6e00d85b10b82 0xee02a80e90b1d) (w 0x1c263817b0ec9 0x1acc04184f10286 0x16406c80d70be6 0x16b4109801b0076))) (q (q (w 0xd400341438b4a 0x1ad4359801704d7 0x37c2cb42c18106 0x36416080d68623) (w 0x16b40a1801b0076 0xf84397401b88b6 0x17cc2e8865503f6 0x3412784f109e6)) (q (w 0x171c0df8213091a 0x1e62006c46709fe 0x35c04b809f0cd2 0x3401d814381b2) (w 0x171c0df821302c2 0x16b400d845d076a 0x19c001400d8b4a 0xe2f985eb0c62))))))))) (q (q (q (q (q (q (q (q (w 0x20c0ba876504d5 0x9ae31885ea8037 0xb2160c23901f5 0x8d4258860b03b6) (w 0x40418a43b786e6 0x11840f38419067a 0x158c26e854906f2 0xa621f0c3cb0906)) (q (w 0x8d4160429984ca 0xacc30f8058846b 0x1e9c35e867b0c56 0x1df43d142c18912) (w 0xb9c22fc5bf003e 0x18ac1f044b38b7e 0x25c160805907c3 0x24c3aa80d90796))) (q (q (w 0x3ec0d0858f02f6 0x68c2e2819b032a 0x312265c45b0b82 0x19c06b86090e92) (w 0x1c3c01444ef8c62 0x12d4285859b0586 0x15442a3828f074a 0xb8415983f30f16)) (q (w 0x1d542d880770812 0x5ec021806702de 0x17042e283cb039e 0x16404b83e08053) (w 0xb04277802901b2 0x119c30583cb0826 0x116c2e0848902f6 0x3ec25984cb0b2e)))) (q (q (q (w 0x6842c7819b032a 0x169400681a30b8a 0xacc33d87a68053 0x99c13885b10c62) (w 0x15d402cc37f0136 0x1d541e5802d01b2 0x165c0ed80930c16 0xa4105821b04b2)) (q (w 0x1694259845b0b82 0x3ec0d0858f02f6 0x1714244819b032a 0x169a014c00d0346) (w 0xe5a03bc5bf0efa 0x7c2df82e706d2 0x9c431842b38912 0x26c1bf86bf04ce))) (q (q (w 0x3642ba802d012e 0x24c0ed87550c16 0xb0607d82350962 0x27c06a80970d7d) (w 0x6fc24482c389ce 0x1cca1f0c5970436 0x1e2c06a83a5012e 0x5bc3aa84090176)) (q (w 0x6540d1846700ce 0x86c1f084ef0286 0x163c25982c10b2e 0x12240cd81950342) (w 0x6fc00681a30b8a 0xa62d280290b8e 0x117a0a1c3670b79 0x168a1f0c5bf05be))))) (q (q (q (q (w 0xdcc31885eb028e 0xfc04080cd06be 0xf8401fc60b01aa 0x163c2d880070156) (w 0x1540338061090e 0x1d64093803102ee 0x97411a8239023a 0x912066c25b0416)) (q (w 0x169423380cd03de 0xa42d0825d04b6 0x1640164029801a 0x182c1db80d90796) (w 0x24c0ed87550d3a 0x165c2df82350962 0x5ec01480dd01d6 0x65407d81a10b1e))) (q (q (w 0x68c2e284890336 0x16fa02cc42d001a 0x37407585970582 0x1642e381bf0b1e) (w 0x6840ca85c50912 0x342d281a30336 0xfc2df40598052 0x163c00380eb0156)) (q (w 0x1540338061090e 0x1d64093803102ee 0x97411a8239023a 0x163a018c25b0416) (w 0x91406e815300aa 0x119c2d280310b2e 0xa402c85a104b6 0x18404d400d801a)))) (q (q (q (w 0x27c06a80d7010a 0x93c27885f303fa 0x84c246800d036e 0x7f2014c5a50b5a) (w 0x36404f80970a22 0x6dc014803b01ae 0x16942d68213001a 0x121427d87008053)) (q (w 0x74c07d4031891a 0x96c12c819b032a 0x16c41f0858e8077 0x75414981ca807f) (w 0x36014800d0076 0x1de2014c3d70ced 0x1104356405982f6 0x93a066c479084e))) (q (q (w 0x7c36d414789f6 0x54e2d685bf092e 0x1662df801f00b1 0xf2c23085d50831) (w 0x8e60fa86be8397 0x8fe11f871701f5 0x19fc1ab84410df9 0x65c0ce823e848b)) (q (w 0x67600f85ea832f 0xf2c21d86410b89 0xd04232844f0646 0x18cc22d83310b82) (w 0x13d42ef819d073e 0x6fc2e3824f09e2 0x342e485a5036e 0x1b440fe419d8b5a)))))) (q (q (q (q (q (w 0x17cc2d281e5012e 0x67412784f10c92 0x159c39d419d8b5a 0x171c0df824d09e2) (w 0x154249817b032e 0x35a0cbc0e90b1e 0x1543c4801b8036 0x6740cb80e90b1e)) (q (w 0x342e485ad0926 0x182c13341978b4a 0x16423e8633089e 0x2b416740598b92) (w 0x25c06a80d90156 0x192402c85c70f32 0x124c0bd825309e2 0x6e00d80d880b3))) (q (q (w 0x35406c80ab059d 0x8fe05484ae833b 0x6740558081019d 0x6c030805b000e) (w 0x65c105800d00b2 0x11f202cc5a50b5a 0xe7c1d082f70656 0x3a42c780ed0b7e)) (q (w 0x17240cb820b00b2 0x165a02cc5ad001a 0x16b42d280590dce 0xe8400f405b82f6) (w 0x1714211805b00c3 0x11e42e083f70ed2 0x19ec00685c908b6 0x165c108825109ee)))) (q (q (q (w 0x77c0bd85ad0b4a 0x171c0ab80590486 0x94427885f30d6e 0x1642cb821102f6) (w 0x171202dc5a50b5a 0x56407d8769033e 0x11fc2e0845107ee 0x33e0bd845b08fa)) (q (w 0x35c1ab80110cc1 0x65e04f864501aa 0x1adc02d80cf0b8d 0x342e48493032e) (w 0x13dc33d84f10be6 0x165c10880df0496 0x16b40bd85a500b2 0x90c07b811080b7))) (q (q (w 0x10140ae81550296 0x16400685c9019a 0x7c242405b80b6 0x33e033801a819b) (w 0x84402d81470ad1 0x16b42d280590b2e 0x1d5c066405b88b6 0x93c27a84fb0bbe)) (q (w 0x170402d85c50796 0x1642cb821108b6 0x139a02dc5ad0b4a 0x171c0df81970bae) (w 0x1642cb821100b6 0x54a02dc5ad0b4a 0x11841e585c50ee2 0x93c19884f50bbe))))) (q (q (q (q (w 0x1704220844f0c96 0x342e4845b08fa 0x169402c85970422 0x912066c05b0b5a) (w 0x1adc00f8631013e 0x17cc2e885eb098a 0x171c0df824f09e2 0x342e4805b019a)) (q (w 0x169402c85970422 0x124c2d6405b8b5a 0x33406f805a819b 0x16602c85970b5a) (w 0x35c04185910189 0x342e483710f12 0x16b202dc05500b2 0x1540ba4111872a))) (q (q (w 0x3b400f8690828f 0x17241c285ad0b7e 0x52e02c835f001a 0x20c1a880370189) (w 0xde16980d901ae 0x7c2df877d01cd 0x52c2cb805906be 0x20e0bd85ad0b4a)) (q (w 0x7408083cd0231 0xa000c4bd0002 0x4264813507be 0x840a6845b0b82) (w 0x3242e381b9037a 0x12dc35b81ff03fa 0x13c427984f50be6 0x19142c780e30e6e)))) (q (q (q (w 0x5ec041837100b6 0xd7c00685c902c2 0x52c2cb821100b2 0x16fa000c5ad0b4a) (w 0x1641af801f0222 0x16940a585970422 0x197413540038b5a 0x13c42f981ff0252)) (q (w 0x19142c780e3049e 0x1724001837100b6 0x165c1088059001a 0x42d685a50296) (w 0x342000c5ad0926 0x76c240802d057a 0xe11b850903ba 0x39423e844100ed))) (q (q (w 0x8dc24780030b2e 0xe2c785bf003e 0x163c17380eb0f41 0x7c2df800306be) (w 0x6840ca819b01f6 0x16c2001c1a30b8a 0x146c16c82e10f6e 0x762e2847b07ee)) (q (w 0x18c403382ed006d 0x11f41c28381003a 0xc12c81dd0cfe 0x3ec2c7848f046e) (w 0x66c0d081950b8a 0x342e4817b0346 0x19dc3a540038002 0x19c01f401d824e))))))) (q (q (q (q (q (q (w 0xc070801b00aa 0x342e4823d0b2e 0x412d85bf0002 0xc140bb401b8006) (w 0x3ec08e801d0c16 0x96c31983a10476 0x172400d85a104ba 0x860018001001a)) (q (w 0x82c3ac81290d91 0x33c318402d84ba 0x742e2848f005a 0x8dc11d80fb04ba) (w 0xdc432280030002 0x172400d83850b4a 0xc12d8021001a 0x3b401840018002))) (q (q (w 0x17242d2801f0b7e 0xeb438740038b5a 0x126425184a10a4e 0x79c097812b0016) (w 0x179c324859b02ce 0x13c40df81b9037a 0x123426387450f3e 0xe8a006c1050426)) (q (w 0x163c18085ef080e 0x5ec0c381850b8a 0x14a409784a48037 0xea40fd810300f2) (w 0x6fc3a187990d6e 0x170200ec5c70e5e 0x174400e802188b6 0x131c27886490be6)))) (q (q (q (w 0xf7c001801b001a 0x16742e485ad0426 0x131a006c5a50002 0xae4133401b8bf2) (w 0xb62148679003b 0xc042f786f70746 0x5ec0c2858f0063 0x41430a85c50036)) (q (w 0xde2e181310b92 0x149c1fd83ab0ee9 0x6f424c84a30942 0x8c0fd8747037e) (w 0x40c07f85f30a76 0x84c263801b09e2 0x7437b401b8262 0x1bec18084290bde))) (q (q (w 0x61c0c285c50b1e 0xdc2e0801b02f6 0xc2ce800d0b86 0x169400085c90b5a) (w 0x3634c81e28007 0x163a00dc6a502c9 0x3fc0f1401d8362 0xde09885c28047)) (q (w 0x16ba01fc1810b1d 0x4ac097810301fe 0x16e082802080b3 0x9c2d7407782da) (w 0x16f408180ff071e 0x165c0bd857502ce 0x82c10d821904b6 0x10c2b5820103fe))))) (q (q (q (q (w 0x18ac2c1850100ee 0x7c24284d50d7a 0x7a203bc5bf0916 0x3542e08097020a) (w 0x27c0fc808388b6 0x122c00f848509c6 0x1cfc23740c98b7e 0x160c2808361071e)) (q (w 0x33e24586bd0caa 0x24028803f0b5d 0x36401780bb000e 0x33c2de803f81aa) (w 0x1640b581e7012e 0x121427184d509ce 0x4a42df848b003e 0x4c42e1812b025e))) (q (q (w 0x33e082869c8177 0x82c12d817b02d6 0x121426a842d0176 0x16fc245801f0006) (w 0x42ce85a50b92 0x34604b81e68177 0x10c0b180e581b2 0x138c03b80c90176)) (q (w 0x1694000859d090a 0x16fc245801f0006 0x158409940778b92 0x7c03b84df0bd6) (w 0x1de2e485bf0916 0x173a05dc1310985 0x116c04185c103f2 0x20e27184d5013e)))) (q (q (q (w 0x47c2e240c9890a 0x15a42bb837908de 0xa2422d80830b82 0x155c13383a30662) (w 0x204305815b06fe 0xd0c385805d000e 0x16f432280c90c62 0x3540088043090e)) (q (w 0x1712040c09f01ae 0xfc437483a50f2a 0x173c0b5812902f6 0xfdc0f384e10c6e) (w 0x20c298857708de 0x10b434e8105090e 0x134431381e68107 0x20c2e1813102da))) (q (q (w 0xdb4133869d020a 0x20430d835f06de 0x35c06a8043012e 0x352040c42d013e) (w 0x242d7408381a2 0x2ac11a80070226 0x2940ae86cc8193 0x3242cb837706ce)) (q (w 0x79c04b80d9005e 0x4bc094825b04ba 0x20c09885c30256 0x1af431581ff00b2) (w 0x1214271808109ce 0xc03b85c9090e 0x2962d280010b3a 0xfa068c04301c9)))))) (q (q (q (q (q (w 0x2942de81e7012e 0x164068816b02f6 0x138c0ff812f0256 0x1214273862b09aa) (w 0x1dc04084870d7a 0x1694000859d0b92 0x29606885ce80b3 0x13ac27486370c4e)) (q (w 0x3ea073c10503fe 0x171407a82f10d8e 0x3ae0bd81890b42 0x17bc1fb82cb07e5) (w 0xe341b3829b08de 0x4062de85c90b2e 0x1c08080ab0105 0x133c32a806300ba))) (q (q (w 0x189c07284d10c4e 0x4062e4848709a2 0x9640f7857b05a9 0x44c064801904b6) (w 0xa8c2d780c5000e 0x11c06c80d70c12 0x1694080816b0086 0x163c07585c1020a)) (q (w 0x42ce800300ee 0x364021816a818b 0x19ac27580970c6e 0x4ac07580c503fa) (w 0x163c0738129025e 0x172404086310562 0x170408280590b4a 0x167403b800308b6)))) (q (q (q (w 0x60c18a40598002 0x3d413c85c5018b 0x11bc236837704ce 0xd7c1b9836d0caa) (w 0x79c30d829d09ba 0x1724243809701a6 0x42ce85c1020a 0x1dc0bd825d04b6)) (q (w 0x7bc1bb40c98006 0x18ec01f80c90aea 0x16940bd825b04ba 0x16742e081050006) (w 0x1dac387403f8002 0x3260de85af094a 0x138433580090a5e 0x39404b80bf000e))) (q (q (w 0x2fe06c80d70c12 0x24041802f0a0d 0x189c1f481fd0192 0x5ac26784d10c56) (w 0x4ac01f80bf0086 0x41402c80e7025e 0x10b41ef845b0b82 0x16742e480770102)) (q (w 0x29201fc5a50002 0x3440b64059820a 0x189c02c869c814b 0x7fc27584e90c6e) (w 0x20401f85c30262 0x167421680770b4a 0x6a01fc5c90002 0x7dc0fa80d70086))))) (q (q (q (q (w 0xef4003401b813e 0xbc05880ab0c62 0x25c02cc0d501b2 0x18dc313858103ce) (w 0xac42bd408189a2 0x6431881ef05aa 0x138c0568007090a 0x36406b86090aea)) (q (w 0x5ac0f9804303c6 0x1704082808102ce 0x4840bd859d08b6 0x165c105825b04b2) (w 0x1724243803f0436 0x400180770b4a 0x35c3158170807f 0x5b4052804309ba))) (q (q (w 0x27c04140ab8262 0x121427384e3015b 0x1adc24f81e88163 0x133c268862b0c4e) (w 0x171c0df80b0817f 0xc2a058c5c9090e 0xd1403f831b0982 0xea421b85d30a4e)) (q (w 0x137424e826d0caa 0x27c06a8083012e 0x172405880ab0c76 0x1fe26f85c7037e) (w 0x16f2058c51103f5 0x28405385970f06 0xea419a40a1813e 0x4bc05084a30a4e)))) (q (q (q (w 0x27c06a80970162 0xcc423140a7837e 0xd7c068c39f0163 0x17cc2ef856f0ba6) (w 0x29c35b80d389d2 0x7ea072c4870b8e 0x121c0df813101a6 0x6fc05f807e81a7)) (q (w 0x40c072407f8b8e 0x171c28280d300fe 0x171203fc4df0b92 0x18c419883cb0c3a) (w 0x12142ba846308c2 0x192427180430ac2 0x414040874302d6 0xf442ec85c48103))) (q (q (w 0xe7c1d184a706fe 0x4c41d483310a52 0x804397846308c2 0x1924315826d0ac2) (w 0x6fc3a1801b09ba 0x5ec04082150432 0x82c10d859704b6 0x17242e3848709be)) (q (w 0x1afc24f84ae8037 0x90439783a90262 0x172424385c7037e 0x18342b5859281a7) (w 0x13841d486370262 0x16404b81e5066a 0x3fc253852901a6 0x165c0bd80810036)))))))) (q (q (q (q (q (q (q (w 0x86c10c821504b6 0x121c26f807f0416 0x6e2e381bf0b92 0x163a02cc1bf017d) (w 0x10c02b85b70312 0x1dc01f801a80ff 0x42ce85a50006 0x121427d865e8007)) (q (w 0x16b42df801f092e 0xfe33b85c48037 0x4cc34783210899 0x5fc253855d0676) (w 0x78c3a181f302ce 0x15fc26a84e30bbe 0x83c24b8105090a 0x6c0108077841a))) (q (q (w 0x119c00f85bf0b5a 0x1694000859d0006 0x128c097823e8103 0x10e4222807d0616) (w 0x130435e826d086a 0x181c15683e6817f 0x128c076802b08be 0xea409884af00f2)) (q (w 0x129c25f8545017e 0x8c08180f30942 0x1ae427d84e30e86 0x6fc35e84850d7e) (w 0x167403b80810b8e 0x7c00184670002 0x83410785bf092e 0x6e2d685a50036)))) (q (q (q (w 0x414142852d03c5 0xf9c1bd84da80ef 0xae054802b0b7a 0x79c035c04300d5) (w 0x414040c1ff02da 0xf241e5803e8153 0x3c0b583bb02f6 0x3e06481e70016)) (q (w 0x170c054812f0256 0x4c4040403f820a 0x3bc0df803e8103 0x135427183e90102) (w 0x1af4242857f0c56 0x12440108081820a 0xea422384348153 0x1afa064c52701e6))) (q (q (w 0x40c06484a300f2 0x8c097812b0e86 0x6fc35b80bb03f6 0x9b427180a90b8e) (w 0x20435e84850c56 0xc000859d0b4a 0x2a62df8491003e 0xf2c2e281ad0ced)) (q (w 0x101438c40bb8792 0x2ec2e286f501f6 0x69c33b40bb8796 0xf241e580bb0b8a) (w 0x53c09581668177 0x16fc24887bc81a7 0x135c022819281cb 0xf2c1e684bd0b5e))))) (q (q (q (q (w 0x9240f3800b01ca 0x5b40b381b9020a 0x41406985df03e6 0x15fc26a84e303c6) (w 0x16fc00f8491090a 0x2a400d85a5020a 0x1e9200dc0010b3a 0x16fc00d869d0922)) (q (w 0x165a022c5a5003e 0x4ca051c0a30056 0x14a425380d383a2 0x53c06480bf0752) (w 0x1af4136806b02d2 0x15fc2ef848509aa 0x8e424881bf095e 0x12440df84af07be))) (q (q (w 0x53c06984a081cb 0x1ac03c860d0932 0x121427184d50f32 0x28c248857f0bbe) (w 0x82c25780e50b86 0x6fc24886bd0d72 0x111c253406b8b8e 0x1f41d484370a52)) (q (w 0x1af413680c9017e 0x4ac06484a30d7e 0x6fc0358131025e 0x40c07f80210b8e) (w 0x124435e826d008a 0xc000859d0b4a 0x6c05485bf003e 0x11620284288037)))) (q (q (q (w 0x6142e2858f0602 0x3a035c17b030e 0x4ac2f386490b36 0x9343d484f1025e) (w 0x41424985c300d6 0x1cc1458380801f 0x1ce02183a30742 0x18ac31380ad03fd)) (q (w 0x173c03ec4cf09a2 0x17142c7830100e6 0x1ea40bd8187030a 0x414249800f0262) (w 0x340358036801f 0x6fc00740a38e8a 0x3e08284930146 0x61c054c6f70b89))) (q (q (w 0x151c0e580a8815b 0x59c26885e70bbe 0x171c23e844f015a 0x41424981bf03e6) (w 0x8442cb83850416 0x1dc2e240a9801e 0x1de23f83f7080a 0x163c056c3010741)) (q (w 0x2fe0c381850b8a 0x1dc2e1813102ce 0x2a40f184e10c6e 0x82c1088597070a) (w 0x126c007c105001e 0x1674001801b0b5a 0x1a7203bc5a50002 0x4bc09584a30192)))))) (q (q (q (q (q (w 0x7940fe81fb00f2 0x13c432485f30ba2 0x3c2e1806b049a 0x124c05180ff0206) (w 0x10ac33783a08147 0x6142e2858f0602 0x13c4126817b030e 0x28c09881fb0be6)) (q (w 0x3c2e0849300ee 0x1674001801b0b5a 0x118a051c5a50002 0x158419a8253013a) (w 0x10d42ad85d109f6 0x12fc1d4845b0b8e 0x124c25680ff0942 0x106a04ec4410b82))) (q (q (w 0x2a6270867b0d96 0x3cc069c0990945 0x78c01181e50206 0x171404e812f0152) (w 0x11fc23e83f7080a 0x3c24985c300d6 0x2fc2564023870a 0x1e401584a280d7)) (q (w 0x1af435f84af0d72 0x14fc2ef80d08057 0x11f41fb84410eea 0x124c21683ab08fe) (w 0x27636a863080f3 0xf9c29f85df0f65 0x11041fb8307051e 0x171404e867f08fe)))) (q (q (q (w 0xe1423f409d870a 0xcb42be840e8153 0x18cc1cf82b70682 0x27420a80a90742) (w 0x3c24980790b8e 0x4c403580ff07be 0x12fc29c802b070a 0x3fc07984a1094e)) (q (w 0x8c098806b0206 0x8342cb838500ee 0x28c105820f0422 0x16742d285ad0926) (w 0x3e00d80030002 0x101402285230bb1 0x13402585ae8047 0x163c03982f30b62))) (q (q (w 0x17140be81890306 0x5b40b3817b0046 0xae0df85c700fa 0x3ea025c0810d39) (w 0x69c0d686f50e32 0xfa011c4050046 0x179c32485f30b36 0x1d7c1bc403f837e)) (q (w 0x151c2b0804d883a 0x8c2e280bb007e 0x1ae0df85c70b86 0x1184253831f0eed) (w 0x1ac2b0818306f2 0x171434e80bb007e 0xac095804b0046 0x6e423385c3019e))))) (q (q (q (q (w 0x2aa015c1bf0b8e 0x33c01fc13100fa 0xb2015c1bf0056 0x16c01f402d8652) (w 0x123c2e280230b86 0xae0df85c70056 0xfe26a84e30149 0x171424780bb0099)) (q (w 0x171c34e804b8046 0x15442b484850dca 0x171424780cf007e 0xfe10585c70046) (w 0x11f421f808b069d 0x134422886270106 0x5ec090816703da 0x96422d825b075e))) (q (q (w 0x7cc01f80cf0416 0x6fc2e381b70056 0xc000859d0b4a 0x32015c00f0036) (w 0x96a006c42d019e 0x5ec1f8839f08ee 0xde402583a50662 0x19ec29785610772)) (q (w 0x2ec0f184e10c92 0x116c2e081050102 0x170c01185c5091e 0x3600681290262) (w 0xda01fc05b03c5 0x5ec08281670096 0x1584242825b0d3a 0x1924271867b0c6e)))) (q (q (q (w 0x82c216803f09c2 0x1ebc2e04037801a 0x4c412d845b02f6 0x123c2e280230b86) (w 0x1694006820b006e 0x6c00180010b3a 0x154a006c02b001e 0x101428f847b074a)) (q (w 0x80409481310b86 0x1912011c62b04da 0x8f401bc19706e2 0x10c0b5817b04b6) (w 0x18c201fc09f01ae 0x1a040da867f0562 0x96412d812103de 0xfc31d820b0046))) (q (q (w 0x13742718637090a 0x12e2ce81e309c2 0x13603f87970b89 0x18cc1c486670999) (w 0xdc400a80510742 0x1342d886310c8e 0x96c12e86f5024e 0x10c04f85cb02f6)) (q (w 0x79404b80d901aa 0x171c0fd84e90c4e 0x34c064404d8c16 0x16e313868703ca) (w 0x29c251844701e5 0x16c27486b70142 0x134098812f0256 0x1ce2026c5c70586))))))) (q (q (w 0x1ae35f84af0132 0x18c415880330369 0x85c1d180f300d6 0xdf42cb80370f0a) (w 0x19fc23e83850702 0x48407d81cf03ba 0x82c12c825b03de 0x41408180ff009a)) (q (w 0x16742e3804b01fa 0x18ec02c803e8097 0x32405084a2807f 0x7ec098812f0256) (w 0x79426e862b04da 0x13604f80d5012e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523887),(1,2064570),(6,1990842),(7,1573050),(13,1835194),(14,132504104607760),(15,1835103),(16,1990758),(17,8458391275227342094704621407035418),(20,9335137998015349260457),(21,1523763),(22,1085489020795486384),(24,132506252083345),(25,9335137988668561154249),(27,1139534411252326427),(29,106115490013359),(30,129207784546474),(31,5132006761076464856173586648784934),(34,1139543212648169648),(37,626470808192393227727509348402),(38,37386870111113082945971129541627961350),(39,10335953035),(45,8539179201386686466727902776999942),(47,932341339932188806),(48,14765654111),(68,103366643761299),(70,133055135768755),(71,5760432126539666088248067928236038),(72,14056981996249687916592),(73,7121258458552978268304),(86,132506252443793),(88,206722749694068),(89,842259452384067718),(97,8080516174183870578843),(98,37783248910037095853465647),(99,37783101309053563100954672),(102,1572993),(119,170431214927919),(120,14564352200),(121,222104838832168),(131,1693492014597800040),(132,792729753027199111),(138,1819482840048697383),(141,11879637135),(150,32340684347767820887670790),(153,25233883233),(156,8523206506205483950226),(157,1085496717980590253),(161,119855156797469),(163,96768768688273),(210,106115489964177),(228,9003105586046356021395),(230,8929070911222122234002),(235,134702725243050),(245,1573049),(270,1441220604597805088),(272,114852675792886372512473117),(303,222656742391880),(312,1013426478284087431),(315,1035947225267167434),(318,9335142504910625865901),(326,3187027),(331,32039522943649617906057222),(332,1089994819580321997),(339,8634067138824709456076),(341,1139543762806735053),(343,990912328639324365),(344,13892722783),(345,8264704357099855126545),(349,13208386729564038815782),(359,96217066496138),(360,1103511116020621519),(366,106390194929471083222999072),(373,132505379938511),(375,576522881623375960),(379,123709286916241),(383,1085484072456257681),(385,8265100726655300206736),(391,1441214009541402641),(392,10469515297),(393,121510196109458),(394,4612213001713512677416),(403,936862535503929483),(412,102816082534545),(415,1139544860908855483),(419,4722848418613416312911),(420,4722789871818260496410),(423,73753441132047226266411154),(425,14698537099),(426,1139516821147631786),(430,604188190085763263703031169171),(442,1080959577744744497),(448,139103322218696),(449,123709890822301),(451,1139540462124204220),(453,15101263953),(454,1135030815786868892),(459,4722803383716721328160),(460,106115221495953),(461,14020088508102268911676),(478,13892763783),(482,15680295474736128458800),(487,4612194985115711602740),(493,76171219020333936612565192),(494,131957033410728),(503,76171182131347189529133243),(510,37783101318056363772248104),(511,8855306451275415355536),(512,33853944816841031007174696),(513,1058449279075868826),(516,128657558978707),(520,123709554925713),(541,1099011915446370482),(542,123709890977992),(554,1085495068646342832),(555,102816753819818),(556,16443482301),(570,66801195268999683409158331),(578,28992077918),(596,1085497268072095913),(597,129207784136843),(604,3547421),(605,33853797224871843798024232),(617,4722789847075960176654),(618,3547439),(620,168776242905094),(623,16913416309),(625,3547447),(626,68727195025496),(630,1044962122311188519),(637,3547457),(638,1053937981860438171),(639,16912392294),(640,3514715),(641,132504104689837),(646,3481935),(647,3514703),(649,21542994014),(650,3383643),(651,869297544366366874),(652,8707921672962785788108),(655,1139543212648317098),(656,3514721),(658,11843386218203490943024),(663,3481959),(666,120960977551547),(670,1914089222441615402),(672,114912858300570),(673,132504104698001),(677,4612194984016065790000),(678,38689795660247138023374880),(682,316932297315451575566866841614),(683,123709286916303),(687,990898033444233364),(690,11677786151),(693,221199),(694,9335151511563212128460),(696,563013181648896060),(697,103366643826845),(700,70375724269656),(703,28186771550),(704,28455207006),(705,28723642462),(706,4612194984016132948048),(708,1135039063399211201),(709,1067447680156934282),(710,14832836817),(712,1237131),(714,129207784038539),(716,1134992872366907451),(719,12987084341976316379168),(720,12953493680),(724,1666400589322010674),(730,792358097817877906098198421536),(732,12953551028),(733,9298244509318241714379),(742,8634058125027579388042),(743,1360143715469180942),(744,3383667),(748,132506252378321),(749,9298244509318241452204),(750,4722789856972772868128),(751,3449209),(752,3088705),(753,4722888957605387304992),(754,11806492730053185765393),(755,3383599),(756,38689906309194081014251552),(757,27717009502),(758,1261583),(759,15101239504),(760,4722803383716452892704),(762,102816753819802),(763,226507986206824),(764,1445681871819456550),(765,1058470171206344843),(766,119311240405195),(767,977397681265098894),(768,576512433712398368),(769,1058448728514674830),(770,1360143715536330794),(771,1441214007527989280),(772,1204366),(773,1843405),(774,11142315338119512449038),(775,1094477525801844870),(776,1053937981860438159),(777,138554908508345),(779,1058448728581857422),(780,1139543212648366288),(781,123709823869082),(782,132506252411087),(784,96217066496134),(785,2892097),(786,132506252411081),(787,3449143),(790,1013426478418354380),(791,139103322177743),(792,14631419999),(793,15101296841),(794,139103322202313),(795,3481903),(796,1445681871819423758),(798,134706416525492),(799,1139543762471190745),(800,1139544862318485724),(801,15435423783),(804,3383607),(805,522465939649167392),(806,4722659243236253761558),(807,4722830405311532490766),(808,139101174358189),(809,139103053766856),(810,3416445),(812,869298643810074670),(813,13893066891),(817,1058448728581857446),(818,102816082477195),(822,316932297315451575566598406158),(824,139104395731117),(825,102816149790859),(826,932347939015483531),(828,132505715417264),(829,3481969),(830,1058466322915647686),(831,1139544861244612796),(833,11806492703663698739217),(834,123709823754385),(835,3449203),(836,1139544861982597307),(837,4612208486566060326944),(838,1058448729185837225),(841,990912328639144083),(842,106115422896285),(843,1441220604597633053),(845,4722929496601989546044),(846,933990),(847,3481963),(848,1163287),(849,101716906614956),(850,20334395430),(851,1135037413930541228),(852,12550643862),(853,1085497268139204777),(855,132502963167313),(861,8892393607395178717216),(862,27918336094),(863,70375052820502),(864,14020088509202183315548),(865,114363102478471),(866,128106058088617),(871,129758143275051),(873,38690238422652149052342320),(875,12617998490),(876,1089974476467503274),(878,792729753094414482),(879,15637946537),(880,1085496718383251629),(881,70730204205267426326708425),(882,12953550897),(884,132506990485680),(885,1085495067505336465),(886,1139516821147566234),(887,133053592002706),(888,139103322177736),(889,1855553419583291424),(890,139101174472872),(891,132506252443860),(892,1058452027854921882),(895,1139543212648308937),(897,9298244509318174679241),(898,4612208486566060097565),(899,986403230916870298),(900,1139544862318100653),(902,8929282598548832723151),(904,139101174456504),(905,1058460275534053515),(906,1094477525197996179),(909,1058448728716075162),(910,37783101318067909449809972),(911,12550643854),(912,114363102445743),(913,1099006967375610034),(914,71032730812578761746538634),(915,123709823770769),(916,9335151511563211866284),(917,70729097265498520043225243),(918,1040428282691272873),(920,12617998493),(921,563013181916987414),(922,98416425255046),(926,129206173646957),(928,4722789847626051567654),(934,120409141239978),(935,846779546095444138),(936,846779546095444141),(937,1139543762470928564),(938,11745247375),(941,9335142475223274987690),(942,12617998475),(944,9335133471323024957615),(945,833262699832221838),(947,7121294495598213718186),(948,13577380161132188983344),(950,1139516821147680944),(951,70729060363004822636822699),(952,1085491220020134100),(953,104576031423286146071388186),(957,53332622712880),(958,1835097),(959,103366643851411),(960,91282607302564259926761486),(963,1139545409590984885),(966,106115557187752),(967,846779546229465235),(968,103366643826731),(969,1661896989694722108),(973,1139513522210095258),(974,14497218655),(981,1360181098931675174),(982,10335936647),(984,139100906021032),(986,106115489980561),(988,37783101309054662545375249),(989,8744598960837414461610),(991,119853948723275),(992,940892767501396916500603691105),(993,936862532349608070),(994,12953542813),(995,132503232192687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1142521,get4 s1142521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1142521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc041e3801500d1 0xa421583b305e2 0x96c12e86f5024e 0x4bc095805a80b3) (w 0x1640bd81690c1a 0x36406a8043005e 0x18dc31381e5012e 0x1340fe84eb09d2)) (q (w 0x41408180ff0b82 0x16742e3803f01fa 0xbe025848f0b8a 0x133c30680490b61) (w 0x189401185c30066 0xe141c080370dfe 0x163c0ee867f08fa 0x5ec0d381b101f6))) (q (q (w 0x82c12c825b0242 0x12c24785c5005e 0xac00685c70b3a 0xc00085a5001e) (w 0xbe417f40018036 0x6bc0d480fa8007 0x7740ec847a801b 0x10a43748386801f)) (q (w 0x8e07485ac8037 0x70a015c3c509ed 0x4dc2ed402f89b2 0xde03281788067) (w 0x155201fc1870bb9 0x2ca025c1850092 0x61c300404d816a 0xf3c20e40598926)))) (q (q (q (w 0xfe24a803e80b7 0x3ea035c22b01f5 0x41415d407382a2 0x1e611d827c80ef) (w 0x1f607c82370e51 0x69203fc0490b1d 0x2bc2fa4081844a 0x172426f846c8107)) (q (w 0x1e607c80788133 0x162a02dc05b0835 0x2143c7409d82be 0x24e07c80928143) (w 0x1da2051c39105b9 0x12442f440a5891e 0x2a6243869a814f 0x16a055c26304e1))) (q (q (w 0x374047405b890e 0x28e24880a2811f 0x1a0a059c3930ee5 0x124c30040b58926) (w 0x2fe24486d28177 0x1e1a064c2630605 0x33e329847d0556 0xe72068c0b70a2d)) (q (w 0x17bc1a040d386e2 0x24436040e58746 0x39e33d805a8123 0x182c1d186e301c9) (w 0x3d619e83fc81d7 0x11a2080c2e504bd 0x402088c44906d6 0xb4a079c0f305c6))))) (q (q (q (q (w 0x31420b410182de 0xb641e58461083a 0x17e412840c58746 0x47e28986828233) (w 0x16d201cc039064d 0x1532095c5eb09e2 0x19fa097c4830796 0x18fc07c815d0c7a)) (q (w 0x1c3420740f986e2 0xa641b8863f01f2 0xa242dd40f9803e 0x4c613b829f07b6) (w 0x4d630381870c71 0xa9a02ec05d0e25 0x4a439e414b855e 0x135433d81690836))) (q (q (w 0x536241855b0ab2 0x4c2058c4830161 0x4c6141867d0e06 0x16ac0a9c0c10dad) (w 0x5561058599043e 0xa9a069c0d3003d 0x161a0adc265061a 0x7a0aec0df01d2)) (q (w 0x3a42aa415f81ca 0x8242d68129030a 0x1b5c042820b08ea 0x10c05c858f01aa) (w 0xb5400382b10b3a 0x3ac141805d0e42 0x431983a30156 0x98c130801f0906)))) (q (q (q (w 0x31a02ec63102be 0x64409740ab8322 0x1aec38e85c4818f 0x177c237846507ee) (w 0x112c27984f50caa 0x37c32586970892 0x9e424183a30662 0xdcc2cb835f02be)) (q (w 0x165c0aa805d003e 0x1742e4801f06e6 0x4be1ae871481d7 0x4404d87350812) (w 0x35c06a84590b22 0x55600080c10dae 0x17400f815f0c66 0x82c0a9800082c7))) (q (q (w 0x2c42b1865508da 0xd7c0b185c70886 0x7c241879d0c66 0x18d42e4805d02be) (w 0x2c602e815f003e 0x34a0b1c21f0735 0xdc409840d381f2 0x98c00f86f70c3a)) (q (w 0x3e6058805d02be 0x1cd423184410e45 0x94c27a80d50bbe 0x18c02b837502ba) (w 0x1c84150834d06a2 0xa0c13b85ff0cfa 0x57c13184830662 0xdcc22d80f90162)))))) (q (q (q (q (q (w 0x7c1d1805d003e 0x184c12c405780c2 0x35439a872308b2 0x19f41a6835100c6) (w 0x9dc2ff835306e2 0x16b43ce86330506 0x98c00f845b00ae 0x15e058805d02be)) (q (w 0x46c087811d04b9 0x18c1d9845d078e 0xa0c2ff867d0e42 0x3ac2d6879d0512) (w 0x2c402e815f04c6 0x18600f83a100ae 0x3e405880d300b9 0x172202bc06100ae))) (q (q (w 0x165c2e185c502c6 0x15c16c80c680bb 0x644015830e80c3 0x7a015c05705b2) (w 0x3a403040b1873e 0x165c196855e80c3 0x2441af8367073e 0x1e340338762818f)) (q (w 0x62412e825b0b3a 0xbc42e2800102f6 0x15c00f82f30b1e 0xac2d680c701a7) (w 0x42de82d90d3a 0x163c17885c50b86 0x7c318855705e6 0x1672063c5c900ae)))) (q (q (q (w 0x82c0db803b01de 0xc94197839b087e 0xcc42a540eb86be 0x16b406980eb073e) (w 0x152427186550056 0x11741d784170aa2 0xfe406383b50796 0x170c16c84830b92)) (q (w 0xbcc2c782f10b8a 0x15c00f86310aae 0x15b4195862e8057 0xba42ab802b0702) (w 0x7c31882ed05e2 0x87c055402b80ae 0x31e0aa802a8157 0x4e40ba810d0c41))) (q (q (w 0x5ec0c485a10b3a 0x171c22e83c70122 0x16b420480c70766 0xa042e2858f0156) (w 0x10f42ec82f7050e 0xb642cb85c30b92 0xdb41b8805706be 0x18b4015801f06e6)) (q (w 0x15c00f82b506da 0x3c41cf40918056 0x15c00f814b0c66 0xd62055c0910056) (w 0xac00080c10a82 0xae02b80ab0122 0x164404d860f025d 0x35406b84590022))))) (q (q (q (q (w 0x24601580c102a6 0xd6418685fd0161 0x18c4060809106ae 0x1a048c00100ae) (w 0xac3778209028a 0xbdc0a080688157 0x2ac00280850412 0x54c06a80d70022)) (q (w 0x30402b801f06da 0x18c4060861b0056 0x46000801f0122 0x19c09485cf0b39) (w 0x182405c87150086 0x79c301856480d3 0x18c1de8097002e 0x13542718069000e))) (q (q (w 0x120c069841d0aa2 0x1a741e5865b05b2 0xbc42e2842d0056 0x16b2034c057003e) (w 0x163c34e806900c2 0xbcc178842d0b8a 0x402b801f0022 0x6ec2a3805a80c3)) (q (w 0x5340b484350bce 0x167409483a50312 0xb2c033820907de 0x35406b87350086) (w 0xba416c80070172 0x17142e485c70cb6 0x155c18b82f30b1e 0x4400f82f10002)))) (q (q (q (w 0x18426f80570056 0x16c105879280cf 0x1ccc0db81bb0406 0x15c16c83a507da) (w 0x1b7c1ee40698056 0x16b40c48069078e 0x3741b387050b3a 0x25c00b85970c06)) (q (w 0x9cc1de871f05ae 0x117426f806700c6 0x17242de80610b8e 0xc5c179858f0b8a) (w 0x7c17880010aae 0x5e02b802b0022 0x5c060829f0e0d 0x7c00882ed0002))) (q (q (w 0x1bc200bc02b00ae 0x7c008805705da 0x644292402b802e 0x11f411485ad061e) (w 0xac31f832b07ee 0x42c785570702 0xb6424180610b8a 0xbb417982f1002e)) (q (w 0x4602b801f0022 0x15ac05940178bd6 0x4408284d2803f 0x15e17e83a28057) (w 0x1ba2030c011072d 0x4dc07d4063880a 0x19e1038205038e 0x93c0bd820b0e9d))))))) (q (q (q (q (q (q (w 0x2160bd87aa80d3 0x2ea048c0110afd 0x1a412940ab8022 0x2c6008834880d3) (w 0xd2a047c4b9011d 0x4416240bb8022 0x34e00882c6818f 0x1392075c0110591)) (q (w 0x4435f40ef8022 0x3e6008848481e3 0x160a087c0110d79 0x442c0411d8022) (w 0x4c600885f0825f 0x29a09cc0110b09 0x443bd40a78022 0x52e0088570828b))) (q (q (w 0x2fa0a6c0110f71 0x442ee40bf8022 0x576008874082ab 0x1620afc0110c9d) (w 0x4401f40598022 0x58e00882ee807f 0x47a0b2c0110af1 0x44095411f8022)) (q (w 0x1240ba859c8023 0x107c28c412b8086 0x954065416785ea 0x6b4016406d80da) (w 0x32e32a810e805b 0x934087c4fb01f1 0xaa4080814882df 0x1b6201cc1510072)))) (q (q (q (w 0x15c378410188ae 0x54600b86f280af 0x93a0b8c6230b3d 0x10141c3417d821e) (w 0x3a6074811e82ff 0x5ba0c1c1990ea1 0x32c23541938416 0x65e0c38150832b)) (q (w 0x31a0a3c141028d 0x4742878501003e 0x6140aa401f852a 0x100414880c68333) (w 0x62c10e846f0256 0x13ec2b7817b031e 0x3e400b81550a1e 0x6642ce8141023a))) (q (q (w 0x38c10f801f0b86 0x10542d8835f05b2 0x1d9c12e401f8b7a 0x4ae0a081a30e9e) (w 0x11bc09383f70d55 0x168412e820b01f6 0x108c3c0418b84b6 0x31c147818b02f6)) (q (w 0x15bc095859d0092 0x3e400b850f09aa 0x4ae28182d9023a 0x31c28784870239) (w 0x63e0d1859d0092 0x974213812701f5 0x1a9c14a818f0b42 0x63e28185c90b86))))) (q (q (q (q (w 0xb640c784870255 0x17242de85b106be 0x63e05c82ce8257 0x4ac066801f0b59) (w 0xe0c2cb83810b92 0x7e180858f087a 0x5ec0c381470b39 0x1714244816f0b8a)) (q (w 0x172095c5c9043e 0x165c1af812b0196 0x17242e284890706 0x112c110405d8702) (w 0x15bc20d841d079e 0xb6409780170cf6 0xcf40b140cb8b8a 0x11bc23685c1062a))) (q (q (w 0x5c2e3856f08b6 0x82c07d81130296 0x32c0bd825b0b42 0xe0418b85970b92) (w 0xbf417b84110102 0x32e2e2858d06be 0x1674112868d01f5 0x62412d85a104ba)) (q (w 0xf2c27f412b82f6 0x122412d820b08da 0x112c23641478b92 0x48412c820b00b6) (w 0xec10141998912 0x3ec0da82230282 0x17142e481470332 0x27c14780ba8333)))) (q (q (q (w 0x66409e86f907e6 0x19ec280856f083a 0x1224097811d002e 0x17142c7812b0b92) (w 0xb6418b835f0196 0x1714244836d0b7a 0x4ae1be85890b92 0x12240c880e302a9)) (q (w 0x98c02e40e3843e 0x174071858e80bb 0x165c2e2812b0b5a 0x1761be85c906fe) (w 0x98c02e82f1003d 0xf0437080fa80bb 0x5043e381730e5a 0x2b401683a281c7))) (q (q (w 0x165c07085bf0602 0x150c2d0822701f6 0xb600081b10102 0x16b407680310b7d) (w 0x8ac3984031805a 0xc440008031001a 0x39a016c02d0b5a 0x99c09782d9062e)) (q (w 0x182c247838d01ca 0x14403840318b92 0x2e404e828b000e 0x1e6c3ae858d0702) (w 0xc423d805708fa 0x5ec0e7802d0b8a 0x9640ee81d30b42 0xc6000822302a6)))))) (q (q (q (q (q (w 0xc438f80af00d9 0x88c12c81db0b42 0x20c2cb40318002 0x96401885bf01c2) (w 0x51a018c0010446 0xd9c00b81650ade 0xe7c34983310b7a 0x1c03a80870196)) (q (w 0x35402780510082 0x1714247812501ae 0x182c11485c9005a 0x89c2cb80e10b7e) (w 0x3ec0d5825d04b6 0x15e00080810062 0x104003805100dd 0x182c02b80bd0172))) (q (q (w 0x4942cb80e10b7e 0x6ac12d825d044e 0x4040803101f6 0xc406f85ac8063) (w 0x1c0c980a08083 0x1aa42ce8051030e 0x171419c871f009e 0x16b400080cd005a)) (q (w 0xb602085970062 0xb2018c53d025d 0x1042cb8001015e 0x2bc3d6871e805b) (w 0x163c06e85970002 0x3742cb4041805a 0x354049809a809f 0x16e406e8597009a)))) (q (q (q (w 0x4020802d0b1e 0x104113804e8083 0x8c016858f0002 0x1aa011c02d0b1e) (w 0xf5c215402d845e 0x13601182528083 0x16b200ac01504e9 0x8c0a8403f807e)) (q (w 0x4ba028c5ad009f 0x1e3412c40578a5e 0x1a84326406b8732 0x138c07c406d8046) (w 0xd9c04780f880df 0x8a42e440718912 0x44c2de807100eb 0x27c06085970416))) (q (q (w 0x35c38f825907fe 0x1054035858f008e 0x1932023c0430b3a 0x163a038c0db012e) (w 0x61c036408181d2 0x10c02380cd0b5a 0x11e2ce81050002 0x41401181350b59)) (q (w 0x11c000806b0b3a 0x122403a825880db 0x6240af8075819a 0x4023806d0b1e) (w 0x3bc2e340478b3a 0x3ba036c3a30662 0x170c02e839f0662 0x155c2c78189017e))))) (q (q (q (q (w 0x170a041c2d905e6 0x5a406383f70d9e 0x624024841b017e 0x143433d80f909aa) (w 0x181c2d64087825e 0x16c4043858f00d6 0x403682d90106 0x171c07c84fb0046)) (q (w 0x167402385c108b6 0xfa023c00100ea 0xfe011820b0452 0xfc12c80590b59) (w 0x167401180470b92 0x61c0a2403f8002 0x1c442d640478b3a 0xfc2df8001008e))) (q (q (w 0xacc3e2859680db 0x11c2d6806b0b1e 0xfc2df806d0b92 0x167201fc0230002) (w 0xd3a023c02300b2 0xcfc03e80b907d6 0x3c22b81dd0bea 0x8a420a85b903a6)) (q (w 0xafc14b40598002 0x9e0b4841b004e 0x9a035c22904b5 0x2ec26a867b0612) (w 0x3e4280812f0162 0x1c2de8009023a 0x2e4060835f07be 0xcfc03e809f017a)))) (q (q (q (w 0x3c0ee85f507ee 0x4a4035812100e6 0x123c02c85c70202 0x8a4372803f082a) (w 0x167402385ad0002 0x9e03781e28013 0x12242ce86e502b9 0x16a01fc0090b92)) (q (w 0x16e40bd81cf0716 0xcc43be833704b6 0x4bc33d85c701de 0x172424485c108b6) (w 0x11e2ce81050012 0x6dc013403f807e 0x242e484890406 0xfc09480470002))) (q (q (w 0x1df419e80c4807f 0x2442ef81630662 0x11e244812f0cf6 0x6ec235831d01e9) (w 0x171c26f809901de 0x78c02385c108b6 0x3e400b84e30ade 0x242e484890b3a)) (q (w 0xfc3c681130416 0xe7c3be40478002 0x52c077835f0662 0x4142e0845b0b8e) (w 0x167401f820b008e 0x16b201fc0090b92 0x1724244803f032e 0x26011859d0012)))))))) (q (q (q (q (q (q (q (w 0x199406c818f01a9 0x40f38097007f 0x123c04886270012 0x19443b086a2808f) (w 0x99a02cc25904b6 0x1c9c342815b0c66 0x1964044875480b7 0x7c40a0860302e6)) (q (w 0x3f4000800902c2 0x5342d8406d808e 0x17342c7817b0b92 0x643da825b00b2) (w 0x1c06085c3082a 0x1b401f80b9017a 0x81200cc0090002 0x2400080190076))) (q (q (w 0x4e40c680f28033 0x17042c783cb014a 0x112c2de845b00b6 0x16fc1af836709be) (w 0x1f041cd846b0222 0x4bc00b867b0ade 0x165c089848907f2 0x8a4113878d0b92)) (q (w 0x1b42e180190416 0x8c2f240198002 0x6406684f10b5a 0x2402a81768077) (w 0x5440bd804701fa 0x334011803b0b1e 0x33400b80190b5a 0xb341e340098032)))) (q (q (q (w 0xf5c08581770856 0x80a00cc0fb0f8e 0x78c00381b7027e 0x17a01dc0fd021a) (w 0x2aa01bc179006e 0x75c23d403f8046 0x50428f4047845a 0x166007875280ab)) (q (w 0x59202dc1a300d5 0x16fc3be81310d5e 0x16c2d6405f8046 0x400485c5007e) (w 0x171402d80cc807f 0x1712036c0010012 0x16e000800900b6 0x714229809503c1))) (q (q (w 0xbac2068019045a 0xf0c003842b084e 0x1dfa037c675021a 0x19400c8007045a) (w 0x1bc0b98177026e 0x242e2867503d6 0x16c01f817b0002 0xdf41ea84548033)) (q (w 0x114c3b8406f8702 0x1bc008847d0662 0x5c278824f0416 0x1ce08b84ba8023) (w 0x10c412f811503c5 0xfdc03083e505b6 0x110423e847b06be 0x1cc0b284610666))))) (q (q (q (q (w 0x73c00885bf0146 0x14741da817b0b8a 0x1a7c07c84e30ac2 0x93c0a7820b025e) (w 0x46011801709e2 0x5dc1e382810029 0x561eb810b0082 0x3ea039c77f000d)) (q (w 0x4a409b80150022 0x16c400b84f100d2 0x170c2e380230032 0x400485c500aa) (w 0x16b4036803f02f6 0xfdc00d401180b6 0x1a4105812907ca 0x4bc278869f049e))) (q (q (w 0x442e083a7002e 0xfc0bd805b0b5a 0x170c2e3802300da 0x400485c500aa) (w 0x1d3c10580a88023 0x171400083c90842 0x1a4a00ac3f70012 0xa9438d808b06a2)) (q (w 0x165416581d5000e 0x185c331874f0026 0xfc401e83f50846 0xdc39240198282) (w 0x165c255803b016e 0x82c10f84030112 0x13cc324865508d6 0x68c2d6825309e2)))) (q (q (q (w 0xfdc243802302f6 0x1714000814107e2 0x6421540378012 0xdc39680fb002a) (w 0x409d814107e2 0x176a00ac0090b8a 0x16b200cc4270f76 0x8c0bd81a30156)) (q (w 0x1a201bc0090b8a 0xf242d684610bc2 0x1d3c39680190f1a 0x17140008023006e) (w 0x542e484870012 0x5c2fb403b8b92 0x176c01fc3c9007b 0x5401d8137006e))) (q (q (w 0x1714000848709be 0x117400885c90012 0x1a2c06181428023 0x7542d685970e36) (w 0x1d3c105878d005a 0x8c2e484df006e 0x17141d880e301ee 0x441d981410012)) (q (w 0x101402340158002 0xec40718141002a 0x171400080110766 0xd9405d40118012) (w 0x824185825f013e 0x10cc0db81c10632 0x14cc29b828d086a 0x118c230827f07a6)))))) (q (q (q (q (q (w 0x1742ec4015851e 0x19041af859f0b7e 0x177c29080150882 0x13d427c85150ba2) (w 0x165c16c825109e2 0x18640bd80cd0b5a 0xa4254820b0466 0x3ec36c811307ae)) (q (w 0x171c01180470eb6 0xfcc1d883b5074a 0x17141d984050002 0x6cc03140158012) (w 0x178a016c3870006 0x10a4212817b0792 0x334011802d0077 0x11fc19784410b5a))) (q (q (w 0x242e2840508f6 0x3dc2028752805b 0xb442de40478766 0x167c1af83630c82) (w 0x148417882eb0b7e 0x12c2cb84f90b62 0x11c105823304a2 0x6bc30c858f05b2)) (q (w 0xec41d9802307ae 0x11e0bd85ad019a 0x407d822d0059 0xb40238028805b) (w 0x242e280110b3a 0x5409e81290762 0x109200ac3b30002 0x16412c4029877e)))) (q (q (q (w 0x420280150452 0x5600485c50766 0xec400480290b89 0xfac08082588053) (w 0x29a023c0010766 0x8c2df804b8efa 0x109c0bd878080ab 0x118406383c9051e)) (q (w 0x4742b084d50a1e 0x163c024801701f2 0xb6417883010b62 0x172426f848700aa) (w 0x1674023802905b2 0xecc00485c50022 0x121c0ca4029802a 0x1e3425483f709be))) (q (q (w 0x171400080290416 0x542e483b10012 0x5426f80548053 0xc0408f858e808f) (w 0x171416c80470046 0x334008859d0012 0xfa023c0290b5a 0x5ec027403f819a)) (q (w 0xfc02ac42b009f 0x242e284df008e 0xa42d680cd002a 0x1714180877c802b) (w 0xc042df81310012 0xb6401180090b8a 0x814046835a8053 0x16f42cb8227016e))))) (q (q (q (q (w 0x1841af836106d2 0xb6401185bf0192 0x11840c083d2807f 0x4a426f802b02d2) (w 0x97c2e1853707ea 0x14d42de8291052a 0xbec2ec801f062e 0x15842e285c9007e)) (q (w 0xa3c07c84d5002e 0x124069827b018e 0xb6408e850f0b1e 0x1efc2e1403f8b62) (w 0xbec00f817f0a6a 0x8a43be828f0b62 0x12406385c5007e 0xb6408e850f0b1e))) (q (q (w 0x13b42e0403f8b62 0x4a4015816d008f 0xa542e183f502ce 0xbec00f85350b7a) (w 0xa3c2d8858f0092 0x16b40c28144803f 0x7c2df8131007e 0x12406380d304d2)) (q (w 0x135428780290b1e 0x42d880f9023a 0x167400485c50046 0x7e16c80150022) (w 0x8c09882f10ef9 0x7c17885bf05b2 0x7200fc0090b8a 0x48c0b4802d0092)))) (q (q (q (w 0x1864094813d02f6 0x1714000851f008a 0x442ce80150012 0x6c403f8168803b) (w 0xf24083402982f6 0xa401fc42b0057 0x3e426a80170ac2 0x16e26f803c80b3)) (q (w 0x15602a805d8792 0x171409480590b5a 0x3e426a801d0012 0x7c2d880110b3a) (w 0x135400e805480b3 0x171400f85b101f2 0x11a031c5ad0012 0x3ac134816b02be))) (q (q (w 0x11c375807e808f 0x18c015842b02f6 0x7402c83f5051e 0x4742b084d50a1e) (w 0x242e2801701f2 0x16742d8801f002a 0x1d342de401d8022 0x4b40e085a90612)) (q (w 0x73c0b580ff0206 0x3ec3c681290092 0x6c40d680290b1e 0x1714000817b034e) (w 0x3e426a85c70012 0x442ce80910d0e 0x242e285c9007e 0x5c2b085c3003e))))))) (q (q (q (q (q (q (w 0x7b201fc5b1003a 0x1db408081270ede 0x11e11480790856 0x3041af80b30b79) (w 0x75c376833f013e 0x6b401480fb0252 0x401f8079008e 0x170c00f80090b8a)) (q (w 0x47428080f909aa 0x442ce85b1003a 0xd1c21783e28053 0x11f42de835f052a) (w 0xf41168453019e 0x1041ea80fb04ce 0x102c20680770b82 0x10ac21483c907ee))) (q (q (w 0x242e28001009e 0x14bc2e1801f0b8e 0x16c400e812f0d3e 0xa42d680110b3a) (w 0x171401485ad00aa 0x14200ec01f0012 0x242e2842b02f6 0x2243e14029803e)) (q (w 0x1b0c3088207007f 0xa40d6878d05a6 0x7400880010b76 0x1714215842502b2) (w 0xa61ef801f0012 0x1261e3811b05a9 0x33c01c803f0dd9 0x1174024826f04e6)))) (q (q (q (w 0x540d6822901f6 0x102c000842b02b2 0xe600485c5084a 0xe401fc1510b59) (w 0x7401183df0052 0x242e2842b02f6 0x9cc0394029803e 0x3ec2fd845d0092)) (q (w 0x11ac2d6820b035a 0x17242b784df0156 0xa42e18619002e 0x7400a80230002) (w 0x5ec212815907ee 0x7c00485c50856 0x137c3d8847a803b 0xa6011803b0882))) (q (q (w 0x114c23e806f00bd 0x16c20680fb045a 0x42d680290842 0x741eb83c9003e) (w 0x7201cc0090b8a 0x1014023404980ba 0x171400084290092 0x11e00f80110012)) (q (w 0x3ec02d84530d11 0xe402381a70842 0x741eb83c90002 0x137a01cc0090b8a) (w 0x108401e84410d12 0x741e48001008e 0x16a01ec0090b8a 0xf42d680290816))))) (q (q (q (q (w 0xf5c1ea803904ce 0x7c00485c50002 0x1da014c01d0792 0xe62e385c300ae) (w 0xac02280850a3d 0x5c07c856109aa 0xa42e081050072 0x171400f801d0792)) (q (w 0x54008859d0012 0x17d420284fc802b 0x4412c800f08ae 0x121c2e4822900f2) (w 0x33400485c50002 0xd40e6400f802a 0x6b40a48257000a 0x1d4c07d86d9080a))) (q (q (w 0x172403c8229001e 0x4400a80cd090e 0x1600485c50002 0x17140d6806b0001) (w 0x724167400f8012 0x16fc3be80a70882 0x3c07d40118046 0x2433885c4801f)) (q (w 0x10ec0e48312802b 0xcfc01a84050292 0x11441aa879b0d12 0x8a400a800f038e) (w 0x400280090b8a 0x19c189843a801f 0x560e480f7038e 0x4200ec2950061)))) (q (q (q (w 0x16f433f85bf05be 0x1942c785b1003a 0x4fc003810900a6 0x3ec3e3874f0252) (w 0xfdc20285c3002a 0x33423e847b0392 0x16fc16c804a800f 0x19e41ec87710856)) (q (w 0x8c205847104ce 0x11443e3844f0882 0x114407d87c70036 0x3c0008005000e) (w 0x5f2003c0090b8a 0x16b4011820b019a 0x1e003800f0023 0x17642ef81330b7d))) (q (q (w 0x11cc127803b09ea 0x5622080230416 0x163c2df81710169 0xd7c16c80030bb2) (w 0x6e011847f0076 0x163c0bd80030855 0x43c001c0b504a6 0x6c205826707b2)) (q (w 0x8c220844f002a 0x33400280090b8a 0x1c2ce800f0b5a 0x43c0118002802b) (w 0x11f415c826707b2 0x190a001c59d08f6 0xb640bd81e30082 0x3e403080ab09c6)))))) (q (q (q (q (q (w 0xc942df843b036e 0xd7c011800306fa 0x167423d840508fa 0xc105817c8007) (w 0x242e28005019a 0x5400785ad0046 0x1e6a001c00701f6 0x71c116802d0e56)) (q (w 0x4002800301ee 0x1672001c007001e 0x60c220844f0036 0xc118840d0e12) (w 0x400280090b8a 0xe00785ad019a 0x121c011810f0d2d 0x6b436240078b92))) (q (q (w 0x242e280110f1a 0x4612d800f8002 0x165c2d68003000d 0x3c0008205015e) (w 0x1a5c3548596800f 0x3c404b801709e2 0x121c0118007036e 0x16b400080030b92)) (q (w 0x572008c011000f 0x4a40108015820a 0x69c07d81c70406 0x17242438005000e) (w 0x400485c50006 0x44091817b001e 0x16740d1803e800f 0x8c008817b000e)))) (q (q (q (w 0x171400185c9090e 0x5434e40078012 0x3ec0e382030252 0x10b40d681a70f1a) (w 0xc2e48487000a 0x5ec00080090b8a 0x12007c0370b3a 0x1e4430240118042)) (q (w 0x13427885e70022 0x400185c9090e 0x16b401b859d02f6 0x13c405a4015801e) (w 0x80c09486050bce 0x342c7817b0046 0x2bc104400d8b8a 0x55c12381190252))) (q (q (w 0x121c011800d0416 0x4142d6817b0b92 0x2c03d802e801b 0x9432481e703c6) (w 0x13408c866d09e2 0x340e780150416 0x1421681f10046 0x2400185c9090e)) (q (w 0x3c2d6817b0002 0xdc2ce8011020a 0x10c05780708017 0x1a940b5400d8046) (w 0x5bc10f8597001a 0x44082800b036e 0xdc2ce800f0b5a 0xc2e4848702f6))))) (q (q (q (q (w 0x121c013400b8002 0x6dc08280030b92 0x172424380f8801b 0x82c2b9400f8006) (w 0x17242438023049e 0x5627d80010006 0x16b400a86970b2d 0x13ec00185c90046)) (q (w 0x3442cb400f801e 0x1841b083690b7a 0x8c007842b05b2 0x171400185c9090e) (w 0x2c00380010012 0x4a42f6816c801f 0x15bc0c540158412 0x165c281801706ce))) (q (q (w 0x5406085bd0d2a 0x121c07c848709aa 0xc0421540158b92 0x2c006800f0b7e) (w 0x20400485c5000e 0x121c00680150b5a 0x242e280030b92 0x44082800b0002)) (q (w 0x3e0198018801b 0x183a008c0b90db9 0x4c008871b0ce6 0x3c0a0817302ea) (w 0x17140028003000e 0x342ce800b0012 0x2 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h31 h43 h55 h59 h60 h61 h76 h79 h80 h91 h95 h97 h107 h111 h123 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3929 u43 43) u76 76) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u27 := (R (R (R Z4039 u43 43) u91 91) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u28 := (R u60 (R u27 (R u12 Z1404 12) 27) 60)
  have good : Claims4 f s1142521 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1473 u31 31) u61 61),(R Z2776 u50 50),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R u98 Z1826 98),(R Z3229 u128 128),(R u65 Z434 65)⟩,⟨(R u27 Z926 27),Z2057,Z3639,(R u27 Z926 27)⟩,⟨Z1188,Z2369,Z3884,Z1188⟩⟩,⟨⟨(R u1 Z200 1),Z1519,Z2898,(R u1 Z200 1)⟩,⟨Z624,Z1893,Z3321,Z624⟩,⟨(R u82 Z1007 82),(R u34 Z2134 34),Z3762,(R u82 Z1007 82)⟩,⟨Z1216,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4030,Z1216⟩⟩,⟨⟨(R Z298 u66 66),Z1546,Z2965,(R Z298 u66 66)⟩,⟨(R u79 Z660 79),Z1963,Z3495,(R u79 Z660 79)⟩,⟨Z1064,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3806,Z1064⟩,⟨(R u27 Z1251 27),Z2624,(R (R Z4118 u43 43) u107 107),(R u27 Z1251 27)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1735 98),(R u60 (R (R Z3093 u28 28) u59 59) 60),(R u79 Z343 79)⟩,⟨(R u12 Z790 12),Z2021,Z3577,(R u12 Z790 12)⟩,⟨Z1129,Z2332,Z3858,Z1129⟩,⟨Z1337,Z2707,Z1337,Z1337⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1499 u95 95) u125 125),Z2783,Z88⟩,⟨(R u65 Z449 65),(R u98 Z1839 98),(R u63 Z3266 63),(R u65 Z449 65)⟩,⟨Z949,Z2083,Z3670,Z949⟩,⟨Z1192,Z2375,Z3900,Z1192⟩⟩,⟨⟨(R u1 Z211 1),Z1530,(R (R Z2909 u119 119) u128 128),(R u1 Z211 1)⟩,⟨Z638,(R Z1903 u97 97),Z3331,Z638⟩,⟨Z1023,(R u98 Z2154 98),Z3774,Z1023⟩,⟨Z1224,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4060,Z1224⟩⟩,⟨⟨Z310,Z1606,(R u60 Z2977 60),Z310⟩,⟨Z695,(R Z1984 u55 55),Z3521,Z695⟩,⟨(R Z1072 u81 81),(R Z2299 u61 61),Z3827,(R Z1072 u81 81)⟩,⟨Z1280,Z2647,(R (R Z4123 u43 43) u107 107),Z1280⟩⟩,⟨⟨Z349,Z1746,(R Z3198 u61 61),Z349⟩,⟨(R u12 Z794 12),Z2039,Z3593,(R u12 Z794 12)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2345,Z3864,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2726 u55 55) u61 61),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1503,(R Z2804 u114 114),(R u65 Z125 65)⟩,⟨(R u12 Z471 12),Z1854,(R u63 (R u60 Z3270 60) 63),(R u12 Z471 12)⟩,⟨(R (R Z967 u81 81) u91 91),Z2109,Z3697,(R (R Z967 u81 81) u91 91)⟩,⟨Z1202,(R u63 Z2390 63),Z3908,Z1202⟩⟩,⟨⟨(R u65 Z232 65),Z1535,Z2921,(R u65 Z232 65)⟩,⟨(R u79 Z648 79),(R u98 Z1936 98),Z3341,(R u79 Z648 79)⟩,⟨Z1038,Z2223,Z3792,Z1038⟩,⟨Z1228,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4103 u43 43) u107 107),Z1228⟩⟩,⟨⟨(R u79 Z331 79),(R Z1630 u31 31),Z2998,(R u79 Z331 79)⟩,⟨(R Z723 u80 80),(R (R Z2005 u111 111) u119 119),Z3539,(R Z723 u80 80)⟩,⟨(R u82 Z1103 82),Z2311,Z3832,(R u82 Z1103 82)⟩,⟨(R u18 Z1306 18),(R u60 Z2665 60),Z4137,(R u18 Z1306 18)⟩⟩,⟨⟨(R Z401 u80 80),Z1779,Z3220,(R Z401 u80 80)⟩,⟨(R u18 Z890 18),Z2045,Z3614,(R u18 Z890 18)⟩,⟨Z1161,Z2358,Z3874,Z1161⟩,⟨Z1447,(R (R Z2748 u119 119) u125 125),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1509,(R Z2881 u55 55),(R u65 Z129 65)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1880,Z3317,(R u27 (R u12 Z515 12) 27)⟩,⟨(R Z995 u28 28),(R u34 Z2119 34),Z3739,(R Z995 u28 28)⟩,⟨Z1212,Z2460,Z3960,Z1212⟩⟩,⟨⟨(R u65 Z239 65),Z1540,(R (R Z2938 u59 59) u61 61),(R u65 Z239 65)⟩,⟨(R u79 Z656 79),(R u98 Z1948 98),Z3458,(R u79 Z656 79)⟩,⟨Z1052,(R u60 Z2240 60),Z3800,Z1052⟩,⟨(R u27 Z1236 27),(R (R Z2616 u55 55) u59 59),Z4111,(R u27 Z1236 27)⟩⟩,⟨⟨Z336,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z3017 u114 114) u124 124),Z336⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2011,Z3560,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2326 u111 111) u125 125),Z3839,(R u82 Z1115 82)⟩,⟨(R u82 Z1325 82),Z2692,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1799,(R (R Z3224 u125 125) u128 128),(R u1 Z417 1)⟩,⟨(R u82 Z910 82),Z2053,Z3618,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2363,Z3880,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1464,Z2755,Z1464,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1495 u95 95) u125 125),(R Z2779 u50 50),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R u98 Z1827 98),(R u63 Z3235 63),(R u65 Z443 65)⟩,⟨(R u27 Z934 27),Z2059,Z3641,(R u27 Z934 27)⟩,⟨Z1189,Z2370,Z3885,Z1189⟩⟩,⟨⟨(R u1 Z205 1),Z1527,Z2901,(R u1 Z205 1)⟩,⟨Z626,Z1894,Z3325,Z626⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),Z3763,(R u82 Z1009 82)⟩,⟨Z1217,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4053,Z1217⟩⟩,⟨⟨Z300,Z1547,(R u60 Z2966 60),Z300⟩,⟨Z663,(R Z1981 u55 55),Z3496,Z663⟩,⟨Z1065,Z2280,Z3813,Z1065⟩,⟨(R Z1260 u17 17),(R u123 Z2629 123),(R (R Z4119 u43 43) u107 107),(R Z1260 u17 17)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1736 98),(R u60 (R (R Z3094 u28 28) u59 59) 60),(R u79 Z344 79)⟩,⟨Z791,Z2027,Z3579,Z791⟩,⟨Z1141,Z2333,Z3859,Z1141⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R Z2721 u55 55) u61 61),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1500,Z2793,(R u1 Z99 1)⟩,⟨(R u65 Z450 65),(R u98 Z1840 98),(R u63 Z3267 63),(R u65 Z450 65)⟩,⟨Z950,(R (R Z2086 u33 33) u43 43),Z3680,Z950⟩,⟨Z1196,Z2377,Z3902,Z1196⟩⟩,⟨⟨(R u1 Z212 1),Z1532,(R (R Z2910 u119 119) u128 128),(R u1 Z212 1)⟩,⟨(R u79 Z645 79),(R u34 Z1906 34),Z3333,(R u79 Z645 79)⟩,⟨Z1025,(R u98 Z2157 98),Z3784,Z1025⟩,⟨Z1225,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4064,Z1225⟩⟩,⟨⟨Z316,(R (R Z1627 u28 28) u31 31),(R u60 Z2978 60),Z316⟩,⟨(R Z718 u80 80),Z1988,Z3524,(R Z718 u80 80)⟩,⟨(R Z1074 u81 81),(R Z2300 u61 61),Z3828,(R Z1074 u81 81)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u60 Z2652 60),Z4124,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z377,Z1765,(R Z3199 u61 61),Z377⟩,⟨(R u12 Z795 12),Z2040,Z3594,(R u12 Z795 12)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2348,Z3866,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z2733,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1504,(R Z2805 u114 114),(R u65 Z126 65)⟩,⟨Z491,Z1862,(R u63 (R u60 Z3271 60) 63),Z491⟩,⟨Z970,(R (R Z2112 u97 97) u107 107),Z3704,Z970⟩,⟨Z1208,(R u63 Z2396 63),Z3914,Z1208⟩⟩,⟨⟨(R u65 Z233 65),Z1536,(R (R Z2933 u59 59) u61 61),(R u65 Z233 65)⟩,⟨Z650,(R u98 Z1937 98),Z3395,Z650⟩,⟨Z1039,(R u60 Z2235 60),Z3793,Z1039⟩,⟨Z1229,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4104,Z1229⟩⟩,⟨⟨Z332,(R (R Z1631 u28 28) u31 31),Z3010,Z332⟩,⟨(R u79 Z761 79),(R (R Z2008 u111 111) u119 119),Z3540,(R u79 Z761 79)⟩,⟨(R u82 Z1107 82),Z2320,Z3833,(R u82 Z1107 82)⟩,⟨(R u82 Z1316 82),(R Z2670 u50 50),Z4138,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z404 u80 80),Z1791,Z3221,(R Z404 u80 80)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2046,Z3615,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2359,Z3875,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1452,(R (R Z2750 u119 119) u125 125),Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1510,(R Z2883 u55 55),(R u65 Z130 65)⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1881,Z3318,(R (R (R Z562 u76 76) u91 91) u107 107)⟩,⟨(R u82 Z997 82),(R u34 Z2122 34),Z3756,(R u82 Z997 82)⟩,⟨Z1213,Z2461,Z4019,Z1213⟩⟩,⟨⟨Z249,Z1541,(R u123 Z2941 123),Z249⟩,⟨(R u79 Z657 79),(R u98 Z1949 98),Z3488,(R u79 Z657 79)⟩,⟨Z1053,(R u60 (R u12 Z2242 12) 60),Z3801,Z1053⟩,⟨(R u27 Z1239 27),(R (R Z2619 u55 55) u59 59),Z4113,(R u27 Z1239 27)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 (R u123 Z3055 123) 127),(R u79 Z340 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2013,Z3572,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R Z2327 u125 125),Z3841,(R u82 Z1119 82)⟩,⟨(R u82 Z1328 82),(R (R Z2697 u114 114) u124 124),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1801 34),(R (R Z3225 u125 125) u128 128),(R u1 Z420 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2054,Z3619,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,Z2365,Z3881,Z1182⟩,⟨(R (R Z1469 u31 31) u61 61),Z2762,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1496 u95 95) u125 125),Z2781,(R u65 Z28 65)⟩,⟨(R u65 Z446 65),(R u98 Z1836 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z446 65)⟩,⟨(R u27 Z935 27),Z2060,Z3642,(R u27 Z935 27)⟩,⟨Z1190,Z2371,Z3886,Z1190⟩⟩,⟨⟨(R u1 Z206 1),Z1528,(R (R Z2906 u119 119) u128 128),(R u1 Z206 1)⟩,⟨Z628,(R Z1900 u97 97),Z3327,Z628⟩,⟨(R u82 Z1010 82),(R u98 Z2148 98),Z3765,(R u82 Z1010 82)⟩,⟨Z1222,Z2488,(R (R Z4054 u43 43) u107 107),Z1222⟩⟩,⟨⟨Z303,Z1551,(R u60 Z2968 60),Z303⟩,⟨Z669,(R Z1982 u55 55),Z3505,Z669⟩,⟨Z1069,Z2289,Z3817,Z1069⟩,⟨Z1267,(R u123 Z2634 123),(R (R Z4120 u43 43) u107 107),Z1267⟩⟩,⟨⟨Z345,(R u98 Z1739 98),(R u60 (R (R Z3096 u28 28) u59 59) 60),Z345⟩,⟨Z792,Z2030,Z3589,Z792⟩,⟨(R Z1150 u31 31),Z2338,Z3860,(R Z1150 u31 31)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R Z2722 u55 55) u61 61),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1501,Z2794,(R u1 Z102 1)⟩,⟨(R u65 Z452 65),Z1850,(R u63 Z3268 63),(R u65 Z452 65)⟩,⟨Z962,Z2096,Z3684,Z962⟩,⟨Z1198,Z2380,Z3903,Z1198⟩⟩,⟨⟨(R u65 Z225 65),Z1533,Z2912,(R u65 Z225 65)⟩,⟨(R u79 Z646 79),(R u34 Z1917 34),Z3335,(R u79 Z646 79)⟩,⟨Z1027,(R u98 Z2158 98),Z3787,Z1027⟩,⟨Z1226,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4068 u43 43) u107 107),Z1226⟩⟩,⟨⟨Z319,(R (R Z1628 u28 28) u31 31),(R Z2990 u50 50),Z319⟩,⟨(R Z719 u80 80),Z1991,Z3536,(R Z719 u80 80)⟩,⟨(R u18 Z1082 18),Z2307,Z3829,(R u18 Z1082 18)⟩,⟨(R (R Z1285 u81 81) u91 91),(R u60 Z2656 60),Z4135,(R (R Z1285 u81 81) u91 91)⟩⟩,⟨⟨Z382,(R (R Z1768 u33 33) u43 43),(R Z3200 u61 61),Z382⟩,⟨(R u12 Z796 12),Z2042,Z3596,(R u12 Z796 12)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2356,Z3868,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),Z2745,(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1507,Z2859,(R u65 Z127 65)⟩,⟨Z495,Z1866,(R u63 Z3273 63),Z495⟩,⟨(R u18 Z971 18),(R (R Z2114 u97 97) u107 107),Z3733,(R u18 Z971 18)⟩,⟨Z1210,Z2458,Z3949,Z1210⟩⟩,⟨⟨(R u65 Z237 65),Z1538,(R (R Z2934 u59 59) u61 61),(R u65 Z237 65)⟩,⟨Z652,(R u98 Z1942 98),Z3399,Z652⟩,⟨(R Z1046 u17 17),(R u12 Z2236 12),Z3794,(R Z1046 u17 17)⟩,⟨Z1231,Z2594,Z4105,Z1231⟩⟩,⟨⟨(R u79 Z334 79),Z1643,(R (R Z3013 u114 114) u124 124),(R u79 Z334 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3543,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),Z3835,(R u82 Z1109 82)⟩,⟨(R u82 Z1319 82),Z2679,Z4140,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1794 u97 97) u107 107),Z3222,(R Z405 u80 80)⟩,⟨(R u82 Z906 82),Z2051,Z3616,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2361,Z3876,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1453,(R (R Z2752 u119 119) u125 125),Z1453,Z1453⟩⟩⟩,⟨⟨⟨Z147,Z1513,(R Z2884 u55 55),Z147⟩,⟨(R u12 Z572 12),Z1886,Z3319,(R u12 Z572 12)⟩,⟨(R u82 Z998 82),(R u34 Z2128 34),Z3758,(R u82 Z998 82)⟩,⟨Z1214,(R (R Z2482 u111 111) u128 128),(R (R Z4023 u43 43) u107 107),Z1214⟩⟩,⟨⟨Z261,Z1542,(R u123 Z2952 123),Z261⟩,⟨(R u79 Z658 79),(R u98 Z1950 98),Z3489,(R u79 Z658 79)⟩,⟨Z1058,(R u60 (R u12 Z2243 12) 60),Z3803,Z1058⟩,⟨(R u27 Z1247 27),(R (R Z2620 u55 55) u59 59),(R (R Z4114 u43 43) u107 107),(R u27 Z1247 27)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),(R u79 Z341 79)⟩,⟨(R u12 Z788 12),Z2016,Z3574,(R u12 Z788 12)⟩,⟨(R u82 Z1120 82),(R (R Z2328 u111 111) u125 125),Z3849,(R u82 Z1120 82)⟩,⟨(R u82 Z1329 82),(R (R Z2699 u114 114) u124 124),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1802 34),(R (R Z3226 u125 125) u128 128),(R u1 Z421 1)⟩,⟨Z917,Z2055,Z3620,Z917⟩,⟨Z1186,Z2367,Z3882,Z1186⟩,⟨(R (R Z1470 u31 31) u61 61),Z2767,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1497 u95 95) u125 125),Z2782,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z447 65),(R u98 Z1837 98),(R u63 (R u60 Z3265 60) 63),(R u65 Z447 65)⟩,⟨(R Z940 u17 17),Z2064,Z3644,(R Z940 u17 17)⟩,⟨Z1191,Z2374,Z3896,Z1191⟩⟩,⟨⟨(R u1 Z207 1),Z1529,(R (R Z2907 u119 119) u128 128),(R u1 Z207 1)⟩,⟨Z637,(R Z1901 u97 97),Z3328,Z637⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3773,(R u82 Z1011 82)⟩,⟨Z1223,Z2499,Z4056,Z1223⟩⟩,⟨⟨Z306,Z1552,(R u60 Z2969 60),Z306⟩,⟨Z694,(R Z1983 u55 55),Z3510,Z694⟩,⟨(R Z1070 u81 81),(R Z2297 u61 61),Z3826,(R Z1070 u81 81)⟩,⟨Z1268,(R Z2643 u119 119),(R (R Z4121 u43 43) u107 107),Z1268⟩⟩,⟨⟨(R u79 Z346 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3177,(R u79 Z346 79)⟩,⟨Z793,Z2031,Z3591,Z793⟩,⟨(R (R Z1151 u31 31) u55 55),Z2339,Z3861,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R Z2724 u55 55) u61 61),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1502,(R Z2802 u114 114),(R u1 Z103 1)⟩,⟨(R u12 Z460 12),Z1852,(R u63 (R u60 Z3269 60) 63),(R u12 Z460 12)⟩,⟨(R (R Z964 u81 81) u91 91),Z2097,Z3686,(R (R Z964 u81 81) u91 91)⟩,⟨Z1199,(R u63 Z2385 63),(R (R Z3907 u43 43) u107 107),Z1199⟩⟩,⟨⟨(R u65 Z231 65),Z1534,Z2920,(R u65 Z231 65)⟩,⟨(R u79 Z647 79),(R u98 Z1932 98),Z3339,(R u79 Z647 79)⟩,⟨Z1037,(R u98 Z2160 98),Z3789,Z1037⟩,⟨Z1227,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4069,Z1227⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1629 u28 28) u31 31),Z2997,(R u79 Z328 79)⟩,⟨(R Z720 u80 80),Z1997,Z3538,(R Z720 u80 80)⟩,⟨(R u18 Z1087 18),Z2309,Z3830,(R u18 Z1087 18)⟩,⟨Z1288,(R u60 Z2664 60),Z4136,Z1288⟩⟩,⟨⟨(R Z400 u80 80),Z1778,(R Z3201 u61 61),(R Z400 u80 80)⟩,⟨Z797,Z2043,Z3613,Z797⟩,⟨Z1158,Z2357,Z3873,Z1158⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R Z2747 u119 119) u125 125),(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R (R Z1445 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1508,(R Z2880 u55 55),(R u65 Z128 65)⟩,⟨Z512,(R Z1875 u33 33),(R u63 Z3274 63),Z512⟩,⟨(R u18 Z983 18),Z2117,Z3735,(R u18 Z983 18)⟩,⟨Z1211,Z2459,(R (R Z3950 u43 43) u107 107),Z1211⟩⟩,⟨⟨(R u65 Z238 65),Z1539,(R (R Z2935 u59 59) u61 61),(R u65 Z238 65)⟩,⟨Z654,(R u98 Z1943 98),Z3452,Z654⟩,⟨Z1051,(R u60 (R u12 Z2239 12) 60),Z3799,Z1051⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),Z4109,Z1235⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1654 u95 95) u128 128),(R (R Z3015 u114 114) u124 124),(R u79 Z335 79)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3547,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z3837,(R u82 Z1113 82)⟩,⟨(R u82 Z1323 82),Z2680,Z4159,(R u82 Z1323 82)⟩⟩,⟨⟨Z406,(R (R Z1796 u97 97) u107 107),Z3223,Z406⟩,⟨(R u82 Z907 82),Z2052,Z3617,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2362,Z3879,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1455,Z2753,Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z1516,Z2897,(R (R Z188 u66 66) u76 76)⟩,⟨Z618,Z1892,Z3320,Z618⟩,⟨(R u82 Z999 82),(R u34 Z2131 34),Z3760,(R u82 Z999 82)⟩,⟨Z1215,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4025,Z1215⟩⟩,⟨⟨(R Z296 u66 66),Z1545,(R Z2963 u125 125),(R Z296 u66 66)⟩,⟨(R u79 Z659 79),Z1962,Z3491,(R u79 Z659 79)⟩,⟨Z1063,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3805,Z1063⟩,⟨(R u27 Z1248 27),(R u123 Z2622 123),(R (R Z4115 u43 43) u107 107),(R u27 Z1248 27)⟩⟩,⟨⟨Z342,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u60 Z3085 60),Z342⟩,⟨(R u12 Z789 12),Z2020,Z3575,(R u12 Z789 12)⟩,⟨(R u82 Z1121 82),Z2329,Z3854,(R u82 Z1121 82)⟩,⟨(R u82 Z1332 82),Z2700,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1813 34),(R (R Z3227 u125 125) u128 128),(R u1 Z424 1)⟩,⟨(R u27 Z922 27),Z2056,Z3632,(R u27 Z922 27)⟩,⟨Z1187,Z2368,Z3883,Z1187⟩,⟨(R (R Z1471 u31 31) u61 61),Z2768,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
