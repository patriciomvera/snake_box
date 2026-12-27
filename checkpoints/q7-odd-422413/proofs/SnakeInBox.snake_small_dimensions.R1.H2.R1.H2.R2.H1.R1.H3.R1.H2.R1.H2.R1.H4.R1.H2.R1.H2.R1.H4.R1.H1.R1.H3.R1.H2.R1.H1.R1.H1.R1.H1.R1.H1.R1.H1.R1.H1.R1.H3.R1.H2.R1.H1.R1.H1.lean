import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1966182 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 26391433494542) (lf 14564270233) (lf 105563317338136)) (node (lf 79174434898054) (lf 12282380438) (lf 66528037642281) (lf 12214362166)) (node (lf 972865490711117960) (lf 4362534960) (lf 66528306159701) (lf 136354877866086)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 3309863) (lf 1026919682631073954))) (node (node (lf 13355786375) (lf 91882494582086001678942224) (lf 68725718605853) (lf 10469531676)) (node (lf 5570256915) (lf 33539064487963) (lf 15906660523) (lf 126456320278586)) (node (lf 102265051635858) (lf 1876181) (lf 139104664330421) (lf 102265051635858)) (node (lf 100617059360903) (lf 132505178546321) (lf 3211591) (lf 100617059360903))) (node (node (lf 2885804043) (lf 133603213631667) (lf 6510280784) (lf 12885426211)) (node (lf 117108525703317) (lf 35738222026781) (lf 16980484269) (lf 786499)) (node (lf 213006) (lf 7047159881) (lf 16712106200) (lf 213006)) (node (lf 127554691580040) (lf 7852433491) (lf 3244397) (lf 127554691580040))) (node (node (lf 95118293082253) (lf 12148170901) (lf 57181517660230) (lf 16912769148)) (node (lf 12282175639) (lf 106115557138589) (lf 132506990739664) (lf 15435874400)) (node (lf 1400995) (lf 13691871370) (lf 3187075) (lf 1400995)) (node (lf 3288703019) (lf 1777863) (lf 105562780467216) (lf 3288703019)))) (node (node (node (lf 1204363) (lf 11745444006) (lf 1117012018828214424) (lf 10201374744)) (node (lf 88520417992841) (lf 31339772813337) (lf 132506789404841) (lf 15369420854)) (node (lf 6107144219) (lf 1581216) (lf 112434528969722038816768052) (lf 138554572243056)) (node (lf 56628540153895) (lf 5369315398) (lf 3211569) (lf 56628540153895))) (node (node (lf 11208417415) (lf 32439284424723) (lf 68725987057693) (lf 15369207836)) (node (lf 14161191059) (lf 32989308600346) (lf 15839346858) (lf 138550948364346)) (node (lf 51131384569883) (lf 6912794631) (lf 2039929) (lf 51131384569883)) (node (lf 6715398561535624495238) (lf 131955422724240) (lf 3277139) (lf 6715398561535624495238))) (node (node (lf 10403029131) (lf 8929043885775664726162) (lf 16309346531) (lf 786467)) (node (lf 954862087519273109) (lf 68723839311917) (lf 132507057627309) (lf 16643981379)) (node (lf 106113677893785) (lf 13490512009) (lf 68727262249052) (lf 106113677893785)) (node (lf 10994520700901422022666) (lf 14564368595) (lf 3277173) (lf 10994520700901422022666))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 128108608643239) (lf 11677491246)) (node (lf 1253401) (lf 139101174472861) (lf 63779392602162) (lf 16912449632)) (node (lf 827437) (lf 7315529805) (lf 3293443) (lf 827437)) (node (lf 7315365933) (lf 1630359) (lf 9664503824) (lf 7315365933)))) (node (node (node (lf 1105927) (lf 35737416622125) (lf 50583642456138) (lf 133051108442136)) (node (lf 936836693155233928) (lf 66524279136297) (lf 136905372803273) (lf 136351656640566)) (node (lf 3959644171) (lf 811075) (lf 136905641320661) (lf 3959644171)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3277117) (lf 88859811084653856798556166))) (node (node (lf 84122371432583) (lf 92487031319405306755432466) (lf 138553297895628) (lf 136349911810076)) (node (lf 12013756563) (lf 102816351084699) (lf 68727060930637) (lf 12885729344)) (node (lf 121508719763613) (lf 15503777927) (lf 66527500640313) (lf 121508719763613)) (node (lf 3288670247) (lf 12470404363979179180050) (lf 3244381) (lf 3288670247))) (node (node (lf 11476787339) (lf 4094074931) (lf 893029) (lf 15436374118)) (node (lf 3691192343) (lf 106115557187757) (lf 62129655578704) (lf 1876058)) (node (lf 105563922071704) (lf 14564270217) (lf 139104664527069) (lf 105563922071704)) (node (lf 12550774955) (lf 14832836821) (lf 3187075) (lf 12550774955))) (node (node (lf 139279) (lf 30239992635415) (lf 127558852821158) (lf 15369355310)) (node (lf 396347555212083208) (lf 9298023808194401697964) (lf 134706483585203) (lf 16241279077)) (node (lf 1417379) (lf 14832738507) (lf 3211543) (lf 1417379)) (node (lf 12684992653) (lf 53332287332377) (lf 136349106503696) (lf 12684992653)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 53332555817045) (lf 95667980976156)) (node (lf 1812127763) (lf 35737953443865) (lf 8855486620552901755048) (lf 12482986042)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 134706483601589) (lf 85232590957988797898440714)) (node (lf 127005338443943) (lf 6510223377) (lf 3227973) (lf 127005338443943))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 53332555800657) (lf 12214255651)) (node (lf 10182981059645553156114) (lf 102816283967642) (lf 16980517101) (lf 133053792796736)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 66527433523256) (lf 8117414155484147122316)) (node (lf 7046832169) (lf 16309182611) (lf 3342691) (lf 7046832169))) (node (node (lf 13624500363) (lf 7852204085) (lf 1941733) (lf 16241680498)) (node (lf 100615582834835) (lf 139100906021045) (lf 132506990739664) (lf 16643981402)) (node (lf 352291) (lf 6107537483) (lf 139104597409980) (lf 352291)) (node (lf 11745452171) (lf 16443416725) (lf 9663963152) (lf 11745452171))) (node (node (lf 122887) (lf 30790016876566) (lf 66528037642343) (lf 136351119769646)) (node (lf 7969714099905612644488) (lf 35738222010417) (lf 134156727763122) (lf 16912449637)) (node (lf 1876137) (lf 15906513101) (lf 3260709) (lf 1876137)) (node (lf 26941189316623) (lf 12691900403601361141784) (lf 10939990040) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 25841342136334) (lf 16711884953) (lf 10201096216)) (node (lf 95667109314694) (lf 12282282134) (lf 108807456308923179341512744) (lf 12214550582)) (node (lf 1269787) (lf 1581244) (lf 66528306159669) (lf 138553901154406)) (node (lf 1368103) (lf 5436432455) (lf 3162411) (lf 1368103))) (node (node (lf 10134610055) (lf 1466419) (lf 68725987057749) (lf 10469720092)) (node (lf 5570453523) (lf 33539064422427) (lf 15235375275) (lf 131953878499386)) (node (lf 102265051635850) (lf 125358554317000) (lf 9150688575524852891828) (lf 102265051635850)) (node (lf 127005875364007) (lf 131955422757064) (lf 3342663) (lf 127005875364007))) (node (node (lf 5033287691) (lf 133602945163411) (lf 1859683) (lf 12886237248)) (node (lf 117110136316053) (lf 68723839311931) (lf 15906480301) (lf 15435874371)) (node (lf 180238) (lf 14027399367) (lf 16712007896) (lf 180238)) (node (lf 1400875) (lf 6241853525) (lf 3309933) (lf 1400875))) (node (node (lf 112710479126669) (lf 16443154611) (lf 57181517660198) (lf 100067235512366)) (node (lf 12282159251) (lf 139101174472885) (lf 1990771) (lf 16107044960)) (node (lf 1466531) (lf 1679437) (lf 3195139) (lf 1466531)) (node (lf 4094009387) (lf 1777815) (lf 9664225296) (lf 4094009387)))) (node (node (node (lf 1335435) (lf 11745443982) (lf 51133398278219) (lf 15369175064)) (node (lf 720655664502898824) (lf 35737953558569) (lf 136904835915977) (lf 126456051843126)) (node (lf 50031738724379) (lf 581699) (lf 112434676543674628493180980) (lf 136355683172466)) (node (lf 30239724199943) (lf 5369315342) (lf 3162419) (lf 30239724199943))) (node (node (lf 13356032135) (lf 63225878470707) (lf 105181121517887267174711324) (lf 126454307012636)) (node (lf 10403111059) (lf 32438948806682) (lf 129757540335786) (lf 12885450816)) (node (lf 414364153013288980) (lf 12027736542807803314182) (lf 66528306077785) (lf 414364153013288980)) (node (lf 8486285992611741450374) (lf 1728595) (lf 3342675) (lf 8486285992611741450374))) (node (node (lf 11476770955) (lf 8929061900174174208146) (lf 1089997568963535010) (lf 1335392)) (node (lf 1237015) (lf 68723839311901) (lf 139104127393965) (lf 16912449603)) (node (lf 106113677893777) (lf 14564335817) (lf 68727262249020) (lf 106113677893777)) (node (lf 102816082665643) (lf 14832804051) (lf 3309941) (lf 102816082665643))) (node (node (lf 1171471) (lf 1499191) (lf 128108608413863) (lf 11677679662)) (node (lf 48932092846103) (lf 139100905971869) (lf 63228495937586) (lf 15435874405)) (node (lf 827445) (lf 7315628109) (lf 3326211) (lf 827445)) (node (lf 12684992683) (lf 118761350283414) (lf 126453501706256) (lf 12684992683)))) (node (node (node (lf 1006706695) (lf 35737416622121) (lf 50583642456090) (lf 136349643374616)) (node (lf 936836693155217544) (lf 66524279136281) (lf 136905372803241) (lf 138550679928886)) (node (lf 6107127819) (lf 827465) (lf 136905641320629) (lf 6107127819)) (node (lf 88859811120682653817520134) (lf 6510223437) (lf 3350935) (lf 88859811120682653817520134))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 121510263619740) (lf 138548935098396)) (node (lf 14161240211) (lf 103366643826858) (lf 68727060930605) (lf 15369502784)) (node (lf 8117288054694580748428) (lf 126457260597382) (lf 66528238960728) (lf 8117288054694580748428)) (node (lf 3825541159) (lf 12470512450370236071954) (lf 3318163) (lf 3825541159))) (node (node (lf 13624270987) (lf 7852171315) (lf 958565) (lf 16107044899)) (node (lf 3691175955) (lf 106115557187741) (lf 62129655382064) (lf 15435874394)) (node (lf 105563922071696) (lf 15638012041) (lf 139104664527037) (lf 105563922071696)) (node (lf 11611234443) (lf 16443449557) (lf 3219847) (lf 11611234443))) (node (node (lf 3154239499) (lf 252231819058266134) (lf 127558852591782) (lf 126455514972206)) (node (lf 88520954929289) (lf 9298010295745849426076) (lf 133605898215603) (lf 16242221170)) (node (lf 1482915) (lf 15906480331) (lf 3244315) (lf 1482915)) (node (lf 15906349229) (lf 66526963769417) (lf 138548129792016) (lf 15906349229)))) (node (node (node (lf 4764917767) (lf 62126769446957) (lf 53332555817037) (lf 100066027552796)) (node (lf 3422740499) (lf 66524816023593) (lf 9150634525732254580904) (lf 12483035194)) (node (lf 102814874558611) (lf 1745097) (lf 139104933028053) (lf 102814874558611)) (node (lf 100616656707719) (lf 7583965201) (lf 3260741) (lf 100616656707719))) (node (node (lf 900812294652502150) (lf 133603213615283) (lf 53332488683600) (lf 12215148598)) (node (lf 86321931657363) (lf 1548349) (lf 16175177933) (lf 136352327729216)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 136905641238745) (lf 8117414157133615890572)) (node (lf 11342766217) (lf 133055135768722) (lf 3178857) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 4094074901) (lf 2007269) (lf 16643981347)) (node (lf 10268893331) (lf 103916399599773) (lf 16175169768) (lf 16912449626)) (node (lf 417827) (lf 6107521035) (lf 139104597278908) (lf 417827)) (node (lf 12550758539) (lf 9003002018649834406036) (lf 95667175669776) (lf 12550758539))) (node (node (lf 385039) (lf 30239925518358) (lf 66527500755017) (lf 138550143057966)) (node (lf 972865490711134356) (lf 35738154893360) (lf 133605831098546) (lf 16913309820)) (node (lf 1482925) (lf 14027432077) (lf 3309861) (lf 1482925)) (node (lf 216198623455920142) (lf 16711885013) (lf 95667712540696) (lf 216198623455920142))))) (node (node (node (node (lf 1204359) (lf 96218744414351) (lf 136903762026649) (lf 10201284632)) (node (lf 360314359609671692) (lf 100617260679318) (lf 136905372803303) (lf 12214599734)) (node (lf 1946378259) (lf 12953551008) (lf 68727329415253) (lf 133057014022256)) (node (lf 30239724216359) (lf 5436432399) (lf 3309867) (lf 30239724216359))) (node (node (lf 11208351879) (lf 32439284441139) (lf 68725987057741) (lf 10469769244)) (node (lf 10403094675) (lf 32989308665898) (lf 15839543498) (lf 133053390143546)) (node (lf 102264984453258) (lf 1630279) (lf 9298262528114529304756) (lf 102264984453258)) (node (lf 127005338427527) (lf 114912656949392) (lf 3162443) (lf 127005338427527))) (node (node (lf 2885902347) (lf 133603213598867) (lf 13060754226330580041762) (lf 737315)) (node (lf 954862087250813074) (lf 68723570860061) (lf 139104396091597) (lf 16107044931)) (node (lf 1745010702) (lf 14564270279) (lf 2072701) (lf 1745010702)) (node (lf 32438747504683) (lf 7852466261) (lf 3285391) (lf 32438747504683))) (node (node (lf 774704907479523466) (lf 12685058197) (lf 57181517430822) (lf 102266258800686)) (node (lf 12282159239) (lf 106115557073053) (lf 63779392733266) (lf 16241279072)) (node (lf 1859747) (lf 5436448843) (lf 3227907) (lf 1859747)) (node (lf 4094042157) (lf 1728711) (lf 9664413712) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 11745411214) (lf 51133398278171) (lf 126454038577176)) (node (lf 936828446616682632) (lf 35737953558553) (lf 136904835915945) (lf 131953610063926)) (node (lf 3959644179) (lf 614467) (lf 112434676557187076642734132) (lf 138554706460786)) (node (lf 56628540203047) (lf 5369282574) (lf 3277107) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 92484965266054652776169490) (lf 139103053717661) (lf 131951865233436)) (node (lf 12013723795) (lf 103916399648939) (lf 15168258218) (lf 12885639232)) (node (lf 121506840682651) (lf 15503794375) (lf 66528306077753) (lf 121506840682651)) (node (lf 8486322021408760414342) (lf 63228026200147) (lf 3178841) (lf 8486322021408760414342))) (node (node (lf 13624254603) (lf 1482805) (lf 827491) (lf 827427)) (node (lf 1677910035) (lf 95509714816837451367415836) (lf 9298240007367613317292) (lf 786522)) (node (lf 106113677861009) (lf 15638077641) (lf 68727262117948) (lf 106113677861009)) (node (lf 11745468587) (lf 16443416787) (lf 3342709) (lf 11745468587))) (node (node (lf 1140973575) (lf 31339772796951) (lf 127008828350631) (lf 11677728814)) (node (lf 252215324504653832) (lf 139100905906333) (lf 134706483716307) (lf 16107044965)) (node (lf 10773348927599370633250) (lf 6241755149) (lf 3350935) (lf 10773348927599370633250)) (node (lf 11611234445) (lf 1777753) (lf 131951059927056) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 50583642390554) (lf 138548666662936)) (node (lf 1204243) (lf 35737953542169) (lf 132506789159081) (lf 105565599039546)) (node (lf 6107389979) (lf 827469) (lf 139104664576213) (lf 6107389979)) (node (lf 100617059377319) (lf 6510223433) (lf 3178821) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 100617462112403) (lf 138553297895580) (lf 11677319203)) (node (lf 14161436819) (lf 103366643826842) (lf 13429734148748914294828) (lf 126456722931776)) (node (lf 8117414157133615939732) (lf 1646665) (lf 66528238960696) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 16309199059) (lf 3162467) (lf 3825606697))) (node (node (lf 11476885643) (lf 4094107701) (lf 1876195) (lf 16107462768)) (node (lf 3691175943) (lf 139101174472891) (lf 62129386946608) (lf 16107044954)) (node (lf 105563922038928) (lf 8560262142083443769480) (lf 139104127525053) (lf 105563922038928)) (node (lf 102816082649227) (lf 14564368533) (lf 83572547584016) (lf 102816082649227))) (node (node (lf 122891) (lf 30790016974886) (lf 127008761233574) (lf 131953073193006)) (node (lf 119307280490633) (lf 9298023808193998979228) (lf 134156727894226) (lf 16643981413)) (node (lf 1417385) (lf 13758980237) (lf 3178789) (lf 1417385)) (node (lf 15906218125) (lf 53332287234073) (lf 85772107743256) (lf 15906218125)))) (node (node (node (lf 9597689991) (lf 62126769446953) (lf 68725987057755) (lf 102265050841116)) (node (lf 5570224147) (lf 66524816023577) (lf 9150666052578913616040) (lf 12483076154)) (node (lf 102814874558603) (lf 1745101) (lf 139104933028021) (lf 102814874558603)) (node (lf 127005875314855) (lf 62128917192781) (lf 3293509) (lf 127005875314855))) (node (node (lf 1138699) (lf 133602810945683) (lf 6510313560) (lf 12482723875)) (node (lf 117108525670547) (lf 35738222026805) (lf 16175177901) (lf 138551351017536)) (node (lf 1812127759) (lf 5973352521) (lf 136905574121688) (lf 1812127759)) (node (lf 15637749927) (lf 1744981) (lf 3211625) (lf 15637749927))) (node (node (lf 86321394720907) (lf 7852236853) (lf 1892455) (lf 16644333688)) (node (lf 100615582834823) (lf 139100906021037) (lf 16175169744) (lf 827488)) (node (lf 811043) (lf 12175256454401242972170) (lf 139104060407996) (lf 811043)) (node (lf 6862972516324592599178) (lf 1777875) (lf 100065222246416) (lf 6862972516324592599178))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 66527500754985) (lf 102266795671606)) (node (lf 972861642219094152) (lf 4362567736) (lf 2007157) (lf 131956831289446)) (node (lf 1876141) (lf 15906611405) (lf 3326245) (lf 1876141)) (node (lf 26391433527334) (lf 14564368537) (lf 100065759117336) (lf 26391433527334))))) (node (node (node (node (lf 1335431) (lf 96218677297294) (lf 136903761928345) (lf 10201333784)) (node (lf 79724190736521) (lf 35737953558581) (lf 132506789404873) (lf 12214640694)) (node (lf 3959660571) (lf 12953551008) (lf 68727597867093) (lf 136355548954736)) (node (lf 56628003282983) (lf 5436399631) (lf 3178801) (lf 56628003282983))) (node (node (lf 13355835527) (lf 63225610018867) (lf 53332555702301) (lf 10469810204)) (node (lf 12013707411) (lf 32989308665882) (lf 15839543466) (lf 136351925076026)) (node (lf 1286173) (lf 6912811079) (lf 9298276040562678857908) (lf 1286173)) (node (lf 127005875298439) (lf 131955422757008) (lf 3162451) (lf 127005875298439))) (node (node (lf 5033385995) (lf 6863008549520194945170) (lf 13060808269526108487714) (lf 1335386)) (node (lf 954862087519248530) (lf 68723839311925) (lf 139104396091565) (lf 16241279043)) (node (lf 88521223381137) (lf 15638012103) (lf 68727329235005) (lf 88521223381137)) (node (lf 10994466657705893576714) (lf 7852499029) (lf 3178869) (lf 10994466657705893576714))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 56631426072614) (lf 105564793733166)) (node (lf 819738705199775878) (lf 139101174472877) (lf 63779392733234) (lf 16643981408)) (node (lf 827433) (lf 6241755211) (lf 3260675) (lf 827433)) (node (lf 7315267629) (lf 1728663) (lf 9664462864) (lf 7315267629)))) (node (node (node (lf 89070240874630) (lf 96218677297294) (lf 51133398212635) (lf 131951596797976)) (node (lf 936836693155233932) (lf 66524816023607) (lf 128108608430249) (lf 133053121708086)) (node (lf 6107127827) (lf 680003) (lf 139104933028083) (lf 138555109113976)) (node (lf 56628003266567) (lf 4966629390) (lf 3309875) (lf 56628003266567))) (node (node (lf 1122313) (lf 92487031301390908245950482) (lf 139103053652125) (lf 133051376877596)) (node (lf 14161207443) (lf 103916399648923) (lf 1941613) (lf 12885688384)) (node (lf 86322065875085) (lf 13490512007) (lf 66528305946681) (lf 86322065875085)) (node (lf 1384489) (lf 63228026183699) (lf 3211609) (lf 1384489))) (node (node (lf 10403045515) (lf 3825639475) (lf 860261) (lf 15435874339)) (node (lf 1677910023) (lf 106115557187765) (lf 1974385) (lf 827482)) (node (lf 88521156264080) (lf 15638143177) (lf 68726725247036) (lf 88521156264080)) (node (lf 102815948431499) (lf 14295916693) (lf 3252619) (lf 102815948431499))) (node (node (lf 3154255887) (lf 31339772698647) (lf 127558852821190) (lf 11677769774)) (node (lf 396347555212083220) (lf 7084401006900703232156) (lf 134706483716275) (lf 16108003440)) (node (lf 1384611) (lf 14027432139) (lf 3178773) (lf 1384611)) (node (lf 15906218155) (lf 66526963769429) (lf 133050571571216) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 62126769446959) (lf 1810525) (lf 10469269532)) (node (lf 1812111379) (lf 66524816023605) (lf 136904835670185) (lf 12482797626)) (node (lf 50031738707987) (lf 11953940565911115726914) (lf 139104664576181) (lf 50031738707987)) (node (lf 96218610196615) (lf 7584096337) (lf 3195205) (lf 96218610196615))) (node (node (lf 110512261177481) (lf 133602945179827) (lf 138553297830044) (lf 11678277678)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 13429788191944442740780) (lf 131954281152576)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 66528238829624) (lf 8117414157133615939724)) (node (lf 3288670217) (lf 14295916691) (lf 3309923) (lf 3288670217))) (node (node (lf 13624369291) (lf 3825639445) (lf 1908965) (lf 16241279011)) (node (lf 10256632912558071889926) (lf 103916399665309) (lf 132507057856721) (lf 16241279066)) (node (lf 319523) (lf 1663051) (lf 139104597410012) (lf 319523)) (node (lf 12550791339) (lf 16443482325) (lf 85771570872336) (lf 12550791339))) (node (node (lf 3154239495) (lf 30790016974870) (lf 1908841) (lf 133052584837166)) (node (lf 720660063086346376) (lf 1581121) (lf 134156727894194) (lf 16644874360)) (node (lf 1482921) (lf 14832771277) (lf 3195173) (lf 1482921)) (node (lf 1433647) (lf 66526963769369) (lf 10200834072) (lf 1433647)))) (node (node (node (lf 11208302727) (lf 62126769446929) (lf 53332555816989) (lf 105563585773596)) (node (lf 3422773267) (lf 1531963) (lf 15906660555) (lf 15369453626)) (node (lf 85772310036618) (lf 1876173) (lf 136905641074869) (lf 85772310036618)) (node (lf 127004935774343) (lf 132505178579089) (lf 3342661) (lf 127004935774343))) (node (node (lf 1812062219) (lf 102816619585683) (lf 6510313552) (lf 12483584058)) (node (lf 99516339658901) (lf 35738222026797) (lf 16980484301) (lf 737347)) (node (lf 213014) (lf 7047094345) (lf 16712106216) (lf 213014)) (node (lf 15637749897) (lf 5973385299) (lf 3178861) (lf 15637749897))) (node (node (lf 95117487743115) (lf 12685058227) (lf 57731273482279) (lf 16912449571)) (node (lf 10268893319) (lf 139100906021021) (lf 16175136976) (lf 1876064)) (node (lf 1368227) (lf 13758980235) (lf 3162371) (lf 1368227)) (node (lf 1417261) (lf 14564352151) (lf 102264245534736) (lf 1417261))) (node (node (lf 96216999387271) (lf 12282380454) (lf 66528037642313) (lf 105565330604086)) (node (lf 972865490711134344) (lf 4362567728) (lf 68727597867123) (lf 133056342933606)) (node (lf 1876149) (lf 15906480269) (lf 3162407) (lf 1876149)) (node (lf 26391433527310) (lf 16711885001) (lf 102264782405656) (lf 26391433527310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c462f382190cd9 0x199a389c451096d 0x178238ac219043e 0x1c5638a85db042e) (w 0x118238bc3970711 0xc8a38cc30b0622 0x11e4373471b8696 0xfdc306471d8dc2)) (q (w 0x183a390c4790e3f 0x1c8e38386e307ee 0x1a9c392c115027d 0x1c7c37047278db2) (w 0x40c15a471f8e02 0x1cae224846e8e53 0x14ca396c4010645 0x75c159472f88f2))) (q (q (w 0x1cce0de849c8e63 0x170239ac36f0e35 0xc5c25b85990b9e 0x1cde0eb820e896f) (w 0xa0a39cc1c3056d 0x129239dc0dd0342 0x85c180473d89da 0x1b5420f862c8e7f)) (q (w 0x1d0e06c82808e83 0x5023a2c1830509 0x14c426a4747822a 0x1d2618084410a63) (w 0x1d2e0b18245001d 0x8bc2ba85d10b15 0xa3c13a458b82da 0xbee16182fa8e9b)))) (q (q (q (w 0x1d3e015832d0355 0x12a23a8c3430665 0x12f43a9c20b00a6 0x3440a14755839a) (w 0x7ac0f785588eaf 0x1d6e25c84d88eb3 0x13e23aec4030a85 0xb4c354475f8a1e)) (q (w 0xb7c34a47618d7a 0x1ba23b0c76105d2 0x3a3b1c69b05be 0x198400746478c8e) (w 0x190e321800e8ecb 0x3a325c64b001d 0x15b42cf463f8c7e 0x1cb23b3c57d062e))) (q (q (w 0x24090472d87fa 0x88c15341218246 0x116422d85568247 0x18ee31d800e8ed3) (w 0x6023b5c4030a81 0xa3c373476d837a 0xc5a3b7c6850d5e 0x116c2ac47718b2a)) (q (w 0x19840c0477388b2 0x15b42be46618df6 0x143c2a0456d82da 0x1dd616883028afb) (w 0x150c22d85130ed9 0xaca3b6c15f0a82 0x1de615a877780aa 0x12a23bdc1d70411))))) (q (q (q (q (w 0x143c27b477d83ae 0x1e0622484a68eff 0x1c0e38184850e11 0x13723c1c50f0a79) (w 0x11e435b4785898a 0x18dc00747878d76 0x1e2e13080c68f13 0x1e3631281090d99)) (q (w 0x1e3e22a845b09e9 0x137a3c8c1d50415 0x57c0d547518ea2 0x1e4e0de84de8357) (w 0x137426d834d0935 0x1e5e0ca820c8f2b 0x1e6616782330565 0x1e6e22b845b0a7d))) (q (q (w 0x1e7606c823f0501 0x1e7e1a5834f09bd 0x189437484210d99 0x7ac0f984a88f43) (w 0x11641bc84cc8f47 0x1e9e10a83008f4b 0x1ea602580510115 0x157a3d5c4dd0e09)) (q (w 0x42ba87ad8ba2 0x140429b47af82da 0x1ece15d854a8f63 0x157e2b0855f0001) (w 0x1586146828f0c25 0x5d40bb82f30605 0x198c14786668f6b 0x1ee615d87388f6f)))) (q (q (q (w 0x112a3ddc18d0405 0x12b2225c16508aa 0x12b23dec05500ae 0xc023dfc05100a6) (w 0x12e425347c1851e 0x1f1627e85568f87 0x10ca3e3c2c105f9 0x75c10547c987ae)) (q (w 0x13f415d855a8f97 0x1f3e25c85568f9b 0x148a3e8c22b09d5 0x7ac10547d387a6) (w 0x1f5e171855a8fab 0x7023ecc22b054d 0x121c26c435186a2 0x1f760c682748fb7))) (q (q (w 0x169e2ca85d10b4d 0x156a2d2c5d10b49 0xd1c0e047df85aa 0x8542f641c18692) (w 0x7dc10b87e18cea 0x1f8638a87e08fc7 0xc8a3f2c2930d75 0x17e400747e787a2)) (q (w 0x43d685948bf3 0x8a43d74595862e 0x5bc0074229844a 0x1eb622184f682df) (w 0xae23f4c2410509 0x1d9c0b647eb8482 0x1fb61e985568ecf 0xde0bc80370645)))))) (q (q (q (q (q (w 0x10d621a831d086d 0x13d221bc2410501 0xffc29e47ef87ae 0x156c33d47f1892e) (w 0x38c072800e8fe7 0x1fde12084fa8feb 0x14da3fcc2350501 0x107420847fb89fe)) (q (w 0xd641ad85948ffb 0x200622484f48fff 0xbf2401c1f30aad 0x13c429148058596) (w 0x13f4299480784c6 0x841a4803a9013 0x203624284de9017 0x1052407c1490609))) (q (q (w 0x11dc26f4811822a 0x205614e85391027 0x205e13182670565 0x4fa40cc0710281) (w 0xfdc29c481b820e 0x7401d481d88f2 0x105240fc093011e 0x1ec0a04821883a)) (q (w 0x209612084f69047 0x604413c4bd0939 0x209a414c5190a22 0xf2411b81810a82) (w 0xc8c41484f509ee 0xe5c2684827837a 0x121c33a866d1053 0x11dc0de81a9104e)))) (q (q (q (w 0x19c431b846f08ea 0x1522413c4af0892 0x145433d882b883a 0x19b4191882d89fa) (w 0x209c1f2832d09ea 0x129c1af84af0cd6 0x209e2248671095a 0x13ec0ed8519048d)) (q (w 0x18dc224882709ea 0xff42fd482f8012 0x20c606580d107d6 0x17ec1fb829301e1) (w 0x602419c6631062 0x128428c805b00be 0x9da02fc4fb09f2 0x1edc02f88358446))) (q (q (w 0x1c42ed80330612 0x198c338863700d6 0xff41f580f30286 0xccc418802f1066) (w 0xbe3368663105e 0xfac1e9883509f1 0xa4c00480e701a2 0x4fa02fc6630bf6)) (q (w 0x20ce30c80f38212 0x51c41948358182 0x50a419c8350202 0x20cc2ed883580e2) (w 0x198c1fe8831005e 0x20bc199866b00be 0x17e25c867a805f 0x20ce28883fb0a81))))) (q (q (q (q (w 0xbe419802f0cf1 0x40c3318831027d 0xbe4178333005e 0x1ac30c805d00b5) (w 0x20640a0841f0bb6 0x13d408a84a1087a 0xfac21b83d30cca 0x1faa02dc66d0cd6)) (q (w 0xfb402d482f83b6 0x45409f80cb07d6 0xccc335882f0cca 0x1224238405b805e) (w 0x14540c084cd033a 0x209c27a81d30a32 0xc7433886370892 0x20e61ca8440906f))) (q (q (w 0x164c20d859f062e 0x334000856b087a 0xfb41fe85fb019e 0x18d433480cb07d6) (w 0x19b433583bd0cde 0xccc02d8103027e 0xbe0178837007a 0x12e422083970ce9)) (q (w 0x16e21e841d0cf6 0xada41bc4170879 0x1ece31b82470f66 0x19941f580cb0e49) (w 0x145433d87b3105e 0xccc27e851907a6 0x19ac41384f509f6 0xbc02c8057093e)))) (q (q (q (w 0xae2017c4af0012 0x40c3a584fb0942 0x20c4392813f0cca 0x1ece01783330cd6) (w 0x12b43a581ef03b9 0xccc1f5482789f6 0x13e41e987f5105f 0x11243d986630486)) (q (w 0x18dc017800f104e 0xbe18e802f06c2 0x19ec331c2df0c31 0x1fcc3d9c41d083e) (w 0x66c14147f3883a 0x20c620e843c904f 0x203a3f9c4170fe5 0x16c335483b85a6))) (q (q (w 0xe8c04685da907b 0x50425e81f500e2 0x199411b81150302 0x9c41387e9050a) (w 0xfb41f580210056 0x19c431b87f5107a 0x19ac0178003063a 0x51c03447f58cda)) (q (w 0x176c25e808d0122 0xe441cb83990cea 0x3f241ec7f3087e 0x13e441e82470186) (w 0xfac0108027105a 0xfb41fb85fb01be 0x19ac33687f500b6 0xc18e84af0c6e))))))) (q (q (q (q (q (q (w 0xc5a010c02f000a 0x3ec2fd402f8b3e 0x30e014827e80b7 0x203a2cfc103027d) (w 0x8433c47f585d2 0x11e423040219066 0x20f607085fa905b 0x10fa41fc06b0285)) (q (w 0x11e441448418722 0x21161f685409087 0x772423c1db0e95 0x19b2424c2470012) (w 0x10ea425c3ed1062 0x13f42a4484d908a 0x21461cb84d2909f 0x214e33d884f09e9))) (q (q (w 0x213433c847909a1 0x19d442984ef072e 0x12bc33d841d0ce6 0x8419184bf0976) (w 0xe5c21f48538ce2 0x214c42784f890ab 0x12fc33d84af083a 0x214e33880210646)) (q (w 0xa0442bc0290355 0x5dc42b485984fe 0x19b242bc27f0502 0x11dc268485390a6) (w 0x214c335485b8a86 0x674423884890a7 0x123423784710056 0x12b413181810a4e)))) (q (q (q (w 0x214c22484f509f6 0xc8c1b984bf0986 0x8633886370042 0x12bc1cb884f1099) (w 0x12fc33d841d0cea 0xf241e685409093 0x8433888490646 0x11e425788289093)) (q (w 0x19d433688490cf2 0xed419148498ce6 0x19c4424884d8976 0xa02424c66b0042) (w 0x12342a140af815e 0xc8c2618180909f 0x213c2a083cd0a26 0xc8c1e4854090a7))) (q (q (w 0xc5a42ec4bf0a1e 0x13f441545998b32 0x21861ab841090bf 0x8442e88310cf5) (w 0xfb4429485d8ce2 0x19c4010884910ba 0x214e335866d0c6e 0x11d242ec3970875)) (q (w 0x82399c46f0e66 0x1124429873307ca 0x19c442686711092 0x20dc2ab40218042) (w 0x143c2ab48498a1e 0x214e20e843e909b 0x10f2431c3e30ed9 0x219e20b886587da))))) (q (q (q (q (w 0x19ec287884d0a82 0x19b4335839710a6 0x1262434c6750042 0x8dc27c486b837a) (w 0x2174336486d8a26 0x167418b486f87da 0x13ec13185268b3b 0x105c3e2487189ea)) (q (w 0x214a3e2c43b0e5e 0x79c25b4873872e 0x13541f983ef10eb 0x19bc33487c509a2) (w 0x19d41cb867b08f2 0x19ac439867306c6 0x21a433a86790cda 0x1f1601086710646))) (q (q (w 0xe2a434c39f09b9 0x144c2a0487780e2 0x21ee1c884dc90f3 0x198c332487d90a6) (w 0x15740a081150212 0x176c03888530cf6 0xe441bb839f0cda 0x19c4191802109ba)) (q (w 0x169c18b46638f8a 0x198e331866a8b4f 0x1f16339872f0ce9 0x21fe26e83910881) (w 0x1294440c05906c1 0xa7441e4883894e 0x19ea3dbc6670f6e 0x20f620b841d0aae)))) (q (q (q (w 0xfaa439c8730ce9 0x10fa442c3250196 0x221e33d8557082e 0x222633a839710e6) (w 0x13741c88853110d 0x21f443948879112 0x19ac44385150cf6 0x198e01086630cda)) (q (w 0x21f615681eb03b9 0x12943c0831d1101 0x220633180210892 0x199433382c30549) (w 0x12340c081d10606 0x88c0e186710c6e 0x90c0d4488784c6 0xac1f0800f109e))) (q (q (w 0x21c4443846f08e2 0x21f427a855d0cf6 0x18dc3c084fb00b2 0x19c4440832306e2) (w 0x198c0108449094a 0x136624284d88c6f 0xc02331c3250719 0x30c1404881851a)) (q (w 0x1e2e053878a8187 0x6a2125c1630495 0x116c29141a982be 0x149622d85248a47) (w 0x772124c1630491 0x57c0d641dd82c2 0x91e0b18246835b 0x1262293c45b0a4d)))))) (q (q (q (q (q (w 0x115c24e449988ae 0x133622c84cc893b 0x1f8224dc4570935 0x116c3e947e185ee) (w 0x201e22d88068fa7 0x71a43ec16310f9 0x57c3a741c782b2 0x120e22784828e9f)) (q (w 0xcaa285c4530a15 0xc341ae432b8616 0x7260ac81c886bb 0x1422286c4530a19) (w 0x56c118450988a6 0x8be0ad822e8463 0x12d2116c15b0459 0xc3c1d844b588a2))) (q (q (w 0xece18783b28763 0x6420c9c1570325 0x574222419182ae 0x111e0ae8446888b) (w 0x162a413c0dd104d 0xc343ff458b82b6 0x15a62b480008fff 0x22b5c56b0001)) (q (w 0x159400045638ac6 0x62b380008acb 0x5b22b3c57502d9 0x15e40b645758aee) (w 0x5b62bd816c8aef 0xc5a2bcc597062d 0x17442da43178b36 0x15fe2e8857e8af7)))) (q (q (q (w 0x158a2c1c5d10b05 0x174c2ba45638ba6 0x15e62e985788aeb 0x16622b2c5cf0ac9) (w 0x171400045978b9e 0x15de2e285768003 0x15a218bc5c5062d 0x16cc2ce45698b66)) (q (w 0x15ae2c9856a8b33 0x3a0afc15f001d 0x594007417382e6 0x5860b0800e82cb) (w 0x3a0b1c163001d 0x1944007417182e2 0x166e32c800e8b27 0x3a2cec655001d))) (q (q (w 0x1c0c0400f8cba 0x2e0058180800f 0x1112006c00d0301 0xc4422341818622) (w 0x6062268180888b 0x201a222c44d0889 0x1c0b14447879a 0xdf426e45b38016)) (q (w 0x11ec23e87668b6b 0xad402a811e88f7 0x17162b4858e88fb 0x13ea2e7c3cb0fdd) (w 0x15b22e8c4f7079a 0xc9439945d38592 0x19560dc856c8ca3 0x2c00680070f11))))) (q (q (q (q (w 0x19761d584f88cb3 0x1eb22c5c29b0b15 0xb542ae47898446 0x1fbe1d787fe8f5b) (w 0x4fa403c4af0a91 0xb4c183488781a2 0x222e25784a49113 0x223625681ef0999)) (q (w 0x199c3db829d00b5 0x1ede012815e80b7 0x223e25a85990b85 0x16f4241489183d2) (w 0x67401c45bd8aea 0x146c2a0489381fa 0x225e27e8540912b 0x1572057c0b5015d))) (q (q (w 0x99c291489984ce 0x20f244dc5570aba 0x19c419185150042 0x15e42d0832a913b) (w 0x1c5c1c5847f002e 0x129a44fc3970a66 0x13b43d982ed03ba 0x107c41e855d0c32)) (q (w 0x19c432c48a1882e 0x169e2d383b28cb3 0x2284276835f0949 0x1ecc2ae48a1907a) (w 0x5c19547b3882e 0xe5c1c587171147 0xaec0f082a8914b 0x1fcc2ad816d0cca)))) (q (q (q (w 0x18d433784fd0a06 0x102c27247f3882e 0x229420781810fe6 0x15e42cc85a10b6e) (w 0x134c23c848108fe 0x106c334866f09a2 0x199a3f9c3970832 0xaec174805b05fa)) (q (w 0x20f444d855d07b2 0x107c30c84170cf2 0x229625c867480b7 0x138c02d84af0fe6) (w 0x10bc19148a78cf2 0x22ae2ae88a9885a 0x12e4456c87b087d 0x229c42a8675115f))) (q (q (w 0x218425248a78cd6 0x218631b84490756 0x215433a80211159 0x22c633d88a70cee) (w 0x2274450c8a10c6d 0x227633b80210cee 0x228619184c51141 0x19b4453889d1161)) (q (w 0x19d244ec67b0cd6 0x1fcc336486f90de 0x226a3f9c6750cf2 0x1fcc257883d07a6) (w 0x1fce20b866d09c6 0x1e02453c0210ced 0x227c20782a90386 0x106420d86690cde)))))))) (q (q (q (q (q (q (q (w 0x13f415d87c508ba 0x1ecc41e855d0cca 0x105c3f98677114e 0x19e4336867510de) (w 0x1fb23e2c3ed0cf6 0x10f433647ed87a2 0x226a3f9c89d07da 0x21be27184b90fda)) (q (w 0x19dc45387ed1141 0x1f143f9841710de 0x19ac3368671113a 0x168445147c58cf6) (w 0x10e42bc838b0712 0x6d429a45a187e6 0x6023f9c48109aa 0x954273853508f2))) (q (q (w 0x16dc3f9816d04a2 0x153425984b10b32 0x21741f983ef0a92 0x12c620e839709fe) (w 0x139429b840b0b41 0x5b40c08503052e 0x11fc10d85990b6e 0x134426984790902)) (q (w 0x11fe20c841b072e 0x18d433c84b10f89 0x1d22240c66f0cd2 0x5240a386670e2a) (w 0x107c1fb86190bf6 0xc1a2d0c43f0882 0x11fc333874985d2 0xc6c271889b095e)))) (q (q (q (w 0x105c1cb85a10902 0x19ec42a841f0c32 0x19a431a86790962 0x7a425a447f8cde) (w 0x13fc0f4c5490a9a 0x165c2e088af0cf6 0x19a4337843f0726 0x19e41f783f30cea)) (q (w 0xcb4243846e8903 0x170603c856a8963 0x120621e847f0901 0x17a3f9c2630569) (w 0x1c43a3405f883a 0x51c33285db10df 0x107433d805b0f66 0x17ec1f6841f0c32))) (q (q (w 0x138c02f867907ee 0x16e23f86750902 0x107433d84b910fd 0x16c23f86750902) (w 0x11fe196846e80b7 0x11e433984818892 0x19d22edc4d108ee 0xc6444145fb90aa)) (q (w 0x12c622484b090ff 0x1ff441080a10765 0x16dc22284610706 0xe4c18b85990b52) (w 0x19bc2a4852b087e 0x12e433d84af0cd2 0xfbc01084b10ce6 0x17ec456867707e6))))) (q (q (q (q (w 0x136a050c67900b6 0x21821d9c4dd069a 0x10f2258c44910fe 0x112443840a18142) (w 0x10e42ed80208b53 0x107433d88a5095e 0x176e22484a48b6f 0xaa41528117045d)) (q (w 0xa5c147816d03c2 0x19640d782fd05fe 0xba417586650cce 0x15743d982bb05da) (w 0x186420b86350b6e 0x19dc20e867b083e 0xc5c2c6859900b6 0x19a4337867907e6))) (q (q (w 0x45e05084190836 0x134423b84810041 0x1c5a240c673095e 0x220c1ab83190ca2) (w 0x19cc2408449094a 0x120633a83970ce2 0x16de29c82590a15 0x172424084790e5e)) (q (w 0x16843e28335062e 0x19a43378675072e 0x107420c841b0cf2 0x45c02d86770142) (w 0x14541da84f480b7 0x12062db8532862f 0x11dc220839109c1 0x17c41e84fd0a66)))) (q (q (q (w 0x45c050867900b6 0x17e196847280b7 0x28611b851709ed 0x166208bc19d0505) (w 0x52c1834473872a 0x16861cb844089c3 0x10ae2cb85b10855 0xc2202dc05b0cd5)) (q (w 0xdac43a45978296 0x11e42d8c4d109aa 0x16642e181e88b6f 0x11d41a3847083d3) (w 0x172642b85268b87 0xb5431ac4b90ab9 0x12e439e87ce8ca3 0x176c1b888828cf3))) (q (q (w 0x97c124473d8892 0x1d6a3e2c2b9056e 0x13da42bc34b069e 0xada430c5170476) (w 0x21fe0ed8875823a 0x153244ec2c305fd 0x74415b489f8a5e 0x228e120827e9143)) (q (w 0x14dc452c7cd05f9 0x16e02d866c914f 0x6a2456c1c30549 0x22be238846f0056) (w 0x150a458c8450879 0x124419148b38922 0xffc1fd8322916b 0x11fe245847e916f)))))) (q (q (q (q (q (w 0xc8a45cc4850a85 0x1c6a202c407080a 0xc8a38dc3d106ee 0xfb42d048bb897e) (w 0x22fe16182fc917b 0x156a460c51d0a7d 0x922461c51d05b2 0xacc462c2b70162)) (q (w 0x222e1ab888a918f 0x16a464c3911019 0x11ac1f548cb9172 0x150c2a08283079a) (w 0xb6c45048cd81c2 0x233e1d583ea9143 0x234616b82330569 0x19b433d88cb10e5))) (q (q (w 0x225c0f448d38cd6 0x19a433783bd03d3 0xeb40f448d580b6 0x12ec25283570ffa) (w 0x19bc33888d50646 0xe4c1ca841d0cd2 0x214c1cb86750cee 0x19d4459866b00b6)) (q (w 0x234c2258853072e 0x19b4335867b00b6 0x1304176855c83d3 0x147442786589167) (w 0x107c30c88b30a82 0x232c33a8855082e 0x16c335866d03d2 0x216e257885a9197)))) (q (q (q (w 0x19d2469c4930a85 0xaa242dc8d310b6 0xd6c2078583038e 0xc9c38987170b7e) (w 0x150c23b85b109a2 0x19a433782ff0436 0x16c61cb84190836 0x199a337c03301fd)) (q (w 0x199415d82e90b62 0xe5c42d87b30aba 0x147432c88d30cea 0x107c30c88b30a82) (w 0x16c2a2866d082e 0x232c339866b03d2 0x220c1b784dc8b63 0x196625c8619894a))) (q (q (w 0x232c22585b10bf6 0x1fba0f4c66d03d2 0xfb441843ad875a 0x1d6c33a45b183d2) (w 0x11ba2fdc391072e 0x16c4336471387c2 0x20f421e45b18cd6 0xfb433888b7097e)) (q (w 0x19ec29d866b0cda 0x1d6e02d81e90b62 0x16c433d85fb0881 0x1d6c0f483ed0cda) (w 0x16c612082b483d3 0x13e22fdc84b0cd5 0x19ea3adc5130476 0x12fc42445fb8bf6))))) (q (q (q (q (w 0xfb43368671116e 0x17ee0f485fb00b6 0x1344258c4af0961 0x11dc2428675072e) (w 0x19b420e81e900b6 0x13f4258854889a3 0x17ec02d81e90a7a 0x12c6268866d083a)) (q (w 0x134633d88730cd9 0x110c2308383087d 0xeac2088357094a 0x134424886370042) (w 0x19b420e805b03d2 0x11dc33d84b10ce6 0x19ac2fd805b0a86 0x12c6030808a8043))) (q (q (w 0x21342ac82df0865 0x131c2ac44d18a1e 0x17ec2be80208c6f 0xc8a010c05b03d2) (w 0x7bc0ee405b8976 0x8842ba858883d3 0x124c24281aa8aeb 0x13ac129850c8b13)) (q (w 0x12f426e425389ca 0x17ee13382b48a1b 0x53c184466d84c6 0x19ce27f854c8ce3) (w 0x15b233ac31b0865 0x118233dc21b043a 0x172c28447b3864a 0xdc43f347ef8b32)))) (q (q (q (w 0x9741e287ee8fcf 0xed428884f4907b 0x153c41e85489093 0x215c3f68322907b) (w 0x91415c47ed8972 0x8f611e84f89097 0x172a2c6c58d0459 0xf241dd45cb8b32)) (q (w 0xc74262889a90af 0x21ce3a582b490b7 0x156a465c51d0a81 0x1c6c29e48d58a3a) (w 0x34413b48d78aae 0x236e1e9852491b3 0x42c20948dd8a7e 0x238644b854c91bf))) (q (q (w 0x186a471c76f0a69 0x107420f869305be 0x239e0ea82b691cb 0x1a42474c1c303fd) (w 0x75c15c48eb853a 0x23be22484ac91db 0x1a42478c1c30415 0x76410548f387ee)) (q (w 0xa7417e48f580fa 0x434088856a91ef 0x23ee16382fc91f3 0x9642a648fd852e) (w 0x159a12cc2c705fa 0x15a247fc2110426 0x10f2480c10f0226 0xa5417e4903883e))))))) (q (q (q (q (q (q (w 0xe7c3c24905857a 0x844109816c8f0b 0xadc12f82b8920f 0x34005863a9213) (w 0x13d2485c0070d12 0x8321e4c3d30792 0x75c15b490d80fe 0x244612f855a921f)) (q (w 0xd82489c19908e1 0x245625684a706e6 0x242a240c5cb0901 0x29409d45cb8d12) (w 0xd4c40f4137826e 0x6b2485c093037e 0x11244464917837a 0xd3c191488d8bb6))) (q (q (w 0x14ae29585489233 0xaca48dc1990411 0x50248ec2b70162 0x60c100491f8212) (w 0x248e11584e69243 0xe92492c1750f29 0x2b40b1492786de 0x13d413182469253)) (q (w 0x78c3d7492b89f6 0x24be0ea87c4925b 0x83a498c1a30505 0x6a2499c16102be) (w 0x24d62378475037a 0x7a42524937865a 0x61c3d741e9895a 0xdf42194187831e)))) (q (q (q (w 0x1bda0c7c55b0ab2 0x98c2ac49398f36 0x24f610b88809277 0x11d249fc1f30999) (w 0x1b824a0c025004e 0xe444094943831a 0x16e3cf805a9027 0x14fa4a2c46b0355)) (q (w 0xab412349199232 0x15641b8825f0956 0x2464255c4bf0aae 0x143c27b84f5016a) (w 0x134412349198792 0xf2448c817f08b2 0x13dc27a80b50956 0x12ae28785410a1e))) (q (q (w 0xdce25383730959 0x181a268c3dd09e9 0x135248cc6850eae 0x1ec0a149478736) (w 0x181c4a5c0d11293 0x20c4356494d8d0a 0x250e4a18684929f 0x221a4a8c21705fd)) (q (w 0x254e34286070f1a 0x824aac4bd094d 0x32c4a449579292 0xe2a4adc02112b3) (w 0x13442a0495d872e 0x129c49f82b689a3 0x1c2cd493f86e6 0x18fa4afc6f30016))))) (q (q (q (q (w 0x258634f800b000e 0x1c0b0815f0411 0x13c3db49638016 0x2582027c20b0412) (w 0x247402747b7801a 0x258e006896292c3 0x72c4b0c961056d 0x15641eb852292cb)) (q (w 0x3432149678aba 0x190e35980070016 0xad24b4c399087d 0x9224b5c2b903d6) (w 0x1304253496d8a1e 0xada4b8c1cd12df 0x18ca4b9c1cb0faa 0x17d24bac41d083e))) (q (q (w 0x18124bbc63107ee 0x18724bcc6d907ee 0x136a4bdc69b083e 0x684142497d8972) (w 0x26061cc844092ff 0x25d431184290db5 0x17cc27f85ee9307 0x261e2878558930b)) (q (w 0x22c048837b00d1 0x1cc611d873086f7 0x19724c4c1d71229 0xd3c1a8465d89fa) (w 0x1e864c187a086a3 0x24324c1c1d71239 0x1fc103498b832e 0xd3426b83a2840f)))) (q (q (q (w 0xa410644d786f2 0x24a6494898d8046 0x10ca4c7c28304fe 0x26461eb88a906ee) (w 0x21aa4c9c1cd12a9 0x265629f8541069e 0xf4c18d886b0a85 0xea2435c9950a4a)) (q (w 0xe921d3c3a70632 0x15415a43a9863a 0x265e1318267102e 0x3e24ccc4ef0895) (w 0xb541814035806a 0x12e444c87ce9337 0x15644c8855c9133 0x267624284da9323))) (q (q (w 0x15624cfc3e30505 0xe8419149a18972 0x2696175855a9347 0x269e25d84870645) (w 0x92a4d4c10b0829 0x26ae13184f1016a 0xc0a4d6c26304fd 0x14410449af85ce)) (q (w 0x9fc056824a9363 0x7643a949b38506 0x26c64d8820c8ea7 0x150c29f83d300b5) (w 0x26d60de820c80b7 0x15aa4dbc04d00d1 0xc8a4dcc02f00e6 0xb0417f45218a42)))))) (q (q (q (q (q (w 0x16ce00685b29377 0x269a4bfc0e512fd 0x1e3c43849a788b2 0x169e18785a690e3) (w 0x26523f7c4530fdd 0xfec46649958f36 0x61e0ab8186919b 0x249223dc44f08f5)) (q (w 0x24497492582fa 0x22260a58888925f 0x13da3dbc69f0f6d 0x19924dec5d10a4e) (w 0x11ac48b46659046 0xb8c18149bf8056 0x270e1cc85f29383 0x8324e2c3990bad))) (q (q (w 0x272603589c78306 0x220a4e5c36f06c1 0x273e18f89cd88b2 0x140d549d188aa) (w 0x116426d49d38496 0x20410649d588ae 0x8c14149d79362 0xa0c0d1899493b3)) (q (w 0x11c42e1849c93b7 0x129402c81dc893b 0xe6c2f34059894e 0x129c1b984cc8737) (w 0x24ce006893293bb 0x1c005800d001d 0x25824efc6f7001f 0x2ac08f49e183ae)))) (q (q (q (w 0x27961a9803a93c7 0x279e16882cf12c5 0xad2492c4bd1249 0x38414049e98156) (w 0x27b625084da93d7 0xaca4f7c4c70ab9 0x340b249f183de 0x27ce22a80070016)) (q (w 0x57a4fac2330b65 0x15dc2c849f7801a 0xadc02b811e8aef 0x11e429a4591923a) (w 0x27ee067856a93f3 0x47a4fec44b094d 0xb6c43f49ff8ef2 0xadc16d89f49403))) (q (q (w 0x9041594a038572 0x281e05582b8940b 0x90445180290501 0x282e4fa82809413) (w 0x1502506c0290336 0x944ec4a0f87a2 0xd341a5854293b3 0x90411985249423)) (q (w 0x284e11f82b28a4b 0xa0250ac4af09b9 0x6744fa4a1781c6 0x153250cc2810506) (w 0x150a32ec4130cba 0x286e24988dd91ba 0x237246dc8db0a85 0x8ac13b48dd891a))))) (q (q (q (q (w 0x287e16c82b4943b 0x182c005800d0bf1 0x156a305c60b000e 0x65414148039006) (w 0x3400381609443 0x28960cb82089447 0x136c26f84c50749 0x28a6249897c944f)) (q (w 0x188a515c99109b9 0x5043a38a2d820e 0x22be24288ae945f 0x2c00381610f85) (w 0x14a449c89f3001a 0x28a418182e305ce 0x28ce287853e9463 0xaca516c1151459))) (q (q (w 0xb542ac4a3585aa 0x28e60d689b0946f 0x184451dc3f70879 0x1c3254a3d8dca) (w 0x1872325c00b001a 0x3443064a3f8212 0x1b7c3254a41831a 0x257e006895e8c97)) (q (w 0x1bc521c18d0401 0x1c02522c5df0d42 0xbfa380c691031a 0x1ec1c74a47842a) (w 0x118c27e87889493 0x25ba3c4c5350e9a 0x1ec100496f83a2 0x293614682fc9497)))) (q (q (q (w 0xa941538045038d 0x293e1bf84cc838f 0x294606d80df02c1 0x1892529c9590501) (w 0x1d1c34d4a55900a 0x10f427e884494af 0x41c15348458a9a 0x116c22b853c94b3)) (q (w 0x1f8c38a86b68a7b 0x1f8e00482468e2b 0x174a52dc24109f1 0x16dc21f45d3858e) (w 0x297633d85cc8b6f 0x108e2128423005d 0x166252fc3f31071 0x138c4d94a618a0e))) (q (q (w 0x8e611c82b494c7 0x10ea0c8c0190321 0x1ec0ff452b8a56 0x299e2e1832294cb) (w 0x1e4225bc36b096d 0x222c4ae479180fa 0x227c21e4a699052 0x297c2b68423113f)) (q (w 0xbf2535c8fd05fa 0x454154489f913e 0x29be088855e94db 0x4fa538c4850a7d) (w 0xa9a539c2a704da 0x1ac4784a75822a 0x1ac1064a778552 0x29ee170880e94f3))))))))) (q (q (q (q (q (q (q (q (w 0x157a53ec1490611 0xb1452c4a7f81aa 0x2a0612f830294b3 0x131c2ae83b31151) (w 0x2a1625c83b29507 0x1ac3a34a879152 0x226620b88989513 0x156a545c025122d)) (q (w 0x41c40c4a8d8a1e 0x2a461748302951f 0x50a549c41f087d 0x4442af807701aa) (w 0xbfc53988ff021a 0xa1c17e4a7385fa 0xe7c4414a7394e6 0x1e7c1be8322952b))) (q (q (w 0x9bc0a14a9789ba 0xa440c282749533 0x80c09e827a9537 0x80c1388144953b) (w 0x29be0868a6e84e3 0x34c53f4a9f8ace 0x2a861f9843a94ff 0x12aa551c41d0a99)) (q (w 0x13141914aa58892 0x2aa653f8566954f 0x1372555c0b5048d 0x14545334aad8972) (w 0xf4454b4a678892 0x2aa60e28aa8952f 0x48c20e81150cb9 0x16bc1fc4aaf822a)))) (q (q (q (w 0x132445a45798af2 0x268a264c4dd09be 0x132626485af873e 0x24c413f89b11251) (w 0x98c43548b58346 0x26c44c74929932a 0x5dc1778990931f 0x2ac6065813e9347)) (q (w 0x2ad60838ab38502 0x28cc546834f1151 0xd3c2a04ab78afa 0xd3e460851d0932) (w 0x802460c2bb05fd 0x1d160a180cb0e8a 0x1f6a050c4490141 0x12fc53347db8742))) (q (q (w 0x14e41e2850a94cf 0xe8426f450b8a6a 0x7ac3c04487890e 0x1f6e3ed88aa9573) (w 0x101e24584070a85 0x5040a1801914dd 0x1182245c07b0406 0x1ec3a34327864e)) (q (w 0x16e02d84da9157 0x2aee31784ff0c65 0x1af255ec28f05f9 0x1714118494f929e) (w 0x1c3c20e86d88463 0x2afe00f80fc8b8b 0x7fa560c2150f81 0x5023dcc2ff0f72))))) (q (q (q (q (w 0x60c0fd4ac38206 0x32c15b82830386 0x5040a182bb0206 0x2b1610a81fb85fe) (w 0x21d2563c1a1131d 0x32c0a1487583aa 0x85403781fa9593 0x2b3656482829597)) (q (w 0xbd2567c1ed0271 0x2b4615a82b903d6 0x1c1a569c06b0f95 0x15cc08c4ad590aa) (w 0x1e8421e41198aca 0x15ce08188228acb 0xada56bc569120d 0x201256cc1f303de))) (q (q (w 0x1ba435786250ede 0x172c249868c95b7 0x2b761cc85dc8b97 0x7e456fc20d0041) (w 0x8c20fcc06b0306 0x137a04fc15b013e 0x2b3c15b4ae18926 0xb362bb82cc959f)) (q (w 0x12a22bbc44906e5 0x13bc2564ae38986 0x16e249805a95cb 0x129a573c2870acd) (w 0x1e408c4ae983e6 0x75c1034aeb80ea 0x2bb641a85e6840f 0xc0a4c7c195131d)))) (q (q (q (w 0x2b7421f4aef8576 0xe641cb85ec95e3 0x2bd64b485f295e7 0xa0a4cbc9970015) (w 0x125c1914af7837a 0x2be60e5820a892f 0x23ae2b088eb0bf9 0x15862b087e50c01)) (q (w 0x25523f2c6450231 0x6543bd495583a2 0x288e0058a2295f7 0x4b44618a8d0491) (w 0x19a461c2df0236 0x2405d8139097e 0x2a342ae824903de 0x1e2c05680fc80cf))) (q (q (w 0x15042be851b0492 0x232c2d988cb0066 0xcc07e4afd8a7a 0x34005811e95ff) (w 0xc8c262855c9603 0x150c28d84911152 0xb643254b038a82 0x29fc3b84b0585ba)) (q (w 0x247c1df836500e6 0x10f419e8413082a 0x42420f813f087e 0xd9403b89b8960f) (w 0x105448f83af077e 0x10fc21e833d0826 0x15c203bc109083e 0x17b24dcc0d70ac6)))))) (q (q (q (q (q (w 0xb744f84b098972 0x51c56585e693e3 0x19c15a4acb8042 0x5ec0f788c480cf) (w 0x257e379895e918b 0x2c2e4f98a23094d 0x17724f7c2dd13dd 0x137a586c5f1051e)) (q (w 0x85c4284b0f892a 0x2c460af827e90a3 0x1da2589c0070016 0x1da618f83210866) (w 0x922529c24114a5 0xacc48e859115ca 0x15ce2b980208493 0x24762f9841d0bc9))) (q (q (w 0x22860a985731141 0x18b4572c07b123d 0x2c5e42a8b158daa 0x187a58cc3d90f15) (w 0x1ab403d8b1b923e 0x13744cc8a94963b 0x1d740108b17090a 0x2a560a384030a82)) (q (w 0x2c7e3668ae50c49 0x51c01087a1152a 0x22840a38ad115b2 0x10fa2b9c17b0ae6) (w 0x40c56748a195e6 0xb2c3844a958282 0x2c1c33f4b218c5a 0x190435586ad0c3e)))) (q (q (q (w 0x21ec5904b238d62 0x2c9617e873f087e 0x2c9e31681090da9 0x1b5252aca550d5d) (w 0x2bcc3848b2990a6 0xe4440384dc9657 0x2cb627e8807887e 0x19823f9c2d70fe5)) (q (w 0x21545958493165a 0x16cc51182b89657 0x40c3f98b2a965b 0x1fce010807b0282) (w 0x2b0c15b82bb148d 0x1fcc48e821511d2 0x1d74201854100f6 0x10744b447f38042))) (q (q (w 0x1af435685e11657 0x1fce2b987f3165f 0x8543d38a990401 0x1abc34285e71533) (w 0x8403d87f31663 0x2cc41747f382a6 0x2ce08f800501b6 0x2cc33685b315a1)) (q (w 0x124c2488485132e 0x14f43ae8541162e 0x51c58f87a10806 0x2ce01085730fe6) (w 0xb1c2b9c599120d 0x20c417e87c107de 0x17a42f885e5051e 0xe541c985e30bb2))))) (q (q (q (q (w 0x1a0a336c43f0732 0x19b633685dd1656 0x1c3c3498ac10be5 0x1f04341466d8cda) (w 0x1fce10a841d0db2 0x1fcc38787c10d25 0x2cbc336891d042a 0x2a62336c07b1662)) (q (w 0xa3c40247f380f6 0x18c24cbc6d90c46 0x1b2437a865b160e 0x189c30b85729583) (w 0xfbc1f983930c42 0x20c442982cb058e 0x265c56087c1113e 0x265e165889e8ae7))) (q (q (w 0x15ce2b9861b0d22 0x15cc36d891f0c65 0x2b6c3d08b2300f6 0x84059866d028e) (w 0x63440685ea8167 0x40c15b81c30406 0x2a6421f83910282 0xb322b9c0211142)) (q (w 0x15cc578466d83c6 0x17822b9c02100f6 0x15ce2b98ac192d2 0x19e16f8067056d) (w 0x288c25f84970eb9 0x19c46189f10566 0x105c2ad855d0a36 0x14f40a982df0ae6)))) (q (q (q (w 0x19e05984031196 0x16cc244805f144d 0x60c0c685eb1506 0xad412682510e9a) (w 0x8441098103059a 0xa3c18082fd0282 0x2a642ec85e90be2 0x49c2a2829f15e2)) (q (w 0x228456082df0ee6 0x17e010807b0042 0x2c2224bc6cf0855 0x2a642f8828f0e7e) (w 0x19b22b9c4170aba 0xbfc0ff829b052e 0x177434882150f4e 0x15142b986870c72))) (q (q (w 0x19b6207838a8ae7 0x1ab42f083990282 0x49c16f805f0ae6 0x8414f815300f6) (w 0x179a02fc0b300ce 0x1a1435780210fe6 0x4a40a0405f80be 0x1ec17f885500cf)) (q (w 0x9242ac4129842e 0x2bfa124c4c103a2 0x47c51180db014a 0x2bf43bc82b3056a) (w 0x10ca052c4031196 0x2922b9c4dd073e 0x100c46587690492 0x1bb403b8704814b))))))) (q (q (q (q (q (q (w 0x18b436286d50ca6 0x288c58082b88493 0x1ab403b86b88f4f 0x1ac432086ab0c3e) (w 0x1d74249824912a2 0xb7457e857d0f4e 0x1da446580a50576 0x502124c1470806)) (q (w 0x92458f47f38f1a 0x4a43184249828e 0x186a094c73f051e 0x4a4461c683123e) (w 0xf5c2b9412980f6 0x15ce31b84c713de 0x15742ac839f0f91 0x1b6231bc4b9155a))) (q (q (w 0x55c10147c9923e 0x18dc58a415982b2 0x8458e80210252 0x1f263e486308253) (w 0x2af44614a2780f6 0xaec58e807b144e 0x2c7c094c0210252 0x2cc02f81470492)) (q (w 0x2afc0d5405f8042 0x6f420188cd0182 0x2ce3ae80e10506 0x100c0a985410a4a) (w 0x1262124c05f13d6 0xfac3a7846b1606 0x6f405982df0776 0x1d740a982410506)))) (q (q (q (w 0x9244f5840301c2 0x92602f879b0f3a 0x1d3e23583bb07d5 0x3f401881ab119a) (w 0x150414181bd1632 0x100c070875d0482 0x1e74124814713d6 0x2484141424980be)) (q (w 0x248603d81fa9187 0x19e17f807b00cd 0x80a55fcac50be1 0x1fa4560c1c30306) (w 0x26144034ad1940a 0x17cc44f82bb15a2 0x38449087e1042a 0x2472403c02100f6))) (q (q (w 0x8403d8807158a 0x201e010807b157e 0x1ec4038ac50bcd 0x38456848078042) (w 0xa5c2818534930b 0xbc26f856d08ee 0xfbc1f983910726 0x17a42f7843d087e)) (q (w 0x85410985e30bb2 0x261445081fb0422 0xcca0fdc02100f6 0xc6c060802b1126) (w 0x111c3e9852307d6 0x3844f582830466 0x26140fd84170ab6 0x2b2c01082df00f6))))) (q (q (q (q (w 0x92402f8807157e 0x7ee010807b02a6 0xfaa291c8530d59 0x156c14084470cc6) (w 0x10fc220841707da 0xe6429186bd0ec2 0x1ec0fd86af0bc2 0x924010829f02a6)) (q (w 0x27aa0fdc05f01c2 0x265c36d44478482 0xa6c2e945e38c46 0xe4c257802f164a) (w 0x214c2a483ef07e6 0x189c30b8abb1062 0x198e44f82cb0c42 0x197c31980770e19))) (q (q (w 0x178c33186cb0df2 0x1894165867280ef 0x111c03b86e50dd2 0x1de3d0807b0f92) (w 0x25f22f1ca270041 0xa044fa8283037a 0x85c36a863705ba 0x80a31bc7691242)) (q (w 0xadc2b581c30032 0xbc08180990226 0xfbc1f983930282 0x185c21e843f0286) (w 0x247c03d86210c4e 0x210426f466380f6 0xa0c0de891f0c5a 0xb744a8828113ea)))) (q (q (q (w 0x1da431b86630576 0xf3c1f5463780f6 0xe8407e83230666 0x28640de84df0e5a) (w 0x27d401988270506 0x1b544f7885b0502 0x105c3118067042e 0x3843b484470c6e)) (q (w 0x15ac00d838e80cf 0x264089840f005e 0x185c0a1814114be 0x106c20c86210c4e) (w 0x38431b8067083e 0x178c3f9806780f6 0xa0a223c02100f6 0x111c03b45e38f26))) (q (q (w 0x51c02f82490042 0x7ec0a38b1d03f6 0x41c0a0405f8042 0x50c06588c283f7) (w 0x18de1118ab48493 0x23fa331c07b0491 0x7fa3c9c14114de 0x14ca3e4c1410546)) (q (w 0x179a299c453089e 0xecc49347f39032 0xece25c84a9155a 0x2a6433e80e11185) (w 0x201e03d85df042a 0x210610a889d0db5 0x216e54c88ab0d05 0x216c449c8ab0bc9)))))) (q (q (q (q (q (w 0xac4a2485b80f6 0xa0c4d581bd07d6 0x3844f5875d0a82 0x216e010840310b6) (w 0xa0a24bc3ef092d 0xdb424b48c38306 0x21452f843f0882 0x21042a286bf0732)) (q (w 0x224c45582150db2 0x8403d880710b6 0x2160a9812700be 0x1a6c1b6c8ab0d99) (w 0x17c0108085092f 0x1a64572861c810b 0x210603d8a2e900f 0x17c010885b900e))) (q (q (w 0x27aa042c085028e 0x1d1c35648938246 0x214490c69500f6 0xada02fc05f0042) (w 0x21608182831582 0x15242a683691121 0xacc4f88a229123 0x249c46285b2924f)) (q (w 0x74446348c58ee6 0x231655288c51616 0x1052493c4b90fb5 0x261620d843f06ca) (w 0x241c4cbc9010281 0x107444f87c1058e 0x73e0e782b693df 0x47e0018005023d)))) (q (q (q (w 0x3fc07b83d50f15 0x1e9e2d987a687ab 0x209c4ec84b1000d 0x73a258c8d10062) (w 0x12c40b881cf85b6 0x1e7446886f713be 0x12c40e78764904f 0x1e7446886fb0cc2)) (q (w 0xb6416e8b2c839f 0x1d9613185b28963 0x30c141801f07a9 0x22bc2c940dd81ba) (w 0x1c00689f30016 0x22a4202803487ab 0x5f405d8137085e 0x24a01ac06105da))) (q (q (w 0x2c43a1409381ea 0x10bc265855c81eb 0x6f44d9440585da 0x2c4a265c5430afa) (w 0x58c58845938b66 0x50408187b88e87 0x84457c07b0f73 0x289e249875c93bf)) (q (w 0xe2c0c683370655 0x70c0238203071e 0x174c15b87e50b46 0x1b3c14f82bb0596) (w 0xb2e08186bf0c8a 0x10a454e80450fc9 0xbf4422826d04de 0x34c06a81410596))))) (q (q (q (q (w 0x1afc03d829f0286 0x1b4c464838a84db 0x80c3f2818d008e 0xadc05281c3024e) (w 0x40c34186bf053e 0x29451384b0814b 0x35436d81410206 0x17940a1826d01a6)) (q (w 0x100c29e86830daa 0x2b5a052c02100f6 0x9b610b86ed0d8a 0x9be37586c315ad) (w 0x9bc2298719030d 0x203425784770a92 0x6413684dd09be 0xadc0e1820302ae))) (q (q (w 0x5040818113021e 0x21141c882bb058e 0x1074108814310a6 0xd44b6418780f6) (w 0x232c4278a230eb2 0x1c5438486fd164e 0x232c1ea40358a7a 0x137c56c84930e06)) (q (w 0x10fa136c53d09ba 0x9b401a426f8cda 0x1a044dc40358206 0x55c00c8035031a) (w 0xadc15a81c30406 0x40c065840301d2 0x18cc16d8660806b 0x3fc13381bf0962)))) (q (q (q (w 0xe4401a875d0a82 0x40c089810f04de 0x50c0658141123e 0x85c03d84030a7a) (w 0x85c05281870042 0x17c4ef8213042a 0x1d3c0d540358042 0x6f400f824107b2)) (q (w 0x1d742a080ff01f6 0x38414182810f3a 0xd602f8403006a 0x2964a480d5132d) (w 0x1b241638187920e 0x6ae03d865b0dea 0x6ac17e8287030d 0x1ec32d86f50d92))) (q (q (w 0x6ae24484de830f 0x9bc13a83910e02 0x944348807b0282 0x934143800f05fa) (w 0xb7c54180a5120e 0x85438785f10252 0x22bc10b8707030e 0x196c37a86f70d92)) (q (w 0x1a44010807b0db2 0x178c413400f806a 0x9bc08186310722 0x38436c8141123e) (w 0x2afc45782170e0e 0x8402f800f00f6 0x2a0c2b9400f806a 0x63449386d2806b)))))))) (q (q (q (q (q (q (q (w 0x1b6c0e181290406 0x50408182cb056e 0x252415d80d301aa 0x1b44010807b05fa) (w 0x2a9c3ed41878d06 0x61c2f2426d890e 0x84c10b86d5042a 0x84341828f0f82)) (q (w 0x27ba0c3c00f0a52 0x1ffc16687fd061e 0x14d41f7845304ba 0x29fa165c07b0a72) (w 0x120c26f85bb0d8a 0x5640c682cb08ee 0xadc1c881c30406 0x297c081811304de))) (q (q (w 0x34c06a891f0282 0xaec03d829f1292 0xb2e409853482b3 0x84410982f902b1) (w 0x840c389df042e 0x70c1014159801e 0x40c4808019056e 0xcde48381410286)) (q (w 0xf6615d807b058e 0xb2e0a082cb04dd 0x49c166848384ba 0xa7c1ec86930252) (w 0x84c108807b0a52 0x1a0431c868705f2 0x5642ee82170d1a 0x3c0c389df042a)))) (q (q (q (w 0x1eec19541598042 0x15ac2c285a30392 0xc2c08781131202 0x35e2b880d687b3) (w 0xcda258c41d113d 0xb7c17e807b052e 0x14a425886930252 0xbfc10a85dd0d0e)) (q (w 0x56455e86390d02 0x4a6010800f030e 0x5660e188c30405 0x1ec042c0850281) (w 0x8407082bb030f 0x2160708084866f 0x29ac36d82df088d 0x291c10882130bca))) (q (q (w 0x191436785290f72 0x1ec19b80850d7e 0x21600781290042 0x61e01080e1030d) (w 0x1c242f985e3039d 0x175a03bc0e100ee 0xe4403b82df00ce 0x247c0a0826f0206)) (q (w 0x254403d8529148e 0x4a419b81870962 0x214007805f0042 0x1f2406a8792801f) (w 0x19e15e807b1292 0x191436786990042 0x1a640108a730d7e 0x1a0c35f86450d9e))))) (q (q (q (q (w 0x7c4a283ea80ef 0xa0c07f89ab037a 0x2163ae89eb0a82 0x1b64201807701c2) (w 0xb2425a854880ef 0x4a455686a88253 0x16fc20c843d078a 0xe5453f86a30ee2)) (q (w 0x44c1c883970726 0x18f434b869d0cfa 0x2524455814104de 0x17c007807700f6) (w 0x29fc47f41298042 0x1a7433e8113050e 0x22ac0a0863d0d2e 0x1ec4a482ff05fa))) (q (q (w 0x3c03b8129030f 0x261a094c02100be 0x2120e7c4c105da 0x27aa042c0e10806) (w 0x22ac35342ed846e 0x17c03b8129010a 0xbf203bc00f0042 0x1afc341828f00ce)) (q (w 0x19e34c86cf0c8a 0x85c48384830d45 0x19f414787c1014a 0x1ec31e86970d3a) (w 0x19c0c380671156 0xa8c24540678042 0x1ec3e488ff0282 0x1afc32286cf057a)))) (q (q (q (w 0xe341b2835c814b 0x29bc088801b071e 0xa5c47f81410b4a 0x1ec17e894905fe) (w 0x1b3c32286bf014a 0xe4c530401b8d32 0x9bc52f8907059a 0x18f433282cb04ba)) (q (w 0x84403d869d0d2e 0x85c35182f90426 0x72410140a58042 0x49c05286628253) (w 0x84033801b100e 0x3c03b801b1156 0x160c09440a58042 0x44c14188ff0306))) (q (q (w 0x18f417e8665052e 0x84108807b0d3a 0x19c00d80e105fe 0x45444941878042) (w 0x8400d80a5030e 0x3e007807700ce 0x58200dc2170f81 0x19e15987790186)) (q (w 0x1de0bb823310b1 0x24040b6828711f5 0x1ec4a480d50282 0x61e1cf872c814b) (w 0x277c10882130149 0x1b0432486dd0dd2 0x3c34280210d9a 0x726457869a814b)))))) (q (q (q (q (q (w 0x3e437080c104d9 0x192c1018033031a 0x241c01a81c3049a 0x40c4808763056e) (w 0x35448f81410c4a 0x192436e89490196 0x1ec36686df0d82 0x85c37185450d36)) (q (w 0x1e1439682150bce 0x85c10a86e30bce 0x17c34280a50392 0x3c34d80210dbe) (w 0x3063318020814b 0x2cc2a0852513d5 0x30405240b38806 0xa0c06e85888183))) (q (q (w 0x376070875d0166 0x24042c180190251 0x23f4089890711fe 0x192436e89490282) (w 0x84403d86cd0d82 0x178a094c6e70dd2 0x61e070866f030e 0x85c37180dd0251)) (q (w 0x29402f80210182 0xd206ec00f0d36 0x61c50580dd160a 0x85c10a86e30bce) (w 0x17c05280e10182 0x3c34d86df0042 0x13041b084a8806b 0xaca052c40503a2)))) (q (q (q (w 0xdb401a40c18942 0x259a007c021001e 0xe5455040359276 0x10541d6841281bb) (w 0x3ec58c89ea8253 0x38420180b30a82 0x61e25d88688167 0x2ab425c834d1321)) (q (w 0x1042b441c992fa 0x9b63cd805a8083 0x2c003800d0b39 0x1bb436287668547) (w 0x7c409942cb8ca6 0x7ac02c41f185e2 0x2aac27b4059894e 0xdc42ae433789ea))) (q (q (w 0xaec456435d894a 0x284439a89910952 0xd9646b851b0a86 0xd76441805906b9) (w 0x156c1b6c7610c3d 0xe7e2a28417083e 0x1364242822b06c9 0xb7446243658972)) (q (w 0x1ada1d6c45d07aa 0x1f0c1ab83d592ba 0x100c3c14447895a 0x120c4be87868907) (w 0x110c225846308ee 0xf62241c6b5088e 0xe3c40883950652 0xca620e88210716))))) (q (q (q (q (w 0xe0c21d852b1079 0x118c23384e30676 0x12a4221844b095e 0xca41ab8359095a) (w 0x78424186bd083a 0x1ab452182030386 0x1aac32086b100f6 0x19fc35a818d0d5e)) (q (w 0x242194c00f0cce 0x24d423a8941003e 0xc941c883990bc2 0x20a21c1c38f0716) (w 0x1adc21dc3831116 0x100c2a188b908ee 0x1ec19486af00be 0x1a52245c00f0cce))) (q (q (w 0x19fc35983ad06ca 0x13f4491869486cb 0xd5c254875903a2 0x13041b286b712ba) (w 0x19fc35788cb0c86 0x4541ec4365909e 0x70c101818b0252 0xce425784b30952)) (q (w 0x2174414838d06ae 0x121435b839712ba 0x1af420e875d08ee 0x1904358840306ca) (w 0x110c333807b0d5e 0xca424584490d72 0x3c356800f0cfe 0xd9620e86ac8317)))) (q (q (q (w 0x9340b681e50a9e 0x1af41de86430b32 0xe5425c89a70912 0x10ec1c686b70726) (w 0x11c423a8477064a 0x7fc1018183030a 0x12940e184af03de 0x1ac41c18357095a)) (q (w 0x19fc33386ab0c82 0x13f415d8558830b 0x8ac08a84e70fb2 0x70c13884e68707) (w 0x287c15984fd0206 0xd616c80350ab2 0x259c3b08b070c3d 0x1ac41c18695006a))) (q (q (w 0x1ae435786ab0c82 0xd635684b90a8a 0xaac0a285031551 0x8ac08a8a9b09ce) (w 0xcec404839e84e3 0x168c19583f301ba 0x255c06980d50ad6 0x1904358835b04e2)) (q (w 0x199c03d86af0d56 0xe5c4ae838d0d5a 0x117435780350d6e 0x1ae435d866700f6) (w 0x51406a8128806b 0x37415d82b50206 0x1ab427f841d1546 0x139c111822b0d2a))))))) (q (q (q (q (q (q (w 0x1ae401a86bd09fe 0x1ac40c284430892 0x1ec33f86af0c82 0xdca01ac6bb0cce) (w 0x62c01a4185908e 0xd6194800f00be 0x1e740df896f0b25 0x1d7407f80770166)) (q (w 0x17c20180e1010a 0x112c00780350d66 0x62e27f882a80ef 0x111c25386bd095e) (w 0x1ec356815904e3 0x112c03b86bb01c2 0x199c01a86af0d72 0x15f40594077801e))) (q (q (w 0xd402f8403010a 0x12bc283854882b3 0xd6404e84a90b4e 0x208406e841306ae) (w 0x51424186bd083a 0x1a5410181150386 0x27ac14182410306 0x1ab407084e30d62)) (q (w 0x56435d807b0cce 0xd433386af00ee 0x10140634077801e 0x232c07d8a190f3a) (w 0x100c07080850646 0x187a06ec407119a 0x3740594145883e 0x17c00786b3010a)))) (q (q (q (w 0x12a202fc03500ee 0x100425f889b0fce 0xfac35e872d07fa 0x13ac27383ab09fe) (w 0x70c138844308da 0xa0c11181830406 0x1aec07086b313d6 0x1a52042c6b90d5a)) (q (w 0x1ec04240b38e8e 0x1dc01a86670d5e 0xd7202fc00f00be 0x284321896f0982) (w 0xd5c41040858892 0x70c15540a191de 0x1a5411181150142 0x21435e84370502))) (q (q (w 0x17c07086ad022e 0x3c03b80350d5e 0xd64208698801f 0x1a8435189f90d4d) (w 0xb9c17189f280bf 0xf9c1ee80fa80ef 0x28648f8034810b 0x153a06ec7470d51)) (q (w 0x342c94117942a 0x9c60a6830882b3 0xca60a48a8f0c49 0x3a195c45900b1) (w 0x29b401a433b8612 0xd6448f861c86b3 0x70c15d803500f6 0xd6601083b30606))))) (q (q (q (q (w 0x1ec21f80a11389 0x5341ac80210f42 0x286007833b0292 0x25ea1acc219128d) (w 0x52421f8035145e 0x284579802100f6 0xd6007833b029a 0xd434d83290bcd)) (q (w 0xd6007833b029a 0x2bcc050c07b0715 0x273c3d343298042 0x247c2f2433b93e6) (w 0xd7621f89c50732 0x27cc48a89cf1445 0x1ec41d835c8707 0x1e3440c435d84e2))) (q (q (w 0x1e841ae839f8bce 0xb5401082711076 0x3c1818035001e 0xa0c0c18a4a801f) (w 0x179c43786cc806b 0x1ec566435d8d36 0xece4ff82b4875b 0x1a8c1ecc63714b1)) (q (w 0x1b6a203c7090c5a 0xf6634c862307b2 0x191a21dc713109d 0x36006800b000e) (w 0x216a151c6ef0545 0x32223c30305aa 0xfdc353400d8da2 0x17c41fb85d488bb)))) (q (q (q (w 0x11b621e843f0732 0x1ab2223ca91088d 0x50408188d10166 0x1a543b087388167) (w 0x1ab40c187470406 0x50406581030506 0x111c03d85450286 0x187c48f86ac8907)) (q (w 0x111e223807b0906 0x120e47781ef0bb5 0x122e30a83f70e1d 0x153a22ec45d0bfd) (w 0x114c1e281c5111e 0xaa419e8397061a 0x10fc4d489851546 0x122c22e8115058a))) (q (q (w 0x1e840fb800f12ee 0x10744e141c58aca 0x11b21e2c441087a 0x12c61e2848b083a) (w 0x1102259c1f7001e 0x215437744b595e6 0xa041f1854089b3 0xf62275c25f04ce)) (q (w 0x101a1ecc30305ca 0x10fc1c884dd10aa 0xb940f983d912ea 0xc0c3cd84eb02b2) (w 0x3c4bc856487b3 0xb840e2c1c503ee 0x27cc19544078606 0x712195c1f702b2)))))) (q (q (q (q (q (w 0xf64203832b05ca 0x10a451d41c58606 0x198430586291272 0xb3c16982d102b2) (w 0xc0c0fb800f038a 0x12d41c88ae0838b 0xcae0e285970882 0x124c2f283590da9)) (q (w 0xcac1f6854308ee 0x2bda195c1c50b2e 0xd662a0853f07c6 0x24741ecc86f0d51) (w 0x124c579843f083a 0xcac1e283ed0a86 0xc0c16981c50b2e 0x137c0de83ac8657))) (q (q (w 0x11041c881c5075b 0x7dc007832b12f2 0xcac4bc8597096a 0xcac25981f7001e) (w 0x215436a432b8b2e 0x5e43d0805b078b 0x24fa02dc1c50656 0x9fc15682af1332)) (q (w 0x213c2a18ae1037a 0x10f421f83ed0722 0xc0c0ba817705e6 0x16c1ac832b12ea) (w 0xcac2b2405b838a 0x25e45728976838b 0x16c0fb800f038a 0xe5c391405b8656)))) (q (q (q (w 0x1ada0e2c43d087e 0x10fc42a83910a1a 0x1ec0598b1a8657 0x2ce223805b0d5a) (w 0xcac1acc3650d79 0x111c02d80b30c86 0xcae42a86b68167 0xfdc35d85430926)) (q (w 0x1ab420e894f07da 0x111c02d86010d7a 0x16e05981f7001e 0x107440840b385ee) (w 0x101e3d081c486cb 0x12c448e89791301 0x37436d444788da 0x1aa408a86da88db))) (q (q (w 0x12ce1bb84308963 0x12d607180e502c9 0x1cc10180450281 0x13ae0bb8a1a80e7) (w 0x141e005800713ed 0x143c2be83df09e9 0x149623c85388a37 0x1a62295c97b0d31)) (q (w 0x15c630e853d8212 0x26ca06cc0d90ff1 0x188a2b9c85913a6 0x1d0a2c1c81b0e4a) (w 0x6fc4f2458983b6 0x168e0fa8a4e8b27 0x10ea2d2c1f70e29 0x2b44f4443b891a))))) (q (q (q (w 0x169e0bb88dc891b 0x1e52052ca010149 0x114425b45bb93aa 0x16fe22d8a66896f) (w 0x1322114c15b0451 0x1e6c435417d82fa 0x175e3cd89288993 0x132a240c5330901)) (q (w 0x275454b44cb82ee 0x178e1cc838a8bb7 0x288a1d4c31b0751 0x1e84339463783de) (w 0x190e37386e50dd2 0x1b4a037c06f123d 0x58a315c62b0216 0x68c24e4663847e))) (q (q (w 0x6000858c8ccb 0x82a2c6c9770c49 0xb94181466d839a 0x187403785de85cb) (w 0x26bc2d9406f8d32 0x1ace11f8a168cdf 0x2772380c243142d 0x1740a8470382c2)) (q (w 0xe32389c091011a 0x23a415c471580f6 0xad411f81608e33 0x51c07b4723856e) (w 0x297428547398176 0x1d3e1da84f88a17 0xa2c1450d59 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,98967590600794),(7,1425561),(13,544997681681326127),(16,1425454),(23,15052993570294320398402),(26,100615380664367),(27,954875282531164297),(32,122406174399872410482499590),(39,96218677207186),(44,1062973769558474926),(45,100611824025647),(47,74962256289192566078259256),(51,846779546565230738),(55,837755302262030383),(57,3154427915),(59,1139535513248047272),(66,116009215402132),(73,65591900280288358920495244),(79,282270278373146871828672757766),(80,5369315375),(82,139100771688605),(87,14161469587),(89,106115153797167),(96,1067477918874558642),(97,12282380423),(107,14462490561363849658374),(108,100617461899411),(110,1135009369000992782),(121,6107144214),(122,100615717068947),(139,1085481867794939964),(140,1825580289944514897476308764278790),(143,10470252679),(144,12483526811),(145,98410317701146),(148,284756435575738605669514952710),(155,8117414157133615882380),(162,864776896872423488),(172,1026921332435419304),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(182,14905419600110310195234),(183,92918531571846),(184,95117554827398),(185,99515601338502),(190,1121528812594897041),(192,23757373539),(194,8966135546051120488582),(195,16174915729),(197,4612231017211466883163),(199,1139544860371943580),(200,10847144907794660253719),(201,10847144912192706764806),(212,819750800968704134),(213,132506654998697),(214,1035927981128999046),(224,110514274640038),(226,1117024659184558172),(227,10994529716347483832364),(228,139104396017852),(231,1139547611231264925),(238,837765199746654346),(244,1017924578943811722),(248,41875144472763757057525538908229812372),(252,3288653839),(253,3959660558),(259,842269348726972551),(276,2028404386284037923462673126735878),(278,11289668611578937106450),(279,11289920813158069854226),(280,2312358120432819174024336059219974),(284,846779546430816403),(286,1099011913835520147),(291,837769598330101906),(292,100608535552014),(293,1089973376486105234),(297,112434676557185976996888658),(300,68725651284021),(310,16712081577),(311,436899197002932238),(312,12953264273),(337,1080962878159519856),(357,594245071879327059109264850984),(358,2515266397298923014271456770277404),(370,12953428125),(374,133602945179801),(381,562985691509096496),(395,139104530219221),(403,57181517660233),(404,1080959577745006666),(405,1080969470195499072),(411,9003105606937009897652),(413,842272097908883612),(423,9335174029561080225960),(424,119310501879974),(428,1135012665723953216),(430,12483428448),(434,563003285842772027),(438,7084400972808057208860),(441,15168282794),(445,51989713904173907562283144),(449,98967590600842),(461,79172421288017),(463,10470162528),(467,16107839632),(468,14295900304),(470,1085481871687884847),(472,1522266157712302098),(473,846779546229506194),(482,131947905646682),(484,133605831155925),(490,8855301899840320438286),(492,1135009369000992785),(514,139101979648157),(515,9298276037809067458657),(529,123315045737123898500644930),(533,2515266406971510306941989988876316),(538,16913244316),(539,133603213631638),(541,136904701657257),(546,23757471843),(547,1135043455740936289),(549,16242229475),(558,9150422813660022513722),(566,138550948364302),(569,122407429021691294629068866),(573,2454431560583041301546289728946210),(574,6936818042713121456274),(575,136904701657289),(576,2515318406800537372743199611224130),(577,133606166577325),(579,132506654941329),(581,9298275989428407902297),(582,103366643605651),(587,12483035183),(588,1080992019110232232),(589,1117020816129196200),(590,9150666051479267508390),(597,1139547611231699126),(600,138550948364315),(601,138553297895633),(602,124806851911818),(603,37480722217142522764345388),(612,76171514204273412018700455),(613,9335174016363987919017),(614,1135039063399170220),(616,136905574211810),(619,15906709713),(620,131956764057692),(624,106115489833105),(629,1135044011537342633),(643,1026919682631073959),(644,13724918087124272185396),(645,168800160878696225431341351199923669180450),(646,16174940333),(653,1139547611231699095),(656,9335156008563756302517),(657,864759854442086464),(658,544997684231733304),(659,1135043461982617780),(661,102265051127866),(664,4464621021529240969264),(665,8121000024),(670,102258473934875),(687,14351864145614343323654),(688,1116998270905163831),(689,14499438098204019736582),(690,138548934877272),(691,14315123789751604543522),(692,14942159955973048975366),(693,15089733908562725388294),(694,15089887040847405711394),(696,102265050841115),(697,73148498426729119549341864),(698,2271877479334687806636249575604240),(699,133606166601898),(700,297135835857880420980431011864),(701,3187043),(702,139104933011672),(703,3186983),(705,10469466134),(708,842273747109036166),(709,20106885878549323872915251850792763410),(710,1116978479696125980),(712,914334090999971996),(713,128103306305670),(714,2028448957264014187361744988487686),(715,12953297041),(716,14942313105852063088706),(717,1089951383434608754),(718,1080944184179867760),(719,1269782),(720,7584096344),(721,138554573168781),(722,1080969473349263407),(723,1135044011537260713),(724,76171477315283916290687186),(727,1085492868750647441),(728,1094478076094898330),(729,1026919683100868776),(730,132505983910093),(731,20605488386033820290267035970824634434),(733,1117025214578606248),(734,2271889873848535090615370251567138),(735,9335156016812308357286),(736,15089733908562725429258),(737,127008761258150),(738,1135043453593067613),(740,623996742240588306150480822446),(741,75264229273503114548084790),(743,133605831188693),(744,133605831123122),(745,123617277192009961460531234),(747,76171514204273412018692263),(749,132505983983824),(753,53331280142350),(764,684627416971264024),(765,1103484725191131290),(773,810742502202212376),(780,16175169762),(789,1035913683047768091),(794,139104395952316),(795,1067478468093370536),(797,819735405792378934),(799,837749804301860922),(801,9298276038908578627644),(803,80273610948698),(805,98967590600800),(808,1139543211641413819),(810,123616539322239865447612450),(812,16980517090),(814,73448811145479500027363354),(816,1135006073687965820),(817,842273747645841542),(818,74962256293718160435437736),(822,11745468558),(823,9335079428127026733224),(824,106113342308496),(825,563016481593065532),(826,121509726724252),(828,9335147008512400974026),(829,123616834470152191827386402),(857,12550856851),(896,16308953235),(897,76171182090785102176010374),(904,783705507583754289),(905,62871226854311889036468360),(906,5369282607),(907,62128917135430),(908,6899884008966661201934),(909,125359158403281),(910,1117019159009239136),(911,1117019161626460249),(912,69518842983037269615321177),(913,6936818045460759527558),(914,6107389974),(915,136351925075990),(916,103366643826715),(917,133606233923782),(918,125358889861273),(919,544999334170386520),(920,1094478076094881967),(921,74962256293719262832951494),(922,1026940026280878283),(923,102816082608270),(924,5792966772361025167496),(925,100617059246215),(926,133606502359261),(927,62126769504303),(928,1080949679992873053),(929,100615112966278),(930,824256591565283342),(931,6107389966),(932,139101174235293),(933,1094477525801844870),(934,544971292731129894),(935,134156727787698),(936,1085495068981780614),(937,15839125643),(938,132502896615563),(939,3691192334),(941,1121529911972421813),(942,16712007833),(943,1139547611231568050),(944,851266649557827642),(946,1103507265045233832),(947,2028448957264014187371642338213922),(948,16980418716),(949,16712106137),(950,1121529912374952103),(951,1116998272918749241),(952,14315123807345938333762),(953,16980418748),(954,12953542829),(955,846779546229497995),(956,103366643826827),(957,12550791334),(958,129755929600175),(959,1139547611231699122),(960,133606502359210),(964,601675432936124829964601581606),(965,116560246309013),(966,10469769243),(967,16309330130),(968,102816082436235),(971,100617059377294),(972,869297544702107818),(974,102816619372691),(975,16175014089),(976,16912711773),(977,13557538989),(978,1135039063399211180),(980,770203506942501000),(981,1090000866155315312),(982,1139540462862344379),(983,2028404384168011861222355525255174),(984,544998782736703544),(985,109408387129442),(986,1135013221453078684),(987,837768498281513018),(989,463901001343385614),(990,15167873163),(991,15167774859),(992,66524816007216),(993,139104396001450),(994,8929066404872709161106),(995,35738087784477),(997,12550791310),(998,139102985822269),(999,139104597450972),(1000,517967838720778295),(1001,1117027414004408500),(1002,103915594293390),(1003,1139544860908855477),(1004,517946946456313882),(1006,463901551636135983),(1007,1139544860908855483),(1008,1080959577744744497),(1009,837769598330101899),(1011,1026942225639629000),(1012,1094477526070509718),(1013,1094477526070542490),(1014,1139543212178481356),(1015,297140974714950986839901093940),(1016,136905573867689),(1017,9664462874),(1018,139101174210713),(1019,1094498968359362743),(1021,563016481593032760),(1024,134156727935186),(1025,139104597278893),(1026,68723839270941),(1029,109412682498185),(1030,136905372786896),(1031,106115489833113),(1032,50583642390587),(1034,8892267458776856535065),(1035,134702725243050),(1036,213009),(1037,3959660566),(1038,4464621029226963206169),(1039,62871522074282909435568268),(1040,563003285842771994),(1041,385050),(1042,1099011914909311159),(1044,62129655578721),(1046,544997684231815238),(1047,8486475166888049688710),(1048,68725987041368),(1049,16712098005),(1050,180241),(1051,14831853656),(1052,6510280777),(1053,106115422724249),(1054,20771621605574722358532351492748804162),(1055,1171478),(1056,10469466159),(1057,544997684567400545),(1060,136905506963669),(1061,1094477525197996179),(1062,1139547611231781084),(1064,508966138030858287),(1065,68725987041360),(1066,7584096348),(1067,133055471313042),(1068,1035928531555958952),(1069,12483526703),(1070,62128917282904),(1071,1103450635431059547),(1072,1139544311555645621),(1073,1121529909422121111),(1074,14563418204),(1075,14832836705),(1078,1121529911972389045),(1079,6107389969),(1080,9298276039463033012434),(1081,8965964399367460831366),(1082,846779546028187787),(1083,5369315345),(1084,136905506881717),(1085,16175169617),(1086,851278747542053002),(1087,103366643654795),(1088,35737819283481),(1089,15839543500),(1090,118761349242903),(1091,3691200537),(1092,106115422724241),(1094,9298253519815964197066),(1096,2535588436399185723618892452528194),(1098,139104932790485),(1099,16711876725),(1100,139104395632733),(1102,68723839295536),(1103,4612231007314788229180),(1104,131951059804252),(1105,133603213631654),(1106,1139531659856060472),(1107,9335043359741414219832),(1108,1139536064882999453),(1109,6107389999),(1112,136905573015644),(1113,139102986281117),(1114,15503646895),(1115,136904500256972),(1116,136905372786904),(1117,1139541013155184840),(1118,14563549281),(1119,68723839295544),(1120,12684107824),(1123,8929070911221921120426),(1125,139104932790453),(1127,118760544583763),(1128,842273747780214938),(1129,136905372663977),(1130,1139547609687883957),(1132,30790016974873),(1133,9298280544163245916340),(1135,414381199000559645),(1136,1121515062860415036),(1137,74960485185552973719994464),(1138,57128644878783260614418486),(1139,846779546028163211),(1141,1116992773347090489),(1142,102816284008602),(1144,11745214507),(1145,9150404769024406110233),(1146,11745239179),(1147,66524816048153),(1148,15089733922307694616582),(1150,68727597441077),(1151,117269494144196338226946082),(1152,14942272563556993163270),(1153,53332421574685),(1154,35738087759897),(1155,122105197422654854925770786),(1156,102816485294234),(1157,8597119575042276073612),(1158,96218408689799),(1159,103366643802266),(1160,1139544860908757171),(1161,1044962122311000233),(1162,15167996042),(1163,1049465169229701254),(1164,100065759461390),(1165,127005338452137),(1166,1134986277444886544),(1167,6107144206),(1168,105565599039535),(1170,136355616964781),(1173,8966135548799832473746),(1174,16616688737389691836617105506075492358),(1175,8929066404873044705419),(1176,127005875363990),(1177,564555066033151200969620537478),(1179,8523413686082732408966),(1180,1876088),(1182,508942495712141337),(1183,9298240001317547622554),(1184,127008760782983),(1185,1035927976296177703),(1188,385046),(1189,3691372569),(1190,100065759461423),(1192,62126769537071),(1193,100066028355680),(1194,132506319282349),(1196,1237039),(1197,1425559),(1198,62128917135374),(1199,1089970077414260850),(1200,103366643802282),(1201,1026919682832433320),(1202,103366643802285),(1204,6510313489),(1205,102816283992218),(1208,139103388950701),(1209,842269349196808334),(1211,9150287705671201398812),(1212,1116976276981891161),(1213,837755298839748666),(1214,16980517096),(1215,100617260753031),(1217,103366643802259),(1218,53332421484570),(1220,124257364729994),(1221,96218610016391),(1222,11745288327),(1223,12282355881),(1224,9335115476167445512380),(1225,132506319184045),(1226,1121530463741853863),(1229,16980123835),(1230,136905372827879),(1231,14564122790),(1232,139104597450940),(1233,42041622579928257942573642439449714844),(1234,1139544860908757149),(1235,1085497817962438868),(1238,134702456807590),(1240,11745411211),(1242,128104850071694),(1243,918845935957803149),(1244,163424406938721689829441093638),(1245,35738087718941),(1246,9298276039463032750258),(1247,128106460790951),(1248,16980123829),(1251,11745214503),(1252,11744370703),(1253,14027415690),(1254,15369781452),(1256,229),(1258,1974501),(1259,96218408681606),(1260,12282093703),(1261,9187577558970112794774),(1262,1135039062660710570),(1264,12617998511),(1265,85772310077578),(1267,8412584596256037658792),(1269,12282380441),(1270,132506722263211),(1272,1139541010403442861),(1273,124806650757288),(1274,8412557571359201657000),(1276,544999334170386488),(1277,123615100178949695544115210),(1278,133056746537130),(1280,102815948316811),(1281,68915671624569631903293594),(1282,1094478076094898346),(1283,842270998262898835),(1284,133603213631623),(1285,8412557571358731862166),(1286,8412557571358731853959),(1287,136905574031573),(1288,16711819465),(1289,846779546565165203),(1290,16174940269),(1291,12282380435),(1292,8523422685585472848022),(1293,9298280542513910939817),(1294,517946396499173398),(1296,100617059377302),(1297,1026919682631098536),(1298,96218677321863),(1300,139104932995241),(1301,9335137998564903944380),(1302,10469466139),(1303,10469466126),(1304,139104932995265),(1305,139104933011688),(1306,1139516821147631786),(1307,1139544861982597307),(1308,8486322025257118032006),(1309,66526963793945),(1310,1089954680828477532),(1311,837755298705260571),(1312,8486186851289478258711),(1313,463901001410535438),(1314,69520097465186833368743983),(1316,4966629423),(1318,35738154885145),(1320,94018513068170),(1321,133603213631535),(1322,864776898751496248),(1323,102261024579598),(1325,1099011913835569335),(1327,8120967241),(1329,837770148085809267),(1330,3221610538),(1332,1017875645172817934),(1334,50031806079018),(1335,14351864159359312551942),(1336,136905574195431),(1338,50031806079026),(1339,788162924098306063),(1340,11745411087),(1341,106115020071065),(1342,12953297049),(1343,14351864157160289263626),(1344,12953493683),(1346,16980517065),(1347,1139543212178514077),(1348,9597313083),(1349,1049465169229701263),(1350,1139547611231649980),(1352,16980123805),(1353,53332421509149),(1354,66497856896844568011636750),(1359,2028404386283927211470834052063238),(1361,563013731606028348),(1366,16980517072),(1367,8965680623108684742715),(1368,1237018),(1369,12282380314),(1371,9335174031210213507229),(1372,1094504467326804141),(1374,66524816048183),(1377,1269774),(1379,12282355847),(1380,1237006),(1383,66497856896844568011686036),(1385,12550791183),(1386,1117024657037074524),(1388,130304678666394),(1390,819734303528853558),(1391,11141234734),(1393,112713499254954),(1394,6107291677),(1395,960671696029278924051612762146),(1396,124257498931370),(1397,222849156487367541195838472207),(1398,9664462870),(1399,1581117),(1401,131951059804241),(1402,1134986279256858716),(1403,128105386942614),(1404,102816082665614),(1405,102816619552937),(1414,9150404794861318774800),(1415,132505111437481),(1420,134702188167317),(1424,9298239962829606625341),(1428,1080932637562642512),(1429,68725987041297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1966182,get4 s1966182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1966182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5040b680150081 0xaa414b829b03c2 0xb0409f89bb05fa 0xa6e0ca82088083) (w 0x24423acc8e70e45 0xd2407e476384c6 0xdc1aa4345868a 0x173c2184037892a)) (q (w 0x1e0e1618aae8693 0x13ea3a7c5150e9d 0x1e1e12187858772 0x1c0a3c9c3470665) (w 0x19fa0b8c16502e2 0x1ec56f45618ac2 0x1c42f2470380d6 0x104a3cac7250286))) (q (q (w 0xea4259479b822a 0x1e9e03d8a428967 0x1d5a3dcc0d10e49 0x48c32e47c980e2) (w 0x197622a89cc8247 0x1f6e03f824302c1 0x1cf4224837d0691 0x1f9608a81228693)) (q (w 0x20423fcc2c3082e 0x1ffe3a387fd870a 0x1fe4357841710a6 0xdde1bb85b48ff3) (w 0xb0c44f88e10db1 0x105c3fc86cd0d5a 0xc2409883028ff3 0x2b44174131886a)))) (q (q (q (w 0x4c43fc4807800a 0x202650a883c8ff3 0xa7c21f87fd08d9 0x1fe437484170db6) (w 0x1ff61eb85408ff3 0x48e162810b0245 0x626148818904f1 0x1b9a148c3ab0f35)) (q (w 0x2154374481395aa 0xb0c3f248278e12 0xfb420b88310d5e 0x1f9421e86cc8fcb) (w 0x1f963fc83ed082e 0x1a12415c3970da9 0x21bc2f3482f8f72 0x10d43668597108b))) (q (q (w 0x1f963fc88670fca 0x1ba2417c82f0c0d 0x1f963f287f910ce 0x1b343fcc9790879) (w 0x24ac05684fa908f 0x1e3c1f2846e909f 0x3e222bc45508ae 0xa9a3c7c0bb01b6)) (q (w 0xb04020813f0136 0x162e147858a8083 0x2a14371871d0a15 0x151417e8301057a) (w 0x142e37386490dba 0x11241be83170865 0x95c2c548698e7a 0x26c0f0812b05fa))))) (q (q (q (q (w 0x4fc15382a905fe 0x138c20b86250582 0xa44400412b8dba 0x1f9420b873d0aa2) (w 0xa3c14e89b883c3 0x142c04e835b00f2 0x4fc3cd88110e8e 0x45409588a903c2)) (q (w 0x1b0432486e70d5e 0x1f9427184170dbe 0xc6433a412b8d9a 0x188c516804083c3) (w 0x1b3c32286d90d5a 0xe1451740418d7e 0x105c08a843f082a 0x13744d185ba84af))) (q (q (w 0x102148c4b9124a 0x233c3cd404184ae 0x10fa160c7250196 0x142e09584170ffe) (w 0x10fc1cb8a850da9 0x10b432e83230a16 0x105c0958041085e 0x237c31240418fca)) (q (w 0x1f942be80408257 0x142e1e286cc885b 0x1d3c1718807048d 0x137421989910796) (w 0xa7c43484b906ee 0x7843f28769085a 0x1a1444386068aa3 0x1fca2c5c11504ae)))) (q (q (q (w 0x162c12b867584e2 0x154420b850b022a 0x7144174551885a 0x22a4542880f082e) (w 0x1f9421782e90cba 0x19744548a850a16 0x1f9420b8551085e 0x32c2c14551885a)) (q (w 0x1dc4be81bd0506 0x12e426e88831322 0x7843f2876906ee 0x2884337828080ef) (w 0x1c0a2c5c0e105da 0xb04199891f0056 0x78420b82570c4a 0x1dc28587e510d2))) (q (q (w 0xae2a8842d082e 0x1f94217865d150d 0x138442240778056 0x138445087e505d2) (w 0xac3f282e9082e 0x217212bc077085a 0x95c36686d512f2 0xac174880f00ee)) (q (w 0x15f43f2842d082e 0x23ac180402b8fca 0x95e1bb87ec80ef 0x13d42408443064d) (w 0xeac39784fd0782 0x4ac370871d06c6 0x138c20b88690866 0x1b9c1e883ed0a8a)))))) (q (q (q (q (q (w 0x1b7c12b86e30d82 0x10454887e50056 0x219c01540418fca 0x217436a40418082) (w 0x10436886cd04ae 0xac1f687e5082e 0x12a40e182a88083 0xfb421e86250216)) (q (w 0x2194366410b8576 0x10cc1be83710216 0x1f9428783d1031e 0x42e0158041082e) (w 0x42c454843d0dbd 0xac1f6804107fe 0x221a015c4170fca 0x18c434880418212))) (q (q (w 0x1ec3dd410b8c26 0x183c3ab868c8257 0xb0643a887284af 0x1fa2193c1a51219) (w 0x46c0b0436381ca 0xf0650285b100aa 0x10b637087a70d09 0x4621efc3df0501)) (q (w 0x25240a080d301aa 0x49c0c6807b00e6 0x592039c6450d7e 0x69423a41198236) (w 0x58415944818662 0xb04285c74b0236 0x47408c42c190ea 0x142e08e850a8233)))) (q (q (q (w 0x183a2a8ca010015 0x582337c68d1296 0x6c4231470383aa 0x15ec2e98301088a) (w 0x22443b8802f0a5e 0xe4c16483ef08f6 0x297c44f843d11fa 0xd2434d86a1087e)) (q (w 0x18f427184170d2a 0x1aa435386970d3a 0x4c609884cf0056 0x1a8c20b88550d35) (w 0x17fa098c02b0262 0xaec4b042c98eae 0x118e147844585fa 0x15ee1be83710ef9))) (q (q (w 0x245c03e84b309bd 0x824105819702be 0x1a32350c9250b66 0x1cbe38386b708c6) (w 0x1dbc416888504ed 0x1cf642a86e10d0a 0x1cf43cdc8550dcd 0xb4c4b0472f8e5e)) (q (w 0x8ec12286a10e5e 0x296c27c84430446 0xf2c1eb85cf07a2 0xd242bd84310cba) (w 0x4c421a841703ae 0x1cbe14787888cbb 0x1cf613b8a4104e9 0x1a142fe88f30879))))) (q (q (q (q (w 0x1f7239ec8eb0e7a 0x1cf435a867f0ac2 0xf5c27c82230e7b 0x3c1bb84310796) (w 0xd2432e84170042 0x12cc25084dc8f13 0xc14096814b056e 0xb4c1bb84310b9e)) (q (w 0x4c421a8789025b 0x1a3442a86848967 0x28c1ad82308b9f 0x104c20a8011061e) (w 0xb1c15a81030a16 0x88c0ad84e30576 0x1aba008c8eb05fa 0x209c00886b710aa))) (q (q (w 0x105c010800f0e7a 0x197409884350056 0x10b2008c4b30692 0x52c33781c50e22) (w 0x105c41d8021060a 0x441a484b305a6 0x4632e84350262 0x28e18f83210861)) (q (w 0x12a40ed84b5086d 0xf2c1eb8a5a8463 0xd6e1f38280863f 0xd2418f85c914b6) (w 0x4c432e80110482 0x4c642a86a28023 0x10b637e812b0d19 0x10b621688551299)))) (q (q (q (w 0xe4c1ca88090d45 0x10f421f88550722 0x1a7434b86a90d36 0x10c445b87fc886f) (w 0x142e11d87288967 0x17263fe83770861 0x172445b871b0b69 0x12ca2dac0110146)) (q (w 0x70c21645c98146 0x15ec254800f0042 0x16d42e4837d06e2 0xac2718417086e) (w 0x10b61a480110a52 0x4605184b30021 0x44051c3770261 0x4601584170d36))) (q (q (w 0x162221bc71b0bb5 0xdc42548a090d66 0x4418f843106fa 0x75c3504011885a) (w 0x3c46c8604885b 0x88c11d8245085a 0x10c41e583d709f2 0xd2434186d106ee)) (q (w 0x1ab414786cd078a 0x1a0c0158699082e 0xf12216c0110db2 0x105c21686cd025a) (w 0x440158699086a 0x15ec039866a825b 0xd2436985c90d32 0x44341802b086a))))))) (q (q (q (q (q (q (w 0xddc36a4073825a 0x10c4366841710aa 0xac34c8073063e 0x105c05140118022) (w 0x4c2039c02b0d36 0x91c12f85590972 0xf5c3a783d1100e 0x21a403984330796)) (q (w 0x1a6c008841703c2 0x97416640738056 0x22a454281308147 0x1a7c008841700e6) (w 0x15aa039c02b0d36 0xbc03a807901a6 0xb3623c872e825b 0x1df41d488f506c1))) (q (q (w 0x22a1a4c4b909ba 0x6fc1b0804d00a6 0x3c4be84a902a2 0x1d3c1a4833b055a) (w 0x10cc1d482d905ba 0x12e41bb84dd1322 0xcee008876903c2 0x82a1a4c1d708c5)) (q (w 0x1b64318891f00d6 0x183a1bbc1d70692 0xf1636a862d0082 0x3c1e2801b0f35) (w 0x173c20b83770042 0x6e03984170676 0x1abc20b833b0655 0xb3200dc0730036)))) (q (q (q (w 0xb3637086e3031a 0xe0a19dc2df13c1 0x11243958861091e 0x714166432d865a) (w 0xcb454285cf1026 0x29419d8021001e 0x1dcc454841710fe 0x4400d807305be)) (q (w 0x1df425c832a814b 0x3c4a58600859b 0x21fc1b082cd0042 0x105c052867f0d5e) (w 0x1cc00d82df085e 0x11f451a401b8022 0x12e451540a585aa 0xb544f042cd8ee6))) (q (q (w 0xdc41be84a48657 0x6a196c3170866 0x6e00880731336 0x150419dc3dd0ebd) (w 0x15541b884a9055a 0x283c287818f0866 0x4400d850f00e6 0xb7c3b98ab686ef)) (q (w 0x44039801b06ee 0x16c402a8a048037 0x4c434f829080ab 0x4420b81e110d2) (w 0x42039c02b0d36 0x1cc4548131150a 0xac20b869f0d36 0x16940ff40738022))))) (q (q (q (q (w 0x28241e0413180f6 0xdc4118429185be 0xc7c196843306fa 0x1cc14880110036) (w 0x10f2039c01b0022 0x16c010858b08ba 0x4434d869f05ee 0x105c015801b00e6)) (q (w 0x1ce00880731336 0x22dc3f888790f6d 0x143c21781cf1152 0x21b417741cf8d3e) (w 0x1f9c1ee818f0f46 0x73c0f0854107a2 0x143c00d802b0d3e 0x15f20c7c01100e6))) (q (q (w 0x143c1208a5b07be 0x146c3a984b4839f 0xdf4059802113b6 0x28c42a088b70d36) (w 0x143c0e7869f031e 0xac008801b00e6 0x25fc07181608023 0x131c46d401b850a)) (q (w 0xae4ce8a71090a 0x82039ca211415 0x28c427540e38416 0x73e522867c831f) (w 0x275a012c0250359 0x2a2c10541e1835a 0x1c9451f42318412 0x16442564291827e)))) (q (q (q (w 0xfd4017431f83ae 0x26b42a0432d87e2 0x8d611a8a1686e3 0xdde046806102a1) (w 0xe7421f836b09a5 0xe4c20d843e86d7 0xe761b783a286fb 0x24b21e2c0cd0ad5)) (q (w 0x26402280190366 0x50c0a0820103fe 0xddc048401984aa 0xc0400c82fe808b) (w 0x3bc04b813e8033 0x24c0994097819a 0x2661ba83608127 0x281a0d9c1d70d49))) (q (q (w 0x112c4c44201847e 0x16e02d86ae847f 0x95608a810906d9 0x1e00580071265) (w 0x18921b6c8eb0ac1 0xdde357869b0f8e 0xf2e2c182910d31 0x1abc3428a4d0c0d)) (q (w 0xf5e25c899087a3 0xf7e252836f1105 0x48a216c5310601 0x97c27c41238842) (w 0x734574442184ce 0x10ce16783028863 0x24603f80310121 0x278221ac1f904f1)))))) (q (q (q (q (q (w 0x94104446383e6 0x75c22240258416 0xb6440b8558888b 0x816102896088fb) (w 0x14da247c1b90b79 0x16bc26f44b38526 0xb6c16b896289a7 0xefc021859489d7)) (q (w 0x261446f8811013a 0x41c09f8141002a 0x5621f843d067a 0x4c0f2825b0f5d) (w 0xc0404b80ef036e 0x153a009c14301e2 0x13fc2a440438586 0x2762248914812f))) (q (q (w 0x3be0ca86ef1415 0x27f2078c2af0501 0x7cc0f580f10fd6 0x1d62077c1a301de) (w 0xc7a078c0ef0342 0x3c4058859d023a 0x28140d1844b0342 0x4742ce40b181de)) (q (w 0x72c058411d8236 0x2c607781cb0566 0x1ddc2ce81d71425 0x65437780b113ea) (w 0xa0c0d080f101de 0x4e00982fc8163 0x804077c04f0571 0x9f410440f18162)))) (q (q (q (w 0x75c05880f10403 0x1a9c14786948163 0x1b5408a86a281e3 0xabe11582aa84b7) (w 0x142215cc21703f9 0xb0c021854b078e 0xafc54f81408087 0xbfc06a82870516)) (q (w 0x159a18fc1430602 0x4f453f82a7057a 0x9dc5378ae6877f 0x8a611483bf027e) (w 0xafc145807500f2 0xc7e17f8301063e 0x3f21dfc1070c5d 0x205c46340a98152))) (q (q (w 0x246c11f44ff8ab6 0x8fe3e581d700fa 0x22607e808901f5 0x1c62029c0531395) (w 0x1cda284c2171586 0x146e33189d904fa 0x256a298c7a507bd 0xdd44db451b8a36)) (q (w 0xf361e683ba8a97 0x8428d81d50401 0x1c2410b86bc8403 0x215c1e685408a37) (w 0x8064ac8200879b 0xe6e579839b0dc5 0x24fa1a6c34d0739 0xa0a1cec1db0f7a))))) (q (q (q (q (w 0x28642eb45558402 0x9042d98a1b0506 0x190a100c2010466 0x266c12085598166) (w 0x158601082d30576 0x158414d89d513cd 0x27cc4ee4561855a 0x8214dc2330536)) (q (w 0xb4c2b0829b0ab2 0x90418182bb055a 0x129a14dc99b0eea 0x24e4100455983ae) (w 0x1dd44cd829b0a52 0x10cc0ca81588403 0x76c24681728537 0x24e40ac8799059e))) (q (q (w 0xf8c2a144338a52 0xa040618433037a 0x30e100827f0eea 0x9fc3ba829b12b5) (w 0x19ca100c2010502 0xaec16986290852 0x5fc22a882512be 0x28dc37d81790eea)) (q (w 0xc0c37b845b08b2 0x30e06182010dbe 0xb8c4c7876902b1 0x5e618182e705d2) (w 0x17c2100c98f02b1 0x1074184814b12d2 0xa6e0bc870f0db2 0x196c36486f50029)))) (q (q (q (w 0x1a9c318870f083a 0x5e436c829b0186 0x5644ea84d88537 0xb9e4c78661083a) (w 0x17d2214ca8113d5 0x1754184814b002a 0x180c2fb860912d2 0x10a414d843d07ee)) (q (w 0xa6e010817905ce 0xc240a5886f0be5 0x5e414d841d0f42 0x20c4354429b8042) (w 0x30c01081790536 0x10cc214845c8867 0x840bc82e70536 0x1d4c040429b8186))) (q (q (w 0xc0c0a681f30faa 0x30c22e873b0612 0xa6c354841d087a 0x5e6061802102f2) (w 0xa6c0bc8a890cd9 0x1ac0fd41798042 0x1a6214dc7d503f7 0x1f54035829b123e)) (q (w 0xa6c517861c8537 0xc0c17287d500d6 0x32c576429b8186 0x52c40d862485cb) (w 0x32c061869b05ca 0xb9e540828085cb 0x263c325830905ca 0x5e43fc42e58536)))))))) (q (q (q (q (q (q (q (w 0xf8c07087a10a82 0x270418182e104ce 0xb9e17382e503ee 0x80629489390401) (w 0x8040bc898f0019 0xb9c172829b03ee 0x2cc24b802082f3 0x2ce06181790042)) (q (w 0x1ac03d8af90041 0x5e64f383028187 0x16da100c55504fd 0x66c100429b872e) (w 0xb9e22c863685cb 0x1562214c50f09e9 0x275421b443388c6 0x2d605a8806886f))) (q (q (w 0xda231c44f091d 0x5ec01540378636 0xde1d080368057 0x156c16e82d913e5) (w 0x1236173855c8743 0x3e2045c1470115 0x4bc07cc0630e5a 0x51c01882b50116)) (q (w 0x50440c806b0bca 0x19b4010408b81be 0x155a097c06b00f6 0x116c22c86f30022) (w 0xe0c4e8800a88b3 0x123e516853c8017 0x1f2a24bc1830401 0x1efc10544d98f7e)))) (q (q (q (w 0x12040b181d90a7b 0x200422483b909ee 0x136626c898882c7 0x7643c089a713b9) (w 0xee41f281730e56 0x5ec28c85170b52 0x1466224848113a2 0x264c00584891225)) (q (w 0x2743f189bc8aab 0x19940e6843312e2 0x10ce22485550016 0x1d5426e89cb0951) (w 0x26222acc4bd039a 0x13344414561873a 0x15f625d86188af7 0xc940d583910e29))) (q (q (w 0x8400584890e56 0xc744418555097a 0x1142d280348aab 0x3c01080b31016) (w 0x1efc1ce8433048e 0xfa41b081750012 0x1ccc44684cd0746 0x1744190831b0aaa)) (q (w 0xc7444183171092 0x82c4ad83ea806b 0x245400187bf0666 0xed418b84cd03de) (w 0xc6c01a831d1106 0x25641f543218792 0x2454266c0030666 0x155426681dc8aab))))) (q (q (q (q (w 0x263c01044cd83ee 0xd41da8241099a 0x2c1e4831b0ba2 0xc744418321097a) (w 0x10744a182028643 0x34434144cd8a92 0x34434945558c0a 0x155426685838c2a)) (q (w 0x13360e1807b1292 0x162648a87bd056d 0x8400784af099a 0xfaa266c88309b2) (w 0x2454001833301ce 0x136400784cd055a 0xd405a83211256 0xc5c1e4831d0636))) (q (q (w 0xed427a84fd0ba2 0x1abc1618a748007 0xd637486cd0d36 0x1be435480150c65) (w 0x5636d86cb0cbe 0x49409080490275 0x7c60f88134862f 0xc862ff829d0d4d)) (q (w 0x61419184d9126d 0x61612084570006 0xf2627a853b07d5 0x186c08182db159d) (w 0x1a0c061891f0282 0x30e12080111296 0x17d2266c2db1529 0x181403d84cd123e)))) (q (q (q (w 0xc06280110186 0x115c0cf85b3048a 0x3c010833108ea 0x1572061c1850902) (w 0x2720c2c2dd13e2 0x141c4b587bd03a2 0xf942378475037a 0x30e22b80c309f6)) (q (w 0x248402287e114c9 0x841818941003e 0x7340f58161001e 0x15dc1b7835f0386) (w 0xc23f83230906 0x11bc0de8507090a 0xee41f2847508ae 0x15720cfc0c309f6))) (q (q (w 0x26f421984c100b2 0x11d40de8507033e 0x4427d83e508de 0x1ba0cfc0c308ae) (w 0x4e4046806f9082 0x1343c081f309ae 0x120c3de87bf03a6 0x1d0c00180c50b26)) (q (w 0x115c0ce85b3034e 0x11d40d1800f0042 0xf9423783b9048e 0x69e00880c3033e) (w 0x442608ab90ab9 0x11d41f4828285bb 0xf8423585428663 0xfa41e4846e87d3)))))) (q (q (q (q (q (w 0xcc213ec33104fa 0x149c16e85b3033a 0x67c22b800304fa 0x16820cec1a709ea) (w 0xa9434d86a308ba 0x157415d87810386 0x6fc07e85bf0912 0x11c428782230b66)) (q (w 0x5d42be849c84fb 0x170c191850f04fa 0xc008847507c2 0x24ac05680a708ae) (w 0x13d40cf80c3033a 0x77404e40ad834e 0x6a213ec1750332 0x2b413e85b312e2))) (q (q (w 0x24ac004800508ae 0x67c06181a7033a 0x9f60e6809c815b 0x11409841a98352) (w 0x8404183030076 0xd340e181eb001e 0x1214241809d04fa 0x11fc2d981a908e2)) (q (w 0x2405688710876 0x69c0ce892b000a 0xc22b80c3033e 0x1ec51781ce8077) (w 0x1c4c06281390b4a 0x241ce87bd0f7e 0xb9c0fa8303122a 0x28441a9888303e6)))) (q (q (q (w 0x3c0ba84990632 0x21543c640458042 0x1a41bf84a48107 0x4c448587a90a96) (w 0x2b60df81c302a2 0x1ac12b80830281 0xee41f28171005a 0xe7415684fb07ce)) (q (w 0x1e84056830305e6 0x1db42988021001e 0x2c0df89dd0a76 0xc01d84d1008a) (w 0x4ac342402d8022 0x215412b40838dc2 0x168c44140ad8106 0x8640ff40c380c6))) (q (q (w 0x107428d412b923a 0x165c0a181ff0aaa 0x1ec12b80ad0256 0x27740e1802d0106) (w 0x440078021008a 0x183a016c03b0006 0x1a3436a86a30f72 0x181c3dc869a808b)) (q (w 0x29a4056c6cd0d0a 0x734012412b808a 0x158409541718016 0x2c643c280c68257) (w 0x67e0a3835c833b 0xc7a0d3c41d07b1 0x1a0c34c86ad043e 0x69c32286bf0d9e))))) (q (q (q (q (w 0x1a8a0d3c855123a 0x69c0d4c6d50e8e 0x6740a38149033e 0x4ac52880fd01fe) (w 0x1ac2b084d10006 0x6fc4da89dd1362 0xb40b88175037a 0x134401d84770a76)) (q (w 0xdfc1ba84a4805b 0x5261cb80448257 0x1d741f680ad0882 0x10fa0cfc5610a86) (w 0x1f8c0ee41a78f42 0x31409c8564839f 0x73c12282ad0562 0x150c1f683dd09f6))) (q (q (w 0x15ec0e1812b0106 0xc008817513ba 0x67c010800f0076 0x7fe03d895c839f) (w 0xd5c010800f008a 0x7440e9808303d2 0x2c010803b0386 0x1140ff80ac83d3)) (q (w 0x2454256839d06ae 0x3c01081cf03d2 0x101a016c02d033e 0x20c2bd812b0272) (w 0x70c0e882b1018a 0x245443e800f0042 0xcdc1dc839d0ac2 0xb44de852710e2)))) (q (q (q (w 0xb601d80030022 0x5840e882e51445 0x67e4e8839d122a 0x4e40a8808f0261) (w 0xbc409587bd0f7e 0x44298857b03ba 0x3c06280b30042 0xc0168787033e)) (q (w 0x207c098412b8386 0xf7c44181510632 0x7b40f781250272 0x4ac0ba81eb03a6) (w 0x2cc01080110386 0x1e1c0cf800f018a 0x96a095c003005a 0x1ec0a0878d10a2))) (q (q (w 0x13425781f30272 0x245425684a70f7a 0x16c0cf812b13ba 0x440078021018a) (w 0xb405987870006 0x28bc2b88140809b 0x2884336800a8257 0xf2c09580cb00d6)) (q (w 0x4c60268561005a 0xbc2092c7bd0249 0x30c09c419f8862 0x31409881f102aa) (w 0x1e1c09280030022 0x2cc0268561033e 0x14f448a40c3805a 0x384510800b039a))))))) (q (q (q (q (q (q (w 0xb6016804d0186 0x582026c06b0255 0x150a061c78705ca 0x2c2498125916e) (w 0x27442be8883097a 0x252c2fc4131805a 0x91427d41558c76 0xdc223419f8772)) (q (w 0x21c419783dd0106 0x67c0aa81310646 0x24540ee81c30186 0x12f4005803b0006) (w 0x3c4e8857d1106 0x149a041c02d0042 0x12f4005833704da 0xc016857d1106))) (q (q (w 0x1ba061c08303b6 0xde1ee83e5006e 0x4e401b812510e1 0x12c06180b305e2) (w 0x1ef4010801103b6 0x12540078009018a 0x2c00180830646 0x27442be8883097a)) (q (w 0xe440504037805a 0xc8c24a802109be 0x220c25e800b0006 0xd5c01689d10afa) (w 0x150a01bc037095a 0xc8c29384950f3e 0xdc26c8003066e 0x15f444184bd0016)))) (q (q (q (w 0xdc4c7802d13a2 0x15f444184bd0016 0x1d1c31f402d805a 0xde035807d0c8e) (w 0x202025c5550285 0x1a32002c0050012 0x27a004c60f110e 0x1be13d8279049e)) (q (w 0x1a0c3498b2b0bb9 0x8c426980048107 0x16bc587409f8416 0x38451040a18646) (w 0xf7426540c3801e 0x21340f985b2818b 0x213a092c77f151a 0x1c8429a413187ce))) (q (q (w 0x1ee430941558a6e 0x1140aa86910db2 0x238a0aac05f015a 0x73e37186e70e3a) (w 0x20a426a81e7096d 0x19f20e9c855072e 0xa3c38340f181e2 0x1c920eec68d0d6e)) (q (w 0x1a2c1be8747025a 0x7a636986c30c9e 0xd5c53688770bc9 0x154c25384a50386) (w 0x9c457983030576 0x7c62aa813e83db 0x7c4549858d0881 0xcdc0f68149145a))))) (q (q (q (q (w 0x53407d4149805a 0x11042ef83ed08ba 0x1a8c4bd839712d2 0xc0ce81490d32) (w 0xb454883370262 0x1b4c4fc86d88263 0x297c37581e88293 0x86c114419d93f2)) (q (w 0x1bd435d830103d3 0x674348865b0d92 0x5243a3807900ea 0xf0c4b8800b035e) (w 0x5542d0843f001e 0x4b202fc39700be 0x14dc1f983ef130a 0x1c1c12d87470e4a))) (q (q (w 0x1bb432986d50d8a 0x17e02f86a30d1a 0x11e41f983ef03a5 0x4b635586b50b42) (w 0x16841f983ef0535 0xa3c34586810d0e 0xc7a096c1dd025a 0x1d1c03c807503d2)) (q (w 0x1b2437a86d90d76 0x77409686910cb6 0x3c4b8800b035e 0x151402f836d01e2) (w 0xb4098833709fa 0x19d4303405f8076 0x4544fc81cf0526 0x1a1434d86e30dce)))) (q (q (q (w 0xec02f86cd0dc2 0x288202fc33709fa 0x1c94010812d8196 0x1b3434d81319156) (w 0x67642186d48293 0x1a54190845d0a49 0x2cc0ce81310d46 0x1bf438f85a08263)) (q (w 0x73e14e881c833b 0x4c60a481310339 0x22ac010812d0e4d 0x30c09886a70db2) (w 0x220c25784c10016 0x394510412d8cb2 0x7ac1af800b02de 0x12fc2ae84a500b2))) (q (q (w 0x17c3c3812d06e6 0xb432c803b0022 0x12ac062812480b3 0x116400880590852) (w 0x150202cc4e3005a 0x143c214805f87ba 0x24f430940c5805a 0x39634887070d76)) (q (w 0x49633f88d90c01 0x1364007836d05fa 0x31441284f70446 0x443ef855b0576) (w 0x3a096c02d00b2 0xf52098c05909b2 0x12941ab82fd00f6 0xaec2a983d10cb2)))))) (q (q (q (q (q (w 0x136401083b306da 0x1640cf802d014a 0x207435b40a5818a 0x1abc35a86bb0c02) (w 0x208c26c8020833b 0x29416f82b50206 0x13c402c802d0262 0x4b42788281025a)) (q (w 0x76c2c440a587ce 0x1d2c19788ba825b 0x138c22c8003025a 0xab42a984a6825b) (w 0x1a3446c860e83a7 0x8432c819d0e7e 0xb44cd820d06da 0xec06284fb0446))) (q (q (w 0x4c407380230052 0x1640cf80a50fee 0xa6180819c8047 0x16201dc4d900b1) (w 0x44016855d025a 0x13d427d802d03a6 0x29401183eb00b2 0x13d40e9802c8047)) (q (w 0x8c1ee84fb00b2 0xdb429b80e4805b 0x1e7c1818021001e 0x1fdc27a84fd07da) (w 0x10241ee802d00b2 0x314001803b001e 0x25944f940038046 0xdb401440238006)))) (q (q (q (w 0x49410b80088053 0x16ea004c36d0052 0x843ba8009097a 0x88c4f98023001e) (w 0xadc08180030482 0x1262004c0030892 0xffc571836f0a1a 0x8e2a0853f116e)) (q (w 0x7d402480990951 0x115422480228053 0xc277800913e6 0x110442989788013) (w 0x27cc0e880088047 0x16ec0e240098006 0x1cd426e8498805b 0x150429f83fb07fe))) (q (q (w 0x5c400783d1005a 0x7cc3d084490f46 0x2415d82d105b6 0x4427782410742) (w 0x2600189f308aa 0xf440b8881f0651 0xfac201828102a2 0xc7427c83330a4e)) (q (w 0x278c1dc84dd0632 0x15c0b289cb06c2 0x7cc3d1811f06ae 0xa415d82d105b6) (w 0x6140e884490566 0x27cc004896b0022 0x11240b840098006 0xb605980030053))))) (q (q (q (q (w 0x19f201dc5551291 0x15e3a380498592 0x2cc03d803b0166 0x24016800f0042) (w 0x16655e86d8805b 0x2660018029001d 0x29603d80570075 0x8204cc0990012)) (q (w 0xa600180990052 0x229a04cc07b00ad 0x1d4c42c40c587ee 0xa0425a84c10892) (w 0x396008880309de 0x17fc073c12f0e8d 0x1434351411f8c0a 0x49621f88550722))) (q (q (w 0x71a096c12f0281 0x23fc2c2858f045e 0x50c067855f0ad2 0x43408881df025e) (w 0x4b444e82c3120a 0x1b3c36d86990d5a 0x492096c6450d7e 0x39c34d86a9083a)) (q (w 0x9ac271811f025a 0x90c4f540e581ca 0x24016802901ca 0xe32073c00313e6) (w 0xfac01a832515e6 0x1cb44f5822309e6 0x59401b87530986 0x82c0d0806b01ce)))) (q (q (q (w 0x156407084550412 0xa4072800f039a 0x2400189f3005a 0x200c2778280806f) (w 0xa407280e1006e 0x444f98009005a 0x1f6c10440098006 0x6543cb84b5050a)) (q (w 0xcca014c0090006 0xd44204402d8382 0x2da016c02d07d6 0x262c01680bb1586) (w 0x1454564820d00d6 0x21342ab82ef09de 0x75c250806b0aba 0x5d40088209041a))) (q (q (w 0x262c0b783b90892 0xb600488f50006 0x55201bc0db0e71 0xdc09540e586da) (w 0x394452819c81cf 0x128410540e586da 0x39c177806b0aba 0x5d400880e5006e)) (q (w 0x25f40dd898b02de 0x112401681bd1466 0x2447a80290006 0x1ac561884a805b) (w 0x5bc01687cb03ae 0xb600488f51316 0x39617a89e10255 0x39e0eb81191095))))))))) (q (q (q (q (q (q (q (q (w 0x12a08fca570d99 0x1cb2024c0490e8e 0x51c09b878f00c6 0x39c17880490066) (w 0x5d422a801101ca 0xc4c5816f0052 0x126016800911ea 0x122c4bc878308b9)) (q (w 0x1db41b685a1033a 0x5d401b80ad117a 0xd201bc0090376 0x13e41f68223087a) (w 0xc74199852707d6 0xe8a01ac7a10632 0x1cb404683eb0686 0x36c3ae803500d2))) (q (q (w 0x6ec01b837b02a2 0x1ac4da87cb041a 0x11240ba84550092 0x262c0b783b90052) (w 0xb400488f50006 0x278455786a2806b 0x1adc38482f51642 0xcc0a3878e806f)) (q (w 0xfb401b80e7008a 0x1c2436a841d087a 0xa40ba80350dc6 0x23d4001898b02de) (w 0x8c2019c02d0012 0xd626e84df0942 0xfb42588ab107d5 0xdb201bc44110a6)))) (q (q (q (w 0xf6c45f80db0a22 0x1b6c34c86ad07d6 0x44220803707da 0xaa201bc0bd0772) (w 0xb0c53b404591e2 0x1abc34d811f022a 0xccc01b86cd0dd2 0xc22a80a10636)) (q (w 0x2b40d380091316 0xfac06d80ab11da 0xb40b783b9016a 0xe444c5831b0666) (w 0x11540c380a1006a 0xa400184490066 0x2b2016c00911ea 0xf4c27c82450882))) (q (q (w 0xe4401683ed07fa 0xcc0c380a1006a 0xee4014844908aa 0x23d4001898b02de) (w 0x1fc445d40298012 0x44287884d1066 0xb6004800308aa 0x87c019cb0d05f9)) (q (w 0x77417e403785fe 0x95440c4037806e 0xaec01b86ad0bc2 0x1a5201bc5450ab6) (w 0x12635685e110de 0x1a8c078821f0601 0x1b6410f87c08097 0x12c43786830daa))))) (q (q (q (q (w 0x2c344fc404b8092 0x12c2f885eb0bda 0x12842a982b30092 0x12e27784fd0892) (w 0x1a8a034c21f05fd 0x25a43a3874105be 0x1a437186d500e2 0x512019c2bb0066)) (q (w 0x1784024896905be 0x12c2ae80330d5e 0xc008802d006e 0x148c35e40338052) (w 0xaec48740378d5e 0x206417f869b0206 0x1b8c038821f0e8e 0x243a025c6cd0bce))) (q (q (w 0x1aa4460808d9586 0x17cc038821f0e8e 0xa402588530e12 0x1a415d808c8097) (w 0x1c410f889d0d32 0x12c36d86d50bca 0xce0148033006e 0x1b4c30281cf0db1)) (q (w 0xe6c4c780328097 0x1a62019c0290012 0x11b41478853117e 0xfac33c80830b8a) (w 0x44220843f07da 0x9c08f81d700d3 0x2040358049131a 0x26c410681d70946)))) (q (q (q (w 0x111434d40278412 0x126366876f0e8e 0x13cc1f580cb04f5 0xf9c034408d8446) (w 0x20c04688ed09f2 0x13c035834b0092 0x12ec04f820b074a 0xdc29384a1093e)) (q (w 0x65c4be84db0ea2 0x11540138183037a 0xcc4c780350752 0xa400184490012) (w 0xa61368008804f 0xd40148391004d 0x11240048033131e 0x8c24540278006))) (q (q (w 0x253400780238882 0x3c010897d0053 0x3c01480208067 0xbf429a86ba8053) (w 0x1f3c15d84fd06da 0x11dc24a8029059a 0x3c00480110066 0x13bc3e74029804e)) (q (w 0x6f4451827f05e2 0x66c1b1403382ea 0xbc425087eb0232 0xcc4be84db05ea) (w 0x240ba80030022 0x12601181488067 0x25f426d84a1140a 0x228c1668048809f)))))) (q (q (q (q (q (w 0xcc02781bd092a 0x3c00180090052 0x2b241f54029804e 0xc8c2a0834309da) (w 0x136c25d807b116e 0x84001845509be 0x244198493004e 0xeb401040298052)) (q (w 0x240148391004e 0x1c7c3d983ea8067 0x15542c1883107da 0x25341da89490196) (w 0x11dc24984950646 0x8422484550886 0xc5568027001e 0xe4426e80330976))) (q (q (w 0xe4426f80090052 0x2ca437140298052 0xce01b851b042e 0x1852024c8511651) (w 0x1812027c6930eae 0x62034c75710a6 0x114403486810c72 0xcc02789190092)) (q (w 0xe5c12b4033806e 0xce03d80331232 0xdb40ce873f0cdd 0xc2248033005a) (w 0xa4013800f0042 0x1d1c52986a28067 0xc82024c07b0daa 0x1cfc3a282411156)))) (q (q (q (w 0x1ec02482170096 0x904284404980b6 0x124371814900f6 0x3c00184490012) (w 0x84019805b0052 0x267a016c02d004e 0x9fa024c541132a 0x124277828110c6)) (q (w 0x12600481750006 0xcc140802712b5 0x6a41cb80228097 0x12c120814900f6) (w 0xa4019802d0092 0x1124013800f0042 0xf5a013c0090006 0xa65568a8505d2))) (q (q (w 0x2cc0568597088d 0x24013826d05a6 0xe4408b848a805b 0x1e844a98023087a) (w 0x12656980208067 0x2cc15d802d0065 0xc0c004802704da 0x16bc338402d804e)) (q (w 0x2ab43e780290a2a 0xc22a8011005a 0x1344da4029804e 0x29f4008865112fa) (w 0x9c0048029001e 0x2340418684805b 0x60c3a884bb0e5a 0x824512877d01de))))) (q (q (q (q (w 0x75c02980050462 0xd401687b50f96 0xa4007827114fa 0x2400184550892) (w 0x2282014c0270166 0x29f401482710f42 0x29f4138839f004e 0x18ac154402d804e)) (q (w 0xce21f852b08ce 0x60c01984670dc1 0xfac19183250382 0xe0427685150e5a) (w 0x128c52880650aae 0x440e181d90942 0x29f40ba84550886 0xaec138839b074e))) (q (q (w 0x266c22480290606 0xc004800f005a 0xf9c1a24033804e 0x31c39684f906aa) (w 0x1d3c25f85530646 0x1404082470ea6 0x82c0de81bb032e 0xb44cd80330412)) (q (w 0x9c453e83a70606 0x240018455001e 0x1601480270166 0xf2c06480cb016d) (w 0x12842ab84ef0a2a 0xee4095806b0416 0x48447a898b02de 0xc0c18482e9029e)))) (q (q (q (w 0xc19580050022 0x216a016c009004e 0xb401380211522 0xb5427780c0805b) (w 0x4401687df0f5a 0x17fa016c0270006 0xaec5514033955e 0xfb42a0830309fa)) (q (w 0xa420e81c51062 0x832025c027000a 0x841f6806b0eda 0x5d401d85a10286) (w 0x207201dc0b30aaa 0x181401d86d90526 0x2cc34186d30daa 0x18cc3b083028077))) (q (q (w 0x185406887b901e6 0xbdc01d804b0d26 0x9c05980050052 0xc2248009005a) (w 0x18942cb8aec8007 0x1a1430380d10082 0x2cc00280030d9a 0xb842704003804e)) (q (w 0x1f040fc8142800b 0x2bb431280050d5e 0xa4c068804104f2 0x75c34d40058c0e) (w 0x1ac0fc820f05f6 0x9e40a181830dd2 0xaec28540098d5e 0x22fc17e81410d36))))))) (q (q (q (q (q (q (w 0x4ec01880f8804f 0x5fc00882d70582 0x51c00180bf001e 0x82c03e809c8053) (w 0x45415481c3004a 0x5dc014869b0586 0x3c00480cb0d5e 0x29540018685000a)) (q (w 0x9a004c6e90d9a 0x1dbc00485e700e2 0x1ba437380030d5e 0x1a6c21087308013) (w 0x1e3420981230756 0x2453d87a10c4a 0xc3428005001e 0x1636686e90dce))) (q (q (w 0xf0401081a10035 0x1a6c03d8a0500aa 0x295445f80270576 0x2cc357823705fa) (w 0x1abc303829d0006 0x1ba400280b305da 0xdda002c6e70006 0xb8c1f382810ede)) (q (w 0xe842ad84f905d6 0x1428b876309ee 0x1600181770022 0x443b1833b1195) (w 0x17c27c40098006 0x6e00280030a26 0x8ec11b876b0159 0xc00285130036)))) (q (q (q (w 0x144c28b870e800b 0xb3c2cf82b48037 0x3443dc86a90476 0x9c42f940278db6) (w 0x185453d87a112d2 0x443eb8693004e 0x2bd2013c0050006 0xb653d814d0f42)) (q (w 0xb430a848b0965 0x99c00d8693060a 0x9c27e85130a2e 0x18c2013c0050006) (w 0xb6183814b0082 0xb416782e10795 0x1a4430980d1088e 0x211a016c5450db2))) (q (q (w 0x1e8201dc2e10f42 0x20c401d843d09c2 0xca01dc54507ee 0x181418182bb059e) (w 0x1514223802d0076 0x1e840a58794805b 0x20c421e85550d32 0xf74210875b060a)) (q (w 0xc016887907da 0xb60138545000a 0x144b482710bc9 0x15140018a7b0f42) (w 0xb3c4c183b28067 0xe14410403b8476 0x10fc1e5812b027a 0x1e8400280330097))))) (q (q (q (q (w 0x3c53d803b0a8a 0x9e01680270006 0x156c27c82650109 0xb600180110ec6) (w 0x5421f804b1055 0xf741f380fc802b 0x3dc1f181008067 0xf741f380fe8077)) (q (w 0xec134826109f2 0x11240f0403b8006 0x10f41f680fb131a 0x98c134808509f6) (w 0x3c002800302ee 0x12e01381530f42 0x832026c16303c1 0x12c026801f003a))) (q (q (w 0x3c00181770076 0xb200ec02702a6 0xc0a9801d0a2e 0x7640b9401d804e) (w 0xcc04480310416 0x9941ee83e70772 0x443b1855b09f2 0x7e00e800f0006)) (q (w 0x75c25085bb0029 0xc0bb8163004a 0x7c3d0800f000a 0xc1dc823c802b) (w 0xc447a8172803f 0x13dc27a82610066 0x740078003002a 0x83200ac76b003e)))) (q (q (q (w 0x3f40448031035a 0x146447a802514a2 0x145c3d0843d07da 0x7400a851304d2) (w 0x140018177001e 0x42c1fb8600802b 0x10f42458977100a 0x9c002884706da)) (q (w 0x104a00ec7a1002a 0xdb442382fd04aa 0xbf40a2402d8576 0x13e415d83ab005a) (w 0x151428b87630ab6 0xc008836d003a 0x5600a8027000a 0xc28988b10009))) (q (q (w 0x2600a80090f42 0x29200ac5171349 0xc11d81f7001e 0x15541468272803b) (w 0xb634186ad0c0a 0xb4161876b00b1 0x1a0c35686db0d32 0x1a4c3c1867c805b)) (q (w 0x1ffa01dc74d0067 0x1af434a8037083a 0x1c3c3c186a6806f 0x185201dc0370076) (w 0x20c434984b1110e 0xec3b5854107da 0x540138005005a 0x98c11180110012)))))) (q (q (q (q (q (w 0x1da016c0030476 0x1a9a01dc05703f2 0x177a025c7c1113a 0x8343a38a510112) (w 0x12c0fc82091362 0xe641f685410076 0x98c13088531062 0xb40c1801d0042)) (q (w 0x2400a823b006e 0x1401380110006 0x11b40fc831e803b 0x7436586f90d52) (w 0x8ec01b802d02ae 0x440018009002a 0xdc0198027000a 0xc00480150476))) (q (q (w 0x7600280270022 0x1812016c0590d05 0xb0c016876b149a 0x1a0c35686db0d32) (w 0x2400a8027003a 0xc11d82630022 0xce18b8134803b 0xe14410808b0aa9)) (q (w 0x105436d40378282 0x4fc21f8385006e 0x205438440378282 0xe4421c83970c2a) (w 0xa42aa8023083a 0x4fc0658819123a 0x1de40b980370b8a 0xb5c15a81030236)))) (q (q (q (w 0x2400a817f003a 0xd6400280110006 0x14013817f006e 0x4400a81730206) (w 0xb5c15a811b0ef2 0x8e004801d0006 0x8c289805f0eb5 0x7c01940238006)) (q (w 0xaa452f82bb0036 0x2fc0a381c30ee2 0x2474010820b14fe 0x22ac03580750c2a) (w 0x11b43dc813f1032 0x197c37c84b10d52 0x106420d86930d96 0x2400a8023083a))) (q (q (w 0x6e00280110006 0x2934289876b0c09 0x1b6c34c82c3005a 0x4400a86830d5a) (w 0x8c00180270012 0x96c2248034803f 0x13e41d5841310aa 0xa621f839109ee)) (q (w 0x79c016c47b08c5 0x152402583ef0a6a 0x3c4353837d10aa 0x18f433e86970d52) (w 0x13f428987ff0d2a 0x10f421f833d049a 0x3c04c8020806b 0x7c00d80350052))))) (q (q (q (q (w 0x240088015003a 0x8c0018005004e 0xc11b835a8013 0x167c09c40158012) (w 0x12d422383cb00ba 0x1c0414080670196 0x21b427d82690a2e 0xbb400a842109f2)) (q (w 0xc0028009046e 0xa6418040038022 0xbc0b6867b000b 0x108a004c5790b32) (w 0x4621e8441072a 0x153c12c81e70acd 0x5617f82fd036a 0x38a00dca2d0ae1))) (q (q (w 0x1ab200ec06b00f6 0x8200fc605051a 0x50c4a4806b136a 0x26741bc880c8047) (w 0xa64828a9e804f 0x184405987570d1d 0xd633b807b001e 0xf1c19f83930059)) (q (w 0x14e4220825d03ca 0xbf451e83010a6e 0x1ae414e86c70cae 0x18d2016c61107ee) (w 0x107c317841705be 0x1cfc382841d0e1a 0xd435c8677051a 0x16641968838806f)))) (q (q (q (w 0x84c15e89070ada 0xa3444082fd0422 0x106420d80370d4a 0x19dc37886c70cae) (w 0x9d201bc0350d72 0x1bfc2b6818d04a2 0x844109880d005e 0xfc41fa83910726)) (q (w 0x10fc44082fd0e16 0x1b1c32b802d087a 0xa3439f87050de2 0xd435c86110cee) (w 0xde36b8611006e 0x78c35284970571 0xa541b58009057e 0x195c10b873f12a2))) (q (q (w 0x1ae433b86f10d8e 0xfdc1fa83f1006a 0x112c4aa85728013 0xb4385895f0056) (w 0xdc3478035099e 0xee514870a8057 0xec015851d1341 0x133c016870b0576)) (q (w 0x11ca015c0350e1a 0xcb421e84410832 0xbf414a89070ada 0x195c10882130056) (w 0x19dc1be86f10d8e 0xd436b86b90c22 0x1a9424b81fc8057 0x1ae433b82bf03c6)))))))) (q (q (q (q (q (q (w 0xe54017402d806a 0xcb421e84410832 0xb417f403b86fa 0xd435c86770422) (w 0xbf42e9802a805b 0x195c2b682950602 0xb436386f10076 0x184401b868f0dae)) (q (w 0x12015c0350d72 0x242d040058426 0x1a3c002802b0e0a 0x1ae43088677006e) (w 0x24a002c6e5006a 0x3c0024009828e 0x1e4441a85ee800b 0x114002402b800a))) (q (q (w 0x1c343178107058a 0x7ec317402d8d4a 0xaa2016c6a5005a 0x20642f740358586) (w 0xa7c183802d0296 0x1ae415482bb0a8a 0x226421f402d806a 0x2ab40de839112be)) (q (w 0x1bcc0e4403592fa 0xb438682a90576 0x35403a8228805b 0xc7c09f8141043a) (w 0x195c57786b9057e 0xb438286f10d8e 0xb4559868e805b 0x1a9415582a90446)))) (q (q (q (w 0xb600281c303ae 0xb6016801d0281 0x21c1f688370265 0x40c06587390112) (w 0x2ec0a386e5005a 0x1403f807d0b36 0x14105806b0286 0x10c01a870c806f)) (q (w 0x171c10d81e70e0a 0xbfc03c8a6f0452 0x1b1c32b86a50542 0x51c18486b90de2) (w 0x75c372802d007e 0x9ec143828b051e 0x14106818304f2 0x1ae401b883f0286))) (q (q (w 0x1b5a01ac1470612 0x2344021c6a5022a 0xd4347879712be 0xb40818005107e) (w 0x11625787aa806b 0x4f436b87470365 0xb40028037006a 0x42436b40358bde)) (q (w 0xb401a80378c5e 0x8340c1806e806b 0x50c035803f00da 0x25a201fc0050d8e) (w 0x4f436b85e3081e 0xfe372802d007e 0x2b1c3a180cb0055 0xfc347879d00e6))))) (q (q (q (q (w 0xd400286f3053e 0xd3a015c02d0086 0x22d446588d5086e 0x220414e868f0e16) (w 0xd60bb80050602 0x28f41f688cb0e15 0x1c2a01fc6e5087a 0xfa025c8d5018a)) (q (w 0xbe4025803f882e 0xaec0158611006a 0xc0c35c40358dca 0x1b5a01ac2bb006a) (w 0x136372804b883a 0xe4c42a80451079 0x10f451e8391067a 0xd4386804d087e))) (q (q (w 0xac37286f10d8e 0xfc41b487ee806b 0x28f42a6854f067a 0x1844363843f087a) (w 0x116372804b0dca 0xd4126802b0e1a 0x1361df86a48097 0x1ae2027c2d905d6)) (q (w 0x2354385830311ee 0xd4025804f007e 0xd60158611005a 0x1d5c440828d0869) (w 0x1ae44c7868f01a2 0xac30880050606 0x1a3a01fc03512be 0x1844002898f149a)))) (q (q (q (w 0xaec01a895f0056 0xba40264035807e 0xfc01a86b905aa 0xa2413b403f805a) (w 0x1c343528045044a 0xac30880d1007e 0xac16980368057 0x2cc347802d0576)) (q (w 0xd435c402b8606 0x13ac352402b8056 0x1bcc08481150c5e 0x5d401686d7000a) (w 0x259402140358056 0xb401a80050056 0xae1e2832c800b 0xcf41f7825d0ecd))) (q (q (w 0xbf429c853503ca 0xd60d28206805b 0x199a01bc52d05f9 0x238201fc0b3116a) (w 0x106c3b840438586 0x116c3b240458832 0xe00180048097 0x92a002c8b71195)) (q (w 0x138c1dd404d89c6 0x14e271844a809f 0x24ba02ac4e30fa5 0x138c264405789c6) (w 0x17e27185a680b3 0x63a032c4e3118d 0x138c11f406789c6 0x1b627184fe80d3)))))) (q (q (q (w 0x1f12037c4e30799 0x1314290407389c6 0x1fe0bf855d0ab6 0x1a0a040c177069d) (w 0x186c34283ed1206 0xafc32a83008107 0x140c01b852d005e 0x137434640378a02)) (q (w 0x1a1422083910b42 0x64413a408587da 0x1a2445b408784ee 0x1d240a58adc8117) (w 0x20c434984410106 0x2361f686830d0a 0x79419f80370145 0x23dc29c85370372))) (q (w 0x1cb42fe836d00ee 0x106c348808d0cfe 0x10f4220808b1062 0x18e434383ed0d06) (w 0x20c09386890d02 0x378d0a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,114),(2,1139547610224885941),(3,8412526041763293757582),(4,544759209185834099065677291660),(5,12081004712),(6,98967590600794),(7,1425561),(8,15053106169082507100226),(9,2028458857761755621914343507148810),(10,117270416639048001968898082),(12,30225580753343826241011726),(13,12483526683),(14,1392655),(15,864774697379110967),(16,1425454),(17,15637749782),(18,1035927981598785704),(19,136905372786893),(20,16616688747295327807977961454347427846),(21,16617317561419301641822431885672923142),(22,1349336658593059352075972732727893606598508578),(23,15052993570294320398402),(25,66497856892333821558685842),(26,1040434330005020807),(27,977393281540186166),(29,15052993577442152562713),(31,127005874454574),(32,50031470288921),(33,9187451394952520015931),(34,117269494288334069109948482),(36,12549734415),(37,134702188298408),(38,837768498751094899),(39,116562393710707),(41,15436898419),(42,1117027412326383731),(43,6899902034917157068915),(44,76171514195260711850270835),(45,105565397712943),(47,1135044010798555251),(50,6936818044912748806259),(51,1121528811319795827),(52,842269348928299123),(54,76472675504797274000932979),(55,136903358824563),(57,6899902032168378056819),(63,9335137989766931775669),(64,1139547611030405301),(66,129756936192054),(67,88859811129698100147765288),(68,7969682573058819367055),(72,7674633752569162375303),(75,563016481593196636),(84,7969943783486608531592),(87,14161469587),(88,1080966727188471920),(89,1581239),(97,12282306713),(107,14462490561363849658374),(108,100617461899411),(110,1135009369000992782),(122,100615717068947),(142,8855279414832968810608),(148,284756435575738605669514952710),(149,12483526670),(172,1026921332435419304),(175,91819019944070),(176,94018043199622),(182,14905419600110310195234),(185,99515601338502),(188,1026926830463344808),(190,1121528812594897041),(192,23757373539),(196,544992183451983894),(197,4612231017211466883163),(201,10847144912192706764806),(213,132506654998697),(214,1035927981128999046),(238,9150666030035837517881),(252,3288653839),(256,12550856870),(258,846779546028269711),(278,11289668611578937106450),(280,1049465169229766826),(282,12282405011),(284,846779546430816403),(292,100608535552014),(297,112434676557185976996888658),(301,131953878499355),(311,436899197002932238),(312,12953264273),(328,102265051111446),(337,1080962878159519856),(343,517946396431958042),(357,594245071879327059109264850984),(371,130304208887976),(399,30225580753349874091950114),(403,127005338247303),(418,905332936777318548),(420,842269345706418231),(434,563003285842772027),(440,1121515066753458342),(446,6510305357),(449,98967590600842),(461,16107307089),(472,1522266157712302098),(485,12483526678),(514,139101979648157),(529,123315045737123898500644930),(533,2515266406971510306941989988876316),(534,4464621021529241034800),(574,1139540460647653546),(579,132506654941329),(582,9335043396581228634280),(583,102265050603547),(589,1117020816129196200),(613,9335174016363987919017),(620,15168135343),(629,8412566580757211185309),(643,1026919682631073959),(661,102265051127866),(665,8121000024),(680,8412557569709195894923),(682,100065759412247),(684,16174669997),(687,14351864145614343323654),(689,14499438098204019736582),(691,14315123789751604543522),(692,14942159955973048975366),(693,15089733908562725388294),(698,2271877479334687806636249575604240),(700,297135835857880420980431011864),(703,3186983),(715,12953297041),(718,1080944184179867760),(720,7584096344),(727,1085492868750647441),(729,1026919683100868776),(736,15089733908562725429258),(741,75264229273503114548084790),(765,1103484725191131290),(773,810742502202212376),(805,98967590600800),(812,16980517090),(829,123616834470152191827386402),(897,842269349062525062),(907,62128917135430),(913,6936818045460759527558),(914,6107389974),(918,125358889861273),(924,5792966772361025167496),(925,100617059246215),(928,1080949679992873053),(929,100615112966278),(931,6107389966),(934,544971292731129894),(939,3691192334),(940,6936818045462168944774),(942,16712007833),(945,139102986346675),(949,16712106137),(952,14315123807345938333762),(957,12550791334),(965,116560246309013),(966,10469769243),(969,128108541304966),(971,100617059377294),(975,16175014089),(976,16912711773),(984,544998782736703544),(990,15167873163),(992,66524816007216),(993,139104396001450),(996,3691192337),(998,139102985822269),(1000,517967838720778295),(1004,517946946456313882),(1018,139101174210713),(1021,563016481593032760),(1025,139104597278893),(1030,136905372786896),(1034,8892267458776856535065),(1036,213009),(1041,385050),(1044,62129655578721),(1045,131947905630289),(1048,68725987041368),(1050,180241),(1065,68725987041360),(1066,7584096348),(1071,1103450635431059547),(1085,16175169617),(1092,106115422724241),(1098,139104932790485),(1099,16711876725),(1108,1139536064882999453),(1109,6107389999),(1113,139102986281117),(1114,15503646895),(1115,136904500256972),(1116,136905372786904),(1125,139104932790453),(1128,842273747780214938),(1129,136905372663977),(1130,1139547609687883957),(1138,57128644878783260614418486),(1146,11745239179),(1148,15089733922307694616582),(1152,14942272563556993163270),(1154,35738087759897),(1155,122105197422654854925770786),(1156,102816485294234),(1161,1044962122311000233),(1165,127005338452137),(1166,1134986277444886544),(1167,6107144206),(1176,127005875363990),(1188,385046),(1189,3691372569),(1201,1026919682832433320),(1202,103366643802285),(1204,6510313489),(1209,842269349196808334),(1212,1116976276981891161),(1220,124257364729994),(1221,96218610016391),(1223,12282355881),(1229,16980123835),(1235,1085497817962438868),(1240,11745411211),(1242,128104850071694),(1247,128106460790951),(1251,11745214503),(1252,11744370703),(1256,229),(1264,12617998511),(1269,12282380441),(1270,132506722263211),(1276,544999334170386488),(1277,123615100178949695544115210),(1281,68915671624569631903293594),(1286,8412557571358731853959),(1294,517946396499173398),(1296,100617059377302),(1302,10469466139),(1308,8486322025257118032006),(1309,66526963793945),(1316,4966629423),(1320,94018513068170),(1327,8120967241),(1329,837770148085809267),(1335,14351864159359312551942),(1340,11745411087),(1341,106115020071065),(1342,12953297049),(1343,14351864157160289263626),(1353,53332421509149),(1366,16980517072),(1374,66524816048183),(1385,12550791183),(1388,130304678666394),(1394,6107291677),(1397,222849156487367541195838472207),(1403,128105386942614),(1404,102816082665614),(1405,102816619552937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1966182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe5c34684c50109 0x110434980370d0a 0x1a0a01bc68507da 0xdc34283ed1062) (w 0x23c02e815e806f 0x1a02ec20d0122 0xc407f4007936a 0xfe02d803e80ef)) (q (w 0xc8a02dc1150fb1 0x2744396408393a2 0x22e4e888b6810b 0x16ca046c9d11151) (w 0x27444b1409393a2 0x2764e88a028133 0x56204fc9d11419 0x27442a840a193a2))) (q (q (w 0x2964e885ae8147 0x5e2055c9d109d5 0x274428340ad93a2 0x164e88004816b) (w 0x802003c9d1000d 0x27b4489409f813e 0x1afa05bc4891236 0x12e42ae84170822)) (q (w 0x1afa05ec30f061a 0x2f4365830d06ca 0x2f44f08696817b 0x2e48d800a817b) (w 0x3062ac81d705ae 0xc060805b0d2d 0x1afc36080bd0576 0x107c084841280b7)))) (q (q (q (w 0xc3c02d86210d7e 0x2924334405b8d82 0x16e186830b00b6 0x2f618783110fa1) (w 0x306186830b1491 0x137a05ec0bd0005 0x2f434b81d70462 0xe2205ec05b04d6)) (q (w 0x2f41c8830d0616 0xc2c1888466817b 0x1b0c05e8669031a 0x27241c7405b80b6) (w 0xc44186830b08ce 0x1c5c36040bd8d86 0x16c362830d0616 0x2f4060866880b7))) (q (q (w 0x31653c8142817b 0xc341858a79071d 0x19a402d86810346 0x50202dc0bd0182) (w 0x27ea05ec0750226 0x1702060c05b019a 0x30409f8143021e 0x1ac4300803b017a)) (q (w 0x31e02d86af0c82 0x1c0c04982d70471 0x24e15a82b712e6 0x32628085030595) (w 0x112071c0070a85 0xe54072c0bd14fe 0x39e02d8441087a 0x3be4c487bd00ad))))) (q (q (q (q (w 0x3c62a181bd0401 0x15c48482db0705 0xd408e8069056e 0x1a8a01ac0b103ae) (w 0x16c0724069943a 0x39602d85688163 0x10aa079c05b0ad5 0x16c3b840f780b6)) (q (w 0xbe02d802e81f3 0x158a080c05b0abd 0x16c480410780b6 0x44e02d88f88217) (w 0x29fa08bc05b0845 0x16c537411980b6 0x47602d8aea8237 0x4a00cc05b0031))) (q (q (w 0x16c18f401380b6 0x48602d8578823f 0xea008c05b0021 0x16c014403b80b6) (w 0x602d80008053 0x112016c05b0059 0x16c015404580b6 0x16e093848e8057)) (q (w 0x17ea01fc0b3007d 0x4642b341238096 0x194c37686a3057a 0x2ec018859c824b) (w 0xc60a380fb01fe 0x2ee02280750201 0xbac46a842f0009 0x21c22f84e6800b)))) (q (q (q (w 0x21e113828704ea 0x3fe07784690ef5 0x9e013808b1171 0x22e05b805309b1) (w 0x2a044ca510111 0x1f0c25c805308fa 0x1fa005c55903ae 0x28a03fc2eb011a)) (q (w 0x3cc01d408d91a2 0x33431c8687016f 0x2f44a4894b019e 0x1e408780f2819b) (w 0xec0608143027e 0x49e05e86390d0e 0x165c2f485d9016d 0x4fc03c80c7021e))) (q (q (w 0x3443e48757051a 0x4b607480bd024e 0x20d400f85970bc9 0x3a409685550d06) (w 0x17c0338058825b 0x2b44cd820d02ee 0x7c010806b0db2 0x25240a183cb0526)) (q (w 0x7e07485550d06 0x189c30b810f016d 0x1d5c020813f00f2 0x7c05e812701a2) (w 0x272413c401f825a 0x49c01080d10eae 0x27240104041819a 0x1a0c4a4814304f2)))))) (q (q (q (q (q (w 0x3a400f80410aaa 0x6dc05c80ec803f 0x43408d80290ade 0x1d6434c805b120a) (w 0xfc415d81e50342 0x4c18082fd018a 0x2cc35686450d9e 0xfd408b40138206)) (q (w 0xafc36d80150022 0x1b3c311811d000a 0x191403a80f30202 0x75400e401580f2) (w 0x8d40af801500b6 0x3940b681df0142 0x1ac3cb86450d9e 0xa7436c8299052a))) (q (q (w 0x50c03a80790026 0x68405986ad027e 0xc00f89490042 0x188c0468698802b) (w 0x254082810d02be 0x4fc08181a1002a 0x840a1806b0f2e 0x56001801f1292)) (q (w 0xa653183e306e1 0x1b6400a82010506 0x1d403c8013053a 0x25240a1813f0042) (w 0xc00f80b30d5a 0x1ec41c980f68027 0x28ec2208a5f0ff6 0x3a436c8979053a)))) (q (q (q (w 0x4436d40158d9e 0x542a0800507da 0x1a6400d805b0226 0x5ec14082330096) (w 0x1ab432286cf02ee 0x32c001801f0166 0x10fa002c013019e 0x561c9838b06ce)) (q (w 0x20ac26e8ad9013d 0xe2c15d87230722 0x44402382fd0d32 0x1b3c01580eb007a) (w 0x33c05986ad0c8a 0x4201ec13d0206 0x2b6436d86990226 0x137c249800d098e))) (q (q (w 0xe4440a86d909ba 0xf42d084410daa 0x40c09e8005002a 0x2cc35686450d9e) (w 0x4c0678003003e 0xe4455686da800b 0x168422080110daa 0x232c246400d8d9e)) (q (w 0x105c212801d0db6 0xe4c17e843f0576 0xfb44bc802b01d6 0x8451080c1001a) (w 0x140a0882300ea 0x1ab400980cb019e 0x2cc07486cf0c8a 0x402002c003003e))))) (q (q (q (q (w 0x50c09f8079021e 0x139a006c0bd0182 0x56c0ae865b112e 0xdf401d80f9001a) (w 0xfd41f883f707da 0x1c9403c80008023 0x882009c0bd0286 0x161c08a88ab1032)) (q (w 0x3ac08080010602 0x13941d78013019e 0x5ac326882909ce 0x1134228816902ce) (w 0x9ac0088453089e 0xe1c2304001817a 0x203420686eb0282 0x14cc37684e50dea))) (q (q (w 0xe44229844f089a 0x197c55686528023 0x4401d80f9001a 0x110420c8391072a) (w 0x4418843d0b42 0x2cc002837d018e 0x60748003003e 0x247c002c0790251)) (q (w 0x140a0400d8212 0x2941fd88b8800b 0x94417e4011901a 0xa2009c22d052a) (w 0xc0d189310402 0x62014c00f003f 0x42fb8609042e 0x9c307402b80f6)))) (q (q (q (w 0xfc00f80210056 0x182a00fc0010052 0x40c2ff817d11a2 0x1402183bd0bea) (w 0x175430788d3001a 0x21541ca83ed0242 0x1074429883112d2 0x182405986010a52)) (q (w 0x183a013c37d0bee 0x132a014c6150cb2 0x1014305402b81e2 0x225401583350106) (w 0x10641f685f50242 0x21542d080811526 0x185401484cf072e 0x1814304837d004e))) (q (q (w 0x1ba013c0530a52 0x100c3c983eb015e 0x3c070873b0eba 0x4001801f004e) (w 0x3f447a8038803f 0x13c3a1831b079e 0x132013c73b015e 0x1e2c13087430146)) (q (w 0xccc18d8345014e 0x27ac39d802707d6 0x30c070800f0006 0x3c0708930804f) (w 0x3d42ce4027804e 0x2404884df00fa 0x24740a38061011e 0x105c00788030f42))))))) (q (q (q (q (q (q (w 0x2405a82828013 0x51c019400980aa 0x9843b187a1123a 0x364140823304be) (w 0xe441cc84170012 0x126c22085a1087a 0x9c1f684011262 0xc00780e10186)) (q (w 0x20c40144009803e 0x9e02986050b42 0x25c42984af10f5 0x184c3078029083a) (w 0x27e2015c0530c0a 0x10b433d8503052e 0xfbc017802b072e 0x17dc304860d004e))) (q (q (w 0x184c3028a5f06fa 0x7c0598601116a 0x7e00480010006 0x137456c8af70c15) (w 0x2344137839109be 0x17d408185ff0c1e 0x208c45582170196 0x1ec00c894915ca)) (q (w 0x18242fb801f0042 0x2cc00486050c02 0x6c401640098002 0x137c111847704ea) (w 0x2af43e082bb056a 0x152200cc391051e 0xa409084390a0a 0x13740298027095e)))) (q (q (q (w 0x18141be8609101a 0xe5c30783950722 0x222430080190c26 0x45408485ff0bea) (w 0xdf42fb86090206 0xe5c30786050bfa 0x1200fc3990baa 0x9e09f80058162)) (q (w 0x17dc3048395003e 0x38a00fc6050bfa 0x297c30988b31196 0x464010806b01f2) (w 0x182409f88230282 0x105c05e837d0bee 0x107c2fa83ed0786 0xce408080448053))) (q (q (w 0x103c1c4838b002e 0x18540148017821e 0x7c429843f0882 0x181430485f7017a) (w 0x2f400b401f8bfa 0x60c1478278802f 0x188c3fa820d0d5a 0xfe421284270db6)) (q (w 0xa61e185ad01f2 0x1c0c0a38a5100ed 0x1a64039862300ae 0x40408d8095020a) (w 0x1e409e85e50052 0x3c035807100ea 0xc0008009003e 0x3ca014c10307da))))) (q (q (q (q (w 0x354069802f008e 0xa40a180150716 0x10fc22080170786 0x47c0fc827a802b) (w 0x48c00340298456 0x25cc3ae876b136a 0x1ab401486990057 0x1c409e85e504e2)) (q (w 0xce436c838d00d6 0x40c00b801514be 0x4004801f001e 0x56220843f0006) (w 0xa6007806b0055 0x232c07d81470f41 0x1d743b5800704d2 0xae0078af9001e))) (q (q (w 0x3c01583490db1 0xc0008009003e 0xae22083ed087e 0x7c01582710d59) (w 0xae00180010012 0x151c27e855b0db5 0x8ac3ec84e90576 0x17941d8802b0d32)) (q (w 0x10fc1e184170006 0x34c06588190882 0x16ac0a0806b027e 0x6044e384648057) (w 0xd041c4840b04a6 0x214c0228a5f0672 0x4042dc85cd0056 0x34c035807501e6)))) (q (q (q (w 0x5409f814101aa 0x4004801f001e 0x110421f83c30006 0x23940eb806c802b) (w 0x41c06b402b882e 0xa9c3e684e88067 0x19f4019809b075e 0x4fc0a080790056)) (q (w 0x214c05e80170d26 0x7c00780150d06 0x110400180010012 0x196a00ac43f082e) (w 0x139c29784fd0ed6 0x55c0ae863904ea 0x1a7200bc00302b6 0x8ac16586f90016))) (q (q (w 0x1b3c273882910a6 0x59c0b583130d0e 0x1134228831502d2 0x5c00a8453089e) (w 0x3c21f84410786 0xc0008009003e 0x1dac42f86928017 0xdc34185cb1196)) (q (w 0x137425784df0006 0x2ab434940158d1a 0x1a0c00a86910316 0x400f84dd095e) (w 0xe5c34683910006 0x19f200ac0090016 0x7cc032801d0e8e 0x137400a817b03de)))))) (q (q (q (q (q (w 0xc00486830d1a 0x5600583970722 0x743a385590d45 0x5ec0f781f300ca) (w 0x6ac04c4017801e 0x7940eb81248057 0x1adc55e87c1018a 0x6bc138891b0332)) (q (w 0xac383839b0546 0x21a015c391001e 0xb406485870afe 0x1f040f285750442) (w 0x9c435b81dd157a 0x1bb432982a3035e 0x3c0fb87070736 0x189c00c861e805b))) (q (q (w 0x1ce430e86310c2e 0x6fc138898b02c2 0x177a00cc39109be 0x50408180190116) (w 0x144065891f0e8e 0x1c011823100d6 0xe641c9839109be 0x3c015802d0132)) (q (w 0x2f41cc8393072a 0x3ba003c397002e 0x2a4027401780a6 0x6618d800307d6) (w 0x6406f8a3914a1 0x126c3cf834706a6 0x660078177004a 0xa44035814700b9)))) (q (q (q (w 0x3c06580db0286 0xe440008009003e 0x172011c0030016 0x960a3817300fa) (w 0x1d1c06e818b0d4d 0x2141db83ea8057 0x23c4df8063134e 0x94015806b041a)) (q (w 0x121c257814700fe 0xe4426f8019064e 0x3c00a800b000e 0xc0008009003e) (w 0xabc29540238046 0xe1400e84150386 0x2c011801b0256 0x10f200dc003002a))) (q (q (w 0x3fc00d402387de 0xe4400784df0032 0x7c0058015000e 0x6600180090002) (w 0x17c40c584b90be5 0x2c25783990032 0x1403440198006 0x29ec01a81dd04b6)) (q (w 0x540038395001e 0xc0048001003e 0x6432986ed0736 0x32002c00b072e) (w 0x194c376862d0e82 0x39c1f780f8801b 0x15d40c4801b8232 0x1bf455e87c103ca))))) (q (q (q (q (w 0x3453d80050d6e 0x6438386ed0ca6 0x3c0fb8007049a 0xe5c0008009003e) (w 0x2c1cc8393072a 0x160018015017a 0xba003c0bd0035 0x43c07980bb0046)) (q (w 0x1c0a1813f00f2 0xe5c38386ed0ca6 0x137405e8393072a 0x540058391000a) (w 0x147c25d8082800b 0x100c46982e70ed6 0x7c007880d0462 0x137c24880010012))) (q (q (w 0xc1c884dd000a 0xe5401340078016 0x50c06580308033 0x40c12d80570052) (w 0x1bb4329800d0032 0x1420180070736 0x4004801f001e 0x540058395072e)) (q (w 0x3fc00b40058006 0x1e415839109be 0x50415781c30039 0xafc0d88574801b) (w 0x2af43e0874d057a 0x26c405f80888033 0x8c40d682e7041a 0x1b6420188d3101a)))) (q (q (q (w 0x51c35680190122 0x8ac0068a2d14fa 0x137426f80070d32 0x1b3c322882b0bca) (w 0xe5c1cc8015000a 0x3c0fb800b0722 0xc0008009003e 0x1608a800c8003)) (q (w 0x70c15582230501 0x1d1c392801d0196 0x1b340028685022a 0x434d80010006) (w 0xb1c32c86e8800b 0x42c483829505fa 0x440298143019e 0x3c37185e70c0e))) (q (q (w 0xc0fb8217042a 0x2cc35786dd0c92 0x192a003c0010d9a 0x844c780ab12ca) (w 0x43c688d1000e 0x1e00281410206 0x2bec32581cb0139 0x64a005c8d10013)) (q (w 0x14d4273820308be 0xadc00985030386 0xaec2c0858f120e 0xa7406782fd0216) (w 0x8400782130c0e 0x1c37381430016 0x504081878d021e 0x1b3436e86490006)))))))) (q (q (w 0x1abc1358005053e 0x82003c0010166 0x1e3446882490012 0x1c00080050206) (w 0x1ec02440078282 0x24a003c005000e 0x6640d280ab040a 0x189408180170ef6)) (q (w 0x84569891f0282 0x3c30340098d9a 0x1a1400481f71296 0x140008003000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h88 h92 h95 h97 h103 h109 h112 h117 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u107 := (R (R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111) u112 112)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u43 := (R u107 Z2170 107)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1966182 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u107 Z2258 107),Z3925⟩,⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2665,Z4036⟩,⟨(R Z617 u92 92),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2968,Z4156⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z3505,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1205,Z2339,Z3947⟩,⟨(R u1 Z424 1),Z1453,(R u117 Z2733 117),Z4059⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1742 98),Z3010,(R (R Z667 u79 79) u109 109)⟩,⟨Z960,Z2056,Z3644,Z960⟩⟩,⟨⟨(R u1 Z206 1),Z1274,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3987⟩,⟨Z498,Z1503,(R u117 Z2788 117),(R Z4085 u112 112)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1813 34),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1021 u88 88) u92 92),(R u34 Z2125 34),Z3813,(R (R Z1021 u88 88) u92 92)⟩⟩,⟨⟨Z287,(R u82 Z1322 82),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4016⟩,⟨(R u107 Z548 107),Z1538,(R (R Z2911 u88 88) u128 128),(R Z4135 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3318,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1077 18),(R u111 (R u107 Z2201 107) 111),Z3903,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z2275 u112 112),Z3932⟩,⟨Z384,Z1397,Z2680,Z4043⟩,⟨(R u15 Z622 15),(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z2989,Z4164⟩,⟨Z926,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3546,Z926⟩⟩,⟨⟨(R u65 Z128 65),Z1247,Z2345,Z3954⟩,⟨(R u65 Z441 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4064⟩,⟨Z681,(R u39 Z1765 39),Z3071,Z681⟩,⟨Z964,(R (R Z2062 u103 103) u112 112),Z3703,Z964⟩⟩,⟨⟨(R u65 Z225 65),Z1285,(R u117 Z2525 117),(R Z3999 u112 112)⟩,⟨(R Z511 u66 66),Z1515,Z2795,Z4099⟩,⟨Z815,(R u98 Z1829 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z815⟩,⟨(R Z1048 u53 53),(R u98 Z2145 98),Z3847,(R Z1048 u53 53)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),Z2624,Z4020⟩,⟨Z565,Z1542,(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4140 u112 112)⟩,⟨(R u18 Z896 18),(R u34 Z1917 34),Z3325,(R u18 Z896 18)⟩,⟨(R u18 Z1094 18),(R u111 (R u107 Z2214 107) 111),Z3910,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨Z88,Z1184,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3937⟩,⟨(R Z404 u88 88),Z1403,Z2690,Z4048⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1669 1) 34),Z2994,(R u15 Z632 15)⟩,⟨Z940,Z2011,Z3602,Z940⟩⟩,⟨⟨Z172,Z1260,(R (R Z2376 u109 109) u112 112),Z3959⟩,⟨(R u65 Z449 65),Z1490,Z2767,Z4071⟩,⟨Z713,(R u107 Z1792 107),Z3091,Z713⟩,⟨(R u18 Z971 18),(R Z2086 u43 43),Z3745,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),(R u34 (R u18 Z2560 18) 34),Z4006⟩,⟨(R u15 Z518 15),Z1528,(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4126 u109 109)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1840 98),Z3220,(R (R Z826 u79 79) u112 112)⟩,⟨(R u117 Z1058 117),(R u98 Z2154 98),Z3866,(R u117 Z1058 117)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1355,(R (R Z2642 u119 119) u123 123),Z4027⟩,⟨(R (R Z590 u16 16) u140 140),Z1548,Z2948,Z4147⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),Z3424,(R u82 Z902 82)⟩,⟨(R u82 Z1119 82),Z2236,Z3916,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2330,Z3943⟩,⟨(R u1 Z417 1),Z1411,Z2696,(R Z4055 u109 109)⟩,⟨Z643,(R u98 Z1735 98),Z3001,Z643⟩,⟨Z950,(R u39 Z2020 39),Z3635,Z950⟩⟩,⟨⟨(R Z190 u66 66),Z1267,Z2446,Z3983⟩,⟨(R Z484 u2 2),(R (R Z1499 u95 95) u125 125),(R u117 Z2781 117),Z4076⟩,⟨Z722,(R u34 Z1801 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z722⟩,⟨(R u18 Z983 18),(R u107 Z2106 107),Z3774,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R u98 (R u82 Z2586 82) 98),Z4012⟩,⟨Z541,Z1533,(R (R Z2906 u119 119) u128 128),(R Z4131 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1854 39),(R (R Z3225 u125 125) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u117 Z1065 117),(R u98 Z2163 98),Z3898,(R u117 Z1065 117)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2652,Z4032⟩,⟨Z613,Z1617,(R (R Z2961 u123 123) u125 125),Z4151⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z3493,(R u82 Z909 82)⟩,⟨Z1135,(R Z2247 u43 43),Z3921,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u107 Z2259 107),Z3926⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2670,(R Z4040 u109 109)⟩,⟨Z618,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),Z2969,Z4157⟩,⟨Z917,(R u39 Z1959 39),Z3517,Z917⟩⟩,⟨⟨(R u65 Z125 65),Z1235,Z2341,(R Z3951 u109 109)⟩,⟨(R u1 Z426 1),Z1455,(R u117 Z2745 117),Z4061⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3015,(R (R Z668 u79 79) u109 109)⟩,⟨Z961,(R (R Z2058 u103 103) u112 112),Z3651,Z961⟩⟩,⟨⟨(R u1 Z207 1),Z1277,Z2488,Z3988⟩,⟨Z501,Z1504,(R u117 Z2789 117),Z4091⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1826 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1023,(R u34 Z2128 34),Z3816,Z1023⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4017⟩,⟨(R u107 Z554 107),Z1539,Z2912,(R Z4137 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z3319,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1081 18),(R u111 (R u107 Z2203 107) 111),Z3904,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2281,Z3933⟩,⟨(R Z400 u88 88),Z1399,Z2681,Z4044⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2990,Z4165⟩,⟨Z934,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3553,Z934⟩⟩,⟨⟨(R u65 Z130 65),Z1248,Z2354,Z3955⟩,⟨(R u65 Z443 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R u117 Z2751 117) u125 125),Z4065⟩,⟨(R (R Z694 u16 16) u142 142),(R Z1770 u43 43),Z3085,(R (R Z694 u16 16) u142 142)⟩,⟨Z966,Z2064,Z3706,Z966⟩⟩,⟨⟨(R u65 Z226 65),Z1286,(R Z2538 u97 97),(R Z4000 u112 112)⟩,⟨Z512,Z1516,Z2799,Z4101⟩,⟨Z817,(R u98 Z1836 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z817⟩,⟨Z1051,(R u98 Z2148 98),Z3848,Z1051⟩⟩,⟨⟨Z300,Z1341,Z2630,(R Z4024 u109 109)⟩,⟨Z575,Z1545,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4141⟩,⟨(R u18 Z898 18),(R u34 Z1922 34),Z3327,(R u18 Z898 18)⟩,⟨(R u82 Z1107 82),(R (R u107 Z2220 107) u123 123),Z3912,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1187,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3938⟩,⟨(R Z405 u88 88),Z1404,Z2691,Z4049⟩,⟨(R u15 Z633 15),(R u34 Z1721 34),Z2995,(R u15 Z633 15)⟩,⟨Z941,(R u39 Z2013 39),Z3613,Z941⟩⟩,⟨⟨Z184,Z1262,(R (R Z2377 u109 109) u112 112),Z3960⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),Z2768,Z4072⟩,⟨Z719,(R (R Z1795 u97 97) u103 103),(R (R (R Z3092 u59 59) u64 64) u188 188),Z719⟩,⟨(R u18 Z972 18),(R Z2088 u43 43),Z3756,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),(R u34 (R u18 Z2561 18) 34),Z4009⟩,⟨(R u15 Z524 15),Z1529,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4127 u109 109)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1841 98),Z3221,(R (R Z827 u79 79) u112 112)⟩,⟨(R u117 Z1059 117),(R u98 Z2157 98),Z3868,(R u117 Z1059 117)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1362 u31 31) u155 155),(R (R Z2645 u119 119) u123 123),Z4028⟩,⟨Z596,Z1551,Z2958,Z4148⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z3445,(R u82 Z903 82)⟩,⟨(R u82 Z1120 82),Z2240,Z3917,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1197,Z2331,Z3944⟩,⟨(R u1 Z420 1),Z1412,Z2697,(R Z4056 u112 112)⟩,⟨Z650,(R u98 Z1736 98),Z3003,Z650⟩,⟨Z951,(R u39 Z2021 39),Z3637,Z951⟩⟩,⟨⟨(R Z191 u66 66),Z1268,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3984⟩,⟨Z486,Z1500,(R u117 Z2782 117),Z4077⟩,⟨Z723,(R u34 Z1802 34),Z3111,Z723⟩,⟨(R u82 Z999 82),(R (R Z2115 u97 97) u109 109),Z3793,(R u82 Z999 82)⟩⟩,⟨⟨Z244,(R u18 Z1305 18),(R u98 (R u82 Z2587 82) 98),Z4013⟩,⟨(R u107 Z542 107),Z1534,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4132 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1867 39),(R (R Z3226 u125 125) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u117 Z1069 117),Z2166,Z3900,(R u117 Z1069 117)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2655,Z4033⟩,⟨(R Z614 u92 92),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2964 u123 123) u125 125),Z4152⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z3495,(R u82 Z910 82)⟩,⟨(R (R Z1150 u31 31) u151 151),(R u107 Z2252 107),Z3922,(R (R Z1150 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1167,Z2265,(R Z3930 u109 109)⟩,⟨(R (R Z377 u16 16) u136 136),(R (R Z1393 u95 95) u123 123),Z2678,(R Z4041 u112 112)⟩,⟨(R u15 Z619 15),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2971,Z4162⟩,⟨Z922,(R u39 Z1962 39),Z3524,Z922⟩⟩,⟨⟨(R u65 Z126 65),Z1236,Z2343,(R Z3952 u112 112)⟩,⟨(R u65 Z437 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4062⟩,⟨(R (R Z670 u79 79) u109 109),Z1746,Z3016,(R (R Z670 u79 79) u109 109)⟩,⟨Z962,(R (R Z2059 u103 103) u112 112),Z3661,Z962⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R Z2511 u53 53),(R Z3997 u109 109)⟩,⟨(R Z509 u66 66),Z1510,Z2793,Z4095⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1827 98),Z3177,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1025,(R u34 Z2131 34),Z3823,Z1025⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1331 82),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4018⟩,⟨(R u107 Z558 107),Z1540,(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4138 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z3321,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1087 18),(R u111 (R u107 Z2207 107) 111),(R Z3908 u109 109),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2283,Z3934⟩,⟨(R Z402 u88 88),Z1400,Z2682,Z4046⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1666 1) 34),Z2991,Z4166⟩,⟨Z935,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3559,Z935⟩⟩,⟨⟨Z139,Z1256,Z2374,Z3957⟩,⟨(R u65 Z446 65),Z1478,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z4069 u109 109)⟩,⟨Z701,(R u107 Z1780 107),Z3086,Z701⟩,⟨Z967,Z2070,Z3725,Z967⟩⟩,⟨⟨(R u65 Z227 65),Z1288,(R u34 (R u18 Z2551 18) 34),Z4001⟩,⟨(R u15 Z513 15),Z1525,Z2805,(R (R Z4124 u109 109) u112 112)⟩,⟨Z820,(R u98 Z1837 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z820⟩,⟨(R u117 Z1053 117),(R u98 Z2151 98),Z3849,(R u117 Z1053 117)⟩⟩,⟨⟨(R u15 Z305 15),Z1344,Z2636,(R Z4025 u112 112)⟩,⟨(R (R Z586 u16 16) u140 140),Z1546,Z2946,Z4145⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),Z3328,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1108 82),Z2223,Z3914,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3939⟩,⟨Z406,Z1406,Z2692,Z4050⟩,⟨(R u15 Z634 15),(R u34 Z1724 34),Z2997,(R u15 Z634 15)⟩,⟨Z948,(R u39 Z2016 39),Z3632,Z948⟩⟩,⟨⟨Z185,Z1264,(R (R Z2378 u109 109) u112 112),Z3981⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),(R Z2776 u53 53),Z4073⟩,⟨Z720,Z1799,(R (R (R Z3093 u59 59) u64 64) u188 188),Z720⟩,⟨(R u18 Z981 18),(R u107 Z2093 107),Z3765,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),(R u98 (R u82 Z2577 82) 98),Z4010⟩,⟨(R u15 Z529 15),Z1530,(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4129 u109 109)⟩,⟨(R (R Z828 u79 79) u112 112),Z1850,Z3223,(R (R Z828 u79 79) u112 112)⟩,⟨Z1063,(R u98 Z2158 98),Z3895,Z1063⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z606,Z1552,(R (R Z2959 u123 123) u125 125),Z4149⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3488,(R u82 Z906 82)⟩,⟨(R u82 Z1121 82),Z2241,Z3918,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1200,Z2332,Z3945⟩,⟨(R u1 Z421 1),Z1413,Z2699,Z4057⟩,⟨Z652,(R u98 Z1739 98),Z3004,Z652⟩,⟨Z952,Z2025,Z3639,Z952⟩⟩,⟨⟨Z194,Z1271,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3985⟩,⟨Z492,Z1501,(R u117 Z2783 117),Z4078⟩,⟨(R u15 Z735 15),(R u34 Z1810 34),(R (R Z3118 u123 123) u128 128),(R u15 Z735 15)⟩,⟨(R u82 Z1000 82),Z2117,Z3794,(R u82 Z1000 82)⟩⟩,⟨⟨Z275,(R u18 Z1306 18),Z2594,Z4014⟩,⟨Z546,Z1535,(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z4133 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1877 u53 53),(R (R Z3227 u125 125) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1070,(R u111 (R u107 Z2197 107) 111),Z3901,Z1070⟩⟩,⟨⟨Z329,Z1381,Z2656,Z4034⟩,⟨(R Z615 u92 92),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2965,Z4154⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3496,(R u82 Z912 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u107 Z2253 107),Z3923,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1176 u88 88) u95 95),Z2269,(R Z3931 u112 112)⟩,⟨Z380,Z1395,Z2679,Z4042⟩,⟨(R u15 Z621 15),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2977,Z4163⟩,⟨Z924,(R u39 Z1965 39),Z3545,Z924⟩⟩,⟨⟨(R u65 Z127 65),Z1239,Z2344,Z3953⟩,⟨(R u65 Z440 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4063⟩,⟨Z671,(R u39 Z1752 39),Z3017,Z671⟩,⟨Z963,(R (R Z2061 u103 103) u112 112),Z3697,Z963⟩⟩,⟨⟨(R u1 Z212 1),Z1282,(R Z2513 u53 53),(R Z3998 u109 109)⟩,⟨(R Z510 u66 66),Z1513,Z2794,Z4097⟩,⟨Z814,(R u98 Z1828 98),Z3196,Z814⟩,⟨(R Z1046 u53 53),(R u34 Z2134 34),Z3842,(R Z1046 u53 53)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4019⟩,⟨(R Z559 u79 79),Z1541,(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4139 u112 112)⟩,⟨(R u18 Z893 18),(R u34 Z1910 34),Z3323,(R u18 Z893 18)⟩,⟨(R u18 Z1089 18),(R u111 (R u107 Z2209 107) 111),(R Z3909 u112 112),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1181 u95 95) u119 119),Z2285,Z3936⟩,⟨(R Z403 u88 88),Z1401,Z2683,Z4047⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1668 1) 34),Z2992,Z4167⟩,⟨Z936,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3560,Z936⟩⟩,⟨⟨Z141,Z1259,Z2375,Z3958⟩,⟨(R u65 Z447 65),Z1479,Z2753,(R Z4070 u112 112)⟩,⟨Z702,(R u107 Z1781 107),Z3087,Z702⟩,⟨Z970,Z2083,Z3726,Z970⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z4005⟩,⟨(R u15 Z517 15),Z1527,Z2859,(R Z4125 u109 109)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1839 98),(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R Z825 u79 79) u112 112)⟩,⟨Z1057,(R u98 Z2152 98),Z3854,Z1057⟩⟩,⟨⟨(R u15 Z308 15),Z1349,(R (R Z2641 u119 119) u123 123),Z4026⟩,⟨(R (R Z588 u16 16) u140 140),Z1547,Z2947,Z4146⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),Z3412,(R u82 Z901 82)⟩,⟨(R u82 Z1109 82),Z2235,Z3915,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1191,Z2329,Z3941⟩,⟨(R u1 Z411 1),Z1407,Z2693,Z4051⟩,⟨Z637,(R u34 (R Z1729 u2 2) 34),Z2998,Z637⟩,⟨Z949,(R u39 Z2019 39),Z3633,Z949⟩⟩,⟨⟨Z186,Z1265,(R (R Z2379 u109 109) u112 112),Z3982⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R Z2778 u53 53),Z4075⟩,⟨Z721,(R u34 Z1800 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z721⟩,⟨(R u18 Z982 18),(R u107 Z2094 107),Z3773,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),(R u98 (R u82 Z2583 82) 98),Z4011⟩,⟨(R Z536 u43 43),Z1532,Z2897,(R Z4130 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R (R Z3224 u125 125) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u117 Z1064 117),(R u98 Z2160 98),Z3896,(R u117 Z1064 117)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2647,Z4031⟩,⟨(R Z612 u92 92),Z1606,(R (R Z2960 u123 123) u125 125),Z4150⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3489,(R u82 Z907 82)⟩,⟨Z1129,Z2242,Z3920,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1202,Z2333,Z3946⟩,⟨(R u1 Z423 1),Z1447,(R u117 Z2732 117),Z4058⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1740 98),Z3007,(R (R Z666 u79 79) u109 109)⟩,⟨Z953,Z2053,Z3641,Z953⟩⟩,⟨⟨(R u1 Z205 1),Z1273,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3986⟩,⟨Z497,Z1502,(R u117 Z2787 117),(R Z4083 u109 109)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1811 34),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3810,(R u82 Z1012 82)⟩⟩,⟨⟨Z276,(R u82 Z1319 82),Z2598,Z4015⟩,⟨(R u107 Z547 107),Z1536,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z4134 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1888 117),Z3317,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1076,(R u107 Z2200 107),Z3902,Z1076⟩⟩,⟨⟨Z332,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2664,Z4035⟩,⟨(R Z616 u92 92),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2966,Z4155⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),Z3498,(R u82 Z914 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u107 Z2257 107),Z3924,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
