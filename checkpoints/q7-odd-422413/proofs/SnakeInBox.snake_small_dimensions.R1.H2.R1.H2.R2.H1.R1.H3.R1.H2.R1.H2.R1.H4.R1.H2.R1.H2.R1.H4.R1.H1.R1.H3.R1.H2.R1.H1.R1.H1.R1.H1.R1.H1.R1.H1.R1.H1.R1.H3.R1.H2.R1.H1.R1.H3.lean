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
private def s2082559 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 5369282574) (lf 139104933028053)) (node (lf 1171471) (lf 92487031319405306755432466) (lf 119311441748119) (lf 3309875)) (node (lf 118207768879239) (lf 32439015923739) (lf 121510733455517) (lf 117657945423896)) (node (lf 213006) (lf 1745101) (lf 8855486620552901755048) (lf 133052584837166))) (node (node (node (lf 10134560903) (lf 16912449637) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 114912656949392) (lf 136905641238745)) (node (lf 1187857) (lf 1482805) (lf 66526963769429) (lf 3162451)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 6510313552) (lf 10469531676)) (node (lf 1466531) (lf 5436416071) (lf 13429788191944442740780) (lf 105565599039546))) (node (node (lf 110512261111943) (lf 3154460686) (lf 133605361377491) (lf 139104664527037)) (node (lf 10403094675) (lf 31339772698647) (lf 1117012018962432152) (lf 3277173)) (node (lf 50031738707979) (lf 139100906021045) (lf 1892455) (lf 12483584058)) (node (lf 1026919682631073954) (lf 15638012041) (lf 132507057856721) (lf 12885729344))) (node (node (lf 10403029131) (lf 12953428113) (lf 14295916693) (lf 3350935)) (node (lf 1237015) (lf 35737953558553) (lf 14698569883) (lf 119856431841296)) (node (lf 88521223397525) (lf 4362567736) (lf 66527500755017) (lf 16241680498)) (node (lf 127005338427527) (lf 7315628109) (lf 134156727763122) (lf 119861129461846)))) (node (node (node (node (lf 1204363) (lf 16107044960) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 7583965261) (lf 9298276040563618513076)) (node (lf 139279) (lf 102816485367955) (lf 14430134471) (lf 3350935)) (node (lf 819738705199775878) (lf 32438948806682) (lf 139103053717661) (lf 15369175064)) (node (lf 106113677893785) (lf 1630279) (lf 15906660523) (lf 105565330604086))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 50033618231379) (lf 16712007896)) (node (lf 43981606060040) (lf 7852204085) (lf 66526963769369) (lf 3211609)) (node (lf 972865490711117960) (lf 68723570860061) (lf 13060808269526108487714) (lf 10469810204)) (node (lf 827437) (lf 5436416009) (lf 16980484301) (lf 12483035194))) (node (node (lf 756688309946753158) (lf 11745452175) (lf 1089988771796639890) (lf 139104597409980)) (node (lf 14161207443) (lf 30790016974870) (lf 51133398278171) (lf 3187075)) (node (lf 102814874558603) (lf 106115557138589) (lf 57181517430822) (lf 14362632278)) (node (lf 30239724199943) (lf 6107521035) (lf 1990771) (lf 133053792796736))) (node (node (lf 11476787339) (lf 16174817449) (lf 16443482325) (lf 3277077)) (node (lf 3691192343) (lf 35737953542169) (lf 53332555817045) (lf 126453501706256)) (node (lf 103914386186389) (lf 12953559201) (lf 108807456308923179341512744) (lf 16912769148)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 66528306159701) (lf 126458199326806)))) (node (node (node (node (lf 1105927) (lf 15435874405) (lf 1105927) (lf 1105927)) (lf 11611234443) (lf 7583965201) (lf 2039929)) (node (lf 3154239495) (lf 133603213631667) (lf 1777753) (lf 3260741)) (node (lf 48932092846103) (lf 103366643826858) (lf 1135028616763703452) (lf 136349643374616)) (node (lf 105563922071696) (lf 5839052807) (lf 15839543466) (lf 12214599734))) (node (node (node (lf 13356032135) (lf 136355683172466) (lf 13356032135) (lf 13356032135)) (lf 1941677) (lf 50033618214931) (lf 68727329366077)) (node (lf 1204243) (lf 16443154611) (lf 136903762043081) (lf 3309923)) (node (lf 3959660571) (lf 68723839311917) (lf 827491) (lf 133051376877596)) (node (lf 1417379) (lf 14027399367) (lf 139104396091565) (lf 131953878499386))) (node (node (lf 1812045835) (lf 11745468561) (lf 6241820755) (lf 1139544861982818492)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 50583642390554) (lf 9663963152)) (node (lf 120409073868939) (lf 139101174472861) (lf 127558852821190) (lf 1335392)) (node (lf 100617059377319) (lf 14698504331) (lf 63779392602162) (lf 14630469699))) (node (node (lf 13624500363) (lf 1080959579624636560) (lf 48934106587159) (lf 3227941)) (node (lf 5838659603) (lf 66524816023577) (lf 68725718605853) (lf 138548129792016)) (node (lf 6936696433977169445004) (lf 680003) (lf 132506789404873) (lf 11677491246)) (node (lf 2751782921) (lf 15906611405) (lf 112434676543674628493180980) (lf 138552827412566)))) (node (node (node (node (lf 2617368583) (lf 16241279077) (lf 2617368583) (lf 2617368583)) (lf 12550758539) (lf 53331750363153) (lf 66528238960728)) (node (lf 96216999387271) (lf 8929061901273753084066) (lf 66526963769431) (lf 3342663)) (node (lf 88520954929289) (lf 102816283967642) (lf 1786070) (lf 95667980976156)) (node (lf 417827) (lf 127008023044231) (lf 1941613) (lf 131953610063926))) (node (node (lf 9740205152083657170950) (lf 1433647) (lf 102158438002440724053245970) (lf 68727262249020)) (node (lf 3422773267) (lf 1098981675319574676) (lf 136903761928345) (lf 3195245)) (node (lf 6107127827) (lf 106115557187757) (lf 1876195) (lf 11678277678)) (node (lf 1876137) (lf 14564335817) (lf 62129655578704) (lf 12885450816))) (node (node (lf 2885902347) (lf 16174669993) (lf 7852499029) (lf 3227907)) (node (lf 117108525703317) (lf 100617260679318) (lf 14832853147) (lf 102264245534736)) (node (lf 981886983818403978) (lf 9298023808194401697964) (lf 127008761233574) (lf 15436374118)) (node (lf 127005875314855) (lf 6241755211) (lf 134706483585203) (lf 16107044931))) (node (node (lf 95117487743115) (lf 32439284424723) (lf 48384350666774) (lf 3260711)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 53332555702301) (lf 95667712540696)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 136905372803273) (lf 11677769774)) (node (lf 15637749927) (lf 5436432399) (lf 136905641320629) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 827488) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 4966629390) (lf 139104933028021)) (node (lf 1140973575) (lf 102816619602099) (lf 14564384967) (lf 3178809)) (node (lf 118209782161559) (lf 32989308665898) (lf 139103053766861) (lf 119856968712216)) (node (lf 180238) (lf 1876173) (lf 9150634525732254580904) (lf 136351119769646))) (node (node (node (lf 11208302727) (lf 16913309820) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 131955422757008) (lf 136905574121688)) (node (lf 9346788458504) (lf 4094074931) (lf 53332287332377) (lf 3277139)) (node (lf 972865490711134356) (lf 68723839311931) (lf 6510280784) (lf 117658213859356)) (node (lf 1859747) (lf 5973286983) (lf 16980517101) (lf 12482797626))) (node (node (lf 92919001391241) (lf 3154427918) (lf 133605092909203) (lf 139104664395965)) (node (lf 12013707411) (lf 30239992635415) (lf 1117012018828214424) (lf 3309941)) (node (lf 85232590957988797898440714) (lf 103916399599773) (lf 57731273482279) (lf 12885426211)) (node (lf 1368103) (lf 8560262142083443769480) (lf 16175177961) (lf 15369502784))) (node (node (lf 11476770955) (lf 16174817453) (lf 14832836821) (lf 3211529)) (node (lf 1677910035) (lf 66524816023607) (lf 14698504347) (lf 9664462864)) (node (lf 103914654638235) (lf 4362567736) (lf 66527500754985) (lf 16643981347)) (node (lf 127005875298439) (lf 6241755149) (lf 133605831098546) (lf 14362083414)))) (node (node (node (node (lf 1335435) (lf 16241279072) (lf 1335435) (lf 1335435)) (lf 11745468587) (lf 6510223433) (lf 9150688575524852891828)) (node (lf 3154255887) (lf 133603213615283) (lf 14430134423) (lf 3178821)) (node (lf 963853893275631750) (lf 103916399648939) (lf 139103053652125) (lf 126454038577176)) (node (lf 106113677893777) (lf 5839069255) (lf 15906463915) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 133057014022256) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 63227757764691) (lf 136905574121688)) (node (lf 79724190736521) (lf 7852236853) (lf 103972048106303450790821912) (lf 3244381)) (node (lf 1269787) (lf 35738221977629) (lf 16309346531) (lf 15369207836)) (node (lf 827445) (lf 7047159881) (lf 16980484269) (lf 12483076154))) (node (node (lf 900812294115631238) (lf 11745419407) (lf 1089990970819895442) (lf 139104597278908)) (node (lf 12013756563) (lf 30790016876566) (lf 51133398212635) (lf 3219847)) (node (lf 120407060603019) (lf 139101174472885) (lf 56631426072614) (lf 14630469667)) (node (lf 56628540203047) (lf 12175256454401242972170) (lf 64329148424243) (lf 136352327729216))) (node (node (lf 13624270987) (lf 16174620817) (lf 16443416725) (lf 3211543)) (node (lf 5838675991) (lf 66524816023605) (lf 53332555817037) (lf 131951059927056)) (node (lf 121506572230805) (lf 12953551008) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 8486322021408760414342) (lf 13758980237) (lf 66528306159669) (lf 131955757547606)))) (node (node (node (node (lf 1006706695) (lf 15436914790) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 62128917192781) (lf 66528306077785)) (node (lf 122887) (lf 133602945163411) (lf 53332287348821) (lf 3293509)) (node (lf 396330512580509704) (lf 103366643826842) (lf 1135028616763637916) (lf 138548666662936)) (node (lf 105563922038928) (lf 98531217821732469624815622) (lf 15839346858) (lf 12214640694))) (node (node (node (lf 7305658333200028598407) (lf 138554706460786) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 63227757748243) (lf 68727329235005)) (node (lf 1812127763) (lf 12685058197) (lf 119311441666201) (lf 3342691)) (node (lf 6107144219) (lf 68723839311901) (lf 860261) (lf 136349911810076)) (node (lf 1482915) (lf 14564270279) (lf 139104127393965) (lf 133053390143546))) (node (node (lf 1812062219) (lf 16174669997) (lf 7852433491) (lf 3162371)) (node (lf 86321931657363) (lf 12282380454) (lf 50033282596890) (lf 10939924496)) (node (lf 837755303000948874) (lf 139100905971869) (lf 127558852821158) (lf 827427)) (node (lf 96218610196615) (lf 119860459298954) (lf 63228495937586) (lf 786499))) (node (node (lf 7453250302387237781643) (lf 1080969475229286544) (lf 48934106488855) (lf 3260709)) (node (lf 3691175943) (lf 66524279021593) (lf 68725987057749) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 811075) (lf 132506789404841) (lf 117659421818926)) (node (lf 7046766631) (lf 15906480269) (lf 112434676557187076642734132) (lf 14630518874)))) (node (node (node (node (lf 4764852231) (lf 16242221170) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 62128917192721) (lf 66528238960696)) (node (lf 79174434898054) (lf 8929043885775664726162) (lf 53332287348761) (lf 3162443)) (node (lf 119307817394327) (lf 1548349) (lf 53332555800657) (lf 100066027552796)) (node (lf 811043) (lf 117661167575174) (lf 68727060930637) (lf 133053121708086))) (node (node (lf 84122371432583) (lf 25841409253391) (lf 102158438020455122562727954) (lf 68727262117948)) (node (lf 5570256915) (lf 1499191) (lf 1117012018962530504) (lf 3244397)) (node (lf 3959644171) (lf 106115557187741) (lf 1908965) (lf 12214255651)) (node (lf 1482925) (lf 15638077641) (lf 7584186472) (lf 117660629778496))) (node (node (lf 5033385995) (lf 12953444497) (lf 14564368595) (lf 3260675)) (node (lf 117110136316053) (lf 35737953558581) (lf 121510733439179) (lf 105562780467216)) (node (lf 981886983751221386) (lf 9298010295745849426076) (lf 1908841) (lf 16107044899)) (node (lf 127004935774343) (lf 7315497035) (lf 133605898215603) (lf 16241279043))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 47834259308566) (lf 3309863)) (node (lf 100615582834835) (lf 33539064487979) (lf 68725987057693) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 1679561) (lf 136905372803241) (lf 15369355310)) (node (lf 1384585) (lf 5436399631) (lf 139104664576213) (lf 131956025983066))))) (node (node (node (node (node (lf 1204359) (lf 1876064) (lf 1204359) (lf 1204359)) (lf 32438747488267) (lf 1712209) (lf 136905641074869)) (node (lf 1140973575) (lf 100617462112403) (lf 14564384919) (lf 3277113)) (node (lf 118209782145171) (lf 32989308665882) (lf 121510733389981) (lf 10201333784)) (node (lf 1745010702) (lf 1876181) (lf 9150666052578913616040) (lf 138550143057966))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 1417387) (lf 131955422724240) (lf 16712106216)) (node (lf 43981606076428) (lf 7852171315) (lf 66526963769417) (lf 3293523)) (node (lf 972861642219094152) (lf 68723570860085) (lf 1859683) (lf 119857237147676)) (node (lf 434217) (lf 7047028807) (lf 16175177933) (lf 117660227125306))) (node (node (lf 110511187435657) (lf 25841342136334) (lf 133605361344659) (lf 139104127525053)) (node (lf 10403111059) (lf 252231819058266134) (lf 1794139) (lf 3342709)) (node (lf 102814874558611) (lf 139100906021037) (lf 57181517660230) (lf 12886237248)) (node (lf 30239724216359) (lf 1663051) (lf 16175177937) (lf 126456722931776))) (node (node (lf 13624254603) (lf 16174653585) (lf 16443449557) (lf 3293449)) (node (lf 30238247673875) (lf 66524279136297) (lf 990912328639266970) (lf 9664503824)) (node (lf 121506840682651) (lf 532540) (lf 66528037642313) (lf 16644333688)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 2007157) (lf 14362124374)))) (node (node (node (node (lf 1335443) (lf 16643981408) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 7584096337) (lf 9298262528114529304756)) (node (lf 3154239499) (lf 133602810945683) (lf 14430036119) (lf 3195205)) (node (lf 963870385950048390) (lf 103916399648923) (lf 1135028616763703500) (lf 131951596797976)) (node (lf 106113677861009) (lf 6912811079) (lf 15235375275) (lf 117659958689846))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 1548461) (lf 63228026200147) (lf 2072701)) (node (lf 10805715081) (lf 12685058227) (lf 136903762043093) (lf 3318163)) (node (lf 1946378259) (lf 68723839311925) (lf 1089997568963535010) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 5973286921) (lf 15906480301) (lf 15369453626))) (node (node (lf 900812294652559497) (lf 96218677297294) (lf 1744981) (lf 139104060407996)) (node (lf 14161240211) (lf 30239925518358) (lf 50583642456138) (lf 83572547584016)) (node (lf 120409073885339) (lf 106115557073053) (lf 128108608643239) (lf 14631067738)) (node (lf 88858040197222780681601030) (lf 14698520779) (lf 63779392733266) (lf 138551351017536))) (node (node (lf 11476885643) (lf 16174817425) (lf 1761367) (lf 3244315)) (node (lf 47832447000599) (lf 35737953443865) (lf 68725987057755) (lf 133050571571216)) (node (lf 121506840682645) (lf 581699) (lf 108807751488355205353373736) (lf 102266258800686)) (node (lf 1384489) (lf 14832771277) (lf 68727329415221) (lf 133055269191766)))) (node (node (node (node (lf 4764803079) (lf 16107044965) (lf 4764803079) (lf 4764803079)) (lf 12550791339) (lf 53331750395921) (lf 66528305946681)) (node (lf 385039) (lf 133603213598867) (lf 66526426882133) (lf 3342661)) (node (lf 396347555212083208) (lf 103366643761306) (lf 1135028616360984732) (lf 10469269532)) (node (lf 319523) (lf 127008023060679) (lf 129757540335786) (lf 15369420854))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 63228026183699) (lf 68726792364093)) (node (lf 3422740499) (lf 16443220149) (lf 136903762043033) (lf 3211625)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 893029) (lf 138548935098396)) (node (lf 1417385) (lf 15638012103) (lf 9298240007367613317292) (lf 136351925076026))) (node (node (lf 2885804043) (lf 12953444521) (lf 6241853525) (lf 3187075)) (node (lf 99516339626131) (lf 12282380438) (lf 14832853203) (lf 95667175669776)) (node (lf 981870491076804746) (lf 139100905906333) (lf 1044962122311188646) (lf 1876003)) (node (lf 127005338443943) (lf 1679437) (lf 134706483716307) (lf 1876035))) (node (node (lf 1155085) (lf 1466419) (lf 48384350765126) (lf 3309861)) (node (lf 5838659591) (lf 94300641405253634983526424) (lf 53332555767837) (lf 10200834072)) (node (lf 8117414157133615939732) (lf 827465) (lf 136904835915977) (lf 119858445107246)) (node (lf 7046897705) (lf 8707854109071898132620) (lf 139104933028083) (lf 14630559834)))) (node (node (node (node (lf 2617434119) (lf 16643981413) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 132505178579089) (lf 66528238829624)) (node (lf 95667176464522) (lf 8929061900174174208146) (lf 66526426882121) (lf 3244363)) (node (lf 119307817394325) (lf 35738222026805) (lf 53332488683600) (lf 102265050841116)) (node (lf 1368227) (lf 126457260597382) (lf 68727060930605) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 25841342136334) (lf 133605092925651) (lf 68726725247036)) (node (lf 5570453523) (lf 31339772796967) (lf 977398781112287384) (lf 3309933)) (node (lf 6107127819) (lf 139101174472891) (lf 1941733) (lf 12215148598)) (node (lf 1876141) (lf 15638143177) (lf 7584186448) (lf 119859653066816))) (node (node (lf 5033517067) (lf 16174817455) (lf 14832804051) (lf 3293443)) (node (lf 954862087250813074) (lf 66524279136309) (lf 121510733373595) (lf 9664225296)) (node (lf 1286173) (lf 9298023808193998979228) (lf 66528037642343) (lf 16107462768)) (node (lf 100617059360903) (lf 6241787981) (lf 134156727894226) (lf 16643981379))) (node (node (lf 112710479126669) (lf 63225610002451) (lf 14564384979) (lf 3309867)) (node (lf 118207768879251) (lf 33539064487963) (lf 105181121517887267174711324) (lf 102264782405656)) (node (lf 1812127759) (lf 1745097) (lf 132506789159081) (lf 126455514972206)) (node (lf 1908905) (lf 5369315398) (lf 139104664576181) (lf 133055537627226))))) (node (node (node (node (node (lf 1335431) (lf 15435874400) (lf 1335431) (lf 1335431)) (lf 10994520700901422022666) (lf 6510223437) (lf 139104664330421)) (node (lf 3154255887) (lf 133602945179827) (lf 119311441649815) (lf 3277117)) (node (lf 118209782145159) (lf 32989308600346) (lf 139103053766813) (lf 10201374744)) (node (lf 88521223381137) (lf 125358554317000) (lf 15906660555) (lf 102266795671606))) (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 1728595) (lf 16712106200)) (node (lf 43981606076424) (lf 4094107701) (lf 53332287234073) (lf 3342675)) (node (lf 972865490711134344) (lf 68723570860077) (lf 13060754226330580041762) (lf 10469769244)) (node (lf 827433) (lf 5973352521) (lf 16175177901) (lf 119859250413626))) (node (node (lf 110512261177481) (lf 11745452199) (lf 981902380739747986) (lf 139104597410012)) (node (lf 12013723795) (lf 30790016974886) (lf 51133398278219) (lf 3252619)) (node (lf 120407060603027) (lf 139100906021021) (lf 57181517660198) (lf 14362001443)) (node (lf 56628540153895) (lf 6107537483) (lf 132506990739664) (lf 131954281152576))) (node (node (lf 10403045515) (lf 12953395345) (lf 14564368533) (lf 3326217)) (node (lf 1677910023) (lf 66524279136281) (lf 1810525) (lf 15369109520)) (node (lf 86322065875085) (lf 532536) (lf 66528037642281) (lf 16912449571)) (node (lf 8486322024707362447522) (lf 14832738507) (lf 68727597867123) (lf 15369683030)))) (node (node (node (node (lf 89070240874630) (lf 16912449632) (lf 89070240874630) (lf 89070240874630)) (lf 12550774955) (lf 6510223377) (lf 9298276040562678857908)) (node (lf 122891) (lf 102816619585683) (lf 972895731106496662) (lf 3227973)) (node (lf 1253401) (lf 102816351084699) (lf 995415378645057692) (lf 133051108442136)) (node (lf 88521156264080) (lf 6912925767) (lf 15839543498) (lf 119858981978166))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 1417357) (lf 63228026216531) (lf 68727329366109)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 119311441764505) (lf 3162467)) (node (lf 1946378251) (lf 35738221912093) (lf 1876069) (lf 131951865233436)) (node (lf 1384611) (lf 3837319128084159971336) (lf 139104396091597) (lf 126456320278586))) (node (node (lf 1138699) (lf 12953444525) (lf 5973385299) (lf 1139544861982818492)) (node (lf 14161436819) (lf 100617327796375) (lf 50583642456090) (lf 85771570872336)) (node (lf 120409073868947) (lf 139101174472877) (lf 128108608413863) (lf 786467)) (node (lf 88859811084653856798556166) (lf 13758980235) (lf 63779392733234) (lf 14362001475))) (node (node (lf 13624369291) (lf 864786797510852752) (lf 48934106587207) (lf 3178789)) (node (lf 3691175955) (lf 66524816023593) (lf 53332555816989) (lf 136349106503696)) (node (lf 121508719763613) (lf 614467) (lf 136905372803303) (lf 105564793733166)) (node (lf 3825541159) (lf 15906513101) (lf 112434528969722038816768052) (lf 136353804124246)))) (node (node (node (node (lf 1543626759) (lf 16108003440) (lf 1543626759) (lf 1543626759)) (lf 11745452171) (lf 62128917192777) (lf 66527500640313)) (node (lf 96216999387275) (lf 6863008549520194945170) (lf 53332287348809) (lf 3211591)) (node (lf 88520954929301) (lf 846779546229620890) (lf 1794263) (lf 10940022812)) (node (lf 352291) (lf 118210990497927) (lf 15168258218) (lf 126456051843126))) (node (node (lf 9740205152083120300038) (lf 15906218125) (lf 102157552558725185994768402) (lf 68727262249052)) (node (lf 5570224147) (lf 16443154581) (lf 136903762026649) (lf 3309929)) (node (lf 3959644179) (lf 106115557187765) (lf 958565) (lf 11677319203)) (node (lf 1482921) (lf 13490512009) (lf 1974385) (lf 138550948364346))) (node (node (lf 5033287691) (lf 11745435793) (lf 7852466261) (lf 3195139)) (node (lf 99516339658901) (lf 12282282134) (lf 14832853195) (lf 100065222246416)) (node (lf 981886983818403986) (lf 7084401006900703232156) (lf 127558852591782) (lf 15435874339)) (node (lf 100616656707719) (lf 5436448843) (lf 134706483716275) (lf 15435874371))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 48384350765078) (lf 3326245)) (node (lf 5838921751) (lf 94300641436780481642561560) (lf 68725987057741) (lf 10939990040)) (node (lf 8117414157133615939724) (lf 827469) (lf 136904835915945) (lf 11677728814)) (node (lf 1384615) (lf 5436432455) (lf 136905641320661) (lf 15369715802)))) (node (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 4094009387) (lf 132505178546321) (lf 66527433523256)) (node (lf 95667176464518) (lf 8929061901273685835922) (lf 66526426882073) (lf 3342667)) (node (lf 720660063086346376) (lf 35738222026797) (lf 6510313560) (lf 105563585773596)) (node (lf 1400995) (lf 1646665) (lf 13429734148748914294828) (lf 138550679928886))) (node (node (lf 110511187370119) (lf 3154460710) (lf 133605361361107) (lf 139104664527069)) (node (lf 10134659219) (lf 31339772796951) (lf 1117012018962530456) (lf 3285391)) (node (lf 6107389979) (lf 103916399665309) (lf 2007269) (lf 12482723875)) (node (lf 1876149) (lf 14564270217) (lf 7584153680) (lf 12885688384))) (node (node (lf 9597722763) (lf 16174669969) (lf 16443416787) (lf 3326211)) (node (lf 954862087519248530) (lf 35737953558569) (lf 14698569931) (lf 117657408552976)) (node (lf 51131384569883) (lf 1581121) (lf 62129454243881) (lf 16241279011)) (node (lf 127005875364007) (lf 7315529805) (lf 134156727894194) (lf 16912449603))) (node (node (lf 918828891648401546) (lf 92484965266054652776169490) (lf 119311441748167) (lf 3277107)) (node (lf 100615582834823) (lf 33539064422427) (lf 139103053766869) (lf 105563317338136)) (node (lf 213014) (lf 1876169) (lf 136904835670185) (lf 131953073193006)) (node (lf 15637749897) (lf 5369315342) (lf 134706483601589) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff241bc5350b41 0xee41c34839881a 0x20f604382409077 0x20fe403855d1019) (w 0x1c32420c4a90e15 0x210e41688090952 0x1ed4422c13f02fd 0x210440348478ffe)) (q (w 0x4ac1894841904e 0x212e29585509093 0x1862426c4b3070d 0x854188484f8aba) (w 0x214e0fc858490a3 0x1aea42ac3e51075 0x16862d086710d8e 0x8fa42bc2150499))) (q (q (w 0x77416b48598396 0x13bc397485b81fe 0xc84397485d8ff6 0x21861c4847490bf) (w 0xb62431c0fb05a9 0x4fc0c048658386 0x21a630b85be90cf 0x3a435c3670a46)) (q (w 0xb1a436c1a1052a 0xc8c1b0486f85c6 0xc41ca81e890e3 0x21d618d884890e7) (w 0x192243bc0e90305 0x171a43cc2270456 0x12d4314487b8b46 0x21fe2fa85e090fb)))) (q (q (q (w 0x1eda440c5a30b1d 0x1e82441c7cd0676 0x220e4418351068e 0x3a442c749001d) (w 0x3a443c1470296 0x1da4007474d8e9a 0x1d163a2800e9113 0x3a3a8c751001d)) (q (w 0x198434a47418e82 0x2132445c67706f2 0x240ab484d895e 0x9d4182415782b2) (w 0x14f429f864682b3 0x1cf639e800e911b 0x1eec3c682e30fdd 0x22462818386911f))) (q (q (w 0x1e443c684990f39 0x225625a86269127 0x203244bc1f90381 0x22663c887bf05c6) (w 0x70244dc24f0381 0xde23a4c7e70e92 0x14fc324489d8d16 0x1da40e0489f8a7a)) (q (w 0x198433b47699046 0x19c1264661835a 0x22862fa86268cef 0x226a451c1510629) (w 0x894188489b84aa 0x225a453c339114b 0x189c314853f0bf2 0x14fc2ef4897833a))))) (q (q (q (q (w 0x1b418848a98a72 0x1d42456c3131157 0x164a457c7770426 0x16840d648b1842a) (w 0x22ce2fa85de8b43 0x1fa245ac52b0b21 0xb4a45bc7eb0ade 0xb4a45cc19d0342)) (q (w 0x77c44d88bb855a 0x77c2ab489b9172 0x22f60ef824c9173 0x22fe19183210e69) (w 0xc52460c33306c9 0x3a33bc2130cee 0xabc06f48c38e72 0x1c9c09987f2918b))) (q (q (w 0x14e429f85dc918f 0x7a60ce81e89193 0x232e19b82830621 0x233629d853f0c49) (w 0x233e07d828f05a9 0x23463b984990f05 0x1c9c40784f10fe5 0x89c11a859291a7)) (q (w 0x235e364865291ab 0x23660d680010cde 0x187246dc55b0c35 0xc6c31c48dd8bd2) (w 0x1954329800091bf 0x19562f286388ca7 0x238617082e30e21 0x1dba0f3c19d03cd)))) (q (q (q (w 0x912471c76b05c6 0x14e429648e58396 0x1bc2cb452d8346 0x16642c848e780da) (w 0x1a4035859691d3 0x23ae171836680d3 0xd8a476c5a30b21 0xc6c32548ef8642)) (q (w 0x168c32348f18bca 0x224627f889091e7 0x191a47ac4650c15 0x192a47bc64d056a) (w 0x9ec18248f98696 0x23f622f844891f7 0x171a47fc5990c99 0x70c2aa49018ae2))) (q (q (w 0x240e0e582c68aab 0x1a82482c4690c99 0x156c2a246a18d92 0x2426364869a920f) (w 0x192a485c33d0c95 0xb9c3e5490d8c02 0x2446194871e921f 0x160a489c463070d)) (q (w 0x18722c1c5c703fa 0x7f43144915893e 0x1bde37b800e922f 0xde400088d70d15) (w 0x9dc13c88d891af 0x190c15a860e9233 0x6be0d7800e9237 0xc6248ec29105b1)))))) (q (q (q (q (q (w 0x222c0d6491f8522 0x2486116836a9117 0x191a491c31b0c99 0xad41ae492588ca) (w 0x11c1c349278c86 0xecc1cd40478372 0x14441c085129253 0x144e20d85228a23)) (q (w 0x1772495c29105a9 0x12c4311492d88d2 0x21c36b492f8afe 0x192c3c249318ed6) (w 0x414083800e9267 0x24de075817e926b 0xb5249cc2910bc5 0x179c30e493b850a))) (q (q (w 0x24fe27684cc927b 0xf1e1e383c911ad 0x25061dd83b10aad 0x24da4a1c52b0bb9) (w 0x8d432349458262 0x25261998362928f 0x252e15885d90c15 0xdaa4a6c5e50c31)) (q (w 0x4fc268494f8312 0x10c421488d692a3 0x2556178836692a7 0x255e15882b50621) (w 0x5fa4acc0890301 0x12a430f495b8262 0x13b4268495d8aba 0x258604a818092bf)))) (q (q (q (w 0x177a4b1c5a90b1d 0x7dc0f249658522 0x18a42d5860e92cf 0xac44b381d90382) (w 0x111c2a985dd0bc6 0xe6c494837d076a 0x16124b3c52b0b22 0x17dc0e089698b4e)) (q (w 0x189c4b4496b8bfe 0x177c22d82870382 0x7e41c3896b0bba 0x25b620685b892d3) (w 0x25a42b8877f0eee 0x15642ad81f903ca 0x14ac3bd87390aa2 0x13b431b49698b32))) (q (q (w 0x17942fd878512df 0x17743bb838712e3 0x25a44b38489072a 0xf441e785990eea) (w 0x1dec39c85970b22 0xa5a4b3c0090a56 0x17742f182190bfe 0x2439c852b12ce)) (q (w 0x123c25786f892d3 0x4524b9c0e101d2 0x25cc37c84a905ce 0xd2c2da41158ed6) (w 0xdac46a826d0382 0x1cc03c81c092eb 0x178c2f085890bfe 0x25de13a82c880f3))))) (q (q (q (q (w 0x10c4ba88e300f2 0x1ce404080890daa 0x60c3b583810ef6 0x454257848f0232) (w 0x25a41ce8973006a 0xd63bb85190ed6 0x123c23289770bc1 0x127c23c407981d2)) (q (w 0x3a403c8773071e 0x25a43be80090212 0x1e63b586f905ce 0x45638c813302fd) (w 0x61c08a411981b2 0x60a08ac1190252 0x45436a81198112 0x1dac2578973006a))) (q (q (w 0x25a41ce877500f2 0x1e62d18784806b 0x1dba01ac0350a31 0x3b437c411584da) (w 0x25d61c78479096e 0x189c24884ad0ee6 0x25e63be876b0bee 0x23444bdc0f708f1)) (q (w 0x1dcc3bb897d871e 0x25e43c180350a2e 0xd63b589690efa 0x25e62fb84ad0c4d) (w 0x5fa4bfc97302fd 0x260e095898181ee 0x4ac3b5897f0ee6 0xd64b4839d006a)))) (q (q (q (w 0x1c64039c07700e5 0x60427786d50102 0x4fc2c4851f12b2 0x24ac232876d0bba) (w 0x1ddc28b8775091e 0x25fe10c891e92d3 0x384247849112d1 0x25fc3b6813f02fe)) (q (w 0xd41ce85170eea 0x26162b9855292d3 0x17ec0e085b503b2 0x259c2ee82110bfe) (w 0xe043bd87390a56 0x26262058522930f 0x1a24275869506f2 0x38c000865f0a3e))) (q (q (w 0x124425786f901ce 0x1cdc3b880e1091e 0x145c3ba844d0ef2 0x25a4095817f0eee) (w 0xd44c3804f073a 0x148c206877e895f 0x13b43c285a312d3 0x139428c498b8a3e)) (q (w 0x12bc2fb862708c6 0x263e2628518931b 0x13944c8c4e70a3d 0x23444c789938eea) (w 0x2636257898d0eee 0x12dc4cac9370df1 0x265e09585f70c4e 0x1a24353843b08e9))))))) (q (q (q (q (q (q (w 0x3d407880010cbe 0x13140bf87370ee2 0xe3c095804f0a32 0x17243bb88d10ee6) (w 0x265c4c3877d089a 0xd42578773131a 0xa5c46f8314806b 0x38442244af8e72)) (q (w 0x1c6246fc76d091e 0x237c4c7498782f2 0x17ec3c284af12fe 0xe742f285ff08ca) (w 0x1dd44b385dd0bc6 0xf44038806f0b0e 0xd62cc8009006a 0x25d2257c38f08f1))) (q (q (w 0x14ac313877d0922 0x17dc4bc85dd0ee6 0x178c2c4831891bf 0x5fc3b6812b10da) (w 0xe743ba8973108a 0x264a4b3c0350a2e 0x1ddc46889739316 0x25fe27d851e92eb)) (q (w 0x1dd4443898d8e32 0x1ddc39c88d1131e 0x32c2f085fb0f0a 0xd4007896712ea) (w 0x86a443c8df0e72 0x178c2cb886d0456 0x25d61ce848e91bf 0x51c4c64993926a)))) (q (q (q (w 0x23444b7877509ca 0x11a43c289930eee 0x179423285f70bf6 0x221c3b582930bc2) (w 0x3c2cc88df0a56 0x1dca443c739006a 0x1dac3be896712fa 0x1ddc39c800f0526)) (q (w 0x161c2ee85e30bee 0x25aa46fc035110e 0xe6c2a8855903f2 0x17741e988df0a2e) (w 0x1ce401a88870b0e 0x1c6201ac3810ef6 0x13bc3c28887868e 0x13b449988df89da))) (q (q (w 0x139409589369267 0x1be43b9898f0eea 0x25e431384b708c6 0x38409149678bee) (w 0x75c16b496f8df2 0x2636276851e92fb 0x253a499c4e71265 0x262c3ba49938676)) (q (w 0xa1c11881c0932f 0x123c018897d05b2 0x1ce449a89970922 0x145c01a80030ef6) (w 0x9ac0e049358eee 0x103c3bf86d50b4e 0x24cc1458521081a 0x492499c77b0e72))))) (q (q (q (q (w 0x1784499829701b6 0x404247802512e2 0x262c24884a90df2 0x145c3ba8777126a) (w 0xd400285990e72 0x17fc46a81c081b7 0x16242f081d70622 0x24ce49c8291123a)) (q (w 0x1be234ac69506f1 0xb416949358246 0x24ce148893312e3 0xb5c2d381d70381) (w 0x213c23c877f01c2 0x1dec39c85e50bfe 0x235411b817a9317 0x25f406c81870382))) (q (q (w 0x256437c86d501fe 0x4ac0a984d9126e 0xc3bd873912e6 0x262c2f08287000a) (w 0x1ce43b585191266 0x54e3b9838f0ef6 0x253a499c12b02fd 0x25ec0a9497386a2)) (q (w 0x1dcc1c7878311a2 0x259c3c180db0eee 0xf4a06dc77d006a 0x262c3c141538702) (w 0x1daa4b3c5dd0bee 0xe3c468896712f6 0x54c28b87730eee 0x36c2c385dd0bee)))) (q (q (q (w 0x36e01a80030efa 0x7042da81db1309 0x1544018855282a7 0x17ec0a981b512d6) (w 0xe0429585dd0bfe 0x1dec39c803501b6 0x36e2ae8544806b 0x14820a9c1030df1)) (q (w 0x15744b64967880a 0x2616248862692d7 0x86a4c5c21910d9 0x1dda4cbc2970012) (w 0xb9c164499991a2 0x26343bb499b81da 0x25ac3c1499d8922 0x2686187821a933f))) (q (q (w 0x18da4d1c9850a39 0x10342de49a58bca 0x1e144d285dc934f 0x1e0c2ae85b89353) (w 0x26a42eb840d1346 0x1e14276877d0efe 0xe1c2d485a50b32 0x14824d4c77b006a)) (q (w 0x26942f049ab881a 0x1e142cc84ed1352 0x1dec01a83870b52 0x26b601681e89353) (w 0x152a4d7c2d305aa 0x26b24d8c2d30386 0x26b616982d5036e 0x26824d4c9a90eed)))))) (q (q (q (q (q (w 0x26862f1859700da 0x1df42eb89070c49 0x156c2dc49b38a4a 0x260c3b549b58c52) (w 0x25ac3c189b31362 0x1ddc1c789a10a4a 0x1dd427285170ee6 0xfa42cc87391352)) (q (w 0x1df43bf85ad07e2 0x1dec01a83870b4a 0x7644c589969343 0x15dc2a885530062) (w 0x165c15881c10c1e 0x268429585dd0bc6 0xe1c1f485a90b5a 0xd63bd8739006a))) (q (q (w 0x166420689a51345 0x16a43c284ed0efe 0x116c22f8626932f 0xd43bd8997070e) (w 0x15742cc896c932f 0x1dfc3bb89970f06 0xe3c23a49978efa 0x1dcc31388d11343)) (q (w 0xe1c21e845b08be 0x109c3bd89970b4a 0x265e3bb877d006a 0xe3c23a84911369) (w 0xd42138599081a 0xe1c2d2877f0efa 0x11043b9877b087e 0x1ddc01a89970eea)))) (q (q (q (w 0xe1c2d2877f133e 0x1ddc4cb8775087e 0x1df401a85990ef6 0x267e06482d4932f) (w 0x7024d1c5770c51 0x117c2fc83870b5a 0x26a64d18627134b 0x177a4d8c21b0b2d)) (q (w 0x189a4dbc5f9050e 0x16a42fa838708b6 0x1a3e34783789373 0x1e124ddc3c50999) (w 0xd44dc89bd931a 0x12444d449bf8ef6 0xd44cb89bf1353 0x26fe3bb87390ef6))) (q (q (w 0x177c15782ad130d 0x147c4d281c109f6 0x11d41c485510aee 0x1e144cb852b084e) (w 0x1ce43bd80351372 0x1ddc2d683f31352 0x10fc26a8773070e 0x26fc3ba84e10882)) (q (w 0x265c01a877b0e72 0x2696206851c930f 0x15442a980310735 0x154442985589353) (w 0x1dcc468847490a7 0xe2401a84270912 0x265c295898710a6 0x26c24c3c7770ef6))))) (q (q (q (q (w 0x7942ac49b187a6 0xa2c4d880030736 0x26a42b981c1050e 0x10f422f85df0a56) (w 0x169c2d28387087e 0xd43bd8739130e 0x191a01ac9970a56 0x191a4c3c5f51322)) (q (w 0x13b429049978bea 0x26e6248851e9363 0x270631389bf89ce 0x26c43c285f5132e) (w 0x145c3bb8775081a 0x16024e1c77f006a 0xa1c2f049c583f2 0x26943bb49c78bf2))) (q (q (w 0x14942a249c98922 0x27364e1898e9397 0x100434d80570795 0xde434586c91072) (w 0x10344bd84970926 0xe3c3bf87790ee2 0x70c169468b8efa 0x1a2c3b5854b1366)) (q (w 0x1ddc2c78525071e 0xf544e68775079a 0x270c3b9877b070e 0xde2345c77d006a) (w 0x14942ee46938d26 0x157442785450bca 0x178c158860e8d37 0x1a6c3be49b38bba)))) (q (q (q (w 0x26c234dc38f0efe 0x15742df49c3881a 0x1dfc4e7c40d139b 0x1a2c3c187770efa) (w 0x152c0f9856c8d17 0x15ec0e041f38a8a 0xfb415688d50b8e 0x265c2f0864907ce)) (q (w 0x1a2c4de856d8bea 0x1ce43bd8035070e 0x103c04483fe937b 0x164c36a83c513a3) (w 0x15ec0e0822504ca 0x274e3bd87390b8e 0x274c4eac5f90c4d 0x26f424889b1080a))) (q (q (w 0xe1c345856d0f0a 0x1ddc39c877b006a 0x4cc443876c8adb 0x1e143268181027e) (w 0x1ddc36a80891362 0x160c20283ed083a 0x1dec1c380350ada 0x241c2e3456d8d16)) (q (w 0x1b540448400910f 0xe3c4438405083a 0x163c29285170ee6 0x1a2c2b68775079a) (w 0x1df401a877b070e 0x1a2e1b2876e8adb 0x15b2443c4051361 0x11e24c7c98f12f2)))))))) (q (q (q (q (q (q (q (w 0x12dc37c89bd81d6 0x3dc16449d38922 0x241e483862293af 0x145c3b9838f13a6) (w 0x1774292898f0eea 0x263e2b6877d0bee 0x274e3be884f0efd 0x160c4ecc4050a45)) (q (w 0x13fe27f864693b7 0x16442c7807107a5 0x238c178815293bb 0x18bc42741538ede) (w 0x1df2471c51f12d6 0x191c3c2469b8d36 0x278627384ed13bf 0x3dc3b549e38a3a))) (q (q (w 0x9940e08479050e 0x1a6c2c1842104d6 0x1ce41c7877711a2 0x1e0c3be83810ef6) (w 0x15b44c785e10ee6 0x276c3bf469b806a 0x23443be877b11c6 0x1a6c2fd87850eee)) (q (w 0x263c01a856d0f06 0x238e4e1877e8d37 0x276e1c480e1091d 0x191c4f2c4e70a41) (w 0x103447189e78f0a 0x26c44f349e98efe 0x1dec4f48583080a 0x238c443858293cf)))) (q (q (q (w 0x1dd44f385fb0f0a 0x263c34d85170eee 0x15b601a877b0ada 0x20e234dc33b0625) (w 0x89c10d4887871e 0x156c30c498f8616 0x279e3c189a911a2 0x17dc03883d30a2e)) (q (w 0x17742f287770702 0xd4295858f116a 0xc8c18149e98ada 0x15dc11281c093d7) (w 0x27b6158877b0e72 0x3c4d1829303c9 0x154c4d480310906 0x19344d989ed0aa2))) (q (q (w 0x178c038898f0bba 0xe1c1f38739116a 0x14ac2c7877b13d2 0x171a2b6c56d006a) (w 0xe2420047398ade 0x27b6170836693d3 0x1db24b8c97105a9 0x30c46249ef860e)) (q (w 0xa760d0829c918b 0x182a0f2c19d03c9 0x14fc306460b8a7e 0xa6e0d0829a8c1b) (w 0x7aa10dc19f0435 0x68414f41eb833a 0x182629f8608853f 0xa5a14cc1a10531))))) (q (q (q (q (w 0x14fc30742978342 0x160629d85808c1f 0x16d22c2c53b0b09 0x14fc47a45b58a7a) (w 0x252e29f894a91eb 0x263a48dc4691235 0x674439498f8342 0x15a6299856890e7)) (q (w 0xe4a2f8c5370be1 0xdbc1e5439386da 0x65e0cb82068797 0x17ca103c5330ad5) (w 0x14dc2f7456b8a6e 0xa060cc82808bdf 0x73213fc19904fd 0x14d42cf41cd832a))) (q (q (w 0x10ee1b8843a8b3f 0x10e221bc371086d 0x6540e7443986e2 0x149e0cd8526839f) (w 0x25f2294c19b0a51 0xdbc1e345f381fe 0x254e1b88952878f 0x232ec65d0001)) (q (w 0x195c000465f8cbe 0x196632c80008caf 0x6b2000c65b0001 0x19c40d6465b8cde) (w 0x19c633981ac8cdf 0xde20d6c6750359 0x1a441bc46738d1a 0x19d636486ae86f3)))) (q (q (q (w 0x195a346c6cb0d71 0x1b2c33946578d96 0x196636386588ce7 0x1a3a337c6c70cdd) (w 0x1afc33c468f8d8e 0x635f80008cf3 0xde2338c6bf0ce1 0x1ab433243798d7e)) (q (w 0x1a4635686a48ccb 0x1a4a32ec6ad0cb9 0x1a2433346938d5a 0x197e344865e8ccf) (w 0x3a0cec19d001d 0x68c00741b38366 0x67e0cf800e8347 0x3a0d0c1a1001d))) (q (q (w 0x1d6400741b18362 0x1a963b0800e8d13 0x3a356c75d001d 0x1d9400746af8e2e) (w 0x3e369800e8d73 0x702003c0070381 0x340e0400b8016 0x7061b98526801b)) (q (w 0x702293c3730a51 0x14c429341c18a62 0x14a622f894a8a4f 0x1a4a35fc53f1235) (w 0x68224ac49d092a 0x552363c00b000e 0x1a02364c31300da 0x4cc4c046818cba)))))) (q (q (q (q (q (w 0x1b4e22e892c8d97 0x1c5e2ef845f0bc5 0x60c07a80f10cbd 0x1d7619886608eb3) (w 0x235a3b0c38910a5 0x111a3b2c3910716 0x33c223491b8192 0x21862138860925b)) (q (w 0x230a4a5c65f0d4d 0x25f6005800d000e 0xffa4f8c4270bc1 0xb4a4f9c0890822) (w 0x19324fac6250a9a 0x3dc0c149f7867a 0x41408388c293f3 0x27f61cc88c293f7))) (q (q (w 0x13444ffc435078d 0x3a40bf4a01899e 0x28162cc85bc9407 0x192a503c5990b1d) (w 0x8ac2da4a09868e 0xbc449a4a0b8b2e 0x134a0a9c76f02a6 0x1ada49ac3ff00a6)) (q (w 0x168c4ee4a0d8d26 0x167c34986bc941f 0x166c4454a118446 0xe3c2004a138b3a) (w 0x285e3008626942b 0x277a50cc5e50c4d 0x267a4efc5e50bce 0xad4326499f819e)))) (q (q (q (w 0x193415a860a9437 0xd44f04a1d8c8e 0x287e3bd83870bf6 0x1dfc20687810a3a) (w 0x1e0429589e69443 0x19cc34b839293cf 0x20e41ff85650036 0x27f22b2c40d0c32)) (q (w 0x110c2c78853079e 0x279c01a856d0a56 0x1e043c1877b13a6 0x278234bc7751442) (w 0x1dfc206851d0b52 0x279e1f3858e90a7 0x288434b85e510a5 0x86c2c846978eea))) (q (q (w 0x1c642ea88df06aa 0x139c27789e10c9a 0x160c20289e290a7 0xd43bd852b0baa) (w 0x214c4dd49e38ada 0x278c4ee858f079e 0x1dd401a856d084e 0x25f24f1c7850f02)) (q (w 0xd44345497d8ef6 0x16bc4fec64d0636 0x2886277871909ce 0x214c2ea83cf0b1d) (w 0x278c34b45d593c2 0x237c32646978f0a 0x24d432f485389ce 0x7042e980b5078e))))) (q (q (q (q (w 0x13a434986950d62 0xe3c1c5839109d6 0x103423a84770a3a 0x1cdc3b887790efe) (w 0x11da46fc773085e 0x1dbc30e82f112de 0x193438c846b06a2 0x13bc4f08a1d13be)) (q (w 0x10bc2d185c909ce 0x147249ac7770f06 0x25be23a84cd07ee 0x1dcc21788df126a) (w 0xd440a948df8eee 0x277c326846b0c3a 0x166449ac9e1143a 0x139c3c185c9134e))) (q (q (w 0x235a4efc4ef0e32 0x172449a49e38126 0x13bc38c84e70f06 0x1ddc4ef877f0b46) (w 0x7d42b448df91be 0x277e30e89358c32 0x1e143bb88df0a3d 0x1a5e3ba87770d2e)) (q (w 0xd440a983630edd 0x2874326846b0636 0x1c64273878313c2 0x168c3bf48df89de) (w 0x237c2cc89a71447 0xe1a512c8d10b92 0x1922513c5090a16 0xd9c18d8153056e)))) (q (q (q (w 0x9944be876f06ca 0x103c36a826b04da 0x28a62d181538a42 0x1dd451289ab0efe) (w 0x163a512c78311a2 0x15b429584271376 0x1dfc01a81529377 0x1e043c188d11356)) (q (w 0x15b2515c785144a 0x1e0450f85d58baa 0x1752516c781006a 0x28aa2eac3870b5e) (w 0x1ddc34b8a25145a 0x1dfa34bc7850eea 0x269c3bb49c99392 0x119450e4a258efe))) (q (q (w 0x1724512859913c2 0x1e02512c4e70eee 0x80445a4a2b806a 0x1de42b284cb060e) (w 0x150427484eb0ee2 0x1db42f2831b13a6 0x28ac42989e10c9a 0x287c1c084bb08da)) (q (w 0x27242738a250f02 0x1e143c187770efe 0x118c49245658922 0x124428f8776924b) (w 0x1dec4dd85829393 0x9ac132897c93a7 0x27264e48696943f 0x17242d189251439))))))) (q (q (q (q (q (q (w 0x28ac49285d4944b 0x27242738a250f02 0x1ddc3bd86970aca 0x16fa2b2c7850eea) (w 0x15740e045d58ace 0xa8c15385cf0c36 0x1a4c35885d5035a 0x18dc31d859d0b36)) (q (w 0x179c4d284a50942 0x1592151c4ed081a 0x1cdc3c182a3098a 0x1dba34bc7790ee2) (w 0x1c6437c818910d6 0x148429184ef0952 0x17245028a1c9393 0x10344e4869706fa))) (q (q (w 0xa8c3c289ab09ce 0x1de43b887370f06 0x18ec111859e8547 0x1e142f386978c6e) (w 0x101c34786bb1452 0x1dfc3b887790a42 0x128425288d10922 0x5c5004a058f06)) (q (w 0x1c64099817f0302 0x148420786d5030e 0x167a500c7370ef2 0x15c42a8459f8d76) (w 0x197a512c3950d77 0x28045024a298126 0x129425084a90df2 0x280628f87830546)))) (q (q (q (w 0x173a502c2b10625 0x13b403c4a2b8382 0x28b6044886680f3 0x214c0c3876d0daa) (w 0x1c64276878511be 0x1be4468849109de 0x172403c87830952 0x1db6151877f1402)) (q (w 0x45246fc37d1439 0x1b540c386f912aa 0x237c2b28523081e 0x1e0c2e484c50b46) (w 0x1e14277871909ce 0xa8c3bf8a0109da 0xe542a841158eda 0x1df43b6c52b0547))) (q (q (w 0x237e2dc855b0aba 0x2772500c9ab0efd 0x14ac5124a2f86f6 0x257c05d8438944b) (w 0x149c2a283f7127e 0xde434986a30d62 0x18dc3098521080e 0x1e142cc87710ef2)) (q (w 0xd4512877d0b46 0x1e0425284990942 0xed41d885c68873 0x143c2fe86468763) (w 0x7f4132818712fa 0x171c36a837b06fa 0x54c202840f13a6 0x1be43c084c50a42))))) (q (q (q (q (w 0x280421c84910952 0x1e143c1811511a2 0x7bc19881ac82a7 0xa842a3836706ca) (w 0x1df44be85270ede 0x15f4358826504da 0x1a4c36a8a250ab6 0x101c20789d30b8e)) (q (w 0x1dc43bc8521080a 0x129425087810e6e 0x4544688a010872 0x26ea0a9c1530f06) (w 0x10e6262852b145e 0x26ca0a9c1530a3d 0x14c20146138a56 0x741e3865309a2))) (q (q (w 0x1ac429384790a96 0x14742038693113a 0xe3c4b784290862 0x5c20143c78efa) (w 0xd2214c39108f2 0x288c2cc851b11be 0x163a218c4ed0f0a 0x10c44fe48df8a56)) (q (w 0x1e14277871909ce 0x4543c088d109da 0xd2218c1530f06 0x16642dc855b0eda) (w 0x1d8441c476d8efa 0x163c4ee83c506f6 0x1dec3be876d0a56 0x1d863bf840d098a)))) (q (q (q (w 0x1db630f82a90be1 0x1b043b0855d109e 0x27242b2839f06f2 0x1dc43bc877f081a) (w 0x13a427584c50f06 0x4543c0815309da 0x10f42ee45658862 0x1db430c47618bf6)) (q (w 0x159403c89fc8edb 0x1e14277871909ce 0x20e203cc15309da 0x1df22b2c475098e) (w 0xe3c3c089bb9096 0xde4360876d0ab6 0x1de42b283890716 0x13a427684eb0ee2))) (q (q (w 0x28842958a0e8d83 0x1dfc3c084c50efa 0x10c403c87730d82 0x13b43c28783022a) (w 0xc6c4f749c982a6 0x1542d1864d10a6 0xff4201840b12a6 0x11d426384c90852)) (q (w 0x1b043bf89c9071e 0x1cdc3bc80790ee6 0x1e1427584e70f06 0x10c408a815309da) (w 0x4562fe85de80f3 0xb040e64153850e 0x152430f81f10026 0x102c2b083af0802)))))) (q (q (q (q (q (w 0x1dc43bc867906f2 0x73607586f88027 0x6b4198876f129e 0x158418d82a70d26) (w 0x24f430c863903ea 0x4c351843b0bce 0x1e1427d84f70e32 0x1dc43bc85990b46)) (q (w 0x11e405b84510e6e 0xff20f8c38f08ea 0x10821d7c3dd07b2 0xdf41c085c7143e) (w 0xad430c855b143a 0x1e0c32686470bca 0x15c042865e8863 0x107c20083fd0daa))) (q (q (w 0x1cdc3b885c7080a 0x1dec2028582810b 0x5c32f46798a82 0x1b0620083fd00ae) (w 0x2dc36080850cf1 0xe3c468847908ea 0x1a543b887370ee6 0x179c30c855b0ac2)) (q (w 0x10ec2e484310f0a 0x7c41d780130d46 0x11d423c8451016e 0x1e0c3b88779071e) (w 0x23443b984e700f2 0x7d42f8861c8027 0x1b0c3b68569034a 0x21633986930d6a)))) (q (q (q (w 0x212a0d2c2ef0359 0xdf42b8861310c2 0x11e405b843a83e3 0x7c401a456188ea) (w 0x7c63be877b0f02 0x7c42f389351279 0x1e1427986730d6a 0x1de420584070b46)) (q (w 0x23443b987830ee2 0x1a9a0f8c0130b6e 0x11e405b843b0d82 0x7c4291456988ea) (w 0xe2c2b441f191a2 0x18cc1b245f18816 0x156c13686190ede 0x101420786d50b8e))) (q (q (w 0x16dc3bc80850a46 0x2163b887370be2 0x21604283dd0a45 0x262433986b513bd) (w 0x10c43c284f70bce 0x1dc43bc80850b92 0x1dcc27380790f06 0x7c400985b711a2)) (q (w 0x155c0fb897c810b 0xe242ad835506a6 0x1e1423a86190c9a 0x13cc22884590e32) (w 0x1e0c0f8808509ea 0x1df4468877309ce 0xe7c1bc40138026 0x158421386a30ada))))) (q (q (q (q (w 0x1e043b8877908ea 0xe1c21f856c810b 0x27642e341f18ef6 0x10c6206852286f3) (w 0x4e468801312d1 0x13f634786ab09f9 0x17c62d283cd0b1d 0x1e43ba85170025)) (q (w 0xff402b83ca8027 0x4c28f46798802 0x1a8e1e681f08027 0x1aae34986bd0d2d) (w 0x1e43ba851711a1 0xf4427240138026 0xdec2da407982a2 0x237c2cb80350456))) (q (q (w 0xed42a946f98a56 0xcf418a47838ab2 0x21864d6860e90a7 0x2772468c08f11ad) (w 0x24d629588df07ce 0xc544a9c2ad0535 0xef443d49ad8632 0xa2c2ef49c98772)) (q (w 0x52418a49d38bfa 0xd924f7c21913bf 0x185431d4a1d8646 0x28861078314943f) (w 0x166c2dc4a238672 0xa4416944098812 0x28be2b8887a944b 0x49c09480bf01bd)))) (q (q (q (w 0x187447883629463 0x4e00987769467 0xc0a51ac4fb0a41 0x14041c34a378402) (w 0x9a434545018a0a 0x180c18d822712fa 0x168c479864d0b22 0x19e4484889c8a0b)) (q (w 0x125c1c783d90d17 0x28e622a840d110e 0x792103ca0d040d 0x28362a985510062) (w 0x18a251dc9850a3d 0x12443bf8a3d8af2 0x139c290851f081a 0x3c423d4a3f8026))) (q (q (w 0x101c4684a418866 0xff4201842b0816 0xe3c2148a4108ea 0x12c425683868853) (w 0x19e423785cc91a3 0x227433a89090382 0x148424984970c5e 0x10342de859b0a46)) (q (w 0xa8e2ba82a288df 0x18a2317c12b1329 0x124c28e49958ade 0x11bc3bf4a4389e6) (w 0x1ddc3b88779132a 0x1dcc00985410f0a 0x11be3c087750a2e 0x29162a883b31351))))))))) (q (q (q (q (q (q (q (q (w 0x12443bb858706f1 0x12e425b8386948f 0x12dc31784e49493 0xac4306462f88b6) (w 0x1dac31282d51497 0x13923b5c0e101ee 0x109c23b4a4d9266 0x1dac526ca4d149f)) (q (w 0x124428b87730c5e 0x15bc5228a470ade 0x12444b485170026 0x11be3bb877508de) (w 0x100c249808f13c5 0x102c1c78a410852 0x1a7c1e54429880e 0xfe40c0805b0eb2))) (q (q (w 0x1dc43bc84070852 0x1dd428b87730e6e 0x19e427b85208853 0x23c04986590d3a) (w 0x1cdc3b884290802 0x145c3b9838f1482 0x11bc214c77d0eea 0x11be3c287770f02)) (q (w 0x139c317c9b90c51 0x20ea3b5c0130ade 0x280241dc46307da 0x11bc21484e70ed6) (w 0x10a63bb87810f0a 0x10342df855b0c51 0x4c4ca846f8efe 0x25a62d483868ed7)))) (q (q (q (w 0xde24f1c4910861 0xde624885a30ade 0x1dac1bc89e30efd 0x1414237476b8026) (w 0x14143bf89e30026 0x1ddc009876b0a5a 0x28fc448446f8852 0x1dd43bd842908de)) (q (w 0x3c436044298eee 0x180c312446f88e6 0x1dae1e689628a0b 0x258e2d583450c99) (w 0x28fe30183410c95 0x291e18a80cb0535 0x197c34f4a518622 0x19e4047809314a7))) (q (q (w 0x29561c78a410802 0x4a503c3c5140d 0x153c2474a57932a 0x18a431382d708be) (w 0xd0c5104a598206 0xcfc141831294b7 0x297e15a860c94bb 0x1ddc3c28a5711c5)) (q (w 0x28643554a618852 0x1dc43bc844d0d57 0x10b43554a638026 0x16942c783c5127e) (w 0x1de43bd8a63070e 0x101c20584ed0ee2 0x26c4206877f0f02 0x1dfc51e84290026))))) (q (q (q (q (w 0x298429689b1081a 0x1ddc21487850026 0x16ac1aa864c8d57 0x180c4d1897c927f) (w 0x13bc38c893f0c4e 0x295c3bf89ab09ce 0x4c21487770d56 0x26d62cc89b4947b)) (q (w 0x1dfa52bc57b0c51 0x10344fe8a57136a 0x180c4be8a570efe 0x13bc38c893f0c4e) (w 0x1aac009877709ce 0x180c4be47198852 0x16441f388f3044a 0x168c52b858f13ba))) (q (q (w 0x28f429687191402 0x131400987770d56 0x10b44ff46ab8852 0x1aac248898c885b) (w 0x1aaa4dac4290e33 0xde43bf49fd93c6 0x1e14355801313fa 0x21ec3bf4379936a)) (q (w 0x24a24dac405081a 0x120c2a849fd805e 0xde61bc877693ff 0x1c6621487190eed) (w 0x23442d489e10a3d 0x10a43bb84910ef6 0x1aac38c87850c42 0x10bc4d049e18026)))) (q (q (q (w 0x28044f087729403 0x10a424883790efa 0x148a1bcc6ab0f02 0x1ddc38c8785136a) (w 0xde61bc86ab0922 0xecc522847f0ad9 0x2292214c84b0a56 0x1a8c37c447f8522)) (q (w 0x11142f146a38aea 0xd449a89968d57 0x22444cb46f98aea 0x192238cc77b006a) (w 0xa4418949b58b32 0x10a41cf83c693c3 0x1cdc3b887790ada 0x25bc21383790b92))) (q (q (w 0x15b21e3c4910eee 0x1dd400984410962 0x1df24b7c379133a 0x109c1e688df1342) (w 0x1dd42b6803503e2 0xde44ce8491077a 0x15a24cec96f0ee6 0x10341c789a509e6)) (q (w 0x15b425c81cc8ad3 0x124423a8479084e 0x17e414585e0839b 0x1df41c781cc9403) (w 0x1dcc1bc80130852 0x7363c2899d12de 0x1dec46885a9130d 0x73400984910eee)))))) (q (q (q (q (q (w 0x109c4d0496f86f2 0xef437c856d0efa 0xf1a37cc7730922 0xe3c24887770aca) (w 0x131437c84290efa 0x1dcc1bc8013039a 0x23cc3bf442992de 0x1be41e3842909ce)) (q (w 0xde40e680130bea 0xf1e262896f0ee6 0x1dd438c83bd0c49 0x73400985f5078e) (w 0x166421c41cd86f2 0x1dfc20685b9078f 0xde4009855b0ade 0x18da214c77709da))) (q (q (w 0xde431185e5078e 0x1ddc27681cd0026 0x238c3bb43c78852 0xfdc29044298f0a) (w 0xf142c785250a8a 0x15b401a8427099a 0x4c1bc84290af2 0xf1c3be877709da)) (q (w 0x4c314855b0f0a 0x145c3ba4035839a 0x272c2f843c7806a 0x15e43be81f1071e) (w 0x1df20f8c55b0ade 0x1a7433c838f0d46 0x102452184970d1e 0x7c43bf840d134a)))) (q (q (q (w 0x1ddc00987710ef2 0xde401a87750f0a 0xfde2ad83c70ee6 0x10261c4838f1375) (w 0x179431b859b0d15 0x269452184970c46 0x4c3b88779081a 0xd43c281cd0eee)) (q (w 0xf1c3b983f70812 0x259c2e343c786f2 0x188c2f286370b32 0x1ddc00983c70efe) (w 0xf1e1fb8785039a 0x1a8c3be8a390ad1 0x1cdc3b887790b6e 0x1dcc3c287770b92))) (q (q (w 0x1dd400983c70a2e 0x1dca1fbc379006a 0xd43ba851703e2 0x4c1fb877f06f2) (w 0x1a7424b868e83e3 0x1de42048679010a 0x2121fbc5c90ee2 0x172420483f70a36)) (q (w 0x13dc28b877303e2 0x1dd41e3878509e6 0xd61bc8777006a 0x143a042ca530795) (w 0x17d44cb8649068e 0xf1e2d8864883e3 0xde40e688a10069 0x24b42ef40138026))))) (q (q (q (q (w 0xa444d740358bba 0xde6115821a839b 0x17342e982a50ad5 0x6040978758854b) (w 0x102615a831287ef 0x249425d44298562 0x18ea21cc5a31392 0xdf428744bb8bce)) (q (w 0x158c0e38546899b 0x15961c485448ac7 0x17ba2b4c18b06d5 0x244a2b6c6930d86) (w 0x115c2b645b987ce 0x17dc2ee45ef8556 0x18f42f786368d1f 0x272449283868bdf))) (q (q (w 0xa5418c469d8b46 0x9fe33f827e8d47 0x148a33fc6930d85 0x116c22546c38932) (w 0xfbe1f783868df3 0x11d238cc42f08ed 0x21b41894475885e 0x1de630186268e6f)) (q (w 0x188a3bec6030c95 0xb223bfc6471076 0x17f432448e381d2 0x249606784489227) (w 0x16bc32386210b8d 0x259e232860c925b 0xad4312496f8c4a 0x26761f5807e930f)))) (q (q (q (w 0x16fa4ddc135099d 0x286431d49c98ab6 0x28e644c861a9397 0x32601680c90339) (w 0x13bc3cf83470e35 0x85c2c94a3d89da 0x2986109831494a7 0x1e72531c2010481)) (q (w 0x85418c4a6585e2 0x29a6254898c94cf 0x1e72535c52b0b2d 0x4ec32f4a6d8952) (w 0xcb41b14a6f826e 0xaa431d4a7185d6 0x1972539c32d06c6 0x147a53ac139027a))) (q (q (w 0xba41b14a7789de 0xab418c4a79863a 0x2c39e4a7b862a 0x198253ec795001a) (w 0x53418a4a7f85de 0x29f60038a7c9503 0x2a0e232845b0bb9 0xc52542c25f0841)) (q (w 0x14ac5414a87842a 0x2a2e156864a9513 0x154a546c0eb0305 0x116c48d4a8f83aa) (w 0x246e145831088b7 0x165c2c883e907a5 0x12fc1be84c09523 0x130633f876c897f))))))) (q (q (q (q (q (q (w 0xc4a33fc79514f9 0xd241b5476d852a 0xd341a4867e94fb 0x237c2958a0a869b) (w 0x2a4e1de83869417 0x2a562958a89148a 0x2a5e14585f90bbd 0x2a6619c83370cfd)) (q (w 0x2a6e18a80cb0621 0x90a54ec1330301 0x9ec2e74a9f8386 0x8b4156835c9543) (w 0x2a9606381a09547 0x178c2ee82b1052d 0x2aa610f88d8954f 0xb5a555c2131359))) (q (q (w 0xc4c3d24aad83be 0x932557c31b0646 0x792558c19f033a 0x2ace2a8855903f2) (w 0xfc42da4395872a 0x165c1bc858e956b 0x2ade012812686f3 0x192c32483f10a1d)) (q (w 0x2aee466881e9573 0x192255ec27b058d 0x14c446c4abf8562 0x190c52f437386e6) (w 0x297e11a85b48c87 0x2b06014802b0ab1 0x201a561c55b0b75 0x15bc2a94ac58396)))) (q (q (q (w 0x9dc1928302958f 0x2b2e2a781e89593 0x6fc549ca930c49 0xc2c14b4acd852e) (w 0x19241f382ad0b2a 0x1652567c5a90c8e 0x191c32484db0616 0x33c5678a9289b7)) (q (w 0x2a0c2fa85df0bba 0xa5c26d81f08b2b 0x2a0c2ca81bf0a7a 0x177c2ee80cf159e) (w 0xd1432441f18bea 0x7c431344db8b56 0xfa42cb41f18bea 0x21dc38243e98b22))) (q (q (w 0x10342df45958f22 0x2b3e20885be9527 0x2b461de81fd0b01 0x3a4569c0950305) (w 0x2b5e3c8870515ab 0x11da562cac50f21 0x2544fc4ad981ee 0x1e64218879095b7)) (q (w 0x2b46568862495bb 0x86c00189291565 0x1ec4098872e95bf 0x2b8e4bd87e295c3) (w 0x2b8c4b68ad9116d 0x25b43c84ad98ab6 0x15641c48ad90f32 0x2b7c10b81a103c2))))) (q (q (q (q (w 0x156c2bb86c70516 0x291429e85990b5a 0x137c46f8a0b0b2e 0x7c42a0847d006a) (w 0x177c2ee80cf084e 0x282e5688a830922 0x1b1c1c3857f0c49 0x165c54b820f0a7a)) (q (w 0x17c426f8acd0b1e 0x2a0c505847d006a 0x282e2ef85dd019e 0x4a566c5a70b21) (w 0x3845694ad195a6 0xffa56fc01315b3 0xe3c2014ae3881a 0x282e505862695cb))) (q (q (w 0xfa42c88a5f0629 0x2b9e10b824c94bf 0x2ba6376825b0f91 0x206c00580070d49) (w 0x954127800695d7 0x95412786c695db 0x2c003874095df 0x182a3a0c00d0f5a)) (q (w 0x1934578c64908d2 0x2bd6006874495e7 0x2bd257bc2310b21 0x2bd63e180070016) (w 0x2be60ee80ff05b1 0xc4a57dc40f0a41 0xe6a57ec319044e 0x14ac2ac439b8f06)))) (q (q (q (w 0x1f141c787ba95ff 0x2c0e29585529603 0xd142d58af112c5 0x2c161a28a5095e3) (w 0x932305c9050c15 0x16ac2c849058416 0xc52584c20b160f 0x2c361048b0b845a)) (q (w 0x1cd2304c60b0c11 0x1bca305c4ed09de 0x1c0a587c7330952 0x1c72588c7ff0952) (w 0xb62589c7a909de 0x103c2914b1583ba 0x1c9427d8800962f 0x17d4324460b8c16))) (q (q (w 0x2c6e19b836a9633 0x2a42428c28b10a1 0x8542cb4b1d842a 0x27c62f289f0963f) (w 0x2a6a469c60b11a5 0xd7418a4b21842a 0xfb4448850e9647 0x2b32592c469144e)) (q (w 0xef44e24b278416 0x18a2594c6250c4e 0x1834232837d138a 0xdec21244659652) (w 0xe0421044238846 0x255c0368312884b 0x16ea595c2b1056a 0x175c2964b2d8aba)))))) (q (q (q (q (q (w 0x2a061a38a80965f 0x10041d680150071 0x5620780a70a46 0x29e2d18a1b11e5) (w 0xeb63248b250c99 0x286e30183410c91 0x191a592c5a30c91 0x107c1c345c18b82)) (q (w 0x2cce1a9864a9663 0x2cd61de83b31095 0x2cde2d28571070d 0x134259cc575070d) (w 0x127c3824b3b826a 0x126c406449f8932 0x1c0224fc49f0e22 0xa7259ec7e30952))) (q (q (w 0x2cfe15885d9019e 0x127e24f8b3d0fdd 0xa7259ec2b105a5 0x2d0616b82d3018e) (w 0x127a5a1c3f300fd 0x9025a2c4910c52 0x13b448483cb00ba 0xdbc521851d113a)) (q (w 0x16fc2de85330b36 0x10341ff84010716 0xdb41c5820680bb 0xcec14b42078a66) (w 0x255a1e5c0c3118a 0x23fc2de4909842a 0x1e625a3c4e711ff 0x18141c34b49881a)))) (q (q (q (w 0x984133867e9697 0x2d3e06b8128969b 0x2d4634a808d0cbd 0x2d3a5a9c32106c9) (w 0xe0425e4b4f9492 0x120422d4b5586f6 0x1206234864288b7 0x2712321c0651339)) (q (w 0x17ec27f499d8a76 0x1b1e00686c689ff 0xf2a4e2c1071629 0x66c1b943cb855e) (w 0x2bc60dd8af086e7 0x26ca58ac53d166d 0x14dc2b649b39192 0x26f624d89bc8adb))) (q (q (w 0x81a594c8cd1651 0x6fc5a74207871e 0x29662568a58966f 0x27a509c5351425) (w 0x2aaa04ec09d0006 0x22c200409f8012 0x1d02555c38f081e 0x183c2ef47418f5a)) (q (w 0x103c3784b4f8e2e 0x2d6620786ce96af 0xf4a5adc6b30a4d 0x14f44ee4b5d87ca) (w 0x14e45b0c38316bf 0x2d961c7882896c7 0x2ca25b3c02705ad 0x16125b4c2d703be))))) (q (q (q (q (w 0x86a5b5c5530f06 0x16445b6c58f00e2 0x1c4112821a96df 0x2dce45a88df16e3) (w 0xb525bac4110dc5 0x2b9a5bbc6250562 0xfa42da4ae783be 0x345584b798b22)) (q (w 0x954576800b16f7 0x3435c4aed849e 0x2df640f80070016 0x1fc21cdc39b0ab1) (w 0x1f325bfc7ed0bce 0x3141894b8189da 0x2e1608182d49707 0xf1a5c3c5b10c99))) (q (q (w 0xc42304c5b10c12 0x7dc5124b898456 0x179c41141cd839a 0x68a5c5c81f1036) (w 0x14e4003800b001a 0x2e3e14186c6971b 0x1a1a5c8c00d0339 0x1bc0aa46878ce2)) (q (w 0x186a5c9ca9b062a 0x11042ee4b958aba 0x4bc096865e8883 0x2e66073865e972f) (w 0x5525cdc52d0b21 0xd0c4f74b9d915a 0xc541a18b8e973f 0x2641264ba18632)))) (q (q (q (w 0x9841338b8e9747 0x2e9e1488310974b 0xb525d4c0c50631 0x2eae1488a25005a) (w 0x75c5d6cb8f05a9 0x118c3134baf805a 0x2ece07f81249763 0x18a25b3c02916cd)) (q (w 0x18321ddc3bb0772 0x932306c2910506 0xa3c1884bb583ba 0x2ee60348856976f) (w 0xb525ddcaf716f1 0x77c1694bbd820a 0xb5c0ec8b8e977f 0x12140854bc185aa))) (q (q (w 0x2f162c684e49787 0x27c626789f10c75 0x15ec4b7c96f0c51 0x2f261c7854a978f) (w 0xb225e5c4fb1355 0xd041894bcd84f6 0x2c00686f6979f 0x2f4638480070e12)) (q (w 0xb5a4a3c9470c95 0x1c0cf4bd383a2 0xa141694bd5801a 0xb5c07f818e97af) (w 0x2f6e098872497b3 0x28325eec18110ce 0x67c4764bdf8ade 0x2e34006800b000e)))))))) (q (q (q (q (q (q (q (w 0x2c9429f860317c3 0x2f825f1c26304d2 0xd2c1a786111576 0x9b42104be197c6) (w 0xe0c29d853d0b8e 0x9a45f04be386fe 0x2f962fa862497c3 0xc425edc13f17b5)) (q (w 0xcf43244be7867a 0x3dc074870097d3 0x2fb6254851e97d7 0x1d425f7c7a90dfa) (w 0x2fc6005800d000e 0x5ec0ba806100fd 0x2fd6099871c97e7 0x2fde37e80eb0f49))) (q (q (w 0x2fac37d80eb0f19 0x72c074870a97d7 0x2fee005800e97f3 0x1a225f8c80517e1) (w 0x204c005800d000e 0x2ffe1a5836a97fb 0x90a575c00d15d5 0x1ebc0438c018396)) (q (w 0xd943df4c038db2 0x301e04a8402980b 0x2aa2604c0f70595 0x302e121823f00aa) (w 0x2c1a606c1311405 0x80411f4b07841e 0x304604a8242981f 0xd8a609c3cd0b25)))) (q (q (q (w 0x2ebc16b4c1585c2 0x2cc13c82cc982f 0x306e1f985b49833 0x14dc0f782a90359) (w 0x3f4080819e8553 0x203c2fe880a983b 0x2cac5c1819c983f 0xb4c16a802d056a)) (q (w 0x17e44054c218562 0x309656c82d49847 0xb22613c7770562 0x1c12614c7911132) (w 0x60c393894f01d2 0xc4c3d480950262 0x1ddc15889610256 0x30ae15a8c270f22))) (q (q (w 0x1dda616c27b1845 0x30b444c4c2f8482 0x30b63c882cb059a 0x70461485cf1845) (w 0x198432e86b304f2 0x1f4c1028203035a 0x1794150874f1006 0x30b40e581c9038a)) (q (w 0x9ec4f54c238f22 0x180c2fc880f1016 0x2f344388c1e93d7 0x1ddc61189eb1132) (w 0x30ac3df8c270f22 0x307e44c836693d7 0x308e61587bf184e 0x6b4614c08d0cb9))))) (q (q (q (q (w 0x7140e483610662 0x1f4c16482cb04fa 0x16ea616c74f1006 0x20242ad86610b3a) (w 0x7045ef85530d66 0xaf440385cf0a4a 0x200c11f81c30396 0x1ddc15081b70e9e)) (q (w 0x30bc61682df0f22 0x180c2fc880f1016 0x1ea44ab82011846 0x1ddc2f282a113d6) (w 0x30ac3df8c270f22 0x145c07b87e293d7 0x30ae4a487269847 0x80418888670f51))) (q (q (w 0xad41588095185e 0x27ac61187f30eee 0x2af24f5cc270f22 0x192a2a1c61b0a86) (w 0x1fc43f087230a0e 0x147c2f289848c37 0x309e27d89858c76 0x4c41824c2d8fc6)) (q (w 0x14fc29d8622985f 0x30ce00482969863 0x60261ac2910bc1 0x13cc3494c37810e) (w 0x1d76196875c9873 0x1a5260bc0ff182d 0x165a61dc4f709e6 0x12944c44c3d87a2)))) (q (q (q (w 0x30e627b8c389313 0x30fe0f180ff05ad 0xc4a620c5c91681 0x88441b4c438512) (w 0x8862df85bb0826 0x29fa41bc40d10d5 0xd941b3831f063a 0x154c0fe8b6a94ff)) (q (w 0xb9416e8660988b 0x312604a8240988f 0x2b8a625c3d11109 0x5144424c4d878a) (w 0x31462cc89a6989f 0x2a82629c783070d 0x228a62ac7ed16fe 0x13ec39148a38432))) (q (q (w 0xd8c50f851e98af 0x316650e87ba943f 0x189262dc13b0ca5 0x31643d24c5d8ade) (w 0x318621887ea98bf 0x167a631c88f06c5 0x4c4391459f8cde 0x96412987488cdf)) (q (w 0x319e21887e298cb 0x19545054c698922 0x195645a852b0b32 0xc12609c5a51825) (w 0x2bea635c7e1027e 0x31be3918c6d89f6 0xb32638c1f703d5 0xd244a74c738386)))))) (q (q (q (q (q (w 0x31d45f5818298eb 0x93c36f87490112 0x4c4391825504b6 0x1b7a63bcc5f0f4a) (w 0x317c63b825b12b2 0x954127874898bf 0x127c30e4c7798ea 0x31ee20d89b098f3)) (q (w 0x31f63f1841b1469 0x30ba63fc0f30ca5 0xd543a44c818652 0x23ac3f74c8386a6) (w 0x320c0fe8be5190b 0x17f45924c838fe2 0xfc45244c878e92 0x17d43138b190c96))) (q (q (w 0x1f9c6418367111e 0x1eec62f87f10f1a 0x236e2f288da9907 0x32262de841b0fc5) (w 0x1eea645c88f06cd 0x1e94641872316a6 0x323618d83629907 0x31e43f74c8f8f76)) (q (w 0x1f8263cc5e50bea 0x31e43258507108a 0x317c3f887a5191e 0x1eec38082e117d6) (w 0xbf41644c798f1a 0x31e66418c7885fb 0x1c0463c8c0d0e45 0x30363c687a51906)))) (q (q (q (w 0x15aa63cc3650f75 0x1543294c8388a6 0x219c18480ef01e6 0x16f202ac13f108a) (w 0x1fac36f8c8f8836 0x8c43a4825904ae 0x186c301864d0b32 0xd9c16f865b00aa)) (q (w 0x1f3c3f188eb0fde 0x9ec3f887470fca 0xc6c0ae878d0fda 0x31e43dd831d063e) (w 0x1eea648c7a518be 0x18a2642c78d190a 0x32562bd8c939492 0x30ba648cc0d1921))) (q (q (w 0xc843c687ed04f6 0x303464887230f76 0x61c5a14c918f4a 0xac40ba81790ca2) (w 0x2406580c30376 0x2d0a14fc29f0532 0x5d40bc8187046e 0x2a9c00480cb0186)) (q (w 0x192c32685d7167e 0x30343f6429f853e 0x19463c687a504f6 0x1c8a606c50718d5) (w 0x196a606cc0d185e 0x1f943e782df00aa 0xd9c3dd878d0e8e 0xc7439185070fc2))))) (q (q (q (q (w 0x1eec606831f0642 0x1fc43d286511922 0x504184405598be 0x19462fa864a8283) (w 0x1fac63b849f0a25 0x1f8c12d86df04ba 0x30be0988958981b 0x96c36f8c0d0e46)) (q (w 0x2792606c7a500aa 0x106c2904c6b8836 0xd2c3be4c918dbe 0x303412a824f0e92) (w 0x325e02a8c5f0fe2 0x1d2264cc4ef0a41 0x96c6484c9b869e 0x1f8c5f087eb09ce))) (q (q (w 0x1fc464b8055181a 0x31643f8405598be 0x30641824c0d8f4a 0x149c2b14c1984f2) (w 0x194c32e865b0d62 0x7042f685ce98b3 0x197c32e86b3035a 0x2f340e481c50166)) (q (w 0x60a2f6c27b157a 0x9b436f4c5f8582 0x325e17288d89923 0xc040c280f318b1) (w 0xb7464b427784ee 0x9dc16682c701e6 0x80c10281cb1832 0x6040088a6e84ef)))) (q (q (q (w 0xe841c48c3b1566 0x16641ff84030c7a 0x14ac53588b5078a 0x90410082770fd2) (w 0x1d1c3f287cf012a 0x1f8c3f787730f1a 0x1dca13bc5c90fe2 0xb1a62cc0550482)) (q (w 0x196c64bc2e5038a 0x61407780f30ca6 0x316410282ff05f6 0x9dc1938325012a) (w 0x1e343a387e50f9e 0x1fc43f780550ee6 0x9e418442778f4a 0x5f41664c59826e))) (q (q (w 0x7141b94c9d848a 0x4ec1938c9d0392 0x2b2462c83090606 0x18e6474863898b3) (w 0xb9407780f306e5 0x9ec0e58543059a 0x19840e28abc85cb 0xb940e086b3188e)) (q (w 0x1d1c3f28639064a 0x80c10282010a4a 0x2dfc62a827b18b2 0x1e343f782770fda) (w 0x1fc43d280550ee6 0x914161818484ef 0x154624877285cb 0x150e09b8c5a86e7))))))) (q (q (q (q (q (q (w 0x1fa431cc0951801 0x1956100878d0caa 0x1954474c2ff12c1 0x1dcc3d283730fe2) (w 0x150c32d437380aa 0xc9c0e481c50cab 0xc241818ac9193a 0x1acc1548a2a864f)) (q (w 0x7242f68a6f0cba 0x4dc04a82430396 0xc9c101820511f6 0x1f3c3f2874704f6) (w 0x1fb413d832711d2 0x1f943e7827706e6 0x1543b9878d0e8e 0x31fa13bc7a50fe2))) (q (q (w 0x149c2a3432781de 0x17b6252851c86e7 0x158a474c4ed0c75 0x9e448c865f16b6) (w 0x151c29281f084f3 0x158e2fa86250ab6 0x7c2515c78d0396 0x2d6e3f48ac98a56)) (q (w 0x7042e78c830ba5 0x198433a8c558d8a 0xb7c16d8c598cb6 0x31fe56487ec98b7) (w 0x21bc641c2fb047d 0x154a64fc1cb193b 0x236e29585df11b6 0x289c30f829f093d)))) (q (q (q (w 0x236c2a987830ab6 0x1c8c18d87e70a56 0x1eec3d28c790642 0x70c13b888f0fde) (w 0x1fbc64f87e9193a 0x1543b987bb18f2 0x50214fc7a50f1a 0x2dc21b865d040a)) (q (w 0x1a442e785d30bd2 0x196c33a81c10283 0x2af464b81c9035a 0xa7c3f6827b0592) (w 0x1d1c3f287cf193e 0xc7c02a87730f1a 0x1eec3d28c79063a 0x1c0214fc88f0fde))) (q (q (w 0x188e3118a4913da 0xd429285470ab6 0x1944284850b0a0e 0x19d60e587e70bea) (w 0x15ac30d8459099d 0x197405b85d10bca 0x1b1410282ff002e 0x6b4330823f0486)) (q (w 0x9ec55e82cd05be 0x1f3c0e586750fda 0xc6c31687470fca 0xc84391831d063e) (w 0x14ac01a44598c22 0x17d432885090a0e 0x316c16345098fd2 0x31622b5c27b063e))))) (q (q (q (q (w 0x1fb413d856b038a 0x1d1c3f284590a12 0xc7418f831b0c5a 0xa7c30883210e46) (w 0x1e343d287bb18f2 0xa7e13b80550ee6 0x90a22cc0170485 0x1acc293854b0036)) (q (w 0x9e422c82cb188e 0x1f3c42c82050406 0x9e60e587470fca 0x80c16e845911b1) (w 0x325c16382cd040a 0x1d1c3f287cf0606 0x9ec13c44598396 0x9e60e58c1908b2))) (q (q (w 0x312a22cc34b1935 0x1e0c3f081db088a 0xf141c3874909a6 0x22d453583e90b56) (w 0x109c11f82010602 0x9d408a85e30e2e 0x9e43f4852b0fce 0x1426193865a822b)) (q (w 0x814101852785ba 0xc0c64b82c7059a 0x1d1c3f287cf022a 0x9d415e88da822b) (w 0x1faa15ec1c30fd2 0x23b42cc855b0b76 0x80429588b50aa6 0x70c15e83030ad7)))) (q (q (q (w 0x45613c87e9022a 0x1f3c55e85270599 0x9ec64b87470fca 0x7042f585ce8a4f) (w 0x197230dc6b1035a 0x149c0e4861b026e 0xc0c64b82050406 0x4543f6827b11f6)) (q (w 0x1d1c3f287cf04f2 0x1543b9878d0f4a 0x1faa08ac7ef04ee 0x321a13cc55d04d2) (w 0x157413c87eb08b2 0x116613187ea84f3 0x165a13cc55d04f2 0xb340be8201189a))) (q (q (w 0x14b413d88fb0606 0x15040e58a2b0fda 0x149e5f087eb0f1a 0x9dc3f1829f16b6) (w 0x4543d280550ee6 0xb340be82428ceb 0x1892348c27b060a 0x197435e82210ab6)) (q (w 0x173c2e985e50176 0x18b43a387cf0a4a 0x2b0a110cbe10fd6 0x8842c885530b32) (w 0x81434881c30392 0x9ec18283030402 0x149c3f486750fda 0x1543b9878d0f4a)))))) (q (q (q (q (w 0x9dc08a8be10fd6 0x30a208ac7e3053e 0x72c64142218122 0x19d6101823e8a4f) (w 0x9e62e4827906e5 0xdce184817d0489 0xb1c62386b304f1 0x1f943f786750a4e)) (q (w 0xa5a13cc1cb0e8e 0x158c13c4527819e 0x45414f82770f4a 0x1543b9878d0396) (w 0xdcc102832684f3 0xb3464b82dd0cb6 0x1fbc33a8abd06e7 0x9ec3a387e50f9e))) (q (q (w 0x1a1407282f68ac7 0x2a4c2af86711816 0xa9c0e58243002e 0x1fac33a8abd059a) (w 0x9ec2b1861117c2 0x1f3c0e582790fda 0x1e343d287470fca 0x1f8c13b80550ee6)) (q (w 0x39608a829f06be 0xbec02a823f0ee5 0xb1a13cc7a5022a 0x1f3c33a827906e6) (w 0x1dcc3c687470fca 0x9e63d287ef00aa 0x22441c385fb0c95 0x1e0c09f87e10ed6)))) (q (q (w 0xc6c18487e70a56 0x1fa415e856b0fd2 0x5f412042bd8386 0x1acc2f5866085f7) (w 0x50405b81c10ba2 0x186c32e81850c36 0x81410182ff0476 0xaf43f6827b1892)) (w 0x1fbc13c81c9038a 0x1e943a387e50f9e 0x9dc02a87730f1a 0xa0c0e5022a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(10,9740317742074341498894),(26,9003105606939157643476),(35,954875282531164297),(42,963872587053916246),(46,37783101264015368273649678),(52,15167774859),(57,61057026490673648194666635),(60,990912328639144075),(66,222852179429249994760906686470),(78,11678122127),(79,8929066404873044705419),(83,139104395952309),(100,116009685147786),(109,544997684231815238),(114,963872587053326422),(138,963872587053187132),(140,180241),(160,1117010367815794774),(169,1139544311555612853),(171,119859250954395),(172,98410317701146),(203,1342104577746755594),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,1000292125438272184708288053282),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,23757373539),(230,1094501165839081646),(231,10847144907794660253702),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(248,1139547611231699126),(249,891353100192596835057327996998),(259,36271648796553706417479720),(269,837765199746654346),(272,14942159963120948363279),(315,1135024766325276758),(319,14757656497436332810258),(320,11289920815357093109778),(331,837769598330101906),(332,1089973376620331187),(333,1089971177462849682),(334,1089973376486105234),(335,963875885857292374),(337,1121523315976626377),(338,112434676557185976996888658),(340,14905496164052754554914),(370,2029371557530388611086),(381,25841342046231),(382,2250768520160596942870),(403,14351864157160289263626),(422,7121294492848293650486),(444,1017924578943811722),(457,12027736550504451858438),(458,69823804979450584575099014),(461,1040455773099180166),(470,9335115476167445512380),(471,6241755206),(472,132506990485703),(477,16711819465),(483,1139544862318100653),(485,7822288785896996495509),(500,15168282794),(503,1067478470241165512),(507,15089828501748160110606),(516,1103484725191131290),(529,16107839632),(530,117112015749264),(532,134702725243034),(534,284756435538809090376894529542),(536,7584096344),(539,12470404365078758055954),(540,1139547061341593814),(541,12470512453668838203410),(544,1099011914909573335),(556,963876434740117590),(557,119861331779735),(562,623997044361407791260415459495),(567,123615948967898105889701911),(570,517963990832963654),(575,1094478076094898349),(576,134706416558269),(586,122408203798455938494070850),(591,136353804386393),(599,56630755123222),(605,563016481593065532),(607,136354006220952),(608,20605488388510002600252167781001789506),(614,995415378108162204),(621,139104597008557),(638,2515266406971510306941989988876316),(639,1139544312226996437),(640,1026942225773822109),(642,139104932921525),(644,2028404385075001391856204877324298),(648,138553297944732),(649,62128917250065),(659,950361788171845811),(660,136355885244595),(662,16242229475),(673,14351864159359312551942),(682,1044962122311188519),(688,102158438020457321854566470),(690,109408387129442),(692,106115489833105),(694,297140974714950986839901093940),(704,1080992019110232232),(705,74962293209726508034818248),(706,1117024664621220008),(714,100065759461390),(719,277331515718200797126260490274),(720,307042076661049923723839471650),(730,1135039063399170220),(732,1026942225639629000),(736,9335151512112900833489),(746,66528037437481),(758,544988887400448073),(759,20771621605574722358532351492748804162),(760,132506319544525),(761,100616656593031),(772,76473708765689468830515373),(773,1135026963334570077),(774,9298262511619103187123),(775,1135043461982617780),(777,76171477315283916290687186),(785,5050924176174547417965596246548535),(791,136904767709276),(796,6912663599),(801,111611974123661),(808,1139547611231649980),(809,14351864145614343323654),(810,2028404386283927211470834052063238),(811,14499438098204019736582),(812,14647012050793696149510),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(818,3318025),(819,3350793),(823,963856087936098331),(824,14794739135668052885538),(825,14499591248083033849922),(826,32438747504678),(827,846779546028261515),(828,1486237360424845382),(831,819754099772031030),(832,11326598117525976858630),(835,11695686131284848214050),(836,1035908187906162790),(837,247615211787430718275924312130),(838,3219821),(839,1121529913046376658),(841,14942313105852063088706),(842,15052993570294320398402),(843,13429792699393166245964),(845,869297544366366874),(846,1139543212178481356),(848,3187027),(849,1094477525197996179),(850,1089951383434608754),(853,1094498968963268755),(854,1080944184179867760),(855,702641815480746012),(860,1116972981198831736),(861,1085494518957547718),(863,136355885326525),(864,123615616849935886723506194),(865,66526963753040),(867,1026919683100868776),(868,65893393987040003142942866),(869,50033617985565),(873,133605831188693),(891,684627416971264024),(892,1089990971155439762),(907,133605831123122),(908,517963990832963606),(923,8965964399367460831366),(924,1121528814205984976),(926,819735405792378934),(928,837768498281513018),(930,864771402066083904),(932,963869287847886934),(934,981864992377716826),(936,80273610948704),(940,15089828501748159987722),(942,123617277192009961460531234),(944,1139544311555875029),(946,2028456387322249135360833805762570),(948,1135006073687965820),(949,139103389311181),(950,1094478076094660755),(956,139104932790453),(958,1139547609687883957),(959,76473745668182069678473425),(961,127008761258150),(1051,66528037576769),(1052,62128917135430),(1053,125359158403281),(1054,3154460689),(1055,1117019159009239136),(1056,1117019161626460249),(1057,1117024659184681049),(1058,6107389974),(1059,1117012566838542358),(1060,103366643826715),(1061,133606233923782),(1062,1026940026482163865),(1063,544999334170386520),(1064,1094478076094881967),(1065,1139516821147566234),(1066,1026940026280878283),(1067,102816082608270),(1068,56628540203050),(1069,100617059246215),(1070,8855419025868775497821),(1071,8855139778499468304443),(1072,623996742240588306150480822446),(1073,100617260572819),(1074,100617260548135),(1075,6107389966),(1076,544997683292143673),(1077,544997683829014593),(1078,1094477525801844870),(1079,544971292731129894),(1080,68723839295544),(1081,7933005284633293947047),(1082,102816283074587),(1083,3691192334),(1084,139104596893867),(1085,139104396050640),(1086,136904768675993),(1087,1139547611231568050),(1088,139104396001482),(1089,851266649557827642),(1090,963850593868234838),(1091,508963389251969098),(1092,1134987379708313724),(1093,2028448957264014187371642338213922),(1094,16980418780),(1095,9150548936445525671993),(1096,1139536064883155144),(1097,1117010367546597430),(1098,136905573982361),(1099,1121529912374952103),(1100,1116998272918749241),(1101,8523422688884410474671),(1102,14315123807345938333762),(1103,16980418748),(1104,139104933011672),(1105,120409141239947),(1106,103366643826861),(1107,106115422896301),(1108,16309330098),(1109,846779546229497995),(1110,103366643826827),(1111,6899852479376994861102),(1112,129755929600175),(1113,1139547611231699122),(1114,133606502359210),(1115,9187528005075795230806),(1116,1044962120432017583),(1117,103916131229862),(1118,1040432130981970062),(1119,1134992872366907451),(1120,8389140509),(1121,783706608773414958),(1122,116560246309013),(1123,119857237196827),(1124,16309330130),(1125,869297544702107818),(1126,2040037),(1127,102816619372691),(1128,1121521666105204940),(1129,138553096110173),(1130,13557538989),(1131,2028448957264014187361744988487686),(1134,544998782736703544),(1135,133606502359242),(1136,1116976274834137143),(1137,30790016974873),(1138,463901001343385614),(1139,15167873163),(1140,563013731606028348),(1141,8120705079),(1142,139104396001450),(1143,35738087784477),(1144,139102985822269),(1145,139104597450972),(1146,1117027414004408500),(1147,139104060407989),(1148,1139544860908855477),(1149,517946946456313882),(1150,1103514963975757970),(1151,1139531664621183056),(1152,1085497268072218825),(1153,463901551636135983),(1154,96218878623886),(1155,9187577545770603921478),(1156,134702725243055),(1157,1139544860908855483),(1158,1139547609688088764),(1159,9150449786876590481433),(1160,7084252354570109820987),(1161,1139544312226742453),(1162,544999332425170969),(1163,16711876777),(1164,16616688732438838669006218255830958086),(1165,1094478076094881962),(1166,1094477526070509718),(1167,1094477526070542490),(1168,12953428128),(1169,139104060407869),(1170,1089988771796639923),(1171,9039899997201130422428),(1172,119311374540934),(1173,133603213631638),(1174,76473745654662473696542925),(1175,1121530462063894697),(1176,819750799357165583),(1177,1269782),(1178,1094504467327066330),(1179,5838684185),(1180,1094498968359362743),(1181,100617461874835),(1182,563016481593032760),(1183,139102986281117),(1184,127007620407462),(1185,134156727935186),(1186,47832715468825),(1187,139104597278893),(1188,68723839270941),(1189,12507189738243388162054),(1190,134698295427160),(1191,106115489833113),(1192,50583642390587),(1193,1089975025887764626),(1194,8120705049),(1195,134702725243050),(1196,213009),(1197,3959660566),(1198,4464621029226963206169),(1199,563003285842771994),(1200,385050),(1201,139102986395821),(1202,1099011914909311159),(1203,1135041812513890484),(1204,1139541013155184840),(1205,544997684567400545),(1206,62129655578721),(1207,1135044011537268916),(1208,12282380423),(1209,139101174210713),(1210,69521204589670402100478086),(1211,98410049232918),(1212,136905506873557),(1213,48384350666807),(1214,810743601982406702),(1215,68725987016733),(1216,5838921754),(1217,10402586679),(1218,1121465033202303036),(1219,136904768463029),(1220,8120967241),(1221,1094477525802115206),(1222,68725987041368),(1223,851278747542053002),(1224,14831853656),(1225,106115422724249),(1226,136905372786904),(1227,1139547611231781084),(1228,1117010367009726510),(1229,544983387359035417),(1230,1080992019110232231),(1231,14161469587),(1232,56630755123282),(1233,136904701575337),(1234,62128917282904),(1235,7584186465),(1236,1044962122311319752),(1237,7584096348),(1238,8929066404872709161106),(1239,1035928531555958952),(1240,68725987041360),(1241,9298276039463033012434),(1242,139104597016685),(1243,1121529913046130869),(1244,14563418204),(1245,414381199000559645),(1246,53332152991769),(1247,14832836705),(1248,136905574031457),(1249,68727060832347),(1250,968374537145409671),(1251,1121529911972389045),(1252,15637291088),(1253,1121515062860415036),(1254,66528037625936),(1255,66528037625953),(1256,6510166033),(1257,1139544311555645621),(1258,136905506881717),(1259,47832514355250),(1260,14026547288),(1261,972895731105456151),(1262,129757540466892),(1263,846779545692643467),(1264,1094478076094898330),(1265,14563549281),(1266,14831853648),(1267,129757540491469),(1268,13355319310),(1269,134702322532448),(1270,4362526745),(1271,103366643654795),(1272,73448811145479500027363354),(1273,7583907857),(1274,9187577554025263325362),(1275,1139540462862344379),(1276,5838921742),(1277,7932924206094562181166),(1278,119311374540951),(1279,1044962122311344343),(1280,1121529911972421813),(1281,3691200537),(1282,1103485275349622938),(1283,15167496267),(1284,1139544860908806301),(1285,1121530463943147702),(1286,8560329705972183711912),(1287,1139543212044271820),(1288,277331515718236839119298248765),(1289,2535581007851665260734022372622370),(1290,56630687957006),(1291,139104932790485),(1292,16711876725),(1293,1139547610761617589),(1294,8389140539),(1295,4612231007314788229180),(1296,103366643785882),(1297,106115422855322),(1298,133603213631654),(1299,1139536064882999453),(1300,15089733908562725429258),(1302,6107389969),(1303,1139543212379734217),(1304,65289816489413132611166344),(1305,9335043359741414219832),(1306,68725986951197),(1307,94012271190066),(1308,74960485185552973719994464),(1309,136905573015644),(1310,57128644878783260614418486),(1311,1139547609687875765),(1312,63227757641747),(1313,563003285574426704),(1314,1044962122311344342),(1315,73146948904729977818603690),(1316,1121521666105114777),(1317,1135041812513849523),(1318,8117553791807177547798),(1319,116004383023126),(1320,8929070911221921120426),(1321,129755929501835),(1322,284757342196298330348913704994),(1323,136905372663977),(1324,9187518998433074962585),(1325,102815948316826),(1326,842273747780214938),(1327,9298240001317547622554),(1328,846779546028163211),(1329,11476000782),(1330,9150404751430072582169),(1331,102816284008602),(1332,563016480385097753),(1333,133606166577322),(1334,9150404769024406110233),(1335,15089733922307694616582),(1336,68727597441077),(1337,68725651284021),(1338,14942272563556993163270),(1339,53332421574685),(1340,35738087759897),(1341,102816485294234),(1342,106115020095645),(1343,15089981642829269000226),(1344,1139531114798727325),(1345,133605831155925),(1346,1085482422853238959),(1347,103366643802266),(1348,133606166700245),(1349,1139544860908757171),(1350,5838675982),(1351,1044962122311000233),(1352,124259445063818),(1353,7584153697),(1354,8966158076695654613196),(1355,1121529913046163637),(1356,7121294495598012334134),(1357,103366643761299),(1358,6107144206),(1359,11207565326),(1360,522480785270726711),(1361,1135012671898673308),(1362,98416425255046),(1363,8966135548799832473746),(1364,16616688737389691836617105506075492358),(1365,463924093771964433),(1366,127005875363990),(1367,64684099083895969310842941),(1368,788210208669253766),(1369,8523413684433464967302),(1370,1135039063399309484),(1371,7969889744139572134023),(1372,9335151499467107565724),(1373,1876088),(1374,517946396499173414),(1375,1139540460714762419),(1376,127008760782983),(1378,1035927976296177703),(1379,1121528813870399654),(1380,1139547611231740086),(1381,8597079050343285055622),(1382,132506319167658),(1383,7584153617),(1384,1425430),(1385,385046),(1386,3691372569),(1387,100065759461423),(1388,1237039),(1389,5838921775),(1390,131953609867318),(1391,1425559),(1392,1080966175620202523),(1393,62128917135374),(1394,56630687907854),(1395,1040432130981740683),(1396,1089967324742025232),(1397,8929251051358054056050),(1398,1026926829993582734),(1399,8412584591307698462866),(1400,1139547061408456877),(1401,9335169527061367193780),(1402,864790096045736000),(1403,15168020650),(1404,824256600088977543),(1405,6510313489),(1406,102816283992218),(1407,133606166544550),(1408,1035945574924869696),(1409,133606233923750),(1410,76473487157030168680571050),(1411,139103389049005),(1412,139103388950701),(1413,102815948423322),(1414,102816082665626),(1415,9150287705671201398812),(1416,9150566928848098377817),(1417,837755298839748666),(1418,1085497817962438868),(1419,6510280721),(1420,1139547611231781052),(1421,106115422920864),(1422,1017933375103950986),(1423,124258371461295),(1424,103366643802259),(1425,623979815139066186819253272730),(1426,139104597450940),(1427,132506319184045),(1428,1121530463741853863),(1429,134702725243019),(1430,66528037666919),(1431,134705611301043),(1432,8892357580805304320145),(1433,1139544860908757149),(1434,133606166700233),(1435,75263159357832243644145800),(1436,9187528014429429596364),(1437,414381198463688733),(1438,134702456807590),(1439,134704335896755),(1440,1089973376687440038),(1441,1067447679351627914),(1442,127557711364185),(1443,1139514067401810000),(1444,1080963972637270070),(1445,9187582055974079889589),(1446,869294795721416758),(1447,9298276039463032750258),(1448,16617053857906804222925970537476907014),(1449,4362559517),(1450,119311374590104),(1451,1134986279256858705),(1452,702640713217220636),(1454,119860794843274),(1455,125909249769676),(1456,15369781466),(1457,1876186),(1458,1135033558256771143),(1459,12282093703),(1460,9187577558970112794774),(1461,9150666051479267508390),(1462,8707881118572953829547),(1463,1062973769357050028),(1464,111612913893547),(1465,1094504467326779566),(1466,79172421288017),(1467,1121523862846480534),(1468,1135039062660710570),(1469,564555066033151200969620537478),(1470,1116991675178483832),(1471,9298249001915302977622),(1472,9298023757610624966720),(1473,846779546229465235),(1474,118209782366361),(1475,1139543211641372845),(1476,1067456478330634413),(1477,1135043461781430389),(1478,124806650757288),(1479,8412557571359201657000),(1480,68915413320611904489603206),(1481,8043694750228364476572),(1482,544999334170386488),(1483,15089733908563463725062),(1484,123615100178949695544115210),(1485,133056746537130),(1486,65893393987040002136301714),(1487,102815948316811),(1488,68915671624569631903293594),(1489,788223404419457159),(1490,8412584595156257628305),(1491,1094478076094898346),(1492,842270998262898835),(1493,133603213631623),(1494,8412557571358731862166),(1495,8412557571358731853959),(1496,136905574031573),(1497,7969817682696907849863),(1498,824254950485901447),(1499,846779546565165203),(1500,1017916331868340363),(1501,138554573078698),(1502,118209782366355),(1503,127005875388591),(1504,8523422685585472848022),(1505,977364692157743238),(1506,8375812721792775446682),(1507,9298280542513910939817),(1508,56631426211878),(1509,68727060832285),(1510,517946396499173398),(1511,1139513522210095258),(1512,810742502202212376),(1513,100617059377302),(1514,8412526040113959207050),(1515,100617462005907),(1516,6752256017036995592327),(1517,119857236893723),(1518,119857236893710),(1519,75264524642109965081100456),(1520,139104932995265),(1521,16175112385),(1522,139104933011688),(1523,1139516821147631786),(1524,1139544861982597307),(1525,117659959230487),(1526,66526963793945),(1527,837753101695549498),(1528,98967590600800),(1529,544755279439118145865691332752),(1530,837755298705260571),(1531,963872585039691799),(1532,8486186851289478258711),(1533,564555065922452710034360025104),(1534,1035926881885814886),(1535,139101174407328),(1536,56628540203022),(1537,8486340022605814620207),(1538,12885688380),(1539,4966629423),(1540,47832514355238),(1542,1135024766727962710),(1543,11476000806),(1544,385062),(1545,132505849667754),(1546,35738154885145),(1547,8412557571358731739271),(1549,1135039063398908045),(1550,968367938397724810),(1551,1116998272918749249),(1552,134702725259445),(1553,120402966142999),(1554,12282380335),(1555,1121465033202040861),(1557,702630267789516856),(1558,9187442387752862580765),(1559,3959660561),(1560,16711983320),(1561,837769598330101899),(1562,1099011913835569335),(1563,3154329617),(1564,122408351372412926619615298),(1565,123315045737123898500644930),(1566,124259512172683),(1567,127005875183751),(1568,837770148085809267),(1569,846779546430816403),(1570,1117024664487215270),(1572,385066),(1575,64684431138816591129526358),(1576,15905726561),(1577,8523422707027896008870),(1578,1010266066567239224463664250930),(1579,7895909093815544946774),(1580,20605468108575674564080548788530642978),(1582,136905574195431),(1583,31339772698638),(1584,1080981564823371862),(1585,74961296887361746305032252),(1586,1085485170021490774),(1587,117655328194646),(1588,119311373836374),(1589,121503618965521),(1590,68725986533393),(1591,7895909093815544889361),(1592,126456052375686),(1593,91812912316438),(1594,106115020071065),(1595,7896075754493575372886),(1596,117660629778492),(1597,563012082338586641),(1598,7895769475629287972881),(1599,76473745609623176538374230),(1600,68723436568605),(1602,1117010368218447958),(1604,963832449912717329),(1605,9150548936445525672001),(1606,12684107832),(1607,62129655521297),(1608,1085485170893176848),(1609,1121523865866567833),(1610,9187564041575570153625),(1611,544965794837422121),(1612,53332421509149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082559,get4 s2082559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ee3c6827b18fd 0x1fa40a08ac904ed 0x1acc62a427981ca 0x19840fa8a92857b) (w 0x19d416382a7057a 0x29ba1b9c7470fca 0xa9c15e87470f9e 0x1e3418482fb05fa)) (q (w 0x1fa411d86110c5a 0xa9c05b8bcc85f7 0x17440e086b30cbe 0x80c62c82ab0b9e) (w 0x7240e282fb040a 0x8ec13c87ed06e6 0x1e943a387e50f9e 0x1fa408a862d0f1a))) (q (q (w 0x1543b980e50c22 0x9dc0a08be10fd6 0x314a02ac7e3053e 0x1422072c52b0bf6) (w 0x4fc4f841158406 0x50609f815909da 0x71633986a90955 0x81611282310b25)) (q (w 0x1d2211dc41d1661 0x1b7c13cc26b04ca 0x119214fc2410116 0xd9a155cb290562) (w 0x128418f8693034a 0x147c1b284150832 0xa8405384e70a42 0x96412f87490dbe)))) (q (q (q (w 0x1d1c3f287cf04a6 0x1fac3f787e30f4a 0x29a0d2cc0d0f76 0xbee63286031382) (w 0xb541b9c0e102fd 0x69417d87ea882b 0x22120d2cc0d0fc6 0xbbc2d042fb81f6)) (q (w 0xc741b38b2d0826 0x10661b2886b063e 0xc6c2068b470a41 0xef451344ab86ca) (w 0x14264508be50ca2 0x189a2afc4ab0fc5 0x14143018581077a 0x1dcc2af81a48ac7))) (q (q (w 0x18220d2cc0d0f76 0xd922afc749045a 0x17f4324856b8636 0x14b45b688ec8b43) (w 0x1eec11c81bb0b42 0x16860d28c0d0b46 0x193230dc56b0f75 0x21ec202861b13ca)) (q (w 0x168c3f1874903fa 0x21941214673981a 0x175c043818301c2 0x99447683c70dbe) (w 0x30343398225045a 0xf1e2d08055034a 0x1c410d82270c11 0xf1c29688ed0b1e))))) (q (q (q (q (w 0x168c0d282390b42 0x14ac0a94071981a 0x289c5a9872282a7 0x107c48043c78fce) (w 0x168c3dd826f078e 0x1e940db81bb014e 0x168660681a50472 0xeb2339c5a316e5)) (q (w 0x7dc43d89410ad6 0x157c2d187e70ae6 0x25822afc2390ce6 0x16842af46738262) (w 0x1eec60681a500e2 0x1d1c316841880e3 0x1fbc3f487a50fca 0x1eec3f18c0d0fd6))) (q (q (w 0x70c2a4441980e2 0x3962d480e48abf 0x1c8c513864d0c96 0x1e0c1b2831b0642) (w 0x1e943f3874903b2 0x54e02a81530a56 0x2dac45a81c3181d 0x14ac0a981b50b56)) (q (w 0x1734228851e82a7 0x1a540e085e90942 0x29fc20984170d66 0x15040a987ed10d6) (w 0x1f3c03887eb0832 0x1f8c3d287470fca 0x1fbc0d28c0d0f76 0x168c2b58b1880e3)))) (q (q (q (w 0x23b45b8858e82a7 0x8e42d181530a5a 0x18a442a859282a7 0x18043f3829f0402) (w 0x1f9c2d1887b0efe 0x54e0a9856f0a0a 0x2dba14fc2271169 0x1c8c284852d18a2)) (q (w 0x1e943f383650642 0x8942c844198fc6 0x10642d58b190a5a 0x54e0a987eb0472) (w 0x268c20cc3b30aad 0xf1c3a4857503b2 0x154324864d0c06 0x106425e45a18f4a))) (q (q (w 0x1d243008a4903b2 0x1f9c28286250c52 0xe1c513890c8833 0x16842d484190aea) (w 0x1f9c1b283210e46 0x18ba20cc0550f4a 0x193427383c70aea 0x186c0a984190b56)) (q (w 0x303403887e30f4a 0x1faa038c1a50f76 0xe342a241538956 0xe3604a8866834b) (w 0xb5a1e3c1d11681 0x9140c181c301c2 0x12ae17183628833 0xa02282c7cd0f3e)))))) (q (q (q (q (q (w 0x13b43ff42818d02 0x2244fc45a1906a 0x19d601181248bd3 0x1462340c46d0a31) (w 0x2d0c0bc4691829a 0x1aa609581808d27 0x224a358c08713f1 0x1af62368b170bd2)) (q (w 0x8f610081c30479 0x4ac070831505ae 0xd940c081830636 0x21ae10989de90cb) (w 0x8945d048d98ad6 0x60a486c26f11b7 0x5245d049df81c2 0x29fe04388649457))) (q (q (w 0x233c42d88d90d71 0x2b0c53f80129587 0x1af458b84990f96 0x323418946bd8322) (w 0xb2409582751587 0x1b5c17180f71302 0x277c16b4b318db6 0x216c46c800e9687)) (q (w 0x7dc5a148d9919e 0x5344868b47812a 0x64446c86d50d02 0x2cc436ac6db0dce) (w 0x2c5a35ec6bd0dde 0x2cc437748d98932 0x2c0ce82d8921b 0x2cc65c7800d000e)))) (q (q (q (w 0x2e84114c22902f1 0x25c39e4b5b8686 0x2dc64bf871a96db 0x1c6a5b9c49905c6) (w 0x70c42b4c0b9292 0x302c4fc8c090102 0x89c1ae4b7396e6 0x1412605c3130632)) (q (w 0x5fc09583130636 0xb8c07b82c904ea 0x2df2282cb730f3e 0x230441a4b73961a) (w 0x61c2828c0d8e66 0x26ac4164c0f8d7a 0x1c7c24c897e9833 0x2dc2614c7cd0f96))) (q (q (w 0x19b40a14b718932 0x2e44c681438cb2 0x1c8438a81c9011a 0x3024164818302fe) (w 0x2dc417180f712fe 0x2b6c3cf40b98932 0x19b617c80b90cb3 0x19b45b8cadb0f39)) (q (w 0x61c6148c0f0026 0x5443924c098d7a 0x9445c78319131a 0x84c04b824d03a2) (w 0x1462607c72b0d5e 0x25fc6074c4782a2 0x147a607c85b119e 0xc640a88c4b91a6))))) (q (q (q (q (w 0x9340e88251171e 0x208c4448213012e 0x216c4678499181e 0x83c5c74c0d981a) (w 0x31364ef82d4981f 0x2196009809510c9 0x2192628c12b12c1 0x8ac18a4c0d981a)) (q (w 0x30360c38c0c98a7 0x30a262ac12b06e5 0x30266048c0d981a 0x2b0a35ec6bd030e) (w 0x226434880f712ee 0x1a463df846d0f22 0x17cc46782190ea1 0xcfc1a18bf112ef))) (q (q (w 0xe2561c3190626 0x14405180a50752 0x60c07a80f10cba 0x22ba028c6650302) (w 0x144043801310b6 0xc6c1988315035a 0x200c08784bb0147 0x202c14787d30e9e)) (q (w 0xbbc1758ac30522 0x43c0518c048753 0xa3c3e9874f1006 0xbbc17586e31586) (w 0x179c30e880d0f7e 0x203456182911016 0x20c01c80a88147 0x125402883dd07c6)))) (q (q (q (w 0xd9419881ad0cca 0x200c08782ef0752 0x29c424e87d30e9e 0x1b8c40680a306ce) (w 0x10bc2e840398f7e 0x2eac13a880b0bce 0x1d443f980ff05aa 0xe40a48145029a)) (q (w 0x1af4407880d0d22 0x14644c89488073 0x1c9a01cc0390321 0x14640787bf00a2) (w 0x1efc041c8c10e4d 0x4ac20a40a3901e 0x20e041880e8153 0xe41d4c1870145))) (q (q (w 0x103c36b40398d7a 0xdb41b8847a892b 0x25410a8012893b 0x1af62b583128ccb) (w 0x1b1a538c44909c9 0x19944fc4c05841e 0xd9418d83150ccb 0x1a1417a836698b3)) (q (w 0x184408781ed0ce2 0x148a17ac73b0f26 0x3012338c491092a 0xbd433886270562) (w 0xcc4196831518b2 0x61c35e83650636 0xd9a17ac039119a 0x24c40c0468585be))))))) (q (q (q (q (q (q (w 0xc3c00f8023049a 0x7e33f88a50256 0x1e6c011c42f099d 0x49401e801f0bf2) (w 0x19c4313817f01c2 0x260c39e878f09da 0x5140a6816102c6 0x61c17a812b0292)) (q (w 0x8a418a401f8072 0xbd634383348453 0x61c19ac5e90de1 0x2e3a00fc01f0f3e) (w 0x2ab40e882ab04a6 0x21c070801305ae 0x4ac466818102fe 0x105436a86718522))) (q (q (w 0x1a20ac1870256 0x2e3a343c5f311b6 0x47416b81f916b6 0x233431386250236) (w 0x17cc5ad8006823b 0xc5403181788d7b 0xd0c0fe8b8e914b 0x18a435e81a1114a)) (q (w 0x474306896701b2 0x233c46682910506 0x7e4005819e914b 0xd0c08d80ff0c52) (w 0xc4c16a82d3067e 0x233420a88a50632 0x7e00f8039119e 0x1c6a20ac52b07d1)))) (q (q (q (w 0x22960bf84fb01ee 0x165a2d6c5ad0b25 0xccc4c248db8bae 0x22944c0871b1263) (w 0x229600f80390256 0x229645289830f3d 0x1aba4c1c56b0629 0x440098c058426)) (q (w 0x196c0d686530442 0xcb438a87290e42 0x26140f689f90662 0x260c10788cd0d8e) (w 0x28ea110c28b052a 0x4e41104c5b8bf2 0x316c6058725027a 0x31fe16d865a8443))) (q (q (w 0x260446989310441 0x9d42048c0a8443 0x124431385e50ba2 0x1cc4392842f0e32) (w 0x321e1588a3a9907 0x88407b89311905 0x95c363422191a6 0x27e404a8013161a)) (q (w 0x4a64dc8cd1907 0x2c8a64ec095161a 0x2540098b0d042a 0x8d42c84b2393f2) (w 0x316e62d8b22993f 0x328604780930285 0x302c14d80b10306 0x1c5439080f705f2))))) (q (q (q (q (w 0xc4c15a8a3a9947 0x24c44c08ca3190e 0x316e2628c5b1263 0x11da641cc831815) (w 0x280431384270922 0x3dc4668c830bf2 0x70c2ac872c9907 0xb341c4838f0a4a)) (q (w 0x2ec13e8a410ba6 0x1cc40bf81831942 0x131407b82f91906 0x2e8a2e9c7150e42) (w 0x13ec2e9472d842a 0x644452822118b6 0x309a110c039003e 0x290638d85d38666))) (q (q (w 0x88600f80390442 0x18a25d1c2ad150d 0x57c0bf4c278afe 0x321c332831898b7) (w 0x125c23c4b239646 0x31643cf4c838716 0xaaa110c8a50442 0x229646681df04be)) (q (w 0x216c62cc9610025 0x5442e988cf0d5e 0x321e095846d0a32 0x3016467885b1809) (w 0x302c16a811b13a9 0xec5d94ca38522 0x189c306846b0342 0x46c3134bb3919e)))) (q (q (q (w 0x302c18982d5056a 0x4c04a8418994b 0xccc18a8201180a 0x2f4c5c744198636) (w 0x22941264c05961a 0x1abc452c0970426 0x912653c8cf10b6 0xb5c0a181c300b2)) (q (w 0x60407080f501e2 0x329c00980950306 0x261427d87210e2a 0x10640c88519098a) (w 0x329465182f908da 0x8c4004419990e 0x8e14888330256 0x5444c2c9b91765))) (q (q (w 0x9944ce40238046 0x259c16b862503c6 0x3fc2f980070972 0x234c0a888891766) (w 0x233414882830046 0x10640c880a9119e 0x15ec64e8b8e8047 0x1a54417862907ee)) (q (w 0x101c20684910926 0x2334290851f0816 0x1cd43b388210fbe 0x25460287849113) (w 0x57c62d818101c2 0x1cd4466888906ca 0x88420c8023194a 0x16b200fc039003e)))))) (q (q (q (q (q (w 0x17a43c44023841e 0x235a110c1870db6 0x24c20cc4070926 0x148428f812f025a) (w 0x1f04641817f0306 0x1c7c27d87b90e86 0x299a097c0f70f9a 0x88409747858256)) (q (w 0x1742110c01f0f12 0x10bc338811d0bca 0x19c613a82910f92 0x5245958b5b15e9) (w 0x18a4313874503f2 0xb4c08d811701fe 0x222646787c305aa 0x1e43a246718ce2))) (q (q (w 0x183447e80d90d7a 0x19c43de814d023a 0xa4414188cf0f86 0xe40c8846d1112) (w 0x1e600f86db0442 0x3d4078840b0831 0x229456885210a3e 0x1f041488985009e)) (q (w 0x1c7c27d87b90e86 0x3292027c7cd030e 0x61c02782d518aa 0xe400f822100f2) (w 0x13e08c86e2803f 0x7c03cc79101ee 0x8840c380828443 0x1d42110c01f0f7e)))) (q (q (q (w 0x2b0c16a814901fe 0x259c48b4419919e 0x22bc0a48ba1023a 0x29fc009885b0ea2) (w 0x1efc20c82910506 0xe4467801f100a 0x7c37181910442 0x28d200fc01f0752)) (q (w 0x60c07b871b092a 0xe600980950cb2 0xac408ec2550d8d 0x233428f84910c4e) (w 0x194c05d84768443 0xbdc31386830922 0x6457682a10562 0x204029819503de))) (q (q (w 0x260416682c9093a 0x9d41af80f713f2 0x88200cc8cd0c22 0x6438d879f09f6) (w 0x6240878039049e 0x12643774019831a 0x1b0a110cafb0a3e 0x1b0a17bc73316b2)) (q (w 0xbdc27d883516ae 0x6340c482218442 0x1e144c040198032 0xbdc24a852085ef) (w 0x17a436742f7831a 0xcd43cf44198e36 0xe417b841909f6 0x6600c818d0312))))) (q (q (q (q (w 0xe6207840d0dd5 0x2e3a17bcafb0de1 0x18a419ac2630af6 0x1276595800a8833) (w 0x147c01c84910831 0x1066466818d0a42 0x125c61d846f0305 0x13ec38a87290e42)) (q (w 0x1b3c5ac80890a46 0x6340c4841909f6 0x60c23984008833 0x2d5c044846f8a46) (w 0x10660c684190de2 0x189c0fc849d0339 0x229c08d80ff0c52 0x233c20c82d505a6))) (q (q (w 0x106600f8019119a 0x2040438aed0025 0x62420c82208cb3 0x1e4220cc01f031a) (w 0x106403c46718bd2 0xb5a341c01f031a 0x2b4c07086bd953e 0x1e1609589588e43)) (q (w 0x7dc5c748899446 0x60c07082d71112 0x196614188050cb2 0x1d4405482190631) (w 0x196446782d501fe 0x63420c86e30d06 0x7f4317401f803e 0x10662bb85568153)))) (q (q (q (w 0x233414580a90d8d 0x11a452540a9841e 0x139c05489b90c4e 0x6440b78165062a) (w 0x139c57d40a9803e 0xb8c164462f803e 0x1e7c41a868381ee 0x18bc48648898f9a)) (q (w 0xa2c64d40a98152 0x4be0c3812f1262 0x61c0978a410f11 0x144426c84c509ce) (w 0x4be00f80a9030e 0x139c0978b230f3d 0x2a40c3851109b2 0x2e8c5b9412f803e))) (q (q (w 0x144426c850504ae 0x4bc05481871852 0x18be07b8ad1003e 0xbe405c85050025) (w 0x18bc3ce40b99852 0x61c09788890172 0xc4a054c2750152 0x2702097c16f02ca)) (q (w 0x302c0dd8313124e 0x2a4097851109b2 0x19943ce462f803e 0x19b400940b98172) (w 0x30a405c88350a0a 0x144426c83190c5e 0x2a600f80a9025e 0x303a05cc4690c19)))))))) (q (q (q (q (q (q (q (w 0x189408d82d703f2 0x2e43088abb0c4e 0x5940b783150152 0x236435c4505803e) (w 0x3e42d886b001e 0x18be24c8a7f0ddd 0x61c0548b170da9 0x126431787ca8ccb)) (q (w 0x61c00780130cca 0x3e00f80a902de 0x3a317c4990a3d 0x3e054828f0a0a) (w 0xb5c0fc8023171d 0x184455d86250236 0x2e431384630a2a 0x3c28884d70152))) (q (q (w 0x30240c84505803e 0x3032007c505001e 0x14440c884d9194a 0x2a400f800f025e) (w 0xb5c5e0899c801f 0x233408d84b9066a 0x2e411086270c4a 0x144426c8a23031a)) (q (w 0x3c00c801f0312 0x225c24086268153 0xb4c189811b0442 0x136451180a905aa) (w 0x6240c680190a22 0x1dda007c01f001e 0xc5437182150d62 0x3c0b7818702ca)))) (q (q (q (w 0x3c0514019803e 0x77445740198032 0x29fc16b83150026 0x1b8c08d816f02ca) (w 0x2e41d486270322 0x1efc00c8791051e 0x14200cc01f001e 0x1d42054c00f0d22)) (q (w 0x594402868713de 0xa3c14180a302de 0x7c00780190152 0x6409780828033) (w 0x6600f800f0f7e 0x20e371865900f1 0xce45f889770ce1 0x20c18c8313066e))) (q (q (w 0x63428886e309b2 0x7c00780190312 0x661de84bc801f 0x7e313862508c6) (w 0x4c041cbeb15a5 0x2a621887988147 0x1bea05cc49b0a45 0x1bfa0b7c8e114ca)) (q (w 0x2b3219ac8e1121e 0x16412043a9841e 0x3d407881810286 0x2b42240cad3012a) (w 0x3ac569450581d6 0x19660058bd48a2b 0x34c0bc85a900fd 0x193414d822b0012))))) (q (q (q (q (w 0x31c09246658ca2 0x2284300829b118a 0x1b1c3bc80430c4e 0x492336cc310ef2) (w 0x11c426746718086 0x34005815488e3 0xe1c2d7864c8d0f 0x18a43008579144e)) (q (w 0xd045f846918c4e 0xc9c44e46b1868a 0x2a7422783d7011a 0x147c1d384cf09a2) (w 0x4cc277817f0a42 0xf5c0488b508dab 0x134454e8435089e 0x148428f83a7099e))) (q (q (w 0x19aa048c13309de 0x9023bbc0f90cae 0x9ac3634889843e 0x168c41648a584ca) (w 0x23662d186ea915f 0x5fa470c3451711 0x206a238c51f08e2 0x179430e490d9192)) (q (w 0x1994189490f8c92 0x141c1a3814d147e 0x291a332c1911502 0x19b2493c1bb0456) (w 0x14f42d585a91492 0x2922498c00f030e 0x1354281866d1192 0x25de58c8997068a)))) (q (q (q (w 0x13924c2c3451441 0x2924448899d879a 0x261433684b9119a 0x25dc14d814f019e) (w 0x19940c389311436 0x1996007846d0a32 0x28fc32c8a49122d 0x1464188831309b2)) (q (w 0x16a4470853d08da 0x24c6332800f0ad6 0x25de32684d90625 0x16424e0c81b15d5) (w 0x25da510cb8d0cb2 0x146433289310ad6 0x1e22332c00f08da 0x1994498c09513f2))) (q (q (w 0x2b6c3c846658026 0x291e1a28c529483 0x261426c8345170d 0x1de425c88909497) (w 0xb8c36b4a65947e 0x162c2724ac38dde 0xc4c32685290b17 0x141c1a3814d0c96)) (q (w 0xb8c5a44aeb9502 0x2dc424c861d0a46 0x2c8e2b5864a95db 0x2bb626c8aed0bca) (w 0x9d434188370f31 0x1a0e576856b0626 0x2bb600985a316e2 0x26ac1b284e71245)))))) (q (q (q (q (q (w 0x12aa341c683105a 0x1264171890f0636 0x248e4c8864c921f 0xd141a0826b0cfd) (w 0x2dc424c890f1246 0x24c40098aed0d06 0x2bac0c88a410026 0x4c00786650d02)) (q (w 0x193447e858a8ccb 0xd1c0a6864b0ca2 0x1ab22c5ca810a0e 0x17cc341c9a70432) (w 0xc5418982830d8e 0x166446788cd18a2 0x23f600985a30b56 0x46c16b81f91661))) (q (q (w 0xd0432086270c4a 0x23f646688fd068a 0x2e3c07f820d1549 0x18a4022857f024a) (w 0x37c4668a49070e 0x13642818469062a 0x140e326864912ee 0x286c23688cf0b16)) (q (w 0x248e1e88592921f 0x2c498c19d05a5 0x15ac4874a1b800e 0x233460b48fd91fa) (w 0x2a0445187449503 0x1f1a576c8cf0b56 0x1894135855b12da 0xd141a0864115ea)))) (q (q (q (w 0x248a576c59915da 0x2a043a28c4d0616 0x254576890f068a 0x23f600988cf11fa) (w 0x2a04451c8a30ea1 0x16ac281490f919e 0x15ac467890f0376 0x162c0c888fd0f7e)) (q (w 0x11b428c8665119e 0x291c5794503801e 0x227c18986c70522 0xe14287888c91fb) (w 0x8c4326490f8706 0x1b1c5d781ae948f 0x2a0616a82d70506 0x3fc4d385a30d59))) (q (q (w 0x19342cc8a471502 0x227c46784d902a2 0x2bcc2cc86829503 0x2bcc47e85f30b46) (w 0xc5418982910506 0x3092341c8cf1502 0x14f42c84a818522 0x682576cb31171a)) (q (w 0x764296859707a2 0x233c16b8aed0be6 0x2b641858341068a 0x1a0c5408c25001e) (w 0x1a04281800f0026 0x136452346838cca 0x23f60dd81b511fa 0x228e5f885f31145))))) (q (q (q (q (w 0x27ac16a81170571 0x233c47e88a30506 0x199434187bf0ad6 0x140e340800f0a06) (w 0x2a6c5c988db0535 0x3144009429b8622 0x1bc427686e08ccb 0x6443328a5a8d03)) (q (w 0x228e04a8a9c8d07 0x26ac47ec7fb0e5e 0x291e23588c493d7 0x1ef404a8a9d0e3d) (w 0x4c13289ea9503 0x228c3934aed830e 0x234c5768b318fe6 0x1faa576c1870026))) (q (q (w 0x2d464d58b4984f2 0x1f8c3f8872309f6 0x1a0c0c38aed0a2e 0x1482341c1bb0a06) (w 0x4ac1144aed8072 0x25243914b5b8302 0x2ece3dd87f11713 0x2f563978333105d)) (q (w 0x1ef438f86d50f11 0x30163e087430f72 0x1fea604cc2b0f7d 0xcfc5024c0d9362) (w 0x1b1c32c8318940b 0x260e3548982981f 0x260a60bc12b1409 0x260e009809514c6)))) (q (q (q (w 0x1b6c614c4ed15f5 0x260c615c7cd0f7a 0xd9c62f8242989b 0x145c3dd878d18a3) (w 0x4c04a8503189a 0x1efc6288790989b 0x4c04a8c4d18a7 0x3f40668974989b)) (q (w 0x302a62dc155000a 0x127462d84290d8e 0x27ac2bd85790ade 0x12d4618887d0c4e) (w 0x30b224ec51911a6 0x1eec39187f10666 0x2cc224ec49d0a2e 0x12744f5c7e30a2e))) (q (q (w 0x140c3418c4d030e 0x23ac377449d8026 0x302e290840f0d07 0x302c36b8c290f1d) (w 0x20d4475879e9817 0x1e3a605cc0b1853 0x13b4616c7ff11d6 0x314c6158c0b1852)) (q (w 0x2546284c0b812a 0x302c28b87bb0f1a 0x1fc44478b889817 0xb8c4a44b898f76) (w 0x1cca614c7ff0e4a 0x1f7440e87630daa 0x287a614cc2911d6 0x30a438d879d0666))))))) (q (q (q (q (q (q (w 0x200454e87349853 0x234c60280951852 0x61c0288b890a2e 0x4c281849d1816) (w 0x4ac531831480a3 0x4c04a80130302 0x12760288191068e 0x1d225c4c7f509f9)) (q (w 0x1f9c532826b1496 0x26ac0af818094cb 0x1fac602c09506ca 0x1eec28c872314ca) (w 0x83c14d86489817 0x304338429b8b56 0xc4c0aa865901fa 0x145c33688ad0622))) (q (q (w 0x243c14d84b50ef2 0x30625a87790a2e 0x3f632c86870631 0x1c7c3de80910f91) (w 0xd943e087430f72 0x12d4060831b1142 0x3060c38c0b0a2e 0x27aa14dc8c70301)) (q (w 0x1a52060c1870182 0x1cca336c4f909ea 0x19c61b382e3180a 0x1a1e3c78a9d0e35) (w 0x1cca338c0950ce2 0x2a743ff49eb91d6 0x27ac4758095180b 0x19fa4f5c5170026)))) (q (q (q (w 0x168c324826b0bfa 0x1e3c38d80910f36 0x27ac3c9873b0f16 0x145c33888fd04ca) (w 0x4c28b8a810026 0x25460287328123 0x19c425586868ce3 0x24418d8a81012a)) (q (w 0x145c59880130a2e 0x12740c380c1190a 0x146281801300a2 0x296406c867503d1) (w 0x40c16b81f9096a 0x29fc36f409190fa 0x24430640c18f76 0x2e1425a81910c4e))) (q (q (w 0x4c02885030182 0x6442c585188183 0x1a442c0449d919e 0x112c24788730a9e) (w 0xb5c0fc8091068e 0x40c43e81910522 0x127428b8b85096a 0x14446688cf0182)) (q (w 0x1eec2e987f08123 0x54a060c1870e46 0x1eec28c80c114ca 0x30604885030fc6) (w 0x29642a7844b091d 0x291c092803b03d2 0xa4431382d703f2 0x2e1425a810310fa))))) (q (q (q (q (w 0x2440c380c10a2e 0x1eea048c051119e 0x306281805110ca 0x1ef20a9c86500a1) (w 0x140e28b849d9362 0xb5429489e9091d 0x148c27384910c96 0x140c3e688830a42)) (q (w 0x54c3df86db081e 0x4c17c8191012a 0x14406081030122 0x2460fb82d680a3) (w 0x2a02281c2d5171e 0x145c028818702a6 0x11c2028c0130182 0x27e43c340c1827e))) (q (q (w 0x2b6c50e879e82a7 0x54e038809502a6 0x25456d849508dd 0x1c4294ca4108e3) (w 0x1e1a2c5c0510026 0x4c40c045d395b6 0x2b6c339871a8ce3 0x61c2e9c0130ba6)) (q (w 0x162e02880710b16 0x1c82339c1c31821 0x1a1e0098675812a 0xd545c3458b8b16) (w 0x21960fe826e8d23 0xbbc330866d0a3d 0xd941b3832b065e 0xcbe207846e8657)))) (q (q (q (w 0x2540c082ff0481 0x1862439c36505ff 0x1b8a30cc5370a66 0x40c35e48fd92b2) (w 0x25435ecc510f0e 0x27ae50e880093d3 0x2906628838d0f1d 0x290252cc38d0dc1)) (q (w 0x2b2a520c0950a2e 0x2cfc0fc848f0062 0x2e1443e862705ae 0x4c25a8a410206) (w 0xf8c2508b888063 0x2944c485210a46 0x27ac31687d1081e 0xc452c838d0ffe))) (q (q (w 0x4c04a851713d2 0x162c0c8815d00a2 0x27a61c687f28063 0x14400980310f52) (w 0x1c72018c58b0a2e 0x2f724f5c7a71146 0x27ae4f58a41812a 0x162c28b80510026)) (q (w 0x1ef2018c031030e 0xc43d0809510ce 0x144009858b0a2e 0x1f8407b878e8063) (w 0x18ec1ef8a1080a3 0x238432c43df8c6e 0x249c363458b8622 0x2882493c89f0b16)))))) (q (q (q (q (q (w 0x2942508c5a304ca 0x2b244938a21041e 0x222644482f4924f 0x1342502ca050c4d) (w 0x2966275852107ae 0x313a532c20d0629 0x1ec0bb4a7f8292 0xc00281549503)) (q (w 0x2c5c78bce9597 0x3f636380fc9663 0x2c5c59fc9f90dad 0x31225b8cb710932) (w 0x53452d4b878402 0xc4c4f7886c94b7 0x25439080129713 0x1d763ae8c3a8e43))) (q (q (w 0x2fee003800d17f5 0x30161a08345181d 0x1a22605c2b10d8d 0x345c6800b17be) (w 0x2d2c3134bdf800e 0x2cde59b8a49008a 0xd4c59b850b0c95 0x1c0864b378c06)) (q (w 0xe1c022857f024e 0x292431486270c02 0x4361aa8a80808b 0x4a1fac5a507e9) (w 0x2e320a9c98302a6 0x2a065f288b303fa 0xe0454084491339 0x223459b8297008a)))) (q (q (q (w 0x11628c8507021a 0x10c03e8a490251 0x114069800d02e6 0x141c086888d166e) (w 0x54c29486650a32 0x260c03880130062 0x10e43285c68063 0xd5428585b30c99)) (q (w 0x22840fc8b40808b 0x1b1c50d410d8c52 0x35c1a9817482a7 0x14a60d089308893) (w 0xc20a3c14b028e 0x174c03840318d0e 0x4c33a80311306 0x12644bf84808063))) (q (q (w 0xbbc19588888297 0x1e8c39f836705d6 0x12641b280950f56 0x1cfc3d1814b1312) (w 0x4a0a5c4c50f6a 0x1464009814b10e6 0xc64c180710062 0x1a640cb88e50725)) (q (w 0x4f453a865f0cfa 0x3e20a5c36d0272 0xbfc00940f98cd6 0x65e1b285170f4e) (w 0x65c04a838d0d79 0xc600980311306 0x65e2d583551631 0x67a175c2871709))))) (q (q (q (q (w 0xbfe18888ad12e2 0x308c195c6750f21 0xc4009851915a6 0xc44c187a886ab) (w 0x16ce30686268903 0x83c2d583d30b25 0xc422e9c517008a 0x145c4f4460d8b12)) (q (w 0x4c01883550902 0xd5652289948063 0x17b2240cabf15e5 0x10b426745ed8816) (w 0xcfc3a4442d89a2 0x1c00686ae8cd7 0x34356467d8016 0x222a357c00b000e))) (q (q (w 0x1af63ad88150fb2 0x8ce1ac823302e5 0x21962c8822716dd 0x21ce2ee85270bbd) (w 0x22262c783e70c99 0x28da1aac56f06a9 0x21541d685930636 0x1dfc30086290776)) (q (w 0x277443288888eff 0x222e441871e9113 0x18b427384ef0c96 0x15bc13d877e9263) (w 0x249a3bfc5a30e72 0x249e2a08bdf068a 0x1f124c1cae30f8d 0x1dbc4cec7890c72)))) (q (q (q (w 0x2a7c2ac49e98062 0x286e3b784030712 0x14741e284e709c9 0x17e4312451d87fe) (w 0x286c503896c946f 0x26542ad87c7140f 0x131428c84b50c52 0x1dbc04a89e90f7e)) (q (w 0x29143144a758062 0x2a042ad8a069503 0x1ef428b83550f8e 0x2544f487bf14ea) (w 0x1e821aac0310ede 0x1e243e189270efe 0x179455087a08eff 0xf142c98879041e))) (q (q (w 0x16ac3bf87c715c6 0x1e243df877915ea 0x4fc0a5477f9346 0x80412281c9085a) (w 0xe8c2cc859d0b26 0x26944b68401078a 0x15bc3e3840d15c6 0x1f34276887d0ab6)) (q (w 0x146423684b50efe 0x1efc3a187c1098a 0x1f24292876f012a 0x1e244f483550a56) (w 0x27e43dd414b8062 0x52c1aac7bd0a2e 0xc43c4876f012a 0xf1453185968297))))))))) (q (q (q (q (q (q (q (q (w 0x19222cec76f1436 0x173c47d85e50636 0x173a3bfc27b027e 0x1794095820105ca) (w 0x12043248bcf0622 0x1b5438f42e58682 0x1e841728af31106 0x1ee43a187c10efe)) (q (w 0x168c31687c90f7e 0x17ac08a42e586aa 0x325c2e78309030a 0x24c208ac27b027e) (w 0x12942f683a5129a 0x3cc32f86990726 0x11b408a8ad101de 0x1f0426283c90a32))) (q (q (w 0x2543df87b90e86 0x109c28e41158ede 0x12640c284770256 0x1ef428b87bb01ee) (w 0x10345718401022a 0x15043df82e50f8e 0x1f243e5876f012a 0x614079842c822b)) (q (w 0x17b418d83130256 0xd542f384ed11d2 0x173c13a827b0f42 0x1f2408a87cd0bce) (w 0x1f042ce85250a56 0x2543c487bf0e86 0xfa208ac7cb0ede 0x52c08a42e59316)))) (q (q (q (w 0x235a08ac9e90062 0x175c312414b8856 0xe4e26b864c86ab 0x1c7a1d2c58f10ca) (w 0x1034237448189de 0x167621887c68a3b 0xc408a87210edd 0x45643387a08063)) (q (w 0x19621d2c3a51111 0x1a660fe85eb844a 0x1fc2304c34f0c11 0x1e9a390c6df18de) (w 0x2dc402a477f9482 0x21e604a877f0a2e 0x1ebc3d88b950f69 0xd3c1a58b8c9107))) (q (q (w 0x249e1b582691113 0x7f4498c1f70aa5 0x227c2c58976929b 0xab415a85de8b17) (w 0x122c23e812292ef 0x281e54e877e93d3 0x1d2250dc8670f6d 0x54a53ac0fd0a2e)) (q (w 0x30bc3934153801a 0x2192550c1891503 0x249c1d24abf8a7a 0x283434449278b46) (w 0x3004003800d0016 0x2e34432853d0b86 0x8b40098c75069a 0xcbc59f434d84d2))))) (q (q (q (q (w 0x21e454e8b58865f 0x225446980950a42 0xad419782770a2e 0x9b404a834d06b6) (w 0xdac493822d0026 0x31d454042778062 0x9dc3d48bf10dc6 0xdac116826d04d2)) (q (w 0x23ec35242778062 0x3400588730262 0x14f432080070cfa 0x2d34444874110ca) (w 0x25cc116831b04ce 0xcbe018836b0696 0xd3604a846f00a9 0x2541a6851717b9))) (q (q (w 0x1521a6c9730072 0x2a743d3851713f2 0x25cc1a687870e3a 0x4c13b832f012a) (w 0x22c338432f8062 0x2fc439382670dc6 0x25cc1a5832f0f52 0xc4009836b045a)) (q (w 0x16642de8824865f 0xe2410085930aae 0xffc2008241078a 0x19621a6c08b1556) (w 0x2e344328b790a7a 0x11be04a846e86b7 0x10343cc8ae11301 0x11be02a8c7508de)))) (q (q (q (w 0x1742cd8499040d 0x100452185bd0b7e 0x2541a686f10dd6 0x99c0fe81f70072) (w 0x154237835b03da 0xc4009836b045a 0x20ca02ec32f04ee 0x166431e879f11f6)) (q (w 0x134410083c50b26 0x1c72103c13f060e 0x1cfc3d187ab0daa 0x17843bf82070f0e) (w 0xab415988d313d2 0xdac18d8c75056a 0x300441242078a2e 0x164c2cc85bd0f32))) (q (q (w 0xf141c482010aae 0x2541ff84010482 0x7f40fb834d8072 0x174103835b04ce) (w 0xc4009836b045a 0x202a02ec32f04ee 0xaa4292852b0b9e 0x72432e82c916f2)) (q (w 0x4dc18082010406 0x61412082430276 0x1f4c3a785191846 0x1e4404a8c01100e) (w 0x25341ad41c98f52 0x23ec405852b12ee 0x72428b87f3027e 0x1ea404a8c01100e)))))) (q (q (q (q (q (w 0x9dc197805d0f22 0x4c1b5831b045a 0x7944a0405d8062 0x14b410d89010006) (w 0x135c44885fd0b26 0x98c3268649171a 0xe9429c836904d2 0x298c2c941c98b46)) (q (w 0x181c28783e70407 0x98c3268649171a 0xe940e4836904d2 0x72600980950b46) (w 0x154009818d08e1 0x2d6213bc031040f 0x234c04a8521140e 0x72400982770a2e))) (q (q (w 0xc402e8189031a 0xc4103805c8393 0x1dfc5ee8b12840f 0x62410385170a42) (w 0x72401c8013012a 0x726018805d031a 0x7243d48aa10dc5 0x176018805d031a)) (q (w 0xffa0e4c53d16dd 0x30bc3714207812a 0x1f8a13bc7a90e4e 0x1fc4154c6df18da) (w 0x298c4ab43018e46 0x168c324889f1442 0x9a41318095067a 0xcbe018801300ba)))) (q (q (q (w 0xd6e5c68b6101f9 0xd6c28b89f90e91 0x1b82237c3371532 0x14845ac840f153a) (w 0x234c14d809508e3 0x145c180459b812a 0x11bc1b5800f0b36 0x98c04a8993065e)) (q (w 0x4c02e826d04d2 0x2d8432c43018062 0x1caa197cb8d1522 0x2de432c88171796) (w 0xce45c68bf10ed2 0x2e4a237c33d066e 0x288c107820509c6 0x11bc1b5818d04e2))) (q (q (w 0xc0402e80311326 0x166e04586de88df 0x99c04a899308e1 0x1b8c463895888e3) (w 0x99c4c988d308e2 0xc419e801308de 0x119c1e5447180ba 0x38418c811f024e)) (q (w 0x298c0c081830256 0x3c39043cb83f6 0x99c04a89930796 0x1e43f143cb867a) (w 0x4c23885170796 0xc4237826700ba 0x264c1a6829a80f3 0x236c325429b812a))))) (q (q (q (q (w 0x294418884d909c6 0x4c04a8a6310a6 0x1fc463e86de869b 0xd3400787eb0e46) (w 0x145c1b58993036e 0x1e40fe81f70536 0x174180846f04ce 0x1b1a02ec0310026)) (q (w 0xab41168b8d157e 0xa6e56f82d480f3 0x67203cc05d00f2 0xb54169897101f6) (w 0xb5c5ec8aa48603 0x20244f986e2869b 0x40c33982d68797 0x119e02e80130a32))) (q (q (w 0xac42c9823d05a5 0x19343248b8d09ae 0x98c00985a3074a 0xa6e14d805c847b) (w 0x189c524852d0be1 0x19bc3d243a598ba 0xac414383a488df 0x11ba1d2c8cd0d8e)) (q (w 0x88604a81810442 0x1ea44078c810e4d 0xa6c13a83a50442 0x2544a78263047a) (w 0x17403c836b031a 0x119c28b80130062 0xc0454f834c8443 0x9c411282311246)))) (q (q (q (w 0x63404a84670442 0x4c03c836b129e 0x26ba03cc03100ba 0x145c4d485910616) (w 0xd6c1bf853b0a7a 0xcdc19c8153171a 0x83c5c982048443 0x14645c2828306b6)) (q (w 0x70c60888c2847b 0x9c61698971115a 0x2e3c3a4889f001d 0x138c102400f8506) (w 0x145c138800f1446 0x264c110836b047a 0xc402e8079119e 0x1b8c51687f2801f))) (q (q (w 0xf440d740318f52 0x4c5a3800e80f3 0x2d1c009400f80ba 0x246081809080bb) (w 0x192a110cb9d0625 0x27fc4d1401f803e 0x2c003874c847b 0x2f945a04271801a)) (q (w 0x1aba14dc1d90aee 0xe3c412434d902e 0x119e28b89ea874b 0x1ed2138c7f704e1) (w 0x12a4366446f8952 0x147c290840f0dde 0x181e48e87a088e3 0x155a31ec65917cd))))))) (q (q (q (q (q (q (w 0x1b9c5fd466f8712 0x29ac11588de8ce7 0x1c4c25488348cfb 0x11be23786fc8d13) (w 0x2c42352c5150e25 0x1fc2357c49f0a2e 0x1b56469851718ae 0x20ba373c4fb0e65)) (q (w 0x13b45ab472184ca 0x11c23a6c5230a3e 0x1d363a6868909da 0x1fc23bfc0390a45) (w 0x20d243cc7130936 0x30dc36f46e78dce 0x230e4d587fa9113 0x210a01bc0370225))) (q (q (w 0x44e28f8521081a 0xe246dc9ab0f8d 0x15a246fc26104c6 0x6ec304490186a2) (w 0x249e19c847e8c13 0xd324a0c0271239 0x234c08949a99386 0x1a045888b1693d7)) (q (w 0x2002238c4710e9a 0x4fc400474d9436 0xfb428649f38f6e 0x41408381a293ff) (w 0x286e20786ec940f 0x23412280590301 0x290e10c8596811b 0x298e00580071721)))) (q (q (q (w 0xa72540c55d0c3d 0x227c2814a998562 0x121c4944503867a 0x4cc3d34487805e) (w 0x24ea54fc71d1253 0x11945a0493b81f6 0x27344094aa1919a 0x256c4228724939b)) (q (w 0x2afe0fe85529557 0x1faa579c2190a51 0x1e9259bc70d0936 0x1c8a59fc6fd0936) (w 0x306a5a3c6f30936 0x15dc11e4b4b846e 0x18265f08608847b 0x174a5a6c0c71705))) (q (q (w 0x14d42cf45d3973e 0x39629f80e48b3f 0x119248cc1991231 0x23341554465919a) (w 0x130630c84c08557 0xa6a086c1b70219 0x103c50a429b836e 0x10961be842496c3)) (q (w 0x18f2115c22b0cb1 0x53434d463d8d8e 0xb4c0fb89ae8d37 0x21e0438a9c935f) (w 0x6825b7c34917e1 0x77c5b54b71851e 0x1e9424c87a89707 0x9fe000827e8f4b))))) (q (q (q (q (w 0x1fc25c8c25d0025 0x1a025cec80f0932 0x2c3c3934bcb8836 0xf1e0db83c6979f) (w 0x1e9c38e80870db1 0x26d64da8b2c810f 0x1d245be849917e1 0x1fac24c880897b3)) (q (w 0x1e943da4bdf905a 0x2fee12786c697c3 0xc42607c28f1779 0x2e3c608c2d3048e) (w 0x308e1238b789837 0xa4c5de4c2985ae 0x30be0cf8b789857 0x30de18a83451661))) (q (q (w 0x2cc661b820d1661 0xc54189828f033d 0xbee08182fa986f 0x30f2624c1d11771) (w 0x10f42f04c3d842e 0x313e0c38170989b 0x314610a828f0631 0x1aaa240c4810f79)) (q (w 0x68418c46ab8526 0x30da628cc51042a 0xac45454a6194c2 0xecc1db81249517) (w 0x15f402383c28767 0xede0c98bf2808f 0x52a5f9c6d30a19 0xc8c0a0414b8866)))) (q (q (q (w 0x314e10983188283 0x178a2fdc5fb1899 0x315e1498c4d8886 0x316e29d853d0b8d) (w 0x30ba1dac3b50739 0x122617c1a30362 0x1e62024c3c303f6 0x1e22567c6d7159e)) (q (w 0x2243674335866a 0x25412d801298bf 0x60c04486e098db 0x3a43844c6f908a) (w 0x4fc2674c7d8f2a 0x325e04486f0990f 0x21124ffc42513fd 0x22443b4c9b81d2))) (q (q (w 0x27c60ac89f0993b 0x14325afc53916bd 0x2fca651c37b06fa 0x2fce49a852b07e2) (w 0x101c2058a730ad9 0x23a44c6852108ae 0x15b609f89f088af 0x2542474c32309ce)) (q (w 0x329e4338ca587f2 0x1efc2738ca99362 0x99413848e991d2 0x272c3ff4cab84d6) (w 0x1fcc3de8323143e 0x160a474c4e711d2 0x2e421f6c3ed07e2 0x9b43714cad8cea)))))) (q (q (q (q (q (w 0x812657c13f12b2 0x32bc4744cb187ce 0x25d2654c4e71952 0x1b82657c005018e) (w 0x14842078cb384da 0x139c4748ca90fe6 0x1484652874c91d3 0x203c273880105f2)) (q (w 0x11a4313474d91d2 0xca409a89f091d3 0x12842ea8a128653 0x10344d285ed12da) (w 0x1f1c3e287bf0aba 0xc8c19287430f72 0x5043e543258ada 0x139c5f98325101a))) (q (q (w 0x11c447e43258e9a 0xc6c1b5818b0312 0x4fc28884e713e2 0x2a4c3f94325864a) (w 0x1fec5f987f90aba 0xc9619287ff0e9a 0xf9c48b82051441 0x23a41c385f907e2)) (q (w 0xc946188ca30c4e 0x20bc4d5880e864b 0x139c3a683250bdb 0x1efc191856c864b) (w 0x15b624884e7131a 0x139c2b6851f0fe5 0x1fea2b6c3250922 0x28b4371474d881a)))) (q (q (q (w 0x23f24f8c18b11fb 0x29f44908bf104ce 0x15b428887f313e2 0x2e322b6c325137e) (w 0x248663a824f04aa 0x15b419289bf101d 0x1fcc588851e864b 0x2a9c06385e28adb)) (q (w 0x2324244855093e3 0x143a464c5390a76 0x24d429583f10ec2 0xb8c1788776926b) (w 0xd9c05b83c90126 0x5fc643895110ce 0x1d3c40687bf027e 0x1fcc273846d0fa6))) (q (q (w 0x13361bd84cc8eef 0x148426883f917b9 0x1482549c4e7027e 0x17f45c64b11994e) (w 0x1ddc2738b10994b 0x32a612f87fa9623 0x103c65ac40d0dc2 0x2c442b68521001e)) (q (w 0x1c9a3bbc4e70eee 0x22843bb4b119376 0x14942a34cb7864a 0x32e646187f28a8f) (w 0x329265dca030e09 0x2774324826904c6 0x9b42124ca58b46 0xfb42d185830a1e))))) (q (q (q (q (w 0x1334192890f126a 0x2f4c5fd82d4997b 0x2a725fdc10305d6 0x1c9c4ac86e318da) (w 0x32e465b8a93027e 0x2a4e65b84e7197a 0x31b61a8850b1949 0x32965498cb7064a)) (q (w 0x96c576825b11f9 0xe340094cb989ce 0x32e66528cb71972 0x1fcc3fd86af1349) (w 0xd444a78ca51972 0xc9465b84e71526 0xfb2549c3251142 0x1f1a652c4cd126a))) (q (q (w 0x269440b485f90be 0x32e60b78366996f 0x32f634e850b1949 0x177426085250349) (w 0x109c42785e508a6 0x2c44403883f07aa 0x172427389350a1e 0x203423184910c5a)) (q (w 0x201465e88090fa6 0x16ea0d2c3251526 0x213c2f286490b32 0x289c59a8807107e) (w 0x32f440481a506a2 0x2a4c2488805101a 0x2a4a0d2c3250eee 0x1fea0d2c1a5137e)))) (q (q (q (w 0x1fdc3f98cbd134a 0x124419284e7034a 0x80418341a59526 0x147c39381350b26) (w 0x1fca09ac31b0922 0xfc41f381351372 0x17d42318ab90a1e 0x2a4c0d284e7064a)) (q (w 0x289c28f8804826b 0x12440d284b1026a 0x4d627383251526 0x1e740d2c1331405) (w 0x2392192c7110e66 0x21dc3cc44538116 0x82436344c18e1a 0x21ac39b47778516))) (q (q (w 0xc543bb83128e6f 0x115e50f84568eef 0x27840368145033d 0x18e43c8484f974e) (w 0x116c16a4639900e 0x3bc079814288b7 0x2540468ad30302 0x1d2c3e8815d0396)) (q (w 0x50e0b78360811b 0x15621b0c1d50831 0xc4220cc39903c2 0x1f464368145033e) (w 0x1f4239bc86b0e6e 0x2e7c00547d18292 0x2396109819e90d7 0x12841ef861506cd)))))))) (q (q (q (q (q (q (q (w 0x1ea429089890a3e 0x1e8c3d584e70f42 0x16dc09a87b70f6a 0x26ac3d443df84ba) (w 0x4d41ef87b109ce 0x1ed40078bee87bf 0xf7e1ef84e7026a 0x22c250fc8770df9)) (q (w 0x1b1a549c3f107ce 0x1e62588c25304b2 0x2fbe41687c711d6 0x226406d89db0591) (w 0x36e4d588070f22 0x36c4edc9ab1019 0xa545888aef17de 0x178429282750516))) (q (q (w 0x11a43698463186a 0x2a4c2868b5f08ba 0x36e1ef84e717e6 0x2d7e1648bf9058d) (w 0x1e4437d8a6d0a3d 0x240a536c16f16be 0x29b43e28789066a 0x11a42f082751207)) (q (w 0x3c1f6850d08ba 0x328c06d84e70026 0x16242c14a6d97e6 0x5940c5831513fe) (w 0xfb428686d306d6 0x1444536833b13ff 0x29b65f98ca307be 0x2d7e3cc89ab0f21)))) (q (q (q (w 0xdc405e83c90501 0x1f4426784d10022 0xc6c19683130256 0xd8c13a81990b92) (w 0x26ac3df40bd82de 0x240c2f680bd0f8e 0x4d42738013001e 0x2fcc06d83df0a22)) (q (w 0x44c31c40bd94da 0x29b427389930026 0x14441ef80bd17e6 0x4bc1b540bd81b6) (w 0xe0c1c2850c825f 0x864503892a8503 0x11a461a43858b26 0x122c16a43c988ba))) (q (q (w 0xf244308c350bdb 0xa0405e829117e6 0x1ec205ec3df01b6 0x21643cc40db9356) (w 0x26ac56b43df904a 0x147c31c43df87be 0x17bc342859e8c73 0x101c205832d0662)) (q (w 0x147c29084571356 0x1edc3c387a10f52 0xcb639f87ab0f46 0xcc628688d111d1) (w 0x164a22bc2811526 0x167e1f883e7170e 0x14322f7c28b1091 0x19622cfc8e90b3e))))) (q (q (q (q (w 0x2804021859304d6 0x20ec23e802307e2 0x4c2cf85b911a2 0xcb41408ca308ae) (w 0x172409a80bd0c22 0xa04198404389ce 0x4c10083de88af 0xf9c5498593001e)) (q (w 0xcb4021845707e2 0x184409a85c909ce 0x2f2021cbf3017a 0x4a196c2810662) (w 0x9b412e86d908a6 0xf9c2c9820101b6 0x1e1c3d4832d07e2 0x2fcc09a84e70f5e))) (q (q (w 0x23a428640438086 0x17e448b8b8c865b 0x4c31c84910c4e 0xf9c549858f0046) (w 0x139c021845707e2 0xcb2021cbf3017a 0x275452b87411962 0x15ec5c6432d826a)) (q (w 0x32c42e389c70b1e 0x234441d847d07e2 0x328c05e832d0b72 0x1ea406d80430502) (w 0x73205ec13509ce 0x303c57942819526 0xfc41f385931756 0x10c05e83c90a1a)))) (q (q (q (w 0x3c47187028087 0x178413a828b1622 0xfb4286845d08d2 0x2fcc651878f0fee) (w 0x1ef417187f31186 0x1e3c09a87a709ce 0x27fa05ec0430ffe 0x2fcc651833b0fee)) (q (w 0x139c05e87f31186 0x10c09a87a70a22 0x2a4c0468774817b 0x2fcc3fc84570f4e) (w 0x10c3c781350a22 0x2fcc140408d817a 0x1e9c04683c90a1a 0x1ea2021c043026a))) (q (q (w 0x329406d408d937e 0x10c3d487ad09ce 0x168c06d40bd826a 0x32bc14b82ad0c92) (w 0x117423485fb08c6 0x133449a80bd0a1e 0x4d43d4804309ce 0x1e1c47587a0817b)) (q (w 0x4a140c1350f6a 0x31b406d432d9146 0x10c2738281017a 0x228205ec1350f52) (w 0x10c09a80bd011a 0x24c077865e811b 0x10a05ec695011e 0x22942fd4281926a)))))) (q (q (q (q (q (w 0xeb428784250682 0x13342d18ca50b06 0xd6a198c043121e 0x2bec377825104ae) (w 0x17ec14588eb101a 0x10c2738a930a1e 0x1cbc0d2870c86b7 0x23ac4ed43ad8ff6)) (q (w 0x139c1ad800f075a 0x234273833116be 0xcc446d435b8502 0x2341ad87bf09ce) (w 0x12cc65c43318502 0x7f40fd84230786 0x168c14586c704ae 0x1cdc4588311072e))) (q (q (w 0x32e20fdc347042a 0x174c1e981fb001e 0x227c513850b13de 0x10c198808d068e) (w 0x22c42d188da83f7 0x3c56a86fe86b7 0x27bc1e9835b0026 0x139c0fd87890f7e)) (q (w 0x23419883470a16 0x1b245f341fb8086 0x95453a4331867a 0x8545f3828b049e) (w 0x25d21adc33d113e 0x130c5658443169a 0xcf42fd83130662 0x99c13080fc875b)))) (q (q (q (w 0x175c2c48be887bf 0xf9c1f8858e87db 0x63a229c7610a1e 0xeb4145836b07be) (w 0x3c266833d113e 0x7ec236828106b6 0x472140c043011a 0x227c10a8be70516)) (q (w 0xcf4097411d867a 0xf0c0fc8032825f 0x18fc2ee847d0916 0x108c04e83ed13ba) (w 0x1040b2818b10a6 0x21b4363836b072e 0x289c285812f0516 0xcf44f78c6d113e))) (q (q (w 0x7ec14085d3023a 0x21fa020c043011a 0xc2c313812f88fa 0x143c32283e70b26) (w 0x2345d885f51572 0x7ee02180410bea 0x7ec1a3889f0a11 0x106021808d0082)) (q (w 0x1b64f0806d174d 0x36c38e825f0659 0x1e9c2738afb0db2 0x123a046c1350f52) (w 0x1bf40818b850bb6 0x32f41d889dd05e2 0x10402185a306ce 0x36c09a87b50f5a))))) (q (q (q (q (w 0x1ea4046850b144e 0x4d427387ad0f42 0x2eac427408d8086 0xf9c1c240db868e) (w 0xf24229850f07e2 0x36c0fdc0430082 0x2360208043011a 0x4c5fd846f0a3d)) (q (w 0x2343d487ad0cea 0x36e27381350082 0x7ec42781070a05 0x23406d833d124e) (w 0x1d02046c0410086 0x289c468892f13aa 0x1eb42fa850b032e 0x23544e3835681b7))) (q (q (w 0x118c2dc847d1572 0x1eb406d84cd0c4e 0x2342fa8041026a 0x116c45040db8086) (w 0x65e2fa8291186a 0xd3c00982550e81 0xfc458c86750696 0x1eb406d862711a2)) (q (w 0x10404685f5032e 0x67a020c1350086 0x10e16c89c5020a 0x932046cbd31759) (w 0xa3c16781a1004e 0x4160138bb481b7 0x1e6a09ac22d0ced 0x300c3c3419785aa)))) (q (q (q (w 0xa062788b3a83f7 0xb660bf884517e9 0xcb610a8b930b2d 0xd5e25184a70d29) (w 0x10021adcb3d0c4d 0xa145de43858cde 0x14841f085bc875b 0x13ac29043c98826)) (q (w 0x2e140c743df880e 0xf9e206882a87c3 0x197a1f6c23702f1 0x14841ff8c3b00b6) (w 0x114e0a68ba08827 0x42a22bcb3d18b9 0x235a085c0030012 0x2aa222dc4510176))) (q (q (w 0x2cc02c801d03de 0x60c0c082430482 0x8c439c401d854e 0xd9c00e836480b3) (w 0x8141168392803b 0xa3c5d440b38b56 0xe4e0838744854f 0x1efa22ec02710ad)) (q (w 0x179c48a44638936 0x133641c87c688d3 0x2e22284c14f0a31 0x4c44c0450d8fa2) (w 0x4fc099888a8a1f 0x10be21784d28a23 0x134e005800716f5 0x1a0c36d459f84a6))))))) (q (q (q (q (w 0x5be0b783348b73 0x18aa19ac27b0599 0x224432545c18b82 0x1ea447787268ba7) (w 0xb643d345fb8f7e 0x305438242d99556 0x2772315c7bf0f22 0xd9a1f2c58f07ca)) (q (w 0x13c4194463990d2 0xd8c43a89368653 0x15d62ba862889e3 0x191615a82ad0bc1) (w 0x306a32cc20b193d 0xcdc337c24f04aa 0x3ac08c4683837e 0x27f431446c98de6))) (q (q (w 0x29fc62147a385ae 0x19d43b947d1910a 0x20ee038805518ee 0xf4424c373023d) (w 0xd0c19f81690e92 0x1f8a0b4ca7f0256 0x21a62488861931a 0x315453f803d024e)) (q (w 0x21d641d814d0fc2 0x1f8c2d785130fd5 0x144e24887e71492 0x144c3f7888f0c39) (w 0x16be04081808a27 0x1244289488b8256 0x179432681270dbe 0x315408f816b0c96)))) (w 0x1fc40b48a7f007a 0x144e41d899310ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1425561),(9,1425454),(10,9740317742074341498894),(12,1049458024551973016),(14,3689646088054599073806),(15,9335174031759029797016),(17,112713499369645),(24,119859250856032),(26,9003105606939157643476),(27,5354774034573095824041765148688390),(28,131951059804241),(32,133605495619799),(33,64986515114354248252702858),(34,139101979648157),(35,4888595568657767060404891605606545),(36,574469467897426504578755592326),(39,9664462870),(40,981902378725490711),(42,117660227911766),(44,1121528813870252205),(46,12282347689),(52,15167774859),(54,1094478076094898315),(56,117660630597718),(57,61057026490673648194666635),(60,986399930166952070),(65,117659959230511),(66,222852179429249994760906686470),(67,8043618171439626534959),(70,8412557571358933221526),(72,118209782292633),(78,11678122127),(79,8929066404873044705419),(81,117659959410840),(83,139104395952309),(84,1080963972637327414),(89,16980336813),(92,53332153073689),(94,2028448957264014187373290934427663),(96,436899747497435195),(100,116009685147786),(109,56524034381555443589898378),(114,9335156016812308357286),(124,118477903405421912725274630),(126,68916815340722098231640220),(130,824254950485975175),(133,117657945956491),(134,9335174016363987919017),(137,1117024659184558172),(138,864793389143949326),(140,180241),(142,9335146982121907019948),(151,9335174031209475530930),(154,842269349196906635),(160,8965680623108684783675),(161,1116992773347090492),(163,986388934245441670),(165,19109680895795185690677187267669344262),(169,1026921332435419304),(171,119859250954395),(172,98410317701146),(180,529895465458922494715147526230),(183,1116998272919207993),(203,1089968976425795638),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,50031470288921),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,23757373539),(226,2434136767347830231678982132613144),(228,1031448571965456556),(230,1094501165839081646),(231,10847144907794660253702),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(248,1139547611231699126),(249,891353100192596835057327996998),(253,8486340043502306934831),(257,129755928453134),(258,1654957),(259,5369315375),(269,837765199746654346),(272,8043627195683594010770),(276,66497856896844568011686036),(277,1067478468093370536),(281,41875144472763757057525538908229812372),(285,1085492868750647441),(286,1121523315976626345),(312,981883686357368922),(315,102265051545696),(316,1085485170021245014),(319,1338782651207984607975840436797446),(320,562999986166915101),(331,837769598330101906),(332,1089973376620331187),(333,9335174024610325127337),(334,1089973376486105234),(335,1094504467326804141),(337,1121523315976626377),(338,112434676557185976996888658),(339,842273747041968275),(340,963849493483798557),(341,76171514204273412018692263),(350,123315008933717639837417522),(364,119859250954262),(370,8966135546051120488582),(373,1094492919233421465),(378,2515266397298923014271456770277404),(379,1134986279256858716),(381,6752197464743073595478),(382,2250768520160596942870),(383,846779546565230738),(384,100617260572810),(402,9150404801464227528795),(403,14351864157160289263626),(404,1094443435035156509),(405,6442893359),(406,8338910209402127900828),(407,981883686357368970),(408,76472601740338977031028882),(410,517946396431925270),(422,1080962878159519856),(426,1121529913449144499),(427,123314123386405014953541657),(429,1121515066753458342),(432,1121523314097250473),(441,1237018),(444,1017924578943811722),(450,1044962118283689998),(454,6107389999),(457,64986847178252377344000064),(458,69823804979450584575099014),(461,1040455773099180166),(466,1080990361923018823),(468,132506319282349),(470,118209782390931),(471,6241755206),(472,132506990485703),(473,905332936777318548),(474,128108541304966),(475,4462635250374772020399927075176592),(477,16711819465),(483,1089973376687399081),(484,7584096333),(485,131951059796042),(495,6510305357),(496,7932924208294256672912),(498,129757540466897),(499,1090003058870198353),(500,15168282794),(502,71636972226331059042861204),(503,1067478470241165512),(506,8892321549808993648780),(507,15089828501748160110606),(516,1103484725191131290),(521,170157800778008366903696169689291595825158),(522,133606166601898),(524,1040455773166362759),(529,16107839632),(530,14295900304),(532,134702725243034),(534,284756435575738605669514952710),(535,517963990765748250),(536,7584096344),(539,12470404365078758055954),(540,1139547061341593814),(541,12470512453668838203410),(544,1099011914909573335),(548,76472675473257231524511897),(553,68916852234211894783967389),(555,9187564043223428407462),(556,963876434740117590),(557,16617236416925606785221221818539524102),(558,842269348727021703),(561,864740062561566745),(562,76171514204273412018700455),(563,118209983512623),(564,4612231017210057261081),(567,9150422813660022513722),(568,9298276025714171052129),(570,517963990832963654),(575,1094478076094898349),(576,8043645193034236928064),(579,14564253847),(586,819734303528853558),(590,8043645175991806591040),(591,136353804386393),(597,66524816048183),(599,56630755123222),(605,563016481593065532),(607,136354006220952),(608,1080963976328511502),(614,8855301899840320487488),(617,8412526041763293757582),(621,139104597008557),(632,6899883972134162595865),(638,2515266406971510306941989988876316),(639,1139544312226996437),(640,1026942225773822109),(641,9334921798841735151766),(642,11677655065),(644,117660294799507),(646,1094478076094685318),(647,47832715681821),(648,7084400972809869197339),(649,4340886316438776893116808661434454),(650,5838856217),(654,62128917241870),(659,950361788171845811),(660,100615112966278),(662,16242229475),(673,14351864159359312551942),(675,124801549918246),(682,1044962122311188519),(687,91816201084998),(688,102158438020457321854566470),(689,9335174029561080225960),(690,109408387129442),(692,106115489833105),(693,1548353),(694,1117012564556611674),(698,136904701575369),(704,1080992019110232232),(705,74962293209726508034818248),(706,1117024664621220008),(709,76472638611309126447677608),(714,100065759461390),(717,963849490866233359),(718,1080969470195466304),(719,8892357563210836279438),(720,9298276025712023183453),(726,112713499254954),(727,1171482),(729,76171514087164425658622131),(730,1135039063399170220),(732,1116998270368276496),(736,76473745668184817652138193),(745,9335151504965135564988),(746,66528037437481),(756,5838921745),(757,125356406562984),(758,118211661455538),(759,1094478076094881819),(760,132506319544525),(761,100616656593031),(765,864793393506287672),(771,73449327915563028171980858),(772,1139543762806513837),(773,1135026963334570077),(774,1067477918874558642),(775,1135043461982617780),(777,76171477315283916290687186),(780,8121000024),(781,117660630622294),(785,5050924176174547417965596246548535),(789,864791194214596668),(791,66526963794007),(796,544997683292143681),(798,76472970675220451356410024),(801,111611974123661),(802,133604757184693),(808,1139547611231649980),(809,14351864145614343323654),(810,2028404386283927211470834052063238),(811,14499438098204019736582),(812,124257498947757),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(818,1425563),(819,3350793),(821,64684505060910222651138134),(822,123314123386407213708361757),(823,8412584595706281910447),(824,3959660558),(825,810742502202146832),(826,1499183),(827,846779546028261515),(828,1486237360424845382),(830,133606166577325),(831,819754099772031030),(832,9298140877039728304144),(833,869297544702107823),(834,4362526761),(835,1499310),(836,9298275989428407902297),(837,247615211787430718275924312130),(838,3219821),(839,1121529913046376658),(840,1139543211641249949),(841,4807475826508591366795195292188810),(842,15052993570294320398402),(843,13429792699393166245964),(844,128108406931627),(845,986394433817034909),(846,1139543212178481356),(848,3187027),(849,1094477525197996179),(850,1134990677303287855),(852,1269774),(853,1094498968963309715),(854,1080944184179867760),(855,1116976276981891161),(856,1139514622124294240),(860,1116972981198831736),(861,1085494518957547718),(862,594245071879327059109264850984),(863,136355885326525),(864,123615616849935886723506194),(865,66526963753040),(867,1026919683100868776),(868,702645110592208913),(869,50033617985565),(873,133605831188693),(874,1134992874514653270),(883,9298275991627162722397),(891,684627416971264024),(892,1089990971155439762),(907,133605831123122),(908,517963990832963606),(912,1135002223584968816),(918,842269348726972551),(923,8965964399368870273158),(924,1121528814205984976),(926,819735405792378934),(928,837768498281513018),(930,864771402066083904),(932,963869287847886934),(934,1080983763846643793),(936,80273610948704),(940,15089828501748159987722),(942,20771215915288153484462613428554760226),(944,1139544311555875029),(946,2028456387322249135360833805762570),(948,1135006073687965820),(949,139103389311181),(950,1094478076094660755),(955,73450656103665879947215002),(956,139104932790453),(958,1139547609687883957),(959,131951059804248),(961,127008761258150),(962,1269777),(977,9187523501482006995110),(978,963872582959571002),(1000,529895163227562166648887623766),(1051,66528037576769),(1052,62128917135430),(1053,963872585376014422),(1054,3154460689),(1055,1117019159009239136),(1056,1117019161626460249),(1057,1117024659184681049),(1058,6107389974),(1059,1117012566838542358),(1060,720660062952030234),(1061,133606233923782),(1062,1026940026482163865),(1063,8965964399369407144070),(1064,1094478076094881967),(1065,1139516821147566234),(1066,1026940026280878283),(1067,102816082608270),(1068,56628540203050),(1069,100617059246215),(1070,8855419025868775497821),(1071,8855301932278463569979),(1072,963839045841649750),(1073,100617260572819),(1074,1062973769558474926),(1075,6107389966),(1076,977398775272923222),(1077,8412557569709195894923),(1078,1094477525801844870),(1079,544971292731129894),(1080,68723839295544),(1081,9003105606937009897652),(1082,529889419833686729690430021718),(1083,3691192334),(1084,9298122867041077305433),(1085,139104396050640),(1086,136904768675993),(1087,1139547611231568050),(1088,139104396001482),(1089,74962256289192566078259256),(1090,963850593868234838),(1091,508963389251969098),(1092,963849490866233370),(1093,1269903),(1094,16980418780),(1095,9150548936445525671993),(1096,1139536064883155144),(1097,1117010367546597430),(1098,136905573982361),(1099,1121529912374952103),(1100,1116998272918749241),(1101,8523422688884410474671),(1102,14315123807345938333762),(1103,16980418748),(1104,139104933011672),(1106,1085492866602918033),(1107,106115422896301),(1108,16309330098),(1109,846779546229497995),(1110,103366643826827),(1111,1139547061072363632),(1112,129755929600175),(1113,1139547611231699122),(1114,133606502359210),(1115,9187528005075795230806),(1116,1044962120432017583),(1117,103916131229862),(1118,1040432130981970062),(1119,1134992872366907451),(1120,8389140509),(1122,116560246309013),(1123,119857237196827),(1124,133606166798551),(1125,869297544702107818),(1126,2040037),(1127,102816619372691),(1128,1121521666105204940),(1129,138553096110173),(1130,13557538989),(1131,2028448957264014187361744988487686),(1132,1139541007517220880),(1134,544998782736703544),(1135,106114482708561),(1136,1139541010403442861),(1137,30790016974873),(1138,842269349062525062),(1139,15167873163),(1141,8120705079),(1142,139104396001450),(1144,139102985822269),(1145,139104597450972),(1146,1117027414004408500),(1147,139104060407989),(1148,1139544860908855477),(1149,517946946456313882),(1150,79171280396347),(1151,1139531664621183056),(1152,139101174210705),(1154,96218878623886),(1155,9187577545770603921478),(1156,134702725243055),(1157,1139544860908855483),(1158,15369650290),(1159,139103590629532),(1160,7084252354570109820987),(1161,1139544312226742453),(1163,16711876777),(1164,2028404386284037923462673126735878),(1165,1094478076094881962),(1166,1094477526070509718),(1167,1094477526070542490),(1168,1022423230030520473),(1169,129757070311563),(1170,1089988771796639923),(1172,981886977240703003),(1173,133603213631638),(1174,76473745654662473696542925),(1175,1121530462063894697),(1176,127558852821161),(1177,1269782),(1179,5838684185),(1180,1094498968359362743),(1181,100617461899411),(1182,563016481593032760),(1183,139102986281117),(1184,8965959893569615552647),(1185,134156727935186),(1186,47832715468825),(1187,139104597278893),(1188,68723839270941),(1189,12507189738243388162054),(1190,15503999145),(1191,106115489833113),(1192,50583642390587),(1193,1089975025887764626),(1194,8120705049),(1195,134702725243050),(1196,213009),(1197,3959660566),(1198,4464621029226963206169),(1199,563003285842771994),(1200,385050),(1201,139102986395821),(1202,1099011914909311159),(1203,1135041812513890484),(1204,1139541013155184840),(1205,544997684567400545),(1206,62129655578721),(1207,1135044011537268916),(1208,12282380423),(1209,139101174210713),(1211,133605830926517),(1212,136905506873557),(1213,48384350666807),(1214,810743601982406702),(1215,68725987016733),(1216,5838921754),(1217,8855301899840320438286),(1218,139100771688602),(1219,136904768463029),(1220,8120967241),(1221,1094477525802115206),(1222,68725987041368),(1223,851278747542053002),(1224,14831853656),(1225,106115422724249),(1226,136905372786904),(1227,1139547611231781084),(1228,1117010367009726510),(1229,544983387359035417),(1230,1035933479625818159),(1231,14161469587),(1232,56630755123282),(1233,136904701575337),(1234,62128917282904),(1235,7584186465),(1236,72542190779455789194813531),(1237,7584096348),(1238,8929066404872709161106),(1239,126456119574702),(1240,68725987041360),(1241,9298276039463033012434),(1242,9335151482968325628007),(1243,1121529913046130869),(1244,14563418204),(1245,414381199000559645),(1246,53332152991769),(1247,14832836705),(1248,1089970077414260850),(1249,68727060832347),(1251,1121529911972389045),(1252,15637291088),(1253,1121515062860415036),(1254,1035953816497692752),(1255,66528037625953),(1256,6510166033),(1257,1139544311555645621),(1258,136905506881717),(1259,47832514355250),(1260,14026547288),(1262,129757540466892),(1263,1237006),(1265,14563549281),(1266,14831853648),(1267,129757540491469),(1268,968389929100058772),(1269,76171477301765965750665313),(1270,4362526745),(1271,103366643654795),(1272,8966135548799832473751),(1273,1135026965348057115),(1274,9187577554025263325362),(1275,1139540462862344379),(1276,5838921742),(1277,7932924206094562181166),(1280,1121529911972421813),(1281,3691200537),(1282,9187451429043353919642),(1283,1022435325195247754),(1284,1139544860908806301),(1285,1121530463943147702),(1286,8560329705972183711912),(1287,1139543212044271820),(1288,9335137994163635945617),(1289,2535581007851665260734022372622370),(1290,56630687957006),(1291,139104932790485),(1292,16711876725),(1293,1089950282312065105),(1294,8389140539),(1295,837753097467387918),(1296,1062974868466008232),(1297,106115422855322),(1298,133603213631654),(1300,15089733908562725429258),(1301,68915671624569631903293579),(1302,6107389969),(1303,1139543212379734217),(1304,65289816489413132611166344),(1305,9335043359741414219832),(1306,68725986951197),(1307,136905507012789),(1308,74960485185552973719994464),(1309,136905573015644),(1310,57128644878783260614418486),(1311,1139547609687875765),(1312,119857236893743),(1313,124258371461259),(1314,1044962122311344342),(1315,134702188167317),(1316,1121521666105114777),(1317,1139543211574255789),(1318,8117553791807177547798),(1319,116004383023126),(1320,8929070911221921120426),(1321,129755929501835),(1322,284757342196298330348913704994),(1323,136905372663977),(1324,53332421484570),(1325,120409074016413),(1326,842273747780214938),(1327,9298240001317547622554),(1328,6936818045462168944774),(1329,1026919682631073959),(1330,846779545893945483),(1331,102816284008602),(1332,563016480385097753),(1333,133606166577322),(1335,15089733922307694616582),(1336,599229478014840648822615654546),(1337,68725651284021),(1339,53332421574685),(1340,35738087759897),(1341,102816485294234),(1342,106115020095645),(1343,7896048723000072126550),(1344,544997684231733304),(1345,133605831155925),(1346,1085482422853238959),(1347,103366643802266),(1348,133606166700245),(1349,139102986346675),(1350,5838675982),(1351,1044962122311000233),(1352,124259445063818),(1354,8966158076695654613196),(1355,1121529913046163637),(1356,1103514962096447634),(1357,103366643761299),(1358,6107144206),(1359,981886983817609243),(1360,623997044361407791257596911796),(1361,1135012671898673308),(1362,98416425255046),(1363,8966135548799832473746),(1366,127005875363990),(1367,64684099083895969310842941),(1368,788210208669253766),(1369,8523413684433464967302),(1370,1135039063399309484),(1371,7969889744139572134023),(1373,1876088),(1374,517946396499173414),(1375,127008760996006),(1376,127008760782983),(1377,9150404794861318774800),(1378,1035927976296177703),(1379,1121528813870399654),(1380,1139547611231740086),(1381,119857237680263),(1382,132506319167658),(1383,1080963975791575094),(1384,1425430),(1385,385046),(1386,3691372569),(1387,100065759461423),(1388,1237039),(1389,5838921775),(1390,131953609867318),(1391,1425559),(1392,1080966175620202523),(1393,62128917135374),(1394,56630687907854),(1395,1040432130981740683),(1396,1089967324742025232),(1397,1139547059864952989),(1398,131951059804252),(1399,8412584591307698462866),(1400,1139547061408456877),(1402,864790096045736000),(1403,15168020650),(1404,824256600088977543),(1405,6510313489),(1406,102816283992218),(1407,133606166544550),(1408,1035945574924869696),(1409,133606233923750),(1410,76473487157030168680571050),(1411,139103389049005),(1412,139103388950701),(1413,102815948423322),(1414,102816082665626),(1415,9150287705671201398812),(1416,1085492866602918063),(1417,837755298839748666),(1418,1085497817962438868),(1419,6510280721),(1420,1139547611231781052),(1421,106115422920864),(1422,1017933375103950986),(1423,124258371461295),(1424,103366643802259),(1425,139104597278785),(1426,139104597450940),(1427,132506319184045),(1428,1121530463741853863),(1429,134702725243019),(1430,66528037666919),(1431,134705611301043),(1432,76472970648196653763477643),(1433,1139544860908757149),(1434,133606166700233),(1435,8855401009271242760281),(1436,9187528014429429596364),(1439,7896044216647773003834),(1440,1089973376687440038),(1441,12282281998),(1442,127557711364185),(1443,7895909108658951888924),(1444,963869286035488854),(1445,138554573168781),(1446,103366643605651),(1447,9298276039463032750258),(1448,7896017191201718108246),(1449,4362559517),(1450,119311374590104),(1451,1134986279256858705),(1452,702640713217220636),(1453,66497856896844568011636750),(1454,119860794843274),(1456,463924093771718670),(1457,1876186),(1458,1135033558256771143),(1459,12282093703),(1460,9187577558970112794774),(1461,9150666051479267508390),(1462,55012581810496695578968118),(1463,7121294487350735511648),(1464,842273747645841542),(1465,74960300709134727673757816),(1466,79172421288017),(1467,1121523862846480534),(1468,1135039062660710570),(1470,1116991675178483832),(1471,9298249001915302977622),(1472,9298023757610624966720),(1473,74962256293718160435437736),(1474,118209782366361),(1477,1135043461781430389),(1478,124806650757288),(1479,8412557571359201657000),(1480,16174817326),(1481,8043694750228364476572),(1482,544999334170386488),(1483,15089733908563463725062),(1484,123615100178949695544115210),(1485,133056746537130),(1486,1135024762164027481),(1487,102815948316811),(1489,842272648134516890),(1490,8412584595156257628305),(1491,1094478076094898346),(1494,8412557571358731862166),(1495,8412557571358731853959),(1497,9298122889033457254456),(1499,846779546565165203),(1500,1017916331868340363),(1501,138554573078698),(1502,118209782366355),(1503,127005875388591),(1504,8523422685585472848022),(1505,977364692157743238),(1506,8375812721792775446682),(1507,9298280542513910939817),(1508,56631426211878),(1509,76170370064718250629636177),(1510,517946396499173398),(1511,1116978479696125980),(1512,810742502202212376),(1513,100617059377302),(1514,9298239962829606625341),(1515,100617462005907),(1516,9150548929847785488473),(1517,119857236893723),(1518,119857236893710),(1519,1117024663345430617),(1520,1117010367815032890),(1521,16175112385),(1522,139104933011688),(1524,1139544861982597307),(1525,117659959230487),(1526,66526963793945),(1528,98967590600800),(1531,963872585039691799),(1534,1035926881885814886),(1535,139101174407328),(1536,56628540203022),(1538,9335079425928473149594),(1539,4966629423),(1540,864776898751496248),(1541,1103507265045233832),(1542,8855419008826345267280),(1543,118210050842771),(1544,846779546565230767),(1545,132505849667754),(1546,35738154885145),(1547,1103484725190959131),(1548,1117024657037074524),(1550,968367938397724810),(1551,1116998272918749249),(1552,134702725259445),(1553,9298240001316742332583),(1554,12282380335),(1555,136903694819497),(1556,76171182090791151436398742),(1557,133605092679827),(1558,1117012566569861185),(1559,1135039057291722886),(1560,16711983320),(1561,837769598330101899),(1563,6936818045460759527558),(1564,122408351372412926619615298),(1565,123315045737123898500644930),(1566,124259512213643),(1567,127005875183751),(1568,837770148085809267),(1570,1117024664487215270),(1571,117660294799499),(1572,8338770595064094990475),(1573,1135026963334570072),(1574,1094498968694833299),(1575,56825306493165181198278796),(1576,6899906538516784431238),(1577,842270998598467723),(1578,1269911),(1579,1094498968694874259),(1580,1425434),(1581,16175112400),(1582,136905574195431),(1583,85771570872335),(1584,1080981564823371862),(1585,74961296887361746305032252),(1586,1085485170021490774),(1587,117655328194646),(1588,119311373836374),(1589,121503618965521),(1591,119856431587350),(1592,126456052375686),(1593,91812912316438),(1594,106115020071065),(1596,117660629778492),(1597,563012082338586641),(1598,125906296438807),(1599,960671696029278924051612762146),(1600,68723436568605),(1601,53332153016342),(1602,1117010368218447958),(1603,50583642456123),(1604,963832449912717329),(1605,9150548936445525672001),(1606,12684107832),(1607,62129655521297),(1608,1085485170893176848),(1609,1121523865866567833),(1610,9187564041575570153625),(1611,138548129792015),(1612,53332421509149),(1613,50031738937369),(1614,3691192337),(1616,222849156487367541195838472207),(1617,138553297944777),(1619,50583642447931),(1620,981880935765901402),(1621,1085487369044500570),(1622,16174817463),(1623,69521204589670402100715667),(1625,1085487369916465168),(1626,8043568599404508749840),(1627,1080989811160612952),(1628,136351656902721),(1629,83569326612506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144c05783b907dd 0x59c0b5864d1116 0x1fc408f812701b2 0x1f9c01e8c5510ea) (w 0xf641d816914fe 0x212406b82310e91 0xee653f803b0256 0xee21f7c8690fe1)) (q (w 0x49a01ec83b007a 0x29fc01d812b06e6 0x5ac32683ee86e7 0x1f841b98c55023e) (w 0x29fc01d8169029a 0x5a201ec03d1076 0xd0c335416382c6 0x5ae0c3803c82d3))) (q (q (w 0x1eec1b38629111d 0x6dc6338b4886e7 0x264c0fe83728773 0xdce1dc849100aa) (w 0x1541b98169150d 0x22121dcc187007a 0x1ec0b880d314ca 0xf402a837302d2)) (q (w 0x1dc3e843ef830e 0xf43a480d702e2 0x1541b98169030e 0x2b4c3b943ef87de) (w 0x1faa1dcc3b901c2 0x2bc273823b1356 0x35c3a4807b02ee 0x2be0c387e701b2)))) (q (q (q (w 0x2bc0ba89bf0241 0x1f8c1f7803b0772 0xf402a837302d2 0x26e4090403d830e) (w 0x5d40b884e70156 0xdcc0b487e3030e 0xf61dc803d00aa 0x1ec0bb84e716a1)) (q (w 0x5ac01e80d70e92 0x61c3f1837302d2 0x2ae380803d80aa 0x2be19b83390e91) (w 0x268a06cc00f0979 0x5c62bb816b948a 0x5de02a852b152d 0x2ce20b8c52b02e1))) (q (q (w 0x282c50684150bee 0x1f9c02a852b041e 0xdce0bb81710e92 0x8241dcc2311169) (w 0x5dc0b8874906e6 0x25343a4417180aa 0x5de2958b0713a6 0x238c1b9c00f0e01)) (q (w 0x5dc2958b4f04ea 0x334270844682ef 0x25dc18985e30e2e 0x14ac0bb80cd8516) (w 0x5de02a81710f1a 0x1e340bb82e706e5 0x2afa0b8c1710fde 0x8c43a4817783aa))))) (q (q (q (q (w 0x3340b88215116a 0x32120b8c0550a56 0x8545bc81f1023a 0x4760da85b700aa) (w 0x1d241f7c20915ed 0x47602a80cd023a 0x136c3f88c7b0fc5 0x1b7c2718b2f0fc2)) (q (w 0x94410287770622 0x15410a87e7045a 0xc6c19b8c78888f 0x15410a828b0622) (w 0x111e2238748897b 0xd7460a81630e01 0x175c53383110636 0x1eec6428be50c4a))) (q (q (w 0x111c0da825503fa 0x47410a878d097a 0x2aa08ec05502e2 0x23041b3872305c2) (w 0x3c04140ab8f1a 0x1fb20b1c7730107 0x22c208ec163023a 0x1d220b8c5a9079a)) (q (w 0x14b44d1862712ae 0x8b4528435d96f2 0x16dc10a835d0376 0x1724447805502c6) (w 0x16fa08ecc69023a 0x103429181c50756 0x1f3c3f284f509f2 0x1eec3c682e105c6)))) (q (q (q (w 0xd7639187e31356 0xd9417a82231911 0xd740ae803d0dbe 0xb6c380811d0c5a) (w 0x1d1c3f282e105be 0x1eec02a82f90f1a 0x2ba01ec7bb06ce 0x1e14543411d84aa)) (q (w 0x58c08e825b0dbe 0xf601e811d80aa 0x58e1a089570c91 0x321217ac21511d9) (w 0xf43f5861104ba 0x111e3088c8486bb 0x16444ab85c30c45 0x85463287e707d2))) (q (q (w 0x1e343dd87ef0fd6 0x9741ae803d00aa 0x1fba26dc03d0fd6 0x31944ab8c5d06ba) (w 0x85401e87eb0a5a 0x186a1aec05509b6 0x2c143a48a5104d2 0x1fac2d1805502c6)) (q (w 0x180c64544db807a 0x168c32487bb0e92 0x1b7a27ac03d0fd6 0x186e1358513907a) (w 0x1543a4834109e9 0xd743b9861b09eb 0x83c100803d0fd6 0x1f8a26dc05509b6)))))) (q (q (q (q (q (w 0x9b436f84e715f6 0x1542d184db13ee 0x187226dc03d0fd6 0x1c0424f861b85ce) (w 0x1fbc5bf800f0c47 0x1fac1ae878d0e72 0x19ae26d852d007a 0x9d43f78b7f0b9d)) (q (w 0x1624188895718ba 0x14943f6803d0fd6 0x1ce602a84db0a5a 0x13ec3918c750c45) (w 0x2222311c6110fc6 0x188c29047778256 0x10143f88b7f0fc6 0x265430280d88c47))) (q (q (w 0x1fbc2b783bb0c4a 0x1e3439c866b0c46 0x14b401e87eb06ba 0x9a43a440d989b6) (w 0x364528820f0777 0x36602a803d0fd6 0x15406c8269015d 0x2652057c03d0fd6)) (q (w 0x111a06ccc5d12ce 0x3643f74447815e 0x14b401e87eb088e 0x6dc137444789b6) (w 0x2bc1ae84470376 0x136c05587f0888f 0x2be22380af0f76 0x1fc43f786010b81)))) (q (q (q (w 0x8ec3c680ab11d6 0x124429084e70fce 0xf43f587e30a46 0x9b43dd423b880a) (w 0x8ee01e87eb0476 0x534189892509c9 0x13ec3f087230676 0x109429084e709da)) (q (w 0xf143f884050fc6 0x101436f808b07fe 0x139c47b8748884b 0x1f8c29082690b8a) (w 0x10143f584250c12 0x111e2aa87e8884b 0x199c34289ed0029 0xe8c21286950f76))) (q (q (w 0x1484291845507b2 0x22c1ff84010fc6 0x1f9402a823b0dbe 0x1dcc01e878d0f9e) (w 0x324211dc40506ba 0x90427a84258116 0x21ec100820f03fa 0xf43f5805511da)) (q (w 0x136e1ae8773015e 0x144a272c26d0a25 0x80427287bb0156 0x136c3f8803d0fd6) (w 0x139611d835d0ee6 0x72289c59b1801 0x2ac36f808b8116 0x1f3c3a387e50f76))))) (q (q (q (q (w 0xd743b984db0fe2 0x3004223423b8476 0x109420183890486 0x16441e2823b0b86) (w 0x1fac3c684e50b2e 0xd743b980af007a 0xf41dd87ea815f 0xd7601e84588477)) (q (w 0x8ec2fe85a317d1 0x2bc01e87eb06ba 0x17d4645423b80aa 0xd7611d87bb015e) (w 0x8ec3dd8c8d1649 0x2f921ddc03d0fd6 0xd741dd888f0af6 0x2bc01e87eb0e92))) (q (q (w 0x6dc27a435d8476 0x322a1aec23b06ba 0xd741a285b11632 0x154057803d0fd6) (w 0x318a11dc23b0f76 0x1eec01e87eb0af6 0x5a60b48bb286bb 0xd740b482e106e5)) (q (w 0x15411d878d0f76 0xaa20b4c2390636 0x1fac11d87f104da 0x5a419d8723007a) (w 0x12f4057416980aa 0xaa601e87eb18ca 0x31920b4c1690026 0x151c54b435d90a2)))) (q (q (q (w 0x2b340e5854686e7 0x72c1b987490bd6 0x1e3445b835d0ee6 0x156c02a80af0fce) (w 0xf43f581fd02d2 0x1fa429580cc8397 0xa2c188820110b2 0x1e3464282630e92)) (q (w 0x15401e87eb015e 0x72e0e581fd02d2 0x5a40e5835d0025 0x15401e87eb015e) (w 0x1fa42958a0c82d3 0x72e1548169015e 0x6dc0dd80ab04dd 0x1eec154823b0fe2))) (q (q (w 0x1ddc18b40ab823a 0x8ec10088588477 0x24c211dc7eb04f2 0x1fa40e582638a56) (w 0x8ea0b4c169015e 0xf405587bb0ad6 0x1e340b4811d00aa 0x144a055c2a90ee6)) (q (w 0x5a4055828b114a 0x1f9c3c682a90ee6 0x15401e87eb015e 0x113c02b88d6807b) (w 0x29644dd8951016e 0x4c40bf8181002e 0x5e290851f074e 0x15624984970d29))))))) (q (q (q (q (q (q (w 0x2eb2055c52b1521 0xb52057c1d1102e 0x247c5cd40b7861a 0x2bc11a8227016e) (w 0x77453040af83be 0x52419640b7815e 0x2dc06586ad02a2 0x2e9c0ef852d03ba)) (q (w 0x8241888209015e 0x8545db411d815e 0x4745c788ab0d5a 0x2dc05781d1102e) (w 0x14b45dc40af83ba 0x2be05782d6816f 0x476126809704e5 0xcdc0a4c3650f8d))) (q (q (w 0xc6c40b822d09a6 0x7440ee86ad00ce 0x2bc153831905a6 0xa0c577814882d3) (w 0xa9c40b831b02d2 0x19c06d4149815e 0xc4418a82cf049a 0x2be10a80af0292)) (q (w 0x2dc4d1848706c1 0x11d40288478816f 0x1ed417187a080a3 0x52607b878881b7) (w 0x5a63fd813f0f61 0x10ea0e5c27b0611 0x8ee23c847b089e 0x602137c9ab1015)))) (q (q (q (w 0xb6c16f831f0caa 0x60c1b3836501e6 0xc1418e865a84f3 0x31fa153c17d064e) (w 0xa9c0bf82c90a86 0xb7c04780931232 0xd941b38279063e 0xfe01f812484f3)) (q (w 0x215a153c1fd10f5 0x255c52842a983ee 0x3fc17d42db8c96 0xbee04089de81ff) (w 0x16041be83bd0b65 0xc5e141829112de 0x2dc45b382cf10ad 0x14543f6431d95be))) (q (q (w 0xdce01c85be86bb 0x1521d3c49b0d99 0x83456643bb8cbe 0x3642bd852d0d8e) (w 0x1a744ca420d92de 0x168c2c9852d079e 0xc74148821911da 0xa0c148820d119a)) (q (w 0x2022106c31d119a 0x117c2254425966e 0xc741678676888f 0x7f418b44598026) (w 0xa444b782fb117a 0xc74109820d0506 0xc3405b8b30841b 0x2334167829108b2))))) (q (q (q (q (w 0x2de009820d063a 0x8363e38bd506c9 0xbee37c84470c4d 0x202205bcad9016d) (w 0xc5e01c830d96ea 0xc7610c88e714bd 0x2dc16b80d903d1 0xa441418bc70006)) (q (w 0xe0c2108c5a81b3 0x94c046444786fe 0x2dc06c825f088e 0x4d40ef846481b3) (w 0x4d4466808c826b 0x4d605b82830522 0xaaa223c0b705ad 0x111c46682ab9782))) (q (q (w 0xc7222cc0b70522 0xa440f4896f0a9a 0x11640da80030506 0x2dc16b80d9026a) (w 0x2f1c15582d681b3 0x2dc14182910d8e 0xaae1278686826b 0x1dd43b989990e31)) (q (w 0x27bc33a878113f6 0x38405b818f15d6 0x3c1b58503174a 0xcf444f86c704aa) (w 0x2de15582830522 0x19cc5c1841b1399 0x2bc29c881f100a 0x4c337825b04aa)))) (q (q (q (w 0x2be15582830cea 0x9a412e867512f9 0x2be1558283015e 0xa0c12a8b8d16f1) (w 0x2bc1858cad0d0e 0x1642057c0b70556 0x2aec09a4459842a 0xaac05b80af0c22)) (q (w 0x1a0c0e88152815f 0x8645a681b2816f 0x2aec0a988cb066e 0xb544b881f70c22) (w 0x4d605782d3114e 0xb4c45380b715bd 0x12ea05bc0af05aa 0xc6c19d872b09f6))) (q (q (w 0x6fc29c89651382 0x2fa441181b9114e 0x304440f853f0a7a 0x2dc40286750ef6) (w 0x2e6a057c135015e 0xac41698bbf048e 0x54a05bc6490bfa 0x145c0204135849e)) (q (w 0x95405b81348557 0x135401a40b7913e 0x32da01ac6d30bba 0x54c44684e704ba) (w 0x145c5ec834f0696 0xd2c12a8153121e 0x2de05b834f06a2 0xd2c09ac25502a5)))))) (q (q (q (q (q (w 0x2bb219dc53d069e 0x139c1a7c25d04b6 0x1a4a22fc2d31516 0x31405f82b90c7e) (w 0xa1449d82d5031e 0x5e41f040bf8a52 0x165c473851900ca 0x17f415b852d187a)) (q (w 0x45c0c740658c96 0x19431f82b902da 0x139c576406585aa 0x91c05f80651516) (w 0x96c22f81dd03be 0x14f40a98bff04ba 0x16ac05b833b04aa 0x96c3774065816e))) (q (q (w 0x2df205bc4fb15f6 0x2fe53e8255049e 0x62437786af162d 0x2dc39980bf0316) (w 0x62c57d86ee816f 0x20d405b84ed017e 0x207400b40bf80ca 0x20d427687630fba)) (q (w 0x2fc05787b50e66 0x2de0328835016e 0x93c3b48b911351 0x2fe009825514fa) (w 0x4a08bc28705a9 0x28b4378416d869e 0x13b446980bf0316 0x4c03284c502da)))) (q (q (q (w 0x1edc276834e817f 0x2bc0098065017e 0x5b62068424817f 0x6263db86710e69) (w 0x32215cc95d0df9 0x32632284df14a6 0x30f418089450e09 0x145c3f180c90a5a)) (q (w 0x22ec1a487270f52 0x2fc415682d5177e 0x32612780af04aa 0x14b42c783c50501) (w 0xca43f98727101e 0x1c9c5df80c90fe6 0xd2c1a482ad101e 0x2bc12a8bf10f52))) (q (q (w 0x38408c40c9849e 0xa1c19dc2d50503 0x1924158833a869f 0xcec1408c288677) (w 0x2ab219dc34f0a5a 0x96c371833b0502 0x9545f880c904ba 0x38402740c9849e)) (q (w 0x62c4ad87268677 0x38405787a90676 0xd3e596880c8677 0xad444d8b29100e) (w 0x2e441b588091176 0x3242cc88050472 0xf86127825517e2 0x201c4048b69069d))))) (q (q (q (q (w 0xb54556825d0562 0x9545f883e10676 0x32612780c90b32 0x2da429680651845) (w 0x2ab412e82b1050e 0x32412782d705aa 0xd3e2ae83728677 0xd3e1a781190dd5)) (q (w 0x2dc1a781190dd1 0x2de12d825d0192 0x145c21f811b0031 0x664e389d5146e) (w 0xd3e21289c91689 0x148c2488c2306b5 0x93c01c80190a5a 0x2dc12e825b0192))) (q (q (w 0x1b6200cc33b01c2 0x1ec43db87a718f6 0x182c63a834e86e7 0x1b7a1a7c5210a46) (w 0x106c5e586e10182 0x21143fd40c1869e 0x32405783730182 0xcec12d825d01c2)) (q (w 0xd6c2968c22815f 0x2bc2458485138e 0x2dc12e824f0032 0x7a00cc33b01c2) (w 0x1de430184850236 0x3841b480b70032 0x126425740198676 0xe041f88a70803f)))) (q (q (q (w 0x1ac28c85930b6a 0x2b9c03380650492 0x40c08d81b306b6 0xcec064824f10b6) (w 0xa1c0ef825d17ae 0x1dfa035c019177e 0x1dfa057c0c9093e 0x32405786270922)) (q (w 0x1ac5df82b104ba 0x5e2057c01904b6 0x2b9c0338ca300be 0xd6c0d980650b0a) (w 0x123424281071172 0x1ac0c780af0a2e 0x2f5c12e825b055e 0x640ef8bbf1136))) (q (q (w 0x6fc0db80c90676 0x2ca407080b68033 0x22ec15a889b0676 0x6fc00c8b9106d6) (w 0x23340a940198472 0x4d202fc019049e 0x9c2032c6111576 0x145c03280bf04aa)) (q (w 0x64064824f0472 0x19e218881680cb 0x9545ec815304ba 0x19400c80c9049e) (w 0x6412a805e8033 0x3840ac82d48033 0x6600c868680bf 0x1b5a032c4110801)))))))) (q (q (q (q (q (q (q (w 0x254044801304a2 0x2be04082a880d7 0x77c1cd8ac11209 0x17e02f817e816f) (w 0x250205fc44705a5 0x6ec58240c18052 0x46e0eb80be8193 0x177209ac53d0455)) (q (w 0xaac01a41598bea 0x63e0dc8c94806b 0x32ba0ebc2a71421 0xdf402340cf819e) (w 0x8ae1b8845a808f 0x52a028c46d00a1 0x107c023414b86e2 0xd141a08b8c808f))) (q (q (w 0x9c60a88c528493 0x17aa124c2490c95 0x61c0bd825701ae 0x1f442681208677) (w 0xc4c19d81670243 0x4c0c3803b0622 0x6044ac80950dc2 0x10432341678202)) (q (w 0x10629f853d1036 0xcee19e889f0c79 0xcbe1978b630015 0x2fa1a0cbdb1251) (w 0x28d45a3434f8386 0x1ea21b4c52310f2 0x1a415443718a46 0xf8654586c686e7)))) (q (q (q (w 0x22d458a82311776 0x15640d081d5042e 0x10f42ef84191096 0x250c29584430912) (w 0xfc628b8b630556 0x2a3a1b9c3731639 0x106e593832f0ae6 0x2c240558c33169d)) (q (w 0xcbc5c1820b07de 0x2c7220dc52b0836 0x16d44ee441f863a 0xf9434c85c6888f) (w 0x98a1f2c3e90b4a 0x27742d3832f0ae6 0x16d2131c3810a2e 0x1d84131845b8462))) (q (q (w 0x98e1c0851713ba 0x145c4ee876108b5 0x2b64247445b8702 0x2a4422fc003073a) (w 0x117c10d44758a2e 0x4a11cc23908ea 0x10f4148823904b2 0x2a0c1be871704c6)) (q (w 0x277422d85a7065e 0x91211cc5170702 0x91631b84ed158a 0x117e38180e90f1d) (w 0x11d638980e90f3d 0x254569845f048a 0x239c18a42458402 0x166412284879522))))) (q (q (q (q (w 0xcbc1b98013001e 0x123a122c9dd0b4e 0x2a44001839d0212 0xdcc00782450616) (w 0x169c1978239154e 0x277413180cf08b6 0x2a0c1c0837d0a2e 0x17742f287170ec2)) (q (w 0x9409240cf887a 0x19da012c101091e 0x5c39a423998e2 0x1f7c3b388210f6e) (w 0x1840bd40179002 0x5d2030c15b02ae 0xbc43da41578466 0xfc455942338dfa))) (q (q (w 0x33c4d9860f0912 0xb941c342458522 0xe1c1b9839484c7 0x145c58382e5065e) (w 0x91414888c9019e 0x1774310848e848b 0x914151826285cb 0x8a2122c8c9019e)) (q (w 0x60438d812b0686 0x2b543c7806b153a 0x1ae14882ab0a2e 0x1bca114c34316b5) (w 0x1c0c04a8229153a 0x33c06e82ab00d6 0x23240ed86c7052a 0x3c00983990ab2)))) (q (q (q (w 0x1ae28b82450832 0x76e1a288e10c99 0x2bf4473820f0155 0x15442ac81f914c6) (w 0x145c03585e30912 0x2874378406b9192 0x1052114c6d90db6 0x33c1518387044a)) (q (w 0x23242a881f914c6 0x9162f184890ab2 0x106c2d588650c99 0x7e45318245169e) (w 0x178c24485510ab2 0x1ac46482ab0a2e 0x21e5208086848b 0x78c29482110771))) (q (q (w 0x156446481d90d8e 0x9142448443052e 0xa7c32641e380d6 0xb5a131c2ab0b56) (w 0x18a214bc559091a 0x154214fc4830a9e 0xa5c167829f05ca 0x1b1c0ec8296853f)) (q (w 0x33c14f860f04c6 0x78c2ee82451192 0x1ec4237843084c7 0x22d410083030f52) (w 0x3942b9864d0636 0x9d436381ff024a 0x2daa072c5530bea 0x17d407281b507ca)))))) (q (q (q (q (q (w 0x15642418783070e 0x232406782ab0a2e 0x98c55380c70186 0x78c2ee824500d6) (w 0x75410d80aa818f 0x2c240f240e5836a 0x145c06380e50d8e 0x2a9c00480051192)) (q (w 0x91403581e304c6 0x1b1c11280aa818f 0x2406389b3047a 0x9140f18263154e) (w 0x33c28b88c900d6 0xdec11889dc80d7 0xcba055c1b50b02 0x145c03580ab03fa))) (q (q (w 0x201c42c87908157 0x1f45a589dc818f 0x1ec464d870c81cb 0x1ea20f1c7990ff6) (w 0x1fcc3c887051936 0x291c62680de83cb 0x1fec43387b081bf 0xfcc1f5858e83ff)) (q (w 0x91620681e2847b 0x21f424881e50a46 0x98e28b841f0c52 0x312a14bcc330435) (w 0xc2c18780dd02f2 0x11f42f18297052a 0x8f406386290922 0x6d45bc84470402)))) (q (q (q (w 0x1ac06782ab0a2e 0xa5e1318013001e 0x78c14fc09515c5 0xf14009800f0a2e) (w 0x83c10880c706f2 0xcbc009806b0402 0xa7c0f242118a2e 0x165c18e83c503c6)) (q (w 0x4c14b82111522 0x145c0558263001e 0x8f40bc89ea8157 0xc3c06e80c7088e) (w 0x3c0098201041e 0xc7420f8a91131e 0x183c4d988730886 0xaac28b80ab169e))) (q (q (w 0x1a1c055c06b019e 0x2f7454f81808423 0xcbc1058bba847b 0xb64070826397a6) (w 0x145c108841f0156 0x56e473815a852f 0x5e214fc65906b1 0xa5c0ab819301ca)) (q (w 0x56c06782ab01ba 0x145c20f829f18ae 0x39605580190422 0x844072810304c5) (w 0x183a055c5170156 0x315c4b2819f0236 0x55e468862881cb 0x27742d3832f0af6))))) (q (q (q (q (w 0x145c0558b6307ca 0x1cf456a86f682b7 0x110c14a85e28423 0x31c023847084c7) (w 0xe1c4d9839708fa 0x394131821102b6 0x33c548821b0402 0x27742d3832f00d6)) (q (w 0x3c28b8b6307ca 0x21a063c0ab0026 0x9a40238359076e 0xaac553847d0912) (w 0x4c4ee85a7065e 0x2d8c05583e5070e 0x3c067800901ba 0x39628b80c70432))) (q (q (w 0x11f42448047010d 0x55c4d940878a2e 0xd640bc808702b7 0x86403180e50032) (w 0x37447380130556 0xe1c2be800f0012 0x169c19780cf018e 0x145c5b183e513ba)) (q (w 0x101410340638156 0x11f424480470092 0xe1c2be800f0026 0x27742d3832f019e) (w 0x2ac28b8b6307ca 0xc0318597078a 0xe1c2be815b018e 0x27742d3832f019e)))) (q (q (q (w 0x145c0558b6307ca 0x27742d3832f04b2 0x2ac28b8b6307ca 0x14004809a8007) (w 0x4c104824c808f 0xc32024c081012a 0x432031c26111be 0x8d4363408788fa)) (q (w 0x2ae4598651132e 0x28e2063c48b13e1 0x396404880d107e 0x20b206dc0db0f0d) (w 0x56e3cc87c705c6 0xf7c43380bd1089 0x1fe43eb87570f2e 0x2c2412a832e8423))) (q (q (w 0x117c0bf421b801e 0x32645e78522852f 0x86c1228bdb052e 0x48a10dc5170006) (w 0x1b64248846f031a 0x2c4c2068afb0a46 0x37c10d87a70f62 0x145c43980c7019e)) (q (w 0xe447f81e2818f 0x37e1a889731202 0xc1558517018e 0x26244088210818f) (w 0xd9c3e541e3972a 0x10c4290845503c6 0x2f20f1c40d1106 0x187425284a114b2))))))) (q (q (q (q (q (q (w 0x20b40b48867108a 0x20543ad87fb0fb2 0x2f60f187b10f32 0x1e5a0f1c9cf0f89) (w 0x56c0f182e3139e 0x207413c87ca83c7 0x78c3ce87630fba 0x21cc2f280bd01b6)) (q (w 0x2f60358517018e 0xcbc4ac82670dc5 0xb9c382800f1612 0x203409f8b9501ca) (w 0x201c3c887a91012 0xc28b80bd0fe6 0x2f643985e500d6 0x2f4a063c3e5141d))) (q (q (w 0x211400980e581c2 0x1fcc3d481e3871a 0x86e4b587fa8423 0x1e84119846f1501) (w 0x6410d81e30f62 0x2094420843083c7 0x916178895c8437 0x78e10881e30435)) (q (w 0xe3400980e5108d 0x2440f187b50ffe 0x27742cc85ab065e 0x2f4a072c517018e) (w 0xf3c19781af020e 0x19342c78865044e 0x315c07283e90b52 0x31c03582ab017a)))) (q (q (q (w 0x145c00185c90082 0x7c404380aa817b 0x10415580bd02b2 0x21e28b85c90006) (w 0x564055c47d0c4d 0x1bfa05ec0030bea 0x5bc1b1878911c6 0x9d428b8373001e)) (q (w 0xc6c05e89650bbe 0x21c155890b0c96 0xdcc00740e58006 0x260a083c517010e) (w 0x163c1e28363012a 0xc6c320862b018e 0xdcc009822102de 0x172400180410662))) (q (q (w 0x2f404382630a2e 0x1bfc4ae87c682b3 0x6be3df87c50f96 0x4ac4b083730025) (w 0x25a20f1c3470626 0x5620f8c4230786 0x145c001810703c6 0xb5407285d9010e)) (q (w 0x39624580e50bb2 0x25a20acc219090d 0x33c0ac886d072e 0x56628b85c90082) (w 0x78e18586410b21 0x31c0d7c367035d 0x145c2e4804100d6 0x1ae05e816f0006))))) (q (q (q (q (w 0x1ac134826703e1 0x10406782ab0c9a 0x123428b85c90006 0x24e408381090042) (w 0x3940fe808704c6 0x17742f1800303c6 0xdca010c08701ca 0x21a035c0870a2e)) (q (w 0xaac001864d02b2 0x17742f1800303c6 0x394010848f010e 0x17740f180028043) (w 0x8423e85e3010e 0x554565823881cb 0xcc0408240820f 0x4c24382011316))) (q (q (w 0x3c26183bf03ee 0x120c2f180e500d6 0x33c010847d090a 0x8605e80870a2e) (w 0xcba035c9630d8d 0x21c010806b03b6 0x145c2e480030082 0x64c0bd40038556)) (q (w 0x58455b402181ba 0x1dfc2488025091e 0xe0401081010796 0x2e7c28683c507a6) (w 0x41c128822f040a 0x2e3428b8253049e 0xc15582950bb6 0x5bc0d740258522)))) (q (q (q (w 0x10403182068083 0x2d741e9837b0b06 0x8c410283c500de 0x3c00983150a2e) (w 0xa445c68539004a 0xc29583150006 0x189c25a8020804b 0x41c03783d30702)) (q (w 0x944117852b040a 0xa545c68517049e 0xaac00185d70522 0x82031c025062a) (w 0x16041f58b9304ca 0x234425684b10b5a 0x8628b86270c4a 0x13424284830065))) (q (q (w 0xdec1308627013a 0x145c03783d30346 0x189a019c00f062a 0x84019802311a2) (w 0x2e3429c852b03ce 0x3c0128291052a 0xaac00185d700c6 0x148c4d886ae8043)) (q (w 0x2e3410780208047 0xd0c55140218006 0x175c12480210672 0x860018b8d0556) (w 0x84107822d0621 0x2e32010c003171a 0x2b4a012c003049e 0x287c3c3403388be)))))) (q (q (q (q (q (w 0xcc00c804d90ce 0x4c28b8019012a 0x960108025001e 0x18e3288235132d) (w 0x2dd2035c4ab0ffd 0x1be0ff83ff15c6 0xf1403780890451 0x8c411682050c9a)) (q (w 0x145c007825304a2 0x840018b8d0556 0x2240374087804a 0x8c41148593078a) (w 0x2e3429c82530bd6 0x7ec433803280df 0x1bc00980950a56 0x21c01080030a2e))) (q (q (w 0x134019406f804a 0x9445c6409d812a 0x132037c00300de 0x274009404d812a) (w 0x21c010851700de 0x21e116864c80df 0x2e3404ec2ab0b56 0x1bc2037c06f0006)) (q (w 0x254044801304a2 0x2d5c2068720817b 0x2f650e80bd07fe 0x2f605e8a1d101d) (w 0x4c12889d10451 0xf1405e86750f7e 0x99436c40bd840a 0x14844d5840f0f62)))) (q (q (q (w 0x1e9c50e87bc819f 0x13b406740dd9002 0x37405e87a90f6e 0x940378517013a) (w 0x860018b8d0042 0x24bc4b4402584ae 0xaac2fa899712f2 0x1be01080030a72)) (q (w 0x1ef436d851112b1 0x18b4325831b06ca 0x1b6c51687a0813b 0x36c1b340bd8f7a) (w 0x36e47587fe819f 0x2f40678a2d1859 0x1bac5618b94819f 0x2f406786ef0dd2))) (q (q (w 0x14ac2c486410622 0x1202067c5d70bca 0x1b6c05e8afb068e 0x33c326856b0f7e) (w 0xaac28b806f013a 0x1f3204ec0250006 0x2a1a067c7bf093a 0xd943d4812b0636)) (q (w 0x1b8c044886712b2 0x1aa454340dd8fe6 0x219c3db80e58ad6 0x3744d886f10112) (w 0x1e9a06ec517004a 0x1b840448a1d01ca 0x27406780dd1002 0x289204ec0250a2e))))) (q (q (q (q (w 0x7f41aa40dd83a2 0x1ffa072c1d105a6 0x4063fc8703048a 0x1bbc37482450d99) (w 0x14ac28b8101145a 0x210c29141018006 0x1ec2080c3170202 0x1ed411987af0572)) (q (w 0xc407280bd0202 0xc5c04e809101ba 0xc29580210a2e 0x960108259004a) (w 0x8e29180230d11 0xc622f89b108e9 0x8442eb88f30045 0x3c29581cd135e))) (q (q (w 0x2b5c01881828047 0xc6c0a1899c8063 0x8c01885a30c9a 0x841558517012a) (w 0x4c00780030a56 0x21541014023804a 0x25446885a50b8e 0x15ec00185390c52)) (q (w 0x94009802112f2 0x9402e40238046 0x7f42e340318042 0x21042b2848e80bb) (w 0x117c23a898d0922 0x2b5c21e8ad301c2 0x156c2bd857d070e 0x14ac29c85250a2e)))) (q (q (q (w 0xa9c012800f0026 0x17401885a50006 0x2760108023080a 0x9ac0ab847115ad) (w 0x1742d28031013a 0x145c0118405054e 0x4c00180210a72 0x3032011c025001e)) (q (w 0x21dc3894031934e 0x26c4381405d8f3e 0x1cec00e409d90ee 0xc429a809d0f16) (w 0xc6067805d0b2a 0xc42ca840d0981 0x102018c0950a2e 0xc295803100de))) (q (q (w 0x8c012800f0026 0x8e01280130cea 0x960c180af0025 0xc601182690041) (w 0x8c0108255001d 0x8412a80228083 0x119c06f81e480bb 0xc402082ab0a2e)) (q (w 0x17401180190026 0xcf42eb860c80bb 0xaac02e890b13ee 0xc5a001c0230006) (w 0xc4276852104ce 0x4a018c0210046 0x64019805d84aa 0x3a4569805c8067))))))))) (q (q (q (q (q (q (q (q (w 0xcc018879f0e26 0x8c00c80410a2e 0x13a001c0210006 0x1e4438280e904ce) (w 0x8c00c80410006 0xd242b440038042 0x8447587be8043 0x3a40d2804f0e4e)) (q (w 0x8543d440218e0a 0x203c040824d10e2 0x1efc16581830386 0x1ea418d85ee8047) (w 0xc643883630302 0x1cdc0bd803b0241 0x3c0df82ab067e 0xce0c3800301ae))) (q (q (w 0x1efc01988710f51 0x84007802301c2 0x1fcc60480030f22 0xc2011c80f0a2e) (w 0x226401186e30112 0x203c40680030f7e 0x1ea432288508047 0x231c2678329084e)) (q (w 0x8c63a88d30e4e 0xc3c88021001e 0x145c3f9880f101a 0x4c0ee80428043) (w 0x2545d3806d109e 0x21c4018831b0f52 0x1efc14383631812 0x1c1417880030032)))) (q (q (q (w 0x8400c82eb0f7e 0x864068003101e 0x122c16a88990bf5 0x192c2f083530696) (w 0x17f454585df0492 0xc0db82ab0042 0x2a2c09787788043 0x1782011c0030556)) (q (w 0x8400185f90156 0xa1c44a81e48063 0x842fc80310516 0x20d2010c0030a2e) (w 0xc4a018c5f90bfa 0x1edc14583371266 0x10640080e91936 0x234c57d825b0de1))) (q (q (w 0x104389800f18ea 0xaac28b88f90f3e 0xbda020c0210006 0x10e63a818d11a6) (w 0x10c38986890c35 0xad4018879f06d6 0x1042f285f90bfa 0xc601080030a2e)) (q (w 0x1684238826d1831 0x96c56840418c5a 0x9b4089404381d2 0x10e021870309da) (w 0x10c3c78a690df5 0x10631684710082 0x1e9c469818b18dd 0xdac4c6851f08be))))) (q (q (q (q (w 0x124423e86451402 0xc28b804113aa 0x106018862d0042 0x148457d8cb30e99) (w 0xc63a88d30042 0x882021c62d0a2e 0x17614583371642 0x8f40be83f912bd)) (q (w 0x10c036c52105b2 0x17431688d30042 0x145c001800f18ea 0x1b2018c0410062) (w 0x145c010862d11a6 0x1c945a987a68083 0xc428b80410f7a 0x17615989e88087))) (q (q (w 0xaac545864b0bc2 0x26ac417406f8006 0x145c021806f11a6 0x10e007825f0042) (w 0x5c290806d0e99 0x10c2fe806d91a6 0x97c01080030a2e 0x24240014043801e)) (q (w 0x174110409d801e 0x27402ec5e10886 0xc28b80430516 0x88415981248087) (w 0x178423e848b0886 0x27600185170516 0x2be23e848b0249 0x148400b80410e99)))) (q (q (q (w 0x145c322864b11a6 0x5e01080030556 0x2bc159864b00d9 0xc1558517002e) (w 0x83200bc09d0042 0x17f44698521081a 0x97c02180ad002e 0xc401080030a2e)) (q (w 0x12140944017801e 0x122c0934041823e 0xadc15785e108fa 0x1b62020c0030082) (w 0x103c5ac86db16a6 0xc401080438a42 0x172036c51711a6 0x145c037806d0516))) (q (q (w 0xc400b81910006 0x48c259804a80bb 0x255c1108c1d000a 0xac40db85171656) (w 0x234c02182b5056e 0x145c020805d0bfa 0x5c0c880210006 0x12a437f40178062)) (q (w 0x1a245878949064a 0x842b6816f0a3e 0x145c46980170062 0xd8c28884ce8083) (w 0x10e18d816f0ada 0x109c02183630901 0x2a2c32585e10636 0x5bc020862d0bfa)))))) (q (q (q (q (q (w 0x8400182ab0a2e 0x8200bc0170062 0x234c00185f91476 0x5e28b80170046) (w 0x22fc38e83330f6d 0x1062fe8b328047 0x1c0c22f82e10589 0x1aa021c78f0f7a)) (q (w 0x1e9c0218323112a 0x145c3c787bd1002 0x1e7c0a087868087 0x329a036c86f00bb) (w 0x1f343d080cf09da 0x20d40a087b480df 0x1c4a036c06f00da 0x26343cf89f31406))) (q (q (w 0x1b444a86270922 0xc401085170086 0x9d415580170082 0x10e001828b0562) (w 0x1b64758a1d0f69 0xac44c684910c4e 0x5c020828b00de 0x8401882ab0006)) (q (w 0x9e43db409d8a2e 0x2743ef8821015f 0xa2c0378043032a 0xaac00180170082) (w 0x17401885170042 0x5c020828b00de 0x8401882ab0006 0x1ac3c740438a2e)))) (q (q (q (w 0x225460a870280bb 0x20043d3832300ba 0x145c021878f0f7a 0xaac00b80410062) (w 0x10e001828b0562 0x117a030c06102e9 0x6041fc895f02ce 0x1ac268880080d7)) (q (w 0x6040bf852107f2 0x1be4aa871280d7 0x1a04019845f09da 0x16840bf80e112b2) (w 0x51445681b300d6 0x10c19f83130256 0xc00b8041037e 0xce28b80210556))) (q (q (w 0x1ac0198b810f79 0x145c0108031037e 0xaac02081b30256 0xcfc1898145115a) (w 0xce00b80430006 0xcc2fc80ab1401 0x2bc3e640338006 0x1e7c3ef87671042)) (q (w 0x104018803309da 0x841558003002e 0x17e444a870280d7 0x1e9c191805d182a) (w 0x1043c787bd1002 0xc01880170556 0x1b6202ec0330a2e 0x26ac207816904be))))) (q (q (q (q (w 0x17842138c87099e 0x1b43db409d8a42 0x17e465387a10f0e 0x134009406d8a42) (w 0x1ac036809d001e 0xaac020804300ba 0xc0108031002e 0x17b200bc0330a2e)) (q (w 0xc600b8003050e 0xb6403b893302f1 0xbfc0708a0708e2 0xadc2fe8c2b05aa) (w 0x19142f089c70bc6 0x5c14382eb0062 0x145c15580030042 0x5e17683668007))) (q (q (w 0x862c781350b2d 0xc649d885b0a51 0xf2019c0f70f2d 0x82021c0710032) (w 0x282a026c52b1346 0x157a02ec5f9136e 0xdbc345406b8ab6 0x1c61fe806d87b2)) (q (w 0x30ea03bc2170239 0x27628f85230816 0x92055cbdb153d 0x256436b40258a2a) (w 0x1ef2057c17f01ee 0x5ca067c70305c2 0x37614e80cb0186 0x26b206fc1d9017d)))) (q (q (q (w 0x19b2072c0051596 0x4062908523092e 0x181a083cb010805 0x30040c28789027e) (w 0x1e2448e81148213 0x204009810901ee 0x1f143dd87bd004e 0x9e014802b15fe)) (q (w 0x2f408c80c10291 0x1eec01380990db6 0x2d8436d40278006 0x2a3437f800f0132) (w 0x145c3e287bb0102 0xa40158aff004e 0x1d6402a40278f7e 0x16c1eb80848053))) (q (q (w 0x3c407a8181142a 0x1ee404081070306 0x150423684c50e86 0x9d407b8c728057) (w 0x1aac2f187890736 0x14ac0348745088a 0x9c236802b0f8a 0x9c28b87ba804f)) (q (w 0x168c4f38a0e804f 0x21619b891a8057 0x2f65448b35070d 0x4a060c88d07c1) (w 0x12844d2410794ce 0x784622410989e6 0x298c5c68ac68227 0x2041258384822b))))))) (q (q (q (q (q (q (w 0x47e10a8bba823b 0x1c3c00c88770f35 0x4863c08095001e 0x4a638789550f91) (w 0x1c3c3c0851706b9 0x1f244f6870e825f 0xd3c11f41358242 0x1e0418f821f0f66)) (q (w 0x1a520a0c1210f92 0x147c29184e90816 0xd920a1c3df06ae 0x50609087c90282) (w 0x1d7c33082e906cd 0x5043ed88190286 0x1e6c09488310ffa 0x1f24387812f026a))) (q (q (w 0x1f2438780170242 0x486007880b0242 0x1f22094caa514cd 0xb422e412f86ca) (w 0x4be12e812e826b 0x1bb20a0c323060d 0x18d42de414592b2 0x286c12e882b0a42)) (q (w 0x5043e4830704b6 0x4820a0c80b0242 0x97c0a2412f825e 0xafc0cb41458242) (w 0xd9c0bf827501c2 0x20aa0a4c7c90612 0xd7c5748145191e 0x93c4e088f70b32)))) (q (q (q (w 0x20cc090814904aa 0x20ac4058c6b0282 0x5241af8ae9028a 0x1b0408041418242) (w 0x145c3f680f108e6 0x10c429084ef0ffa 0x20643ed875f081a 0x5043d941019016)) (q (w 0x5060908201042a 0x23445e852d07dd 0x3dc0c0879b0102 0x48440d817f01c2) (w 0x282441941458282 0x255c4d884e70e62 0x270420689ab0202 0x97c12b82511056))) (q (q (w 0x5fc3fe89590dda 0x4840a287ed0a2e 0xb52080c1411016 0x20cc3cd84e707c2) (w 0x20ac50e82791356 0x97c12b8ae904a2 0x5fc07089590dda 0x206c40c87db0ebe)) (q (w 0x4043d9880b0242 0x5065d18a668203 0x159c57480890029 0x199c31488310c72) (w 0x16fc2ad83ab0d2a 0x48440c87db0792 0x148c22a8491021e 0x29200ac80b0a42))))) (q (q (q (q (w 0x35c0bc80750112 0xc6c0af89c10e62 0x97c09782590dda 0x148427380151056) (w 0x202c080812b0242 0x1d650d880a802b 0x48403a825f07cd 0x189a00ac0151016)) (q (w 0xadc16a89711786 0x5d441880d5055e 0x27b40c982f10f36 0x356387835f06ce) (w 0x1f2400c8c9d0f35 0x1d4290412f8e1e 0x2fc1e340759016 0x1cc406a89c103ee))) (q (q (w 0x20c403a84e702be 0x27b418d82f10f36 0x284097836506ce 0x1c3c080812b0242) (w 0x29743984075802a 0x28650e83330f66 0x20cc13784e70ef9 0xbc43cd88310142)) (q (w 0x27b441589c10636 0x97c12b836506ce 0x48403a86ed15d2 0x5438781010256) (w 0x60c1fd8478802b 0x139c51940758a46 0x35611680148143 0x28743fe80b31065)))) (q (q (q (w 0x1f2418a87b3027e 0x5406a824f044a 0x5609081010256 0xd8a06ac46b07d9) (w 0x1b6a080c17f05fa 0x14a404b81218232 0xa3c5568b6701c2 0x2efc00c81df10ae)) (q (w 0x4762ad811c825f 0x6412f82810db5 0xc0c111865a828b 0x1f1c18485430b76) (w 0x156c30f82f3028a 0xbc08285570402 0xb5c3a282a10022 0x1f043dc8743053a))) (q (q (w 0x2efc13a87a103be 0x2d020a2c019025e 0x2efc09781df050a 0xb5c08581448293) (w 0x42e08781df0292 0x1b6c208811d0b7d 0xc0c31885ce823b 0xc2453782bd0b76)) (q (w 0x1564100855b0a4a 0x4401781050aae 0x115c3e380770e8a 0xb5c0db81bb0542) (w 0x42c3e58149053a 0x77c2a087b90e86 0x545df82750f42 0x1eec2318019025e)))))) (q (q (q (q (q (w 0x94408e402f8032 0x17ac57a87c7117a 0x2efc3e182851622 0x643b7812f078e) (w 0x14942f385ce8217 0x2c941cd87cb0f9a 0x6ec156807708ae 0x42c54c829d0342)) (q (w 0x2efc13a81df078e 0xbc37f885b002a 0xbe00c876f025e 0x7f42f583b915e9) (w 0x643e18b03050e 0x2d0a085cbbf03be 0x22f408ec08103be 0xa141c982d6828b))) (q (q (w 0xf1c0a282170bd6 0x4bc0ef80190f86 0x42c017810b177e 0x2c42017c0190ede) (w 0x26d2085cbbf050e 0xc8c4e5412f8636 0x14ac2f88a94828b 0x55657f80148293)) (q (w 0x55e27484eb1139 0x1bba0acc0890dad 0x854042415f8112 0x21612a824f0676) (w 0x58619e8c47150d 0x5840d084d901c9 0x8540b283111536 0xcf400c890b150e)))) (q (q (q (w 0x95419d8b1b010a 0x39612a833b1212 0x21407282090191 0x6405180858032) (w 0x32604286648147 0x6441e8adb0dad 0x32442982010026 0x214051836b031a)) (q (w 0x21600c803d067a 0x52051c53f1815 0x21fc00a40c98bc6 0x586001801481cb) (w 0x1f2a0b2c8d10ef1 0x1a8c577816786ca 0x29ec18a831b0632 0x640b3416f903e))) (q (q (w 0x140b7831b12a6 0x145c3f74167950e 0xaa40408403071e 0x11641e2823516fa) (w 0x14b44138b1f163a 0x59c35c828902de 0x167c08f4167950e 0x1a640f806906e6)) (q (w 0x207c0348c491661 0x5bc04f8a7b0a5a 0x14b40b38c3d02ce 0x2dca034ca6702de) (w 0x59e10a8a7b0552 0x29ec18a822d16f9 0x2ab44a9416f842a 0xc6404d8047026a))))) (q (q (q (q (w 0x7f45818167062a 0x5bc034825703aa 0x47404f4135842a 0x7540fe8b03026a) (w 0x854034816702de 0x4d6351801480d3 0x2f4c08b859f0b39 0x9c23c87c301c2)) (q (w 0x1efc3dd85191602 0x19d401780130006 0x28c4128819082cf 0xe1c2bf83c115ea) (w 0x275431386290bee 0x126424d87cb0dfe 0x19d400981670922 0xc3df87bb0f86))) (q (q (w 0xaa44ad87a082df 0x2bd4128812082e7 0x4c40a087a082f7 0x5cc0bd817f0256) (w 0x1b2c56887bd004e 0x5bc0a0c78901ee 0x5be00187bb0e3e 0x1eec38f81670281)) (q (w 0x167c2c041418006 0xf34026862903fa 0x27541bd87c3004e 0x1f2c37f800f0a32) (w 0x50424884990936 0x5bc00187bb0f7e 0x95c12884d28007 0xebc1ed8636809b)))) (q (q (q (w 0x24c32f869f0cf2 0x5061fe840100ae 0x59e30985ff1285 0x172039c09700e5) (w 0x172414e405d8a56 0x5be1438014812f 0x520b9c28b0029 0x17e400a417b851a)) (q (w 0x6462fe8014830b 0x520c9c5dd0029 0x14ac00a41978bc2 0x6be4368014834b) (w 0x112a0d9c5d70029 0x17d400a41cd8b92 0x78e21f801483b7 0x520f2c4450029))) (q (q (w 0x172414c41e78522 0x7de2fb801483e3 0x520fdc2930029 0x172429641ff912e) (w 0x81e2e488f48407 0x52106c9390029 0x212c00a4211938e 0x87e38b80148437)) (q (w 0x52110c4ff0029 0x172404f422393aa 0x89e2e48464813f 0x2bc2114c76d0029) (w 0x110400a422f8b92 0x8d62e48b8a8467 0x5211cc9650029 0x2a9c00a423d88fe)))))))) (q (q (q (q (q (q (w 0x9064e98014847f 0x52122c8a10029 0x2b2400a4249936e 0x98e53580148497) (w 0x52137c8730029 0x19f400a428192ee 0xa2e2e48aa0850f 0xf1a146c9430029)) (q (w 0x24ac00a42918b92 0xa5648f80148527 0xb6a066c0cd0029 0x2c0c00a42978b92) (w 0xa7632280148533 0xbea01ac0350029 0x17244d6429f8b92 0xa8e45480148543))) (q (q (w 0x52155c68f0029 0x10400a406380c6 0x3762e480dc8083 0x5205ec0bd0029) (w 0x42c00a4027804e 0x5260a480148217 0x52159c9130029 0xc00a4117822e)) (q (w 0x59e0b380148007 0x1ec200ac05d0029 0x6dc2b1405d90be 0x1ec421887a88573) (w 0x1c6c4bf879e857b 0x1e4215fc7910922 0x29dc3c742c593c6 0x1c6c3c884910a2e)))) (q (q (q (w 0xb3e34e87988597 0x1a72165c2cb0871 0x1e6416582d9925a 0x148c20284e70f2a) (w 0x26e424884310922 0x10ba15fc2bf0f22 0x194c09e818100ae 0x148c28f83a102ae)) (q (w 0x14438c80f101ea 0x15e1a8836a80a3 0x99c1308b1b01f9 0x98613a819681fb) (w 0x1d72133c1a5023d 0x307c3df41f583ea 0xb6e1d886ba8597 0x1a2a130c5e504c1))) (q (q (w 0x124c24b8521075e 0x13143c587930a46 0xb8e2068161007a 0xb9644e86a10ac1) (w 0x13cc1c38a2f0f3d 0xf7420282e5089a 0x1e4c31789890a46 0xf426287950f16)) (q (w 0xbae0d285f102c2 0x168c11082db070d 0xbaa110c1a50be2 0x5244ca879d1126) (w 0xb9216dc1610f2a 0x224c3618989080e 0x13143c587930f3a 0x241a172c161007a))))) (q (q (q (q (w 0x12dc15581f70a4a 0x2fac22681e305ca 0x56420041f782c2 0x156c2e38405083a) (w 0x17c42d285250a8a 0x18bc22889a085d7 0xf43ce889305ca 0x1e5464942e582c2)) (q (w 0xbac1c382e50af2 0x1e5c5f5879503ee 0x584171879905b6 0x11cc56e41f78f22) (w 0xb6e0fb8161007a 0x28c0028b271565 0x78c10f828d047e 0xb6c2f88571070e))) (q (q (w 0x6940aa821b03f2 0x7dc1c4838f0f2e 0x5560b0803d0f2a 0x1e241b280170eb9) (w 0x1e2c39d879304da 0x103c20587990dae 0x1244291851f081a 0x1e5452486fb0f22)) (q (w 0x1e4420682ce83ef 0x148c0fb879f0f2a 0x12520fbc7910922 0x148c15f80570316) (w 0x1e3c3c8898d0f3e 0x213465c40578922 0x15c3c48051007a 0x1e4c248878f03ee)))) (q (q (q (w 0x1e443ca878b0e76 0x97c36b40518a2e 0x10c420780578f32 0x1244291800f0437) (w 0x7dc02884bf0f22 0xd441b2878880a3 0x142c2d4864d0636 0x7de02882bf0f3e)) (q (w 0x1b5c03e83cd07e9 0x10141628799081e 0x147c291878f09ce 0x1e4415f8491131a) (w 0x134a028c1f700a2 0xab40f841f783fa 0x2d5c12f882e843f 0xb1610b8ab0857f))) (q (q (w 0xba167c03b024d 0xe9c371402f8cea 0xbc4234806e85b7 0x8c48887cc80df) (w 0xb960e1855285c7 0x108407b825f15a1 0x14ec1c1837f0b8e 0x6f411987490a7a)) (q (w 0x8e43ca81b9037e 0x1c22119c5390a7e 0x145c007874900de 0x6f40df81b915ea) (w 0x116411988cd103e 0x7245b1853d0a72 0x2432037c539037a 0x7260df82a30a4e)))))) (q (q (q (q (w 0xe0c1bf8a850b8d 0x1be037853d0a76 0x2bd4037856b113d 0x1be0de81bf0372) (w 0x1bc40b89ab1009 0x16ec20b81f48467 0x1d5429786350b7a 0xd9c1b288050faa)) (q (w 0x6f40df81b915ea 0x1be119806f102e 0x139c037864f1045 0x14fc1b2831b0466) (w 0x6fc0dc8af50a7a 0x4c4395406f837a 0x9ec18d8351060a 0x1eb43ca81c9113e))) (q (q (w 0x6f403780190676 0x1da20fac1b9037e 0x6f40dc81f51386 0x264c0374233837e) (w 0xb241738aba8473 0x9d411c870918fa 0x26ac27d872b0d36 0x643ca82330fee)) (q (w 0x6e40fa876900de 0x8ce40b81bf037a 0x8e6618849100cd 0xb7430b8a1312d9) (w 0x4243ca87d50eaa 0x6e40df81bd0ed2 0x1bc00c81f50baa 0x19c2528817081a)))) (q (w 0x204a033c239103e 0x19c5ca8abd05ca 0x72411c881f046a 0x14e440b82330f5a) (w 0x1bc00c87950a76 0x20140378be303ea 0xcf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(1,105563586183232),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1425561),(9,1425454),(10,136904701288562),(11,4362412057),(12,1581239),(14,3689646088054599073806),(15,544992186270933014),(16,124258371403944),(17,1135009371148263485),(18,842266044889505814),(19,986393881107906624),(20,2028481147634597968372238003585034),(21,1139543212044296410),(23,15503646784),(24,824258249356419210),(25,1035927976699158551),(26,134155587002482),(27,5354774034573095824041765148688390),(28,131951059804241),(30,14362787926),(31,7969898747490334834823),(32,1139531664151781490),(33,14362820694),(34,139101979648157),(35,9866182799),(36,102815948390415),(38,1026919682832212110),(39,9664462870),(40,119309226369078),(42,123314123386405015691821122),(43,819751346965495824),(44,1121528813870252205),(46,8855301948774091194429),(47,100609340956698),(48,544759510679549847462585991314),(49,1139547609687761010),(50,62127104729102),(51,229),(52,1116995523670392952),(53,128104312660038),(54,247616118703174374730054041670),(56,30226576990133590665265222),(57,61057211016662830317445259),(58,53332220239894),(59,72542633514826559015665803),(60,986399930166952070),(65,117659959410735),(66,139102583791803),(67,139104060407981),(69,3689646088054599073809),(70,8412557571358933221526),(72,118209782292633),(75,837768498751094899),(78,15053106169082507100226),(79,6899902034917157068915),(80,9334597487985141751864),(81,134702188298408),(83,139104395952309),(84,1080963972637327414),(85,119859250954267),(87,100065222516762),(89,16980336813),(91,8523413693229625106605),(92,53332153073689),(94,1040456872812445810),(95,136901748514982),(96,1139531664017686696),(99,9335137994166723362996),(100,124258908258418),(102,1017931176080744562),(103,8043645190834743615543),(106,606662256222175263997708968090),(108,9298280512273448853643),(109,1117012560395640887),(110,544749838977813500052443857011),(111,1121523313359118505),(114,1139547609016713330),(124,118477903405421912725274630),(126,68916815367747543481155729),(127,824242854582894678),(128,292766415130648598),(130,824254950485975175),(131,102816283836462),(133,8892371100398534385778),(134,9335174016363987919017),(137,9150666051479267565703),(138,75264524642111064458494120),(139,100617461874802),(140,180241),(141,1121499123834757255),(142,127005875363983),(143,1135039062660833455),(144,105562780467222),(148,6899870498174692049030),(151,9335151446134149144637),(154,842266599142613106),(160,309520071990888152696092901394),(161,15052993577442152562713),(162,9187451394952520015931),(163,986388934245441670),(164,72846304054484587716984946),(165,2332724718724998253256490438705158),(169,1026921332435419304),(170,8080511673878683500567),(171,117269494288334069109948482),(172,100065222246415),(173,9150666030035837517881),(175,136349106503695),(176,1761394),(177,1139540460647653546),(178,9335174022963004014773),(179,76171477261239070286585970),(180,1080983769819512859),(181,9187523510829668024489),(182,8855401009270236061777),(183,100617462112370),(184,1139531116006826159),(185,102816485367922),(187,127008761045161),(189,99517816004722),(194,136905640812658),(196,1135009371148746766),(199,1121528812057993369),(200,139104664068210),(201,134155586912370),(203,134154512908402),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,15504007282),(214,14905419600110310195234),(215,842271545871089778),(216,95117554827398),(217,134705409581170),(224,23757373539),(226,2434136767347830231678982132613144),(229,517946396431958042),(230,981901281160478835),(231,10847144907794660253702),(235,9335137994165515092113),(237,139104933027954),(241,120410819158130),(242,120410684416114),(243,102816619585650),(244,1035923583082487942),(245,1035927981128999046),(248,837769598330101875),(249,891353100192596835057327996998),(251,8597209658031483486350),(253,100617327632498),(255,1121515066015146098),(257,15436898419),(258,1654957),(259,1117027412326383731),(262,1017928977057505394),(264,1121511768218574962),(269,6715403026097286815798),(271,851282596369686643),(272,9335137995816125030514),(273,136903694655602),(275,76171514195260711850270835),(276,846779544618819698),(277,2028471242300489109506482273075206),(279,1139547057717354611),(285,102158438020456770957393938),(286,846779546565189746),(287,8338874179505261527154),(288,1139534963089514610),(290,139104932790386),(292,1121520564311597170),(293,1139547610426032242),(304,115456573587507),(305,127007150391410),(307,9298240004066326732914),(311,9003029023752843591794),(312,986391134678147211),(315,102265051545696),(316,3689646088055404552226),(319,1338782651207984607975840436797446),(320,124257498996850),(323,127007150415986),(325,623997044287575754777027838067),(326,134155922456690),(328,837770147750289523),(329,102816619348082),(330,842273747041992818),(331,76472675504797274000932979),(332,127558852329586),(333,9335174024610325127337),(334,115461405974642),(335,1121516168143847539),(336,6899902032168378056819),(338,112434676557185976996888658),(339,139104395853993),(340,102816082632846),(341,1121520566325100658),(345,1139540460714762354),(348,1139547611030405301),(350,131953878302778),(351,9297947211261641760849),(354,788223952833069190),(357,136352328237152),(359,7969714099905612619911),(364,76473745654666871944454352),(365,684626314170916880),(369,9298023806543120015419),(378,1139543212044017839),(384,100617260572810),(395,16107307089),(403,14351864157160289263626),(405,6442893359),(406,8338910209402127900828),(407,119858848432296),(410,517946396431925270),(416,981886983817371675),(422,1080962878159519856),(427,123314123386405014953541657),(429,1121515066753458342),(432,1121523314097250473),(436,9298122869241979609168),(440,102260487618618),(461,1040455773099180166),(466,1080990361923018823),(468,132506319282349),(470,118209782390931),(471,6241755206),(473,905332936777318548),(474,128108541304966),(477,16617317561422626556905373725637033990),(495,6510305357),(500,15168282794),(503,124257364730029),(507,15089828501748160110606),(516,1103484725191131290),(521,170157800778008366903696169689291595825158),(530,1080981568514555993),(532,134702725243034),(534,284756435575738605669514952710),(536,7584096344),(539,12470404365078758055954),(541,12470512453668838203410),(548,76472675473257231524511897),(553,68916852234211894783967389),(559,981884784526180375),(591,136353804386393),(599,56630755123222),(614,8855301899840320487488),(617,8412526041763293757582),(632,6899883972134162595865),(638,2515266406971510306941989988876316),(640,1026942225773822109),(642,11677655065),(644,117660294799507),(647,47832715681821),(650,5838856217),(654,62128917241870),(660,100615112966278),(673,14351864159359312551942),(688,102158438020457321854566470),(698,136904701575369),(704,1080992019110232232),(709,76472638611309126447677608),(719,8892357563210836279438),(727,1171482),(732,1116998270368276496),(745,9335151504965135564988),(756,5838921745),(757,125356406562984),(760,132506319544525),(761,100616656593031),(775,1135043461982617780),(780,8121000024),(781,544999332492271641),(801,111611974123661),(809,14351864145614343323654),(811,14499438098204019736582),(812,124257498947757),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(824,3959660558),(825,810742502202146832),(826,1499183),(827,846779546028261515),(831,819754099772031030),(832,9298140877039728304144),(838,3219821),(840,1139543211641249949),(842,15052993570294320398402),(843,13429792699393166245964),(846,1139543212178481356),(848,3187027),(850,1134990677303287855),(854,1080944184179867760),(855,1116976276981891161),(856,1139514622124294240),(862,594245071879327059109264850984),(863,136355885326525),(864,123615616849935886723506194),(865,66526963753040),(867,1026919683100868776),(868,702645110592208913),(874,1134992874514653270),(883,9298275991627162722397),(918,842269348726972551),(928,837768498281513018),(932,963869287847886934),(936,80273610948704),(940,15089828501748159987722),(942,20771215915288153484462613428554760226),(946,2028456387322249135360833805762570),(949,139103389311181),(956,139104932790453),(958,1139547609687883957),(962,1269777),(977,9187523501482006995110),(978,963872582959571002),(1051,66528037576769),(1052,62128917135430),(1058,6107389974),(1067,102816082608270),(1069,100617059246215),(1070,8855419025868775497821),(1072,963839045841649750),(1073,100617260572819),(1075,6107389966),(1077,8412557569709195894923),(1080,68723839295544),(1083,3691192334),(1084,9298122867041077305433),(1086,136904768675993),(1088,139104396001482),(1090,963850593868234838),(1091,508963389251969098),(1096,1139536064883155144),(1097,1117010367546597430),(1098,136905573982361),(1100,1116998272918749241),(1102,14315123807345938333762),(1111,1139547061072363632),(1118,1040432130981970062),(1120,8389140509),(1122,116560246309013),(1123,119857237196827),(1127,102816619372691),(1129,138553096110173),(1130,13557538989),(1132,1139541007517220880),(1134,544998782736703544),(1138,842269349062525062),(1141,8120705079),(1142,139104396001450),(1144,139102985822269),(1149,517946946456313882),(1150,79171280396347),(1154,96218878623886),(1156,134702725243055),(1163,16711876777),(1168,1022423230030520473),(1169,129757070311563),(1174,76473745654662473696542925),(1177,1269782),(1179,5838684185),(1181,100617461899411),(1182,563016481593032760),(1183,139102986281117),(1186,47832715468825),(1187,139104597278893),(1189,12507189738243388162054),(1191,106115489833113),(1194,8120705049),(1196,213009),(1197,3959660566),(1198,4464621029226963206169),(1200,385050),(1201,139102986395821),(1206,62129655578721),(1213,48384350666807),(1215,68725987016733),(1216,5838921754),(1218,139100771688602),(1219,136904768463029),(1220,8120967241),(1222,68725987041368),(1223,851278747542053002),(1224,14831853656),(1225,106115422724249),(1226,136905372786904),(1229,544983387359035417),(1231,14161469587),(1232,56630755123282),(1233,136904701575337),(1237,7584096348),(1240,68725987041360),(1244,14563418204),(1246,53332152991769),(1259,47832514355250),(1260,14026547288),(1266,14831853648),(1270,4362526745),(1274,9187577554025263325362),(1276,5838921742),(1282,9187451429043353919642),(1290,56630687957006),(1291,139104932790485),(1292,16711876725),(1294,8389140539),(1296,1062974868466008232),(1297,106115422855322),(1300,15089733908562725429258),(1301,68915671624569631903293579),(1310,57128644878783260614418486),(1311,1139547609687875765),(1313,124258371461259),(1316,1121521666105114777),(1317,1139543211574255789),(1318,8117553791807177547798),(1319,116004383023126),(1322,284757342196298330348913704994),(1323,136905372663977),(1325,120409074016413),(1326,842273747780214938),(1329,1026919682631073959),(1331,102816284008602),(1335,15089733922307694616582),(1337,68725651284021),(1340,35738087759897),(1341,102816485294234),(1347,103366643802266),(1349,139102986346675),(1350,5838675982),(1357,103366643761299),(1358,6107144206),(1362,98416425255046),(1366,127005875363990),(1367,64684099083895969310842941),(1368,788210208669253766),(1370,1135039063399309484),(1383,1080963975791575094),(1384,1425430),(1385,385046),(1386,3691372569),(1389,5838921775),(1390,131953609867318),(1392,1080966175620202523),(1394,56630687907854),(1404,824256600088977543),(1405,6510313489),(1406,102816283992218),(1408,1035945574924869696),(1411,139103389049005),(1412,139103388950701),(1413,102815948423322),(1414,102816082665626),(1419,6510280721),(1423,124258371461295),(1425,139104597278785),(1427,132506319184045),(1432,76472970648196653763477643),(1439,7896044216647773003834),(1442,127557711364185),(1443,7895909108658951888924),(1449,4362559517),(1450,119311374590104),(1451,1134986279256858705),(1452,702640713217220636),(1456,463924093771718670),(1458,1135033558256771143),(1460,9187577558970112794774),(1461,9150666051479267508390),(1462,55012581810496695578968118),(1463,7121294487350735511648),(1464,842273747645841542),(1467,1121523862846480534),(1468,1135039062660710570),(1474,118209782366361),(1478,124806650757288),(1479,8412557571359201657000),(1483,15089733908563463725062),(1484,123615100178949695544115210),(1486,1135024762164027481),(1495,8412557571358731853959),(1501,138554573078698),(1502,118209782366355),(1504,8523422685585472848022),(1506,8375812721792775446682),(1508,56631426211878),(1510,517946396499173398),(1512,810742502202212376),(1513,100617059377302),(1519,1117024663345430617),(1520,1117010367815032890),(1524,1139544861982597307),(1525,117659959230487),(1526,66526963793945),(1528,98967590600800),(1531,963872585039691799),(1534,1035926881885814886),(1538,9335079425928473149594),(1539,4966629423),(1543,118210050842771),(1545,132505849667754),(1547,1103484725190959131),(1550,968367938397724810),(1552,134702725259445),(1554,12282380335),(1555,136903694819497),(1559,1135039057291722886),(1563,6936818045460759527558),(1564,122408351372412926619615298),(1565,123315045737123898500644930),(1566,124259512213643),(1567,127005875183751),(1568,837770148085809267),(1570,1117024664487215270),(1575,56825306493165181198278796),(1576,6899906538516784431238),(1580,1425434),(1583,85771570872335),(1584,1080981564823371862),(1594,106115020071065),(1600,68723436568605),(1601,53332153016342),(1609,1121523865866567833),(1611,138548129792015),(1612,53332421509149),(1614,3691192337),(1616,222849156487367541195838472207),(1620,981880935765901402),(1621,1085487369044500570),(1626,8043568599404508749840),(1629,83569326612506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e82037cb9d1069 0xe1a011c2e30046 0x19c448410980ce 0x36033800c8373) (w 0x1a005c0670015 0x19c34e400780ce 0x6fe0338500837b 0x1b1a0e4c0671491)) (q (w 0x19c5c741f580ce 0x8d60338bae8467 0x288211cc0671781 0x19c60242a380ce) (w 0x75e03381d685bb 0x2cc20a9c06702a5 0x19c43542e380ce 0xbae033859e85cb))) (q (q (w 0x134a179c0670ba5 0x19c22942f780ce 0xbf603385ea85f7 0x298a17fc0671455) (w 0x19c046430380ce 0x31e03380c6811b 0x45205ec0670179 0x19c649411580ce)) (q (w 0x136033804c860f 0x42a0b3c06702cd 0x19c0a4410b80ce 0x59603381648293) (w 0x3f216cc06705b1 0x19c11040fd80ce 0x19e03381f68443 0x93c1b5825516dd)))) (q (q (q (w 0x2ec4a5843a83ef 0xe3c257847b089e 0x60c0bf80530126 0xc2611a80be8177) (w 0xb041b3430d8376 0xc3e12f86dc8583 0x301a188c259065d 0x2daa18cc36f06da)) (q (w 0x90458381770606 0x5de0d282670496 0x20e4207830f0fb1 0x1f4c1b7836d07fa) (w 0x672120c3190ee2 0x77461e8c51029e 0xc3e58084788497 0x4f6047813d0301))) (q (q (w 0xc6612080e31731 0x5fc0c181391451 0x1bfc0a1813d0632 0x9043df87430f82) (w 0x20453d804c863b 0xca60b08518864b 0x80a197c6050211 0x215c5588b1f03c2)) (q (w 0x2c3453d82f683c3 0xa62154c2150552 0x6940b542998aee 0x203c50e87a882d7) (w 0xb5c5f543318f7e 0x1e8c2ab433381c2 0xcca19cc57703b2 0x7fe0da816103fe))))) (q (q (q (q (w 0x65416087930039 0x90456980950486 0x5e00b86608487 0x23b2015c02b014d) (w 0x64414642198432 0x1d74417416782ce 0x16fc16f875b102a 0xd94314855b159e)) (q (w 0x90418b852106ce 0xa3458084cc851b 0x9441028253078a 0x2f243ab42df8166) (w 0xca219dc1950336 0xf424b800f05be 0x18a216fc49102c2 0x27e4040833d80ce))) (q (q (w 0x245c33f433f8446 0x2de412f809a8687 0xbdc5c680070016 0x2e1228917042a) (w 0xd0c0b0833f0079 0x1244007822305be 0xb7e2ba8108848b 0x28c1058b091775)) (q (w 0x6740f281930192 0x6940898c3d16d6 0x2b844ac86ea867f 0x57c28e43438862) (w 0x10c1a1849917be 0xa8a1a1c2770a2e 0x29c12c864d045a 0x139c37385b7115e)))) (q (q (q (w 0x9dc00786ef15f6 0x1b0c13b42a38686 0xa8e28b80430546 0x6436d832100bd) (w 0x1b6409889810dae 0x10c1518b59081e 0x317a151c2770a2e 0x19ca1a1cc9709f6)) (q (w 0xd1e52b877904a6 0x260407082d502b1 0x4c44ad867104ea 0x103c5ab86d91902) (w 0xa4291434996b2 0x1c7438a81810276 0x62427d84f70e52 0x10c1a485210686))) (q (q (w 0xa612082770a2e 0x13f404483e30149 0x18b426287290d9e 0x124c24b85210052) (w 0x145c02182770a46 0x1b941dd40a58482 0x3d4078808f0da2 0x4c44ad867112b2)) (q (w 0x2241fb41898482 0x1eac36c873f00aa 0x29427c82410312 0x145c02185230a42) (w 0x6e449640a584ee 0x103c1a384b90392 0xa405284050072 0xa61518277001e)))))) (q (q (q (q (q (w 0x22408c867117ed 0xa428b80430d92 0x1b644a286ce8073 0x10c01480390d9a) (w 0x261c3be40398a2e 0x1642b7826b022a 0xc84098805e814b 0x4f41938156822b)) (q (w 0x148c28f840b0313 0x7e405f42778482 0xac06341f98c52 0x31e12087648057) (w 0xa8e040812b0551 0x164a190c9f91302 0x258c10785ab09ba 0x46e08d830d000e))) (q (q (w 0xe2107c25b0f8d 0x31416a430d84b6 0x145c3f540c58196 0x3143cc812b1302) (w 0x18ec2738bc4818b 0x32409a80e5105e 0x179406282290636 0x1400481af032e)) (q (w 0x1afc5e240cb83ca 0x4d411481970196 0x2400281af0192 0x1e62065c1e5018a) (w 0x7c4bd80e105a2 0x20243f5882d17be 0x1a3461c8696803f 0x102c0f986b50d6e)))) (q (q (q (w 0x3944178141080e 0x152c0e1801f0c22 0x17940d28825074a 0x2c406481970a4a) (w 0x79426288150eb6 0x90440485170fd6 0xe6c05d8824803f 0x3dc3ad82cd0386)) (q (w 0x1642072c2410fd6 0x82c26b8179046e 0x6cc07241418cb2 0x1413a8517098a) (w 0x6be00f81fb0f32 0x124425781a51049 0x7940d781930c4e 0x7c0fd879901ee))) (q (q (w 0x1cba0c9c5170fd6 0x56c4ad800f1242 0x3dc4cd82c90e1a 0x20b428b87eb0f32) (w 0x7ec3cc819301ca 0x1314002801f04ea 0x7e06587b10a2e 0xa2451182550699)) (q (w 0x3c0628921061a 0x145c042811e8197 0x253c18640e5801e 0x3c06580e5043e) (w 0x7c0ad82e70e1a 0x9d4164882d0576 0x32e28b87eb01ee 0x39628b89d70fd5))))) (q (q (q (q (w 0x3dc08c825b0dd5 0x56e3f580f715a2 0xc5c2bb82510699 0xa242578523104a) (w 0x1c3400787eb01ee 0x20240ad87c705c2 0x9d406580e50a2e 0x1cbc03e8c4e8327)) (q (w 0xbcc18b882f1902 0x64c3d8821f0a46 0x1f1c170870d0392 0x189424883bd02b6) (w 0xaec06580e50c4e 0x30c13a801f018a 0x3a03ec8090a2e 0xfec29140cb96d2))) (q (q (w 0x60c21280e588f2 0x20243f5870d01d6 0x944023890482b7 0x61c06e419383be) (w 0x1cbc18b84e700f6 0x2f7c08a86c30a3e 0x2f4c065834d105a 0x1f1c3d8815b001e)) (q (w 0x1e6400c8b71050a 0x145c3f5880900fa 0x140048aa5003e 0x174570830480f7) (w 0x7c202ec0190f62 0x1f600f807b0562 0x140048c370105 0x145c54380c50026)))) (q (q (q (w 0xb543cc4083818a 0x38428b87eb01ee 0x376062810715a6 0x60c04483250dd5) (w 0x1fac07b8adb0026 0x2dc418585170f32 0x24002808301ba 0x5040104083818a)) (q (w 0x17405181930406 0x3140ad800f17a6 0x2a940618275003e 0x1ec15880050012) (w 0x26041807d0a2e 0x101c1c783af0a41 0x197c33d8055039e 0x4ec04980e50cba))) (q (q (w 0x904569817f0306 0xb3403dc1ef00bb 0x1d6c05882c900fb 0x1ec413d8809102a) (w 0x1fac07b801f0106 0x3144318798818b 0x2ef2062c00902b6 0x2f32004c0c50012)) (q (w 0x1e6413d80f700fa 0x145c3f588090012 0x1ec440a875b0162 0x622004c01f0106) (w 0x904000401f8482 0x1f6120865c8003 0x1d62062c2410cbd 0x90427e40dd8482))))))) (q (q (q (q (q (q (w 0x41e120889c81cb 0x194a08ac2410d29 0x90432b41418482 0x64e12086c08313) (w 0x29ba0d7c24114a9 0x9045cb41cf8482 0x7c61208c3a83df 0x150a0f9c241064d)) (q (w 0x904650421f8482 0x76120801c8453 0x104a11bc24106ad 0x90413c42758482) (w 0x71612081c484f3 0x27202ac24100a9 0x904045409d8482 0x50e12081428117))) (q (q (w 0x1d7213fc24104fd 0x9040ab42858482 0x2ee12080ba82af 0x90630e82610591) (w 0x332130c2f90085 0x5741a040cd82c2 0x96075802482bb 0x3c407840d057d)) (q (w 0x125c24980e482c3 0xa262908523075e 0x1c4c43c80eb095d 0x13145a9828902c2) (w 0x203c00c87cd1042 0x58617c85170086 0x3ac20682bf15a1 0x148c144c0430e26)))) (q (q (q (w 0xb1215fc2f910f2 0x22f461f8aad01f6 0x476007811d001e 0x5864148b6502c1) (w 0x233c0ce80d904e1 0xb16007885b017e 0x47428b81610fe1 0x1f320b0c2c50f6e)) (q (w 0x1d9c410825b04f2 0x60c64b879f0f6e 0x145c3f8879f01ee 0x1fc43cf80f715a2) (w 0x3c35242d18a2e 0x2a32179c7f10026 0x47a17cc9370546 0x28c204430b84be))) (q (q (w 0x145c19087f0864f 0x145c3cf82d105e6 0x141417c87f085a3 0x58438982bf0f6e) (w 0x203c28b87f105a2 0x584037843082c3 0x2d5a15fc80f0a2e 0x1bc179852304be)) (q (w 0xafc417880f02c2 0x79c612406f8a2e 0x24cc14a41618026 0x79c16a80e1042a) (w 0x172c23b416182c2 0xb9c076861b0592 0xe841ee822a857f 0x2e428f80530036))))) (q (q (q (q (w 0x3b423b88771302 0x34c01d86ac8173 0xee0c38123024e 0x85c102807304e5) (w 0x55c047814080e7 0x81612f820e824f 0x1482107cb8d0041 0x85c491422b880e)) (q (w 0x1df4285816485a3 0x894585416586a6 0x168c0b18310844b 0xb920b1c253042a) (w 0x3140a142f394ba 0x38c39d879305f3 0x4f45698ad501ce 0x24c09c80c48623))) (q (q (w 0x50c18c818302fe 0xd0609e873b0f26 0xbe637286d105f1 0x24c18e813904b6) (w 0x327443b82e102fe 0xc44009834101d2 0x1b821a1c10f027a 0x464067801304b6)) (q (w 0xd0c22f878f15a6 0x96c18e40cf821e 0x24c13e836705f2 0x3a464e88770592) (w 0x4f418883410026 0x96c3de427d821e 0x46400986e106ce 0x33c13e845f15a6)))) (q (q (q (w 0xd9c3de40cf821e 0xc7c1b2427d8032 0x8a628b874b0452 0x8a40ae82130649) (w 0x8740a983ad033a 0x1d2c3fa807d035a 0x46437082570256 0x24c13e82ed05d2)) (q (w 0x1ef40bf8183011e 0x2b4c00981dd0032 0x1f628b8329019e 0x67439282f30f4d) (w 0x1f4058812d026e 0x95c0bf812b03ba 0x2b4c00981190dc2 0x1f628b8329019e))) (q (q (w 0x6b6620848506b5 0x1ffc03e80bf05ae 0x643de827d05e2 0x1f628b8329019e) (w 0x24f446e840701c9 0xbc45f685231312 0x1fd408787ff0d5e 0x124404e880081cb)) (q (w 0x73c072862702ca 0x28c3d380ab02ba 0x6dc0dd82d50506 0x643de874b0fea) (w 0x38428b8329019e 0x148204ec07d01ce 0x2ae20383ff07b2 0x1ef4072c11106cd)))))) (q (q (q (q (q (w 0x32ac37040e78032 0x39c2188b170ff6 0x145c19480cf013a 0x10c4654409d80fa) (w 0x2584370801301ca 0x1ef403e809d12b2 0x145c19480cf0032 0x24c09c814080fb)) (q (w 0x4f418c818302fe 0x1d8c50c85ce813b 0x41c04e81990336 0x12a424883df0286) (w 0x9fa073c4a70946 0x4f40c188450126 0x173c2e6843501ca 0x14dc29881ab0ea6))) (q (q (w 0x1512072c2bb01ce 0x1324408818107f6 0x1b942e6881d014a 0x14c430c8821102a) (w 0x101427385370a66 0x1b4405381d6814b 0x41c04e87670eb6 0x101420580a50286)) (q (w 0x148c58b84e709d2 0x3944c6851f0862 0x6403e83df063a 0x43c28b8329019e) (w 0x27606f829a80fb 0x2a74052c0930859 0x2940c040cf8266 0x2ab405f81ac814b)))) (q (q (q (w 0x37e28b832903be 0x1c1c00e40e5801e 0x4c04a807d0dea 0x396072802f01be) (w 0x1bf41328a5d17a1 0x2940a286f30256 0x1b343868a57019e 0x2bec4d5840b0922)) (q (w 0x1bfc27689b1131a 0x39e37a87070032 0xae389802b0e19 0x2f42086c1f90219) (w 0x4341cf8109008a 0x124437981c5142e 0x10c415c8c9909d2 0xac2db840d1356))) (q (q (w 0x1c1c1ef80e70e26 0xae10186110e06 0xed4247899f053d 0x40c42d887d096a) (w 0x11b4072802b001e 0xae03e85170652 0x48c09280ad0095 0x267c0e6837d08c2)) (q (w 0xb9404b404590b6 0x30c46282af0a52 0x123c1ce837d0766 0xca45c2885b008a) (w 0x244081800f0a2e 0x3c0818aac808b 0x9443404045808a 0x12e273800f128e))))) (q (q (q (q (w 0x81c025830305ad 0x1a040c380608097 0xab41578a8b11a6 0x12c49d82d50506) (w 0x148c28f840f09ce 0x40c04880450922 0x11601585170652 0x1a44053825917a1)) (q (w 0x326427387130de6 0x20dc38685211362 0x1c0c00c86ff0e22 0x11403e85170056) (w 0x103c12f86cc8097 0x1bfc41b870d0096 0xac02287110032 0x25400e402b80fa))) (q (q (w 0x1c1c37a802b0026 0x1f400c80450dfe 0x97c1218012803b 0x1034386826d0dfe) (w 0x292015c40f0d9a 0xcf200fc17f003e 0x2624388893f0ef2 0x7cc0098081020e)) (q (w 0x1c1c0bf89610302 0x139c09e83df0dea 0x13bc379849108aa 0xe8c0a08156808b) (w 0x132c1fe83ff0036 0x1c4c022804b8272 0xac4d885210a46 0x1c0c38386f5027a)))) (q (q (q (w 0x4f4025402b8df6 0x61c224804c808b 0x13dc27c88010e4a 0x12e22a84e7020e) (w 0x23940c38c1d059d 0x1e9c1508725013e 0x50410f80b1025a 0x23c04986e10096)) (q (w 0xac00780810112 0x1244194807d003a 0x312025c5170256 0x3cc077811500b6) (w 0x12c0c180ab07fe 0x1484291804508aa 0x7f419380668097 0x186586887d112a))) (q (q (w 0x96c3de82790f4e 0x100404080890dc2 0x12c4c483a30ffe 0xac007812b008a) (w 0x148428b807d003a 0x204030404b8a46 0x61c4694061801e 0x19c15b87790246)) (q (w 0x3c28b887d112a 0xac06d800f04a2 0x1244290807d003a 0x3f2033c5170a46) (w 0x19c3de8993031a 0x145c03e801d0056 0x1794325880080cf 0x23ec2e8831b0c66)))))))) (q (q (q (q (q (q (q (w 0x10dc03387a704f6 0x145c194846d0dc2 0x148c290845509ce 0x5fc07780e112b2) (w 0x19e35381810102 0x236436c8be90db5 0x8142f281cb0d02 0x16fc16085d10402)) (q (w 0x15240e182c3049a 0xff426382a50382 0x55c4c483a30756 0x1acc36280671362) (w 0x20404780c50282 0x6044ac80f301de 0xac007804b02fe 0x145c194807d003a))) (q (q (w 0x12e291852108aa 0x139c51e8215052d 0x2460c480f880cf 0x10d418288f10ba1) (w 0x19c3c38091016a 0x1e7c0bf81810126 0x1e3c4d8813d008a 0x74015800f0096)) (q (w 0x11b428b832900fa 0x11629084e70a46 0x18542f288950ec5 0x66c39d82c70b9e) (w 0x145c1948199032a 0x20840b187aa8097 0x25b44d8827b0d7a 0xdd43c987f50b9e)))) (q (q (q (w 0xddc0d481a70356 0x14dc29985310a6a 0x148c22a804b008a 0x74015800f0a42) (w 0x11628b832900fa 0x740158057001d 0x103c206851700fa 0x128428f404b808a)) (q (w 0x19e12f800e80af 0x2054397885d019d 0x128408340918eb6 0x25e09e81f304ee) (w 0x31409380570229 0x60c0bf80930272 0x20b440a875b012e 0x4f4203840b081a))) (q (q (w 0x97c12e85b880af 0x74015800f00ae 0x12c022840f00fa 0x305c36740578a2e) (w 0x230405288950db2 0x1b6c34086f1028a 0x1b9436883470ce6 0x3c129825f04ba)) (q (w 0x295c022840f0816 0x740158057096a 0x25e28b832900fa 0xea00fc40b003d) (w 0x27c030818301c2 0x24400f812b02d2 0x25c18b88150eb6 0xac0078057096a))))) (q (q (q (q (w 0x102c206807d003a 0x145c194804b008a 0x3c022840f196a 0x145c03e801d0056) (w 0x1b8c12d87be803b 0x219c007808904f2 0x4fc401874f1976 0x28c097880c803f)) (q (w 0x2ab416a8165100e 0x28740708727101e 0x4fc4228b5300be 0x7c3c880190f7e) (w 0x745f885170fe6 0xa4412f82511012 0x1fcc3d4801f0f22 0x23f400e85170652))) (q (q (w 0x7428b87f30f52 0x1fcc3d4813f18b2 0x203200fc517003a 0x2b54195402b92aa) (w 0x74009800f0e0a 0xbfc18d832c8077 0x774123875106ca 0x37c05f820303a2)) (q (w 0xec00f8329181e 0x145c00e80190f7e 0x7400c87bf0056 0x8943c286e2808b) (w 0x1c14081808d04a2 0xec00f801d008a 0x20344848894808b 0x96c02687bf11d6)))) (q (q (q (w 0x6044ac80810dc6 0x1143c8803b003e 0xac417e404b803a 0xc54189889503fa) (w 0xd94406831b10fa 0x231c4c987bf11d6 0x1e4400f804b0256 0x7e28b801d008a)) (q (w 0x13c12d89ed0f7d 0x1e4400f870501d2 0x7600e803b008a 0x148a00fc4310e19) (w 0x7c402a84790742 0x24c0e7403b89ee 0x12e05c897a808b 0x10c02acc210c4d))) (q (q (w 0x1ea202bc01d007a 0x1863df87910202 0x16dc382801d02d9 0x246290870480fb) (w 0x1f404bc9e50e09 0x13bc49f86f2813f 0x1f438287030122 0x11cc0c9407d813e)) (q (w 0x2cc03e409181e2 0x1f600e870510f2 0x99416d840f012d 0x21c382801d0e02) (w 0x21e403e84250b62 0x146203ec705003a 0x1741664087803a 0x1bd438385d10866)))))) (q (q (q (q (q (w 0x1bf413d81ed0e0a 0x740fe8b44812f 0x5c46138108813f 0x2fac04b8ad10147) (w 0x2f4408686fb010e 0x76c300860300fa 0x1c0424f84910bca 0x189c382801d10f2)) (q (w 0x1f6248801d093e 0x37204bc0d916e1 0x17c0f8813b008a 0x6437f8323028a) (w 0x7438086f50e0e 0xb3409b807a814b 0x2fac13d8981179a 0x1bd438380a50df6))) (q (q (w 0x2fa03dc01d0e02 0x7419c8a57044e 0x1b34132816c814b 0x2f4457d80a78a42) (w 0x2cfc02a862d014a 0x1c0424b807d00f6 0x124400e849f0e0a 0x2b4c10480128157)) (q (w 0x146c379809105f6 0x2f4405584fb03e2 0x1bd43838055014a 0x21c03d8b3f0c5a) (w 0x127c380849700fa 0x29600e87050922 0xda40f784070229 0x27c5e840ab968e)))) (q (q (q (w 0x4c58680ab140a 0x27e4569812b0126 0x29437d8beb1302 0x127c248807b167e) (w 0x125c24986f50e0e 0x18b400e87010e0a 0x1a8411d407b80fa 0x146c08380c70122)) (q (w 0x4dc0a284f703e2 0x1bfc191805f0276 0x1bd438384910032 0x1c0438284970926) (w 0x1ec04384c500fa 0x17e37e801d093e 0x73c0f8822b0229 0x2fac0bf81830126))) (q (q (w 0x1bd438386fd00be 0x1c0438284970926 0x8f202fc01d00fa 0x79c57e84e311aa) (w 0x2440fc8bd08123 0x127c04384910446 0x24602f807b003a 0x2fac3828119014d)) (q (w 0x2d1c27d801d0122 0x12441118bd114b6 0x127c043807b00be 0x1f6382807d003a) (w 0x1f40da800b15a1 0x17c0488beb0446 0x1ec00e849f0922 0x17e0a882e28017))))) (q (q (q (q (w 0x221403dc11b1309 0xd142c5828f00be 0x21c02b874910f2 0x126c01e804303f2) (w 0x124400e849f0016 0x53c0a881b080fb 0x8da048c09715fa 0x14845398407002e)) (q (w 0x643dd87e50e8e 0x5e10e849b007a 0x2544b080e304e9 0xbec104801315a6) (w 0x4400b86d50a36 0x21c03e862d0122 0x1f9402b81f90e92 0x129c01e80430e8e))) (q (q (w 0x7424f84910936 0x1de402640118016 0x287403740178102 0x2b4c009804f002e) (w 0x127c24887a90306 0x2c07580190f7e 0x68200bc01d0fc6 0x15e2c5828f00f6)) (q (w 0x1545f886b100be 0x7424f8087002e 0x12203dc0110922 0x244009818303ba) (w 0x1545f8807b15a6 0x124404380eb002e 0x443f1800b093e 0x62c0fb4017803a)))) (q (q (q (w 0x9e402787270f7e 0x32ec56a81310026 0x3b4401874f0f52 0x4a024c01d0fc6) (w 0x3b40248ad30642 0x1f8c00580170f22 0x2e04f801d0022 0x147a008c4290c4d)) (q (w 0x85419240178142 0x60c00986df0256 0x10c569811902fe 0x8e40214049803a) (w 0x15600e804901c2 0x135c326898f05a9 0x168c10c88ed05ea 0x80c4ae87eb1102))) (q (q (w 0x12407080550fd2 0xbc449e87f1045e 0x1fbc02187e30f76 0x2032024c019003a) (w 0xbc580405580ea 0x3ac23c805512aa 0x2c0248019003a 0x1d43c84049810e)) (q (w 0xf45f58055057e 0x12600e800b0092 0x79c27840558652 0xe3c4de407b85e2) (w 0x6940858c4480fb 0x209c28a801303be 0x3ac024800b095e 0x5a048c01d0fde))))))) (q (q (q (q (q (q (w 0x2abc1b1409785e2 0x1bc4bf8723029a 0x79c02a800b012e 0x1eec17880490086) (w 0x25e048801d0032 0x18741b186330511 0xbc436180170a3e 0x5e005801d005e)) (q (w 0xc3a017c9550121 0x2c00e802f01d6 0x24404b80170032 0x18743198362802f) (w 0x27e178802f8a3e 0x9c009814d0551 0x5c03d86750006 0x24402a80190092))) (q (q (w 0xac3df4017812e 0x90200bc0170032 0x884054402b949e 0x5fc02281f080f7) (w 0x1cec037851f0306 0xf464187870f26 0x1ec3cb4045803a 0x2fac022804900fa)) (q (w 0x5c00e803d00aa 0x1d8c02540458016 0xb9c015404b903a 0xf4005804b0057) (w 0x5c024801d17d6 0x2a1a022c0450097 0x1ee095801305ba 0x1bc49b8515004a)))) (q (q (q (w 0x7401e800b013e 0x9a433f40258f3a 0x99c56840918752 0x2140d280cd0122) (w 0x1f43cb4091803a 0x12401287890122 0xf402a8beb008a 0x4a012c01d002e)) (q (w 0x12c01240458552 0x1e44015880c804b 0x1240058beb004a 0x5e00e8017007a) (w 0x1c04012c00b00e9 0xae00b8705003a 0x1b3427382650181 0x764009808b0a3e))) (q (q (w 0x1c3437a8707155a 0xb5400b800b0862 0x8b41538bd08093 0x135c2028a8b0c9a) (w 0x12410188810a46 0x2fac070833305aa 0x2c218870d0b46 0x21c00b801d0e0a)) (q (w 0x12601580170dfe 0x80c5b880791485 0x8e411a8233051e 0x2fac070833305aa) (w 0x75c386404b803a 0x1014207840d0d9a 0x2c16a816f0a46 0x2fac07080170e0a))))) (q (q (q (q (w 0xae024801d0056 0x148c205828506c9 0x1c1c00582ef0a3e 0x1bc38287110dea) (w 0xac037802f002e 0x1c4400580870e0a 0x1d2015c0170dfe 0x1c1400c802f97d6)) (q (w 0x2c00b801d0e02 0x1ec0bf40178056 0x5c19c804315a6 0xf2015c01d007a) (w 0x7a2024c0430472 0x1dac17a81bd03f2 0x5c5258309017e 0x740438043007a))) (q (q (w 0x2c0158c610406 0x15a015c01d0fc6 0x12402f81bb068a 0x10c01e8017013a) (w 0x2c1c0254049803a 0x38404380490406 0xae00e80430056 0x743f8800b10c1)) (q (w 0xbec52e82fc8093 0x56c391826b029a 0x2c5c218897f0dbe 0x1fc402487e10fc6) (w 0x7401e80430056 0x34401b402b8016 0x29e4334866305da 0xd9c08c838b16a6)))) (q (q (q (w 0x1efc3d480010312 0x10cc21580750e9e 0x60c00d805308ee 0xac075847902fe) (w 0xa8c00940018016 0x20404a80448037 0x40bf81830256 0x6a000c02b01d6)) (q (w 0x3ac49b81830a2a 0xf40b080428037 0x27d2015c001003a 0x54c0c2824902de) (w 0x78c1de8108806f 0x6141088b550c4a 0x7401b8bfd0446 0xaac16f4037802e))) (q (q (w 0x1161e684df017a 0x400b81a5050e 0x2c25780368093 0x1d4403403781d6) (w 0xdc19c804b895e 0x21c00b800b003a 0x6000802b01d6 0x21c00580490095)) (q (w 0x6000802b01d6 0x1efc3c882e100c1 0x5aa01bc0eb00ea 0xda024c01d0aee) (w 0x2c01580010036 0x6e00a80168003 0x1240d280450041 0xccc0358b768057)))))) (q (q (q (q (q (w 0x2c00e84af01c2 0xde2578beb002e 0x5c005899100c5 0x15843508106808b) (w 0x148c1d784f30816 0x2fac01240498a3e 0x9600e8019007a 0x2b4c009825b009d)) (q (w 0x6400e8beb004a 0x2ddc5f540018002 0x1d400b801d01c2 0x2c218870d0ade) (w 0x400e8701002e 0x2f444ec80588027 0x400b800b0672 0x1c04005802f003a))) (q (q (w 0x4c00f8001003a 0x4e00087050016 0x23c0c0805b15c9 0xebc20589a10296) (w 0x12bc28f852301ea 0x4c385801f871e 0x1c0437a87070016 0x960008705003a)) (q (w 0xe3c01b402f8652 0x1c04005801b0e16 0x1c4a00dc001003a 0x1014273870d05b2) (w 0x147c218804903fe 0x5c00584af0a46 0x4380838f0e0e 0x6c2628bd1003a)))) (q (q (q (w 0x12438940178002 0x1c1c0058017008a 0xe3c26280250e0a 0x7438080130e16) (w 0x2dc2000c001005e 0xc6c61f82d30cee 0x10c3dd81df06ca 0x2e000801d007a)) (q (w 0x2f82009c11d0001 0x1d8c3e582790642 0x4c4498499103a 0x4007801d0016) (w 0x86a00bc0130596 0x3c03a852301ee 0x4c16580130002 0x4007800b002e))) (q (q (w 0x1de405982f68017 0x6fc0ba40178102 0x9cc1b28023030e 0xbdc31382b5056e) (w 0x2040bf812b0002 0x944146401b8306 0x265400b85750036 0x1ba00dc9a30306)) (q (w 0x24c00b81cf0076 0x1d0c3e087a11356 0x268c4ca801b0f8e 0x7401e818302fe) (w 0x4458682f6802f 0x4ac04080170037 0x5e4d1817f0306 0x1e6420680711355))))) (q (q (q (q (w 0x11cc07b8793132a 0xf42498497002e 0x5e2628491003a 0x1ea4128801117e1) (w 0x46413c812b0dc6 0x200c3c880f71302 0x146400b87bf0e9e 0x74009803d001e)) (q (w 0x400584911346 0xf540e4801a8023 0x9e41b0814b0f52 0x1e441c483910716) (w 0x14c3df874f1006 0x11e423b812b0102 0x3c0bf818300ea 0x4c01e800b0002))) (q (q (w 0x2b7200bc011003a 0x5c07b8051132a 0x74009803d0016 0x3fc04640118022) (w 0xf4000801d0086 0x7446204013803a 0x26c42b40178e82 0x854125808d020a)) (q (w 0x30f40008031002e 0x1e1c2f486d8802f 0xaa402382a08037 0x9610a8b1f09c6) (w 0x4c00b82030036 0x2f4a00bc203187a 0xc455882eb01f6 0x442d809b0002)))) (q (q (q (w 0x1e4c00f401b987a 0x60c4fc80331126 0x1264025402f8676 0x2bc017817d02be) (w 0x30f412980130036 0x44101801d0a32 0xdc2017c001001e 0x5c1f787b50f4a)) (q (w 0x14641018001001e 0x57c50a4017803a 0x5c13086c3104e 0x74008802f062e) (w 0x3c00d82ca802f 0x7428c82030002 0x2022017c011002e 0xe3c044802f00ca))) (q (q (w 0x5c3f188070dc6 0x7a00bc011003a 0x1ed43d287ab0e7e 0x3dc19a402f8f5e) (w 0xde03380008067 0xbc021403b802e 0x138c3968128808b 0xfbc58f824b011a)) (q (w 0x1143d44047987a 0x80c000800f008e 0x20a022c01d0a32 0x1a415084990862) (w 0xbc10a8b1f09c6 0x14641018001001e 0x5c01d8045007a 0x1e42017c01d0022))))))))) (q (q (q (q (q (q (w 0xbc3d480478642 0x3c00e8045007a 0x5e00b80110002 0x10341c783af035d) (w 0x2f7c413802f9356 0x2435640458932 0xcec02284308013 0x146400484c50093)) (q (w 0x82c2c84009803a 0x3ec5e9800d0462 0x216c00487510062 0x3c1018519187a) (w 0x7a004c01d0002 0x1240228825102a 0x98400482cb0676 0x1314008803b002e))) (q (q (w 0xcba004c01d0a32 0x1d0418386270af2 0x36000818f0392 0xbd4162830b0049) (w 0x6a00bc2030002 0x17a4374401b84be 0x5645b0401f8f2e 0x1b9402e403b8dae)) (q (w 0x3dc0198119038e 0x4dc19d801f0076 0xce006801f815e 0x1f1440882790f2d) (w 0x9e43c840458676 0x1efc3a788030093 0x3400d825f0066 0x2c9c2f88013002e)))) (q (q (q (w 0x40078c3d0012 0x44101801d0a32 0xa2c58481f4801b 0x401883010522) (w 0x125c03640138406 0xe3c4d5840d0926 0x1ebc3d582bd110e 0x9e43cc40178f62)) (q (w 0xcec01787c7102a 0x740088043008a 0x4c02184c5002e 0x146461e8009001a) (w 0x3c0088203003a 0x1243d440178002 0x5c3df874f1006 0x3c61e80090026))) (q (q (w 0x80c00e85190002 0x7d2009c011001a 0x7245338a170146 0xfa427184d7147e) (w 0x8541f78b1f023e 0x1464004800d0026 0x80c000800f003a 0x3612e80098022)) (q (w 0xe6a008c30d0011 0x954003c0070606 0x7463a824f1242 0x16bc0f040138002) (w 0x2a6c09584e302a2 0x9545c6833714f6 0x21408f8215049e 0x3404380130022))))) (q (q (q (q (w 0x1a006c009003a 0x340074007803a 0x96c00f400d8002 0x93c12a8bf10e82) (w 0xf4043801118ea 0x3400e80090032 0x92008c001001e 0x3c101801904da)) (q (w 0x3400880870002 0x44042811f0012 0x740048001001e 0x192a004c00d0406) (w 0x241408191006a 0x67c12f8112801b 0x30f426f81e504c6 0x3c00481a502ce))) (q (q (w 0xa4008c0870002 0x2400a8001010e 0x69412880068027 0x4014800f0012) (w 0x2e340034017810e 0x412b800e800f 0x401480170033 0x1fa009c013010e)) (q (w 0x135419f81790be2 0x441408c3d09c2 0x3c00481a502ce 0x406b81bb010e) (w 0x4600480150026 0x138c26b80d50c1d 0x9bc32c8b090b22 0x694010820b016e)))) (q (q (q (w 0x40078009003a 0x440098087000e 0x21c00480110056 0x69412c8c44800f) (w 0x400781d50012 0x1c0ea8299000e 0x1e000800f0012 0x6440cb84d51645)) (q (w 0x46043800902de 0x7d410784df0191 0x944009c009171a 0xa40018011002b) (w 0x21c000800f0012 0x10449f80128023 0x21c00480110a0e 0x5e08c86ee8023))) (q (q (w 0x126400b401b8d86 0x201a00fca4d002f 0x7c010c74f0176 0x1e400c80390a0e) (w 0x2f4c2f980e101f6 0x400780090022 0x740218087098a 0x8c1b24011800e)) (q (w 0x8e00480110006 0x7402180170095 0x45c0708021000e 0x1c00e8043098a) (w 0x100200bc0870012 0x148c361847302be 0x94c19883170036 0x400780170026)))))) (q (q (q (q (q (w 0x21c008801d0086 0x51c1e88072802f 0x4007803110b6 0x5c12f8015010e) (w 0x21c000800f0046 0xcc455a801e802b 0x30bc03c801905a2 0x17cc12c80e101f6)) (q (w 0x4400a81b517a6 0x10c0438001001e 0x3dc0aa4011803a 0xc6c1b28120802b) (w 0x1e432180d302f2 0x400a801f09c6 0x4400e80430012 0x9a00bc0870072))) (q (q (w 0x1934126831b06ca 0x137c11f85870b1a 0x5c00f800503a6 0x10c000800f002a) (w 0x24fc0098011003a 0x2401c85070082 0x5408c4005810e 0x21c00480050dc6)) (q (w 0x16008801d0086 0x68c0f2817b032d 0x6ec0c8800d00ee 0x21c000800f0012) (w 0x660598086802f 0x6400981eb002d 0x26e401f4017810e 0xabc2c4824d005a)))) (q (q (q (w 0x6e414e81970566 0x340c884e709aa 0x5c04c80190026 0x1401b8001001e) (w 0x21c00380090022 0x240c88b22801b 0x5e04380190026 0x1ea4393850f0f21)) (q (w 0x10c0018017001a 0xe0088009003a 0x4c00185070081 0xe00c80870012) (w 0x400782570009 0x2ec41340038006 0x126403a40058ec6 0x10c2628009000a))) (q (q (w 0x2400a8087003a 0x44003801d0086 0x22644384005810e 0x1bc00287bf0f52) (w 0xe04380110006 0x46437486d10175 0x10c04384c50012 0x1602002c007003a)) (q (w 0x72410b86251826 0x88c01881850972 0x21c0078009036e 0x95c009400d8002) (w 0x21c007800d04a2 0x6cc61e40118002 0x7ec129819d0196 0x2f4c16a82d70026))))) (q (q (q (q (w 0x3c42d80870012 0x38400240178002 0x1c0068011002e 0x91402540058006) (w 0x5400380030002 0x21c00e8043000a 0x5405d40038012 0x14001874f100e)) (q (w 0x10c04384c50012 0xa52001c007003a 0x68c0cf820d09c2 0x3ec14940058012) (w 0x79c1388af9000a 0x21c000800f0012 0x13404c8b6c800b 0x5dc0a48994800f))) (q (q (w 0x40078009003a 0xc0058005010e 0x29ec27081968017 0x21c00481731212) (w 0x36000800f042a 0x3400385090269 0x40078009042a 0x7401e87970076)) (q (w 0x1e0058003000a 0x1c0008321001d 0x740018005007a 0xf4000800f008e) (w 0xe00e8003000a 0x21c000830d001d 0x95400940058006 0x3c63a824f000f)))) (w 0x1400180870002 0x21c0068006800b 0x40078003049e 0xa)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h88 h92 h95 h97 h103 h112 h117 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082559 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3003⟩,⟨Z300,Z1260,Z2200,Z3560⟩,⟨Z547,Z1464,Z2362,Z3929⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1739 98),Z2696,Z4031⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4151,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),(R (R Z2059 u103 103) u112 112),Z3111⟩,⟨Z353,Z1288,Z2235,Z3697⟩,⟨Z613,Z1503,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R Z2778 u53 53),Z4050⟩⟩,⟨⟨Z177,(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),Z2102,Z3221⟩,⟨(R u65 Z437 65),Z1349,(R Z2274 u112 112),Z3847⟩,⟨Z638,Z1533,Z2594,Z3986⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2897,Z4071⟩⟩,⟨⟨(R u65 Z225 65),(R u88 Z1222 88),(R u98 Z2152 98),Z3328⟩,⟨Z512,Z1400,(R u111 Z2315 111),Z3908⟩,⟨Z698,(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),Z2655,Z4012⟩,⟨Z962,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4137 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R u39 Z2014 39),Z3013⟩,⟨(R u39 (R u15 Z309 15) 39),Z1267,(R u111 Z2207 111),Z3613⟩,⟨(R Z559 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2374,Z3933⟩,⟨Z815,Z1746,(R u117 Z2733 117),Z4035⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),Z2065,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R (R (R Z379 u16 16) u24 24) u136 136),(R u18 Z1303 18),Z2242,Z3726⟩,⟨(R Z617 u92 92),Z1510,(R Z2513 u53 53),Z3953⟩,⟨(R u18 Z896 18),(R u34 Z1812 34),(R u117 Z2787 117),(R Z4056 u112 112)⟩⟩,⟨⟨(R Z188 u66 66),(R u88 Z1158 88),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2283,Z3866⟩,⟨Z652,Z1538,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3996⟩,⟨Z934,(R u39 Z1867 39),Z2912,Z4076⟩⟩,⟨⟨(R u65 Z232 65),(R u88 Z1226 88),(R u98 Z2160 98),Z3417⟩,⟨(R u15 Z518 15),Z1406,Z2330,Z3912⟩,⟨Z703,(R u88 Z1646 88),Z2670,Z4016⟩,⟨Z966,(R u98 Z1937 98),Z2968,Z4118⟩⟩⟩,⟨⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u117 Z1059 117),(R u39 Z2021 39),Z3071⟩,⟨(R u15 Z317 15),Z1274,Z2223,Z3637⟩,⟨Z575,(R (R Z1495 u95 95) u125 125),(R Z2378 u112 112),Z3938⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1764 39),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2077,Z3195⟩,⟨Z406,(R u82 Z1323 82),Z2257,Z3773⟩,⟨(R u15 Z621 15),Z1515,(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2794,Z4061⟩⟩,⟨⟨(R u1 Z199 1),(R u88 Z1211 88),(R u34 Z2122 34),(R Z3229 u128 128)⟩,⟨(R Z484 u2 2),(R (R Z1388 u92 92) u95 95),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3898⟩,⟨Z664,Z1542,(R (R Z2641 u119 119) u123 123),(R Z4000 u112 112)⟩,⟨Z948,(R u117 Z1898 117),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4083⟩⟩,⟨⟨(R u65 Z239 65),(R u88 Z1231 88),Z2174,Z3491⟩,⟨(R u15 Z525 15),Z1413,Z2339,Z3917⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),Z2679,Z4020⟩,⟨(R u18 Z973 18),(R u98 Z1948 98),Z2990,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4147,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u117 Z1069 117),Z2029,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z332,Z1283,Z2229,Z3651⟩,⟨Z596,(R (R Z1499 u95 95) u125 125),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2753,Z4046⟩⟩,⟨⟨(R Z165 u2 2),Z1129,Z2088,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z423 1),(R Z1337 u92 92),Z2269,Z3811⟩,⟨(R u15 Z631 15),Z1528,(R u98 (R u82 Z2577 82) 98),Z3982⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4065⟩⟩,⟨⟨(R u1 Z211 1),(R u88 Z1215 88),(R u34 Z2134 34),Z3321⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),(R u111 Z2306 111),Z3902⟩,⟨(R Z668 u79 79),Z1548,(R (R Z2646 u119 119) u123 123),Z4006⟩,⟨Z952,(R u34 Z1910 34),Z2948,Z4095⟩⟩,⟨⟨Z276,Z1247,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3503⟩,⟨Z536,Z1447,Z2344,Z3922⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),Z2690,Z4026⟩,⟨(R u82 Z1000 82),(R u39 Z1962 39),Z2995,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4133 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3004⟩,⟨(R u15 Z305 15),Z1262,(R u111 Z2201 111),Z3581⟩,⟨Z548,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2363,Z3930⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1740 98),Z2697,Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),(R (R Z2061 u103 103) u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R (R Z374 u16 16) u24 24) u136 136),(R u18 Z1293 18),Z2236,Z3703⟩,⟨(R Z614 u92 92),Z1504,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3950⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1801 34),(R u117 Z2781 117),Z4051⟩⟩,⟨⟨Z184,(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),Z2106,Z3222⟩,⟨(R u65 Z440 65),Z1355,(R Z2275 u112 112),Z3848⟩,⟨Z643,Z1534,Z2598,Z3987⟩,⟨Z917,Z1850,(R u88 Z2898 88),Z4072⟩⟩,⟨⟨(R u65 Z226 65),(R u88 Z1223 88),(R u98 Z2154 98),Z3352⟩,⟨(R u15 Z513 15),Z1401,(R u111 Z2317 111),(R Z3909 u112 112)⟩,⟨Z700,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2656,Z4013⟩,⟨Z963,(R u34 Z1923 34),(R (R Z2964 u123 123) u125 125),(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4138 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1053 117),(R u39 Z2016 39),Z3015⟩,⟨(R u39 Z310 39),Z1268,(R u111 Z2209 111),Z3632⟩,⟨(R Z560 u79 79),Z1478,Z2375,Z3934⟩,⟨Z817,(R u39 Z1751 39),(R u117 Z2736 117),Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),Z2067,(R (R Z3123 u92 92) u128 128)⟩,⟨Z380,(R u18 Z1306 18),Z2247,Z3745⟩,⟨Z618,Z1512,(R u117 Z2525 117),Z3954⟩,⟨(R u18 Z898 18),(R u34 Z1813 34),(R u117 Z2788 117),Z4057⟩⟩,⟨⟨(R Z190 u66 66),(R u88 Z1161 88),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2285,Z3868⟩,⟨Z653,Z1539,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3997⟩,⟨Z935,(R Z1877 u53 53),Z2922,Z4077⟩⟩,⟨⟨(R u65 Z233 65),(R u88 Z1227 88),(R u98 Z2163 98),Z3424⟩,⟨(R u15 Z519 15),Z1407,Z2331,Z3914⟩,⟨Z704,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2671,Z4017⟩,⟨Z967,(R u98 Z1938 98),Z2969,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4142,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,Z2025,Z3085⟩,⟨(R u39 (R u15 Z318 15) 39),Z1277,Z2224,Z3639⟩,⟨(R (R Z587 u16 16) u140 140),(R (R Z1496 u95 95) u125 125),(R Z2379 u112 112),Z3939⟩,⟨(R (R Z828 u79 79) u112 112),Z1770,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4042⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,(R u82 Z1119 82),Z2080,Z3196⟩,⟨(R u1 Z417 1),(R u82 Z1331 82),Z2258,Z3774⟩,⟨(R u15 Z622 15),Z1516,(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2799,Z4062⟩⟩,⟨⟨(R u1 Z205 1),(R u88 Z1212 88),(R u34 Z2125 34),Z3317⟩,⟨Z486,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3899⟩,⟨(R Z665 u79 79),Z1545,(R (R Z2642 u119 119) u123 123),Z4001⟩,⟨Z949,(R (R Z1900 u97 97) u103 103),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4085 u112 112)⟩⟩,⟨⟨Z244,(R u88 Z1234 88),Z2179,Z3493⟩,⟨(R u15 Z529 15),Z1414,Z2341,Z3918⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),Z2680,Z4023⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),Z2991,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4148,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,Z2031,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R (R Z348 u79 79) u103 103),Z1285,Z2230,Z3661⟩,⟨Z598,Z1500,Z2446,Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1794 u97 97) u103 103),Z2767,Z4047⟩⟩,⟨⟨Z172,Z1141,Z2089,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z424 1),Z1341,(R Z2270 u112 112),Z3813⟩,⟨(R u15 Z632 15),Z1529,(R u98 (R u82 Z2583 82) 98),Z3983⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R (R (R (R Z2881 u24 24) u55 55) u64 64) u184 184),Z4068⟩⟩,⟨⟨(R u1 Z212 1),(R u88 Z1216 88),(R u98 Z2145 98),Z3323⟩,⟨Z501,Z1395,Z2307,Z3903⟩,⟨(R Z670 u79 79),Z1551,Z2647,Z4009⟩,⟨Z953,(R u34 Z1911 34),Z2958,Z4097⟩⟩,⟨⟨Z287,Z1248,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3505⟩,⟨Z541,Z1452,Z2345,Z3923⟩,⟨Z723,(R u98 Z1735 98),Z2691,Z4027⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u39 Z1965 39),Z2997,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4134 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z2011,Z3007⟩,⟨(R u39 Z307 39),Z1264,(R u111 Z2203 111),Z3585⟩,⟨Z554,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2364,(R Z3931 u112 112)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1742 98),Z2699,Z4033⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 (R u82 Z1103 82) 88),(R (R Z2062 u103 103) u112 112),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R (R (R Z377 u16 16) u24 24) u136 136),(R u18 Z1297 18),Z2240,Z3704⟩,⟨(R Z615 u92 92),Z1507,Z2488,Z3951⟩,⟨(R u18 Z891 18),(R u34 Z1802 34),(R u117 Z2782 117),Z4054⟩⟩,⟨⟨Z185,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2109,Z3223⟩,⟨(R u65 Z443 65),(R (R Z1362 u31 31) u155 155),Z2276,Z3849⟩,⟨Z650,Z1535,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3988⟩,⟨Z922,Z1852,(R u88 Z2901 88),Z4073⟩⟩,⟨⟨(R u65 Z227 65),(R u88 Z1224 88),(R u98 Z2157 98),Z3357⟩,⟨Z515,Z1403,(R Z2327 u125 125),Z3910⟩,⟨Z701,(R (R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64) u160 160),Z2664,Z4014⟩,⟨Z964,(R u98 Z1932 98),Z2965,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4139 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u39 Z2019 39),Z3016⟩,⟨(R u15 Z314 15),Z1271,(R u111 Z2214 111),Z3633⟩,⟨(R Z564 u79 79),Z1479,(R Z2376 u112 112),Z3936⟩,⟨Z820,(R u39 Z1752 39),(R u117 Z2745 117),Z4039⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 (R u82 Z1113 82) 88),Z2070,Z3177⟩,⟨(R u88 Z396 88),(R u82 Z1319 82),Z2252,Z3756⟩,⟨(R u15 Z619 15),Z1513,(R Z2538 u97 97),Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1814 34),(R u117 Z2789 117),Z4058⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1181 u95 95) u119 119),Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3895⟩,⟨Z654,Z1540,Z2624,Z3998⟩,⟨Z938,(R u117 Z1886 117),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4078⟩⟩,⟨⟨(R u65 Z237 65),(R u88 Z1228 88),Z2170,Z3445⟩,⟨Z522,Z1411,Z2332,Z3915⟩,⟨Z710,(R u34 (R u1 Z1663 1) 34),Z2673,Z4018⟩,⟨Z970,(R u98 Z1942 98),Z2972,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u117 Z1064 117),Z2026,Z3087⟩,⟨(R u39 (R u15 Z320 15) 39),Z1280,Z2226,Z3641⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z1497 u95 95) u125 125),(R Z2381 u112 112),Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R (R u117 Z2751 117) u125 125),Z4043⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R u82 Z1120 82),Z2083,Z3197⟩,⟨(R u1 Z420 1),(R u82 Z1332 82),Z2259,Z3794⟩,⟨Z628,Z1525,(R u34 (R u18 Z2560 18) 34),Z3960⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2805,Z4063⟩⟩,⟨⟨(R u1 Z206 1),(R u88 Z1213 88),(R u34 Z2128 34),Z3318⟩,⟨Z491,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u111 Z2303 111),Z3900⟩,⟨(R Z666 u79 79),Z1546,(R Z2643 u119 119),Z4002⟩,⟨Z950,Z1905,Z2946,Z4088⟩⟩,⟨⟨Z247,Z1235,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3495⟩,⟨(R u15 Z530 15),Z1418,Z2342,Z3920⟩,⟨Z720,(R u34 Z1721 34),Z2681,Z4024⟩,⟨(R u18 Z985 18),Z1955,Z2992,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2053,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R (R Z350 u79 79) u103 103),Z1286,Z2231,Z3665⟩,⟨Z604,Z1501,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1795 u97 97) u103 103),Z2768,Z4048⟩⟩,⟨⟨Z175,(R (R (R Z1150 u24 24) u31 31) u151 151),Z2093,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z426 1),Z1343,(R Z2271 u112 112),Z3816⟩,⟨(R u15 Z633 15),Z1530,(R u98 (R u82 Z2586 82) 98),Z3984⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R (R (R (R Z2883 u24 24) u55 55) u64 64) u184 184),Z4069⟩⟩,⟨⟨(R u1 Z213 1),(R u88 Z1217 88),(R u98 Z2148 98),Z3325⟩,⟨(R Z509 u66 66),Z1398,Z2311,Z3904⟩,⟨Z671,Z1552,Z2652,Z4010⟩,⟨Z960,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4099⟩⟩,⟨⟨Z288,Z1251,(R u111 Z2197 111),Z3524⟩,⟨Z542,Z1453,Z2354,Z3924⟩,⟨(R u15 Z735 15),(R u98 Z1736 98),Z2692,Z4028⟩,⟨(R u88 (R u82 Z1009 82) 88),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2998,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4135 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1048 u53 53),(R u39 Z2013 39),Z3010⟩,⟨(R u15 Z308 15),Z1265,Z2205,Z3602⟩,⟨Z558,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2365,Z3932⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2732 117),Z4034⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),Z2064,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R (R (R Z378 u16 16) u24 24) u136 136),(R u18 Z1299 18),Z2241,Z3706⟩,⟨(R Z616 u92 92),Z1509,(R Z2511 u53 53),(R Z3952 u112 112)⟩,⟨(R u18 Z893 18),(R u34 Z1810 34),(R u117 Z2783 117),Z4055⟩⟩,⟨⟨Z186,(R u88 Z1156 88),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2281,Z3854⟩,⟨Z651,Z1536,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3995⟩,⟨Z926,(R u39 Z1854 39),(R (R Z2906 u119 119) u128 128),Z4075⟩⟩,⟨⟨(R u65 Z231 65),(R u88 Z1225 88),(R u98 Z2158 98),Z3359⟩,⟨(R u15 Z517 15),Z1404,Z2329,Z3911⟩,⟨Z702,(R (R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64) u160 160),Z2665,Z4015⟩,⟨Z965,(R u98 Z1936 98),Z2966,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4140 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u117 Z1058 117),(R u39 Z2020 39),Z3017⟩,⟨(R u39 (R u15 Z315 15) 39),Z1273,(R Z2220 u123 123),Z3635⟩,⟨Z565,Z1490,(R Z2377 u112 112),Z3937⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z1763 39),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2076,Z3194⟩,⟨Z401,(R u82 Z1322 82),Z2253,Z3765⟩,⟨(R u15 Z620 15),Z1514,Z2541,Z3957⟩,⟨(R u82 Z901 82),(R Z1824 u164 164),Z2793,Z4059⟩⟩,⟨⟨Z194,(R u88 Z1210 88),(R u34 Z2119 34),(R Z3228 u125 125)⟩,⟨(R u65 Z452 65),Z1381,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3896⟩,⟨Z663,Z1541,Z2630,(R Z3999 u112 112)⟩,⟨Z940,(R u117 Z1888 117),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4081⟩⟩,⟨⟨(R u65 Z238 65),(R u88 Z1229 88),Z2172,Z3488⟩,⟨(R u15 Z524 15),Z1412,Z2333,Z3916⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),Z2678,Z4019⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z2989,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u117 Z1065 117),Z2028,Z3091⟩,⟨Z329,Z1282,Z2228,Z3644⟩,⟨Z592,(R Z1498 u125 125),(R u127 (R u111 Z2420 111) 127),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4044⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1121 82),Z2086,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),Z2265,Z3799⟩,⟨(R u15 Z630 15),Z1527,(R u34 (R u18 Z2561 18) 34),Z3981⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2859,Z4064⟩⟩,⟨⟨(R u1 Z207 1),(R u88 Z1214 88),(R u34 Z2131 34),Z3319⟩,⟨Z497,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u111 Z2304 111),Z3901⟩,⟨(R Z667 u79 79),Z1547,(R (R Z2645 u119 119) u123 123),Z4005⟩,⟨Z951,(R u34 Z1906 34),Z2947,Z4091⟩⟩,⟨⟨Z275,Z1236,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3496⟩,⟨(R u15 Z531 15),Z1420,Z2343,Z3921⟩,⟨Z721,(R u34 Z1724 34),Z2682,(R Z4025 u112 112)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u39 Z1959 39),Z2994,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1081 18),Z2056,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R (R Z351 u79 79) u103 103),Z1287,Z2233,Z3670⟩,⟨(R Z612 u92 92),Z1502,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3946⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R Z2776 u53 53),Z4049⟩⟩,⟨⟨Z176,(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),Z2096,Z3220⟩,⟨(R u65 Z434 65),Z1344,(R Z2272 u112 112),Z3823⟩,⟨(R u15 Z634 15),Z1532,(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R (R (R (R Z2884 u24 24) u55 55) u64 64) u184 184),(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R u88 Z1218 88),(R u98 Z2151 98),Z3327⟩,⟨(R Z510 u66 66),Z1399,(R u111 Z2313 111),Z3907⟩,⟨Z681,Z1606,Z2654,Z4011⟩,⟨Z961,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4101⟩⟩,⟨⟨(R Z296 u66 66),Z1256,Z2198,Z3559⟩,⟨Z546,Z1455,Z2361,Z3925⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1737 98),Z2693,Z4030⟩,⟨(R u82 Z1012 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3001,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
