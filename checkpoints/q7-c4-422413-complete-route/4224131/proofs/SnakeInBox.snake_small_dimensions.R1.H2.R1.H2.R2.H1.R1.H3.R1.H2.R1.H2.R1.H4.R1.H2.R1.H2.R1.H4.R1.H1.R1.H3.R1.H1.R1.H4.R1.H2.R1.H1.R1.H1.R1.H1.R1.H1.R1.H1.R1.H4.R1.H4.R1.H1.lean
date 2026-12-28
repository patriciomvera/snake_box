import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2569561 : Store4 := (node (node (node (node (node (lf 90119) (lf 1414163272302936090) (lf 139104933028083) (lf 90119)) (node (lf 7674638256168252850316) (lf 14564270217) (lf 3260709) (lf 7674638256168252850316)) (node (lf 51131384569877) (lf 1540279456911376406) (lf 3482023) (lf 51131384569877)) (node (lf 1062952877965000844) (lf 56631493189671) (lf 138550679928886) (lf 1062952877965000844))) (node (node (lf 13355835527) (lf 35738221977629) (lf 68727329366077) (lf 13355835527)) (node (lf 14161240211) (lf 14832738507) (lf 3391803) (lf 14161240211)) (node (lf 106113677893777) (lf 8120901657) (lf 3383707) (lf 106113677893777)) (node (lf 35737416622097) (lf 66527500754985) (lf 1753174) (lf 35737416622097))) (node (node (lf 11476787339) (lf 1441222253865304112) (lf 1056893) (lf 11476787339)) (node (lf 5838921751) (lf 5436448785) (lf 3457359) (lf 5838921751)) (node (lf 127005875364007) (lf 122060556353738) (lf 85772107743256) (lf 127005875364007)) (node (lf 133603213598867) (lf 1071986469458690250) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 122891) (lf 118210990497927) (lf 3547567) (lf 122891)) (node (lf 10268876937) (lf 16309182611) (lf 3424615) (lf 10268876937)) (node (lf 15772016811) (lf 16980353181) (lf 128653330300956) (lf 15772016811)) (node (lf 12282290327) (lf 1990771) (lf 12282290327) (lf 12282290327)))) (node (node (node (lf 1204363) (lf 103916399583387) (lf 136355885498580) (lf 1204363)) (node (lf 1812111379) (lf 1486246156249423882) (lf 3309867) (lf 1812111379)) (node (lf 6936696433977169445004) (lf 999917878962176150) (lf 3252619) (lf 6936696433977169445004)) (node (lf 1360113478899417126) (lf 131407277777123) (lf 128655343566906) (lf 1360113478899417126))) (node (node (lf 9740205152083657170950) (lf 12953559227) (lf 139104664527069) (lf 9740205152083657170950)) (node (lf 117108525703317) (lf 15906611405) (lf 3375425) (lf 117108525703317)) (node (lf 105563922071696) (lf 119311441666201) (lf 3506559) (lf 105563922071696)) (node (lf 11879702673) (lf 15638249672) (lf 128658296356966) (lf 11879702673))) (node (node (lf 13624500363) (lf 106115489988768) (lf 1056833) (lf 13624500363)) (node (lf 118207768879239) (lf 63227757764691) (lf 3342675) (lf 118207768879239)) (node (lf 126455515504774) (lf 122059885199514) (lf 117657945423896) (lf 126455515504774)) (node (lf 133053390676114) (lf 1071985919098699946) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 385039) (lf 1646665) (lf 3424537) (lf 385039)) (node (lf 3959660571) (lf 7852433491) (lf 3309929) (lf 3959660571)) (node (lf 129205167055019) (lf 1827031) (lf 138548935098396) (lf 129205167055019)) (node (lf 16711606425) (lf 1666395090623021106) (lf 16711606425) (lf 16711606425)))) (node (node (node (lf 1543626759) (lf 103366643761306) (lf 1693423836756607080) (lf 1543626759)) (node (lf 3422773267) (lf 128656552321162) (lf 3178801) (lf 3422773267)) (node (lf 8117414155484147122316) (lf 5973401685) (lf 3539321) (lf 8117414155484147122316)) (node (lf 97318524510375) (lf 131407143297191) (lf 138550948364346) (lf 97318524510375))) (node (node (lf 1138699) (lf 16980091067) (lf 139104597409980) (lf 1138699)) (node (lf 1677910023) (lf 183623811153990) (lf 3547567) (lf 1677910023)) (node (lf 56628540153895) (lf 1117012018828214424) (lf 102264245534736) (lf 56628540153895)) (node (lf 32439284441139) (lf 1630362445917274154) (lf 138553901154406) (lf 32439284441139))) (node (node (lf 10537279629) (lf 1745101) (lf 3227907) (lf 10537279629)) (node (lf 819738705199775878) (lf 1522279351851835410) (lf 3244381) (lf 819738705199775878)) (node (lf 3288670217) (lf 8389369933) (lf 133051108442136) (lf 3288670217)) (node (lf 1499191) (lf 139104127639757) (lf 1499191) (lf 1499191))) (node (node (lf 95667109314694) (lf 7047159881) (lf 3359007) (lf 95667109314694)) (node (lf 10537361555) (lf 16443416787) (lf 3457387) (lf 10537361555)) (node (lf 1548459) (lf 1859683) (lf 102266795671606) (lf 1548459)) (node (lf 16644571288) (lf 134156727763122) (lf 16644571288) (lf 16644571288)))) (node (node (node (lf 11208302727) (lf 35738222026781) (lf 16712114393) (lf 11208302727)) (node (lf 10403111059) (lf 6241787981) (lf 3424567) (lf 10403111059)) (node (lf 19193348110) (lf 8120901717) (lf 3391869) (lf 19193348110)) (node (lf 1071953480082833550) (lf 1071984270166769830) (lf 136352327729216) (lf 1071953480082833550))) (node (node (lf 2885902347) (lf 139101174472861) (lf 3129472) (lf 2885902347)) (node (lf 3691175955) (lf 1712209) (lf 3342661) (lf 3691175955)) (node (lf 56628540137479) (lf 14832787611) (lf 1179664) (lf 56628540137479)) (node (lf 63225878470707) (lf 131407546245291) (lf 2031736) (lf 63225878470707))) (node (node (lf 1171471) (lf 6912925767) (lf 3350935) (lf 1171471)) (node (lf 1261056275853262856) (lf 14295916691) (lf 3490145) (lf 1261056275853262856)) (node (lf 58827026554891) (lf 16980353237) (lf 102265050841116) (lf 58827026554891)) (node (lf 170427993604118) (lf 16040943847) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 88520417992845) (lf 14564335817) (lf 3490079) (lf 88520417992845)) (node (lf 12550627475) (lf 1761367) (lf 3244397) (lf 12550627475)) (node (lf 1450125) (lf 15705358563) (lf 128655075131446) (lf 1450125)) (node (lf 33539064422427) (lf 66528306159701) (lf 33539064422427) (lf 33539064422427))))) (node (node (node (node (lf 141838208024582) (lf 1414162721943142426) (lf 139104664576213) (lf 141838208024582)) (node (lf 7674638256168252850312) (lf 1663051) (lf 3309861) (lf 7674638256168252850312)) (node (lf 121506840682651) (lf 1540278906820018198) (lf 3391859) (lf 121506840682651)) (node (lf 1433647) (lf 1612345848116297798) (lf 105565599039546) (lf 1433647))) (node (node (lf 11208417415) (lf 68723839311925) (lf 68727329235005) (lf 11208417415)) (node (lf 14161436819) (lf 15906480331) (lf 3522875) (lf 14161436819)) (node (lf 106113677861009) (lf 136903762043093) (lf 3408255) (lf 106113677861009)) (node (lf 1369121227842846736) (lf 1621353597059530792) (lf 133055269191766) (lf 1369121227842846736))) (node (node (lf 13624270987) (lf 175930450911280) (lf 8658067521) (lf 13624270987)) (node (lf 100615582834835) (lf 5436416017) (lf 3490127) (lf 100615582834835)) (node (lf 127005338427527) (lf 122060556353690) (lf 100065759117336) (lf 127005338427527)) (node (lf 102266796662930) (lf 1071986469458690218) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 3154239499) (lf 127008023044231) (lf 3383707) (lf 3154239499)) (node (lf 1269787) (lf 1089988771796639890) (lf 3457383) (lf 1269787)) (node (lf 12550758539) (lf 139103053717661) (lf 1277980) (lf 12550758539)) (node (lf 100617260679318) (lf 1666395641519816786) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 9799024774) (lf 102816351084699) (lf 138554908754132) (lf 9799024774)) (node (lf 1812127763) (lf 15772262603) (lf 3359023) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 999917878962077846) (lf 3375481) (lf 8117288054694580748428)) (node (lf 1360113478899417102) (lf 128108608643271) (lf 1523770) (lf 1360113478899417102))) (node (node (lf 84122371432583) (lf 106115557187741) (lf 139104664395965) (lf 84122371432583)) (node (lf 116558434312338) (lf 14832738445) (lf 3440961) (lf 116558434312338)) (node (lf 19596214312) (lf 136903762043033) (lf 3539327) (lf 19596214312)) (node (lf 106114751783057) (lf 16644907208) (lf 1884262) (lf 106114751783057))) (node (node (lf 86321394720907) (lf 178126521466952) (lf 3162371) (lf 86321394720907)) (node (lf 118209782161559) (lf 63227623530515) (lf 3359063) (lf 118209782161559)) (node (lf 126456052375686) (lf 1810525) (lf 126454038577176) (lf 126456052375686)) (node (lf 4094074931) (lf 1941613) (lf 4094074931) (lf 4094074931))) (node (node (lf 96216999387275) (lf 5436416071) (lf 3522841) (lf 96216999387275)) (node (lf 3959644179) (lf 7852499029) (lf 3342697) (lf 3959644179)) (node (lf 129204361715851) (lf 193522637176920) (lf 100067235512366) (lf 129204361715851)) (node (lf 16711688345) (lf 134706483585203) (lf 16711688345) (lf 16711688345)))) (node (node (node (lf 4764852231) (lf 102816283967642) (lf 1693423836756607064) (lf 4764852231)) (node (lf 5570256915) (lf 5436448843) (lf 3211569) (lf 5570256915)) (node (lf 8117414157133615890572) (lf 5973401673) (lf 3187075) (lf 8117414157133615890572)) (node (lf 792729753094504590) (lf 1071984270166999238) (lf 117660629778496) (lf 792729753094504590))) (node (node (lf 1812062219) (lf 139100906021021) (lf 139104597278908) (lf 1812062219)) (node (lf 3691192343) (lf 183623811153934) (lf 3178821) (lf 3691192343)) (node (lf 30239724199943) (lf 14967087315) (lf 105562780467216) (lf 30239724199943)) (node (lf 63225610018867) (lf 13355929156955920744490) (lf 1917034) (lf 63225610018867))) (node (node (lf 112710479126669) (lf 14228750536) (lf 3260675) (lf 112710479126669)) (node (lf 963853893275631750) (lf 14430150867) (lf 3318163) (lf 963853893275631750)) (node (lf 7046832169) (lf 6241755165) (lf 136349643374616) (lf 7046832169)) (node (lf 30239992635415) (lf 16980484331) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 1187857) (lf 14027399367) (lf 3408159) (lf 1187857)) (node (lf 102814874558603) (lf 14832836821) (lf 3539307) (lf 102814874558603)) (node (lf 1400973) (lf 63229100089443) (lf 105565330604086) (lf 1400973)) (node (lf 1531963) (lf 133605831098546) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355786375) (lf 68723839311931) (lf 16712016089) (lf 13355786375)) (node (lf 12013723795) (lf 7315529805) (lf 3473719) (lf 12013723795)) (node (lf 19193315342) (lf 5973385241) (lf 3416479) (lf 19193315342)) (node (lf 1071952929991475342) (lf 1071983720075411622) (lf 138551351017536) (lf 1071952929991475342))) (node (node (lf 5033385995) (lf 16980091037) (lf 1958111) (lf 5033385995)) (node (lf 5838659603) (lf 663629) (lf 3211591) (lf 5838659603)) (node (lf 10847144907794660253702) (lf 14967005387) (lf 133050571571216) (lf 10847144907794660253702)) (node (lf 102816619585683) (lf 130307900334283) (lf 2064508) (lf 102816619585683))) (node (node (lf 1140973575) (lf 5839052807) (lf 3449251) (lf 1140973575)) (node (lf 10268893333) (lf 16309215443) (lf 3514795) (lf 10268893333)) (node (lf 58827831861259) (lf 14832803997) (lf 105563585773596) (lf 58827831861259)) (node (lf 1396146124410372118) (lf 16040943791) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 6493974569610265067656) (lf 15638077641) (lf 3522847) (lf 6493974569610265067656)) (node (lf 12550627467) (lf 48934106488855) (lf 3309933) (lf 12550627467)) (node (lf 1941681) (lf 16242229475) (lf 1490998) (lf 1941681)) (node (lf 32439015923739) (lf 66528306159669) (lf 32439015923739) (lf 32439015923739))))) (node (node (node (node (lf 1138823) (lf 103916399648939) (lf 139104933028053) (lf 1138823)) (node (lf 7674638256168252833928) (lf 7181279307) (lf 3326245) (lf 7674638256168252833928)) (node (lf 121506840682637) (lf 119311441748119) (lf 3424627) (lf 121506840682637)) (node (lf 26941189349391) (lf 1612345848116297766) (lf 117660227125306) (lf 26941189349391))) (node (node (lf 13355901063) (lf 68723839311901) (lf 14020102025498824900700) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 13758980237) (lf 3277117) (lf 7748434236364146507923)) (node (lf 88521156264080) (lf 119311441764505) (lf 3441023) (lf 88521156264080)) (node (lf 1369129474381381648) (lf 1621361843598065704) (lf 136353804124246) (lf 1369129474381381648))) (node (node (lf 11476885643) (lf 12953559217) (lf 1056889) (lf 11476885643)) (node (lf 118207768879251) (lf 14027423944) (lf 3162451) (lf 118207768879251)) (node (lf 127005875298439) (lf 122060556288154) (lf 102264782405656) (lf 127005875298439)) (node (lf 133053390700723) (lf 1071986469458493610) (lf 133053390700723) (lf 133053390700723))) (node (node (lf 122887) (lf 117661167575174) (lf 3211529) (lf 122887)) (node (lf 1946378259) (lf 5973385299) (lf 3178857) (lf 1946378259)) (node (lf 15772115115) (lf 139103053652125) (lf 133051376877596) (lf 15772115115)) (node (lf 12953510041) (lf 1666395641519816754) (lf 12953510041) (lf 12953510041)))) (node (node (node (lf 1105927) (lf 103366643826858) (lf 138555110105300) (lf 1105927)) (node (lf 3422740499) (lf 13758980235) (lf 3457327) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 999917328870719638) (lf 3424633) (lf 8117414157133615939732)) (node (lf 1360113478899384334) (lf 131407143526599) (lf 133053390143546) (lf 1360113478899384334))) (node (node (lf 110511187435657) (lf 139101174472891) (lf 139104127525053) (lf 110511187435657)) (node (lf 1237015) (lf 5436432399) (lf 3506497) (lf 1237015)) (node (lf 1368103) (lf 136903762026649) (lf 85771570872336) (lf 1368103)) (node (lf 12953460881) (lf 1925227) (lf 133056342933606) (lf 12953460881))) (node (node (lf 9731940491) (lf 1679561) (lf 3187075) (lf 9731940491)) (node (lf 118209782145171) (lf 63227757748243) (lf 3424599) (lf 118209782145171)) (node (lf 3288670247) (lf 8389369941) (lf 128653061865496) (lf 3288670247)) (node (lf 4094074901) (lf 200118431989836) (lf 4094074901) (lf 4094074901))) (node (node (lf 96216999387271) (lf 7047028807) (lf 3244315) (lf 96216999387271)) (node (lf 3959644171) (lf 14564368595) (lf 3359083) (lf 3959644171)) (node (lf 129205167022219) (lf 193522637176912) (lf 102266258800686) (lf 129205167022219)) (node (lf 16644571318) (lf 134156727894226) (lf 16644571318) (lf 16644571318)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 1693423836756508760) (lf 2617434119)) (node (lf 12013707411) (lf 6241755211) (lf 3359031) (lf 12013707411)) (node (lf 1812127759) (lf 8120901719) (lf 3219847) (lf 1812127759)) (node (lf 1071953480082866342) (lf 1071984270166999206) (lf 126456722931776) (lf 1071953480082866342))) (node (node (lf 2885804043) (lf 12953559197) (lf 139104060407996) (lf 2885804043)) (node (lf 5838675991) (lf 183623811121166) (lf 3227973) (lf 5838675991)) (node (lf 56628540203047) (lf 14967087259) (lf 117657408552976) (lf 56628540203047)) (node (lf 63225475784723) (lf 1630361895557480490) (lf 133056611369066) (lf 63225475784723))) (node (node (lf 13758505101) (lf 1630279) (lf 3293443) (lf 13758505101)) (node (lf 1253401) (lf 133605092925651) (lf 3375457) (lf 1253401)) (node (lf 1400875) (lf 8389369885) (lf 138548666662936) (lf 1400875)) (node (lf 170427993702438) (lf 15906726093) (lf 170427993702438) (lf 170427993702438))) (node (node (lf 10035389073414974177288) (lf 14564270279) (lf 3440927) (lf 10035389073414974177288)) (node (lf 10537361547) (lf 16443449557) (lf 3178861) (lf 10537361547)) (node (lf 1941675) (lf 194620672491619) (lf 117659958689846) (lf 1941675)) (node (lf 33539064487979) (lf 2007157) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 10134610055) (lf 33539064504349) (lf 136905574121688) (lf 10134610055)) (node (lf 14161207443) (lf 6241755149) (lf 3506487) (lf 14161207443)) (node (lf 88521223381137) (lf 8120901705) (lf 3539325) (lf 88521223381137)) (node (lf 1450033) (lf 1908841) (lf 126458199326806) (lf 1450033))) (node (node (lf 10403029131) (lf 1581121) (lf 1949918) (lf 10403029131)) (node (lf 3691175943) (lf 663625) (lf 3342667) (lf 3691175943)) (node (lf 10847144912192706764806) (lf 14967005339) (lf 136349106503696) (lf 10847144912192706764806)) (node (lf 133603213631667) (lf 131407411962059) (lf 138555109113976) (lf 133603213631667))) (node (node (lf 3154255887) (lf 12027736550504451858438) (lf 3482023) (lf 3154255887)) (node (lf 10805780631) (lf 14430134419) (lf 3539297) (lf 10805780631)) (node (lf 1342130966965346314) (lf 16980353229) (lf 117658213859356) (lf 1342130966965346314)) (node (lf 12282388647) (lf 16040911023) (lf 12282388647) (lf 12282388647))) (node (node (lf 7674566190327676371080) (lf 14027399305) (lf 3178789) (lf 7674566190327676371080)) (node (lf 837755303000948874) (lf 1540279456911474758) (lf 3342701) (lf 837755303000948874)) (node (lf 1548429) (lf 16242262243) (lf 133053121708086) (lf 1548429)) (node (lf 1414163272303001642) (lf 68727329415221) (lf 1414163272303001642) (lf 1414163272303001642))))) (node (node (node (node (lf 1204359) (lf 103916399648923) (lf 138555110105330) (lf 1204359)) (node (lf 1204243) (lf 7181262859) (lf 3162407) (lf 1204243)) (node (lf 121508719763613) (lf 999917878962176198) (lf 3342709) (lf 121508719763613)) (node (lf 26941189316623) (lf 1612345298024710182) (lf 126456320278586) (lf 26941189316623))) (node (node (lf 13356032135) (lf 11658900734477227950108) (lf 14020102025498824769596) (lf 13356032135)) (node (lf 86321931657363) (lf 14832771277) (lf 3350935) (lf 86321931657363)) (node (lf 105563922071704) (lf 136903762043081) (lf 3473791) (lf 105563922071704)) (node (lf 12953460911) (lf 136904835915977) (lf 138552827412566) (lf 12953460911))) (node (node (lf 13624369291) (lf 12953460897) (lf 8658034753) (lf 13624369291)) (node (lf 100615582834823) (lf 1728595) (lf 3277139) (lf 100615582834823)) (node (lf 100067236438150) (lf 120960373571738) (lf 105563317338136) (lf 100067236438150)) (node (lf 133053122240658) (lf 1062978719843958954) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 3154239495) (lf 126457260597382) (lf 3522833) (lf 3154239495)) (node (lf 1946378251) (lf 6241820755) (lf 3211625) (lf 1946378251)) (node (lf 102816082649227) (lf 1135028616360984732) (lf 136349911810076) (lf 102816082649227)) (node (lf 16711688375) (lf 1666395641519685682) (lf 16711688375) (lf 16711688375)))) (node (node (node (lf 1006706695) (lf 103366643826842) (lf 2039929) (lf 1006706695)) (node (lf 5570224147) (lf 15772246155) (lf 3522863) (lf 5570224147)) (node (lf 8117414157133615939724) (lf 1777753) (lf 3449251) (lf 8117414157133615939724)) (node (lf 1360112928808026126) (lf 131407143526567) (lf 136351925076026) (lf 1360112928808026126))) (node (node (lf 109961364447366) (lf 12685107357) (lf 139104597410012) (lf 109961364447366)) (node (lf 1677910035) (lf 5436399631) (lf 3522881) (lf 1677910035)) (node (lf 30239724216359) (lf 136903761928345) (lf 100065222246416) (lf 30239724216359)) (node (lf 1466419) (lf 1630362445917470762) (lf 136354877866086) (lf 1466419))) (node (node (lf 10537246859) (lf 1745097) (lf 3195139) (lf 10537246859)) (node (lf 118209782145159) (lf 1522263958689046546) (lf 3490135) (lf 118209782145159)) (node (lf 7046766631) (lf 6241820701) (lf 1245208) (lf 7046766631)) (node (lf 7852236853) (lf 200119438647372) (lf 7852236853) (lf 7852236853))) (node (node (lf 79174434898054) (lf 7047094345) (lf 3293467) (lf 79174434898054)) (node (lf 10404224881745549475850) (lf 14832804051) (lf 3391851) (lf 10404224881745549475850)) (node (lf 1450155) (lf 193522637144144) (lf 1425454) (lf 1450155)) (node (lf 16644489368) (lf 134156727894194) (lf 16644489368) (lf 16644489368)))) (node (node (node (lf 9597689991) (lf 35738222026805) (lf 16712114409) (lf 9597689991)) (node (lf 14161191059) (lf 7315497035) (lf 3408183) (lf 14161191059)) (node (lf 19193348118) (lf 5973401625) (lf 3375485) (lf 19193348118)) (node (lf 1071953480082866318) (lf 1044962122311188646) (lf 1572928) (lf 1071953480082866318))) (node (node (lf 5033287691) (lf 16980123837) (lf 1139544861982818492) (lf 5033287691)) (node (lf 47832447000599) (lf 183623408467982) (lf 3293509) (lf 47832447000599)) (node (lf 56628003266567) (lf 14832787659) (lf 126453501706256) (lf 56628003266567)) (node (lf 32439284424723) (lf 131407546245323) (lf 1982578) (lf 32439284424723))) (node (node (lf 918820095555379338) (lf 5839069255) (lf 3326211) (lf 918820095555379338)) (node (lf 1261056275853262868) (lf 16309199059) (lf 3440993) (lf 1261056275853262868)) (node (lf 58827831894059) (lf 12839492372788570325020) (lf 100066027552796) (lf 58827831894059)) (node (lf 170427993702422) (lf 16980484301) (lf 170427993702422) (lf 170427993702422))) (node (node (lf 10035389090457605750796) (lf 15638012103) (lf 3473695) (lf 10035389090457605750796)) (node (lf 12550643867) (lf 16443482325) (lf 3195245) (lf 12550643867)) (node (lf 1548465) (lf 133606435250403) (lf 126456051843126) (lf 1548465)) (node (lf 33539064487963) (lf 68727597867123) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 11208351879) (lf 68723570860085) (lf 2072701) (lf 11208351879)) (node (lf 12013756563) (lf 14027432139) (lf 3522871) (lf 12013756563)) (node (lf 106113677893785) (lf 5973286937) (lf 3359103) (lf 106113677893785)) (node (lf 35737416622121) (lf 66527500755017) (lf 128657222615126) (lf 35737416622121))) (node (node (lf 10403045515) (lf 175930450911292) (lf 8658067577) (lf 10403045515)) (node (lf 5838659591) (lf 663569) (lf 3359055) (lf 5838659591)) (node (lf 100617059360903) (lf 14966939803) (lf 138548129792016) (lf 100617059360903)) (node (lf 133602945163411) (lf 129207851638955) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 139279) (lf 127008023060679) (lf 3514795) (lf 139279)) (node (lf 10805780629) (lf 133605092909203) (lf 3342691) (lf 10805780629)) (node (lf 12550791339) (lf 14832738461) (lf 126454307012636) (lf 12550791339)) (node (lf 12282388631) (lf 131407344877742) (lf 12282388631) (lf 12282388631))) (node (node (lf 7674638247921714299016) (lf 15638143177) (lf 3195173) (lf 7674638247921714299016)) (node (lf 1286173) (lf 1540279456911474710) (lf 3285391) (lf 1286173)) (node (lf 1941693) (lf 1892455) (lf 136351656640566) (lf 1941693)) (node (lf 1414163272303001626) (lf 13724936103172250435636) (lf 1414163272303001626) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c22dfc2db060d 0x148425445c18a42 0x1716190854e8b87 0x118425745c78b72) (w 0x12b22e4c243095f 0x172e23c824308be 0x12ac2e6c50f0a19 0xca619482528b9f)) (q (w 0x135a2e8c5210915 0x1352286c50d0a1e 0x175608d85d38b82 0x175e231851f0871) (w 0x13542ecc5210a3d 0x17761b785db8872 0xe1c271c45d09c5 0x17662ec850a8bbf))) (q (q (w 0x11ea2f0c50d0825 0x55410845e388c2 0x122c08c818b01c6 0x832231c46308e2) (w 0x14a421c4471837a 0x10e4230852a8917 0x140423b447b88f6 0x8642b145e5891a)) (q (w 0x17a6064830a8bcf 0x17722f5c1570315 0x12a412145ed862a 0x17c60e0800a8bdf) (w 0x17ce0cb80430789 0x46a2f2c5e50231 0x5d421845f58166 0x5041ca45f782e2)))) (q (q (q (w 0x17ee20083f08bf3 0x130226cc4db09b1 0x136c26145fd8a02 0x116e22d84988987) (w 0x126607880f50015 0x12e2250c51b0941 0x17fe242824b08b2 0x922292c5250871)) (q (w 0x180611b843502f6 0x1232192c3250651 0x148424a432988ba 0x76422f849c88bb) (w 0x143c266449588f2 0xc04301c475099b 0x132e29084ca8c0b 0x149a303c45b08e9))) (q (q (w 0x123621c848d0a02 0x922247c461091d 0x78a304c237034e 0xd74129460b8282) (w 0x183e26584d48c1b 0x11e2308c51b0a31 0x12cc125445f88be 0x4ac22c84848c27)) (q (w 0x1216116820e88b3 0xfba30ac5d109a9 0x148425f46178802 0x186615a84bf89aa) (w 0x11da30dc4010839 0x11142cc461d8bfa 0x181408d461f8892 0x5041ee83988c43))))) (q (q (q (q (w 0x86c10c85688c47 0x9042e1851e8c4b 0x172c08d45c38872 0x189e1af810a8b97) (w 0x18a62c380e90abd 0x11e4294c4db0a51 0x18ae23d811a88f3 0xf12316c4450b71)) (q (w 0x13b2317c17102fe 0x143c28244ed8a42 0x18c616982528a0b 0x8fa319c50b0829) (w 0x144c22546358952 0x4ac001847d0c6f 0x104a31dc1590c73 0xc84209463d87f2))) (q (q (w 0x140e28d85028c7f 0xa320c157031d 0x128a225c44d0896 0x4d41c3444d88c2) (w 0xfd410a843288c3 0x18361ac860c8947 0xbd420446438682 0x191e19c82108c8b)) (q (w 0x19261a583f50865 0x13c2325c0f90685 0x5dc0cb44f18a02 0x146c277464d82e2) (w 0x10d2327c49709df 0x144c262465185ee 0x194e1168432898b 0x15bc32ac1a10a71)))) (q (q (q (w 0x196616d83488caf 0xc32270c50f09c1 0x94a32dc023004e 0xa04129465d85e6) (w 0x11c148428185ea 0x19860d781e28cbf 0x78a331c3a90839 0x18dc25946658292)) (q (w 0xde2259c24b0006 0x103231bc3dd07b6 0x8d4084442b8856 0x6f40f1404f809e) (w 0x19a60de82128ccf 0x4aa335c2290421 0x11242cd45ff8bfe 0xb6c184466d8882))) (q (q (w 0xd7414583448cdf 0x17a619285e88ce3 0x19ce18682750611 0x19d62b5805d0a5d) (w 0xd2c08b85d306d5 0xd0a33bc34101c6 0x104a33cc3490542 0xfdc2ecc4390bb2)) (q (w 0x19f62ed836a8cf7 0x197e1a1865f0681 0x19fe0eb86070235 0x8fa340c17f085d) (w 0x1022341c443044a 0x7ec1f4468587d6 0x183c1b74687876a 0x174c1b7460f8602)))))) (q (q (q (q (q (w 0x1a2602f82bf0232 0xba345c0e9022d 0x1a360428081002e 0x11e621c84790231) (w 0xf441e0468f80d2 0x1a4614783c88783 0x45a303c60703ad 0x19a2302c0c10c0a)) (q (w 0xaf41b7469382da 0x1a5e1a5867c8d2b 0xc0421c8529099d 0x1a6629184388a53) (w 0x148a34dc3550cf9 0x146621c85190a36 0x12e4125451b884a 0x133e26d84ce8973))) (q (q (w 0x80c26dc44d0a55 0x99c18345238872 0x137425786828d3b 0x127e258849e8d3f) (w 0x1a8621c81d70a56 0x9618380250611 0x30408b469d8d3a 0x1a0634084328d47)) (q (w 0x10ba25ac4b50495 0x13541b646a58802 0x147e21c851f0a42 0xfb2125c4b70495) (w 0x53c1d244b7881a 0xdb20a7c383070e 0x17c1c1c2b3097e 0x14862938438897f)))) (q (q (q (w 0x130428084770231 0x140617983408983 0x10e2293c0fb0691 0x3040eb44db89b6) (w 0x1aa61de83408d4f 0x7fa34fc69f06d5 0x26c00544db89b6 0x1ab602f81188d57)) (q (w 0x10aa32cc3690cb1 0x11241b7442b85ee 0x18fe222863e8d5f 0xa2f7c4470bdd) (w 0x115c001445588aa 0x113e227800288af 0xa228c4510005 0x11f4095400388a6))) (q (q (w 0x11f623f812a88a7 0x4aa23fc4810255 0x14ac21c412b8906 0x11a628784688873) (w 0x11aa233c4b108cd 0x144c243446b8962 0x120e28a84f68903 0x11f2227c515089d)) (q (w 0x1424228447d8a2a 0x121e28484b488a3 0x11fa001c4ff0005 0x134c237447f89fe) (w 0x1156269845488df 0x115a125c4d30495 0xbc43424457894e 0x12c60ef81c2894f))))) (q (q (q (q (w 0xe7e1cf83a10bfd 0x276003809d0cc9 0x84c25ac171041d 0x12a227bc0a109a7) (w 0xbc41f944ff8bae 0x130415b450987de 0x2fc05d84568a1f 0x95c25945138236)) (q (w 0x8d4124425b84b6 0x14ae20683f08a2b 0x1322342c4ff0485 0x8b421a46b188ae) (w 0x38c16383428d67 0x12d433446b585fe 0x98c18644b5837a 0x122c22f81168d6f))) (q (q (w 0x1aee27f823e8d73 0x2a35ec0ad0615 0x92c27446bf803e 0xf3412584fa8d83) (w 0x11f427383a289f7 0x1b1611482488d87 0x10ba363c4050d01 0x28c04e46c9880a)) (q (w 0x1b2e010830c813b 0x94a12ec4bb04b9 0x13f225dc36306ca 0x97c1c946cd88b2) (w 0x100c16a83ec8d9f 0xa6414a82b08da3 0xdc00884568da7 0xb4236ac2b50562)))) (q (q (q (w 0x1b5e17e8301011e 0xd5e24384d106ad 0xad415880370511 0x1b66152807c89a3) (w 0xf0a35bc0cf0d6d 0xda421e46db82e2 0x1b7e03084568dbb 0xe52370c3d90879)) (q (w 0x842371c39b04ee 0x98c18546e5845a 0x1ba60e382128dcf 0x13da375c2610615) (w 0x59410844f78146 0xb1c1f346ed8452 0xa0c1a246ef835e 0x1bce14883448de3))) (q (q (w 0x128e2ec84a3047d 0x94a37ac35506d9 0x51a1adc35f06b6 0x9e1ca8393004e) (w 0xc2a1c9c1c903c5 0xc0a37bc25f064e 0x94a37cc2cd0176 0x1b3a37dc3270646)) (q (w 0x33c37346cf874e 0xcbc19682528dcf 0xcbe0788342865b 0xe5c01181e1028d) (w 0x8e421a40238616 0x8e12f80228dfb 0x10d21e0c28b0781 0xf1a37fc3d30462))))))) (q (q (q (q (q (q (w 0x19c41e884350412 0x27c0e342098516 0x19c610683d18422 0x8261e0843b0411) (w 0xf8a380c3d906f5 0xdcc1f1c5250a0a 0x1c160dd81e28e07 0x1c1e1e9823b0869)) (q (w 0x1c260de81650419 0xd02385c0b3022d 0x1a92151c2a90546 0xa8c37d470d86ba) (w 0x1bec38682db06d2 0x1c36111823e8547 0x1ea387c22308b1 0x11f4249471180a2))) (q (q (w 0x101433141a38346 0xf4c2184405849e 0x124e363825288fb 0x198e30686c904a5) (w 0x1b1e08c80e70a25 0x109a364c35b0689 0x14341b5471387ee 0xe8409883848a1b)) (q (w 0x1c5607181188743 0x197238bc0c10235 0x6b412447198542 0xb7c06683088e37) (w 0x1c7e0e082128e3b 0xcba390c31506dd 0x2cc33f432f85c2 0x80622682008e47)))) (q (q (q (w 0x10c2392c49f03b1 0xbd4205472782f6 0x1a7e1aa869e8e53 0x1cae07580ed08ad) (w 0x8fa396c19f08a5 0x67c095472f842e 0x1cce07b82108e63 0xbb617a82ed07d9)) (q (w 0x66a39ac06d0331 0x18820cdc19902de 0x6b428a4621816a 0x1ce60e0820e8e6f) (w 0x83239dc4490915 0xd0a39ec211013e 0x123c0c5473f8c1a 0x94c17983428e83))) (q (q (w 0x1d160e183f28e87 0xc34184827504cd 0x1d2616d83f28e8f 0x1ba23a2c2db0e89) (w 0x19e43a1474b82ce 0x1d3624781888e87 0xc2a3a7c1b903a9 0xe6a13fc27f04ee)) (q (w 0x1d0a3a8c01f0042 0x1d0e186830904be 0x1cfa3a9c231041d 0x7f216bc25305ae) (w 0x19820d8c1b1043e 0xdcc1f241fd825a 0xcdc10283c6843f 0x191a19bc42f0862))))) (q (q (q (q (w 0x10ec1a2442d885a 0xcec21e43c98792 0x81c1e443b7876e 0x10ca1e4c42d0866) (w 0xee4102843d0666 0x70c19b83b70792 0x10041f783ed0146 0xcde12c82b4840b)) (q (w 0x158a1dbc0690c55 0xdaa1dcc58b01d2 0x30433f43c986aa 0x10be16d83ec885b) (w 0x191e2d58259056d 0x65c0c983dd0295 0x1d561eb865e8cc3 0x1afa3abc43b0cbd))) (q (q (w 0x1afe0cb8195007e 0x57c3acc2110e7a 0x1afe07c86be8eb7 0x10d421882f70811) (w 0x4fc06381e28ebb 0xfbc284840c818f 0x143628684128a13 0x19c23afc6e304c9)) (q (w 0x194420447618462 0x1d8e0ba84348ca3 0x8423b2c5f705ee 0x101a3b3c15f0c9a) (w 0x18dc1f744078ca2 0x159c190854087df 0x1da616f87468ca3 0x1dae1a486790521)))) (q (q (q (w 0xe623b6c13f03c5 0x71c107439987b2 0x14fc1fb853a8edf 0x1dc620084308a77) (w 0x64a3b9c3730aed 0xf6c3ad477580da 0x1dde0bf817b0eb7 0x1de614780f50689)) (q (w 0x1cca342c4490d09 0x112435d477b8466 0x3f23bfc2150efb 0xae428f4781808e) (w 0x1e1607b83428f07 0x1d0a3c3c157075d 0x11142de474386d2 0x177c29047898882))) (q (q (w 0x9ec1d545df86e6 0xc5418b855284f7 0x1e3619085488f17 0x1e3e1f580a30391) (w 0x1e2e3c5878d0b49 0x9de18382770d39 0x10f2020c0410329 0xda4185478d87b6)) (q (w 0x17ce0b585f28f23 0x10f2020c0410331 0xd2c1a1479387ba 0x1e5e2fe85208f2b) (w 0x16fa3ccc0690231 0x10fc38945bf86d2 0x1db6067876c8e27 0x17ca386c43f0e19)))))) (q (q (q (q (q (w 0x112411f45f387b6 0x1d5e1ed87568f37 0x82233dc43f0cf5 0x243a5420986ba) (w 0x1e7610c85c28e97 0x15b2365c01d0d95 0x4fc1c9456d8d1e 0x1400380fc8f3f)) (q (w 0x1e861b9838481fb 0x14b23d1c2bf0a7d 0x5d40ca47a5857e 0xe5437183aa8f4f) (w 0xeae3af839a872b 0x1ba3afc2f10611 0x760cc8041003a 0x83a3d4c1dd0419))) (q (q (w 0x6f428447ab8132 0x1ebe0ba820c8f5b 0x64a3d8c0570301 0xfdc2db47a98f52) (w 0x11fc25247b38b76 0xa46128829088ff 0x92252c22b0e65 0x39422b473385b6)) (q (w 0x2c422b47b581ce 0x1ee626783028f6f 0x8423ddc0fb0425 0x1c041e347bd845e) (w 0xda418643c7878a 0x129c19c84328e03 0xc3413a865c894f 0x9d4198465d8612)))) (q (q (q (w 0x10cc19c83ec8f7f 0x1f0e0bd875c8f83 0x1c4a3cac2c70f29 0x75a21fc43f0a32) (w 0xbc401245198372 0x1962178c7290816 0x1a62024c0450092 0x1cf2205c3e70a06)) (q (w 0x193c0ea465982be 0x6e41b981350f0e 0x1c4e116820c8c9f 0xe9414b82e90d81) (w 0xfa41f2826d02a6 0x6241c28387076a 0xca41b981570c9e 0x140c24d84f109c6))) (q (q (w 0x4d40dc81d5092e 0x30405985488313 0x152622285dc8937 0x126c2a180b50ae9) (w 0x150e30a818a8937 0xec22bac1350e9d 0x10e21d8c3cb0506 0x19741a146158e9a)) (q (w 0x193e1b482db0cf2 0x9ce13982790b7d 0xada13cc0690ba9 0x1ca612c86c180d2) (w 0x1c2a39ec0c103b1 0x1a408d474d81d2 0x195632a85968f8b 0x6523e3c1ab0491))))) (q (q (q (q (w 0x11c23e4c20d03ba 0x92a3e5c22902c6 0xd3425c424b869a 0xc7434a47cd86a2) (w 0x92e1a8824a863b 0x99209dc0150275 0x996371839b0ea2 0x1f3234ac4f1075d)) (q (w 0xd542ae475188ae 0x1f46076844a8f9f 0x110e10d84430d75 0x10e23e9c0e90ab9) (w 0xafc28f42018402 0x14523eac55d06aa 0x147a3ebc1a7023e 0x2f422547d986aa))) (q (q (w 0x1e76224879c8fb7 0x1c2a3eec01f0295 0x1aea3efc4a90b82 0x7dc35047e1842a) (w 0x1f9622485c28fc7 0x1a121ffc2e907fd 0x3a40ff47e7833a 0x1fa6200843283ff)) (q (w 0x1ab23f5c7d703dd 0xdc43c347ed88f6 0xe1c13683a48f0f 0x4bc31c4385870a) (w 0x6dc29141338266 0x4540ed41b781d6 0x3b409983a5831e 0x123c0d881b70a46)))) (q (q (q (w 0x4ce21c844d093e 0x1f6a0d8c0eb0fa1 0xffc1f441b78172 0xa5c1e743ff87ca) (w 0x20a226c3b5075e 0x8dc23e47d18246 0xe641be839688fb 0x5bc0bd83c4872f)) (q (w 0x1fbe061800a8fb7 0x17be22485d70bdd 0xed2366c6cd079d 0xe123f8c69909de) (w 0x15a21c2c45909d6 0x1c5a3f9c56507ee 0xafc1b747f580be 0x1fde12184ad09b2))) (q (q (w 0xdaa2eac5d506dd 0x1354209823f0846 0x11d42e085cd0952 0x1fe60af81948847) (w 0x1fe40ee822f041d 0x199c2db47f981ee 0x64424c82128ff7 0xfdc3fd81dd027e)) (q (w 0x90c25585cd0826 0x1fda0c8c7f9033a 0x19b40c8856f0342 0x64618a85bb0252) (w 0x57c24cc0f70f79 0x1ef40b981108957 0x4a407b87bd845e 0x1fe615f836c8fef)))))))) (q (q (q (q (q (q (q (w 0x1a6a3fbc0df0fed 0x166c2cc855b062a 0x114423680ee8ff7 0x11b6034871688a3) (w 0x18623fec1750421 0x186612b831d057a 0x134c0de867b0ac9 0xdc1d945658d3e)) (q (w 0x158422a837102aa 0x4ac0de850908e2 0x10840a987f30e12 0x1c3420a8413042a) (w 0x13b42e6823f0486 0x137426a84d7095e 0x18415e87508257 0x2ec095836b06de))) (q (q (w 0x38c08b8119017e 0x1a7c21181ed0aca 0x19b43fd83150cda 0x13fc341412b8b76) (w 0xece2de856703db 0x474210c12b0b32 0x1ef2211c66d0fee 0x14ba06fc0f701be)) (q (w 0x117c39d44ed857e 0x61c0cc856e89ff 0x61e0ce8059025a 0x30435c862b074a) (w 0x159621c849f091e 0x1d060d087410871 0x1d460af856f0cea 0x181e06086070d45)))) (q (q (q (w 0x1ae2113c47f044d 0x8943be447f8182 0x19b423f85570f7b 0x16023f9c0df01c6) (w 0x19b43f980e308fe 0x1a43b3856e88ff 0x19422847f380b2 0x15942b747f780c2)) (q (w 0x854108876702aa 0x1174254823f0486 0x30421681d700b2 0x7b42ab4565835e) (w 0x19b4269856503db 0x10b206fc47f01be 0x15960d7842d8fe6 0x1a433f47f389a6))) (q (q (w 0xaf430747fb8182 0x160212bc2570626 0x7a423f80df0fe6 0x17c31540df8846) (w 0x19b429985730182 0x183e094847f823a 0x19415d83110965 0x147c33e80e701ca)) (q (w 0xd5412b86b90c56 0x11fc060859b0ab6 0x37e06f866d0ae6 0x37e06f81e90845) (w 0x3042ab84ed0de9 0x3962eb862b09aa 0x14f2211c0c1076d 0x11fe3fc836b062a))))) (q (q (q (q (w 0x1bd62b387a50e41 0xd542de87a30e41 0x176c23fc47f0dea 0x7ac3c48123023e) (w 0x1c8615f85388deb 0x1fce2c087f50a7d 0x18ac26182fb0569 0x37a3fcc48b0bba)) (q (w 0x1743a040df8dea 0x61c38b47418ade 0x90c0af86568fff 0x3040eb845d0952) (w 0x1d44297445d835e 0x40c108815508ba 0x19b4094860f020e 0x7b42b9445d81be))) (q (q (w 0x10b42c041ed8aca 0x117408e833503da 0x7b606f866d035e 0x7b4216c33509a5) (w 0x11760f481ed81be 0x55429e84ab0e81 0xdac29d85e08957 0xd2c25583150322)) (q (w 0x41c108811d0cda 0x6f406e80df0206 0x19f206ec1ed08ba 0xd2c06e8599062a) (w 0x37622e80df0cda 0x117406e866d0841 0x37637a80df085a 0x37e0af81a9032d)))) (q (q (q (w 0x90a081c0b50f89 0x10ec25785e30ffe 0x64611887ae820f 0x1dec1b082330ec5) (w 0xcd410841ed8252 0x100411881750d02 0xf460ba83d08467 0x9642ef44218462)) (q (w 0x8cc210442d826a 0x1dc2119c43b01ba 0x1e0c03f445d8462 0x18340b78173005a) (w 0x8c421a82110696 0x1c00480f900e2 0x7b4119845d038e 0x15ea0f6c43b01ba))) (q (q (w 0x170431a42338846 0x10ec0c880dc88bb 0xcd410744ab83da 0x12ac118853b886a) (w 0x7b621d80dd03da 0x1ff2255c4230ae5 0x150c1b645658462 0x166622485968a87)) (q (w 0x11b42bf41ed83da 0x183e18a85d88bc3 0x18d621c85e30bc2 0x18d41fa87e10865) (w 0x1fec2bd4635866a 0x18d43f0820f035e 0x1764324867c8c6b 0x13fe27f81188c93)))))) (q (q (q (q (q (w 0x1b1c25c465781c6 0x19f42f182bb069e 0x15ba336c4390bba 0x187c2b784ab0c6a) (w 0x7a421d80dd03da 0x6f42b2875c83db 0x1922255c231041e 0x187c2dc8565862a)) (q (w 0x10ec06e81ed0462 0x13742f1811883db 0x15bc034872106da 0x19542a1463581c6) (w 0x8440aa856f0e42 0x8942dd45438c6a 0xda42d042258ac6 0x164a0f6c1ed0c6b))) (q (q (w 0x118c25446f586d2 0xd3c25c44638486 0x1e5c159474186a6 0x108c27687f88ea3) (w 0x16843b1c44900d2 0x3a427f477b8ade 0x108c2ab806909ff 0x112408e856f0b16)) (q (w 0x165c0f685a10ef6 0x19b418884b88ef7 0xaf415d845f0a26 0x15b43fc848b01ce) (w 0x1fe2073c56f00d2 0x1dea2b6c21b0f46 0x3a423c466d83d2 0x1a42b685c28f07)))) (q (q (q (w 0x1e5e15f87f88adb 0x10cc1fa860f0a7a 0xd842e18069042a 0x854324456d8ada) (w 0xc54221853f0d76 0x4a42b681a10a7a 0x15bc336858b0b42 0x15942b3412983da)) (q (w 0x1aec10a86250432 0x16842c58129023a 0x187a094c66d03da 0x1dec09481a183d2) (w 0x15963cb85328253 0x159408e87830ab5 0x160c2d0856f00d2 0x1dec0d081ed0252))) (q (q (w 0xa6c27d412986d2 0xf440c841a1884a 0x10e424f873c8323 0x112421c81070892) (w 0x7b6028810e820f 0x21214dc225047d 0x5cc08443d18572 0x150a212c22f0422)) (q (w 0x8440b9810f0696 0x1a422480f7045e 0x1fe20b9c1290ade 0x109407080850572) (w 0x6742b7806900a2 0x3dc034844908c6 0x5cc2d0822f0ade 0x1a432b40e18252))))) (q (q (q (q (w 0x15bc224823282e7 0x10960f482338b42 0xeca0b9c1730add 0x38421284490256) (w 0x8cc21281730956 0x8ec0f640e18b42 0x16ec221858a8257 0x4aa119c0e103db)) (q (w 0x8cc1b0876302e6 0x4a62d0856f0252 0xd94095c3d70869 0x7a409441738476) (w 0x108c3c185568253 0x11242b780690b16 0x7a409480e10b42 0x8ce22185808253))) (q (q (w 0x176415d82eb06ad 0xc543fc867d06cb 0x112410c821b0c32 0x162c2dc877d00d2) (w 0x15bc07085a10252 0x4a6131839881c3 0x114a070c36901c1 0x9921d9c1b10e5e)) (q (w 0xaac03e42658876 0x10960be810a8557 0x165a224c43b0db5 0xb2425940e181c2) (w 0xa1415e81370593 0x1be42ef82fd050e 0x96418a8729066e 0x149426685210bfa)))) (q (q (q (w 0x1a409a8640826f 0x16342be85ad0b6a 0x15e42ba85a8850b 0x30431a44638b12) (w 0x13ee09a81d90957 0x1a41b481370b41 0x146209bc4fb0afe 0x4dc2c385770956)) (q (w 0x116c247828508c6 0x1d7209bc5250872 0x4da0c8c22d0322 0x3840f581910c5a) (w 0x108c2cf41378ade 0x18d20c8c57906d2 0x5bc3384285885a 0x8ac08f84238492))) (q (q (w 0x15bc14281908457 0xda42ce42858af6 0x16bc2d8867b062a 0x3840f58137050a) (w 0xda406085a2850b 0x4d4292845b03b2 0x15bc142857d0b5a 0xa140f58788850b)) (q (w 0x168209bc0e1026e 0x39e2ac836901ce 0x1462142c0e90231 0x1c5c2d0442d8182) (w 0x178c2b7806906d2 0x1f4427644638872 0x95400d82b50572 0x4b41cd83ab04ca))))))) (q (q (q (q (q (q (w 0xda40c5818f033a 0x118c2b8815700d2 0x148424785fd0322 0x15bc070843b0872) (w 0x1d7209bc13706fa 0x1c54116820f0842 0x1a421c85e303d6 0x64609b856f01c2)) (q (w 0x108607082290845 0xda429a87d50b4d 0x1084211c12301ba 0x644070822b0876) (w 0x7ac3164137826e 0x4de07081370323 0xa12115c4410b75 0x10862c4856100d2))) (q (q (w 0xc542a4871709d9 0x178c1b485a10bc2 0x382231c0690872 0x7ac23144ab846e) (w 0x1c8428f44ed8246 0x92430081ad0696 0x3842b784ed0956 0x15ba0c8c0e10322)) (q (w 0x3943f944ab88c6 0x13b60f580e081cb 0x42608483350225 0x14ac19e8333021d) (w 0x42405480a70386 0x38428a824502f2 0x55c1dc82008153 0x10e42f1842101ce)))) (q (q (q (w 0x92410a822b0ade 0x38405484ab035a 0x64411584ed026e 0x162c0ab85b28153) (w 0x42639085dc81cf 0x8ac21c85e301c9 0x48c1b485a100d2 0x15bc07080a9023e)) (q (w 0x8ac23c40a98322 0x5bc034821101c6 0x15bc07086c50452 0x108a072c1910152) (w 0x2a411580e5023e 0x794070843b0322 0x1a43a840a981c2 0xa7c01682c481cb))) (q (q (w 0x14aa089c08100f6 0xb141bd833b049e 0x21413d829f0732 0x7c00b80210386) (w 0x44c0218071000e 0x5fc0be862f0892 0x10ec0918249046e 0x5e07081eb0152)) (q (w 0xa0c316872101c9 0x5c3168462803f 0x5e07081eb0ade 0x5c0d6801f0fb5) (w 0x15bc054843b03d6 0x3742d0401781c2 0xcfc37f87db0492 0x8a43768369066a))))) (q (q (q (q (w 0x5c07080a90876 0x7e246818e802f 0x5a042c7d30b09 0x1c6a00bc0e103ca) (w 0x2d42a940a98452 0x216042879881bb 0x372070c2590b55 0x5c034862b0c92)) (q (w 0x60c00b878b0306 0xda42d081e7046e 0x396090871a81bb 0x1bd2089c3210b1d) (w 0x4de2a3847b0206 0x3760c1801701ba 0x15120bec72106dd 0x40c2aa41138226))) (q (q (w 0x9161b4878a8323 0x169a042c3690109 0x21213dc3690f9e 0x9ec1b584dd0bc6) (w 0xd540818540810b 0x11ec0c180170322 0x158a0c8c36b0207 0x169a19ac5bb06aa)) (q (w 0x9ea19dc555062e 0xdac0be80e50206 0x79c0c18017048a 0x64404240e58bb6) (w 0x176c0c18017048a 0x3940f38229046a 0x3962e3836a810b 0x5c06e8085026d)))) (q (q (q (w 0x133435a40858306 0x37605a85250d72 0x40e03487210ba9 0x4de06980990969) (w 0xc5c33e834b01b9 0x64611e808501bb 0x39211ac2290e11 0x38c1a581170ba6)) (q (w 0x12da19ec3490682 0xbdc1a0433f85da 0x14241f883bd081a 0xd6c35482ec8843) (w 0x1d1c07e82610662 0x77c327830d0612 0xb6c21e86e10842 0x94417b865e85db))) (q (q (w 0x79c1764421881a 0x11c280833085db 0xc34184800b04be 0x6fc0ef86b70c9e) (w 0x10841f683f106f2 0x79c2d082db05da 0x64406a823d010a 0x44c345865085db)) (q (w 0x112609087368847 0x26400580cf0b41 0x6f411487cb041e 0x1eb41c7837888c7) (w 0x10f4231866703ce 0x33c005438f846a 0xe3c1764463819a 0xbb60c8823d010a)))))) (q (q (q (q (q (w 0xe3e33c828d0ced 0x16da23dc0ad076d 0x1d0a246c5bb0cf6 0x27c1c981e30146) (w 0x16e2255c39303c6 0xbb40f3848d891a 0xa4c01d84b285db 0xc2c12a82b7056a)) (q (w 0x2b405780b10232 0xc6c18783b700d2 0x130c06a878b063e 0x2140f3848b08be) (w 0x18ca149c2ed047a 0x9cc03f42ed8bae 0x11c02182d70502 0xc1c1f881ad009a))) (q (q (w 0xe34231833d071e 0x2b421e874905b6 0x2b40ef85a10206 0x11e0f3823d010a) (w 0x9d41c686d10661 0x168416d8309061a 0x64406a81e7008e 0xa4c11e8085087a)) (q (w 0x1d241de833c808f 0x60c1ef85a105b6 0x79c0ef80ad01aa 0x8f4042843d0322) (w 0x1efc1864103808e 0x183438341ad8612 0xc34327827501fa 0xf7c16d87470612)))) (q (q (q (w 0x60c11e8085087a 0x11c2d082930206 0x79c2e340478322 0x11e06a804701fb) (w 0x40e11e80850879 0x102411b86970865 0xe44255427585a6 0x8f40428275061a)) (q (w 0x6442d081e70206 0x40e23d8293008e 0x3f608180d501f9 0x11f2081c3df0879) (w 0x40c11b83d3080e 0x60c11e808503ce 0x11e07e80470526 0x3f6322875f0811))) (q (q (w 0xdac26e85e30f31 0x38c0ba86b30696 0x8b423881bd041e 0x8d611a83de8207) (w 0x1e2c38e86e70015 0x5d40818771061e 0x10f406a8183046a 0x83c022823d010a)) (q (w 0x11c1168471037a 0x197421940458526 0x77c25385a101fa 0xf5c0ba820d0dca) (w 0x21411681e70eba 0xa4c0238191047a 0x1ecc10f4045808a 0x153a023c5b70b66))))) (q (q (q (q (w 0x62a022c04503ca 0xc5c2d040858bca 0xc5c2ae40fd8a9e 0x108421741038a82) (w 0x9f4017419185b6 0x1cca017c07b0102 0xf742fc407b86d2 0x87e04d87aa83bf)) (q (w 0xc7211ac4410d3d 0x11c2d54275888a 0x94437940478b72 0x9f63b582e305de) (w 0x1e02140c1e50f15 0xfcc1a18341037e 0xb5e05a868a8527 0x922171c2c70f09))) (q (q (w 0x6ec005431d82de 0x2c03681248663 0x1ea410880fb01ee 0xe52092c15f0cb2) (w 0x161219ec14107ba 0xb5c2b1438d862a 0xf6c1e1438f8a9e 0xe560d385148723)) (q (w 0x157a1dec6370f59 0x16742c3854b05ae 0x16841c7858a8787 0x168406e854e871f) (w 0x1142b740dd83ca 0x101e1bc8508808b 0x1af2210c5c50919 0x10842dc447b84aa)))) (q (q (q (w 0x372253c1e50843 0x37625383790322 0x37606e878d0089 0x1120c8c2db0681) (w 0x37606e84a78f26 0x8b412381e50249 0x922092c04501ba 0x37411681250f86)) (q (w 0x4940af8470824b 0x49606e822d008a 0x91e2dc83150b41 0x117c0908123071d) (w 0xe3e2ee848b0e42 0xe3a1c6c38d0b1d 0x372140c1250502 0xa0602282810c12))) (q (q (w 0x176431e83fb073d 0x1774285829905da 0x16ac2db85d70cfa 0xb6c149438f8b72) (w 0x17741a587210242 0xde4092838f0cfa 0x182402282810f1a 0xe1a06ec0dd008a)) (q (w 0xb1c12a83e903fa 0x171a092c3090616 0x37625380dd03ca 0x3341f882f50359) (w 0xa0616f871d037e 0xa4e0de8693080d 0xef409b81490ccd 0xf7a09bc421087a))))))))) (q (q (q (q (q (q (q (q (w 0x86c3cd42df851e 0x165c2dd858b0617 0xe3e2eb84a9070f 0xa4a09bc0dd026e) (w 0xa04149c00b01f6 0xe3a09bc1370842 0x4de09b828181ba 0x52606181490e09)) (q (w 0x3cc1a282df0879 0x1a6c33e85630696 0x4dc0a4800b0b76 0x158c17183e281e7) (w 0x19f434d83730696 0x16dc3c685ab0b66 0x3ce07985bb0f66 0x32c18486ef0cc9))) (q (q (w 0x140c3d985b7048e 0x3cc18781370d32 0x16cc163870285bf 0x91c3c680cb0612) (w 0xb7c2d587b30b6e 0x3ce09b80f3061e 0x10f41de81490525 0x3ce140813701e6)) (q (w 0x1eea09bc2310421 0x58c09b414982ce 0x842140c0fb02c7 0x58c07942938efe) (w 0x2c0dd875282c7 0x2a0b1c0f302c6 0x58c16fc0fb01f2 0xc5418485a082c7)))) (q (q (q (w 0xe0415b42e3861e 0x39c1da8069031e 0xe06141828f0b66 0x8643ce81850401) (w 0xee40c2c5630232 0x13bc1c0834506c2 0x1a6422f84c3091e 0x165c2b7848b0872)) (q (w 0xbf21c0c58b01ba 0xe04079438f84b2 0x6121c0c5ab02c6 0x15bc245845f01ea) (w 0xe04071858b0b2e 0x16820b1c16301ba 0xd0c14182dd0e52 0x130c33e834b068a))) (q (q (w 0xb7417141858916 0xb8e2e382470fde 0x1a3a0c2c00b030a 0x15bc0b1818501c6) (w 0x32c21141638b56 0xdcc3434185815a 0xb1c16d854d0aa2 0xd141a18283051e)) (q (w 0x61408983610d72 0x122c22f80ad0196 0x44e34c850309de 0x5ae1ed816b0d21) (w 0xa4a0c2c3610685 0xbac2ec429382ce 0xd942a4438186ae 0x175c26a82750cfa))))) (q (q (q (q (w 0xc84089824686cb 0x107c056868b06ca 0x44e2c5848b08be 0x184c008808d0895) (w 0x1a2c1a7811909b6 0x117c2b183b90432 0xe02008c58b0916 0xa6413a801101fe)) (q (w 0x1354018867d0a92 0x5ac2d940118bae 0xdec2db812506e6 0x4418782470c9e) (w 0x140c27082930226 0x165c20f86990a4a 0x1682008c5ab01ba 0xd0c16382dd071e))) (q (q (w 0x122c267867d0696 0x3cc008800b05c6 0x3ec008c5ab02c6 0x44e10c877c81e7) (w 0x162c07a81258ac6 0x4406e859701e6 0x162c078812481e7 0x165c079800b01f2)) (q (w 0x462dc801101ba 0x128a079c0cd0c9d 0xd5a092c5d70952 0xd542ad416381d2) (w 0x2841f942938b36 0xbcc34e40a1813e 0xb2616682c885c7 0xb360b283d5078d)))) (q (q (q (w 0xbce32f828d0681 0x20a190c1b303a9 0x2aa03ec07d02f2 0x17c2964083812e) (w 0x2ae02f853e812f 0x7a0bcc7df047d 0x26c258401f826a 0xd9613085e8869f)) (q (w 0x1baa1c0c495022d 0x179c2cb439f819e 0xf5615f84be877b 0xe6a210c1430e69) (w 0x50e1ee82630286 0x1d621cdc1670015 0x108e11f819d042a 0x15ea171c2ef05c5))) (q (q (w 0x1f12177c5ab026a 0x90a238c0b3092a 0x65c2b744238846 0x128e3018302892b) (w 0x46a253c22d0ce1 0xda43c944ab80be 0x11ee23d82b48963 0xc7e18d831f0971)) (q (w 0x6541d5816106f9 0xeae1ee81a90842 0x1bec259c3690611 0x9fe13f83a8896f) (w 0x115a1d4c0af08ad 0x62c04580150072 0x17443e28119031a 0x1d1a25fc0690b82)))))) (q (q (q (q (q (w 0x45a04ec007013a 0x22605780d70112 0x1cf2276c1570a45 0x37a27dc47508b6) (w 0x3a4303450180d6 0x6e42c545098372 0xe261c483788a2b 0xaca13bc2770839)) (q (w 0x38c28744c18982 0x143e1a0873f0506 0x662295c34b06d9 0x107229ac43b034e) (w 0x69c3ac438b8716 0x15ba2a1c15f0452 0x1f740ca454782be 0x28c0e3454b832e))) (q (q (w 0x154609180a88a9b 0x1b0a2aec1230f8d 0xce41f8456582a6 0x2f43da456d8ca6) (w 0x12e22bec1190236 0x1f622c2c3110626 0x96429445898882 0x3c0e686388b1b)) (q (w 0x90c04480d702a2 0x184a007c11b01b2 0xd0a044c2c10586 0x8fa06cc3410f02) (w 0x166434c400f801e 0x8fe0dc8522839b 0x1f22160c5e30235 0x10ec0d3815f0452)))) (q (q (q (w 0xc0c17282d08587 0xa7c36c43018602 0x3e427b876a8607 0x9341b244f78012) (w 0x3042518716849b 0x128e0c183de86cb 0x133433e879505fd 0x115c2c245238a4a)) (q (w 0x1bec19680d28b37 0x16762cc848a81a7 0x167e3e2861d0d81 0x136002804d005d) (w 0x1160f3862d0089 0x5a41c842c38586 0xe4621d86dc82d3 0xfd4286c4450a19))) (q (q (w 0xd2c0f283910f16 0xe4611b8431086a 0x58a2a4c2450a91 0x104c08c826f05d6) (w 0x171c176867d0532 0x10e42a485cd0bc6 0x1642c584450a4a 0x69c0ba81e5032e)) (q (w 0x107c161843b0722 0x174c1e441638b72 0x16942a9824505ae 0x1752137c1e506d2) (w 0x91415f805f016a 0x48408f853d0aa6 0x16941378567072a 0xb0c2c785bd06d2))))) (q (q (q (q (w 0x101a137c1630f12 0x65c0a081dd02c2 0xb5e0d3843b0a6a 0x1e2433e81e50489) (w 0xa441a3439182c6 0x78c1f88099081a 0x5f2148c2e1037e 0xe7420a85cd09ae)) (q (w 0x8603680210c46 0x1bc1b482910755 0x1041a580210016 0x69c21d819502c2) (w 0x79412281410a6a 0x79412281088043 0x122a084c1630f12 0x117c0f381630f12))) (q (q (w 0x1644142856882fb 0x4260f381088523 0x9641aa86210a81 0x112413d83c30522) (w 0x79412283690212 0xe443c4826f0042 0x79c161817d02c6 0x16416b848c8043)) (q (w 0x58c0f282450042 0x1c9a010c04503ce 0xc541b540458802 0x94c37d839e8213) (w 0x5f609f856e82c7 0x20403f802b024d 0x1fe1b481908057 0xf22040c40107d9)))) (q (q (q (w 0xf7421041918882 0x916222801083cb 0xb8a0b4c77702d1 0x111c092426f849e) (w 0x8f42cc8240824b 0x46c2e084a90483 0x916207824484f7 0x83a04ec0cd0139)) (q (w 0x1432161c22d0ada 0x1e4c2b742d7862a 0xd9612c836485c7 0x842dc844501b9) (w 0x69c32682488043 0x860f3802081bb 0x177419d85890205 0x436212810c8207))) (q (q (w 0x66a0f3c1610a95 0x24037433b8876 0x5fc352406f800e 0x195404243918fd2) (w 0x314052408580d2 0xe7e0608576872b 0xbfe17f82fd04b2 0xdac1b782bd0f99)) (q (w 0x16403484948787 0x1ab429743c98876 0x1ae424580c108be 0x11d422d8518880f) (w 0x10860968396881b 0x72404f80950215 0x166432a85c8813f 0x86422e410b8b2e))))))) (q (q (q (q (q (q (w 0x1abc18987408393 0xda43b4442586da 0xc741084447800e 0x1176220851a8893) (w 0xada246c7730af1 0x12240ae44958986 0xda416d86ca82bb 0x135e22f859c8913)) (q (w 0x15ca29ac5130b09 0x152638b8541896a 0x1e7a02ec05d0a71 0xcfc012454b800e) (w 0xc8c16a869c867f 0xc1a16ac369049e 0x16c0d843238716 0x63a02dc11b022e))) (q (q (w 0x1284194820303fa 0x7f608c847308ee 0xe0a1c5c2550841 0xd241a182830696) (w 0x135429583408707 0x46426085c10506 0x4921a0c38301c6 0xea418f44218696)) (q (w 0x1ae43f186ba8753 0xc02239c23d0b32 0x842cb43018992 0x2c06181f08983) (w 0xb2c1f441f18042 0x13e42258487036a 0x54c1e786cd09ea 0x185413680370026)))) (q (q (q (w 0x10e424787a1031e 0x1a64281852109c6 0x4e1b987f1052e 0x6d602f847b0955) (w 0x16da136c3cb0f0d 0x55c0994205840a 0xb2e3a485b68267 0x14f21e7c05f0a5d)) (q (w 0xce4040447b80be 0xfac32944878fd2 0x1d5435943eb8672 0x10a41ae87b089eb) (w 0xfac1f680fb09ea 0x121c0f78551023e 0x18dc0af866b041a 0x1d6c12480210876))) (q (q (w 0xfae0d38543045a 0x841f5815f0ec1 0x15ec177847087d7 0x183421d86e30a9e) (w 0xfac010856f09ee 0x7ac359816506fa 0x1c0a381750eba 0x8411687610ede)) (q (w 0x181c2bd414787d6 0x18141c5847087db 0x842bd854f062e 0x14ec21e83df0ade) (w 0x105c0b283eb0b42 0x5d43ae81eb0bee 0x51c10580e3045a 0x7ba0a3c0210ec2))))) (q (q (q (q (w 0x7be01085f70802 0xfd416b86070afd 0xd2c1068431035e 0xc740f5817b01c6) (w 0x168412484490c02 0x462105c021045a 0xc5e30385e30cea 0x111418a84130a22)) (q (w 0x1acc1a582d6863b 0x6bc10682d782ea 0xfac11685a1063a 0xc76010820b0246) (w 0xc7407182d70dc9 0xc5c26e42d78b42 0x6bc33580e30212 0xb0c2fb834b0c5a))) (q (q (w 0x168416b83f50ca6 0x48c1f58021028e 0x7ac2dc81eb0416 0x19ac07183ec8417) (w 0x82c0f7820d035e 0x842d0822d028e 0x153c05b857a828f 0x82e222836e83df)) (q (w 0x1bec3e083890c35 0x10043b887e90552 0x51c37286710dba 0x84115862d045a) (w 0x39c0aa82c38b32 0x84220858085af 0x12dc2d043178b32 0x13cc24f81d7016e)))) (q (q (q (w 0x28c0408371075e 0x5d4161834f0386 0x1fa43b882a90796 0x842bd85b3035e) (w 0x166431681eb0a9e 0x17dc20c84b28553 0x15340a384a7043e 0x18b415481c5038e)) (q (w 0xaa62cc82d70042 0x153c18b80690e45 0x6bc2cc878903d6 0x8dc11542a98552) (w 0xaa418ec599062f 0xd3e1f985b68553 0x16dc30b826d0ee1 0xb042c584f30372))) (q (q (w 0x16cc15480b30e46 0x7ac2a780210af6 0x342136c5990c5a 0xce41848025043e) (w 0x5d42fb84350832 0x9b40a38713090a 0x1664010862d03d6 0x1c4a012c43b0552)) (q (w 0x6142b1416f82de 0x96012822a843f 0x92136c45f0e99 0x960348599062e) (w 0x1c9a0c4c40f0311 0x6242d58027082e 0x16dc01280210b16 0xaa40b7804506fa)))))) (q (q (q (q (q (w 0x14ea013c5990306 0x1664389843d02ea 0x5be01286dc808b 0x125c25080e90405) (w 0x62605b81b90a32 0x17ec3f483330879 0x158c090805c8407 0x16dc0dc81890cfe)) (q (w 0x5bc2d080b70406 0x7ac2a780450b16 0xb5c2cc80270492 0x15ec2d980250552) (w 0x166411b85990042 0x16da012c22b0c5a 0x59425340278bf6 0x11623e84010042))) (q (q (w 0x162c3a7826d0939 0x16dc1b08563008a 0x11f41e98401086a 0x4d411581eb0a9e) (w 0xda401286e10b56 0xc742cc80210af6 0x1684284857a808b 0x1140a3858b0042)) (q (w 0x158c23e84010b6e 0x941e9843506c2 0x18b41158599046e 0x6bc1f787a6804b) (w 0x4b40eb84010ee2 0x10341c0845b0b6e 0x162c3a680e908ea 0x7ac2a780b3034e)))) (q (q (q (w 0x18b42bd80250ade 0xb0a022c5990042 0x176012856f02be 0x65c1f382c70ead) (w 0x1c8c24b80590a06 0xf5c0ba81b90a32 0x10cc21a85b707ea 0x1142b183610722)) (q (w 0x153c059805d0b16 0x842bd81a703d6 0x166431680250ade 0x1e41508056808b) (w 0x17cc1e28435020a 0x5841e981970302 0x1141ed8609034e 0x8dc2cc80250ade))) (q (q (w 0x1fb4012c22b0b32 0x15e0128478808b 0x16da02ec71f0b6d 0xef42e14079888e) (w 0x2de012858b0b2e 0x2fc05d86df0231 0x1ae415d845f0b0a 0x9428f848b0cfa)) (q (w 0x152403287b4820b 0x19f415d845f0b0a 0x3a42c1851f0916 0x416012810501c6) (w 0x4543da82570e81 0x15ca090c02500ca 0x164c09086a30982 0x486012848b08be))))) (q (q (q (q (w 0x1c5c07185410b05 0x117c0908119050a 0x41401285930916 0x4161b485930ab6) (w 0x146a090c0250d1d 0x12f426886d3052e 0xad401b806508ae 0x9424584c30562)) (q (w 0x5be16d85b6806f 0x16da0c0c3f10b6d 0xf84204418986ee 0x8ae2f885b68407) (w 0x90a11bc3e106f9 0xf840e34243804a 0x95e012836e838f 0x16da136c02506d5))) (q (q (w 0x100c2db42978802 0xaa601284128543 0x104215ac0250829 0xb842db42c1804a) (w 0xb5e012836c8587 0x16da16dc025084d 0xf840e241bd837a 0x7060e085b6838b)) (q (w 0x18aa0dfc1bf0b6d 0x942e542e1804a 0xc5e1f0837a8613 0x19f218ec0250c79) (w 0x943444339804a 0xdb601286a086d7 0x17621b7c0250bad 0x9421c4377804a)))) (q (q (q (w 0xdf6012852486f7 0x122a1c0c0250d31 0x942904389804a 0xebe01286b88717) (w 0x16da1e2c5bf0b6d 0x9439742a38546 0xcbe19785b687bf 0xe4a1f3c7450b6d)) (q (w 0x942ee439387c2 0xfb61f086e887d7 0x177a1f7c3e10e95 0x1ce42db43f1804a) (w 0xf8e01283e287e7 0x16da200c6170b6d 0x10bc2db407b80f6 0x1026012851e8807))) (q (q (w 0xbc2206c3e10f65 0x1242db42f187c2 0x104601284da8093 0x16da139c2730b6d) (w 0xf841e344138c9e 0x68601281a0878f 0x8021dbc025076d 0x9423f4201804a)) (q (w 0x39601280e4882b 0x11a20cc3e10ce1 0x94176404787c2 0x46012801085db) (w 0xb32079c0f30b6d 0x2842db42cd87c2 0x5e601281788143 0x16da00fc025003d)))))))) (q (q (q (q (q (q (q (w 0x94211407f80fe 0xf5601283d48847 0xe5a213c0250b91 0x19a42db439787c2) (w 0x9f61f0827c8853 0x16da040c0810b6d 0xf841d5442f8c36 0x8fe012823e8757)) (q (w 0x1632007c025001d 0x943f84431804a 0x42601281088873 0x14a2220c0250a45) (w 0x940814445804a 0x111e25a85b68207 0xa6a205c0250815 0xf843b0429b804a))) (q (q (w 0xe461c885b68893 0x13b2203c025080d 0x941e14471804a 0x109601284248787) (w 0x72204fc3e1013d 0xf842a541c9804a 0x11f633785b688f3 0xe0a1d9c0250765)) (q (w 0xf842a64383804a 0xcfe19f85b687c3 0x16da16ac2d50b6d 0x941a0447f8912) (w 0x121e01285ec8683 0x4ca009c0250025 0x4142db4025804a 0x4ce1de858a820b)))) (q (q (q (w 0x1a521dec11d0c4d 0x11c2244c38b06e6 0xdbc26a44718372 0x9cc14f82c48917) (w 0x8cc2b8427380fe 0xa7e145807e8467 0x412162c4e30715 0xda418341058efa)) (q (w 0xe160cf8384860f 0x125e16085cf0f35 0x4ee0eb813b03a9 0x104a24ec3a7085d) (w 0xf9c16580a10136 0x9b418d81a08143 0x68626a851705ae 0x8da165c5fd0715))) (q (q (w 0x6640ca826502c2 0xe020b0c1410876 0xedc2b741998c22 0xc6e067847884cb) (w 0x13a1f3c7b90711 0x8400280d1023e 0x8400280d101b6 0x1ac4168400581ea)) (q (w 0x10c41f382e50126 0xebc019806504b2 0xfd431f404f85c2 0x36e1ac84928127) (w 0xc0208fc21903fd 0x16406e41ff88ae 0x178c24d82850246 0x15ac1bd83af080e))))) (q (q (q (q (w 0x15c42ab80e90242 0xb4636e80210b42 0xf22057c0af0f6d 0x5dc34643018352) (w 0xbd41b1843686b3 0xd8e0d4877485eb 0xad415483fb0ac9 0xfee0cf8458856b)) (q (w 0x101e169826f0685 0x112a21bc0690add 0x6da031c06700c6 0x18c0c781210072) (w 0x17bc04681cb0e5a 0xbbc2dc81d903aa 0xca41be845b0af6 0x762031c77d0716))) (q (q (w 0x165a033c0bd0272 0x10ec0f3819d0d0a 0x766060804e8397 0xdb20f3c5730b2a) (w 0x643884329835e 0xcec314814b023a 0x38c29b87670352 0xebc02784ab00b2)) (q (w 0x168421d80c105c2 0xda41bd85e3002e 0x8cc0af84228033 0x12bc00b80190876) (w 0xda42d081e706f6 0xe4419980808033 0x5c0e583790032 0x11607480448033)))) (q (q (q (w 0x121a0a5c3150415 0x72e1b485a10e42 0x163c2b380450a79 0xd5404b40458396) (w 0x7a41e740978156 0x14c407482850d46 0x95a0e5c7a5057e 0x156408c80ed0a6a)) (q (w 0x25c148835506a2 0xda42d081cb05ae 0x1161bd85e3008a 0x113c0a884650051) (w 0x3b405f807700ea 0x1ab4255829d0116 0x1564296835700be 0xdec23385e301aa))) (q (q (w 0xc4c16b8045083e 0xda42d082570622 0x2ec030859a8053 0x1163458285017e) (w 0x14c42c2805f0d8d 0xb5c0148353008a 0x178c1b485a104ae 0xa6245872106f6)) (q (w 0x6740aa83c90509 0xe243f2820108be 0x18d2022c21901d2 0xaf412e4075873e) (w 0x2f415982b7089e 0x1de1c482e10986 0xa6a04bc34b0211 0x35608c85c10952)))))) (q (q (q (q (q (w 0x5462cb81330ef9 0x72e07880f90042 0x112c22981310e9d 0xebc14280bd006a) (w 0x8fc22f845b043a 0x6e41c4837d0822 0x3e42c580e3010e 0x15ec2d580f10ac6)) (q (w 0x26403c40358396 0x18403281fe8133 0x1a8c23a84cd01c2 0x21c04c85a10182) (w 0xd40e5857b01c6 0xb8a01ac0e300ae 0xe2422f828500d2 0x3c42b180f90b16))) (q (q (w 0x13042bd4035806a 0x16841d780450182 0x162c2b1803506d2 0xd607180f901e2) (w 0xc3c193850d0b71 0x171c28640458696 0x16ea02bc34b0b72 0x15c013836f0342)) (q (w 0x94c134876b075a 0x153c0c083f505ee 0x2420980c50136 0xd41a1834b0cf2) (w 0x3f422040578586 0x15c2d0803503de 0x16e02d80888137 0x14e408e802d00f9)))) (q (q (q (w 0x1641dc835b00b6 0xebc22f82b90622 0xe24204833905c2 0x1684060858b0696) (w 0xb0c01a834300ae 0xb6a02bc57b0136 0x60410d83f50332 0xb0c01081bf0b2e)) (q (w 0xce202dc58b0b76 0xd2c02d8027048e 0x6fc01a80f30686 0x84a02bc2c300ae) (w 0x1c115834f077e 0xd4161834900ae 0xd4004876b0012 0xed42d940578586))) (q (q (w 0xd2c1a38283077e 0xe2c28b84f105b6 0x16ec0aa837106de 0x8541a7805d004e) (w 0x6041fa803507e6 0xb0c00380090456 0xefc21c85b280fb 0x1f421583470506)) (q (w 0xfcc0c0837102aa 0x1c115834f00ba 0x17616180350012 0x168403ec1090b71) (w 0x1c5a044c34b06d2 0x16c204857b055a 0xd1c1a58089004e 0xd40aa84390506))))) (q (q (q (q (w 0xdc402e83690b42 0xe2422f836f09aa 0x16cc02b82c3069e 0x86c0f5859680b7) (w 0xda419c82db01fa 0x1c82044c36f0a2e 0x96c15882b70602 0xed4073815b0ade)) (q (w 0xd441a683470506 0x9c2dd80890696 0xda42d08035010e 0xfd41b8805d0b16) (w 0x13c41c484c30302 0x15c1a785b30716 0xdda02dc05b0586 0x16c02ec5b9048e))) (q (q (w 0xb0c0c083f506d2 0xf3422e405b80ae 0x139c27484830496 0xdc15d82bd029e) (w 0x17420780270b76 0xeb40c485ab01c2 0xfd41c584e300b6 0x21c1a7818106e2)) (q (w 0x15c1b485a10586 0xde0608328804f 0x168401381bf0af6 0x1682013c05706d2) (w 0xfaa01bc369006e 0x3f402bc445055e 0x16842a780b505c2 0x14408e809e80b7)))) (q (q (q (w 0xce42b187210696 0x16e41238113090e 0x165c2c5805b03d2 0xdc2bd80210662) (w 0x2401383690b42 0xeac0084037800e 0x1c01381dd03d2 0x130c390833680bb)) (q (w 0x66a043c5ab0712 0x21c044c14107ba 0x17429c806f00be 0x7a42dc405d8b42) (w 0x43410d834b087e 0x158c0c2811d0b76 0xdec250810b023e 0xd402e856f0702))) (q (q (w 0x162c0518095035e 0x1760108597004e 0x17602e81c5004d 0xd0c1a580fd04d9) (w 0x28c01a836f09aa 0x1d1a02ec03700ba 0x17401a80070e86 0x28c00380090d56)) (q (w 0x1aac32e405d806e 0x2433c864b000e 0x17401b80350146 0xe2422f846c80bf) (w 0xb8204ac56f010f 0x2542bd409b8182 0x1dac3c685a10376 0xdc01a80a30012))))))) (q (q (q (q (q (q (w 0x134a01bc05f00ba 0x35202ec037006a 0x1034154405f8772 0x16ca04ac5b9048e) (w 0x6e41b6409f86e6 0x304013805d0b16 0x67438840a38b42 0x42c213811d005a)) (q (w 0x24003856f00e2 0x42038c0210b2e 0xef2062c60b03d2 0x1c4129810b00a6) (w 0x29406282d90ade 0x30c1bd8151014e 0x16c051857b0042 0xdc02e8035000e))) (q (q (w 0x61418585ba800f 0xd4010859702a2 0xdbc254800705ba 0xdb2029c05d0b16) (w 0x15ec0dc854f0166 0x15bc10a855c80e3 0x1ab409084110a72 0xe5405383b902a2)) (q (w 0x14c2bd81b900e2 0x162c01a838908be 0xb7401b802700ba 0x25c0924007800e) (w 0x7a42dc8247012a 0x16c2d080210b2e 0x142c26a800706d2 0x15ea01bc02706de)))) (q (q (q (w 0xdf422d8037085a 0x162c00383690b42 0xdea003c02700ba 0x15ec2b782ef0e4a) (w 0xe6c0d38194804f 0x76c096826507ba 0x842bd837b093e 0xb7c20980ad035e)) (q (w 0x149a01bc1c104c6 0x14e1928305051a 0xb7c02480370425 0x344029816f060e) (w 0x2601083690012 0x2401bc0070015 0xb7c02482128013 0x9bc1b34053806e))) (q (q (w 0x1241a186790dca 0x704002816f05be 0xda40048053006e 0x2616f8412800b) (w 0xa9c1554005800a 0x14e4091830300fe 0xc3c23f832506d6 0x5bc186801b00f6)) (q (w 0xa840d6401b86d2 0xd2c11682a30866 0xda40c8826d0b76 0x1403d830f02de) (w 0x153c38585c109aa 0x14010857b0036 0x10cc04985b88037 0x16ec1a5822d0546))))) (q (q (q (q (w 0x173426a819104da 0x45c2a784750b82 0xc3c00d80ad0192 0x38c002856300f6) (w 0x6bc0eb401b81ee 0xfd426e8181093e 0xd2c38c804504da 0x104c1a1830f015a)) (q (w 0x6c0b7807b0692 0xda4010857b000a 0x17d40198116800b 0x12bc2f1846b001e) (w 0x15ec2a7826d09ba 0x2b406780c90696 0x5bc1b484130686 0x9b2007c07b061e))) (q (q (w 0x11a426a80d70202 0x5e438584750b82 0x33c0f1401b8166 0x6a42b74033837a) (w 0x143c15280690056 0xd7413986430a72 0x8d412a85bb06d6 0x9340648325061a)) (q (w 0x3dc2b1801b0a9e 0x142cb800f01c6 0x15ec03d830f08fe 0xda40b7865b0066) (w 0x15bc0d48660800b 0x14e418382550b3e 0x10a406883d5064a 0x12414180430696)))) (q (q (q (w 0xd241a18679015a 0x1416f80090016 0x16003816f06d2 0x101a004c36908f9) (w 0x7e40c5400f86d2 0x123c08c801b8482 0x16741bd845f095e 0xc4c18883568057)) (q (w 0x17f420486af0da6 0xce1b784d50716 0x1a1415e81cf0ac9 0x121c1bb82ed0efa) (w 0xd0a022c5a70087 0xb143d0404982de 0x1c6071812080a7 0x1cc05582cb066d))) (q (q (w 0x1fda039c5a7057e 0x114a03dc2590df2 0x24e2c58217036e 0x122204ac3690ef1) (w 0x12541c440138026 0x14542bd409784b2 0x29625482428147 0xaec15982950811)) (q (w 0x76a053c3890986 0x127c0dc8685030e 0x5340d140ab86f6 0x1e6c2f781d5042e) (w 0x31614686c88187 0x94a068c35b053d 0x15ba06ac3690ce6 0x1d9410140d78326)))))) (q (q (q (q (q (w 0xec21c40f18bee 0xbec36a40f38072 0xda407e41018176 0x42e254830a81fb) (w 0x43607180590ecd 0xe4421783a70c19 0x15e02b82e0823f 0x3f607e8635016a)) (q (w 0xaf436b84c50c25 0x13342fe86d3069a 0xdf41c5833907d6 0x3f607e854e824b) (w 0x18408c803b012d 0x1b4c15e838f0592 0x2fc2f184cd0bfa 0xdf41c5833907d6))) (q (q (w 0x5e612c843106f6 0x582086c43b0219 0x5c1b484c10fce 0x3042bd416181fa) (w 0x15ec05181da8303 0xdec24f833b025a 0x1643b382e100b2 0x10ec1d782e101c6)) (q (w 0x5c1b485a10302 0x3f20b0c0fd02c2 0x5e42d5418183d2 0x6262d08247030f) (w 0x15ea0c5c36902c2 0x127c2d080a30d4e 0x62c0c0836906f6 0xc5c07e801702d2)))) (q (q (q (w 0x2ac170416982c2 0x45c08682e08157 0x91a086c38908be 0x61c1b480fd03d2) (w 0x2aa08bc1610c6a 0x165c2c5857b0182 0x45c1b485a10876 0x1d603a810c8157)) (q (w 0x4e4030844b09c9 0xdcc1f88717029e 0x96437c85b30af6 0x5c18a831300ea) (w 0xe24267845f01fa 0x5a41be84e10156 0x5841b481170b42 0xda42d08161030e))) (q (q (w 0x2ae060810c80eb 0x158c2bd85090b15 0xda403a80210b42 0x45e3eb80fc821b) (w 0x84114815f0831 0x1d408b810d00ea 0x127203ac0fd002e 0xe440b984bb065a)) (q (w 0x412086c07501fa 0x6fc305410580ea 0x1040f2800b03e2 0x1d421d81410352) (w 0x41609981048273 0x4ce39084870b71 0x168407e80170272 0x26c2bd413986d2))))) (q (q (q (q (w 0x65c02c83690b42 0x8ec21a817502f6 0x3f400b843b06c2 0xdec25783868137) (w 0x26e08281390136 0x117c08387f50a65 0xda42d083890af6 0x15c2083c09b0302)) (q (w 0xf4209cc5730886 0xd2c1ad82d7005a 0x1934087402d823a 0x1a8c38b80e300b2) (w 0x136409c802d0876 0x1440d4838908be 0xda42d08107023a 0x4342dd80fd002e))) (q (q (w 0xb604d81050302 0xbfa04dc1330b41 0x6407e41058996 0xb42d5401980ea) (w 0x4361b48246820f 0xb9c092811306ad 0x9d415d85970b16 0x16e41f58339071e)) (q (w 0x133c2d08259021a 0x41c1b4838909b2 0x640c0810780ea 0x111a00cc107005a) (w 0x524063800b01f2 0x3f400b8075037a 0x3e61e782e0805b 0x168407e80ab002d)))) (q (q (q (w 0x6401680f906d2 0x1afc11584d28157 0x140406f81a900da 0x5c03a843b02be) (w 0x64055806d81fa 0x130c080858480eb 0xafc39d80a707d6 0x1b4060852f079e)) (q (w 0x168403a80c10ae6 0x6600c8369005a 0xb4409684fb0e2d 0x3740b88059032a) (w 0xa40d581230492 0x168407e80170876 0x1052014c01906d2 0xa40a3806d0916))) (w 0x168407e8017022e 0x3f40f5801906d2 0x178032 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(2,14429937778),(3,147),(4,118761685434482),(7,126458267345050),(8,1117019166324744326),(9,307043890308155370335036063782),(11,223),(13,792372901440366748789819793422),(14,8781442908838572515472),(15,463901001343385614),(16,1581239),(17,574474002033427431583712354478),(18,4612167936026800963631),(19,126456052432918),(21,7083842490719061532686),(23,53198639705774138227523718),(25,4575184387432713297948),(26,1269907),(27,1130630),(32,1071953480082833547),(33,544991635911139393),(34,76170222400698066787827777),(35,111834936590387714158649394),(36,999920077984972914),(38,6493974573458757107851),(39,62679075708950),(41,517972787999858726),(43,5906292758),(45,1753240),(46,1532051),(47,1135009371148263438),(49,1117019163639423023),(51,170431214968839),(55,9866182799),(56,1269807),(57,1135024762163879953),(59,30830781573450332201140234),(60,1035946121862733938),(61,846785747288935152859239112719),(62,193530690240599),(63,120960709116018),(64,1139547610090717298),(65,116562393759893),(66,864770296446795802),(67,5838921775),(68,127005875363982),(73,56217448963559655389454346),(74,1058466873140813963),(75,56630687907854),(76,1035946122198278258),(77,16644751504),(78,8486502191233452327059),(79,128650578813027),(80,1017931725769457778),(81,102266796138547),(82,27649384496),(83,630798),(84,106115422748817),(87,224851805790218),(91,105565599793200),(97,6491138632565295857248290585559056),(98,8191277716612352000139),(99,824256600088977543),(104,8670938101276738822258),(105,9187455941986816770182),(106,968390482211733654),(107,792727004046802990),(108,8191345276106266869906),(109,1139547609218253000),(112,15435751495),(114,193530690732124),(115,128655343083563),(120,1139547057784447091),(121,58830448975883),(129,1135024764311765072),(130,15238046532859849269330),(132,193522167414871),(133,226507784462395),(137,4362559517),(143,1139547610426310770),(144,385050),(148,8671014676765061988487),(149,139102986543292),(155,139100771664026),(157,93702598165046504173453352),(161,1040455773166362759),(163,139102583791803),(164,102816284008587),(165,193522167373904),(168,12886425756),(174,1819512527466618890),(177,75263823593769874975285383),(181,129207784300683),(183,14430134386),(188,63228831531095),(190,100616522227758),(194,1139532765609566362),(196,136354878636147),(200,193522435817501),(205,130853629116558),(216,213858971246598),(218,100955858475349576912601105),(227,100067571810419),(228,157784281145373),(230,3408064),(236,62679075708983),(239,1044962122311065775),(246,16912957505),(254,55313890536329616965189646),(258,9335174026812032729202),(260,1139539913509281979),(271,1139532765609541660),(274,138548934615101),(275,4575067281746565595164),(282,68725382848541),(283,15705333875),(287,517946396431958042),(289,21475369008),(290,1035949972367917177),(291,16644751449),(306,1425430),(314,23623311433),(315,75264635318068610969821394),(316,23689814038),(317,292766964349321230),(318,70730351765679526212878451),(319,1049465171914449046),(320,16980074635),(322,157234122432526),(329,1135012669683376192),(331,139104933027954),(333,175938773155905),(337,1139547609486778482),(346,113643491673811018280665137),(352,206716307144808),(353,14161174642),(356,34759827421229969580310534),(358,1058458625931436147),(362,1121522765482598514),(363,23623073872),(365,1711436585662906428),(368,180238),(374,8121024600),(375,126456051392551),(376,9298262517118539980915),(377,1053964373361049739),(378,9335115470120399896733),(388,35737349308430),(389,175930249584699),(395,15436898419),(397,7932937721842857205875),(398,1693419988063027285),(399,224306345377817),(400,1396179110094872614),(401,616567892562534070508934848722),(402,119311441690777),(407,999920074092601458),(408,842273747645841542),(410,16912711773),(412,753752),(414,1117019716348993711),(415,623996741539576004203577925746),(416,122059884199950),(427,4575211411229903487004),(428,62871522168858501610348684),(429,14832697501),(433,788223404419457159),(434,463918595878346766),(438,3691397142),(439,413),(443,8121122904),(445,432),(446,420),(448,416),(449,999914576332587022),(450,7261399774850182212716806441132070),(452,428),(453,424),(454,1117010367815032890),(455,1540287703315832914),(456,139104932823154),(457,6863013045421294633075),(459,1044962120431878259),(460,1058473471284658342),(464,13208413748962376736809),(466,767614100285683728870908674075),(468,3283862732437419278342),(471,213014),(472,1630433370859986986),(473,11806208973588169711622),(475,385046),(476,12483526683),(480,1139541563380875469),(481,224323995410520),(482,118761685827698),(483,1062978718233084019),(495,175926223003701),(496,116010692010099),(497,63779392733266),(499,47834259308566),(501,720976),(502,6899902032168378056819),(503,6899902034917157068915),(504,517972787932479526),(509,1842007985212497967),(511,921139219441970303187357696050),(512,1139547610090455154),(513,134155586953330),(514,1139547610359202005),(516,753744),(517,63779392602162),(518,138546586230899),(521,118207835979890),(528,1139477232420061249),(530,15054128479049953583133),(531,29058670640),(539,1425423),(540,58830449360938),(545,8389140539),(547,102816619380850),(548,1139513522277138547),(549,213856219643910),(550,13430860056902564069418),(552,2139948428184489377798),(553,26038665256),(554,222652312666118),(555,224851335921670),(556,27447951400),(557,3449143),(559,3514655),(560,13208332681418425950255),(561,118209782145162),(567,3318043),(568,4243233054552609906714),(569,35738087776278),(573,136349106503695),(576,3186983),(578,1139516821147631770),(579,8120885328),(580,517973337956999210),(582,8634112154473641828406),(583,3547439),(585,1139547609688015048),(587,544999333566095420),(588,12550750365),(589,117659959230487),(591,3547447),(593,131407344877615),(594,106115422830749),(599,3547457),(600,15503909039),(604,224306009833544),(607,227076599054383),(609,3514703),(610,3187027),(615,3514711),(619,2351296),(620,3514721),(624,3449191),(625,3481959),(631,3416427),(635,128657760149651),(639,35738087563278),(641,3416435),(642,3449203),(649,1842129483595890698),(652,1396179110363324438),(659,999914579554689163),(675,12550758446),(690,472934040799182897),(698,11437499296285878313007),(702,1842129481448529934),(706,224306345467980),(708,8389263389),(718,3506368),(719,40686628233238),(736,3383583),(753,3547423),(757,11142315338119512449038),(759,8120705072),(766,3481935),(767,378344154973241384),(774,16980353224),(777,213310893555784),(788,1035930179346415643),(792,118211661627592),(797,32340684347767820887670790),(800,11142315338119445266446),(801,1139532765609935048),(803,1504328725218017294),(810,105562780344367),(817,1139547610761756872),(825,999917328870744214),(828,122059885224090),(829,68727597850712),(832,16980541660),(833,175930249584669),(834,532528),(849,157236001693722),(851,170430141227058),(854,19193348113),(859,8523395679382683443335),(862,999917878962077719),(864,183623408468015),(871,9187550532427432255689),(882,1139516821147566234),(883,8523395679932774801543),(886,129205569806490),(888,122060555894859),(891,9187519002281500024982),(892,1540294300318351379),(893,136903762043084),(894,1139540462862344349),(896,118211594469526),(902,1441220608355999797),(903,1842040971433844776),(907,157236001693710),(912,1179729),(917,224854087524358),(918,1747432393037717551),(920,1819489987075645487),(925,3506241),(927,1139532765609918618),(931,8486502191235264069766),(935,1396179110363324454),(949,1053964372689502346),(950,968374537145409671),(958,532540),(962,999920077649698973),(966,15772401839),(967,134704335896755),(968,118761685827734),(969,15503966383),(973,21475369020),(990,8389140509),(994,19193520150),(1013,1116998822675210397),(1019,261224173362364431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569561,get4 s2569561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16400cc1410335 0xa61c4845f0232 0xe8c1fc8217092d 0x112c27584b90e5a) (w 0x560cf801508ae 0xe4a016c0170f19 0xf74014406d80de 0x222014c1210ade)) (q (w 0xb5a036c14100da 0xf0a037c2bb06a2 0xea41e14075863e 0xc2c25684d900de) (w 0x6d2044c0b1015e 0xfac2f184c3061e 0x2ae00b837b0712 0x10f206ec02d0add))) (q (q (w 0x3e61ec80df802e 0x161207ec3150085 0x19426a872b00de 0xb8402b836f075e) (w 0x41e084858e8203 0x3d41a180c50c61 0x16141e1410d802e 0x2aa08bc513021f)) (q (w 0x5432040ab857e 0x29c07680eb0b66 0xa41db82750056 0xdec247837f00d2) (w 0x16e42c5836f09aa 0x3e411b833d0ade 0x6c4090813a802b 0x2f40a684530902)))) (q (q (q (w 0x1e6c239874f042e 0x12a42bd80a30bde 0xdfc1be845b06de 0x5600a85b90b16) (w 0x9d425c83190785 0x542cb402980de 0xcbc179800a802b 0x1e4a092c017023b)) (q (w 0x13fc2b14133802e 0xd8408e413980d2 0x39208ec01702de 0x19cc05680cb04f2) (w 0x4e4092834b06b6 0x3f42d0816f0d6e 0x3e41bf81330ade 0x5c2c585b9002a))) (q (q (w 0x396099856e8197 0x9d4187856505d9 0x2b410b84d90012 0x17bc239877d0e76) (w 0x2f408d40fd8af6 0x4ee0608472824b 0xdbc254830b0089 0x16e42d0831506fe)) (q (w 0x53e20985a0808b 0xc34131811d02a1 0x5c0b78473015a 0x4ec2bd411d8af6) (w 0x542c5811d0b42 0x11208ec0f90196 0xdfc08e858b01fa 0x165c06585b9002a))))) (q (q (q (q (w 0x6c0d8872c802b 0xc6c122401b8232 0xf7c00d4045802e 0x34022856f00d2) (w 0x117c1b784a9048a 0x5c1bd848f0712 0x1ab407680928037 0x11cc3a780c30262)) (q (w 0x18c2bd80a30f36 0x12a42d581890036 0x116c1c4845f06de 0x162c2dc801506fa) (w 0x116039853e8037 0x1132039c4430b75 0x13f428383ff03ea 0xdf4282821708b2))) (q (q (w 0x54c0a680528127 0xdcc3be86850126 0x6e00d859680a7 0xd2c1a182c7071d) (w 0x5c0b7821e8127 0xd5c17583768147 0xd0c16382fd04d6 0x121c084834b0532)) (q (w 0x3a405185a1062a 0xe24267836f09aa 0x6c071858b0b72 0x912051c5bb002e) (w 0x30e2098017019e 0x32e05680c1029d 0x3a61ed813f0335 0x135418a842100f9)))) (q (q (q (w 0x3a421b407d86de 0xe2422f811900b2 0xebc056816f0e8e 0xddc2dc40fd802e) (w 0x3f41bc840307ea 0xebc0568009061e 0x168403e85b881fb 0x6c00a85bb01fa)) (q (w 0xbd406a407d8146 0x85406c828b0776 0x1e6c1bc860d0c86 0x104c00486730132) (w 0x26600b816f0142 0x2642d086a30af5 0x2b41b784a90036 0x1f41d7838908be))) (q (q (w 0xc9204cc0a3002a 0x24339837901a2 0x16842aa816f0142 0x44c06080b30ad2) (w 0x2b404c85910b02 0x6c00a807d075e 0x190a03ec0170146 0x3422b40998516)) (q (w 0x28e00b82450052 0x41a061c0c30b1d 0x13542c3838d0126 0x38c1b78389099e) (w 0x38c06180170b42 0xde2049c0150036 0x1a419f856f01d2 0x5bc339830d04ce)))))) (q (q (q (q (q (w 0x28a061c01700b2 0x30c2d080bb00c2 0x24c1d78119015a 0xdbc1c484d508be) (w 0x163c00d807d083e 0x24e03e8443002a 0xdb417080910fed 0x15c420f836701fe)) (q (w 0x12433c800f015a 0x1f400a816f0826 0x5c07180930036 0x3041c68056801f) (w 0x15c400780498b42 0x1562007c3af0126 0xa2c11a807f06be 0x242a2830f064a))) (q (q (w 0xde400780ad0166 0x1f400d80150142 0x15c402480930ae2 0x2603e84430126) (w 0x165a007c1c90231 0x16418440098012 0x2b400e8019033a 0x561ec814100da)) (q (w 0x5600a823703bd 0x1e200dc0650249 0x514094401d819a 0xf401780848093) (w 0xd141dc8127007e 0x39c005828d021a 0x105c340402f802e 0xf600483a70c1a)))) (q (q (q (w 0xfe1dc800f0ac5 0x49c1ac406d86c2 0x1541eb84350476 0xc9c01140558926) (w 0x1543904023802e 0x33c0fe40558572 0x8ec0bb83b9005e 0x15bc07383d7086a)) (q (w 0x1e4c011860d0926 0xd0416e80170012 0xf4011860d00aa 0x7a403480f9046e) (w 0x162c00487930ade 0xd6c02f402f802e 0xdc20d86e6807b 0xe9c01e805f021a))) (q (q (w 0x642b7403d802e 0xf6401e805900d2 0x156258856e807b 0x6201ec03d0011) (w 0xf6418d800b00d6 0x1bdc0f083988033 0x25400b835b04be 0x17e2b7806900be)) (q (w 0x2c02f80190029 0xf40048049000e 0x1640cd4015805e 0x104056819d04f6) (w 0x16ec00583930436 0xc6c0a083dd000e 0xf61ad803e8033 0xdc23181450725))))) (q (q (q (q (w 0xfc0868041800e 0x1a400483a7007a 0x162c01780190ade 0x1f142e0810a8033) (w 0x1042a780310112 0x77c2b781e90b76 0xbc00a8019046e 0x153a00ac58b0012)) (q (w 0x7a402d401983d2 0x2fc395810e805f 0xf62dd810100de 0x560048015005d) (w 0x1a0201fc2a3023d 0x4cc2b7806900da 0x312020c009052e 0x7b2024c01701ea))) (q (q (w 0x562c580150082 0x3e2af8629001d 0xd2c020c5850671 0x17e08785b080b7) (w 0x25a035c58502f1 0x17c1a580798de2 0xd8400740418082 0x12c11d8110801f)) (q (w 0xb4c041812701ea 0x1a041b085608097 0x102c1f483f506e6 0x1d1c163877d03ee) (w 0xb8408c8285015a 0xdf4282838908be 0x17e00b802d0636 0x14e401b819d0099)))) (q (q (q (w 0x1f61b080b7024e 0x6a4026804b05e5 0x1f400b8539006e 0xb40f4805f00b2) (w 0x542c585ab0156 0x162c03980090636 0x153c05883b28097 0x4841db802b033e)) (q (w 0x12c2b781e900d2 0x162c004836f0952 0x2fc395806a8057 0x117c05382e10232) (w 0xaec019404b8712 0x9640a8806b01fe 0xcc037806a8067 0x12c032806108ae))) (q (q (w 0xdbc26a82590df2 0x16ac019c389099e 0x542c5802b0b42 0x20401683788057) (w 0xac00a816f03da 0x2d400c404b8012 0x168400485ab009e 0x12e01580150096)) (q (w 0x34c2cf82550789 0x19e414180ad019e 0x5c0b783490826 0x1fc14186c0809b) (w 0x58c186835f04aa 0x4e407a803708c6 0x38c08c84770bfa 0x5bc00e82d5009a))))))) (q (q (q (q (q (q (w 0x7600b858b00d2 0x1e2007c00f0721 0x5c053800f00b6 0x38c05f872b0082) (w 0x4841db80a709aa 0x162c00e85a106de 0x12c2b7801700d2 0x3e01580150012)) (q (w 0x5bc14b82a304ed 0xaec2124015802e 0x18403d84570592 0x6c18986f907ce) (w 0x96406087170d46 0x13542c3857102f2 0xe24267845f06de 0x761e986628037))) (q (q (w 0x1bea015c0170645 0xb1c01583270132 0x8dc1f283e907ea 0x2a015c01706e2) (w 0x124c00385630092 0xf740a186cf0c1a 0x14140dc802b0226 0x1bc403b402b86fa)) (q (w 0x38c07680eb00da 0xac2b7812100d2 0x15ec00b82f906fe 0xae004800f0b16) (w 0x15ec06084730b15 0xae007802b0b42 0x2c28c82610d79 0x5c1be845b000e)))) (q (q (q (w 0x5ac1e086fb003a 0x1d3a00ec00907b6 0xdf422d804185de 0x16ac02985b28093) (w 0x103c024856f003a 0xc5c0e684ef083e 0x3c2bd858b0012 0xcc2bb401d8056)) (q (w 0x742d0801b0276 0x6e0f6800f0056 0x6c2c5803f00e5 0xf42c5401d8012) (w 0xdbc26a80c1075e 0x30402b830f023e 0x3c00e85a10af6 0x70a00ec0090036))) (q (q (w 0xae04084010586 0x19042f5812f0349 0x12f424880770512 0x29c39581b101da) (w 0x123c02a80690242 0xdfc11e837b0156 0xce05e80b90182 0x97c360860d0de1)) (q (w 0x162a01fc01704aa 0xce06085a10066 0x15ec019813304c9 0x942d840338042) (w 0x6e423883a5026a 0xdf422d81570af6 0x1bf2012c37b091e 0xf2c2ab804986c2))))) (q (q (q (q (w 0x15dc0348489050a 0xe92025c1570042 0x12c0dc847105de 0x116c1c4845f02ae) (w 0x941bd848f06fa 0x9601080330b66 0x9a025c0210af5 0xd12026c0c10042)) (q (w 0x5c1b080490762 0x1684026804a8093 0xde42b780250142 0xb3a012c0330042) (w 0x1361f483e505d2 0xb3c26380670005 0xfa41f286a705d2 0x116c0dc85ab06e6))) (q (q (w 0x3b4019837d0a0a 0xf42d0404f81d6 0xde4010804f0142 0x12c1b784d50b66) (w 0xdcc2d5403d8066 0x56c00184c7009a 0x8405081b9047e 0x2f42d0837d0a0a)) (q (w 0xe35183af0172 0x117c2d98379007a 0xf6019804b0712 0x1e3c20584010fd5) (w 0x7ec163843307ea 0x1240c2823906c2 0x13bc1bc80210772 0x5c07180330702)))) (q (q (q (w 0xe2422f803d0006 0x16cc01983790096 0x960168003804a 0x1324026857506e9) (w 0xeb4075872b09be 0xedc06080bd0a0a 0xdf422d81b90006 0x15bc09080250ade)) (q (w 0x32c1db4003804a 0x15bc001812101c6 0x1aa001c04b004a 0xc2c540258a26) (w 0xe422a815c8007 0x2e405e8115003e 0xb600b8526803f 0x1e12019c0170e7d))) (q (q (w 0x5c3b54039802e 0x12600b82f0807b 0x9f2008c0170021 0x5c13f404b802e) (w 0x13e00b809c809b 0x58a029c01709ed 0x5c1c14055802e 0x15e0708460802f)) (q (w 0x15ba02dc1670add 0x31c2b7405f87de 0x1963b6856e80c3 0x15ba027c183009d) (w 0xd8c2b740678292 0x9e0c1802680d7 0x22011c1830045 0x1042c540098006)))))) (q (q (q (q (q (w 0x1061bd849f03a2 0x542d080570b55 0x744020820506e2 0x2406e837d09c2) (w 0x1060018596802b 0x54039401b8036 0x16c200ac58b0082 0x3e400a405783b2)) (q (w 0x1b612780da802b 0x16aa00dc0030035 0x7440154073813e 0xc00e402b8036) (w 0x540158379003b 0x1682004c0410012 0x6c0e880a100ae 0xc2c00a83790012))) (q (q (w 0xdbc25480410b16 0x89a004c041003a 0x1a140ea819f0366 0x561bd849f0efa) (w 0x1e6c34282230709 0xdf4270836f0952 0x76128806c8037 0x102004c0090af5)) (q (w 0xe0018009001e 0x16c2004c3a70045 0x7cc001400f808a 0xae2a380028047) (w 0xa020c0030892 0xab42be40458892 0x1cc01485890872 0xdbc26a857b0b76)))) (q (q (q (w 0xf8a02bc37b0bc6 0xf41638073081a 0x16e402b856301ee 0x55402d80030b66) (w 0x129400140578006 0x6cc18c85fe80b7 0x1bc13a81910742 0x16ac2dd8073008e)) (q (w 0x138c1b784d50af6 0x16e41be85050716 0x10402b805b0ac6 0x3dc112404781ba) (w 0x1742cb879b07da 0x12a40208057008e 0x10600180dd06de 0x84c02f83e10079))) (q (q (w 0x7ac2a7403d8006 0x38c1d7857b0166 0x10406e802b007a 0x11e0b280028083) (w 0xa02bc16d0005 0x3dc001405b81f6 0x17e103800280bb 0xa036c20d0005)) (q (w 0x83c00140778422 0x1ee109800280f3 0xa03ec02301dd 0x8a4001407f845a) (w 0x21611880028103 0xa044c22f0005 0x1bb400140918412 0xb601680028127))))) (q (q (q (q (w 0xa04ac6e50005 0x8c22840398072 0x2660548002812f 0xa04ec2cd0005) (w 0x14c001409f8932 0x19e033800280a7 0xa050c4470005 0x121400140a387da)) (q (w 0x2ae0a380028153 0xa058c3310005 0x1400140b5826e 0xe1408002800b) (w 0x5200fc023003d 0x12341f440158046 0x8e05c808d011e 0x165c2dd87bd0ac5))) (q (q (w 0xac022803d00ba 0x135201ec0dd0082 0x1060a58315020a 0x1042d7847b06c9) (w 0xf400240418e42 0x1e6c0408596807b 0xdbc2548077042a 0x11407186a2808b)) (q (w 0x16841bd857b0bc6 0x46201ec02b007a 0x1161bd85e300b2 0x21403587210205) (w 0x2c0be806500c2 0x1b403d8067006a 0xd601e802b013e 0x1dc10a877d0b2d)))) (q (q (q (w 0x10d414940598042 0xd2c0ce817b0486 0x1c84022840901ae 0x17c058817d00d6) (w 0x12a402c80e300b6 0xac04f802106de 0xae072803d006a 0xd61c484c30565)) (q (w 0xac06f80470945 0x24c02980a2807b 0x18c2cb403d807a 0xb8400f8118808b) (w 0xf4022802a803f 0x7e034801e808b 0x1e00380470145 0x8c05e82210c75))) (q (q (w 0x1a14013877d033e 0xfc42818013002a 0x165c00385b3039a 0x107c2bd85ab05de) (w 0x7a003c03d0056 0x1cc00d4013875a 0x165c2ce845f0026 0x15ec2d585bb05de)) (q (w 0x103c01e802b000e 0x13141674007808a 0xb9413883a309ca 0x74c33d82c10816) (w 0xfdc1b7850b025e 0x18ec0a982c08027 0x4c190818d031e 0x5604080788027)))))))) (q (q (q (q (q (q (w 0x1e0158071000d 0x1cc200dc0690055 0x56422a85970642 0x2e424f818f031a) (w 0xdec24782e1017a 0xfc015401f8056 0xcac17685b88047 0xe5c3c8839d061e)) (q (w 0x7c096854f0046 0x2cc05683890986 0xdec2f1811901c6 0x16cc17080c10b42) (w 0xf840048032803f 0x1fc04a80a901e2 0x4642d080e3003e 0xdec17085e30182))) (q (q (w 0x1c00d82370056 0x6e00380f90af6 0x7e1478057078d 0x25a013c0f9000d) (w 0x95436082870d06 0x16cc2a7832b0f22 0x2f405980b9015a 0x14c0e380148067)) (q (w 0x12bc26180330b2e 0x16842dd811901c6 0xb841c4845f0e2e 0xac00d802706f6) (w 0x4a00ac02b00d2 0x16ec2d985b9081a 0xdfc1b7850b093e 0x2f405c837b091e)))) (q (q (q (w 0xe2422f871705c2 0x1c00a80690056 0x15ec01580270036 0x7c0bf8076800f) (w 0x2a009c05b00ae 0x1bec20280550006 0xac02783170122 0x27200ac00701f2)) (q (w 0x13420e86fb0516 0x4c00580cf0092 0x3e400a802b009e 0x11c05a4013800e) (w 0x56015812101c6 0x6e38683fb0051 0x12bc2dd85b90d0a 0x165c1c4837b09b2))) (q (q (w 0xac0108013002a 0xec0124013800e 0x16ac32380a70232 0x117c26180690b42) (w 0x4c07c802b0712 0xdc09580548027 0x214001801d0c1a 0xac06f84a30012)) (q (w 0x4c003802f046e 0x1e4418782b48007 0xdbc28584c30046 0x38c17080ad0d0a) (w 0xe2426c82750242 0x10a004c37f0056 0xdfc00485a1048e 0x262dc80210b2e))))) (q (q (q (q (w 0x112c30983190639 0x1cc00880f3001a 0x142c04582750012 0x29c170812109b2) (w 0xc2dc838906de 0xac00380690b66 0xc7c00c40038026 0x7a404140098786)) (q (w 0x22402882d30222 0xb6c1a583350072 0x38c004845907fa 0x1e6c25485c10232) (w 0x842cb819f0caa 0x1374037851d0056 0x1bc004400d8b76 0x24387800c8013))) (q (q (w 0x165c0cf85bb09ba 0x63a006c02b0042 0x1f40aa8001027a 0x11bc24081d1013e) (w 0x88c04587310e5a 0x1e6c14d811b0232 0x12bc24785e30d06 0x67c1bf85bb001a)) (q (w 0x601580210b2e 0x137400484bf0149 0x16ec0158001084e 0x45a000c0210b2e) (w 0x117c071804b0062 0x29c09084d500a6 0x1a42d0836f0712 0x2bc03a40098b76)))) (q (q (q (w 0x4842a784d901e6 0x7a41c480a705c2 0x16ec015800100e6 0x136400d40018b66) (w 0xdec1c48685095e 0x165c00480010b72 0x8400180690b76 0x6009802b000e)) (q (w 0x408c80e30141 0xaa001c02b00d2 0x40024007876e 0x2424d80068013) (w 0xe2422f8002800f 0x140554007800e 0x21c2d040058002 0x362bd802b0012))) (q (q (w 0xe00684d70005 0x3606482630e01 0x1a002c0050005 0x262008c00303d6) (w 0x4e00380030246 0x2c01682830069 0x14c003816f001a 0x1c84015806901f2)) (q (w 0x4404d80010026 0xd5416b40018026 0x1c5c2e084d50ac6 0xb1c00b400780d2) (w 0x1a4003804100ba 0x8401580130e42 0x3c2bd80010006 0x242d08011000a)))))) (w 0x400180210026 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h48 h55 h56 h59 h61 h79 h86 h92 h95 h97 h103 h109 h112 h120 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569561 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1471 u31 31) u61 61),Z2992,(R u1 Z8 1)⟩,⟨Z403,(R u98 Z1840 98),Z3493,Z403⟩,⟨Z690,(R (R Z2195 u47 47) u59 59),Z3830,Z690⟩,⟨(R u86 Z1126 86),Z2610,Z4049,(R u86 Z1126 86)⟩⟩,⟨⟨(R u65 Z127 65),Z1512,Z3195,(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R u98 Z1936 98),Z3591,(R u65 Z450 65)⟩,⟨Z817,(R u48 Z2242 48),Z3881,Z817⟩,⟨Z1190,Z2656,(R (R Z4120 u56 56) u120 120),Z1190⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1630 u16 16) u31 31),(R u63 (R u48 Z3267 48) 63),(R u65 Z232 65)⟩,⟨(R u15 Z531 15),(R u48 Z2026 48),Z3684,(R u15 Z531 15)⟩,⟨Z961,(R (R u109 Z2323 109) u125 125),Z3918,Z961⟩,⟨Z1280,(R Z2747 u125 125),Z1280,Z1280⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1781,Z3339,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u92 Z605 92),(R u109 Z2109 109),Z3787,(R u92 Z605 92)⟩,⟨(R u86 Z1053 86),(R u109 Z2365 109),Z3956,(R u86 Z1053 86)⟩,⟨(R u92 Z1375 92),Z2912,(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1481,(R (R Z3015 u90 90) u114 114),(R u65 Z28 65)⟩,⟨(R u1 Z411 1),(R (R Z1877 u33 33) u45 45),Z3524,(R u1 Z411 1)⟩,⟨Z718,(R Z2219 u123 123),Z3854,Z718⟩,⟨(R (R Z1151 u31 31) u55 55),Z2621,Z4060,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z165 u2 2),(R u86 Z1528 86),Z3220,(R Z165 u2 2)⟩,⟨Z498,(R u98 Z1948 98),Z3614,Z498⟩,⟨(R (R Z827 u79 79) u112 112),Z2258,Z3885,(R (R Z827 u79 79) u112 112)⟩,⟨(R u86 Z1211 86),(R (R (R Z2696 u84 84) u114 114) u120 120),Z4153,(R u86 Z1211 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1656 u95 95) u128 128),(R u63 (R u48 Z3274 48) 63),(R u65 Z239 65)⟩,⟨Z547,Z2067,Z3706,Z547⟩,⟨(R (R Z966 u81 81) u84 84),(R (R u109 Z2328 109) u125 125),Z3929,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2752 u125 125),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1799,Z3434,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z621 15),(R u34 Z2125 34),Z3799,(R u15 Z621 15)⟩,⟨Z1064,(R u127 (R u109 Z2420 109) 127),Z3960,Z1064⟩,⟨(R u92 Z1430 92),(R (R Z2938 u59 59) u61 61),(R u92 Z1430 92),(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1497 u95 95) u125 125),(R (R Z3093 u28 28) u59 59),(R u1 Z99 1)⟩,⟨(R u1 Z423 1),(R (R Z1901 u97 97) u103 103),Z3545,(R u1 Z423 1)⟩,⟨Z722,(R u48 Z2224 48),Z3864,Z722⟩,⟨Z1156,Z2639,Z4064,Z1156⟩⟩,⟨⟨Z194,(R u86 Z1535 86),(R (R Z3225 u125 125) u128 128),Z194⟩,⟨(R u15 Z517 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3620,(R u15 Z517 15)⟩,⟨Z926,(R Z2275 u112 112),Z3902,Z926⟩,⟨Z1236,(R (R Z2724 u55 55) u61 61),Z4157,Z1236⟩⟩,⟨⟨(R u86 Z287 86),(R u98 Z1739 98),Z3321,(R u86 Z287 86)⟩,⟨(R Z559 u79 79),(R (R Z2089 u33 33) u45 45),Z3745,(R Z559 u79 79)⟩,⟨(R u18 Z982 18),(R u48 Z2343 48),Z3937,(R u18 Z982 18)⟩,⟨Z1341,Z2787,Z1341,Z1341⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u34 Z1813 34),Z3460,(R (R Z352 u79 79) u103 103)⟩,⟨(R u109 Z651 109),(R u98 Z2151 98),Z3806,(R u109 Z651 109)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2488,Z4034,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u92 (R (R Z1446 u84 84) u90 90) 92),(R (R Z2961 u123 123) u125 125),(R u92 (R (R Z1446 u84 84) u90 90) 92),(R u92 (R (R Z1446 u84 84) u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1503,(R u92 Z3113 92),(R u65 Z117 65)⟩,⟨(R u65 Z443 65),(R u34 Z1916 34),Z3575,(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u48 Z2235 48),Z3874,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1180 u95 95),(R Z2645 u123 123),Z4077,(R Z1180 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1542,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u1 Z211 1)⟩,⟨(R u15 Z524 15),Z2011,Z3641,(R u15 Z524 15)⟩,⟨Z937,(R u109 Z2309 109),(R (R Z3914 u56 56) u120 120),Z937⟩,⟨Z1248,Z2730,(R (R Z4163 u56 56) u120 120),Z1248⟩⟩,⟨⟨Z300,(R u39 Z1763 39),Z3328,Z300⟩,⟨(R (R Z590 u16 16) u28 28),(R u109 Z2097 109),Z3762,(R (R Z590 u16 16) u28 28)⟩,⟨Z1039,(R u109 Z2361 109),Z3945,Z1039⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R u127 Z2843 127),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z381,(R u98 Z1836 98),Z3465,Z381⟩,⟨(R u109 Z663 109),Z2170,Z3813,(R u109 Z663 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4045,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1455,Z2968,Z1455,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1473 u31 31) u61 61),Z2997,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z404,Z1852,Z3495,Z404⟩,⟨Z701,(R (R Z2196 u47 47) u59 59),Z3835,Z701⟩,⟨Z1129,(R (R Z2615 u55 55) u59 59),Z4050,Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1513,Z3196,(R u65 Z128 65)⟩,⟨(R u65 Z452 65),(R u98 Z1937 98),Z3596,(R u65 Z452 65)⟩,⟨Z820,Z2252,Z3882,Z820⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z2670 u50 50) u56 56),Z4121,(R (R Z1205 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1631 u16 16) u28 28) u31 31),(R u63 Z3268 63),(R u65 Z233 65)⟩,⟨Z541,(R u48 Z2029 48),Z3686,Z541⟩,⟨Z962,(R (R u109 Z2325 109) u125 125),Z3923,Z962⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2748 u125 125),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u39 Z316 39),Z1792,Z3341,(R u39 Z316 39)⟩,⟨Z618,(R Z2114 u97 97),Z3789,Z618⟩,⟨(R u86 Z1057 86),Z2374,(R (R Z3957 u56 56) u120 120),(R u86 Z1057 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1490,(R (R Z3016 u90 90) u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z417 1),(R u109 Z1886 109),Z3536,(R u1 Z417 1)⟩,⟨Z719,(R Z2221 u123 123),Z3858,Z719⟩,⟨(R (R Z1153 u31 31) u55 55),Z2623,(R (R Z4061 u56 56) u120 120),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z172,Z1529,Z3222,Z172⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1949 98),Z3616,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2259,Z3886,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1216,(R (R (R Z2699 u84 84) u114 114) u120 120),(R (R Z4154 u56 56) u120 120),Z1216⟩⟩,⟨⟨Z275,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3317,Z275⟩,⟨Z548,Z2074,Z3716,Z548⟩,⟨(R (R Z967 u81 81) u84 84),Z2329,Z3934,(R (R Z967 u81 81) u84 84)⟩,⟨(R u18 Z1293 18),Z2753,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z329,(R u34 Z1800 34),Z3439,Z329⟩,⟨(R u15 Z630 15),(R u34 Z2134 34),Z3800,(R u15 Z630 15)⟩,⟨Z1065,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z4017,Z1065⟩,⟨(R u92 Z1439 92),Z2948,(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1499 u95 95) u125 125),(R (R Z3094 u28 28) u59 59),(R u1 Z101 1)⟩,⟨(R u1 Z424 1),(R u34 Z1906 34),Z3546,(R u1 Z424 1)⟩,⟨Z723,(R u48 Z2228 48),Z3866,Z723⟩,⟨(R Z1176 u95 95),(R Z2641 u123 123),Z4068,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z205 1),Z1536,(R (R Z3226 u125 125) u128 128),(R u1 Z205 1)⟩,⟨(R u15 Z518 15),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3632,(R u15 Z518 15)⟩,⟨Z934,(R u109 Z2303 109),Z3903,Z934⟩,⟨Z1239,(R Z2725 u61 61),(R (R Z4158 u56 56) u120 120),Z1239⟩⟩,⟨⟨Z288,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3323,Z288⟩,⟨(R Z560 u79 79),(R u109 Z2091 109),Z3756,(R Z560 u79 79)⟩,⟨(R u18 Z983 18),(R u48 Z2344 48),Z3938,(R u18 Z983 18)⟩,⟨Z1355,(R u86 Z2788 86),Z1355,Z1355⟩⟩,⟨⟨Z353,(R u98 Z1826 98),Z3462,Z353⟩,⟨Z652,(R u98 Z2154 98),Z3809,Z652⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2499,Z4035,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1447,(R (R Z2964 u123 123) u125 125),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1504,(R u92 Z3117 92),(R u65 Z118 65)⟩,⟨(R u65 Z446 65),(R u34 Z1917 34),Z3577,(R u65 Z446 65)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u48 Z2236 48),Z3875,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1181 u95 95),(R Z2646 u123 123),Z4078,(R Z1181 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),(R u86 Z1546 86),(R u127 Z3260 127),(R u1 Z212 1)⟩,⟨(R u15 Z525 15),(R u48 (R u39 Z2013 39) 48),Z3644,(R u15 Z525 15)⟩,⟨(R Z940 u17 17),(R u109 Z2313 109),Z3915,(R Z940 u17 17)⟩,⟨Z1273,Z2732,(R (R Z4164 u56 56) u120 120),Z1273⟩⟩,⟨⟨(R u15 Z305 15),(R u39 Z1764 39),Z3333,(R u15 Z305 15)⟩,⟨(R u92 Z594 92),(R u109 Z2102 109),Z3763,(R u92 Z594 92)⟩,⟨Z1043,(R u109 Z2362 109),Z3946,Z1043⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 Z2847 127),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z400,(R u98 Z1837 98),Z3467,Z400⟩,⟨(R u109 Z664 109),Z2179,Z3816,(R u109 Z664 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4046 u56 56) u120 120),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1464,Z2969,Z1464,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1478,Z3003,(R u65 Z24 65)⟩,⟨Z405,(R u39 Z1855 39),Z3496,Z405⟩,⟨Z712,Z2200,Z3837,Z712⟩,⟨Z1132,(R (R Z2616 u55 55) u59 59),Z4054,Z1132⟩⟩,⟨⟨(R u65 Z129 65),Z1516,(R Z3198 u61 61),(R u65 Z129 65)⟩,⟨Z455,(R u98 Z1938 98),Z3602,Z455⟩,⟨(R (R Z825 u79 79) u112 112),Z2253,Z3883,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R Z2673 u50 50) u56 56),Z4122,(R (R Z1208 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1643 92),(R u63 (R u48 Z3270 48) 63),(R u65 Z237 65)⟩,⟨Z542,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3697,Z542⟩,⟨Z963,(R (R u109 Z2326 109) u125 125),Z3924,Z963⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2750 u125 125),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1794 u97 97) u103 103),Z3352,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z619 15),(R u34 Z2119 34),Z3793,(R u15 Z619 15)⟩,⟨(R u86 Z1058 86),Z2375,Z3958,(R u86 Z1058 86)⟩,⟨(R u92 Z1426 92),(R (R Z2934 u59 59) u61 61),(R u92 Z1426 92),(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1495 u95 95) u125 125),(R (R Z3017 u90 90) u114 114),Z88⟩,⟨(R u1 Z420 1),(R u109 Z1887 109),Z3540,(R u1 Z420 1)⟩,⟨Z720,(R Z2222 u123 123),Z3860,Z720⟩,⟨(R (R Z1154 u31 31) u55 55),Z2632,Z4062,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z185,Z1530,Z3223,Z185⟩,⟨Z512,(R u39 Z1962 39),Z3618,Z512⟩,⟨Z917,Z2265,Z3896,Z917⟩,⟨(R u86 Z1222 86),Z2700,Z4155,(R u86 Z1222 86)⟩⟩,⟨⟨(R u86 Z276 86),(R u98 Z1735 98),Z3318,(R u86 Z276 86)⟩,⟨Z554,Z2080,Z3719,Z554⟩,⟨(R u18 Z971 18),(R u48 Z2341 48),Z3935,(R u18 Z971 18)⟩,⟨(R u18 Z1305 18),(R (R (R Z2776 u22 22) u50 50) u56 56),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨Z332,(R u34 Z1802 34),Z3445,Z332⟩,⟨(R u15 Z632 15),(R u98 Z2145 98),Z3801,(R u15 Z632 15)⟩,⟨Z1069,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z4018,Z1069⟩,⟨(R u92 (R (R Z1442 u84 84) u90 90) 92),(R (R Z2959 u123 123) u125 125),(R u92 (R (R Z1442 u84 84) u90 90) 92),(R u92 (R (R Z1442 u84 84) u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,(R (R Z3096 u28 28) u59 59),(R u1 Z102 1)⟩,⟨(R u65 Z440 65),(R u34 Z1910 34),Z3572,(R u65 Z440 65)⟩,⟨(R u15 Z735 15),(R u48 Z2229 48),Z3868,(R u15 Z735 15)⟩,⟨(R Z1177 u95 95),(R Z2642 u123 123),Z4073,(R Z1177 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),(R u86 Z1540 86),(R (R Z3227 u125 125) u128 128),(R u1 Z206 1)⟩,⟨(R u15 Z519 15),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3635,(R u15 Z519 15)⟩,⟨Z935,(R u109 Z2306 109),Z3907,Z935⟩,⟨Z1245,(R (R Z2726 u55 55) u61 61),Z4159,Z1245⟩⟩,⟨⟨(R u86 Z289 86),Z1746,Z3325,(R u86 Z289 86)⟩,⟨Z565,Z2093,Z3758,Z565⟩,⟨Z1023,(R u48 Z2345 48),Z3939,Z1023⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R u86 Z2789 86),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z375 u16 16),(R u98 Z1827 98),Z3463,(R Z375 u16 16)⟩,⟨(R u109 Z653 109),(R u98 Z2157 98),Z3810,(R u109 Z653 109)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4039,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1452,Z2965,Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1506,(R (R Z3118 u123 123) u128 128),(R u65 Z125 65)⟩,⟨(R u65 Z447 65),(R u34 Z1923 34),Z3578,(R u65 Z447 65)⟩,⟨Z814,(R u48 Z2240 48),Z3879,Z814⟩,⟨Z1182,Z2647,Z4118,Z1182⟩⟩,⟨⟨(R u65 Z225 65),Z1606,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z225 65)⟩,⟨(R u15 Z529 15),(R u48 (R u39 Z2016 39) 48),Z3670,(R u15 Z529 15)⟩,⟨(R Z941 u17 17),(R u109 Z2315 109),Z3916,(R Z941 u17 17)⟩,⟨Z1274,Z2738,Z4167,Z1274⟩⟩,⟨⟨(R u15 Z308 15),(R Z1770 u33 33),Z3335,(R u15 Z308 15)⟩,⟨(R u92 Z597 92),(R u109 Z2103 109),Z3764,(R u92 Z597 92)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u109 Z2363 109),Z3950,(R (R Z1048 u17 17) u22 22)⟩,⟨(R u92 Z1369 92),(R u127 Z2850 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩,⟨⟨Z401,(R u98 Z1838 98),Z3488,Z401⟩,⟨(R Z665 u79 79),(R (R Z2191 u47 47) u59 59),Z3817,(R Z665 u79 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4047,(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2972,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1479,(R (R Z3013 u90 90) u114 114),(R u65 Z25 65)⟩,⟨Z406,(R u39 Z1868 39),Z3498,Z406⟩,⟨Z713,(R Z2217 u123 123),Z3849,Z713⟩,⟨Z1135,(R (R Z2620 u55 55) u59 59),Z4059,Z1135⟩⟩,⟨⟨(R u65 Z130 65),(R Z1525 u22 22),(R Z3200 u61 61),(R u65 Z130 65)⟩,⟨Z486,(R u98 Z1942 98),Z3613,Z486⟩,⟨(R (R Z826 u79 79) u112 112),Z2257,Z3884,(R (R Z826 u79 79) u112 112)⟩,⟨(R u86 Z1210 86),Z2681,Z4123,(R u86 Z1210 86)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1649 92),(R u63 Z3271 63),(R u65 Z238 65)⟩,⟨Z546,Z2064,Z3703,Z546⟩,⟨(R (R Z964 u81 81) u84 84),(R (R u109 Z2327 109) u125 125),Z3925,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2751 u125 125),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1795 u97 97) u103 103),Z3399,(R u39 Z319 39)⟩,⟨(R u15 Z620 15),(R u34 Z2122 34),Z3794,(R u15 Z620 15)⟩,⟨Z1063,(R Z2381 u112 112),Z3959,Z1063⟩,⟨(R u92 Z1427 92),(R (R Z2935 u59 59) u61 61),(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1496 u95 95) u125 125),Z3071,(R u1 Z89 1)⟩,⟨(R u1 Z421 1),(R u109 Z1898 109),Z3543,(R u1 Z421 1)⟩,⟨Z721,Z2223,Z3861,Z721⟩,⟨(R (R Z1155 u31 31) u55 55),Z2633,Z4063,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u86 Z1534 86),(R (R Z3224 u125 125) u128 128),(R (R Z191 u66 66) u84 84)⟩,⟨(R u15 Z513 15),(R u39 Z1965 39),Z3619,(R u15 Z513 15)⟩,⟨Z922,Z2269,Z3901,Z922⟩,⟨Z1235,(R (R Z2722 u55 55) u61 61),Z4156,Z1235⟩⟩,⟨⟨(R u86 Z281 86),(R u98 Z1736 98),Z3319,(R u86 Z281 86)⟩,⟨Z558,(R (R Z2086 u33 33) u45 45),Z3722,Z558⟩,⟨(R u18 Z974 18),(R u48 Z2342 48),(R (R Z3936 u56 56) u120 120),(R u18 Z974 18)⟩,⟨(R u18 Z1306 18),(R (R (R Z2779 u22 22) u50 50) u56 56),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 Z1811 34),Z3447,(R (R Z348 u79 79) u103 103)⟩,⟨(R Z643 u45 45),(R u98 Z2148 98),Z3803,(R Z643 u45 45)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u48 (R (R Z2460 u16 16) u47 47) 48),(R (R Z4030 u56 56) u120 120),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u92 (R (R Z1444 u84 84) u90 90) 92),(R (R Z2960 u123 123) u125 125),(R u92 (R (R Z1444 u84 84) u90 90) 92),(R u92 (R (R Z1444 u84 84) u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1501,(R u92 Z3112 92),(R u65 Z115 65)⟩,⟨(R u65 Z441 65),(R u34 Z1911 34),Z3574,(R u65 Z441 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u48 Z2230 48),Z3873,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1179 u95 95),(R Z2644 u123 123),(R (R Z4075 u56 56) u120 120),(R Z1179 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u86 Z1541 86),(R Z3228 u125 125),(R u1 Z207 1)⟩,⟨Z522,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3639,Z522⟩,⟨Z936,(R u109 Z2307 109),Z3912,Z936⟩,⟨Z1247,Z2729,(R (R Z4162 u56 56) u120 120),Z1247⟩⟩,⟨⟨(R Z295 u66 66),(R u39 Z1751 39),Z3327,(R Z295 u66 66)⟩,⟨(R (R Z588 u16 16) u28 28),(R u109 Z2096 109),Z3760,(R (R Z588 u16 16) u28 28)⟩,⟨Z1038,(R Z2354 u45 45),Z3944,Z1038⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R u86 Z2799 86),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1828 98),Z3464,(R Z377 u16 16)⟩,⟨(R u109 Z654 109),(R u98 Z2160 98),Z3811,(R u109 Z654 109)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2525,Z4044,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1453,Z2966,Z1453,Z1453⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1507,Z3177,(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R u98 Z1932 98),Z3579,(R u65 Z449 65)⟩,⟨Z815,(R u48 Z2241 48),Z3880,Z815⟩,⟨Z1187,Z2655,Z4119,Z1187⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1629 u16 16) u28 28) u31 31),(R u63 Z3265 63),(R u65 Z231 65)⟩,⟨(R u15 Z530 15),(R u48 (R u39 Z2020 39) 48),Z3680,(R u15 Z530 15)⟩,⟨Z960,(R u109 Z2317 109),Z3917,Z960⟩,⟨Z1277,Z2745,Z1277,Z1277⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1780,Z3337,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u92 Z603 92),Z2106,Z3774,(R u92 Z603 92)⟩,⟨(R u86 Z1051 86),(R u109 Z2364 109),Z3955,(R u86 Z1051 86)⟩,⟨(R u92 Z1370 92),(R (R Z2855 u103 103) u120 120),(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩,⟨⟨Z402,(R u98 Z1839 98),Z3489,Z402⟩,⟨Z671,(R (R Z2193 u47 47) u59 59),Z3823,Z671⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2594,Z4048,(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2991 u50 50),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
