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
private def s2569560 : Store4 := (node (node (node (node (node (lf 90119) (lf 16711606425) (lf 3293443) (lf 90119)) (node (lf 7674638256168252850316) (lf 117661167575174) (lf 102264245534736) (lf 7674638256168252850316)) (node (lf 846764701413228684) (lf 14899888330) (lf 117659421818926) (lf 846764701413228684)) (node (lf 1548429) (lf 1071985919098699946) (lf 1548429) (lf 1548429))) (node (node (lf 11208302727) (lf 103366643826858) (lf 3162411) (lf 11208302727)) (node (lf 116558434312338) (lf 128656552321162) (lf 10201096216) (lf 116558434312338)) (node (lf 352291) (lf 133606435250403) (lf 105565599039546) (lf 352291)) (node (lf 1071953480082866318) (lf 884784) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 5033385995) (lf 106115557187741) (lf 3162443) (lf 5033385995)) (node (lf 118207768879251) (lf 1522279351784587282) (lf 10469810204) (lf 118207768879251)) (node (lf 100067236438150) (lf 131407143297191) (lf 14362001475) (lf 100067236438150)) (node (lf 1466419) (lf 68727329415221) (lf 1466419) (lf 1466419))) (node (node (lf 25840603766799) (lf 614467) (lf 3309929) (lf 25840603766799)) (node (lf 32437673615379) (lf 118211661586583) (lf 16643981342) (lf 32437673615379)) (node (lf 12550791339) (lf 16644907208) (lf 136354877866086) (lf 12550791339)) (node (lf 133053390676114) (lf 2072701) (lf 133053390676114) (lf 133053390676114)))) (node (node (node (lf 1204363) (lf 16644571288) (lf 3162391) (lf 1204363)) (node (lf 3422773267) (lf 860233) (lf 126453501706256) (lf 3422773267)) (node (lf 2080587798) (lf 14094516378) (lf 133052584837166) (lf 2080587798)) (node (lf 26941189349415) (lf 8389501005) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 11208417415) (lf 1548349) (lf 3178801) (lf 11208417415)) (node (lf 30238650343447) (lf 630797) (lf 128653061865496) (lf 30238650343447)) (node (lf 1368103) (lf 827491) (lf 128655343566906) (lf 1368103)) (node (lf 35737416622121) (lf 63779392733266) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13624270987) (lf 12953559197) (lf 3162451) (lf 13624270987)) (node (lf 118209782145171) (lf 14430134419) (lf 136349911810076) (lf 118209782145171)) (node (lf 3288670247) (lf 1071984270166769830) (lf 126458199326806) (lf 3288670247)) (node (lf 32439284424723) (lf 139104933028083) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 2080497675) (lf 1459221259950293058) (lf 3285391) (lf 2080497675)) (node (lf 10537361555) (lf 122060220711062) (lf 12482723875) (lf 10537361555)) (node (lf 15772115115) (lf 58830516477995) (lf 138554169589866) (lf 15772115115)) (node (lf 1499191) (lf 16980541676) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2617319431) (lf 33539064422427) (lf 3227941) (lf 2617319431)) (node (lf 12013707411) (lf 15638012041) (lf 138548129792016) (lf 12013707411)) (node (lf 88521223381137) (lf 1024029) (lf 105565330604086) (lf 88521223381137)) (node (lf 26391433527310) (lf 15906726093) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 22541129293831) (lf 33539064504349) (lf 3350935) (lf 22541129293831)) (node (lf 47830836371475) (lf 5033746447) (lf 10469228572) (lf 47830836371475)) (node (lf 56628540203047) (lf 1892455) (lf 12885450816) (lf 56628540203047)) (node (lf 4362477609) (lf 134706483716275) (lf 4362477609) (lf 4362477609))) (node (node (lf 86321394720907) (lf 1581121) (lf 3211609) (lf 86321394720907)) (node (lf 10268893333) (lf 16443416787) (lf 12214255646) (lf 10268893333)) (node (lf 1400875) (lf 7047274569) (lf 138552827412566) (lf 1400875)) (node (lf 92484965266054652776169490) (lf 136355885498580) (lf 92484965266054652776169490) (lf 92484965266054652776169490))) (node (node (lf 3154370575) (lf 1630279) (lf 3252619) (lf 3154370575)) (node (lf 12550627475) (lf 712729) (lf 15704342563) (lf 12550627475)) (node (lf 129204361715851) (lf 58830449360938) (lf 129204361715851) (lf 129204361715851)) (node (lf 3691298838) (lf 139104597409980) (lf 3691298838) (lf 3691298838)))) (node (node (node (lf 2617434119) (lf 32989308600346) (lf 3162407) (lf 2617434119)) (node (lf 12013756563) (lf 12175328511995280900106) (lf 95667712540696) (lf 12013756563)) (node (lf 88521156264080) (lf 63229100089443) (lf 128655075131446) (lf 88521156264080)) (node (lf 97318524477583) (lf 16040911023) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 1812062219) (lf 68723839311925) (lf 3293509) (lf 1812062219)) (node (lf 47832447049751) (lf 4966629390) (lf 102265050841116) (lf 47832447049751)) (node (lf 100617059360903) (lf 57181517660198) (lf 128655746220096) (lf 100617059360903)) (node (lf 12953460911) (lf 133605831098546) (lf 12953460911) (lf 12953460911))) (node (node (lf 1171471) (lf 532528) (lf 3162467) (lf 1171471)) (node (lf 17044376608779) (lf 5839151127) (lf 827422) (lf 17044376608779)) (node (lf 58827831861259) (lf 8121032745) (lf 16643981413) (lf 58827831861259)) (node (lf 133603213598867) (lf 8121131113) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 9346788458504) (lf 98531217821732469624815622) (lf 85771570872336) (lf 9346788458504)) (node (lf 1946378253) (lf 1549304248285069336) (lf 100067235512366) (lf 1946378253)) (node (lf 1400973) (lf 1071986469458690250) (lf 1400973) (lf 1400973)) (node (lf 12282290327) (lf 3187075) (lf 12282290327) (lf 12282290327))))) (node (node (node (node (lf 9518817198302440800262) (lf 16711688345) (lf 3326211) (lf 9518817198302440800262)) (node (lf 1812127763) (lf 126457260597382) (lf 105562780467216) (lf 1812127763)) (node (lf 846763051944411276) (lf 122059885199514) (lf 11677769774) (lf 846763051944411276)) (node (lf 1941693) (lf 1941613) (lf 1941693) (lf 1941693))) (node (node (lf 10134610055) (lf 103366643826842) (lf 3195179) (lf 10134610055)) (node (lf 1237015) (lf 1679437) (lf 117657945423896) (lf 1237015)) (node (lf 417827) (lf 15705358563) (lf 117660227125306) (lf 417827)) (node (lf 1071953480082833550) (lf 852016) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 5033517067) (lf 139101174472891) (lf 3195211) (lf 5033517067)) (node (lf 100615582834823) (lf 14430150867) (lf 126454307012636) (lf 100615582834823)) (node (lf 126456052433063) (lf 1071984270166999238) (lf 16241279043) (lf 126456052433063)) (node (lf 32439284441139) (lf 68727597867061) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 2080514063) (lf 680003) (lf 3342697) (lf 2080514063)) (node (lf 32437673615371) (lf 122060220809414) (lf 16912449566) (lf 32437673615371)) (node (lf 11745452171) (lf 1925227) (lf 138553901154406) (lf 11745452171)) (node (lf 4094074931) (lf 8389566573) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 9799024774) (lf 1531963) (lf 3293463) (lf 9799024774)) (node (lf 5570256915) (lf 15638012103) (lf 128652524994576) (lf 5570256915)) (node (lf 2080587790) (lf 122059885199514) (lf 136351119769646) (lf 2080587790)) (node (lf 26941189316623) (lf 13429788191944845590604) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 13355901063) (lf 35738222026805) (lf 3244337) (lf 13355901063)) (node (lf 47830836387863) (lf 14027432139) (lf 133051108442136) (lf 47830836387863)) (node (lf 30239724216359) (lf 860261) (lf 133053390143546) (lf 30239724216359)) (node (lf 3288719401) (lf 63779392733234) (lf 3288719401) (lf 3288719401))) (node (node (lf 11476885643) (lf 16980123837) (lf 3277139) (lf 11476885643)) (node (lf 118209782145159) (lf 133605092909203) (lf 138548935098396) (lf 118209782145159)) (node (lf 7046766631) (lf 1071983720075411622) (lf 128657222615126) (lf 7046766631)) (node (lf 63225878470707) (lf 136905641320661) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 3154239499) (lf 1745097) (lf 3178869) (lf 3154239499)) (node (lf 102814874558603) (lf 999917328870719638) (lf 12885426211) (lf 102814874558603)) (node (lf 15771984011) (lf 59380809351242) (lf 136355683172466) (lf 15771984011)) (node (lf 30239992635415) (lf 139104597409980) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 1543626759) (lf 32439015923739) (lf 3260709) (lf 1543626759)) (node (lf 10403111059) (lf 1663051) (lf 85772107743256) (lf 10403111059)) (node (lf 106113677893785) (lf 191323345354780) (lf 117659958689846) (lf 106113677893785)) (node (lf 26391433494542) (lf 16980484301) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 9740205152083657170950) (lf 68723570860085) (lf 3178821) (lf 9740205152083657170950)) (node (lf 47832446984211) (lf 606278) (lf 10469269532) (lf 47832446984211)) (node (lf 88858040197222780681601030) (lf 57731273482311) (lf 117660629778496) (lf 88858040197222780681601030)) (node (lf 3288670225) (lf 134706483585203) (lf 3288670225) (lf 3288670225))) (node (node (lf 9731940491) (lf 4362567728) (lf 3244381) (lf 9731940491)) (node (lf 10805780629) (lf 16443416725) (lf 12482723870) (lf 10805780629)) (node (lf 32438747488267) (lf 7047274537) (lf 15435874405) (lf 32438747488267)) (node (lf 102816619585683) (lf 138554908754132) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 6912811079) (lf 3187075) (lf 96216999387275)) (node (lf 12550627467) (lf 991305) (lf 16241279011) (lf 12550627467)) (node (lf 129205167022219) (lf 131407546245323) (lf 129205167022219) (lf 129205167022219)) (node (lf 30239925518358) (lf 1958111) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 4764917767) (lf 32438948806682) (lf 3211559) (lf 4764917767)) (node (lf 14161240211) (lf 15772262603) (lf 100065759117336) (lf 14161240211)) (node (lf 105563922071704) (lf 106993846205060452603936802) (lf 133053121708086) (lf 105563922071704)) (node (lf 131403384971407) (lf 7315726385) (lf 131403384971407) (lf 131403384971407))) (node (node (lf 2885804043) (lf 68723839311901) (lf 3342661) (lf 2885804043)) (node (lf 47832446984199) (lf 1728595) (lf 105563585773596) (lf 47832446984199)) (node (lf 127005875364007) (lf 57181517430822) (lf 133053792796736) (lf 127005875364007)) (node (lf 11879702673) (lf 2007157) (lf 11879702673) (lf 11879702673))) (node (node (lf 17043571204107) (lf 12953460897) (lf 3309923) (lf 17043571204107)) (node (lf 32437673631771) (lf 5839052823) (lf 15435874334) (lf 32437673631771)) (node (lf 10994520702000933650442) (lf 108807751456828358694338600) (lf 16912449637) (lf 10994520702000933650442)) (node (lf 102266796662930) (lf 8121122920) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 26389420032012) (lf 127008023060679) (lf 9663922192) (lf 26389420032012)) (node (lf 4093878299) (lf 14967005387) (lf 102266258800686) (lf 4093878299)) (node (lf 1941675) (lf 1071986469458690218) (lf 1941675) (lf 1941675)) (node (lf 100617260679318) (lf 3195139) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1138823) (lf 12886392984) (lf 3350935) (lf 1138823)) (node (lf 3422740499) (lf 1646665) (lf 117657408552976) (lf 3422740499)) (node (lf 846764701413179532) (lf 14899888282) (lf 126455514972206) (lf 846764701413179532)) (node (lf 1941645) (lf 8389501035) (lf 1941645) (lf 1941645))) (node (node (lf 11208351879) (lf 103366643761306) (lf 3309867) (lf 11208351879)) (node (lf 17044108140563) (lf 630859) (lf 10201374744) (lf 17044108140563)) (node (lf 811043) (lf 16242229475) (lf 12483076154) (lf 811043)) (node (lf 1071952929991475342) (lf 1990771) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 10403045515) (lf 12685107357) (lf 3244363) (lf 10403045515)) (node (lf 118207768879239) (lf 16309199059) (lf 128653330300956) (lf 118207768879239)) (node (lf 126455515504774) (lf 1071984270166999206) (lf 16643981379) (lf 126455515504774)) (node (lf 63225610018867) (lf 13724936101522781798452) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 3154255887) (lf 811075) (lf 3178861) (lf 3154255887)) (node (lf 10404224881745549475850) (lf 122060220809366) (lf 11677319203) (lf 10404224881745549475850)) (node (lf 15772016811) (lf 59930565173323) (lf 133056611369066) (lf 15772016811)) (node (lf 7852171315) (lf 8389500989) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 1105927) (lf 33539064487979) (lf 3244315) (lf 1105927)) (node (lf 5570453523) (lf 15638077641) (lf 133050571571216) (lf 5570453523)) (node (lf 2080555022) (lf 1024077) (lf 138550143057966) (lf 2080555022)) (node (lf 25841409253391) (lf 139104127639757) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 13356032135) (lf 35738222026781) (lf 3326259) (lf 13356032135)) (node (lf 47832447000599) (lf 15906480331) (lf 136349643374616) (lf 47832447000599)) (node (lf 56628540153895) (lf 893029) (lf 136351925076026) (lf 56628540153895)) (node (lf 4362477615) (lf 63779392602162) (lf 4362477615) (lf 4362477615))) (node (node (lf 13624369291) (lf 139101174472861) (lf 3293523) (lf 13624369291)) (node (lf 819738705199775878) (lf 16309182611) (lf 286750) (lf 819738705199775878)) (node (lf 3288670217) (lf 1908841) (lf 133055269191766) (lf 3288670217)) (node (lf 63225610002451) (lf 139104664576213) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 25840603750407) (lf 1745101) (lf 3309941) (lf 25840603750407)) (node (lf 10537361547) (lf 712777) (lf 14362001443) (lf 10537361547)) (node (lf 102816082649227) (lf 59380809351210) (lf 138554706460786) (lf 102816082649227)) (node (lf 3691397158) (lf 16980541628) (lf 3691397158) (lf 3691397158)))) (node (node (node (lf 2617368583) (lf 32989308665898) (lf 3309861) (lf 2617368583)) (node (lf 12013723795) (lf 7181279307) (lf 10200793112) (lf 12013723795)) (node (lf 106113677893777) (lf 1827031) (lf 12214640694) (lf 106113677893777)) (node (lf 25841342136334) (lf 16040943847) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 109961364447366) (lf 68723570860061) (lf 3195205) (lf 109961364447366)) (node (lf 30238650327047) (lf 606222) (lf 95667980976156) (lf 30238650327047)) (node (lf 88859811084653856798556166) (lf 57731273482279) (lf 12885729344) (lf 88859811084653856798556166)) (node (lf 4362477585) (lf 134156727894226) (lf 4362477585) (lf 4362477585))) (node (node (lf 10537246859) (lf 532540) (lf 3342685) (lf 10537246859)) (node (lf 1269787) (lf 1761367) (lf 12885426206) (lf 1269787)) (node (lf 58827831894059) (lf 66527500755017) (lf 15704342629) (lf 58827831894059)) (node (lf 133603213631667) (lf 138555110105300) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 96216999387271) (lf 6912925767) (lf 3219847) (lf 96216999387271)) (node (lf 837755303000948874) (lf 598041) (lf 16643981347) (lf 837755303000948874)) (node (lf 1450155) (lf 130307900137643) (lf 1450155) (lf 1450155)) (node (lf 12282388647) (lf 1949918) (lf 12282388647) (lf 12282388647)))) (node (node (node (lf 4765048839) (lf 103916399648939) (lf 3309863) (lf 4765048839)) (node (lf 14161436819) (lf 13758980235) (lf 102264782405656) (lf 14161436819)) (node (lf 105563922071696) (lf 106994141352965631956762658) (lf 136351656640566) (lf 105563922071696)) (node (lf 792729753094504590) (lf 884840) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 5033287691) (lf 11658900734477227950108) (lf 3211591) (lf 5033287691)) (node (lf 84023517438318590189256710) (lf 63227757748243) (lf 10469531676) (lf 84023517438318590189256710)) (node (lf 127005338427527) (lf 56631426072614) (lf 136352327729216) (lf 127005338427527)) (node (lf 106114751783057) (lf 68727597867123) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1140973579) (lf 106115489988768) (lf 3342691) (lf 1140973579)) (node (lf 32437539397651) (lf 47834326425623) (lf 15704342558) (lf 32437539397651)) (node (lf 10994736874783047434250) (lf 136904835915977) (lf 128658296356966) (lf 10994736874783047434250)) (node (lf 133053390700723) (lf 16712114409) (lf 133053390700723) (lf 133053390700723))) (node (node (lf 6493974569610265067656) (lf 127007083520135) (lf 9663963152) (lf 6493974569610265067656)) (node (lf 4093878285) (lf 14966939803) (lf 105564793733166) (lf 4093878285)) (node (lf 1548465) (lf 1071986469458493610) (lf 1548465) (lf 1548465)) (node (lf 12953510041) (lf 3227907) (lf 12953510041) (lf 12953510041))))) (node (node (node (node (lf 1204359) (lf 16644489368) (lf 3211529) (lf 1204359)) (node (lf 5570224147) (lf 598087) (lf 9664503824) (lf 5570224147)) (node (lf 17044242358287) (lf 14899822746) (lf 128654538260526) (lf 17044242358287)) (node (lf 1433647) (lf 7315742797) (lf 1433647) (lf 1433647))) (node (node (lf 13355835527) (lf 102816283967642) (lf 3326251) (lf 13355835527)) (node (lf 17044108140551) (lf 893005) (lf 126454038577176) (lf 17044108140551)) (node (lf 1315106070263562274) (lf 16242262243) (lf 126456320278586) (lf 1315106070263562274)) (node (lf 1450033) (lf 63228563054643) (lf 1450033) (lf 1450033))) (node (node (lf 11476787339) (lf 16980091067) (lf 3342667) (lf 11476787339)) (node (lf 118209782161559) (lf 16309215443) (lf 133051376877596) (lf 118209782161559)) (node (lf 126456052375686) (lf 1044962122311188646) (lf 14362124374) (lf 126456052375686)) (node (lf 63225878454323) (lf 13724936103172250566708) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 25840603750411) (lf 630857) (lf 3244397) (lf 25840603750411)) (node (lf 102814874558611) (lf 118211594469526) (lf 12214255651) (lf 102814874558611)) (node (lf 12550758539) (lf 59930565173291) (lf 136355146301546) (lf 12550758539)) (node (lf 7852236853) (lf 68727262249020) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 1543577607) (lf 33539064487963) (lf 3178789) (lf 1543577607)) (node (lf 10403094675) (lf 14027399305) (lf 136349106503696) (lf 10403094675)) (node (lf 17044175241230) (lf 630813) (lf 102266795671606) (lf 17044175241230)) (node (lf 26391433527334) (lf 16980484331) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 7305658333200028598407) (lf 68723839311931) (lf 3277117) (lf 7305658333200028598407)) (node (lf 30238650327059) (lf 13758980237) (lf 138548666662936) (lf 30238650327059)) (node (lf 30239724199943) (lf 958565) (lf 138550948364346) (lf 30239724199943)) (node (lf 3288719377) (lf 63228495937586) (lf 3288719377) (lf 3288719377))) (node (node (lf 13624500363) (lf 16980091037) (lf 3342675) (lf 13624500363)) (node (lf 1253401) (lf 1089988771796639890) (lf 11677319198) (lf 1253401)) (node (lf 7046832169) (lf 8121032807) (lf 136353804124246) (lf 7046832169)) (node (lf 63225878437907) (lf 139104933028053) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 2080497671) (lf 14228750536) (lf 3342709) (lf 2080497671)) (node (lf 12550643867) (lf 991319) (lf 15435874339) (lf 12550643867)) (node (lf 129205167055019) (lf 59380809154602) (lf 138555109113976) (lf 129205167055019)) (node (lf 3691397142) (lf 16980476092) (lf 3691397142) (lf 3691397142)))) (node (node (node (lf 4764852231) (lf 32989308665882) (lf 3326245) (lf 4764852231)) (node (lf 14161207443) (lf 7181262859) (lf 10200834072) (lf 14161207443)) (node (lf 106113677861009) (lf 1859683) (lf 126456051843126) (lf 106113677861009)) (node (lf 131403519221931) (lf 16040943791) (lf 131403519221931) (lf 131403519221931))) (node (node (lf 1138699) (lf 35738221977629) (lf 3227973) (lf 1138699)) (node (lf 47830836371463) (lf 573454) (lf 100066027552796) (lf 47830836371463)) (node (lf 88859811120682653817520134) (lf 57181517660230) (lf 126456722931776) (lf 88859811120682653817520134)) (node (lf 11215908654132681310224) (lf 134156727894194) (lf 11215908654132681310224) (lf 11215908654132681310224))) (node (node (lf 10537279629) (lf 4362567728) (lf 3318163) (lf 10537279629)) (node (lf 17044376608787) (lf 5839151175) (lf 14362001438) (lf 17044376608787)) (node (lf 58827026554891) (lf 66527500754985) (lf 16241279077) (lf 58827026554891)) (node (lf 133602945163411) (lf 2039929) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 79174434898054) (lf 6912794631) (lf 83572547584016) (lf 79174434898054)) (node (lf 1286173) (lf 991257) (lf 16912449571) (lf 1286173)) (node (lf 1548459) (lf 129207851638955) (lf 1548459) (lf 1548459)) (node (lf 12282388631) (lf 3162371) (lf 12282388631) (lf 12282388631)))) (node (node (node (lf 10134560903) (lf 103916399648923) (lf 3326247) (lf 10134560903)) (node (lf 86321931657363) (lf 15772246155) (lf 105563317338136) (lf 86321931657363)) (node (lf 319523) (lf 106994141370980030466244642) (lf 138550679928886) (lf 319523)) (node (lf 1071953480082866342) (lf 7248609328) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 2885902347) (lf 12953559227) (lf 3293511) (lf 2885902347)) (node (lf 100615582834835) (lf 1522263958621798418) (lf 117658213859356) (lf 100615582834835)) (node (lf 127005875298439) (lf 127008828350631) (lf 138551351017536) (lf 127005875298439)) (node (lf 12953460881) (lf 66528306159669) (lf 12953460881) (lf 12953460881))) (node (node (lf 1140973575) (lf 581699) (lf 3211625) (lf 1140973575)) (node (lf 32437539397643) (lf 47834259308566) (lf 16241279006) (lf 32437539397643)) (node (lf 10994736881380117200906) (lf 15638249672) (lf 133056342933606) (lf 10994736881380117200906)) (node (lf 133053122240658) (lf 16712106216) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 7674638247921714299016) (lf 127008023044231) (lf 100065222246416) (lf 7674638247921714299016)) (node (lf 6936696433977169445004) (lf 14161633435) (lf 11677491246) (lf 6936696433977169445004)) (node (lf 1941681) (lf 1062978719843958954) (lf 1941681) (lf 1941681)) (node (lf 16711688375) (lf 3260675) (lf 16711688375) (lf 16711688375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c6196838b0739 0x15ce08f81250671 0x6422bac1b5091d 0xbdc253457780c2) (w 0x15822bdc34f0af3 0xc841a145798af2 0x10dc23884668afb 0x6921c5c2690716)) (q (w 0x4c40c7446782de 0x16060ea82208aff 0x7ea2c1c1ad04b1 0xba22c2c33d0252) (w 0x5540c84587818a 0x148c177852c8b13 0x7660ec800a8b17 0xf9a129c22f04a5))) (q (q (w 0x4321e1c3c30466 0x5ec1f5458d8152 0x3b4005458f82ee 0x9722c9c0e90b23) (w 0x92c2cac3ef02fe 0x92c0dc825c8b2f 0x166e09d81fa8b33 0x14722cec2ef09c1)) (q (w 0x9a22cfc51305de 0x101420b45a18866 0x1140d24405824e 0x168e1218222882f) (w 0xeda2d2c2c905c9 0xc841bd45a78792 0x4ec1cc83488b53 0x16b609d81a48b57)))) (q (q (q (w 0x16be117822d0995 0x16c6293822d0985 0x89219dc34f0675 0x105e1f9816d082e) (w 0x130a2d9c31909b9 0x16d629384db01b6 0x16de28082ef0a15 0x16e60bb818306f9)) (q (w 0xfda2ddc2c304dd 0xc20785bd88e6 0x55e0ab85bf824e 0x6522e0c34d07b5) (w 0x4a419e45c382aa 0xfe41fb80028b8b 0xfe61de83ac87ef 0xcf22e3c22904a9))) (q (q (w 0x1241c045c98262 0xeec1f44049808e 0xc122e5c3a90706 0x5f40d045cd81e2) (w 0x72c10b45cf82ee 0x174e1c183ee8ba3 0x11222eac13103d9 0x11cc220444988e6)) (q (w 0x176612183ec8baf 0xe822edc2c70615 0x8d425d45dd870a 0x178602682a08bbf) (w 0xf7a2f1c1c103f5 0xc6429c45e587a6 0x172c1b545e78a6e 0xd341dd83de8b97))))) (q (q (q (q (w 0x17ae1af83de8bd3 0x10ca2f6c14503f5 0x16f613480030b7a 0x17be1cc83970645) (w 0x17c60e181c90b7d 0x15602a824901fd 0x89a07fc1d503f5 0x8a41f745f383aa)) (q (w 0x17de16382e48beb 0x16a22fcc2c50609 0x2ac08445a9872a 0x17f619f83248bf7) (w 0xc022ffc3210769 0xfa22f0c3050bc2 0x8ec12a46018306 0x18161d983d08c07))) (q (q (w 0x181e1b88213075d 0x422304c38506d5 0x1c4085460b81b6 0xe361c683788c1b) (w 0xe02307c3510739 0xf2c2f54611853e 0x17fe1e585ff0c27 0x16da0b9c1730be5)) (q (w 0x9a22ffc5ff062a 0xd3c1ce443b8876 0xa0e14182e28c2b 0xae171802b05c9) (w 0xfd230bc5ff0601 0x17fe2ff861706e6 0x9ba141c02b0505 0x17fe2ff83918722)))) (q (q (q (w 0xe4230bc2010931 0x4221c8c5ff058a 0xd3c19b45ff8172 0x180630083ec8c33) (w 0x9a230bc61709f1 0xb41404437886e 0xd0a30dc343068a 0xf241f4461d86c2)) (q (w 0x9bc14d83008c3f 0xf414c4621862a 0x11cc15982b70882 0xbb4219c2690866) (w 0xd8c28184ff0883 0x9bc151850504ea 0x9a2310c6210a02 0xf541da44398872))) (q (q (w 0x1896079830a8c47 0x7ba309c6130c41 0xa0c2db46218172 0x184c2db46278c26) (w 0x88a309c627062a 0x9d415946278482 0x18ae04a800a8c53 0x187413882930565)) (q (w 0xc841bc83b50796 0x18b630983950722 0x18b4317c29b04dd 0x184c190839506f2) (w 0x18c08543918722 0x18b613882b68c27 0x434318c0a305d2 0x176e18a85da8c67)))))) (q (q (q (q (q (w 0xf120aec12102b9 0x97c13c43c5865e 0xa66130829884f3 0xd6a0afc12102bd) (w 0xcbc1e3435b8656 0x74609181d0878f 0xb02099c11f0265 0x98c15f42c184c6)) (q (w 0x56e090815a857f 0x4d209bc11f026d 0x49418e4135823e 0xc6e092831a863b) (w 0x55a18fc125063d 0x100400141578242 0x100e20180028803 0xa1fdc3fb0005))) (q (q (w 0xffc00143fd87fa 0xffe20781268007 0x49a207c411024d 0x105409344118826) (w 0x9a621a8268824f 0x1022209c47308b1 0x11cc20c440988e6 0x10662398420882b)) (q (w 0x110a210c4750845 0x11d41fd442388ea 0x9a623a826887f7 0x103a1fec47107f9) (w 0x11c421b440f88e2 0xe2348002886b 0x102a208c4690821 0x115c21f440b88ae)))) (q (q (q (w 0x10fe22b844c886f 0x10e2200c4570801 0x10c420f443988ae 0x109e2188426883f) (w 0x100a216c4310859 0x99418e44038862 0xc6e132831a863b 0xc7218fc265063d)) (q (w 0xca418d431d8652 0xc7e194831e8637 0x76a218c2d10c09 0x5dc111413f827e) (w 0x26c226c2270887 0xedc16883b888af 0x11a6304850688b3 0x100a238c18307d9))) (q (q (w 0x11ce08680b70162 0x113a124c24904b9 0x90c1f744758806 0x18d607784fa8c0b) (w 0x35431bc2bb0609 0x75422185f28c73 0x18ee08484ce8887 0x2a31ec17b0701)) (q (w 0xeec1d4463f804a 0x190e21c84608c83 0xb9401580930015 0x24c026800a8c8b) (w 0xb940158301060a 0x972324c2c30c8f 0xe141ce464b847e 0xf3c1c783e88c9b))))) (q (q (q (q (w 0x185e2ff86168c9f 0x972328c2bb05c9 0xf441f44653834e 0x195602c82b487a3) (w 0x10f432bc01704f1 0xbcc13482b50566 0x196e0a481268cb3 0xaca32ec27b0685)) (q (w 0x161a32bc2b50cae 0xe542be465f84fe 0xde619083788afb 0x31c1744661872a) (w 0x199615282b28cc7 0xacc01e80130805 0xb141c84667856e 0xf0c0ad439184de))) (q (q (w 0x10d422983128cd3 0xea404682be88a7 0xa7c322466b8756 0xc541808645860a) (w 0xc1c16485908cdb 0xa622c8c3150602 0x19be15b82b3007a 0x9bc005827b0b0d)) (q (w 0x19c618a829b053e 0x1964149865f0b21 0xb5427f85030a0a 0x197e17b8499062a) (w 0x161c339c2c90015 0x19d614f83150cda 0xba433a80c50b21 0xc64283866f04e2)))) (q (q (q (w 0x10d422283150cbe 0x126417984ff0a06 0xc4425a830d05ee 0xef42d084490cd6) (w 0xb5427f8503061a 0x413c465f85e6 0x10f422282990cde 0xbcc13484350cb2)) (q (w 0x9c42c385908003 0x41878665096a 0xd8c33682c90ce2 0x126416a84ff0a06) (w 0xc54282864905ee 0x9e6051863a8003 0x73c1d783690435 0x133c27d81090cce))) (q (q (w 0x9c413f800b01e6 0xb2406a827905d2 0xa4c18083070576 0x13fc281843b0cb2) (w 0xbcc18a82d509ca 0x71c0ad42798a0a 0xec1d68421024e 0xf641ac843d086e)) (q (w 0xad432b836f0576 0xa9c15285e1073a 0x428382790546 0xc5416a84e50a06) (w 0x62db850b05e6 0x9e61ce82a70715 0x140c1b1838b869e 0xba2210c50b09fe))))))) (q (q (q (q (q (q (w 0x10f619b843784e2 0x161e15382a506d5 0xf6419c865b0745 0x1684224866b077e) (w 0x141c18c85870872 0x140c32f80010842 0x16dc16a84e509fe 0x191a000c50b05e6)) (q (w 0x1422210c315058e 0x62db84210002 0xe42231c40508c5 0xc541fa43918536) (w 0x18ee18a86468b6f 0xfd2323c0c70bed 0x18f41bc4657872a 0xe5432cc3210c7b))) (q (q (w 0xd2c14583448cb7 0x19b612182248cbf 0x16f2338c1df044d 0x19d60858069061e) (w 0x2a075c0eb0449 0xb3a33bc0c50182 0x141233cc3070136 0x19ee13a834d0686)) (q (w 0x19ea33ec39b07b5 0x19941ce831704e2 0x27422b467b8b0e 0x19fe2be850488af) (w 0x1a0611f81690449 0x1942341c3890739 0xaec1d646518146 0xc1a343c1c10d0b)))) (q (q (q (w 0xa8418346898526 0x178416780090136 0x9d41528432859f 0xd6a345c62905da) (w 0xa2418686438c86 0x1a361ce83a1029e 0x172a347c02d0281 0xc1418382bb0526)) (q (w 0xd1434783428b97 0x1a460f081fa8d1f 0x1a4e15e80b105bd 0xfda34ac3630d15) (w 0x13e42d083ad039a 0xb2400580cb07c6 0x1a417182e90576 0x9de138827704e6))) (q (q (w 0x19bc16bc2d70751 0x168420985d70636 0x1a341c482ed07c6 0xf8e1ae865c8713) (w 0xf5c27f85030711 0x4198850d06c6 0x142432b83150a02 0x13fc28186948713)) (q (w 0xad413b82b28cbb 0x13fc2818293053e 0x86431a427789ca 0x35418883e5096a) (w 0x9dc183837f02a2 0xd341ce86830706 0x1924284850d0bca 0x133c32e85010002))))) (q (q (q (q (w 0x9de1c48505064a 0xff4222830d0cdd 0x13fc15b806900de 0x9d4349836309ca) (w 0x141413b83150a02 0x143426785090712 0xe2606d821884ef 0xb5a1f2c6790601)) (q (w 0xf7c1a183bb062e 0xacc137827106ba 0x14041ca82930536 0x16e41f742d7862a) (w 0x195c16b85b9871e 0x432783950a12 0xccc32083de85af 0xb8c15d8279069a))) (q (q (w 0xa4c159827104e6 0x9e61b184ff0a06 0x119414485710c1d 0x19bc22285d7086a) (w 0x28c17482710cca 0x9e418380d50212 0x13fc28186950a02 0x9e600083e106c6)) (q (w 0x140431482930b71 0x141413c83f3062a 0x9dc267850905ae 0x9e6117825484ef) (w 0xc1216bc14f0c85 0x2c164843581d2 0x111618a8591053a 0x140c19883850d19)))) (q (q (q (w 0x141c00083d709fe 0x71c1d544658a1a 0x109c202815b0782 0xd4c21d84e50a06) (w 0xa54307836d073a 0x140c2348385052e 0x1414283831909fe 0x9dc284850d08ca)) (q (w 0x3542fd861688cb 0xaec31482930612 0xd341ef83bb0752 0xcda234c275066e) (w 0xaec13883a90bd2 0x42405182e505d2 0x140418a85cb01aa 0x141418c800108d2))) (q (q (w 0x13ec16d860a88d3 0xf9414982470566 0xfa41f78453079e 0xd341ce8383070e) (w 0xbb41f084ff0a06 0x17d412a45718a02 0xf3c27e82cf0726 0x133c2b883df0406)) (q (w 0xbc424c80010a0e 0x2c433342cf8a02 0x91c27d860b05b6 0xe1c1f784530876) (w 0x139427f85030706 0x19ec16b457187c2 0xfcc2b8839d0742 0x140c28082ed059e)))))) (q (q (q (q (q (w 0x419883d709fe 0x9dc28384cf08ca 0x12d41c484fa859f 0xea41b3824f048e) (w 0xfa41f783bb0452 0xb5e1a6839d0706 0xd1c01481f90281 0xa2433a41f985d2)) (q (w 0xe7425a81cd01aa 0xd9422284f9060e 0xacc13781fb0526 0x9fc13d834105c2) (w 0xeb40e081f904e2 0xf7c1fa83bb0752 0x18ec03782bb05ae 0xb3c18a86490c66))) (q (q (w 0x119427284ff0a06 0x133c13b8507064e 0x142423480010a12 0x119413b8507099e) (w 0x9de12683ee83f3 0xfba167c29b0719 0x77a16bc38f048e 0x8841a0c2250132)) (q (w 0xe3614983e48713 0x1a40378403088d 0x9d434982b70cde 0x11161a6834287cb) (w 0xfba232c1d303f5 0x5a41104469849e 0xe4432d44b583aa 0xb341dc439186ba)))) (q (q (q (w 0x15c6054810889f7 0x952238c4710c3d 0x16e620285918472 0x175e13882750cfd) (w 0x141c1c8868b0a09 0x143427f85030c9a 0x7e400084210a02 0x175c2204391869a)) (q (w 0x110627f850306c6 0x13f411cc2390809 0xf7c1dd820307ce 0xbc421d814f0932) (w 0x19341c282890742 0x13fc28184410a0e 0x1404286830d09ca 0xe440fc80010842))) (q (q (w 0x108602b807c8723 0xe44220c3c908e1 0x1002000c00103f2 0xf3c2f541f98106) (w 0x7941e3439184d6 0xfaa0f2c3a9075e 0x36423943cf871e 0x6c420244718216)) (q (w 0xd5c09683388933 0xd5e05c810c825b 0xb92272c1bf04b9 0xed227fc2cb0192) (w 0x5641b84503858a 0x10d616684348a0b 0x88a02dc05b07ed 0x2a40f7450783b2))))) (q (q (q (q (w 0x175e190861c8a1b 0xe022f4c16f044d 0x5440d045fb8642 0x38407184028c2f) (w 0x18d60d483fe8c3b 0x89231dc22b04a9 0x1d40d1464381de 0x17f61d285fc8c93)) (q (w 0x193e0d181750349 0x41232ec1bf0491 0x13ea047c101011e 0x88233ac00b03b2) (w 0x12c233cc2250132 0x72c1d5467b846a 0xd7e1af85e48cff 0xee2345c1db0771))) (q (q (w 0xb1c345468d858e 0x1a5e0da82528d2b 0x95a0a0c1410695 0x72c0f64699845a) (w 0x99419485be8d37 0x94013834a8d3b 0x1a7e1de83da804f 0x88a350c34d073d)) (q (w 0x8cc10a46a3848e 0x4a42f146a58386 0x1a9e1c283e68bc7 0x1aa61fd841b026d) (w 0x1aae1c083f3060d 0xdce1b982fb07e9 0x1aae1f6821f0d55 0xdcc355821d07d9)))) (q (q (q (w 0xed404e81db07d2 0xe0210ec3c9076e 0x11ea156c37b055a 0xada032c06500e2) (w 0x1c408643e984ea 0x1ab603884d68d57 0x1962357c2f1094d 0xed432b839505f6)) (q (w 0xdec1b983b485f7 0x2740ed81690702 0xed21b9c3b7076a 0xbfc1124381858e) (w 0x5a40c2818106fe 0x135c31484da8303 0x1fc032810d0cb3 0x14ca358c0a30046))) (q (q (w 0x95408685110172 0x1ac401780590cb2 0x2c114817d0002 0xbfc14f8681044a) (w 0x2740ed81690526 0x160c299402f8286 0xdfc1c1839c8287 0xa341c08181005e)) (q (w 0xe542f5828b0522 0xd340b48373072e 0xed404e83df03b6 0x8bc10a402f876e) (w 0xbfe03884d48303 0x56e0ad84010849 0x17821b9c3930bc1 0x11431f437f87e6)))))))) (q (q (q (q (q (q (q (w 0x19e431fc1a1033e 0x1ac60b08659844a 0x7ea359c0f10c7d 0xf52061c1390186) (w 0xa0235ac3b708b2 0x9d429946b78cbe 0x91c1c446b98a6e 0x1af60bd83ee8d77)) (q (w 0x59435fc38f06f5 0x173c11246c1872e 0x17bc1db46c382c2 0x132417b84928d8b) (w 0x1b2622e831c8d8f 0x7ea165c2cb05c9 0xe541a446cb8272 0x1b361de85648693))) (q (q (w 0x145a367c3c907d5 0xe5c23346d18632 0x9c09e81a288cf 0x1d4039800a8da7) (w 0x8c01481a28dab 0x1b661cb86b08daf 0xc1a36dc18302fe 0x67a36ec29f01da)) (q (w 0x1b7e1f9817b02fe 0x3d2370c34f073d 0x5541b646e3809a 0x1b9e18a82e48dcb) (w 0x1a3c14586e98502 0x2740eb809502ca 0x1bae1908395000e 0x85433dc1030cf5)))) (q (q (q (w 0x5e40bb821b01aa 0xed416983cd09c6 0x9f414d826f058a 0xc8426986eb0016) (w 0x5a40e0804f02a2 0x9f4166800a8537 0xa6c1dc84590c5e 0x2a14dc321009e)) (q (w 0x188a375c2cd053e 0x9ac13e86eb071e 0xc841ca829b06f6 0x1c04a86e88ddb) (w 0x9fc1b0861a8dd3 0xa7c16286e90016 0xab4376826f08b2 0x196c19083950536))) (q (q (w 0xb160bd86608537 0xe5413e86eb0c79 0xb14156463d8642 0x18f4162c26f0c5e) (w 0xa6c1e58321072a 0xb40eb800a8c7b 0xb1232dc3450d1e 0xc8414d83cb072a)) (q (w 0x60c33d83e6858b 0x5941bd8383030a 0x134c19083950cb6 0x2c0ec80990122) (w 0xee4162835d04fa 0xa6c19083bb0c7a 0xc8417d427d89c6 0x163c2d4427d84fa))))) (q (q (q (q (w 0x1842162c3c9071e 0xb1413e816b072a 0x2a13ec3210536 0xa6e04e813f827e) (w 0x11641ea835d0c5d 0xde40b5829b076e 0xd2c1f0816902f6 0x9f42be8321072a)) (q (w 0x1c0eb81408537 0x13ec09fc34b027e 0xe540b4816b02ca 0x63a162c27d0642) (w 0x9c03f847b035e 0xb1414682910016 0xa6c27183c906c2 0x133c09f83b70772))) (q (q (w 0x5d40bc816502d2 0xd2c094815102d6 0x9f42be8321072a 0xe5419086bf02d7) (w 0x4ec36d81da8537 0xbee0d78192858b 0x12403f847b00ca 0x9f41a58129027e)) (q (w 0x12626783950642 0x1fc23d81af073d 0x1240ea8141004e 0xf541db82c5099e) (w 0xd84135828d0522 0x9f42be834b069a 0xa6c0c2817f0706 0xe54190816b06f6)))) (q (q (q (w 0x9bc1e585028093 0x9f42be804906ba 0xc841ca816b055a 0x9ac1e585d68093) (w 0xd74137413f872a 0xed41c7813f0c46 0xdec13e857d013a 0xc841ca816b055a)) (q (w 0xe3c1ea40498092 0xedc22c826f06ba 0x5ac1bd82ad0092 0xe54190827d0afa) (w 0x4fe18c833c8093 0x50617782f10959 0x12520b5c2f70945 0x2740f0427d85ee))) (q (q (w 0x5ac2a741e18766 0x32400541418282 0xb8c145828282d7 0xa3617884a88517) (w 0x67a148c2f10955 0xe5c1fa429b808e 0xb1618a82e8855b 0x12c21bcc2ef09ad)) (q (w 0x116608983cb8622 0x68a267c0c709ad 0xe641fa429b8536 0x15f62e983a08a07) (w 0x1a722ebc0cb0d95 0x4840ad462f824a 0xdfe1cb837e82b7 0x16b231ec1390d21)))))) (q (q (q (q (q (w 0xc6419c45ad8732 0x198600e81328cb7 0xc7a33dc17b033d 0x58c005469d88ba) (w 0x197c1b0416383ae 0xd3c2b74361868a 0x118c1ad46cb8ac6 0x157c1a7856a88c7)) (q (w 0x15741a785668dd3 0x1ade35b834a8dd7 0x1bb62a683bd0aa1 0x88a377c1f50441) (w 0x133c24a46f18126 0x1bce0ea86b4899f 0x67237ac17b0441 0x104421746ef8dde))) (q (q (w 0x10be1a783da8823 0xaa321c2410c85 0x35c20146f7858e 0x29c20140d781b2) (w 0x3660778306814f 0x89237cc0f3044d 0x126421d46fb848a 0x1bfe18a82ea8dfb)) (q (w 0x173a0b5c5d702d5 0x1161108227008a 0x1252380c17d0535 0x5fc1f74703818e) (w 0x1c1e0d7847a8e0b 0x1372384c2930615 0x7ba024c4df0092 0xb44015470b8396)))) (q (q (q (w 0x13c2ed43d387a6 0x35410d404f8096 0xa4c1b486850612 0x176e0b0867886d3) (w 0x128a33cc2430441 0x1462386c0b90152 0x144a387c50f02aa 0x1c36386849b0156)) (q (w 0xdba388c1310d35 0xc12389c3830526 0xae238ac315058e 0x2e40f842b980e2) (w 0x1afe0b486be8e2f 0x7ca38cc1ad04ad 0x1c76041871b8392 0x1c7e1ed83350d35))) (q (q (w 0x85a390c3ed0aa1 0x1c9626b872381b6 0x972393c3850dc9 0x7d40cf4729837a) (w 0x1b7e09d86de8e57 0xe2a396c06109ad 0x1264237472f85e6 0x9541ed81e7078a)) (q (w 0x1cce186843a8e63 0xc7239ac30d0871 0x6409a473788b6 0x1160b680448e73) (w 0x19fa073c0e70015 0xce233fc54d0dda 0x19861a786190cc2 0x4d61ff84150269))))) (q (q (q (q (w 0x197c1a580270501 0x1cee18884be8503 0x38c1fb473d8482 0x1d0613c85328e7f) (w 0x148a3a1c38506d9 0xeec35347458e82 0x1b161cb86c50a96 0x42c10c80590c2d)) (q (w 0x1d1e08982488c2f 0xfd23a4c0590345 0x45412446c58d8a 0x4343a5c063090a) (w 0x12fc0dc87470e1a 0x1d363a2852301b6 0xfcc3a681b90c2d 0x148c3a284d70d8a))) (q (q (w 0x6e43a5810a8c2f 0x8d425f87450e9a 0x185e26b86170a46 0x572362c1b90e8d) (w 0xc34144843b084e 0x38c2ee83a3042a 0x69c2a38541042e 0x144c26b81cb030e)) (q (w 0x672213c5230a9a 0x7cc02c874b8252 0x128c386858d0e9b 0x12fc10a86c502a2) (w 0x15340e5821701b6 0x148c26b84270a26 0x1b1438681ee884f 0x135c2138235097e)))) (q (q (q (w 0x148c289854d0396 0xfda213c7450c2e 0x1bc1fb4617816a 0x144a3a7c0e101c6) (w 0x12fc362870d03de 0x1d1421381c10622 0x954299442789ae 0x1d4612785508e8b)) (q (w 0x1d122e0c3bb0b81 0x6d412c47538452 0x14cc08884850eab 0x154412787048eaf) (w 0x109c3a84705884e 0x1d6621785488ea3 0x404047863f0732 0xf242a7817b030a))) (q (q (w 0x15441f683ef0776 0x1d5c3828751084e 0x12fc1168744811f 0x51a382c5330a46) (w 0x23c3824751804a 0x1c160d38258811f 0x1d4c1f683c90281 0x7ba3abc4270aa2)) (q (w 0x23c3ab475b841e 0x1d5e0a783da811f 0xffa3aec0630909 0x1c142994415882a) (w 0x18e631c83ac8ebf 0xe642a44761842e 0x18fa3b1c31907ea 0xc04182837501d2))))))) (q (q (q (q (q (q (w 0xdd63b1854b072e 0x152c0d083690ca9 0xfcc1d5838f02f6 0xeac1d682bb06ea) (w 0x72c1f683bb07de 0x154411485130a9a 0x1d7c3a28523084e 0x72c3924369811e)) (q (w 0x14cc11685130a9a 0x148c0478369097e 0x2440c28102811f 0xec40f0868b0132) (w 0x2460ee83ed07de 0x81a0eec3c907d9 0xdd604783698d8a 0xc3c085805b0b41))) (q (q (w 0x42417980af016a 0x15041038117090a 0x153c28984ed0a8e 0x148c1ba84bf01b6) (w 0x6e4125808f04ba 0x135c2138551011e 0x109c125855080b7 0x1c343854375811e)) (q (w 0xdd40ee82030a9a 0x16c291851309ae 0x16e04784270aa2 0x1542047c1ad04a5) (w 0xc7a1bac5230e82 0x6c0ca833d02aa 0x104c20480bd0026 0x1a6c0e181c90c6a)))) (q (q (q (w 0x102609881ed03e2 0x109e0e4871d042d 0xffc22d831f0259 0x1ad232ac3f70802) (w 0x70409885490642 0x1952345c215032a 0x70c109810f016a 0x54c098842703da)) (q (w 0x195614982b4884f 0x109c2a483950bf6 0x1504038868b02a2 0x140428984ed0a8e) (w 0x109e1b183a50a9e 0x14040c881a70e8d 0x7b2345c37500b6 0xfdc1ff871d8256))) (q (q (w 0x83408780af016a 0x128c34581530422 0x8cc25f80710b1a 0x151c2a08427046a) (w 0x16c280851309da 0x16fa213c5230aa2 0x1c40ca812f0256 0x150410c80e101c6)) (q (w 0x55435284ed0a8e 0x63a345c5510a96 0x194e11481550ca6 0x1c9607081c90435) (w 0x16340d387470945 0x1d0611a84bf0b12 0xffc08a812b0ca5 0x1b403083f7090a))))) (q (q (q (q (w 0x12fc392874100ce 0x554352868b046a 0x151c2a084270a96 0x16c280851309da) (w 0x8d6291855106ea 0x109e0ca810703e5 0x109c097812b0c5d 0x1a94392821b01c6)) (q (w 0x1d841f9837a8c5f 0x1a6a329c3e70706 0xc6c22e84050256 0xd8c32982330e3e) (w 0x54418b84ed0a8e 0x194e26b81cb0c5e 0x18bc32981550a95 0x1534376867f0396))) (q (q (w 0x1404289854f046a 0x154426b852300b6 0x163410184a2846b 0xdd402d850100e2) (w 0x38439f462f8a26 0x4bc09583ff0ca7 0x19fe10d86a5084e 0x8d626b862f0469)) (q (w 0x17c230bc0af0c2d 0x18be0a9812f0256 0x4b2345c1550429 0x7242f884030d3a) (w 0xffc209831a8d3b 0x1c7e1e383aa8ddb 0x1014209846f0636 0xc8410e472587fe)))) (q (q (q (w 0x19c17b8408843b 0x63c00981a90be2 0x7b40f8820d032a 0x1ac2f844098262) (w 0x63c00981a90e7f 0x7b40f8820d032a 0x1d0627685470a82 0xc841db85c10689)) (q (w 0x6b42c445c1872a 0x17042a58371007a 0x15040e0820d0be2 0x17023afc4ed0a8e) (w 0x8b425f82290122 0x153c29985230e8a 0x1040fc4091846a 0x152c0aa83710436))) (q (q (w 0xc743af81ef0122 0x4ac09383ff0826 0xe943a08129025e 0x153c20485490456) (w 0x16c28085330e8a 0x151c27685230a26 0x21c15f40918a82 0x1d0621f83af03f3)) (q (w 0x20c05e80cf0281 0xc6c0aa821b0ca6 0xffc20584130e82 0x1a6c38e812f024e) (w 0x2442a681cb03de 0x13b42a385410812 0x8ac02d85010a26 0x153c29985230e8a)))))) (q (q (q (q (q (w 0xeb41dd87208123 0x1c8634d854c8813 0x1d7e114813103ba 0x1d8602085d306dd) (w 0x1d84200808b0811 0x1c7c18d81550436 0xffc202841308de 0x1a6c097812b024e)) (q (w 0x1d7c0ee854d0396 0xf8427685470a82 0x2441eb822b0452 0x144c29185330e8a) (w 0x24611a805b0a02 0x135a204c10709ad 0x7c23afc4bf01b6 0x1d9610c81950812))) (q (q (w 0x6c19d47678262 0x1d9c0a9869d03e2 0x4c427685470a82 0x1d9e0aa87648d3b) (w 0x1d9c2ea81cb0d39 0xe3c2d445d58262 0x1d9c2a5876502a2 0x17c234ec5d50a92)) (q (w 0x152c3af824d0ec2 0x70431785c10432 0x152427685470a82 0x18be095812f0252) (w 0xd161a283830d41 0x1a861ca83210b52 0x8542a581510312 0x1a74094862f0d16)))) (q (q (q (w 0xeaa317c5d50a92 0x116c093831b077e 0x100407084d68d3b 0x54c34d812f0d3a) (w 0x174434582150e3a 0x1754317854d0396 0x148c27685470a82 0x8d402d85010a26)) (q (w 0x135a2eac54f0122 0x43c26b462f80da 0x1ac00985f0821f 0x13b42a3854103e2) (w 0x1cfc31785008ebf 0x13b42a38541032a 0x16c28085130a46 0x169c1c783228c5f))) (q (q (w 0x7b412581c10d9e 0x1c8428981310662 0x1b3a39fc5130262 0xc5c12586e50706) (w 0xed404e81da8ecb 0x5540e082148ecf 0x148c11a821d0a96 0x169a3b4c05b0a02)) (q (w 0x8742a587690eca 0x8d4048873f0a92 0x1754291805b0a02 0xeec12583ce8ed3) (w 0xf3e2a583170756 0x6241e7834506f5 0xe540a8869b0252 0x72c345854b042a))))) (q (q (q (q (w 0x1cfc2a487690a9a 0x16c28085130a46 0x85604882350baa 0x19e03680670801) (w 0x10041ed846d0789 0x4c3af806b029e 0x8340ca818f03e2 0x13b42a081c30392)) (q (w 0x4c42a783a507c2 0x169a1a2c13103da 0xe3c19183c58ece 0x148c1a283c90d9e) (w 0xcc410a8229046a 0x1c8402d85010a26 0x140428985230262 0x53c317434580b6))) (q (q (w 0xc841db83bb07b6 0x16c280818f0382 0x17c41dd8756876f 0xdc41c1803d07d6) (w 0xbdc05e43cf8dca 0x116c2058067017b 0xedc2a583cf063a 0x6540c781f10026)) (q (w 0x151c2a081c9041a 0x15342a7822909da 0x8541a285490d36 0x148c289805b0a02) (w 0xede28981ed046a 0x16241e7c3bb0cf9 0xdc41c1803d07d6 0xffc209831d0dca)))) (q (q (q (w 0x8342e0854b0be2 0x151c2a081c10386 0x4a42a4822909da 0xf61d2812b025e) (w 0xb3c13783cd07d9 0xb3e1ca83210cbe 0x1b941c183cf07d5 0x20c2c484030d92)) (q (w 0x13b42a081ef0812 0xb3c2a582290ec2 0xe942a482290436 0x624350854a859f) (w 0xf4167815102aa 0xf609781290a92 0x102c20080e30179 0x151c2a080830d3a))) (q (q (w 0x1d6c0e5821b09da 0x2f60e5821b06c6 0xffc0f382bf0759 0x20c20183f7089e) (w 0x13b42a385410e16 0x2f42a587610396 0x15340e582290436 0x6261df8404817b)) (q (w 0x21c18d83ad08ba 0x1004087869d0e82 0x54c108818d0d3a 0x15340e580bd02aa) (w 0xedc097812b007a 0x13b42a385410a9e 0x16c28085130a46 0xf61a28215046a))))))))) (q (q (q (q (q (q (q (q (w 0x8742d387650a95 0x144c0e081cb0a9a 0x152c3b283c4817b 0x1404291821d0792) (w 0xf4048823500b6 0x1c32087c3450a92 0x86c3ad84d70406 0x6362a480bd0a26)) (q (w 0x117420180870e15 0x79c1d583ad0636 0x6340aa81530e4a 0x15340f6812f0256) (w 0x151c2a080bd021e 0xf84289852309da 0xd141eb8549042a 0x8d401e805b0a02))) (q (q (w 0x1c3426b403d8122 0xd24193834680b7 0x9a422882f88123 0x5d40bf837c817b) (w 0xa6413982b2821f 0x962095c4470876 0x1cbc2a4412f8e62 0xd8c1f085470a82)) (q (w 0x5940cf418d8a9e 0x1c140c6813b042b 0x2fc005418d807a 0xfac1d881fb0186) (w 0xd84193820902ee 0x4ec14d819f0cf6 0x1054330421d807a 0x95418c81b10456)))) (q (q (q (w 0x15241a7812f04b2 0xf40f484ed0a8e 0x872139c5230a9e 0x6342a582730e0a) (w 0x14041ba83e10a66 0x8761c7861e831b 0x4ec14cc705033d 0x5941bd821d064a)) (q (w 0x1caa10ec03d071e 0xb3e1e485a70b1e 0x1c7c10685d306d9 0x18ec24c822908de) (w 0x153418c825904aa 0xf842768547059e 0x148c01e870507ae 0xb3e2a585490646))) (q (q (w 0x5dc36783270501 0x1c140d1819f0cf6 0x87401e82cf0276 0xdd42998501031a) (w 0x1cb4242418d8286 0xb3e1148256843b 0xbe612b82290af9 0xd161cb8501035a)) (q (w 0x9ce280839904e5 0xd1e29186ad0b11 0x42c08680190ca5 0x18d426b8071032a) (w 0x13b42a38541068e 0x9cc29181550456 0xd142a583e104aa 0xe0c307843a84e7))))) (q (q (q (q (w 0x8ac2c383ef0932 0x15042a6876304aa 0x152429184ed0a8e 0xe6417c875303ba) (w 0x9cc1a2854b07e6 0x6362998375031a 0x634139c5830a01 0x75c27d418d8a66)) (q (w 0xd16031835685f3 0x1bea075c16d01d5 0x5e4081434781de 0xd2612286fb02f3) (w 0x476069811d01de 0x3961fe840d01c9 0x8921bac07106ad 0x13220c1c18302f6))) (q (q (w 0xbbc29e856f0c06 0xd2208ec11d0222 0x2069c0ef01a6 0x164094818b0346) (w 0x16e43994349834e 0x8f6208823c876f 0x17fc1e2c603096d 0xf3e13a85c8879b)) (q (w 0xf3606980d50799 0xf3406a85ff0a3d 0xfae30184b0879b 0xf3606983cd09c6) (w 0xff6034806f01c9 0x11341e281c10c41 0xfaa204c3cd01a6 0x138a069c40901a6)))) (q (q (q (w 0x147c22681c10c42 0x47410083cd01a6 0xf36031810c81a7 0x135424183450a21) (w 0xbfc08643eb8222 0x12ea204c4d50002 0xfac205c53f0622 0x80408e40d381a6)) (q (w 0xbbc26440d381a6 0xc44177856e823b 0x80c089811d823a 0x103616d82b687d7) (w 0xfac0694411821a 0x5840dd81a081a7 0x105603884d087d7 0xb5438680ad0929))) (q (q (w 0x2ae05586aa815b 0xd02223c2470de9 0x1146123834182f6 0x11be0988275027d) (w 0x138227dc3750a21 0x1706177851d06ea 0x22e4c0d50215 0x17d412b45d38b06)) (q (w 0x174c27d84d48bab 0x111c1f744fb8002 0x13ee10084fa8c3f 0x160c317c2ef0a79) (w 0x154227dc00109f6 0x197e18a86358e76 0x19862a88603097d 0x50a33ec3150a65)))))) (q (q (q (q (q (w 0xc3c21d469d862a 0x13ec34e80008d43 0x1a7606d810a89f7 0x8b412a46ad80e2) (w 0x1b9606d85fe8d93 0x426980710821 0xfbc1a084468deb 0x111e02b81008683)) (q (w 0x172238fc2390e65 0x93c223472180e2 0x1cae34e84b68e4b 0xa02396c2790a3d) (w 0x9d419e428187e6 0x1cc603283e88e5f 0x63239fc27909c5 0x11141ce474185de))) (q (q (w 0xfcc35f444584e2 0x1d4e14983088d7f 0x170a184c2bb0611 0x157c2b280710262) (w 0x1d5e29584df0a36 0xf23afc1310cb5 0x1cc426d4761862a 0x1d823b1c4d70e63)) (q (w 0x7c426987618172 0xf23b2c1310d36 0x1d9428e831505de 0x145c3b0870a8ecb) (w 0x1d5c3b2852709b6 0xd0612183408eaf 0x427d82030eae 0x1d861ba84dc8eaf)))) (q (q (q (w 0x1d9628c83150a96 0x11bc18a834f0a9d 0x9740ba838888df 0x90612081130ecf) (w 0xc64098846f0671 0x13ec00082030eca 0x11be1de842e8673 0x1d5c19c851d0a3e)) (q (w 0x152219cc4fb0406 0x1d5e2b082ef062a 0xce627d82030672 0xc542a680b909bd) (w 0x146c2af813103e2 0x165a19cc0010672 0x1bd401e47658226 0x4a41b046f5862a))) (q (q (w 0xfcc37a82030d36 0x1bd627d8339064e 0x134403887650e55 0x427d86f50a1e) (w 0xc543b082348e57 0x18b41a542358a32 0x55403881950252 0x8d437a850f09a2)) (q (w 0xce4193800107e6 0x90c2ca42358e56 0x138418a83788673 0x88c22883ee8deb) (w 0x42c37a44518486 0x194101845101aa 0x427d8339022e 0x8fc3b34339846a))))) (q (q (q (q (w 0x34c32f445189f6 0x13ec12084510deb 0x137a11ac2350672 0x418a854d06ea) (w 0xf211ac2350a36 0x410183150b82 0x42c3b1424189f6 0xc54302818301aa)) (q (w 0x42c383433980ca 0x18140c180d50326 0x18041d883610252 0x19410183390c3e) (w 0x41f98597022e 0x13ec1208243046a 0x8d62ee84e28307 0x89406a810b09ba))) (q (q (w 0x8fc0df817500ca 0x427d864b034e 0x1bd20dfc1830482 0x60c12081bf0226) (w 0x1c4269418389f6 0x13ec0fe8182837f 0x153c30a85488307 0xdf412e838301a6)) (q (w 0xbf416b810f0bf6 0x1a040b48389062a 0x60c1f98203047e 0x13ec0fe824109f6) (w 0x5a611f84e481a7 0x5020c1c0a30c15 0xc540c380d303fe 0x7fc17b84e08483)))) (q (q (q (w 0xd6408f86a885af 0xbf60d783a30326 0x19f219cc2f70a59 0x90426a849f0156) (w 0x15ba055c18701a6 0x1272120c4af05ee 0xc540a043398672 0xdf618884c886eb)) (q (w 0x114625782f10aa1 0x124a1bec37d0add 0x8c07f44fb8622 0xc2e049830a8b83) (w 0xf561ea826d0bc1 0xbaa2fdc1af0bb9 0x45432e42eb867e 0x1aac0388630867f))) (q (q (w 0x2ac0ff80cf0282 0x181216bc2d704a2 0x6417e461582f6 0xd3c0d783a285fb) (w 0x192e1c286cc8c3f 0x64c07180e105f9 0x1840d7810d0216 0x12b419f84770c3e)) (q (w 0x128424a849d03fe 0xbf616b81e903fa 0x125417e86ad0925 0x172a17ec2d7093a) (w 0x7f417e461f8632 0xb5c0ff84ac85fb 0x18cc0a044ad83fa 0x12b41eb847700c2))))))) (q (q (q (q (q (q (w 0x94616b82510156 0x12bc128833f09f5 0x19b2128c1fd05ae 0x90c1f7817b0e42) (w 0x1252128c2fd04a2 0x94616b825103fa 0x148a146c28d0a95 0x12fa16bc49d05e2)) (q (w 0xe0217ec49305e2 0xd21c0c2c707aa 0xd603e8081051e 0x2b203ec3150ded) (w 0x254378408183d2 0xa3e1958462815b 0x5021eac1230be1 0x3bc313446383fa))) (q (q (w 0x13ee13a84da895b 0x2a04bc0970609 0x1d408c452383a6 0x89407980ef0016) (w 0x17c60b085db0dde 0xd8609d839906c1 0x9221bdc39706f5 0x17bc37942498372)) (q (w 0x197617785508c4f 0x1ad2128c2510001 0x190c08c467d8646 0x12aa08cc16104ba) (w 0x9041ed83bd05ee 0x7f42bc81fd069e 0x11241e0866a8d03 0x161c39a85a1024e)))) (q (q (q (w 0x151427a835306a2 0x159c32683190ab2 0x1a042b5856f0ac2 0x118a1a8c46305aa) (w 0xd461a883230702 0x9421c0c1650341 0xc021a8c351055a 0x140c12843c1858e)) (q (w 0x17c21a8c3510d03 0xd44121825b03fa 0xd44121859504a2 0x16560fe849c84b7) (w 0x182c18c80a30879 0x1b1c24a84ab0952 0x9c4094833a8be3 0xba405183cc8d53))) (q (q (w 0x45419b847704e2 0x12ac25485f10632 0xbdc1a781fd092a 0x11dc0fe857888ef) (w 0x118c15682f70b2a 0x172a12dc25b04a2 0x178c19e447781aa 0xba415d8271075e)) (q (w 0x11dc084433d85ca 0xc64270833d0146 0x96c2b0856b0ace 0xd441288463055a) (w 0x1a340fb82e484b7 0xab4191825b058e 0x9442cc825108c6 0x92c272425186a2))))) (q (q (q (q (w 0x94634082508497 0x12aa12dc3190679 0xbdc2bc824108de 0xd4606485a4867b) (w 0x3cc0ea81730cf9 0xcf427f81738016 0x164424c433d8282 0x127c341843b04a6)) (q (w 0x15ec25284970942 0xbdc17983390482 0x119219ec251067a 0x17b20a2c0bf028a) (w 0xef406382e50d0e 0x160c29f853b0a66 0xcf4128800105de 0x14fc237853a88c7))) (q (q (w 0x1bf437044658a6e 0x1a0c27985430abe 0xcbc1ec83bd0c96 0x1ba41ed43d985e6) (w 0x96424c873288ef 0xea409282650652 0x31c17282bb08ee 0xbbc2c883d90eb2)) (q (w 0x31c12d426585e6 0x158c2b6865d0ad2 0x944156846504ca 0x5ca12dc33d08c6) (w 0x96c1fa8627028a 0x2743484145867a 0xd9419b417383f6 0xbbc323818c84cb)))) (q (q (q (w 0x94419e814504b6 0x96e1238224828b 0x96a19ec16d0df1 0x148c111416782ce) (w 0x118e0b3814487b3 0x118c00581d30d45 0x3c40054463828a 0x118c23bc0f308cb)) (q (w 0x160c17b849e88c7 0x1d02250c00104a2 0x118c12884a1018e 0x9c417f82b68943) (w 0x160c177818d05d2 0x118c00082510942 0x63406385a48943 0x632272c2ef0af2))) (q (q (w 0x96a2bdc2ef05ca 0x1aa4348459582da 0x31c38a85a585d2 0xbbc17b818d093e) (w 0x4ba2e5c0090a6e 0x4a41948691074a 0xd3c2b9833b0c32 0x12ac18c8606825f)) (q (w 0xa7c15d82c70952 0x42418383050526 0x28c06384950672 0xba4138812e8ae7) (w 0x241f08573025f 0x944177818d05ee 0x9c434482b28ae7 0x15cc2bc80c705d2)))))) (q (q (q (q (q (w 0x9442e582ef031a 0x15e608887248ae7 0x18422b9c5950ae5 0x5122cac39702e2) (w 0x133a250c4a10ae6 0x1692267c0a30212 0xbbc2bd818d058e 0x14dc26a81090146)) (q (w 0x133c09745738012 0x4be17782f7031a 0x4bc07685b104a9 0x94400480d50ae6) (w 0x12840a283e101e6 0x5162e383d8825f 0x15ec17486a902e5 0x63400580c909fe))) (q (q (w 0x139400543d985de 0x118c128812f07b2 0x14f42c1850a825f 0xdf21ecc12f04a2) (w 0x5b409781670df6 0x51429e43d987b2 0x51609783d904a2 0x9c4174818309c1)) (q (w 0xa4c31482b3031a 0x60e29684c9060e 0x9d4332827908a5 0x9e429e43d985da) (w 0x15aa231c52d04a2 0xa7c16385670c3e 0x118c2b78307060a 0x60c07b83d9031a)))) (q (q (q (w 0x94429e85590a8a 0x4bc0a2852d0ac2 0x153c36483d88307 0x94429e85590a8a) (w 0x4bc0a2852d0ac2 0x5160c1800b06a2 0x1b24264418381e6 0x94429e829f8a5a)) (q (w 0x514097818301da 0xf660a284650307 0x2c1ec80e9053d 0x944097853d0306) (w 0x4941d740e9828a 0x26c1dc412f8246 0xaf42de40998132 0x51614e83008137))) (q (q (w 0x17820c1c2c90b99 0x20402d4145828a 0x206031847880b7 0x163214fc0630921) (w 0x4c40ca42bd80c6 0x118e08a872887b3 0xbfc29b83d90a21 0x1246075850688cb)) (q (w 0x1922250c1610449 0x4f41a544cf827a 0x124209ec39904fe 0x1aaa073c0eb01ce) (w 0x8a432c40eb8152 0x124612c8255034e 0x118a272c2470969 0x5ac0fd4463849a))))) (q (q (q (q (w 0xfcc380841683f7 0x13fe0d08000882f 0x16e386805b09a1 0x95a283c3150a05) (w 0xbd421d450b836a 0x15ce15383a08a8b 0xada2bdc07109bd 0x29420145a580e2)) (q (w 0x1ccc02084028b63 0xc541a845c7856a 0x16f604585bc86a3 0x15da2e5c1550435) (w 0x5f41f74577835e 0x1cc1f5438f871e 0x105c0fa80448b9b 0x3c404b404587e6))) (q (q (w 0x7d609d834a812f 0xeb2145c28b07bd 0x18408544178ca2 0x24613880908bc3) (w 0x178e26b821d0215 0x3bc0c681fd0079 0x91408884468bdb 0x1962223c5ed007a)) (q (w 0x17b60b0823f0372 0x91c33045f18732 0xf411f8533048a 0x16340c581f08c23) (w 0x80c251805b09ae 0x62e28085130bba 0x128c289857109ad 0x163c112820301aa)))) (q (q (q (w 0x152c0c585510792 0x1a3a0c5c611007a 0xc841ca802f07ba 0xbe28081430316) (w 0x1b3c2a585dd0aa1 0x18fc0d3817f0b52 0xe6425085db02c2 0xbe01e8611005e)) (q (w 0x39a0c5c5dd0a95 0x121425f8399099e 0x6b40da86030002 0x39e0d3803d0a66) (w 0x425f86c50281 0x5021eec1af0622 0x9741ee8485022e 0x39e0d3802f01ce))) (q (q (w 0x39c114873d0e89 0x39e2a8803d0316 0x6420a0c5f10079 0x42c06a866d02a2) (w 0x81c08b8485035e 0x140401e84d700e2 0x506073802f0282 0x89428080d50bc5)) (q (w 0x9740ba81690b32 0x39c01e82430282 0x5060b0800081cf 0xe64248418b8b06) (w 0x14cc01e818b04e6 0xc8435f40e781ce 0x143406984a28317 0x62c19086b50382)))))))) (q (q (q (q (q (q (q (w 0xbc28984d70cae 0x16a2017c03d01ce 0x39c017816f0db6 0x16c0f7402f807a) (w 0x6843a8819e81cf 0x6be04e81de8317 0xbea1eec11702d1 0xf7417dc485043a)) (q (w 0x178e02d86aa8a1b 0xbc2a481310a1a 0x9cc29985010a26 0x18541c4450d807a) (w 0x9cc29982430a1a 0x135a139c4d7007a 0x45c17d450d8bc6 0x69c10e819285f7))) (q (q (w 0x140417d825d02d2 0x1d1c39d4193807a 0x1524017838902ea 0x140428981930262) (w 0x143401e82730aa2 0x50c01e823f0a02 0x78c0f6402f8a02 0x95412c81b1047a)) (q (w 0x82c276854701ee 0x1a430b414387c2 0x150427684d70216 0x7c40e0822301aa) (w 0x8dc0d883ff03da 0x151c12a82590452 0x14cc0a184bf09da 0x16a0a1c03d0a26)))) (q (q (q (w 0x12fc24281f1088e 0x154412c8603036a 0x50e28985330286 0x19e20c9c6c500b5) (w 0x12fc188855102c2 0x7b40f881c10326 0x50c0178513007a 0x166408b875c8287)) (q (w 0x1b1425f83110aa2 0x135c084805b0216 0xbc25080d5005e 0x1cf42a84193807a) (w 0x64e01e81930486 0xf401781610711 0x1014350421d83ba 0x9540d882f3046e))) (q (q (w 0x13b42a3854f04b2 0x8740c985330a82 0x78c073421d8c22 0x96412a81b1047a) (w 0x151c10e84bf088e 0xf4105851309da 0x39e1f081930a66 0x121410ec1b50af9)) (q (w 0x18440c9853301ce 0x9ce0da85dc81cf 0x9640d882f5076d 0x9cc24284470946) (w 0x151c07385510c6a 0x64c299854109da 0xe5c0b7829881cf 0x14cc073854b0252))))) (q (q (q (q (w 0xf401781430326 0x43405a80d6805f 0x186429b403d8216 0xec00985be81cf) (w 0x50e084810b0432 0x77a0c9c2ed0875 0x1352139c2c9058e 0x72c10d429984b2)) (q (w 0xbee16082de8437 0x185c10b822b07fd 0xede1ea81ef020e 0x111e07884570609) (w 0x138a22bc2ad0001 0x128626e84858c9a 0xd225fc4030325 0x2aa01ac00500a6))) (q (q (w 0x11602280010b06 0xdd2029c16f06f5 0x1a7427141fd83fa 0x4221bac52f0996) (w 0x17021bdc10d0e9e 0x4e40004025804a 0x143635880008a03 0x1a3416382eb0645)) (q (w 0xf0618a83c085d7 0x60a1dac3c90769 0xe642674183862a 0x14e36d8052899f) (w 0x26a289c2630b79 0xf5c074409b84c6 0x1506281800084c7 0x9422a4c1a70e91)))) (q (q (q (w 0xe0400041fd83fa 0x972128c05900e2 0x7f21c0c1b90b9e 0xa7c27141fd83fe) (w 0x114418882fc83ff 0x15f60fe84d0853f 0x193a2dec1650315 0x2403b45bf87e6)) (q (w 0x6d423d4077800e 0x14ba2e0c4d5036b 0x8ee2d784b90476 0xc941d781c10b35) (w 0x136a2d7c3a5062e 0xba2f1c5170172 0x2e40c6c18d03fa 0xf0416386448be3))) (q (q (w 0x9842194611862a 0x187e1598433854a 0x189e177807d0319 0x13fa31ac2590a71) (w 0x13fe1f9805900e2 0x42405c861308fd 0xe860d683a08c8b 0x8b40fe82550a79)) (q (w 0x132429681fd0a7a 0x17fc18a818c8c8f 0x14b406d86470a3a 0xbb435046478992) (w 0xb2e18a82ca8c93 0x1ae0a9806b07b1 0x149a0a9c0b30e35 0x1462325c5290632)))))) (q (q (q (q (q (w 0x5542bf46518da2 0x57e212815e8cb3 0x1442239c4730325 0x1c31e46618886) (w 0x19f615d83f88c7b 0x12dc1fc81f903dd 0x12ec20281fd03c6 0x19ac18d86a70472)) (q (w 0x11241ed842f06b2 0x1ccc39a85a108b6 0x130418682ef05e6 0x13241de84bd0966) (w 0x15fc033873683c7 0xc720fcc1550b12 0x49c209806707b2 0x1c9c0fc81ab07fe))) (q (q (w 0xe640fa406782aa 0x66404882b683eb 0x9e4296409180b2 0x10c334840e8333) (w 0xc741b6836b0242 0x10a421584130832 0x53c195834f036e 0x10e1c285dd0c9a)) (q (w 0x1aac05c81830a99 0x142426f81fd0a36 0x12320c1c1fd03be 0x6de28485e107ba) (w 0x89c0a885770919 0x6dc06a850907ba 0x146a0c1c4df0306 0x137c25581fd0b1a)))) (q (q (q (w 0x60e284857b0306 0x169415282870b41 0x42c3298071056a 0x137c038810d016a) (w 0x146c2ab854309e6 0x14240c1852b03fa 0x6a60d482588307 0x14220dbc6890569)) (q (w 0x60e0c1853b0b06 0x60a0fcc5c90609 0x7dc113436b855a 0x1423b43dd8ce2) (w 0x60c004816d07ba 0x2540fb81de82db 0x28c08480d5044e 0x25e04b800a812b))) (q (q (w 0x175429d41f782da 0xa4c1b783830c0a 0x28c08480d5060e 0x137c04a81510aca) (w 0x60c0fb86d7034e 0xa4c1c2836e83ef 0x3540fb83070ada 0x5442b280a30212)) (q (w 0x1fa0fbc4df012a 0x1fe15082af0556 0x42406a801f060e 0x25c05183cd091a) (w 0x2540fb81970336 0x2560b684df0306 0x8e014802308cd 0x2c31580930bd1))))) (q (q (q (q (w 0x60c0b680950046 0x28c08684de8047 0x6e4382853a8053 0x19940c940958306) (w 0x42405882db0cce 0x15342ab854309e6 0xfa42af4097862a 0x153405c851b0276)) (q (w 0x1640cf810d062a 0x60c2e7817d02ee 0x41c206416d87e6 0x65e04b83150a9a) (w 0x9d4158831d06e1 0x187422e844f05f6 0x13fc037856502a2 0x13cc0cb810d04a2))) (q (q (w 0xc542a680e10a86 0x60c1f986b10a56 0x15b20cbc09702da 0x12342958253043a) (w 0x5d40dd853b044a 0x5b40cb81a70372 0x137c0c1809701aa 0x5b62d88544812f)) (q (w 0x2f414482650c1d 0x137c037810902da 0xa4c14b830701aa 0x9c415982b70cca) (w 0x25c2ab854309e6 0xe720cbc55f07ae 0xe1c33285870666 0x7de1bd84de8337)))) (q (q (q (w 0x150c27982870b42 0x8c29580a30aae 0x42426f421d812e 0xacc149830701aa) (w 0x65c17480a3043a 0xe642af819b0a9a 0x25c2b2818307ea 0xb541c68628832f)) (q (w 0xe642af8391032e 0x65e04b818307ea 0x9c4158802905d1 0xa604b8365066e) (w 0x28c01181f70a55 0xa4159827105d2 0x1ba40cd839d0b42 0x155c2a184f30abe))) (q (q (w 0x15ac177854d05e6 0x15940c18503012e 0x62a011c097032e 0xdfc114859302f2) (w 0xb4c2a686a707a6 0xa441dd826d05a2 0xcc410183df0bca 0x131c0c183d706b6)) (q (w 0x1cd4230834d0622 0x1ccc2dc853b03fa 0x19340a785430512 0x1594011856d0bba) (w 0xa62798557012e 0x10c26f8063056d 0x1ba41cc834304e2 0x1ccc2dc80290ad6))))))) (q (q (q (q (q (q (w 0x17741a68289029e 0x1594011856d0c9a 0x155c2a184f3064e 0x25c1b58183030e) (w 0x4ec1314023812a 0x1d6c12a40298272 0xd3404840438212 0x16408684d48123)) (q (w 0x166c05181fd0b5a 0x2441d1409582ca 0x13f40ba85ad034e 0xe6409d821503fa) (w 0x58a048c1fd09fa 0xe6409d819f0da6 0x5d40bf85a8812f 0x24404a8321012e))) (q (q (w 0x1ada048c1fd09fa 0x13f41cc813b06a2 0xc9c1cc802703fa 0x2c0fe84fd0122) (w 0x2441938047004e 0x193c0fe84fd0732 0x7f427e83990276 0x2c05f8208804f)) (q (w 0x16415b404783fa 0x7d413880270b5a 0x7f404884fd064e 0x1d0c1f8853e804f) (w 0xc5c33d83b102ee 0x2c36b86d30b36 0x4ec0cf829b02a2 0x24429c84fd0732)))) (q (q (q (w 0xe8a04ac1fd004e 0x18b42d54097869a 0x7f427e81a7012e 0x16b203bc077012a) (w 0x4ec03b81a302ea 0x1de0fe84fd0732 0x120c0fe806309a9 0x13f203bc1fd00ee)) (q (w 0x25603b81fd0376 0x5dc36787430a7d 0x54429c804702f6 0x1adc18b859b0122) (w 0x9c00581d703f6 0xe6409d819f0536 0x13f403b8095099e 0xa4c303407783fa))) (q (q (w 0x24618282bb060e 0x25632d839b031d 0xf3204bc3bd0d4d 0xeba05fc0630c62) (w 0x55433f41638112 0x70c0e4806682eb 0x8a033c1750396 0x18e410d41778d1a)) (q (w 0x18c23f41798396 0x62e031848e8307 0x18120c7c3b30bb1 0x584110818f06e6) (w 0x17b412186d907e6 0x58435d418f8372 0xd020c7c1fd031e 0x1854110419783fa))))) (q (q (q (q (w 0x7f4177802e8337 0x7261dd85d88387 0x123c05c80610219 0x80c0e1851d09c2) (w 0x63c0fe8001005e 0x81a030c597022e 0x90c0cb806103ba 0xee4011406183fa)) (q (w 0xaec18b83a7031f 0x8c40e38216832f 0x123c285853c8387 0x6940cf80730372) (w 0x51a039c2250452 0x1ce03985f3000a 0x7d61f982730609 0x91c31182bb05bd))) (q (q (w 0x153c05c82750bf2 0x1474113856103ea 0x17bc1f982250be6 0x432039c4e100e6) (w 0x1d42ba41f58e9a 0xba20fbc1a7033a 0x153c18a81f7005a 0x69c0fa80a30172)) (q (w 0x1474270822904ae 0x17cc11282270382 0x764112823f0a7a 0xb3a016c22700e6) (w 0x7f429e813903ee 0x894003802d03be 0x153c31084e0800f 0x2740e08305062a)))) (q (q (q (w 0x1c00581d30a3a 0x15bc3a98608800f 0xc641d782bb02ce 0x70400385950ace) (w 0xb419280230ac2 0xb2c0114007844e 0x14fc04b8538805b 0x13540da829880e7)) (q (w 0x1bc06b8648813b 0x42405884be82cf 0x1354034806f02ce 0x14cc29a853109d6) (w 0x198429041b5861e 0x42c34e835701aa 0x12ec29984d5036a 0x9f427041b5862a))) (q (q (w 0x7d6163802283a7 0xc9a0ecc1d90045 0xe940ef41f7874a 0x7ee1e4802283bf) (w 0x8a103c2cd0045 0x75c01141d583aa 0x8261d2832483af 0x8a10ac3a50bc9)) (q (w 0xe941e840ff81fe 0x8c621a8022843b 0xd7a132c6950045 0x19d4011426d874a) (w 0x9f62d3802284e7 0x8a03ec07d0045 0x13c01142918b02 0xa6625a8022809f)))))) (q (q (q (w 0x8a155c7150045 0xe941c441dd83ba 0xb1e17c8022855f 0x8a0b9c3a502e5) (w 0xf0401140998132 0xb3627280228597 0x8a167c3b50045 0xbac01142d18886)) (q (w 0x96012802285a7 0x8a175c3a50d75 0x184401142f98882 0xc76313802285f7) (w 0x8a190c3a50c79 0xe940d743258bee 0x9e1d28026835f 0xc12011c1b50045))) (w 0x1b583ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(3,74961887160650264221007992),(17,1004408280489803840),(18,842273745229897842),(19,1040432126954569774),(20,999899734335611001),(21,122060220809351),(22,118207567519858),(23,14362787926),(26,6493974573458757107851),(30,123615100273530236058181646),(33,292766415063343126),(34,122608097353867),(35,1116993323036393606),(36,127001244287006),(39,118208976740466),(41,129207784399023),(42,7121163874714264961163),(45,117659959230487),(48,139102583791803),(50,9664061455),(51,2535566149850446600698311590821919),(53,463903200903553035),(57,76170960576705790703304764),(59,127005874454574),(62,14429511794),(63,70729650618262991339077768),(64,702640708787601423),(71,68723839295535),(72,67101065103759409334935579),(74,34760639186070445586989094),(75,563016481593188412),(76,124255217016946),(77,2332724718724998253256490438705158),(78,12886081566),(83,1012654900665982928595003260938),(85,122607827943471),(86,103366643605651),(94,36271464324604971379605528),(95,122060219342865),(97,824256600088977543),(105,14966702233),(107,123615100178952994481725446),(108,122059348205725),(114,163425615864559321056148537350),(115,8486367031561879601216),(116,1117019166324744326),(117,30239724134425),(127,842273746773524594),(135,130857655943345),(140,58337607614447471557804176),(142,138555109376087),(147,1819509228529057826),(149,123314344774361544546336778),(150,544992186337779753),(151,7718191139),(153,10846928735012546469894),(154,252569993078376513050291486726),(155,10847144912192706764806),(158,1040455773166362759),(159,517972787932479526),(160,12550758446),(161,16616688734915927710272063884977455122),(162,128657760338059),(169,391845606865551379),(171,2170465435547780508135207559380998),(173,19949416053143155257720838),(174,1342130966160039946),(175,1819512527466618890),(177,517967838720516115),(179,247614304428776030325742723087),(180,106115422748817),(181,7932924208295196156042),(182,2028429147199668962060237315063814),(185,7785363769252576936051),(186,20771357899574858552920570202153041951),(187,124259243802738),(188,8190876849509694365738),(192,562985691509047338),(193,819734300642762767),(196,123617129694646055857356834),(197,1116971880478400527),(198,14362820694),(199,124258908258418),(201,1837523629387644994),(203,97863179329587),(204,1116994970558857281),(205,1139516821214814386),(212,4362461225),(215,116010692010099),(218,122060220350578),(219,14899429390),(223,102258474082319),(225,517946396297633818),(228,139101174456437),(232,11289668611578937106450),(233,16644243486),(234,102816619585650),(235,100617327632498),(236,842271545871089778),(238,139104932561010),(239,100067571810419),(240,134704335896755),(241,1116978477884399644),(242,13724936103172116332626),(250,14430134386),(251,15705333875),(252,122059883798542),(253,139104933027954),(254,1581239),(255,138548129792015),(259,14161174642),(260,15436898419),(266,1135044010866016371),(269,517946396431958042),(270,1139547061006008435),(280,122056327979122),(282,138545646141470),(284,123617277192009961460531234),(285,1135009371148263485),(286,307039355139028688265290203164),(288,138555109343356),(292,106114617442461),(293,139101174235281),(296,1071985915741855759),(297,68723839295536),(301,139100771664026),(305,1035949972367917177),(306,8338896697503398379634),(308,1769969634238857282),(310,9298280535914895179891),(313,1017916329385050226),(315,139104060186781),(316,8389140539),(318,1139547610090455154),(320,8523413698179507732623),(321,1035949974516023496),(325,9187577553475172229330),(326,128657222991978),(327,36271648864101102147403810),(328,846779546565165170),(332,1058449279075934322),(333,1071953480082833547),(335,138552827674776),(341,14429667442),(342,15772401839),(343,846779546498056307),(348,40686628233247),(350,30238650343441),(351,185823237136402),(352,185825116184594),(354,14430027926),(355,124257096065138),(357,14430060658),(358,1139539910891855986),(359,1139547610090717298),(360,102816619380850),(361,70730351770196321389166706),(363,117660227665978),(373,1139513522277138547),(380,16980582514),(381,15772344434),(382,117658214400028),(383,105557411618831),(388,13557252179),(389,999914579554394259),(397,194620672491619),(398,102263642071154),(399,194621209395299),(400,6863013050369096867955),(402,122060220317810),(412,136351925338170),(413,66527366266918),(414,102816284008587),(415,12953297041),(418,47832447049745),(419,12550750365),(420,130845172359183),(424,14429905043),(427,47832447049742),(429,13282196222757367775272),(432,1117019716348993711),(436,1116998822675210397),(442,1135009371148746766),(444,14362288158),(446,138555109376120),(448,1071962825931620494),(453,37481164997557534188961858),(455,16980467889),(456,139104932905173),(464,7248289839),(475,136123914217843328727501464176442711556102),(481,563016481123033141),(482,819740902477537334),(483,1675407239156768820),(485,10470006814),(486,2080555025),(487,463924643527843887),(490,247607957310063223078670909446),(492,463901001343385614),(497,9187550532427432255689),(498,284758249370278385037548470303),(500,6912925710),(501,1071959527396614286),(507,14351864145614343323654),(508,563016481592983602),(509,14499438098204019736582),(510,163425615864572832405390508047),(511,1747451634491129890),(512,14942159955973048975366),(513,15089733908562725388294),(514,1842027226665910306),(516,105564793733142),(517,138551351279680),(520,5838725134),(522,100059182391311),(523,8191322706426317914135),(527,3350823),(528,6493974576207536177288),(529,3219787),(531,16624574905800796888358939),(534,3350835),(535,8121122919),(536,136355885244595),(537,477436541116416070),(539,122060220317767),(540,1824012829767303234),(541,1837523628649414722),(542,8191322725117277823074),(543,3318099),(546,1071983720074674247),(547,14899699859),(550,12550815898),(552,138552827641980),(553,4575242932028980084764),(555,15772401710),(556,869283249037221918),(561,1139516820342153361),(562,8486367065094702358570),(564,16980476061),(567,68727597850727),(568,123615875086320927760424974),(569,247614304797855028637411164170),(570,12507189738243388162054),(571,12550627462),(578,138545646600222),(584,1071959527396819009),(588,15089887047994768236578),(592,138554169425950),(598,106115422896285),(607,247614304797855028636538716166),(615,1040428282691068039),(637,126449676247070),(639,1004399485335625743),(640,100616522227758),(641,15503966383),(642,481939041164943371),(643,15503909039),(646,1071960077957988398),(649,247613095872062435605732212742),(657,842273747645841542),(672,15503966254),(674,1837523628649365529),(676,1071952929722081295),(696,30238650351641),(697,630832),(700,1139497027723534481),(702,12952453150),(705,532527),(706,6752310054181652938822),(707,7181451341),(708,481917598943272974),(709,136353804664890),(710,30238650343438),(711,16980541611),(712,8389140533),(713,10537361542),(714,129207784300683),(716,139101174358176),(717,1040432131183337622),(718,16643711006),(719,136353804632118),(720,1747451636102004802),(721,1139516821147631770),(722,4698005535),(727,8375646064413279936594),(729,1053905541636317214),(730,1035930179346415643),(731,1949911),(733,118211661627592),(734,8781708651454231085231),(735,122607291908238),(736,105562780344350),(737,481917598876090382),(738,91816133935174),(739,2535548810227415755466672986767366),(741,481917599077490714),(742,1071959527396614283),(743,130854568714382),(744,517946946456313882),(745,1425473),(747,968374537145409671),(748,139104597057723),(749,103366643802259),(750,8389484592),(751,7084252354570109820987),(753,1035927976699158551),(755,8634112159971199967296),(757,136905574105288),(758,130854837248175),(760,963872578529910807),(762,16980475965),(765,68726657769489),(766,124807925784691),(767,47832447049754),(768,2072820),(769,8389140509),(772,68726658187338),(773,32437673631766),(774,3154370586),(777,2080587793),(779,117570471175457090184601610),(780,66527366496326),(781,8781695141208057888968),(782,123615100291544634567647238),(783,58280827748422),(784,47832447205407),(786,999914579554689163),(788,6912925770),(789,98416425255046),(791,136352327458880),(793,122060219342862),(794,128655746220080),(795,14899429459),(797,4362559541),(799,8781442908838840983698),(800,134697892724818),(801,106115422830749),(802,819734302857355290),(803,9150589465541892571167),(804,1837523629387563037),(805,8634112156672665083962),(806,8389484648),(807,130853629116558),(808,8634112154473641828406),(809,117570471193471488694116358),(810,1662990),(811,15772475614),(812,3948067134974747607087),(813,517972787999858726),(814,138552827412601),(815,138553431654486),(817,999917328065290393),(818,630854),(819,15089751940554494763026),(821,1522280453443960918),(822,1139516821147566234),(823,181426532745286),(825,118211661086854),(827,118207768879242),(828,1139516821147631786),(830,950328248973025330),(833,8389460045),(834,116006262300722),(836,14899429451),(837,481918149437308975),(841,517961790601289747),(843,68723839295505),(844,35738087718941),(845,63225878470694),(846,32437673631758),(847,68727597850728),(848,1837523628380930077),(850,562982392705753130),(853,3154370582),(855,126454038577239),(857,8781492448984833540251),(859,8781690634858845749382),(860,1035945574924869696),(862,16980082859),(864,139103993348271),(865,1071959527396688014),(866,106114617417881),(868,4362559517),(869,1135043460975263849),(874,96217066512527),(876,1058449279075877039),(878,129207515717771),(879,1067480120246591663),(881,914332989407846546),(882,391845606865494045),(883,14430126230),(885,1117021365884239977),(886,32040297805993101930856482),(895,118211594469526),(897,968374535332282392),(898,1450049),(900,122059884806219),(901,63225878470678),(903,8633913996085943459883),(904,517970585956311087),(905,130305751867434),(907,47832447107103),(908,4362567727),(910,30239925592105),(911,309515235623463854381952466978),(913,270248416590946333),(918,1135007166018052150),(919,56631426211878),(920,1035907084971270174),(921,1837537374155374658),(922,1824026575273263170),(924,10847144907794660253719),(927,138542827659294),(929,68726658187306),(933,792729753094307879),(938,532497),(939,136354878709862),(943,4243233079294842822703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569560,get4 s2569560 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569560 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196a193c31906d9 0x1d7c2874333869e 0x172a1a0c5290a4e 0x18ec24c43438396) (w 0xd96396850e86bf 0x7b2011c2550045 0xaaa1b5c1ef0e72 0x9ca04cc2650132)) (q (w 0x26418280f300fa 0xc92132c1f5062a 0x13403e800b0126 0x7d418a82cb060a) (w 0xa040b281f6809b 0x4ec1f981a3033e 0x2ae055807682cb 0x68c0b781f70501))) (q (q (w 0x8520b7c3f3033e 0x14fa0cfc26b06ba 0xc9a10ac23b0bbe 0x1aac000426b870a) (w 0x32e065832084e7 0x19742b740e981d2 0x85411d85208503 0x8ee2c184d4842b)) (q (w 0x152190c25509a9 0x7f400280cd0226 0x7f400280cd01a2 0xef4140405581da) (w 0xc5416940d187b6 0x22c23a82c085a7 0xe4037827505be 0x7b2045c10d0212)))) (q (q (q (w 0x1b540e0819d0252 0x6f40b085db0442 0xb0611f81fd09a2 0x6e4160823f0231) (w 0xb0618884e28233 0x46626982030231 0xaca122c2450db1 0x1c8a12fc26104be)) (q (w 0x15240864261845a 0x854011435d84b2 0x45c02c83808047 0x424322805b0d3a) (w 0x12dc06d860d09f2 0x7f40c684d10a1e 0x294053436d8b6e 0xaec17340a784be))) (q (q (w 0xcdc1d7827105cf 0xd54143833686e7 0x96435c82b286ab 0x16f40d3810f0526) (w 0x2e4045410f87e6 0x13ac288853709aa 0x199c399437b84be 0x2cc271825f09b2)) (q (w 0xdfe17680b905b6 0xaec0c781c103dd 0x63e19184fb05be 0x51c08880210841) (w 0x1b0c0dd85bf0b6a 0xf3402c80d50912 0x63c08681090116 0x34c01783f306fe))))) (q (q (q (q (w 0x13ba010c25f062a 0x51e08f81250e5e 0xd940c7c1610921 0xbc0a3802107e6) (w 0x43c1bd831501a6 0xbe418a802f01a6 0x43e06d86128043 0xc541bdc2ef0319)) (q (w 0x1324087848e86ff 0x43e1bf852d09c2 0x7fc18880810795 0x42c07184728103) (w 0xc3426084b90966 0x2041ba83110796 0x20612f8315031a 0xfec0a684070065))) (q (q (w 0x38c05b807b00f2 0x184c1e682a90106 0x12cc23c845300c6 0x33c25884c10972) (w 0x634176808107c2 0x12fa019c25f062a 0x2c4034847d090e 0x182c34e8613016e)) (q (w 0x11c2067c25f01b6 0x1204274819300c6 0x33e12f80cf0a4a 0x136426681c70809) (w 0x7cc10084d0829b 0x3c0188011029a 0x37c07c840300f2 0x133426982f901ba)))) (q (q (q (w 0x1334202400f84be 0x15f2008c1b309b2 0x1a6407e84d50ba2 0x3c0e1801100f6) (w 0xeb2007c4d305f2 0x3740e781c3078e 0x17402f84030136 0x64c21c846d001e)) (q (w 0x134c26684d908f6 0xbe4019830f019e 0xf5c18a818d05da 0x97c04083e1021e) (w 0x54427f869c801f 0x36c12b8219034e 0xc540174011845a 0x30417240318bc6))) (q (q (w 0x17612f81568067 0x1002001c25f0005 0x97c201405f84be 0x1ee12f838a80f3) (w 0x10e2040c25f08a5 0x97c2d040cf84be 0x37e12f843a81bb 0xfda07cc25f04d1)) (q (w 0x97c33340fd84be 0x53612f83e4821f 0x56a0abc25f0c39 0x97c06b415b84be) (w 0x6ce12f873481af 0x4aa0e7c25f0e65 0x97c30b412b84be 0x9a612f83d4845b)))))) (q (q (q (q (q (w 0x1a82154c25f0ca5 0x97c072430f84be 0xdd612f847081cb 0x15121bfc25f07f9) (w 0x97c2e3438984be 0x50e12f81428717 0xf21c6c25f076d 0x97c05e403d84be)) (q (w 0x64e12f8192817b 0x19a1cdc25f0c91 0x97c38f406784be 0x5b612f816c874b) (w 0x5d20b3c25f02cd 0x97c045417584be 0x97e105818c8117 0x152192c3150649))) (q (q (w 0x8440c840098012 0x11fa02ac10b04ae 0x1444287851f0d2e 0x12dc188851e8323) (w 0x95e16084b08423 0xb0633282ed0101 0x14bc10180430a7d 0x11442a8851f0172)) (q (w 0x18821d3c31509c6 0x34c22843b18396 0x1641f581fe8767 0x2e427183f3021a) (w 0x147c1d984e30aa2 0x11420ffc315074e 0xa0418a81ff0402 0x10dc19d41ff862a)))) (q (q (q (w 0xe9e33281928677 0x2cc16d83b3821e 0x9d4349837e8167 0x75c18b8584876b) (w 0x17140d243b7858e 0x2c2ca8171062e 0xede1cb8059076e 0x106a1dcc2970a09)) (q (w 0xffa099c13301f2 0x93c08243c181fa 0x254193410580ae 0xa9615282b4812b) (w 0x72c12c834903e5 0x78e0f184ca8793 0x7c204fc09f0209 0xc54098833b0146))) (q (q (w 0xa7614e8306820b 0x219dc3150cc5 0x101406f419d833a 0x304004800a8797) (w 0xf4618a82e50056 0xffc212871d02b9 0x70c01d822d00be 0x36c05a80af0436)) (q (w 0x5760e5860b0d3a 0x438e81050dd9 0xebc2b483bf0b32 0xf4415d83f9075a) (w 0x72c0ae84c50226 0x14642aa84f10a52 0x80c2b384dd03fa 0xeb40e48568820b))))) (q (q (q (q (w 0x12b2089c2bb07f2 0x159c1e881130382 0x66a089c1050406 0x70418885690486) (w 0x57608984c5020a 0x19dc1dd868505c9 0x19e42d1804b0b1e 0x2b4172404b862a)) (q (w 0x176418a843103be 0x12e0fe82430096 0x12c056c3110ad1 0x41408984c502ba) (w 0xbcc03d404b8406 0xf4406080f4820b 0x7d419281b5028a 0x2b207ac04b062a))) (q (q (w 0x2407984c50cda 0x314060800b009e 0x12c192804b01ea 0xbbc10185668013) (w 0x13e18681928097 0x26004804b0a95 0x334002801f00fd 0xb24159827105d2)) (q (w 0x6f418383050526 0x42402c848b01aa 0x1374054858d057a 0x12a414681fd0a32) (w 0x1bc0ab40058012 0x12e0518324803f 0x2400283150519 0x146407584dc800b)))) (q (q (q (w 0x400484a903fa 0xfb42b44005800a 0xc6a004c3bb077a 0x8f4335869b066a) (w 0x101421f845d061e 0x105c0f7407f824e 0x53c1d2807f038a 0x1554278800907b6)) (q (w 0xc54002853905e6 0x95411482ef0a96 0x2600285390c6a 0x5600a8017027d) (w 0x5e01f804106e1 0xfbc0d3817b09fd 0x2041278573054a 0x43a03fc4a50926))) (q (q (w 0x422056c0b105b6 0xc3c056837502ce 0x125c252849500fe 0xc54251845105da) (w 0x116022852280ff 0x3060fe8279093d 0x30424d805b0e15 0x1aac0a040cd862a)) (q (w 0x73c24980ad068e 0x125424b84a50622 0xbb403f80cd05ae 0x1fa066c3150946) (w 0x73a060c49d0182 0x424086806f02ae 0x129424e80c100b6 0x1fc25182ed092e))))))) (q (q (q (q (q (q (w 0xbf2060c315092a 0xc5422680ef0c06 0x1fc0fe849f03aa 0x81403fc0c1019a) (w 0x3342f68272819b 0x1fc02d849507e6 0x143203fc3150182 0xfbc1c1817f0742)) (q (w 0x14cc1f98451048e 0xbc4017818d03fa 0x1132060c31500fe 0xe2a022c04508ee) (w 0x1aac038860d014a 0x197c1a381610002 0x3041f08045001a 0x634276854709ae))) (q (q (w 0xc5417882f5005e 0x164361400d80fe 0x7040cb404581aa 0x1fe09883cf03e6) (w 0xd74052c12903e1 0x3361d282548183 0x5ba075c3f306b9 0x634299813b0e0a)) (q (w 0x3aa07ac315005e 0x16bc1b040eb8276 0x2ac07580a305b2 0x112075c00d01a6) (w 0xf242c5804587e6 0x2e41f982ef0a7a 0x3ac2cf85ff06ae 0x34069831501ea)))) (q (q (q (w 0x3406980f50b3a 0x2ac382816481d7 0x3d600680d3062a 0x43e1f9838f04a1) (w 0x143c154868301b9 0x942089c51509ce 0x57608683f30e0a 0x7fa0b2c05f0839)) (q (w 0x1bc0878157009e 0x57427585350a42 0xc54017810d0212 0x442bc84b6821f) (w 0x434006850f0306 0x4a438b810901aa 0xbc08680590b7e 0x19342944011862a))) (q (q (w 0x4a408981f30396 0x67c30d85bf069a 0x4241f9801103fe 0x1bc08781f700b2) (w 0x1482008c315021a 0x1b0c00885110e16 0x42408680d500b2 0x139c1d9401187e6)) (q (w 0xb6c05c80b10a2a 0xc5401782ed0022 0x3407580f501a6 0x3d6100800c8023) (w 0x91436c824704ad 0x9640d3870b09a6 0x1ada087c00d01a6 0x69c2e084cf014a))))) (q (q (q (q (w 0xfcc08781f704b2 0xc5407a84d109aa 0x4400680d301d6 0x3ac07a84d10166) (w 0x4426b84cd09b2 0x14c2c54011862a 0xc54104800d01a6 0x19940a640b38022)) (q (w 0xbbc2b080eb84ea 0x2cc12f810f828e 0x2ce18a83630022 0x145c2f183c906ad) (w 0x10ca089c3f30a6e 0x1494314827505da 0x51c075414d8a4e 0xc54008818d0226))) (q (q (w 0x3d40c68363029a 0x14c00883150166 0x44104800d01a6 0x13ec176861e8167) (w 0xd8c18a818d09b2 0x34c02980110166 0x14e0088209001a 0xbc26d81130a4d)) (q (w 0x11408640b3862a 0x63c29940458212 0x44e18a83f3031a 0x1bc16f86650135) (w 0xbbc27a855904ea 0x434084803905da 0x3410085608073 0x57605683a6829b)))) (q (q (q (w 0x13d42ac816785b6 0x80401cc2ef0072 0x4400682ef029a 0x53600680d30226) (w 0xfa412c8349027d 0x135426d84dd09f6 0x44c0a6813f87e6 0x44029800d01a6)) (q (w 0x3f419580dc8227 0xfa418c806f066e 0x3ac3328693052e 0x5360a382750c52) (w 0x2cc09f816f85da 0x44c01780530022 0xc402240b3862a 0x3406982ed029a))) (q (q (w 0xbc029813f0166 0x4600883150226 0x652018c0b90089 0x162a022c121023e) (w 0x92c0f1859f0dca 0x3400781170406 0xc5400881fd005e 0x2ce362800c80a7)) (q (w 0x7f411f8161055d 0x4405980530022 0x1672029c00d01a6 0x440fe802f0406) (w 0x460068053062a 0x302029c6df08d1 0x4417c40c187e6 0x11c0eb859a8227)))))) (q (q (q (q (q (w 0x6ec14d84cf0016 0x11e00883f30276 0x634177864709c1 0x44c011413f862a) (w 0x1352011c011027e 0x34a09fc4d304f2 0x123a029c00d00a6 0x7fc177852d0d2e)) (q (w 0x34c055804700a6 0x8c18a818d001a 0x167c1ab809c808f 0x14e02c8315031a) (w 0x44404f863f0201 0xfbc0bd800d07e6 0x5fc0c281a100a6 0xfcc12783ef02f6))) (q (q (w 0x662029c00d01a6 0x14c0ff862f05de 0x8c18a818d008e 0x170405c80c0808f) (w 0x14e00680d304b2 0x14c26a83450905 0x44c18a818d0322 0x143a04fc04701ea)) (q (w 0x402055c51104f2 0xd5c06a80590b9e 0x2ac09f83f30bfe 0x63404f811100ae) (w 0x7fc00680d3062a 0x11c01180f50226 0x13841e6848e8047 0x85412a404785de)))) (q (q (q (w 0x13840c582b680af 0x11e02382ef05b6 0xbbc27a808b0ac1 0x44010800c813f) (w 0x2ae01187568043 0x14f413c86c90581 0x9d42c582ef0ab2 0x2ae18a80ab031a)) (q (w 0x2ac011802101ea 0x2c07882d08043 0x440ea833d0186 0x432011c00d01a6) (w 0xc406940ab8306 0xc54011802f001a 0xc601080230156 0x1d435981d90899))) (q (q (w 0x5842e683eb0376 0x34069801107e6 0xc601080310023 0xa94055c0ad0325) (w 0x2e427385150306 0x8c01780310022 0x14a018c021062a 0xc426a84d10022)) (q (w 0x8418a8023005e 0xdb41ab82568023 0x45c2cc838100b2 0x3406983f3001e) (w 0x440fe8315005e 0x3c030811c801f 0xbc00680d30166 0x80c00881fd062a))))) (q (q (q (q (w 0x1172006c011001a 0x193a007c31f00f2 0x4608580590276 0x42010c00d0559) (w 0x4630680010732 0x2011c00d017d 0x341fa40318042 0x55c0274053872a)) (q (w 0x13e086810900de 0x6c4034806f0719 0x12da030c259021a 0xba4051860b0e16) (w 0xa742dd40b3801a 0x2fe00680ed060a 0x4da060c2e102e5 0x660a4801902ca))) (q (q (w 0x147426481cb04c1 0x6b402a40d38a5a 0xd842e9405580e2 0x2a07ac05303ee) (w 0xba4164827b017e 0x2e40c6813d05ca 0x174c06980610146 0x156427a852d0a3a)) (q (w 0x1262069c00d03ee 0xa82089c30f046e 0xa8c080830700a2 0x12e404081110b26) (w 0x8a41d2813d0226 0x162c00084810362 0xce43aa825904aa 0x1494274858305e6)))) (q (q (q (w 0x872080c00d03ee 0xc04161826f0726 0x9c413d82b30526 0x1992059c00d0166) (w 0xe72088c2a7088a 0x202089c32b065a 0x44c1f080b301ee 0x3dc13c80808167)) (q (w 0x44408980b300ae 0x160c0c680010732 0x14c0fb82f305de 0x14c07a80d30202) (w 0x162400c85c280af 0xbfc35580e301c2 0xcc40f480270022 0xbcc06f401189d6))) (q (q (w 0x52c1b54019861a 0x6420f83db0d36 0x9e0e583bd02ea 0x1a7430580690459) (w 0x2059c08101ba 0x44417f80d38732 0x144401380b3054a 0x7dc19882f30022)) (q (w 0x14f4290853509d6 0x4602980570a72 0x9e091818109ed 0x15e00685030ba5) (w 0x8c407ac1450015 0x406006850281ef 0x3de00681f501ed 0x432088c1010001)))))))) (q (q (q (q (q (q (q (w 0x2e4021411d816a 0x4de155818c8247 0x18bc0fc81f50319 0x15c03b82ff0022) (w 0x7c084413f801a 0x2bc03c401f821a 0x2ca0a5c01f016a 0xee40a580190b0e)) (q (w 0x14d42758099062e 0xbcc28885390a42 0x14c29e801106f6 0x632008c057027e) (w 0xeec0bc413f836a 0x8dc202830e829b 0x3406a830682c3 0x5ce3a5800082cb))) (q (q (w 0x5ee00680cb04c5 0x42a074c00d01d1 0x8b4154818180d2 0x2d412a822b07fe) (w 0x147412c80610362 0x3ac000818d01d2 0x158427a85590b06 0x412075c3630a5a)) (q (w 0xd8c1f081858a4a 0x62e008852701d6 0x43e0bd810f0319 0x6c405a822b0269) (w 0x964030825503da 0x154c27785170396 0x416089810480c3 0x160c000810f00c2)))) (q (q (q (w 0x62c075836307c2 0x5ec00040eb8022 0x3a401c818c821f 0xe62b085830002) (w 0x160c000817b06f5 0x20201cc0110072 0x161c12a812d02c2 0x149c325850f05e6)) (q (w 0x1494274852d0a52 0xc4c0a5845481d3 0xc6436483b90b0e 0x13d42b085670a3a) (w 0x6c400e8132826b 0xbcc1d186190b0e 0x146428a86510666 0xc641b94133869e))) (q (q (w 0x7bc0c680a30012 0xd3c09981cb05de 0x160c074813500c2 0x4407583e10072) (w 0x14bc23785268013 0x4142b740398a5a 0xe413c83630ac6 0x6201cc0090022)) (q (w 0x4b41d24061885a 0x23403081d104aa 0xea42c883550756 0x14bc293864b077a) (w 0x18629284e90a5a 0x236140833b0481 0xebc06880a305cd 0x23428f81cb03de))))) (q (q (q (q (w 0xc64365861904e2 0x9e42b1856f0ad2 0xe4004801100c2 0xe61c3839c8013) (w 0x4429b81050a79 0x242030c00906c6 0x236006852101aa 0x40bd80b30a21)) (q (w 0x13ac17f86b905e6 0x39c01c85210a6a 0x2340858537069e 0x14f403085e70a72) (w 0xc12030c0110012 0xef41f3820f0cfa 0x14da048c00d01aa 0x1841de8011085e))) (q (q (w 0x18a2004c0090a7a 0x5940da818d0526 0x18600680d50ac2 0x184059c2ab06f5) (w 0x186008800901aa 0x193a068c0b9026d 0x6c41c640e78272 0x193a074c25900d2)) (q (w 0x41cb800d0052 0xa608580590b06 0x422075c60d0001 0x39c1db404b8096) (w 0x160c0008275072e 0x16405180290ac2 0x18a2014c1090216 0x1a403c8193052a)))) (q (q (q (w 0x156427a85610ace 0x3d600680f481cf 0x4c01482ef01cd 0x12c0c680b10216) (w 0xc941bd40298212 0x39e08480a30097 0x18400480110051 0x2e4192818c8023)) (q (w 0x2402580a30a3a 0x18400881090146 0xa600681f88023 0x17c2025c5950015) (w 0x1d400040618132 0xcbc19683e680eb 0x434044837e820b 0x354059408983de))) (q (q (w 0x44004853d01ce 0x46133807a8013 0xc4a03dc03901bd 0x962059c455054a) (w 0x193433740e78362 0x108c07c82870512 0x476037811c81f3 0x632016c0c90059)) (q (w 0x3041a540c982de 0x3416182828183 0x4d613c85628267 0x1bc289816300f1) (w 0xe24053810d0212 0xbd4294864b0b0e 0x2c24e80370b2a 0x8241a880cb0402)))))) (q (q (q (q (q (w 0x406484e90a4a 0xde00485270b06 0x3b4028824f0205 0xa3c03d40518236) (w 0x18ec17a855d0932 0x80400584a70b2a 0x160c0d880010196 0xf5c2a984ef04b2)) (q (w 0x180203dc3510412 0x95410783ad0776 0x42c05182e50576 0xd2064c00d021a) (w 0xc6424581bb00a2 0x180415d83bb0752 0x2c0068021028a 0x32402c83910142))) (q (q (w 0x1ec01183510402 0x240658057006e 0x1460068632806b 0xbd41298499039d) (w 0x13c425485690c76 0x5b400f83888143 0x9e42c384f7095e 0x44c10080a10632)) (q (w 0x14403780690096 0xd4410480cb006a 0x2402b803700f6 0xd402a8000806b) (w 0x1aba01ac057006e 0xe6c160404b8402 0x64a028c2750226 0x144117830d020a)))) (q (q (q (w 0x1044037806900f2 0x12c028c2750d26 0xdc01a818d028e 0x3d201ac0570012) (w 0xde0fa82fb00fa 0x22a016c035005a 0x149c025c27502ba 0x4d202ac1470a4a)) (q (w 0x15408982f90096 0x15c016818d028e 0xa2a016c009006a 0xd600681f503f6) (w 0xe6a025c0890211 0x1a4c03483b500f2 0x9d41ab85ff023a 0x149427485270a1e))) (q (q (w 0x55c0c0807880f7 0x13c0c98693016e 0x145428f8275061a 0x1ec0a383b10a2e) (w 0x195c0fb407d831a 0x3a40ab810a8113 0x82436040a1823a 0x17ac15d8640816f)) (q (w 0x7a064c00d0506 0xa1406f80bd014e 0x19442c383b90192 0x160c00080b70a32) (w 0xf5c28a850f09ce 0x35c2b840a785aa 0xa1406f8081017a 0x14a432585870192))))) (q (q (q (q (w 0x160c08e80010d82 0xf841eb852509d2 0x15c10480a705aa 0x1a6a040c009005a) (w 0x28405940b7823e 0x474364811301d2 0x20405b83e10143 0x2402b802d014e)) (q (w 0x145c27380508103 0x2040c6807b0246 0x222028c02d00ae 0xc2c0054057801a) (w 0x17f40d2817106ee 0xb9401582e300b2 0xa600681f70052 0xb2417280930609))) (q (q (w 0xae00685950016 0x164c05f86730609 0x15c1f1813d0422 0x147c04780010732) (w 0x2401680510a1e 0x133c3394057801a 0x1b740fb83950052 0x96400084b9034e)) (q (w 0x14bc2c184810622 0x8e006802303ee 0x3417280a30085 0xc5c0e583af0576) (w 0xa241ad40238046 0x117c01585290c9a 0x39c000813d01f2 0x14942978583061a)))) (q (q (q (w 0x144011833107ae 0x282011c0570012 0x13da014c27909ee 0x48409284f10e86) (w 0x15c01480228057 0xc34055402380a2 0x143c273851f009e 0xc4402540438a2a)) (q (w 0x13e05c84e90a5e 0x8c0c680430762 0x9b2011c051005a 0x39c06682850266) (w 0xa429284e90a5e 0x144011807d06ca 0x134011c02d0012 0x63417c80428053))) (q (q (w 0x3a4090802680a3 0x434037804f0226 0x63402882f90172 0x24011802d0052) (w 0x9f410381da804f 0x80c24d4029859e 0x9c434482b8809f 0x183406a82e9001a)) (q (w 0x28c028c1010002 0x3405c818d00af 0x6f405281a280df 0x18c00084810732) (w 0x1c2c08686ab00b2 0x404075406380de 0x63403182ab01aa 0x40413940638172))))))) (q (q (q (q (q (q (w 0x80c24e406380c6 0x167c006805680df 0x147a02bc06303fa 0x60c00c84b708c6) (w 0x43400f860b0002 0x145428e80570d56 0x7f403184e70a1e 0x146006805080af)) (q (w 0x28c02881670319 0x18c0fe84e70a2a 0x144283827280a3 0x634178804e80a3) (w 0x7f4031805700a2 0x1c3c3a1851e809f 0x158a028c6510a32 0x47c098855302ea))) (q (q (w 0x1440e58343084e 0x9dc25b405182aa 0x1054193869d0706 0x15e0aa81fd0a2e) (w 0x47c0a580710165 0xd0c21380db01c6 0xf840aa80570396 0x7f4027800500a2)) (q (w 0x264021818c80a3 0xc8c00080510087 0x147202bc1fd009e 0x15c031c2ef0052) (w 0x1440fe8099031a 0x15e02783230002 0x1ee2a980670ac5 0x83c13481050ab5)))) (q (q (q (w 0x196409881ab03e6 0x14071802b00f6 0xd5c03685ff0172 0x1c4c183407b8002) (w 0x9a203ec00d04ee 0x196409881f30356 0x1ec03e84c30982 0x182c06a80e300da)) (q (w 0x15c05c85ff06ae 0x2640c6800502aa 0x7f4191800100a2 0xaec1814051809e) (w 0x18241098293075e 0x35428b865104d6 0xc8c0028043001a 0x15e0fe851f009e))) (q (q (w 0xd3c24d82030a39 0x564326830d02da 0x145428b800504d6 0x4c02781fd09ce) (w 0x15c084810b0086 0x13c0fe83230a3e 0x5dc13e859e8087 0x84c1dd81e1075a)) (q (w 0xc1403e83ed0576 0x35406d84b7049a 0x17d202bc00d03fa 0x1ee19382190706) (w 0xb740f38619078d 0x20610b83af0756 0xffc1a980390325 0x1e42358081038e))))) (q (q (q (q (w 0x2c403d815901fa 0x424085801307c2 0x79c1a983c08073 0xebc1d58373010e) (w 0x10f2040c0a3042e 0x71c106814306a6 0x1ec0ac8081010a 0x145c3288039031a)) (q (w 0x7f42738515009e 0x42408580130146 0x18c0c64039801a 0x10c02b80390132) (w 0x7f402780050646 0x10e10185608073 0x158c25383850122 0xafc1d74057809e))) (q (q (w 0x113c02b831900c7 0x2e405a80a902ae 0x1c2c01581cb01c2 0x13c02184a680af) (w 0x2e4015808a80f7 0x63417782f100f6 0xc8c0fe80570132 0xae0278039000a)) (q (w 0x10c1de835907b5 0x158c253823307fe 0x112c03183190aa6 0x4840ac80fd0006) (w 0x2642e881cb0436 0x2d4054818d03fa 0xac2ff8109015e 0x13c01c80050646)))) (q (q (q (w 0xeb413e83688057 0xaec1f683bb03c2 0x1f4182824d0426 0x13c19181fd0b6a) (w 0xeba02bc00d01aa 0x340e583190c6e 0x48403e84b280f7 0x63405c808a8103)) (q (w 0x2040fe807b0132 0xc8c02b80d501b6 0x5241cf4057809e 0x70c1ff83590d36) (w 0x129c02186c50986 0x18c194831906ce 0x56407e80030896 0x2640e5821b0242))) (q (q (w 0x18a021c18d03fa 0x4840ac80030896 0x17fc0e5821b0632 0xe08480b5015e) (w 0x2bc05a80a90085 0xac02b85ff0212 0x1402783230072 0xe6010802b80a2)) (q (w 0x113c03187110635 0x41c022815708ba 0x2e405a836301c2 0x40e5802b0d56) (w 0xe4000860d0072 0x35406886aa8057 0x49400740438c1a 0x40158042801f)))))) (q (q (q (q (q (w 0x10540db402b8072 0x1834006800101aa 0xe401581fd0002 0xe604c818c8057) (w 0x39415b8287061d 0x2d403c81070a4a 0x192c00b850f015e 0x56a021c4e90a52)) (q (w 0xa4c1d78371039a 0x143c18283070576 0x7f408680150c96 0x13c01585270a52) (w 0x192c00b8043001a 0xac02781fd0a52 0x4fa021c0d5030e 0x11600680d500aa))) (q (q (w 0x10e015804f0086 0x80c06e82f30a59 0x14940348587045a 0x1274085852909d2) (w 0x143c02181090152 0xac027864b03fa 0x10c2ff818d0132 0x13c0fe83230a1e)) (q (w 0x71402e40438056 0x4340f9806d039a 0x144054806e80a3 0xccc1a9852d012a) (w 0x4c429485250682 0x13c29381fd0a1e 0x13c191806080a3 0x402881fd0a1e)))) (q (q (q (w 0x4c40f8802b0086 0x143c29380430002 0x10e015804f03fa 0xf6401f805f02bd) (w 0xfe05780b5020e 0xa9402080790255 0x13a42928107056a 0x13c02183630a4e)) (q (w 0xac28780af016a 0x640c2405183fa 0x1a403c82030a5a 0x13a429280510216) (w 0x13c02183630a4e 0x2a424e80af016a 0x6601581fd0a1e 0x1a408580410569))) (q (q (w 0x4340df84568083 0x3401580430032 0x8438880008033 0x6426d801909a6) (w 0x9d4089861e8043 0x14c010402b85da 0x3416480328043 0xeac0c480de8067)) (q (w 0x16cc179812d0b0e 0x134c26d84e10396 0x64021c4d9099a 0xa2a027c021000a) (w 0x5404d4051801a 0x1440c683e905da 0xeac1d783bb0576 0x72c2d983b90b0e))))) (q (q (q (q (w 0x136426684d309b6 0x1400c804f002b 0x54021404f8042 0x14600c84d28087) (w 0x12c40d3807d0469 0x8a407d80d504ba 0x434581550686 0x1440e580050202)) (q (w 0x13e02780210032 0x136c17d802b0319 0x13c024c3630092 0x1fc16f40518032) (w 0x1ac0a9800f0176 0xd8c0988275079e 0x3dc01986e2801f 0xc740c681b50596))) (q (q (w 0x3427082ef03a6 0x15600c82f90067 0x49a027c04f00a2 0xe141ac81b30786) (w 0x138427184a105e6 0x15e26c84cd09a6 0x11ec2fd82490001 0x138c18884b1067e)) (q (w 0x14402780050032 0x12600c8048809f 0xa240d586a50795 0x136424285dd061a) (w 0x1462718155099a 0x1400c84d300aa 0x7f402784d080ab 0x5540a6404f8032)))) (q (q (q (w 0x10c28180010c02 0x84002801909a6 0x107c1b54043801a 0x5424a83890662) (w 0x177422c830d029e 0x138c250805700a2 0x72c01080050086 0x13c00c84d909a6)) (q (w 0xe2021c0490043 0xc8c01081fd05de 0x12600c84e10086 0x140c000804300a9) (w 0x12600680210092 0xc8c28180550001 0x12402181fd0052 0xe2014c00d0042))) (q (q (w 0x138c22c849505e2 0xe6191801903fa 0x11ec27185fb0a81 0xc442588115001a) (w 0xa401c801909c6 0x10c0028021009e 0xaec38483708043 0xc1a014c00d075e)) (q (w 0x341804039801a 0x12600683048087 0x362027c00d0c49 0x342234051801a) (w 0x36006817880ab 0x72c38580a306e5 0x4ec00040578b66 0x17e0dc800080bb))))))))) (q (q (q (q (q (q (q (w 0x2030c0c30001 0xa6c00040638bae 0x1ae0b5800080d3 0x2036c1870811) (w 0x1c000406f867a 0x1e608c8000800f 0x203dc3610001 0x8426840018196)) (q (w 0x49a00cc01903fa 0x95400880cf03ce 0x133417980e707b6 0xd3c00c84d509b2) (w 0x2426d84e106c6 0x135439f83e10032 0x4600c800909a6 0x8617d802b005d))) (q (q (w 0x6429087110a6d 0xcbc19483aa8057 0xae2c1802a80fb 0x64290800f0a6d) (w 0xac01a802f0b06 0x3e008803103d2 0x64290802309a5 0x1040a5812a8023)) (q (w 0x14dc29f84d5061a 0xd8c00c84eb0057 0x440e5807d001e 0x9e401184e2806b) (w 0x440078019006a 0x17fc17d802e806b 0xd40f484d3008a 0x13ac29a802a808b)))) (q (q (q (w 0xae00783630032 0x9e41b180210ac5 0xac01a800f03d2 0x52a007c053008a) (w 0x9c29040218082 0xd3c02b402b8032 0x136c269859d005e 0x7a400c800909c2)) (q (w 0x5426e4035801e 0xa00ac035001e 0x14dc29c85e7011a 0x54011800f0032) (w 0xc22001c0110032 0x179c30483af0526 0xb1200ac53f0a72 0x444001403584e2))) (q (q (w 0xfb41dd800c8007 0x554345853f0452 0x14e426a81cb00ce 0x6429084eb0a6a) (w 0xc2c1800f0006 0x3601584d28007 0xae38c822903b9 0x64004800f0065)) (q (w 0xc17c40338006 0x6401340038066 0xae01584d48067 0xc34010828901bd) (w 0x14d4275800d0c9a 0x3c001853f0a72 0x3e00c84d50032 0x9e400184e30066))))) (q (q (q (q (w 0x1342001c00f001a 0xc00c85110046 0x144401384d0801b 0x632001c0030032) (w 0x10440518271058a 0xbfc26a806d0b4a 0x160c018800f8032 0x80424f40218062)) (q (w 0x424085801302da 0x2429a84eb011a 0x179c2c380410032 0x6426a853900ee) (w 0x8e010800d001e 0x167403d810f0319 0xd7c06f402789c2 0x16cc2c380c9050a))) (q (q (w 0x137426c84cd09b6 0x1b9c315806a8067 0x34c02e80c100d2 0x9c12c81a70066) (w 0xb4008800103ee 0x8400680190046 0xbc410084948003 0xb40138001031a)) (q (w 0x840fb80190046 0x60118583001a 0x73c0c680ad003d 0x19341638289006e) (w 0x14e429a84eb0a42 0x84016853f0646 0xbe400080030032 0x64004802d00ee)))) (q (q (q (w 0xc92004c0010006 0x63427082f70e06 0x400184e105de 0xbe439f400d8012) (w 0x2426984d5001a 0x3a000c0010032 0x40018019005a 0x600c80010476)) (q (w 0x50400040038416 0x3600082eb0013 0x3e158803d061d 0x142008c2eb0001) (w 0x158c1c2836f0526 0x12b40e080290632 0x15ba00cc00101de 0x1a7a00fc56104d6))) (q (q (w 0x862b385690dd6 0x147c27184f7001d 0x9ac1b88619065a 0x3e1798319064e) (w 0x3c011c3110ac5 0x640f1801f001f 0xa200cc151000a 0xc64199804b03d6)) (q (w 0xc28f84e30ac6 0x154c07383a4804f 0x9c13580970a6e 0x12415d812f05e6) (w 0x7c00781e301de 0x54400c80010042 0x7e32180008033 0x434041801702b5)))))) (q (q (q (q (q (w 0x69c0ce80590216 0x12841d18129003a 0xc641a783330c32 0xdf400780230006) (w 0x64002801f03c6 0x1ca002c031001a 0x8a4157400f84aa 0x3e0008019001e)) (q (w 0x15bc077831103c5 0x400c800f000e 0x16018800d000a 0x1e13583110985) (w 0x4240f2822d08d5 0xe402180d50576 0x10418c83710526 0x3628f84f70ac6))) (q (q (w 0x6bc0244007800e 0x2007c001044e 0x3c4000401781e6 0x7607780008033) (w 0x2010c21f0001 0x89400040238442 0xa61118000804f 0x2016c2270001)) (q (w 0x90c000403383aa 0xf611f8000806f 0x2021c2470001 0x13c000404581fe) (w 0x12e001815a8093 0x2027c2910001 0xc07240578532 0x19e0b4800080bb)))) (q (q (q (w 0x2028c0510001 0xd1c0004069855e 0x15602a800080d7 0x2037c06f0001) (w 0x94000407385a2 0x1de1668000804b 0x203cc00300f1 0x96c000407b8a46)) (q (w 0xe001803e8003 0xe141b7829300a1 0xeba003c007001a 0x2bc04280870ca2) (w 0xee01d804a801b 0xfe2b483110989 0xf5c01f803b000d 0x42c009801d0022))) (q (q (w 0x3c06a8109001a 0x44007801d04ae 0x1601880050012 0x167c2ce80b9013d) (w 0xc8c1324007805e 0x3417c8006801b 0x5ca003c0050062 0xc4006400f80b2)) (q (w 0xf43174005800a 0x36013822904aa 0x74008c5ff04ad 0xbc2cf800d01aa) (w 0xd5c00781f2801b 0x17c108800f8172 0x4e0e08079003e 0xc8400782550a21))))) (q (q (q (q (w 0x8a40e0801302fa 0x16a007c027005a 0x4e03c81090406 0x4428f83c50a21) (w 0x3c06a801d0026 0x1c002800d005e 0x42c04e40058012 0xa7a003c05900ea)) (q (w 0x2c03180610086 0x8c016806f0032 0x36002800900d6 0x411482550029) (w 0x60e081fd004e 0x5fc12c83ef0815 0x1404003819d034e 0x35400b802100f6))) (q (q (w 0x1ac01881fd0002 0x6002800d0012 0x5f428080250339 0xb1c027806f0016) (w 0xc8c00480010066 0x608880050062 0x16000858308ca 0x14dc28880030215)) (q (w 0x4842c1806d05fe 0x411d8363000a 0x1601e80288007 0xe2003c0710001) (w 0x42c06a82b50526 0x160c0004007800e 0xdc35e80688013 0x1e003800909aa)))) (q (q (q (w 0x1692006c23b0001 0x3e00082c504e2 0x1602a81df0009 0x28c1ab800f005d) (w 0x3e0008071021a 0x46188804100b9 0x1c002801d04ad 0x3c000858309aa)) (q (w 0x4400d85a4800b 0x139c355810b0106 0x420a851f0002 0x16003800509a2) (w 0x1aac2d280a30069 0x4611c8388800f 0x14ca009c0070001 0x160c00ac2ff0822))) (q (q (w 0x4c002800103fa 0x140fe823a8027 0x52002c0130002 0x1e2c181fd000e) (w 0x46186801104a9 0x2003c0070001 0x135405480138d56 0x200ac49f0a22)) (q (w 0x5200bc0050056 0x74a00ac0010b06 0x5e00a8007002e 0x6a400b801109c5) (w 0x133426c849509aa 0x4600a8001000e 0x125200ac0050099 0x16c017801305e2))))))) (q (q (q (w 0x4600881fd002a 0x14c00140138402 0x8a412a840a8007 0x1cc00e807700ae) (w 0x1442001c0050006 0x26006800f0012 0xb4c0224007800e 0x140198011018e)) (q (w 0x1c00984e106f2 0x1bfa001c0030012 0x42003c0c504fe 0x19a004c0030406) (w 0x360088003022e 0x1c00586550091 0x19402a801103ea 0x16002800d0002))) (q (w 0xc0fe8047005d 0x160068009000a 0x3403283570e61 0x242cf80050002) (w 0xc0fe8015005e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h31 h39 h48 h55 h56 h59 h61 h79 h86 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have good : Claims4 f s2569560 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u92 Z1430 92),Z3325,(R u1 Z8 1)⟩,⟨Z403,(R (R Z1794 u97 97) u103 103),Z3902,Z403⟩,⟨(R Z721 u110 110),(R (R (R u109 Z2323 109) u110 110) u125 125),Z4023,(R Z721 u110 110)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2752 u125 125),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1495 u95 95) u125 125),Z3517,(R u65 Z117 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1901 u97 97) u103 103),Z3926,(R (R Z509 u66 66) u90 90)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2525,Z4050,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1179 u95 95),(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),Z1529,Z3661,(R u1 Z212 1)⟩,⟨Z542,(R (R Z2089 u42 42) u45 45),Z3953,Z542⟩,⟨(R (R Z964 u81 81) u84 84),Z2639,Z4081,(R (R Z964 u81 81) u84 84)⟩,⟨Z1235,Z2972,Z1235,Z1235⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1666 1) 34),Z3799,Z308⟩,⟨Z630,Z2211,(R Z3979 u79 79),Z630⟩,⟨(R u86 Z1051 86),(R (R (R Z2699 u84 84) u114 114) u120 120),Z4156,(R u86 Z1051 86)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3177,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 (R (R Z1446 u84 84) u90 90) 92),Z3422,(R u65 Z28 65)⟩,⟨(R u1 Z423 1),(R u44 (R u34 Z1813 34) 44),Z3912,(R u1 Z423 1)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R (R (R u109 Z2327 109) u110 110) u125 125),Z4031,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1130,(R u56 Z2767 56),Z1130,Z1130⟩⟩,⟨⟨(R u65 Z128 65),Z1500,Z3545,(R u65 Z128 65)⟩,⟨Z518,(R u46 (R u34 Z1923 34) 46),Z3935,Z518⟩,⟨Z917,(R u34 (R u18 Z2551 18) 34),Z4060,Z917⟩,⟨Z1187,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1540 86),Z3697,(R u65 Z233 65)⟩,⟨Z554,(R u109 Z2103 109),Z3959,Z554⟩,⟨(R u18 Z971 18),(R Z2645 u123 123),Z4118,(R u18 Z971 18)⟩,⟨Z1247,Z2992,Z1247,Z1247⟩⟩,⟨⟨(R u39 Z315 39),(R (R u34 (R Z1729 u2 2) 34) u42 42),Z3823,(R u39 Z315 39)⟩,⟨(R u109 Z651 109),(R (R Z2221 u108 108) u123 123),Z3985,(R u109 Z651 109)⟩,⟨(R u86 Z1058 86),Z2719,Z4161,(R u86 Z1058 86)⟩,⟨Z1341,(R (R (R Z3224 u110 110) u125 125) u128 128),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1455,Z3491,(R u1 Z91 1)⟩,⟨(R u65 Z440 65),(R u98 Z1841 98),Z3917,(R u65 Z440 65)⟩,⟨Z814,(R u48 (R u46 Z2345 46) 48),Z4035,Z814⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u86 Z2789 86),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z147,Z1506,Z3613,Z147⟩,⟨Z525,(R u39 Z1971 39),(R Z3940 u79 79),Z525⟩,⟨Z935,Z2594,Z4065,Z935⟩,⟨(R u56 Z1200 56),Z2947,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨Z275,Z1606,Z3726,Z275⟩,⟨(R u92 Z594 92),(R u98 Z2151 98),(R Z3964 u79 79),(R u92 Z594 92)⟩,⟨Z1023,(R u56 Z2653 56),Z4123,Z1023⟩,⟨Z1256,(R (R Z3015 u90 90) u114 114),Z1256,Z1256⟩⟩,⟨⟨(R u39 Z320 39),Z1746,Z3854,(R u39 Z320 39)⟩,⟨(R u109 Z663 109),(R u48 (R u44 Z2230 44) 48),Z4007,(R u109 Z663 109)⟩,⟨Z1065,(R (R (R Z2726 u55 55) u61 61) u181 181),Z1065,Z1065⟩,⟨(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R Z3228 u110 110) u125 125),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z3498,(R u1 Z102 1)⟩,⟨(R u65 Z449 65),(R Z1877 u45 45),Z3922,(R u65 Z449 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z2499,Z4045,(R (R Z825 u79 79) u112 112)⟩,⟨Z1161,(R u127 Z2850 127),Z1161,Z1161⟩⟩,⟨⟨(R u1 Z205 1),Z1513,Z3639,(R u1 Z205 1)⟩,⟨Z531,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3945,Z531⟩,⟨Z960,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4074,Z960⟩,⟨(R u86 Z1210 86),(R (R Z2964 u123 123) u125 125),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨Z300,(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),Z3765,Z300⟩,⟨Z620,(R u44 Z2174 44),(R Z3973 u79 79),Z620⟩,⟨Z1043,(R u56 Z2665 56),Z4149,Z1043⟩,⟨Z1280,(R u44 Z3085 44),Z1280,Z1280⟩⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z1770,Z3896,(R (R (R Z375 u16 16) u40 40) u136 136)⟩,⟨(R u46 Z680 46),(R u44 (R Z2247 u42 42) 44),Z4017,(R u46 Z680 46)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2747 u125 125),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u92 Z1375 92),Z3318,(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 Z1439 92),Z3327,(R (R u1 Z18 1) u2 2)⟩,⟨(R u1 Z417 1),(R (R Z1795 u97 97) u103 103),Z3903,(R u1 Z417 1)⟩,⟨(R Z722 u110 110),(R (R u109 Z2324 109) u110 110),Z4026,(R Z722 u110 110)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2753,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1496 u95 95) u125 125),Z3519,(R u65 Z125 65)⟩,⟨Z512,Z1905,Z3929,Z512⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4054,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1180 u95 95),(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),Z1530,Z3663,(R u1 Z213 1)⟩,⟨Z546,(R u109 Z2091 109),Z3955,Z546⟩,⟨(R (R Z965 u81 81) u84 84),(R Z2641 u123 123),Z4097,(R (R Z965 u81 81) u84 84)⟩,⟨Z1236,Z2978,Z1236,Z1236⟩⟩,⟨⟨(R u39 Z309 39),(R u34 (R u1 Z1668 1) 34),Z3800,(R u39 Z309 39)⟩,⟨Z632,(R (R Z2217 u108 108) u123 123),(R Z3980 u79 79),Z632⟩,⟨(R u86 Z1052 86),Z2700,Z4157,(R u86 Z1052 86)⟩,⟨(R u18 Z1293 18),(R u46 Z3194 46),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1447,Z3428,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z424 1),(R u98 Z1828 98),Z3913,(R u1 Z424 1)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R u109 Z2328 109) u125 125),Z4032,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1135,(R Z2778 u22 22),Z1135,Z1135⟩⟩,⟨⟨(R u65 Z129 65),Z1501,Z3547,(R u65 Z129 65)⟩,⟨Z519,(R u98 Z1932 98),Z3937,Z519⟩,⟨Z922,(R u34 (R u18 Z2557 18) 34),Z4062,Z922⟩,⟨(R u56 Z1189 56),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z237 65),(R u86 Z1541 86),Z3703,(R u65 Z237 65)⟩,⟨Z558,Z2106,Z3960,Z558⟩,⟨(R u18 Z974 18),(R Z2646 u123 123),Z4119,(R u18 Z974 18)⟩,⟨Z1248,Z2994,Z1248,Z1248⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1736 98),Z3842,(R u39 Z316 39)⟩,⟨Z652,(R Z2222 u123 123),Z3987,Z652⟩,⟨(R u86 Z1059 86),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4165,(R u86 Z1059 86)⟩,⟨Z1355,(R (R Z3225 u125 125) u128 128),Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1464,Z3493,(R u1 Z99 1)⟩,⟨(R u65 Z443 65),Z1852,Z3918,(R u65 Z443 65)⟩,⟨Z815,(R u46 (R (R Z2354 u42 42) u45 45) 46),Z4039,Z815⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u86 Z2799 86),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z165 u2 2),Z1507,Z3632,(R Z165 u2 2)⟩,⟨Z528,(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3941,Z528⟩,⟨Z938,Z2597,Z4068,Z938⟩,⟨(R u56 Z1201 56),Z2948,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z3745,(R u86 Z276 86)⟩,⟨(R u92 Z603 92),(R u98 Z2163 98),(R Z3965 u79 79),(R u92 Z603 92)⟩,⟨Z1037,(R u56 Z2654 56),Z4141,Z1037⟩,⟨Z1273,(R (R Z3016 u90 90) u114 114),Z1273,Z1273⟩⟩,⟨⟨Z329,(R u39 Z1752 39),Z3866,Z329⟩,⟨(R u109 Z664 109),(R u48 (R u44 Z2240 44) 48),Z4011,(R u109 Z664 109)⟩,⟨Z1069,Z2729,Z1069,Z1069⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R u127 Z3260 127),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1473 u31 31) u61 61) u157 157),Z3500,(R u1 Z103 1)⟩,⟨(R u65 Z450 65),(R u109 Z1886 109),Z3923,(R u65 Z450 65)⟩,⟨(R (R Z826 u79 79) u112 112),Z2511,Z4047,(R (R Z826 u79 79) u112 112)⟩,⟨Z1171,(R u56 Z2872 56),Z1171,Z1171⟩⟩,⟨⟨(R u1 Z206 1),Z1516,Z3641,(R u1 Z206 1)⟩,⟨Z532,Z2064,Z3946,Z532⟩,⟨Z961,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4076,Z961⟩,⟨(R u86 Z1211 86),Z2965,(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨Z302,(R u92 Z1649 92),Z3773,Z302⟩,⟨Z621,(R u44 Z2179 44),(R Z3975 u79 79),Z621⟩,⟨(R Z1044 u22 22),Z2671,Z4151,(R Z1044 u22 22)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u40 40) u136 136),Z1780,(R Z3897 u79 79),(R (R (R Z377 u16 16) u40 40) u136 136)⟩,⟨(R u46 Z681 46),(R u109 Z2313 109),Z4018,(R u46 Z681 46)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2748 u125 125),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3319,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 (R (R Z1441 u84 84) u90 90) 92),Z3328,(R u65 Z24 65)⟩,⟨(R u1 Z420 1),Z1799,Z3907,(R u1 Z420 1)⟩,⟨(R Z723 u110 110),(R (R (R u109 Z2325 109) u110 110) u125 125),Z4028,(R Z723 u110 110)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u56 Z2755 56),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1497 u95 95) u125 125),Z3524,(R u65 Z126 65)⟩,⟨Z513,(R u46 (R u34 Z1910 34) 46),Z3932,Z513⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4057,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1181 u95 95),Z2912,(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u86 Z1534 86),Z3665,(R u65 Z231 65)⟩,⟨Z547,(R u109 Z2096 109),Z3956,Z547⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2642 u123 123),Z4099,(R (R Z966 u81 81) u84 84)⟩,⟨Z1239,(R Z2990 u42 42),Z1239,Z1239⟩⟩,⟨⟨(R u39 Z310 39),(R u34 (R u1 Z1669 1) 34),Z3810,(R u39 Z310 39)⟩,⟨(R Z643 u45 45),(R (R Z2219 u108 108) u123 123),Z3981,(R Z643 u45 45)⟩,⟨(R u86 Z1053 86),Z2706,Z4159,(R u86 Z1053 86)⟩,⟨(R u18 Z1297 18),(R u46 Z3197 46),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z88,Z1452,Z3445,Z88⟩,⟨(R u1 Z426 1),(R u98 Z1837 98),Z3915,(R u1 Z426 1)⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R u48 (R u46 Z2343 46) 48),Z4033,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1141,Z2787,Z1141,Z1141⟩⟩,⟨⟨(R u65 Z130 65),Z1503,Z3561,(R u65 Z130 65)⟩,⟨Z522,(R u98 Z1937 98),Z3938,Z522⟩,⟨Z926,(R u34 (R u18 Z2560 18) 34),Z4063,Z926⟩,⟨(R u56 Z1191 56),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z238 65),Z1542,Z3704,(R u65 Z238 65)⟩,⟨(R Z559 u79 79),(R u109 Z2109 109),(R Z3961 u79 79),(R Z559 u79 79)⟩,⟨(R u18 Z982 18),Z2647,Z4121,(R u18 Z982 18)⟩,⟨Z1251,Z2997,Z1251,Z1251⟩⟩,⟨⟨Z317,(R u98 Z1739 98),Z3848,Z317⟩,⟨(R u109 Z653 109),(R u48 (R u44 Z2228 44) 48),Z3995,(R u109 Z653 109)⟩,⟨Z1063,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4166,Z1063⟩,⟨(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R (R Z3226 u110 110) u125 125) u128 128),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z3495,(R u1 Z100 1)⟩,⟨(R u65 Z446 65),(R u39 Z1855 39),(R Z3919 u79 79),(R u65 Z446 65)⟩,⟨Z817,(R u127 (R u109 Z2420 109) 127),Z4042,Z817⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u127 Z2843 127),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1510,Z3633,(R (R Z191 u66 66) u84 84)⟩,⟨Z529,(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z3943,Z529⟩,⟨Z940,Z2598,Z4071,Z940⟩,⟨(R u56 Z1202 56),(R (R Z2959 u123 123) u125 125),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),Z3749,(R u86 Z281 86)⟩,⟨Z618,Z2170,(R Z3966 u79 79),Z618⟩,⟨Z1038,Z2655,Z4143,Z1038⟩,⟨Z1274,(R (R Z3017 u90 90) u114 114),Z1274,Z1274⟩⟩,⟨⟨Z332,(R u39 Z1763 39),Z3868,Z332⟩,⟨(R Z665 u79 79),(R u48 (R u44 Z2241 44) 48),Z4013,(R Z665 u79 79)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2736,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u92 Z1369 92),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1478,Z3505,(R u1 Z104 1)⟩,⟨(R u65 Z452 65),(R u109 Z1887 109),Z3924,(R u65 Z452 65)⟩,⟨(R (R Z827 u79 79) u112 112),Z2512,Z4048,(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1176 u95 95),(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1525 u22 22),Z3644,(R u1 Z207 1)⟩,⟨Z534,Z2080,Z3947,Z534⟩,⟨Z962,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4077,Z962⟩,⟨Z1216,Z2966,Z1216,Z1216⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1656 u95 95) u128 128),Z3774,(R u39 Z304 39)⟩,⟨Z624,Z2185,(R Z3976 u79 79),Z624⟩,⟨(R Z1046 u22 22),Z2681,Z4153,(R Z1046 u22 22)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u92 Z3112 92),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z400,Z1782,Z3898,Z400⟩,⟨(R u46 Z691 46),(R u109 Z2317 109),Z4019,(R u46 Z691 46)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z2750 u125 125),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R u92 Z1426 92),Z3321,(R u92 Z1426 92),(R u92 Z1426 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R (R Z1444 u84 84) u90 90) 92),Z3352,(R u65 Z25 65)⟩,⟨(R u1 Z421 1),(R u44 (R u34 Z1801 34) 44),Z3910,(R u1 Z421 1)⟩,⟨Z735,(R (R (R u109 Z2326 109) u110 110) u125 125),Z4029,Z735⟩,⟨Z1129,(R u56 Z2756 56),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1499 u95 95) u125 125),Z3525,(R u65 Z127 65)⟩,⟨Z517,(R u46 (R u34 Z1922 34) 46),Z3934,Z517⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4059,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1182,Z2932,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z232 65),(R u86 Z1535 86),Z3670,(R u65 Z232 65)⟩,⟨Z548,(R u109 Z2102 109),Z3958,Z548⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2644 u123 123),Z4116,(R (R Z967 u81 81) u84 84)⟩,⟨Z1242,(R Z2991 u42 42),Z1242,Z1242⟩⟩,⟨⟨Z314,(R u34 Z1719 34),Z3813,Z314⟩,⟨Z650,(R (R Z2220 u108 108) u123 123),Z3983,Z650⟩,⟨(R u86 Z1057 86),Z2707,Z4160,(R u86 Z1057 86)⟩,⟨(R u18 Z1306 18),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1453,Z3488,(R u1 Z90 1)⟩,⟨(R u65 Z437 65),(R u98 Z1838 98),Z3916,(R u65 Z437 65)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u48 (R u46 Z2344 46) 48),Z4034,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u86 Z2788 86),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z139,Z1504,Z3602,Z139⟩,⟨Z524,(R u98 Z1938 98),Z3939,Z524⟩,⟨Z934,(R u34 (R u18 Z2561 18) 34),Z4064,Z934⟩,⟨(R u56 Z1192 56),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u65 Z239 65),(R u86 Z1546 86),Z3706,(R u65 Z239 65)⟩,⟨Z565,(R Z2114 u97 97),(R Z3963 u79 79),Z565⟩,⟨(R u18 Z983 18),(R u56 Z2652 56),Z4122,(R u18 Z983 18)⟩,⟨Z1254,Z3003,Z1254,Z1254⟩⟩,⟨⟨(R u39 Z318 39),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3849,(R u39 Z318 39)⟩,⟨(R u109 Z654 109),(R u48 (R u44 Z2229 44) 48),Z4005,(R u109 Z654 109)⟩,⟨Z1064,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4167,Z1064⟩,⟨(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R Z3227 u110 110) u125 125) u128 128),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z3496,(R u1 Z101 1)⟩,⟨(R u65 Z447 65),(R u39 Z1868 39),Z3920,(R u65 Z447 65)⟩,⟨Z820,Z2488,Z4044,Z820⟩,⟨Z1159,(R u127 Z2847 127),Z1159,Z1159⟩⟩,⟨⟨Z194,Z1512,Z3635,Z194⟩,⟨Z530,(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z3944,Z530⟩,⟨Z941,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4073,Z941⟩,⟨(R Z1203 u22 22),(R (R Z2960 u123 123) u125 125),(R Z1203 u22 22),(R Z1203 u22 22)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3756,(R u86 Z287 86)⟩,⟨Z619,(R u44 Z2172 44),(R Z3970 u79 79),Z619⟩,⟨Z1039,Z2656,Z4147,Z1039⟩,⟨Z1277,Z3071,Z1277,Z1277⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z1765 39),Z3895,(R (R Z348 u79 79) u103 103)⟩,⟨Z671,(R u48 (R u44 Z2242 44) 48),Z4015,Z671⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2745,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u92 Z1370 92),Z3317,(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1479,Z3506,(R u65 Z116 65)⟩,⟨Z486,(R u109 Z1898 109),Z3925,Z486⟩,⟨(R u18 (R u1 Z833 1) 18),Z2513,Z4049,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1177 u95 95),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u86 Z1528 86),Z3649,(R u1 Z211 1)⟩,⟨Z541,(R (R Z2086 u42 42) u45 45),Z3950,Z541⟩,⟨Z963,Z2636,Z4078,Z963⟩,⟨(R u86 Z1222 86),Z2969,(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨(R u39 Z307 39),(R u34 (R u1 Z1663 1) 34),Z3794,(R u39 Z307 39)⟩,⟨Z626,(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3978 u79 79),Z626⟩,⟨(R Z1048 u22 22),(R (R (R Z2696 u84 84) u114 114) u120 120),Z4155,(R Z1048 u22 22)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z402,Z1792,Z3901,Z402⟩,⟨Z718,(R u109 Z2320 109),Z4020,Z718⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z2751 u125 125),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u92 Z1427 92),Z3323,(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
