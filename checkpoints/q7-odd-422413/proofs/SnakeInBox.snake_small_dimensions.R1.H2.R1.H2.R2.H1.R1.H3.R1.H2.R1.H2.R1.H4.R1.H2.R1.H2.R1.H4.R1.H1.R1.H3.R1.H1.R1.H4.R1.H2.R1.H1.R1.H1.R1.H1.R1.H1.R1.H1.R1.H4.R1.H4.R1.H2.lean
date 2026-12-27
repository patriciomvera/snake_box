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
private def s2569732 : Store4 := (node (node (node (node (node (lf 90119) (lf 12953460881) (lf 120960373571738) (lf 3227973)) (node (lf 2080497675) (lf 35738222026805) (lf 1925227) (lf 3252619)) (node (lf 1261056275853262856) (lf 14564335817) (lf 68727329415221) (lf 286750)) (node (lf 88859811120682653817520134) (lf 6241820755) (lf 3178765) (lf 16241279043))) (node (node (lf 13355786375) (lf 102816619585683) (lf 1135028616360984732) (lf 3359063)) (node (lf 7674638256168252850316) (lf 12953559197) (lf 1062978719843958954) (lf 3473791)) (node (lf 10537361547) (lf 6241787981) (lf 1693423836756607064) (lf 12885426211)) (node (lf 10994736874783047434250) (lf 1540279456911474758) (lf 3490079) (lf 136354877866086))) (node (node (lf 5033271307) (lf 170427993604118) (lf 16242262243) (lf 3514795)) (node (lf 12013756563) (lf 696397) (lf 1958119) (lf 133050571571216)) (node (lf 8117288054694580748428) (lf 5436432399) (lf 139104127525053) (lf 136351119769646)) (node (lf 1941681) (lf 66526426882121) (lf 3440943) (lf 1941681))) (node (node (lf 1207006482650996746) (lf 33539064487963) (lf 127008828350631) (lf 3391851)) (node (lf 30238650327047) (lf 118210990497927) (lf 1666395641519816754) (lf 136349643374616)) (node (lf 319523) (lf 1728595) (lf 3162371) (lf 126456320278586)) (node (lf 1071953480082866318) (lf 1117012018962530456) (lf 3522871) (lf 1071953480082866318)))) (node (node (node (lf 1204363) (lf 1466419) (lf 6241820701) (lf 3211591)) (node (lf 3154370575) (lf 68723570860085) (lf 1630362445917274154) (lf 3506553)) (node (lf 7969714099905612644488) (lf 1663051) (lf 112434676557187076642734132) (lf 12885426206)) (node (lf 100067236438150) (lf 7852499029) (lf 3522833) (lf 126458199326806))) (node (node (lf 11208417415) (lf 102266796662930) (lf 1585337443753328720) (lf 3490135)) (node (lf 1543675923) (lf 1581121) (lf 1639370194860933196) (lf 85771570872336)) (node (lf 837755303000948874) (lf 6241755149) (lf 16712114393) (lf 16241279011)) (node (lf 15772016811) (lf 119311441748167) (lf 3227941) (lf 138554169589866))) (node (node (lf 2885902347) (lf 12282290327) (lf 958565) (lf 3309923)) (node (lf 86321931657363) (lf 1745097) (lf 16040911023) (lf 10200793112)) (node (lf 17044242358287) (lf 183623811153934) (lf 139104060407996) (lf 12214362166)) (node (lf 1433647) (lf 8120901705) (lf 3178801) (lf 1433647))) (node (node (lf 10537246859) (lf 1414163272303001626) (lf 1071984270166769830) (lf 3178861)) (node (lf 84023517546404981246148614) (lf 1646665) (lf 134706483716275) (lf 95667980976156)) (node (lf 827445) (lf 12470386349580669698066) (lf 3260675) (lf 138550948364346)) (node (lf 35737416622121) (lf 14967087307) (lf 3522875) (lf 35737416622121)))) (node (node (node (lf 1543577607) (lf 63225475784723) (lf 12839492372788570325020) (lf 3440975)) (node (lf 1187857) (lf 68723839311901) (lf 131407546245291) (lf 3375485)) (node (lf 32437673631771) (lf 15772262603) (lf 139104933028053) (lf 15435874334)) (node (lf 7046766631) (lf 16443416787) (lf 3522841) (lf 138552827412566))) (node (node (lf 22541666230281) (lf 4094074931) (lf 1859683) (lf 3244381)) (node (lf 5570224147) (lf 175930450911280) (lf 1941739) (lf 100065222246416)) (node (lf 51131384569869) (lf 13758980237) (lf 68727329366077) (lf 102266258800686)) (node (lf 129205167055019) (lf 999917878962077846) (lf 3162407) (lf 129205167055019))) (node (node (lf 13624254603) (lf 16711606425) (lf 1612345848116297798) (lf 3457383)) (node (lf 17044108140563) (lf 5839069255) (lf 130857723298000) (lf 102264782405656)) (node (lf 1288046537603203086) (lf 663629) (lf 1958111) (lf 128655075131446)) (node (lf 25841409253391) (lf 136903762043093) (lf 3277107) (lf 25841409253391))) (node (node (lf 13758603405) (lf 103916399648923) (lf 66527500754985) (lf 3285391)) (node (lf 118207768879239) (lf 5973352521) (lf 134156727894194) (lf 10469531676)) (node (lf 56628003282983) (lf 16309199059) (lf 3350935) (lf 126456722931776)) (node (lf 1369121227842846736) (lf 14832722075) (lf 3408193) (lf 1369121227842846736)))) (node (node (node (lf 4764852231) (lf 63225878437907) (lf 14832738461) (lf 3162451)) (node (lf 114910844559501) (lf 139101174472891) (lf 131407411962059) (lf 3359103)) (node (lf 32437673615371) (lf 1679437) (lf 2039929) (lf 16912449566)) (node (lf 32438747488267) (lf 16443482325) (lf 3359007) (lf 16643981413))) (node (node (lf 109961364447366) (lf 1499191) (lf 106994141370980030466244642) (lf 3375457)) (node (lf 12013707411) (lf 581699) (lf 2072813) (lf 117657408552976)) (node (lf 121506840682651) (lf 15906611405) (lf 14020102025498824769596) (lf 11677769774)) (node (lf 1400973) (lf 66526426882133) (lf 3162411) (lf 1400973))) (node (node (lf 11476885643) (lf 16644489368) (lf 128108608643271) (lf 3211625)) (node (lf 47832447000599) (lf 5839052807) (lf 129757943038128) (lf 10201374744)) (node (lf 106113677861009) (lf 5436416017) (lf 8658067521) (lf 105565599039546)) (node (lf 1360112928808026126) (lf 136903762043033) (lf 3408183) (lf 1360112928808026126))) (node (node (lf 25840603766799) (lf 103366643761306) (lf 15638257865) (lf 3424627)) (node (lf 819738705199775878) (lf 14027399367) (lf 68727597867123) (lf 128653330300956)) (node (lf 56628003266567) (lf 16309182611) (lf 3547567) (lf 138551351017536)) (node (lf 1450159) (lf 122060556353738) (lf 3522881) (lf 1450159))))) (node (node (node (node (lf 9518817198302440800262) (lf 1581233) (lf 122059885199514) (lf 3260741)) (node (lf 3154239499) (lf 35738222026781) (lf 58830516477995) (lf 3375481)) (node (lf 10268893333) (lf 15638077641) (lf 68727597867061) (lf 11677319198)) (node (lf 100617059360903) (lf 7852433491) (lf 3326221) (lf 16643981379))) (node (node (lf 10134610055) (lf 133603213631667) (lf 1827031) (lf 3408215)) (node (lf 7674638256168252850312) (lf 16980123837) (lf 1071985919098699946) (lf 3506559)) (node (lf 12550643867) (lf 7315529805) (lf 1693423836756508760) (lf 14362001443)) (node (lf 10994736881380117200906) (lf 1540279456911474710) (lf 3522847) (lf 138553901154406))) (node (node (lf 1812062219) (lf 1396146124410372118) (lf 827491) (lf 3539297)) (node (lf 14161240211) (lf 827477) (lf 1958063) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 5436399631) (lf 139104597410012) (lf 138550143057966)) (node (lf 1941693) (lf 66526426882073) (lf 3457327) (lf 1941693))) (node (node (lf 1207006483456303114) (lf 33539064422427) (lf 1071984270166999238) (lf 3441003)) (node (lf 47830836371463) (lf 127008023044231) (lf 1666395641519685682) (lf 138548666662936)) (node (lf 352291) (lf 63227757764691) (lf 3187075) (lf 128655343566906)) (node (lf 1071953480082833550) (lf 1117012018962432152) (lf 3359035) (lf 1071953480082833550)))) (node (node (node (lf 9799024774) (lf 32439284441139) (lf 8389369933) (lf 3244363)) (node (lf 96216999387275) (lf 68723570860061) (lf 13355929156955920744490) (lf 3539321)) (node (lf 1269787) (lf 7181279307) (lf 139104933028083) (lf 548894)) (node (lf 126455515504774) (lf 7852433429) (lf 3162391) (lf 128657222615126))) (node (node (lf 13355901063) (lf 133053390700723) (lf 193522637176920) (lf 3539287)) (node (lf 1812111379) (lf 1441222253865304112) (lf 1639378441399468108) (lf 9663922192)) (node (lf 1286173) (lf 14027432139) (lf 136905574121688) (lf 16643981347)) (node (lf 12550758539) (lf 999917878962176198) (lf 3260709) (lf 136355683172466))) (node (node (lf 5033385995) (lf 100617260679318) (lf 1892455) (lf 3342691)) (node (lf 117108525703317) (lf 1745101) (lf 16040960233) (lf 10200834072)) (node (lf 157232243359766) (lf 183623811121166) (lf 1139544861982818492) (lf 117659958689846)) (node (lf 26941189349415) (lf 5973286937) (lf 3211569) (lf 26941189349415))) (node (node (lf 13758472331) (lf 1414163272302936090) (lf 1071983720075411622) (lf 3244397)) (node (lf 100615582834835) (lf 5436416071) (lf 134706483585203) (lf 100066027552796)) (node (lf 1315106070263562274) (lf 12470512450370236071954) (lf 3285391) (lf 12885450816)) (node (lf 26941189333009) (lf 14967087259) (lf 3277117) (lf 26941189333009)))) (node (node (node (lf 2617319431) (lf 32439284424723) (lf 16980353237) (lf 3457359)) (node (lf 10035389073414974177288) (lf 11658900734477227950108) (lf 130307900334283) (lf 3391869)) (node (lf 32437539397651) (lf 13758980235) (lf 136355885498580) (lf 15704342558)) (node (lf 3288670217) (lf 14295916693) (lf 3244315) (lf 15435874405))) (node (node (lf 9740205152083657170950) (lf 7852171315) (lf 63229100089443) (lf 3293533)) (node (lf 3422773267) (lf 12953559201) (lf 139104127639757) (lf 102264245534736)) (node (lf 10478164998020038606868) (lf 14832771277) (lf 68727329235005) (lf 105564793733166)) (node (lf 129205167022219) (lf 999917328870719638) (lf 3211559) (lf 129205167022219))) (node (node (lf 10403045515) (lf 16711688345) (lf 1612345848116297766) (lf 3506535)) (node (lf 17044108140551) (lf 6912811079) (lf 130857723297968) (lf 105563317338136)) (node (lf 88521223381137) (lf 663625) (lf 1949918) (lf 133053121708086)) (node (lf 1360113478899417126) (lf 119311441764505) (lf 3309875) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 103916399583387) (lf 13282128667113555558440) (lf 3482023)) (node (lf 118209782161559) (lf 7047094345) (lf 134156727763122) (lf 117658213859356)) (node (lf 56628540153895) (lf 16309215443) (lf 3449251) (lf 128655746220096)) (node (lf 1369129474381381648) (lf 14967005387) (lf 3440961) (lf 1369129474381381648)))) (node (node (node (lf 2617434119) (lf 92484965266054652776169490) (lf 16980353181) (lf 3277139)) (node (lf 6493974569610265067656) (lf 12685107357) (lf 1071986469458690250) (lf 3383707)) (node (lf 10404224881745549475850) (lf 5436448843) (lf 66528306077785) (lf 11677319203)) (node (lf 58827831894059) (lf 1761367) (lf 3408159) (lf 16912449637))) (node (node (lf 1138699) (lf 30239992635415) (lf 133606435250403) (lf 3408225)) (node (lf 10403111059) (lf 614467) (lf 1941709) (lf 9664503824)) (node (lf 121508719763613) (lf 14832738445) (lf 14020102025498287898684) (lf 126455514972206)) (node (lf 1941675) (lf 5973401673) (lf 3309867) (lf 1941675))) (node (node (lf 13624369291) (lf 16644571288) (lf 128108608643239) (lf 3309929)) (node (lf 30238650327059) (lf 6912794631) (lf 1990771) (lf 126454038577176)) (node (lf 88521156264080) (lf 14027432081) (lf 1056889) (lf 12482797626)) (node (lf 97318524510351) (lf 136903762026649) (lf 3424567) (lf 97318524510351))) (node (node (lf 2080514063) (lf 846779546229620890) (lf 136904835915977) (lf 3539315)) (node (lf 963853893275631750) (lf 14564270279) (lf 66528306159701) (lf 133051376877596)) (node (lf 56628540137479) (lf 1089988771796639890) (lf 3383707) (lf 14362001475)) (node (lf 106114751783057) (lf 999920077649821850) (lf 3547567) (lf 106114751783057))))) (node (node (node (node (lf 1138823) (lf 1450129) (lf 1810525) (lf 3293509)) (node (lf 25840603750407) (lf 68723839311931) (lf 1630362445917470794) (lf 3424633)) (node (lf 10805780629) (lf 14027399305) (lf 66528305913909) (lf 12214255646)) (node (lf 127005875364007) (lf 6241853525) (lf 3457297) (lf 16912449603))) (node (node (lf 11208351879) (lf 133602945163411) (lf 6241853521) (lf 3424599)) (node (lf 7674638256168252833928) (lf 139101174472861) (lf 1941613) (lf 3539327)) (node (lf 12550627475) (lf 5436448781) (lf 136905641238745) (lf 15435874339)) (node (lf 12550791339) (lf 1540279456911376406) (lf 3178789) (lf 133056611369066))) (node (node (lf 2885804043) (lf 12282388647) (lf 860261) (lf 3162467)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 16040943847) (lf 138548129792016)) (node (lf 8117414157133615939724) (lf 5033746447) (lf 139104597409980) (lf 102266795671606)) (node (lf 1941645) (lf 8120901717) (lf 3506479) (lf 1941645))) (node (node (lf 86321394720907) (lf 32439015923739) (lf 1071984270166999206) (lf 3457387)) (node (lf 47832447049751) (lf 117661167575174) (lf 1666395090623021106) (lf 10469228572)) (node (lf 417827) (lf 63227623530515) (lf 3195139) (lf 133053390143546)) (node (lf 1071952929991475342) (lf 1117012018828214424) (lf 3391803) (lf 1071952929991475342)))) (node (node (node (lf 1105927) (lf 63225610018867) (lf 6241755165) (lf 3342667)) (node (lf 96216999387271) (lf 35738221977629) (lf 1630361895557480490) (lf 3187075)) (node (lf 17044376608787) (lf 7181262859) (lf 136905641320661) (lf 14362001438)) (node (lf 126456052375686) (lf 14564368595) (lf 3211543) (lf 133055269191766))) (node (node (lf 13356032135) (lf 133053122240658) (lf 193522637176912) (lf 3211609)) (node (lf 1812127763) (lf 175930450911292) (lf 16980484331) (lf 9663963152)) (node (lf 51129237069837) (lf 14832738507) (lf 2072701) (lf 16912449571)) (node (lf 15772115115) (lf 8191327264458147414166) (lf 3309861) (lf 138554706460786))) (node (node (lf 5033517067) (lf 12953510041) (lf 57731273482311) (lf 3359079)) (node (lf 116558434312338) (lf 14228750536) (lf 16040730801) (lf 95667712540696)) (node (lf 157232243359758) (lf 183623408467982) (lf 1139544861982818492) (lf 12214640694)) (node (lf 26941189349391) (lf 8120901657) (lf 3244337) (lf 26941189349391))) (node (node (lf 10537279629) (lf 1414162721943142426) (lf 1908841) (lf 3309933)) (node (lf 118207768879251) (lf 5973286983) (lf 133605898215603) (lf 102265050841116)) (node (lf 1368103) (lf 14430150867) (lf 3293443) (lf 117660629778496)) (node (lf 35737416622097) (lf 14832787659) (lf 3350935) (lf 35737416622097)))) (node (node (node (lf 1543626759) (lf 63225878470707) (lf 14832803997) (lf 3490127)) (node (lf 10035389090457605750796) (lf 12953559227) (lf 130307900334251) (lf 3416479)) (node (lf 32437539397643) (lf 15772246155) (lf 138554908754132) (lf 16241279006)) (node (lf 7046832169) (lf 14832836821) (lf 3391773) (lf 15704342629))) (node (node (lf 84122371432583) (lf 4094074901) (lf 106993846205060452603936802) (lf 3342685)) (node (lf 5570256915) (lf 12953460897) (lf 16980484331) (lf 105562780467216)) (node (lf 10478164998020038606860) (lf 15906513101) (lf 14020102025498824900700) (lf 11677491246)) (node (lf 1450155) (lf 1777753) (lf 3309863) (lf 1450155))) (node (node (lf 11476787339) (lf 12886392984) (lf 1612345848116068390) (lf 3539303)) (node (lf 30238650343447) (lf 56630687899719) (lf 130857723101360) (lf 10201096216)) (node (lf 106113677893785) (lf 663569) (lf 8658067577) (lf 136351656640566)) (node (lf 1360113478899417102) (lf 136903762043081) (lf 3326259) (lf 1360113478899417102))) (node (node (lf 1140973579) (lf 103366643826858) (lf 13282196222757233557544) (lf 3359091)) (node (lf 118209782145171) (lf 7047159881) (lf 133605831098546) (lf 10469810204)) (node (lf 30239724199943) (lf 14430134419) (lf 3482023) (lf 133053792796736)) (node (lf 12953460911) (lf 14967005339) (lf 3473729) (lf 12953460911)))) (node (node (node (lf 4764917767) (lf 92487031301390908245950482) (lf 139103053717661) (lf 3293523)) (node (lf 7674566190327676371080) (lf 16980091067) (lf 1071986469458690218) (lf 3408255)) (node (lf 10537361555) (lf 6241755211) (lf 13872528070710125199448) (lf 12214255651)) (node (lf 58827026554891) (lf 48934106587159) (lf 3440927) (lf 128658296356966))) (node (node (lf 1006739467) (lf 170427993702438) (lf 15705358563) (lf 3440993)) (node (lf 12013723795) (lf 680003) (lf 16980484301) (lf 126453501706256)) (node (lf 121508719730837) (lf 8707854109071898132620) (lf 139104664527069) (lf 128654538260526)) (node (lf 1548465) (lf 8120901719) (lf 3359023) (lf 1548465))) (node (node (lf 13624500363) (lf 1531963) (lf 131407143526599) (lf 3342697)) (node (lf 47830836371475) (lf 98531217821732469624815622) (lf 64329148424243) (lf 128653061865496)) (node (lf 105563922071704) (lf 14027399313) (lf 8658034753) (lf 117660227125306)) (node (lf 792729753094504590) (lf 136903761928345) (lf 3473719) (lf 792729753094504590))) (node (node (lf 3154255887) (lf 102816283967642) (lf 16712016073) (lf 3309941)) (node (lf 1253401) (lf 15638012103) (lf 66528306159669) (lf 136349911810076)) (node (lf 88858040197222780681601030) (lf 1744981) (lf 3211529) (lf 15435874371)) (node (lf 12953460911) (lf 122060556353690) (lf 3178821) (lf 12953460911))))) (node (node (node (node (lf 1204359) (lf 12953460881) (lf 8389369941) (lf 3342661)) (node (lf 2080497671) (lf 33539064504349) (lf 1630362445917470762) (lf 3449251)) (node (lf 10268876937) (lf 15638143177) (lf 112434676543674628493180980) (lf 12482723870)) (node (lf 127005338427527) (lf 7852466261) (lf 3490065) (lf 14362124374))) (node (node (lf 13355835527) (lf 133603213598867) (lf 8657772625) (lf 3473751)) (node (lf 1204243) (lf 16980091037) (lf 68726792478797) (lf 83572547584016)) (node (lf 12550627467) (lf 7315628109) (lf 16712114409) (lf 15704342563)) (node (lf 11745452171) (lf 1540278906820018198) (lf 3195173) (lf 136355146301546))) (node (node (lf 5033287691) (lf 12282388631) (lf 893029) (lf 3260771)) (node (lf 46732801187861) (lf 1679561) (lf 16040943791) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 183623811153990) (lf 139104597278908) (lf 105565330604086)) (node (lf 1062952877965000844) (lf 5973385241) (lf 3522863) (lf 1062952877965000844))) (node (node (lf 9731940491) (lf 1414163272303001642) (lf 1044962122311188646) (lf 3539307)) (node (lf 84023517438318590189256710) (lf 126457260597382) (lf 134706483716307) (lf 10469269532)) (node (lf 811043) (lf 63227757748243) (lf 3227907) (lf 136351925076026)) (node (lf 1450033) (lf 14967087315) (lf 3506491) (lf 1450033)))) (node (node (node (lf 1006706695) (lf 63225878454323) (lf 8389369885) (lf 3359055)) (node (lf 79174434898054) (lf 68723839311925) (lf 131407546245323) (lf 3219847)) (node (lf 17044376608779) (lf 12175328511995280900106) (lf 139104664576213) (lf 827422)) (node (lf 3288670247) (lf 14832804051) (lf 3293463) (lf 136353804124246))) (node (node (lf 22541129293831) (lf 133053390676114) (lf 193522637144144) (lf 3178845)) (node (lf 3422740499) (lf 1441222253865304112) (lf 15906726093) (lf 95667175669776)) (node (lf 51131384569883) (lf 15906480331) (lf 68727329366109) (lf 100067235512366)) (node (lf 102816082649227) (lf 999917878962176150) (lf 3326245) (lf 138555109113976))) (node (node (lf 11476770955) (lf 16711688375) (lf 57731273482279) (lf 3424615)) (node (lf 1237015) (lf 1630279) (lf 15906709713) (lf 100065759117336)) (node (lf 157232243326990) (lf 1712209) (lf 3129472) (lf 126456051843126)) (node (lf 26941189316623) (lf 103972048106303450790821912) (lf 3162419) (lf 26941189316623))) (node (node (lf 112710479126669) (lf 103916399648939) (lf 66527500755017) (lf 3342701)) (node (lf 100615582834823) (lf 7047028807) (lf 134156727894226) (lf 105563585773596)) (node (lf 30239724216359) (lf 133605092925651) (lf 3326211) (lf 12885729344)) (node (lf 35737416572945) (lf 14832787611) (lf 3375425) (lf 35737416572945)))) (node (node (node (lf 2617368583) (lf 63225610002451) (lf 16980353229) (lf 3539279)) (node (lf 10035389090457605750792) (lf 106115557187741) (lf 130307900137643) (lf 3539325)) (node (lf 32437673615379) (lf 128656552321162) (lf 138555110105300) (lf 16643981342)) (node (lf 1400875) (lf 16443449557) (lf 3490077) (lf 16241279077))) (node (node (lf 110511187435657) (lf 7852236853) (lf 106994141352965631956762658) (lf 3318163)) (node (lf 5570453523) (lf 106115489988768) (lf 16980484301) (lf 9664225296)) (node (lf 10478164998020038557708) (lf 14027432077) (lf 14020102025498824900668) (lf 117659421818926)) (node (lf 1548459) (lf 5973401685) (lf 3326247) (lf 1548459))) (node (node (lf 13624270987) (lf 16644571318) (lf 1612345298024710182) (lf 3178857)) (node (lf 47830836387863) (lf 6912925767) (lf 130857454665904) (lf 117657945423896)) (node (lf 106113677893777) (lf 5436448785) (lf 1056893) (lf 138550679928886)) (node (lf 1360113478899384334) (lf 119311441666201) (lf 3359031) (lf 1360113478899384334))) (node (node (lf 1140973575) (lf 103366643826842) (lf 16712016103) (lf 3391859)) (node (lf 118209782145159) (lf 5973286921) (lf 2007157) (lf 126454307012636)) (node (lf 56628540203047) (lf 133605092909203) (lf 3514795) (lf 136352327729216)) (node (lf 11879702673) (lf 14966939803) (lf 3506497) (lf 11879702673)))) (node (node (node (lf 11208302727) (lf 92487031319405306755432466) (lf 139103053652125) (lf 3342675)) (node (lf 7674638247921714299016) (lf 139100906021021) (lf 1071986469458493610) (lf 3441023)) (node (lf 102814874558603) (lf 7315497035) (lf 1693423836756607080) (lf 12482723875)) (node (lf 58827831861259) (lf 48934106488855) (lf 3473695) (lf 133056342933606))) (node (node (lf 1812045835) (lf 170427993702422) (lf 16242229475) (lf 3490145)) (node (lf 14161207443) (lf 811075) (lf 1958123) (lf 128652524994576)) (node (lf 6936696433977169445004) (lf 5436432455) (lf 139104664395965) (lf 133052584837166)) (node (lf 1450125) (lf 5973401625) (lf 3408175) (lf 1450125))) (node (node (lf 7453250302387237781643) (lf 33539064487979) (lf 131407143526567) (lf 3359083)) (node (lf 47832446984211) (lf 127008023060679) (lf 1666395641519816786) (lf 133051108442136)) (node (lf 105563922071696) (lf 114912656949392) (lf 1056833) (lf 12483076154)) (node (lf 1071953480082866342) (lf 1117012018962530504) (lf 3506487) (lf 1071953480082866342))) (node (node (lf 25840603750411) (lf 1548349) (lf 136355080093896) (lf 3342709)) (node (lf 1261056275853262868) (lf 13490512009) (lf 68727329415253) (lf 138548935098396)) (node (lf 88859811084653856798556166) (lf 5973385299) (lf 3293449) (lf 15704342595)) (node (lf 11879702673) (lf 122060556288154) (lf 3195205) (lf 11879702673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb323d8c3730755 0x1a6c32647b38602 0x1ede34d85988f6b 0x1a1c2e047b98bde) (w 0x1ef61e686da8f77 0x17e23dfc69b0bdd 0x1f0615885f98af2 0x17da3dec7bd0f41)) (q (w 0x1f0e2d082b10aee 0x1a123e2c10b04ed 0x1f262f987c78d0e 0xf923e5c2b10a3e) (w 0x10ec23147cd8602 0xf5e1eb82cc8f9f 0x18f23e8c69b0b79 0x10bc3e9c6850d0e))) (q (q (w 0x1edc31c47d58a42 0x153a3ecc14f0faf 0x1a0a3edc57b0d32 0x1a6c31c47dd8d36) (w 0x1f8634d86988fbf 0x10bc3f1c54f0c72 0x178e34d85e28fcb 0x115c328c5750ca1)) (q (w 0x1f863f086828fcf 0x16f23f4c6830a3d 0x1f742eb47eb8f7e 0x1fb619587b28fbb) (w 0x168a3f7c7d30a41 0x19042c347f18af2 0x1fce0cb82788b0f 0x16f40a681d50216)))) (q (q (q (w 0x9d22ccc57b0b32 0x1a8c2a747f58446 0x153c2bc86a48fef 0x19cc2cf45a38b46) (w 0x5b412547f98b86 0x3c41d847fb88ae 0x1ffe0cd81d48ffb 0xac2400c3bd0fc9)) (q (w 0x89c00548038bde 0x173e34685ce900b 0x14da155c2850555 0x201e2aa85030512) (w 0x202617c83010761 0x1f12405c7f90299 0x167c156814d04fe 0x170c2bd85750bde))) (q (q (w 0x3540a7457b8b7a 0x99c2f185ee8b7b 0x12b426847c5855a 0x203e256849a901b) (w 0x204615787b9029d 0x18ee34986950c75 0x18fa409c47d0a55 0x20562fb863f8c82)) (q (w 0x19cc3094817885a 0x206e2af87089033 0x185240ec55f0da5 0x207e2e286158c82) (w 0x10b22b9c5730bb5 0x1a542f848218fae 0x48400548238d26 0x1792413c11d104b))))) (q (q (q (q (w 0x20a62cd85e58d2a 0x181a415c55f0eb1 0x20b62d782c50ae2 0xada417c69f0a9d) (w 0x20c615185490382 0xaba1ebc3d307ad 0x15d42e14815902a 0x175e34d85d68aeb)) (q (w 0x15dc2ef48338bde 0x189241ac5a10482 0x20de2ce86258d0e 0x1a6c3104839874a) (w 0x20ee2b9859c8c43 0x153c2e186730d41 0x171a41ec1d70b87 0x7d415b45c78af2))) (q (q (w 0x614125483f8546 0x210e20b82cc9083 0x1d52422c3bd0e2d 0x18e2423c74b077a) (w 0x1a5434948498c42 0x15de2bb85a09097 0x1742426c2950e89 0x15ae2d5821f0ad6)) (q (w 0x16ba427c5fd0589 0x9e22b8c16b0ae2 0xa6413b45af824e 0x214e1ba83ae90a3) (w 0x127242ac50b09e1 0x1a6c30748578876 0xd2c42cc6390c1f 0x217623b87a290b7)))) (q (q (q (w 0x167a42fc50b0a55 0x11dc3c448619032 0x21962ad871690c7 0x219e2af855b0eed) (w 0x176a434c55b0ea9 0x80c15b45db8f76 0x53a435c2a30f77 0x1a1c308486d9072)) (q (w 0x61426484688c23 0x21c60c281e490df 0x21ce14282830dfd 0x153c15787bf0d31) (w 0x1bec14187648f7f 0x21de3e1814e90eb 0x1c5443cc4330e25 0x21f62ad87a090f7))) (q (q (w 0x21fe0eb87f9029d 0x1354269830308fd 0x1c4408886f69103 0x190435148838ec2) (w 0x53a2d0c5a10d47 0xc1c26b48858b46 0xef43a048878602 0x70c24f48898e6e)) (q (w 0x1a6c32f488b836e 0xa2c0cd826a8cbf 0x223e0f682b0911b 0x26a33cc6870cf1) (w 0x19d2027c04f00aa 0x129426946758d36 0x208e41182ac9123 0x148a449c20904e9)))))) (q (q (q (q (q (w 0x6940f048958d06 0x22662f782ac912f 0x15822edc5db03b1 0xc2d2889b8d1a) (w 0x227e0ce889d82d6 0x1482450c46d0a3d 0xf3429048a389f6 0x229e27c8716914b)) (q (w 0x76233bc6950ced 0x229c38c48a98336 0x7543f582ae914f 0x158c2b080028fd7) (w 0x158e27c84e28ac3 0x1f7612087dd0a45 0xab2455c6950b7d 0x66c3a048ad84fe))) (q (q (w 0x15e42f448af8ece 0x17a60bb84568af3 0x128a458c40f0a69 0xd7a459c05900b6) (w 0x22d626984d50606 0x150a45bc4ad0939 0x9fc2a348b989ee 0x150a45ec4f71177)) (q (w 0x104c42148bf895a 0x144a461c3f91183 0x20cc11f48c5872e 0xf5c07683ac9067) (w 0x186434685a4918f 0x129445c48c982d6 0xfbc13c48b989be 0x101427b85469197)))) (q (q (q (w 0x233e09283fc919b 0x782332c6730cc9 0x9a2468c1b7037a 0x1a5433048d3842a) (w 0xdea46bc5d911ab 0x10cc24648d98722 0x2376252854891b7 0x134246fc57904cd)) (q (w 0x22ac33048e188f2 0x22ae0bb823c8cc3 0x17f430cc68d0c31 0x239627b852091c7) (w 0x151a473c46d08a1 0xdcc20148e98532 0x23b6343864e91d7 0xeca477c28b0ddd))) (q (q (w 0xb32478c029005a 0x11fc26848f3872a 0x23de197831691eb 0x92a47cc05b062d) (w 0x145429548fb8412 0x1dc4219877291fb 0x22e645c848491ff 0x240623684f70a55)) (q (w 0x92a481c4f70a3d 0x226c2fe49058316 0x10f22fec2c50006 0x227244dc4c9098e) (w 0x145a483c20b0426 0xa8409f49098a7e 0x88c125490b80d2 0x243e111827c921b))))) (q (q (q (q (w 0x5aa488c29504f1 0x79c26c482d905a 0x24561cb85429227 0x245e2ab855f0ef1) (w 0xeba40ac8150855 0xf5c3fe491986e6 0x24761cc84ee9237 0xeba48fc37107fa)) (q (w 0x1ac2490c3b305f6 0x5aa491c72f00f2 0x131442b456b8ad6 0x100c19683fc90af) (w 0x249e06b814a924b 0x532494c22309e9 0x24ae14282691052 0x1f862a787e10a41))) (q (q (w 0x1f8c215492d89f2 0xc0c17c8468925f 0x24ce21d84ee9263 0x23e61fe88f907f1) (w 0x24d611f883b029d 0xab249bc1c30a85 0x144a49cc5590522 0x994272493b89d6)) (q (w 0x13dc28e493d891a 0xbfc01c493f88da 0x11dc26b49418042 0x10ba4a2c5511287) (w 0x135a424c3a51092 0x148c0f3894788da 0x70426849498562 0x1f5c217494b89ae)))) (q (q (q (w 0x1ec1aa814d129b 0x2546088814a929f 0x16862a785a10299 0x12cc24d49538112) (w 0x255642c83468967 0x20ec11f4957885e 0x25364a6814a92b3 0x20e607288390295)) (q (w 0x10ba4adc1b3121d 0x1014497495d86a6 0x153c351862892bf 0x153a4b0c3a50d47) (w 0x103c49749638d3a 0x1a4c34a869c92cb 0x1a7629a86938a9e 0x1f82303c6070589))) (q (q (w 0x3944b0496789ee 0x25ae21884a292d3 0x18a24b6c4cf0a55 0x15e4352496f8c82) (w 0x25ce2a7826d12e3 0x52a4bac2e70755 0x17e449c49778fae 0x17ec2f049798c86)) (q (w 0x153c11f86a50bc3 0xeac01583ae92f7 0x25b6286896c92fb 0x25d24bfc5570e85) (w 0x23b4228497592fa 0x1a7e2a7846d0d3e 0x52a4c0c2510d99 0x24dc2a3498381ca))))))) (q (q (q (q (q (q (w 0x26064c0872e926f 0xb92300c6010589 0x118c4c2c465005a 0x262623b852a930f) (w 0x10b24c5c50b0a85 0x153c34c869b0c72 0x1a6e460898a8d33 0xb124c6c43108a1)) (q (w 0x145c27746058c0a 0x115c0c88474931f 0x3b4366499188a2 0x264e1da83cd075e) (w 0x262c2a2832d1115 0x10b24cac4bf0a16 0x1ec42cc34910b2 0x1a86350854e932f))) (q (q (w 0x5324ccc69f09a1 0x184e30986730b3e 0x42c4cdc07b0696 0xccc1ad84010d5e) (w 0xb5c2ab8999069e 0x154c21187370e06 0x126c21889950e86 0xb124cac4bf0622)) (q (w 0x12fc2a948e391c6 0x1ec42d842e9333 0xef42ad82d70d5e 0x1cdc381834f06b6) (w 0x1d044cc842311ea 0x12c416684bf132a 0x49c20149958e76 0x267e1e88974933b)))) (q (q (q (w 0x153a4d0c0d70e05 0xa8c399497192e2 0x155c3a185450abe 0x194c47349a38a1a) (w 0x18a41a7864109a2 0x1b3406b83a51092 0x8fa314c3b507b6 0x1a7c29548e781ca)) (q (w 0x1cdc38182d70c52 0x26642a889a30846 0x12c428684ef0862 0x23d2314c9950e76) (w 0x12641fc469f897e 0x269620985429347 0x9a24bcc9790855 0x184432749a792e2))) (q (q (w 0x193e1cb89748c23 0x114421787df0c99 0x81439d84d308da 0x126c18489568c9b) (w 0x10c432647df8aa2 0x23d41a7835f0fbe 0x22242a8873b05ae 0x1d042ad89990e6e)) (q (w 0x18a425889950596 0x9da314c9990846 0x11b4269464d852e 0x11b428e47df83ce) (w 0x23d63a089871112 0x10ba4cac0bd0015 0x26a631e84d5069e 0x23d43428687036a))))) (q (q (q (q (w 0x14342a984231112 0x10ec42b84ef09ee 0x1a1631484c50962 0x126c34283110599) (w 0x12c4314843b098a 0x1a1e23b84d08d0b 0x155c3a0850b0e85 0x10ec27786850ab6)) (q (w 0x1ec0a646298c52 0x23ae21188ea8d0b 0x68247ac3991211 0x111423941a182c6) (w 0x141e224850688e7 0xb72484c55f085d 0xaec18742dd8572 0x68e0b181a2861f))) (q (q (w 0x142223ac44508e9 0x59410f45098892 0x8760b2821c843f 0x5f210dc1650435) (w 0x111c255417d82c2 0x12a622384a88957 0xda21b5c2bd06d5 0x5840c04369857a)) (q (w 0x5fe0b0817e8303 0x10d221bc167086d 0x59c21c443582ce 0x2136126884c8873) (w 0x227a452c55b1149 0x157c40a489f82c6 0x200e2ae8802902b 0xa2b6c56d0005)))) (q (q (q (w 0x1594001456f8ade 0x159e2b380028acb 0x5aa001c5690005 0x169c0b545698b4a) (w 0x169e2d4816a8b4b 0x5aa2d4c5ab02d5 0x17fc162416b8b5a 0xb1630182c48b57)) (q (w 0x16522a7c6a50a9d 0x19cc2c245958d2a 0x165e32085968b0b 0x16422c4c5fb0b11) (w 0x1a3432245918bf6 0x162e346858a8b5b 0x16e22d8c68d0b61 0x1a3c2b245b98d1a))) (q (q (w 0x169634785a48acb 0x159a2d5c68f0b55 0x1a042d345678d02 0x17ee34086008b4f) (w 0xa2ffc6710c8d 0x19c42d440038ce2 0xb1633882c48b53 0x163a2bfc6370afd)) (q (w 0x18dc30e458f8c6e 0x180e31b86328c03 0x18122b6c6370ad9 0x17b42c146058c6e) (w 0x16de2f685b68b07 0x15ba2eac5ed0ba9 0xafc21b456f8bda 0x10d615f8434886f)))))) (q (q (q (q (q (w 0x10da21cc2bf0871 0x110c21a44378886 0x10e62218438886b 0xaaa2f6c3911275) (w 0x91c11442ab8ab2 0x18ce3ed87e88c3b 0x20b231bc2830559 0x9da320c46f08e2)) (q (w 0x191e13e8645836e 0x1f6c2f746718186 0x1a062b685d28ce7 0x1a362ce87c70a45) (w 0x13d2347c38f1239 0xd3234ac4f10722 0x13042a946a58c26 0x24760e185468fd3))) (q (q (w 0x53c07180dd0add 0x26ae28689889277 0xac24d6c2a1056d 0x1f2429149af8ce6) (w 0x13440f3846d0562 0x15bc30f49b189aa 0x26d623b894a9367 0x13424dbc2990a91)) (q (w 0xd841fe49b98982 0xe8c4dec10b1377 0x88c322890e937f 0x1fdc2bb814a8c8b) (w 0x270e33982ac9383 0xa5c0a28099056d 0x27160a587028133 0xec24e3c1bb0945)))) (q (q (q (w 0x9400549c9819e 0x2736302865a9397 0x137a4e7c56f0cb9 0x181433649d18cee) (w 0x196423949d38952 0x2ec00549d58b4a 0x27661d7897d13af 0xff405d805b0015)) (q (w 0x276e1d7897d07f2 0x17bc4a449dd86da 0x16743db89df8f8e 0x231c078800a93c3) (w 0x80c14a82b6918f 0x279608583fe93c7 0x150a4f3c9831301 0x11dc4c349e98a22))) (q (q (w 0x27b625884d293d7 0xada124c249075d 0x9c1d949ef83ce 0x27ce289854293e3) (w 0x17f216ec01905b9 0x107c16649f5810e 0x15c4337441d883a 0x24561ca891493ef)) (q (w 0x182416e49f993e6 0x10942d58349068e 0x12a429a42dd8792 0x12a633584a88c13) (w 0x13044fdc47908c5 0x3cc0c449fd85be 0x280610382b693ff 0x1342501c43b13f9))))) (q (q (q (q (w 0x134a502c2fd05f2 0x1cca503c4d50606 0x28260f382070562 0x1f3a3fec2e30ff9) (w 0x81c26b47cf898a 0x14d425b87429417 0x12941be8383059a 0xe9400a834c941b)) (q (w 0x10ec24d4a0f85b2 0xdbc2774a11898a 0x2041a64a138a1e 0xd44303856f061a) (w 0x1c0c071842f06a6 0x1cd439c84ad0e7a 0x11bc2914a158e36 0x1f1c39a8739058a))) (q (q (w 0x26864d086cc942f 0x285c30d892d06d5 0x185450a87430816 0x2c41c087f70c7e) (w 0x20bc31283a1074a 0xc741a34a1585ae 0x12fc47c4a198642 0x8141af4a1b8aa2)) (q (w 0x286c50ec4d109a6 0x11b44f982c90596 0x1d042a184f70a3a 0x11c00a856e943f) (w 0x1d0a510c34b068e 0xdac26d8a1f125a 0x285450c8a170c36 0xe941b083810162)))) (q (q (q (w 0x18943e386150742 0x1d0416b882f0fee 0x28564448737080a 0x282426b846d0a45) (w 0x17e439d86af0982 0xd3c41787c70a9e 0xe94058836a942f 0xd5450b4a238742)) (q (w 0x285650a88890e82 0x2c41b58a210c3d 0x10ba50bc3a1074a 0x1fdc31f8889142a) (w 0x12c4242873c942b 0x186421b8a23067e 0xd4c302884f0c92 0x289625287350e72))) (q (q (w 0x287c2a1839113e5 0x289e4718a22943f 0x28a616683710c51 0x134a515ca090d5d) (w 0x18c42084a2d837a 0x2dc1b446318bf6 0x2762517c4e109be 0xff418a831107ae)) (q (w 0x126a518c42307f2 0x2772519c4af0622 0x12b445f89f3072e 0xdd44124a358846) (w 0x209621183f907fe 0xd2c1a38047061d 0xf5c198809c946f 0x34401086cd02a6)))))))) (q (q (q (q (q (q (q (w 0x204067856f0766 0x181c0a6814b00e6 0x1cd439c834f06a6 0x1ba4203840b0e36) (w 0x1abc217800d081e 0x1c0c00589d9129e 0xff4085805b023a 0x108c202837307f2)) (q (w 0x1cfa4ecc40f0dd2 0x28543a089d9125a 0x1fdc31f854f0fe2 0xd040a687029473) (w 0xc241ff810b085e 0x27f439d8433090a 0x110447c836d059a 0x129425684b70e7a))) (q (q (w 0x28542118405143e 0x20bc3e3854f0fe2 0x1fdc31f896311aa 0x287e26d8a390e86) (w 0x1362406c4bf1019 0x23e425b8a099412 0x1014291846d101a 0xd3c1aa86af0e86)) (q (w 0x1cfc1b984230e82 0x18fc51c8a1f085e 0x20bc3fb85f90f8e 0x209250fca150a9e) (w 0x1cec16e83090ffa 0x108c1cd87350e72 0xed41e686cd078a 0xdd400542dd880a)))) (q (q (q (w 0x108c518891b0ffb 0x2092518c3150622 0xb3c1d88a3101e2 0xb74219873d146e) (w 0x17ec30584250846 0xf241e287350e72 0x10141da83cd0d9a 0x28bc20786e90816)) (q (w 0x20bc3fb86790c2a 0x102c27c884f0c32 0xf241cd87350e72 0x27f416642dd878a) (w 0x28d44f98441096e 0x271606789c49463 0x1cec518c9dd1461 0xb743a183b50846))) (q (q (w 0x285426d8741143e 0x6dc24e4a39880a 0x28ee25f84ad0a92 0x112c21f8743080a) (w 0x114416783b0947b 0x137c085851b138a 0x23e4184836107fe 0x27cc25284b7090a)) (q (w 0xed4211874113ba 0x28fe39e843309b6 0x2906193831d0909 0x23b42a787f1147d) (w 0x258c46a882f0cf2 0xb743a18a39147a 0x287c50a840509b6 0xdcc4ed42dd8e82))))) (q (q (q (q (w 0xb7439f49db8846 0x285450f83b513b6 0x285649782dd880a 0x1fa250fc5710cb9) (w 0x4842104a398846 0x18ec2154a3d91d6 0xc1c1d54a3f8a72 0x290e31482df0f9e)) (q (w 0x158420a810d0dd1 0xff44928087059a 0x1c0c085834d0076 0x25f44e282cf0016) (w 0x1cd44c983af0756 0x271621183b50e36 0x1822522c4230aa5 0x10b2304c6050cda))) (q (q (w 0x1ce4240860906a2 0x13e41e283c90e6a 0x129c4718a2e8c13 0x14d4304873d0866) (w 0x1fdc33c884b0c7e 0x28e439d882f12c6 0x1cd439c873f09f2 0x18261e283bd0792)) (q (w 0xc5416382c91479 0x2712471c3730c52 0x33c216814f0682 0xed43818423075e) (w 0x1ce429a84a7109e 0x1fc41e283c90e6a 0x18544b1884b0a9e 0xeac16f87f70c7e)))) (q (q (q (w 0x25ea4e2c3b50846 0x28f627b84f30412 0x10f4523c68f131d 0x238c39e8a3d138a) (w 0x33c079800b0e5e 0x276c4c983af12fa 0xb74296860906e6 0x1b344448423076a)) (q (w 0xb763a08a15079a 0x246c1d889ff08d1 0x230420b82df08f2 0x182625f8423146a) (w 0xeb248dc1b70a91 0x246c4608a05118e 0xfb44f943ad8846 0xc4418a83ad06da))) (q (q (w 0x182421f849b093a 0x28c21d6c4bf095a 0x182621189fd1182 0x138451780b71365) (w 0xec28d817b09be 0x2c397845108ae 0xeac4be80f3059e 0x1c6c39a8993075e)) (q (w 0x108c1e283bd076a 0x2272463c3cd0d9a 0x2c10b81730076 0xec407980f10e5e) (w 0x114422982cf05b6 0x137c272851b09fa 0x1ce4463836106ea 0x108c1da871b0e6a)))))) (q (q (q (q (q (w 0x1cec21983cd0d9a 0x20bc47686790c12 0x1cfc1d6873d0882 0xf343668889076a) (w 0xb743a18741142a 0x17e451584d88077 0x22142a7853d00f6 0xb7c406843d09de)) (q (w 0x33c17c82fd0e06 0x276c1d783ab1182 0xb743a1803b06e6 0x28544448423076a) (w 0xb7609088ea8077 0x154a1d6c0810add 0xc542004609898a 0xbf42324889824e))) (q (q (w 0xa6413c48c788d6 0x264e09182769237 0x17f240ac2831029 0x28141d549c58102) (w 0xc04183880c93ff 0x12fc25689ff142b 0x3c4076800a93ff 0xffc061837a9457)) (q (w 0x28d614287be9463 0x19c251ec3610741 0x6b42514671818a 0x292e0d682789493) (w 0x11e44a54a4d852a 0xd842714a4f8982 0xc241ff4a518412 0x30c18b83fe94a7)))) (q (q (q (w 0x295647c837b0012 0xab252bc4791019 0x224245ec7e1117a 0x10541664a5983ce) (w 0x271c24d4a5b8832 0x14be2978484938f 0x150a52ec02d0311 0xc2445c4a5f896e)) (q (w 0x22e61fe83ff06c2 0x29762328a5d08c5 0x26d2530c22f0495 0x14f450449b58982) (w 0xed4357847d0a56 0x10b4497834f06aa 0x1fdc31f803b080a 0xe9a504c54f0bf2))) (q (q (w 0xb32531c36701ba 0xd444e24a6588fa 0xd1c1a6836306a6 0xb5c5078a630742) (w 0xf541e882cc938b 0x299e1da842e941f 0xb2416584b11439 0x29a6262847711fa)) (q (w 0x29ae20383b70851 0x1cbc52682150e61 0x29a401d4a6d849e 0x118c17d898694d3) (w 0x29c63e0873294df 0xd7c21782070c86 0x13440f3834f0602 0xed4188849309a6))))) (q (q (q (q (w 0xf741ed82cc94e7 0x35c072898094eb 0x1004085894c9303 0x2424536873294ef) (w 0x189433b863d09ca 0xd841fa83a30c46 0x108c39b898114ee 0x29c2311c3b50e7e)) (q (w 0x1abc2a781e7040e 0x188c1a78355128a 0x11dc537843114e6 0x29a421184c50076) (w 0x27d2311c7030c12 0x27141a683b70102 0xd441a982d714c6 0x24ec306830e9303))) (q (q (w 0x26041a0814d0096 0x1c6c39a873906a2 0xd0621187370902 0x182c51b840b0859) (w 0xd2c04080870ace 0x120438d87350682 0x108c39b82d714c6 0x15dc31f89990683)) (q (w 0x1a843fb86251032 0x1cfc311873b105e 0x24ba311c7430e06 0xe6447e49c5876a) (w 0x1eca4fac4771312 0x13423d9c3950666 0x11dc4fa87b30962 0x23f24fac4bf0076)))) (q (q (q (w 0xd0251bc2c908fa 0x189440c85770c7e 0x1cec41786a10fee 0x1d0c311899913ea) (w 0x15221a0c7030e7e 0x13142568477145a 0x27d651883f88c47 0x28ea311c6230075)) (q (w 0x188e1a08623087e 0x79c15882030e65 0x28244604a31940e 0xd061a086231413) (w 0x29741b684230491 0x28dc47e898708ca 0xab2124c4c108ee 0x4741fe4623850a))) (q (q (w 0x2094189800b06ea 0x92401d48258846 0x103c41286e88493 0x118c1718743125e) (w 0xec260844108ee 0x130423b8a6f141e 0x110412483b50076 0x9d412f8730904b)) (q (w 0x6ec24385370386 0x138450e8209094a 0xb2c1c884f71436 0x1cf439f88fd0a56) (w 0x158250dca370e86 0x22144e080b30102 0x13fc51dc84f143b 0x33c26f84e50632))))))) (q (q (q (q (q (q (w 0x27741d88361059a 0xb4c39b84230756 0x114416782d705b6 0x1ce451b8a1b08da) (w 0x1d0c01d871b0e6a 0x23b43ed86910866 0x258c46a882f0cf2 0x1cf439f88250e76)) (q (w 0xcfc2978a2e93bb 0x1864297c99105ae 0x101c302884f0cb6 0x10bc497835306a2) (w 0x23b43ed86390866 0x258c46a882f0cf2 0x209439d89dd076a 0x146439a87390e86))) (q (q (w 0x1cf4381873f0076 0x28c44c348258682 0x11dc3f484b90846 0x26041a349dd8982) (w 0x260616b896f0c2a 0x1004085892713cd 0x137c1b089810612 0x1144236852b09ee)) (q (w 0x1c6c39a873905ae 0x240422849278aee 0xec41b082cf09be 0x42c4e080cf075e) (w 0x249c39b84231172 0x19e447687f70076 0x10cc4b188d5105e 0x17bc01d89dd0e76)))) (q (q (q (w 0x1cf422088250fb6 0x240639f87030682 0xfe425b87ed09a1 0xea42118a0f07a2) (w 0x130423b846314de 0x249e152854887a3 0x16d21e8c3d10075 0x64400d817d0ada)) (q (w 0x298c4b483a5061a 0xb5c4c0845108ae 0x10cc38d87350e72 0xe04303417d92de) (w 0x20426f83530ade 0x10bc49780d301a2 0x150c4e0814d09ee 0x18e438d87350e72))) (q (q (w 0x19e43fb85770fb6 0x1b3408584b7105e 0x283c1ec88b90632 0x23540be87370846) (w 0x20bc4b188ed0cf2 0xf4439d84330fee 0xec4128901076a 0x1cf422087030e7e)) (q (w 0x110412441918682 0x181432d89908493 0x5f418583bb076e 0x1cd439c82d71302) (w 0x28720bec4330e36 0xb3c16d83b1019e 0xc641a98451109e 0xb3421684ff08da))))) (q (q (q (q (w 0xe3c26f84e511fa 0x108c51b897506c2 0x23b433c817d0e6e 0x1f6c3fb882f0c72) (w 0x1ce4124873b0866 0xec28c871b0e6a 0x1d0c202873d0e7e 0x6445048405138a)) (q (w 0x12ca0bec7030682 0xa742a441918622 0x3041164249896a 0xf4613a834184f2) (w 0x12ce164830311f9 0x13fe417867909bd 0xd3c4a248258866 0x12d415385489203))) (q (q (w 0x29bc1d486289303 0x1f3c21d84c505f6 0x27761a784d48753 0x13544f3c2050d5d) (w 0x14e2504c34f06aa 0x6b413a48239046 0xa143988a1b8446 0x93c399882304fe)) (q (w 0x28c61bc84f4943b 0x12ec534c20509b1 0x29c61808a4e94db 0x29ce19c832f07f1) (w 0x283a53bc4171315 0x29e61b9842314e6 0xeac17e847712e9 0x29f619982cc94f7)))) (q (q (q (w 0x10ba53fc2df136a 0x2a0612886cd077e 0x24ba541c22304ed 0x1fdc31c857713b2) (w 0x27660be83b50fb6 0x114421884bf0935 0xb5c1d086270ca2 0xd841888a110e76)) (q (w 0x126e31484b11452 0x10f416b8a3d09dd 0x1fdc4b784770e76 0x11b418385250936) (w 0x1cdc0be83b50076 0xf744d0449b93b2 0xe841d283610c52 0x1cec16b86a3076a))) (q (q (w 0x1cdc0be803b0752 0xe821d4c49b13b2 0x1214203833f141a 0xd4426884a5144a) (w 0x29bc2188a67069e 0x136c39d84c114e2 0x1cf43a18737076a 0x1cf65358a168d47)) (q (w 0xd444978407144d 0x1a8c16b873d06a6 0x1a4430a896f11aa 0x1f6c3fb89630c72) (w 0x276439b849b0752 0x1c6c39a87390e86 0xea61da817d09b6 0x126e5078a7914ed)))))) (q (q (q (q (q (w 0x1a8e202891d1315 0x5f41d4850b138a 0x25ec39743a98076 0x279c26c473d848e) (w 0x29ea48ec34f06aa 0x28ea4d0c42306e6 0xd4438183c702f6 0x10b4366823f0482)) (q (w 0xba439d872f0856 0x18a45218a1d1456 0x1c6c39a873911c6 0x276c41785730e86) (w 0xdcc21183af019e 0xea44d0852b09ee 0xec0be87db0c72 0x13d4104873c8c53))) (q (q (w 0x14343148a7f087a 0xebc06789a10a56 0x276c1b984230756 0x18a60be83a90076) (w 0x28a416b898d1465 0x11dc23e84bf0e76 0x5f401d873d88da 0x18a439b882f11da)) (q (w 0x263614782ac91c7 0x1cbc0b989a18ae2 0x1b3412982510e66 0xedc1df83190c0e) (w 0xdc41d082cd0776 0x1cd439c84ef06c2 0x5f43a1803b0e36 0x115429389c585ae)))) (q (q (q (w 0x11f439d843d05ae 0xec23688e308ee 0x1fdc4b787db0bde 0x18a439b882f11da) (w 0x129448e842c8c53 0x18a429584f70a6a 0xec3ed86390d22 0x1c0a314c7430752)) (q (w 0xcf41ad86af00f6 0x1c41a3834b0612 0x12ec3a1840f0dd2 0x11544e2850d059a) (w 0x1cf421e846d05ae 0x11dc39d882f11da 0x18a420289db0e6e 0x17bc3fb861512de))) (q (q (w 0x11f40be83a90fb6 0x109451346af8076 0x1cec16b86af06a6 0x136c39a873908ee) (w 0x102c20387f712de 0x10144ed87370e86 0xea40be803b0c52 0x1ba614785708d5f)) (q (w 0x8f412080df043d 0xa141478571031e 0x94c39982b1055a 0xefc30386cd0baa) (w 0x2a04397842f0776 0x136c38d87350e72 0x15cc3ed86390bde 0x10144ed8737105e))))) (q (q (q (q (w 0x18a43a184070816 0x37e0be803b0752 0xb5c39d8a251371 0x1094162861b1446) (w 0x1abc06f834f06a6 0x101c20589db0e6e 0x18a44b788d5080a 0x1cd439c87f712c6)) (q (w 0x5f41d4874309b6 0x18a6036809a81bf 0x2822357c4b90a89 0x262a366c4ad097e) (w 0x230438dc2cd096e 0x10f4277873986e2 0x11f43f1842d0d9a 0x37c285852b08ee))) (q (q (w 0x1a8c01d817d0752 0xec0be80df0a16 0x37e056856c8077 0x5f60f885a50b95) (w 0x13520f8c5110599 0x29721d4c4b1040a 0x27a416645cb84a2 0x43c49d46a39182)) (q (w 0x83427046cd829a 0x17b42a5473b8a02 0x1cf627c85388a97 0x114a3e9c7d30855) (w 0x532471c47102e6 0x3940a7491d8216 0x271616784509373 0xeba4ecc32d11e5)))) (q (q (q (w 0x13ba4edc37701ea 0x49420149e78a1a 0x245416649e986f2 0x190a504c4ad142a) (w 0x70c15b4a0d8f82 0x86a508c20309aa 0x11dc2e54a178ba2 0xef421745cb8aa2)) (q (w 0x28960cf848c943b 0x289e16584b713e5 0x902514c5e10479 0xce42a24a2b81b2) (w 0xc1c29282cd0546 0x12dc0f84a3b872a 0x11f415185490a8e 0x12e410184d483e3))) (q (q (w 0x15141cc82cc947b 0x133c0f882a30666 0x80c2694a438606 0xa8c293854494cf) (w 0x1ecc29544cb8996 0x35449a4a6b8a86 0x29de2bc826a94e3 0x29e610184b909b1)) (q (w 0x28ec53c41f183e2 0x1d042af873303e2 0x7c62ab87430ab6 0x12b4166838d11f1) (w 0x14a42a14a3b896e 0x7c418087b31476 0x156c2ab87410e86 0x3141bd41f18076))))))))) (q (q (q (q (q (q (q (q (w 0x28f42658a789477 0x1ccc3a087430997 0xec2af855b0aae 0x25fe4bf803a947b) (w 0x29ee25c82a30a91 0x14fc53fc15b056d 0x290c12982030a56 0x29ec460835d0836)) (q (w 0x25fc0f8855f0e66 0x1d020f8c03b147a 0xec0f88a3d8ab6 0x150c29284d083e3) (w 0x12e45334a7b896e 0x1cca265c4cb1486 0xec4bf84cb0abe 0xec51e81f10aa2))) (q (q (w 0x7c60d782788077 0x9f2265c40f12f1 0x10ec25149798362 0x28f6145853a92ff) (w 0x24ba521c19703c1 0x4642b74a67879a 0x7a42b44a81822e 0x2a1e19184aa950b)) (q (w 0x5aa544c2810559 0x48c13c4a8b83d2 0xe5c1c684ee951b 0x2a4604681e2951f) (w 0x782549c43b151d 0x11642684a9583f2 0x78c0da81e4952f 0x21b606b886c9533)))) (q (q (q (w 0xf861f082c907c5 0x1fda1f1c22704ed 0x20145184a9b8abe 0x30413a4a9d8016) (w 0x6f426a4a9f84f2 0x2a8e46083fc9543 0x1382552c16d08d5 0x7e44404aa7842a)) (q (w 0x2aae2e381d49553 0x29f2556c32b06bd 0x29f620183ff071e 0xb9a557c22909e9) (w 0x2ac61d983af05f6 0xdcc27a4ab386ea 0x2ade1b98aae956b 0x134a55cc31707f5))) (q (q (w 0x6242354abb8376 0x2af614182ae8313 0x298255fc2df0599 0x5c444e4ac18316) (w 0x10cc26f4ac382f2 0x2b1e2e381d2958b 0x2272564c2150479 0xec2565c2bf0886)) (q (w 0x271a566c30705fa 0x14fc28a49c7897e 0x2b040128a60959f 0x94013846a95a3) (w 0x2b56292854295a7 0x9da56bc67709c9 0xe3c1ff4ad9853a 0x251a56dc99d06f6))))) (q (q (q (q (w 0xa241334947869e 0x5b447d4add8416 0x2b7e23e84d091f7 0x15141f6826f0941) (w 0x150446543ed8a86 0x128c2a883fe8943 0x123c1f985529197 0x151c13888ca95c3)) (q (w 0xf9c2a344a18942 0x1284248826f0aa6 0x31411483ed15c2 0x9be28584f109de) (w 0xfb624e832f0945 0x124603e80890d55 0x2212250c2d70695 0x22438648cb8112))) (q (q (w 0x2b8e207842a95c3 0x12fc1f98a490451 0x13c427780c51332 0x12fc258849c87e7) (w 0x2b9607289349493 0x1b92573c37309dd 0x6b45244ae99272 0x237e46f854e95d7)) (q (w 0x2243844aed850a 0x1b040fd877495df 0x77c02989ca95e3 0x9e454f89cb83c2) (w 0x272a579c1a5153f 0xe642894af5824a 0x2bde2a485138a8a 0x2be60c180ef0495)))) (q (q (q (w 0x2bee27886950a2d 0x148257ec4c303bd 0x231c17247d38fa6 0x2c0621d846a95ff) (w 0x2c0e3b882d70ed9 0xa7425a85130491 0x144e3da84528493 0x24da3dac29d07a1)) (q (w 0x2aa22f6c5ed07de 0x2c1625c8aa98986 0x2c1e0d288d104f1 0x2c2637e83cd0d8d) (w 0x221a566cacd08fd 0x183c1a44b0b8982 0x2c3e25684d2961b 0x15c4588c64b086d))) (q (q (w 0x2c561bb8ab09627 0x2c5e2018925062d 0x2c6636284f90d81 0x10f258dc05504f1) (w 0x151258ec4bf0982 0x10cc3a74b1f8a16 0xebc4be80f89643 0x2b4c0c381e29647)) (q (w 0x2c9e4608548964b 0x2922594c1b70376 0x4841ff4b2b8352 0x4c0194b2d862a) (w 0x15fc0b542f785ee 0xd7a04bc09705ee 0x264217bc2c90596 0x157c4d7457f85ae)))))) (q (q (q (q (q (w 0x6ec0e081de965f 0xdc0844b318aa2 0x2a3614f8a8c8213 0x134a470c4c111c1) (w 0x150a599c4770982 0x94c53f4b359182 0x1a642af88650e12 0x1c242af869894ff)) (q (w 0x101420d8a7f0406 0xd741a784b90a92 0x7b40cd87ea94ff 0x157c38187130922) (w 0x281c38484c3097e 0xa740de82a30e0e 0x1aac25c8a7f04fe 0x106c0ad4a7f86ba))) (q (q (w 0x2ce62af89c2966f 0xa8c3848b3b84fe 0x29fe25c8a7f164e 0x11fa59ec05b0251) (w 0x11fe26a84d90982 0xefc59fc55f125d 0x2d0e1a787e49683 0x23025a2c8c10a8d)) (q (w 0xd741664b4786ba 0x2d2e0f387c09693 0x11425a6c12307f9 0x66c24346118c22) (w 0xc1c17d87ce969f 0x2d4e18a800a96a3 0x15225aac81f03ad 0x29fc26a4b57880a)))) (q (q (q (w 0x155c2ad87ae96b3 0x1074153854c96b7 0x10cc3f386a08a9b 0xef41df86e08fcf) (w 0x2d7e1e686d696bb 0x8ba5b0c3cd0d91 0x1e3a117c4eb018a 0x25d2275cb5d16be)) (q (w 0x1b725aec3ab05fa 0xefc36f4b63877e 0x2d9e02a81de96cb 0x1c325b4c4c70aa5) (w 0x3cc3864b6b877a 0x2d9e5b381e296db 0xff25b7c4c90aa5 0x20643504b71880a))) (q (q (w 0x2dd6044814c96e7 0x1ec2567c399159d 0x12fc51947b18846 0x1a1e26086869467) (w 0x26925afc3bd16bd 0xd6c53649a58a1e 0x1cf62aa873c94db 0x2632587c4bf161d)) (q (w 0x59c5654b778aaa 0x2de62af82ac9597 0x208a496c5551259 0x15644c648238ab2) (w 0x2b0e0b08ac2931b 0x26c2320c4450c81 0x15744f049b18aba 0x25262ae894893c3))))) (q (q (q (q (w 0x28d204cc1570131 0x15645764a358ab2 0x2dee14187be95db 0xb5c1aa807d0695) (w 0x27c601189f096fb 0x1cc638389530e61 0x4a25bfc18314c1 0x21c25c0c005000e)) (q (w 0xa4441148718992 0x1f3c21d89849047 0x2e0e19a835e930b 0x1b125c2c43308a5) (w 0xd543544b8786aa 0x2e2e0dd81de9713 0x10e25c6c2d708a9 0xb5c3d14b8f8c96))) (q (q (w 0x130c0c288809723 0x8940d3800a9727 0x2e5602c89ca834f 0x1e4257fcaff08d5) (w 0x151a5cbc78d09f2 0x12e45ac4b998836 0x2e6e05d827696b3 0x2bea5b6cb6d0d91)) (q (w 0x12e42a44b9d8446 0x2e8625c8af6973f 0x9d25d1c1bb04e9 0xe4428a4ba5832e) (w 0x16a62d485ea8a2b 0x1d522f5c2cb062d 0xdcc4be4ba789f2 0x43c086856e9753)))) (q (q (q (w 0x2eb609183fe9757 0x9f25d7c96f074d 0xc544ce4bb1824e 0x2ed614d82789767) (w 0x130c5dbc1ff03c1 0x18603081369773 0x23ca09bc4230765 0x23ce1d783b305f6)) (q (w 0xa540d687f50491 0x128e26384a28493 0x2dc25ddc1c115ed 0x1a4c39e4b7186c2) (w 0xd3c1a546938aaa 0x2ef612787168e7b 0x1f761e180d90fb9 0x23aa5dfc215047d))) (q (q (w 0x258a5e0c05900ba 0x2f162718bc38cee 0x2c9a3e1c55f0f85 0x29725e3c2cd096e) (w 0x19e42ce4bc988ee 0xd6c1664bcb89c2 0x2d3c46b823c979b 0x235e10a843302ee)) (q (w 0x9d25e7c4c114b9 0xe0c4e64bd18532 0xbbc0ca8475063e 0x115c24684e509c2) (w 0x66c46b81d308a6 0x199432885750866 0x8f42ec86770bba 0x22da2ecc177042a))))))) (q (q (q (q (q (q (w 0xa642a248d7897e 0x2f4e23b8bce939b 0x2f5607280d50dad 0x136415b8b47166d) (w 0x80c12985450a4e 0x134a5a3c4b90546 0x2d1c2a44bd78a4e 0x299a5a3c4b90546)) (q (w 0x2f6636f8a678ab6 0x1d725edc55b0fc9 0x2f76368870701ae 0x2f5436780d70e95) (w 0x5dc06a86da97ab 0x2f860bb8ac897bf 0x12225f1c17710fd 0x153a5f2c4a50612))) (q (q (w 0x5dc3d04ac7958e 0x23cc1fe4be78eaa 0x2fa62118373124a 0x2fae17e83070f61) (w 0x2fb617c83010f61 0x1a3c3d8845916b9 0x23ac5f582cd13b2 0xdcc21183fd124a)) (q (w 0x2766044834c88b3 0x3941204bef85ae 0x2b4109824297e3 0x2fd6044887e97e7) (w 0x21da5fbc089029d 0x2b225fcc1ed00f2 0x1a0c2f0851f089e 0x1bca5fdc7db0a9e)))) (q (q (q (w 0x1e725ccc7911732 0x75c3ff875102ee 0x9d412281de97fb 0x30060d587f497ff) (w 0x2cc2601c22309e5 0x1e43864c05830a 0x30262038604980f 0x181a605c1c3153d)) (q (w 0x2572606c40b080e 0x102c604495d8792 0x13e42818b129813 0x303e00d817e9627) (w 0x30463c68b97154d 0x231c2358ad305c9 0x304e332848685cb 0xda260ac56f1819))) (q (q (w 0x103c37948c99192 0x306608c8560982f 0x156614285591385 0x169c2544c1b8eda) (w 0x307608886f28953 0x153a60fc1bb1665 0x306c3ae4a7794ee 0x308e14289c29843)) (q (w 0x26aa448c46d1121 0xcfc2284c25876a 0x30a61aa8698984f 0x290a615c6f3081e) (w 0x290e0a6826b00e6 0x78a616c1551359 0x130c2a94c2f80e6 0x30ce0ab89ac9863))))) (q (q (q (q (w 0x221461ac07b0d72 0x1bcc0fa8c2d17aa 0x155c610875d0222 0x168c4b88a42986f) (w 0x15442ab8c3703ea 0x1d74610870d1862 0x24c020806292e3 0x102c0b585830062)) (q (w 0x10b41a48c09181a 0x18e44a783550796 0x1edc35c85851032 0x5340ab86d70b3e) (w 0x7d461a82b7185a 0x1e1c3bd8557186e 0x9fc3798c210e46 0x25c43ae828b0512))) (q (q (w 0x7d461640318e1a 0x9ac41481508083 0x1e3c2758bda80c7 0x20a620786988b07) (w 0xb324b8c0e10ac1 0xd6c1ae8a751356 0xbc42fe4945928a 0xf41c580a9002a)) (q (w 0x10ac2168539064a 0x4d4099814d0296 0x165c2bb863f0d22 0x103c13485e70bc6) (w 0xf62ab828b0222 0x1072054c2ad0ed9 0x4ce25c8549140e 0x22821c5c2a70f21)))) (q (q (q (w 0x19cc05445e789ee 0x1db42af827f0153 0x1db42af80a89143 0x106c0e085488153) (w 0x30860188791054e 0x4ca1c5c0310715 0x30d601887910986 0x30d261bc3c50c0d)) (q (w 0x2dea1c5cc210716 0x1db40f38c218abe 0x30d63ae838b0de6 0x150461cca071181) (w 0x30ee012818c8a83 0x17bc3db85e31485 0x44414184c3055a 0x1db42af875d0de6))) (q (q (w 0xe2e61a870d0716 0x1f822f1c27f1385 0x9844bd4a4389d6 0x30f60ca851e986b) (w 0x1efa192c3250bf9 0xe0c2844c3f8abe 0x310e2d885689883 0x138a622c1e7165d)) (q (w 0x258c4d38677137a 0x311e03981e0937b 0x30405c81c5028d 0x1524274822f155e) (w 0x151a05cc22b0a8e 0x14f4295422b8a16 0xc45cf8790845f 0x130c25c8c389893)))))) (q (q (q (q (q (w 0x31362d186849897 0x1e441c582a31891 0x1fc43424c498062 0x312a627c42d0c86) (w 0x1e441c58c4903fa 0x306c3c840318062 0x66c21c438b8eba 0x5400e81d908ae)) (q (w 0x2a142d6858b01ce 0x904564820b0426 0x11d22c5c177047a 0x306e229845705de) (w 0x17841098bf3134d 0x10e44714bf38a9e 0x15842b685690c92 0x221c19c82cc9893))) (q (q (w 0x10ec57d488789aa 0x76410481770f12 0x3846244c4b84ce 0x8f4105826502a2) (w 0x1fdc2bb817717e6 0x20bc476854f0bc2 0x3454042658332 0xb3c6068189029a)) (q (w 0xd241a6853b05d6 0x25fc42b8309094a 0x9943c484c50876 0x1dec0448c4b032e) (w 0x1cdc3a587230f0e 0x1fdc30a85770f1e 0x1a442a785790b8e 0x136c3c885570fb6)))) (q (q (q (w 0x79c61642658902 0xe2c018873703aa 0x2fce0b7823c8a77 0x36c07085610ad2) (w 0x664131825f02a2 0x2242de86d70a76 0x99414582890de6 0x1d2c39187870ef6)) (q (w 0x1fdc2bb80310e6e 0x155c2a785e10b8e 0x2272132c75d0f22 0x2240ec817502de) (w 0x1dec13581170232 0x66c56e87230f0e 0x74a29dc7910f16 0x27be13f819b13de))) (q (q (w 0x312608b821312e5 0x16f40f38c2d0dad 0x171c3fb85770ffe 0xa2c37985570a9e) (w 0x55c0b789ee985b 0x1e42b086b90ad2 0x3124616807f010a 0x2b7429d828b0de6)) (q (w 0x1dec132878b0336 0x1cdc3a587230f0e 0x15e42e3838b0062 0x1d743c885570a9e) (w 0x7640a4824284cb 0x5d40b78aca8a77 0x31244b981190a76 0x15e42f085c715ba))))) (q (q (q (q (w 0x154424e49ef8a9e 0x14dc20284a5137a 0x26f63ed86910d26 0x192c2b8816f1591) (w 0x26f41448bfb086a 0x178439187870902 0x27bc0cb84310a9e 0x1e2a4dec70d042a)) (q (w 0x8544f789bd0336 0x9943c68b971822 0x1d2c3c7882f0cf2 0x1c343ae80310e6e) (w 0x1b5a132c7910aae 0x1cdc04485bd04a6 0x1fdc2bb838b0062 0x26f63c8874b0aae))) (q (q (w 0x15a44f7c1171831 0x2b7429d817502de 0x15e42f085c712e6 0x26f41324acb8a9e) (w 0x36c4b842658e1a 0x5d40b7890692e3 0x66c46f49bd8332 0x15bc5c788e291bf)) (q (w 0x262256ec213120e 0x31042724b8f94de 0x10ec1374bfb89c2 0x2cfc1c4850684df) (w 0x19fc2c583cd114a 0x7a4483857100fe 0x97c0ec81d3002a 0x23b411e82411592)))) (q (q (q (w 0x20bc2e385e10f8e 0xa042af81770a9e 0x304604189068b17 0x7640e9801503d2) (w 0x1dec11e824104be 0x119260cc7230f0e 0x131421d84f10bce 0x30b618f84aa8bcf)) (q (w 0x1e2c620c48d090e 0x19bc104825f0bce 0xa0439187870ae2 0x231c20e80b89893) (w 0x157c262843b0bce 0x2a414186f304fe 0x9943c7876d0eba 0x25cc02580de8173))) (q (q (w 0x2e43c5819b091a 0x16b421b8c4912f6 0x5d40b7816b0ad2 0x17843e38c1902da) (w 0x153c41788d50b8e 0xa042af84db12c6 0x2a43c7858b0f12 0x1cdc132852d0eda)) (q (w 0x1c8c3ae874b0062 0xda205cc77b0f0e 0x138427284fb0162 0x37e30089630cee) (w 0x12c2c18a870911 0x2b4073856d01fa 0x10d40cd897313de 0x163c2d6866f01be)))))))) (q (q (q (q (q (q (q (w 0x5d40b585690ae2 0x23542f08ac917e6 0x8544b1854f12f6 0x1dec2c580b90f1a) (w 0x1cdc3a587230f0e 0x157c132852d0062 0x1db43ae80a90502 0x106c11540b98f1e)) (q (w 0x138c27b8b988b07 0x160c564878c8b17 0x157c0bb854f0bc2 0x2e6614186f304fe) (w 0x12c244841b11b9 0x15b405a858a91bb 0x10d40cd897311ba 0x15c42d6867f17f6))) (q (q (w 0x5d40b7816b0ad2 0x235433b85e11592 0x1e3410a89630a9e 0x1e1c3bd8b990b06) (w 0x9fc2af852d0e46 0x146414186f30502 0x1d743b680a90172 0x99401887370e96)) (q (w 0x2e60a4870c8153 0x162e37981110e19 0x9ac0ec80b90481 0x2c3a5ccc1770173) (w 0x75c22a81e708da 0x2b741208015003a 0x1dec3c58b990332 0x2b760bb87230f0e)))) (q (q (q (w 0x2b725ccc19b0171 0x23b45cc88ab042a 0x20bc2f285c70bc2 0x2b760bb89630a9e) (w 0x65c42bc4b510ad 0x2e643c580b91833 0x17844b185e50b8e 0x156c56e87890a9e)) (q (w 0x130449888e08173 0xa9446e890691c3 0x179c135878b0b16 0x1e1c3bd8209137a) (w 0x5d40b687890e46 0x30643c5458b82de 0x2e42c588df04ce 0x23542f28add0f12))) (q (q (w 0x156c41787c712c6 0x10d427e84e08173 0x1c322c5c64902d6 0x5d42c5856d022e) (w 0x99c5f981991592 0x1e3410a88d311be 0x179433b85e10172 0x1dec56e89630a9e)) (q (w 0x1d2c3ae87230f0e 0x2a413280310e6e 0x1c3205cc78f0ab6 0x54438649bd810a) (w 0x20c00a890682a3 0x1c8c3c3877b0482 0x28e0ac80a295bb 0x76460889bd0e6d))))) (q (q (q (q (w 0x1d7439187870ef6 0x26f601887370e96 0x13bc5ccc0c50451 0x23261c188c89823) (w 0x30662a785e11591 0x2a41328b470171 0x21403f856c8173 0x19f41e285069893)) (q (w 0x6542b6851f0a46 0x90400a8add0106 0x84c12f81d903a6 0x14b4391877b0416) (w 0x1f1c3c7855b09b6 0x171c2f0823d02ee 0x1e3c2ad854f105e 0x304442a4add82ee))) (q (q (w 0x142c58f84b5087a 0x9fc132875d15ba 0x1cdc3a5844b0172 0x156c60c4add8062) (w 0x1e345a38c118f1e 0x1d2c3ae817715ba 0x2a413280310e6e 0x147c0ca89bc95bb)) (q (w 0x1f1c21d84f109ee 0x1cdc0e98209105e 0x26f62a785c70062 0x151448384f71879) (w 0x2d3c24684a5008e 0x312445280e69833 0x13c432484f70b1e 0x1e2c60c8431086e)))) (q (q (q (w 0x74c1208015137a 0x824109825f03b2 0x9fc39187870ef6 0x1f1c2f0896311aa) (w 0x156c2a785c7105e 0x1e24608878d0f1e 0xc439b80b915ba 0x8f4132875d0e96)) (q (w 0x156c2a785e10e96 0x30b424642138f1e 0x19bc21b89bd969e 0x1e2c2b485710b5a) (w 0x824105825f0bce 0x1e2429687230f0e 0x82e26d816f02da 0x2304166850f0a8d))) (q (q (w 0x131421d88c70322 0x179e33784aa8323 0xc7c0258c118ade 0x30662968b4f091a) (w 0x237608a88dd0de5 0x2b42b78b111831 0x2374391877b047e 0x25cc0c8878b04fe)) (q (w 0x258c46a878904fe 0x64626d854f0bc2 0x65c0cd88570f15 0x23543c4820b0322) (w 0x5b441787c712c6 0x8dc452419182ea 0x46432580e70ae2 0x163c06f856d086a)))))) (q (q (q (q (q (w 0x1e1c3bd80ad0b16 0x1f1c4b186770e46 0x156c10a8973105e 0x8544b98481186a) (w 0xf141b440e78ab6 0x15a411b87e109c6 0x2b42b785610c3e 0x1c8c3c3877b177e)) (q (w 0x153c2f089630cee 0x1e2c46e82150ab6 0x235413f897301ce 0x1e3410a855b12c6) (w 0x192c27e857081cf 0x37c058843509c6 0x5444b186770b16 0x98c0e8858b0ada))) (q (q (w 0x854073819b0332 0x5d40b781910f1a 0x258c2bb86770426 0x1dec3c7855b0fee) (w 0x1d2c3ae87230f0e 0x2e413280310e6e 0x28a42a7403195ba 0x9945a380308173)) (q (w 0x12fc26a40318152 0x1c3206fc4ad0153 0xe5444340e797aa 0x6463fc81d482a3) (w 0xf3a0e8cc091515 0x127a105c5ab0c5a 0x2992109c1b50382 0xf3e26a84d70976)))) (q (q (q (w 0xf3c21ac35b1691 0x163e0cd82668b17 0xd1a2d5c1e70f7d 0x181c18782d306a6) (w 0x240c2a642d38c1a 0x12e42698a0708da 0xa0c15886f303ce 0x1f6c4e185ef0d06)) (q (w 0x18363c7855f0eba 0x1db2316ca07164d 0x24da306c38b0c1a 0x17dc31f842d080a) (w 0x15343798283055a 0x13545038527069e 0x1d740fc84b909a6 0x28cc351454d8abe))) (q (q (w 0x221e0b68b8a90af 0xe2c3b6854d0c19 0x22960f389ae8a9b 0x200a46ec1a903bd) (w 0x1cda401c55f0fb6 0x5b422a454d8a9a 0x148c1c385069207 0x301c35c45078a3e)) (q (w 0x27de4fb84aa9453 0x135a4dec8d51379 0x37a532c47906ba 0x18fc216834f037a) (w 0x9fc20282af0bee 0x12b42af8b1f1316 0x1bcc0da813295bb 0x22dc3df827f0506))))) (q (q (q (q (w 0x157c3ae8add087e 0x2b761ad86a2916f 0x7b406f8a070d72 0x22de25688b703ce) (w 0x27da588c50b0d5d 0x12340e9831f02e2 0x1a8446a8575169e 0x2c443c6843312c6)) (q (w 0x1e1c3df827f0502 0x1d740cd852d0e46 0x215410487c49693 0xc7c2f347c58eba) (w 0x179e5a7848d0ae2 0x258c46f88d5041e 0x1e1c3e2878d0866 0x1d740cd852d0e46))) (q (q (w 0x258a3e2cb4903d2 0x19bc3c68433137a 0x9fc14085711622 0x66c5a481e90f8a) (w 0x1e2445b878b087a 0x157c3ae87230f0e 0x283421647c58a5a 0x79c0de8549080a)) (q (w 0x12b44068b0f069e 0x22de3e284770abe 0x1efc0f384b91665 0x12e45028986937b) (w 0x1bcc2c1844108c6 0x22dc4de827f0506 0x157c3ae87c508ee 0x15343b6838b0c1a)))) (q (q (q (w 0x258c46a848c8717 0x1cda2c1c4330a9b 0x2b843ff460d8986 0x6c4f747c58eba) (w 0x2240ec814d110a 0x1a842ba87f70aee 0x1f14542870d116f 0x1e1c3bd86a10aea)) (q (w 0x66c140855f0e46 0x1e2c59c860d0eba 0xe2e3b6838b097e 0x15c4306c65d1835) (w 0x26f61128a308f8b 0x283637d84f90dfd 0x1f92340c681043d 0x1ec4dc4a3186aa))) (q (q (w 0x2c3e1aa842e95c3 0xa3c2b881ef0f85 0x17bc2168c0d055a 0x1f0e4dc87b70c72) (w 0xac42fb863f161d 0x1f663ec842e961f 0x148415685330855 0x1f1c2f786391623)) (q (w 0x2c425a4c59d0f6e 0x175c31f85ef0d06 0xef45184b118bbe 0x30b60d281de9833) (w 0x30b4122829b04ed 0x2c3a616c1f90246 0x30b401d8b0f83da 0x30b61de815f122e))))))) (q (q (q (q (q (q (w 0x69461ec1231769 0x2ed40dc81469897 0x57c0918bb58536 0x314e1aa842c98a3) (w 0xab2628c10518a1 0x17bc4c1842b025e 0x177c2eb85770c7e 0x1edc1a789de98ab)) (q (w 0x25360a5894d0b3a 0x1ddc37783bd12c9 0x132c37549df8ef2 0x164c08d4c57877a) (w 0x1fc059811b8ace 0x52c37886e702ea 0x132c5f8823f029e 0x315c0728b491622))) (q (q (w 0x132c372407f877a 0x191a03fc3bd00fe 0x253411f810b0412 0x1bfc38c80e518aa) (w 0x9741de807f0eae 0x5d604489b880ff 0x164e0a787f903b1 0x70c3fcc1bb04f1)) (q (w 0x25741a9885a9623 0x24b437d485b85a2 0x315626586470446 0x10c40cb80470915) (w 0x2bec3fa86f90ada 0x283450d816b0446 0x148413f8531032a 0xab41588b770a46)))) (q (q (q (w 0x18f42fc865f0f8e 0x1bd437886430c72 0xd4c60a448b8dce 0x122c215842f0102) (w 0x52c0a680e301ba 0x1b9412b8c550216 0x2d2437886f50dce 0x277c1de89170996)) (q (w 0x2c4426a448b922e 0x277e1a782050cbf 0x283648b87e3085e 0x5ac62488970e85) (w 0xa340f3819500e6 0xab4158814d0a46 0x18f42fc87f10f8e 0x1cb43cd87850c86))) (q (q (w 0x11b4346814c8e87 0x15bc10284d70102 0x10341a783530c0e 0x1d0c215842f0812) (w 0x42c4a680e301ba 0x1cb437f8719141a 0x122c3c2879b0ef2 0x24e2245c917077a)) (q (w 0x1ebc37e868d8ce6 0x225e24587770e87 0x253648b8c5102a6 0x283609181051769) (w 0xe9a5a4c3550d61 0x2a6a5dac2b9057a 0x78c01d4a9b8aee 0x79c039816d039e))))) (q (q (q (q (w 0x5940598680982b 0x221460a853a8d03 0x17842e380e51382 0x3944424c518a9e) (w 0x7b4555854e98ab 0x69401d89231557 0x31660f782b098af 0x1a641dd89a11819)) (q (w 0x17bc62c83550fca 0x1c3c38587010fb6 0x3944ac89829343 0xa4e2d4829292b3) (w 0x27022d4c9530075 0xa4459c4c5b81ca 0x317e62d86eb18bb 0x23b4630c2d70bd1))) (q (q (w 0x16a60d285a898c7 0x2834085891718bd 0x42c62d875698bf 0x162a62dc91718be) (w 0x13cc158850d03ce 0x25643db82090bde 0x2041924c5f9306 0x53409a842d01ba)) (q (w 0x1edc2ca863f0296 0xedc2f785f10bee 0x132c49c800d0776 0x1bac005840f0522) (w 0x4d63a6871d0e92 0x49c1fa812518be 0x16a413a43258216 0x1edc2f782ad04fe)))) (q (q (q (w 0x49409a822d1306 0x4d60858325024e 0x1c64192cc5d0dc9 0xea2caca0d18b6) (w 0x16a60398089160e 0x17c604080870235 0x2c1c0cb8c510075 0xab4158827f04f2)) (q (w 0x8fc03985d70bde 0x314610480e515ca 0x314462dc68d0dd5 0x283448b8c518c8e) (w 0x28341924c5f8b2a 0x103c3724a0d98be 0x70c0de8b3298bf 0x16a62d48ae498cb))) (q (q (w 0x319e32382090e32 0x39449ac0891269 0xeec1a9884898d3 0x319c3ab42d185a2) (w 0x7622cac595141a 0x8142c54a0d8092 0x2534128859498cf 0x31ae03d88848b2b)) (q (w 0x1c2435a874701ca 0x57c636c153122e 0xec577888498df 0xedc2fe4c718e12) (w 0x43c086808706a2 0x27044428699125e 0x1dac390876f05a2 0x3943bc86ef081e)))))) (q (q (q (q (w 0x245c3a38c6d0e12 0x9444a645958b2a 0x39446545958b2a 0x31b603989b8929b) (w 0x314c21583bd0d85 0x1bf45c48a1c98a7 0x1ebc5c38a1c98e7 0x314e6298c73081e)) (q (w 0x5640aa8c738fc6 0xd2a63ac25316b6 0x221430a8c77873e 0x165263cc7f70fca) (w 0x65c4b5459598ea 0x2fbc0ec84570612 0x2aaa4b5c17705ae 0x26e2555c03b00f2))) (q (q (w 0x26843554c7b982a 0x79c0dd84d49343 0x17bc21682b1069e 0x8fc2ef85d70c7e) (w 0x1ac263ec20901ca 0x9e40cb8c7d18ae 0x57c637813b0272 0x315e2ca8917080a)) (q (w 0x1d1a637c2090b51 0x1d5a62dcc6f18b6 0x54c1f58c5b0b52 0x165448b820918ae) (w 0x315e1f586468b53 0x26822d4c5950b52 0xc94384871902a6 0x245c2d487190e12)))) (q (q (q (w 0x2aaa4d0c2510b53 0x2aae0cb86c31896 0x30b42158b190fdd 0x245c2028aab077a) (w 0x4e409d827902a6 0x16a44d082230b2a 0x1ddc1de892e8273 0x165448b84050272)) (q (w 0x245c44b41399342 0x315c4d0813902be 0xef43e941398b2a 0x1c544d08717114e) (w 0x16a448b84050446 0x165462b85950272 0x17bc447413998ea 0x6945db413b8fb6))) (q (q (w 0x16a604487048b2b 0xe6c5ea80d90d91 0x7640f481808fdf 0x12c0248bef03aa) (w 0x534303811b0b6e 0x171c203840b06a6 0x24bc3f285770c2a 0x38c06e87f70a9e)) (w 0x2dbc8cb0112 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(24,117660227911766),(29,1425454),(30,309515235402071392051897032733),(32,106114617417881),(39,6494024117452704669832),(48,5760867891106229390695962069041162),(49,18136064199188363872485390),(63,41875509543755105667516188560334528559),(75,3033037474736217297269996926042028312965029902),(76,66498631687124958158471313),(81,62871263855890825760325768),(84,129758144364720),(92,70372435574822),(111,139103993200816),(115,963870386016665623),(132,65289410570967669760229521),(141,163425615864559321056148537350),(153,1139541560226349213),(154,22747273323203747498362101785567574149488129351711),(155,118211594469526),(156,76171108290306255799656535),(157,70373106638865),(168,1071978221913374896),(181,1819509228529057826),(186,1288077325875142687),(190,30225064172451068354248720),(191,10847144907794660253702),(192,10847144912192706764806),(196,71939609680754869359984774),(200,1292559484488859662),(208,1342130966160039946),(209,1342130966965346314),(211,8965941876972687024262),(232,20771215905378286088261154794421739554),(248,846779546028163211),(261,2434136767347830231678982132613144),(265,130857655943345),(269,11289668611578937106450),(270,11289920813158069854226),(271,11289920815357093109778),(277,1139547611231649980),(279,9335174027911947329752),(292,9335169523210190807223),(306,1135024766325276758),(311,9335174031210683621558),(329,307039355139028688265290203164),(341,1441220604597854256),(354,14794739153262386675778),(360,70374583246870),(361,8276050094276458866467115763253258),(366,1094492920508293259),(370,8781690634858845749391),(379,14295900304),(391,1486246156249423882),(402,85770296107038),(416,8929070911221921112234),(436,1522263958689046546),(437,1522279351851835410),(453,117660630597718),(468,130857655992465),(470,123615100178952993743429638),(487,1121527163327742128),(488,1089974476467519658),(491,119311441690777),(496,136354006220952),(497,1094478076094660755),(502,1071985919098724522),(505,1099011915513610422),(526,139103053611165),(538,14228791441),(539,194621209362531),(540,194621209395299),(556,133606300901530),(569,1621353597059530792),(570,1621361843598065704),(575,1117022463920242864),(581,5111781310317877154504699609555031),(584,9664061455),(589,1139547611231625431),(592,1504258906229702670),(593,1058470170803429546),(596,32947139744644019104579618),(597,200119438647372),(601,9298280542512233455817),(613,576529477686272029),(629,136353804386393),(639,576524531696156754),(643,931043344366755122988932988980),(644,13724936103172250435636),(649,1860043827621675046),(650,138554908754131),(663,18582440459704435528984244091176461033486212819231736527986760),(669,6288294709540321106910483858055195),(672,1139541562441048240),(677,76473708738656327737770163),(678,576519582752784426),(679,3539072),(684,8389140539),(688,14351864145614343323654),(689,13651153631026661179442),(690,14499438098204019736582),(691,14647012050793696149510),(692,1747451634491129890),(693,282280554242613596177530372114),(694,14942159955973048975366),(695,15089733908562725388294),(696,1842027226665910306),(697,3449143),(698,3481903),(699,3514655),(700,3547451),(701,91583030719802834134753294),(703,891425031574011810672575963208),(705,4722884455657577725994),(706,3481873),(707,3514641),(708,3547409),(709,1121527163327479953),(711,11585037196439035723823),(712,3547417),(713,1734183115005848895502),(714,1071959527396614286),(715,3514653),(716,124828527693181698831540238),(720,70370824765454),(721,2351232),(722,1769969632627982370),(723,1787984031137464354),(724,100059182391311),(725,97315369525308),(726,3187043),(727,103366643761291),(728,3186983),(731,11693407031349701550637907354139720880404578951196),(732,3186987),(734,1288059732078305294),(737,2482304),(739,3547439),(741,9187519004481059930265),(743,3186995),(746,3350835),(747,3383607),(748,2434173910989802242703662124556335),(749,1400645325454360590),(752,3547447),(753,12684623937),(754,3416379),(755,492749472505919006510441782560104900788258),(756,13208332681418425950255),(757,128657156300938),(758,1139547059328016539),(760,163425615864572832405390508047),(764,3547457),(765,14647165200672710262850),(766,2028448957264014187361744988487686),(767,3285347),(768,3318099),(769,3318109),(770,14942313105852063088706),(771,15052993570294320398402),(772,15772475614),(774,123323642009937538569273382),(775,3383631),(776,1508763056686776390),(777,184170278240270),(778,3514703),(780,3187027),(782,102266595106962),(784,3383639),(785,1441222257891876923),(786,3449175),(788,6493974576207536177288),(790,1139541563447673008),(792,307039356319737415769300418588),(793,70376865300584),(795,1441222253865295901),(797,3121505),(799,3514721),(800,299613227610234533880162320418),(802,133603213631642),(803,12550815898),(806,869297544366366874),(807,74055192953587272416641224),(808,3481959),(815,1071971073074266266),(816,2973999),(818,3481963),(824,14161502355),(825,2629760),(826,3383667),(827,3416435),(828,3449203),(832,282270278373146871828672757766),(834,157232243359761),(835,136905037242576),(838,70377133318173),(839,133605831188693),(841,563016481593065532),(842,133605831123122),(844,8590688336),(845,1139547611231781064),(846,576529479565672540),(847,9150648039280050045128),(848,3473536),(849,1139547610761756872),(850,333304857412976654),(855,16980541628),(870,1012721393541574235948121825294),(884,123617277192009961460531234),(909,9335174031209676832968),(920,837765196792938522),(924,1139547611231576264),(925,13651153627726985224245),(926,183632468164622),(929,9298275991627699781697),(984,133605160050886),(985,14832836817),(986,1139543759182545066),(987,3383583),(988,2629919),(989,12953551008),(990,1117019161626460249),(991,70373106745392),(992,238052857880624),(993,11693407031349535255176422597055053317331902144526),(994,7261399774850256148311888378511394),(995,3449209),(996,3088705),(997,4722911482203211309104),(998,1117012018828288152),(999,1094503917638443206),(1000,3383599),(1001,576527280542285912),(1002,576527280542253136),(1003,2892063),(1004,4722762843619399483406),(1005,3383424),(1006,38690090808156164995727385),(1007,130857722257457),(1008,70376865300568),(1009,2891904),(1010,8590655568),(1011,4722884455657577693222),(1012,1892574),(1013,38688024574640084908064782),(1014,119311240405195),(1015,819738700904062999),(1016,3547423),(1017,103366643630123),(1018,1094478076094898346),(1019,3506304),(1020,130304745889946),(1021,108205613165563492789141574),(1022,118211661086854),(1023,11142315338119512449038),(1024,70376865062992),(1025,8120705072),(1026,1094477525801844870),(1027,14020088512500382261301),(1028,999917328803635350),(1029,166578092195854),(1030,139103993397456),(1031,1139541563380875466),(1032,38688024574640083834159118),(1033,136905573990601),(1034,3394597262067853819933),(1035,176480206946384),(1036,3481935),(1037,12885958686),(1038,105563317870616),(1039,2744623),(1040,157788509274192),(1041,563013731270271005),(1042,4722888963655520280658),(1043,10537361542),(1044,70377133441053),(1045,105565599572026),(1046,247613398103517356856889901090),(1047,3440768),(1048,139102986444960),(1049,176475307655190),(1050,157783609884694),(1051,2810143),(1052,3247018808627060531226),(1053,2547999),(1054,576487143736918030),(1055,139101174358176),(1056,1040432131183337622),(1057,139103053709512),(1058,136345415245854),(1059,1117010367546597430),(1060,4722762847470978908182),(1061,3416445),(1062,869298642199461942),(1063,14315123807345938333762),(1064,1139516821147631770),(1065,999917878961684627),(1066,1139547611231699122),(1067,9335174027362392883400),(1068,576511335207616526),(1069,576527278595973134),(1070,1135044010932404326),(1071,1139547611231748312),(1072,2744607),(1073,1121524414682021974),(1074,16644055070),(1075,16644571265),(1076,136351656714294),(1077,16980123808),(1078,3247018808625449869326),(1079,1044962120432017583),(1080,1040432130981970062),(1081,1134992872366907451),(1082,8929061886975671803965),(1083,4722659243235783917582),(1084,1053905541636317214),(1085,1089999759597133854),(1086,136354877939814),(1087,1771099121151404851214),(1088,1117023565311164592),(1089,1035930179346415643),(1090,70370824732686),(1091,1071987015254663207),(1092,1058466872805515403),(1093,130857655943357),(1094,94905289007684416478355482),(1095,1441222253865197585),(1096,130853695758441),(1097,103366643761203),(1098,1855553423341846616),(1100,226507985788988),(1101,16040878255),(1102,247607957051741242705001398278),(1103,2170465435547780508135207559380998),(1104,117660630622294),(1105,13872528070710057959509),(1106,11879317569),(1107,1135043453391888414),(1108,11142315338119445266446),(1109,1396172513025081391),(1110,175934545068097),(1111,9150422825756194070571),(1112,14020102025498824900637),(1113,1071985919098314891),(1114,1071986467377905808),(1115,963156038625489477954127020063),(1116,7505387898412310108050120418091106),(1117,139104597278781),(1118,96723400612533925896192065),(1119,139104597401820),(1120,16980353224),(1121,1139532765609935048),(1122,136355885498585),(1123,1071983720075436198),(1124,289708195511483158092864307218),(1125,70371898548246),(1126,139100838338653),(1127,999920077649698963),(1128,130854568714382),(1129,11585073225236054728730),(1130,3416427),(1131,139103993348266),(1132,1103514963975757970),(1133,13355960682153647882282),(1134,1071985915743035558),(1135,4722848401019082522671),(1136,129757875871910),(1137,13208413748962376736809),(1138,1693488158656634968),(1139,1396163716932059167),(1140,1139544860908855483),(1141,133605092835482),(1142,3449191),(1143,7084252354570109820987),(1144,999917328870465671),(1145,8191349782456284315798),(1146,136355885326525),(1147,130307833028746),(1148,1053964373361049804),(1149,100615380688935),(1150,9298280542513307254996),(1151,8634112159971199967296),(1152,1121523315774980177),(1153,1612380482799722566),(1154,8486326530506415587462),(1155,2028404386284037923460473700827142),(1156,193519952724033),(1157,7121163874714264961163),(1158,1094477526070509718),(1159,1094477526070542490),(1160,106115422830746),(1161,129757943038001),(1162,139104060383445),(1163,16913006721),(1164,1094496769738989718),(1165,1139516821147566234),(1166,157240564899854),(1167,1094498969164882074),(1168,999917328870744214),(1169,6715398548333900587023),(1170,122059885224090),(1171,1139540462862344349),(1172,1094498968359362743),(1173,37781330205426611837419534),(1174,68727597850712),(1175,8590688344),(1176,1071983718934585510),(1177,1099011915513651410),(1178,247725470450442262),(1179,16980541660),(1180,175930249584669),(1181,1012721393541574235948121702410),(1182,7505387856700126030729720984199195),(1183,13873055053439984148568),(1184,13355909257),(1185,1121527164602810544),(1186,75264598429084610249040017),(1187,130853695725649),(1188,113650834031953385179775041),(1189,15973810384),(1190,576508584750604319),(1191,576509132895633425),(1192,1288061931101593622),(1193,70371898548250),(1194,194069171617862),(1195,576509136184361030),(1196,391843407506694170),(1197,8966176068551893532811),(1198,193522637414473),(1199,14832107608),(1200,576509136654090262),(1201,3408000),(1202,70377133506589),(1203,134698765328472),(1204,4722762847470307696671),(1205,487339850825484930706942804312036141686798),(1206,9187573053723432886481),(1207,3514711),(1208,117570471175457090184601610),(1209,576493191252230170),(1210,8486502191785355919560),(1211,194065882890262),(1212,1058448728716075162),(1213,70372435574806),(1214,999917878962176135),(1215,8966189605742276329642),(1216,139103993299101),(1217,1288077325875011610),(1218,73451025250241279394758856),(1219,8781695141208057888968),(1220,136905574113496),(1221,1139547611231781084),(1222,175930249584693),(1223,9298276039463033012434),(1224,891425031574011810672575840326),(1225,103366643826845),(1226,98416425255046),(1227,4722780858020794720273),(1228,1925342),(1229,360326455177199633),(1230,999914579554689163),(1231,75264118773201901591347400),(1233,8818602137955067461842),(1234,139104530301141),(1235,576493741612089370),(1236,15496337008381521821784),(1237,1121529913381945557),(1238,106114684551325),(1239,8590467120),(1240,8781713142955136188481),(1241,12507189738243388162054),(1242,16711999696),(1243,1139540462862344379),(1244,1288077325875011598),(1245,122060555894867),(1246,133605830877331),(1247,103371348922259823850119190),(1248,70370824765462),(1249,8590467132),(1250,1612398074985767010),(1251,15772434634),(1252,999917878962077719),(1253,8781442908838840983698),(1254,1139544861982597307),(1255,13318846477486608433158),(1256,1878064824006230098),(1257,32947139744648418761965634),(1258,31738066351074601230204962),(1259,85222285721734),(1260,1504242962169978911),(1261,8966117537701804040339),(1262,130857722839121),(1263,1071959525987328081),(1264,10589503069377926987841),(1265,12953542816),(1266,122060556288027),(1267,1121529913046376658),(1268,1094496768799236243),(1269,9187550532427432247496),(1270,130857656189104),(1271,117570471193471488694116358),(1272,999917328870269063),(1273,9335169527061367455956),(1274,8929224051753341321418),(1275,37480722248663320767037474),(1276,9335169527061367455961),(1277,1071983720075436230),(1278,127008761372873),(1279,9335110969269685993673),(1280,106115489857681),(1281,1094503917571203273),(1282,130857723044039),(1283,130857723044016),(1284,139103993274572),(1285,1071984268623224977),(1286,11142045110595588571147),(1287,136903762043084),(1288,130855843930272),(1289,1139544311555875029),(1290,139103993274569),(1291,14757656497436332810258),(1292,183624683593798),(1293,1094503914685292727),(1294,1585337445699477584),(1295,1625854444552126498),(1296,1012735900393173226457181380626),(1297,103375628089503363965288518),(1298,13355924648406880313355),(1299,1139547061408727245),(1300,963849490866233359),(1301,1396163716931960857),(1302,130857723297981),(1303,111838108835827811588161620),(1304,8590655505),(1305,15772434637),(1306,68723839295536),(1307,1135044011537137865),(1308,1892567),(1309,1089988771796639923),(1310,114852675792881974466011165),(1311,4722929496600915673148),(1312,1630361895557636173),(1313,9150548914451669524596),(1314,1949911),(1315,9298276039463033086162),(1316,15772434602),(1317,129205234262170),(1318,129205569806490),(1319,15503851721),(1320,1666447872617250931),(1321,122060555894859),(1322,73148646162831639058219212),(1323,1139539913844850889),(1324,130857453854769),(1325,14832697501),(1326,8781695141208057626798),(1327,139104597278925),(1328,8929061901822569136274),(1329,12618090908207934595091),(1330,1071983718397509777),(1331,8120926233),(1332,129757943038097),(1333,9335174031760506552529),(1334,15570935953),(1335,8781695141208057913558),(1336,247725469376651278),(1337,130307027779789),(1338,136903761952921),(1339,576493741612023834),(1340,139103791874241),(1341,76473745641151674814431437),(1342,999914029798981786),(1343,16980254750),(1344,123615100291544634567647238),(1345,1094478076094898330),(1346,117269494144196338226946082),(1347,200119438647377),(1348,1441222253865295925),(1349,122105197422654854925770786),(1350,139100771664029),(1351,133605831155925),(1352,8781442908838572466311),(1353,1094503917571219669),(1354,130853629149326),(1355,8781713155606634430663),(1356,130853629116558),(1357,2351169),(1358,1094498966815457414),(1359,8781496958631842013354),(1360,130857723101373),(1361,1139532765609918618),(1362,1071983720075411495),(1363,13651113095330338922551),(1364,136355281420463),(1366,114912589840528),(1367,8966135548799832473746),(1368,8486502191235264069766),(1369,8486502191231237513350),(1370,133605831139506),(1371,8966135551548611543186),(1372,70730351792731914195124362),(1373,130857454403755),(1374,11806492703664504176669),(1375,1040449725651321031),(1376,599232499111764944048062873734),(1377,255045873673483133110011969546),(1378,13651113095330943262802),(1379,576487143736950822),(1380,1396179110363324454),(1381,174245343079359018887799839951105105870879),(1382,9150634525731852050582),(1383,134706416558269),(1384,599232499111764944048062873743),(1385,1071983720074961031),(1386,9335174027362258616537),(1387,1878064273109434418),(1388,139100771729562),(1389,599230082293228958457462407307),(1390,9335174027360647839889),(1391,1121527164938354889),(1392,1288077325875011601),(1393,1585337445967921181),(1394,391843407506694158),(1395,134156727894231),(1396,1441237651054665758),(1397,15772434619),(1398,562985691509047338),(1399,105557411618831),(1400,8929021365024385925136),(1401,1071960077957988527),(1402,8781492448984833540251),(1403,1139547061408858300),(1404,824256600088977543),(1405,1135043461848514738),(1406,96768768688294),(1407,8781690634858845749382),(1408,8966189605742276296870),(1409,1035945574924869696),(1410,139104865796271),(1411,1071959527396688014),(1412,1116978479696125980),(1413,127008157278384),(1414,227054520451086),(1415,576509135177506833),(1416,15906332826),(1417,309521584144385946649568280610),(1418,73450730043779953600913542),(1419,1053964372689502346),(1421,846779544618786955),(1422,1958115),(1423,1139547611231781052),(1424,8486321992267675230262),(1425,67103352950441142543122578),(1426,8781690634856295686279),(1427,139104060244156),(1428,16980181163),(1429,15772434607),(1430,1058467972987986059),(1431,532528),(1432,130307094601894),(1433,136905037242544),(1434,139104597409992),(1435,1139532212565377168),(1436,532540),(1437,1548353),(1438,914332989407846546),(1439,6174736449),(1440,50583373881369),(1441,14026801240),(1442,139104597115068),(1443,16980582593),(1444,100065222467638),(1445,238056146731073),(1446,999920077649698973),(1447,13355929156955920621615),(1448,1094503917571219657),(1449,129206240559238),(1450,1508732266602610702),(1451,139104060145757),(1452,139104194265118),(1453,16913465473),(1454,8597218688323234226386),(1455,117657945710681),(1456,83571004612638),(1457,1053925882802675799),(1458,1089954680358510679),(1459,1071953480082833547),(1460,15772401839),(1461,117655865073694),(1462,824241750708305944),(1463,15503966383),(1464,122056126210131),(1465,2744448),(1466,157233317142554),(1467,1441220608355999797),(1468,21475369020),(1469,576496490391142429),(1470,1504258906229432337),(1471,73146875099735434166681735),(1472,102265051635847),(1473,130306155282576),(1474,13208386729564038815782),(1475,138548129792081),(1476,85771571306524),(1477,1071987015254663334),(1478,1612345848116207654),(1479,75264635354102906553647318),(1480,1135033558256771143),(1481,9150648010689123573927),(1482,8781442908837834277003),(1483,9298249001915302977622),(1484,116010960470195),(1485,846779546229465235),(1486,9298276039463032807607),(1487,16980345020),(1488,139104865894588),(1489,130304745889970),(1490,103366643826731),(1491,9150404784419448447030),(1492,1094496769738989703),(1493,123615100178952994481725446),(1494,999920077112828061),(1495,1932092074401251350),(1496,102816283967627),(1497,1058467972317143179),(1498,188022327369750),(1500,96218677125262),(1501,1139547061408465073),(1502,106115153985566),(1503,1396179110363324438),(1504,133605092581515),(1505,3039360),(1506,576524531696025650),(1507,139102449631420),(1508,9187550532427431985326),(1509,1292596872448065586),(1510,116562259935377),(1511,1044962122311057582),(1512,1139516821147631786),(1513,1121523315976356014),(1514,963870386016215063),(1515,1121531013363499184),(1516,1089954680828477532),(1517,8120893520),(1518,963872585039691799),(1519,69518842685763405895426071),(1520,11437499296285878313007),(1521,31131869213123432016953358),(1522,1630433370859986986),(1523,9150620988537844391975),(1524,133605092442262),(1525,133606300901577),(1526,133605092892873),(1527,12322888959833321889823),(1528,1396163716931960863),(1529,1396146124410445865),(1530,216198623187427350),(1531,157233317142550),(1532,4722659242686028103697),(1533,921139219441970303187357696050),(1534,747786514375139103323181146126),(1535,71938023085115898131243178),(1536,1094478076094898315),(1537,1099011913835569335),(1538,1067480120246591663),(1539,963817602411536399),(1540,14942425704639981224002),(1541,8781717635013583167658),(1542,15053106169082238533698),(1543,10847144907794660253719),(1544,307042075775561162292157562886),(1545,1914089222441812010),(1546,130845172359183),(1547,963856090553622614),(1548,70376865062929),(1549,108816532174561988472799270),(1550,7895909072372517560347),(1551,136904701247659),(1552,35738087718941),(1553,70377133318203),(1554,1121529913381920857),(1555,13208337187768711651403),(1556,8590688273),(1557,7895909095466691379217),(1559,1071953480082833423),(1560,1818799),(1561,106114684526737),(1562,4722641234886199042070),(1563,123314898163166909636870210),(1564,1139541563447943344),(1565,126456052375695),(1566,12550750365),(1567,4362567728),(1568,13430860056902564069418),(1569,1328616869145673762),(1570,1450049),(1571,1071953480082866191),(1572,122406174417886809864421391),(1574,70370824765457),(1575,4722780858017908998161),(1576,39548326135854458170274632960586555423),(1577,106394770402078996147732567),(1578,576508584750473230),(1580,1441222253865148433),(1582,8389140509),(1583,85770296336414),(1584,13208332681419566800943),(1585,15532622434706970304559),(1586,16711999677),(1587,136905171304593),(1588,391843407506825247),(1589,70370824732689),(1590,1288108114348269599),(1591,71937986155583004800901151),(1592,864786794557210646),(1593,9298275991628773589079),(1595,12322825909438941159438),(1596,576508586428194830),(1597,86446977144468479177711647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c244bc0d717ed 0x2eac30349a18702 0x2c6625b85489557 0x20f25dbc41d059a) (w 0x2334215483d82ee 0x17dc3e3863f0a42 0x17e44474c2d8be6 0x315e25687a69897)) (q (w 0x17e43f88c7b0561 0xa745d14c5b8aa2 0x24dc1f582789747 0x6ec1a04c758376) (w 0x1f9a63dc29d0683 0x226263ec17705ae 0xfac13b48998f6e 0xa743fc4c7f8a92))) (q (q (w 0x9e40da862c8ff3 0x32062a8829d0ff2 0xfac641c29d173d 0x4e4643cc81190b) (w 0x5d438b4c898aa2 0xef43f041758eaa 0x1f84466892e9917 0x2a6e54d814c919b)) (q (w 0x1b343034c8d8216 0x24bc3f883510812 0x1472647c54f0fca 0x171c3e381d50fbe) (w 0x9e4321863d032e 0x10141f584f70856 0xa742a885490a8a 0x31fe5d18c7e8fbf)))) (q (q (q (w 0x125e02e849711ed 0x2bda47bc07d0d69 0xa7413b82230ff2 0x32461de88cc8ff3) (w 0x1ba4303837d079d 0x1b141a7835306a2 0x7a435b86ad0d76 0x223c156842d03ce)) (q (w 0x15442f786390562 0xd5440b888e9927 0x1edc0a686ab192b 0xd544104c939926) (w 0x324c38486b5029a 0x324e01d84910216 0x281c26a833306bd 0x6d40dc8147192f))) (q (q (w 0x15446498b1104f2 0x51a649c29b122e 0x9e464981b9080a 0x57c082829b0246) (w 0x10b408589de820b 0x17dc3db863f029a 0x103c04489390bde 0x1db43c8870d0de6)) (q (w 0xec21189df8aa2 0x32240828153122e 0x82e176820a820b 0x1ae248ec7f11239) (w 0x108c3b68c938276 0xd442fe4c99922e 0x10b4086810f01c2 0x1edc31f814d029e))))) (q (q (q (q (w 0x17bc2fb83c50792 0x22449c840f0996 0x1e44386878f0de6 0x1e1c391876d0e96) (w 0x245c211810d8ef6 0x32240828c9902a6 0x108c3b641058076 0x16662cc85ee9933)) (q (w 0x320a64dc2051665 0x154425c82051872 0x16662cc82b09873 0x10ac5d58351186d) (w 0x18fc0a6895d085a 0x30de2f785f70f6e 0x181a64ec5510c59 0x15c264fc40d0812))) (q (q (w 0x321c0824ca1851a 0x157c3b6410584a2 0x7b403e85989947 0x1db40af870d0536) (w 0xec08288670d72 0x1a343c84ca59912 0x22413f85988d1b 0x1f4400d81d6994f)) (q (w 0xabc40885ef186e 0x327a61bc089194e 0x2b4087801b0ade 0x18fc0a681d712ba) (w 0x17bc2fb87b70fa2 0x22465382af1022 0x1edc31c895c8fa3 0x4bc545814d0c0a)))) (q (q (q (w 0x10242068089051a 0x329e5b98348825f 0x54c3798c390d19 0x219c644876d194a) (w 0x1f0a082c423020a 0x1da4072835505a2 0x1c7c3ad875f0d66 0x7b451a47c38e8a)) (q (w 0x1f0c4a686b10eae 0x1f0e48b838b0922 0x31e262ac49118a9 0x157c2488c551692) (w 0x75a644c38b18ab 0x171c1408c59012e 0x1efc3f285870bf2 0xd540f687f70a9e))) (q (q (w 0x1244380870f0d56 0xec644870701fa 0x2d542504097820a 0x157c04b458782ee) (w 0x1da462e86ec812f 0x2d544398b3896ab 0x10b4480876096ab 0x15c45f88c9f02ee)) (q (w 0xa3443b81e703d2 0xb443af875b0e3e 0x18e42ce857301ca 0xab404489b90f6e) (w 0x2244dc87b70bde 0x21de3a287070dda 0x24062a881e716b1 0x253437282830f7e)))))) (q (q (q (q (q (w 0x2240888a9a9913 0x21dc64487050dd6 0x157c0a9803b16aa 0x2a6e082838b012e) (w 0x532652c8671299 0x22414181111132 0xe2c65287450dd6 0xa0c4e14ca990ce)) (q (w 0x32a437287071957 0x2a6c433809702a6 0x1c2204bc1050076 0xec1aa807d18f2) (w 0x7ac0cc89069537 0x5b45fa824303b2 0xb3c16c847708d2 0x20645be834b0ee2))) (q (q (w 0x16742cf85730aea 0x1dbc2a880e51372 0x1f41aa876b0e42 0x1ad454d88670e12) (w 0x1d643a3838b0076 0x31c20ccc105012e 0x1c243a382d981ca 0x2c0c25c8c9a920f)) (q (w 0x2fc254dc4270696 0x2c0c23b846902da 0x2bbc54d8839059e 0x2064483891710ce) (w 0x260c2ce859f0ae6 0x54c37787090222 0x25c3a387590332 0x4141c5803b0aa2)))) (q (q (q (w 0x323c1db8606812f 0xd4c1a885771276 0x1cc463c87f7021e 0x2243af875b0e3e) (w 0x327a0ccc03b0e0e 0x1b34484842b06a6 0x31e2398c5770c7e 0x2cca483c285170e)) (q (w 0xa9c5cf4a9b9706 0x2fd61028b589707 0x1682647c251012d 0xbac51145a18222) (w 0x32a60cd8a769937 0x1cf2587cb0f0d65 0x18e426b82d70c1e 0x10ac32c846d08e6))) (q (q (w 0xa3409785a50a46 0x1cc4344885b0aa2 0x7a40f383bd0112 0x17dc15882ad025f) (w 0x2c3c0a986ed0e62 0x1d6c3af83bd0112 0x1a261c587670e3e 0x1cf624889070f7d)) (q (w 0x1b0c483c35518f1 0x9fc2a384f71916 0x1cf420d87bf0922 0x270c13f88cc8e7b) (w 0xef42ac86c5161f 0x57c39e81ed0d86 0xec64786890716 0x324437e415f820a))))) (q (q (q (q (w 0x1cf613f88730506 0x32b622484450a39 0x57c0a9873d1385 0x4141c5803b0d12) (w 0x3064355415f991e 0xe2c647815f0e2e 0x2dec3724689820a 0x57c383868902a6)) (q (w 0x32ac3724689820a 0x1a240f686ab02a6 0x57c082803b0e0e 0x1a26128886682bf) (w 0x1ad20afc09702be 0x1684377473d920e 0xec577873d02a6 0x4140af87590716))) (q (q (w 0x2b52082c15f0e12 0x1a24082415f896e 0x281c5564097812e 0x1544256849f01be) (w 0x25e2118096820b 0x1cf629a832313a5 0xf42483c3411745 0x9be1378ad5835a)) (q (w 0x241e11589070a91 0x6d400580350135 0x1b413c83e30356 0x17845f843e38536) (w 0x153c62d855f0a9e 0x6ac13c4b7b8abe 0x306603681449747 0x242262dc34f0149)))) (q (q (q (w 0x4fa105c34b0416 0x323e14d82790372 0x296a655c29b1745 0x6e40da8145140e) (w 0x154414d8b1104f2 0x46a0dcc0970246 0x17bc3db814d0092 0x204415780e301ba)) (q (w 0x2923f5c55f0fd6 0xd4012843d1262 0x20141f1898f059a 0x6b40da83e70832) (w 0x51406580c9045a 0x323c655827704f2 0x48c2a8829b00da 0x323e2af894c87c7))) (q (q (w 0x512657c6e91819 0x223c3624cb194b6 0x32ce3db85ef0abe 0x1d5a646c0891919) (w 0x20440728cb5853a 0x32ca408c27f0abe 0x9fc35489070522 0x1edc2f782ad111e)) (q (w 0x157c08583eb029a 0x103c40b4cb38112 0x31bc3758b491272 0x31be2af85510c8e) (w 0x8240f68ae50d61 0x16662af82770b32 0x17bc35887b71371 0x9fc40882ad03da))))))) (q (q (q (q (q (q (w 0x157c6598c6f0b32 0x82a2ccc03b0112 0x185c321840d0812 0x1bcc1aa8c4b192a) (w 0x16643bd87870d72 0xec044855f01fa 0x162a105c5190372 0x166613c81b50aa2)) (q (w 0x5dc13a8c1f0f45 0x1d5c5728bf10412 0x9fc0f38907026a 0x15cc2f782ad0562) (w 0xfac0a6859d0f6e 0x4d62af85510216 0x185e2af855118a1 0x1d5c48384130b31))) (q (q (w 0x22413b820915ca 0x1edc4dc8cb48b33 0x157c13f82ad0bde 0x22409a86170b32) (w 0x4d610581b90076 0x82c09a8c8713bd 0x4d60dc803b0abe 0x1f7a105cc8f0075)) (q (w 0x211c3aa807f0972 0x2242af85510416 0x1fe09a81b90076 0x1ae40f687d11929) (w 0x4343c786f31872 0x1fc3bd87870e46 0x6e401d855f026a 0xea086c25100ff)))) (q (q (q (w 0x157c6394135991a 0x82c24587428417 0x6e4086855f0aa2 0x122e39885f68417) (w 0x43409a87f90415 0x1f4461b410d80fe 0x30e435c420b8abe 0x1e3c346820b03da)) (q (w 0x1e1c39186f304a2 0x6e403f810d0ef6 0x71a03fc55f0076 0x8144f6410d84fe) (w 0xa9c60c41b98aa2 0x24241cf814e8417 0x1edc307863f0696 0x2942f785f7069e))) (q (q (w 0x9fc0de8107055a 0x1b42af81450282 0x41c20a8c66820f 0x4d401d80890aa2) (w 0xe2c01d80970f86 0x4d4105410780fe 0x25c083841b18aa 0x41e03f838b0076)) (q (w 0x4d620a80cb0281 0x82e153841f1631 0x1baa083c251020d 0x22443b8c890b42) (w 0xe2c2af803b16aa 0x41e128810700fe 0x16662af894d0e89 0x323c30bc5590ead))))) (q (q (q (q (w 0x16661c5803b0b32 0x1d54398c55f161d 0x16641c58b7b108e 0x157c61682b08b33) (w 0x1f0e45787a68e87 0xef42af82910b6d 0x16de2af82391386 0x1d0e3b4827f0e85)) (q (w 0x1d0c3f5848b055d 0x16dc2af8089077a 0x122e38f875b0ebe 0x1bb43a1c41b173d) (w 0x1c7c2af827f025e 0x4be3b4875f0eb6 0x18fc29189471211 0xab42f985f70f8e))) (q (q (w 0x16dc24581e7025e 0x1d6c3af8767077a 0x4be2af85510e3e 0x327462b88af116d) (w 0xa041428a850f5e 0x1e643c1855f04fe 0x270c01d81e70e56 0xec0978b2f0abe)) (q (w 0x16de0598c488917 0x1f841a883890c61 0x216c1de8c79125e 0xa1446687850f36) (w 0xef42af827f0506 0x4bc2458b390112 0x1fc1c581070b32 0x1634074407f8076)))) (q (q (q (w 0x1fe211807e81d3 0x90a083c5510751 0x2a242b4412f8bb6 0x8544d343a993de) (w 0x16360918a4a8917 0xb922ccc2090479 0x24b438a42e58aa2 0x134c1ed896c8bb7)) (q (w 0x1154236858b09ae 0x2514388817705ae 0x2f2438843db8aa2 0xf6c38a844118fa) (w 0x7b435581e70aa2 0x157c38986a10ca2 0x317c21443db8e0a 0x11b426b834f07c6))) (q (q (w 0xf6c38b83bd0a46 0x1fdc3ed863f0d06 0x79c2af85510e32 0x2d6438681ed0d56) (w 0xc921edc1e70aa2 0xf6c03f87190b1a 0xc9604b807f0e06 0x37c256835d164d)) (q (w 0x1c1c35583db064a 0x1c0c59781ed03ce 0x2e3204bc09700fe 0xd0413a432582ee) (w 0x154426983418376 0xf8e1de852287b7 0x115a214c55f1921 0x16b4542458b85ae)))))) (q (q (q (q (q (w 0x11b455d87f48b1b 0x1a0c49685230e2a 0x94438b83bd0fb6 0x1c340f3855f0aa2) (w 0x1fc59787070e32 0x2cbc03f8901012e 0x1c6204bcb3b0846 0x149c26845ad8ab2)) (q (w 0x29fc35784b90bef 0x10a41c547038aa2 0x16b4381871704ba 0x134a03fc09700fe) (w 0x2cec03f40978386 0x13bc5cc84f080ff 0x1fe211807e8853 0x1c0e2858c650d5d))) (q (q (w 0x11dc2568a6b1019 0x84c4988aac8f0b 0x1544564816d0372 0x12b43438b3308ee) (w 0x9be14e826e8373 0x2fbc630848303b1 0x18540bb870915de 0x19442a785c70fee)) (q (w 0x326439987730d42 0xd845d785de8fa3 0x142c10484ef0486 0x1f443b845df90aa) (w 0x1544577896a8fa3 0x1fdc30a87df8e12 0x1a84328854f0b8e 0x1fae64c87710e8e)))) (q (q (q (w 0x171c40c86510fbd 0x1f423efc62b0c4e 0x1fc3a387330fd6 0x19543f889b88fa3) (w 0x177c3ba843318c2 0x108c3b68b0301ca 0x1dc40bb870915de 0x10f43b98867122e)) (q (w 0x21844dc45df8e8e 0x1f7c1d284270942 0x108c3b68b0301ca 0x1d1c3b8870915de) (w 0x1fc39987d10bbe 0x1c2416c876c884f 0xb6603f84230e8e 0x2f222efc3610801))) (q (q (w 0x17840dc47d18aa2 0x10c410a84e10cf6 0x6e63c284f70fa2 0x11040dc826f0eb1) (w 0x219c38187750fa2 0x1d1c21382d9122e 0x9be12881b980fe 0x5e416cc3630bf9)) (q (w 0xe84186830b06a6 0x2fbc2508a630fce 0x1a8440c82d7077a 0x32641b1c82f0c4a) (w 0x1c843b7870915de 0x13ba213c7330ed6 0x18941d0836111ca 0xb5c3ed882f0d06))))) (q (q (q (q (w 0x10f42138775077a 0x1dc43b9826f0eee 0x109e03f8c9900fe 0x128435a834f020d) (w 0x1ccc350881916fa 0xfa42a447038ee2 0x109c577870287d3 0x1fc64c807f0e66)) (q (w 0x109c34481b8884f 0x75c0ca889e884f 0x1c2457780e303b2 0xb3c1d283a106ce) (w 0x11b4232846302da 0x18942e384fd0a46 0x20bc2a787e10d06 0x15443ba84410fb6))) (q (q (w 0x1a263b9876b0ede 0x13c4236824508c9 0x1f8434184f70a46 0x1aba232c5510fb6) (w 0x11b42a884b9145a 0x1f8434184f70a46 0x29645a747038fb6 0x191a3c2c5510ffe)) (q (w 0x1d641118c0307ea 0x11b42188aef0f0a 0x1f84291846509ee 0x1a0c46a85c70d12) (w 0xef43ed89630a9e 0x219c21381b90eda 0x1dcc399826f0eee 0x1de21fac42300fe)))) (q (q (q (w 0x1db41de892d0e06 0x1fc3ba877710ce 0x1192344c42304de 0x219c0dc876d077a) (w 0x10ec03f826f0eee 0x108c1fa84270d12 0x2240bb88a880ff 0x1c543a9879f0f4a)) (q (w 0x5dc5c241b98eca 0xfd6211803084df 0x1d8c3a88be10f39 0x119607283f4884f) (w 0x5dc56482410e0e 0x108c1b180308d13 0x1c743a487550112 0xd8e34487050e9a))) (q (q (w 0x1c443a78465177d 0x6e421383630ec2 0x20bc2a785730b8e 0xd8e1518ba08373) (w 0x992213c07f04a6 0x253438944658846 0x1d44211878b0d13 0x22c452c883c8e07)) (q (w 0x1bcc5cb87910112 0x11b42a8878f0e1a 0x1f6c3488c7d0846 0xadc0da83d08f0b) (w 0x1f7e14b81550fa3 0x23b40bb84530f0a 0x6e43818433105e 0x1fc01d842704a6)))))))) (q (q (q (q (q (q (q (w 0x6d423683da8e07 0x213427c83d10a3e 0x109c38187550eae 0x1fc12981b904ba) (w 0x6e601d87db0d06 0x24b41de84230f11 0x109c0dc87a10f46 0x1c520dcc07f04a6)) (q (w 0x904211878d01ca 0x1e7c0bb882f0ae6 0x6e601d81b90ea6 0x6e41edc25316b5) (w 0xc20dcc07f084e 0x109e3a884230d12 0x1c0e0aa841b1061 0x1bb421181990061))) (q (q (w 0x94c13f8ba08333 0x1c0c0cc821511be 0x66601d807f084e 0x1bac213c1110299) (w 0x1d1438280890e06 0x153c3f8807f0332 0x1a2413241998076 0x147a344c7510846)) (q (w 0x11923c2c717114e 0x2974236878501ca 0x1a0c2a88253177e 0x119641785730fb6) (w 0x22421189b904c9 0xec03f84650e0e 0x6e40cc854f0fe2 0x28c5a442658882)))) (q (q (q (w 0xb3c010834b069e 0x5b42358aff05ca 0x108c0ea81d903ce 0x1d14382819b0112) (w 0x171c40c868904ca 0x1fc2a8854f0d42 0x6640dc84410076 0xadc1298bba8147)) (q (w 0x2dac5ed41998532 0x1aac38b842306aa 0x9dc63d8af684cb 0x53413244658532) (w 0x1fc412984650216 0x6640ac84910a9e 0x666051803b00fe 0x1a2603f82950fa1))) (q (q (w 0x108c35c8c2b0f21 0x1a240ac81390f0b 0x66403f87df0aa2 0x253438a40a38146) (w 0x1a2655281d88333 0xec21181990f19 0x1e9a051c0a30ea6 0x2e820ccc7a9168e)) (q (w 0x22ec03147d1854a 0x1bf4200811111b2 0x289c18b87d11702 0x2bfc4608005000e) (w 0x394097816d118e 0x22410a84230062 0x21943aa8767115e 0x66401d855104a6))))) (q (q (q (q (w 0x6e4051855b0aae 0x2d6a031c07f0882 0x2d1c3d5412f8b96 0x1fc2ad812f00c6) (w 0x18e05181b90882 0x4bc1298c8508c9 0x11040dc80630146 0x224213406380fe)) (q (w 0x28e3b187130df2 0x2f9c3aa8bf10e2d 0xfd441785731916 0x26e4132412f89ee) (w 0x5d41de8bdb1692 0x153c3f884230062 0x6e60ac81758922 0x94c01d812f0851))) (q (q (w 0x4be03f8063087a 0x15dc38184270df9 0x219404481d90b8a 0x5dc3b387a7115e) (w 0x4bc43e855b10d2 0x4be01d807f04a6 0x1fc5a381b910d5 0x15d434441b98076)) (q (w 0x5344cd859f059e 0x1b0c43283550222 0x15443b386fd115e 0x99601d84910ab6) (w 0x664132850b0851 0x27da132c52d0ab6 0x754143830b03d6 0x15d41358b4f091a)))) (q (q (q (w 0x166c2cf85e511aa 0x1b0c4328111029a 0x1e6439586fd115e 0x94c01d84910ece) (w 0x5540ac82650862 0x6e42ad819910d6 0x14b4031807f025e 0x6d41f5891080c7)) (q (w 0x4be14c82b71062 0x80c25c8c971905 0x31d44e641b98aa2 0x5640dc41eb8532) (w 0x18e03f8063025e 0x1bf438b81111119 0x28c1f187670f5e 0x153c34185e50fe2))) (q (q (w 0x108c01887db12c6 0xa840e184d308da 0x15441298203056e 0x28e031803b00fe) (w 0x1f945c389651711 0x5d4129807e825f 0xec03f80a302b2 0x28e031807f07b6)) (q (w 0x1e120dcc9e300fd 0x5640aa825316b6 0x1fc0dc85510272 0x1c1a031c0a300c6) (w 0x108c35c40a38112 0x1fc12680628273 0x4145038b2880c7 0x12b44358159056a)))))) (q (q (q (q (q (w 0x103c34941058aa2 0x1c6437287170e2a 0x6e40448ca68373 0x22041a783090876) (w 0x41c0db888b1492 0x154412989ad0962 0x56410382b704fe 0x94c5ad81748373)) (q (w 0xec1298b5b0372 0x41603f8063020a 0x22020bac15913c5 0x12c41fb83d112fe) (w 0xa542a88a4d035a 0x1fc031820304a6 0x170c0ec4063820a 0x6e660e875c820b))) (q (q (w 0x18e03f824d00c5 0x280203fc433169d 0x35c3704265852a 0xf6e0dc8b74856b) (w 0x32721f1c0d71195 0x233415a43f58972 0x7240318089110a 0xa8c0e4806309d6)) (q (w 0x259c0f542b5849e 0x10145cf41eb8f1e 0x5343db86390856 0xad404481eb0372) (w 0x18c12784eb0546 0x23320dcc4230392 0x93c38b83cd0546 0x18c0dc86c903d7)))) (q (q (q (w 0xa943a141b98392 0xad60ab8a00854b 0x6e21fbc3cd0ecd 0xf3435341b9854a) (w 0x10ac21683550d86 0x168c44b8c9888cb 0x6e42e1c7090da6 0x1aaa0dcc1c900c6)) (q (w 0xad435345cb856a 0x1b8c1e687ae8d13 0xfde1fb86d08e07 0x28c421182b50d71) (w 0x1b8c44b87188e87 0x172c1f186888f0b 0x1d0c3f1842f06aa 0x13aa2e5c1c900c6))) (q (q (w 0xf6c38646898846 0x305c3c843db8846 0x1fc41ed47438846 0xf6e3a1842b0c86) (w 0x317c3e8c8970d8d 0x7240318785081e 0x1f7e20786fc8f0b 0x10ac3c2c5a30f09)) (q (w 0x172c1ed87e30fd7 0x93c0e480630d12 0x4e61aa81388b97 0x1fe637183bf0f21) (w 0x48c10185510cbd 0xd3c127813918a6 0x1f7c3d74139885e 0xad43c287428cbf))))) (q (q (q (q (w 0x18c344842b0272 0x1f8c12785cb0392 0x1a243f583da8273 0xa843f181c900c6) (w 0x4e609c824f052a 0x170a15ac3bf0db5 0x72403181b90272 0x6e61f186aa8273)) (q (w 0x30ca1edc3e30dc9 0xf6c0dc85c38406 0x1f8c207842f06aa 0x270431289be8373) (w 0x24ba1edc0d7105e 0x1fa45c841b98372 0x6e438c808910da 0x24bc20283da8373))) (q (q (w 0xf6e1548139077e 0x172e2a98b1d1739 0xd8a3c2c2951435 0x2a3c4c74363968e) (w 0x193e164864e8fbf 0x126428b839907f1 0x2a3a24ccafb09e6 0xb841f28a5b1346)) (q (w 0xecc1d78ab11702 0x182424c824717d2 0x145a123c3730aa6 0x14cc46f44998c9e) (w 0x13ac3c587e1125e 0x18263c8875d0f1e 0x18241b9849915cd 0x266421e8afb0412)))) (q (q (q (w 0x93c15481390fd2 0x91e12782468933 0xf6c304c0fd0931 0x1fae23083b28c9f) (w 0x20461fb89511611 0x1a61508069028d 0x172a426c2cb07c9 0xaa409c864f049e)) (q (w 0x216e06788ca8c9f 0x266243bc3550d81 0x1e32445c2a90272 0x1e443c784eb125a) (w 0xe541658ab8911b 0xecc1d782fb07ca 0x92c00480c1018a 0x4e43f448af94c2))) (q (q (w 0x253c36148b18552 0x21dc1ff892d0216 0x11942178405170e 0xc5c0e2809f0fc6) (w 0xf943e682c709b2 0x80c1d883b5071a 0x7c016802511e2 0x22c40c58acd000a)) (q (w 0x724445888d115e 0x216c12782a90272 0x9607e83db0c9e 0xb63b4819b0f51) (w 0xd5432f85c30d85 0x2dd20c5c7e5125e 0x6ec13c81c58216 0x1fdc1a7857709b2))))))) (q (q (q (q (q (q (w 0x80c14a818b17b6 0x3f442d888d159a 0x94458824f07b6 0x9615481390c9e) (w 0x62e31c83551619 0xd2c18d804b0bf9 0x5341d882cf069a 0x22406780d101a6)) (q (w 0xf2c1e383b51196 0x1cac3c180fd09d6 0x15dc30a83cd0f32 0xaa409c824f0fee) (w 0x20245934025804a 0xf9625c820309b2 0x2d1c151878f159a 0x193e27b86ae88cb))) (q (q (w 0x197e5a382a31486 0x2d1c56682a307c9 0x119432f85530982 0x4e42a984c110b6) (w 0xfbc4db43e58552 0x197e3ed889488cb 0x3f41ed83e50049 0xaa409c81b8804b)) (q (w 0x93c38b85db0c12 0x2ef20dcc0250e32 0x7ac01281b9079a 0x172c38a41b9804a) (w 0x1c641278717125a 0xf340dc82a90272 0x96012824f0e2e 0x24a413b81bb08c9)))) (q (q (q (w 0x7ae14c82230fea 0x9243f4843d06c6 0x4e40dc8025049e 0x31e424c40258552) (w 0x170c353807906aa 0x6e6012824d0d92 0x33c0ec816d115d 0x290c442819b0b8e)) (q (w 0x1e444586dd0a9e 0xaa409c85c30d4e 0x1b7c27c86d10d92 0x93437086e30372) (w 0x32a20dcc24f004a 0x91c27543db8516 0x1b7434986df125e 0x103c145811107b6))) (q (q (w 0x1b8c37081b90d8e 0x93412786c90da2 0xa9401282a90272 0x1b1c08889528373) (w 0x9436886c90372 0x91e21988b88373 0x1b820dcc24d0371 0xa961268025049e)) (q (w 0xf961b084051699 0x11965ce87850879 0x293426f84330db9 0x5341d7810b06c2) (w 0x1fdc2bb8885019e 0xed404489630cee 0x1b7c27c892d1486 0x4e445886db08ca))))) (q (q (q (q (w 0xa9428c81b90552 0xa9612680250dc6 0x7aa232c80b03a9 0x7120f5c553163a) (w 0x6ec3fb891b0aee 0xa6412781eb15ee 0x6e41548139054a 0x6e412686c88373)) (q (w 0x2d8c3c54025804a 0x1b441df875c8373 0x1b1c1df86f2838b 0x80c04b82b683d7) (w 0x2841828038812f 0xa843dd40398136 0xa8603e86c28137 0x1fba152c4231751))) (q (q (w 0x47c65543058472 0x12662608a64823f 0x2e6a2e5c4c51309 0x111c4e945db817a) (w 0x1e160b38b128c13 0x27da254c4470951 0x156c3ea4447888e 0x132e2ab84ca8f77)) (q (w 0x24ba3e6c3f104f1 0x156c4ae47d58aae 0x12ce18084b28fc7 0x223a3c2c4490f09) (w 0xa9c09947ef8aba 0x202e1aa83488267 0x193242dc3550941 0xb5c388464d8246)))) (q (q (q (w 0xfe41128b3c9117 0x2542446c4f507fa 0x2064250489581ae 0x22c65da877a915f) (w 0x2c5a45bc1b5056d 0x88400540bf817e 0x1d761de875c9173 0xea45dc003142d)) (q (w 0x233601288c79862 0x1c4246cc1f51359 0x1d8436d86f7112a 0x259437648e58f12) (w 0xef43c849018ed2 0x251621e8afa920f 0x7824a6c2cf1391 0xdcc1fc495d8352))) (q (q (w 0xdcc523888c92cf 0x25ae035833c911b 0x115a4b6c75d0ecd 0xd8416784e511f6) (w 0x10cc47dc3af0762 0x261607a885292ff 0x25124cdc0f51565 0x2de24a2c22312b6)) (q (w 0x3d4482495b850a 0x2a2c3df49a38442 0x24bc6068c090dd2 0xebc5288904935b) (w 0x1dd43b684f901e6 0x26fe1de83b50ef2 0x1d924bfc0f312fd 0x272627c82ad050a)))))) (q (q (q (q (q (w 0x31612580c514c1 0x2ec24e6c29d04f1 0x6ac4e649d3835e 0x9da4efc127139b) (w 0x49400549f79172 0xe2a516c127142f 0x290e1da83bd075e 0x1b22523c2d70741)) (q (w 0x204606780f31022 0x1b7436f84331279 0xc2418a836106e6 0x106c4e083ff07fa) (w 0x3cc40886c907ee 0x23543fb8577019e 0x2db249ec9630cee 0x9f2525c0cf1382))) (q (q (w 0xff2110c1b10442 0xa0c59c4a4d8836 0x296607a8be894a3 0x139252ec41b0df9) (w 0x2ee2532c16502ce 0x25fc3694aa58116 0x25fe3b887750ee6 0x33c44280731529)) (q (w 0x26fc3694ab18986 0x268c00549bf879a 0x886110800a9347 0xd3c45f893f1019) (w 0x24bc5ed87c7080a 0x6dc5d0493f905e 0x2ee43604ab391ae 0x2b362588aa89573)))) (q (q (q (w 0x2ddc34983c903a1 0x17bc142892d146a 0x180464d4ae58fb6 0x2ddc0f48a8b135a) (w 0x1f944978a35080e 0x25bc3ed85ef077a 0x17bc45e49ad8fee 0x26643b948bd8fb6)) (q (w 0x2c4e0db88d6961b 0x2b6e02e800915b5 0x1bba0f8c1f113ed 0x259449784ff07ca) (w 0x1dc43b9843307cb 0xe82594c8cd0eea 0x2d3428e8361089a 0x1bbc202868312de))) (q (q (w 0x24bc3ed87f707ca 0x1dd427c876d12ca 0x1dc459484bf148a 0xf96466877509f2) (w 0x26643b888250ee5 0x1b4c07983af06c2 0xed41de83cd0eda 0x1dd43bc84f907ca)) (q (w 0x178c13c43e5919a 0x16ac0f0444d80ba 0x27dc56d82788b57 0xf944fbc5e3104b) (w 0x101422683fe95b7 0x2b6c1f289a3125e 0x6bc02b85aa889b 0xff41ff83750016))))) (q (q (q (q (w 0x7c413f892f080a 0x2b6c1f2844d0986 0x14e40e887be889b 0x1e1c5cb8b7704fe) (w 0x241c41287230ef6 0x1a442f783c9077a 0x22b45d147bf8fb6 0x1f6c2f787bf1346)) (q (w 0x1efe22683e50076 0x10cc20289bb09fd 0x1e345cb878b0d26 0x21da412c9070f12) (w 0xffc20286990d26 0x6bc55285ab00ae 0x19e447d45ab8986 0x2ac44ddc43311da))) (q (q (w 0x1e8c3d687a9105e 0x2c0d785ab0e32 0x7c413f8825130a 0xef41da83e50f7e) (w 0xc5425141f1889a 0x7c43df82210362 0x91c3b941f1887e 0x24fc202867911aa)) (q (w 0x1dd4497882f12c6 0x7c4110cb0f0ee2 0x26ec4174247919a 0x1db43698b0d01e6) (w 0xf961da87710eea 0xf944fb89cd1345 0x233412383bd079a 0x24b20f8cc3103e2)))) (q (q (q (w 0x19e43ba8779137e 0x14cc38c4247905e 0x24bc5bc87e11196 0x2b0406787db0bde) (w 0x7c401d82470012 0x160c3d443e5919a 0x742226c92d005a 0x1d843d182ab16ee)) (q (w 0x1ca44d641d18e4a 0x74422687650f5a 0xe2c1d082b905d6 0x25bc2f787e5125e) (w 0x1f6c3418cad0fee 0xd8418483e50ffa 0x24bc20283fd07fe 0x23340f882470076))) (q (q (w 0xbac16b81d087cb 0xff41b083a10572 0x1a0c4b78405195a 0x1fdc49787e50bde) (w 0x113601d838b0fb6 0xff41ff837516a5 0x91c1f2844d12be 0x1d8a1f2c8cd03e2)) (q (w 0xa143b08765158a 0x2712226c9c90a72 0x3cc27f83b10a36 0x1eb43d486e30866) (w 0xd84202844d0f46 0x17bc1da840307fe 0x19e447687db0d22 0x2b943b144a3905e))))))))) (q (q (q (q (q (q (q (q (w 0x59415f84430866 0x1d920b2c56309be 0x110c0e8451b9846 0x146c26f8165057e) (w 0x17bc1e489c9089a 0x20bc33c87db0d22 0xb446d87a882cb 0xfda226c7a30f5a)) (q (w 0x10140798693050a 0x5941b083fd1486 0x128c184844d0a36 0xe2c1e6896311aa) (w 0x100a226c8cd077a 0xef41c5898516a6 0xc544e344a3876a 0xe2c4c2844d0016))) (q (q (w 0x10fc1f283b5077a 0x23340f882470076 0x1ec40542479862 0x79c51a87070d66) (w 0x15c02e8bb903c2 0x91a1f2c4c30612 0x1ef2110c8cd0442 0x2c56080f3127a)) (q (w 0x2042226c3b5130a 0xf341fe8a430836 0xe2a28dc3bd0716 0x8841de83cd089a) (w 0x30c412381f1119a 0x8864a2800a83e3 0xe2c16b81d11605 0x32b41d082eb0572)))) (q (q (q (w 0x1f942f7868312de 0xef43ed87f7125e 0x2c0a0e8c03b0716 0x2c1c58b9107ca) (w 0x1fdc30a896f0742 0x74446682210716 0xdcc110838b077a 0xff41ff836106f2)) (q (w 0x300a0e8c1f1119a 0x88413b837911ea 0x10544c742218446 0xebc2518811087a) (w 0xf342bb838b06e6 0x24bc3fb83b5077a 0x74420281f10442 0x88c56c41d1919a))) (q (q (w 0xe8445e8b028443 0xdcc3fb896f0716 0xff41b088cd0442 0xff41b9838b077a) (w 0x23340f881d10442 0xe2c1b9851a848f 0x1fdc4978577077a 0x7441108247080a)) (q (w 0x2a0e8c8cd03e2 0x103c37741f1824e 0x259437c42218ef2 0x21cc53b819b005a) (w 0x91e480892f0442 0x91c01d8aa5025d 0x4be08580590242 0x17bc11088730559))))) (q (q (q (q (w 0x4743ed8901125e 0x28b409782218016 0x1dcc1ed86ee848f 0x29da1edc7590ef2) (w 0x5943b4802d10e6 0x79c158416587b6 0xec261897f1396 0x19e4521836102ca)) (q (w 0x20bc52585ef11da 0xf341da810b0fb6 0x233402c83bd0716 0xef41c589850242) (w 0x261400583b5119a 0x91c1da83bd0716 0x1660e888cd145a 0x10fc0e888b3142d))) (q (q (w 0x8820b2c059097e 0x2a110c43f1166 0xed41de838b130a 0x12fc0b288b30442) (w 0x10fc0e888cd00b2 0x59651681d080b3 0x2682110c4c31209 0x22f46384247857a)) (q (w 0x1fc3ba43db819e 0x1fe3b987710eb2 0x30c446683db1581 0x30405d890487b7) (w 0x744497840507b6 0x16602c8c3102ca 0x26146188a4b1581 0xed41de83cd0716)))) (q (q (q (w 0x74408588cd00b2 0x7c40e8405982ca 0xef4097800a82cb 0x33c2f68220825f) (w 0x16c1fc83610746 0x24bc31284050016 0x74409783bd105e 0x5941c58553119a)) (q (w 0x30c27a412f919a 0x308436940c38182 0x24bc1e683f71612 0x2fb426c80f303ce) (w 0x230429e88f317d6 0xfe44468405082e 0x24a4005805b0242 0x2334097837315ce))) (q (q (w 0x74402c843d0186 0x4be1ca897480b3 0x2f3202cc99900b1 0x13c09a80a1006e) (w 0x7fc55280650116 0x4d61b382d8809f 0x27d20b2c31307f1 0xb9a0e8c2cb065e)) (q (w 0xdd446741f185fa 0x5960b288f885b3 0x8f2073c30501cd 0x2afc3d842fd841a) (w 0xc4e23b8a6e860b 0x13521bac2f90755 0x2f8c3a343959716 0xf6e3848aef0ee2)))))) (q (q (q (q (q (w 0x1b121f2c07b0d51 0x62c21643f780f6 0x4120c5c35500fa 0x12c426a410582ee) (w 0xd54627444d897e 0x146e05e861c8947 0x12622c1c1ff03c5 0x12fc50345ab83fe)) (q (w 0x156c3e145ed895a 0x134a3dec25d0c3b 0x5dc35847bf9716 0x4143a347c38d7a) (w 0x265a3fecaef0ee2 0x61c548480b86aa 0x209643085bc9023 0x2a7a446c0d517ed))) (q (q (w 0x22ce15681e704fe 0x1c42097c38f025d 0x2fda1c7c17717be 0x236e06a88cf906a) (w 0x2bca459c8b30561 0x2c9a480c29903fa 0x2d1c3d64905895a 0x78401d49298aae)) (q (w 0x2f540738704927b 0x24fe044886c81cf 0x251628588130e35 0x184616b86110699) (w 0x53a4afc837074d 0x27442cd497f80f6 0x265e0b6887e930b 0x181a4a6c94d0695)))) (q (q (q (w 0x11024d0c3c70796 0x20440ef8aff0352 0x1c524d1c4c903ee 0x12ec4b549ad8112) (w 0x26ee430834a92d7 0x15ba4dfc423075d 0x12c2b749c581a2 0x271e2168349181a)) (q (w 0x2a524cdc4231335 0x6440a749c98986 0x2d42fe419180f2 0x13044a145fd8702) (w 0x273625c8aa09287 0x208a4e8c5111311 0x12c45994823881e 0x3fc055814a93eb))) (q (q (w 0x245ca40ab81a2 0x285e0cd897293ef 0x292e2ce857317e1 0x24a62ad89290f55) (w 0x12d410981bd07d1 0x22c2ca42138aa2 0x2fe09280be8117 0x154a1f4c0590eed)) (q (w 0x61423544b59136 0x17de2a885f688d7 0x7e401d88f70ffd 0x10d45938a0703ce) (w 0x151428885510bee 0x226e3ac8867122e 0x18542118b7d0ed9 0x118c44d87710b8a))))) (q (q (q (q (w 0x1ad417c84410ee6 0xec2888303086a 0x17dc5938a0703f2 0x154448b88670a8a) (w 0x15445938a070426 0x219c48b8b1f122e 0x84c1f58c808427 0x2cd2109c9170a92)) (q (w 0x84c2a881bd140e 0x6f42698527122e 0x84e43382130aa2 0x84a2fbc35d15b9) (w 0x4444ac42138abe 0x12e4109489b842a 0x10cc3d34213922e 0x2a460d489c894df))) (q (q (w 0x2a560fc8abb1391 0x26ee03d89bb12fd 0x1dcc3ba85d90e8d 0x157c3b7876b0ee2) (w 0x245c14e85448bb3 0x2a962af87709543 0x1fa558c55f0ee5 0x157c3a3407f8abe)) (q (w 0x2afe2af87749577 0x12aa562c14d1035 0x67c6084adb8cd2 0x2b762af876e833f) (w 0x273a572c2130aa5 0x5c0b082bd06ce 0x74c1d089910106 0x171c31288ed0ffe)))) (q (q (q (w 0x66c03f86670cc6 0x97456e88670a32 0xb5c5588abf0866 0x14f452a407f954a) (w 0x12e448b40838a16 0x42c5e5814c83a7 0x14a455043678412 0x2c7a4e7c1d310ce)) (q (w 0x273c415807f037a 0x328c0e984d903ce 0x245c174830707aa 0x12fc2608867076a) (w 0x1fe57284c30076 0x14a448b88c1126d 0x150a03fc07f10ce 0x136429283071086))) (q (q (w 0x1fc252891510ce 0x6f42a241d3922e 0x157c47b4307922e 0x74c29483069087) (w 0x1fe433807f094a 0x74e03f84cd15c9 0xd6c1c68a0911f1 0x245c1098307886a)) (q (w 0x2b1247bc07f0f66 0x10cc26f867b0fe2 0x2ac41b0810b09ee 0x28cc1fc8a7d0a86) (w 0xd7c19a8aad0426 0x245c17b871b157e 0x2a9421f867b90ce 0xd7c38d83351666))))))) (q (q (q (q (q (q (w 0x245c0e988f705ee 0x1fc18087b310ce 0x74c183884283a7 0x1fc3d989170426) (w 0x7e40af84d283a7 0x130c47b835f066a 0x1ecc18081d30076 0x1fe48b886700fe)) (q (w 0x90a0afc81f03b1 0x35c4dd41d3842a 0x26245ae852a8603 0xec421867a860f) (w 0x2a9426c84d30986 0x152463281bd087e 0x217c163841714da 0x1c6e48b886700fe))) (q (q (w 0xd2229fc53f0a55 0xc2408586138c26 0x1ad2421c3f91546 0x224463455f8abe) (w 0x136247bc2131036 0x11f41028915845e 0x219c20b8413059a 0x20aa4ddc91700fe)) (q (w 0x219c28c83d10bb2 0x23ec3e886f28bb3 0x44433b88ed0aee 0x16fc2e085c5019e) (w 0x66c3ff819108ca 0x10cc47b807f0426 0x9d41b382788323 0x176412881911056)))) (q (q (q (w 0x14fc0da86af09ee 0xec3f48aa50866 0x106c40d88f70426 0x217c4068ab1157e) (w 0xb3423e891503ce 0x1fc43384170826 0x64648b89bb0abe 0x644261822f15bd)) (q (w 0x105c20982cd08fa 0x64648b886700fe 0x33c07288091945 0x206c1098177119e) (w 0xc0616b8300845f 0x33c1b0898512fd 0xc0465183b10756 0x8bc55d8251103a))) (q (q (w 0x130c552803b0866 0x17b42698b331562 0x217c55f881b0426 0x14ac27b82f9122e) (w 0x11f41a7835d0abe 0x154a117c07f10ce 0x14ac29e822f099a 0x104c166847d0322)) (q (w 0x219c03f8213082e 0x266452a4191922e 0x84c16382c9128a 0x1fc4338191122e) (w 0x12e438d82cc8603 0x219c48b852b0a22 0x17dc33d436780fe 0x11dc2678aa5087e))))) (q (q (q (q (w 0xc04421873906ce 0x64410988f710ce 0xe6c1a7881b122e 0x203425b80828827) (w 0x26244e884770d0e 0xc2408586a48107 0x215a266c3f91546 0x24741ff44cf895a)) (q (w 0x184422883090caa 0x10fc2678ab10866 0x11b42668739157e 0x2a9416b830106ce) (w 0x1fc1cd84130106 0x64410988f710ce 0x297a041c81b122e 0x2d741b682cd0a4e))) (q (q (w 0x1fc0c8836708ee 0x1fe48b821310ce 0x15240de822f09b1 0x219c03f847d0972) (w 0x20c6518191122e 0x20e03c814c80ff 0x2ff43b0883d0e89 0x130c0fc8af28323)) (q (w 0x8be5e184e08427 0xf42180c4050859 0x6c44594367892a 0x261c17c84628827) (w 0x15440fa81e288c7 0x1b1c06b897e892b 0x223c209803a899b 0x532209c2a900fe)))) (q (q (q (w 0x27b2267c70d1452 0x6c40fc81df08b6 0xe2c126803088b7 0x814052453d8246) (w 0x157e09180308a7f 0x2a0a0c0c90281 0x1b409f80c91746 0x54c29e80310536)) (q (w 0x4fe036813e8b8b 0x32c03684350139 0x171401a813f02a6 0x54c29e80310536) (w 0xa6c0a9813e8a7b 0xd3c29f413f8062 0x79c21a80a48a7f 0x14fc21686430f82))) (q (q (w 0x2c6c005453f806a 0x170c03f876d0a7e 0x3240368145080a 0x14f42af813f0196) (w 0x4fe01881530536 0x2a7a29ec29704f1 0x14fe0d2829503ea 0x1bca2afcc650425)) (q (w 0x1fc14d829d0d1a 0x171601882950eda 0x1db22ecc1a50075 0x30ec0ef4611935e) (w 0x1944350467b83c2 0x1c3407388ce8d1b 0x39c120471b8e96 0x2bc2b547d18bc2)))))) (q (q (q (q (q (w 0x42c0a6870c8ad7 0x202626189008fff 0x6544ea481b8062 0x20ae0d288b2903b) (w 0xc426187db0bde 0x206e40d876d0ab6 0x1db401884c31055 0x2d1c03f87db0bde)) (q (w 0x2e3a40dc81b0f1e 0x20ae3c784770986 0x130c2948a3713d5 0x20ae40d882b0f1e) (w 0x210e2618c0b09a5 0x79c0fe88030ed9 0x147c3e488b290af 0x210c14a846d0eda))) (q (q (w 0x130c0188857153e 0x2e5c0d287910aaa 0x1f2640d80311056 0x7f440dc4c30cf5) (w 0x69440d482b834a 0x1fc3b688a510af 0xc441587c90062 0x116c21f47c98f92)) (q (w 0xc43e484410986 0x1f263da803088b7 0x13440f3846d0f95 0x6b43e447cb89aa) (w 0x133a3e4c4410062 0x2b54220482b8216 0x219e01882950062 0x46a47bc1230801)))) (q (q (q (w 0x36c2678095007e 0x2fe43db858501c2 0x1c3451485ef0bea 0x4fc35c81ed0fde) (w 0x1dec39187bb16be 0x116c39b803104ba 0x219c3b6874b00fe 0x208c37987c9172e)) (q (w 0x219c3b68791069e 0x1f2a01fc7c9172e 0x2c745cb803f0962 0x219c3b6807f0882) (w 0x20ac13d403f8f92 0x6b422d87370062 0x1edc33a84e10412 0x1e3435c84130bde))) (q (q (w 0x1db42208b1d0862 0x104e01888671142 0x104c10283671665 0x219c4508441087e) (w 0xd9e01f878f0062 0x324c1028b431285 0xd9c27b8989076a 0x116c39b803f0f1e)) (q (w 0x219c3b6807f087e 0xd9e3748b78807f 0x1bcc09f86d71342 0x1c8c3c3840b081e) (w 0x22b42a344138ef6 0x328464f44cf8a22 0x1f8c156813f0de6 0x1e44267878f09d6))))) (q (q (q (q (w 0x1c8c3c381e90826 0x101421a87370ef6 0x1f6c31c85ef135e 0x116c1a787e50d32) (w 0x1bcc09180988827 0x1db41b18791081e 0xc434c84050826 0x28ec2004099869e)) (q (w 0x1bcc14b812304ee 0xbdc34c8405081e 0xd241848791069e 0x1fdc30a86b900fa) (w 0x2cba209c363069e 0x104c3b684cf83da 0x1cdc01880990d72 0x2e5c319441388b6))) (q (q (w 0x17d60d680308b0b 0x2922319cb4b09ad 0xd0201fc03f0bea 0x104c10184d50386) (w 0x12e426a43418062 0x1db420988a50beb 0x218c3c746758682 0x1d2c236858504de)) (q (w 0x1a8432887370f1a 0x1db433a863308b6 0xfc3c5854f0682 0x1a34137403f8826) (w 0xf421a0c78d0f16 0x129424381970386 0x1e243c584330062 0x1a84332878d0982)))) (q (q (q (w 0x1db2209c03f097e 0x13640f382030562 0x1e241a0846d0826 0x17bc3a587370982) (w 0xfc22d84bf0fb6 0x1f410286b88683 0x1ffc1ff4413907a 0x246c16484208b0b)) (q (w 0x20ac1998a7d0a7a 0x7b4184876d0b0a 0x4140eb8349032e 0xd3c04c86b900fa) (w 0x171c3f886150682 0x1e240bb854f0fee 0xc401f85510982 0xfe22d87370e96))) (q (q (w 0x1e445a3855b0f1d 0xfe01f807f0aae 0x128c070830b1555 0xf243c588cf0316) (w 0x1f4c0bb84bf078a 0x1fa42ad87891102 0x101435c86f30e1a 0x1cdc0ac815500c6)) (q (w 0x80c12c89b709ee 0x12e4357821313c6 0x1d2c3bd87230f0e 0x2d1c3c780310532) (w 0x1ae440b87ee80fb 0x1f2c202834f086a 0xfbc27a40998a92 0x10d426c418b84ee)))))))) (q (q (q (q (q (q (w 0x79c35c846d0683 0x1a0c158888f0a3e 0x82411e85d70bde 0x2c743c481770316) (w 0x1cdc3c780990982 0x2c7c2a484f70a1e 0xa7425c86af0426 0x1fc018803f0e96)) (q (w 0x174203ec07d0eda 0x2bc10f84390bfe 0x5dc11e824108a6 0x116e62e87908133) (w 0x8f41048ba50209 0x1fca287c1770ae6 0x17042ce81d91056 0x1fa43c481770a1e))) (q (q (w 0x1ae439b806300f2 0x155c3a581590426 0xc42e2807d0f22 0x171415b870d04b2) (w 0x1db403e845a8a1f 0x1ae433987ee88b7 0x155c22d86f3027e 0x116e3b6807d0f22)) (q (w 0x270444285b712f5 0x14f65bb82b11516 0x10c00b85030d01 0x53c11f82410a3e) (w 0x1edc2eb87c70296 0x39c29e85ef0be6 0x1d2c3bd87230f0e 0x155c01f84db04ba)))) (q (q (q (w 0x11b4018807d0f22 0x116c386876d0f1e 0x84c01d445b8f1e 0xc4287845b0a07) (w 0x2a14158450f8b8a 0x87c32a85cf0bf2 0x90411e80af0132 0x10c4289409982ee)) (q (w 0xab40d68a490bde 0x10e210fc557051e 0x17bc22982b10b1a 0x2642ee85d70ca2) (w 0x9743918787043e 0x218c24081770aae 0x1f43c8846d0a1e 0xc43a5803f09b6))) (q (q (w 0xf3c19b81c68133 0x143416681ad0962 0x94c3e8421f897e 0x10c43b684530caa) (w 0xfc10f83f30132 0x11f42e2846d0062 0x143c431874b02ee 0x1d2c2cc84f08133)) (q (w 0x153c2f08527007e 0x1d2c0bb8099087a 0x11dc03e87910aae 0xc4281850f10c6) (w 0x104c39b40998b8a 0x155c3a5886303f2 0x2640f3807d0f22 0x264101845a843f))))) (q (q (q (q (w 0x7f4308421f843e 0x2640f3821f0076 0x26603e87910aae 0x1f43c885571149) (w 0x87c101876c843f 0x1e442ab80b8843f 0x8243a5817700fa 0x4fe09f871a8173)) (q (w 0x1f43c885570a9d 0x7b451481d6866f 0x1d2c0bb813f0d72 0x24e4379413f8b8e) (w 0x1f43c8876d027e 0x1c6a09fc3370bf2 0xc43a5817702ea 0x65c60381d8879f))) (q (q (w 0xf3c35c882b04fa 0xcdc2e387f1027e 0x2e43a581770062 0x1fc441582788173) (w 0x155c0dd81c30a9e 0x134c018807d0f22 0x26405c87890982 0x23da09fc091043e)) (q (w 0x1214379830906e2 0x1a643328405081e 0x172c218878b0d42 0x1ae424c843508c6) (w 0x135c252834f027e 0x2e43c484c109a6 0x1f43c88557007e 0xfe10f80990062)))) (q (q (q (w 0x87c04c81a51085 0xc6018803f0e6e 0xfe1db83bb0c0d 0x1f62f786831291) (w 0x20a204ccb470ead 0xb5c4b040b98aae 0x3c11a889c827f 0xac405580ff0326)) (q (w 0x1a72007c14f0202 0xd6442740ab89f2 0x2cf41fe40ff86ae 0x10cc4c8410187f2) (w 0x3e00782ac843f 0x19dc11ac07f12c5 0x5b43df433789c2 0x12e4440435788da))) (q (q (w 0xf3e10a897286b3 0x7d40d2829517fd 0x12143bf44138aa2 0xdaa21cc2bb057e) (w 0xe9e1d283a706fe 0x240928671162d 0x13c620d8bac88b7 0x21fa084c1530211)) (q (w 0x257c4dc450380f2 0x1ecc0a8450f81ca 0x144e0fc8afc82a3 0x24fa117c433045d) (w 0x1fe43c886e31722 0x2dc41d1453d8e32 0x16164178625125e 0x144a2c6c56f007d)))))) (q (q (q (q (q (w 0x29d407d41af835e 0x1fc3fb40fb941e 0x16de0d581c68b33 0x17165fb886113b1) (w 0x1c54388887b066d 0x140338038866f 0x1fc4e181388073 0x9e413f824f0076)) (q (w 0x16ba033c05500a6 0x175e0d585af837a 0x1ac02f82710b6d 0xe41af8aad0976) (w 0x19c25985d702ba 0x944127811f0356 0x49c58840398446 0xe42d7855109aa))) (q (q (w 0x9140d740398356 0x1fc09c40398072 0xec5ad802480bf 0xd8a033c413049e) (w 0x31fa033c0670446 0x945ad8067052a 0x19e209803b049e 0xfd2035c55b0fa5)) (q (w 0x4e60fa811f8546 0x1a2444a87d715c5 0x1c5c211878f0dc2 0x35c3ec41ab849a) (w 0x1b84344835500f6 0x23640ab81550d86 0x1c5c3c781ab0dfa 0x19c3b387af0846)))) (q (q (q (w 0x1a220d5c13916b6 0x4e45ad892f049a 0x145c2f58400835f 0x89412584f30176) (w 0x1f1c4d4435f86f2 0x9c437846d0a46 0xd7c4d143f58aa2 0xfd4005808f0846)) (q (w 0x6a45b38c05080a 0x12540fa855103be 0xd7e1268689030a 0x6bc1af8acd0879) (w 0xfd609c8b5b0356 0xdea209c5511101 0x56c57d80690726 0x104c0e182b7048a))) (q (q (w 0x2d9c4fb80570802 0x10140fa85510012 0x1a609c824d0846 0x23c0c18b311101) (w 0xfd40fa855100d2 0x2d6c0d581af06be 0x2d6c3fb40698272 0x56e2bb824f0272)) (q (w 0x1da437f84270e31 0xdee2a889dc848b 0x12540f081bb1725 0x7d42a880690727) (w 0x21b43634069849e 0x91416b840f18be 0x1a42e1874311ca 0xd7c12686890846))))) (q (q (q (w 0x4e40d78b5b0356 0x19e127806702b6 0x93c03380730725 0x1682033c1f50aa2) (w 0x80c08f406980e6 0x19c01d802516b6 0x155c38c4025849e 0x2bfc5698a9880cf)) (q (w 0xe9208fc1850992 0x233209cc3bf01b2 0x156c361415b96b6 0x12e40c585488357) (w 0x2a0c5c223053a 0x8bc3ba41af8bb6 0x8be03f87730ee2 0x2bd2197c32f0a91))) (w 0x105c513435f84e6 0xb242888b448727 0x104e1de842a87eb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(7,29233222134318968871025431756740193178861325959178),(18,14966857911),(22,9298212957725321977899),(24,14362787926),(28,76171514118675878886400139),(29,1425454),(30,309515235402071392051897032733),(31,15052993573043837698114),(32,106114617417881),(39,52896408273393427611263115),(44,74961887318280646809354361),(47,1004408282301333551),(48,5760867891106229390695962069041162),(49,14966702233),(51,16912490526),(52,644085119417835549),(53,66528238862424),(62,15201189087805314891841),(63,1572993),(65,1288055334031802385),(69,1071959527396614283),(75,130857454543008),(76,1121502422302162998),(77,12953321629),(81,102258474082319),(84,129758144364720),(85,4722929499351238410332),(92,8389263389),(95,8634076128427818246282),(97,133605830647955),(98,8929174493463661822102),(111,139103993200816),(115,117659959230487),(116,118477903405421912725274630),(125,9187455941986816770182),(127,14315123807346273828881),(128,8191345276106266869906),(130,4722830383870988599310),(131,129207583244433),(132,65289410557456870878118033),(134,1062946280492335165),(141,163425615864559321056148537350),(143,1040455773099319471),(151,8486502194534135013576),(153,139104194265245),(154,19109680895795185690677187267669344262),(155,118211594469526),(156,1540278906014588953),(157,70373106638865),(159,576517383058546710),(160,66496823744058005826723980),(168,130856716542128),(173,1135043460438958263),(175,1508731716511252494),(178,1053964373361049739),(181,1819509228529057826),(186,106115422691473),(190,30225064172451068354248720),(191,10847144907794660253702),(192,10847144912192706764806),(196,71939609680754869359984774),(197,1139544311555645623),(200,6125867125761287662362824324538382),(204,1053948423999258730),(207,20605244982255134494965230216925036550),(208,1342130966160039946),(209,1342130966965346314),(211,8965941876972687024262),(213,136349106577424),(215,846779544417419398),(220,1053959970750283865),(226,963872585039945786),(232,8929291606847666176205),(233,11437499272096353927190),(245,963856092365529116),(248,128108541304966),(261,16980222109),(265,12617998511),(269,11289668611578937106450),(270,11289920813158069854226),(271,7302553858654747506415458362916934),(272,8818579595764721434758),(277,1139547611231649980),(279,73148646198845036336513074),(282,3408064),(290,10552672619533012271118),(291,37480390175748646505087004),(292,9335169523210190807223),(306,106115422748817),(311,108203104088588605979025455),(329,307039355139028688265290203164),(336,1116971880478531599),(338,133605160050823),(341,1441220604597854256),(346,1035911484024758359),(354,14794739153262386675778),(360,70374583246870),(361,8276050094276458866467115763253258),(364,999920077985243283),(366,1094492920508293259),(370,8523413698179507732623),(379,14295900304),(382,1396179110094872614),(384,193528878596176),(386,8966158070098450612428),(387,9187577549076723065042),(391,1486246156249423882),(393,9187550532427432272086),(402,13208337187767973240879),(407,1139531665762771132),(411,73148646198845036336398366),(416,1062977069636780177),(427,1071953480082333735),(428,1139547061140373680),(431,8781501462231469383835),(433,16980525249),(435,123624471534807940591845410),(436,1522263958689046546),(437,1522279351851835410),(442,8191327264458147504329),(445,129757338796113),(453,117660630597718),(455,8486186851289478258711),(457,139104865894605),(458,1071971072336060582),(467,103375628089502813068115986),(468,435582699335138179984660135717740298330118),(470,123615100178952993743429638),(487,4722884429266077171738),(488,1089974476467519658),(491,119311441690777),(493,69520318997255801788555286),(496,136354006220952),(497,576508584213602329),(498,702640708787601423),(500,614087780911395617997314850880),(502,1071985919098724522),(505,1099011915513610422),(506,139104932765884),(507,1134986279256317967),(521,1585337445699518551),(526,139103053611165),(531,1288061931101593614),(532,1099011914909302966),(538,14228791441),(539,194621209362531),(540,199027308986435),(547,4575283464424284028962),(550,15772287152),(556,133606300901530),(557,128657760149651),(561,8781695141208057888977),(562,1771099123350428139534),(565,8781690634857772146863),(569,1621353597059530792),(570,1621361843598065704),(575,1117022463920242864),(581,4722884429816101527578),(584,9664061455),(587,15906463915),(588,127007083331729),(589,1139547611231625431),(592,1504258906229702670),(593,576511331918888977),(596,4021867631414115368994),(597,200119438647372),(602,15235530927),(613,68725382848541),(614,86443952171191957568323601),(615,4362461201),(629,136353804386393),(632,1139532765072941213),(639,576524531696156754),(641,1771099121151404851217),(643,931043344366755122988932988980),(644,13724936103172250435636),(647,3210102802481504575502),(649,11745444006),(650,138554908754131),(653,12483715223),(663,18582440459704435528984244091176461033486212819231736527986760),(669,6288294709540321106910483858055195),(670,9298194958721854963759),(671,130854837248175),(672,1139541562441048240),(677,76473708738656327737770163),(678,576519582752784426),(679,3539072),(684,8389140539),(687,136904701337775),(688,14351864145614343323654),(689,13651153631026661179442),(690,14499438098204019736582),(691,14647012050793696149510),(692,1747451634491129890),(693,282280554242613596177530372119),(694,14942159955973048975366),(695,15089733908562725388294),(696,1842027226665910306),(697,3449143),(698,3481903),(699,3514655),(700,3547451),(701,91583030719802834134753294),(703,891425031574011810672575963208),(705,1071952929722867854),(706,8191047993444306444310),(707,31133049948863736691679246),(708,3547409),(709,1612345298024849446),(710,2028461339989100619057313886584838),(711,11585037196439035723823),(712,3547417),(713,1734183115005848895502),(714,1071959527396614286),(715,3514653),(716,3506368),(721,2351232),(722,1769969632627982370),(723,1787984031137464354),(724,100059182391311),(725,127007083323537),(726,138542827659294),(728,3186983),(732,3186987),(734,1288059732078305294),(737,12953297041),(738,333304858486759446),(739,3547439),(741,8966176093294126874824),(743,3186995),(746,3350835),(748,12550758446),(751,120959836307539),(752,3547447),(753,12684623937),(754,3416379),(755,492749472505919006510441782560104900788258),(756,13208332681418425950255),(758,139103993143472),(760,163425615864572832405390508047),(762,139104194527408),(763,1139547610761797777),(764,3547457),(765,14647165200672710262850),(766,16617236416925606785221221818539524102),(768,3318099),(769,3318109),(770,14942313105852063088706),(771,15052993570294320398402),(772,4021867635813772755010),(774,123323642009937538569273382),(775,3383631),(777,360328654200455182),(778,3514703),(779,1135007166018052150),(780,3187027),(782,9150639005139001679915),(784,3383639),(785,1441222257891876923),(786,3449175),(788,6493974576207536177288),(790,1139541563447673008),(792,307039356319737415769300418588),(795,1441222253865295901),(797,3121505),(799,3514721),(800,299613227610234533880162320418),(802,133603213631642),(803,12550815898),(806,106115422896285),(807,16980082805),(808,3481959),(815,70376865202264),(816,2973999),(818,3481963),(827,3416435),(828,3449203),(829,8781686107067412504746),(834,157232243359761),(835,136905037242576),(839,133605831188693),(841,563016481593065532),(842,133605831123122),(844,8590688336),(845,1139547611231781064),(847,9150648039280050045128),(848,3473536),(849,1139547610761756872),(850,333304857412976654),(855,16980541628),(870,1012721393541574235948121825294),(884,123617277192009961460531234),(897,1135043455740772441),(920,139096341807169),(924,1139547611231576264),(925,13651153627726985224245),(926,517250467903347457704092858406200857395266),(929,1135029712113606742),(942,963872582959571002),(962,4612231018310575874088),(984,133605160050886),(985,14832836817),(986,1139543759182545066),(987,3383583),(988,2629919),(990,9150638998538911440939),(992,238052857880624),(993,8486322008206566809616),(994,7261399774850256148311888378511394),(995,3449209),(998,995407130697097386),(999,1094503917638443206),(1002,8389361752),(1005,3383424),(1006,38690090808156164995727385),(1007,9298276039463033053394),(1008,70376865300568),(1009,23623311433),(1010,8590655568),(1011,4722884455657577693222),(1012,1892574),(1013,69823841904471627846181014),(1014,119311240405195),(1016,3547423),(1018,1094478076094898346),(1019,3506304),(1020,1135024764043100249),(1021,108205613165563492789141574),(1022,69520318997290987234385962),(1024,70376865062992),(1025,8120705072),(1026,1094477525801844870),(1027,14020088512500382261301),(1028,139101174456495),(1029,576511334804611089),(1030,139103993397456),(1031,1139541563380875466),(1032,8781690607368437637255),(1033,136905573990601),(1034,3394597262067853819933),(1036,3481935),(1037,1035927981665935530),(1038,31738066351074601230278690),(1039,2744623),(1040,157788509274192),(1042,1508736113819459598),(1043,10537361542),(1046,247613398103517356856889901090),(1047,3440768),(1048,139102986444960),(1049,176475307655190),(1050,157783609884694),(1051,2810143),(1052,3247018808627060531226),(1053,2547999),(1054,4722830383871055749134),(1055,139101174358176),(1056,1040432131183337622),(1058,136345415245854),(1059,1117010367546597430),(1060,4722762847470978908182),(1061,3416445),(1062,1117012018358452376),(1063,14315123807345938333762),(1064,1139516821147631770),(1065,999917878961684627),(1066,1139547611231699122),(1067,1035930730847666351),(1068,576511335207616526),(1069,1504258906229186574),(1070,1135044010932404326),(1071,1139547611231748312),(1074,16644055070),(1076,136351656714294),(1077,16980123808),(1078,3247018808625449869326),(1079,1044962120432017583),(1080,1040432130981970062),(1081,1134992872366907451),(1082,8929061886975671803965),(1083,133050571571281),(1084,1053905541636317214),(1086,136354877939814),(1088,1117023565311164592),(1089,1035930179346415643),(1090,70370824732686),(1091,1071987015254663207),(1092,1058466872805515403),(1093,126449676247070),(1094,1288059733152096281),(1096,130853695758441),(1097,103366643761203),(1098,10551929455767118389273),(1099,1288077325338140697),(1100,157788509052988),(1101,4243142982560062365725),(1103,2170465435547780508135207559380998),(1105,13872528070710057959509),(1107,1135043453391888414),(1108,11142315338119445266446),(1109,1396172513025081391),(1111,1914086472320417806),(1112,188030850195478),(1113,96722847061618768718331969),(1114,1071986467377905808),(1115,106115489947808),(1116,842273747645841542),(1117,1338782651207984607975840436797446),(1118,9335043363591919697985),(1119,139104597401820),(1120,16980353224),(1121,1139532765609935048),(1122,136355885498585),(1123,1818670),(1124,289708195511483158092864307218),(1125,70371898548246),(1126,122058744193152),(1128,130854568714382),(1129,11585073225236054728730),(1130,3416427),(1131,139103993348266),(1133,247723820579020825),(1134,1071985915743035558),(1135,4722848401019082522671),(1136,129757875871910),(1137,13208413748962376736809),(1139,1396163716932059167),(1140,1139544860908855483),(1141,133605092835482),(1142,3449191),(1143,7084252354570109820987),(1144,999917328870465671),(1145,8191349782456284315798),(1146,136355885326525),(1148,1053964373361049804),(1150,9298280542513307254996),(1151,8634112159971199967296),(1153,1612380482799722566),(1154,139103993135292),(1155,1135024762164027481),(1156,193519952724033),(1157,7121163874714264961163),(1158,1094477526070509718),(1159,1094477526070542490),(1160,106115422830746),(1161,129757943038001),(1162,76473745614130626738913456),(1164,1094496769738989718),(1165,1139516821147566234),(1167,1094498969164882074),(1168,999917328870744214),(1169,6715398548333900587023),(1170,122059885224090),(1171,1139540462862344349),(1172,133053860028530),(1173,37781330205426611837419534),(1174,68727597850712),(1175,8590688344),(1176,1071983718934585510),(1177,1099011915513651410),(1178,247725470450442262),(1179,16980541660),(1180,175930249584669),(1181,1012721393541574235948121702410),(1182,1071953479747092526),(1184,13355909257),(1185,136904701509808),(1187,130853695725649),(1189,15973810384),(1190,100953497265085985509793806),(1191,576509132895633425),(1192,1288061931101593622),(1193,70371898548250),(1194,194069171617862),(1195,576509136184361030),(1196,391843407506694170),(1197,175930249584699),(1198,1071985915743035534),(1200,576509136654090262),(1201,3408000),(1202,70377133506589),(1203,1094496770007425226),(1204,4722762847470307696671),(1205,990906280989769867),(1206,1117010367815032890),(1207,3514711),(1208,117570471175457090184601610),(1209,576493191252230170),(1210,8486502191785355919560),(1211,194065882890262),(1212,1058448728716075162),(1213,70372435574806),(1214,999917878962176135),(1215,157232243326993),(1216,139103993299101),(1217,1288077325875011610),(1220,136905574113496),(1221,1139547611231781084),(1222,175930249584693),(1223,9298276039463033012434),(1224,891425031574011810672575840326),(1225,103366643826845),(1226,98416425255046),(1227,6161428719241707831310),(1228,1925342),(1229,1035946124077326470),(1230,999914579554689163),(1231,75264118773201901591347400),(1232,15052993573043099418649),(1234,139104530301141),(1235,576493741612089370),(1237,1121529913381945557),(1238,133048557756431),(1239,8590467120),(1240,8781713142955136188481),(1241,12507189738243388162054),(1242,16711999696),(1243,1139540462862344379),(1244,1288077325875011598),(1246,133605830877331),(1247,118761685926038),(1248,70370824765462),(1249,8590467132),(1250,1012654900665982928595003195398),(1251,32156760419973361893939387923024259356179958972422),(1252,11745443982),(1253,8781442908838840983698),(1254,139104194527421),(1257,102816284008587),(1259,85222285721734),(1260,1504242962169978911),(1261,8966117537701804040339),(1262,130857722839121),(1263,16980074635),(1264,10589503069377926987841),(1265,12953542816),(1266,122060556288027),(1267,1121529913046376658),(1268,1094496768799236243),(1270,130857656189104),(1271,117570471193471488694116358),(1272,999917328870269063),(1273,9335169527061367455956),(1274,136904970133680),(1276,9335169527061367455961),(1277,1071983720075436230),(1278,127008761372873),(1279,9335110969269685993673),(1280,106115489857681),(1281,1094503917571203273),(1282,130857723044039),(1283,130857723044016),(1284,139103993274572),(1285,1071984268623224977),(1286,11142045110595588571147),(1287,136903762043084),(1288,130855843930272),(1289,1139544311555875029),(1290,139103993274569),(1291,4722848400468722704410),(1292,183624683593798),(1293,1094503914685292727),(1294,1585337445699477584),(1295,1625854444552126498),(1296,1012735900393173226457181380626),(1297,103375628089503363965288518),(1298,13355924648406880313355),(1301,1396163716931960857),(1302,12550627462),(1303,111838108835827811588161620),(1304,8590655505),(1305,15772434637),(1306,68723839295536),(1307,1135044011537137865),(1308,1892567),(1310,114852675792881974466011165),(1311,4722929496600915673148),(1312,1630361895557636173),(1313,67103131485916270311710809),(1314,1949911),(1315,1540287703315832914),(1317,1292580925502439455),(1318,1139532765609566362),(1319,15503851721),(1320,4362559517),(1321,122060555894859),(1322,73148646162831639058219212),(1323,1139539913844850889),(1324,1094492919233200275),(1325,14832697501),(1326,1139547059998621724),(1328,8929061901822569136274),(1329,12618090908207934595091),(1330,203417369329699),(1331,8120926233),(1332,129757943038097),(1333,9335174031760506552529),(1335,9150638968851158327395),(1336,247725469376651278),(1337,130307027779789),(1338,136903761952921),(1339,576493741612023834),(1340,139103791874241),(1341,76473745641151674814431437),(1343,16980254750),(1344,123615100291544634567647238),(1345,1094478076094898330),(1346,117269494144196338226946082),(1347,200119438647377),(1348,1441222253865295925),(1349,122105197422654854925770786),(1350,139100771664029),(1351,133605831155925),(1352,15772016782),(1353,1094503917571219669),(1354,130857454395534),(1355,8781713155606634430663),(1356,130853629116558),(1357,9187518995133667606672),(1358,1094498966815457414),(1361,1139532765609918618),(1363,13651113095330338922551),(1364,136355281420463),(1366,114912589840528),(1367,8966135548799832473746),(1369,1139547061408850146),(1370,133605831139506),(1371,8966135551548611543186),(1372,8929012355078231572496),(1374,11806492703664504176669),(1376,599232499111764944048062873734),(1377,255045873673483133110011969546),(1379,576487143736950822),(1380,1396179110363324454),(1381,174245343079359018887799839951105105870879),(1382,136355214311599),(1383,134706416558269),(1384,599232499111764944048062873743),(1387,1878064273109434418),(1388,139100771729562),(1389,213313578180684),(1392,1288077325875011601),(1393,1585337445967921181),(1395,134156727894231),(1396,1441237651054665758),(1397,15772434619),(1398,562985691509047338),(1399,105557411618831),(1400,8929021365024385925136),(1401,1071960077957988527),(1402,8781492448984833540251),(1403,1139547061408858300),(1404,824256600088977543),(1406,96768768688294),(1408,8966189605742276296870),(1409,1035945574924869696),(1410,139104865796271),(1411,1071959527396688014),(1413,127008157278384),(1417,139103993348285),(1418,73450730043779953600913542),(1419,1053964372689502346),(1420,139102986543292),(1422,1958115),(1423,1139547611231781052),(1424,8486321992267675230262),(1425,67103352950441142543122578),(1426,8781690634856295686279),(1427,139104060244156),(1429,15772434607),(1430,1058467972987986059),(1431,532528),(1432,130307094601894),(1433,136905037242544),(1435,1139532212565377168),(1436,532540),(1437,1548353),(1439,6174736449),(1440,50583373881369),(1443,16980582593),(1446,999920077649698973),(1447,13355929156955920621615),(1448,1094503917571219657),(1451,139104060145757),(1452,139104194265118),(1453,16913465473),(1454,8597218688323234226386),(1455,117657945710681),(1456,83571004612638),(1457,1053925882802675799),(1458,1089954680358510679),(1459,1071953480082833547),(1460,15772401839),(1463,15503966383),(1465,2744448),(1467,1441220608355999797),(1468,21475369020),(1470,1504258906229432337),(1471,73146875099735434166681735),(1473,16980344989),(1474,13208386729564038815782),(1475,138548129792081),(1476,85771571306524),(1477,1071987015254663334),(1480,1135033558256771143),(1486,9298276039463032807607),(1488,139104865894588),(1491,9150404784419448447030),(1493,123615100178952994481725446),(1494,999920077112828061),(1495,1932092074401251350),(1497,1058467972317143179),(1499,1139527267380592797),(1500,96218677125262),(1503,1396179110363324438),(1504,133605092581515),(1506,576524531696025650),(1507,139102449631420),(1511,1044962122311057582),(1512,1139516821147631786),(1513,1121523315976356014),(1514,963870386016215063),(1515,1121531013363499184),(1516,1089954680828477532),(1517,8120893520),(1518,963872585039691799),(1520,11437499296285878313007),(1522,1630433370859986986),(1523,9150620988537844391975),(1524,133605092442262),(1525,133606300901577),(1526,133605092892873),(1527,12322888959833321889823),(1528,1396163716931960863),(1529,1396146124410445865),(1530,139104194011166),(1531,157233317142550),(1533,921139219441970303187357696050),(1536,1094478076094898315),(1538,1067480120246591663),(1540,14942425704639981224002),(1542,15053106169082238533698),(1543,10847144907794660253719),(1545,1914089222441812010),(1546,130845172359183),(1549,108816532174561988472799270),(1551,136904701247659),(1554,1121529913381920857),(1555,13208337187768711651403),(1556,8590688273),(1559,1071953480082833423),(1560,1818799),(1562,4722641234886199042070),(1566,12550750365),(1567,4362567728),(1568,13430860056902564069418),(1569,1328616869145673762),(1570,1450049),(1571,1071953480082866191),(1572,122406174417886809864421391),(1574,70370824765457),(1577,106394770402078996147732567),(1580,1441222253865148433),(1581,6493974569610130817105),(1582,8389140509),(1583,85770296336414),(1585,15532622434706970304559),(1586,16711999677),(1587,136905171304593),(1588,391843407506825247),(1589,70370824732689),(1590,1288108114348269599),(1592,864786794557210646),(1595,12322825909438941159438),(1601,16980345019),(1603,16980369595),(1615,15052993575241854238749),(1618,9150449799520839917599),(1620,4722848401019082498074),(1623,2535548816574497813508442351271970),(1624,7379544394185233875084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8224ac1ff09ad 0x2040438343026a 0x1afa259cc9f0d9a 0x6ba1a0c1ed0682) (w 0x1fac21e41af9802 0x264a2d0cab506e6 0x24a403f45af853e 0x175e21189668b6f)) (q (w 0xb622edc50b09dd 0x155c57142d98846 0x88626082208bd7 0x20422f9c0071335) (w 0x21ac03f45ff8992 0x1662ad80588c23 0x2fa0e8c33903a1 0x157462c40bf8012))) (q (q (w 0x19c62ab8a3e8c67 0xfa2097c2c9025d 0x111440e43e980fe 0x19d62ab89648ce7) (w 0x17f21cac4c30729 0xaf409a45fd857a 0x13e0a9804e826b 0xd020cfc163033d)) (q (w 0x157445e434183ce 0x1a062ab89c68abb 0xabe154807f055d 0x1a260d884c703c1) (w 0x2aa02cc51900b1 0x1fc63840ab8aaa 0x13e090804e8d1b 0xa9234ec07f0ff9)))) (q (q (q (w 0x22401d46b987b2 0xb5c03d850e8e37 0x1d2e1de806a8e6f 0x1eee04481e7132d) (w 0x30ba3dfcab50061 0x55445b47c983ce 0xeae27383aa8f97 0x56a3e8c0251861)) (q (w 0x2cda3e9c0250972 0x18441518549049a 0x1f4c012815b119a 0x169c2e681f2849b) (w 0x9b40ec823102e2 0x167c2f2857504d6 0x22421384650b36 0x55c38b86fd0222))) (q (q (w 0x26643de824d0122 0x1e6439582a90ece 0x233430887e90f42 0x1f443a0802502b6) (w 0x92421e818a849b 0x1fa412682991742 0x23320adc02502b6 0x96012815b0ab6)) (q (w 0xea0adc4bb08fd 0x62e039808912ba 0x7d60fa88d1056d 0x1c62012c24f0049) (w 0x146c279424987ee 0x93e0128704849b 0x94420806304b5 0xfde0d4867a84d7))))) (q (q (q (q (w 0xdde1bb822709e9 0x2a62232c5511529 0x2404745a78aa2 0x70c4c545cd800e) (w 0xa443b4422b8456 0x19ca308c8730dda 0x12d427747bd8c82 0x250225ac4e90846)) (q (w 0x13a6050809f02a6 0x13be3a780e50e21 0xe2e1c580250061 0xc5416e47d181ca) (w 0x1f4e1ec83ae85bb 0xc541d789d707f9 0x108c2eb837312fa 0x1f6623689028faf))) (q (q (w 0xe8c1d082d709dd 0x10bc1a98c0c8fd7 0xa941c547ef8856 0x121a3f9c3b5077a) (w 0xf0c09f47858f0a 0x1ff6364870d01ce 0x154403980891279 0x15dc34286b08fff)) (q (w 0x20464e087f701ca 0x226203ec3c300f9 0x2ce43bb43c38506 0x1ddc1418025102f) (w 0x207637e8767004a 0x1d544c184230715 0x1bf43b38111103a 0x24241dd8c9e903b)))) (q (q (q (w 0x108c58a4823885a 0x136c51b4829800e 0x210e45b82789057 0x218618d83230909) (w 0xcd659983351285 0x108c1b783d3075d 0x1d8c219876087a7 0x219e590875090c7)) (q (w 0x21ce2a8867b00c5 0xd5403d88af0b3d 0x197423a487b92fe 0x223e30a834c90ff) (w 0x414417848318c5 0x226616b8b73069a 0x68a44ec4c51601 0xdcc4f848a18b76))) (q (q (w 0x15dc2cc48a58846 0x22be4028978915b 0x1d1a45ec93b007d 0x233e4dc88cd8c8a) (w 0xb3246cc3530d31 0x1bda472ca9316a2 0x1e8247bc7a30522 0xe8a47dc789143a)) (q (w 0x1c5bf490192de 0xab40f3810c9207 0xce40a2410d8562 0x662038c071038e) (w 0x66603f855b0aae 0x71e0c181a50a25 0x27f2156c7df12f9 0x252c16682f90756)))))) (q (q (q (q (q (w 0x26ac4c484c10846 0xbe623b8335141e 0xdbc286824d075d 0xdd44ba424d8846) (w 0xdbe264846a8673 0xdd60db8c651035 0xeae0b18167090d 0x270a235c4231331)) (q (w 0x1e5c394850d8dd2 0x1f7e2db88ca8a27 0x1e3434c840505b1 0x16dc43b87df01ca) (w 0x1cfc38a80250ea6 0x354465873e8fbf 0x16dc01287530dbe 0x1f7e38a87df02ea))) (q (q (w 0x8b240dc3bd0bd5 0x153a116c0250fbe 0x1eac1b187ad0aaa 0x15544b247df8fe2) (w 0x20c0ba86c090ef 0x1e7a041c7df0e7e 0x1d4c2a981050982 0x15543608079004a)) (q (w 0x9f40cb80630f56 0x21443d6873f02ea 0x1c5411680830216 0x354442408384a6) (w 0x1b7c116c0250ea6 0x26b42db80830e2a 0x16dc11640838e7e 0x55404d422d8112)))) (q (q (q (w 0x15dc21386fb0aab 0x22411686df0fee 0x20c3b285b70e2a 0x79c0a840838e7e) (w 0xbcc1a887bc82a3 0x197c3f282370712 0x270c5ec89af0fc2 0x1dd403f87810e52)) (q (w 0x8b604186df079a 0x26341e6ca8b0561 0x1fc39f87970e52 0x51a3dec0830eea) (w 0xb1c066831700ca 0x106c5db82d9175a 0xfd414686fb0246 0x270c4d7827f1516))) (q (q (w 0x266430287bd0f5a 0xf1c1e585ef06a2 0x1ca449787db0d32 0x1fc39f87970f02) (w 0x1eac04187750dbe 0x2d043c640cd845a 0x20c3ba86df019a 0x1c541f1878c819b)) (q (w 0x20c03f873f0846 0x1ca430283cc828f 0x1fc39f87970f02 0xf2c1e380830eea) (w 0xc6c1918488845b 0x26643d2819b045a 0x1a6433285ef1512 0x1d9449786a10fb6))))) (q (q (q (q (w 0x1fc39f8147019a 0x33604187750dbe 0xec406788cb0e29 0x185439f834b059e) (w 0x26b4041807f0fee 0x10943c6873f028e 0x33436f83b516ca 0x21d45c187ac828f)) (q (w 0x1dd403f89c312b6 0x1fc2a785f904ba 0x144c3f7422d8106 0x1dd403f87970f02) (w 0x7a403f87f70c7e 0xb6604187750e7e 0x1d9416c8c830f59 0x51c1588405045a))) (q (q (w 0x153c2fc8775019a 0x1aba066c08300fe 0x51e25c84d90a4e 0x1cfa116c1e9135d) (w 0x20c3ba807f0276 0x336066813b8d82 0xd416cc06d0149 0x178c0a1432382a6)) (q (w 0xb3425d833c8287 0x2840528057006e 0x32c191800b00ca 0xd3c20281430192) (w 0x79c31f87e50856 0x534085854f0f82 0x15dc3ba873f0112 0x54c041807f0fee)))) (q (q (q (w 0x4f44b543cd819a 0x15c01b82cd00e2 0x19405080a500aa 0x32c21a83230016) (w 0x50a02ac1530192 0xed402a810914b6 0x33c0668153079a 0x153c3e081e71196)) (q (w 0x1cfc044814d0216 0x1fc3fb85770eea 0xa3403040558106 0x327c5458581018e) (w 0x2eac2b685610c0e 0xd24175801d06a2 0x43c056808913b2 0x14e41c3882c80c3))) (q (q (w 0x115a032c98d0522 0x2ce2038c1d90906 0x1e7c0388ac3051a 0x23042f684990f4a) (w 0xd4419f80650f5a 0x1014497869911b2 0x43c030830907fe 0x42c05680550df6)) (q (w 0x1f040a681e703d2 0x212c2f780891196 0x15dc30a88ed0aea 0x258c3ed854f0b2e) (w 0x1ca43fb882f0d42 0x1fc39f87970f02 0x33403180830eea 0x3942c940558122))))))) (q (q (q (q (q (q (w 0xb5c1de83a480c3 0xc24202885880cb 0xfe2038c40307fa 0x1edc18486390602) (w 0x1c4085814d0c26 0x1c5402a813a80e3 0x20e261858280ab 0x1540f0819714ed)) (q (w 0x1bec38a81110516 0x130c3b287ad0b6e 0x313457840a180aa 0x4440f38055146a) (w 0x1c542db87ad0142 0x1c52050c7650df6 0x2842db86fb00d2 0x150445f40698eca))) (q (q (w 0x2961f885488143 0x31e2db828514ed 0x32638a86850d81 0x29da034c06902ae) (w 0x168c03440cb8b6e 0x14b42db825d056e 0x1dd4065827f03fa 0x2412034c055018e)) (q (w 0x7fc06440c78bda 0x3263fb857700aa 0x154065c4c30c59 0x29dc13f80c90972) (w 0x1d942db80690f5a 0x1a602a8197034a 0x53434280731571 0x1a42db85a300aa)))) (q (q (q (w 0x12844a3845480d3 0x6143cf80c985ae 0x108c3c680e50ea6 0x1a8444288ed1032) (w 0x1cc0ef816d105e 0x15446881bd036e 0x1eb2066c5b70aa2 0x1043ba81330c46)) (q (w 0x44437d80d70dbe 0x2bcc3b284230f1a 0x1a406680550aa2 0x4262db87db0bde) (w 0xb5c1a284370a99 0x2a04325861f074e 0x1ffc04387a5032e 0x189408488850316))) (q (q (w 0x16dc3c08729105e 0x1d94211878d022e 0x33402a855115e6 0x1a602a81f900d2) (w 0x3364da847708c5 0x2682034c0690e29 0x1a42a94109938a 0x16202ac0550986)) (q (w 0x270a034c183030a 0xaa403f89c1186a 0x4f6012825a8277 0x1cca0a1c53109c1) (w 0x61446e802503f2 0x62e01287330992 0x6140ef8b25034d 0x27741a542918992))))) (q (q (q (q (w 0xb3c03f86a11032 0x1104264807306de 0x2e2c01287330316 0x1ccc264818503b6) (w 0x13240c28a99004a 0x96a0edc0250e66 0x3ae012800b01d6 0x6140ed81f903bd)) (q (w 0x76e01287330992 0xc0604781f916cd 0xc2c30340238046 0x153454083c10772) (w 0x12d43b689730cbe 0x69c21884ed001a 0x7e40ef8291032e 0x243442087590412))) (q (q (w 0x1c8403f846d0046 0x1dcc264876f0ed6 0x6140ed87090316 0x8e01287770e66) (w 0x8c43780270601 0x9439981850992 0x7e44988a9a8047 0x13240c28023136a)) (q (w 0x21c2011c0250e66 0x61401181e3036a 0x8e01287330992 0x8c01281f70e65) (w 0x210460f80ea8317 0x2d9c0ed800b044a 0x17fc264818503be 0x9439980230316)))) (q (q (q (w 0x8441b284e48047 0x19a433585610bf6 0x640ca84ab088e 0x76456382ef008e) (w 0x19442a785c7170a 0xc7c4b186770d42 0x9620c5c4330a9a 0xa2c34941a7804a)) (q (w 0x1ec4a6897e83b7 0xa4644e80548423 0x936507824d0599 0x85456481cb04cd) (w 0xc2e0cd8aca8603 0x1b82191cab500a9 0x1f5a1b2c55b168e 0xd94371436f91ca))) (q (q (w 0x1ec35843658aae 0xe9e03d86c2870f 0x1c5a1dccbdb0e2d 0xf063a5875512b2) (w 0x9d42a2820909ee 0x94c0e0810b080a 0xadc4218831116e 0x70601282990062)) (q (w 0xf061e084051905 0x6ec4db84050e95 0xf041048275079b 0x9412982990062) (w 0x42c1e6891a8783 0x193c01280310782 0x1fa45f343c18532 0x53c2ce857317e2)))))) (q (q (q (q (q (w 0x1c5c36180e500f2 0xc412983c10eaa 0x2024012803b00c6 0x96203cc1c102b2) (w 0x1e60128079168e 0x18720e0c55b085d 0x155c01643c1968e 0xf060e4807f0782)) (q (w 0xf361e089e300fd 0x27621f1c5570f45 0x8fa1fac2b90576 0x1fc2b982b31126) (w 0xace1e681970782 0xace159859d17ed 0x9443485570131 0x94c37143cd80fe))) (q (q (w 0xfe62ab8b5b00fe 0x22411e883b0299 0x108c3f4887d02ee 0x246c5a382090216) (w 0xc406a83f917a2 0x65c1e682b301ca 0xace1e0807f004a 0x195c60d43c190ca)) (q (w 0x2d1c1598066879b 0x1fa159c07f0782 0x155c3ab436586ca 0x21921e0c07f004a) (w 0x15d40ec83f98112 0x21f40bb823d0bba 0x1fc01288690982 0xc463488648913)))) (q (q (q (w 0x2d1c4348489148a 0x1fc10482b3004a 0xf040448a708913 0x2d6c129836500ce) (w 0x1226244820900fe 0xe9224cc5570ed1 0x24c416782cd184a 0xd9225ac16d08d2)) (q (w 0x5dc033825311b6 0x12ee03f8b5b0782 0x178431284b517e1 0xc407386670cc6) (w 0x129417c8253090e 0x135c2188441066a 0x11dc5e9820309a6 0xbe603f80250982))) (q (q (w 0x19c17c84bb07c5 0x7240cc8b5b0782 0x13d402a42f98566 0x12ee151807e896b) (w 0x10cc0ec8661090d 0x12e4593451382ee 0x2f3c43e45418976 0x72426d85130882)) (q (w 0x664159802510d2 0x155e17c807f168e 0x24c40b6806110c9 0x945f6803110d2) (w 0x57c250406180fe 0xc4030887d02ee 0x21a42ab805517da 0xacc1a78541004a))))) (q (q (q (q (w 0x18617c807f168e 0x219401883610e6d 0x155c02a8bed09ea 0x1842608b1d10fa) (w 0x15041ae81ab0606 0x2d1c01288690912 0x29e2030c2f900fe 0x2ad4018832508da)) (q (w 0x76402a85c111da 0x10f443e81770a26 0x21a40cc84890566 0xbe403f8b47004a) (w 0x10c45e7415f80c2 0x7542df88d5090e 0x72423c84d703ce 0x1fc01281990566))) (q (q (w 0x57e0af84c100c2 0xbe4181c4db06c5 0x1a545e3451380fe 0x12e423f45418976) (w 0x199c2e381d503ce 0x1542a08431090e 0xacc030815f0a26 0x1fc5a381990912)) (q (w 0x80c03f406185f2 0x136c1b1807e82bf 0x6ac39b87be8567 0x21f40ac836110ca) (w 0x2c74435825909ea 0xacc02a862d0982 0xfe403084a502be 0x122401288690976)))) (q (q (q (w 0x18603f82f9168e 0x57e143820f04d1 0xc920d5c3611201 0x2f5a143c5dd0ca2) (w 0x18425f82030962 0x80c4f642b380fe 0xc217cc4bf00fe 0x28ac018436388d6)) (q (w 0x266432a84230bc2 0x1fc012843108a6 0x1541438ac887f3 0x1264159802507e6) (w 0x94c1b283f915d6 0xbe423683e302ee 0xf0425882031666 0xd8c03f8b4700c2))) (q (q (w 0xa1e030807f004a 0x18425d8203018d 0x1861438b5b00fe 0x18401d81fd0195) (w 0x1fc15184b900fe 0x19a143cb5b0197 0x20d40a742b38196 0xa1c129836501aa)) (q (w 0x1cc57e816d0566 0xec0fe84c303c2 0x32c1e0807f00c2 0x69401284288567) (w 0x10f426184d30a4e 0x1fc0fe81bb1666 0x18401d81a9050e 0x5b454c42f98566)))))))) (q (q (q (q (q (q (q (w 0x29c43288073170a 0x12645df82150bba 0x11b40d48199034a 0x2ccc1f184c309a6) (w 0xd9406a81fd0376 0x18401d82b304a6 0x32c14383c100fe 0x18417c805480c3)) (q (w 0x152030c0cb00ce 0xeb40a640679052 0x15dc01f80e301ba 0x1fdc49789c106a2) (w 0x1c8438480610d32 0x2eaa03fc76f0ed6 0x15dc01f88cf010e 0x1a643fb892f06a2))) (q (q (w 0x1fc08581110eb2 0x1dbc3b587210e12 0xb4464f407f80c2 0x18404381491756) (w 0xfc5818a228197 0x1d1c2b780230c3e 0x32c4e0898301ba 0x1c245778081010e)) (q (w 0x1db43b7876b0e42 0x20bc312840d0812 0x32e03087f70aee 0x26e408588cd0eb1) (w 0x15dc065814d084e 0x1db438484db0fee 0x1db4377807f00c2 0x1844a9407f8846)))) (q (q (q (w 0xd54410897e8197 0x2d8438b419980c2 0xace1b98054850f 0x152168c4f300a9) (w 0x201402a42f98876 0xd9626d844086c7 0x1521b9c4ed00a9 0x18415843ad89ce)) (q (w 0xf06030842e8563 0x1521f1c0610855 0x18429043f38a16 0x10a6030852287f3) (w 0x147a215c0610a39 0xdc402a442f80c2 0xde61bc805486e3 0x14da21dc0610a69))) (q (q (w 0x184216444180c2 0x11fe0308538885b 0x152111c22300a9 0x89402a4227844e) (w 0x1226030857a844b 0x15224cc0611109 0x136c21f44b191d6 0x12ee26d88c4887f)) (q (w 0x2122273c0611145 0x136c47e44ed80c2 0x13d6030892e89e7 0x152285c91f00a9) (w 0x1844ab4513931e 0x147e030894e8a3b 0x152290c06112f5 0x1844b44523921a))))) (q (q (q (q (w 0x14d626d89f28a4f 0x15229bca1300a9 0x1f3c02a45399406 0x155e03087da8a83) (w 0x153a2adc0610fc1 0x184417454f80c2 0x160603089628af7 0x1a822c9c0610fed)) (q (w 0x1844b9459780c2 0x168e34780548b3b 0x27022dbc9a500a9 0x1ec402a45bf80c2) (w 0x177626d8a548b83 0x15224dc49b00a9 0x276c02a45e38e72 0x184e4f480548bf7))) (q (q (w 0x15230ec4db13f1 0x184544461f951e 0x192e55b80548c47 0x2982327c4db1581) (w 0x1843f2465589b6 0x198e0308abc8cc3 0x152333c4db15a1 0x136c567466b953a)) (q (w 0x1a5603087e68d1f 0x15227fc06109fd 0x2e7402a46a190aa 0x172e2e580548d5f) (w 0x152152c2a500a9 0x18434c46c195ce 0x1b7e26d8ba08d33 0x15237dc7f500a9)))) (q (q (q (w 0x1843ee4715963e 0x1cce26d8af68e53 0x15239bcaaf00a9 0x1a6c02a47399782) (w 0x1cfe03089a68d37 0x1523a9ca1b00a9 0x2fb402a445988b2 0x1dd65f480548ecb)) (q (w 0x237a3c0cbeb00a9 0x184283478d80c2 0x1e5e030883c8a0f 0x232a39ec0610e79) (w 0x18453b479f80c2 0x1eae0308c6a8f4b 0xf423d6c06118a5 0x18424543d189b6))) (q (q (w 0x1ec649980548917 0x28f232fc0610cbd 0x26f402a47bd80c2 0x1f3e26d8ab28f7f) (w 0xe4a0e8c4db03a1 0x136c062439389b6 0x1f6e52c8054818b 0x128a061c0c300a9)) (q (w 0x18408244a380c2 0x175e2eb8054820b 0x1523eec0611165 0x1844054305860a) (w 0x1f0603087c08fbf 0x6423f0c90f00a9 0x176c02a419180c2 0x1f9642f80548bb7)))))) (q (q (q (q (q (w 0x18da28ac4db0a29 0x1841e7463780c2 0x3e030800e879f 0x153209fc061027d) (w 0x2a0c02a454d80c2 0x104e03084128fcf 0x25822c2c0610b09 0x136c11747f580c2)) (q (w 0x19163228054845f 0x1520d7c1af00a9 0x1ae402a45a18b42 0xcde26d83368d73) (w 0x1ed23fbc0611789 0x279c02a47b589b6 0x8ae1158054900b 0x152404c0611021))) (q (q (w 0x1843fe47d78fae 0x202e0308a168ffb 0x1523f7c0610fdd 0x18441147f38fe6) (w 0xb7616e80549023 0xf0a1bbc37700a9 0x18411643c380c2 0x20860308ca8845b)) (q (w 0x30a2411c06111f5 0x18444c482980c2 0x136e26d8902905b 0x152417c8af00a9) (w 0xf4c02a48319232 0xea603083a887a7 0x152086c0610219 0x18451842ad855a)))) (q (q (q (w 0x20ee4528054906b 0x1432038c06100e1 0x184400450d80c2 0x62e030818a9003) (w 0xc2a126c24d00a9 0xdbc02a406180c2 0x15603f80548617 0x1fe2cb84331825)) (q (w 0xdbe3b186950ec1 0x1c443898879169d 0x163c11b87f6907b 0x210e2a78579041e) (w 0x1d8c3b0826f0e89 0x1d1c10a822e9093 0x1dcc137874690a3 0x85440548558ee2))) (q (q (w 0x217e33a875690b3 0xed4432c40509e9 0x1bac1da867490d3 0x12f625e89b690df) (w 0x244a438cb19141d 0x14943308c3f069e 0x21c413f84b70a86 0x283c1da84bd0e8e)) (q (w 0x1bac1da885f10d2 0x1bac1da8876896f 0x12ec47444bd8eaa 0x157225dc4bd0eae) (w 0x1d5c3a38755076a 0x21a425b84bb10de 0x1bac5288744896f 0x294437544bb896e))))) (q (q (q (q (w 0x1496163884c897b 0x121427e8641184d 0x1c743a78867145e 0x19942bd867911da) (w 0x1d34162861b0b2e 0xd944fe84810e92 0xed4330839b0902 0x28243a8454385d2)) (q (w 0xe5c49b45438a86 0x12942928543059a 0x101420684090c3a 0x1d5433a84f50eae) (w 0x150e37580fd076a 0x1d1c1da86750131 0x2662a186eb0976 0x1d5a0edc40f03b5))) (q (q (w 0xf643aa81db0726 0x1d1404c86cf07ae 0x12ca04cc6eb096e 0x1c743a687050fc6) (w 0x12ce1e0840d0e92 0xe3647c838d0bb9 0x164c3f8896f0965 0x26401887550a9e)) (q (w 0x15fa259c3b50dd6 0x23b4343874f10ce 0x1d341c6857b03a2 0x74628c80990062) (w 0x12de50484bf14f5 0xd4c302865b03a1 0x102420687490e9a 0xf041a784b3096e)))) (q (q (q (w 0x74620286eb076a 0x12ee3a780e7027d 0x154453d831314ea 0x12cc25b836503a2) (w 0xd3c20280990062 0x18e204cc3b50782 0x26604c81d18aae 0x26604c83b509e9)) (q (w 0x26604c886f0ead 0x1d52189c6250af5 0x12de1da84b3925a 0xefc3db86390781) (w 0x8241684543912e 0x3e00787468abb 0x1d122bfc95b0e8d 0x1d9426845dd8c2e))) (q (q (w 0x155c2f744d18f02 0x281c10182568c2f 0x230425c8239163a 0x5b44708be684af) (w 0x1b0c38b80e50a06 0xec2a284f70e96 0x79c10281f9037a 0x140e20284b90472)) (q (w 0xa841aa81ed0b0d 0x19442cb42a18d86 0x136423683250a8b 0xa863bb82a106ba) (w 0x96441681590921 0x1d043d082a110d6 0x17b411c80310f4e 0x12e450384c10986))))))) (q (q (q (q (q (q (w 0x9641de84f484b3 0x101411c80310a06 0x20cc15842599182 0x82401d81e707b6) (w 0x33c53c84d90986 0x1d94268832313fa 0x108c15988f30f02 0x8e4460825704b2)) (q (w 0xff212bc4170972 0x156a12cc7370186 0x205c11c8031077a 0x154458e82590566) (w 0x13dc151827f06b2 0x6f411c8c83126e 0x96625c82570a92 0xffc085898316b1))) (q (q (w 0x10d455685d70062 0x13045038239139a 0x95c2a481bd04b2 0x9663f884b90b6e) (w 0x96402acb3900a9 0xa8c5c1827f0a9e 0x95e25c82570a92 0x1a8c23e8a6b09b1)) (q (w 0xfcc38a8417037a 0x95e25c82570456 0x6d40df810d0d69 0xd3c1aa84d9040a) (w 0x153c2fc847d0d32 0xc0c25c84051182 0xd74534410d84ae 0x96659c8758837f)))) (q (q (q (w 0x122c271810b0bbd 0x27341958259042a 0xc0c2bd867909ee 0x152413f847d0d46) (w 0x24dc12b8c830972 0xd8455142a1821a 0x85424584e30216 0x1544261803b1092)) (q (w 0x8e4236847d0542 0x15ec33c88ed09ee 0x31940db843f11ae 0x12e42a4827f126e) (w 0xa8612b810d1906 0x2144157878d0681 0x30fa151c239042a 0xa8c3ac86b303da))) (q (q (w 0x134c21a84c30076 0x153c2fc82a109b2 0x13dc288843f11ae 0x9fc63281bd036e) (w 0x4342a48c83126e 0x43612b83030972 0x8543c688ab0f39 0xec2a785e104b2)) (q (w 0xc0c21f8b050f9e 0x43436f829d04fe 0x2cec36f41ed84ae 0x122a150c257021a) (w 0xa843778b590222 0x1304153827f0606 0x43436f81bd03da 0x9fc181825904ae))))) (q (q (q (q (w 0x95c08686df053a 0x6fe23e81be821b 0x1bf20f6ca0513f5 0x95e38b87671136) (w 0x8f212cc1e90f89 0xb6211fc23f181e 0x11ec3f242a1840a 0x230415989fe8547)) (q (w 0x30c05e8774854f 0x30e32580bd8646 0xed4507806b0ea9 0x249421e86c109ee) (w 0x108c15983fd080a 0xb66102809e80d7 0x10b2192c3550d62 0x15c028832512aa))) (q (q (w 0x170400582cf05fe 0xc243b2806b054a 0x12c449282cd080a 0xacc211850b07fa) (w 0x10f40618323044e 0x154c24788f880a3 0x17042ed85250a92 0x3c419182710bae)) (q (w 0x30c1fe81270cd6 0x1ae15984230766 0x1ac3ab89770bd5 0xff4375810b0e0a) (w 0x108c1d980cf169a 0x30c2e083b50566 0x2c5d9805080d7 0x249450782a5060a)))) (q (q (q (w 0xc8c11382b30846 0x8040ae42ff8186 0x841c3809d013e 0x53406780730766) (w 0x18e43db87050296 0xa9435c83b507c6 0x108433583330676 0xbfc0858123024e)) (q (w 0x30c15984230a26 0x52a04ec5a3080a 0x190c47987f1019e 0xed404e83e3082e) (w 0x49c3358705054a 0x101406182b30846 0x119c1538050813b 0x116421188f10056))) (q (q (w 0x168c17f85130eea 0x1ce43e6402b8566 0xbfc47a802b0016 0xc8c11386c10962) (w 0x272015c5a30186 0x1472015c02b0216 0x1fb41668331064a 0xb8401083b50c3e)) (q (w 0xb3c335883b054a 0xff40358309024e 0x108c061802b0bae 0xd3c34f402b8566) (w 0xc442498a0f0a3a 0xb3c17082e3087a 0xac15984230766 0xa941da85d70612)))))) (q (q (q (q (q (w 0x33c2df870480a3 0xacc1fe810b00a2 0x2a6439740518846 0x1a9422e80730b52) (w 0xb3418882e70b42 0xb4416782fb072e 0x30438283b31062 0x16c028800b0176)) (q (w 0x175c1fe83090216 0x14601582b30846 0x9a402dc4f70ab9 0x1d5c3a2828b0ce2) (w 0x23cc20c84170dd6 0x42c382814b019e 0x15e43f882b30846 0x10141da83e30c86))) (q (q (w 0x15fc3ab406b80a2 0x1bac358841b1416 0x1c1420289510fbe 0x1dd425880cf0612) (w 0x1ecc3a2806b08b2 0xf8c32187f10bf2 0x2c740288405076a 0x282c007406b8056)) (q (w 0x1f7c0a780430d62 0xf5c06786cf0296 0xfc419684590eea 0x1d2438e874d0612) (w 0x16443f885f90f66 0x10141da83e30c86 0xac58e870500a2 0x16a42c1872e801f)))) (q (q (q (w 0x53441d88f10d62 0x2674085800b0946 0x1c1400784b10c26 0xacc2118b1d00d6) (w 0xf8c32187f10056 0x3e0288405076a 0x212c3de880d0ead 0x127c4a884a50b36)) (q (w 0x1ce43a287050dd6 0x2ec0058bb305ba 0xa94028840507e2 0xce45ae8831019e) (w 0x108c007802b05f2 0x15bc4d0406b8566 0xf8c1a880870102 0x206431c8347069a))) (q (q (w 0x1cf204ec59f0f6e 0x1a4421683e3078e 0x106c3ab85570c72 0x20bc3a289510dd6) (w 0x1d3404e8bf70e5e 0x14420287490e3a 0xba424080cf059e 0xc242e082f905ce)) (q (w 0x1c1407686cf014e 0xb4427b802b0016 0x1ac2588315132a 0x3c15284231062) (w 0x2544382406b8566 0x101423f86970fe2 0xa2c2118831019e 0x23043ab8a5b0dd6))))) (q (q (q (q (w 0x1704015843d05be 0x1c1204ec051001e 0x13dc1688209007a 0x1c743a68745013a) (w 0x296c37582b30e92 0x10f416f88c10eae 0x14400785c10056 0x794397403d80d6)) (q (w 0x1ce418480570b8a 0x2fc382800b133a 0x1ac21e8461007a 0xb3c152802b0566) (w 0x3c41880cf0b82 0x3e0158b1d0846 0x532015c8190b2d 0x18640408a23106e))) (q (q (w 0x181c4278a810ade 0x1d5a01ec0dd01c6 0xdf420382cd14ae 0xf04190834f007a) (w 0x1c743a684130fc6 0x28cc00780310e92 0x7b4166405185f2 0xbe451984ad0b6e)) (q (w 0x11b416485ca80d7 0x13dc035842b0a26 0x1f1c1d083610f62 0x14431c863d0c42) (w 0xbe40668755108e 0xf2028c00f0062 0x211c40087e306a2 0x1d2438e874d0eaa)))) (q (q (q (w 0x164c31f800f0062 0x104c1c08a46807b 0xc43aa8847007a 0x164c31f896f001e) (w 0xf4129857e807b 0x39c3ab854f0bf2 0x3c25f80510e9e 0x2854409406b8e8a)) (q (w 0xf4256869b07e6 0x1d14028874f00d6 0x2cac0c4403d897e 0xb341b88737000e) (w 0xbe42a08a3308f2 0xf416782d70e9e 0xf600784bf0062 0xd941da8bd30965))) (q (q (w 0xed41a7866080a3 0xed425d803080d7 0x27e5978746813b 0x2744a181e7040e) (w 0x1ac453a8a0f00d6 0x1ae1da866106aa 0x13040ca8a0b013d 0x112c1aa84730d62)) (q (w 0xe4a04ec46d069e 0x2e9c215409f94f6 0x7fc04e83350eaa 0x1d5c60480510cb6) (w 0x10143a4874d013e 0xd3c2bd87c709ea 0x130433083550d62 0x2e9c1fc409d876a))))))))) (q (q (q (q (q (q (q (q (w 0x18c1c6409f8eaa 0xb344fe85ab07c2 0x1ac04f863106fa 0x1d243a68365013a) (w 0x1f1c20280990256 0x1ac427a83210af6 0x2761da866106aa 0x139c32f82f30c61)) (q (w 0x4ac3a4874d096e 0xc842bd87c70132 0x1d541da84f50cc2 0x219a035c06b014f) (w 0xe0426f8981013a 0x1d243a686310712 0x26420f83190256 0xed427a875700d6))) (q (q (w 0x19841a9857b0cf2 0x144433409d876a 0x27403584311466 0x144297874e8177) (w 0x23b405385190ea2 0x160446a857b0cf2 0x186c604865b0176 0x1d343308353058a)) (q (w 0x2741da84f5080e 0x1463a4806b0632 0x14418884af0679 0xd3c1aa86b100de) (w 0xed427a8661080a 0x319a028c06b0132 0x20d435880998986 0x14403583b50596)))) (q (q (q (w 0x6a41b24051814e 0x15440f181df05ca 0x217424a406b830a 0xb3204ec34f170e) (w 0x8a053c3df066a 0xd94172405f80be 0x15440ef81e30362 0x250c17b80a68177)) (q (w 0xd3c4da40a79616 0x18444778778817f 0x1434238842e8183 0x5763cf803a824f) (w 0x164a0d4c0f709b5 0x241c3d741e5975e 0x806400877683db 0x30606086110eb1))) (q (q (w 0x1c22103c53104cd 0x55448542279672 0x40c012800501f2 0x484012800501f2) (w 0xb1c101815a81f3 0x48621185a08207 0xdfc05a89b306d5 0x21c16b813f03ca)) (q (w 0x56e24c85bf0086 0x1c2a101c0b90e31 0x99e2c9861507ea 0x1304133853f0e69) (w 0xec0cd854c8517 0xa9e3ad82bf0576 0x18540cb8c470699 0x7f4162c5930a9a))))) (q (q (q (q (w 0xaec15c828b054e 0xb12145c4c1057e 0xa9e15f82bb0572 0x129440186870f05) (w 0x23541a38439069e 0xae42c985810c2a 0xa2c3b584810576 0xa9e26082a703ce)) (q (w 0x1854162c9d90e15 0xec15d82b90b32 0x2a42145c28b054e 0x108c3bd850f00e6) (w 0xa2c3bf82bd0572 0x276441286d4854f 0xa9c39a80630112 0x31a153c2bb0572))) (q (q (w 0xac45bc81e704fe 0xb341cc830a858f 0xbe429c8a330d82 0x1dfc15389988593) (w 0x1ada145c70b0516 0x1ec1a7846d092a 0x19441a6834708a2 0x39445886271032)) (q (w 0x1dec15f82bb0572 0xa9e385828b0efa 0x194c30a82bb0589 0xafc39a817708ae) (w 0xa2e145877d0572 0xa2c2618a45054d 0xae418983a08517 0x9443c142a7857a)))) (q (q (q (w 0xa9c1df83bd0daa 0x1cd2153c28b0e92 0x1a9404482c59772 0x42c02984a30d6e) (w 0x14e38582bb0572 0x66435b85c50589 0x1dd425880cf00ae 0xaec15c870b00a6)) (q (w 0x222408040538e72 0x14c2028165165a 0x14e15984230012 0xab41a784931361) (w 0x2824005851d0f06 0xc442f983b5141e 0xae425f82c90fae 0x14c15984230576))) (q (q (w 0xa2c3a480250ed6 0xb6435b41018bae 0x147c010832b0662 0x3dc1da83b3062e) (w 0xa2c3a4883b054a 0x42c2eb870b00a6 0x40421182b307fa 0x29cc1958a968043)) (q (w 0x17cc11083170766 0x2c11280f50f7e 0x1d242eb81010042 0x14c15984230516) (w 0x1bc40a888148043 0x47411083b50eb6 0x17ec07a87db024a 0x943b58007044a)))))) (q (q (q (q (q (w 0x1014211828b0e92 0x23cc20c81288203 0x23c407b87750a46 0x108c14587490016) (w 0x40401080530566 0xa9c3bd40218042 0x2b5c2c040218042 0x8601082bd057e)) (q (w 0x15ec10488ed0ff5 0x2cbc3b540218042 0x14e1458749004a 0x131c0cb854d0efd) (w 0x73c39a81e303ba 0x115c0b6805303ce 0x15ec24c88ed00e6 0x1c2c15f82bb0572))) (q (q (w 0x1df401080cf0efa 0xa2c3a482bf0572 0xac43e4814e8043 0x1ada029c5f90fe2) (w 0xd341aa80730b06 0xac15d82b9068e 0x13241458749030a 0x8601082670e6a)) (q (w 0x7d2080c42111f1 0x39c213815900e6 0x153c2df88090fe2 0x1bac08880cb0e5e) (w 0x941c587050e8a 0x10d426a4129948a 0x52c3dc8b7882a3 0x7761a8842c8297)))) (q (q (q (w 0x4be1b6812f07f9 0x10ea110c0a30075 0x7a422342678c76 0xb8c15983b28517) (w 0x1244b842a78846 0x10aa158c0210196 0xae6237845105da 0xaee222844308a1)) (q (w 0xaf62a881f907ed 0x1dc438480e502b5 0xafe01087210e8e 0x7e442b895b0e0d) (w 0x1482162c0e50e32 0x7941b084b50412 0x18a2164c43d1116 0x220c0c68153003e))) (q (q (w 0x1af458381f70b4e 0x56c4bf80730216 0xb1416484990b7e 0x17e403180310aa2) (w 0x84211854f0fe2 0x59c2c58724803f 0x6943ee416782c2 0x59c00f85510bba)) (q (w 0x15ec47680630062 0xafc211854f0bf2 0x108c0188063057a 0x8ac1f385da803f) (w 0x18c15e843d003e 0x63615a8788803f 0x70215ac7f10a9d 0xad440e42bd877a))))) (q (q (q (q (w 0xe2c40082bf8e2e 0x30144d842c58846 0x154407286b10046 0xe2c03185bf0392) (w 0x1ad2011c6ab0846 0x20e4358802514a2 0x44401186bd05ae 0x2e241aa86b30d56)) (q (w 0xafc1de82c5069e 0x317a011c4230716 0xafe124840f07ca 0xb162a881f90be9) (w 0x109c4c18251070d 0xd5435986ab0222 0x22f41e042c99712 0x1bb4373814d0232))) (q (q (w 0x103c62f840b0dea 0xb2421682bf048a 0x1fc401184230716 0xca122c0210a9e) (w 0x24c2b281930afa 0x2b408c80e3012a 0x1ec342897f0652 0x1bb437386a90c62)) (q (w 0x1fc407e86e50dea 0x914296854f0b12 0xf041db83bb085a 0xce01084230716) (w 0x20435686bb0b19 0x109c34280e301ba 0x3f6010811112a2 0x1c7c01f807b0d99)))) (q (q (q (w 0x8407e875f0d66 0x1c04107857081fb 0x94438241938e1e 0xbc00981930486) (w 0x4b42b780930022 0x10141158113022a 0x4601087010e0e 0x4e38787010ae1)) (q (w 0x4c0f783030e11 0x1c24469824e8027 0x4c04a86630262 0x1014115801102be) (w 0x14243fb40118e0e 0x4d4089821902be 0x4403a80770ade 0x1aac01f86050cfa))) (q (q (w 0x3f438387010e1e 0x10141158033081a 0xf0421683bb076e 0x8c28c84230716) (w 0x17842c487f10bf2 0x914296854f0af2 0xd3c16240118042 0x74403182450022)) (q (w 0x4e26686e48023 0x1ec4bf842717b9 0xd541df86608047 0xe2c00980230d92) (w 0xf02009c0110846 0xad40094023877e 0x1aa415a88948027 0x4c35386b30d56))))))) (q (q (q (q (q (q (w 0x4e211838b0022 0xbe2a88bf50e31 0x79c0cb87ff084d 0x164c61f87a50aee) (w 0x214a019c2830222 0x1d607683d90846 0xa9c01482e30521 0x1de21187d28053)) (q (w 0x1982049c65d08e5 0x2de204ac7f50686 0x3b447940fd84fe 0xb5c50c86988227) (w 0x16d401f817f06a2 0x21c04a856d0ade 0x1e7c2df84990232 0x45601085930c2a))) (q (q (w 0x159a096c021113d 0x8400141318042 0x5fe010856c8007 0x24ea0c9c0210add) (w 0x8430241ef8042 0x93e010884e848b 0x1582141c0210c0d 0x842b242918042)) (q (w 0xafe0108a20854f 0x2b0a162c0211501 0x8432042c98042 0xb460108baa8597) (w 0x302216cc0210c11 0x8460642e18042 0xb4e01082d285cb 0x25c2174c0211891)))) (q (q (q (w 0x844f742ed8042 0xbde0108c9e85e7 0x1cf208dc0210235 0x842f842fb8042) (w 0xc1601089a085ff 0x1a020cfc021033d 0x8401f430b8042 0x3fe01080fe807f)) (q (w 0x2042189c0210fdd 0x841d443158042 0xc9601088ba8633 0x32ba0c5c0210315) (w 0x8408443298042 0x18601080608213 0x1f82010c02102b5 0x16c290415b8246))) (q (q (w 0x108c418405b8ab6 0x17e012805e8657 0x290a004c00901f1 0x130406640f9804a) (w 0x4be211812e819b 0xabe157826303a9 0x15dc2fc85c7029a 0x1d1a198c5990a9e)) (q (w 0x1b92199c7590916 0xd0c1d242038406 0x278403e814f0c42 0xcd61a780d70f5e) (w 0xcd409f809d02b9 0x1fe401287790aa2 0x2761c586e301ae 0x190c3f88095029d))))) (q (q (q (q (w 0x1fe406b809d1212 0x1de412e838b0dc6 0x4ec3bc409d804a 0x1d5c072876904a6) (w 0x1fe404a43398f22 0x1d5c07284990672 0xce621187910e32 0x153c10a85e111cd)) (q (w 0x250c3dd84688677 0xd3c16782d710ba 0x1fe42a1886d0a7a 0xec03180890dc6) (w 0x1c643ab80e50aa2 0x4fc3d1433d8f22 0x1cc2ca82488683 0x39438c85510932))) (q (q (w 0x1d5c19e87190f22 0xd0219cc4230672 0xcf63c880d70abe 0x150c1a789b50a79) (w 0x2743b4833d0076 0xce412886e30ff2 0x27638c84230f22 0x18c37183350a85)) (q (w 0x7b43c885510076 0x135c2368428866b 0x7041a78b8703fe 0x1ebc2a886390d06) (w 0x7b40128779066a 0x155c2118719013a 0xd4c11b8672866b 0x156c32f8b39165e)))) (q (q (q (w 0x1e4439682379002 0x108c04e81ed0f5e 0x70c50043398896 0xd3c5c384d502b2) (w 0xcf60fe85510cc2 0x5b43f88c6d0105 0x11b421487290d16 0x19841a78b8709ae)) (q (w 0x1de40fe833d0dc6 0x1c643c885510672 0x108c04e81ed0f5e 0x16f219cc3350eae) (w 0x18c04486e3056a 0x1d5c38c83390076 0x1f6426b42b5866a 0xec03981ff0106))) (q (q (w 0x1fc43288bf71372 0x18ac31386c5069e 0x2e44032887b09da 0x1d5c07282b50f46) (w 0x2743d781ed066a 0x154421187910e32 0x27615983fc80cb 0x2e1215ac3770185)) (q (w 0x9ac2a943358a8a 0x1da4111852308be 0x3bc59d81ae84d7 0x943bc876904d6) (w 0x1abc21e802504b6 0x42c06541af8ed2 0x2ce413f87e704b7 0x9ae3b480250ef2)))))) (q (q (q (q (q (w 0x9d44bc81bd06bd 0x9ac01d84c70362 0x1c640d787690446 0x1cc344871a835f) (w 0x17bc3db8719029a 0x9fc0de810b16f2 0x1de40d687530fc2 0x2ce43bc41ad804a)) (q (w 0x16fa0d8c27f004a 0x6c43f3810b019e 0x22424481d884d7 0x65c135852302da) (w 0x88c01d81b10df6 0x1e420d8c0250ef2 0x33c06b85230242 0x1f8413f810b0296))) (q (q (w 0x1b8c0d281ad04ea 0x88c12e81af04a2 0x1c640d880250ef2 0x92401584a08297) (w 0xae3c883550122 0x14842c984dd1201 0x17f20d6c0d90ab6 0x10c00c82eb0642)) (q (w 0x16f44c1802309ea 0xe8c2bb85570c72 0x10e2c9896f01b2 0xbfa041c08d0105) (w 0x289206cc2d714c6 0x113c28341af861a 0xa2c33f807f090e 0x199414282810ae2)))) (q (q (q (w 0x11fc25541b18b2e 0x156c2278385169e 0x19a41278505085e 0x208405982910592) (w 0x19942ab86910f1a 0xa442b442498b2e 0x9d60c5807e84d7 0xa2e16b83bf10d9)) (q (w 0x164a175c3510d31 0x9e2186c2d7111e 0x1a62190c1b5037a 0x18541a88349063a) (w 0x8c45bc431d8b26 0x12c0c943398436 0x2cbc60a8242867b 0xd062a785e1042a))) (q (q (w 0x902074c2a701d1 0x2484166434782ee 0x2400543498846 0x108c1d7897d01da) (w 0x16ec5f981a08013 0x114176817f0ad2 0x38406d83cf02be 0x8544a884270222)) (q (w 0x158c43587a881db 0x1be40aa800906c2 0x1c9c3b1821501da 0x1c4c01287510f2a) (w 0x153c2bc85e10fe2 0x160433b82530f4e 0x1f2c1f7891081db 0x1fdc3d484f711d2))))) (q (q (q (q (w 0xa5c2c086770ac6 0x824326415f86c2 0x94c3d3800902be 0xf1417d400981da) (w 0x19d405c840f0792 0x155c348879509f2 0x2437c810d0f52 0x94c3d380250ea2)) (q (w 0x4c4305830e8013 0x19841a7810281db 0x241eb83b504a6 0xd540ba86be8013) (w 0x30c01d808900e2 0x1c4c0128c310566 0x28e421e80090846 0x1e2c07285be8013))) (q (q (w 0x943a887130012 0xef412987a68207 0x394020815c8263 0x943a880090f16) (w 0x57e20786f90e26 0x943a880e502b9 0x20fc004878b0e26 0x5d60af87a902aa)) (q (w 0x5d437c81110205 0x57c3d480790ec6 0x7d2081c7130012 0x15440cc86bf02b2) (w 0x1d44004878b01ca 0x57e0818713004a 0x57c16b8b6f0f39 0x1fc41d289b900e6)))) (q (q (q (w 0xf8c31c86210c86 0x943a880e50206 0x57e004878b0e26 0x42c0af80630b09) (w 0xf8c32187f11306 0x1d44004878b01ca 0x40e0818713004a 0x40c00481310f15)) (q (w 0x40e04382c48013 0x4c633089470cbd 0x1c4c021c0430a4d 0x30c4211878b0372) (w 0x943a887950e4e 0x1c4a0afc0090dba 0x1d442c98577111a 0xec00486dd004a))) (q (q (w 0x6434a400982be 0x12c2a64017802e 0xe7c15f40198092 0xc84009415f81ba) (w 0x1a3c31683eb0836 0x144463383f30972 0x4e21184eb0aa2 0x4c2a481bd17ad)) (q (w 0x1fe427585510972 0x11f446040138846 0x1fe400989370a56 0x4e1da842309d6) (w 0x1b4a01cc0391171 0x155c2f7802512b6 0x1b3c0738bbe82eb 0x108c2a785e102ea)))))))) (q (q (q (q (q (q (w 0x196c16b821e8333 0x41c122818d16c6 0x1a9c1a78351017e 0x1b645af88290d32) (w 0xeec2bd88ed076e 0x41e21184eb0dae 0x57c61e879f0bb1 0x103c17284250d8e)) (q (w 0x1b2436586d9020e 0x6640e285930c2a 0x108c36b83bb0026 0x1b440ba8012820f) (w 0xb94175828282bf 0x16fc24c8087058a 0x1b64368815f01ce 0x1b5c1dd83b70d96))) (q (q (w 0x57e21186c90026 0x191c0918c5d03d5 0x9436982230846 0x41e0af81070026) (w 0x14fc0ae417584aa 0x39c364855102ea 0x41e211815f020e 0xe601c8a2d0c8d)) (q (w 0xc1401d822d0ae1 0x10b44c68351038e 0x1db43c387230716 0x18fc1df8031004a) (w 0x5762ab85ef0b26 0x22406580d10615 0x30f40d2803b0f3e 0x18fc0ae8743084a)))) (q (q (q (w 0xe400685930c2a 0x1e1c38680130a5a 0xf2c018838b0e46 0x41c21184eb077e) (w 0x42c0398b068027 0x24b439887908073 0x94211878f0eda 0x25604a849881a3)) (q (w 0xd3c03e41078e2e 0x15441dc87170e12 0x1cc4032407d8aae 0x2c0a0afc92d02bb) (w 0x1fd4083815f00be 0x94211807d01ae 0x1c1203ec01301a2 0x41c0d680d1812a))) (q (q (w 0x4c03e803101ce 0x14cc59c407d8846 0x574083c4f50ab6 0x164c0d5805a82bb) (w 0xc400980d080b7 0x34609e842301ce 0x1e6439580430e2d 0x39c018801300b6)) (q (w 0x34409e807d0846 0x1b8400987308087 0x19202dc0430da6 0x1b84009805b020e) (w 0x1b2202dc0430da6 0x1b5c01280e7012a 0x16c00980430846 0x108c643838a8087))))) (q (q (q (q (w 0x6ec0da84d480b7 0x1984379834f187a 0xe2c02d87910cea 0x16e00984230aa2) (w 0x4c02d80d70129 0x1f61b8880480b7 0x14c068c16d0481 0x4c05f866080a7)) (q (w 0x21e44c840bf8086 0x814170844d0cb6 0x1aac1a78353005e 0x20d427a866111da) (w 0x10c28c80130af6 0x1c34388888b0e1e 0xbe21180bf00b6 0x10c00988650455))) (q (q (w 0x288c30c824e8087 0x206450c840706a6 0x165c27a86610c4a 0x10c38c80d78af6) (w 0x108c386870f1116 0x2fc017805b0026 0x25444587f4805f 0x41e2a88a1080b7)) (q (w 0x2040a6804b0619 0x28641a98a47026a 0x38c3f886251032 0x15ec2cb84f50cc2) (w 0x4f616b813f0a9e 0x4c36480bf0db6 0x108c36b86cb0db2 0x35c371413f805e)))) (q (q (q (w 0x4fc36c80130086 0x1b5c05f86db05ae 0x2ea009c02f0846 0xe2c3b68185188a) (w 0x1aa017c4230062 0x108c009806303f2 0x25b42a880388087 0x15441de87770682)) (q (w 0x211c4c189b901ca 0xbc2c985770086 0x211400980630846 0xe60098063005e) (w 0x1ac403281ff0be9 0x3941a78355013e 0x18c2a880950cc2 0x10c2ab86830026))) (q (q (w 0x4c031802f0072 0x1aac0ff8130805f 0xbc38b83b906aa 0xe400980630aa2) (w 0x7e42318942805f 0xd94211855108ee 0xe40fc89f48073 0xbe009802f00c6)) (q (w 0x9aa01cc2510025 0x1fc4319814f01c6 0x45c08c86430bf2 0x1ac41aa851f0382) (w 0x10e38e874d070e 0x1d743af871f0279 0x3940e9406b8ece 0x1d3c57086bc813f)))))) (q (q (q (q (q (w 0x1ac41c3885a8177 0x5cc35d8114817f 0x2fc072809f10f6 0x178447681670176) (w 0x15ec08b85770c2a 0x27e40485930a9e 0x1d3c27783411371 0x164c2bb85510ee2)) (q (w 0xe2c03587068177 0x1eac63b866080d7 0x13c35e835500f6 0x1d840058a510dee) (w 0xe2c00987110ee2 0x1ee2c986150846 0x15443d083bd0261 0x18c0fc84230716))) (q (q (w 0x32208ac02f0026 0x1cc08a80c98aa2 0x2cc40dd816d1392 0x164c30a838b1552) (w 0xbc211857b11da 0x456009806303f2 0x1154039846d08c9 0x3260fc82d70192)) (q (w 0x45600982510229 0x84c0e182511551 0x45400980630026 0x2ec3b04115805e) (w 0x2ee21180310e22 0x23b42c986150191 0x1cc250413f8af6 0x2ec09f816d03c6)))) (q (q (q (w 0xd3c2c986150062 0x7e443981bb09aa 0xbc2a8801300c6 0x4f205dc1150846) (w 0x3943a680e50e3a 0x18c0fc8856827f 0xbc05d81150026 0x16e09f805a805f)) (q (w 0x2cba05dc2910cad 0x5840ec4115950a 0x104009413f82c6 0xa540d283d082bf) (w 0x211a0bac02f004a 0xd3c1e082bd04ae 0x564129810703a2 0x9401880130022))) (q (q (w 0x5d4211802f02be 0x14a017c01300c6 0xa8a029c5510bc2 0x8ac105841d14ea) (w 0x542083c02f0026 0x1520bac55103fe 0x210202ac0c1005e 0x17fc00580eb044a)) (q (w 0x15440c281f716ce 0x16dc0ba40c1805e 0x4c031802f0972 0x156009801100aa) (w 0x1d1442380430ea9 0x252021c38b0e8e 0x26e41d380eb877a 0x164c2bb804301ca))))) (q (q (q (w 0x156438440438716 0x24ac38b41758e0e 0x100408588010ece 0x23c57c820906e6) (w 0x10641a78aad00ca 0x1354470813316ce 0xe2c01781f9116a 0x3014211811f00be)) (q (w 0x6142d380730aa2 0x18c060801300c6 0x2e0a02fc0550026 0xd3c52740c18836) (w 0x47e2028a5b085a 0x2ddc3aa83a71371 0x17e42c985770086 0x1c1a021c38b0a9e))) (q (w 0x802021c0430ab2 0xe2c02186b506aa 0x2c08e81408087 0x1b402785ff023e) (w 0x164c021863f02a6 0x7e4032842300aa 0x17c060801300c6 0x4380aa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,15705055338),(7,118209714733110),(8,1004404981955240080),(9,1826968),(11,517972787932028935),(12,58830448975883),(15,75264118777692854754156658),(16,4206321567398434693142),(17,193519885615129),(18,1581239),(20,1058472920454586482),(21,1135024762163879953),(22,9298212957725321977899),(23,1826931),(24,14362787926),(25,1004338454991200285),(28,16711934135),(29,1425454),(30,71031254910872691935535127),(31,1837523629521952844),(32,106114617417881),(33,1117019716147740858),(40,119309226369078),(41,130874448009306155230945302),(42,122608432922780),(44,1035949972367917177),(45,69519949760654595725123615),(48,2535566149850188328264132368547871),(49,14966702233),(50,16913260668),(51,1035946121862733938),(52,999899734335611001),(53,9150548933142494634042),(56,999914571366129678),(58,136903627317395),(59,1121514518809354390),(60,139102583791803),(61,569519822770105932082312167526),(62,136904366006386),(63,517973337956999210),(65,96218408689799),(69,1071959527396614283),(73,1837526379173314600),(74,48384350347286),(75,130857454543008),(76,136903426171025),(77,12953321629),(78,999920077984972914),(79,69519949891265581921296415),(80,9335151510463767355568),(81,102258474082319),(82,1139540461721452699),(83,9187518999532653641872),(84,129758144364720),(85,563016481593196636),(92,8389263389),(93,1625818158386462726),(94,124259243548786),(95,100952021201239343393849375),(96,2072733),(97,1017931725769457778),(98,7785363769252576936051),(99,139103993036976),(100,108211184284949480200658982),(101,3154370586),(102,136904701657302),(104,170435509936150),(107,4612199483766395822150),(108,56826829551951517878076912556600156175),(111,139103993200816),(115,117659959230487),(116,212942008510136900825406062598),(117,66526292205590),(118,32039338462675541940060166),(124,67103131458893023280046169),(125,9187455941986816770182),(126,21476384833),(127,1747451636638949393),(128,76170960711863813679972508),(129,15089702383366206349327),(130,463901001343385614),(131,1139547610426368157),(132,2028461336663004930983957629059078),(134,2072631),(137,67103537417881881115041939),(138,14315123796898967052322),(141,17530678889124769464139782),(143,193529550446749),(144,8634044598283698094194),(147,8296436496586472306858337673682978),(148,1071962826669785142),(150,264949393471234821048244518918),(151,126458267345050),(152,130853695856728),(154,2332724718724998253256490438705158),(155,118211594469526),(156,1540278906014588953),(157,292766415063343126),(158,34760417793608120027856927),(159,166029410197518),(161,111830250518345513156714546),(163,1139547608882577584),(165,1135009922716500082),(168,1071986467914776721),(173,842273747042017394),(174,122603667390529),(175,122608499941533),(178,1053964373361049739),(179,196828017123363),(181,1819509228529057826),(186,105565599539230),(190,30225064172451068354248720),(191,1823976541990764550),(192,10847144912192706764806),(196,71939609680754869359984774),(197,168799163856272483143475468774585410043938),(200,747786514375157185341655736334),(201,1841990940500246534),(207,307042076919304344603996602374),(208,1342130966160039946),(209,1342130966965346314),(211,16644579480),(212,7932937721842857205875),(215,1630361895557357579),(216,2304963846186673591222255828938765701367056465831399841826),(223,136905036996753),(226,963872585039945786),(232,353),(237,563016481592795165),(238,23623073869),(242,47834259308566),(246,1135043459901522009),(247,123623216985037856336625674),(248,128108541304966),(250,1071962825931620494),(257,138548934737950),(259,94905289052747901348233258),(264,827030392630063734068028366865),(269,11289668611578937106450),(270,11289920813158069854226),(272,102266258800655),(273,102816619585650),(275,12885393438),(277,139104932823154),(278,4362461225),(279,70730646814484620961644594),(282,3408064),(283,4464571481384053907490),(287,93702598165046504173453352),(290,1824012830304206920),(291,37480390175748646505087004),(292,281367657005209178615998043324359991061566853444878342),(294,9187446934790850691186),(295,1747451636638908488),(300,487304289940056460222706016171861825863714),(301,10402258975),(306,106115422748817),(307,1589839395724034140),(309,30225064131912073161555974),(311,108203104088588605979025455),(314,20605366676720917908702815054700265506),(321,1837523629186318408),(323,136349643120670),(325,463918592455548942),(328,1751918947952836614),(329,307039355139028688265290203164),(336,936836693960564872),(338,118761685311602),(339,1769933346462318598),(341,1441220604597854256),(342,623996741539576004203577925746),(343,792372901440366748789819793422),(344,117570065311063619559219223),(345,14430134386),(346,1017931725500735602),(348,113652235457531251960594505),(349,196819494412358),(350,193522167373904),(354,15089702383366206349318),(355,175938840911937),(356,31133529438104464922918922),(357,36573880323514957748928546),(360,15089589791726120427526),(361,1010260021273981795223036592138),(364,490950639137423432),(366,1058464120469282930),(368,1824026575273435208),(372,14942074387581001416719),(374,14351814606019314769930),(377,14351832620417824284678),(379,1837523629790265373),(380,129208120270962),(382,1396179110094872614),(383,17530678902636118706110479),(384,777520040665260331767813251119),(385,16980123763),(386,1837523629521862681),(387,9187577549076723065042),(390,56630687907854),(393,1837662170403078232),(394,123323420558927864206467101),(396,6490618680823613076419200925523974),(398,630798),(401,124259243802738),(402,143617366974359995321851920390),(404,309515236398254127075517857826),(405,118761685434482),(407,1139531665762771132),(408,58030837683970552075902990),(409,58035302350015978734583834),(410,517972787999858726),(411,70730646814484620961529886),(412,96725355269309309462667282),(413,517961789863288863),(414,15089774440959975768070),(419,1396172513025056790),(420,968390482211733654),(427,1071953480082333735),(433,842271545871089778),(435,123624471534807940591845410),(436,1522263958689046546),(439,70730646787462470421659686),(442,1121500223279333551),(444,14161174642),(445,129757338796113),(453,14362820694),(455,8486186851289478258711),(457,139104865591411),(458,114361021882534),(467,1116971880478400527),(469,199018853261347),(470,134705409843314),(476,136345348079646),(481,157784281145373),(486,117279012911864392695742502),(487,517946396431958042),(489,968391028141899890),(491,119311441690777),(497,23623073880),(500,74961887318285597900062784),(502,1071985919098724522),(505,139104933027954),(508,206716307144792),(521,193522167414871),(532,206716307046488),(533,1693419988130267224),(534,23623073872),(535,206716307144808),(538,14228791441),(539,194621209362531),(541,1711436585663037532),(543,15436898419),(544,1711436585663037500),(547,4575283464424284028962),(557,128657760149651),(562,127558315532430),(565,1925335),(569,1621353597059530792),(570,1621361843598065704),(575,1711436585662906428),(584,9664061455),(587,15906463915),(588,2080555022),(589,1139547609486778482),(592,1504258906229702670),(596,4021867631414115368994),(597,200119438647372),(602,124258908258418),(606,819740898450956342),(613,68725382848541),(615,4362461201),(621,6863013050369096867955),(628,62871485216821909298200716),(631,1035927976699158551),(632,1139532765072941213),(633,9298280537014675341427),(634,753752),(639,63779392733266),(649,9298276030116244635762),(650,138554908500083),(653,12483715223),(656,3691397142),(657,842273746773524594),(666,9335169523761758765171),(667,1139534964968824946),(669,6288294709540321106910483858055195),(677,76473708738656327737770163),(678,58830449360938),(679,432),(682,12953297049),(683,413),(684,8389140539),(685,8121122904),(687,136904701337775),(689,13651153631026661179442),(692,1747451634491129890),(693,282280554242613596177530372119),(696,1842027226665910306),(697,3449143),(698,3481903),(699,3514655),(700,3547451),(701,420),(704,416),(711,11585037196439035723823),(713,428),(714,1071959527396614286),(715,424),(716,3506368),(718,32438948806682),(721,124259646742642),(722,1769969632627982370),(724,100059182391311),(726,138542827659294),(727,139100771729565),(728,3186983),(732,3186987),(735,2080587798),(736,118761685827698),(737,12953297041),(738,333304858486759446),(739,3547439),(742,9866182799),(743,3186995),(746,3350835),(747,120960709116018),(749,1139547610090717298),(752,3547447),(753,1139547609084002418),(754,3416379),(755,492749472505919006510441782560104900788258),(756,13208332681418425950255),(758,139103993143472),(761,126458267099283),(763,1139547610761797777),(764,3547457),(766,2028471242300489109506482273075206),(768,3318099),(769,3318109),(774,123323642009937538569273382),(775,3383631),(778,3514703),(779,321),(780,3187027),(785,175926223003701),(788,6493974576207536177288),(795,175926223003677),(799,3514721),(802,102816619380850),(803,12550815898),(807,569508639874179046496250413171),(808,3481959),(810,6863013045421294633075),(815,8121024600),(816,720976),(818,3481963),(819,569508639874179046496250486899),(826,8389328925),(827,3416435),(828,3449203),(829,8781686107067412504746),(834,157232243359761),(838,105564793733142),(841,563016481593065532),(842,517972787932479526),(844,753744),(846,8486367065094702358570),(848,1139547610090455154),(849,1139547610761756872),(860,1121514514984001650),(864,134155586953330),(884,123617277192009961460531234),(897,1135043455740772441),(920,139096341807169),(921,1139547061005811827),(924,118208976740466),(925,13651153627726985224245),(927,32989308665882),(954,118207835979890),(962,7342541798106049106441000790081576),(966,481918149437308975),(971,463901001410535438),(975,3154370582),(978,32989308600346),(982,12987642871347533709399),(986,1139513522277138547),(987,3383583),(991,124257096065138),(992,29058670640),(993,8486322008206566809616),(999,1139547060939014259),(1000,963872578529910807),(1002,8389361752),(1009,23623311433),(1010,1139547610493419634),(1012,1892574),(1013,12618608874393092939858),(1016,3547423),(1017,837743755846893657),(1019,63779392602162),(1022,7896026202250874249246),(1024,8120885328),(1025,8120705072),(1027,14020088512500382261301),(1029,481917599077490714),(1031,1139541563380875466),(1036,3481935),(1037,1585335796432035869),(1039,2744623),(1040,481918149437284378),(1041,12987624847057311547472),(1043,10537361542),(1044,753681),(1045,1135044009792184435),(1054,896339319089083022074815307806),(1055,139101174358176),(1057,4243233067197262110767),(1059,1117010367546597430),(1060,7261682063565781206096727329161263),(1061,3416445),(1064,579425458704555253046377447483),(1066,7261682063566002567025611843829807),(1068,4243233054552609906714),(1072,1630361895557537869),(1073,8634112156672665083962),(1075,8634112154473641828406),(1084,1053905541636317214),(1087,1837534625711849512),(1088,1117023565311164592),(1089,1035930179346415643),(1091,1071987015254663207),(1093,126449676247070),(1094,1288059733152096281),(1096,130853695758441),(1104,1819512527466618890),(1107,1135043453391888414),(1108,11142315338119445266446),(1110,2351296),(1120,16980353224),(1121,1139532765609935048),(1123,1818670),(1124,289708195511483158092864307218),(1128,130854568714382),(1130,3416427),(1131,139103993348266),(1137,13208413748962376736809),(1139,1396163716932059167),(1142,3449191),(1147,9298194926832661831741),(1148,1053964373361049804),(1151,8634112159971199967296),(1162,76473745614130626738913456),(1168,999917328870744214),(1169,6715398548333900587023),(1170,122059885224090),(1171,1139540462862344349),(1174,68727597850712),(1178,247725470450442262),(1180,175930249584669),(1197,175930249584699),(1206,1117010367815032890),(1207,3514711),(1210,8486502191785355919560),(1215,157232243326993),(1217,1288077325875011610),(1220,136905574113496),(1222,175930249584693),(1228,1925342),(1230,999914579554689163),(1231,75264118773201901591347400),(1244,1288077325875011598),(1247,118761685926038),(1253,8781442908838840983698),(1257,102816284008587),(1260,1504242962169978911),(1263,16980074635),(1266,122060556288027),(1286,11142045110595588571147),(1287,136903762043084),(1292,183624683593798),(1295,1625854444552126498),(1305,15772434637),(1312,1630361895557636173),(1314,1949911),(1315,1540287703315832914),(1317,1292580925502439455),(1318,1139532765609566362),(1320,4362559517),(1321,122060555894859),(1325,14832697501),(1326,1139547059998621724),(1329,12618090908207934595091),(1330,203417369329699),(1331,8120926233),(1335,9150638968851158327395),(1343,16980254750),(1346,117269494144196338226946082),(1347,200119438647377),(1349,122105197422654854925770786),(1350,139100771664029),(1356,130853629116558),(1361,1139532765609918618),(1363,13651113095330338922551),(1380,1396179110363324454),(1382,136355214311599),(1388,139100771729562),(1389,213313578180684),(1396,1441237651054665758),(1397,15772434619),(1398,562985691509047338),(1399,105557411618831),(1402,8781492448984833540251),(1404,824256600088977543),(1410,139104865796271),(1417,139103993348285),(1419,1053964372689502346),(1420,139102986543292),(1425,67103352950441142543122578),(1431,532528),(1432,130307094601894),(1436,532540),(1437,1548353),(1439,6174736449),(1443,16980582593),(1446,999920077649698973),(1447,13355929156955920621615),(1451,139104060145757),(1460,15772401839),(1467,1441220608355999797),(1468,21475369020),(1470,1504258906229432337),(1474,13208386729564038815782),(1491,9150404784419448447030),(1503,1396179110363324438),(1514,963870386016215063),(1518,963872585039691799),(1520,11437499296285878313007),(1522,1630433370859986986),(1527,12322888959833321889823),(1531,157233317142550),(1533,921139219441970303187357696050),(1549,108816532174561988472799270),(1551,136904701247659),(1560,1818799),(1568,13430860056902564069418),(1569,1328616869145673762),(1581,6493974569610130817105),(1601,16980345019),(1618,9150449799520839917599),(1624,7379544394185233875084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10042028267023d 0x13dc1d6808f00ae 0x2cc44c489cb030e 0x29c60f85cd094a) (w 0x11dc0fc846509a6 0x18c2118551019a 0x41c01780650026 0x1d12027c04300aa)) (q (w 0x316a02bc7470ab2 0x101452d842d006e 0x23440a2403782a6 0x260c4dc810b00e6) (w 0x15c01b81750aa2 0x7dc2c985770c7e 0xe2c027815300da 0x19400980630846))) (q (q (w 0x10c02a8039020e 0x1c5c4bf86c2806f 0x10e2c988010aee 0xe7c38b83a70695) (w 0x10c33088010c2a 0x2b3403140438b26 0xf2027c0370026 0x843d0403d81ca)) (q (w 0xbc02ac0eb0e56 0x17e01c804e80af 0x13c00fc01f0025 0x13e017805f006e) (w 0x19200fc02f003d 0xb5c1de8b0501ae 0xd5435e86bb0d86 0x10c0098063005e)))) (q (q (q (w 0x10e01b84230716 0xd3c1ca818300f5 0x4c031882303ee 0x18fc017843d0f7e) (w 0xdc211804f0b26 0x220444380c8809f 0x108c1c5855103fe 0x15ec47685930c2a)) (q (w 0x4c0318037009e 0xd4412340438086 0x13d43f580d70fc6 0x1d5416b80330cc2) (w 0x1d1c3a68745108e 0x25bc31f80e509de 0xe2c017859300aa 0xce02180370846))) (q (q (w 0xef4398828500c9 0x1c1c38487171672 0xce211838b0066 0xcc01b801f0072) (w 0x2c09286448067 0xbc11189d315f2 0x1dda01bc01300c6 0x25442383bd00a6)) (q (w 0xc42a7801300c6 0xe601980370846 0x1c7442382370ea9 0x112c01c80e50e8e) (w 0xcc01b84230062 0x1c5c1de815c8073 0x8fa021c4230062 0x10c384404f9886))))) (q (q (q (q (w 0xcc01b80390087 0x2bd41b186468073 0x22c2ca81f7011a 0x18c0178551034a) (w 0x157c031402f8026 0xe601980390026 0x183c1aa86390579 0x1d3c01780bf0d62)) (q (w 0xcc01b80310eaa 0x15a029c0390846 0xc402980e50072 0x10c2118033006e) (w 0x7a021c033006e 0x10c01980370072 0xce52589b8803f 0x5b4019837b0405))) (q (q (w 0x70c03981df0252 0xadc41f81f5036e 0x154400881fb02b2 0x108c018801300c6) (w 0x1eb2008c01f004a 0x4403c802f03a2 0xc4009806302be 0x94c00f80250846)) (q (w 0x2da4008c01f0026 0x1d9c49687688027 0xbe0088998803f 0xce10e82e90ba5) (w 0x10b201bc0111861 0xc4a01cc3510816 0xe445514043860a 0x31c2f682cd0142)))) (q (q (q (w 0x16ea029c0110726 0x84202ac1a102fe 0x19843f88615076a 0x15e008854f0b26) (w 0x17e26280110aa5 0xfa031c1811419 0x21c31c82c50072 0x126404a85570b7e)) (q (w 0x1ee209876680cb 0xc4a045c0e500c9 0x256c3d7408d807e 0x15e1aa8056811f) (w 0xb62050cb3b0a8d 0xf1418940a7880e 0x2fe01c87e30506 0x2a064c0110fd1))) (q (q (w 0x42c3ba40cd82ca 0x3840a740eb819e 0x4763ba838a820f 0x40e24c81030b7d) (w 0x40c07080db0325 0x4fc1798a848207 0x1f3a08fc14d055e 0x299a092c0c9087e)) (q (w 0x2b41ff80e9080a 0x1e7c065810b0032 0xe6c18b8c310076 0x1640358005001a) (w 0x1d8c3a2876110c6 0x1ae008871f0ece 0x1f8c0d881790491 0x1bd40f4819b1152)))))) (q (q (q (q (q (w 0x4fc19886f90dfa 0x220c0888119063a 0x18e406480cb0112 0x153c2e385570d06) (w 0xe4c092806b118e 0x2a12094c0110192 0xa443cc87a71086 0x2764002801d00b2)) (q (w 0xcc41ff8309062e 0x2240858119022e 0x164c30a879f0196 0x442bd867914ca) (w 0xec00888f906c2 0x1ac094841b006e 0x4a60648393024a 0x137c050c4f70141))) (q (q (w 0x12f420d88f906c2 0x19e4035812910ce 0x3241c981250af6 0x185c163406b8022) (w 0x91417b81dc8253 0x4ce146816b0ae2 0xa4c27e823109c1 0x1cc447183c50266)) (q (w 0x1d844318b790fc6 0x14b43af871f0ece 0x23b42ab86390bde 0x9aa099c57b0cf2) (w 0x5cc0bd81af01b6 0x8f4219813b0502 0x1be437386f516f2 0x15cc2ab85ef0dee)))) (q (q (q (w 0x50652882150af6 0x23e41b080a109c5 0x286008857b0cf2 0x854050841b0281) (w 0x8d446a83930266 0x1ae064806b0252 0x42c0888a5d07fd 0x6a402c40a18022)) (q (w 0x2040a641298022 0x47e311811e8267 0x1d8427c8127017d 0x1d7c38f87670ed2) (w 0x1ac2ab86830c72 0x17bc04741278192 0x256c3d1408f8aae 0x20c01586c48283))) (q (q (w 0x4402c80690252 0xec044811e8057 0x164c2bb879b0056 0x16400681410b8e) (w 0x442ab85ef0a9e 0x11fc0538440823f 0x47c27c8039050a 0x1a4431c84810fc6)) (q (w 0x1a12053c08f0aae 0x5dc0be856905e6 0x8f4140817b031e 0x1e6c396821516f2) (w 0x200c4ad87a30eae 0x17bc09380a7011e 0x15cc2c985770aae 0x23e064806b0af6))))) (q (q (q (q (w 0x1a62053c5d5017d 0xca41e282cb10c2 0x2de4471801f085e 0x138405b80a70436) (w 0x19e446a8b770572 0x17e431f868311da 0x13fc2ab857b046a 0x218c2a784f90b26)) (q (w 0x1d9c3b187690ec2 0x1e8a00fc75f0e3e 0xbcc56d402b8056 0x153418f80a78196) (w 0xac01d802d169e 0x10cc3968059001a 0x8d446a87a30f52 0x36c464402b8022))) (q (q (w 0x239c27284e10502 0x8545bc88e30a42 0x23b433c802b0eae 0x10cc2bd85f90bc2) (w 0x1e6c39687a90a9e 0x23c00f87a30f5e 0x7c2ac80c900d6 0x7e064806b011e)) (q (w 0x19fc5fd825f1881 0x19e414085710cde 0x63c19a402b8af6 0x2ce4597802b032a) (w 0x66c2f3402b8866 0x1bdc37386f50866 0x444f2406b8df2 0x10a208fc309011f)))) (q (q (q (w 0x238c238874701f2 0xd84058817f02d6 0x1394067801509fa 0x97c2df814d045e) (w 0x121403f804d04c6 0x1dc43ac876f0e42 0x164c2bb85570d06 0x23542bd867911da)) (q (w 0x443b988ff046a 0xf14122866c824f 0x13d443082f1150e 0x12945ab81418d32) (w 0x1de43b7827f024e 0x1dcc47f823511aa 0x1d1c1768bbe824f 0xf141c5824f0252))) (q (q (w 0x13d4209886105e2 0x18e43b787210d32 0xec2bd85730aae 0x12140268759169e) (w 0x1dc403f823511aa 0x16406784da8253 0x101404783330b7e 0x121401d83090252)) (q (w 0x8d446a8759169e 0x23e008877311fe 0x444208837d0a69 0x4a620287790eb2) (w 0x53400a8219033d 0x4a42df87a50e7e 0x2904255866d0c06 0x49c04784a50282))))))) (q (q (q (q (q (q (w 0x15dc3bb87590ede 0x23fc11a88d50b26 0x1de409287730192 0xfa43a3408f803e) (w 0x2fc0c98103001a 0x1dbc3908119022e 0x18e404787770eb2 0x44064801f0aae)) (q (w 0x101c165842e824b 0x1c8405588070816 0x1a4434184f90eb2 0x8640c941278aae) (w 0x65c2ce80bf0102 0x5409384a5093a 0x10fc09285bf029a 0x1dc43ac876f0e42))) (q (q (w 0x155c31c8777011e 0x32400f85930aee 0x17f43494125897e 0xb2a094c11904c2) (w 0x3e41f1842b080e 0x3409485bf019e 0x1c840938059094e 0x1a0c31c87710ede)) (q (w 0x1d64107855709f2 0x1dcc428801106c2 0x15ec47686830572 0x8bc47f84ff0ee2) (w 0x23c2ab84f9024a 0x32400f87590eee 0x23e261803a803f 0x2741848bef0715)))) (q (q (q (w 0xec1f1840507fe 0x1d8402c8c310fe6 0x164c30a85570c72 0x30c4b640f98022) (w 0x3e41638731087a 0x155c2f78767003e 0x1e8207cc7690192 0x4962c9861517de)) (q (w 0x494093c0370075 0xc2420d809d0716 0x42c3d780a10dfa 0x1cc2050c0110222) (w 0x49600880590fe6 0x4a606182c70879 0xe2c0a0c3bd0e61 0x155c2f781250252))) (q (q (w 0x2a092c01f0192 0x1fcc21e811305ba 0x105427a85130e06 0xacc04e8925080a) (w 0xd8452341138022 0x104c094c40507fa 0x42c089838b03da 0x164c4b785570c72)) (q (w 0x49437f80110f46 0x42c07c80a10222 0x82050c0c9003e 0x16207cc30d0292) (w 0x44e3ba801101ee 0x47606780e50239 0x49626381831531 0x4461880cb0075))))) (q (q (q (q (w 0x33600880cc828b 0x1f42050c0a10289 0x340c9414f8186 0x5760088059017e) (w 0x1ea089c1130ecd 0x18e43b0896d0252 0x42c2ab859312de 0x46a03dc0110716)) (q (w 0x12c05680e31272 0x155c2f780f90042 0x42c089807a81f3 0x10f203dc0c9003e) (w 0x28c156803b024a 0xacc49083b305ce 0x572089c01100e6 0x49638f875f0102))) (q (q (w 0x2ddc1748a8b165d 0x492094c5570bde 0x33c089838b01ba 0x15dc03d85bf029a) (w 0x14b42ab85930c72 0x3243b3801f0142 0xc6c02580ec80f7 0x38c025c4a1069a)) (q (w 0x2842ac807a81db 0x126405982fe80f7 0x14b4210812b0a42 0x4bc06787450e3e) (w 0xacc3ba809d124a 0x1ec00f80a10192 0x252089c0110216 0x2561c580e512da)))) (q (q (q (w 0x16fc03d87450226 0x175c20c86ec8227 0xed41eb83110996 0x33c06a832b0da2) (w 0x324061843d0226 0x1ec3a280a1003e 0x156403d8745012a 0xf0c0a6407b8142)) (q (w 0x5740818746812b 0x291a050c779017e 0x2741b0838b077a 0x284008841b149a) (w 0x44408c81170dde 0x1d643b787210216 0x25bc2ab86390ee2 0x7c3bb81450b26))) (q (q (w 0x41a00fc0c900f6 0x11f4126407b810e 0x12fc05484d7095e 0x46408b82c8813b) (w 0x19e07a80668143 0x2452054c2510389 0x2fe46083d508fa 0x13942428233088d)) (q (w 0xffc1b0830909be 0x1d8c43180bf07fa 0x1c7c097843501be 0x44296857b0cf2) (w 0x38c19e803e81eb 0x3d41c5813d17de 0x2b435981e703d2 0x133c3e0831d0216)))))) (q (q (q (q (q (w 0xec05180cb0f3e 0x153c38f875f1862 0x443b085930c2a 0xc1412886d08207) (w 0x10141f1898d0ae2 0x41e3b4871f0ebe 0x4bc507882b0599 0xc92089c43f1466)) (q (w 0x13944ec850105b6 0xffc1b0830909be 0x218c00c801107fa 0x7a408381130ec6) (w 0x1e7c3e0810b015a 0x8e401b803b0196 0x18542f7854f0e3e 0xe42bd86790b26))) (q (q (w 0x1d842ab86390ed2 0xe2c054813c820f 0x8d446a8103020e 0x7c3af871f0ec2) (w 0x235c0da80c68153 0x220c04a40c79626 0xa0403540958dee 0x2ce431b88d503d2)) (q (w 0x155c2f782350662 0x31c01d852d0836 0x1ae0088c31087e 0xc6459f82c30821) (w 0xec40c983b50c6a 0xc244ec82cf003a 0x33c0f4813f07fe 0x42c0888119022e)))) (q (q (q (w 0xc742f786150b8e 0x153c065879f0662 0x2a403585570b26 0x30c401d80890a5a) (w 0x1bd401f406b8022 0x40e202841b09ea 0xc343ce81811151 0x16cc08183ff0612)) (q (w 0x7a40b381ef054e 0x44408c811701c6 0x15dc47685c70216 0x32c3cf8331063a) (w 0xe2c2c9857b0a9e 0xec04480c700d6 0x2a421f82391862 0xdb44cf406b8022))) (q (q (w 0xf5441541078022 0x22a43ca83188227 0x193c32a800d02da 0x171c06781e9027e) (w 0x32c3cf83310bde 0xec04485570a9e 0x41c16680371466 0x7c21f85f30226)) (q (w 0x496064806b0152 0x13d401f895b0f35 0x1e8a095c5570bde 0xfea046c793011a) (w 0x1a54184816d018a 0x23416b830d0096 0x42c162812b080a 0x53406780dd01c6))))) (q (q (q (q (w 0x155c31c831d0932 0x59c2c986150aee 0x12e008857b11da 0xd0c0958a630325) (w 0x164c4b7869906a2 0x1e8a062c081010e 0xfc09e40dd8ab2 0x298c0c982bb027b)) (q (w 0x31406e82d71432 0x185402580870102 0x23b40b3859312de 0x294c186404b8af6) (w 0x4ac0468405010f 0x494025838a811b 0x12e06480a900d6 0x1dd2035c41b0129))) (q (q (w 0x6fc4ba40958a36 0xf8c21d83b5094a 0x14a415240a98022 0x18e40548405019a) (w 0x5342cd87b71096 0x13dc3b480950216 0x10f436085db096a 0xd543598205013a)) (q (w 0xacc0338071069e 0x9445ee40718022 0x1d84038838b0042 0xc1a038c0890e3e) (w 0x4415983f30936 0x171416785c0812b 0xc2406780f701f6 0xacc2018775124a)))) (q (q (q (w 0xa14016409d8022 0x12d4104826904da 0xacc04a802f087a 0x42c0a6859b0bca) (w 0x1c40448067013a 0x19e035822a805b 0xc740338103010d 0x59c162808d0022)) (q (w 0x23b4085811101c6 0x32c3cf831d0c72 0xb41c585570af6 0xec008808900e2) (w 0x12c064801f006e 0x12b42fb80de805b 0xc7408580f48097 0xec05180cb03d2))) (q (q (w 0x1acc597803703ce 0x22a435f406780ae 0x9fc2c7406b8f86 0x2c6410a888d0dba) (w 0xec402883d9141e 0xffc18489d9059e 0x4bc0358435017e 0x2240f3810b019e)) (q (w 0x15c59780cb0f3e 0x171c2c986150aee 0x31c008854f0af2 0x10fc03380370076) (w 0x4d41a8831480cf 0x79404080d90326 0x260c03d83bb14c6 0x16c16b80e51372)))))))) (q (q (q (q (q (q (q (w 0x1d7c38f87610e8a 0x25bc2bb85570c72 0xd5c22840718b26 0x1d4443382d70d2a) (w 0x7fc025833b0e9e 0x130c2bd88ed013e 0x2d3c07180a68097 0x1d44433879f063a)) (q (w 0xcec01d80c70b52 0xe2c03881670096 0x15ec476852d00ce 0x32421f823511aa) (w 0xf32025c01f005a 0x2cbc3cf81e90562 0xec0518177020a 0x28cc35988630132))) (q (q (w 0x1d843a282cd00ae 0x15ec47685190e3e 0x1b12033c107087e 0x1ee2ab85ef12b6) (w 0xaa040c5590f51 0x256c1d587a30f36 0x7fc0a884a50102 0x14641668a3300f6)) (q (w 0x130c21f85570bde 0x7c401384e880f7 0x1bac27983b100de 0x1ea2013c01100a2) (w 0x2bb43d1405192b6 0x1440cd810500df 0x1ac21a8027042a 0x2240f38111019e)))) (q (q (q (w 0xec59780cb0f3e 0x155c2f7805700f6 0x28cc033854f0b8e 0x10fc0898107059a) (w 0xb140998192804f 0x19401f8a6301c6 0x1d5c02d82d70072 0x59c19d874f0e9a)) (q (w 0x25bc2bb85570c72 0x1c42bd88ed0b26 0x235402580270716 0xb400f80c9046a) (w 0x1a841bc8228804f 0x256c3ab404b8bb6 0x155c2f787450096 0xe2c010803d087a))) (q (q (w 0xf63a7871d001e 0x249a025c0d103c5 0x2f941ff40518836 0x146008841b00a2) (w 0x1394270838306d1 0x86072802080af 0x36c0b1804500a9 0x1e7a00ac015079e)) (q (w 0x1fa022c10b023a 0x1443d140559122 0x5dc3c9888300c2 0x854085853b02c2) (w 0x15ec2b9819b10b2 0x160446a854f0b8e 0x116022805b8192 0x260c030c0c30715))))) (q (q (q (q (w 0x164c2bb805b008a 0xec064843d004a 0x942d488a8808b 0x424074405b8076) (w 0x1d5c3cf8313027a 0x45c16286eb00a2 0x1d3408581110232 0xc7c2ab86390e3a)) (q (w 0x23540cd874f00fe 0x32c06480250b02 0x15342e3805b02f2 0xec0cd88670a9e) (w 0x9406480450e9e 0x3fc01f866080b7 0x8cc23f84070816 0x28417982890f1a))) (q (q (w 0x126445481ef01c6 0x1d3c01d86b11246 0x1a4408c871d0e9a 0x171c2c985770aae) (w 0x17240f9403f8a9e 0x64445482f302e2 0x1d3c154814901c6 0x171c007838b0e3a)) (q (w 0x2fdc01280c90a9e 0x1443ab803f0122 0x164c2c0857711aa 0x444375800f0716) (w 0x66c06480250216 0xfe02d80450076 0x2bc11880330299 0x202c41085bf0aee)))) (q (q (q (w 0x1c7402d803f0b26 0x2401b803b008a 0xce0088999004a 0x4b200ac0150299) (w 0x90c0428217041a 0xde2bd85730932 0x1d14064843d029d 0x53c3a2403f804a)) (q (w 0xcc01f4045887a 0x1d143b081770482 0x94019857b0ae6 0x20a201fc1270192) (w 0x64c2e481f305ee 0x6415881950236 0x28c06581050f2e 0x5dc424836f05de))) (q (q (w 0x1d8438f875f0552 0x218c2bd88ed0ec6 0x36c07080c9007e 0x14601280330e8a) (w 0xd3c08680b90ed1 0x1340c9405b872a 0x1a6403f848505ee 0x135c269834f094a)) (q (w 0xdbc5c282ef08da 0x104376805b02da 0x14401d84c303fa 0x38406a80db0da2) (w 0x1d143b0871f0ebe 0x23542bd88ed0ec6 0xfc43180250b02 0x2e12020c0330192)))))) (q (q (q (q (q (w 0x7840b6819700aa 0xec26181fd03c6 0x10424c80730146 0x23b43b18761007e) (w 0xfe06480330af6 0x414024817f1141 0x10606d80e10292 0x3941c5846b007d)) (q (w 0x13601980250e8a 0x12fc3a281fd0095 0x1cc2bd8573007e 0x94019804d0932) (w 0xcc02684990442 0x20f421981428067 0x62c2f4403f8e22 0x20f421981770097))) (q (q (w 0x23542bd88ed0e22 0x66c380870f0b02 0x4c5f0803a809b 0xcc2a785e10e0e) (w 0x1b92009c0330e22 0x1c6438b81db0136 0x4e02f801280a3 0x2d3a02ac477012d)) (q (w 0x434028404b8096 0xada028c0330e0e 0x16e01281fd06ea 0x16c01d803f0b1d) (w 0xcc3838719042a 0x19e446a8051168e 0x153c2bd85810af2 0x154028405b8012)))) (q (q (q (w 0x4e009805b0982 0x8543c6803f0099 0x160446a857b0cf2 0x1b241298716807f) (w 0x222c06b8139077a 0x1fa421e80c30716 0x164c4b7870f004a 0xcc38c80110066)) (q (w 0x4e009802f021a 0xb5c32484370a99 0x104c06b82e1067e 0x18fc3f18801077a) (w 0x4c382404d8b26 0x182009c033004a 0x81c03f40238046 0x13840fe867b032e))) (q (q (w 0xfc43c82150076 0x153c2bc8711004a 0x14638c857b0cf2 0x55435583550405) (w 0xfc047405582b2 0x94011403f80a2 0x19d41df80608047 0xd5435581570dca)) (q (w 0x154364803f0046 0x164c31f810d0e32 0x4c01980250e0e 0x26017843d0012) (w 0x2492009c0110805 0x444ce40238022 0x14600888c2807f 0x2d3202ac0111645))))) (q (q (q (q (w 0x4458b405b8022 0x166008805880bf 0x592030c0111499 0x441f440658022) (w 0x1ae008845a80cf 0x1a2038c0110559 0x4408040698022 0x1ee00884f080e7)) (q (w 0x22008c0111241 0x229c55340098192 0x206383871110f2 0x199a042c1c90311) (w 0x72434640878392 0x1a6034803a811b 0x1c1201dc0830075 0x2601980250012))) (q (q (w 0xce224844309c1 0x3842b482f30029 0x1fc459c813b0502 0x15ec33c80330a9e) (w 0x9c3834015842a 0xb32041c0090eb2 0x23e507882b020e 0x1c84384808b0ef1)) (q (w 0x1c6401087a28117 0x862bd88ed02ce 0xa040c78161009d 0x178459c8b2f1592) (w 0x15ec33c80330a9e 0xc04155404f842a 0xa142fc85e10af2 0x66c5f0806e8123)))) (q (q (q (w 0xe24165406f842a 0x2664ad8718812f 0x8e406180210061 0x26e50f84748043) (w 0x5840b9802b0029 0x153c2f08ac9009e 0x854019858111aa 0x12a00ac57b0cf2)) (q (w 0x1dc447f819b02ee 0x235447687210ee6 0x19e410a80330b02 0x7c040404b8af6) (w 0x4342bd86790012 0x1dc369404f805e 0x239c06780d50062 0xd8410a8239177e))) (q (q (w 0x178447f870909ca 0x15ec33c82150a9e 0x256c00a871880ef 0x146403b85570bde) (w 0xbc08680090106 0xa3c12c4015809e 0x155c2f78b79165e 0x5dc03bc57b11da)) (q (w 0x1d6443187610ed2 0x434004871f0ebe 0x14c45a74081805e 0x8bc47f804b0f1a) (w 0x8542c088d50ee6 0x1bc04887a88097 0x146400a80810096 0x242a785e1009e))))))) (q (q (q (q (q (q (w 0xc200ac02f021a 0x1142df80c301f2 0x54017843d0472 0x1d8400487590e3e) (w 0x116383810d0ed2 0x90414781e90ad5 0x17bc5bc8b2f047a 0x12e2a785e10aae)) (q (w 0x1dbc061808b0061 0x5421e82390012 0x13e022802f021a 0xbc21e810d0041) (w 0x155c2f7895b002a 0x24a00ac04f008a 0x32400a40218dd2 0xee034803a802b))) (q (q (w 0x1c10280870c51 0x54382803501de 0x5438280590076 0x1e004801f0e2e) (w 0x10d440083d30715 0x3bc00382a1069e 0x1c1438b8059006a 0x32400a8009003e)) (q (w 0xa041a88096800f 0xee427a855b0cbe 0xd638087171672 0x1c3838711050e) (w 0xee004801f0e12 0x2cbc0f382870261 0xec022c4c10e2e 0x2400f8709000e)))) (q (q (q (w 0x1c1c01a8710800f 0x2400f82870e12 0x54c022800702a6 0x2400f8709000e) (w 0x1c2426786aa800f 0x1c0938009003e 0x1c1c5288708800f 0x1c3728009003e)) (q (w 0xf2003c009003e 0x54004802d004e 0x7c1288746803f 0x5600380150012) (w 0xe2406388ff09bd 0x10441a985fd0ef2 0x198427a8313087e 0x19dc08487750c5e))) (q (q (w 0x46408882f3058a 0x18fc06780d30216 0x2340658235063a 0x1dbc39087590b32) (w 0x5400486d315de 0x9e0038127003e 0x1dc4013828b0715 0x2400f8aef0da6)) (q (w 0x560938015000e 0x14b4063802b0e25 0x1c3c38087070a32 0x8d446a87110e12) (w 0x25400fc43f0012 0x155c2f7895b0e32 0x5400487090e0e 0x7c04c4027800e))))) (q (q (q (q (w 0x155c2f787090e0e 0x7e00a80070012 0x8ac25c81bf1181 0x1aac00f85ad000e) (w 0x1c24383812716fa 0x2064004838b0e22 0x1e00a80270b2e 0x1a004c0390085)) (q (w 0x91454540078192 0x7e12e8006802b 0x106c03084970a95 0x48c14f807b0b5e) (w 0x1ed40034027800e 0xb60d980068057 0x1a01ac363000d 0x9c4003403b8246))) (q (q (w 0x11613c8006807b 0x1a027c27b000d 0x9f4003406184ee 0x1be00f81a280d3) (w 0x1a03dc01f0435 0xa6400340818446 0x21e14a80068107 0x1a045c29d000d)) (q (w 0x9cc003408d8536 0x24e29180068123 0x1a01fc03f000d 0x16c003409795b2) (w 0x266546800680b7 0x1a04ec265000d 0x1914003406b80d6 0x2865758006813f)))) (q (q (q (w 0x1a051c01f0649 0x1e400340a79906 0x2a60ad800680f3 0xce205fc14b000d) (w 0x277c00340c3803e 0x31600f80f8800f 0x12a020c01f0081 0x219c272401f803e)) (q (w 0x12e06d80af0162 0xacc15a80710015 0x2304197805080e3 0x192008c0110692) (w 0xacc03885170b46 0x23403940518d82 0x8e15980450046 0x219c3ab8ba709bd))) (q (q (w 0x19653787a0808b 0xcda038c8030e11 0xe3c2904073914e 0x2362bd8573047a) (w 0x532063c69d024d 0x13a020c4990082 0x13f4117404f8412 0x12c070812d041a)) (q (w 0x11c434a8275006e 0x1dbc3b9885502ee 0x1dc43bb87470e42 0x19e42cb86510e12) (w 0x73459740378af6 0x129407e873281a3 0x35e2ab85ef00fe 0x138206cc1cb0f81)))))) (q (q (q (q (q (w 0xc27e85d10186 0x12c00e80c3825a 0x155c2f781cd0932 0x67438e857b0cf2) (w 0x114c23884570ea2 0x219c2a7874d01b2 0x2cbc3a785970ca2 0x1d3c3aa875101ae)) (q (w 0x13a06cc127021a 0x35c11e827f032e 0x1c14389822702ee 0x15cc01b80d90e22) (w 0xc0c296802f0af6 0x79c2f64037824e 0x65c35180c7165e 0x13e46b8a33095a))) (q (q (w 0x2b6a063c10d0e8d 0x15340bc831f0522 0x165c2ba81d900fe 0x306c16d80ba81af) (w 0x7a406b81cb0d2a 0x22459780ad0032 0x219c3a880cb0f3e 0x14b4086871d0e9e)) (q (w 0x2ee2cb86510a32 0x31c05d810d0e09 0x49c1818037009e 0x4fc0204037887e) (w 0x165c2ba85930aee 0xfe417a80208083 0x17bc3418b79085e 0x238c222816a8043)))) (q (q (q (w 0x674219826f02fe 0x414020804b01c2 0x19442ba8499027e 0x5dc17e86790b2e) (w 0x49c044857b0ae6 0x6740c9860c809f 0x41402580e1032a 0x15ec33c84990f2e)) (q (w 0x165c328817708a6 0x1943d380890177 0x13e093804f0e56 0x11cc32b861906d1) (w 0x10bc3fb837f05ea 0x1a0c0b7823b125a 0x10ba063c4f90aae 0x75c0ec812d032a))) (q (q (w 0x12c07080c705fa 0x164c2bb84991372 0x165c2ba85570d06 0x1e4c2bd86790ae6) (w 0x1e8c04484f90f3a 0x13e093804f0f42 0x153400b804704d5 0xb6c0964017820a)) (q (w 0x138417e8217002e 0x21e40bb88e30bd2 0x1c4445387170e26 0x194402787010e1e) (w 0x15ec33c85730b2e 0xc9c2fe4017824e 0x28c11886930882 0x7434a4047816e))))) (q (q (q (q (w 0x53400c804702f2 0x1a442c985770932 0xae42bd867909c2 0x155c34185970ca2) (w 0x2e9c3a885a9008f 0x1143ab88670eaa 0x1c743a6874f0e0a 0xbc2bd8679002e)) (q (w 0x2ea00bc037024e 0x15d409f80410866 0x49c28c80890b2e 0x54c0368cb08083) (w 0x2ce435e827f11ee 0x11b41298855099e 0xf644df85150a56 0x35401886db0226))) (q (q (w 0x15dc24c89b9019e 0x49c2cb86510b26 0x10609380890082 0x1163cb81950135) (w 0x129426c835b011d 0x8141a28031090a 0x1cec02284911116 0x9bc2f4846d05de)) (q (w 0x1c44389871910f2 0x19e402087010e1e 0x165c2bd86510cca 0x146401b8127005e) (w 0x21c0304041802e 0x8241188b790e8e 0x1d34164850109c2 0x15ec33c85570bde)))) (q (q (q (w 0x6540c9887e809f 0xcd40eb801d05de 0xa3c59c40618d2a 0x64027806080db) (w 0x146424c814d0096 0x164c2bb87570e3a 0x15ec33c85970aea 0x16a43a888670e9e)) (q (w 0x5c02087050142 0x5e21f8127006e 0x5a01bc0cb0e09 0x292020c12704b6) (w 0x235c256880f0122 0x42c0a2404b897e 0x138410b812c809f 0x41402284f911c6))) (q (q (w 0xbbc2bd86790e76 0x194413781770d2a 0x2e437240458b2e 0x11424883430b86) (w 0x1a5416d870f0e02 0x1c6443c812702ee 0x104388802f0e26 0x11400e8240810f)) (q (w 0x15ec38787010ae6 0x1232022c1770d2a 0x1994022834501a2 0x1a542cb871910f2) (w 0x1c2438881770e26 0x49c0178041010e 0x11613a86948083 0x5dc02281970055))))))))) (q (q (q (q (q (q (q (w 0x1c44380870f0e26 0x5c020852d009e 0x42c01b802f024e 0x5e0648127002e) (w 0x262015c12d03b1 0x1ba40214027804e 0x1061468b78806f 0x15a021c04709fd)) (q (w 0x64c104861b027a 0x5b40bc824b0006 0x33c056801900c2 0x32c18e85c70cf2) (w 0x23fc2a7857b0f3e 0x1c843b787730ee2 0xe28c802515de 0x424169840909e9))) (q (q (w 0x30437c810f05a2 0x1b743ce831d01a6 0x11e2c986150f2a 0x198427a835305ed) (w 0x1bdc08782d10212 0x1b6c18e80d30182 0x35c0e58060809f 0x4fc05684330032)) (q (w 0x13a02bc54f0b8e 0x94402380570f26 0x1e7c065852d0a32 0xbc2a785c7027e) (w 0xb5c07640478112 0x21e12886da809f 0x3240018047165d 0x11e0938017005e)))) (q (q (q (w 0x18fc01c80371671 0x1e8c04380378b26 0x4fc59781e90f26 0xe6044854f0b8e) (w 0x21e3d480370db9 0xa3c03b80190591 0x2b404380570866 0x153c2e3813f03d2)) (q (w 0x34c05140779672 0x1e5401986d90032 0x15ec33c844302d2 0x146411c8077015a) (w 0x4fc59780cb0f3e 0x944044854f0b8e 0xd9a01cc02f0072 0x17bc31c800903d2))) (q (q (w 0x16c40c0802a8013 0xa015c1e9150a 0x324023802f0072 0x18a001c017024e) (w 0x2a2c542817f0b62 0x138201cc13f03d2 0x1ec4ec81d90906 0xac2e7801d0036)) (q (w 0x1bc0ec401d950a 0x16e4000801b0057 0x60568a850072 0x19e42c986150039) (w 0x153c2e3813f0af6 0x2cc2b1401b8112 0x16fc24c8129016a 0x1fda00ec57b0cf2))))) (q (q (q (q (w 0x75201cc0af0162 0x1db40f38bef103e 0x2914184819700a6 0x12fc40788d70096) (w 0x8ba023c025024e 0xa44104824f09f6 0xc743f1800d012e 0x1ddc3b7872100ce)) (q (w 0x2b401285930c7e 0x1e7c06580190216 0x1de4023877311fe 0x943b88127087e) (w 0x1dcc47f8042801b 0x1ddc00684f9005e 0x2bbc390876f0ee2 0x49c00b80250472))) (q (q (w 0x52006c0030192 0x1f0200ac4fd09f6 0x1e7c3d387a100ae 0x11e2a780890196) (w 0xcc3fb8015165d 0x25c02f820906c2 0x16418e87e3000a 0x15ec33c85930c7e)) (q (w 0x153c2e38089027e 0x49c02380cb0216 0x1a5416d80c2800b 0x7a400c80d70396) (w 0x1e6c3d487c10866 0x2b402380050f46 0x2243cf80cb027e 0x153c2e385f90472)))) (q (q (q (w 0x16093857b0cf2 0x2cbc0e681cf0089 0x5c0178004808b 0x1600680030192) (w 0x1e843e08b770001 0x171c09f85f90f26 0x11e056804e8003 0x12040238a450f1d)) (q (w 0x18540938089097e 0x42e3813f0b26 0x1204044879f0196 0x12e09382390a9e) (w 0xb041c084a90155 0x173c03d856306d2 0x7a45458a850c02 0x2ddc2e3813f0f82))) (q (q (w 0x1114217404f8bf2 0x185411c8047009e 0x19e42ab86830b26 0x171c044813f0af6) (w 0x1e7c06580ad0a9e 0x16e4015404789f2 0x4fc3e08a850592 0x11c025402b8b8e)) (q (w 0x2243cf80cb0002 0x1204093854f0472 0xe74227842a8003 0x76403d856309c2) (w 0x2a1402485cf009e 0x15dc0a687c10056 0x155c34185c70b26 0x17e45bb857b0cf2)))))) (q (q (q (q (q (w 0x7600e80390a9e 0x64030806d0591 0x1e643d387a100ca 0x153c2e38089027e) (w 0xae3cf80cb015a 0x1e4c3ce801b0f81 0x1e7c06580ad0a9e 0x7421980428037)) (q (w 0x13e42a785c7027e 0x640bc80a2803b 0x110c3ca8033170a 0x2ddc00d801d088a) (w 0x4fc056802b09f2 0x17e4044879f0196 0x19e4476854f0b8e 0x3400280010af6))) (q (q (w 0x8e409380030192 0x8140a34001802e 0x101434c83550d56 0xe53f80a70116) (w 0x17c009805d00d1 0x1401d8ae8800b 0x8241b080250e12 0x153c2fc833709fe)) (q (w 0x1c4443c80030e32 0x5c012802f0192 0x14c459c40058002 0x196460d81cb00fe) (w 0x23b428c85010b4a 0x1459781e90af6 0x1c4c43c80030e32 0x1c243878701005e)))) (q (q (q (w 0x1c440938017004a 0x1f02001c0010192 0x2dc03d85cf150a 0x1c0411c833709fe) (w 0x10438888790e1e 0x153c2fc80270dca 0x52002c0250e12 0x1c3c38087e3063a)) (q (w 0x18fc38b80250e12 0xc01780050b26 0x49c00b80010192 0x5c0128709165e) (w 0x1c0438c80450002 0x5c01287090e1e 0x1c44093802f0e26 0x452002c0010192))) (q (q (w 0x13fc05b807b0b9e 0x14b427c8b7700e6 0x153c43c85f9000a 0x1c440018717005e) (w 0x1c0438787090192 0x9411c81270002 0xb7c0424001802e 0x409384c505f2)) (q (w 0x534085809e8007 0x1609380890002 0x49a006c1970151 0x1c2406a80138f3e) (w 0x1e7a00ac6d30e8e 0x409380cb01d6 0x5c0738012802f 0x155c0048b2e802f))))) (q (q (q (q (w 0x2638787010e32 0x2200cc0010129 0x5c3648705021a 0x1cc2004c127002a) (w 0x1c2400c8717050e 0x242c98577000a 0x2cfc20280a6802b 0x1b2400a870d077e)) (q (w 0x164c2bb80050e12 0xdc38c40158012 0x1b24384822d002a 0x15dc00287010e1e) (w 0x2600481270b26 0x49c3878701003d 0x69a00ac7050002 0x15200bc009168e))) (q (q (w 0x9415986c10a52 0x32421e8001017a 0x1e7a00cc009005e 0x24012801901ce) (w 0xc8c0734019824e 0x404682410412 0x15ec2b98177087a 0x2401287050e22)) (q (w 0xbc0648019024e 0x4c0288bd48033 0x24012843d0002 0x64064802f002e) (w 0x1c5c02887fc8037 0x32421e801b0e22 0x400b802f0032 0x944004c009004a)))) (q (q (q (w 0xc40728012802f 0x6600f87188027 0x2c166802d07d9 0xa405e85370006) (w 0xe262800105f2 0x33c07287750061 0xfc19684208037 0x1d41918035019a)) (q (w 0x1f400486b90566 0x1ce4011401d8002 0xc8c00e8827006a 0x10f403e80090d72) (w 0x32408680130002 0x11f43f2401d805e 0x42ed85e307ba 0x314065401f8012))) (q (q (w 0x10f43a7801f0eae 0x1d1c00780310192 0x4093801d0e3a 0x43400c401d805e) (w 0x1c14064871102ee 0x74380870f0e12 0x4200cc001024e 0x6e067801b007a)) (q (w 0xc8c1048935024d 0x6c017843d0002 0x419185370566 0x4c064802f087a) (w 0x32c202811e8027 0x49c2d484f5061a 0x211c01880c90e9e 0x640098001001e))))))) (q (q (q (q (w 0x4e6528126801f 0x2a2c1d082d505c1 0x2ddc02d87c106c2 0x25bc2f784050dd6) (w 0x155c2a787d50cea 0x1d5c3a788470b26 0x1c743a687470eaa 0x3c02880310026)) (q (w 0xbc093843d0002 0xd1a007c0190192 0x3241958711019e 0x5043988031076a) (w 0x4093857b0ae6 0x4e38b87050e12 0x235401085310f09 0x155c0b781770396))) (q (q (w 0x540388227046a 0x49c38787010e32 0x1c4c38b87050e12 0x640078013005e) (w 0x3c4568004801f 0x3cc0908092800b 0x4e00080810012 0x206c026800d0dc9)) (q (w 0x155c31c8141017e 0x1c3c00080130e1a 0x1c2400b87170e26 0x16017800f000a) (w 0x2c07882e3026d 0x2403582b3000e 0x1e401280010006 0x3c401a4003800a)))) (q (q (w 0xacc00383230022 0x429b80830012 0xbc21e800500f2 0x94c00440038006) (w 0x56404e4007800a 0x22005c009000a 0x18e43d680050aaa 0x144018800b0aae)) (q (w 0x4064843d000e 0x140128003005e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u86 Z1222 86),(R (R u109 Z2327 109) u125 125),Z3635⟩,⟨(R u39 Z315 39),Z1501,Z2700,Z3854⟩,⟨(R (R Z590 u16 16) u28 28),(R u98 Z1836 98),Z2972,(R Z3961 u79 79)⟩,⟨Z941,(R u34 Z2122 34),Z3372,Z4097⟩⟩,⟨⟨(R u65 Z118 65),Z1273,(R Z2381 u112 112),Z3716⟩,⟨Z403,(R u86 Z1540 86),(R Z2751 u125 125),Z3884⟩,⟨(R u109 Z653 109),(R u34 Z1916 34),(R (R Z3094 u28 28) u59 59),Z3987⟩,⟨(R Z1046 u22 22),(R (R Z2191 u47 47) u59 59),Z3465,Z4156⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩,⟨(R u65 Z449 65),(R u34 Z1723 34),(R u127 (R u120 Z2837 120) 127),Z3915⟩,⟨Z719,(R u39 Z1962 39),Z3223,Z4032⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2231,Z3539,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1453,Z2636,Z3803⟩,⟨Z529,Z1781,(R (R Z2934 u59 59) u61 61),Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3317,Z4059⟩,⟨(R Z1179 u95 95),(R Z2272 u112 112),Z3579,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,(R u48 Z2342 48),Z3644⟩,⟨(R u39 Z320 39),Z1507,(R (R Z2724 u55 55) u61 61),Z3863⟩,⟨Z613,Z1852,Z2991,(R Z3966 u79 79)⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2134 34),Z3399,Z4118⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1282 u81 81) u90 90),(R u48 (R Z2456 u47 47) 48),Z3722⟩,⟨(R u1 Z408 1),Z1606,(R (R Z2776 u22 22) u56 56),Z3896⟩,⟨(R Z665 u79 79),(R u34 Z1923 34),(R u92 Z3113 92),Z4011⟩,⟨(R u86 Z1053 86),Z2198,Z3491,Z4161⟩⟩,⟨⟨(R u1 Z211 1),(R u92 Z1375 92),(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z486,(R u98 Z1736 98),(R u127 Z2850 127),(R Z3919 u79 79)⟩,⟨Z735,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3227 u125 125) u128 128),Z4036⟩,⟨Z1129,(R u48 Z2240 48),Z3545,Z1129⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1470 u31 31) u61 61),(R Z2645 u123 123),Z3810⟩,⟨Z536,Z1799,Z2947,Z3943⟩,⟨(R u18 Z898 18),(R Z2086 u45 45),Z3323,Z4064⟩,⟨Z1187,(R u109 Z2304 109),Z3596,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1245,(R Z2354 u45 45),Z3683⟩,⟨Z353,Z1516,Z2730,Z3873⟩,⟨Z621,(R u109 Z1886 109),Z3003,(R Z3975 u79 79)⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),Z3439,Z4123⟩⟩,⟨⟨Z158,(R u18 Z1293 18),Z2488,Z3745⟩,⟨(R u1 Z421 1),(R (R (R Z1631 u16 16) u28 28) u31 31),(R u120 (R u86 Z2783 86) 120),Z3901⟩,⟨Z691,(R u98 Z1938 98),Z3195,Z4018⟩,⟨Z1064,(R Z2221 u123 123),Z3498,Z1064⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1430 92),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z513,(R u39 Z1751 39),(R (R u120 Z2906 120) u128 128),Z3924⟩,⟨(R (R Z750 u31 31) u47 47),(R u48 (R u39 Z2013 39) 48),(R u127 Z3260 127),Z4045⟩,⟨Z1141,Z2252,Z3559,Z1141⟩⟩,⟨⟨(R u86 Z293 86),Z1479,Z2656,Z3823⟩,⟨Z547,(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z3947⟩,⟨Z924,(R u109 Z2096 109),Z3328,Z4073⟩,⟨(R (R Z1205 u22 22) u56 56),(R u109 Z2311 109),Z3615,(R (R Z1205 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1254,(R u109 Z2364 109),Z3697⟩,⟨Z395,Z1530,Z2738,Z3880⟩,⟨Z632,Z1905,Z3071,(R Z3980 u79 79)⟩,⟨Z1037,(R u98 Z2160 98),Z3460,Z4149⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1341,Z2513,Z3758⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1663 1) 34),(R u120 (R u86 Z2794 86) 120),Z3907⟩,⟨Z701,(R u98 Z1948 98),(R Z3200 u61 61),Z4026⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2226,Z3517,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R (R Z1444 u84 84) u90 90) 92),Z2623,Z3794⟩,⟨Z522,(R u39 Z1764 39),(R (R u120 Z2911 120) u128 128),Z3932⟩,⟨Z820,(R u48 Z2029 48),(R u63 Z3268 63),Z4050⟩,⟨(R (R Z1155 u31 31) u55 55),Z2259,Z3574,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R (R Z1497 u95 95) u125 125),(R u120 Z2679 120),Z3837⟩,⟨(R Z559 u79 79),(R u98 Z1826 98),Z2966,Z3956⟩,⟨Z936,(R u109 Z2109 109),Z3339,Z4078⟩,⟨(R u120 (R u86 Z1212 86) 120),(R (R u109 Z2323 109) u125 125),Z3619,(R u120 (R u86 Z1212 86) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u120 (R u86 Z1223 86) 120),(R (R u109 Z2328 109) u125 125),Z3637⟩,⟨(R u39 Z316 39),Z1503,Z2719,Z3858⟩,⟨(R u92 Z594 92),(R u98 Z1837 98),Z2978,(R Z3963 u79 79)⟩,⟨Z960,(R u34 Z2125 34),Z3380,Z4099⟩⟩,⟨⟨(R u65 Z125 65),Z1274,(R u127 (R u109 Z2420 109) 127),Z3718⟩,⟨Z404,(R u86 Z1541 86),(R Z2752 u125 125),Z3885⟩,⟨(R u109 Z654 109),(R u34 Z1917 34),(R (R Z3096 u28 28) u59 59),Z3995⟩,⟨(R Z1048 u22 22),(R (R Z2193 u47 47) u59 59),Z3467,Z4157⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨(R u65 Z450 65),(R u34 Z1726 34),(R u127 (R u120 Z2841 120) 127),Z3916⟩,⟨Z720,(R u39 Z1965 39),(R (R Z3224 u125 125) u128 128),Z4033⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2233,Z3540,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),Z1455,(R Z2641 u123 123),Z3805⟩,⟨Z530,Z1792,(R (R Z2935 u59 59) u61 61),Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),Z2067,Z3318,Z4060⟩,⟨(R Z1180 u95 95),(R Z2274 u112 112),Z3589,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1236,(R u48 Z2343 48),Z3665⟩,⟨Z329,Z1510,(R Z2725 u61 61),Z3864⟩,⟨Z618,(R u39 Z1855 39),Z2992,(R Z3967 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2137 34),Z3422,Z4119⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1283 u81 81) u90 90),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3724⟩,⟨(R u1 Z411 1),(R (R Z1628 u28 28) u31 31),(R (R Z2779 u22 22) u56 56),(R Z3897 u79 79)⟩,⟨Z671,(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),Z4013⟩,⟨(R u86 Z1057 86),(R Z2217 u123 123),Z3493,Z4165⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1393 u95 95) u123 123),Z2594,Z3774⟩,⟨Z498,(R u98 Z1739 98),(R u120 Z2886 120),Z3920⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3228 u125 125),Z4039⟩,⟨Z1130,(R u48 Z2241 48),Z3546,Z1130⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1471 u31 31) u61 61),(R Z2646 u123 123),Z3813⟩,⟨Z541,(R u34 Z1800 34),Z2948,Z3944⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z2089 u45 45),Z3324,Z4065⟩,⟨Z1188,(R u109 Z2306 109),Z3602,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1247,(R u109 Z2361 109),Z3684⟩,⟨(R Z375 u16 16),(R Z1525 u22 22),Z2732,Z3874⟩,⟨Z624,(R u109 Z1887 109),(R (R Z3015 u90 90) u114 114),(R Z3976 u79 79)⟩,⟨(R u18 Z982 18),(R u98 Z2152 98),Z3445,Z4141⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1297 18),Z2499,Z3747⟩,⟨(R u1 Z423 1),(R u92 Z1644 92),Z2787,Z3902⟩,⟨(R Z694 u16 16),(R u98 Z1942 98),Z3196,Z4019⟩,⟨Z1069,(R Z2222 u123 123),Z3500,Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1439 92),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z517,(R u39 Z1752 39),(R (R u120 Z2907 120) u128 128),Z3925⟩,⟨Z814,(R u48 (R u39 Z2016 39) 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4047⟩,⟨(R (R Z1151 u31 31) u55 55),Z2253,Z3560,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1481,(R Z2670 u56 56),Z3830⟩,⟨Z548,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z3950⟩,⟨Z926,(R u109 Z2102 109),Z3333,Z4074⟩,⟨(R (R Z1208 u22 22) u56 56),(R u109 Z2313 109),Z3616,(R (R Z1208 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1256,(R u109 Z2365 109),Z3703⟩,⟨Z400,(R u86 Z1534 86),(R Z2747 u125 125),Z3881⟩,⟨(R Z643 u45 45),(R u34 Z1906 34),Z3085,Z3981⟩,⟨Z1038,Z2170,Z3462,Z4151⟩⟩,⟨⟨Z194,Z1355,Z2525,Z3759⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),(R u120 (R u86 Z2795 86) 120),Z3910⟩,⟨Z713,(R u98 Z1949 98),(R Z3201 u61 61),Z4028⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u48 Z2228 48),Z3524,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R (R Z1446 u84 84) u90 90) 92),Z2624,Z3799⟩,⟨Z524,(R u39 Z1765 39),Z2912,Z3934⟩,⟨(R (R Z825 u79 79) u112 112),(R u120 Z2053 120),(R u63 (R u48 Z3270 48) 63),Z4051⟩,⟨Z1158,Z2265,Z3575,Z1158⟩⟩,⟨⟨(R u39 Z309 39),(R Z1498 u125 125),Z2681,Z3841⟩,⟨(R Z560 u79 79),(R u98 Z1827 98),Z2968,Z3958⟩,⟨Z937,(R Z2114 u97 97),Z3341,Z4081⟩,⟨Z1216,(R u109 Z2324 109),Z3620,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 (R u86 Z1224 86) 120),Z2329,Z3639⟩,⟨Z317,Z1504,(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u92 Z603 92),(R u98 Z1838 98),Z2981,(R Z3964 u79 79)⟩,⟨Z961,(R u34 Z2128 34),Z3395,Z4101⟩⟩,⟨⟨(R u65 Z126 65),Z1277,(R u48 Z2446 48),Z3719⟩,⟨Z405,Z1542,Z2753,Z3886⟩,⟨(R u109 Z663 109),(R u34 Z1918 34),Z3111,Z4005⟩,⟨(R u86 Z1051 86),(R (R Z2195 u47 47) u59 59),Z3488,Z4159⟩⟩,⟨⟨(R u1 Z206 1),(R u92 Z1369 92),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),(R u127 Z2843 127),Z3917⟩,⟨Z721,(R u39 Z1971 39),(R (R Z3225 u125 125) u128 128),Z4034⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u48 Z2235 48),Z3542,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z275,Z1464,(R Z2642 u123 123),Z3806⟩,⟨Z531,(R (R Z1794 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2074,Z3319,Z4062⟩,⟨(R Z1181 u95 95),(R Z2275 u112 112),Z3591,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1239,(R u48 Z2344 48),Z3670⟩,⟨Z332,Z1512,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨Z619,(R u39 Z1868 39),Z2994,(R Z3970 u79 79)⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z2145 98),Z3424,Z4121⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1285 u81 81) u90 90),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3726⟩,⟨(R u1 Z417 1),(R (R (R Z1629 u16 16) u28 28) u31 31),(R u120 Z2781 120),Z3898⟩,⟨Z680,(R u98 Z1936 98),Z3177,Z4015⟩,⟨(R u86 Z1058 86),Z2218,Z3495,Z4166⟩⟩,⟨⟨(R u1 Z213 1),(R u92 Z1426 92),Z2597,Z3784⟩,⟨(R (R Z509 u66 66) u90 90),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u120 Z2895 120),Z3922⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3229 u128 128),Z4042⟩,⟨Z1132,(R u48 Z2242 48),Z3547,Z1132⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1473 u31 31) u61 61),Z2647,Z3816⟩,⟨Z542,(R u34 Z1801 34),Z2958,Z3945⟩,⟨Z917,(R u109 Z2091 109),Z3325,Z4068⟩,⟨Z1190,(R u109 Z2307 109),Z3613,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1248,(R u109 Z2362 109),Z3686⟩,⟨(R Z377 u16 16),(R u86 Z1528 86),Z2733,Z3875⟩,⟨Z626,(R u109 Z1898 109),(R (R Z3016 u90 90) u114 114),(R Z3978 u79 79)⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),Z3452,Z4143⟩⟩,⟨⟨Z172,(R u18 Z1305 18),Z2511,Z3749⟩,⟨(R u1 Z424 1),(R u92 Z1649 92),(R u86 Z2788 86),Z3903⟩,⟨(R Z695 u16 16),(R u98 Z1943 98),(R Z3198 u61 61),Z4020⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2223,Z3505,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R (R Z1441 u84 84) u90 90) 92),(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨Z518,Z1754,(R (R u120 Z2909 120) u128 128),Z3926⟩,⟨Z815,(R u48 (R u39 Z2020 39) 48),(R u63 Z3265 63),Z4048⟩,⟨(R (R Z1153 u31 31) u55 55),Z2257,Z3561,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1495 u95 95) u125 125),(R Z2673 u56 56),Z3833⟩,⟨Z554,(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨Z934,(R u109 Z2103 109),Z3335,Z4076⟩,⟨(R u86 Z1210 86),(R u109 Z2315 109),Z3617,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1259,Z2374,Z3704⟩,⟨Z401,(R u86 Z1535 86),(R Z2748 u125 125),Z3882⟩,⟨(R u109 Z651 109),(R u34 Z1910 34),(R Z3092 u59 59),Z3983⟩,⟨Z1039,Z2174,Z3463,Z4153⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R u86 Z2799 86),Z3912⟩,⟨Z716,Z1955,Z3220,Z4029⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u48 Z2229 48),Z3536,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,Z2632,Z3800⟩,⟨Z525,Z1770,Z2922,Z3935⟩,⟨(R (R Z826 u79 79) u112 112),(R u120 Z2056 120),(R u63 Z3271 63),Z4054⟩,⟨(R Z1176 u95 95),Z2269,Z3577,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1499 u95 95) u125 125),(R u120 Z2690 120),Z3848⟩,⟨Z565,(R u98 Z1828 98),Z2969,Z3959⟩,⟨Z938,Z2117,Z3352,Z4091⟩,⟨(R u120 Z1217 120),(R (R u109 Z2325 109) u125 125),Z3632,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z1228 120),(R u48 Z2341 48),Z3641⟩,⟨(R u39 Z318 39),Z1506,(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u92 Z605 92),(R u98 Z1839 98),Z2990,(R Z3965 u79 79)⟩,⟨Z962,(R u34 Z2131 34),Z3397,Z4116⟩⟩,⟨⟨(R u65 Z127 65),Z1280,(R u48 Z2452 48),Z3721⟩,⟨Z406,(R u86 Z1546 86),Z2761,Z3895⟩,⟨(R u109 Z664 109),(R u34 Z1922 34),(R u92 Z3112 92),Z4007⟩,⟨(R u86 Z1052 86),(R (R Z2196 u47 47) u59 59),Z3489,Z4160⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1370 92),(R u34 (R u18 Z2560 18) 34),Z3771⟩,⟨Z478,(R u98 Z1735 98),(R u127 Z2847 127),Z3918⟩,⟨Z722,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3226 u125 125) u128 128),Z4035⟩,⟨(R u86 Z1126 86),(R u48 Z2236 48),Z3543,(R u86 Z1126 86)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1469 u31 31) u61 61),(R Z2644 u123 123),Z3809⟩,⟨Z534,(R (R Z1795 u97 97) u103 103),Z2946,Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),Z2080,Z3321,Z4063⟩,⟨Z1182,(R u109 Z2303 109),Z3595,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1242,(R u48 Z2345 48),Z3680⟩,⟨(R (R Z348 u79 79) u103 103),Z1513,Z2729,Z3868⟩,⟨Z620,(R Z1877 u45 45),Z2997,(R Z3973 u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z2148 98),Z3428,Z4122⟩⟩,⟨⟨Z147,(R (R Z1286 u81 81) u90 90),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3742⟩,⟨(R u1 Z420 1),(R (R Z1630 u16 16) u31 31),(R u120 Z2782 120),Z3900⟩,⟨Z681,(R u98 Z1937 98),Z3194,Z4017⟩,⟨Z1063,(R Z2219 u123 123),Z3496,Z4167⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1427 92),Z2598,Z3787⟩,⟨Z512,Z1746,(R u120 Z2897 120),Z3923⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2011,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4044⟩,⟨Z1135,Z2247,Z3553,Z1135⟩⟩,⟨⟨Z288,Z1478,Z2655,Z3817⟩,⟨Z546,(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z3946⟩,⟨Z922,Z2093,Z3327,Z4071⟩,⟨Z1199,(R u109 Z2309 109),Z3614,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1251,(R u109 Z2363 109),Z3688⟩,⟨(R Z378 u16 16),Z1529,Z2736,Z3879⟩,⟨Z630,(R (R Z1901 u97 97) u103 103),(R (R Z3017 u90 90) u114 114),(R Z3979 u79 79)⟩,⟨Z1023,(R u98 Z2157 98),Z3456,Z4147⟩⟩,⟨⟨Z185,(R u18 Z1306 18),Z2512,Z3756⟩,⟨(R u1 Z426 1),(R (R Z1656 u95 95) u128 128),(R u120 Z2793 120),Z3904⟩,⟨(R Z697 u16 16),(R u98 Z1944 98),(R Z3199 u61 61),Z4023⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u48 Z2224 48),Z3506,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R (R Z1442 u84 84) u90 90) 92),(R (R Z2620 u55 55) u59 59),Z3793⟩,⟨Z519,(R u39 Z1763 39),(R (R u120 Z2910 120) u128 128),Z3929⟩,⟨Z817,(R u48 Z2026 48),(R u63 (R u48 Z3267 48) 63),Z4049⟩,⟨(R (R Z1154 u31 31) u55 55),Z2258,Z3572,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1496 u95 95) u125 125),(R u120 Z2678 120),Z3835⟩,⟨Z558,(R u34 Z1814 34),Z2965,Z3955⟩,⟨Z935,Z2106,Z3337,Z4077⟩,⟨(R u86 Z1211 86),(R u109 Z2317 109),Z3618,(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1260,Z2375,Z3706⟩,⟨Z402,Z1536,(R Z2750 u125 125),Z3883⟩,⟨Z652,(R u34 Z1911 34),(R (R Z3093 u28 28) u59 59),Z3985⟩,⟨Z1043,Z2179,Z3464,Z4155⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),(R u127 (R u120 Z2834 120) 127),Z3913⟩,⟨Z718,(R u39 Z1959 39),Z3222,Z4031⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u48 Z2230 48),Z3538,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z244,Z1452,Z2633,Z3801⟩,⟨Z528,Z1780,(R (R Z2933 u59 59) u61 61),Z3937⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2059 u103 103) u112 112),(R u63 (R u48 Z3274 48) 63),Z4057⟩,⟨(R Z1177 u95 95),(R Z2270 u112 112),Z3578,(R Z1177 u95 95)⟩⟩,⟨⟨Z314,Z1500,(R (R Z2697 u84 84) u114 114),Z3849⟩,⟨(R (R Z588 u16 16) u28 28),(R u98 Z1829 98),Z2971,Z3960⟩,⟨Z940,(R u34 Z2119 34),Z3357,Z4093⟩,⟨(R u120 Z1218 120),(R (R u109 Z2326 109) u125 125),Z3633,(R u120 Z1218 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
