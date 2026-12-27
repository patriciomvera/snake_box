import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1414162721943142426) (lf 7584194665) (lf 141838208024582)) (node (lf 954862087250813074) (lf 1794251) (lf 1711436585662906428) (lf 954862087250813074)) (node (lf 1008894837687255184) (lf 1777753) (lf 3514795) (lf 1008894837687255184)) (node (lf 16174653585) (lf 1585320401323032608) (lf 136354072559706) (lf 16174653585))) (node (node (lf 84122371432583) (lf 106115557187741) (lf 134706483716275) (lf 84122371432583)) (node (lf 7969822190145161576584) (lf 14027415695) (lf 3547567) (lf 7969822190145161576584)) (node (lf 12282290311) (lf 136903761928345) (lf 3441021) (lf 12282290311)) (node (lf 837769598330101906) (lf 7047274535) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 7453250302387237781643) (lf 1441187618913452064) (lf 139104933028021) (lf 7453250302387237781643)) (node (lf 981886983751221386) (lf 14027399313) (lf 3391803) (lf 981886983751221386)) (node (lf 102815948431499) (lf 1810525) (lf 123155772080156) (lf 102815948431499)) (node (lf 1396146674501828646) (lf 132506789404841) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 1812127763) (lf 15503777927) (lf 1693419988130267192) (lf 1812127763)) (node (lf 35736342732817) (lf 1744981) (lf 3342667) (lf 35736342732817)) (node (lf 15906218125) (lf 139103322218709) (lf 136351656640566) (lf 15906218125)) (node (lf 101717107974297) (lf 15839346858) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 9799024774) (lf 103366643826858) (lf 16175177961) (lf 9799024774)) (node (lf 100615582834835) (lf 1679437) (lf 139104664395965) (lf 100615582834835)) (node (lf 1417385) (lf 8120967257) (lf 3359091) (lf 1417385)) (node (lf 1080969475229286544) (lf 123709890961569) (lf 136354475212896) (lf 1080969475229286544))) (node (node (lf 900812294115631238) (lf 103916399599773) (lf 1108019665061036210) (lf 900812294115631238)) (node (lf 50031738724379) (lf 122059750981830) (lf 3391773) (lf 50031738724379)) (node (lf 1035927981128999046) (lf 1794139) (lf 1245208) (lf 1035927981128999046)) (node (lf 12416622771) (lf 135805190037671) (lf 12416622771) (lf 12416622771))) (node (node (lf 112710479126669) (lf 12953526433) (lf 1117027414004367540) (lf 112710479126669)) (node (lf 103914654638235) (lf 132506252353741) (lf 3350935) (lf 103914654638235)) (node (lf 1532075) (lf 53332555816989) (lf 1523770) (lf 1532075)) (node (lf 100617327796375) (lf 136905372803241) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 14161191059) (lf 14564270279) (lf 136905775554777) (lf 14161191059)) (node (lf 53328528744465) (lf 16443416787) (lf 3490135) (lf 53328528744465)) (node (lf 11409866894) (lf 139103322218653) (lf 131953878499386) (lf 11409866894)) (node (lf 136901614297257) (lf 1639371844329504812) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 11208302727) (lf 1548349) (lf 1990771) (lf 11208302727)) (node (lf 1253401) (lf 15906480331) (lf 139104597278908) (lf 1253401)) (node (lf 1368103) (lf 66526963769369) (lf 3375481) (lf 1368103)) (node (lf 100617462112403) (lf 1013431976714698912) (lf 136355548954736) (lf 100617462112403))) (node (node (lf 5033385995) (lf 139101174472885) (lf 68727597867123) (lf 5033385995)) (node (lf 120407060603027) (lf 122059348295822) (lf 3309867) (lf 120407060603027)) (node (lf 1515689) (lf 1558295504352788506) (lf 123155503644696) (lf 1515689)) (node (lf 12685090997) (lf 1108013067185963174) (lf 12685090997) (lf 12685090997))) (node (node (lf 9731956871) (lf 1679561) (lf 16712130791) (lf 9731956871)) (node (lf 8117288054694580748428) (lf 1728595) (lf 3506497) (lf 8117288054694580748428)) (node (lf 7315234859) (lf 123709890977997) (lf 1884262) (lf 7315234859)) (node (lf 1107986675685179542) (lf 1117024664621220008) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 12013756563) (lf 14027399305) (lf 1121531563521933528) (lf 12013756563)) (node (lf 106113677893785) (lf 16443482325) (lf 3440987) (lf 106113677893785)) (node (lf 1581225) (lf 9298154428528259072156) (lf 126456722931776) (lf 1581225)) (node (lf 136901614280857) (lf 16980484301) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 11208417415) (lf 68723570860061) (lf 1666395641519685682) (lf 11208417415)) (node (lf 6789122479188201341064) (lf 14027432077) (lf 3293443) (lf 6789122479188201341064)) (node (lf 12282306727) (lf 136903762026649) (lf 3187075) (lf 12282306727)) (node (lf 133602810945683) (lf 16309346531) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 13624270987) (lf 139100905906333) (lf 139104664576213) (lf 13624270987)) (node (lf 837755303000948874) (lf 16174948557) (lf 3424567) (lf 837755303000948874)) (node (lf 1400875) (lf 122610245066907) (lf 1277980) (lf 1400875)) (node (lf 16443220149) (lf 1908841) (lf 16443220149) (lf 16443220149))) (node (node (lf 9731940489) (lf 1630279) (lf 16577781943) (lf 9731940489)) (node (lf 8117414157133615890572) (lf 133055538430163) (lf 3293509) (lf 8117414157133615890572)) (node (lf 1548461) (lf 121510733455517) (lf 2064508) (lf 1548461)) (node (lf 66524816023607) (lf 15235375275) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 86321931657363) (lf 1663051) (lf 1121530463204868280) (lf 86321931657363)) (node (lf 123708011454621) (lf 188022394601542) (lf 3375457) (lf 123708011454621)) (node (lf 1974465) (lf 1843297) (lf 123159932829786) (lf 1974465)) (node (lf 1531963) (lf 139104396091565) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 103916399648939) (lf 7584194641) (lf 1138823)) (node (lf 1237015) (lf 14698504331) (lf 1711436585126035516) (lf 1237015)) (node (lf 1008911880453030032) (lf 6510288981) (lf 3539297) (lf 1008911880453030032)) (node (lf 12953395345) (lf 1585320401054597152) (lf 138553095848026) (lf 12953395345))) (node (node (lf 92919001325703) (lf 139101174472891) (lf 134706483585203) (lf 92919001325703)) (node (lf 1269787) (lf 14966988999) (lf 3383707) (lf 1269787)) (node (lf 15503646887) (lf 1117015867454554312) (lf 3539325) (lf 15503646887)) (node (lf 1089971177462849682) (lf 6913024071) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 42333143965709) (lf 175926223011872) (lf 136905641074869) (lf 42333143965709)) (node (lf 51129237069845) (lf 16175079633) (lf 3440955) (lf 51129237069845)) (node (lf 12550774955) (lf 53332555817045) (lf 133051376877596) (lf 12550774955)) (node (lf 1396146674501828630) (lf 136904835915977) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 10134659219) (lf 126457260597382) (lf 1693419988130136120) (lf 10134659219)) (node (lf 53328528777233) (lf 6241853525) (lf 3359063) (lf 53328528777233)) (node (lf 1400999) (lf 123709890928797) (lf 105565599039546) (lf 1400999)) (node (lf 136901614297269) (lf 129757540335786) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 2617319431) (lf 103366643826842) (lf 16175177937) (lf 2617319431)) (node (lf 100615582834823) (lf 5436448843) (lf 139104127525053) (lf 100615582834823)) (node (lf 1482921) (lf 6510288921) (lf 3391859) (lf 1482921)) (node (lf 1466419) (lf 123709890896033) (lf 138553498501216) (lf 1466419))) (node (node (lf 900812294652502150) (lf 139100906021037) (lf 1108019665060905138) (lf 900812294652502150)) (node (lf 50031738707987) (lf 114362766901390) (lf 3309861) (lf 50031738707987)) (node (lf 7046766601) (lf 1558296054712647754) (lf 100065759117336) (lf 7046766601)) (node (lf 12685058227) (lf 127008828350631) (lf 12685058227) (lf 12685058227))) (node (node (lf 918828891648401546) (lf 106115490054304) (lf 1135041812513849524) (lf 918828891648401546)) (node (lf 121506840682651) (lf 132506252353737) (lf 3375425) (lf 121506840682651)) (node (lf 1400971) (lf 68725718605853) (lf 1572928) (lf 1400971)) (node (lf 828762948696850582) (lf 136904835670185) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 10403111059) (lf 15638012103) (lf 136905775456473) (lf 10403111059)) (node (lf 53330676293657) (lf 14295916693) (lf 3539287) (lf 53330676293657)) (node (lf 1581229) (lf 139103053717661) (lf 133053390143546) (lf 1581229)) (node (lf 136901614297241) (lf 16980517101) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 10134610055) (lf 35738222026797) (lf 64329148424243) (lf 10134610055)) (node (lf 84628054252200188107210772) (lf 13758980237) (lf 139104060407996) (lf 84628054252200188107210772)) (node (lf 56628540153895) (lf 66526426767385) (lf 3408249) (lf 56628540153895)) (node (lf 133602945179827) (lf 1013431976446263456) (lf 138554572243056) (lf 133602945179827))) (node (node (lf 13624254603) (lf 139101174472877) (lf 139104933028083) (lf 13624254603)) (node (lf 102814874558603) (lf 1712209) (lf 3326251) (lf 102814874558603)) (node (lf 1384585) (lf 122610379350227) (lf 131951596797976) (lf 1384585)) (node (lf 12416622741) (lf 1044962122311188646) (lf 12416622741) (lf 12416622741))) (node (node (lf 1187983) (lf 1745097) (lf 16712130743) (lf 1187983)) (node (lf 8117414157133615939732) (lf 7718264915) (lf 3522881) (lf 8117414157133615939732)) (node (lf 1417387) (lf 139103322218715) (lf 1966192) (lf 1417387)) (node (lf 1107986125593821334) (lf 15906660555) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 14161240211) (lf 15638143177) (lf 1121531563521933496) (lf 14161240211)) (node (lf 123705863938201) (lf 14832803989) (lf 3490139) (lf 123705863938201)) (node (lf 1384593) (lf 15101321435) (lf 131954281152576) (lf 1384593)) (node (lf 106115288604825) (lf 16980484269) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 13355901063) (lf 68723839311901) (lf 1666395090623021106) (lf 13355901063)) (node (lf 7969714099905612644488) (lf 15906611405) (lf 3326211) (lf 7969714099905612644488)) (node (lf 15503532199) (lf 136904298930377) (lf 3375485) (lf 15503532199)) (node (lf 102816619585683) (lf 16242229475) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 11476885643) (lf 9298023808194401697964) (lf 139104664576181) (lf 11476885643)) (node (lf 981870491076804746) (lf 14027432081) (lf 3506487) (lf 981870491076804746)) (node (lf 163830185680906) (lf 999920078253867210) (lf 102265050841116) (lf 163830185680906)) (node (lf 16443154581) (lf 66528037642313) (lf 16443154581) (lf 16443154581))) (node (node (lf 14026940557) (lf 1468229558448218118) (lf 1117028513516142774) (lf 14026940557)) (node (lf 1318945) (lf 119860996235410) (lf 3293511) (lf 1318945)) (node (lf 1941677) (lf 139103053766861) (lf 119858981978166) (lf 1941677)) (node (lf 66524279136281) (lf 15839543498) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 99516071190675) (lf 181424519471114) (lf 2072701) (lf 99516071190675)) (node (lf 123705863905425) (lf 188022394601494) (lf 3408225) (lf 123705863905425)) (node (lf 1974417) (lf 53332555800609) (lf 126458467762266) (lf 1974417)) (node (lf 1414163272303001642) (lf 1135039063399170220) (lf 1414163272303001642) (lf 1414163272303001642))))) (node (node (node (node (lf 1204359) (lf 103916399648923) (lf 7584161873) (lf 1204359)) (node (lf 3691192343) (lf 1663115) (lf 139104664527069) (lf 3691192343)) (node (lf 368681) (lf 8120901717) (lf 3309923) (lf 368681)) (node (lf 16174817449) (lf 123710025212121) (lf 126458870415456) (lf 16174817449))) (node (node (lf 92919001391241) (lf 103916399665309) (lf 135805995344051) (lf 92919001391241)) (node (lf 32437539397651) (lf 14966939791) (lf 3490073) (lf 32437539397651)) (node (lf 15503515783) (lf 1008925627771322520) (lf 3383707) (lf 15503515783)) (node (lf 1089973376486105234) (lf 6912794663) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 86321394720907) (lf 175926222979104) (lf 139104664330421) (lf 86321394720907)) (node (lf 51131384569877) (lf 15101206673) (lf 3506491) (lf 51131384569877)) (node (lf 11611234443) (lf 53332555817037) (lf 138548935098396) (lf 11611234443)) (node (lf 1396146674501730326) (lf 136904835915945) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10403094675) (lf 5436416009) (lf 1693419987324829752) (lf 10403094675)) (node (lf 53330676293661) (lf 14564368595) (lf 3408215) (lf 53330676293661)) (node (lf 1400975) (lf 139103322218701) (lf 119859250413626) (lf 1400975)) (node (lf 136902151184567) (lf 15168258218) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 2617434119) (lf 103366643761306) (lf 16175145169) (lf 2617434119)) (node (lf 83573018345606) (lf 7315628109) (lf 139104597410012) (lf 83573018345606)) (node (lf 1482925) (lf 8120901705) (lf 3424627) (lf 1482925)) (node (lf 63225878470707) (lf 1013431976714764496) (lf 138553901154406) (lf 63225878470707))) (node (node (lf 2885787659) (lf 139100906021021) (lf 1108019114164240562) (lf 2885787659)) (node (lf 50031738707979) (lf 122059750981774) (lf 3162407) (lf 50031738707979)) (node (lf 1384615) (lf 1558296054712647706) (lf 105563317338136) (lf 1384615)) (node (lf 12148170901) (lf 135805189808295) (lf 12148170901) (lf 12148170901))) (node (node (lf 9731956875) (lf 630857) (lf 1135043461982617780) (lf 9731956875)) (node (lf 121506840682645) (lf 132506252353681) (lf 3408193) (lf 121506840682645)) (node (lf 12550758539) (lf 68725987057693) (lf 1785946) (lf 12550758539)) (node (lf 1107986675685277862) (lf 1080992019110232232) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 12013723795) (lf 14564335817) (lf 136905641238745) (lf 12013723795)) (node (lf 53330676293649) (lf 14832836821) (lf 3359067) (lf 53330676293649)) (node (lf 1417361) (lf 139103053652125) (lf 138550948364346) (lf 1417361)) (node (lf 106115288703129) (lf 16175177933) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 11208351879) (lf 35738222026781) (lf 1666395641519816786) (lf 11208351879)) (node (lf 84628054252200188107210760) (lf 14832771277) (lf 2023647) (lf 84628054252200188107210760)) (node (lf 56628540137479) (lf 136904298930389) (lf 3424633) (lf 56628540137479)) (node (lf 102816485367955) (lf 1859683) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10403045515) (lf 139101174472861) (lf 136905641320661) (lf 10403045515)) (node (lf 120409073868947) (lf 62128917192721) (lf 3359031) (lf 120409073868947)) (node (lf 1908905) (lf 121510733373595) (lf 136349643374616) (lf 1908905)) (node (lf 16443187381) (lf 1108013067185733798) (lf 16443187381) (lf 16443187381))) (node (node (lf 1171595) (lf 1745101) (lf 16577880295) (lf 1171595)) (node (lf 8117414157133615939724) (lf 133604958691475) (lf 3547567) (lf 8117414157133615939724)) (node (lf 12684992683) (lf 123709890977949) (lf 1982578) (lf 12684992683)) (node (lf 1515577) (lf 15906660523) (lf 1515577) (lf 1515577))) (node (node (lf 14161436819) (lf 14564270217) (lf 1121531563521802424) (lf 14161436819)) (node (lf 106113677893777) (lf 16443416725) (lf 3539291) (lf 106113677893777)) (node (lf 1974441) (lf 1843423) (lf 133053792796736) (lf 1974441)) (node (lf 136902151184553) (lf 15906480301) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 13356032135) (lf 106115557187765) (lf 135806129692899) (lf 13356032135)) (node (lf 7969822190145161576596) (lf 15906480269) (lf 3449251) (lf 7969822190145161576596)) (node (lf 100616656707719) (lf 123709622395033) (lf 3391869) (lf 100616656707719)) (node (lf 133603213631667) (lf 1892455) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13624369291) (lf 9298023808193998979228) (lf 134706483601589) (lf 13624369291)) (node (lf 981886983818403986) (lf 15101206729) (lf 3522871) (lf 981886983818403986)) (node (lf 12550774955) (lf 999920078253801626) (lf 105563585773596) (lf 12550774955)) (node (lf 9002857885867424759956) (lf 136905372803303) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 14027071633) (lf 15503794375) (lf 2039929) (lf 14027071633)) (node (lf 35736342732825) (lf 133055135768722) (lf 3342663) (lf 35736342732825)) (node (lf 12684992653) (lf 121510733389981) (lf 126456051843126) (lf 12684992653)) (node (lf 66524816023577) (lf 15839543466) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 99516339658901) (lf 1679563) (lf 1711436585663037532) (lf 99516339658901)) (node (lf 123708011454617) (lf 188022394503190) (lf 3440993) (lf 123708011454617)) (node (lf 12953428113) (lf 1585320401323098192) (lf 131956025983066) (lf 12953428113)) (node (lf 1414163272303001626) (lf 925799) (lf 1414163272303001626) (lf 1414163272303001626))))) (node (node (node (node (lf 1204363) (lf 846779546229620890) (lf 132507057856721) (lf 1204363)) (node (lf 3691175943) (lf 14698504331) (lf 139104664527037) (lf 3691175943)) (node (lf 160532187676712) (lf 6510288969) (lf 3309933) (lf 160532187676712)) (node (lf 16174620817) (lf 123710025212065) (lf 131956428636256) (lf 16174620817))) (node (node (lf 110511187435657) (lf 139100906021045) (lf 1108019665061036242) (lf 110511187435657)) (node (lf 32437539397643) (lf 14966907023) (lf 3522841) (lf 32437539397643)) (node (lf 127005875298439) (lf 1117012018828214424) (lf 1179664) (lf 127005875298439)) (node (lf 1482805) (lf 128108608643239) (lf 1482805) (lf 1482805))) (node (node (lf 95118293082253) (lf 12953559201) (lf 1135043461982863572) (lf 95118293082253)) (node (lf 85837127663781805736280076) (lf 16174948497) (lf 3522875) (lf 85837127663781805736280076)) (node (lf 12550758539) (lf 68725987057755) (lf 1490998) (lf 12550758539)) (node (lf 101717107957911) (lf 136905372803273) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 12013707411) (lf 14027399367) (lf 136905775554793) (lf 12013707411)) (node (lf 35736342700049) (lf 14832804051) (lf 3424599) (lf 35736342700049)) (node (lf 1368207) (lf 123709890863261) (lf 126456320278586) (lf 1368207)) (node (lf 101717107875993) (lf 1941613) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 4764917767) (lf 102816283967642) (lf 132506990739664) (lf 4764917767)) (node (lf 100065692762246) (lf 14832738507) (lf 139104597409980) (lf 100065692762246)) (node (lf 12081004712) (lf 8120901657) (lf 3506547) (lf 12081004712)) (node (lf 102816619602099) (lf 1013431976714764448) (lf 133057014022256) (lf 102816619602099))) (node (node (lf 2885902347) (lf 106115557138589) (lf 2007157) (lf 2885902347)) (node (lf 102814874558611) (lf 122059750949006) (lf 3309863) (lf 102814874558611)) (node (lf 15637749927) (lf 1558296054712582170) (lf 119856968712216) (lf 15637749927)) (node (lf 16443154611) (lf 1108013067185963206) (lf 16443154611) (lf 16443154611))) (node (node (lf 9731956871) (lf 178126521466952) (lf 16712130803) (lf 9731956871)) (node (lf 6936696433977169445004) (lf 8855446076609772716176) (lf 3440961) (lf 6936696433977169445004)) (node (lf 3020251149) (lf 123709890978005) (lf 1835104) (lf 3020251149)) (node (lf 1107986675685277846) (lf 1117020816129196200) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 14161207443) (lf 15638077641) (lf 136905641238713) (lf 14161207443)) (node (lf 88521223381137) (lf 16443449557) (lf 3391835) (lf 88521223381137)) (node (lf 1974445) (lf 8265136760400524181660) (lf 119859653066816) (lf 1974445)) (node (lf 136902151184565) (lf 16175177901) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 13355835527) (lf 68723839311931) (lf 1666395641519816754) (lf 13355835527)) (node (lf 88520954929301) (lf 15906513101) (lf 2015454) (lf 88520954929301)) (node (lf 1324114368224616454) (lf 123709622493337) (lf 3449251) (lf 1324114368224616454)) (node (lf 133603213615283) (lf 23757373539) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11476787339) (lf 139100905971869) (lf 136905641320629) (lf 11476787339)) (node (lf 120409073868939) (lf 15101206733) (lf 3408183) (lf 120409073868939)) (node (lf 15637881001) (lf 122610245066955) (lf 138548666662936) (lf 15637881001)) (node (lf 12685058197) (lf 1108012517094375590) (lf 12685058197) (lf 12685058197))) (node (node (lf 1171591) (lf 14228750536) (lf 16577880247) (lf 1171591)) (node (lf 8117414155484147122316) (lf 133605361344659) (lf 3178821) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 139103053766869) (lf 2031736) (lf 15906218155)) (node (lf 35737953558553) (lf 15906463915) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7748434236364146507923) (lf 15638012041) (lf 1121531562716496056) (lf 7748434236364146507923)) (node (lf 123705863938193) (lf 5973368855) (lf 3318163) (lf 123705863938193)) (node (lf 1581201) (lf 1827035) (lf 138551351017536) (lf 1581201)) (node (lf 136901614182553) (lf 139104396091597) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 7305658333200028598407) (lf 106115557187757) (lf 135806129692851) (lf 7305658333200028598407)) (node (lf 7969822186296669536392) (lf 14966989003) (lf 3514795) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 136904298930329) (lf 3416479) (lf 127005875314855)) (node (lf 133603213598867) (lf 7047274567) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624500363) (lf 175926223011896) (lf 139104933028053) (lf 13624500363)) (node (lf 981886983818403978) (lf 16174948553) (lf 3359035) (lf 981886983818403978)) (node (lf 1417387) (lf 999919527894007962) (lf 119857237147676) (lf 1417387)) (node (lf 1499191) (lf 132506789404873) (lf 1499191) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 13490512007) (lf 1693419988130267224) (lf 7674566190327676371080)) (node (lf 53328528777241) (lf 133055538421906) (lf 3162443) (lf 53328528777241)) (node (lf 15906349229) (lf 139103053766813) (lf 131953610063926) (lf 15906349229)) (node (lf 106115288719541) (lf 129757540335786) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 117108525703317) (lf 14698520779) (lf 1711436585663037500) (lf 117108525703317)) (node (lf 864779649611399312) (lf 188021991850006) (lf 3490145) (lf 864779649611399312)) (node (lf 16174817453) (lf 1585320401323098144) (lf 133055537627226) (lf 16174817453)) (node (lf 1414163272302936090) (lf 1974385) (lf 1414163272302936090) (lf 1414163272302936090))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xab22cac26d04ad 0x132a2cbc2b104ce 0x128426945998a4a 0x14522cdc24509a7) (w 0x167e267859d8a2e 0x13f22d0c399075d 0x169628a85a38a2e 0x12fa2d3c5250a21)) (q (w 0x16a627c84bf8a4a 0x16ae2a982b50a4d 0xcea2d3c5a70969 0x4bc1e845ad8502) (w 0xaec16082568b5f 0x16c60a481688577 0x16ce045812103a1 0x15222dac19d0411))) (q (q (w 0x67c00445b78292 0x16ee0ec81c08b73 0x6822dec217047d 0x12fc26545bf8352) (w 0x170e1f5840e8b83 0x13ea2e2c3eb07b5 0xe4a2e3c51d0a3e 0x3cc2a745c98586)) (q (w 0x1736251851a8b97 0x13fa2e7c1e70131 0x174626884ff8a02 0xb2c1c945d38702) (w 0x12e624e84b88bab 0x175e28e851f0999 0x149427645d98486 0x13122eec4f90bb7)))) (q (q (q (w 0x147c26045df893e 0x177e2ef84f28983 0x178605780b30011 0x95a2f1c5db0a35) (w 0xd941b085e5857a 0x17922f3c38f0726 0xadc1c845e586a2 0xc7418b825706ca)) (q (w 0x95a2f4c3750bce 0x90a1b2c36506c2 0x1c05e45eb8ba2 0xadc12b40bd817e) (w 0x12d629284b4817f 0x12ea2f6c59f08c5 0x145c273449f893e 0x138e29284e28bdf))) (q (q (w 0x48c0e945f18a22 0xd6e1ad82568be7 0x14722fac4e309f1 0x5ac087451d8a3e) (w 0x135e26b824e8bef 0x5a22fcc457092d 0x10cc23a45fb806a 0x17fe0b885f68bfb)) (q (w 0x12da300c14907c1 0xe641ee46038982 0x181e1ba84968c0b 0x1394304c51f09dd) (w 0x182e169832c89cb 0x5a2306c1230769 0x8542a2460f8246 0x17ec1064611842e))))) (q (q (q (q (w 0xd2c2bc45fb828e 0xf822a0c5410b16 0xb3a309c15502be 0xaba30ac25304aa) (w 0x145c286461784c2 0x145e29285088a1b 0x175c12045258996 0x147c25b46198902)) (q (w 0x1422285c50b0c37 0x127429045098b9a 0x144a24ec5150902 0x10c42ab45138a3a) (w 0x148613a80288a2b 0x98a28ac5150ab1 0x169c23245cd84ce 0x173415645a7838a))) (q (q (w 0x76429a45cd8562 0x17040ff453583ae 0x187e15f82568c3b 0x1202250c4a1098d) (w 0x12fc28d44c78862 0xec01e83e48c43 0x189614082b08c47 0xe601b803907c9)) (q (w 0xf72313c1d90489 0x844248462987d6 0x180c0e0462b885e 0x18b61f5848c8c07) (w 0xe6a317c1d90a95 0xd6a318c451089e 0xd6e19d835786ae 0x18ce24981b90919)))) (q (q (q (w 0x7f231ac03b02d1 0xafc1574637831a 0x137e28c84de8c73 0xe4c2f2c34f0bc9) (w 0x18f624a863b871e 0x124231fc2c30719 0xd4412b46418446 0x191617682568c87)) (q (w 0x622323c3510675 0x4d41e74649821a 0xc6c12b43cf881e 0x13be30d84ee8c97) (w 0x112a30dc2e704ad 0x19362388477036a 0x118a321c34f0c85 0x4dc1e6464f861e))) (q (q (w 0x11da328c47108ea 0x52c0b44653826a 0x2fe15e80be8cab 0x120a15ec2c30551) (w 0x95a251c4a30a36 0x67410742cb8596 0xe44136838e8caf 0x196e177848c8cb3)) (q (w 0x109a2f5c5eb06fd 0x113c2fe465d85e2 0x197e14082a88bfb 0x11d2330c3530921) (w 0xe6a09bc471026e 0x6440e746638756 0xcb427781c28ccb 0x902277c2d3031a)))))) (q (q (q (q (q (w 0x17b412046678436 0xcac25184ec8bdb 0xaf61ba82bc8947 0x19a617e85f50705) (w 0x11ca335c0f10495 0xc5c12b466d88a2 0x774122466f863a 0x192e18a864a8ce3)) (q (w 0x822164c2c90595 0x5a2165c1af0372 0x17741bf4673825a 0x14042874675865a) (w 0x138233bc4f3082a 0x413d849b0992 0x9f41f883da8cf3 0x19f614283e48cf7))) (q (q (w 0xdfa24fc49f09d1 0x195a273c4e70b46 0x88433545a3829a 0x19ae2eb84828caf) (w 0x125a33fc0fd0bd1 0x101c2384681889e 0x1a162e3847c8d07 0x199a274c50109d1)) (q (w 0x12f2343c50309a6 0x5c15444bd89aa 0x7ac23a4017855a 0x1a2e10c81fc8d13) (w 0x1242346c0fd0495 0x5c131468f86ca 0x6c0e842638552 0xc041c64691803a)))) (q (q (q (w 0x1a5603781ce8d27 0xec234bc27907c9 0x10a234cc3c5023e 0xeda34dc4370326) (w 0x16bc1db469d84c2 0xef423845af875e 0x1a8613e82628d3f 0x191a351c257017e)) (q (w 0x4bc1e6464784fe 0x10dc0c9842a8d4b 0x93e26c824e8d4f 0x109c21681af0899) (w 0x1aa61bb849689b3 0xcfa279c50109e5 0x166427646ab816e 0x1666343837e89db))) (q (q (w 0x1a1e232859f0481 0xd8621c83610919 0x1ab61c882ed0725 0x1232357c3d90561) (w 0xdcc24b46b186ca 0x18fe1ba863e8d67 0x103a35ac455092d 0x79423a46b7877a)) (q (w 0x183622c860c83cb 0x1a6234fc4510d3d 0xddc2d6469988a6 0x179e1ba85e68b5b) (w 0x224cc4990001 0x12ac08340018936 0x126e28f84a8820f 0x129a252c5010949))))) (q (q (q (q (w 0x146425644a789aa 0x12ae27b84da8953 0x93a24cc4f70931 0x1324259424f89ee) (w 0x62648000895b 0x12ce30384950d45 0x902264c0a90d15 0xfdc35844d5842a)) (q (w 0xb6c03a842889b7 0x14061fb83ce89ef 0x146623185f105f5 0x10b228fc2e70cb9) (w 0xcba32ec42905d2 0xd2c05484830bc6 0x49c0e845e38432 0x9142cf84648d17))) (q (q (w 0x1ac620783b90d47 0x1ae60c582d10855 0x125a28cc0850a31 0x1af61ba86bb88a2) (w 0x120426484130659 0x86c2ec84808d7f 0x12422ecc4310696 0x55c1fd46c1845a)) (q (w 0xf6c362c3e50d87 0x1b2604282fa8d8f 0x118a28cc1db0a31 0x10c41a5821b093a) (w 0x9043158462893b 0x13ac27184d30a22 0x1b2e22c84968c57 0x93e1f4824f0a0d)))) (q (q (q (w 0x118a1f4c3a30829 0x27a209c1c30826 0x132c33845078052 0x1b1e14086c68ce3) (w 0x12040ea842f08e9 0xd2c05486be8d9b 0x1b3e0dc84928d7f 0xcaa368c1b90891)) (q (w 0xe1424b46778cee 0x123436884928da7 0x1b5614783da8da3 0x95a36bc0e50bd5) (w 0x196a1b5c36b06da 0x196e368836d85da 0x103a368c12d0761 0xf6a36cc26b04ce))) (q (q (w 0x10ec21446db8732 0x1b7e28283968dbb 0x1b861f6827f07b5 0x1204371c5c706fd) (w 0x9042e8837e8dcb 0xedc13583b08dcf 0x1bae111820c8dd3 0x68a36bc2150dad)) (q (w 0x1bb6107820d0356 0x1bbe13682730b85 0x2ce0a680b30419 0x53619e807305b9) (w 0x9541a8827f0c8e 0xb241c8435186e6 0x168622a85a08c8f 0xf941ed814307f5))))))) (q (q (q (q (q (q (w 0x115c0ce81cc8de3 0xd741ac825688af 0xf9414d86c286b3 0xfdc246435d87b6) (w 0x7440d481a48d87 0xfb41ed41d383a6 0x1bd61e183ae8de7 0x1bde190831904ad)) (q (w 0x165617682950b29 0x1be612983c70c99 0x124a0a6c14d0675 0x902309c3f30c26) (w 0x85c12146fb842e 0x110411384908dfb 0x83403881a28dff 0x78c23a47018412))) (q (q (w 0x1c160dc844a8e07 0x1c1e1f982390925 0x1c261e4813108ed 0x112a385c0250141) (w 0x170a386c3cd0216 0x85c2f5470f8592 0x113c21b87028e23 0x1a2e045868a8e07)) (q (w 0x82a389c29504ad 0x13dc2134715833a 0x1afe10c86be89ef 0x1b1c1ae82550299) (w 0x1c5e09a83cc8d8f 0x1c66154826904c5 0x96a38dc2e50b59 0x433c84dd049a)))) (q (q (q (w 0xcb4007803100c2 0x617d82f90656 0x18626b84df04f5 0x16b2126c3f3091d) (w 0x1b2226ec2f105d2 0x137434144df8616 0x1a0e01880608cf3 0x96a363c2810d8d)) (q (w 0x3e17d82f9001e 0x10c422f840108f9 0x6169800084b7 0xa141f280370559) (w 0x1006176871a806f 0x96a364c25d0551 0x13ec27e851d0b3a 0x9f4379425b86fa))) (q (q (w 0x16962d2837e86fb 0x822379c25306dd 0x144c22f471b8446 0x96c201840508fa) (w 0x1374316425b8862 0xb5412b440386ae 0x1c7614786448a27 0xab238fc3b90769)) (q (w 0x2d419f4721850a 0xae430f472385ae 0x1a8612886a08c3f 0xfac377836d04ad) (w 0x1c962cd850286db 0x186a0cfc19f041d 0x176c000461b851e 0x61bf84f909c6))))) (q (q (q (q (w 0xac2393c3090705 0x49c34e472984c2 0x49c13083b48e57 0x1cbe09683b48e5b) (w 0x11da398c4e90a1d 0x1cce22883c503ee 0xbea37ac25d0de9 0xb4c17c473585a6)) (q (w 0x1ce621885ec8e6f 0x1cee19584e505fd 0x124239ec4550c0d 0xa6c207473f8882) (w 0x214277474184ae 0x11cc177844a89df 0x1d0e22984968897 0x12a3a2c34d0dc9))) (q (q (w 0x2a419647478526 0x1d2e22984768e93 0x222d7c3990b5d 0x1c423a6c01900de) (w 0x52c1f04711868e 0x16661a685988e9f 0x1d4610d834d0bd5 0x83a2b0c1dd0ac1)) (q (w 0x174c37e47538292 0xe641f245d3868e 0x1d5e10c84828eab 0x1b9a335c66b0df9) (w 0x1bf2373c31103ba 0x95a30ec2170c3a 0x1b5a1b3c36706c6 0x6ac10746d78692)))) (q (q (q (w 0xddc32f4759841a 0x1d761a486748eb7 0x1d7e17782e5084d 0x8323b0c175021d) (w 0x102c30047638292 0x1d9e1cc875e8ecb 0xac23b4c0570011 0xb9416d476b80aa)) (q (w 0x19cc09481688edb 0x5a41d583e48253 0x1d9a3b8c14b0edf 0x740b4476788aa) (w 0x198e2088662803b 0xcee19e80730675 0x17761bf85dd0655 0x139619884e505f1))) (q (q (w 0xe423b9c1970411 0x7b41254775858a 0x1b123bcc22f0eef 0x95a362c6db0732) (w 0x10dc214477b84e6 0x1c4104477d832e 0xa6c1e7477f841a 0x34c0ae804a8f03)) (q (w 0x7cc087415d81a2 0x38c29c478383da 0x1934386865081c7 0x1e160d781a28e1b) (w 0xedc1dc81110b4d 0x1b400443af875e 0xcf417387128f0f 0x48c0e84713867e)))))) (q (q (q (q (q (w 0x180e30181fc8f13 0xac415682670e25 0x1e2e14083e484cf 0xb3a3c6c18d0831) (w 0x6340e0478f852a 0x122624487048f23 0x1aac16e82e70679 0x18e612f863885bb)) (q (w 0x2fa355c26b055d 0x103a382c39306c6 0x1dec2394793878e 0x80c0d0477b8b7e) (w 0x123c14781ab07c6 0x125a147c3f1091a 0xccc248448d866e 0x12341f28203092e))) (q (q (w 0x9cc27b84730b7e 0x109c03a828f04ae 0x113c3af84330852 0xfcc115848e851f) (w 0x4dc2df81a9021e 0x109c03a828f08ea 0xa3e22784330852 0xcce1ee829107c9)) (q (w 0xf3408581490341 0x10a4213807504e6 0x9cc12b8333089e 0x1aca0d0c44f0ebe) (w 0x50c1f146b3889e 0xc940fb810f07ea 0xf8e0d4825104fe 0x1acc1f1848d0de1)))) (q (q (q (w 0x11cc2df875f051e 0x10a421380750342 0x113c3af84f7089e 0x1ad41bb84f68343) (w 0x6860d0844f0ebe 0x95c1e5813108e5 0xf943be8143021e 0x13dc37083370ef6)) (q (w 0x1d43af81a1092e 0x6862278429084e 0xf7219bc3ef07b9 0xf8e0a183cb82b6) (w 0x16fc09b81a9021e 0x684214807508ea 0xdc20d0c44f084e 0xfbe1c683930196))) (q (q (w 0xcf41fd825509ed 0xfc01d835d07b6 0x1ace3bf8008891b 0x112235ac2d30ce9) (w 0x1126249848f05e2 0x7a231c5a508c5 0x11641db45a584c2 0x1bc61cc83b68dc3)) (q (w 0x1c023afc1b10411 0xb9c16d477b8456 0x1e5609f81688efb 0x4fc3cbc3f307b9) (w 0x4f40ac820c8f33 0x1d7e0d4875e8f37 0x1e761a383490a89 0x19d23cfc12102d1))))) (q (q (q (q (w 0xd342c14675868e 0x1cd229fc79d0a7e 0x5243af44e789ce 0x8740ca82068f3b) (w 0x5940b58171021e 0x81e0a483e4832b 0x1e86128825306e1 0x92a2a0c53f0a81)) (q (w 0x8223cec21d0f3a 0x5bc08747a38b6e 0xdba3d3c1750f4b 0xdac14a836506ae) (w 0x4fc19b436f85e2 0x11d413986a48f53 0x61c08746a588e6 0x1b3c31641818302))) (q (q (w 0xdbc249418787d6 0x89c247436f891e 0xe32367c3eb0882 0x1b3c3d347ab8592) (w 0x1eb608587a68d9f 0x11e23d7c1e90e95 0xfac24747b18262 0x110423c81b10f67)) (q (w 0x13fc185837e8f6b 0x14e410a824109a2 0x3ac248834106d6 0x152c294868f0a9e) (w 0x7540d881ef03e2 0x1eca347c3c70882 0x13d425081fd0422 0x14e416980a90e92)))) (q (q (q (w 0xd041ab836b0a9a 0x15540c6862d0aaa 0x11d4229844f0a8e 0x11043da83c70d1e) (w 0x1b3c2a487ad021e 0x136e26d864a89eb 0x152a347c46d0c59 0xfdc24782310dae)) (q (w 0xbb42a6853904ae 0x153c347835706d6 0xf1c236810f09b6 0xc0436785490792) (w 0x16542e144db89ea 0x18b226dc4db09ea 0x136e26d87a70882 0x168227ac3470a99))) (q (q (w 0x43a347c27304d2 0x109c367c4370236 0x123236bc39908aa 0x108c3b6800906ee) (w 0x1b3c214442380ea 0xccc22a86d70846 0x1b6c1f883f50732 0x12363b3825704fa)) (q (w 0x108e21384230851 0x108c236848d0761 0xdf413e86db07e2 0xe6422a876704ae) (w 0x1b42211c25d04c2 0x10dc087846d878a 0xda246c39908aa 0xa5c27b803786ee)))))))) (q (q (q (q (q (q (q (w 0x1b6c1cc845504aa 0x1a6408746cf850a 0x1b3c362828f0326 0x1a7c03a8009050a) (w 0x1154211848d0852 0x144a147c2610732 0x51436d800904fa 0x974130828f02ae)) (q (w 0x95c16a8008828b 0x5141f28333050a 0x51612e82610732 0x1b5c08783c50761) (w 0x95c13e86db07ea 0x5142138435086e 0x51612e839908aa 0xcb4182830d0d05))) (q (q (w 0x138c2ed82f90656 0x14e41a5847d0a36 0xb5c039854d01ae 0xdc16d428f85a2) (w 0x6e414740378012 0x1a427b842f089a 0x156426c803705ae 0xa6c14e829707e2)) (q (w 0xa2413e86db07ce 0x155c1cc845504aa 0xa140a583e4806f 0xe6416a8009051f) (w 0x43c1e086d0852f 0x1b6c1f286c502ae 0x14e216ac39908aa 0x178c0b0815f01ae)))) (q (q (q (w 0x5862ac83e707f6 0x43c08d81350761 0x584302813f060b 0x16e403885490f4e) (w 0xb5413c82850012 0x10f417a84390a9a 0x197414b84270b5a 0x51401b82570a3e)) (q (w 0xe6422a826104ba 0x4fc087403784b2 0xb5c1438008828b 0xa1e187851882c3) (w 0xa5e1f683bf04ad 0xa5c1e882510d89 0x49400442d58876 0xb5e213842900ea))) (q (q (w 0xb5a17ac455086e 0x10f416a42d788aa 0xf5c08782f505ae 0x11541db812f02ae) (w 0x52c01b85a10732 0x14e42e580d282af 0xcac0548341068e 0x3f42a542d58662)) (q (w 0xc240ec809d0a9e 0x167422f84610602 0xa1c29482d509e2 0x240b080730a9a) (w 0x73c2a381250b6e 0x13642ac82d10e9a 0x6e40da81bb0876 0x155c217843d035e))))) (q (q (q (q (w 0x11541db82f505ae 0xdc2d083b90732 0x55c36d82790296 0x5861a0849282af) (w 0xedc09781570289 0xdc2d0839908aa 0x494142800882af 0xf9401b8455076e)) (q (w 0x19720ddc39902ae 0xcdc14b810f0332 0x168422a83b7025e 0xe640ab83dd006e) (w 0x10d42d742978376 0x95a16ac45504a6 0xfcc16a84d90786 0x1d40cc8427021e))) (q (q (w 0x168422a83b7025e 0x55c19983dd006e 0x66614b81bb0732 0x6ee08783f30899) (w 0x6ec086843b07f5 0x10a432e82570786 0xf7419982970332 0x16841db812f02ae)) (q (w 0xde22a8399006e 0x22097c2810559 0x15402b834f0676 0xdd432f82b1017e) (w 0xb4c39d41578502 0x6ee13783d08333 0x692137c1af0399 0xa5e0e881cd00da)))) (q (q (q (w 0x175216ac29d0095 0x43a16bc2510cde 0x43a0bfc18502fe 0xdc2aa418583de) (w 0x1cd4398841a85eb 0x12b4270430d85a6 0x149c076854e8663 0xd3e0a482ca81db)) (q (w 0xc921dfc44504ad 0x12221e0c25104aa 0xcc3a343f585e2 0x108e22886f48067) (w 0x1de221cc0ed0a95 0x114c353443d81e2 0x113615f8792888b 0x1d420f2c45303c9))) (q (q (w 0xddc133446181ca 0x122607586e684cf 0xe6a246c3770d8d 0x74a212c3a9084a) (w 0x1405c44ad8242 0x86c30c44d98006 0x13c6140826689c3 0x74422981230d49)) (q (w 0x9e427244f788a6 0xf42272c2ad04b2 0x1532289c3b10dd2 0x154004451986ee) (w 0x1e222d0c0570a3f 0x86426345af88b2 0x175614085968b97 0xfee1ee833307f5)))))) (q (q (q (q (q (w 0x1732302c171021d 0x1a0e001865f850a 0xcf234cc06b0175 0x5241ee437386e6) (w 0x1a9e0c7810e8d4b 0x1dfc106803d0175 0x1b16178870c807b 0xe6a363c0570e51)) (q (w 0xddc19f46cf824a 0x1b5e1cd83dc8da3 0x1cd2027c04f02d1 0xcd401e46db861e) (w 0x5400981d0866b 0x1b9e12f82aa802b 0x144a1e5c3cb07f5 0x48c0e646e9826a))) (q (q (w 0x131a386c4590deb 0x171c26345098a12 0xff42a845c786fe 0x87c10e86048e53) (w 0xddc1408262843f 0xfd41c484788e8f 0xc3c04285a68713 0x7d433643f583b6)) (q (w 0x169e0c681c283eb 0x61633681f50309 0x1dfa0fac2270415 0x6440e6474d827a) (w 0x113c21984728ea3 0x1e26111848e8ef3 0x92a3d6c0a90a71 0x65c36e47b58462)))) (q (q (q (w 0x1e5e0a187968dbb 0x7ec0fe802f0275 0x1bd624a86f4805f 0xc9a3c6c2d30f19) (w 0xddc09742ef85de 0xc9e04581d0825f 0x45a34ec1250d39 0x1ba41d847b7801a)) (q (w 0x1ba602886168763 0xe0208bc4a9022d 0xa0419d44a9868e 0x5e14080168f73) (w 0x11d2336c3bd0cd9 0xe6423647bb863e 0x1efe13e83e08f7b 0xb141c947c187da))) (q (q (w 0x19bc31e47c386ea 0x7bc23a463d81fa 0xad425447c5886e 0x12a60eb81c2856b) (w 0xe3215bc2b70cdd 0x1bdc23b40bf817e 0x6ac0d784908f8f 0x165c3c782ac8f93)) (q (w 0x7b60f6868c8f1f 0x92a2e4c3750b91 0x192c1c9468d83de 0x1f3621f861e8f97) (w 0x1a6a3e7c13f07c1 0x56c1f0469b88a6 0x6c424747d182a6 0x9cc38b47d3836a))))) (q (q (q (q (w 0x73238bc5fd0ef2 0xa5a3eac1ab0362 0x9c404d47d78232 0x150c21885448fb3) (w 0x15160ec82408a87 0x106206bc2d501ad 0x12542d942d585a6 0x154c01b87288833)) (q (w 0x16ce02a8672806f 0x13a240c3470901 0x15c0b4404f8292 0x1f76184837e8fb7) (w 0xc921dac3c50769 0x11d423982ed04e6 0x14d42b0852a8fbf 0x14d604285288a57))) (q (q (w 0x125422081f108e9 0x1efe1f887be8ac3 0x43a38fc2590e3d 0x12540e781e703c2) (w 0x13d627a85588fc3 0x1f823f1c0350175 0xef423b47e18d4e 0x14409385a4877b)) (q (w 0x3522d2c0210116 0x1405d47e5808e 0x1a9c0fa47e78006 0x1406041f5821e) (w 0x8e43f246a78006 0x1f961e484768473 0x34a3f4c07d0131 0x1c2a3f5c07d046e)))) (q (q (q (w 0x1f404e41e783ce 0x1fb605780088e17 0x1f923f7c0890011 0x11d23f2c49503ee) (w 0x11923f8c1f1086e 0x43a3f9c1d90612 0x2723fac229044a 0x1ada3fbc31900fe)) (q (w 0xb4c20d47f987da 0x1d42df47fb831a 0x1262213c4270852 0x11ca055c0ab015a) (w 0x6e421445bf886e 0x1dda0d5c4950356 0x38c29341b98462 0x10a63ef849081c7))) (q (q (w 0xa5a3bbc0eb0a51 0x125408f83c50ef2 0x14a406f85388ffb 0x149c074852881bf) (w 0xa5e3ea829681d3 0x33c06a82f30101 0xe601c86828103 0x199206ac2330499)) (q (w 0xc2c299424d8112 0x14ce1bb862485e7 0x1ff2312c4510f79 0xcd4106466583d2) (w 0x19960858664866b 0x1d722ccc0e50b31 0x77c3da475d8152 0x5460a881fa8f6b))))))) (q (q (q (q (q (q (w 0xc5e1c783170c8d 0x22323c15f07f5 0xff42c247bd8336 0x1ca42a947fd8b0e) (w 0x2006036808c8fff 0x200e0bc86cb0ffd 0x120c23f834d0a85 0x201e071854e900b)) (q (w 0xab2404c0550d05 0x1d22405c3e102ca 0x12fc2ed81fd0d72 0x1ae608587d683fb) (w 0x159a2e5c34b0b95 0x16b22b4c56907fa 0xc242c347d78682 0x1eb42a645918b22))) (q (q (w 0x203e3bb854a901b 0x15ce2b883fd0ae5 0x1b8e1a386e30901 0x2046106822b03e9) (w 0x506408814103e9 0x43a026c04d0e41 0xdac11c80d3046e 0x9603c8025004e)) (q (w 0x83a0fac0350cbd 0x1a8a0cdc1490336 0x83e3928383080a 0x152c072c0e50a71) (w 0x27429080988473 0x14861cd867c880b 0xe62d1839b0071 0xe40cdc19b0011)))) (q (q (q (w 0x168e04481ca8073 0xf7a069c10301a5 0xa1402a82ad0816 0x140412b43df8296) (w 0x10c410b86e28817 0xe7c22f45018b1a 0x13f4271859d0e6e 0x10c41a3837f09f2)) (q (w 0xc242b3856b0ada 0x145c28a84148acf 0xe8c27a837f09f2 0x13d41bf441585a6) (w 0x105439b84e309f2 0x14042b844158612 0x200c2b38309082a 0x1d8220ac5550072))) (q (q (w 0xb4c2aa4501830e 0x9e428083410bba 0x10540b783eb07b6 0x17e41cd87ff0612) (w 0xe6c1ef8008882b 0x6443b043df8ffe 0x27c07780288ad7 0xb6412982e5013a)) (q (w 0x15ac0e580770232 0x224372854100f2 0x1ce40ea81dd0a5e 0xde42c18431042e) (w 0xc242bf85650ade 0x7ec108844880ef 0x168a077c18b0322 0x9140ee852f03c2))))) (q (q (q (q (w 0x3bc0ba810f02c6 0xdfc28184d30942 0xfac31483410272 0xf7c0b780770a02) (w 0x200c2b787ff0612 0xe6c01c84150aca 0x5941f240398bf2 0xe6c140826700ef)) (q (w 0x91603a869481df 0x69201cc0ef0071 0x17e401c40ef8f92 0x15dc1a6853c8073) (w 0xb661698674834b 0x84419788050b05 0xf743bf827907ce 0x176c28e814907ca))) (q (q (w 0x14fc1bf84f909f6 0x188c0518009015e 0xb9601c83090736 0x188c17280b50011) (w 0xe2172c39b0072 0x15da1a6c39b0c46 0x156216cc57505b2 0x159c16c83df8e22)) (q (w 0x134c37e42d98146 0x10561f3847f0a46 0x7540e5816307ba 0x159421882170bda) (w 0xb642b7857f0b06 0x2403580710736 0xe440182e5069a 0x8642e342d98612)))) (q (q (q (w 0x15d42bb853d034a 0x86c3a241a58ac6 0x18443eb86e4869b 0x150a1a6c34d0a76) (w 0x7fa1a6c34d08c2 0xd0409c837f0b52 0x184414085ad07ca 0x2c40d2834d0ada)) (q (w 0x188c051800900e6 0xb9416c83090736 0x72a0d2c0391006 0x5d40b1810f0fa6) (w 0x5bc004807100d6 0xe41f586290c46 0x17e43ff81a50736 0x136163804c8073))) (q (q (w 0x10e20d2c0b10011 0x1ffc1bc82d982f6 0x198201cc8030072 0x2dc16e40c98192) (w 0xa440a642dd800e 0xa0c16e429184aa 0xb9601e83e485bb 0x4a21a6c6c50ca1)) (q (w 0x113c3804147828e 0x3a6074854e8893 0x1e02117c22f0d19 0x8bc0874295852a) (w 0x11861e487ae845f 0x1bca297c2390a9d 0x5dc074453d84a2 0x150e0ec86b08a7f)))))) (q (q (q (q (q (w 0x14e20fec0a903f9 0x3762a5852901ba 0x16d438a803b0fd9 0x159e09a83d08ac7) (w 0x149a08dc11b0769 0xf3a070c53901c2 0x1c5a1dac3eb06de 0xb34070456b8262)) (q (w 0x1322166c0db0726 0x1e7a1c9c5cb0c42 0x5642fd45718026 0x14d629a85468aeb) (w 0x1d222bbc44f0f89 0x524172457f8bbe 0x78c13784748b07 0x16a61b580d88b47))) (q (q (w 0x19b22d6c1310d71 0xeda137c1e304de 0x2322e3c2ab07b2 0x1a7a003c003000e) (w 0x56c35b45cb887e 0x36602d80d88bdb 0x1d6a310c1490ce5 0x171a311c26d04d2)) (q (w 0x16c22e3c16502c6 0x1cd42b746518242 0x147e3ed851e8cbf 0x193a336c5710119) (w 0x17c636d84310be2 0x73a33ac1490251 0x1f9233ec49503c2 0x1cc417f468d8dee)))) (q (q (q (w 0x1a5626d855685ff 0x1de1408077025d 0x1a82097c0a30659 0x113430f82570d6e) (w 0x1024237848e8d47 0x1ade0f8847888df 0x1c22301c18d0c05 0x17b408746c588a2)) (q (w 0x172c36284410c3e 0xf2408745cb8d3e 0x11ba2f6c16f0b86 0x17b422084750362) (w 0x56426d446f8b86 0x11bc2338409091e 0xe042a744678b86 0x152c12084d109fe))) (q (q (w 0xb0c15982110872 0x18a2237c467058e 0x17f41cd810f02aa 0x5562e5846f03aa) (w 0x136c15f83f906dd 0x1ec20aac46702aa 0x5541e4861f087e 0x43426d415588ce)) (q (w 0xd04316415582aa 0x55623381550f9a 0x4ea1b7c75f08e9 0x1b3a09dc27b0662) (w 0x1b4213dc04f032e 0xd9c18b43318502 0x22c2e742d785ae 0xd1c1bf40238046))))) (q (q (q (q (w 0x7ce0f98656862f 0x16fa110c2210419 0xce416d437f83de 0x82c216865d00e6) (w 0x68a0d5c1970356 0x4943ed407580ea 0x89c165848e8417 0xce60a486288597)) (q (w 0x82216bc0f305ad 0xf4c13143c98292 0x98e3188495079e 0xc2c1c185f50e69) (w 0x103409a81ba87f3 0x103624a86bb0766 0x9e01380590b51 0x1c7202cc3eb0c01))) (q (q (w 0x10b615682af04d2 0x1d2a21fc4590be5 0x10b43e1444b8896 0xe441ba82c500a6) (w 0x1532162c375058a 0x11441de44678e6e 0xd7c3308100877b 0x169a1afc48b090a)) (q (w 0x21417e846f893e 0xdb40aa449f861e 0x16fe13983cc8b53 0x187a2e5c3ed0d45) (w 0x170a15fc2bf0806 0x18c41ee4403826a 0x17b627f83808b9f 0x19122f9c0710fc5)))) (q (q (q (w 0x27604c809d04ea 0x112a06cc05d01b1 0x67409a827588a6 0x43a0cec1c7031e) (w 0x6740e4818f0aea 0x540e485b0831f 0x6760e384530f7a 0x12020e3c80f0a9d)) (q (w 0x161a225c2430bae 0x7242fd42f385e6 0x63c0ce41c9833a 0x120627a854e831f) (w 0xaaa2bac4530c0d 0x16cc0a042998532 0x6740e48203040a 0x58c36b4141831e))) (q (q (w 0x1f4c0d781cd0dea 0x17dc24784950876 0x8c4302418f82e2 0x63e0c7819d8466) (w 0x15c41ea85130e51 0x63c0bc81d102e2 0x19520e4c1df092a 0x724004820380aa)) (q (w 0x7260ef84950ea2 0x16441af84e70af9 0x163c10180090116 0x1d440bb80db0392) (w 0x64c3da81d10106 0x1f241a0818f02f2 0x7260ef8495039a 0x18c0de848501ad))))))))) (q (q (q (q (q (q (q (q (w 0x9340e7810100d6 0x18e24a80090322 0x124421d839b051d 0x33404b810081af) (w 0x73c06b8485037a 0x64c2904097892a 0x58c0318123012e 0x77c0bb81c90242)) (q (w 0x6740b8810f0f6a 0x18e0c7815b031e 0xb5204bc1930cf9 0x48c32a40cd8862) (w 0x18c0b183fa81af 0x6bc0c984f70736 0x7440e785af02f2 0x77c2a7816b092a))) (q (q (w 0x4061fe855280c7 0x63e2a8816382f2 0x1064004805501ad 0x63c09184950ea2) (w 0x6ec37340d783be 0x18542e3419187a2 0x6440f283c3064a 0x6c30686e107b2)) (q (w 0x42c046866d002a 0x1bd40d781790ea2 0x12540bb806301ae 0x17fc0ef818f0246) (w 0x18e04282fc802b 0xee01d860f03e9 0x1bac3e480cb0669 0x34206bc2230e36)))) (q (q (q (w 0x1bbc1b240d18146 0x64616185e70722 0x5640183750029 0xbe20a0c14103a1) (w 0x4343bd419d85a2 0x114c0a081cc8377 0x726228846c8283 0x1fba070c0e10a95)) (q (w 0x114408d41cf8116 0x5560bc81548237 0x9320a1c143066d 0xa6c14841d183c2) (w 0x7961bb82dc83bf 0x9ba0fac4530b45 0x12540d5420388a6 0x3ee07d82c48357))) (q (q (w 0x642102c4530891 0x94414a419186ea 0x9360ed849e8467 0xea137c1790b51) (w 0x113c1bf403b806a 0xe622e80388523 0xbea01dc0030075 0x18bc2a342958c56)) (q (w 0x9042e887dc858b 0x155a16ac54b0a9e 0x1a5a066c54d019a 0xff42c942dd8272) (w 0x174c2a542f98b1a 0xbf62a685490ab2 0xa4e14e829307b5 0x1bea14ec2c50aad))))) (q (q (q (q (w 0x8443b1433783b2 0x4c422b435f8146 0x86c2b6437f8232 0x14da1e8c6110a76) (w 0x147c0b443d58ce2 0x115e10b866a8893 0x2243c3814b0891 0x2262d7870d0246)) (q (w 0x7840e884190011 0x16543a04419892a 0x5c421c446d85da 0x10dc34d81a0893f) (w 0x13de22787f08343 0x144e29481dd0aad 0x147e0b68173021d 0x14860bb80dd044a))) (q (q (w 0x154c02781250e51 0x2cc0bd80af0012 0x372057c5210ec6 0x147a057c0af02ee) (w 0x3ec29745218216 0xf2a29bc0af02ee 0x147c104800904f6 0x16dc059877f02f6)) (q (w 0x14dc29087f503f2 0x26400c804e84f7 0x16dc3bf875f0012 0x1fd4059802703f2) (w 0x14dc13d851f00fa 0x9e06d80af0a42 0x152c29c80dd0ccd 0x2be22c8606809f)))) (q (q (q (w 0x152c29481dd009d 0x1d242ef8636809f 0xe4a13dc2190f5a 0x4bc3a94393831a) (w 0x4be263851b0bb6 0x152409782110f45 0xd7c263412f85a6 0x145c279851b065a)) (q (w 0x4bc0c580cd0a1e 0x155c1c9854905a6 0x190c2a683410d7a 0x15542a383670a72) (w 0xd942ac80af0e7a 0x4be10e817e815f 0x76c29480fd0496 0x155c2a381d5053a))) (q (q (w 0xa1e16982868497 0x14e42a580dd09c1 0xd0429481db02c6 0x2bc2a8855906ce) (w 0x15541b285150aae 0x7b40bf41638a8e 0x36c2e4412f825e 0x152c24e84e10602)) (q (w 0xff42a9824b025e 0x151c1c9854902c6 0x1564321854d0682 0x2bc2a883670a72) (w 0x15541b285150aae 0x19bc16685d8825f 0x154c269804f0466 0x131c1fe852306ea)))))) (q (q (q (q (q (w 0x4bc00a854b0436 0x190c2a683410aae 0xd9c29c83650ab2 0x13e05785510aaa) (w 0xbc412b829b0da9 0x1eea097c0af0736 0x1c620b1c45303d6 0x2bc1c285950e3a)) (q (w 0x1afc0a1854882ff 0x133425f85db0a3a 0x78c120810f0996 0x5fc230847503aa) (w 0x1534097816301ba 0x2bc1cd85550c86 0x152c10d804f08a6 0x15641b38539002a))) (q (q (w 0x1b4c1a6412f86ca 0x2bc1b28453025e 0x2bc3ff412f809e 0x1524169827a8287) (w 0x5fe0bf85c882c7 0x10241c441ed8286 0x160c35287a70ebe 0xe6c1b386430b6e)) (q (w 0x7b40a1804f015e 0x4bc2a3816303f2 0x190c2a683410aaa 0xd9c29c83650ab2) (w 0x4be1c38681009f 0x50e05782550965 0x4bc0a1864b0b91 0xb941eb8206825f)))) (q (q (q (w 0x1524108849704c6 0x190c1a087570906 0xe1c1b385390ab2 0x2bc09783cf07ce) (w 0x152a0a1c38b06ca 0x199c13182e5048e 0x190c12584970292 0x36c1b385390ab2)) (q (w 0x50c2fc852309a6 0xe2c1b280af025e 0xb720b1c04f070e 0x7f42f181ff04c6) (w 0x58c2a482190f5a 0x50c291851b0942 0x15341a083cf07ce 0xd9c29c85590c86))) (q (q (w 0x4bc0278365015e 0x1e020a1c17f0716 0x50c17882570592 0xdc057c0af025e) (w 0x9ac2e1404f809e 0x1ca42a982c306ca 0x90c276832e825f 0x14e42a4854b0152)) (q (w 0xb2c24782110a9a 0x181c087839b083a 0x5940b781790c52 0xfac13c819101b6) (w 0xb0c15e82af0806 0xd4c1b4834106ea 0x26a054c7ff025e 0x822050c0a10366))))) (q (q (q (q (w 0x4da097c20d0be6 0x47c0a041378866 0x143f386ec823f 0x155c18785288287) (w 0x5fe180831682c7 0x7ac0c8c4590d15 0x7b620886f88367 0xc5418d84510965)) (q (w 0x86612a85ca83fb 0x11d20d8c1b1021d 0x95a10dc44f084e 0x1bc2121c4010c46) (w 0x16e43a9424b88aa 0x9ae10e877284c7 0x1daa13dc1eb064d 0x10c43c6429b850a))) (q (q (w 0x1d9c3478256857b 0xb7600a854a859b 0x5040e687df01dd 0xb9600a81c681df) (w 0x1caa18ac0570ca1 0x5421c431b88b2 0xd3622c872c864f 0x15c0908795021d)) (q (w 0xf442f5854e86bf 0xff417943658a82 0x12a179c3650aa2 0xbcc04080330532) (w 0x40c299823b0d4e 0x5cc1a686910ef2 0x4d409881750b5a 0x1416e801506be)))) (q (q (q (w 0xc18a879508a6 0xce17280570242 0x78c0e681af08e5 0x12e09084530066) (w 0x16e02e805b019d 0xf640fa831b0b7d 0x540c4805b0556 0x1f5408580570fb6)) (q (w 0x78c0e681ad0d22 0x34a02ec4530242 0x5402e817b0fbe 0x6b40d787d50f2a) (w 0x1a4429986a7039a 0xcc0f180570242 0x14a202ec31508a6 0xd94040c54f0616))) (q (q (w 0xb9416e804b00ba 0xcc0f186910a66 0x3bc02b831508a6 0x78c0e68193035e) (w 0x48422980050066 0xce229812104f6 0xca025c0050959 0x7843f440338aea)) (q (w 0x26c17680d880bb 0x56402f82bb00fe 0x97c1914047808e 0x8c0f3801f00fe) (w 0x174023810f023a 0xc9c02880210a5e 0x22c019801501b6 0xddc00b402385ca))))))) (q (q (q (q (q (q (w 0x11e142874e802f 0x146037806b0661 0x1760018055028d 0x37429780fb01c1) (w 0x1fe085864880d7 0x12a067c3a1022d 0x191c1ee404b8116 0x5241f183fa8117)) (q (w 0xe4415b838e81a7 0x40e2e886fa81df 0x202a08bc1390401 0x47615c827d07da) (w 0x82a0a3c4f30655 0xc4410741ad8292 0xac41ec840c835f 0x4941058617092e))) (q (q (w 0x1e720e6c05704c2 0x524103870101ae 0x4c2d840d7802a 0x76c0e241e78032) (w 0x12540f887c6838b 0xb4021813a83eb 0x31c0ff832f029e 0xb624d84c10c12)) (q (w 0x3ba021c30f00c5 0x10fa031c37501fa 0x48c01c40c78352 0x4d4397413b8242) (w 0x35e11180d6829f 0x18a42e181650d55 0x6a422983ce8353 0x6a61cd849707d6)))) (q (q (q (w 0x1bea11dc73d0aa9 0x50212fc2170d9a 0x92c2aa41418246 0xdec17b832c8497) (w 0xd0c1a284d684f7 0xade3bb85308533 0x5f60c1817d045d 0x5ac087814904d5)) (q (w 0x14f4167418382e2 0xeac0f282ab0c0e 0x11240048167084a 0xf4c1cd81490416) (w 0x32c104877f01ae 0x19041f887630292 0x5dc0c182230f12 0x5e40b8810f0f3a))) (q (q (w 0x32e0b8810f069e 0x60c065813d0375 0x107c3c240cb802a 0xb0c15640d780e2) (w 0xa040b2859682cf 0x15520c1c4950f16 0x1a042aa41e58cba 0x86e10d85548447)) (q (w 0x1f420cfc19f0aa9 0xadc296422f854a 0x5f60be80e8855b 0x152215cc16d021d) (w 0xb3e2a585590b7a 0x39e29380e70a51 0x15520d0c3990341 0x65c2aa41938326))))) (q (q (q (q (w 0xb9621b8554832f 0x1552176c43b0aa9 0xe642aa42f38856 0xc3e208844685ef) (w 0x1552188c5b90aa9 0x10440d1431b8842 0xb7e20882de8347 0x116a191c4550aa9)) (q (w 0x10d42aa43278822 0xd0e208839a865f 0x15521a2c4110c99 0x11142aa434d8bf2) (w 0xd861b0855486bf 0x15520a6c4110299 0x1c8c2aa43658e06 0xd462088350870b))) (q (q (w 0x12321c3c4110cb5 0x10440e943898822 0xe2e2da855483a7 0x15521ccc6dd0aa9) (w 0x18942aa439b8eaa 0xde01b85548797 0xa5a1e8c4110e01 0x104435c42978822)) (q (w 0x77e20881de87a7 0x15521f1c5630aa9 0x10442d643ed8ad6 0x10362bb85548803) (w 0x15520d5c1ab0aa9 0x104413a42918522 0x107620886ec84eb 0x50a0ddc4110375)))) (q (q (q (w 0x4dc2aa41438822 0xdfe1bf8554826f 0x1552135c26b0aa9 0x104402542cd859a) (w 0x98e13185548097 0x6a203ac41100e9 0x13dc2aa41a98822 0x25e04b85548823)) (q (w 0xe3a0d0c1a10aa9 0x15fc264438f86ea 0x132c25a85a6883f 0x12441fb83be8843) (w 0xc242c043bf8926 0x3ac15b43f78af2 0xade21e85fe81d7 0x12442f3865905dd))) (q (q (w 0xe3a11ac0f9046a 0xff42af42ef8e0a 0xf9c22b438f8aba 0x133428e847e884b) (w 0x10ae17b80d2884f 0x7060e187b70381 0x272219c2370e7d 0x14fc0e3409d8f06)) (q (w 0x37e06f854e886b 0x8c622082310851 0x10a63c8850b0ff5 0x215ec5090579) (w 0x1ec20244378612 0x1a7c0da810e880b 0x6d60ba816f077a 0xd1612983c30689)))))) (q (q (q (q (q (w 0x16821dec309041d 0xcc0b143c380de 0x1a0a21dc009039e 0x1cea1e1c1cf0786) (w 0x18b4161854d0902 0xabc299861b04f2 0x18e4158842f073e 0x14442a9864f08ca)) (q (w 0x155c28984e307fa 0xcc00d801305f6 0x1c04685290876 0x1bc16880830786) (w 0xf0e2a880150a96 0x156424082170911 0x144c2a48295087f 0x10ec01983150aae))) (q (q (w 0x1c046852901d6 0x542a582d10106 0xddc3be83750a9e 0xb6418b400780de) (w 0x3ac316855881d7 0xbec27184f9006e 0x153c00a85570612 0xb7c17480070d12)) (q (w 0x14643b6877d05b6 0x20c24a837506ee 0xbd2003c06f05a2 0x1c1e1806f05be) (w 0xec01f826681d7 0x168430781cf01d6 0xee00383c300de 0x23400d86af0d39)))) (q (q (q (w 0x1bc2d0860f0076 0x1e00383c308b2 0xee2ab8513035d 0x23c009801b0a65) (w 0x201a01fc00700de 0xb7c01b40eb82ba 0x6be037803f02bb 0xf641eb821b079d)) (q (w 0x6412580130556 0x36c07540138036 0x152c15985d281d7 0x3ac3ed81790026) (w 0x15640f380c10a92 0x18fc316854f0a9a 0x23c00c8003035e 0xb7c3be876d000e))) (q (q (w 0xba4175825504a6 0x1e037803f05b6 0xfc003817b02b9 0x9fc0a6400780de) (w 0x2140e2401384aa 0x17c411a85588033 0x11741c882c3006e 0xfe07c852906ea)) (q (w 0x17c4037c179006d 0x14a401f83690ab2 0x84411f854a807f 0x82c2f087630442) (w 0x154c1fe85510292 0x11ec167408f899e 0x14d401f40c1899e 0x23c060801500c6))))) (q (q (q (q (w 0xca41a584810a72 0x195201fc34108f6 0x9841c480090756 0xa0419d85a10562) (w 0x11ec01f854d0a32 0x154c1fe85510682 0x11640258088807f 0x11742a582c50a26)) (q (w 0x144202404b83aa 0x243b8853280c7 0xc3a047c2810b42 0x59417883e1090a) (w 0x3f4123878f037a 0xcec03d807100c6 0x13641bb8281011e 0x5c40878177017a))) (q (q (w 0x201c1c0406382d6 0x1d6c0ab82b30a9e 0x95c287825d09fe 0xd0416882e70836) (w 0x924031407180a6 0x14543d980d5013a 0x18dc20b8211085e 0x140c27c84a10a2e)) (q (w 0xf941ca86bb0676 0xddc02883e103be 0x542a38549031a 0x19405182810736) (w 0xddc31e849680c7 0x18c40387dc80f7 0xcec1a08071067e 0x155c02983e5072a)))) (q (q (q (w 0x151c2a4818d0d76 0x77c03d854f002a 0xddc140839b07c2 0x974138875a80c7) (w 0x3c403c83590136 0x77c121833b00c6 0xa041cd805107c2 0x3a42f6406386ee)) (q (w 0x55c25d82b30a9e 0x76c12c81c30eb6 0x18c2948535049a 0xcec1a08549031a) (w 0x151c02982810736 0xddc35d8557002a 0x18c05a819480c7 0x18c3b7853280c7))) (q (q (w 0x14d41fc40638502 0x1ee2d580718a52 0xd0c0c283a70891 0x34c1a7826b0efe) (w 0x5e408780cb0b6e 0x15240b5821f02e2 0x26e01380ec811f 0x2761a086ff0901)) (q (w 0x45a05ec59b09d5 0xa0438983e50146 0xe643cb83048183 0x35617b83230856) (w 0x8f2075c17f04bd 0x7a413a40ed8bc2 0x110c12b4117878a 0xcf419d80b8829b)))))))) (q (q (q (q (q (q (q (w 0x1e6c3ac810e8173 0x15ea0aec1490c42 0x15f20bfc3fd0796 0x152a0bfc17f02ea) (w 0xdd40e3418581ce 0x1254329419582e2 0x127a0d7c19503ee 0x6540d7831f02e6)) (q (w 0x6be2d582fc832b 0x15cc2b4871105f1 0x3b410441bd8ffa 0x15c02a831b04c6) (w 0x6f4310814901a6 0xfb423b84730602 0xf2c0ba8171026a 0x5fc084810b092a))) (q (q (w 0x3b61ba81f7032a 0xf041b682cd07d9 0xdd40768495026e 0x9b43c98036826f) (w 0xcbc23e832507ce 0x4d423941bd885e 0xc5c27d851d037a 0x4c41808495068e)) (q (w 0x5fc0ca80ed06ea 0xff40ba8586826b 0x9a408d417f8b0a 0xf14239832f064a) (w 0x125409a817f032b 0x4d607683750262 0xdd409884950329 0x5d42c940ed81da)))) (q (q (q (w 0x4d4076858d07fa 0x85c22540ed826e 0xd1c3428316826b 0x12540988652826f) (w 0xa9431040ed81da 0xc2c1c1417f821e 0x6f602984f0832b 0x13520e2c4950689)) (q (w 0xc741b341cf8842 0x3be07982ef01de 0x1752079c3750ee9 0xdd405f41df86ee) (w 0x3061bb80c0817f 0x49e22c812703a5 0x1dac1d6863504cd 0xa0c00180550b9a))) (q (q (w 0x155a001c6a906ee 0x220fbc29d05aa 0x86e00183770f72 0xd7c0f182450ed9) (w 0x183c1a1421f86ca 0x1560a5828f00aa 0x18ea101c1230405 0x764209422186ea)) (q (w 0x11d40e2814c83b3 0x71622886f703e2 0x1ffc00281270475 0x8d609080570b62) (w 0x59c31c83d7079d 0x114c09381690586 0xdd411a834d03a6 0x48402b85b1000a))))) (q (q (q (q (w 0xabc16187fe800b 0x1400d83750d96 0x5c10d400580ae 0x2441bc84348037) (w 0xde415b80e88123 0xb4c17f412181c6 0x49e1ca82f70ff6 0x59e1bc81210871)) (q (w 0x13416386e90011 0xecc2288566809b 0xdec0a341d3876e 0xe543fd830d0a1e) (w 0x9e404182d303a6 0xac400f818d0a9a 0x4942a382c10a66 0x8c37482610042))) (q (q (w 0xbd41bc8091055a 0x7e0b380270a92 0x13a4279827b0e6d 0xe5409387fb0a1e) (w 0x1042a380a307ca 0xa1412c860f0a9a 0xa6c0a580450006 0x9c2a4801f0012)) (q (w 0x59c026823905ea 0x36200fc16700a6 0x8611c851f046e 0x9e0ff85df0c15) (w 0x1061a084930901 0xa5a022c15902b6 0x8b40878131025a 0x12041a080410c66)))) (q (q (q (w 0x153c2a683490a72 0x31c2d74045808a 0x18dc2e08544809b 0x8dc1b583be818f) (w 0x19940f4811e81b3 0xadc0714117822e 0xe4c29c40e382ee 0x5a40988144823f)) (q (w 0x17c099802a824b 0x4ac06782988057 0x1f7423282650016 0x13e428880950032) (w 0x13ac27184a7097a 0x76c04280430cd2 0x30c06286368017 0x12dc25284c10126))) (q (q (w 0xdba02fc5a70976 0x24e24a8149069e 0x1602040c3750101 0xd0414a40958e6a) (w 0x652061c2d309ce 0xfac35840c58e4a 0x1ac2062c0c50566 0x138c1ea40cf8566)) (q (w 0x77404087350be2 0x4ae10b8738824f 0x10dc24a83eb0089 0x1ac2022c54d073a) (w 0xd0c2e283eb053e 0x11600a854b008a 0x154c022812b0ab1 0x15242a5803b03ba)))))) (q (q (q (q (q (w 0x1160408557002a 0xfac358829f0ec9 0x49e093854c825b 0x4b428a848108c5) (w 0x152c01d855303ba 0x1142ab8081002a 0x19c201dc3770a9e 0x1592022c5a7096a)) (q (w 0x156c2be8045025a 0x14ac093820f0186 0x151a022c5350102 0x11bc39a40c383b6) (w 0x151c2a68549024f 0x153428a8286825b 0x4b42a580cb0a8e 0x20429a80450186))) (q (q (w 0xddc2a785570076 0xec048854e8077 0x11608183168077 0x154c061c1dd0189) (w 0x31604081dd041e 0xb74062843f0a91 0x30c01b40c58aae 0x8441f185388187)) (q (w 0x12042ac84890b32 0x152c18a81dd0186 0xec2ab8015018a 0x71c2a783770102) (w 0xbdc1d740c3802a 0xe7c1d283f4818b 0x151c17a85510016 0x31624a80c48017)))) (q (q (q (w 0x155c040800b0a99 0x161a005c0c30076 0x153a081c3fd02f2 0x244005c3770016) (w 0x70c0c581e48123 0x13ac02484bd04ae 0xa9c15180430056 0x31412c826104ba)) (q (w 0x3a4081858505ee 0x36c24a81c701be 0x2442c481db010a 0xec061800b0a8e) (w 0x1cda005c3750102 0xb4c218800107d2 0x13e428b84e3068e 0x2c294402b862e))) (q (q (w 0x17bc0ec82fa8017 0x87a01dc59d0972 0x1c32021c00b092a 0x54c2b840499002) (w 0x16bc386806d011a 0xcc024804c810b 0x7a41e9403383c6 0x62c25485468093)) (q (w 0x17bc17d82d105e6 0xb9404084950972 0x5fc103404d8016 0x2460ac83d0811b) (w 0x12f404e85a70a91 0x75c26f84e709d6 0x153c01985470a6a 0xa943e7403385a6))))) (q (q (q (q (w 0x48c042815b024a 0x2160058117021e 0x151c0eb80bd09bd 0x153c1698033010a) (w 0x152c1ba83770a32 0x1522019c00b0102 0x9e426982070dfa 0x120418b85dd0a06)) (q (w 0x154c3d484db0ab2 0x152c2a882d307fa 0xdd41bb85190a9e 0x2c04080330686) (w 0xc5c02684fc8067 0x136c02185590a6a 0x3b42a78081021e 0xdc0b780370016))) (q (q (w 0xdd41bb85190a96 0xce1ba81c70066 0x2c24a81ef0461 0x13d427340438bfe) (w 0x5429a80810a9e 0x10e2a680330086 0x17dc02181a10015 0x2c02180ed0066)) (q (w 0xddc021404d86ee 0x9cc0bc83cc8087 0x2c076840d0522 0xcc00580ed0bee) (w 0xdd41bb8043009a 0x2c0be80de8087 0xdd402180db0066 0x7c4385400b8a52)))) (q (q (q (w 0x51402a84188067 0x14c005860f02e6 0x1361f886328087 0x197c2f7803b0129) (w 0x9640a7403b8bde 0x15624a85ef08ce 0x2c0f581b30111 0x1bdc30f87f88103)) (q (w 0x21600581b50632 0x25609f822f02d1 0x58204ec42f0269 0x9e4217867702b2) (w 0xe541d383e108e2 0x4fc24a879907e6 0xdac2194095812a 0x8b405986b2817b))) (q (q (w 0x2ce2a485b7035a 0x154a061c187021d 0x7e4025820f0a02 0xd2429c87070166) (w 0xe7400083410902 0xc2428c854b06ee 0x502025c5570a9e 0x24408740b383d6)) (q (w 0x2cc2db87330126 0x1202048c00b0a92 0xc0437b80010f7e 0xe7400585b70122) (w 0x24628c854f06ee 0x158423a809d0ab1 0x153c005849503e2 0x2540b681ae8127))))))) (q (q (q (q (q (q (w 0xddc3998093021e 0x1464169854f0a96 0x2440fc800b010a 0x130c0fd40938096) (w 0x43c020821100aa 0x1efc02683f10272 0x9f41a084810c26 0x24c18086f70002)) (q (w 0x2440408547031a 0x153c1bb839d0016 0x1fca000c04b0a32 0x13a428884670e3e) (w 0x10a428785170222 0x10618484950ff6 0x144400783bb0fe5 0x16ec25d84b509d2))) (q (q (w 0xec428281110956 0x154c0208395072e 0xb142a3818d02f6 0x12542ab80430612) (w 0x26c2a4854f073a 0xb4c21c83770a96 0x712007c0010a32 0xc42b080610512)) (q (w 0x1ccc195832d021e 0xc041bd8303060e 0xaaa018c2d30016 0x1fdc37b82bb04fa) (w 0x46c08781f10066 0xc34233808304b2 0x143c27484f30062 0x5b41bb80db0ff6)))) (q (q (q (w 0x2042a3818d00a6 0x34401340318016 0x9f4149813906ba 0x12040e283fb042e) (w 0x43c05e807d0ab2 0xc41ca81c90846 0x14640b6800f010a 0x10e429780db06ee)) (q (w 0x152c04d85490a9e 0x532000c0010016 0x7c40fa8475078e 0x125434686f7021e) (w 0x1004087400f8016 0xa3c00584950832 0xc600083430f52 0x19dc0cc83a30aa1))) (q (q (w 0x150c2ad403385a6 0xcc2b783f70b02 0x1ecc04f842f0106 0x14f43e9823700fa) (w 0x30c08782770682 0x9bc20185c3079e 0x171413c829f06da 0x1ea41be837707d6)) (q (w 0xc400580010686 0x10618485568067 0x1042ab802b0ab1 0xcc1bb854d0083) (w 0xc420c808c8067 0x41a187a9051e 0x3c01940318016 0x41a187a906fa))))) (q (q (q (q (w 0x120435a400f8a9e 0x27c18085190a9e 0x50c0f3801100fa 0x1d6433a85b10146) (w 0x23419c875f054a 0xc40078149040e 0xd0c00583770f52 0x83c2a9400f8002)) (q (w 0x462a58557053a 0x3e000800f0ffd 0x15441fe817b0aa5 0xc6007800102ce) (w 0x10e41fe817b0b0d 0x400780310b0a 0x3e0bc800186ea 0xc0418485610aad))) (q (q (w 0xd2420f875d0ab2 0x152429c82d3031a 0x542a7854d0a8e 0xc60058001087a) (w 0xc242ab87330bed 0x14e4169875d0602 0x153c2a682b70a92 0xc6018800b0002)) (q (w 0xddc018800f0ffd 0x4071854e801f 0x3e00780318016 0x153c2a6808f0081) (w 0x400780cb03f2 0x61ba83770062 0x1f72007c1910111 0x5ec1e640318e4a)))) (q (q (q (w 0xb940f8832108e6 0x3b400584950822 0xd240fb40338002 0x1062a7854b042a) (w 0x1562021c00105e9 0xf9c21782ed026e 0x1064003804705e6 0x2c24a80970326)) (q (w 0xdc3d3854d0002 0x11e00085570612 0x12e17682370f65 0x14e42ac804d8f4e) (w 0x11c14e8041008a 0x15342a58001006e 0x153c2ab83090a92 0x10e40bd80368083))) (q (q (w 0xf7a020c0010082 0xc8423983cd0d2a 0x104417281f10602 0x15340058495021a) (w 0x11600080ed08ba 0x11e087816f006d 0x153c2a58043008a 0x402080ed0a92)) (q (w 0x10c01982b8808b 0x10407680450872 0x403740338002 0x10f42fb40338066) (w 0xbdc0d540418016 0x5d43d280010066 0x10e019800101aa 0x1c05d87e100b9)))))) (q (q (q (q (q (w 0xd3c3a982f300e6 0x1254085810d032e 0xe2a003c0010016 0x11609e800102b2) (w 0x1e6c0ac874d0175 0x1c087804500ba 0x156000837e808b 0x8f4039848705e5)) (q (w 0x2413183110c02 0x188402b82a5025e 0x1c00084950292 0x11402a805d0212) (w 0xca003c0430066 0x8941e44045808a 0x1c0238001032e 0x98a023c0330002))) (q (q (w 0x17431080570bc2 0x10c003804700aa 0x102000c0010066 0x112003c00b03e6) (w 0x4003804302e2 0x61ba83770066 0xd32003c215018d 0x4365400b8002)) (q (w 0x10600084968067 0x10e00084e5055d 0xee437e859f08bd 0x85c20a8431081e) (w 0x78409240458862 0x169409180530112 0x3ca023c439038e 0xd5c00d405586d2)))) (q (q (q (w 0x4363406f857e 0x137406440738436 0x179c05f83730172 0x4001828106a6) (w 0x190c2f286c880fb 0xb0415440818002 0x1ca042c00104ba 0x612039c3550502)) (q (w 0x406d80ef01e6 0x23605184f08113 0x1f2047c66f013d 0x109c120407d8486) (w 0x1de16180768123 0x11600086930089 0xf3a049c00105ad 0xe439386390566))) (q (q (w 0xacc00d40958002 0x6e3ee87270682 0x405483610f55 0x1c3c139840a812f) (w 0xfac1b080970592 0x134427f801a812f 0x27600086ba8137 0x12204fc0010e85)) (q (w 0x4111404988a6 0xd4412182208167 0x3a403487d8817b 0x188c04283310eb6) (w 0x36c1ac80b104ba 0x482028c0510502 0x4077406982ee 0xac400e8128810b))))) (q (q (q (q (w 0x2ac36f401d8002 0x154c15a85588163 0x1e3a05fc54d0a4e 0x2410d806302ca) (w 0xff42a88177039a 0x414080030aa6 0xfac36c875a80c7 0x18c037c2bf00de)) (q (w 0xc241a0825a8187 0x1aec0e685570436 0xdc2a983fd0aa2 0x153c2ac81790002) (w 0x6e430240c38186 0x5dc0b585ab00e2 0x15342a78015006e 0xadc03840c582f2))) (q (q (w 0x176c28e86bf0a72 0x140c27c84fb0942 0xdc0bb85ab017e 0x5e42ac854d002a) (w 0x153c2a480c3018a 0x3c407a807a80e3 0xb4c184875d0a72 0x152400a86bb0aae)) (q (w 0x15341fe85510002 0x1c42a7855300c6 0xe3201bc179006e 0x41c840638002) (w 0x1ee00082b080e3 0xe1205fc0010d41 0x431c40c38002 0x32600083ee818b)))) (q (q (q (w 0x1ab2068c00106b5 0x401c40d58002 0x37e00088088073 0x862071c0010859) (w 0x40d440e98002 0x3be00087ca81db 0x4a078c0010275 0x43dc40138002)) (q (w 0x2e600080b881e7 0x7a07ac0010239 0xc05c40018002 0x3a4077401f8502) (w 0x4c03e40b98586 0x76c093401386a6 0x179c29483010a6a 0xbd42a480150cfe))) (q (q (w 0xbd42ab80130a9a 0x1f605e82f48027 0x47c04282870a51 0x156428a807d0a9a) (w 0xbd42ab85490026 0xa04040801e8027 0x1f600980f9003f 0x14d40b1805f09dd)) (q (w 0x14a40ed8549002a 0x1f42a6880d0aae 0x4c07e80f90a72 0x15240c7803705ea) (w 0x1f628a878c80bf 0xde2a78069006d 0xdc02f80db0025 0x154c1fe8551013a)))))))))) (q (q (w 0x4e00a854702f2 0x44c10980ab020d 0x7ec10081a7022a 0x12d425f87a70f22) (w 0x153421c86270996 0x6342a5806f02f6 0x15241a183dd0272 0x4c14e85510aae)) (q (w 0xde3ff83eb037e 0x39421c804b0301 0xb2025c54b0a9e 0x14e44068349042a) (w 0x13340bd8527009a 0x1bc2a6804b0c4e 0x4c2a5854f0a92 0xde2ab87ff006e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040437076837539873),(1,1794187),(2,15100993671),(3,299616248522718419313334919194),(5,1499250),(7,127005942538393),(8,74962256118053579940102176),(9,1581242),(10,1581239),(11,14698545287),(12,1396182408629633049),(13,1585387473478623264),(14,1035938977184825486),(15,1040455223679074460),(16,626464158510085019016205443105),(17,123157584338977),(18,626446022704158281875865084041),(19,34760011924690706729615386),(21,37783396492990288990240800),(22,8457992613195251348008216243159057),(23,11585897383967863488556),(24,4464548965583463841824),(25,1892535),(27,9335169520463492104247),(28,1035928528602734689),(29,1042420474522751468967538647062),(30,8043694750228364476572),(31,126946066059707925521997880),(32,246),(33,7674485095843945398298),(34,40047557459937898337490874703765004320),(35,1040454672111296545),(36,1121498574078943347),(39,15101305032),(40,69823731219505781427822625),(42,1139534411521564817),(44,139104395804859),(45,7711585785862536986769),(46,126456388042891),(48,378344155174731786),(49,123709823844560),(53,12886179873),(56,123709823778976),(57,127008694296733),(58,950359589014364275),(59,132506319593691),(61,13557612686),(62,111834936590322283888205879),(63,131954281717904),(66,15100780697),(68,1013430875323605025),(69,1135039062660849834),(70,14698004507),(71,68009604453651418717520008),(72,37783211994006760236449824),(73,132506251927705),(74,58491062448876438067269715904988717088),(75,9335169526511209029746),(77,1445775885030137888),(78,2040039),(79,2039991),(80,7969808679346279465096),(84,139103657795805),(87,132506252452040),(88,3763581697431596916742),(89,2039922),(92,136905372737696),(95,15436742861),(96,94909015754472937713262642),(97,986399381619105906),(98,132504641192071),(99,299616248522722925113529073690),(100,623989789920938291659305222299),(101,16980123835),(102,13651707627107813056562),(103,596758430023418982762189094944),(104,1139531116342493384),(105,138554573078715),(106,123709354016928),(107,1112523810350194843),(108,1139543210299138205),(110,105563586494497),(111,1884299),(112,105563586428961),(113,121510599196814),(114,85768417058849),(115,83572547919905),(117,4237620758467613838740568924691081802153418784),(118,9335137995265026744435),(119,1121520016233693344),(120,100616522113121),(121,14765744275),(122,1974477),(125,15100747921),(128,1966183),(147,34759975017691210471366678),(149,309521584070535900715809177632),(151,8043627195683057139855),(168,11585046203638290464813),(170,139104932995288),(171,15101288646),(174,12550619278),(177,16644243545),(193,135804854427849),(194,105563317993505),(195,139104395952309),(203,102816485367922),(205,842273745968119942),(206,188030649040966),(207,842266599142613106),(209,819754100241612915),(210,986374640459923590),(216,103916265373864),(221,9334894774494520754291),(222,14698102929),(224,93702598165047054264844328),(227,123158188458017),(231,284745856257174233466464870422),(232,1107986125795041427),(239,14698487950),(246,76171514222288359344644211),(251,74961665822243220898676768),(254,136905775390937),(257,1121528813870047413),(258,9187591041181961060522),(259,15168258235),(261,15503540359),(281,1117025214175879373),(289,14698619084),(295,4132561611054912176172),(311,139104932995276),(327,1851531),(330,5131994359914411224210022936608790),(334,136352328237113),(350,309521584070553929408036954167),(354,105565331071033),(357,1139540460647653546),(364,132506185105441),(366,1499200),(378,1892466),(394,12550856839),(395,12987070831177367224352),(403,1117028512710443123),(408,14698561690),(409,15168282794),(410,8154375214670621786268),(411,96718677800160054364004384),(412,139104396001467),(417,15436898419),(423,16443203765),(435,123709890822301),(437,139103053611165),(451,9335169523761758806131),(455,131956831862838),(474,9335169526511208825020),(478,4464621025926280839200),(513,139104395853993),(526,6899902032168378056819),(530,8744319691473646215200),(532,34760233285619041287200806),(540,123158188392481),(548,11409866898),(550,136905372827849),(555,4612172457769041354784),(566,1085495068377948360),(576,138553499271261),(588,222652312666118),(593,37782916774058281973399612),(602,3383607),(607,3383611),(618,11806208973589243494429),(622,16443465941),(625,3383639),(627,34760196396652087828807702),(633,3514715),(634,138553095626845),(639,3514721),(640,139104395952300),(643,4381495706021261461097490666356870),(646,3449203),(649,136349642924089),(650,138555109056627),(654,3416445),(655,1474705),(658,3039553),(663,123158188490785),(665,14698463374),(666,12215058455),(672,1135030266030686301),(674,11806461178467179749408),(705,1017933375171158172),(733,11437526296992653131814),(736,2629947),(740,132506252411040),(743,136905775481002),(744,2892097),(750,29319845736440270149992480),(752,102814874558598),(755,139103322177696),(756,139103321718937),(763,12953485480),(769,34758831188952601950732314),(771,2015457),(780,37783211921949166198521888),(782,4611978784841578840090),(787,1441218405574565920),(792,16712130787),(799,132506252443864),(805,136904298930380),(817,124807925784691),(823,123709622419609),(825,11409891470),(826,1035930730847387782),(828,616568497394423793644719481041),(829,16980394189),(835,36573843362462369485094944),(844,981870491076845706),(850,15839543483),(859,9187577554574280925337),(864,1139544860908806301),(865,1139544862318362829),(876,132506990485703),(891,136903761952921),(893,11806479192865622130720),(915,1585333595798110240),(916,1884273),(931,126458535739592),(934,103366643785875),(937,12550815898),(940,102816485294234),(943,102816753819818),(945,12617998490),(948,9799065738),(959,103366643761299),(973,12550774938),(976,1135028616763613340),(978,16174710952),(979,1974452),(990,842273747645841542),(991,16980222122),(992,16174915754),(1011,119857237680263),(1013,76472675473257231524511897),(1018,103916399558813),(1022,131956832206944),(1023,1966310),(1030,119857236893723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x85c2a684810579 0x26c37d404b8ab2 0x152c2a4829d0aae 0x5c0d2404d8026) (w 0x39421c82c7037a 0x152c2a78003009a 0x85c0fb40038026 0xc24082d90a96)) (q (w 0x4c2a985490ab2 0x6fc2a8803707fa 0x964271819c8007 0x77c29984f901a2) (w 0x5e18482810036 0x6e18480cf0e4d 0x6600c83a10d0d 0x25c05483870c7d))) (q (q (w 0xde2a8810107d6 0x1e841f386d902ad 0x18fc1a0804f0906 0x1362ac80930cde) (w 0x13429481630031 0x154c25a851d01ea 0xcdc1fe84cb099a 0xc01b8559042e)) (q (w 0xa742a585510a92 0x39a00cc1bf0026 0x1ac049803782f6 0x152c3948553009b) (w 0xe00980030032 0x354119824306e1 0x6616185c900e2 0x152a001c0030aad)))) (q (q (q (w 0x19ec137404f8026 0x95c33c874680bf 0xa0412183db03da 0x542034c34300be) (w 0x13a037c24f097e 0x11e426581d50df6 0x1d1c0608407097e 0x3d4121825309ba)) (q (w 0x1ffc14083db0006 0x13c0c18256809f 0x6341a1805f0ab2 0x1ffc00180f50a92) (w 0x9e41f384a2809f 0x182038c3e507ba 0xc5c1c0828b060e 0x2b427984ff0656))) (q (q (w 0x4e40fd8027098a 0x153410b82d300e2 0xb842a5854f09ea 0x9e0c6834300be) (w 0xf9c2a5848108ad 0x15640138257089a 0xd0c02f8013009e 0xc3ff80f50a92)) (q (w 0x132c28d80ea804f 0x13e26284bf09fe 0xc0437b853509cd 0x7ec09c807080c3) (w 0x12042a682d3009e 0x15642a582170a9e 0x4c07a802700d2 0xc3ff834300be))))) (q (q (q (q (w 0xc0598549031a 0x9e3ff801305b2 0x1132027c7a1015d 0x15640278367084a) (w 0x36c13785490a96 0x18fc1a082c301de 0xd0c03b80f50c96 0x4c00187ff004e)) (q (w 0x2e2001c0030166 0xc24008402781b6 0x6fc008c5570a9e 0x14d414a404f8026) (w 0x155c1b4808502c6 0x1f4292833680bf 0x1534169805f0ab2 0x17e2ab81bf00e6))) (q (q (w 0x7c40680070a71 0xb142a4854b00be 0x13c00980030aae 0x1440794007837e) (w 0x7ec2e0823e803f 0x180a027c1690272 0x13c08884290162 0x38c050404f831a)) (q (w 0x1e43f5802500b6 0xb041b58020804b 0x147c01280a30086 0x84403c805301b6) (w 0x14c0418087009e 0x12c2ab402185a6 0x7c2a681270042 0x14bc2a783090002)))) (q (q (q (w 0x1c1ce8439038e 0x15240df8557058a 0x600980030a96 0x85c15e850d007d) (w 0x7e2ab855900fa 0x153400f83690111 0x6fc2ab82c500e6 0x1524000806b0a96)) (q (w 0x600380130006 0xfac31385d10035 0xb14184812b0ab2 0x153c2a581bf0aae) (w 0xda4280400785b2 0xa34037401b82de 0x186426582e30626 0xcdc10b812b0122))) (q (q (w 0x14a400d85590a2a 0x6342ab83ff0126 0x704082802e8037 0x3424c84af0962) (w 0x29425a84bf0b76 0x73c06384cb014e 0x6c29c821509aa 0x1340c68557073a)) (q (w 0xb142a4854b000e 0x4c00181bf0aae 0xbd400140018002 0x27400140018002) (w 0x3dc02a40018002 0x94423686c28007 0x3604980e0800f 0x3c289401b806e)))))) (q (q (q (q (q (w 0x152c2a783bd03aa 0x42a385530aae 0xe3a007c7ff0026 0x27c007401f8002) (w 0x3e007809d003e 0x71c00481d10a3d 0x151a00fc0230872 0x1ffc0098001008e)) (q (w 0x42a3400f801e 0x1164303800e8043 0xb2007c7ff0042 0xd0427d8539101a) (w 0x25406c854d0422 0xfac00b83b5030e 0x149c3d38057018a 0x5e2ab803902f6))) (q (q (w 0xac30e808d0a99 0xc2409c80170ab2 0xe4078805702d2 0x152c2ab8021001e) (w 0x3b200bc0130a92 0x24c3d040258586 0x2bc30c851300ee 0x145410b80450682)) (q (w 0x153c16180250ab2 0x155c2a58549002e 0xd0c010800f0026 0x5c04f8020802f) (w 0x8401980210016 0x8c01c854e802f 0x2fc33780e68043 0x84161817b0b92)))) (q (q (q (w 0x3c06d85570a96 0x4c00080170a8e 0x5ec00d80468043 0x3c009802105ba) (w 0x6e00080170a8e 0x114c01380df003d 0x151c00d800f0026 0x1e92009c001002e)) (q (w 0x6c02480130406 0x2c0008547001e 0x372000c0010a8e 0x36c2f481850006) (w 0x4e0658000801f 0xa0400e80c30ed1 0x2c000814900ba 0x414082070686))) (q (q (w 0x6e1938040802f 0x200ec1970001 0x89c000401f843a 0x8e11280008043) (w 0x2012c1490001 0x2d40004027816e 0xb610480008057 0x2017c20d0001)) (q (w 0x8ac0004037845a 0x10e1148000807f 0x2022c19f0001 0x1e6c00040478efe) (w 0x12e3af80008093 0x201ec03d0001 0x1784000404d8e9a 0x1463fa8000809f))))) (q (q (q (q (w 0x202ac3350001 0x160c000405b8336 0x1a63b1800080bf 0x2035c7530001) (w 0x1a94000406f8596 0x1de19c800080e7 0x202cc0590001 0x10740004079840a)) (q (w 0x2060dd800080fb 0x2041c12f0001 0xd3c00040878d82 0x17602e80008113) (w 0x2046c0d30001 0x1d640004091862a 0x2563de80008127 0x204bc6750001))) (q (q (w 0x19cc087400182ba 0x24c024c0490137 0x2402b80488143 0x17401280450126) (w 0xd0c04640458036 0x100a024c0b30026 0x1bc087809b0542 0x15e01283eb00b2)) (q (w 0x5e414e80310a95 0x5bc02b855709ea 0x1ada018c0170ffe 0xc2c03c85290112) (w 0x18403885dd0422 0x153427a855905a6 0x173c1f2840904f2 0xc402080b30c62)))) (q (q (q (w 0x5bc02b80250f82 0xc62a780170ffe 0x1ffc018817905b1 0x24401c85568063) (w 0x150416980708073 0x8443fe80770b16 0x16c04a804f005a 0x940188091051e)) (q (w 0xe400b85790686 0x27c018800b0062 0xfc02640318062 0xc0c44039821e) (w 0xe04b86730fce 0x2ec06b8369010d 0x8f201fc047005a 0x1e84014404d80fe))) (q (q (w 0x3fc337808f0c7e 0x6dc3f380190d32 0x74025802d0046 0x5ec0bc87a702ea) (w 0x1ffc0b780570f82 0x1140188025002e 0x3a00dc05d0036 0x340c2400f8026)) (q (w 0x5e4024400d82f6 0x122c031401d8036 0x403480238542 0xc011803e8003) (w 0xa1432583f30002 0xccc039808d0082 0xc400d802507ca 0x600b801d0686))))))) (q (q (q (q (q (w 0x192c2358469000d 0xc400d804102aa 0x24c3d340038002 0x15200ec025000f) (w 0xd8c17884790362 0x7406484090c7e 0xccc039804103fa 0xb0c0ba802507ca)) (q (w 0x5c1a180310036 0x2cc001800102de 0x4c40e540018036 0x8434c810f0232) (w 0xe012802d006e 0x19402587a10a0d 0x1a6405d810f00c6 0xb0c042866f01f6))) (q (q (w 0x14407f80188037 0x2340ba801b02f6 0x16c016815f0006 0x1cc199828f012a) (w 0x5c0058343013e 0x40188005002a 0x2640c24001804a 0x5c404985f68007)) (q (w 0x133c2a24005804a 0xc042a3803b0a96 0x23c07f85350bce 0xcc43df800b8022) (w 0xe4098813302e6 0x8442ab8005006e 0x19c049807500d2 0x1ac012807d00da)))) (q (q (q (w 0x151429280cc8023 0xcc42a3854b0ab2 0x1a410885570316 0x1ac008809300ea) (w 0x382008c005004a 0x28408780530086 0x44002802f0126 0x1b40014015804a)) (q (w 0x4cc0d1817300ce 0x36c00a810b0262 0xbd403580050022 0x3416c40038002) (w 0xd2c30c400582f2 0x15342ac85150a72 0xa006c54b053a 0x14ba001c025000e))) (q (q (w 0x22003c013001e 0x1ea007c02b004e 0x20c01e84490cc6 0x2a008c05f008e) (w 0x4cc004869900ca 0x43c01a80530262 0x2043df80210136 0x4410885570026)) (q (w 0x4105800f009e 0x43a004c0250006 0x5640268171003e 0x22c1d4816900a6) (w 0x44004800b8082 0x4105800f009e 0x15a004c0250006 0x82c02740138102))))) (q (q (w 0x5e400640158002 0x4c00a80110422 0x24001820b001e 0x42004c001004a) (w 0x3c02780070016 0x9400180010416 0xbd400480050012 0x27400080330002)) (w 0x2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h23 h43 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1473 u31 31) u61 61),(R u55 Z2860 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z509 u66 66),(R u117 (R u103 Z1892 103) 117),(R (R Z3200 u61 61) u64 64),(R Z509 u66 66)⟩,⟨(R Z825 u79 79),Z2223,Z3763,(R Z825 u79 79)⟩,⟨(R u88 Z1224 88),(R (R Z2459 u47 47) u64 64),Z4131,(R u88 Z1224 88)⟩⟩,⟨⟨Z172,Z1529,Z2947,Z172⟩,⟨Z616,(R u103 Z1988 103),Z3339,Z616⟩,⟨(R u87 Z960 87),Z2269,Z3876,(R u87 Z960 87)⟩,⟨(R Z1282 u81 81),(R u55 Z2601 55),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z244,(R (R Z1629 u31 31) u64 64),Z3004,Z244⟩,⟨(R Z670 u79 79),(R u103 Z2044 103),Z3591,(R Z670 u79 79)⟩,⟨Z1057,Z2329,Z3952,Z1057⟩,⟨(R (R Z1363 u31 31) u59 59),Z2680,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u103 Z1791 103),(R (R Z3093 u59 59) u64 64),(R u1 Z417 1)⟩,⟨Z791,Z2117,Z3670,Z791⟩,⟨(R u82 Z1121 82),Z2367,Z4048,(R u82 Z1121 82)⟩,⟨Z1423,(R (R (R u117 Z2750 117) u119 119) u125 125),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1495 u95 95) u125 125),(R u88 Z2898 88),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z541,Z1905,Z3222,Z541⟩,⟨(R u82 Z906 82),(R u43 Z2229 43),Z3833,(R u82 Z906 82)⟩,⟨(R u88 Z1234 88),Z2474,Z4139,(R u88 Z1234 88)⟩⟩,⟨⟨(R Z190 u66 66),Z1534,(R Z2960 u125 125),(R Z190 u66 66)⟩,⟨Z628,(R (R u103 Z2005 103) u119 119),Z3452,Z628⟩,⟨(R Z967 u81 81),Z2276,(R (R Z3919 u15 15) u79 79),(R Z967 u81 81)⟩,⟨(R u82 Z1316 82),Z2635,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z288,(R u88 Z1649 88),(R Z3015 u114 114),Z288⟩,⟨Z700,Z2051,Z3613,Z700⟩,⟨(R u117 (R u87 Z1064 87) 117),Z2333,(R (R Z3965 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1381,Z2691,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1827 98),Z3100,(R u65 Z441 65)⟩,⟨Z795,(R u98 Z2151 98),Z3722,Z795⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2371,Z4061,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1429,(R (R Z2776 u50 50) u53 53),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1500,Z2912,(R u65 Z117 65)⟩,⟨Z565,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z565⟩,⟨Z917,Z2242,Z3858,Z917⟩,⟨Z1264,(R Z2485 u128 128),Z4163,Z1264⟩⟩,⟨⟨(R u1 Z212 1),Z1539,Z2966,(R u1 Z212 1)⟩,⟨Z651,(R (R u103 Z2010 103) u119 119),Z3524,Z651⟩,⟨(R u88 (R u82 Z1007 82) 88),(R (R Z2302 u47 47) u61 61),Z3931,(R u88 (R u82 Z1007 82) 88)⟩,⟨(R u82 Z1325 82),(R Z2642 u119 119),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u103 Z333 103),(R u98 Z1735 98),(R u127 Z3049 127),(R u103 Z333 103)⟩,⟨Z719,Z2064,Z3618,Z719⟩,⟨(R u18 Z1083 18),Z2357,(R (R Z3975 u15 15) u79 79),(R u18 Z1083 18)⟩,⟨(R Z1392 u95 95),(R Z2699 u114 114),(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1838 98),(R Z3118 u128 128),(R u65 Z449 65)⟩,⟨Z815,(R u98 Z2160 98),Z3737,Z815⟩,⟨(R u88 (R u87 Z1213 87) 88),Z2380,Z4073,(R u88 (R u87 Z1213 87) 88)⟩,⟨Z1436,(R u117 Z2787 117),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1510,(R (R Z2935 u59 59) u61 61),(R u65 Z128 65)⟩,⟨Z612,(R u98 Z1944 98),Z3325,Z612⟩,⟨(R u87 Z948 87),Z2265,Z3866,(R u87 Z948 87)⟩,⟨Z1271,(R u117 Z2525 117),Z1271,Z1271⟩⟩,⟨⟨(R u65 Z233 65),Z1546,Z2997,(R u65 Z233 65)⟩,⟨(R Z665 u79 79),(R u103 Z2040 103),Z3575,(R Z665 u79 79)⟩,⟨Z1023,Z2315,(R (R Z3940 u15 15) u79 79),Z1023⟩,⟨(R u82 Z1332 82),Z2647,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u88 Z391 88),Z1746,(R u127 Z3062 127),(R u88 Z391 88)⟩,⟨Z723,(R (R Z2111 u97 97) u107 107),Z3639,Z723⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2362,(R (R Z3980 u15 15) u79 79),(R u88 (R u82 Z1113 82) 88)⟩,⟨Z1401,(R u117 Z2745 117),Z1401,Z1401⟩⟩,⟨⟨Z486,Z1852,(R Z3123 u128 128),Z486⟩,⟨Z819,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3758,Z819⟩,⟨(R u88 (R u87 Z1217 87) 88),Z2435,Z4124,(R u88 (R u87 Z1217 87) 88)⟩,⟨Z1447,Z2794,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1478,(R u55 Z2862 55),(R u65 Z24 65)⟩,⟨Z512,(R u103 Z1893 103),(R (R Z3201 u61 61) u64 64),Z512⟩,⟨(R Z828 u79 79),(R u43 Z2224 43),Z3764,(R Z828 u79 79)⟩,⟨(R u88 Z1225 88),(R (R Z2460 u47 47) u64 64),Z4132,(R u88 Z1225 88)⟩⟩,⟨⟨Z175,Z1530,Z2948,Z175⟩,⟨Z618,(R u103 Z1989 103),Z3341,Z618⟩,⟨(R u87 Z961 87),(R Z2270 u107 107),Z3879,(R u87 Z961 87)⟩,⟨(R Z1285 u81 81),(R u55 Z2606 55),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z262,(R (R (R Z1630 u24 24) u31 31) u64 64),Z3007,Z262⟩,⟨Z678,(R u103 Z2045 103),Z3593,Z678⟩,⟨(R u117 Z1058 117),Z2330,Z3958,(R u117 Z1058 117)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2681,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1796 u97 97) u107 107),(R (R Z3094 u59 59) u64 64),(R u65 Z434 65)⟩,⟨Z792,(R u34 Z2128 34),Z3716,Z792⟩,⟨(R u88 (R u87 Z1156 87) 88),Z2368,Z4050,(R u88 (R u87 Z1156 87) 88)⟩,⟨Z1424,(R (R u117 Z2751 117) u125 125),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1496 u95 95) u125 125),(R u88 Z2901 88),(R u1 Z91 1)⟩,⟨Z546,(R u34 Z1906 34),Z3223,Z546⟩,⟨(R u82 Z907 82),(R u43 Z2230 43),Z3835,(R u82 Z907 82)⟩,⟨Z1235,Z2476,Z4140,Z1235⟩⟩,⟨⟨(R Z191 u66 66),Z1535,(R Z2961 u125 125),(R Z191 u66 66)⟩,⟨Z637,(R (R u103 Z2007 103) u119 119),Z3495,Z637⟩,⟨(R u18 Z986 18),(R (R Z2297 u47 47) u61 61),Z3923,(R u18 Z986 18)⟩,⟨(R u82 Z1319 82),Z2636,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1655 u95 95) u128 128),(R Z3016 u114 114),(R Z296 u66 66)⟩,⟨Z701,Z2054,Z3614,Z701⟩,⟨(R u117 (R u87 Z1065 87) 117),Z2339,(R (R Z3966 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1388 u95 95),Z2693,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1828 98),Z3105,(R u65 Z443 65)⟩,⟨Z796,(R u98 Z2152 98),Z3724,Z796⟩,⟨(R u88 (R u87 Z1210 87) 88),Z2374,Z4062,(R u88 (R u87 Z1210 87) 88)⟩,⟨Z1430,(R u117 Z2781 117),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1502,Z2922,(R u65 Z125 65)⟩,⟨Z588,(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),Z588⟩,⟨Z926,Z2243,Z3859,Z926⟩,⟨Z1265,(R Z2486 u128 128),Z4164,Z1265⟩⟩,⟨⟨(R u65 Z227 65),Z1541,Z2992,(R u65 Z227 65)⟩,⟨Z652,Z2011,Z3525,Z652⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2303,Z3936,(R u88 (R u82 Z1008 82) 88)⟩,⟨(R u82 Z1328 82),(R Z2643 u119 119),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),(R u98 Z1736 98),(R u127 Z3051 127),(R u103 (R u87 Z336 87) 103)⟩,⟨Z720,(R u43 Z2076 43),Z3619,Z720⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2358,(R (R Z3977 u15 15) u79 79),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R Z1393 u95 95),(R u117 Z2732 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1839 98),(R Z3119 u128 128),(R u65 Z450 65)⟩,⟨Z816,(R u98 Z2161 98),Z3739,Z816⟩,⟨(R u88 (R u87 Z1214 87) 88),(R u127 Z2411 127),Z4075,(R u88 (R u87 Z1214 87) 88)⟩,⟨Z1437,(R u117 Z2788 117),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1516,(R (R Z2938 u59 59) u61 61),(R u65 Z129 65)⟩,⟨Z613,(R u98 Z1948 98),Z3327,Z613⟩,⟨(R u87 Z950 87),Z2266,Z3873,(R u87 Z950 87)⟩,⟨Z1273,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z237 65),Z1548,Z2998,(R u65 Z237 65)⟩,⟨(R Z666 u79 79),(R u103 Z2041 103),Z3578,(R Z666 u79 79)⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),(R Z2323 u125 125),Z3945,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨(R u82 Z1334 82),Z2664,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z1769 u33 33) u39 39),(R Z3068 u107 107),(R u88 Z395 88)⟩,⟨Z777,(R (R Z2112 u97 97) u107 107),Z3649,Z777⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2363,Z4040,(R u88 (R u82 Z1115 82) 88)⟩,⟨Z1404,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1404,Z1404⟩⟩,⟨⟨Z488,(R (R (R Z1875 u33 33) u39 39) u53 53),Z3177,Z488⟩,⟨Z821,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3759,Z821⟩,⟨(R u88 (R u87 Z1218 87) 88),Z2448,Z4127,(R u88 (R u87 Z1218 87) 88)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2805 u114 114),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1479,(R u55 Z2865 55),(R u65 Z25 65)⟩,⟨(R u43 Z522 43),(R u117 (R u103 Z1894 103) 117),Z3220,(R u43 Z522 43)⟩,⟨(R u18 Z890 18),(R u43 Z2226 43),Z3773,(R u18 Z890 18)⟩,⟨(R u88 Z1226 88),Z2462,Z4135,(R u88 Z1226 88)⟩⟩,⟨⟨Z184,Z1532,Z2953,Z184⟩,⟨Z624,(R u103 Z1999 103),Z3437,Z624⟩,⟨(R u87 Z962 87),(R Z2271 u107 107),Z3881,(R u87 Z962 87)⟩,⟨(R Z1286 u81 81),(R u55 Z2613 55),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z275,(R (R (R Z1631 u24 24) u31 31) u64 64),Z3010,Z275⟩,⟨Z690,(R u103 Z2046 103),Z3595,Z690⟩,⟨(R u117 Z1059 117),Z2331,Z3960,(R u117 Z1059 117)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2682,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1812 34),(R (R Z3096 u59 59) u64 64),(R u65 Z437 65)⟩,⟨Z793,(R u98 Z2145 98),Z3718,Z793⟩,⟨(R u88 (R u87 Z1158 87) 88),Z2369,Z4055,(R u88 (R u87 Z1158 87) 88)⟩,⟨Z1427,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1497 u95 95) u125 125),(R u88 Z2904 88),(R u1 Z102 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z910 82),(R u43 Z2231 43),Z3837,(R u82 Z910 82)⟩,⟨Z1248,(R Z2482 u128 128),Z4157,Z1248⟩⟩,⟨⟨(R u1 Z200 1),Z1536,(R Z2964 u125 125),(R u1 Z200 1)⟩,⟨Z638,(R (R u103 Z2008 103) u119 119),Z3498,Z638⟩,⟨(R u88 (R u82 Z997 82) 88),(R (R Z2299 u47 47) u61 61),Z3925,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u82 Z1322 82),Z2640,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u103 Z330 103),(R u34 Z1719 34),(R Z3017 u114 114),(R u103 Z330 103)⟩,⟨Z710,Z2057,Z3615,Z710⟩,⟨(R u117 Z1069 117),Z2345,(R (R Z3971 u15 15) u79 79),(R u117 Z1069 117)⟩,⟨(R Z1389 u95 95),(R Z2696 u114 114),(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1836 98),Z3111,(R u65 Z446 65)⟩,⟨Z797,(R u98 Z2154 98),Z3733,Z797⟩,⟨(R u88 (R u87 Z1211 87) 88),Z2375,Z4064,(R u88 (R u87 Z1211 87) 88)⟩,⟨Z1432,(R u117 Z2782 117),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1503,(R (R Z2933 u59 59) u61 61),(R u65 Z126 65)⟩,⟨Z590,(R u98 Z1942 98),(R u127 Z3258 127),Z590⟩,⟨Z937,Z2261,Z3860,Z937⟩,⟨Z1267,Z2488,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z231 65),Z1542,Z2994,(R u65 Z231 65)⟩,⟨Z663,Z2031,Z3572,Z663⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2311,Z3938,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u82 Z1329 82),(R Z2645 u119 119),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R u98 Z1739 98),(R u127 Z3055 127),(R u103 (R u87 Z342 87) 103)⟩,⟨Z721,Z2100,Z3620,Z721⟩,⟨(R u82 Z1107 82),Z2359,(R (R Z3978 u15 15) u79 79),(R u82 Z1107 82)⟩,⟨Z1394,(R u117 Z2733 117),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1840 98),(R Z3120 u128 128),(R u65 Z452 65)⟩,⟨Z817,(R u98 Z2163 98),Z3741,Z817⟩,⟨(R u88 (R u87 Z1215 87) 88),(R u127 (R u103 Z2416 103) 127),Z4076,(R u88 (R u87 Z1215 87) 88)⟩,⟨Z1438,(R u117 Z2789 117),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1527,Z2940,(R u65 Z130 65)⟩,⟨Z614,(R u98 Z1950 98),Z3333,Z614⟩,⟨Z951,Z2267,Z3874,Z951⟩,⟨Z1274,Z2594,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z238 65),Z1552,Z3001,(R u65 Z238 65)⟩,⟨(R Z667 u79 79),(R u103 Z2042 103),Z3579,(R Z667 u79 79)⟩,⟨(R u87 Z1051 87),(R Z2326 u125 125),Z3946,(R u87 Z1051 87)⟩,⟨Z1337,Z2678,Z1337,Z1337⟩⟩,⟨⟨(R u88 Z399 88),(R u103 Z1778 103),Z3071,(R u88 Z399 88)⟩,⟨Z789,(R (R Z2114 u97 97) u107 107),Z3651,Z789⟩,⟨(R u82 Z1119 82),Z2364,Z4044,(R u82 Z1119 82)⟩,⟨Z1413,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1413,Z1413⟩⟩,⟨⟨Z497,(R u117 (R u103 Z1881 103) 117),(R (R Z3198 u61 61) u64 64),Z497⟩,⟨Z822,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3760,Z822⟩,⟨(R u88 Z1222 88),(R (R Z2456 u47 47) u64 64),Z4129,(R u88 Z1222 88)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2811 55) 63),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1494 u95 95),Z2897,(R u65 Z28 65)⟩,⟨(R u43 Z532 43),(R u117 Z1898 117),Z3221,(R u43 Z532 43)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u43 Z2228 43),Z3816,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u88 Z1227 88),Z2465,Z4137,(R u88 Z1227 88)⟩⟩,⟨⟨Z185,Z1533,(R Z2959 u125 125),Z185⟩,⟨Z626,(R u103 Z2002 103),Z3439,Z626⟩,⟨Z963,(R Z2273 u107 107),(R (R Z3897 u15 15) u79 79),Z963⟩,⟨Z1288,Z2624,Z1288,Z1288⟩⟩,⟨⟨Z287,(R u88 Z1646 88),(R Z3012 u114 114),Z287⟩,⟨Z695,(R u103 Z2047 103),Z3596,Z695⟩,⟨(R u87 Z1063 87),Z2332,(R (R Z3964 u15 15) u79 79),(R u87 Z1063 87)⟩,⟨Z1370,Z2690,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1826 98),Z3099,(R u65 Z440 65)⟩,⟨Z794,(R u98 Z2148 98),Z3719,Z794⟩,⟨(R u88 (R u87 Z1161 87) 88),Z2370,Z4059,(R u88 (R u87 Z1161 87) 88)⟩,⟨Z1428,Z2753,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1499 u95 95) u125 125),(R (R Z2906 u119 119) u128 128),(R u1 Z103 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u43 Z2233 43),Z3840,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1262,(R Z2484 u128 128),Z4162,Z1262⟩⟩,⟨⟨(R u1 Z211 1),Z1538,Z2965,(R u1 Z211 1)⟩,⟨Z650,(R (R u103 Z2009 103) u119 119),Z3505,Z650⟩,⟨(R u82 Z1000 82),(R (R Z2300 u47 47) u61 61),Z3930,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R Z2641 u119 119),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u87 Z332 87),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3045 127),(R u87 Z332 87)⟩,⟨Z718,Z2063,Z3616,Z718⟩,⟨(R u18 Z1082 18),Z2356,(R (R Z3972 u15 15) u79 79),(R u18 Z1082 18)⟩,⟨(R Z1390 u95 95),(R Z2697 u114 114),(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),Z3112,(R u65 Z447 65)⟩,⟨Z814,(R u98 Z2157 98),Z3735,Z814⟩,⟨(R u88 (R u87 Z1212 87) 88),Z2377,Z4069,(R u88 (R u87 Z1212 87) 88)⟩,⟨Z1433,(R u117 Z2783 117),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1504,(R (R Z2934 u59 59) u61 61),(R u65 Z127 65)⟩,⟨Z592,(R u98 Z1943 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z592⟩,⟨(R (R Z940 u17 17) u23 23),Z2262,Z3861,(R (R Z940 u17 17) u23 23)⟩,⟨Z1268,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z232 65),Z1545,Z2995,(R u65 Z232 65)⟩,⟨Z664,(R u103 Z2039 103),Z3574,Z664⟩,⟨(R u82 Z1011 82),Z2313,Z3939,(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),(R Z2646 u119 119),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z3057 127),(R u103 (R u87 Z345 87) 103)⟩,⟨Z722,Z2109,Z3632,Z722⟩,⟨(R u82 Z1109 82),Z2361,(R (R Z3979 u15 15) u79 79),(R u82 Z1109 82)⟩,⟨Z1400,(R u117 Z2736 117),Z1400,Z1400⟩⟩,⟨⟨Z455,(R u98 Z1841 98),(R Z3122 u128 128),Z455⟩,⟨Z818,(R u43 Z2174 43),Z3756,Z818⟩,⟨(R u88 (R u87 Z1216 87) 88),(R u127 (R u103 Z2422 103) 127),Z4078,(R u88 (R u87 Z1216 87) 88)⟩,⟨Z1440,Z2793,Z1440,Z1440⟩⟩⟩,⟨⟨⟨Z139,Z1528,Z2942,Z139⟩,⟨Z615,(R u103 Z1986 103),Z3337,Z615⟩,⟨Z952,Z2268,Z3875,Z952⟩,⟨Z1280,(R u55 Z2600 55),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3003,(R u65 Z239 65)⟩,⟨(R Z668 u79 79),(R u103 Z2043 103),Z3589,(R Z668 u79 79)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z2328 u125 125),Z3951,(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1341,Z2679,Z1341,Z1341⟩⟩,⟨⟨Z401,(R u103 Z1779 103),(R (R Z3092 u59 59) u64 64),Z401⟩,⟨Z790,(R (R Z2116 u97 97) u107 107),Z3661,Z790⟩,⟨(R u82 Z1120 82),Z2365,Z4046,(R u82 Z1120 82)⟩,⟨Z1421,(R (R u117 Z2749 117) u119 119),Z1421,Z1421⟩⟩,⟨⟨Z498,(R u117 Z1886 117),(R (R Z3199 u61 61) u64 64),Z498⟩,⟨(R Z824 u79 79),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3762,(R Z824 u79 79)⟩,⟨(R u88 Z1223 88),(R (R Z2458 u47 47) u64 64),Z4130,(R u88 Z1223 88)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2859,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
