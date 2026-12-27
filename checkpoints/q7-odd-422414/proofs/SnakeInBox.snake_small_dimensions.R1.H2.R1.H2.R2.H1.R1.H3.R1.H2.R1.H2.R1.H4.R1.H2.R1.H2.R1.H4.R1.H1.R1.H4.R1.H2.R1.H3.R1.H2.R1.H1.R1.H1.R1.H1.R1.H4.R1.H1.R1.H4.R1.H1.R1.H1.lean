import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 155655) (lf 1433647) (lf 132505178595529) (lf 3514795)) (node (lf 5301985295) (lf 133052988022930) (lf 5973401685) (lf 3457359)) (node (lf 5972959255) (lf 4362575901) (lf 1612345298024710182) (lf 105562780467216)) (node (lf 30239724199943) (lf 14027399305) (lf 132506990543024) (lf 136355146301546))) (node (node (lf 10134610055) (lf 96768768688270) (lf 63227757748243) (lf 3522847)) (node (lf 97317584773263) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3490139)) (node (lf 119857237680266) (lf 11806492703664302850080) (lf 136905372803303) (lf 131951865233436)) (node (lf 1035927981128999046) (lf 129206509461643) (lf 16309313747) (lf 1035927981128999046))) (node (node (lf 80396297311661228071944203) (lf 106114751783085) (lf 5973385299) (lf 3211569)) (node (lf 14161191059) (lf 66524816023607) (lf 121510733389981) (lf 3457387)) (node (lf 1812127759) (lf 47834058006599) (lf 1630362445917274154) (lf 1490998)) (node (lf 1400875) (lf 14027432077) (lf 70926621024345) (lf 1400875))) (node (node (lf 95117487743115) (lf 8855301943827497320592) (lf 1761367) (lf 3375425)) (node (lf 188435) (lf 136902151184565) (lf 14765654176) (lf 3375481)) (node (lf 35736342732817) (lf 127008023044231) (lf 132507057627309) (lf 1687630)) (node (lf 4094009387) (lf 114363102478534) (lf 1925339) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 25841409253391) (lf 16174948557) (lf 3391755)) (node (lf 113811198697611) (lf 4094107701) (lf 136903762043093) (lf 3162451)) (node (lf 10330573028833030750216) (lf 106115557138589) (lf 127008828350631) (lf 126453501706256)) (node (lf 10846928735012546469894) (lf 8560262142083443769480) (lf 64329148555347) (lf 1982578))) (node (node (lf 13355901063) (lf 26941189365777) (lf 120410953392339) (lf 3309861)) (node (lf 6493974569610265067656) (lf 101717107957927) (lf 14832853147) (lf 3514795)) (node (lf 51131384569869) (lf 106115288670369) (lf 136904835915945) (lf 105564793733166)) (node (lf 3825606697) (lf 1053962173398212746) (lf 1099011914909499570) (lf 3825606697))) (node (node (lf 13624254603) (lf 106114751783057) (lf 7852466261) (lf 3424567)) (node (lf 12013756563) (lf 66524816023605) (lf 6376087639) (lf 3342701)) (node (lf 1288081172622163982) (lf 56630687948871) (lf 15906726059) (lf 128655746220096)) (node (lf 7181000715) (lf 8707854109071898132620) (lf 13872496542763149099064) (lf 7181000715))) (node (node (lf 918828891648401546) (lf 3691421747) (lf 12617996333166656897046) (lf 3178821)) (node (lf 5838921751) (lf 1116998273120764072) (lf 194620672491619) (lf 3219847)) (node (lf 12953329821) (lf 1035945575462789254) (lf 131957301805228) (lf 136353804124246)) (node (lf 7315365933) (lf 113813011087502) (lf 8658034801) (lf 7315365933)))) (node (node (node (lf 1543626759) (lf 1360112928808026126) (lf 132505178546321) (lf 3522841)) (node (lf 927837190414786698) (lf 12685058227) (lf 16711885013) (lf 3424599)) (node (lf 6107144219) (lf 105565801250972) (lf 127558852591782) (lf 1179664)) (node (lf 127005338443943) (lf 50033081278475) (lf 1666395641519816754) (lf 127005338443943))) (node (node (lf 4899086345) (lf 35737416622097) (lf 133605361377491) (lf 3309863)) (node (lf 7674638256168252850312) (lf 101167352135846) (lf 1810525) (lf 3359079)) (node (lf 6936696433977169445004) (lf 106115489988768) (lf 1117024664621465768) (lf 105565330604086)) (node (lf 12416524455) (lf 7315497035) (lf 136905641320661) (lf 12416524455))) (node (node (lf 11476885643) (lf 132504104607917) (lf 14295916693) (lf 3211577)) (node (lf 1220629) (lf 8120705081) (lf 778327) (lf 3482023)) (node (lf 270365) (lf 12027664488512367419398) (lf 15772246187) (lf 1572928)) (node (lf 129204227498123) (lf 12322848423588720623686) (lf 136905641107641) (lf 129204227498123))) (node (node (lf 1140973575) (lf 7717969971) (lf 119311441748119) (lf 3293509)) (node (lf 5838921751) (lf 3422904347) (lf 16242229475) (lf 3408255)) (node (lf 1417385) (lf 7047028807) (lf 13577380161132188991536) (lf 131956025983066)) (node (lf 15906218155) (lf 62127843434513) (lf 3187075) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 96218744414351) (lf 50033618231379) (lf 3408159)) (node (lf 82208726765350394861289480) (lf 16443187381) (lf 50033349713947) (lf 3359067)) (node (lf 745499) (lf 35738221944865) (lf 62129454243881) (lf 117658213859356)) (node (lf 127005338427527) (lf 129206509478091) (lf 16443662547) (lf 127005338427527))) (node (node (lf 1812062219) (lf 35737416572945) (lf 1089988771796639890) (lf 3440943)) (node (lf 3422740499) (lf 100617260679318) (lf 14832853205) (lf 3506535)) (node (lf 8117414157133615890572) (lf 1745097) (lf 1925227) (lf 126456051843126)) (node (lf 15637815465) (lf 15906480331) (lf 134706416484532) (lf 15637815465))) (node (node (lf 1155085) (lf 132503030800529) (lf 16443482325) (lf 3506491)) (node (lf 98966516703378) (lf 136901614297269) (lf 14832771233) (lf 3473779)) (node (lf 532513) (lf 127008023060679) (lf 1639370194860736556) (lf 128656685744206)) (node (lf 128654404575370) (lf 114912858300615) (lf 136905573990584) (lf 128654404575370))) (node (node (lf 3154239499) (lf 133602945179827) (lf 118761685926038) (lf 3342663)) (node (lf 117657878806662) (lf 172626681348122) (lf 56631493189671) (lf 3539327)) (node (lf 1368103) (lf 15638012103) (lf 132507057856689) (lf 131956831289446)) (node (lf 12684992653) (lf 14027448525) (lf 3350935) (lf 12684992653))))) (node (node (node (node (lf 141838208024582) (lf 26941189349415) (lf 16174948559) (lf 3547567)) (node (lf 113809185431691) (lf 1482805) (lf 5973401673) (lf 3490127)) (node (lf 10330428900450144256008) (lf 4094074909) (lf 128108608643271) (lf 113259361976336)) (node (lf 56628540203047) (lf 15638143177) (lf 132506722107568) (lf 1917034))) (node (node (lf 11208351879) (lf 96768768655502) (lf 63228026183699) (lf 3178789)) (node (lf 114909770817679) (lf 1396146674501828630) (lf 121510733439179) (lf 3539291)) (node (lf 119857170497674) (lf 106115557171377) (lf 132506789404873) (lf 136349911810076)) (node (lf 3288670247) (lf 981897982156300426) (lf 16309313715) (lf 3288670247))) (node (node (lf 9597722763) (lf 132503030849709) (lf 6241820755) (lf 3162419)) (node (lf 10403111059) (lf 3825655849) (lf 14832803997) (lf 3178861)) (node (lf 1288047087359016974) (lf 56630151028807) (lf 1630361895557480490) (lf 113262583201856)) (node (lf 3154485291) (lf 15906611405) (lf 70926621024313) (lf 3154485291))) (node (node (lf 95118293049483) (lf 8855301943827497287824) (lf 48934106488855) (lf 3506497)) (node (lf 188423) (lf 136902151184553) (lf 14497218720) (lf 3424633)) (node (lf 4362346513) (lf 1035945575865450695) (lf 131957302051020) (lf 119861129461846)) (node (lf 3020251149) (lf 936862535504150670) (lf 16242262234) (lf 3020251149)))) (node (node (node (lf 9799024774) (lf 1360113478899417126) (lf 14027432081) (lf 3457297)) (node (lf 113811198697607) (lf 7852204085) (lf 14564384969) (lf 3277139)) (node (lf 1269787) (lf 106115557073053) (lf 127558852821190) (lf 128652524994576)) (node (lf 10847144907794660253702) (lf 1663051) (lf 64329148424243) (lf 2031736))) (node (node (lf 13356032135) (lf 62125695688749) (lf 133605092925651) (lf 3326245)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 14698569931) (lf 3162467)) (node (lf 85835946946058649289785356) (lf 869298094524989600) (lf 136905372803273) (lf 131953073193006)) (node (lf 7046832169) (lf 1679437) (lf 2007157) (lf 7046832169))) (node (node (lf 10403045515) (lf 132504104607919) (lf 14564368595) (lf 3473719)) (node (lf 14161240211) (lf 8120639541) (lf 6376087631) (lf 3285391)) (node (lf 1288081172622131214) (lf 47834057990151) (lf 130307900137643) (lf 131954281152576)) (node (lf 10994736874783114616842) (lf 1695823) (lf 13872528070709319761976) (lf 10994736874783114616842))) (node (node (lf 918828892453707914) (lf 3557187603) (lf 12617996333166656798742) (lf 3195205)) (node (lf 3691175955) (lf 4094058539) (lf 194621209362531) (lf 3416479)) (node (lf 12953329809) (lf 1646665) (lf 1974385) (lf 1753174)) (node (lf 11879686315) (lf 1712209) (lf 8658034753) (lf 11879686315)))) (node (node (node (lf 2617368583) (lf 97318524510375) (lf 16174948497) (lf 3391773)) (node (lf 927837190414786694) (lf 16443154611) (lf 16711885001) (lf 3473751)) (node (lf 221203) (lf 103915929829532) (lf 127008761233574) (lf 100066027552796)) (node (lf 127005875314855) (lf 58829979607051) (lf 1666395641519685682) (lf 127005875314855))) (node (node (lf 92368641532038) (lf 62126769446959) (lf 120410953375891) (lf 3244331)) (node (lf 7674638256168252833928) (lf 101167352135830) (lf 51133398294557) (lf 3408231)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 1080992019110232232) (lf 113261912113206)) (node (lf 15637749927) (lf 7315529805) (lf 136905641320629) (lf 15637749927))) (node (node (lf 13624369291) (lf 132503030833297) (lf 14832836821) (lf 3391803)) (node (lf 1946329107) (lf 8120639529) (lf 778319) (lf 3539313)) (node (lf 2214830097) (lf 12027736546106405347334) (lf 1062978719843958954) (lf 117661569302606)) (node (lf 129204361715851) (lf 12322848423588720623630) (lf 136904835801273) (lf 129204361715851))) (node (node (lf 3154255887) (lf 7717937171) (lf 119311441649815) (lf 3342661)) (node (lf 118209782145171) (lf 172627352502314) (lf 16242262243) (lf 3441023)) (node (lf 1482921) (lf 5973286921) (lf 13577380161132188794928) (lf 136354072559706)) (node (lf 12685025453) (lf 62127843418129) (lf 3195139) (lf 12685025453)))) (node (node (node (lf 79187223900077411688054791) (lf 792729753094504590) (lf 63228026200147) (lf 3440927)) (node (lf 82209907429036952849072140) (lf 16443220149) (lf 12765570287955625001034) (lf 3391835)) (node (lf 120407060603019) (lf 11806208974138999439392) (lf 66527500755017) (lf 119857237147676)) (node (lf 127005875298439) (lf 113813212455051) (lf 16443662515) (lf 127005875298439))) (node (node (lf 2885804043) (lf 62126769446953) (lf 1089990970819895442) (lf 3457327)) (node (lf 5570224147) (lf 1515577) (lf 14832853197) (lf 3539303)) (node (lf 2214813719) (lf 1745101) (lf 58830516477995) (lf 128655075131446)) (node (lf 12416524425) (lf 13758980237) (lf 136355885252788) (lf 12416524425))) (node (node (lf 15944059559947) (lf 132504104607889) (lf 14832803989) (lf 3522875)) (node (lf 116560313360530) (lf 106115288719529) (lf 14564335777) (lf 3539315)) (node (lf 4362346513) (lf 127008023109831) (lf 1639371844329504812) (lf 131955220676686)) (node (lf 128654538793098) (lf 114912858300559) (lf 136904768684216) (lf 128654538793098))) (node (node (lf 5301723147) (lf 133602810945683) (lf 118761685827734) (lf 3342667)) (node (lf 117659959222418) (lf 1548349) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 30239724216359) (lf 13490512009) (lf 132506789224625) (lf 136354877866086)) (node (lf 15906349229) (lf 132505178595533) (lf 3416479) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 26941189349391) (lf 14027448465) (lf 3383707)) (node (lf 113809185431687) (lf 3825639475) (lf 8120901719) (lf 3539279)) (node (lf 10330573015638220111880) (lf 4094009373) (lf 128108608643239) (lf 117657408552976)) (node (lf 56628003266567) (lf 14564270217) (lf 1085497268139327664) (lf 133057014022256))) (node (node (lf 13355835527) (lf 96218677297294) (lf 12470512451469814947858) (lf 3195173)) (node (lf 114910844559503) (lf 1396146674501730326) (lf 14832853203) (lf 3244381)) (node (lf 1286173) (lf 106115557171361) (lf 132506789404841) (lf 1277980)) (node (lf 3825541159) (lf 1053955576194228362) (lf 16309182643) (lf 3825541159))) (node (node (lf 10403029131) (lf 106114751783081) (lf 7852433491) (lf 3309875)) (node (lf 12013723795) (lf 8120639543) (lf 14832738461) (lf 3244397)) (node (lf 10551960966120767406094) (lf 43435608825863) (lf 15906726115) (lf 119859653066816)) (node (lf 3154468875) (lf 14832738445) (lf 66527500640313) (lf 3154468875))) (node (node (lf 774704907479523466) (lf 8855301943827363070096) (lf 47834326425623) (lf 3522881)) (node (lf 450583) (lf 864792845495992488) (lf 1859683) (lf 3449251)) (node (lf 106113677893777) (lf 963883583378350214) (lf 131957302050988) (lf 126458199326806)) (node (lf 7315234859) (lf 114363102478478) (lf 1056863) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 1360113478899417102) (lf 16174948553) (lf 3375385)) (node (lf 783705509597364358) (lf 7852236853) (lf 16711885015) (lf 3342675)) (node (lf 237595) (lf 105565801316524) (lf 127558852821158) (lf 131951059927056)) (node (lf 10847144912192706764806) (lf 50033081294923) (lf 63228563054643) (lf 10847144912192706764806))) (node (node (lf 1140924423) (lf 26941189333009) (lf 118211795902611) (lf 3162407)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 14698504347) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 106115490054320) (lf 136905372803241) (lf 136351119769646)) (node (lf 7046897705) (lf 5436448843) (lf 66528306159701) (lf 7046897705))) (node (node (lf 11476787339) (lf 132503030849681) (lf 14832804051) (lf 3506487)) (node (lf 14161436819) (lf 4362543145) (lf 778331) (lf 3375473)) (node (lf 1288081172219478030) (lf 56630151012359) (lf 15772442827) (lf 133053792796736)) (node (lf 96218878664843) (lf 44535523139655) (lf 136905641238745) (lf 96218878664843))) (node (node (lf 1171471) (lf 7717953587) (lf 12617996332616565440534) (lf 3227973)) (node (lf 5838659603) (lf 4094058523) (lf 133606435250403) (lf 3359103)) (node (lf 105563922071696) (lf 5436416071) (lf 70926084186161) (lf 126458467762266)) (node (lf 12684992683) (lf 44535523155985) (lf 8657969217) (lf 12684992683)))) (node (node (node (lf 4764852231) (lf 97318524510351) (lf 8855378520966094717072) (lf 3522845)) (node (lf 44531361898505) (lf 12685090997) (lf 1117012018962530504) (lf 3490135)) (node (lf 6107127827) (lf 1581121) (lf 1908841) (lf 105563585773596)) (node (lf 100617059360903) (lf 12175328513094859710474) (lf 1666395090623021106) (lf 100617059360903))) (node (node (lf 109962438189190) (lf 62125695688721) (lf 133605092909203) (lf 3309867)) (node (lf 5570207763) (lf 828762948696850582) (lf 51133398229021) (lf 3424615)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 1117020816129196200) (lf 117659958689846)) (node (lf 12416589993) (lf 14027432139) (lf 136905641074869) (lf 12416589993))) (node (node (lf 13624500363) (lf 106114751733905) (lf 16443449557) (lf 3440955)) (node (lf 3557007381) (lf 94300641436780481776877608) (lf 14832836817) (lf 3391859)) (node (lf 4362346525) (lf 118211393167559) (lf 1941613) (lf 119860592590926)) (node (lf 95669055742090) (lf 12322848423588720590862) (lf 136905574121688) (lf 95669055742090))) (node (node (lf 5301739535) (lf 11289920813158069854226) (lf 118211661586583) (lf 3211591)) (node (lf 118209782145159) (lf 172627352502298) (lf 1892455) (lf 3473791)) (node (lf 1482925) (lf 14027399367) (lf 13577380161131920359472) (lf 1785946)) (node (lf 11879686285) (lf 62127843385361) (lf 3293443) (lf 11879686285)))) (node (node (node (lf 9597689991) (lf 96768768688294) (lf 63228026216531) (lf 3473695)) (node (lf 82209907429036952849072136) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3440987)) (node (lf 85772310036618) (lf 11806492703664571351072) (lf 66527500754985) (lf 126454307012636)) (node (lf 819750800968704134) (lf 129207314800843) (lf 134706483716275) (lf 819750800968704134))) (node (node (lf 5033287691) (lf 62126769446929) (lf 1089990970954113170) (lf 3506479)) (node (lf 5570256915) (lf 3825655861) (lf 14832853149) (lf 3342697)) (node (lf 2214813711) (lf 14228750536) (lf 1630362445917470794) (lf 131953610063926)) (node (lf 15637881001) (lf 14832771277) (lf 2039929) (lf 15637881001))) (node (node (lf 24740957921293) (lf 7084346957107568115856) (lf 16443416725) (lf 3309885)) (node (lf 116560313417877) (lf 136902151184567) (lf 14765719760) (lf 3342709)) (node (lf 2214830097) (lf 118211393151111) (lf 132507057873101) (lf 133054732320846)) (node (lf 1417261) (lf 114912858267791) (lf 1990891) (lf 1417261))) (node (node (lf 3154239495) (lf 133602945163411) (lf 118211594469526) (lf 3408207)) (node (lf 117659959222406) (lf 4362575925) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 56628003282983) (lf 14564335817) (lf 132506990739664) (lf 1884262)) (node (lf 15906218125) (lf 114912858316945) (lf 3449251) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 26941189316623) (lf 132505178595473) (lf 3424519)) (node (lf 113811198713999) (lf 4094074931) (lf 14564384981) (lf 3342673)) (node (lf 10330573028833030750228) (lf 11658630518499183001628) (lf 128108608413863) (lf 119856431841296)) (node (lf 56628540137479) (lf 15638012041) (lf 1990771) (lf 1966192))) (node (node (lf 11208417415) (lf 1450033) (lf 12470512453668838203410) (lf 3227941)) (node (lf 97317584773261) (lf 1396146124410372118) (lf 14832853195) (lf 3318163)) (node (lf 33537050976269) (lf 106115557105825) (lf 136904835915977) (lf 100067235512366)) (node (lf 2751782921) (lf 1053962173263995018) (lf 133605898215603) (lf 2751782921))) (node (node (lf 11476770955) (lf 132503030849705) (lf 5704933397) (lf 3408183)) (node (lf 14161207443) (lf 4362543157) (lf 995415378645057692) (lf 3309933)) (node (lf 1288081172622163990) (lf 56630687899719) (lf 15906726091) (lf 126456722931776)) (node (lf 7181033515) (lf 15906480269) (lf 13872528070710125199416) (lf 7181033515))) (node (node (lf 918820095555379338) (lf 1466419) (lf 12617996333166656897094) (lf 3547567)) (node (lf 712727) (lf 1116994424628740264) (lf 63229100089443) (lf 3187075)) (node (lf 10805813393) (lf 1035941177416278150) (lf 130307833036972) (lf 131955757547606)) (node (lf 4094042157) (lf 114363102445710) (lf 25636634718) (lf 4094042157)))) (node (node (node (lf 2617319431) (lf 1360113478899384334) (lf 14027399313) (lf 3424537)) (node (lf 927820697673220230) (lf 12416622771) (lf 136903762043081) (lf 3408215)) (node (lf 6107144219) (lf 105565801316508) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 100617059377319) (lf 58829979639883) (lf 1666395641519816786) (lf 100617059377319))) (node (node (lf 2751602697) (lf 62125695688745) (lf 133604958691475) (lf 3211559)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 990912328639266970) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 106115490054304) (lf 132506789159081) (lf 1425454)) (node (lf 11879653543) (lf 6241755211) (lf 1675405039931916340) (lf 11879653543))) (node (node (lf 13624270987) (lf 106114751766673) (lf 16443416787) (lf 3522871)) (node (lf 7748434236364146507923) (lf 66524816023593) (lf 6376054863) (lf 3457393)) (node (lf 1318945) (lf 56630687883271) (lf 15772442795) (lf 136352327729216)) (node (lf 129204361732267) (lf 43435743043599) (lf 136905641238713) (lf 129204361732267))) (node (node (lf 1140973579) (lf 3691405331) (lf 119311441748167) (lf 3260741)) (node (lf 3691175943) (lf 4093992987) (lf 15705358563) (lf 3383707)) (node (lf 160532187676712) (lf 5973286983) (lf 13577380161132188991568) (lf 128657491050586)) (node (lf 11611234445) (lf 44535523123217) (lf 3162371) (lf 11611234445)))) (node (node (node (lf 2617434119) (lf 97318524477583) (lf 1728595) (lf 3359007)) (node (lf 44531361882121) (lf 12416622741) (lf 1794139) (lf 3539287)) (node (lf 221195) (lf 35738222010417) (lf 66528037642343) (lf 113260167282716)) (node (lf 127005875364007) (lf 120410416455883) (lf 16443662563) (lf 127005875364007))) (node (node (lf 1138699) (lf 62126769446957) (lf 981902380739747986) (lf 3408175)) (node (lf 1812127763) (lf 101167352037526) (lf 1567303803253391388) (lf 3457383)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1117024664621220008) (lf 119858981978166)) (node (lf 11879653513) (lf 14832738507) (lf 136355885498548) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 132504104607913) (lf 14564368533) (lf 3473723)) (node (lf 5704491029) (lf 106115288719541) (lf 14832836769) (lf 3424627)) (node (lf 270353) (lf 127007486189767) (lf 62129722712141) (lf 126457662455886)) (node (lf 128654538801323) (lf 12322848423038629232654) (lf 136905574121656) (lf 128654538801323))) (node (node (lf 43433863553039) (lf 100617462112403) (lf 118761685926086) (lf 3293511)) (node (lf 100065692762246) (lf 172627352436762) (lf 57731273252903) (lf 3506559)) (node (lf 12081004712) (lf 14564270279) (lf 132507057856721) (lf 128658296356966)) (node (lf 15906250925) (lf 12396576851988690042896) (lf 3326211) (lf 15906250925)))) (node (node (node (lf 13355786375) (lf 792729753094504590) (lf 50033618214931) (lf 3490079)) (node (lf 88520417992841) (lf 1499191) (lf 12765570287955624935450) (lf 3473755)) (node (lf 119857237680274) (lf 11806492703664571285536) (lf 13282196222757367775272) (lf 128653330300956)) (node (lf 1035923583082487942) (lf 120410416439435) (lf 134706483585203) (lf 1035923583082487942))) (node (node (lf 2885902347) (lf 91882494582086001678942224) (lf 1744981) (lf 3522863)) (node (lf 12013707411) (lf 4362543159) (lf 121510733455517) (lf 3391851)) (node (lf 2214780943) (lf 1630279) (lf 1630362445917470762) (lf 136351656640566)) (node (lf 15637749897) (lf 15906513101) (lf 70926621122649) (lf 15637749897))) (node (node (lf 42333143965709) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3350935)) (node (lf 1237015) (lf 136901614297257) (lf 14765719712) (lf 3252619)) (node (lf 4362346525) (lf 127007486173319) (lf 132507057873069) (lf 136353267253326)) (node (lf 3288703019) (lf 113813078204559) (lf 1990875) (lf 3288703019))) (node (node (lf 5301723143) (lf 100067639189650) (lf 1777753) (lf 3440975)) (node (lf 5972877333) (lf 4362575917) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 56628540153895) (lf 15638077641) (lf 132506990739632) (lf 131957099724906)) (node (lf 8707709976289488486540) (lf 14027448521) (lf 3482023) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ca23c6c43108ed 0x1c023c7c235047a 0x1bf63c786fd0466 0xf923c7c37d0679) (w 0x13ea3c8c3e906ea 0x1cc1064793867e 0x1e5e37786b08f2b 0x198430bc6ef0c2d)) (q (w 0x1e6e37286388f33 0x1bbc330479d8d6a 0x1e8608c81468f3f 0x19921fec3fd07c9) (w 0x1b9430d46658c06 0x180433147a38d6a 0x1b8a331c61f0642 0x13b428546e38dca))) (q (q (w 0x1e9e08c876c8f4b 0x181630286ed0bcd 0x1b823d4c6ef0dd9 0x17fc35b47ab8f2e) (w 0x1b823d7c5010f5b 0x14da3d4c5e70f52 0x841f347b18366 0x1ed61da878e8f67)) (q (w 0x1bbc36647b787ce 0x1ee619b83a68ddf 0x524310c6030c41 0x179c37c81190f77) (w 0x189c36f86c48f7b 0x82a2acc16f0ab2 0x8cc19046c58306 0x1f0637b85e68f7f)))) (q (q (q (w 0x18723e1c61f0c02 0x1c823e2c63b0da2 0x37c15947c78602 0x1f2e08c81488f93) (w 0x8323dbc7b707d1 0x17142ba47cd838e 0x1c141ad87088b8b 0x1f4620283e68f9f)) (q (w 0x9d431186e70c85 0xb04150464382de 0xde428385348fa7 0x16ee14c85ba8fab) (w 0x1f5e2c183bf0afd 0x1f661ba837d08f5 0x522358c6ef0d61 0xa3c13f46ef8f8a))) (q (q (w 0x1f76290857e8fb7 0x19b23dac44b0f69 0x19b619a86a50dbe 0x138a352c1970a19) (w 0x1b4434047df8806 0x1f8612b83328d03 0x1a0a3f1c40d09c5 0x1f9631e86838d52)) (q (w 0x2a2fec5fd0c91 0x180432c47e78236 0x1fae37586528fd3 0x1fa435047ed8c32) (w 0xccc0f983128fd3 0x17e433947ef865e 0xcf23f8c62b066a 0xd6c1f047f387fe))))) (q (q (q (q (w 0x1fce25d87f28feb 0xcc2379c6f30bcd 0x65c10e47f783ee 0x1fee2ff863a8ff3) (w 0x47e0908009023d 0x1daa090c3f90679 0x13443a947fd89a2 0x180432647ff89a6)) (q (w 0x200e30f82a51003 0x186c348c6e50d21 0x186a403c46b100b 0x180c36948098bfa) (w 0x2004153480b8aea 0x1bd2406c2710c3e 0x203e2f3863b0da2 0x83c408c6030c7d))) (q (q (w 0x2056348867e9027 0xcc240bc1cd0441 0x65c15c48198482 0x2076300861e9037) (w 0x5da40fc1b90bad 0x208e39788218482 0x187c10786010c79 0x208c122872e8c03)) (q (w 0x5bc2fc862a9047 0x18ae12288208bf3 0xcb2410c43308f1 0x1fac32348258496) (w 0x1a6a413c2a705ea 0x20ae34788298dd6 0x20240a1482d893a 0x1df42908786905f)))) (q (q (q (w 0x20ce1ad83e69063 0x20d63b084030f0d 0x20de397824b0f0d 0x20e62f485ed0e9d) (w 0xf5441dc6810c39 0x20fe3d68692907b 0xcc2324c79b0c91 0x18740a5479b84a2)) (q (w 0x23231dc63b0bfe 0x21061f383e1009e 0x13841f083b70679 0x211614882b09087) (w 0x210a423c8070295 0x47c02b484987f2 0x19fa425c3b70976 0x2114315484d8dca))) (q (q (w 0x13343b14845832e 0x65c288484f89a2 0x214e0cb822490a3 0x1bb242ac3010e49) (w 0x1bb62f3831f0f3e 0x90c2c081f10439 0x145c27f48578806 0x198e331814a90b3)) (q (w 0x11e242dc63b041d 0xdfc29a485d885a 0xa0242fc5810afe 0x88a430c2930b36) (w 0x1c72431c18f048a 0x1aa437b4865821a 0x52a30fc61f0def 0xe0c2c148678f86)))))) (q (q (q (q (q (w 0x17fc367486986fa 0x15a61df85688d9f 0xb9a435c35f07cd 0x1b5a436c17102ea) (w 0xed41d346d78dca 0x21c61f3886f87d2 0x160c2bf83bf0acd 0x1db243ac1bd10e7)) (q (w 0x191a43bc7370306 0xa5418948798dd6 0x21f637085ca90f7 0x17ba413c271104d) (w 0xc311887f8dce 0x1bac36a488182de 0x220e0e382108dab 0x17be2f885ef0005))) (q (q (w 0xf9a2f8c37506d1 0x17c41f248858052 0x7ac0ec45f187d2 0x22263758636910f) (w 0xc4c196488b8ca6 0x5c40b9888d84ae 0x1cb60e3872c911f 0x196a448c4010679)) (q (w 0x17fc32546038c06 0x196e1ce83e88bff 0xa8a43ec51710f9 0x9c416280e5105e) (w 0x1b0636886c0905f 0x224e0f681f30441 0x1ada44ac1af0441 0x9c417a45ff8bfe)))) (q (q (q (w 0x225e0e385408d6f 0x191c44cc6eb0d7d 0x227619485829137 0xbda44fc44f0871) (w 0x17ee2fd82fb0ca6 0x15f2450c60305e5 0x222435f48a38a46 0x19a437386888d7f)) (q (w 0x1fce25c87f28d13 0x1372444c4df09c6 0x8c438648a58806 0x804119872b8e56) (w 0x1cae37e872a914f 0xaca454c5e10e89 0xb143a748ab84ce 0xd54243833c915b))) (q (q (w 0xd9a457c47d08f2 0x22c623e847906ee 0x22ce245835508f5 0x113426e83d908f5) (w 0x22cc457833d0896 0x22d637286b4915f 0x22de0cf81b10565 0xcf245cc35b07d1)) (q (w 0x12ec19e48bb86aa 0x22fe229833c917b 0x992460c35507c1 0x1ed423d48c382ea) (w 0x16040dc85348f6b 0x115419e48c58afa 0x121c245833c918f 0x232e1ae847c9193))))) (q (q (q (q (w 0x233615286490415 0xcf2467c4030b01 0x21e434d48d18926 0xba60b882e890f3) (w 0xcf2469c8c908f5 0xa642dc48d5889a 0x22f246bc5d50bb6 0x5c413048d98972)) (q (w 0x20c0b6426184c6 0x17fc15242638016 0x6f429945ff89fe 0x13fa46dc5d50bb2) (w 0x1ac62f285750d62 0x150246ec1b90bb5 0xffc09048df8d82 0x15a40fd87f68243))) (q (q (w 0x238620183e08fef 0xae231fc80b0c7d 0xa54198480b916e 0x192415248b78666) (w 0xc43f86688c93 0xc40168669866a 0x41c08480d701a6 0x9bc44040d782ba)) (q (w 0x103419e426984d2 0x138c1de84de90ff 0xcdc19d849511c7 0x1fc63f8816e91cb) (w 0x239e19981f3065d 0x23a6270837d09bd 0xf82475c37706c9 0x6f42ec48ed873a)))) (q (q (q (w 0x1cc37f48ef8baa 0x39c0a347278e4e 0x142427848f189a2 0x23ce37586188a13) (w 0x23d60b5840b09c1 0x42247bc8290de1 0xa8a169c02f05a6 0x1074138849d10f2)) (q (w 0xe341c8866890f3 0xdfc1ba851091f3 0x23f63f682f691f7 0x11e247fc10d11e2) (w 0x20240a54901891a 0x59c20a49038546 0xcec19c84dd09be 0x241e1e18566920b))) (q (q (w 0x6ec00f837b0069 0x6ee2908582803f 0x1e841bdc8f30d35 0x19a234dc119093e) (w 0x160a479c41f0832 0xc842e582270a2a 0x1244468490985a2 0x21fe204887e91a3)) (q (w 0xe3c485c10f093d 0x15f40fb8906921b 0x4340a3490f8b06 0x2bc00e80349223) (w 0xd6c23e49138166 0x225644a8224922b 0x245e1f380231081 0x2466029804b07c9))))))) (q (q (q (q (q (q (w 0x187e2f3861f0291 0xe542fb865f0cf5 0x200434a43958006 0xa8a400c2a30cf7) (w 0x20140a548099012 0x201c0a3491b88d2 0x64c292850c900f 0x247e3e18146923b)) (q (w 0xaca490c1af033d 0x1bdc34a492381f2 0x1e8237bc46b0bce 0x1bc42f349258f86) (w 0x19ce33983348de3 0x1a52493c5770ba9 0x3c437b46958d52 0xbe430186f88def))) (q (q (w 0x199c32749298bce 0x179c15186f90c9f 0x11dc01484789257 0xf9401283e0925b) (w 0x24c615d8332925f 0x24ba37ac6f50bcd 0x193c15349338806 0x24b41b38476926b)) (q (w 0xf844978368926f 0xac01482b69273 0x24f616f85da9277 0x137249fc48d11b5) (w 0x9c0cf4941891a 0x51a4a1c2b10566 0xefc26e494581e2 0x145c27d49478786)))) (q (q (q (w 0x252e16d82b09293 0x14a44a6c1930a19 0x14340158364929f 0xd7c28949518a16) (w 0x142c3d8851292a7 0x194c37586f08f63 0x17524aac2f70ca7 0x46417c49578a42)) (q (w 0x256e1cc893892b3 0x127a4aec1b30a65 0x19c419a495f8232 0x258624689368ce3) (w 0x1a82344c6890669 0x1e7c34c46a18d52 0x1aa624389368d33 0x1ad2329c65305e9))) (q (q (w 0xbec19646b5909a 0x89c1f585748f3f 0x179c47b849c909b 0x138422984e291ef) (w 0x25961a483d092c7 0x15f24b3c35b08ed 0x5e427e49698a42 0x25b603a886692d7)) (q (w 0x5224b7c0750291 0x176241ec075107a 0xc54395497185ba 0x1e8626687a08e57) (w 0x2412422c3231089 0x131442549058986 0x20f6269883c9097 0x1e82424c3371091))))) (q (q (q (q (w 0x17d4001497382ae 0x17de2fb80028beb 0x6a001c5f30005 0x1824020401b8c0e) (w 0x17ce311816e8083 0x5ba303c62502dd 0x18a40b746098c4e 0x188e335833482df)) (q (w 0x179a19ac66f0669 0x1bac30945e78df2 0x10637580408c27 0x6a307c6e50c1d) (w 0x1b44305401b8dca 0x184633386108c17 0x1aaa30ac6670c29 0x1b9c31646258dce))) (q (q (w 0xe37480028c4f 0x188a303c6e90c0d 0x1b7c30446238dd2 0xcd636583348c13) (w 0x17d2314c6a70ced 0x1a9c33845f58d4e 0x17de32f85f68c5b 0x251232fc1b30fa9)) (q (w 0x133434d466789a2 0xf161e2884a8cd7 0x1bda337c15111fd 0x132443c467189a2) (w 0x1a6e41f84fa8cef 0x1372353c29d02ed 0xcfc1f046ab876e 0x1b461c789648d97)))) (q (q (q (w 0x160a36fc8290cf9 0x159c0fb81710a6a 0xc72373c8c50dcb 0xf0c2c046e98602) (w 0x146c28e87f08dd7 0x1c063880a8a37 0x1be630286608def 0x199a3eac3971271)) (q (w 0x20ec0a4483f821e 0x128243cc3d71097 0x13c1d348ff9056 0x25961f383e1128b) (w 0x15f42c181f70acd 0x25de2d8895692eb 0x259a4bcc30b0661 0x1be4190497b8856))) (q (q (w 0x25f606384368df3 0x102c4bfc16709c1 0x17dc3464981898a 0x26160bc85109307) (w 0x1d41f8884b07a5 0x243a4c3c1571097 0xaec3cf49898a42 0x262e0d782b08f3f)) (q (w 0x11f24c6c43508f9 0x12444bb498f86c2 0x264e17d83309323 0x19fa4cac1531079) (w 0x23e24cbc58f0dae 0x20ac23449998846 0x107424280e7093a 0x267615d832e9337)))))) (q (q (q (q (q (w 0xf9a498c2271261 0x267e027800506d2 0x20140a249a1874e 0x269606f847a9347) (w 0x1f224d3c0230015 0x16ac2c747c984ce 0x246a4d5c4e51353 0x26b624280e702ae)) (q (w 0x1a4a30fc0750c3d 0x139c233853d0d82 0x26be20e838f0692 0x247a4d8c429126d) (w 0x13824d9c0e702a2 0x7cc12f49b587d6 0x26ca4dbc333065e 0x15ec19949b3821a))) (q (q (w 0x26ee07388669373 0x17624dec52112a1 0x176a4dfc2bb0b56 0x33437b49c185ba) (w 0x270e19f847c8def 0x1b22344c6890849 0x31c21d49c58bf2 0xcc24e3c47b08ee)) (q (w 0x13cc28549c984b6 0x16041bf857e9397 0x11ac00883d6939b 0xee41d249cf8696) (w 0x274e184817693a3 0x263a4eac25b0665 0x17e435e498f81ea 0x144c1bc850c8d7b)))) (q (q (q (w 0x27661b0847a93af 0x13824edc6610641 0xe0c4ba49dd90fe 0x27861a4846693bf) (w 0x137a275c62509d5 0x271a4f1c9dd090e 0x271a4f2c33906ea 0x25d21acc33906b2)) (q (w 0x12724f3c3370a46 0x20ec1e949e9821e 0x130425f833c93d7 0xaec2d585d6897f) (w 0x182431981ca8983 0x18ce16e832c8c13 0x1434285802b0339 0xadc147828093db))) (q (q (w 0x14ac19e49ef8572 0x123c244833c93e3 0x27d6293850a93e7 0x25424ecc0f513b1) (w 0x235a4fbc50b06ee 0x14844ab89f988b2 0x114c1de878e93f7 0xce429588d68f1f)) (q (w 0x27fe2ae857c93fb 0x235a500c1b502ed 0x1762501c33906fe 0xa6c2dc4a0585b2) (w 0x2826294893c940f 0x2502505c1190939 0x16e2506c3b5076e 0x2662507c53302e6))))) (q (q (q (q (w 0xa447549998836 0x278620e89e09423 0x16024ffc87f13fd 0x16cc5024a1387d6) (w 0x28561be89e6940b 0x3da50bc0e5028d 0xe2c3654a19800a 0x286e09d849c8d97)) (q (w 0x142a50ec55d0679 0x281c1974a1f86b6 0xf841bb89389443 0x28962da85d89447) (w 0x8fe11f86070c81 0x19061ae87b308f5 0x67a3d9c44f0679 0x271a513c52d0a42))) (q (q (w 0x2452514c33906aa 0x188c33a4a2b81e6 0x8dc11d85f88c47 0x28b6078814a8ceb) (w 0xcba517c2850c85 0xedc45f4a3185ba 0x28ce28a8510917f 0xf9251ac37907c1)) (q (w 0x3cc23c4a378742 0xe641fe4a39886a 0x28ee1dc857c87fb 0x224251ec39907c1) (w 0xaac2d4489187f6 0x100429589748557 0x10044604a3f867a 0x256e19b895a9483)))) (q (q (q (w 0xf9a521c1b50b05 0x25161ad87f5128a 0x2592522c0f10f41 0xee43724a4786aa) (w 0x9fe148827e8dcb 0x1604524c1fb0661 0x28ec4ba4a4b84a2 0x1b9637288c49477)) (q (w 0x17744b2837912e9 0x293620083370bbe 0x46424f837b0299 0x29461db88d4949f) (w 0x12ba3d4c7a90b95 0xfa2529c47d07be 0x66c4a94a5586be 0x66c1af851092a7))) (q (q (w 0x11ec063896694af 0xe0c3d84a5986b6 0xd5c4fa4a5b8a16 0x29760d7819c93eb) (w 0x297e29482df0bad 0x119a530c41d08d1 0x145c2ba4a63883a 0x39c20e891a94cb)) (q (w 0x21f6302887c9237 0x299e24d882b08d9 0xf823f4c7e905ed 0x37c4334a69894e) (w 0x29b62c389fc94d7 0xac2537c37712c9 0x116419e4a7184ce 0x29d6072890294e7)))))))) (q (q (q (q (q (q (q (w 0x29de19e83c30af9 0x234253cc5210a15 0xb8c2ed4a7b87f2 0xcbc22c8a0694fb) (w 0x10c0324a7f8bb2 0x2a0622a85b880cb 0xa6c2eb4a838bae 0x9c063800a950b)) (q (w 0x2a261ae847a950f 0x1eda39fc2d10e7d 0x232c1ae847b0896 0x44c08b85f69517) (w 0x1314261833c951b 0x156a548c4dd151f 0xb1c18e4a938766 0x85c52e42c785fa))) (q (q (w 0x9341104a5d8046 0x2a5e1218220952b 0x10da54cc08907d1 0x6841124a9b8896) (w 0x10744164a9d912a 0xf41ca482d94c6 0x22f622988bc953f 0x2a8611188870449)) (q (w 0x211a551c1d90439 0x27fc468484781ce 0x15242c04aa58922 0x25f6225897c954f) (w 0x2782554c8e90929 0x119a47fc41d11fe 0x1382415c4a11056 0x93c4bc4aab880a)))) (q (q (q (w 0x2ab6184832e92f3 0x13fa557c30b13a5 0x244a3d5c5cb0f56 0x2ce05981bf070e) (w 0x1a20dfc1b30341 0xe1e099813503f2 0x2ac608784cd0291 0xf92559c1790449)) (q (w 0x5e41074ab5811a 0x2ae64ef86e4956f 0xfa43c7804b095d 0x175255dc39f07c2) (w 0x283c46d49f993f2 0x204455b4a0f91ae 0x11dc543847a956f 0x2afe2f084f2957b))) (q (q (w 0x9c41514ac18a26 0x5c4121885e9587 0x2b1e2bd8220958b 0x2a31fc63f041d) (w 0x1ed41f34ac9818a 0x7860f088808f6b 0xada565c3a5095d 0x7c42bf4acd832e)) (q (w 0x144c0d9819c959f 0x222c17b419d8a16 0xc040b0831e9117 0x232c225847a82c3) (w 0xd842894ad186ba 0x1afe35f854095a7 0xaca56ac35b0a25 0x67c0b981b10502))))) (q (q (q (q (w 0x5f44404ad793de 0xd54507417d830a 0x17742788552830b 0x188e311835095b3) (w 0xa8256dc8110415 0x1ed448a42a184e2 0x1eda3dac35b1172 0x11ea56ec44b08de)) (q (w 0x13a256fc38306f2 0xc941724ae18306 0x2b8e2ec88ef052a 0x164e15189bf0b25) (w 0x26fe56b802313dd 0x144a572c04d03b5 0x291a573c023004a 0x29c2523c3370fb2))) (q (q (w 0x180c10582f302f2 0x13cc2894a719022 0x2bae290850c95d3 0x2bb627184c30241) (w 0x1382577c54d074d 0x21a450e4af1917e 0x2bce53d84e0943b 0xda257ac3b7074d)) (q (w 0x7fc0bb4af786f2 0x2bee1bb836895f3 0x2bf602d805d1101 0x1c0a57fc52b0af9) (w 0x1ffa580c08100e6 0xd241ea4b03891a 0x2c1e1f88574960b 0x219a407c80f0421)))) (q (q (q (w 0x3c42344b098102 0x2c3608687169617 0x240a587c10d0e41 0x17b43c34b1181e2) (w 0x228645085e69627 0x76258ac0810e85 0x269a58bc21d03da 0x269e110821d0096)) (q (w 0x144a58cc9d706c9 0x13b42864b1b89da 0x6d40d8821c963b 0x10de2268436963f) (w 0x2c8611281cf1541 0x14d2591c55f10bd 0x21fc2c14b2595be 0x2ca614782b8964f))) (q (q (w 0xf42595c1b10341 0xb44404b2d871e 0xb841718176965f 0x2cce1dc88c89663) (w 0x2cd626f88e3098d 0x131a59bc4e70e71 0xe344794b3988a6 0xce426343918722)) (q (w 0x2cf64748b3b866e 0x3da59fc2e30665 0xcf25a0c479125a 0x88a205c40b081e) (w 0x25725a1c021004e 0x175c2ec8b458706 0xce44ae85da968f 0x2d265a385b908aa)))))) (q (q (q (q (q (w 0x2c7c111804d03b1 0x2d2e0da81b102e2 0x279a2b8c5170ae1 0x13725a6c33910fe) (w 0xe3c24f4b4f90fe 0x2240458ac896a3 0x2d4e11182b1056e 0x2d5626f84591669)) (q (w 0x13ea5abc44f0241 0x1c1b346b58d6a 0x14da5acc43b138e 0x2d6e2e981bd0706) (w 0x1e925aec1c70a7d 0x6fa3d2c38306ee 0x2d7e00380c70566 0x1fc6018802f0fe1))) (q (q (w 0x2d86202808707c9 0xc3e18781750621 0x24e41b483b712c9 0x2d8e16e82b08623) (w 0x1ebe27387af0de9 0x2af2533c41d14cd 0x14da55ec0050056 0x7ec42f4b6586fe)) (q (w 0x2da6252847696cf 0x9145b5c2db0665 0x167c066828096db 0x2b1c299459f8526) (w 0xcec20a4ac786fe 0xe3c3c14b6f8672 0x2dce14982b096e3 0x11e45bac59f0565)))) (q (q (q (w 0x24da5bbc2dd12e2 0x5da5bcc47706f2 0x8725bdc58103f6 0x3141404b7d809a) (w 0x217a5bfc2b70562 0x7b40fd821d032e 0x2df41114b8182e2 0x100c2098b0096fb)) (q (w 0x175c22a8a1c9707 0x88a50ec5db10e6 0xf9a5c2c1b90366 0x1e425c3caf7158e) (w 0x21ca5c4c337074e 0x54450b4b8b8a5a 0x2e361288176942f 0x4825c7c10d0e25))) (q (q (w 0x2e4e2708b91890e 0x1cd25cac8c909c5 0x122c45e473581ce 0x25f6238897c972f) (w 0x2bfa4afc4cd12bd 0x134458544018802 0x29862648a609617 0x24325ccc1cf152d)) (q (w 0x132c368490d8996 0x25be269896e8da3 0x1f2a4f2c37d13c9 0x132c4f047cb899a) (w 0x28b62688a2c93c3 0x266a424c33b1091 0x5c4591499b8992 0x2e2e0b88b8a9647))))) (q (q (q (q (w 0x1f524e7c4cf139d 0x134c42547d5866e 0x26b626889ac9097 0x20aa47fc4cb11fd) (w 0x133448d482b8992 0x211e26888469237 0x24a484c5eb1211 0x3f2048c091000a)) (q (w 0x298a049c0fb000e 0x123c51440fb8992 0x28a62668a4e81fb 0x20b24c3c4d3130d) (w 0x1324533482d8992 0x26be26789ae949f 0x27ba531c895170d 0x1c08e4a67832a))) (q (q (w 0x2a14197411d800a 0x139c27e4b8785c2 0xac28381be9737 0x2df40f881d8973b) (w 0xb5c1964b9f843a 0x2e8e57b83e09743 0x2d3a5d2c8d112e1 0x159a476c8ed1676)) (q (w 0xd2427f4ba7866e 0x1b40bc82229753 0x2eb62a4857e9757 0xaca5d7c5510441) (w 0x1c0cf4bb18522 0xa445d9cb7f0502 0x1d841a4877c976b 0x2ee620b85a8976f)))) (q (q (q (w 0x2b9a5ddc36708f5 0x63c42f4bbd8b46 0x8415b4bbf832e 0x8742a48b9e9783) (w 0x2e9e5d385349787 0xda25e2c197168d 0x2f1415b4b899712 0x269e02889a6978f)) (q (w 0x14da5e4c54f09e5 0x1e2a4ebc50d13ae 0x13725e5c77d0a2e 0xce419d844d082a) (w 0x2f3e3178188979b 0x14fa28fc6bd0a3d 0x175a275c5f309d6 0xd1c47946bd8a42))) (q (q (w 0x22c4424347869e 0x2f4613b82b0869f 0x2f4e2eb82930565 0x5da5eac24502ed) (w 0x6d41208bd785ae 0x2c6658c851297b3 0x150a5edc38f0941 0xf1c4ba4bdd871e)) (q (w 0x8404743c78afa 0x8725efc22316fa 0xbec4124be1839e 0x5141c789ea97c7) (w 0x27ae04380ac828b 0x2f961f084a71149 0x3e25f3c1b316fd 0x19c0ff4be98052))))))) (q (q (q (q (q (q (w 0x275a2b1c56317d7 0x113c2dc4bed832e 0xb8c122832c97df 0x14cc1bf8a3497e3) (w 0x2fce26d8a22946b 0x29525fac5170b8d 0xac1f34a558116 0x2fe6240867297ef)) (q (w 0x3e25fdc48d01f1 0x12145304bfd88e6 0x2f060118bc097ff 0x2f3a600c5610b01) (w 0x2e9c4394bcf8c0e 0x300e07982b2974f 0xf92602c1970561 0x160a603c04d00aa))) (q (q (w 0x95c4674c098806 0x303654189c09817 0x14a42eb8a810bb5 0xb7c0bb4a8185c6) (w 0x161c2f14c0f85b2 0x1ef603a87bc9823 0x304e3ab81830e65 0x1f2c60ac10d0e35)) (q (w 0x30663008c178292 0x1afe0e386bf0f99 0x1f3260dc52113d9 0x46460a4c1d9022) (w 0x307e1c7866a982b 0x30860bc81c10439 0x2faa46ac8d51259 0x60c2ff41db83b6)))) (q (q (q (w 0x2fae0e3873a8bff 0x4e409a804500d1 0x8c0ec8220808b 0x134c1ea4069800a) (w 0x68209cc075026b 0x39439a43d580d2 0x8343e287ca8e6b 0x309616287809847)) (q (w 0x1f9610687e507a5 0x309e0e380730e15 0x308a5dacbb51285 0x2b6c2f34c2980e6) (w 0x307660e85e695b7 0x1e32615c4070b05 0x21e23c6c37506fa 0x3c4152487989a6))) (q (q (w 0x30be0868a16985b 0xc72618c233063d 0x5ba619c2bf02b2 0x3da61ac1a50516) (w 0x30de004800505b2 0x30e611880730cc5 0x2be6026804315f1 0x229e45386fd0e95)) (q (w 0x1f3439d81830eed 0xb0437c4c3b841e 0x30f612483308df3 0xba261fc0c508f1) (w 0x1fa424f42e982ea 0x183630b860c8fd3 0x464620c0730291 0x30a60e38c289887))))) (q (q (q (q (w 0x2dfa3e9c64f0fa5 0x4c0c64c458b0e 0x275a623c20b041a 0x311a5c2c50d170a) (w 0x21aa623c5f30c4e 0xbec1954085810a 0x312e04482209893 0x88a626c08b1541)) (q (w 0xe7c5434c4f832a 0x20c1cf83e498a3 0x315608b85ee98a7 0x1c62499c39d1265) (w 0x7c44394c57821a 0x104c2c04c598fba 0x146e28d84fc98b7 0x1a6618e869912bd))) (q (q (w 0xe763ff839d109d 0x102a62ec40509c5 0x317e27184df0986 0x22943ea84b9147d) (w 0x8f45834a3f8806 0x318e4c8887e98c3 0x6ea632c3f90fa9 0x5e410d4c678806)) (q (w 0x31a60b4832e8437 0x31ae17b87ed0299 0x31b62d982e10bb1 0x213a637c0ef0bdd) (w 0xa3c4124c718bbe 0x8c0df4c738522 0x31d609084dc837f 0x2c9a222c4450b5d)))) (q (q (q (w 0x124426f45af8a56 0x9c43294c7793ba 0x2fd62f48bf498f3 0x21a463dc3c30679) (w 0x2cc2c24c7d8b02 0x30ae12d8c2a8167 0x17cc62ac11318a9 0x31be0758c6e98ff)) (q (w 0x96c4b18c7d09c1 0x320e4c088d09903 0xcba642c4bb11a1 0x71c4504c8785c2) (w 0x3226436887a9143 0x138a645c8d10fc5 0x13140908c8d91a2 0x13144684c8f8986))) (q (q (w 0x1652648c4e109c6 0x13a4222c591088a 0x17cc2fc86250dba 0x228e47d88a28c4b) (w 0x23ee03e80790be9 0x25fa649c41309c1 0x5ac5554c958826 0x31f62298c7c9557)) (q (w 0x83264bc08118d5 0x15844f84c998f8a 0xbca4f8c5810b06 0x37c3d04c9b838e) (w 0x2df45a18ac8993b 0x2b260cb8acd0562 0x327e5a382931691 0x8723e4c7c905e9)))))) (q (q (q (q (q (w 0x2df45514ca1977e 0x25360de894c9547 0x156a651c17909fd 0xec42ad49c5938a) (w 0x148c2088582994b 0xa4414a82b08823 0x25fe25e897e8a47 0x3242653c0810f95)) (q (w 0xcf2654c40502ce 0xe3c44b452f8a5e 0x32ae0c78b7e912f 0x3242656c8d109bd) (w 0x1f32657c4c310fe 0x15fa445c1c71116 0x92c4a14a1d943a 0x842658c2dd0a42))) (q (q (w 0x88a3e2c14b0f8a 0x88c3974cb38116 0x1b40bc8207196b 0x20243334207844e) (w 0x7cc3ee466781e2 0x22c1124cb783f6 0x32ee03986fa9973 0x1cfa65ec5290a21)) (q (w 0xafc456473f857e 0x32fe040814a915b 0x8cc3764cc181ce 0x20164028a609987) (w 0x5da1cac3af0729 0x274212cc25304b2 0x1b0a2a5c0550a96 0x2adc15b45ef8bde)))) (q (q (q (w 0x1b0e43385e701be 0x27463aa81110e2d 0x176a55bc19316fd 0x3c439b4cc58a42) (w 0x1c0914cc78ec6 0x8c46144123800a 0x1cb639687809993 0x1be62f582330df1)) (q (w 0x2a3c0c5ed1985 0x1272661c4ef0336 0x2ea24ccc49f1332 0x10742ca4ccb8306) (w 0x16cc2eb459584e2 0x25660e38958999b 0x2982667c1fb0afd 0x5da50dc41d1436))) (q (q (w 0x60c5cd41eb83d6 0x334e040875899a3 0x212a66ac10d0291 0x1c2a66bc38f021e) (w 0x71c3bf4c439886 0x5cc0ba825e99b3 0x1d6c11a870284bf 0x3376086896e99b7)) (q (w 0x8d466fc10d0df5 0x310c3b74ce1961e 0x93c12a8bd68edf 0x247a621c331065e) (w 0x4643b94ce3961a 0x339e580886699cb 0x1c12674cb0d11e1 0x2045584c419882))))) (q (q (q (q (w 0x1f82675c7250ec2 0x148c5bf47e185b6 0x5241bd8b5099db 0x338e5848ce299df) (w 0x2c32678c45508f1 0x33ce0a581470102 0x259c0798abb0015 0x2aee4c7891506b6)) (q (w 0xcb267ac7cb0ee9 0x1dd267bc251199e 0x7ec4674cf98232 0x1fd41dc858099f7) (w 0x274c1974cfd928a 0x33fe52d847a93a7 0x25e2680c10b026d 0x16843d8416582ca))) (q (q (w 0x24541ad8a470b43 0x18405649798bba 0x1cc08c870680c3 0x2d1a056c14b028e) (w 0x3d40054a478b36 0x22e2682c0f31a07 0x46c2574d078106 0xb745e98c0c9a13)) (q (w 0x33fe1ad8cfe9a17 0x1fd2686c1c70f05 0x2d944b3835918a2 0xd6c50f8a5b0f62) (w 0x2fdc56b435993ae 0x2ada52dc9ef137e 0x2fde16d8ab782e6 0x1d52628c35b08f5)))) (q (q (q (w 0x51c0408d0f8232 0x6bc1964d118296 0x1eda689c2b11286 0x1f0c60b4d1586b6) (w 0x95c29288728f87 0x245c56a4d1782e2 0x2aee2188aba9a33 0x346e014847311d5)) (q (w 0x270268ec59b0bad 0xa6c3194d1f8a42 0x2d245bf4d2184be 0x348e14889429693) (w 0x3352692c02b033d 0x2ecc4a14d2780e6 0x11c02881309767 0x34a613c81768263))) (q (q (w 0x34ae48887a10e35 0x50406f88ab05f1 0x50660b8d2b038e 0x1432455c0730d85) (w 0x832696c1930372 0x5c444646ef8dde 0x34be1d0800a911b 0x34b2698c39f0015)) (q (w 0x64c199894b0b46 0x169415c494b936e 0x94466783309a67 0x2bc1c08034999f) (w 0xc2c3cd40358152 0x2be10088a68153 0x2cb21c0c4cf1609 0x17b4630479b8996))))))))) (q (q (q (q (q (q (q (q (w 0x2c1616c8bd2914f 0x1efa540c1731501 0x14b465847bf8bda 0x15c62f48570965b) (w 0x2f325d8c2951761 0x13445884bcd8896 0x16be19c85ae89a3 0x30e2267c4cf1981)) (q (w 0x54c66b4b1182b6 0x2c262698b0897a7 0x187a606c2dd1819 0x132450d461f89a6) (w 0x286e2658b508993 0x2d7a1bec37d1405 0x132c4cc4a03819a 0x132e26587bc9333))) (q (q (w 0x2daa3dec1f102ed 0xb6c5f3425584aa 0x26ea5a8cb2502e6 0x2d7e38889bb80e6) (w 0x23c408689bb0df5 0x31024ddc5e70c42 0x1c643e0881d021a 0x2f9e242870e96d7)) (q (w 0x26ea61cc0e71221 0x2dac0b58169029e 0x26ee0b58169029e 0x1c2a5b5caa51a3d) (w 0x31060e38cd9046a 0xbec30c87eb05ee 0x32c655b89b698c3 0x330627189630929)))) (q (q (q (w 0x1c9266bc8e5082a 0x13c2574d358222 0x34e625c887e9a6f 0x1c1a69dcbcb0f51) (w 0x55c37d4d3d82ae 0x35060a98ab09a7f 0x1c443ba872500e6 0x351616d81769a87)) (q (w 0x1c826a3c1510e49 0x55c5af4d4982a2 0x24425afc76b0e22 0xc246a5c7251a8e) (w 0x7cc3b5817701ce 0x30e26a6c7c1103a 0x5943b587251a8e 0x353445b83331a8a))) (q (q (w 0x9543e0881d1886 0x24424ddc9bb16be 0x9445eb4b5f82a2 0x34fa621c32f0662) (w 0x6e46064d3f82a2 0x2cb42eb4c0d82e6 0x353616e82910536 0x29be2718a6f1981)) (q (w 0xe026a7c0730e21 0x23945374d5187e2 0x354e337872494df 0x268a6aac1690625) (w 0x12143b549a3821e 0x23c26abc7871a76 0x356e3b58d59821a 0x2c3c4784d5d8e4a))))) (q (q (q (q (w 0x20746ae47678ece 0x5a40a78d5d8f82 0x3586564872e9abf 0x2d3a5d3cba710bd) (w 0xce443488e1094e 0x100c2c186e70cbe 0x2edc03a88469ac7 0x35963b587110ec2)) (q (w 0xb5c1974d67890a 0x9041228177108a 0x1c440ab8d5c9ad3 0x2abc4dd872f0492) (w 0x1cbc1228bd9065e 0x1e1a5eccd5f1376 0x26cc3914d5d9a76 0x35141858d570ed2))) (q (q (w 0xccc15d8331116e 0x8724d9cd5f17b2 0x26cc5f681971792 0x1cbc5ec833305b6) (w 0x5da5eccd5f1376 0x1f84397824b116e 0xcc45c0872e9a8b 0x357c5ec8d4504a2)) (q (w 0x30e438e4bd99376 0xfd43164c398eca 0x206618588189aaf 0x65c1988b7d162d) (w 0x357c4d98b179ad2 0x2f644dd872f0bba 0x223c5b38ba69367 0x1f0a5b3c24b104a)))) (q (q (q (w 0x884524806d029e 0xb6c0bb885f03e2 0x357e1258b6705ae 0x21cc5d381b31545) (w 0x35b60b480a89ad7 0x177c1258d6b1abe 0x26cc2ee89bb0e5e 0x2ef415c4d5f97b2)) (q (w 0x92c0cb82231686 0x2ef442b808e977b 0x7640f683310146 0x8745be82230b02) (w 0x1cbc1258197173e 0x26cc2ee89bb1abe 0xc2c6b549b397b2 0x1cbc125882516ce))) (q (q (w 0x22ac38849bb8bba 0xac2455c14f02d6 0x22ac397496b92d6 0xcf25ecc2270652) (w 0x137c26184bd13ca 0x1c426afc8e309c6 0x29ac1594d6f846a 0x5ac6b787869ae3)) (q (w 0x43c0a248ab9156 0x269619f89a4828b 0x22ae19988ab0e5d 0x35be5bf81af1765) (w 0xcbc6b781731a45 0x188a455c8ab17b2 0x155c1fa80130b5a 0x219c2c8894909fa)))))) (q (q (q (q (q (w 0x139c2b88b070aea 0x1e0c3be8bcb0e22 0x1b3423080df0f12 0x53c37988b50c0a) (w 0xfd637886d50f0e 0x1e0c3be8bcb1735 0x27bc0bc85ad8f12 0x99c13b878707ea)) (q (w 0x18ac12482271366 0xd421fac6f3116a 0x2a3427e83710cf2 0x139c3d7896d00e2) (w 0x1e143bf87790e1a 0x247c43386f3116a 0x37c0bc85ad06a3 0x53c1fa82b30562))) (q (q (w 0x22d4455824908c2 0xd421fac9b30de6 0x139c3c143519a92 0xd4428b84fd0f12) (w 0x1df4159817901be 0xcbc14883090a46 0x18ac37988b507ea 0x26cc455824908c2)) (q (w 0x270c27f43518f16 0xa040bc82af019a 0x25ac1fac29116fe 0x2f2c27386f3116a) (w 0x1e243c387830efa 0xd461a889b3065a 0x2d7a2d6c1691abd 0x1c9423d862381be)))) (q (q (q (w 0x139c4a485ad067e 0x18844d987890f06 0x11fc37988b50bce 0x1e1c1a882bb1aba) (w 0x31a21a8c78b0efa 0x37c6a545ad8612 0x5e419782b702d2 0x2044538820b05f6)) (q (w 0x5ac38846798c42 0x89c11a83330ef3 0x179c68686790f0b 0x1dd406f89728cf3) (w 0x9e42ef87110566 0x1f22455c62b0492 0x180c3108b5f021a 0x5a439247c98bce))) (q (q (w 0xcb417d87c912d7 0x179c31088ab0666 0x19e61a886790e5e 0x1e1a3e4c1c714e1) (w 0xfac27146798cf2 0x145c43e857508fe 0xaec3be86050d9a 0x22ae33c8329044e)) (q (w 0x355a155c2ab08f1 0x205c00543f387e6 0x1cbc3b080df1516 0x350c03680751a56) (w 0x5ac0b48cf50e22 0x10ac1554817829e 0x238c26f830b098e 0x16ac2ef88170662))))) (q (q (q (q (w 0x1b8423f85c71472 0x179c302887d0c42 0x13bc4d9851702ee 0xb6c16b82bb06a2) (w 0x1e1c3be88ab0cf2 0x8541f242ab8f16 0x97c6b7435195b2 0x19e60b883128b8f)) (q (w 0xfd44a1881782e6 0x22d40b585c7065a 0x72a2e3c77d0de6 0x99c32982f9060a) (w 0x3842fa82b30c6a 0x2d7c037807101be 0x179c301862119ea 0x1c943ba8111029e))) (q (q (w 0x171c10085e10ef2 0x188c15941cb8a72 0x22d40e5832f07ea 0x1c942f386f30c42) (w 0x1e1c5e585dd0efa 0x8820e5c2ab1366 0x1cc1fac72f039e 0x1c44086814900da)) (q (w 0x171e0a7832902d6 0x154c3ba838b1215 0x89c19881ed0bc2 0xfac3fb84b10aea) (w 0x20a42e384e309be 0x1bc4366847f0c42 0x5dc3028d3b0bce 0x13c43c38bcb0e4a)))) (q (q (q (w 0xb6c16b82bb0556 0x10ac49b41cb8396 0x2cf43c684e28b8f 0x17740e546238916) (w 0x5cc65541cb8556 0xc2c120832c8c6b 0xc245ea8d6e8ef3 0x5a419783330616)) (q (w 0x138c42683308f1b 0x5dc23f830b02d2 0xaec16b82db0b96 0x181436686e10f1a) (w 0x17740e587871796 0xd620e5c78b0556 0x287c56a8cff0366 0x1eec67086c28557))) (q (q (w 0xaac0b58b010bce 0x11ea1acc14f09e6 0xf8403684db14d6 0xd6c155854d1172) (w 0x2c043e146c3829e 0x17840b586c30f1b 0x53c0e589b306b2 0x43430f43598e5e)) (q (w 0xaac39287610e22 0xf0403346c389e6 0x7fc45c83e115f2 0x153c2a6854502ee) (w 0x17843c6835b0556 0xca4192816b0d86 0x1cbc1ac82d705b6 0x19e0a781cb1366))))))) (q (q (q (q (q (q (w 0x2b320ffc7ed05e9 0x874036832914d6 0x2fb4279854f10a6 0x2fdc0a78067032e) (w 0x16844b340678396 0x3d442084db07fe 0x1e342ef835b12f2 0x1cbc0a7816b0bbe)) (q (w 0xd664d981cb00ce 0x2b242d1824513ad 0xae22d0c1970562 0x2fb45be85a31a0a) (w 0x65c2d082db0652 0x72c4d9806706b2 0x1f24669820e80cf 0x13cc15585e71022))) (q (q (w 0x341c68243598e5e 0x2043b0478d9a5e 0x179c408820f0f77 0x2ec460183590f1a) (w 0xc4c0bc819b0522 0x7cc658872f19da 0xcbc19982fb044e 0xd6603381cb1366)) (q (w 0x2552361cd3f0d85 0x5dc086824f1326 0x72c36187251a1a 0xd6416d82d700ce) (w 0x234a361c72f1366 0xd6c2888849055a 0x54404087c28f1b 0x14dc3c687250ec2)))) (q (q (q (w 0x1cbc36185e1167a 0x72c4d9835905b6 0x212459c435980ce 0x1b0e1ad8aab18ba) (w 0x34343b0810d192d 0x177c06f86c30e4a 0xc4c13c825f0566 0xcbc19982fb03e6)) (q (w 0x25e2361c72f0bba 0xd6c55d8511055a 0xae42d189d68f87 0x305a3e4cce701be) (w 0x89c670833118c2 0x1f240bc8c18909b 0x1f265808d3f109a 0x33ac19885fb0c31))) (q (q (w 0x1dd4086824f1a8e 0x1f243928d0d02ee 0x188c29b87c30bbe 0x1cbc36182d705b6) (w 0x72c4d983590bba 0x7b443d435980ce 0x35a41998331043a 0x72c0338359032e)) (q (w 0x30721acc16900cf 0x1e1c3c18711046a 0x26cc27982ab1602 0x1e322fdc1cb0e5e) (w 0xaac2a683e116ca 0x55c265454d86b6 0x15343b087110eea 0x2fdc65885fb0bc2))))) (q (q (q (q (w 0x15364d981cb06b2 0x2fdc2fdcbd713a5 0x15340b281cb06b2 0x55c611454d80ce) (w 0x188e68687110eea 0x14dc5b283371289 0x14de2ee8abb0f86 0x2c0438882350c45)) (q (w 0x252c16d85370bbe 0x1cbc0e585dd1366 0xcc41138c288a6f 0x1c343b8830b02ae) (w 0x177c29b877f02ee 0x1cbc4a582d705b6 0x274a29bc1cb0bba 0x9540b28bd702ca))) (q (q (w 0x19c1ac854d0a6e 0xb6c1228ac882cb 0x8740b48d6886b3 0x2fb403384f30a9e) (w 0x5940e5819706b2 0xca45be8d0480cf 0x168c2d082b9162e 0xd645f6806709da)) (q (w 0x72c4d98165032e 0x59655e82b880cf 0x5ac3928d270e21 0x1cbc3e0881d02d2) (w 0xb5c55641cb829e 0x1c44615876089db 0x37c039808116a2 0x4345af8d470292)))) (q (q (q (w 0x19c3e0881d0e4a 0x17ea29bc9b30e5e 0x14dc03380a90fc2 0x20cc58041cb8396) (w 0x2c9a29bc06d1706 0x3354392454d8852 0x14dc2d0c7c1103a 0x3462311c14f02d6)) (q (w 0x26ca361c35b0806 0x1cbc03381cb0c46 0x34fc2d0462382d2 0x7f443d45a18a6e) (w 0x104c19989130b02 0x7f64e4825b0822 0x72c3118bf70b42 0x138a208c0671366))) (q (q (w 0x16865c185371902 0x10442fdc0a90bf5 0x19c0e5862317ee 0x12ec5a6833c8397) (w 0x188e2f084118972 0x22320e5c1cb0e5d 0x22723bfc17305b6 0x2c9460b81411706)) (q (w 0x180c3b780ad01be 0x26cc3e085e7103a 0x19c3bf816b029e 0x72c39785dd0bbe) (w 0x20746a1414182d2 0x7ec43d476f8f82 0x96c20983330b02 0x177c397876f1392)))))) (q (q (q (q (q (w 0x17ec0e580670282 0x50603381410fc2 0x190c31780010319 0x79c14381a30c0e) (w 0x1f344ac82f70422 0x1dd43c18001838e 0x18743f587fb182a 0x14dc0c6cc170c32)) (q (w 0x13d42c3829f02d6 0x190e2ee814f0e5e 0x18743f587fb0001 0x5a432140018c32) (w 0x14dc69f818c8c87 0x13d42c3829f03fa 0x190c39785dd1a2e 0x464000418d8bbe))) (q (q (w 0x190c2fd818c8003 0x17740a08d170bbe 0x50603389b30396 0x358c5a8854d1161) (w 0x2e7c2b08195055a 0x217c2f18d6b16ce 0x35c20c6c24b0efe 0x88463982d700da)) (q (w 0x634591854902ee 0x504125877f10be 0x6360a789b300ce 0x6320e5c2db0c69) (w 0x29246a2418d82d2 0x8040e5885f031a 0x63603381410496 0xcf42158cf10b51)))) (q (q (q (w 0xaa459285830fb2 0x2b142b08b9f055a 0x26ec2778d6b05b6 0x8044d9818d0bba) (w 0x63603381410496 0x2f2456a8ae7011d 0x7f621a8a2a8397 0x72c5de800b011e)) (q (w 0x7b42c083310146 0x2b2416b81770f7a 0x8741118b7d06b2 0x504125818d032e) (w 0x250a033c9b300ce 0x70417940a39316 0x268c5ff414185f6 0x72e0bc8aa0831b))) (q (q (w 0x2df21acc9110e39 0x9f46014537831e 0x17ee07988208a9b 0x2b641f281f70ad1) (w 0x74c1d080890442 0xae406689ee8ad3 0x190e4928754819b 0x1d0a3b7c083146d)) (q (w 0x1e363a4874517b6 0x2eea3e1c6df0f35 0x1f2621d83390896 0x1d1c3a687af0e91) (w 0x1f263e488b08e9b 0x1f2a29bc2470a6d 0xee446247d980da 0x20864b283e1066e))))) (q (q (q (q (w 0xe8a37bc6f715ad 0x101c3b743db87b6 0x20ce2038c528edf 0x17844f780211541) (w 0x213600380050bbe 0x2342187c30f0ac5 0x134c3aa4563872e 0x5a4270488d899a)) (q (w 0x26fc1f148ab897a 0x1c46483f9072e 0x3d41ae847b0bbe 0x65462648b18ffa) (w 0x22c600288b111a7 0x22c4269c4d30ec1 0x242e0038a669163 0x263c1b0843115d1))) (q (q (w 0x17843fe88b10336 0x232a458c84f06c3 0x244e45880f51a66 0x2b72266c4cd0ee9) (w 0x11ec46589130046 0x10ec45880f506ba 0x223456880071196 0xd7645880f506c2)) (q (w 0x121c239812107c1 0x2236548816c86c3 0x1332458c5b1127d 0x121c2dd48cb8bbe) (w 0x15362a685a9091a 0x283a2ddc35d0015 0x5e43d549139362 0x32415982b90576)))) (q (q (q (w 0x11bc257804b0016 0xf941b083e1067e 0xd742f288c9072e 0x121c090851708fe) (w 0x1e1c24588bd0f16 0x1cba3d5c7fd0efa 0x1cc113894b8442 0x188436681430aea)) (q (w 0x139c4a486bb0f2e 0x145c2f287890e22 0x89c11a894a8f2f 0x50c039872e9297) (w 0x1b4c0bc8621044a 0x1c2c4a585750d62 0x17842f285170f2e 0x42c2dd80510f0e))) (q (q (w 0xcfc1ec83dd095e 0x10a423c847701be 0xfac3fe85fb1196 0x137c0a784dd080a) (w 0x1eac26e81210f56 0x129445d84768287 0x1e2a2ddc4bb0972 0x1ff43d585bb0286)) (q (w 0x5b20a1c4d30efa 0xf6416e84af0fce 0x10a42da84771692 0x10141ff8121127e) (w 0x12344a085fb1112 0x50c465835d0ffa 0x23445d188d68b77 0x61423b45e58242)))))))) (q (q (q (q (q (q (q (w 0x129425385e5091a 0xd742dd84bb0972 0x2de20c2c1431196 0xdf446b84dd094a) (w 0x1ffc58189130672 0x13344658143030a 0x6161be84148287 0x23445f9839d1571)) (q (w 0x129642784030faa 0x288c45e839d13bd 0x100c3ea87df09c2 0x12945f2439d909e) (w 0x17844ba839d15ee 0x100c1ae884f0faa 0x85c6b5439d8286 0x2c064880b0572))) (q (q (w 0x11bc2b08a530096 0x23841f28361118a 0x122c37386e50976 0x50c201835d091a) (w 0xcf2064c5e1073a 0x12ec25c84a71482 0xe740a180c9114a 0x5dc12980608193)) (q (w 0x32426640618106 0x246425740c989a6 0x2340048439073e 0x2a0a1c4f30d4a) (w 0x34144c6425394b2 0x1b0a1b0c4f30016 0x65c1ceccfd0142 0xd843d889e315aa)))) (q (q (q (w 0x232445f8397147a 0x13c129848d0916 0xd743fa835b07ce 0xd7626987fd0192) (w 0xd861ae840309a5 0x259c252c4290241 0x178427982ab091a 0x134c064836106ba)) (q (w 0x25ea155c7fd099a 0xfe406481211192 0x31c4155835d09a6 0x253455b40c98556) (w 0x240618aca8557 0x24b423c80f706bb 0xe5c46443618852 0x1d04417878a872f))) (q (q (w 0x324257810b0f12 0xf9403684e1029e 0xe5c1f0846f09a6 0xe5e3fe848d09a6) (w 0x134c1cb8b910ff9 0x12bc0618b40872f 0x10a423c847707b2 0xe5c26984dd0192)) (q (w 0x134c1cb84dd0242 0x30e06184ae872f 0x23221cbc3970ff9 0x157446443d98732) (w 0x122c1ec87f5118a 0xe5c26643d9914a 0x16ee01080f6872f 0x14f21cbc5df072d))))) (q (q (q (q (w 0x5e427282a51136 0xe5e1cb84cc8bcb 0x19043fa83a104a5 0x128c2dd83e28743) (w 0xd5445984770866 0x2e5c1cb46b1867a 0x12ec06486b08d87 0xe5c26986c30972)) (q (w 0xdd426a8b688193 0xe5c25c84bb067a 0xf8a064c7fd0192 0xedc4a243978946) (w 0x32426644a38fea 0x154c60381d48193 0xcf40ba83b70786 0x236a0eac4590b72))) (q (q (w 0x1336226845912ce 0x58e0af81630df5 0xca269c005074d 0x6de2c18389036e) (w 0x2ac05881f500d5 0x42406a87f08157 0x281c57140b1820e 0x1b0e29089f68d63)) (q (w 0x148428681af1715 0x10ac4b046e79836 0x16a23cbc48d12ee 0x13323d5c44d08b2) (w 0xe9c1f444cd891a 0xdd61ba84768f63 0x1f9e1998c890661 0x181218dc8550635)))) (q (q (q (w 0x22b439846058192 0x1ff62f487868fe3 0x1e0c3b08a1b0ee9 0x7d60fa82648fff) (w 0x202e60a8d0d0ddd 0x19aa417cb9f0b01 0x1d843ba838f01ca 0x177425887410f06)) (q (w 0x16940b2484f829e 0x28e468184790016 0x169440d836682cb 0x33ac23c847b0e5e) (w 0x1a8c335862101be 0x1dd460a87ff071e 0x59400287830ec2 0x53c59d85dd0962))) (q (q (w 0x245a04165909e 0x30543e187fe8b4b 0x12c43c187610eea 0xcfc27183eb0bba) (w 0x59459a844d08ee 0x219c03a870682cb 0x1d12335c0c9124a 0x19ac32147c38232)) (q (w 0x32450546438192 0x59c42587108cd7 0x1d4388484b829e 0xfac20583d3109f) (w 0x1a7c340884b09c6 0x1e1c1c78119093e 0x212e3c187610eea 0x226e3d0837b0cd5)))))) (q (q (q (q (q (w 0x1dd423b80df082e 0x53c547837915be 0x12c443f84e3121e 0x1774258884b0986) (w 0x59606481650986 0xc7a3e0c0c90f81 0x1d443c583010bd6 0x286c35186650e4a)) (q (w 0x1dd43c182270232 0x12342458c7d151e 0x5943b084b109aa 0xb4434c484b8bba) (w 0x1e2c547883910aa 0x12c41c787870ea2 0x123424587830eea 0x1d8442581650bba))) (q (q (w 0x20e60a887148d33 0x212e2458a8f1a8d 0x202a34cc1650d32 0x92c29a872f0b42) (w 0x31f4547822704ae 0x123424584d7121e 0x1a640b285dd09aa 0x19c3a045a18192)) (q (w 0x1e2c60f87fd01ca 0x1d843c180c90eea 0x17742d084b1091a 0x594425869902ca) (w 0x16862d9895682cb 0x203a34cc257167d 0x1baa405c0c90306 0x14b449e46eb877a)))) (q (q (q (w 0x212e20784e2901f 0x2cfa456c1691921 0x1e2a45dc2e311ba 0x200c0a348c58ffa) (w 0x1fb417c48cb8192 0x212e0b5884a8fdb 0x35e2e185c101ad 0x1d2a2e0c11905e9)) (q (w 0x1cfc19045c38f8e 0x1e2c2f587508f8f 0x20e60ac88388bd7 0x1e0a354c44d0d51) (w 0x23763b08725121a 0x243638481830dfd 0x33ba489cc3f1681 0x64465e49198192))) (q (q (w 0x24f658987508323 0x1bca4a2c15b12dd 0x200c65f46f38192 0x32447b48038192) (w 0x252e4be82b291ef 0x59449b86a916b1 0x51e0648146929b 0x119a0a5c0c90295)) (q (w 0x3240a444678192 0x536064814c8293 0x127224fc0c9093d 0x32424d449d8192) (w 0x11ae064846a8937 0x11a2236c0c908d9 0x32425044698192 0xf4e06483d28943))))) (q (q (q (q (w 0xf5a1e8c0c907a1 0x32431d43d78192 0x219e06488668c77 0x198a42dc0c910b5) (w 0x32448146638192 0x244606489109207 0x179a495c0c91255 0x32437845e78192)) (q (w 0x1bd606486f48de3 0x247a494c0c91251 0x3244f4491f8192 0x1ebe06487ae92b3) (w 0x1f924bac0c9142d 0x32460b47e58192 0x194e064865292ef 0x30ba3f4c0c90fd1))) (q (q (w 0x32445049798192 0x1bb606486ec9143 0x2b6a4c5c0c918d5 0x3244aa498d8192) (w 0x264e0648b1092ab 0x1be24b6c0c912d9 0x32453a46f98192 0x1e0606487809347)) (q (w 0x1bba4d9c0c918f1 0x3246ae46ef8192 0x21f6064887c9377 0x1f120a2c0c90289) (w 0x32469547c58192 0x2b606480ac9387 0x2d7a4e4c0c91871 0x3243d449d38192)))) (q (q (q (w 0x277e0648ce28f53 0x34424f4c0c919e5 0x3240334a0b8192 0x1d36064874c80cf) (w 0x6323c6c0c90f19 0x324403418d8192 0x24960648924900f 0x2682064c0c906b1)) (q (w 0x100c2c089390772 0x26860c1885a86b3 0x37c3518621028d 0xe2c50688af093e) (w 0xcfc0368846942f 0x28de1f08a2b87ca 0x2532403c0e7100d 0x14b453e4a4191b2))) (q (q (w 0x294e1708a249493 0x14b41718a831491 0x1a542354a5982e6 0x1a5c31089e894cf) (w 0x1a6c23349e988d2 0x288a34dcbb70efa 0x29ae24684030ac6 0xcb2400c80108d1)) (q (w 0x7ec2c0427f84fe 0x944199863309b6 0x252c2d44a7185ba 0x14b45388d291297) (w 0x29d62ef82dd0bae 0x177c41780ad0e5d 0xc9c3534a7d8bba 0x23d40a78a7d04a2))))))) (q (q (q (q (q (q (w 0x21fc46889dd0a5a 0x188406085d71406 0x2a6c39a84690d2e 0x17742778a750b52) (w 0x12342ef876b08fe 0x1a9e26d889c8183 0x30444ec5d313ba 0x26e64dc84e08183)) (q (w 0x209253ec5df0159 0x2a0e1258c7316f6 0x1a5c3108a7d0e5e 0x136c0b5873508d2) (w 0x175c29689b9029e 0x11fc3b580c1113a 0x17742778a75091a 0x9ec0fd83128183))) (q (q (w 0x9fe13f832d0b02 0x30ec03683e71601 0x1a443fd846b067e 0x89c4e1861b0c3a) (w 0x1cd4541872f04fe 0x53c26d816b02d2 0x22742eb852d1372 0x3043b584170b52)) (q (w 0x123423f84ef14ea 0x5da060c5dd0bbe 0x345c35382e1199e 0x177406085210d7a) (w 0x2f0449d83e68183 0x9fe4a5827d0016 0x1cbc40881c70d89 0xac2358cb90d2e)))) (q (q (q (w 0x1442353c33f06d2 0x30522f2c6c30bca 0x2a6c41580cb026e 0x13bc5db85a9082e) (w 0xb643a080e90bca 0x5dc14a828f052e 0x15f41e385550ac2 0x11fc15d85d3036a)) (q (w 0x1e0c3b0838f0ed6 0x32e2ef87750bba 0x424368809507ad 0x93430886810e22) (w 0x11ac39786970d26 0xe3c07482bf0bfe 0x9e412c8d64812b 0x2edc04a87411296))) (q (q (w 0x1af428a883109de 0x11fc2b580cb0bae 0x177c3ba848d0ed6 0x17743c1814f11a2) (w 0x252a065c7610ea2 0xf54417425984f2 0x3a415f85ff0e5e 0x13bc5db82590e82)) (q (w 0x14842e9883102ee 0x160c5c589f10a2a 0x1afa1e3c7510ad6 0x2a842aa872f0102) (w 0x94015800512d2 0x89c06588eb06c6 0x1dac3b0838f078e 0x21fc2ef8775091a))))) (q (q (q (q (w 0x3044ee85dd0f06 0x28ec51b40258926 0x32e0a7887f0a42 0x9ec4148bb90941) (w 0x33d400586190232 0x9ee0bb825d1972 0x1cbc0c186491875 0x28452e827b0486)) (q (w 0xafc35383e700da 0x174c13f874101d2 0x28ec11388870a5a 0x288c1ac838b133e) (w 0x9406584ef0efa 0x27740a787830ea2 0x3043b5877510fe 0x123423f85df0bba))) (q (q (w 0xafc46640258926 0x1df43a0818301d2 0x14341588751038e 0x91c0d782570e5e) (w 0x15f4113856102ee 0x1dac43f88d1164e 0x166c2cb848d0f06 0x17442e685b30bba)) (q (w 0x9444f84025804a 0xd2435a83d68183 0x960128b4e8197 0x137213dc6670e81) (w 0x11b213fc0250922 0x99c2d48417176e 0x305430d827b0d22 0x23e21acc4ef1386)))) (q (q (q (w 0xf4420f84830026 0x11b423584ff0702 0x187434888b50d02 0x10fc07387a10c36) (w 0xd242d885d50a2a 0xfac24884df029e 0x1dac3b089910efa 0xce4452879704fe)) (q (w 0x963c480250922 0x1e2401285df0ee9 0x9fe0ab8700804b 0x1b45c181791969) (w 0x1a043d6838109fe 0x31ea1b1c34907d6 0xf1e2ea857d0b62 0xc4449c800515e9))) (q (q (w 0x13fc0368ab28623 0x1a043d6872f07ae 0x1fa434f81c11a1a 0x30541c783010ffe) (w 0x1d441a487830e4a 0x14543be83110ec2 0x2a3c2ee83c71312 0x1dd401284b10f12)) (q (w 0x177448743d18ed6 0x1e241e883d58a56 0x2543a043d1804a 0x1774277878304b2) (w 0x11fc3ba824302ee 0x1dac3be87610692 0x96608887e8812b 0x1e0c1c78d0d10aa)))))) (q (q (q (q (q (w 0x25439787250bba 0x1d843a8872502be 0x145429685cd0ba6 0x25a463e857d1446) (w 0x22fc4688a8f0786 0x12c43c483d10926 0x1f6204ac775004a 0xe2c32c83e5103a)) (q (w 0x215408887e905ee 0x12c409285dd1a1a 0x1dd4012878902ca 0x25424684e3029e) (w 0x14ac1aa81b687a3 0x6de2468a8f02ce 0x17464708a5108ed 0x12c42f2c10f142d))) (q (q (w 0x19040db8725029e 0x1e240b2848d09c6 0x184601280950eea 0x1844324cb6102d9) (w 0x6dc39283d10e5e 0x59424684e30c82 0xf4601280950f12 0x60c3a08a3904c5)) (q (w 0x22d427f86490e5e 0x1c540a78ab10c36 0x190427183e500da 0xf443be87150bca) (w 0x145429085d1067e 0x53c0db8b3b078e 0x12340b284e30c82 0x942588789012a)))) (q (q (q (w 0xd8c34f40958eea 0x14542bd85dd11ba 0x26443b585d50efa 0x2a3c3cb87610b62) (w 0x103420184d510fe 0x12c43c48775012a 0x7dc0bb4095804a 0x10342d78aff036a)) (q (w 0x6d44838584836f 0x16cc0db426382e2 0x124c29585d50bb6 0x943c4809511b2) (w 0x1d4c2688732812b 0x1d942688738836f 0x9420683d4878f 0x44439b43d18f12))) (q (q (w 0xf1c1a485ff0e26 0x1cbc580827b036e 0x240d0808f043e 0xc4413387db000e) (w 0x1eac3b587350576 0x7ec2638633065a 0x9442c086eb0f7a 0x14544c484ef02ea)) (q (w 0xd620dbc5dd121e 0x1dac15d8d3f0e6a 0x2d544b889570bb2 0x87e3c485dd012a) (w 0x2546368a4902ed 0x5a4263427b8f12 0x9ec12886eb0666 0x9404a85d90b62))))) (q (q (q (q (w 0x244c2d4427b8f12 0x26242d8844d09de 0x13640b581b7098e 0xf44524814f02d2) (w 0x1bac13d82dd0bba 0x943c4809504a2 0x594209821e836f 0x6dc3ef84e30152)) (q (w 0x5dc3c48025012a 0x1e2404a8c6d1492 0x6de1e8802511b2 0x105c39a8d3f13d1) (w 0x11fc3f782910b52 0x2a3c397876b065e 0x29d4199825b0496 0x288c27785cd0ba6))) (q (q (w 0x17744c4890f117e 0x124c2468789012a 0x940db84d509ae 0x6de46c84dc804b) (w 0x11b210fc83b0295 0x9ee1b183490d26 0x1c743bb81c70cdd 0xd6601181a08623)) (q (w 0xd8e19488d91959 0x175c24884db1441 0x10242bd83630bb6 0x18ec61d4363881a) (w 0x13840a787351602 0xf1e246849311b2 0xf1c1e8c9fd036d 0xd8c12d82270bc2)))) (q (q (q (w 0xf421e3c0250b0e 0x161c1b183c714d6 0x18840a54363804a 0x1df410f8380878f) (w 0x26c43b587350ec2 0x53c0b583eb1602 0x137c5a788a509ba 0xf1c34b421f91b2)) (q (w 0x1d84188834908d6 0xcb4580873505f6 0x13842e9814f02d2 0x22f4593887f11ea) (w 0x1234535876b11a2 0x16bc10f847f0922 0x178427986e706c6 0x87e39780250b0e))) (q (q (w 0xcbc12d814f1ac9 0x11fc3618bb50c66 0x161c2f084f314b2 0xc4610f82dd004a) (w 0x25c44a182931765 0x50a1b1c2dd1a3e 0x188c0cd83e504b6 0x158c63385210a1a)) (q (w 0x1234188840314d6 0x296410f83630922 0x942c385e109e6 0x29ac46c88a48287) (w 0x34da10fc5af18ce 0x113c0ca808f0096 0x18cc4b88b7f1126 0x23c111431185ba)))))))))) (q (q (q (q (q (w 0x1df21e3c1a116fa 0x1cd43b5876104f6 0x175428a842904f7 0xe942578417089e) (w 0xc441e38005023a 0x5ac19d8a5302ee 0x137c5a784dd02d2 0x161c52c85e111b2)) (q (w 0x92c10f85af004a 0x280c061411d8286 0xacc2b380f90772 0x136c26b82910b02) (w 0x33b40bb887300d2 0xb743198a710666 0x12341258a590bc2 0x136c2e983328187))) (q (q (w 0x92c5cf882f0afe 0x1a443f80c08623 0x124406183110342 0x161c52c85e1023a) (w 0x3060a1824b004a 0x236459388d106c1 0x14340cb87d712a2 0x16bc10f80c10a42)) (q (w 0x178427981430496 0x2542060c0250b0e 0x13cc0cc808f0b4a 0x113c2af821d0442) (w 0x294c4ab81770f7a 0xefc593841311a2 0x2a043ee8c670b06 0x1762061c5af0a42)))) (q (q (q (w 0x127208ecaa709b6 0x4720a1c6191052 0xccc0b483130536 0x161c06085e3104a) (w 0x29640d0411d804a 0x47410e82210046 0x942c380c31662 0x8740df8220823b)) (q (w 0x157c0e7857f0333 0x161c06185e3023a 0x1d82061c0c1004a 0x52c30e868107a6) (w 0x34fc07b87c90e6a 0xe8c00280091602 0x104c20184090716 0x16043ee8ad907d6))) (q (q (w 0x30401285870abe 0x4766b680c30e5e 0x161c08e80c10bc5 0x332c39b411d804a) (w 0xd8a0d0c76d0ec6 0x11b4233873508fe 0x1a5c3108148837f 0x296420e8119037e)) (q (w 0x2edc3ba82010b0e 0x248a0dfc76b1602 0x2f0404780090502 0x5dc41280c31126) (w 0x53c0df872f0496 0x161c52c80c102d6 0x16042ae85e2837f 0x25c424884db067a))))) (q (q (q (q (w 0x20942d780c30536 0x6fa188c0c10496 0xc442dc8459114a 0x161c68f83630bb2) (w 0x5a43bf82dd004a 0xe8e55285e286c3 0xd821d2c0c10ee9 0x942c380c10746)) (q (w 0x26ac28543618a42 0x11b423f833f12ae 0x186c36a869114c2 0xd8439a87a10c32) (w 0x10740a784610a42 0xe2c24d4361804a 0x2edc45288e10962 0x2984236847f067e))) (q (q (w 0x186430d88290d22 0x9420e83610f42 0xd861d280e7029e 0x2dd44b843a38ed6) (w 0x209455a43a585ba 0x1c004894d14a2 0x10ec43f8b4f0d62 0x176c2ec8521089e)) (q (w 0xefe24689fd02d6 0xf1e5a786eb098d 0x1a0410881351825 0x18743e543d18ff6) (w 0x47458081c107a2 0xfac0618b310e5e 0xf1c2268941114a 0xb841948bef12ae)))) (q (q (w 0x11e419f83a5077e 0x53c1d1848d08f6 0x161c060816b02d2 0x2b0c3a043a3804a) (w 0x4640a3861b0bfa 0x113c4b885d90576 0x53c4be80c70876 0x37c01285870182)) (w 0x3a58746 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,710612040883729943690815594510),(1,216055242899462),(13,127242025229758921382625287),(15,13356179593),(18,16712081522),(26,53198934889708114599313542),(32,126033247002113479417102347),(34,544755279439118145865691332752),(48,596749970715936040035852312712),(50,774704907479539853),(51,136352395354240),(52,8633868956249298886791),(66,1040445877024596103),(72,113261375783055),(73,14362787991),(74,136905372467314),(81,8486331036855090684078),(84,1085473624679514269),(85,515044717463179285298995609736),(86,10552519474048621871126),(87,1080969473349263407),(88,46524764912514075155380630838503981073),(89,72846488431829688939323532),(96,136905372688577),(97,9187564022332640329903),(100,10552573523844911071254),(101,31435871780660140250316814),(102,1089987120582672534),(107,5679394114126483548703681950130186),(125,12618090910408166268998),(126,9187568539678377894089),(142,75264524470948989582549162),(143,14631010459),(144,14228791503),(145,14631002247),(152,6936745975222539288715),(154,1504246261309030414),(156,1504246261309030417),(160,172636010537010),(161,1292583676697788442),(162,264946674421302465400360058894),(163,157232310468630),(164,157232310468622),(165,157232310435854),(166,157231907782670),(176,11806492703663765823505),(177,85771571175457),(178,1094496220117393614),(183,222104838832168),(190,31131758528153741401669642),(194,75264561576121164908560528),(198,299616249482075199291212873742),(200,1121523314097250473),(204,8597218666330316988586),(206,8523413684433464967302),(208,7261672156419722481872720093634607),(219,120411020460232),(221,1121528813870252208),(223,41377109999037089800255329416798019699),(229,1053938529602715687),(234,4969789586906404204010789223858350),(237,39216972464638634777536187064275566730),(240,18438037404183536125165574),(245,98967926169768),(250,8855301943827094438029),(254,8966158069548157690003),(255,157783945527322),(259,3288653839),(269,792729753094307879),(271,1121528813064937648),(287,33851841631294956146851856),(297,8523368657784717525126),(298,869295344739156113),(300,3394610777814605316125),(303,1080963428250927248),(304,1080969475564880016),(305,72846414752964527391187113),(308,2029371555880986820614),(317,4888630231583366863344803204890706),(319,105562780467233),(336,1396179110161997862),(341,1089998118584770729),(355,1441222253865246752),(361,84629271881429189285560337),(372,136352328261805),(391,39881586462532301639803199974695633034),(392,616567288468406001388137865377),(397,11806618804453869223968),(410,220457719136328),(419,31133197554356918801719306),(423,936862533691826311),(424,584378731421040985658298343599),(428,1035927981128999055),(430,579422437386256546727319494803),(432,1121528811319730263),(433,616567288468509589127503921320),(442,972895731106586825),(445,2842911),(446,136905439715529),(448,12322888959833724805134),(451,544755278406032920444406988938),(456,27506272503543844001349638),(458,32039965665507386935296006),(459,66801232157986431163744398),(462,328071086316457620803658623548325960622223),(464,8671010164919097753807),(465,9187564022331230830683),(466,9187564032228983054427),(482,995408229000396939),(483,8892312547008254967964),(489,1504246261309063182),(491,1504245711217672206),(492,74962293205217409976893647),(493,8043721780623295242378),(505,1824019977129828369),(506,1058442681066307630),(510,1058459725644046478),(512,1121528814205788361),(517,14228791441),(520,1085496168560697563),(539,995415378779332754),(546,112443752355270242096021554),(563,1540279456911474758),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(589,1558296054712647754),(590,1558296054712647706),(591,1558296054712582170),(592,1558295504352788506),(593,70730683838633239379574991),(594,986406530055807183),(607,121510733349021),(608,136904767873081),(612,856757874586225719177231654945),(613,576510785384349713),(614,75264487703579776154984648),(615,1288077327485755424),(617,1053962173263995015),(629,7342514559495806952394095774220328),(630,869295345544462493),(644,133056142303399),(653,7261402250730260869058943500255270),(655,36271648864101102147436584),(657,103916131229862),(663,1085495617529675945),(667,1085468127255666827),(677,130305953980587),(678,601707171408358357520178626707),(684,4021867631414115401768),(689,1121516718302814411),(692,8855495627750747005067),(696,13577348635934797389872),(713,7505259151439076775040469900345366),(714,13651108582384393183287),(719,16443400371),(720,9187573055923462799541),(726,106115221594269),(727,136905372541104),(733,100065692762255),(736,172629432959026),(737,1080969474155085885),(738,911162559004888571988586995760),(739,73450730016758360065032392),(744,72845935065557718303047878),(755,3539072),(757,16644571265),(759,200662080110598),(760,8486466158039661658246),(761,213308745809960),(762,222652312666118),(763,224851335921670),(764,224853617901608),(765,986407080079843475),(766,3449143),(767,31435871654542306642878486),(768,1292559484488826894),(769,3547451),(770,3383424),(771,216057524879400),(772,32038452888361113923944458),(773,3481873),(774,2351385),(775,3449113),(777,3416349),(778,3547421),(779,3383583),(783,576504185160417297),(784,3547423),(785,132506655105243),(786,7504788693721075031186426613301288),(787,3186983),(788,3318087),(789,106114953126063),(790,222656742391880),(793,1121502422705299632),(794,1089972277175771305),(799,316946806048744545341571121166),(800,972895730972352647),(801,8043708236834030223382),(807,3547447),(809,70372771119130),(813,1058466322848465038),(815,136355079839911),(817,38688024556625685391785998),(818,3547457),(819,3209985700644520198170),(820,3099395317538511470598),(821,190221686366290),(822,191870416814152),(823,47832782684189),(824,576509136654090295),(825,224306009833544),(826,1842034374364004401),(827,284754017687187865070553219094),(828,103915929804956),(829,2810167),(832,3481935),(833,3514703),(836,34457559077345613054541842),(840,3449175),(842,3514711),(844,1121528811319795872),(845,69520835154827789103456338),(848,3514715),(850,1044962122311065775),(852,8486497687635838484680),(853,118761216123083),(859,1414193508939915290),(862,1121530463808970936),(864,3481963),(866,11142297321521979711530),(869,114363101438023),(871,3481969),(874,3416435),(875,3449203),(879,2842959),(881,3449209),(882,74962293200719307437859016),(883,75264524655623515695136942),(884,11806492703664302719005),(886,576496490458251296),(887,1771099123350495248398),(888,3408000),(889,3440768),(890,3473536),(891,73148498539319109830754438),(892,4464621008333423632416),(894,864786795631353905),(915,819750799357165583),(917,1080959577744744497),(918,1117021362126258219),(922,14362787863),(927,136351656190009),(934,599233709660938544266187636774),(947,10552618591730646515744),(951,1085496716705276043),(956,869295894897729693),(959,1085473625350676636),(960,508942496047685664),(962,869295890735964207),(966,856725237389638869256136818714),(967,14832836817),(968,113813011112078),(969,1612398074985767010),(970,1360113478899417105),(972,2629919),(973,12322906976431257542726),(974,2941231),(975,106114683740217),(976,157236269940758),(977,2941215),(978,1094503917571219657),(979,126458467762203),(980,576527279736946744),(982,3481959),(983,4722884455657577693222),(984,70730204160229230425260170),(985,134704336044232),(986,1040449725315334286),(987,977397681265098894),(988,1053962173196869770),(989,13824811023),(990,130304208887976),(991,11806425149669892284448),(992,3506304),(993,119859652853787),(994,1734183115005916004366),(995,96723215973956399202172960),(996,599232500292500697545736077446),(997,157236269940750),(998,1360145914559586318),(999,7637848342013284106256),(1000,113812742217870),(1001,15975425339125202829350),(1002,8486488679886492393677),(1003,132506722082992),(1006,1121528814205984944),(1007,132505648357536),(1008,1085473625350676640),(1009,132505648308384),(1010,24181431311148993462222862),(1011,9150454355355390705820),(1013,3416379),(1014,157783274373146),(1015,869295895233167516),(1016,1116998272918487097),(1017,121510733422799),(1018,1040449725382910154),(1019,1080994216724144288),(1020,1040432131049119914),(1021,3481903),(1022,16107184249),(1023,12766200861180407021594),(1024,26599578134316626766872598),(1025,23878351220449002249256982),(1026,10588949062300115591190),(1027,396364600662294554),(1028,1292563883072307222),(1029,4722830383870988599310),(1030,1292596318665228310),(1031,1121528812863414441),(1032,3547439),(1033,1950085030084919310),(1034,2810191),(1035,12684959900),(1036,869290946961080477),(1037,1040432131183337622),(1038,3514655),(1039,1121530459983323305),(1040,614091105900292572028834799814),(1041,106114953125934),(1042,1085473625686343855),(1043,4243021383169959215126),(1044,3416411),(1046,34760011924706101771681818),(1047,8892384600201830457510),(1048,136904834941030),(1049,1085487920612253835),(1050,14026670158),(1051,106114751266862),(1052,12886179873),(1053,2744607),(1054,2951834874649145196561),(1055,10551947485560401297437),(1056,7674777888649368436870),(1057,7822356349788219818144),(1058,8523265060698026549423),(1059,396364600662294542),(1060,113813212414112),(1061,118760746262673),(1062,986388935453491335),(1063,9664323599),(1064,1044962120432017583),(1065,1040432130981970062),(1066,10469515325),(1067,1085481321395232934),(1068,13208413754460270542886),(1069,1771099121151471960078),(1070,972895731307430035),(1071,9150670557827942449320),(1072,16443138194),(1073,869295345141883022),(1074,126454307012635),(1075,70370891841550),(1076,132505715417264),(1077,1040445877024571527),(1078,136351858475181),(1079,70730204169238078947442826),(1080,8634058125027579117706),(1081,1085496168627437740),(1082,8892384587557446713513),(1083,8486484158686758821927),(1084,2914918868503589240846),(1085,103916265373852),(1086,4722911480553876947000),(1087,16174973137),(1088,1918659564040838266886),(1089,1360145914492403726),(1090,936862532081139847),(1092,120411020452000),(1093,3947873474142919671822),(1094,7969930298529068359824),(1095,1085473625417785500),(1096,132505379938511),(1097,103915594293390),(1098,96218677321870),(1099,13355929156955451023407),(1100,3416427),(1101,414381199000338454),(1103,1103514963975757970),(1104,576519580202450991),(1105,1085497268072161446),(1106,132505916866767),(1107,13577312602188029632529),(1108,129205501902912),(1109,120410483466397),(1110,136903157883037),(1111,968387733030002838),(1112,75264598469620857803808968),(1113,118211393167510),(1114,3449191),(1115,106115020226720),(1116,1040449725315760270),(1117,1121515067424448672),(1118,121510733488328),(1119,121510599155912),(1120,968388282987135177),(1121,8855301946026721869968),(1122,16644964481),(1123,134704738697416),(1124,14564384972),(1125,2066283055127843782678),(1127,132506990534832),(1128,16711885004),(1129,8634008572235994972295),(1130,8154433776310325674119),(1131,1121529363693240532),(1132,14832853192),(1133,9187577558973267247304),(1135,1914089222441615402),(1136,132505044336838),(1137,14497194144),(1138,136353804820640),(1139,106115221528736),(1140,14765596832),(1142,4888642611588333316440253869375644),(1143,136905573990569),(1144,157236001505306),(1145,27506272503542194532073478),(1146,120960037953681),(1147,576511335945879578),(1148,27506161805062804009533446),(1149,222654258888719),(1150,157783945461786),(1151,284757342233196325944452268058),(1152,136903627784342),(1153,2066283061724913516558),(1154,1080982672120594589),(1155,130307833176236),(1156,931027632500442595834974445600),(1157,1089971726882881671),(1158,8486322008206566809616),(1159,1085496168627806416),(1160,157232310493206),(1162,1040449725517127830),(1163,7674777888649368625296),(1164,32342160285471891928596494),(1165,4243161012903637942286),(1166,1085494518957400233),(1167,70370891874326),(1168,1035925232752582790),(1170,70374851346454),(1171,9187577559523492823249),(1172,70372099964954),(1173,576491542320398358),(1174,118761685926023),(1175,114363102478471),(1176,106113609965617),(1177,1085496717511090311),(1178,1950088878576943126),(1179,8486475169637500305608),(1180,8486466158589753508040),(1182,16107700353),(1183,9187577558973267239112),(1184,136903963369680),(1185,8486331036855090659496),(1186,1288072928499548177),(1187,15906570445),(1188,13208413754460270772294),(1189,604188189753717388217981264050),(1190,69521389070625237620080840),(1191,1121523315976364201),(1192,8560329705974331457736),(1193,1040455772629557383),(1194,70372771053594),(1195,1121530463808970968),(1196,1558296054712647709),(1197,8671005660219488985293),(1198,1080992019110232231),(1199,190221686366282),(1200,9187514494833246453960),(1201,14295892128),(1202,8634058125577939419334),(1203,1040450275608510671),(1204,1121528814205984976),(1205,12953329692),(1206,576504185160384529),(1207,1288072926284955665),(1208,1121530462130938039),(1209,157236269858833),(1210,157233853997082),(1211,1288149350664634382),(1212,19193585693),(1213,8966158070098450620623),(1215,120410483171473),(1216,13758603409),(1217,186368428949510),(1218,127558852591655),(1219,508950193568432145),(1221,270239069131423758),(1222,576487143736950822),(1223,1040449725516931207),(1224,1121529914053157077),(1225,4722659247634904170513),(1226,2951834874648943869969),(1227,1508769654561849426),(1228,856689267197407851383156326406),(1229,4464630030378501595162),(1230,106115489857593),(1232,31131869213123432084062222),(1233,252231819058216974),(1234,118761684787223),(1235,792729752087707787),(1236,1666466560019808338),(1238,544983389170704398),(1239,284758853980834210783664201807),(1240,69521315274641193637101768),(1241,576523978249003034),(1242,14765260881),(1243,72542670448848202592682128),(1245,74962256289160680576843832),(1246,75264524642109967228846280),(1247,73148498413213370851410063),(1248,1121523865061171383),(1249,1288149350664634390),(1250,4132561606655254822952),(1251,8929206035155875692742),(1252,10552573555734372728864),(1253,1089999768255258822),(1254,132506990485680),(1255,103375480398456633684475911),(1256,981897978934050843),(1257,19193372694),(1258,1085473625417711761),(1259,9150666051479267508390),(1260,1040450275608289415),(1261,15200693613226860347424),(1262,132505916833952),(1263,7600761190282103619606),(1264,103367400792108542938767439),(1265,132505916858528),(1266,1089990971021205705),(1267,1085496168560591049),(1269,62871780364736984255660168),(1270,8560329705972183711912),(1271,1089971726278901906),(1272,9187564032779745624237),(1273,136903762043084),(1274,1121523315976560841),(1275,8560329705974532849870),(1276,1121529363693281496),(1277,9187568552323835470040),(1278,1121529364297220297),(1279,1085496718383546573),(1280,101716906614956),(1282,1121529912375042229),(1283,134706416484541),(1284,1121523315305275561),(1285,10552519508133482332182),(1286,136903627743435),(1287,75264561576132710451806408),(1288,977398780709626007),(1289,132506990280785),(1290,1085496168560664777),(1292,100065692762251),(1293,12765628834750780792858),(1294,9187564043773251289260),(1295,1044962122311327951),(1297,8486479672687237652682),(1298,1121515068766748853),(1299,9187564044322335940742),(1300,414381198463385614),(1301,62871780481843764881186848),(1302,1288077325875019790),(1303,34456489031063754745643026),(1304,1121502422705299616),(1305,127006881923177),(1306,8855486620551492485288),(1308,1094493471136735379),(1309,1085496168627699915),(1310,1058460275534569670),(1311,616566985978863333128925790415),(1312,8486497688185728516296),(1313,1085495067505270953),(1314,1288079527045947424),(1315,75264598469620855723155623),(1317,1085481872359006368),(1318,133606837706953),(1319,34760011924705551143452694),(1320,121510196502728),(1321,1121515068766822581),(1322,1040445326933483655),(1323,1044962121035997319),(1324,1121529364297031849),(1325,599232499923529774631753007250),(1327,1121530463137489065),(1328,12618090910408166268950),(1329,576949579437753854169768378502),(1330,111225898316026437949849648),(1331,1932092624492609558),(1332,995415928132460742),(1333,9187564042676088807631),(1334,1121528812863561843),(1335,74962034874235885373218976),(1337,134705007132872),(1339,8892375600151817486536),(1340,1121528813870399686),(1341,136903761993935),(1343,75264561490556619406639264),(1344,1121529363625943209),(1346,1121523863249158325),(1347,116009685147786),(1348,972895730904776839),(1350,27447746566),(1351,14832697501),(1352,118761216082077),(1353,1639371844329545772),(1354,1085463728873414798),(1355,1085463729074946190),(1356,932356186829086859),(1357,981904030141407378),(1358,8486322025257252274310),(1359,32039412254177976394047494),(1360,1053938531213361290),(1361,1053939081573400742),(1362,1121528814138884313),(1363,1085496716772638891),(1364,9150575971789333758112),(1365,120960172171409),(1367,106115557032093),(1368,1288079523354746894),(1375,16242204891),(1376,1089998118115131558),(1377,1396179110161997846),(1379,70428415436174596618125454),(1380,1040432681274704047),(1382,1040432681274695830),(1383,1085495065357689003),(1385,1040455773166289031),(1386,1040455773166624934),(1388,1062978720112394410),(1390,977399330801049742),(1391,128107534688406),(1392,13060772240176380764199),(1393,9187577545776375972001),(1394,128654538793103),(1395,127008760782983),(1397,1121528813870399654),(1398,995414278797525149),(1399,1022436975872401546),(1400,977395481973424288),(1401,1121517268058628256),(1403,1049465171377447046),(1405,1035947225669755014),(1406,15717511525130361974661126),(1408,113259361722383),(1410,1121523862846480534),(1411,111225898279992691517685777),(1412,576504186167099414),(1413,1540279456911474743),(1414,113260167282715),(1415,131951865233435),(1418,927847080649941007),(1420,8523413693231168536710),(1421,1094503917571063974),(1422,1094503917638443174),(1423,101716571013289),(1424,788225053686874250),(1425,9150670557278186635437),(1426,9150634525731381903510),(1427,132506722140336),(1428,833266548525547670),(1429,1035929631335964806),(1430,75264524651099022461124785),(1431,15717659148622547552124937),(1432,136902151184556),(1433,130306692276427),(1434,981903480250957980),(1435,8486321992267675230262),(1437,121510666248348),(1438,119860257620124),(1439,1121502421899878560),(1441,96768768532615),(1442,1080992019110371495),(1443,9187577558973266985127),(1444,75264561576132708304085172),(1445,128655277023401),(1446,132506856513737),(1447,132505916866772),(1449,7637780809464317075622),(1451,134704336085199),(1453,131957033476281),(1454,1630362445917470767),(1457,1121502422369714342),(1458,1117024664621293736),(1461,75264524660127665413955767),(1462,869295345141883040),(1463,1080981022584717456),(1464,128648968003659),(1465,1103483076057931942),(1467,9187451444437322227862),(1468,8597218685024632193230),(1470,96768768655499),(1471,1089972277175812262),(1472,74962292998031483535220909),(1473,132505177284623),(1474,74962256293718159898493070),(1475,1121523863517569184),(1476,4746653365566915461945481910894726),(1478,1085473625149415592),(1479,100066027552795),(1481,990911229463224480),(1482,118211460300960),(1484,1085496714558021774),(1485,13208386729564038815782),(1486,128106460790951),(1488,869298094457921712),(1490,1121530461325631671),(1491,74962293200719305290121384),(1492,13208337187767973437478),(1493,96768767614991),(1494,1085496718383251627),(1495,1058457524674879630),(1497,73148498417721920294600872),(1498,73148498440240468388593832),(1499,126457662332999),(1503,74962293209700666021634215),(1504,101167351849095),(1505,130303940485286),(1506,75264635363083714307678375),(1507,75264635363083714307678358),(1509,136354877808745),(1510,1080981022718935184),(1511,16322417233370934451429382),(1512,828762948898177171),(1513,4169446095851568209937),(1518,13355924648408021327914),(1519,7600851288121161212048),(1520,1058442681200779430),(1521,1085473625417834557),(1523,1116971878398484496),(1524,117661100073106),(1525,1053942371987087403),(1526,74962256293718160435437736),(1527,134706416476340),(1528,1121502422705234089),(1530,13872496542763753201720),(1532,1837517582073692232),(1533,1121515614361501830),(1534,977390530680995974),(1536,1085481873164337325),(1537,968375087236792467),(1538,1040432681274720431),(1539,114363102224523),(1540,132506722099376),(1541,1085497266461483177),(1542,9187568525932334817449),(1543,136901614297260),(1544,15705260147),(1545,8486430115490425069607),(1546,14631010331),(1549,75264524642109965081100456),(1552,96768767647783),(1553,3357523620038594265102),(1554,1117021357562339383),(1555,1053921480796364815),(1556,3948013085731368206353),(1558,1396163716999208998),(1560,96718788444595699669393440),(1561,1441222253865304119),(1562,1819518574713471015),(1563,1121498024188764299),(1565,91282533493058971835424782),(1566,869298093920878737),(1568,8855491076861515391019),(1569,8892199941622461694112),(1570,828762948831068275),(1571,6125540256393235927987932551790632),(1572,869295894964731965),(1573,932341891634380939),(1575,824255500577259655),(1576,1040450275608486038),(1578,26105569286),(1579,117658213859355),(1580,75264524655624065786445995),(1581,132506990280849),(1582,118761148645521),(1583,118757994504337),(1585,1121529914053157073),(1586,1035948325181448397),(1590,1121529912375124149),(1591,213858702778378),(1593,1085473625216540847),(1594,120960776306895),(1595,136905372696736),(1598,1085489020795486384),(1599,234211372563652614),(1601,136903761567889),(1602,136904030511321),(1603,1121502422705283232),(1605,1121528812058255520),(1606,136903157973152),(1607,1121517817142968477),(1608,136903157612701),(1609,132505916407953),(1610,132505916383377),(1612,1292559484488859662),(1613,1414189110893363247),(1614,157240296955936),(1615,75264561576132708304052391),(1616,74962293209700666021634218),(1617,1612380482799722566),(1618,1639371844329496620),(1619,1288079526509010976),(1620,136903090479249),(1622,136903963279520),(1623,1121528813198770333),(1625,932341891634348167),(1626,96768164479022),(1627,1121528813870096557),(1628,932341341542989959),(1629,702640709861343247),(1632,1117010369292337312),(1633,8634098644228005576842),(1634,1121528813870317752),(1635,981902378725490711),(1636,3948013095077217042449),(1638,1121529913448792245),(1639,1085495066498539680),(1640,108203104088588605979025455),(1643,74962256217145972794589328),(1644,1080992560945946667),(1645,8855364976073895190575),(1646,1288072926284980241),(1647,85771570864144),(1648,8855139796090580492315),(1650,136354072559643),(1652,10552465437452847923232),(1654,1089975026022015142),(1658,157244792766478),(1659,1085495066498629805),(1660,1785883),(1661,1085481322334781613),(1662,596757829619378413292138127536),(1664,8117414155483744403483),(1666,118209782145162),(1668,8117553796212875042955),(1669,9187568547373482696854),(1670,15703859243),(1671,119860592492571),(1673,69520355917831526730317998),(1674,8523373161384681005198),(1675,1085496168560468137),(1677,119310837670039),(1678,1121529913448792243),(1679,9187564043225643098295),(1680,616568195125877223662843969680),(1681,69520208325863988654358696),(1682,1035937327380496551),(1684,1094475326778867880),(1686,1040455771018895529),(1688,986402131471908998),(1690,10469728283),(1692,132505984000209),(1694,119856431841313),(1695,10470162465),(1696,1288079523153321998),(1697,1288149350665551919),(1698,8892199938872944361518),(1699,1277985),(1700,131951865233441),(1702,75264524470952838343073969),(1703,9664061455),(1704,100949475365900790123339790),(1705,85767745929258),(1706,869298644012335265),(1708,157236001505309),(1709,157244524331037),(1712,1040432681274703918),(1714,8486466157486013087776),(1715,69521130762125421430104096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc194854f0239 0x306c2ed829909e6 0xd9c2908d1f12ae 0x24b423b8a5913fa) (w 0xd843b580250b0e 0xf46246876a877f 0xefe1b08201077e 0x33b40cb8311037d)) (q (w 0xb7401285870c66 0x11da0dfc24b0186 0x65c1b381bf091a 0x30c16e863319da) (w 0x1cbc1258b430b5e 0xe8c0128587077e 0x11644b841bf874a 0x229412580c3078e))) (q (q (w 0x2a9c08e40c38182 0x294c2ec81770652 0x28341d3833d03aa 0x3dc004808d07ca) (w 0x24b452c80c306c6 0x2cec1d283a302d6 0x27ec27880c102d2 0x161c0df8403114a)) (q (w 0xf441b0876b004a 0x306060877506c2 0x1c12061c7a309fd 0x1d40a5411d80e6) (w 0xb0c0178102837f 0x15cc0f4851e8207 0x269409a41d58aea 0x331414c8bee8623)))) (q (q (q (w 0x71c3f2429992ae 0x13340904361871e 0x89c6b0436387fe 0x8d46b043678576) (w 0xd9c18e43a3844e 0x6fa1b3c31f1862 0x2dcc2ec43a581be 0xa41b243bf85b2)) (q (w 0xb7c0c88493159a 0xe9415b41919412 0x18fc36981790c42 0x5221b2c081160e) (w 0x58608681610f32 0x138a1d2c08307cd 0x9dc60143d198fa 0x1336079885c87ab))) (q (q (w 0x1eca268c0f51511 0x13c62ed85d90a56 0x4d228fc0810269 0x2b7c299454f9076) (w 0x169608681488ae7 0x52a2f2c1b50c69 0x1af2308c0731932 0x3e231dc2d916e6)) (q (w 0x82a31fc0050012 0x6940f04649834a 0x83405b803f002e 0x20440a58149041e) (w 0x245200bc2890c42 0x7dc0dd40b78866 0x157c3ee41e192d2 0x1a7e3248c4683ef))))) (q (q (q (q (w 0x19941908017063d 0x1a9e08c814c802f 0x534358c6210bcd 0x1afe4e080668d6b) (w 0x179a361c009134d 0x71c49446d18cca 0xf6e1da83da8dd7 0x2a3b2c2350f29)) (q (w 0x20a425047778112 0x1b7e36f83d28f2b 0x1e5e1c0881513c1 0x7823d1c1970a25) (w 0x107447b47ab8806 0x9c408686668f67 0x1f6620e84a08ccf 0x23ca3edc3f11329))) (q (q (w 0x20a417b84a10392 0xd2c1a084b50fd6 0x25bc43c89190c32 0x1f761c7810f00ea) (w 0x255a1bdc37b0941 0x23c23f2c521154a 0x11fc0ac80e7100a 0x2a9427989f68fd3)) (q (w 0x11fc6b288058a42 0x28ac470482b891a 0x1edc3d6879290bb 0x2984273806d0d26) (w 0x1dd428a88311236 0xe642b187831476 0x53c073882b10ba 0x161c2b58c911302)))) (q (q (q (w 0x1dac248847f012a 0x17ac4688409091a 0x43c3f44693927a 0x25442e85630eea) (w 0x1024246876b08fe 0x1c940af893d11a2 0x1e4e3a885eb0d26 0x25a45db8c151059)) (q (w 0x12c445e83c30eea 0x1dac249847f012a 0x17ac4688409091a 0x1fa63c98693127a) (w 0x16041e480a702d9 0x17ac468840909c2 0x18846ac40a7927a 0x57c28a84fb0d76))) (q (q (w 0x23442ae878309ce 0x2edc053893d012a 0x1df42f5848d0ed6 0x1c943a887930fd2) (w 0x42c40346bb8d26 0x1d44349872502be 0x11fc2f5848d0ed6 0xc6c260858e900f)) (q (w 0x1a5c34786650daa 0x201c257841708ce 0x1dd435d87d7044e 0x15743c189af09ce) (w 0x1df45db80a70aaa 0x12343b5847f012a 0x1d44349872502be 0x23443f487930ec2)))))) (q (q (q (q (q (w 0x161c402893d0bd6 0x17ac246893d012a 0x17bc2ad40a78f26 0x14f42a181e50076) (w 0x1a0c34a8899139e 0x32c21086b90d66 0x15f428a869b09f6 0x15ac04a878309ce)) (q (w 0xe2c3b083ab08fe 0xee44b48bb70efa 0x24f44688409014e 0x1e4c2f5848d0ed6) (w 0x1dd460a88fe8197 0x25a43be80cb0bc2 0x1d84053838b0772 0x11fc04a86930f26))) (q (q (w 0x2344204848d0ed6 0x2292053c93d0bd6 0x2542c380a713f2 0x1d02065c5eb127a) (w 0xac01480e913de 0xcfc57b8a4f000e 0x23641c587750962 0x161c45289fb1272)) (q (w 0x14ac20180a7012a 0x24f42f5876b0196 0xc6e036897682bf 0x1f7c0a7815f07ce) (w 0x126c35186211522 0x27ec20189390716 0x25420e84b10b0e 0x32c29588d90eea)))) (q (q (q (w 0x24f445285eb0ed6 0x3fc23640cb814e 0x1a7430a8691025a 0x30544ac882d0d46) (w 0x10743a888550e4a 0x17ac49e80950eea 0x12c4271814f01ff 0x161c4fd877d0692)) (q (w 0x29c26e80cb0ec2 0x17ac49e80950ed6 0x4b44fe88d8825b 0x29c04a858709ba) (w 0x2a3a096c5eb127a 0x161c26e812d13fa 0x17ac49e80a7012a 0x57e2c389f8825b))) (q (q (w 0x24f405385eb012a 0x1a44073846c8773 0x1df41a483810cfe 0xfac06587610ed6) (w 0x83c397442180da 0x15fc11382430983 0x5e40d881770abe 0x1a0409a833f0a22)) (q (w 0x163c36d86d91022 0x16d42ed895109ca 0x25421089570b56 0x32c3b080a70bd6) (w 0x4b443f840d07d6 0x1dd2210c06d127a 0x108420e855b8bc2 0x1dac2f5893d012a))))) (q (q (q (q (w 0x173c05f845e8843 0xadc06689ef0572 0x161c26c80e90e82 0x21fc05385eb012a) (w 0x3fa05fc0df127a 0x137c2588a8f0202 0x10743cb846d017e 0x13fc0bc85e10eea)) (q (w 0xe0433f8691116a 0x1454290877d0692 0x17ac04a806d0842 0x32c3b0876b014e) (w 0x24f4096840d07d6 0x19f4414866a817f 0x5dc16c827a81ff 0xe04580872f1732))) (q (q (w 0x176428a857b01fe 0x104c1f589f911de 0x21fc22c84b1017e 0x29c2c389fb0efa) (w 0x1dd420e80cb0ec2 0x1dac096840d11b2 0x3fe2f5893d012a 0x1a3c32786d50b25)) (q (w 0x3a4138846d0d2e 0x29c2f5893d012a 0x9ee5cc81768203 0x33142ec85b51766) (w 0x18843e54421901e 0x1cbc58081350d0a 0x203c21082d904f6 0x1d842c381010e82)))) (q (q (q (w 0x104c43f83eb0196 0x137c0a780bf025a 0x1dd420e80a701fe 0x24f404a876b0bc2) (w 0x2c0440940ff8bd6 0x15fc39786db044e 0x5e40d8827b0b1e 0x16ac2da84e50a8a)) (q (w 0x255c4a88cc50a22 0xcfc1a4877d0a42 0x17843ba841d01fe 0x29c2f58095017e) (w 0x104c06587610ed6 0x24f4096887f081a 0xd2453c877c817f 0x1dac2f5893d067e))) (q (q (w 0x133a07fc0cb0ec2 0x14541dc84df029e 0x1dac05384e709f6 0x22d434286210f06) (w 0x13cc07f81350cfe 0x17ac04a8587017e 0x24f42098b010ec2 0x40609683eb0196)) (q (w 0x213415c835d01f1 0x99c13881790e82 0x1b5445a85910a02 0x3fc204867d0cfe) (w 0x16ac4fc878309ce 0x21fc05385d5089e 0x26f43be81010e5e 0x2542c380bf09e6))))))) (q (q (q (q (q (q (w 0x17ac065812d081a 0x2b3c54b42b9927a 0x4d403681770486 0xfac3b08b4b0572) (w 0x1df4080872f01fe 0x161c05f84f3137a 0x16d4065840d012a 0x21fc2f580a70baa)) (q (w 0x1e6a080c93d025a 0x4043ba841d132e 0x1dac05385d50b56 0x139c07f83eb0ec2) (w 0x161c27989bd0efa 0x1e0c065812d081a 0x17ac49e8095017e 0x1ae434181388203))) (q (q (w 0x40409cc51509f6 0x104c38883eb0ec2 0x26f43be84e701fe 0x4b4206858709e6) (w 0x25405f87830196 0x176a080c5eb127a 0x1df427381010272 0x1d8405380ff137a)) (q (w 0x1c4420683eb0196 0x161c279812d0826 0x1e0c2f5893d012a 0x304404a40bf817e) (w 0x17ac05f887f0852 0x27f44b08539127a 0x24f420180950b0e 0x32e05385eb017e)))) (q (q (q (w 0x100c3b08413109d 0x9cc47c40ff927a 0xe2c56c81c105f2 0x20a41a1834d0942) (w 0x46430c883d0fd6 0x32c3c180ff0f96 0x10a42278775124e 0x27f43be8961082e)) (q (w 0x29c05f80950b0e 0x104c38883eb0bd6 0x21fc21f84030ec2 0x6fa065c14f127a) (w 0xcfc07fc0750a9e 0xa6423c847701be 0x2542c3814f0196 0xfac2f580a7017e))) (q (q (w 0x100c3b084130e22 0x27ec35440cb927a 0x100c43f80cb13c6 0x2542c380bf13fa) (w 0x32e49e85eb014e 0x27ec52086410015 0x2542c389fd09ba 0x2fc2f580a7127a)) (q (w 0x133416c80610196 0x174400f89f90a5a 0x138c0b689fb1482 0x2a4426e84590bb2) (w 0x161c05f89fd0196 0x24f42f580a7012a 0x1ac12689ea80c3 0x17fc0ba8c370e5e))))) (q (q (q (q (w 0x5b4030874105ca 0x176406f82bb003e 0xcec226845908f2 0x14543be8a9109c6) (w 0x174419f89f90a5a 0x2fc4fe89fb1482 0x24f42f580950b0e 0x7e05380cb09ba)) (q (w 0x28341f280a102d9 0x236400f83c7067a 0x27ec52084e31522 0x2fc4fe80cb09ba) (w 0x17ac05380950b0e 0x1aac1d3401f927a 0x1ae0b684e280c3 0x256241866d096d))) (q (q (w 0x29e087837b107d 0x27cc57d84d31445 0x46425040bf92ca 0x40639f87f08197) (w 0xf22096c2711001 0xf4a023c04700aa 0x1a4434084690722 0x186c30e834b0682)) (q (w 0x4e603a814b01fe 0x3fa15cc6a50e5d 0x20ec4b742e581ce 0xd24172435d87a6) (w 0x4641bd87ca8723 0x13741f583d28773 0x246430e84b10d02 0x276a1e3c38f0292)))) (q (q (q (w 0x1b443344218c0a 0x12de368831c8907 0x1ec2269c06d1125 0xae513802b000a) (w 0x153e2ba86050d99 0x164e24280e708d1 0x1bd421086cf0b89 0x171624985328b57)) (q (w 0x11b22e7c15911e1 0x11941eb45d18d2a 0x10822f5c683029a 0x2df404745ef8466) (w 0x13b22ffc863031e 0x2040a6461582d2 0x5341e7846c8cdb 0x54c30f43cf8942))) (q (q (w 0x1a4e34086f48d1f 0x1a6e15b8a110bb5 0x160a34ec8df0de9 0xa5454246a38a4a) (w 0x1aae1708ccc8d53 0x872359c6c10de9 0x1a721acc22106b2 0x1ac40a4469d871e)) (q (w 0x1aee1c784a08d73 0x5a437f8cdd0e25 0xf82368c14f02d6 0x1fec37a46d9876e) (w 0x83c62082108db7 0xd7603a835c8e7f 0x2d40a3860d020d 0x2422306c4250176)))))) (q (q (q (q (q (w 0x7aa3c9c6610dc2 0xcc419781b5836a 0x44418089548f2f 0x1ec653387c08223) (w 0xddc45f47d78692 0x1fa61f283e706ef 0xf9c270837709c5 0x239c00f437787ca)) (q (w 0x4b620e812c8fe3 0x37c0bc80d709fd 0x41206bc2b30562 0x2902400c0e70902) (w 0xca402c941091a 0xf9c0d8809f003a 0x138c2ed83890a22 0x76249852706ae))) (q (q (w 0x1bc2019c3b11389 0x1acc2a1409f803e 0xec64af871a8713 0x5e4359c6db041d) (w 0x1c6e08c87708db7 0x179a403c1fb120d 0xb9c1964813926a 0x20b613889289057)) (q (w 0x2b0a387c2c50e1d 0x1214074846b0cf6 0x5cc1c18532907f 0x2492426cb490bae) (w 0x1cc377485d81ca 0xf6e02783da90c7 0x31f243cc07310b5 0x177c4a548878f1e)))) (q (q (q (w 0x177c2738788913b 0x23361218176917b 0x1d8246ec829013d 0x237e3c38711130e) (w 0x2a3c4c081671959 0x23ae26d83e691cf 0x1d42477c01f0f81 0x176247fc7870466)) (q (w 0x37c433491397f6 0x248e2d287249237 0x1f2a493c0e70295 0x99c32946b18d62) (w 0x216a494c0df0566 0x40a4492d9602 0x318c0f040018232 0x24e61f88134926b))) (q (q (w 0x24ee16c85b30d79 0x9e42d9894b1409 0x17344a5493d85b2 0x145738b209297) (w 0xcca4bec1971632 0x176a4c3c16b0492 0x2ff4475498991a2 0x283c07e8a62932b)) (q (w 0x65c10b89950d7e 0x327a4cbc067004e 0xacc5e38acd0b36 0x267e03382dd056e) (w 0x26960bb818f1545 0x24f44d284831125 0x37c2ee85df09de 0xcb4199814f1592))))) (q (q (q (q (w 0x2d22241c06705ba 0x120c6768bc50536 0x19c16e8ac9065a 0x1afc57d87b68907) (w 0x34c451a49a794c6 0x300c4ca86bf132e 0xa6c2da8a31134e 0x2f1410982171692)) (q (w 0xb7401382af032e 0x26524cbc24500ce 0x1dda4cac8eb0052 0x28c41df89950042) (w 0x2d8c6768b7f018a 0x1dde03382dd132e 0x2d8c5e285b30c55 0x91412087771a52))) (q (q (w 0xb744cf87610906 0xed41f3448380ce 0x353c42d477787d2 0x1cbc0a7817901be) (w 0x175c28388ea932b 0x265e03382dd12e2 0xcfc3d8811d10b5 0x11fc22a88eb1a2a)) (q (w 0x11560a780df0e5e 0x1b3440e85750ecd 0x259c3b3c6050f82 0xfac19e844f02d2) (w 0x149c28383e70eee 0x265c22a86bf0a2a 0x7cc1278a31029e 0x89c05181af02ee)))) (q (q (q (w 0xabc0bc806705ba 0x53c488872088ab 0x51c0b58ce0933f 0x1b3440e899f0aea) (w 0x53c39786050f82 0xfac196830b0666 0x1afc28a850707ce 0x19ba35fc06705ba)) (q (w 0x8d43e786fb1882 0x23ac2dc85dd132a 0x1cbc0b58491132e 0xcb418584f505f6) (w 0x37c0c981770d7e 0x19c16e84550666 0x1f3e086891e8d7f 0x355235fc6bf0f0d))) (q (q (w 0x1afc4a188eb82e2 0xb7422a8333065a 0x26da22ac2af00ce 0x19c16e8d21132e) (w 0x1fa462e46bf82e6 0x5ac4cac4051556 0x11540b9819f0d7e 0x23ac1994455804e)) (q (w 0xb7468989211286 0x259a35fc2af004e 0x244c31f87f516ae 0x234004804f17f6) (w 0x1afa475c02705ba 0x23ac6898b470536 0x28c235fc2af05ba 0xf82475c6330142)))))))) (q (q (q (q (q (q (q (w 0x5ac45b80a515e2 0x1aa44b883830a0e 0x9c0b9819f0536 0x19c22a86bf11d6) (w 0x265e0f98176814b 0x5ac4cfc2550666 0x115435f88eb014a 0x34a2052c06705ba)) (q (w 0x28c41998ced03e6 0x11565b182dd04aa 0x1afe68686110e21 0x12445e080290f6d) (w 0xb7443089711226 0x2940338b63018a 0x1fec3c2820a8053 0x34343c382f30cae))) (q (q (w 0x82c613873e814b 0x5e417d80a48f0b 0x12345bb40a584ce 0x1cc49348eb80ce) (w 0x356c38cc6fb0e32 0x5a43c2863d103a 0x28c4113814f02d6 0x5e439780a50c66)) (q (w 0x19c16e82b3056e 0x26da052c02911d6 0x1d9a3c2c333035e 0x1454283884107d6) (w 0xcb417d86528ecf 0x5a43b3822719c2 0x99c3978785029e 0x327c685819b11d6)))) (q (q (q (w 0xadc05282b30bba 0x1d9e03382dd0052 0x5ac20289631085 0x149c2838767134f) (w 0x2942ee8c9f1a16 0xb7401482b3056e 0xa444cb402980ce 0xb74518833304aa)) (q (w 0x5e42ee8b7e814b 0x71c3fd8759041e 0x2c042d286ef0c3a 0x53c0b48717161a) (w 0xa466d806705ba 0x4ca3b3c4830e5e 0x22b41e086530216 0x234406d8313151e))) (q (q (w 0x22ec13e84910926 0x1e1417d8ced03e6 0xb743b38a31136e 0xf0613380670906) (w 0x2c3458081ff0b49 0x53c0b482fb0e2e 0x7fe16e8333065a 0x99c0ff825f0781)) (q (w 0x120c397802900ce 0x1e140a7892c83ff 0xacc5b180df02f2 0x19c16e8cdb03fe) (w 0x7fe241872f0052 0x12ec3aa89d10f65 0x23d43ae87530962 0x2e94282889d091a))))) (q (q (q (q (w 0x13b414d86a912e2 0x2940f980a302ee 0x28c4199845504aa 0x120c01481ff02d6) (w 0x269a014c06705ba 0x28c24986a90a0e 0x28c41998c5d133e 0x2d8c16e898702d6)) (q (w 0x5ac05241ff8ec2 0x29601488c503fe 0x6bc3c28d550659 0xb6c0b88173031e) (w 0x18cc0dc8d1c831f 0x2dfc0b881690626 0x2940c78b6302e6 0x484456418f85b6))) (q (q (w 0x22ec3f784910ec2 0x231416d8173031e 0x2314014418f8052 0x25743dc8a3483ff) (w 0x11a41d5834684ab 0x270423f80bf108e 0x1dac4c581c904aa 0x186c07980df0d22)) (q (w 0x1f2c00581210566 0x1b404485b10b36 0xbec4498b47032a 0x53c3c18c150eea) (w 0x17742ef832d16a6 0x2d2441187f10ef2 0x1df410082dd02ee 0x1aac5a28b62817f)))) (q (q (q (w 0x234212ac27918da 0x14543c189c10732 0x22d428084ff09ce 0xf9419f89110c36) (w 0x48406f821707ce 0xa6c2da82b30c66 0xb740bc8b47193e 0x1e2430a87250efa)) (q (w 0xa4c426434784aa 0x9541a38b63077e 0x2fc30a872502ba 0xd3c5fd40bf85ba) (w 0x208c06283bf14f6 0x65c5668ac916c6 0x2fe16e8201017e 0x33b45bf825f0c65))) (q (q (w 0x17743fd820f02f2 0x1bbc4918d0d0c3a 0x5a4392810d00e6 0x1cbc4db8235029e) (w 0x1e1c3b08711017e 0x2940c781ff05ba 0x30451840298052 0xcb2052c0290a46)) (q (w 0x2940bb825119f6 0x3022052c02905ba 0x411384f50a6a 0x1e0c3ba80731852) (w 0x29342ee85df0e22 0x148c5d040bf8b0e 0x3162c0855f02ee 0xe84211817d0ef9)))))) (q (q (q (q (q (w 0xf6425884d70cd6 0x37c141818d0ed6 0xadc5bf81c3038a 0x89c1948c23041e) (w 0x100c2f08775018a 0x20a439287890f16 0x248c30e87fb0c32 0x5a40b5871100e6)) (q (w 0x1fd43b540c5829e 0x16341c5877d135a 0x15545ae854109ce 0x1f3417c82270b02) (w 0x1fec06287831a1a 0x186430e87eb1132 0x1c94039810d1246 0x2fc3c587110f12))) (q (q (w 0xa7c0a7816b02d2 0x148c19740c58806 0x9440bb818f85ae 0x3143ef84e118fa) (w 0x29601480a50806 0x2c1435e857b14b5 0xabc13b82790526 0x11cc42040c585ba)) (q (w 0x28ea0ffc89101f2 0x23412fc3e50a8e 0x22444b481ff0012 0x9c68f86bd0b6a) (w 0x31415980a3165a 0x250a062c2dd04b6 0x18cc148829b0d7a 0xaa062c2dd018a)))) (q (q (q (w 0x2f042ee85df07f6 0x7ec5138bb50b02 0x18cc0bb8cf7196e 0xae0628b8d05ba) (w 0x210c1e185070af9 0x188c30a8b3d098e 0x1fa4011892102ee 0x100c3ef896309c2)) (q (w 0x169438c40c584a2 0x83c31e81ff903a 0x9dc036825e84ef 0x197c6928a1f0afa) (w 0x5a405f89170a12 0x89c12d80c5029e 0x100c0bc872f053e 0x269c48b40bf8056))) (q (q (w 0x8c2a3819f13ce 0x160432f83e707c2 0xac20180bf1812 0xae014872f014a) (w 0x2960398be70239 0xac3bf81690fc1 0x434431402b8052 0x31602f862c817f)) (q (w 0x28c41998d4d1719 0x1d8208ec2dd0fc2 0x24a448f402b8056 0x129c43488a4833f) (w 0x157c47085351042 0x215c2c0865f032e 0x5dc16e84031812 0x97e12582d705b6))))) (q (q (q (q (w 0xce4434837911d9 0x30242ae8ba50a6a 0x178a16dc4030b02 0x2e9c10f89711296) (w 0x31cc14d82db09de 0x16040fd877f02ee 0x2b242018c0902d2 0x1d8412f88250666)) (q (w 0xa6014802b0496 0x160a015c52f164d 0xe94420421f8a5a 0xb6e1198cd884bf) (w 0x58c38a81530e01 0xd3e19d89fe868f 0x72060c0c1003d 0x5446ac401d87fe))) (q (q (w 0xe962f68c308743 0x22c21e0cb31003d 0x6f413143c38672 0xe460ab839084c7) (w 0x20fa0b0c15502c1 0x1412f43d9858a 0x636073818c84bf 0x26ea1b3c5ed06cd)) (q (w 0x54c3ee44238ffa 0x2c60ae80b08907 0x154a13bcd3f04ed 0x13c56c857f0a0a) (w 0x73c10e855f152e 0x7c18f44ed8486 0xf044624509862a 0x14be2f4887c8783)))) (q (q (q (w 0x6322a0c01f0e99 0x9142ff418d82a2 0x108e2de84228b37 0x28722f4c0810e5d) (w 0x5a426f45ed8a42 0x169408688fc8bff 0x1fba311c14f0102 0xc8c2c2465f9a46)) (q (w 0x188c27183830cbe 0x1cbc01482fb100e 0x19c462877f169a 0x197e62188c48647) (w 0x5f42ef82730f11 0x22f45ae417d806e 0x12f40be81db0aaa 0x5f63c1872f0976))) (q (q (w 0x5da0edcd670ed5 0x2e8417c821102fa 0x89c3f588990ff6 0x2fc08686190c3a) (w 0x1c4418283030b4a 0x53c0b586230102 0x1dfc68683230cbe 0x12f4392872f0052)) (q (w 0xcf45a6877d1a72 0x19c46284bb0972 0xd2406183a082fb 0x5e41568adf0ed2) (w 0x7c4403821d104a 0x273428a877b174e 0x2364593802b169a 0x12f425c80290e46))))))) (q (q (q (q (q (q (w 0x23140be824b0976 0xab459240c380ce 0x53c0ed821d104a 0x212c5d381f1100e) (w 0xac5a689cd0fc6 0x30c46c8887164e 0xa41e5817d0496 0x19c46284bb0972)) (q (w 0x53c0b581da8057 0xae2f0802a8187 0x1c943978d0d0cdd 0x22dc0bb80a912fa) (w 0x1dac4a882fb0af6 0xf2c4f184e10cbe 0x345c5a6802b0052 0x23142f085df09e6))) (q (q (w 0x16245ae417d80ce 0x25f42e489ad0e5e 0xcb446482bb0ed6 0x15540fd85610a2a) (w 0xf2c12885810b06 0x76e014807508fe 0xc8e11387cd106d 0xbec3978d0d05ed)) (q (w 0xb5c1918ba11592 0x1b8c3fd81db02ee 0x186c30e87eb1132 0x1d42d2810d0c32) (w 0x5ac26d87250e22 0xa40be814f02d2 0x345c3c587830ad6 0x177c3c485e109e6)))) (q (q (q (w 0x8420bec067118a 0x5e40cb872f1a1a 0x20f43fd833f0a26 0x1d42d2810d0c3a) (w 0x104c0a787250e22 0x137426f85ff07d6 0x17842ef84f302fa 0x19c462802b0052)) (q (w 0xce44d880c282fb 0xa41e58b4f09be 0x1dac1f5839083b7 0x248a2b0c9e309c2) (w 0x1c422c4c14f02d2 0x158627085610826 0x121c2b58323164d 0xf2c061848b0a6a))) (q (q (w 0x52430e87fb0efe 0x53c0b48725021a 0x15840b5871100ea 0x23140be877d03b6) (w 0x19c014878b0056 0xc8c1a787828647 0x1dfc464848b0a6a 0xf2c2b081690186)) (q (w 0x5f40ed877d0052 0x19c01588c50f16 0x1dd444b87828057 0xc6c110417d9132) (w 0x53c0158d430e5e 0x30a0edc16b02d2 0x5f43c5872f0ff2 0xf2c0f881db0c32))))) (q (q (q (q (w 0x2314128802b0052 0x284c0a240c380ce 0x1dac3c1807501ce 0x53c3ba87250e22) (w 0x944061816b02d2 0xa40158067118a 0x51660088c88187 0x1b1c0a28a930185)) (q (w 0x12cc26d83ef0c5a 0x24641e3835d096a 0x1e0c0878075071e 0xa43ba87250e22) (w 0x5ac0b4814f0056 0x231412881dd0ad6 0x6343b540c380ce 0xfd20a2c78b0e4a))) (q (q (w 0x2c20bec06d0102 0x1e2c39287110b7e 0x2dfc4f782bb01be 0x154c27285050b1e) (w 0xe2c1c686d50c1e 0x329c1dc86190c36 0x13b40e884170e5e 0x133406c800b08be)) (q (w 0x5144ec887f087e 0x160426d84d902fa 0x2c8c2bf87890b6e 0x94406185dd0abe) (w 0x53c014817503ba 0x1dd4462816b02d2 0x18b2061c02b00ce 0x31206cc4b50966)))) (q (q (q (w 0x36424e812f0836 0x17d4016801b068a 0x7142e0816f04e6 0x1c943888cf9045a) (w 0x1dd442d87c503be 0x20a43f586130c36 0x146a00dc14b0c32 0x106c2c6805f03c6)) (q (w 0xf4a062c49d025e 0xfac1a1834d11f2 0x12d425984dd01ae 0x170413980c50962) (w 0x1c4467c877d1316 0xdc464878b0e4a 0x15742a48221011e 0x6c3978bbf1592))) (q (q (w 0x20a430788b50d02 0x186c30e86130fd6 0x37c07a814b0c32 0xa4429182b302f2) (w 0xa41e58ba105f6 0xac3ba816b029e 0x1dfc0bb82d70506 0x19c46280c302d2)) (q (w 0xbc06c816e8037 0x4a404d809907de 0xfbc0078998818b 0x15c02c809b0132) (w 0x2c062849f0716 0xadc13380f50b82 0x1fec10781790562 0x70c3f588290c16)))))) (q (q (q (q (q (w 0x1bbc30c861d0382 0x1c943888cf90b12 0xac08f8775029e 0x5dc16b83d50506) (w 0x89c06181690efe 0x231412580910e5e 0xa41e5816b00ce 0x24400d85e28123)) (q (w 0x4aa00dc5870056 0xb2c04b816f060a 0x2d430682d3020a 0x364344868b01c2) (w 0x183c1f784a1066a 0x12cc23f86131052 0x186430d835d096a 0x2ac41c78919078e))) (q (q (w 0x1c943888783021e 0x6c3c485dd0f16 0x5ac0b4814f0052 0x6e230802b0eea) (w 0x23cc02d81c90081 0xfbc1e6834b0f06 0x4e442385dd07da 0x39c4d687890c32)) (q (w 0x5140878ab1090a 0x6c3c587250ed6 0xa43ba871100ea 0x5ac0b4814f0056) (w 0x23144498d448037 0x1d43978711187a 0x1b400d80290102 0x90444983308083)))) (q (q (q (w 0x10602080668123 0x25e0fc81fb0165 0x1e0c686838f04b1 0x1b7c24f40b38e4a) (w 0x140c23b8144816b 0x305405a838b0aa6 0x1dd40f685dd0f12 0x217c667844d0962)) (q (w 0xfac20484c709aa 0xac02080a91496 0x94419881fb0052 0x1cba05ac01b0fc2) (w 0x12c405a80b31942 0x7b417d80a90052 0x1dd4128833103f6 0xcc2059c01b0056))) (q (q (w 0x2d600d82511702 0x1e2a061c1450ee9 0x1e2428a858b0b92 0x71c3c185dd199e) (w 0x1b8c17b82f50942 0x19f433f86031052 0x10401483d30d0a 0xbec0ba87ef0576)) (q (w 0x292c1f582510662 0x2cc26f847f0eea 0x2a460a80b50e5e 0x1e2205ac02b0036) (w 0x1e0c4f185dd0186 0x1dd405980b5071e 0x6c05480410052 0x18040a640a98056))))) (q (q (q (q (w 0x63c15980df02f2 0x22dc11382d70082 0x5dc1488d450036 0x6c3f08c150cbe) (w 0xae01580670152 0x1f84015861502ed 0x1db200dc0a90036 0x1d8c38387711aa2)) (q (w 0x6c46280668057 0x1c441f883908037 0x63a020c02902d6 0x28c43f7829b168e) (w 0x6c16e84f50082 0x20741d04041824a 0x1cbc0bc820f0c7a 0x1fbc1138845031e))) (q (q (w 0x6c16e8a310666 0x12040834067824a 0x34c328862d05aa 0x17c57e860702de) (w 0x1afc397405d80ba 0x6442948193163a 0x17414181771502 0xd0404e809b005e)) (q (w 0xb94307860b0696 0xfc41d1861b0c3a 0x5ac38880e70296 0xa7c3be8067029e) (w 0x16f401483cb062a 0x104230801b05ba 0x17dc5fc810680cf 0xc0c17a826b050a)))) (q (q (q (w 0x17406a80e7021a 0x26c017805f00b6 0x1fac307860b013a 0x186c30e834b0682) (w 0xe8c0a582e50c32 0x5ac38880e707e2 0x19c3f8814f0efa 0xa418a829f0082)) (q (w 0xbe00d82dd0b7a 0x271a020c599140d 0x281402b89410952 0x65c1098217158e) (w 0x26c397882300b2 0x1041968227041e 0x2c15881790366 0x3cc07a8bcd0b3e))) (q (q (w 0xe2c19f847b08ee 0x237c41e860b0ff6 0xfc430e89710bb6 0x1c442c4848d021a) (w 0xf2c0a7816b0ed6 0xbc00d82dd0052 0x123414d89708083 0x28c416e876b0fde)) (q (w 0x49401780410036 0xa40b5884e805f 0xa6c5e285e88083 0x10451887ef031e) (w 0xbc00d82dd0052 0x1c92017c787024a 0x1fc40d781770c2a 0xbc00d82dd0666))))))))) (q (q (q (q (q (q (q (q (w 0x104017896a8083 0x354440a846a8083 0x1dac3be8077176e 0x253c3c383cb0e22) (w 0x1cbc23f848d0b3a 0x6e45b688bb0bae 0xadc06f8b630052 0x2dfc0b484550666)) (q (w 0x10401787250c2a 0x5da020c01b05ba 0x5a430a80410fe2 0x6c16e802f0e4a) (w 0x1cbc0408028805f 0x5dc14d818f178a 0x28c416e833303e6 0x2f1439786b30036))) (q (q (w 0x5dc0c781790536 0xccc1138a3103e6 0x106017801b05ba 0xa423f87d70ef9) (w 0x175c2ce894f0ed6 0x37c6068b630372 0xb7419981af056e 0x6c02088bb091a)) (q (w 0x1f5c3b54041805e 0x25b438240598efa 0x2194347405b8052 0x16c3eb871d0e12) (w 0x5a40b5814f005e 0x6c246847f0052 0x291c64f405b8082 0x16c06f82b3056e)))) (q (q (q (w 0x18ca02dc01b05ba 0x1760b881b90626 0xdfc507853304aa 0x176c01483cb16de) (w 0x6a033c01b05ba 0x177c59d405d80ba 0x176c12a805d0a66 0x19c26e801b05ba)) (q (w 0x16c020816b02d2 0x37c5d480c880bb 0xacc0bc881d0f5a 0xa4c1df87c10dea) (w 0x25c4014802f1692 0x6c16e85db0a2a 0x1040b4814f00ba 0x246c475405b80b6))) (q (q (w 0x187c0b4814f18ae 0x1c440a7802900ea 0xbc020816b00b6 0x1b4c31081be80b7) (w 0xe8c06f8515160e 0xa424688eb0bb6 0x53c017801b05ba 0x1763c3805b0082)) (q (w 0x6c16e891b1599 0x5e434d851080cf 0x8d41b282770a2a 0x17403a80670e5e) (w 0x6c01782dd0796 0x1040b4816b029e 0xa43c383f100b6 0xbe020816b0e22))))) (q (q (q (q (w 0x272a020ccb70bd9 0x2cb468f893b1a36 0xa41e582b30146 0x95c0bb801b05ba) (w 0x25c202dc02f04a2 0x160426d887f0b62 0x31cc140817703f6 0xbc1258333104a)) (q (w 0x13c202ec01b05ba 0x3e440289610812 0x2402e82b317f6 0x16bc564859b011e) (w 0xa41e5824b130e 0x6c16e8bc1005e 0x19e0b589d480bb 0x2a6017811d0035))) (q (q (w 0x28c5968b6b00b5 0xbc125801b05ba 0x11fc246805880b7 0x37c157863b077e) (w 0x5dc00d80c10052 0xbc054825704a2 0x1b6c15b405980b6 0x92c3978b0100b2)) (q (w 0x19c01483cb044e 0x2a400d80c105ba 0x17454b4059805e 0x16431981ed005e) (w 0x7fc3e0405b8036 0x16c39783cb1602 0xb7403380290626 0x2a40b480c1029e)))) (q (q (q (w 0x1643198291005e 0x161429588050036 0xc4c0fd80290796 0x164319829102d2) (w 0xa600d802f0152 0xa426d886112e1 0xb744478bb304fa 0xa440b4831300b6)) (q (w 0x2a402c801b0c66 0xa441898cb7005e 0x18cc0548169005e 0x160a014c01b00b2) (w 0x2a401789c109b6 0x762033c01b00b2 0x244c26d8009154e 0x17414d822112e2))) (q (q (w 0x19c2968a2702ee 0x16431980a9005e 0xa415982b1004e 0x250a013c01b05ba) (w 0x104013817100b6 0xbc02c86330052 0x1cda00dc01b05ba 0x3943a0402781ca)) (q (w 0xbe67c87fe8053 0x1dca020c1190d75 0x3943e24059858a 0x17602783a880b7) (w 0x19e0038009011d 0x1d12047cb710ee9 0x1f04376881d0f42 0x1d0c26587008147)))))) (q (q (q (q (q (w 0x200a054c01f0e8a 0x2043ad40b381ca 0x30e3c98786816b 0x892062c2471199) (w 0x19ec23640c98aa2 0x29cc26e40d3854e 0xd3c3f28aa5003a 0x3ea06ac5210806)) (q (w 0x20a434884a10d96 0x35e20e86190c36 0x366229878f14ed 0x87a07dc41708d1) (w 0x1454651410f848e 0x4a639586ec823b 0x4ae648840f11cd 0x101420584131209))) (q (q (w 0x4be4c08b951192 0x6da09cc5cd0b51 0x13bc2a6414594d6 0x28e413e843503fa) (w 0x148406c89fa82e3 0x1d1c532874e82fb 0xf4a0c6c01f0e96 0x50c0a3418f871e)) (q (w 0x1c5c18087428287 0x64e0e387588323 0x17aa0d9c41d0081 0x12143c941b7903a) (w 0x76e0e3895483a3 0x1fac561879f0d6d 0x78e30d85fd0c32 0x1cda0f9c80d13a5)))) (q (q (q (w 0x56c00b41ff8232 0x1d2c00f80af0e1a 0x5560aa8720843f 0x27c47781b70f29) (w 0x94a0dbc081071e 0x19043fa83e7009e 0x94e0ac8742848f 0x39c3d0811901ad)) (q (w 0xeb41d9853c81af 0x6b40d284fc84ab 0x9ae59b873a84b3 0x2ba10ac215154d) (w 0x9fa13bc4050806 0x2efc111427f82b2 0x32e20e80ca8503 0x5a148c01b0ea1))) (q (q (w 0x1f7a149c23100e6 0xabe29885350706 0xac66478a7b09bd 0xedc49742b39922) (w 0xa4e14985e68597 0x173a165c3bd0595 0x148452b42d38e36 0x254c2ef8abe85ab)) (q (w 0x4dc17d812885af 0x2f1c15a827901b6 0xb5c0918291003e 0x5b40a782cb0922) (w 0xb545ad801b1092 0xeec04285cd000e 0x66c4688a7b125e 0x21ac0108a5706be))))) (q (q (q (q (w 0xb2c4b2400794f6 0x53c21040db89ba 0x1cac18784c309be 0xaec0458ae504c2) (w 0x16c41d385d907d2 0x36c202812107f2 0x2c6c0038a0502ee 0xd7c0cd801b003e)) (q (w 0x141488a570a52 0x20c2003c2d505ae 0x36e28a872b0a9e 0x32e40e783bf02ed) (w 0x13cc52b85290336 0x101406d8953000e 0x13d400d801f14f6 0xfac16a829114ae))) (q (q (w 0x2344446896281b7 0x36c51e8085067a 0x254c293800709e6 0x1e00d835f14ae) (w 0x23c2042c1670255 0x23bc40e80db99f2 0x20e2091c76b0036 0x48c130c14f0566)) (q (w 0x123426841238036 0x24ba091c1230567 0x313c39542cb8ac6 0x20e418f42d5844e) (w 0x10144bf8855003e 0x48c16584dc85af 0x108415d8b488597 0x236c0a785b10b6a)))) (q (q (q (w 0x7c468833d09be 0x1fcc1fc83ff0036 0x21540b1831e85bb 0xb5c16e82cb097a) (w 0x48c14885e70cca 0x58e00d801f000e 0xb2e09184a7125d 0xb2c26e8c6511a1)) (q (w 0xb2e15980070246 0x101416a808b0e55 0x22e14881630596 0x22c4998a6b147d) (w 0x1e00382b30246 0x234a045c0211109 0x110c2124123800a 0xace00d883882c7))) (q (q (w 0x2502165c1731185 0x1e9445f42d587d6 0xd6c1f082470946 0x1e3c4bd42d782ca) (w 0xb5e0b282d71122 0xb762968a430bb5 0x123443f840d0b8d 0xc3e1ba893685cb)) (q (w 0x142a18dc0e50f41 0x1941e441398272 0x11642ea405d80ba 0x232a032c4df166a) (w 0x315218fc21d02f2 0xc8e0a5814700e2 0x41a097c167025d 0x63a058c0b1088e))))))) (q (q (q (q (q (q (w 0xb1c63f418f80ea 0xcd60728610858f 0x3944ba82c51011 0x137c47a88d08683) (w 0xd1664387968687 0x23621a5c2fb1339 0xd3663b84bb1916 0x12821a7c3d109c1)) (q (w 0x1a8408a891f0176 0xbb415140bb8f82 0xd961d9855886bf 0x193c072835f123d) (w 0x84c439435f8bce 0xdfe16282a486eb 0xf921c6c7e909c5 0x3b41e743918806))) (q (q (w 0xa3c40d43a3883e 0xfa402a8870851f 0xea62908c58874f 0xeb61118b9d07cd) (w 0x6bc28843b38b06 0xfe451e41af8372 0xf1e00d87e68777 0x24aa1e6c3db0aa5)) (q (w 0x7c48f84b705da 0xb1429743cf862a 0xf5625e84de87a3 0x3121edc157037d) (w 0x3166028ac904f2 0x1e2213cccb70619 0x177c3c4430d8bba 0x2d3c215830e87db)))) (q (q (q (w 0x91a1f7c8a509ba 0x1e6a123c40306b6 0x65c5be43f58d26 0x1d418881be8813) (w 0x6161de81848623 0xbca1dec01b0e69 0x2632206c2a11842 0x1cca18cc9550632)) (q (w 0xa72207c6ff00ea 0x12143b9429d85c2 0x106e235846d083a 0x32ea215c0051631) (w 0x278a223c8670f9e 0x17c334445382ca 0x27404d8373005a 0x6c3a0405f82ba))) (q (q (w 0x26820aec01f0137 0x1cc3c3877d046a 0x1b143ce8cd0846b 0x1c44014861086e7) (w 0x115600f801b029e 0x1b4205fc153017d 0x268c3a044598036 0x53c00d871100e6)) (q (w 0xa8224ec01f02d6 0x1fec2fe86c51262 0x9c417986570caa 0x25e224fc183003e) (w 0x21d2254c10d11fa 0x7c00d82e710da 0x9424f87408967 0xbec686801b0966))))) (q (q (q (q (w 0xc9614a801f064a 0x1c440c1807300b5 0xcca02dc14f02ba 0x343402d801f064a) (w 0x13cc373877c893f 0x7c00d80250b0e 0x12d6100849f0967 0x1cc08680e51315)) (q (w 0x57400f81690e4a 0x130c1e3801e8987 0x1c443be8d17155e 0x343400f849f096a) (w 0xc943be449f85f6 0x22dc18581771a2e 0x7c24f816b0666 0x6c33c82e6864b))) (q (q (w 0x25c0bb44b5803e 0xccc19284b50d32 0x104c00f816b116e 0x16c3be4097893e) (w 0x7c68b833102d6 0x1e0a192c0971a1a 0x574686827109d6 0x8b41148555093f)) (q (w 0x3940a586191132 0x127a25ac07302ba 0x1d841f583d30066 0x1a0425a88cf0b02) (w 0x52c30c861d1132 0x1274141807301ca 0x5741738229045a 0x115415d871100b6)))) (q (q (q (w 0xcb40a7816b0182 0x343400f801b0662 0xce19280970ad6 0xe4202dc2010965) (w 0x60c3a0409780da 0x8a600f801b00b6 0xe3c19f88e10e65 0x150c28087370716)) (q (w 0x1cec39c826b069a 0x8b6012801f0036 0x14540bb8b87003d 0x1e0c02d802506e6) (w 0x18e444c88b5045a 0x1b9c114820b0c6e 0x6c012858709e6 0x115412882570402))) (q (q (w 0x7c019825b044e 0x243c270405b9a1a 0x1daa105c403055e 0x139c1a4878908a6) (w 0x125c1c78bdd07ae 0xfac1c0876a8453 0x15f2116c4e113c6 0x236448384e30706)) (q (w 0x8a43ba822d1a72 0x1a0c105876100ee 0x1b1431b863d1132 0x89c22a82570efa) (w 0x1c44128815d1a1a 0x1e0c00f803304b6 0x305450d420b80b6 0x12c446c8a8f0eea)))))) (q (q (q (q (q (w 0x8b64da83608453 0x15ec2ef84f313d9 0x8a4116877509c2 0x1dc10686371052) (w 0x115412b82010036 0x96c3888d0d044e 0x2d343c1801f0066 0x128c47240778416)) (q (w 0x258c270833d11b2 0x2d3403b87610806 0x96c22a805b0416 0x343400f8033044e) (w 0x7c00d882a8067 0x1de2c4801e80b7 0x25e2105c0e902b9 0x43417c8659103a))) (q (q (w 0x8b608687ec8453 0x18743fd87650f0d 0x353c3888d0d00ee 0x1de00f803302d6) (w 0xbec18584a90e49 0x22dc59f833102ee 0x5744628d0d003e 0x1d82128c0770066)) (q (w 0x222c0368081132a 0x93c1e0832f05f6 0x7c08680bf0e22 0x1dc01987831a1a) (w 0xcd205fc251044e 0x89c0ae8d0d02ae 0x4ac388425184a2 0x1c9403b88c504a2)))) (q (q (q (w 0xa92019c033017e 0x34a03bc17b0586 0x2fe0748349083a 0x11ac28a847f00c9) (w 0x1eb434a8caf0342 0xa9c325864d18ee 0x17840c18349017e 0x3a401985dd0f12)) (q (w 0x19600f801b0ed6 0x12c465789590e2d 0x193420e8c770d42 0x60c03282a70eaa) (w 0x178407482710efa 0x1dac01985dd0f12 0x19600f801b0e82 0x148455289fb18ed))) (q (q (w 0x234205fc0330bba 0x19420187df12b6 0x137a032c0bf0066 0x12343ef87e3129a) (w 0xcc2f080bf00ca 0x140c1e6803480cb 0xcc423b81ed03f2 0xcf446a824f089a)) (q (w 0xdf41e08533030a 0x29fc4fc87f706c6 0x137c47184e31176 0xbd201ac01f091a) (w 0xcc43f582fb182a 0x2a3c151824f0c8e 0xdf420a82bb0782 0x137c47184e314fe))))) (q (q (q (q (w 0x1e240ae8271003e 0xbec69a82f4817f 0x26dc19786030256 0x4b453082bb0d2e) (w 0x34e0ae8271003e 0xaec6478d350ced 0x137c53f80bf0962 0x1dd40ae8789003e)) (q (w 0x2cfc2dc881e817f 0x1244069817305c6 0x82c3ba80bf08fe 0x1e2403280350ed6) (w 0x80400f85e10bba 0xfc43c340358066 0xaf4182862480cb 0x30541388ac30d6e))) (q (q (w 0x14e42ee85e10f12 0x39439284f50b7a 0x1fac36a85fd00ee 0x3940a586190c36) (w 0x5ac0a780331a9e 0x1de01a801f02d2 0x1dc38880e50469 0x53c00f816b0182)) (q (w 0x9b417a4035806a 0xd40ae40778606 0x5dc17387f0806b 0x21e205fc01f0036) (w 0xc32069c0e502ae 0x34c388417384e2 0x22dc11388c504b6 0x34e01a815d003e)))) (q (q (q (w 0xa9c0b9c17302b9 0x3940a5861b0bfa 0x53c0b5871100e6 0xcc00f815d01a6) (w 0x9c41a0872481a7 0x228c3c48a8f182a 0x57401985e10bba 0x3a4096855a830b)) (q (w 0x278c26f876b08fe 0x12740c2815d058a 0x1e24162817904e2 0x5740c1877d0bba) (w 0x104c1a7412d8066 0x5cc24e418584b6 0x15e41a741738066 0x6c4f641a18aee))) (q (q (w 0x5cc0d08545003e 0xcc10082c5025a 0x34c0ae81830efa 0x34c01a878a81a7) (w 0x1e2a069c035118a 0x1fc424e812d858a 0x5dc2ee878904e2 0x6c06982e702ba)) (q (w 0x34e01a8033003e 0xccc0b9c169111d 0x1df40c180b30576 0x2314069801f04ae) (w 0x52a059c03502ba 0xcfc4c280e5101a 0x17741f58789026a 0xcc05986a30a4a)))))))) (q (q (q (q (q (w 0x34c00f88c504ae 0x3940a5861d0d02 0xd3a019c03502ba 0x2ce00f841302d6) (w 0x30241a781bd02e5 0x1cc01987610806 0x95c059871102ae 0xd446280d3003e)) (q (w 0xd604086a68067 0x2ce4bc810d03c5 0xc32069c0751aa1 0x223c15d8b4b1586) (w 0x23140ae80e502d2 0x5ce00f80330e5e 0x6f45a58bad163d 0x1cbc462824b0666))) (q (q (w 0x17f40b9801f0066 0x3940a541738c36 0xeb40d0806d029e 0x6c2018c091816) (w 0x1cbc462824b02ba 0x6860b9801f0066 0x53c38880e5037d 0x92c0ae8333130e)) (q (w 0x7c019872f118a 0x78e0d0876102e6 0x104c38880e507b5 0x1d840f181bd0b06) (w 0x92c0ae81730342 0xcc39788c5003e 0x92c45b80be82e7 0x7c019872f118a)))) (q (q (q (w 0x100c1d940bf82e6 0x6c03680750ec2 0xcc39788c50496 0x2ccc3fa41a1803e) (w 0x18a41a988470ed6 0xb427a818b0c62 0x42429a81a70062 0x183c0b9847f10d2)) (q (w 0x1d844678c090806 0xcc39788c50496 0x52c30d85fd054a 0x7c0b587110342) (w 0x2fc0a7815d01ca 0x137410a8906805b 0xa940bc821d005a 0x6840a5861b0bfa))) (q (q (w 0x574072816b0e22 0xeb405f88cf029e 0x92c604801b0806 0x7c019872f118a) (w 0x5740ba812d0ec2 0x5dc0fd805a805b 0x92c3b088cf005a 0x5cc019872f118a)) (q (w 0x4b4152402d803e 0x92c018c21d02f2 0x17f4019872f118a 0x1c440d0814b0c36) (w 0x574072801f02d6 0x1c92084c0bf029e 0x6840b4898b021a 0x39400f816b0e22))))) (q (q (q (q (w 0xc2096c0bf02ba 0x92c17d812d0382 0x17f4019872f118a 0x1c440d0814b0c36) (w 0x574072801f02d6 0x2f0a018c0bf029e 0x209415d82a502f2 0x52c30d85fd0062)) (q (w 0x3940b587110342 0x92c05f814f02ba 0x7c019872f118a 0x2df458d81d88063) (w 0xa9456181790f12 0x16c41281750576 0x17f40e0812d05f6 0x217c0d0814b0c36))) (q (q (w 0xfac07f833f02e6 0x231412580310b02 0x5ac38880330e5e 0xb40ae80e5003e) (w 0xb608480bf029e 0x7c197829b0bb2 0x92403287108063 0x7c019872f0496)) (q (w 0x2cc465b835880b7 0x30419983310d32 0xcc397801b0496 0xc7a032c02d003e) (w 0x20643928d47021a 0xccc15d83c101ca 0x57400f80330e5e 0xb8c1ac40bf80ca)))) (w 0xb4019872f0036 0xff803e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287042300231286798),(1,216055242899462),(3,136903090692231),(11,130870942632526845019684878),(13,1581239),(14,136904701501641),(15,1572993),(18,16712081522),(19,119858981978135),(20,1490967),(21,6774919088359793276237139554197518),(22,2031745),(23,1558374128562061404),(24,972878686729797761),(25,1056815),(26,1288079526509010966),(32,1558304301049856079),(34,544755279439118145865691332752),(35,8707854109071897878667),(44,1117012560395575351),(45,97315436765263),(46,321265438754912535830947586691931193868431),(47,45195557199139971564751395483499479050),(48,8634058129976053031050),(50,16174628993),(51,113259563843727),(52,8633868956249298886791),(53,972891881607495824),(59,1414193508469940250),(66,16711393425),(69,114363102060679),(71,128657490829387),(72,869290946961080462),(73,14362787991),(74,3431495265911206150172),(75,132505044336655),(77,1581110),(79,3408064),(81,65893541295215335363051542),(82,9150548910051005161487),(83,27506272499037494252404765),(84,8043708263223383293984),(85,515044717463179285298995609736),(86,10552519474048621871126),(87,1080969473349263407),(88,46524764910038195076809870288705732625),(89,7121235909211913953302),(90,1080977167783157775),(91,8523382168583599734931),(93,576510785048805395),(95,96768433062017),(96,136905372213377),(97,124527033810838601637306400),(98,8966203114338980913327),(100,1058457524607697038),(101,1558308699096408138),(102,1089987120582672534),(105,12322934004626561294353),(106,1121528814138876111),(107,62871780089971223672053792),(108,1085495068377948360),(109,157244793217056),(125,1540347076943732758),(126,9187568539678377894089),(127,1035929630933336193),(128,136352328237113),(129,84626836699537328664903697),(135,1121528812326477993),(136,576510784444907549),(142,1612416770911297606),(143,14631010459),(144,14228791503),(145,1053956124540526727),(148,72541969292404120854429728),(149,136899936362641),(151,14429692049),(152,6936745975222539288715),(154,1504246261309030414),(156,616567590331074660502831939762),(160,172636010537010),(161,3394610782210772647958),(162,75264524637602518908133576),(163,157232310468630),(164,157232310468622),(165,157232310435854),(166,157231907782670),(170,1080949679992610849),(174,1056822),(175,1121523865396904051),(176,4722659243235649658894),(177,12470512455318239862802),(178,1094496220117393614),(183,222104838832168),(184,8966171580347039801491),(190,9187568552323835470024),(194,132504104468625),(198,911198831170329078187952701488),(199,12322906976431257542673),(200,927847086824210493),(201,1053955567737233451),(204,8597218666330316988586),(206,8523413684433464967302),(207,6789226048229694767130),(215,127006882013353),(217,12765664871794137030735),(218,101716906614955),(219,58032387354609374378450970),(221,1121528813870252208),(223,1288072926284922897),(229,1053938529602715687),(232,124528251687765581784162336),(234,500916914189722934589693033385873897816104),(237,576519580202426394),(240,1121528813870252205),(245,98967926169768),(249,517944196267745302),(250,8855301943827094438029),(251,9187564045425672847533),(254,8966158069548157690003),(255,119858981683227),(259,3288653839),(261,8657756183),(269,792729753094307879),(271,130875075275209289555632142),(276,30239925551133),(278,157783274373149),(287,33851841631294956146851856),(291,1085494518286573775),(297,113262583201825),(298,1630361895557537869),(300,1612345298024603689),(303,936862535235518603),(304,136903090765857),(305,8892384607350803603625),(308,2029371555880986820614),(315,941366134459211823),(316,9187564043224032452788),(317,8892389088408227872910),(319,12886081569),(320,74962293209700666021634190),(327,8523229028602338467990),(328,1499200),(329,576496489585704977),(332,9187568552323835429075),(334,75264635151416730710327444),(336,1396179110161997862),(341,1089998118584770729),(343,9150634525730845032608),(344,1121511220073201821),(345,12282200097),(348,1044962122311065646),(355,792320313167145954027256373254),(357,1080969475833340048),(361,10552618593926716776513),(362,136903963369553),(363,8966203114341464228055),(365,8855491033430806093867),(366,1121528812863619241),(370,75264598474124457431146702),(372,136352328261805),(390,1925234),(391,8486475169637500330190),(392,827030392408698227366784401425),(396,38688024516089990613311514),(397,157236270129184),(401,1752057487357558801),(417,1121517266447630481),(418,1121502422705201312),(419,105563586428961),(421,106113609998393),(422,136905372688544),(423,132505111232672),(424,584378731421040985658298343599),(428,8486322025807343861928),(430,2951834876848168452113),(431,576494291166617632),(434,4021867634162894471208),(435,96722588789153246367678496),(442,72846414752939236207714471),(443,114363102134414),(445,1292583126337929242),(446,136905439715529),(447,1396182408629633046),(451,544755278406032920444406988938),(452,576519582752784426),(454,995409880751014030),(456,132505044336782),(458,32039965665507386935296006),(459,66801232157986431163744398),(462,328071086316457620803658623548325960622223),(464,19193847837),(465,856757880895007686586643202067),(466,11806425149670160719904),(467,8634058125027579355278),(468,9187564044875917033643),(472,12766128769493858074652),(473,72845455409661261185933454),(476,409872651033772046),(477,129206509478086),(478,14362877975),(479,1121515066753458342),(480,131953811882113),(481,9187573055373639868629),(482,995408229000396939),(483,1116998822272434332),(487,292764765795909654),(488,544997684231733303),(490,120411020066973),(491,1504245711217672206),(492,544998782669471799),(502,1794162),(503,8966203113791641288919),(505,1824019977129828369),(506,4722848418062922276934),(510,1058459725644046478),(512,1121528814205788361),(516,1040432131049119883),(517,14228791441),(518,6369444191570174390306302645952562),(519,927841588460568591),(520,1085496168560697563),(525,103372308143959300899389462),(528,576496490189815840),(529,1080990362527006776),(533,8523413693231168536715),(539,995415378779332754),(546,112443752355270242096021554),(547,5756032739715620012054),(556,1288135607105216566),(563,1540279456911474758),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(577,32342123373969347879084049),(589,1558296054712647754),(592,1558295504352788506),(593,70730683838633239379574991),(594,986406530055807183),(603,576496490458316832),(607,121510733349021),(608,1360182748199043086),(612,856757874586225719177231654945),(614,972895731307700371),(615,1288077327485755424),(616,972895730905047175),(617,103915594293263),(644,1441187618913386528),(655,1504246261309030447),(667,1085468127255666827),(672,73148646198845033249505318),(677,130305953980587),(679,576522881690370096),(689,1121516718302814411),(692,8855495627750747005067),(696,13577348635934797389872),(697,8855486620552029077654),(713,188024609235026),(714,13651108582384393183287),(720,9187573055923462799541),(722,157232310493198),(725,316949224232465717916732882976),(726,106115221594269),(727,136905372541104),(733,100065692762255),(737,1080969474155085885),(738,9187559540726467076264),(743,157236001775642),(744,1932092074401251350),(754,1089971727017304233),(755,3539072),(759,4722875425365424463904),(760,8486466158039661658246),(761,213308745809960),(762,222652312666118),(763,224851335921670),(764,224853617901608),(765,986407080079843475),(766,3449143),(767,120960776151197),(769,3547451),(770,3383424),(771,216057524879400),(772,32038452888361113923944458),(773,3481873),(775,3449113),(779,3383583),(784,3547423),(786,7504788693721075031186426613301288),(787,3186983),(789,106114953126063),(794,1089972277175771305),(797,9187564043223428407462),(799,14362534027),(801,8043708236834030223382),(804,11142090152090762821673),(807,3547447),(809,70372771119130),(813,1058466322848465038),(817,38688024556625685391785998),(818,3547457),(819,4243142980910794932253),(822,1288072927291588630),(824,576509136654090295),(825,224306009833544),(826,1842034374364004401),(832,3481935),(833,3514703),(840,3449175),(841,2744448),(842,3514711),(846,4722852930459380867114),(847,6125540257300004097690147737665578),(848,3514715),(850,1044962122311065775),(852,136904768463029),(853,1121529913448865973),(856,70374851346446),(858,70370489188366),(859,1414193508939915290),(860,70370891874318),(864,3481963),(865,96768768565387),(871,3481969),(874,3416435),(875,3449203),(876,995409880751382726),(881,3449209),(882,74962293200719307437859016),(884,11806492703664302719005),(885,576519579531337754),(886,576496490458251296),(888,3408000),(889,3440768),(890,3473536),(891,73148498539319109830754438),(892,4464621008333423632416),(894,864786795631353905),(903,1116971876250738704),(909,131956025983003),(915,819750799357165583),(918,1117021362126258219),(922,14362787863),(927,91282754871981364071415822),(946,1360149213027319825),(951,1085496716705276043),(955,113813212414094),(960,508942496047685664),(966,856725237389638869256136818714),(968,113813011112078),(969,124528251687765581851271200),(971,869298094256513184),(972,2629919),(976,157236269940758),(977,1040455772025577647),(979,126458467762203),(980,576527279736946744),(981,1121528813870244013),(982,3481959),(983,4722884455657577693222),(984,576509136654090262),(985,4722884447410435317786),(986,1040449725315334286),(987,977397681265098894),(989,13824811023),(990,130304208887976),(991,11806425149669892284448),(992,3506304),(993,119859652853787),(995,96723215973956399202172960),(996,599232500292500697545736077446),(997,157236269940750),(998,1360145914559586318),(1000,113812742217870),(1001,15975425339125202829350),(1002,8486488679886492393677),(1003,4722830402015615115286),(1004,12765664862997775466522),(1005,4169319983513774276625),(1007,132505648357536),(1013,3416379),(1017,121510733422799),(1018,1040449725382910154),(1023,12766200861180407021594),(1024,10330568541176321966088),(1026,9187514494833112236232),(1029,4722830383870988599310),(1031,1121528812863414441),(1032,3547439),(1033,576490992228941846),(1035,12684959900),(1036,869290946961080477),(1038,3514655),(1043,4243021383169959215126),(1044,3416411),(1046,576523977913352218),(1047,8892384600201830457510),(1049,1085487920612253835),(1050,14026670158),(1051,106114751266862),(1052,12886179873),(1053,2744607),(1054,2951834874649145196561),(1059,396364600662294542),(1060,113813212414112),(1061,118760746262673),(1063,9664323599),(1064,1044962120432017583),(1065,1040432130981970062),(1066,10469515325),(1068,13208413754460270542886),(1070,70374851534880),(1074,126454307012635),(1075,70370891841550),(1079,70730204169238078947442826),(1080,8634058125027579117706),(1083,8486484158686758821927),(1085,103916265373852),(1087,16174973137),(1088,1918659564040838266886),(1089,1360145914492403726),(1092,120411020452000),(1094,7969930298529068359824),(1096,132505379938511),(1098,96218677321870),(1100,3416427),(1101,414381199000338454),(1103,1103514963975757970),(1104,576519580202450991),(1106,132505916866767),(1107,13577312602188029632529),(1108,129205501902912),(1109,120410483466397),(1110,136903157883037),(1111,968387733030002838),(1113,118211393167510),(1114,3449191),(1115,106115020226720),(1116,1040449725315760270),(1117,1121515067424448672),(1119,121510599155912),(1120,968388282987135177),(1123,134704738697416),(1124,14564384972),(1125,2066283055127843782678),(1128,16711885004),(1131,1121529363693240532),(1132,14832853192),(1133,9187577558973267247304),(1134,2842816),(1135,1080977169930862618),(1136,132505044336838),(1137,14497194144),(1138,136353804820640),(1140,14765596832),(1143,3506368),(1147,576511335945879578),(1148,27506161805062804009533446),(1149,222654258888719),(1151,131954280636463),(1152,136903627784342),(1153,2066283061724913516558),(1154,1080982672120594589),(1155,130307833176236),(1156,931027632500442595834974445600),(1157,1089971726882881671),(1158,8486322008206566809616),(1159,1085496168627806416),(1160,157232310493206),(1162,1040449725517127830),(1166,1085494518957400233),(1167,70370891874326),(1169,157240632016910),(1170,70374851346454),(1171,157236001505294),(1173,576491542320398358),(1178,1121529914053157037),(1179,8486475169637500305608),(1180,12322933991431280402446),(1181,9187573055923462529205),(1182,9187573047676252905653),(1183,9187577558973267239112),(1184,136903963369680),(1186,1288072928499548177),(1187,15906570445),(1188,13208413754460270772294),(1191,1121523315976364201),(1192,8560329705974331457736),(1194,70372771053594),(1195,1121530463808970968),(1199,190221686366282),(1202,8634058125577939419334),(1203,1040450275608510671),(1206,576504185160384529),(1207,1288072926284955665),(1209,157236269858833),(1211,1288149350664634382),(1212,19193585693),(1215,120410483171473),(1217,186368428949510),(1219,106115221545105),(1220,136904768585912),(1221,270239069131423758),(1222,576487143736950822),(1223,1040449725516931207),(1224,1121529914053157077),(1225,4722659247634904170513),(1226,932351236476379278),(1229,4464630030378501595162),(1234,8633900484195738050732),(1236,1666466560019808338),(1241,576523978249003034),(1247,73148498413213370851410063),(1249,1288149350664634390),(1252,10552573555734372728864),(1257,19193372694),(1259,9150666051479267508390),(1260,1040450275608289415),(1262,132505916833952),(1263,7600761190282103619606),(1265,132505916858528),(1266,1089990971021205705),(1271,1089971726278901906),(1272,9187564032779745624237),(1273,136903762043084),(1274,1121523315976560841),(1277,9187568552323835470040),(1280,101716906614956),(1283,134706416484541),(1285,10552519508133482332182),(1286,136903627743435),(1287,75264561576132710451806408),(1290,1085496168560664777),(1292,100065692762251),(1293,12765628834750780792858),(1297,8486479672687237652682),(1298,1121515068766748853),(1300,414381198463385614),(1302,1288077325875019790),(1303,34456489031063754745643026),(1305,127006881923177),(1309,1085496168627699915),(1314,1288079527045947424),(1318,133606837706953),(1320,121510196502728),(1321,1121515068766822581),(1322,1040445326933483655),(1327,1121530463137489065),(1328,12618090910408166268950),(1329,576949579437753854169768378502),(1332,995415928132460742),(1333,9187564042676088807631),(1334,1121528812863561843),(1335,74962034874235885373218976),(1347,116009685147786),(1350,27447746566),(1351,14832697501),(1352,118761216082077),(1354,1085463728873414798),(1356,932356186829086859),(1357,981904030141407378),(1358,8486322025257252274310),(1359,32039412254177976394047494),(1360,1053938531213361290),(1361,1053939081573400742),(1364,9150575971789333758112),(1365,120960172171409),(1367,106115557032093),(1376,1089998118115131558),(1377,1396179110161997846),(1380,1040432681274704047),(1382,1040432681274695830),(1385,1040455773166289031),(1386,1040455773166624934),(1390,977399330801049742),(1392,13060772240176380764199),(1393,9187577545776375972001),(1397,1121528813870399654),(1398,995414278797525149),(1399,1022436975872401546),(1401,1121517268058628256),(1405,1035947225669755014),(1408,113259361722383),(1412,576504186167099414),(1413,1540279456911474743),(1414,113260167282715),(1415,131951865233435),(1418,927847080649941007),(1421,1094503917571063974),(1424,788225053686874250),(1428,833266548525547670),(1429,1035929631335964806),(1431,15717659148622547552124937),(1432,136902151184556),(1437,121510666248348),(1445,128655277023401),(1446,132506856513737),(1447,132505916866772),(1458,1117024664621293736),(1468,8597218685024632193230),(1470,96768768655499),(1473,132505177284623),(1474,74962256293718159898493070),(1476,4746653365566915461945481910894726),(1479,100066027552795),(1481,990911229463224480),(1482,118211460300960),(1485,13208386729564038815782),(1486,128106460790951),(1493,96768767614991),(1495,1058457524674879630),(1499,126457662332999),(1509,136354877808745),(1510,1080981022718935184),(1511,16322417233370934451429382),(1512,828762948898177171),(1513,4169446095851568209937),(1519,7600851288121161212048),(1520,1058442681200779430),(1521,1085473625417834557),(1524,117661100073106),(1525,1053942371987087403),(1526,74962256293718160435437736),(1528,1121502422705234089),(1530,13872496542763753201720),(1538,1040432681274720431),(1539,114363102224523),(1540,132506722099376),(1543,136901614297260),(1544,15705260147),(1545,8486430115490425069607),(1546,14631010331),(1554,1117021357562339383),(1558,1396163716999208998),(1561,1441222253865304119),(1562,1819518574713471015),(1565,91282533493058971835424782),(1566,869298093920878737),(1570,828762948831068275),(1572,869295894964731965),(1573,932341891634380939),(1576,1040450275608486038),(1578,26105569286),(1581,132506990280849),(1582,118761148645521),(1583,118757994504337),(1586,1035948325181448397),(1590,1121529912375124149),(1591,213858702778378),(1594,120960776306895),(1595,136905372696736),(1601,136903761567889),(1602,136904030511321),(1606,136903157973152),(1609,132505916407953),(1610,132505916383377),(1613,1414189110893363247),(1614,157240296955936),(1618,1639371844329496620),(1620,136903090479249),(1623,1121528813198770333),(1625,932341891634348167),(1626,96768164479022),(1632,1117010369292337312),(1633,8634098644228005576842),(1634,1121528813870317752),(1635,981902378725490711),(1636,3948013095077217042449),(1643,74962256217145972794589328),(1647,85771570864144),(1650,136354072559643),(1652,10552465437452847923232),(1658,157244792766478),(1660,1785883),(1662,596757829619378413292138127536),(1664,8117414155483744403483),(1666,118209782145162),(1668,8117553796212875042955),(1670,15703859243),(1671,119860592492571),(1686,1040455771018895529),(1694,119856431841313),(1695,10470162465),(1696,1288079523153321998),(1699,1277985),(1700,131951865233441),(1705,85767745929258),(1714,8486466157486013087776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc196881706b1 0x5a4019872f0036 0x11da07fc01f017e 0x2b8c2ed8599173a) (w 0x7c016801b091a 0xf841db8c748213 0x1e0c241876107f2 0x2b8c2d8833d0bba)) (q (w 0x5ac38881690e4a 0x1dac2ef877505f6 0xa9c13887890212 0x17f415282bb065a) (w 0x884036814b0c36 0x5740728179029e 0x2e740168527017e 0x1cbc07f821d0036))) (q (q (w 0x4e2096c01f0066 0x1414096847f01f6 0x1dac1338691173a 0xa9c13887890212) (w 0x17f415282bb065a 0x884036814b0c36 0x5740728179029e 0x1cbc07f802d043a)) (q (w 0x7c00d80bf0066 0xcfc2cb850a81f7 0x176c2eb847f08d6 0x1e24084876b01f6) (w 0xa9c15d832d04e2 0x186c2fe8691054a 0x8840bc806d0296 0x53c07280ff043a)))) (q (q (q (w 0x7c019872f017e 0x1c9205fc15d005a 0x39407dc16903e6 0x1aa4355832f0f12) (w 0x5dc1e0815d005a 0x2fc12280650482 0x3fe019872f003e 0x1cd407dc0fb02b9)) (q (w 0xb400f801b091a 0x1c9408688268213 0x42419782fb0612 0x9040bb83c102ba) (w 0xcc39780bf048a 0xb4032848d0e6a 0x63a084c01f0036 0x18743b0868100b6))) (q (q (w 0x1dd43c189730eee 0x4243c485df0bba 0x1c4424688d10e6a 0xcc39782170492) (w 0x7c00d8b9d017e 0x16e016817901fe 0x3ea07fc1f302b9 0x1e24503832f01ca)) (q (w 0x16c63685d914a6 0x5dc1e0815d02f2 0x2fc12280650482 0xb4019872f003e) (w 0x2b54400876a80b7 0x26446f83f3024e 0x13cc007853b013a 0x1b7429c818b088a))))) (q (q (q (q (w 0x5bc2fc86250c4e 0xbe441b83050be6 0xb42de810d0d6e 0x9040bb8283044e) (w 0x89403684f5048a 0x5743c4827100b6 0x2fc124871102ae 0x194019872f003e)) (q (w 0x5dc1e085ac801f 0x2fc12280650482 0x266019872f003e 0x240c15381a5001d) (w 0x17f430786d504e2 0x1fac30e860b0c36 0x89403685a50c32 0x924388815300b6))) (q (q (w 0x264392815d017e 0x7c019872f0f12 0x2cba007c15d01ca 0x40c08281e50392) (w 0xe2c068853d0a86 0x1742d183e1053a 0xf0419784d709b6 0x186444c88d10506)) (q (w 0x144c272841f0c1e 0xcfc58d85650f06 0x1a442348153108e 0x177c3ba8d410c36) (w 0x26439282490e22 0x39402d822500da 0x1dac23f815d0b66 0x5dc0168c6d091a)))) (q (q (q (w 0x7c05f82450482 0x19400780330e5e 0x2124241876080bb 0x1e0c02e82fb064e) (w 0x1dac423833f1636 0x1dd423f848d11a2 0x1b400785df18da 0x5dc016805b044a)) (q (w 0x1c940a982450482 0x2fc12487110132 0x3e019872f003e 0xb435585c518d9) (w 0x914032824102ee 0xcc397801f017e 0x1aa40bb405b801e 0xb424985330482))) (q (q (w 0x1cbc00f80bf048a 0x176032800f0066 0x359406b87d50ee9 0x1dac02e832f09b6) (w 0xb423f848d11a2 0x1c940a982410782 0x2fc12487110132 0x194019872f003e)) (q (w 0x17602d8789001e 0x9041e085db0059 0xcc397801f017e 0x31d204ec05d00ca) (w 0x1f6c2f087611676 0x111427384f90f06 0x1adc18285f90dba 0x5fc41b87eb0daa)))))) (q (q (q (q (q (w 0x274c08680ff0c32 0x1c4401685bd04e2 0x1c940bb82830492 0x16c3c4877d0132) (w 0x274299833900ba 0x2fc120800f048a 0x39400f80330e5e 0x1e22007c06502ba)) (q (w 0xb400f8c6d0166 0x1c94189815d01ca 0x7b400f832702d2 0xc40f5405b801e) (w 0xf0402d8333048a 0x7c019872f03da 0x8b44e94031801e 0x16e00781c104e2))) (q (q (w 0xcb40f58c6d0f12 0x3940b4872517e2 0xb4018800f068a 0x57400f80330e5e) (w 0xe4c2b6805e80bb 0x3442a1853f020e 0x10bc289845f09ca 0x10fc2d8800b11b6)) (q (w 0x4841ff83dd1966 0x1dd40368bd30ec2 0x5ac38885df0446 0x8a413781cd0652) (w 0x182c30d860f1132 0xaec46581790c3a 0x1e1c02d8789029e 0x57407289d30c32)))) (q (q (q (w 0x7040e78783021a 0xc41a281690e4a 0x1741e0801f005a 0xfac019872f001e) (w 0x177c3ff405f89ba 0x12c402d87891052 0x3944e9861900be 0x5a4392810d02ba)) (q (w 0xd1402e83c1039e 0x1cbc0168031001e 0x9a2032c01f0066 0x37204cc17f030e) (w 0x128c04980cf08b6 0xe4c20b80990efa 0x1dd408f8a290286 0x88c00585df00da))) (q (q (w 0x12c426c80651966 0x1e24133817900be 0x43402d82291196 0x7740e681cf0f06) (w 0xaec1e082e10652 0x5a439280e500ba 0x5740188345029e 0x7c019872f0036)) (q (w 0xc600781c1005a 0xccc19881ed1661 0x7c125800f005a 0x17606080330e5e) (w 0xb2018c02d0062 0x161c012405d80ba 0x5a46a94025805a 0x704196833305f6))))) (q (q (q (q (w 0x17e00f876b001e 0x1dd4053860f0161 0x25e42ef838b0c36 0x136c39287110792) (w 0x53c0b4816b09ae 0x7b40f781f10f2e 0xaec1e082e103ba 0x234407283ab00be)) (q (w 0x11fc007802d02ba 0x9400f876b0062 0xbec1848d52804b 0x7c3b5800f0382) (w 0x7642b2804680cb 0xd1426b84db0bba 0x9040bb88d100ca 0xcc397824b048a))) (q (q (w 0xc4007802d003e 0xc4016848d004a 0x5a43338724804b 0xb840f68797029e) (w 0x1dac02f82bb0782 0x7c02e815d091a 0x1e24018800f005a 0x16c392400f804a)) (q (w 0x574012878902d2 0xc4246876b0416 0xcba012c01f005a 0x9140bb802500ca) (w 0xc424682410782 0x1cbc007824b005a 0x179c007c01f0066 0x1bb2012c64f003f)))) (q (q (q (w 0x3c3a585c302aa 0x7842d08176805b 0x3c04086b88063 0x1d2a023c7610067) (w 0x3c3e0405b85a6 0x17e007854e80bb 0x106a032c00f12d9 0x4541d14099867e)) (q (w 0x29e1218be0813b 0x2c61cf84bf1a11 0x20b413882091025 0x10c43c440b3801e) (w 0x3062d48788817f 0x1e22068c58709e5 0x165c3c440d78b4e 0x3ee007832081bb))) (q (q (w 0x172a07fc5870875 0x10bc3c44103801e 0x41e2c38438820b 0x1e22084c5870879) (w 0x3c2b74115886a 0x49e2d88788823f 0xc72096c27d0f11 0x3c2ba4139801e)) (q (w 0x54e00788668287 0x227a0aec00f0cc5 0x161c46b41738b0e 0x5fe007892a82eb) (w 0x1e220c3c00f0ce1 0x3c302418f9322 0x69e00786f28343 0x1bd20dec00f0de1))))))) (q (q (q (q (q (q (w 0x3c48f41c9801e 0x7762c389fa839f 0x27920f1c58706f9 0x161c07e41e58b0e) (w 0x7be526878881fb 0x283a0f9c58713dd 0x161c4df41f98b0e 0x82600787ae83f7)) (q (w 0x30ca105c00f0ca5 0x3c4504215801e 0x8a600786ec842f 0x2c22116c00f1319) (w 0x3c4aa4235801e 0x93e00789928483 0x1ea2128c00f1365 0x3c4ef4267801e))) (q (q (w 0x9ae2c3863484d3 0x1e22136c5870a81 0x161c37b426f8786 0xa0e007892484fb) (w 0x1f22066c5870199 0x161c155429b8b0e 0x5960b28788853b 0x1f1a151c00f1015)) (q (w 0x3c47b42ab801e 0xb0e0078642857b 0x5a14cc5870531 0x3c3d94017801e) (w 0x75600781d485a7 0x1082170c5870bc9 0x31b43c442e3801e 0x586007816085f3)))) (q (q (q (w 0x2172181c00f1059 0x3c3744305801e 0xc2e00785aa8613 0x1e2218ec00f0fad) (w 0x3c1c4431f8d56 0xc96007869c8643 0x1ec2193c00f0d69 0x24ec3c44329801e)) (q (w 0x67e007819e865b 0x1e2219ac9350f11 0x7f43c44339927a 0x4a6007812883fb) (w 0x12da088c00f0221 0x3c3754341801e 0xd4e00786b0868b 0x1e22051c00f0145))) (q (q (w 0xb5c3c4417182e2 0xa4e007829285af 0x76a0bec58702f9 0x3c2f741db801e) (w 0xb96172878886b3 0xb1a1b0c5871215 0x3c1af42c7801e 0x2ee00780ba86bf)) (q (w 0x1e22062c0c50f11 0x3c1fa436387de 0xc66007831886e7 0x2b021bec00f0d25) (w 0x3c22343818b0e 0xc60188788801f 0x3fa1c4c6fd0981 0x20a40de40ff979a))))) (q (q (q (q (w 0xe3e138817e837b 0x1b0429f84e70ef9 0xe4e0e085550392 0x159c257833b020d) (w 0x240f88549120e 0xe4c3c1433b80a2 0xefc5f643938a92 0x7cc23987bd0af2)) (q (w 0x1a943d1829d0446 0x13400480d1032e 0x1362a481f103ae 0xa8417982bb17c5) (w 0xea21d1c64f0c06 0x1432109caeb0426 0x1f4c00f437586ea 0xea63a0878b04e2))) (q (q (w 0x1d4413883a3003d 0x2df40bc83a90e82 0x13410983750af2 0x70460885650676) (w 0x75c1c980d10a96 0xa9a026c54903e2 0x7620ebc27101e2 0x1360f88549009a)) (q (w 0x15543c183250ec1 0xfb43ba85490382 0x13bc19c404d809a 0x82438e41d9865a) (w 0x145c5cd41f18e3e 0xc9613883448427 0x317a19dc07f0299 0xfb439b437582ce)))) (q (q (q (w 0x5a45c985fe8727 0x13141ff8b948747 0xe8e0b483a3151e 0xe4a1d4caed09bd) (w 0xac445643938232 0x12f40b242b182d2 0xeb63d681c88757 0xc9a1dbc1cd1895)) (q (w 0x8bc10740b38166 0x4fc63785f302f6 0xc1c0f3820c845f 0x16420f3c2ef0512) (w 0x70c183c4e9186a 0x19740f382f3042e 0x60c0c085f50d5a 0xa9c08b813d0226))) (q (q (w 0x204413880b302fe 0x1b5c00f86030c9e 0x2b842c841e7834e 0x1ab4144828d0542) (w 0x70c0e285f5045e 0x4ec1a282510606 0x1b5c0f380ef01d6 0x7c0d388110c9e)) (q (w 0x14443a3413b84e2 0x14541c4893909ee 0x17402f88110d06 0x1ca42b580af003e) (w 0x24e20f3c70107e2 0x9c42064217867e 0x4e616081388513 0x1d42146c5d100b9)))))) (q (q (q (q (q (w 0xaec62242a190aa 0x3d607a83608607 0xa2615d82fb0511 0x193c128834b1585) (w 0x59c1ea434b803e 0xefe69f814a8713 0x31c1f480830015 0x138a1e0c47109a2)) (q (w 0x37c0a9814f0242 0x54a1e1c06d08e2 0xd1a1e4c06d01be 0x10c1e4814f0266) (w 0x11441e0801b0096 0x31c00583c3089a 0x54a1a3c47109a2 0xd1c1f443c180e6))) (q (q (w 0xdee08c837a868f 0x2c1cf8707015a 0x9fc20b83c10716 0x11c426883470036) (w 0x1e821e0c0df018e 0xf0e383837b86f6 0x4821e4c01b11b9 0x3054258813708a2)) (q (w 0xf2420b84a10936 0xb3403882c6826f 0x188407d814b028e 0x1d1417f801f0cca) (w 0x6c13f82fb026e 0x6c13f80a280e3 0xf0c1f3804900e2 0x1540298221044e)))) (q (q (q (w 0x11c4268800b073e 0x9fc1e0872f018e 0x105c1a3838b0036 0x13c005404981be) (w 0x11c426880c70092 0x13440054049868e 0x1f42027c0c708e2 0x12602780490106)) (q (w 0x1a4423484050149 0x48c3978153034e 0x84045876b0cb6 0x105c06f80f9000e) (w 0x1372027c049018e 0x101426e4053872e 0x1cbc02e881d015a 0x1c4186812280e3))) (q (q (w 0x10dc54d80df01f2 0x12402780c70212 0xfa2024c29102b2 0x2fa2027c15300da) (w 0x126063804908ea 0x34343b240718126 0x484029408b8f0e 0x1841f140538852)) (q (w 0x31c2dd805310de 0x1c423a84710092 0x8402480f680a7 0x3241f44061818e) (w 0x28e5778ad48127 0x9dc0c681590555 0x3a064c40307d6 0x32426f85ff029e))))) (q (q (q (q (w 0x24fc0d086610d9a 0x113c049872f0146 0x1014090840314a2 0xf9c1f4877707fe) (w 0x2a1c02980610cb6 0x11d4238804901be 0x31c0248a1900e2 0xc3427780c08093)) (q (w 0x1cbc580832680a7 0x1c60b488e280c3 0xdfa049c27107d9 0x2d2c0bb40a381d2) (w 0x109a060c8b70666 0xa3422080bd1306 0xe403f8349063a 0x2bea05ec153039e))) (q (q (w 0x206406040c788de 0x259c0248c508183 0xb8a074c9f30193 0x123406440f782b6) (w 0x4261dd88c881f3 0x1eda09bc37d07ad 0x6361ad80c9090e 0x25020aec0e702b9)) (q (w 0x173c3a942778816 0x1d5c4a287088557 0x3de11e80f6868f 0xdf60a4879901f5) (w 0x1daa055c3850155 0xdfe19f835b030e 0x351c0ab812f0e21 0xe5e06f87b4870b)))) (q (q (q (w 0x7a1ddc5170205 0x2f4462243c18c42 0xf2646484768787 0xf3628f868311dd) (w 0x90440e82050b49 0x170c390805d005a 0x54a016c74b02aa 0x1784068415581ce)) (q (w 0xf4e17d82f2840b 0x50610e81410655 0x2521eac0e70505 0x1a441d784690902) (w 0x39c30d889b06f6 0x16e3b8841d00b6 0x305204ac0e5039d 0x32bc63b4125824a))) (q (q (w 0x1a60348aa286f7 0xf92172c40305c9 0xf042d243d7880a 0xbbc10643c18e2a) (w 0x5241edc50905df 0x7c40e86651022 0xd5c12f43ef91de 0x2df42bd83e487e7)) (q (w 0xfd60cb80890d4a 0x1f321ffc39f0721 0x20443a88231012e 0xfd4397801b003e) (w 0xfb40688783073e 0xfd620b828c812f 0x25e41980970e21 0x9fc0a580df03f5)))))))) (q (q (q (q (q (q (q (w 0x1b4044805d103a 0x20cc1f6801b0012 0x25e2f083ff012e 0x89c0bc822904d9) (w 0x1b0c112833f0ad2 0x6c1cf8a9910a6 0x12c028809707da 0x25c3c0802c84db)) (q (w 0xa84136872f0216 0x17843a4440b8036 0x1cbc205801b03b6 0x42c00d82a104da) (w 0xf02136c01b1072 0x1c321e0c01b0f02 0xf043a5872102c2 0x20c044872f015e))) (q (q (w 0xa84159809700da 0x1e043a841618036 0x2df21e0c01b0542 0x2e144a781cd04ca) (w 0x102e00d8853032e 0x99600d82e104c9 0x7c4170c10d0481 0x7341328b7d02f2)) (q (w 0x312a0e6c33f0382 0x73402b889503ea 0x6c1cf8a990816 0x15e1f685e101a2) (w 0x1cbc1e081290e95 0xa84159809700ae 0x15e13681610036 0x58402b839f07ad)))) (q (q (q (w 0xe7c00285f080af 0x31c2148c748253 0x12406681970252 0x2a643c880b1097e) (w 0xfb41cf80050112 0xd541e440c780ae 0x9f20b0c0b1066e 0xfb400281610092)) (q (w 0x4a431f81fa839b 0x4a61f68009039a 0x27d41f08b650a15 0x20c39f41cd86ae) (w 0xc2c39641f180da 0x2bc3a8822d02b2 0x17541ba83eb0e5e 0xf9419f850708ce))) (q (q (w 0x112c0bc81f107d2 0x1240838173019a 0x20440e680b1082e 0x1e1c02e801f0d2a) (w 0x1dac2f080d1053a 0xfb400d839f0012 0x15c06381290e5e 0x112c0904097812e)) (q (w 0x25c06487f502c2 0xe7c02b80c70252 0x8a4128873080af 0x140288a9c812f) (w 0x15c044839f1172 0x48421484ae80a3 0x2241f2879111b2 0x25a028c051073e))))) (q (q (q (q (w 0x46c08588390542 0x1b0c113805707da 0x34fc39a81ce812f 0x46c36180970492) (w 0x25e02880570216 0x30f445b80c10625 0x1cd41fa40b18492 0xcfc3c888d9095e)) (q (w 0x2241cf80971532 0x14602b80510ed6 0xfa419f87350519 0x12bc20b84290ed6) (w 0x25e1cf80570972 0xe7c04b812107c9 0xac42288aa8812f 0x9fc25781330bfe))) (q (q (w 0x10c041839f097a 0x20c69f814f012e 0x1fcc1f94043812e 0x41a063c05111b2) (w 0x12f469f40cd8896 0x12bc25284e0820f 0xe7c0a78043020e 0x13a021c0970106)) (q (w 0x204461d80af077a 0x4840ce8429003e 0x15c00283dd0806 0x20c03680510e5e) (w 0x3442578043012e 0x10e1cf83ed0bc2 0x97c26e846f0199 0x2425783ed0086)))) (q (q (q (w 0x2ba004c051073e 0x243c1df8c3b077a 0x7c1bc881d1022 0x1cbc2f08a6900ba) (w 0x12f4041806d00a2 0x31c02b87f311b2 0x1fcc46080970012 0x261cf800911b2)) (q (w 0x10e004804b07fd 0x73c07280570e81 0x2ca027c0090216 0x1dc117408381e2) (w 0xc9461d871f0456 0x204430180b3027e 0x1d046a483ed003e 0xdc2f08043009e))) (q (q (w 0x42c028872f00ae 0x34fa01bc0090236 0x12c1f2811b080a 0x73a021c39f0012) (w 0x10c085874101e2 0xe7c01b88b90ed6 0x2602b80090096 0xde27780d7131d)) (q (w 0x18ea021caa10e5d 0xeb45cd404b832e 0x6b417e81d4809f 0x17c17182290d9a) (w 0x20d41bb40518342 0xd4c3ba40578796 0x6c3a8815900bf 0x6a40ef8a2e80ef)))))) (q (q (q (q (q (w 0xd0405d81110416 0x59c39282a10452 0x1b41c880570716 0x1dd42b5829f00ee) (w 0x6c3a8815919f2 0xda450688ae80af 0x7bc1c883e70dca 0x1d8441a806d0246)) (q (w 0x1e844a2814901be 0x6c3a88cf902b6 0x17440e87750ad6 0x53c061878a80ef) (w 0x278c23f84db091a 0x25e2b5816506c6 0x1daa03bc30d00ed 0x13fc02b8097176e))) (q (q (w 0x20bc2c181790a2a 0x724209824d0f5a 0x1d4403b87110342 0x1de186877d0036) (w 0x53c4f181b70ed5 0x6f44af805f0962 0x6c3b0808f0102 0x1dc39787830eea)) (q (w 0x1c4204bccf9061a 0x25c02b827f1992 0x1e0c3ba801b0ea2 0x15e03b872f061a) (w 0x1d1c3a580d30e01 0x25e141877280ef 0x86186802106c1 0x30e1118a01056d)))) (q (q (q (w 0x30c5948195056d 0x65401080051642 0x51c16682c68187 0xa4411482e305fe) (w 0x68400f86610c42 0x37c1118227001a 0x360ca80210186 0x3600681590521)) (q (w 0xbd2010cb0f0059 0x1822016c2f3007e 0x71c3a4403b8076 0x30e162875e807f) (w 0x9244c38b2b0445 0xd2409b40c78036 0x35e15d82e2819b 0x1cba088c28f1599))) (q (q (w 0x66c569411b90a2 0x4ce00b801e8253 0x220209bc25b078d 0x2a3a09fc1c3038a) (w 0x1fd4157414783ca 0x123406c88bf04ae 0x1f7c4f1834f0916 0x178438340d98806)) (q (w 0x704036898b0232 0x206410e8aa30446 0x91419981b105f6 0x23ec0b74161955e) (w 0x1d0418a813a82e7 0x6d4112413b8036 0x51c0b241958446 0x51e46483a909be))))) (q (q (q (q (w 0x14a0cdc83b0a3d 0x12423b4053824e 0x1cba024c8b306aa 0x9343974127810e) (w 0x51e0a38b94833b 0x11f2099c2330265 0x99a0d6c47b15ba 0xa9a0d8c1791466)) (q (w 0x54c327806d0396 0x6a432441b5803e 0x6de121872e8353 0x25e24280e7012d) (w 0x40a0dec2ff0d3d 0x29843ba41038dc6 0x40c30d41c58d2e 0x43c39741038a2a))) (q (q (w 0x62c2fa8630821f 0x6d40bc842a8397 0x75614e8bec839b 0x5c380821703cd) (w 0x5e402e8683043e 0x204439780af041e 0x29143a04017803e 0x2b320f3c77503cb)) (q (w 0xb6c10741ef832a 0xd43b641f18422 0x65c08881ee806b 0x52406f806d0223) (w 0x7be02e881d039e 0xa414141f58232 0x1b4397811103f7 0xa0c1a9803301be)))) (q (q (q (w 0x11fc264420f8232 0x138c41486950962 0x104c04f805d09c2 0x53c1c2876b04fe) (w 0x28545474211841e 0x20e420984e109c6 0xc34107814f04fe 0x59c1a7420f8422)) (q (w 0x5643a241678826 0x83e10787748423 0xe5a033c06703e5 0xe543ec41f380da) (w 0x1ed43b582d301da 0x37c036807900fa 0x17414183530d42 0xe740c640798232))) (q (q (w 0x11c397407d8806 0x11e1078d0f03de 0x14e40fa80790e5d 0x2772023c047041e) (w 0x91c243807d0946 0x11c608407d8806 0xa0c0f98352808f 0x7cc0f3876a83e7)) (q (w 0x11c02e881d0ec2 0x23ec3224047841e 0x1b644b241f384ea 0x85e107876083eb) (w 0x2c04483a710a5 0xdc15a421d8246 0x9740468d0505d2 0x97c66181af0142))))))) (q (q (q (q (q (q (w 0x63403e89e319fa 0x7f41ad830d0806 0xd6c0fe821d05ae 0xde0238217061a) (w 0xde01b83d50ed5 0x1b4080822706f9 0xc34201818d19fa 0x40c18d407d8232)) (q (w 0x100c47081011476 0xc3403e87310e9e 0x11c064835b08fe 0x742023c037042e) (w 0x1d443c581e70c2e 0x100c02380370ed6 0x56401bc775042e 0x1384258899a808f))) (q (q (w 0x53c02387c30e9e 0x101c10883850ed6 0xdc107825304fe 0x53c1868a6e808f) (w 0x11c13f8407070a 0xde107803704a6 0xcc023c1ef0e5d 0xaaa046c11900fb)) (q (w 0x7bc3978b01025e 0x207433283670322 0x46402e801f06a6 0x7ec01b808d0eb6) (w 0x3274088408d8eea 0xdf4330806d0c2e 0x1a7a081c11901f6 0x1e416482ff038e)))) (q (q (q (w 0x1cbc3df83a50466 0x7c0f786651022 0x46414f83cb09ea 0xdc04687870f16) (w 0xd6c08440798eea 0x7943b540c98192 0xd4c310806d031a 0x1e4084c08d003e)) (q (w 0x74607b8770835f 0x1f443b5833f07b1 0x7443838087031a 0x1cdc16086f90e5e) (w 0x1e40d787730ee2 0x1e60ac8037011a 0x1f4310831b0e61 0x1f0c3a28743003e))) (q (q (w 0x3c40c6876a80fb 0x1cc41a9828300da 0x1d1403e8291035f 0x17434a859280fb) (w 0x1d141c2876b083a 0x1e603c874f00fa 0x2a8203ec0e50e75 0x5ca0e8c1110c7e)) (q (w 0x1b40c6876b01da 0xa0c16482cf05fe 0xd643c0823307de 0x4643c581ef0e5e) (w 0x1dd404680370f0e 0x1ed2084c10902e7 0x37c6638707010e 0x1be41e780f70e5e))))) (q (q (q (q (w 0x1dcc3b887370582 0xdc04681730212 0x286c3468162806f 0x3c403e85f70f1a) (w 0x1fc03d830d01d6 0x1741a982830d42 0x1e43a182910e62 0x1e601b87c30e8a)) (q (w 0xa4203ec06d0319 0x1d1403c81af006e 0x65c0e84037806e 0x1d440ac803680f3) (w 0x65c0338110806f 0x8c4168815c80cf 0x2365c184130e06 0x9fa075c5e1006d))) (q (q (w 0x248a084c14f1926 0x2b2439787610102 0xd0440e82270576 0x576150805d0452) (w 0x2a0b1c7a30e5d 0x52a0b9c1970786 0xbc415340ef81de 0xdc25e815c835f)) (q (w 0x2c204872e82bb 0x11e406f814b1706 0x13742fd8b4f0852 0x11fc26d890883a3) (w 0xb8c11389e303a2 0x1984068812905a2 0x17440e81a10dc2 0x2e0c140872e8253)))) (q (q (q (w 0x23439741d180da 0x37c2318067026a 0x15dc2bd81d102a6 0x11fc26e83eb0826) (w 0x99a046c05d0d06 0x254428a808d05a2 0x2d340ae81290ed6 0xdc07580d10f16)) (q (w 0x4a60408132811b 0x52c134812f1601 0x2c020aec05d103a 0x20740a582690712) (w 0x23fc1ed41d180ba 0x75439787bb0292 0x198440e8811011a 0x3440d0805d003e))) (q (q (w 0xdc1f6829101d6 0x4262088108811b 0x4f404081930631 0x64e00f881103e2) (w 0x7960bc829d13ad 0x3440ea872f0326 0x1d240f288828327 0x1cbc4088193162a)) (q (w 0x34408481d5003e 0xfb404680eb006e 0x11fc3c9408d806e 0x229420181a10f16) (w 0x2340758b4d11b2 0x1c42084c751006e 0x64e00f88110116 0xa840c9840512fd)))))) (q (q (q (q (q (w 0x1cbc01b87870f02 0x3ac04680d103aa 0x1c42075c7510212 0x12f40ad84e1080a) (w 0x3ac148814f0566 0xdc1f6808d006e 0x404072838e811b 0xdc1f6808d0e82)) (q (w 0x23618082e0806f 0x5e410380d7056d 0x22d40d6833f10b2 0x2a7a06bc06d034e) (w 0xb4c06580ed075e 0x329419040cb8022 0x1b7422282eb0a7e 0xbf417f85f90d92))) (q (q (w 0x13a075c1a70dae 0xb8c07581ab0346 0x17d2027c4e70682 0x5241908011007a) (w 0x9cc17682eb039e 0x17e40b786dd088a 0x17440e82fd05fe 0x52201ec1a70dae)) (q (w 0x38416385f500de 0x17cc11f832301c6 0x11fc1ba406f82de 0x8e413380e18e22) (w 0x59c38840e38a3a 0x89c071806f0526 0xbf417f82d105c6 0x684330856b0542)))) (q (q (q (w 0xd02037c05d103a 0x1be03780e385a2 0x1df2075c0e51585 0x1be3c5803700de) (w 0x15c40a181e906c9 0x145c16482cf062e 0x23401d85a481db 0x38201dc05d103a)) (q (w 0xa84076842301ee 0x1e1c3be81a10d9a 0xdc3c580e30a72 0x22c1fb40e180de) (w 0x155c1b681890066 0x50c343862f18aa 0x17e430385f30ae2 0x1b3416082cf062e))) (q (q (w 0x1e1c00f88110342 0xbfc17e80190f06 0x9542ab811e8067 0x11241b786728117) (w 0xb8c2118bf50cea 0x68437082fd0066 0x1e0c27389490426 0x1e1c0d388b50efa)) (q (w 0xb3c11b8bce8067 0x8a409c87810592 0x6404580330682 0x1e0c27382131292) (w 0x1df43c38bcb01c2 0x198436688b51132 0xdc0d081a7013e 0xce3a8806f0f16))))) (q (q (q (q (w 0x1be01983ed19f1 0x1daa045c2bb033d 0x260c21240db81b6 0x23c02080bb0886) (w 0x1ec1868783005e 0x1dd41a980110ec2 0x11840e7805d0d42 0x37c3ba835301ae)) (q (w 0x15c3c3877d039e 0xdc019806f0f16 0xa402e881d01b6 0xcc1f6806f039e) (w 0xbe091872e8023 0x1d42019c08b0681 0x1b40a640118022 0xde19f846507ce))) (q (q (w 0xd24066849908d9 0x1d440ac80108083 0xc616e80308023 0x772037c07f01dd) (w 0x24da03fc17d091e 0x29b2045c4290912 0xb7c13540bb891e 0x236c20b89a8819b)) (q (w 0xc1402c40d7926e 0x1660d385fd01d6 0x270c0b48071028d 0xaec4c3407181ca) (w 0x69c2fe82c31586 0x3c4505872f01b7 0x1643a040e18ed6 0x4bc16140598036)))) (q (q (q (w 0x17440e80e51386 0x3b605882c281c7 0x282c0b4872f1032 0x1740e7881d182a) (w 0xc34071876b01e2 0x16600d874100b2 0x44c071c1a50395 0x73c56182a700f6)) (q (w 0x13d4072815d02a6 0x1bc0d385fd04e2 0x17fa037c05d103a 0x3940e78b0d097a) (w 0x1bc06180ea80f7 0x30a075c1a70bfa 0xc317818b046a 0x44c0eb8013034a))) (q (q (w 0x54c0e785fd0072 0x3c4138817f034e 0xe27a80eb0ed6 0x4e26f884b11b1) (w 0xe00d80030e81 0xfb2009c16b0025 0x1c2001c0590006 0x20740708059891a)) (q (w 0x1c604d800300ba 0x5a4397809101d9 0x28b44e18a0b00da 0x207402c876b01e2) (w 0x1c4186800300ba 0xfb402cc01b0e82 0x1234037807a80e3 0x1be03880590006))))))))) (q (q (q (q (q (q (q (q (w 0x7441348c831601 0x9c40e681d680f7 0x1dac07881a70bfa 0x1ec39785e101a2) (w 0x1bc3b580f1145a 0x164001805d103a 0xe00d874100e2 0x2b0c08980e3054d)) (q (w 0xd4c013405984e2 0x37c3da806d0036 0x1be00180f10ed6 0x2dc00580230701) (w 0xd6c3da806f0012 0xc06f80f10ed6 0x106c00a80588047 0x69c2fe805d0d2a))) (q (q (w 0xcfc3e840158072 0x1dac00a80ad0836 0x207434a806d031a 0x13d402e8153039e) (w 0x54a00ac0230006 0x1be001803980fa 0x1784038c2710369 0x8c00a80030012)) (q (w 0x11fc00980a480f7 0xdfc3e8871080fb 0x1b4039807d014b 0x54037800302a6) (w 0x5603d872f0046 0x1ed403687cb004d 0x1be06f80f10ed6 0x6c03782b11385)))) (q (q (q (w 0x5402e881d0006 0x3c038872e80f7 0x2415888d91556 0x1ec2f080d113ea) (w 0x26c00180150046 0x295454c800a802b 0xee4000838b0e5e 0x1cec0368417022a)) (q (w 0xc343da89150e6e 0x37c1de835b07da 0x6c00a800309ea 0x41c981ce8003) (w 0xfb2000c01b002a 0xdfc0d84015802a 0x17f424280a3058a 0xc1418773034e))) (q (q (w 0x43b580f1002a 0x407280388047 0x3052011c0030046 0x3c401cc1cf0562) (w 0x8c00080030ed6 0x20740374071802a 0x1ddc036805d02a6 0x400a835b01d2)) (q (w 0xc01180710036 0xe242875e8003 0x56201816914dd 0xb14561864f0389) (w 0x8e3b980f1090a 0xdfa037c1690181 0x1c6289888908fe 0xcbc17d8c9b1849))))) (q (q (q (q (w 0x53c1388ac30576 0x180c0d385fd01e2 0x1d041c2876b003e 0x1784397801b0002) (w 0x6e45578c1480f7 0x143c199832f0696 0xaec0eb8179029e 0x3c40d385fd1586)) (q (w 0x43a083850ed6 0x1a5404c407d8036 0x49409d409980ba 0x13942ca87710166) (w 0x1b5c078809900fa 0x1d041c2876b034e 0x1cbc03d801b0002 0x222446c8af280f7))) (q (q (w 0x1ec000814f003a 0xac460a808280fb 0x1dac397807b00fa 0x6c0008741070a) (w 0x75c0bc807080f7 0x1d040a781a70bfa 0x8141c2876b0036 0x261c69e40718002)) (q (w 0x2b0c1a582bb0232 0x17f403d80f1029e 0xe143b58071034e 0x1c600d80010e82) (w 0x83203dc0871329 0x1f600f8811027e 0x89c10183d30655 0x13a414585908107)))) (q (q (q (w 0x1abc04187cd00fa 0x75c0c0817b151a 0x1b5c40886030576 0x5fc09e81130bfa) (w 0x9c405981a7003e 0x1d04078814f09ea 0x41c2876b0036 0x4c642834280fb)) (q (w 0x4d455787168027 0xca423f84e307d6 0xccc1978019048a 0x45c15d81d700b2) (w 0x1a0c2fe813d021a 0x1740d3834b02fe 0xe143b580f1029e 0x6c3a082710e5e))) (q (q (w 0x138447484148033 0x427a801880b3 0xc1a00cc07d00e2 0x2a340e185f50d5e) (w 0x326c01682f30226 0x69c36b827104a2 0xb60c0801f0c06 0xb4059813d05dd)) (q (w 0x180c408814f0106 0x3c40bf82bb003e 0x69c2fe81d704e2 0x6c3a083850ed6) (w 0x1cbc1258140805b 0xaec0eb8179005a 0x7c0bf85fd0c06 0x1dac078814f034e)))))) (q (q (q (q (q (w 0x6c3a08271070a 0x6600c800109ea 0x19b43b0407187da 0x17440e80f119f2) (w 0x50203ec3850ed6 0x5fc15382bb02f2 0x7c30181a70bfa 0x21e15d8c488107)) (q (w 0x5e40e082a505ee 0xc9c03682230442 0x69c2fe80f1029e 0xe143b5801f0c06) (w 0x317204cc01b0e82 0x1cc052871108fe 0x53c67c832700da 0xe143b5874101e2))) (q (q (w 0x6400083ed0e5e 0x1c403e409b8036 0x43a0872f0136 0x55c0b040718036) (w 0x1dac00d874101e2 0x4c204dc14f070a 0x5dc5508225052e 0xc9c616806d02f2)) (q (w 0x34f419781190576 0x206412282490136 0xfb4078814f00de 0x1dac0d385fd0032) (w 0x6c0008741070a 0x30f426980b080df 0x1bc60a8d3f064e 0x3c40a7807107da)))) (q (q (q (w 0xe143b5801b0e82 0x6418680190002 0xb40c181d68003 0x6c1c2876b0e82) (w 0xb6078834a8033 0x1be11a8c13054d 0x46443b8027054d 0x69c2fe872f0036)) (q (w 0xb2013c2710002 0x9400c40718216 0x6bc15140258e5e 0x21c15240a38306) (w 0x88c0e081790482 0x21e0d385fd0442 0x2e414381f30291 0xd140ed81cf103a))) (q (q (w 0x2eac15340a580ba 0x2b60d385fd02a6 0x3c40a7824b0105 0x6c3a083850ed6) (w 0x6c3a08271004a 0x20e00d8028804b 0x20c0e783a31829 0xa0c01140b18bc2)) (q (w 0x1784058876b0072 0x8e00d87410106 0x1e9c672809707a1 0xc3201cc1cf0e36) (w 0x6fc37d40238046 0xbec19781690e2e 0x5e411281c105e6 0x2b0c15382490576))))) (q (q (q (q (w 0x17440e8271015a 0x7c30181a70bfa 0x54c03681cf021a 0x7fc06d8026812f) (w 0x20c2f0801b039e 0x2f43b540ad8046 0x30543d38d0f025e 0x40e782830586)) (q (w 0x8c04185e1015a 0x30c00183ba8047 0xe3ad87570ebe 0x464013807b1a79) (w 0x8c00d8741029e 0x3c40a785e10696 0x8c3a083850ed6 0xac68740278036))) (q (q (w 0xb44c3813d0232 0x2b0c00c82bb0e5e 0x7c341864f0bc2 0x40a7802700ba) (w 0x1d041c2876b01e2 0x8c012801b0046 0x106447c4023861a 0x12c419d82bd12be)) (q (w 0x16408c809d06d6 0x239469e800319ae 0xe143b580f1029e 0x1743508695103a) (w 0xd2013c1a10dc2 0xdd4001847f063a 0x1b8402e881d01e2 0xe1a015c12b0342)))) (q (q (q (w 0xd622b81cf0216 0x2403d80e507f2 0x12f427084df0242 0x244034409d82d2) (w 0x39404b83ec80d3 0x6c3a0809d0123 0x1ee0b5807a812f 0x8c07280930369)) (q (w 0x27600d87410012 0x116403440918122 0x1b42078249018e 0x24439987130b4a) (w 0x17440e8097013a 0x1a600d80230002 0x206422b809b0089 0x41c2708d3f0242))) (q (q (w 0x53c03d888918ca 0xa241f64045870a 0x193c4c38c3d0492 0x1c41f6407b8c06) (w 0x1ec02c83b5095e 0x138423f8b0b082e 0x17434a801f09be 0x4c12483c680b3)) (q (w 0x11402c84bd1a7e 0x53c1c2876b0e82 0x4e000801b00d2 0x2aac47280350929) (w 0xea41d180e511d2 0x1d040b484bd0562 0x265201ac0090036 0xa40a9800f00da))))))) (q (q (q (q (q (q (w 0x1bfa014c0350036 0x39439e8beb0eca 0xd4014816b001e 0x6c011801f1022) (w 0x1c42014c0130e5e 0x28c432404582ae 0x1f444bf803700da 0x2c2c19f8045080a)) (q (w 0x2224078847f030e 0x53c1c2876b0e82 0x17434a881d0052 0x400d801f0c9e) (w 0x1ba014c0130e5e 0x7c32780e50126 0x4c39780010036 0xa600d87410052))) (q (q (w 0x1cbc014801907d9 0x4e00f864f0026 0x2aac25d80ab11b1 0x1b40b5840518ba) (w 0xd40048153001e 0x33041c1890e801f 0x364444834d09c2 0x8640cc40198806)) (q (w 0x92c4178c090766 0x100c01180010036 0x1c4c39385a48053 0x100c455800f01ca) (w 0x2074397801902d6 0x8c009802900ba 0x640b58d3f0036 0x4c01184031156)))) (q (q (q (w 0x1c3c03280c2801f 0x32541f68025071e 0x5a425e837b01ca 0x3c009801b0e82) (w 0x9612583c68033 0x2c040728b8f0291 0x4dc012872f04d2 0x17440e8013069a)) (q (w 0x9600c801b001e 0x73c58681bf19bd 0x1cca014c05d103a 0x5ac01480e508b2) (w 0x3c02e881d004a 0x4da007c0190036 0x3c0a78d3f069a 0x29ba007c0130032))) (q (q (w 0x2a72009c169080a 0x6c43883a7000a 0x243438782a4800b 0x1b4002872f00e6) (w 0x4c69e8119064e 0x61c327833f0072 0x39423f876b003e 0x5a415883a90746)) (q (w 0x4007801b0e82 0x2543a040058046 0x3c009cc150036 0x5441d84019800a) (w 0x61c19f83e30716 0x3174555847f0962 0xc9c036814f080a 0x1d04078800f182a))))) (q (q (q (q (w 0xe1402e86a10ed6 0x1400c8d3f0036 0x1dac39a8038800b 0x5a4007812f0256) (w 0x66000801b0e82 0x3c00c80830585 0x1e9c04c4019800a 0x11fc397831d0492)) (q (w 0x4ac1ba802b0006 0x1b840b48005001e 0x1dac07880010342 0x6c3a08019070a) (w 0x2c0405187a68007 0x7c327872f00c2 0x22ec17c8176804b 0x18ac299831e8057))) (q (q (w 0xac2498087048a 0x464193802d00da 0x9440c8d3d004e 0xe143b580f10006) (w 0x6c3a081690032 0xe0028001001e 0xc00ccc150129 0x9600d8741001e)) (q (w 0x21ec15281ed0435 0x261c61e82490576 0x9c03e872e804f 0x1b400f864f029e) (w 0x30543b580f1064e 0x1400d8741070a 0x34fc012800f0006 0xb9a001c003004a)))) (q (q (q (w 0xccc1988263052a 0x6c209825b192a 0x52002c16906f6 0x560b4837b0746) (w 0x4f43d380411a1d 0x21a012c3850ed6 0x9e580872f0496 0x34f4012832700da)) (q (w 0x5402e86950586 0x1d040b480e5000a 0x3c00d80230002 0x61400140058006) (w 0xe341ef8a22802b 0x3643ef84e103ea 0x1400c40258806 0x103c1a94019801e))) (q (q (w 0x6c00a80190e6e 0x8c0078003004a 0x61401340158002 0x1d04078832700da) (w 0x9400a83850ed6 0xc00d80230002 0x60078005182a 0x53c00780050025)) (q (w 0xfc41b940018002 0x1c443b08bb70eea 0x14ac48740038f0e 0x100c535814509ba) (w 0x3e0e9872e800b 0x1cba009c20104b9 0x2243974015832e 0x6e54a872e8033)))))) (q (q (q (q (q (w 0x1cba011c8530e5d 0xd44397402594c6 0xae100827c804f 0x1cba016c5690e5d) (w 0x14dc3974035975e 0xe6417872e806f 0x1cba020c27b0e5d 0x30143974059934a)) (q (w 0x1a6062872e80c3 0x1cba037c0a70e5d 0x12c3974071876e 0x5e10080168097) (w 0x1cba03dc1950e5d 0x19c397400d801a 0x1f6066872e80cf 0x1cba041cbdf0e5d))) (q (q (w 0x5cc39740878222 0x24607a872e8113 0x1cba03cc0790e5d 0x400840938206) (w 0x25e14188a8812b 0x160204cc12b1071 0x15741fd8399004e 0x29b4045833c804f)) (q (w 0xd7c10a408b93e6 0x26e0d08661057e 0x98204ec0010ea1 0x26c04e40a38002) (w 0x4613080108137 0x5643a840a78002 0xd7204dc0010136 0x33e43b08711011e)))) (q (q (q (w 0x2ae0db89f0811f 0xf202fc06d00bd 0x1c402c40ad84b2 0x7ac16c808880b3) (w 0x1f40118cb5001e 0x18fc021400f802a 0x540688ad5010e 0x8ec142803a8047)) (q (w 0x8a4105834103be 0xee0868301011a 0x7e2038c09b0e81 0x21e24680fd099a) (w 0xaec17180e7012d 0x234411380250bb6 0x17c41cc80350aa2 0x400580870ed6))) (q (q (w 0x25401685e1001a 0xc342f0805f00e2 0x2402016c0010022 0x33a01ac0f30866) (w 0x262422e82a9055a 0x31d40f1853311b6 0x12b425584a709ba 0xd42f88c650ac6)) (q (w 0x304400480430016 0x2603e802d005e 0x1daa021c0190015 0x3044021803502aa) (w 0xbc04a800900da 0xf12004c02d00e2 0x31d4090833d180e 0x5c413780490016))))) (q (q (q (q (w 0x24016802f091a 0x21c201ac09500e2 0xb8c04e40439712 0x89c01289890576) (w 0x10c02c80550736 0xce401780350be2 0x25401684ef07da 0xfb402f80710012)) (q (w 0x2600080110012 0x3ec388823d00b5 0x249a008c0010612 0xaec00886610c2e) (w 0x1b409380190112 0x2542f0830d001e 0x3243b5800d0522 0x1aa006c00900e2))) (q (q (w 0xf7404485d31522 0x58c15c81270032 0xbc00080d10046 0x25400e8071001a) (w 0xaec030400f8012 0x2c11e812d0126 0xa443c387750e22 0xfb403c81270032)) (q (w 0x2404a80f9001e 0x29c038800d005e 0x27cc512833c8013 0x133419e400d8176) (w 0x176a007c0bb13e6 0x9420085d7118e 0x342f885510a8e 0x9c003804105b2)))) (q (q (q (w 0x3234536888c801b 0x34093840311a2 0x404a802700fa 0x3042006c0710012) (w 0x240068095000a 0x5dc0db8058801b 0x14a008c009006e 0x43c0bb4019820a)) (q (w 0x4b400c88910156 0x2c18683ed03b2 0xc341f681d90022 0x240068095000e) (w 0x6dc0fb400d80e2 0x1f4575817701a2 0x5400480950096 0x782008c071001a))) (q (q (w 0x303c08d807b07ba 0x1a404a85210096 0x1c400680150022 0x401f40098012) (w 0x204417e81bc801b 0x8cc00f878106b2 0x27cc01584788023 0x37c06583fd0ed6)) (q (w 0x1b403981cf0e22 0x207467a8cf90eea 0x404f805d1052 0x25403880070796) (w 0xc3400485e10a72 0x27c41480ca8033 0x33e43ba8133039e 0xf2c000809d0f0e)))))))) (q (q (q (q (q (q (w 0x3e43b585390012 0xc3400c85e1012a 0x1e0a00cc0950146 0x26c1f68cf9014a) (w 0x6a401e401d8012 0x7c40881c709ce 0xd643c1877d0047 0x2542de809d0f02)) (q (w 0x963c380090032 0x32a415082e10e29 0x400687650e02 0x254004801f1022) (w 0x346868010801b 0x26c3c3802509ea 0x6400e80090032 0x3c005400d814e))) (q (q (w 0x32c3b783fd0ed6 0xd4c414871100da 0x1dd4141809f0526 0xf2c000875119f2) (w 0x178429c8071000e 0x1e04a800d0012 0x1df4027802303b5 0x2542de800919f2)) (q (w 0x29ac5368144801f 0x28400940118806 0x34469683910027 0x1eac06a81bb1476) (w 0x100c1a680110a42 0x1d4400787828023 0x15ac04f88990002 0x254038800d0022)))) (q (q (q (w 0x1e00480070002 0x34b41c8801318ed 0x6ec51d890f01a2 0x1c29087ab01aa) (w 0x25400480710002 0x15a003c00d0806 0x254038830d000a 0x297a002c007001a)) (q (w 0xcb40bb891d01ba 0x1c400380050f56 0x254051800d012a 0x15cc2148174800b) (w 0x1d82003c48d1202 0xec38f4009800a 0x4bc4888724801b 0x1c2a007c01f0c42))) (q (q (w 0x78c26e4011837e 0x69c36b848d01ae 0x4c25e80288027 0x24007801109ce) (w 0x1c06f801f0c42 0x1403885e100fa 0x4bc384400f812a 0x1d5c0e7806510ca)) (q (w 0x1c06f800f000a 0x1e04a807100fa 0x15cc14d842d02e9 0x244246807d1202) (w 0x1c002809500e2 0x3fc5bc8174801f 0x12344e1812f120a 0x3c06f80f3000a))))) (q (q (q (q (w 0x254038801f0c42 0x11fc1c44007800e 0x39c1d0831d0e2a 0x14000874300ee) (w 0x460028ce8801f 0xadc15d82a10681 0xf41a040138002 0xc7423f85db0576)) (q (w 0x145428c801301be 0xd2410484fb02f2 0x21400684e70022 0x18840e487ad0b7a) (w 0x3603885e1003e 0x3dc27380ad0451 0x1eb43818759047a 0x34c38840118392))) (q (q (w 0x72434080050022 0x1dac007800d0b7a 0x7c31081c90d02 0x3604a85e1000e) (w 0x142007c0851391 0xfc4453893906e2 0x3c384823d00ea 0x400687470eae)) (q (w 0x72434086cf0b7a 0x254003801f0c42 0x39c4e1400d800a 0x4e00f8621010a) (w 0x3404a80070ed6 0x46442780ca8033 0x188429c87750f96 0xb0c02e86a1003e)))) (q (q (q (w 0x6cc385401d800a 0x7400880d30e0e 0x72434085bd000a 0x64054805d0d42) (w 0x254003876b0002 0xd1a008c00d000a 0x443a387a70026 0x1dac00f8621001a)) (q (w 0x2540028001000e 0x361f680078f0e 0x46137816504ed 0x59400882d5011d) (w 0x34003830d000a 0x1dac00680128023 0x1e0a009c0950022 0x443b580130006))) (q (q (w 0x254186800d000a 0x5c3a14003800e 0x1400080031602 0x2140578b0107de) (w 0x1404a80030002 0x2c542d28714800f 0x642006c0050002 0x8400687810252)) (q (w 0x402e881d000e 0xa82001c003000a 0xb8a003c001010a 0x20c11382cb0606) (w 0x54002800100ce 0x4600180710522 0xfb43b0884f19e9 0x19841b380070022)))))) (q (q (q (w 0x1402e81a1103a 0xc04a80710522 0xfb40428010800f 0xc023871b161e) (w 0xe003809500e2 0x2c540068085002d 0x4477881d0e86 0x1e0028003012a)) (q (w 0xc00387bb0265 0x21410f4007800a 0x7c00080b50042 0xc04a8007000a) (w 0x53c00080988007 0xa003c003012a 0xd8a001c007008a 0xb54188400782ca))) (w 0x2140548701097a 0x1a0400f86210e86 0x123400080050392 0xd812a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(1,240),(2,207),(3,72846267115958794622451826),(4,78),(6,118208036601888),(7,86447383616940265119203360),(10,127005875298350),(13,1085460978416599086),(15,432),(24,9187564043225643221106),(25,824194469963497498),(28,8892384600201830383662),(37,9187564043223428407342),(38,15906488491),(55,1085496714423746606),(56,182),(62,1121496923871535150),(63,9187564043225978822771),(66,16711393425),(69,616566985831239838743653875827),(72,968374534259236910),(74,248),(77,55),(95,120410953375858),(104,15705333875),(135,1121528812326428718),(142,1612416770911297606),(165,157232310435854),(170,5838733326),(174,968387172736696342),(175,1121523865396904051),(199,1121528813870293106),(205,1292577078822617135),(206,132503030603822),(223,1288072926284922897),(228,424),(295,292764765258956817),(316,9187564043224032452788),(332,9187564043225643245683),(333,569518312461471699435135221875),(336,12886179901),(348,1044962122311065646),(353,981897978128367638),(370,9187564042675820306546),(391,8486475169637500330190),(406,9187564043223428407410),(410,1121528813869965426),(422,136905372688544),(445,136905372205213),(464,19193847837),(469,995413728974577778),(486,864735114222420015),(502,1794162),(614,972895731307700371),(615,1288077327485755424),(727,136905372541104),(784,3547423),(982,3481959),(1026,9187514494833112236232),(1031,1121528812863414441),(1038,3514655),(1052,12886179873),(1054,2951834874649145196561),(1087,16174973137),(1143,3506368),(1152,136903627784342),(1171,157236001505294),(1184,136903963369680),(1187,15906570445),(1195,1121530463808970968),(1207,1288072926284955665),(1211,1288149350664634382),(1260,1040450275608289415),(1408,113259361722383),(1447,132505916866772),(1473,132505177284623),(1546,14631010331),(1581,132506990280849),(1595,136905372696736),(1634,1121528813870317752),(1652,10552465437452847923232),(1664,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x67420985af1009 0x1c54086896f0e02 0x18843a18003001a 0x2540008005003e) (w 0x1c540428700801b 0x1dac07383a1037e 0x25400f8621001a 0x3600080050e86)) (q (w 0xeac008c52b02bd 0xc0028941100a 0x37c14d4013891a 0x10a426680910586) (w 0x4c43f82e5061e 0x12340018005010a 0x6744a38c5a802f 0x41a6816d0116))) (q (q (w 0x2542468003000a 0x305415080328033 0x3400080170032 0x1a006c09500e2) (w 0xc002800d07da 0x6fa003c095091a 0x7c310871101ce 0x47401c400d8ed6)) (q (w 0x3c20985830692 0x1eb42f0800d033a 0x7c31080090392 0xb0a006c0030ed6) (w 0x13462d400f81ce 0x1b4007801b033a 0x1884002800d124e 0x254001876b003e)))) (q (q (q (w 0x444024007800e 0x14214887f169e 0x4a006c48d0006 0x2041e6897707d6) (w 0x4477881d0012 0x57406f847b067e 0x2542468007000a 0x2400680be8013)) (q (w 0x2540ae80df1202 0x2c02004c005000e 0x146748155010a 0x25400088ef103a) (w 0x23bc40e84ce801b 0x1c006c001001a 0x1daa003c0090ed6 0x1bc0bb4009801a))) (q (q (w 0x12c00a807d01a2 0x148404d87410572 0x340441e400f8006 0x2c13c833f00c6) (w 0x5dc23b870102da 0x104c266845d05b2 0x255c407829907d6 0x31dc4a08b4f198a)) (q (w 0x1c403f848d13b2 0x400287430006 0x3c0048095000e 0x1c0a005c095000e) (w 0xcfc127814b0336 0xaec480847701be 0xa641f584131706 0x1fc2468941198a))))) (q (q (w 0x254003800f000a 0x3c004800b0006 0x1d02002c007012a 0x26c0878177065a) (w 0xc0c7887f066a 0x12343b5800d012a 0x140c7887f0062 0x160018007012a)) (w 0x140a7837b1071 0x18001012a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h55 h59 h61 h62 h76 h79 h95 h97 h112 h114 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1129,Z2043,Z3337⟩,⟨(R u15 Z320 15),(R (R Z1286 u81 81) u93 93),(R u12 Z2227 12),Z3684⟩,⟨(R u12 Z572 12),(R u29 Z1503 29),(R (R Z2620 u55 55) u59 59),Z3903⟩,⟨Z934,(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),Z4160⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1179 u95 95) u119 119),Z2080,Z3467⟩,⟨Z387,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3739⟩,⟨(R (R Z668 u79 79) u93 93),(R Z1631 u31 31),Z2678,Z3957⟩,⟨(R Z967 u81 81),Z1894,(R u125 Z2955 125),(R Z967 u81 81)⟩⟩,⟨⟨Z218,Z1210,(R u34 Z2119 34),Z3546⟩,⟨(R u65 Z441 65),Z1401,Z2364,Z3806⟩,⟨(R u15 Z735 15),Z1751,(R (R Z2724 u55 55) u61 61),(R (R Z4049 u62 62) u126 126)⟩,⟨Z1023,(R u98 Z1944 98),Z3088,Z1023⟩⟩,⟨⟨Z276,Z1232,Z2170,Z3614⟩,⟨(R u15 (R u12 Z513 12) 15),Z1433,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3858⟩,⟨Z791,Z1792,Z2795,(R (R Z4113 u62 62) u126 126)⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1141,(R u112 Z2051 112),Z3363⟩,⟨Z342,(R u18 Z1299 18),Z2252,Z3697⟩,⟨(R u12 Z590 12),Z1538,Z2636,Z3912⟩,⟨(R Z938 u17 17),Z1850,Z2920,(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1185,Z2091,Z3495⟩,⟨Z400,Z1369,(R u125 Z2312 125),Z3763⟩,⟨Z691,Z1649,Z2682,Z4019⟩,⟨(R u18 Z981 18),(R Z1904 u97 97),(R Z2962 u123 123),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1216,(R u34 Z2131 34),Z3575⟩,⟨(R u65 Z449 65),Z1407,(R u63 Z2394 63),Z3817⟩,⟨(R (R u15 Z748 15) u31 31),Z1763,(R u125 Z2735 125),Z4074⟩,⟨(R u29 Z1043 29),Z1955,(R Z3095 u59 59),(R u29 Z1043 29)⟩⟩,⟨⟨(R Z296 u66 66),(R u29 Z1236 29),(R Z2193 u59 59),Z3632⟩,⟨(R u12 Z522 12),(R Z1446 u76 76),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3868⟩,⟨(R u112 Z819 112),(R Z1796 u97 97),(R (R Z2805 u114 114) u126 126),Z4122⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1155 u31 31) u55 55),Z2056,Z3439⟩,⟨(R Z350 u79 79),(R u82 Z1319 82),(R u112 Z2261 112),Z3719⟩,⟨(R u29 Z628 29),(R (R Z1550 u93 93) u126 126),(R (R Z2645 u119 119) u123 123),(R (R Z3917 u62 62) u126 126)⟩,⟨Z950,Z1867,(R (R Z2934 u59 59) u61 61),Z950⟩⟩,⟨⟨(R u12 Z159 12),Z1190,Z2102,Z3505⟩,⟨Z404,(R (R Z1389 u95 95) u123 123),Z2329,Z3784⟩,⟨Z718,(R (R Z1656 u95 95) u128 128),(R Z2695 u114 114),Z4035⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2994,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1223,(R u98 Z2152 98),Z3582⟩,⟨Z459,(R u12 Z1413 12),(R u63 (R u15 Z2401 15) 63),Z3830⟩,⟨(R u15 (R u12 Z778 12) 15),(R Z1768 u33 33),(R u125 Z2746 125),(R (R Z4078 u62 62) u126 126)⟩,⟨Z1059,(R Z1979 u55 55),Z3113,Z1059⟩⟩,⟨⟨(R u15 Z305 15),(R u29 Z1248 29),Z2200,Z3639⟩,⟨(R u15 Z531 15),(R u29 Z1464 29),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3882⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R Z2881 u55 55),Z4129⟩,⟨(R u82 Z1109 82),Z2021,Z3318,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1167,Z2065,Z3462⟩,⟨Z374,(R u82 Z1329 82),Z2294,Z3733⟩,⟨(R u29 (R u15 Z634 15) 29),Z1620,Z2654,Z3950⟩,⟨Z962,Z1881,(R u125 Z2944 125),Z962⟩⟩,⟨⟨(R u1 Z205 1),Z1199,(R Z2114 u97 97),Z3539⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),(R u112 Z2356 112),Z3791⟩,⟨Z723,(R u98 Z1736 98),Z2700,Z4044⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R (R Z3016 u114 114) u126 126),(R u82 Z1009 82)⟩⟩,⟨⟨Z247,Z1227,(R u98 Z2160 98),Z3595⟩,⟨(R (R Z506 u66 66) u76 76),Z1424,(R u112 Z2476 112),Z3839⟩,⟨(R u15 (R u12 Z783 12) 15),Z1780,(R (R Z2778 u50 50) u62 62),Z4109⟩,⟨(R (R Z1074 u81 81) u93 93),Z1985,(R (R Z3120 u123 123) u128 128),(R (R Z1074 u81 81) u93 93)⟩⟩,⟨⟨(R u15 Z314 15),Z1265,(R (R Z2219 u111 111) u123 123),Z3651⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2610,Z3886⟩,⟨Z917,(R u98 Z1828 98),Z2898,Z4154⟩,⟨(R u82 Z1119 82),(R u112 Z2039 112),Z3328,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1130,(R u112 Z2045 112),Z3339⟩,⟨Z330,Z1288,(R u12 Z2232 12),Z3686⟩,⟨(R u12 Z586 12),(R u29 Z1506 29),Z2623,Z3906⟩,⟨Z935,(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1180 u95 95) u119 119),Z2083,Z3488⟩,⟨Z388,(R (R Z1364 u31 31) u59 59),Z2307,Z3741⟩,⟨(R (R Z670 u79 79) u93 93),Z1643,Z2679,Z3959⟩,⟨(R u18 Z971 18),(R Z1900 u97 97),(R u125 Z2956 125),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1212,(R u34 Z2122 34),Z3553⟩,⟨(R u65 Z443 65),(R u12 Z1402 12),(R u112 Z2368 112),Z3810⟩,⟨(R (R u15 Z745 15) u31 31),Z1752,(R (R Z2726 u55 55) u61 61),Z4067⟩,⟨(R u29 Z1025 29),(R u98 Z1948 98),Z3089,(R u29 Z1025 29)⟩⟩,⟨⟨Z281,Z1233,Z2179,Z3618⟩,⟨(R u15 (R u12 Z517 12) 15),Z1438,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3860⟩,⟨(R u12 Z794 12),(R Z1793 u97 97),(R (R Z2800 u114 114) u126 126),Z4114⟩,⟨(R u18 Z1082 18),(R Z2006 u111 111),(R (R u125 (R Z3175 u93 93) 125) u126 126),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1151 u31 31) u55 55),(R u112 Z2052 112),Z3395⟩,⟨Z345,(R u18 Z1303 18),(R u112 Z2254 112),Z3703⟩,⟨Z618,Z1540,(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R Z940 u17 17),Z1852,Z2922,(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1186,Z2093,Z3496⟩,⟨Z401,Z1370,(R u125 Z2319 125),Z3765⟩,⟨Z692,(R Z1653 u95 95),Z2690,Z4030⟩,⟨(R u18 Z983 18),Z1905,Z2965,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1217,(R u98 Z2145 98),Z3577⟩,⟨(R u65 Z450 65),(R u12 Z1410 12),(R u63 Z2396 63),Z3823⟩,⟨(R (R u15 Z749 15) u31 31),Z1764,Z2736,Z4075⟩,⟨(R Z1046 u17 17),Z1958,(R Z3096 u59 59),(R Z1046 u17 17)⟩⟩,⟨⟨(R Z298 u66 66),(R u29 Z1241 29),(R Z2195 u59 59),Z3633⟩,⟨(R u15 Z524 15),(R u29 Z1452 29),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3875⟩,⟨(R u112 Z823 112),Z1799,Z2859,(R (R Z4123 u62 62) u126 126)⟩,⟨(R u82 Z1103 82),Z2011,(R u63 Z3271 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1156,(R u112 Z2057 112),Z3452⟩,⟨(R Z351 u79 79),(R u82 Z1323 82),(R u112 Z2266 112),Z3721⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R Z1551 u93 93) u126 126),(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨Z952,Z1872,(R (R Z2935 u59 59) u61 61),Z952⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1191,Z2103,Z3521⟩,⟨Z405,(R (R Z1390 u95 95) u123 123),Z2336,Z3786⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R Z2696 u114 114),Z4038⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z2995,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1224,(R u98 Z2154 98),Z3591⟩,⟨(R u12 Z460 12),(R u12 Z1414 12),(R u63 (R u15 Z2402 15) 63),Z3832⟩,⟨(R u15 Z779 15),(R Z1769 u33 33),(R Z2749 u119 119),Z4103⟩,⟨Z1065,(R Z1982 u55 55),Z3117,Z1065⟩⟩,⟨⟨(R u15 Z308 15),(R u29 Z1254 29),Z2205,Z3641⟩,⟨Z554,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3883⟩,⟨(R u82 Z907 82),(R u34 Z1814 34),(R Z2883 u55 55),Z4131⟩,⟨(R u82 Z1113 82),Z2027,Z3319,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z113,(R Z1176 u95 95),Z2070,Z3463⟩,⟨Z377,(R u82 Z1332 82),(R Z2297 u61 61),Z3735⟩,⟨Z653,(R Z1627 u31 31),Z2655,Z3951⟩,⟨Z963,Z1882,(R u125 Z2945 125),Z963⟩⟩,⟨⟨(R u1 Z206 1),Z1200,(R Z2115 u97 97),Z3540⟩,⟨(R u1 Z421 1),Z1394,(R u112 Z2357 112),Z3792⟩,⟨(R u15 Z725 15),(R u98 Z1739 98),Z2719,Z4045⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),(R (R Z3017 u114 114) u126 126),(R u82 Z1010 82)⟩⟩,⟨⟨Z249,Z1228,(R u98 Z2161 98),Z3596⟩,⟨(R (R Z509 u66 66) u76 76),Z1425,(R u112 Z2479 112),Z3841⟩,⟨(R u15 Z785 15),Z1789,(R (R Z2779 u50 50) u62 62),Z4110⟩,⟨(R (R Z1075 u81 81) u93 93),Z1988,(R (R Z3122 u123 123) u128 128),(R (R Z1075 u81 81) u93 93)⟩⟩,⟨⟨(R u15 Z315 15),Z1271,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨(R (R Z561 u76 76) u79 79),Z1500,(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨Z922,(R u98 Z1829 98),Z2904,Z4156⟩,⟨(R u82 Z1120 82),Z2040,Z3331,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1132,(R u112 Z2046 112),Z3341⟩,⟨Z333,(R u18 Z1290 18),(R u12 Z2233 12),Z3688⟩,⟨(R u12 Z587 12),(R u29 Z1508 29),Z2624,Z3907⟩,⟨Z936,(R u98 Z1840 98),(R Z2911 u128 128),Z4162⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),(R Z2088 u33 33),Z3489⟩,⟨Z389,(R (R Z1366 u31 31) u59 59),(R u125 Z2308 125),Z3745⟩,⟨Z671,Z1644,Z2680,(R (R Z3960 u62 62) u126 126)⟩,⟨(R u18 Z972 18),(R Z1901 u97 97),(R u125 Z2957 125),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1213,(R u34 Z2125 34),Z3560⟩,⟨(R u65 Z446 65),(R u12 Z1404 12),(R u112 Z2370 112),Z3813⟩,⟨(R u15 Z746 15),Z1753,(R u125 Z2731 125),Z4069⟩,⟨(R u29 Z1037 29),(R u98 Z1949 98),Z3091,(R u29 Z1037 29)⟩⟩,⟨⟨(R Z294 u66 66),Z1234,Z2185,Z3619⟩,⟨(R u15 (R u12 Z518 12) 15),(R Z1441 u76 76),Z2488,Z3861⟩,⟨Z817,(R Z1794 u97 97),(R (R Z2801 u114 114) u126 126),Z4118⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R u63 Z3235 63),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1153 u31 31) u55 55),(R u112 Z2054 112),Z3432⟩,⟨(R Z347 u79 79),(R u18 Z1306 18),(R u112 Z2255 112),Z3706⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R Z1548 u93 93) u126 126),(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨(R Z941 u17 17),Z1854,Z2932,(R Z941 u17 17)⟩⟩,⟨⟨(R u12 Z146 12),Z1188,Z2094,Z3498⟩,⟨Z402,Z1375,(R u125 Z2322 125),Z3773⟩,⟨Z694,(R (R Z1654 u95 95) u128 128),Z2691,Z4032⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2968,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1218,(R u98 Z2148 98),Z3578⟩,⟨(R u65 Z452 65),(R u12 Z1411 12),(R u63 (R u15 Z2398 15) 63),Z3826⟩,⟨(R (R u15 Z750 15) u31 31),Z1765,(R u125 Z2743 125),Z4076⟩,⟨Z1052,Z1959,Z3111,Z1052⟩⟩,⟨⟨Z300,(R u29 Z1242 29),(R Z2196 u59 59),Z3635⟩,⟨(R u15 Z525 15),(R u29 Z1453 29),Z2525,Z3880⟩,⟨(R (R Z824 u76 76) u79 79),(R u34 Z1800 34),Z2874,Z4127⟩,⟨(R u82 Z1107 82),Z2015,(R u63 Z3273 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1158,Z2060,Z3458⟩,⟨Z360,(R u82 Z1325 82),(R Z2273 u76 76),Z3722⟩,⟨(R u15 Z631 15),Z1606,Z2647,Z3946⟩,⟨Z960,(R Z1875 u33 33),(R (R Z2938 u59 59) u61 61),Z960⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1192,Z2106,Z3524⟩,⟨(R u1 Z415 1),(R Z1391 u123 123),Z2338,Z3787⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z4039⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z3007,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1225,(R u98 Z2157 98),Z3593⟩,⟨(R u12 Z471 12),Z1416,(R u112 Z2472 112),Z3835⟩,⟨(R u15 Z780 15),Z1777,Z2753,Z4104⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128),(R (R Z1070 u81 81) u93 93)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1259 u17 17),Z2211,Z3644⟩,⟨Z558,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2594,Z3884⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R Z2884 u55 55),(R (R Z4132 u62 62) u126 126)⟩,⟨(R u82 Z1114 82),Z2030,Z3325,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1177 u95 95) u119 119),Z2076,Z3464⟩,⟨Z378,Z1337,(R Z2299 u61 61),Z3737⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1629 u31 31),Z2656,Z3955⟩,⟨(R Z964 u81 81),Z1892,Z2947,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),Z1202,(R Z2116 u97 97),Z3542⟩,⟨(R u1 Z424 1),(R u12 Z1397 12),(R u112 Z2359 112),Z3800⟩,⟨(R u15 Z726 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2721 u55 55) u61 61),Z4046⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),Z3071,(R u82 Z1011 82)⟩⟩,⟨⟨Z261,Z1229,(R u98 Z2163 98),Z3603⟩,⟨(R (R Z511 u66 66) u76 76),Z1427,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3849⟩,⟨(R u12 Z788 12),Z1790,Z2782,Z4111⟩,⟨Z1076,Z1991,(R u127 (R u125 Z3161 125) 127),Z1076⟩⟩,⟨⟨(R u15 Z317 15),Z1277,(R (R Z2222 u111 111) u123 123),Z3682⟩,⟨(R (R Z563 u76 76) u79 79),(R u29 Z1501 29),(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨Z924,(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u82 Z1121 82),Z2041,Z3333,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1135,Z2047,Z3343⟩,⟨Z336,(R u18 Z1293 18),(R u112 Z2250 112),Z3696⟩,⟨(R u12 Z588 12),(R Z1526 u62 62),Z2630,Z3908⟩,⟨Z937,(R u98 Z1841 98),Z2912,(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R Z2089 u33 33),Z3491⟩,⟨Z393,(R (R Z1367 u31 31) u59 59),(R u125 Z2310 125),Z3756⟩,⟨Z688,Z1646,Z2681,Z4017⟩,⟨(R u18 Z973 18),(R Z1903 u97 97),Z2958,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1215,(R u34 Z2126 34),Z3574⟩,⟨(R u65 Z447 65),(R u12 Z1406 12),(R Z2380 u126 126),Z3816⟩,⟨(R (R u15 Z747 15) u31 31),Z1754,(R u125 Z2734 125),Z4073⟩,⟨(R u29 Z1038 29),(R u98 Z1950 98),(R Z3093 u59 59),(R u29 Z1038 29)⟩⟩,⟨⟨(R Z295 u66 66),Z1235,(R Z2191 u59 59),Z3620⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z1444 u76 76),Z2499,Z3866⟩,⟨(R u112 Z818 112),(R Z1795 u97 97),(R (R Z2804 u114 114) u126 126),Z4120⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1154 u31 31) u55 55),(R u112 Z2055 112),Z3434⟩,⟨(R Z348 u79 79),(R u82 Z1316 82),Z2257,Z3718⟩,⟨(R u15 Z622 15),(R (R Z1549 u93 93) u126 126),(R Z2643 u119 119),Z3916⟩,⟨Z948,Z1866,(R (R Z2933 u59 59) u61 61),Z948⟩⟩,⟨⟨(R u12 Z158 12),Z1189,Z2100,Z3500⟩,⟨Z403,Z1381,(R Z2324 u111 111),Z3774⟩,⟨Z695,(R (R Z1655 u95 95) u128 128),Z2692,(R (R Z4033 u62 62) u126 126)⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),(R (R Z2991 u50 50) u62 62),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1222,(R u98 Z2151 98),Z3579⟩,⟨Z455,Z1412,(R u63 Z2399 63),Z3829⟩,⟨Z777,Z1766,(R u125 Z2744 125),Z4077⟩,⟨Z1053,Z1971,Z3112,Z1053⟩⟩,⟨⟨(R u15 Z302 15),(R u29 Z1247 29),Z2198,Z3637⟩,⟨(R u15 Z529 15),(R u29 Z1455 29),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3881⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),(R Z2880 u55 55),Z4128⟩,⟨(R u82 Z1108 82),Z2018,Z3317,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1161,Z2064,Z3460⟩,⟨Z366,(R u82 Z1328 82),Z2276,Z3724⟩,⟨(R u29 (R u15 Z632 15) 29),Z1617,Z2652,Z3949⟩,⟨Z961,Z1880,(R u125 Z2943 125),Z961⟩⟩,⟨⟨Z194,Z1197,(R Z2112 u97 97),Z3538⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R (R Z2355 u48 48) u62 62),Z3789⟩,⟨Z722,(R u98 Z1735 98),(R Z2699 u114 114),Z4040⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R (R Z3013 u114 114) u126 126),(R u82 Z1008 82)⟩⟩,⟨⟨Z244,Z1226,(R u98 Z2158 98),Z3594⟩,⟨(R u12 Z472 12),Z1421,(R u112 Z2474 112),Z3837⟩,⟨(R u15 (R u12 Z782 12) 15),Z1778,Z2756,Z4108⟩,⟨(R (R Z1071 u81 81) u93 93),(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128),(R (R Z1071 u81 81) u93 93)⟩⟩,⟨⟨Z310,Z1264,(R (R Z2217 u111 111) u123 123),Z3649⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2604,Z3885⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),Z2897,Z4153⟩,⟨(R u82 Z1115 82),(R Z2033 u48 48),Z3327,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1178 u119 119),Z2077,Z3465⟩,⟨Z384,Z1341,(R Z2300 u61 61),Z3738⟩,⟨(R (R Z667 u79 79) u93 93),(R Z1630 u31 31),(R Z2671 u50 50),Z3956⟩,⟨(R Z966 u81 81),Z1893,Z2948,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),Z1205,Z2117,Z3543⟩,⟨(R u65 Z440 65),(R u12 Z1400 12),Z2362,Z3803⟩,⟨(R u15 Z729 15),Z1746,(R (R Z2722 u55 55) u61 61),Z4048⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),Z3083,(R u82 Z1012 82)⟩⟩,⟨⟨Z262,Z1231,Z2166,Z3613⟩,⟨Z512,Z1429,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3854⟩,⟨(R u12 Z789 12),Z1791,Z2783,Z4112⟩,⟨(R u18 Z1077 18),Z1997,(R u127 (R u125 Z3162 125) 127),(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1282 u81 81) u93 93),Z2223,Z3683⟩,⟨(R u12 Z569 12),(R u29 Z1502 29),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨Z926,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z4158⟩,⟨Z1126,(R u112 Z2042 112),Z3335,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
