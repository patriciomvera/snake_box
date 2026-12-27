import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577036 : Store4 := (node (node (node (node (node (lf 155659) (lf 90068884532266470469812234) (lf 7852466261) (lf 3440955)) (node (lf 25840603766799) (lf 7852204085) (lf 995415378645057692) (lf 3277173)) (node (lf 1253401) (lf 12685107373) (lf 129757943038128) (lf 133051376877596)) (node (lf 10671595665) (lf 58829979623499) (lf 139104060407996) (lf 133053121708086))) (node (node (lf 2617368583) (lf 11879686285) (lf 14497235094) (lf 3342667)) (node (lf 14026940557) (lf 1396146124410372118) (lf 1585337443887546448) (lf 3473791)) (node (lf 32437673615379) (lf 1597507) (lf 66528306159701) (lf 133051511095326)) (node (lf 1859747) (lf 5436448781) (lf 3350935) (lf 14631329882))) (node (node (lf 110510650499207) (lf 11879653521) (lf 1794139) (lf 3244381)) (node (lf 12013756563) (lf 12416639145) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 120409073901723) (lf 1745101) (lf 9298262528114529304756) (lf 1335397)) (node (lf 56628003282983) (lf 12322848423588720623686) (lf 3244315) (lf 835662))) (node (node (lf 13624369291) (lf 102816619602099) (lf 6241869901) (lf 3391851)) (node (lf 30238650327059) (lf 103916399648939) (lf 1941613) (lf 10201382936)) (node (lf 12684861595) (lf 7047094345) (lf 136904768684216) (lf 827438)) (node (lf 12416524455) (lf 63227623530515) (lf 3440943) (lf 16242221170)))) (node (node (node (lf 1335431) (lf 102266058326154) (lf 14564368595) (lf 3178813)) (node (lf 43432789794827) (lf 16443154611) (lf 778331) (lf 3424633)) (node (lf 14563877015) (lf 139100906021037) (lf 1666395641519816786) (lf 10940039198)) (node (lf 1302673) (lf 99740291179273090748661770) (lf 25636634718) (lf 13087752250))) (node (node (lf 10134560903) (lf 8707709976289488486540) (lf 8120901717) (lf 3490127)) (node (lf 3422724115) (lf 101167352135846) (lf 125359560868002) (lf 85771570872336)) (node (lf 50031738740763) (lf 811075) (lf 68727597867061) (lf 1335342)) (node (lf 1384611) (lf 14832738507) (lf 3547567) (lf 835651))) (node (node (lf 1006739467) (lf 1466419) (lf 12765570287955625000986) (lf 3440993)) (node (lf 15944596496403) (lf 12416622745) (lf 66527500755017) (lf 86871619387416)) (node (lf 8043492070650799079562) (lf 1630279) (lf 13872528070710125199448) (lf 1335402)) (node (lf 56628003266567) (lf 1712209) (lf 3408159) (lf 16912449614))) (node (node (lf 15944059559947) (lf 133603213631667) (lf 8389369941) (lf 3178861)) (node (lf 10671562903) (lf 103366643826858) (lf 13429720636300764741676) (lf 138548666662936)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 68727329235005) (lf 16241279022)) (node (lf 15637815465) (lf 14698586323) (lf 3178801) (lf 16913309820)))) (node (node (node (lf 1597579) (lf 4094042157) (lf 16443449557) (lf 3195205)) (node (lf 43433863536647) (lf 16443154581) (lf 6376087583) (lf 3219847)) (node (lf 1269787) (lf 12684992669) (lf 134706483585203) (lf 10603749406)) (node (lf 1253521) (lf 112163810721930) (lf 3162371) (lf 15369453626))) (node (node (lf 11208351879) (lf 1360112928808026126) (lf 8120901657) (lf 3277139)) (node (lf 5570256915) (lf 1515577) (lf 958565) (lf 100065222246416)) (node (lf 120407194837147) (lf 1859779) (lf 136905641320661) (lf 12483584058)) (node (lf 1482921) (lf 14027432077) (lf 3178773) (lf 16241942642))) (node (node (lf 5033287691) (lf 63225475784723) (lf 120960977617098) (lf 3408231)) (node (lf 954862087250813074) (lf 16711622809) (lf 16712016073) (lf 100065759117336)) (node (lf 8043618172539877081226) (lf 12027736542807803314182) (lf 136905641238745) (lf 16644333688)) (node (lf 92370185240710) (lf 5436448785) (lf 3522847) (lf 133055537627226))) (node (node (lf 112711552966797) (lf 8929061901273753084066) (lf 8389369885) (lf 3285391)) (node (lf 100615985488019) (lf 1548349) (lf 15906480301) (lf 100066027552796)) (node (lf 1288081172555055118) (lf 14564335817) (lf 14020102025498287898684) (lf 12214362166)) (node (lf 1400875) (lf 14698569875) (lf 3309875) (lf 16912449638)))) (node (node (node (lf 1105927) (lf 11879686315) (lf 14564352151) (lf 3342661)) (node (lf 86871083442314) (lf 30239992635415) (lf 12987084340327049003088) (lf 3359103)) (node (lf 50029859676187) (lf 1548473) (lf 1099011914909499570) (lf 10604027934)) (node (lf 417827) (lf 6241755211) (lf 3227907) (lf 136351925076026))) (node (node (lf 13356032135) (lf 1369121227708629008) (lf 16711885001) (lf 3391835)) (node (lf 14161191059) (lf 66524279136297) (lf 2007269) (lf 119856431841296)) (node (lf 102815008776339) (lf 1745091) (lf 139104933028053) (lf 639011)) (node (lf 1876149) (lf 44535523139655) (lf 3375385) (lf 16913031292))) (node (node (lf 13624254603) (lf 63225878437907) (lf 990912328639266970) (lf 3211625)) (node (lf 30238247673875) (lf 1414163272303001642) (lf 1630362445917470794) (lf 10201186328)) (node (lf 51131384569877) (lf 5436416071) (lf 136905574121688) (lf 548910)) (node (lf 7046766631) (lf 14027399313) (lf 3309861) (lf 1876070))) (node (node (lf 1171471) (lf 3825639475) (lf 139103053766813) (lf 3424627)) (node (lf 10671546503) (lf 68723570860077) (lf 1941681) (lf 119857237147676)) (node (lf 10671579279) (lf 8560262142083443769480) (lf 139104127525053) (lf 12214640694)) (node (lf 58827831894059) (lf 1744981) (lf 3506487) (lf 136355683172466))))) (node (node (node (node (lf 9518817198302440800262) (lf 102815948431499) (lf 7852499029) (lf 3473723)) (node (lf 43432789811215) (lf 12416622771) (lf 1135028616763703452) (lf 3309941)) (node (lf 48932092846103) (lf 12685107357) (lf 1990771) (lf 136349911810076)) (node (lf 1302685) (lf 58829979639883) (lf 1139544861982818492) (lf 136351656640566))) (node (node (lf 4764852231) (lf 12684992653) (lf 14497136790) (lf 3359055)) (node (lf 7674638247921714299016) (lf 101717107957927) (lf 1585337443753328720) (lf 3506559)) (node (lf 50029859659795) (lf 581699) (lf 66528306159669) (lf 136350046027806)) (node (lf 434217) (lf 7315628109) (lf 3449251) (lf 1876035))) (node (node (lf 900803498022609030) (lf 1450153) (lf 51133398278171) (lf 3318163)) (node (lf 14161240211) (lf 12416639129) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 120409073868947) (lf 1876173) (lf 9298276040562678857908) (lf 835619)) (node (lf 56628540153895) (lf 12322848423588720623630) (lf 3490077) (lf 868430))) (node (node (lf 13624500363) (lf 133602945179827) (lf 8389369947) (lf 3441003)) (node (lf 30238650327047) (lf 103916399648923) (lf 68726792478797) (lf 10201415704)) (node (lf 14832345243) (lf 5436416009) (lf 2072701) (lf 1876014)) (node (lf 11342766217) (lf 63228026183699) (lf 3457327) (lf 16643981413)))) (node (node (node (lf 1597575) (lf 1417261) (lf 14832804051) (lf 3350935)) (node (lf 43433863536651) (lf 12685090997) (lf 778319) (lf 3449251)) (node (lf 14564139161) (lf 139100906021021) (lf 1666395641519816754) (lf 10603577374)) (node (lf 10537345169) (lf 99740291233316286277107722) (lf 8658067577) (lf 12482887738))) (node (node (lf 11208302727) (lf 1360113478899417126) (lf 5973385241) (lf 3539279)) (node (lf 3422740499) (lf 101167352135830) (lf 1876069) (lf 86871082516496)) (node (lf 85231410240267290920763402) (lf 1630403) (lf 112434676543674628493180980) (lf 12214255651)) (node (lf 1417379) (lf 15906480331) (lf 3383707) (lf 1597542))) (node (node (lf 2885787659) (lf 32439284441139) (lf 12765570287955624935450) (lf 3490145)) (node (lf 29139004497941) (lf 16711622837) (lf 66527500754985) (lf 10200834072)) (node (lf 8043618172539944263826) (lf 56630151028807) (lf 13872528070710125199416) (lf 16241279011)) (node (lf 56628540137479) (lf 5436465229) (lf 3440927) (lf 15369715802))) (node (node (lf 24740957921293) (lf 133602945163411) (lf 6241820701) (lf 3244397)) (node (lf 100615582834823) (lf 103366643826842) (lf 13429788191944442740780) (lf 86871887822876)) (node (lf 1302559) (lf 14564270279) (lf 14020102025498824900700) (lf 16643981358)) (node (lf 12416524425) (lf 16309199059) (lf 3244337) (lf 868454)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 16443482325) (lf 3227973)) (node (lf 43433863667727) (lf 9002857885867424759956) (lf 6375989279) (lf 3375485)) (node (lf 17044376608787) (lf 16980091053) (lf 134156727894226) (lf 13087522846)) (node (lf 86871888822416) (lf 119860392116362) (lf 3187075) (lf 12483084346))) (node (node (lf 13355835527) (lf 1450033) (lf 12691900403601361141784) (lf 3342675)) (node (lf 5570453523) (lf 31339772813337) (lf 1876195) (lf 102264245534736)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 136905641320629) (lf 1597475)) (node (lf 1876137) (lf 15906611405) (lf 3227925) (lf 16643981379))) (node (node (lf 2885902347) (lf 32439284424723) (lf 990912328639266970) (lf 3424615)) (node (lf 954862087519248530) (lf 9150418326558640242840) (lf 16712016041) (lf 102264782405656)) (node (lf 1286173) (lf 13490512007) (lf 136905641238713) (lf 16912769148)) (node (lf 100066766635142) (lf 5436416017) (lf 3178789) (lf 136354072559706))) (node (node (lf 918820095555379338) (lf 8929043885775664726162) (lf 105181121517887267174711324) (lf 3482023)) (node (lf 10671546515) (lf 33539064504349) (lf 1135037413527748780) (lf 102265050841116)) (node (lf 1288081172555022350) (lf 15638077641) (lf 139104664527069) (lf 13087719478)) (node (lf 32438747504683) (lf 16309182611) (lf 3408183) (lf 16241279082)))) (node (node (node (lf 1006706695) (lf 12684992683) (lf 14161600663) (lf 3211591)) (node (lf 86871083442310) (lf 1396146674501828646) (lf 1585318752055656528) (lf 3383707)) (node (lf 50029725442067) (lf 1548465) (lf 133605831098546) (lf 15369224222)) (node (lf 1368227) (lf 7315497035) (lf 3260675) (lf 138550948364346))) (node (node (lf 7305658333200028598407) (lf 11879686289) (lf 14564270233) (lf 3473755)) (node (lf 10403111059) (lf 66524279136281) (lf 57731273482311) (lf 15369109520)) (node (lf 120407194820755) (lf 1679561) (lf 139104933028021) (lf 1335374)) (node (lf 1026919682631073954) (lf 44535523139599) (lf 3424537) (lf 14630469710))) (node (node (lf 11476787339) (lf 92484965266054652776169490) (lf 120410617757850) (lf 3309929)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 10478020865789331144716) (lf 5973286983) (lf 136905574121656) (lf 1597486)) (node (lf 7046832169) (lf 114912656949392) (lf 3326245) (lf 868453))) (node (node (lf 25839664226315) (lf 4094074931) (lf 139103053717661) (lf 3473779)) (node (lf 12282224791) (lf 68723570860061) (lf 1908945) (lf 15369207836)) (node (lf 10671546511) (lf 1663051) (lf 139104597410012) (lf 15369420854)) (node (lf 58827026554891) (lf 5973385299) (lf 3522871) (lf 138554706460786))))) (node (node (node (node (lf 1138823) (lf 102266125508770) (lf 6241820693) (lf 3506491)) (node (lf 43433863553039) (lf 12685058227) (lf 1135028616763637916) (lf 3252619)) (node (lf 10330573028832560988180) (lf 16980091067) (lf 64329148555347) (lf 138548935098396)) (node (lf 10671562897) (lf 50033081278475) (lf 1139544861982818492) (lf 138550679928886))) (node (node (lf 4764917767) (lf 15906349229) (lf 14094483606) (lf 3408207)) (node (lf 1543675923) (lf 101717107957911) (lf 1859683) (lf 3539327)) (node (lf 32437673615371) (lf 614467) (lf 68727329415253) (lf 138549069316126)) (node (lf 827433) (lf 7315496973) (lf 3482023) (lf 1597541))) (node (node (lf 900812294652559497) (lf 11879653521) (lf 51133398212635) (lf 3375457)) (node (lf 14161436819) (lf 16711622839) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 120409073868939) (lf 1876181) (lf 2039929) (lf 1335398)) (node (lf 30239724199943) (lf 12322848423588720590862) (lf 3522845) (lf 16241279054))) (node (node (lf 7453250302387237781643) (lf 133603213615283) (lf 6241869853) (lf 3457387)) (node (lf 10256632912558071889926) (lf 102816351084699) (lf 68726792478765) (lf 133051108442136)) (node (lf 12684861581) (lf 7047159881) (lf 68727329366109) (lf 835630)) (node (lf 15637749927) (lf 12470404363979179180050) (lf 3506479) (lf 16644874360)))) (node (node (node (lf 1204363) (lf 3288703019) (lf 16443416787) (lf 3547567)) (node (lf 25840603750407) (lf 16443187381) (lf 778271) (lf 3506553)) (node (lf 119309428007049) (lf 12685058205) (lf 1666395641519685682) (lf 100066161770526)) (node (lf 1286297) (lf 120410282221707) (lf 1056893) (lf 119859250413626))) (node (node (lf 13355786375) (lf 1360113478899417102) (lf 8120901705) (lf 3244369)) (node (lf 5570224147) (lf 101167352037526) (lf 860261) (lf 10939924496)) (node (lf 85232590957988797898440714) (lf 1663171) (lf 112434676557187076642734132) (lf 12215148598)) (node (lf 1482915) (lf 13758980237) (lf 3227913) (lf 1597546))) (node (node (lf 1812062219) (lf 63225610018867) (lf 12765570287405265141786) (lf 3514795)) (node (lf 10182981059645553156114) (lf 12416524441) (lf 13282128667113555558440) (lf 10939990040)) (node (lf 8043618172539944263818) (lf 56630151012359) (lf 13872528070710125068344) (lf 16241680498)) (node (lf 100616656707719) (lf 5436465225) (lf 3473695) (lf 14630568026))) (node (node (lf 9887797121270329483274) (lf 133603213598867) (lf 8389369933) (lf 3309933)) (node (lf 10268893319) (lf 103366643761306) (lf 16980484301) (lf 10940022812)) (node (lf 17044242358287) (lf 15638012103) (lf 14020102025498824900668) (lf 16912449582)) (node (lf 15637881001) (lf 133605361361107) (lf 3162419) (lf 16241279078)))) (node (node (node (lf 1597587) (lf 7315365933) (lf 16443416725) (lf 3260741)) (node (lf 87420906365063) (lf 1499191) (lf 6241853521) (lf 3391869)) (node (lf 17044376608779) (lf 16980091037) (lf 134156727894194) (lf 10603839518)) (node (lf 319523) (lf 1679437) (lf 3195139) (lf 12483117114))) (node (node (lf 11208417415) (lf 26941189365777) (lf 16711885013) (lf 3211609)) (node (lf 10403094675) (lf 66524279136309) (lf 1908965) (lf 13087408144)) (node (lf 120407060603019) (lf 1646787) (lf 139104664576213) (lf 1335363)) (node (lf 1482925) (lf 14832738445) (lf 3277077) (lf 16644595832))) (node (node (lf 5033385995) (lf 63225878470707) (lf 120960977617050) (lf 3457383)) (node (lf 1237015) (lf 1531963) (lf 1117020815994978472) (lf 10201096216)) (node (lf 51129237069845) (lf 109964519030918) (lf 136905641107641) (lf 12214255662)) (node (lf 1384489) (lf 12396576851988690042896) (lf 3195173) (lf 138553095848026))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 139103053766869) (lf 3359091)) (node (lf 12282159251) (lf 68723570860085) (lf 1941737) (lf 13087506460)) (node (lf 10551960965571011592206) (lf 15638143177) (lf 139104664527037) (lf 12214452278)) (node (lf 58827026571307) (lf 133605361344659) (lf 3424567) (lf 16643981418)))) (node (node (node (lf 2617319431) (lf 15906218155) (lf 14497235142) (lf 3162443)) (node (lf 1187857) (lf 1396146674501828630) (lf 1585337443887579224) (lf 3408255)) (node (lf 32437539397643) (lf 1515697) (lf 2007157) (lf 10604036126)) (node (lf 1400995) (lf 6241787981) (lf 3293443) (lf 639043))) (node (node (lf 9740205152083120300038) (lf 1450157) (lf 16711884953) (lf 3490139)) (node (lf 12013723795) (lf 12416639157) (lf 56631493189671) (lf 9664512016)) (node (lf 102815008776331) (lf 1745097) (lf 9298276040563618513076) (lf 14631067738)) (node (lf 1368103) (lf 44535523106831) (lf 3490073) (lf 827470))) (node (node (lf 13624270987) (lf 92487031301390908245950482) (lf 1810525) (lf 3342697)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 1630362445917274154) (lf 10201374744)) (node (lf 10478164998020038606868) (lf 7047028807) (lf 136905573990584) (lf 639022)) (node (lf 7046897705) (lf 1728595) (lf 3309867) (lf 1876074))) (node (node (lf 25839664226311) (lf 7852171315) (lf 139103053652125) (lf 3506547)) (node (lf 12282159239) (lf 11658900734476825231388) (lf 1908913) (lf 10469818396)) (node (lf 87421510402190) (lf 50033081294923) (lf 139104597409980) (lf 12214648886)) (node (lf 58827831861259) (lf 6241820755) (lf 3359035) (lf 138555109113976))))) (node (node (node (node (lf 1204359) (lf 94569476931722) (lf 7852433429) (lf 3522875)) (node (lf 25840603750411) (lf 12148170901) (lf 1135028616360984732) (lf 3375481)) (node (lf 10330573028832560988168) (lf 139100906021045) (lf 64329148424243) (lf 10603487262)) (node (lf 1302681) (lf 99739700883462732043010058) (lf 1056863) (lf 12482797626))) (node (node (lf 9597689991) (lf 15906218125) (lf 1777753) (lf 3457359)) (node (lf 1812111379) (lf 100617327796375) (lf 63229100089443) (lf 83572547584016)) (node (lf 50029859659787) (lf 680003) (lf 68727329415221) (lf 376867)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 3514795) (lf 1876163))) (node (node (lf 1138699) (lf 1450129) (lf 12765570287955625001034) (lf 3408225)) (node (lf 1220629) (lf 101717107875993) (lf 1908841) (lf 85772107743256)) (node (lf 6862900449933387776138) (lf 1026937276964864194) (lf 66528306077785) (lf 868387)) (node (lf 56628540203047) (lf 12322848423038629232654) (lf 3359007) (lf 16643981390))) (node (node (lf 1155085) (lf 102816619585683) (lf 68725718605853) (lf 3539307)) (node (lf 10268893331) (lf 846779546229620890) (lf 59930564993069) (lf 136349643374616)) (node (lf 14832607389) (lf 7047028745) (lf 68727329366077) (lf 868398)) (node (lf 12416589993) (lf 12470512450370236071954) (lf 3522863) (lf 16912449637)))) (node (node (node (lf 1335435) (lf 7315234859) (lf 14832836821) (lf 3178821)) (node (lf 43432789794823) (lf 16443220149) (lf 6376087631) (lf 3187075)) (node (lf 7969822186296669536392) (lf 16980091061) (lf 1666395090623021106) (lf 102265185058846)) (node (lf 1286289) (lf 119860459299010) (lf 1056889) (lf 12483076154))) (node (node (lf 10134610055) (lf 1360113478899384334) (lf 5973286937) (lf 3162451)) (node (lf 3422773267) (lf 100617260679318) (lf 893029) (lf 9664053264)) (node (lf 102815008792731) (lf 1728707) (lf 139104933028083) (lf 12482723875)) (node (lf 1417385) (lf 14832771277) (lf 3244301) (lf 16241279043))) (node (node (lf 2885804043) (lf 63225878454323) (lf 121510733439131) (lf 3539297)) (node (lf 954848893111279762) (lf 16711622825) (lf 13282196222757233557544) (lf 10200924184)) (node (lf 8043618171440365453450) (lf 12027628456416746422278) (lf 13872528070709319761976) (lf 16643981347)) (node (lf 100066833784994) (lf 5436465169) (lf 3490079) (lf 14630600794))) (node (node (lf 95118293049483) (lf 6863008549520194945170) (lf 6241755165) (lf 3342701)) (node (lf 12282175639) (lf 102816283967642) (lf 16980484269) (lf 10469359644)) (node (lf 1288081172555055126) (lf 13490512009) (lf 14020102025498824769596) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 16309248211) (lf 3277107) (lf 16643981414)))) (node (node (node (lf 873787397950750854) (lf 7315234829) (lf 14564352199) (lf 3293509)) (node (lf 79174434898054) (lf 31339772698647) (lf 8657805393) (lf 3416479)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 134156727763122) (lf 119857371365406)) (node (lf 352291) (lf 5436448843) (lf 3219847) (lf 133053390143546))) (node (node (lf 13355901063) (lf 26941189333009) (lf 14564368537) (lf 3359067)) (node (lf 12013707411) (lf 31339772715033) (lf 1941733) (lf 9664315408)) (node (lf 120409073885339) (lf 1679555) (lf 139104664576181) (lf 1597603)) (node (lf 1876141) (lf 8707854109071898132620) (lf 3211543) (lf 16912449603))) (node (node (lf 9597722763) (lf 63225610002451) (lf 120960977551514) (lf 3178857)) (node (lf 17044108140563) (lf 32439015923739) (lf 59930564976683) (lf 13087473688)) (node (lf 51131384569883) (lf 1646665) (lf 136904835801273) (lf 12482723886)) (node (lf 3825541159) (lf 14027432081) (lf 3227941) (lf 835685))) (node (node (lf 918828892453707914) (lf 1482805) (lf 139103053766861) (lf 3391859)) (node (lf 100615985488007) (lf 33539064438813) (lf 1941713) (lf 10469621788)) (node (lf 10671579287) (lf 14564270217) (lf 139104664395965) (lf 119858981978166)) (node (lf 32438747488267) (lf 8929206032956583854226) (lf 3473719) (lf 16912449642)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 118761350283414) (lf 3244363)) (node (lf 26939175854093) (lf 1396146674501730326) (lf 1585337443887579216) (lf 3441023)) (node (lf 50031738724379) (lf 12617973936) (lf 68727597867123) (lf 10604068894)) (node (lf 1466531) (lf 7315529805) (lf 3326211) (lf 1597518))) (node (node (lf 92918464454791) (lf 11879686289) (lf 1117012018828214424) (lf 3539291)) (node (lf 14161207443) (lf 136901614297269) (lf 1612345848116297798) (lf 9664544784)) (node (lf 120407194820747) (lf 1876169) (lf 9150688575524852891828) (lf 1876003)) (node (lf 30239724216359) (lf 43435743043599) (lf 3522841) (lf 1876046))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 6241869909) (lf 3359083)) (node (lf 30238247673863) (lf 1414162721943142426) (lf 1630361895557480490) (lf 15369175064)) (node (lf 10478164998020038606860) (lf 5973352521) (lf 1121530463204868280) (lf 14630469678)) (node (lf 11879653543) (lf 63228026200147) (lf 3408175) (lf 16241279077))) (node (node (lf 43431850270727) (lf 4094107701) (lf 1135028616763703500) (lf 3539315)) (node (lf 6715326495144419672198) (lf 12685107381) (lf 15906709713) (lf 10469851164)) (node (lf 10671595673) (lf 58829174317131) (lf 139104597278908) (lf 12214681654)) (node (lf 90068884478223274941366282) (lf 7852433491) (lf 3391803) (lf 90068884478223274941366282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf023ffc3ef0839 0xdc41a348018916 0x2016040822c9007 0x17822e3c69b0b8d) (w 0x202632988078d16 0x202e3f784310dc1 0x10fa406c68b0d11 0x10ec1a3480f86e2)) (q (w 0x1a2434586488877 0x20462e386448d13 0x1a642c4481382e6 0x1a6c34c45ab8b56) (w 0x205e2c48645102b 0x1a6c2fe48198942 0x206e2d286548bfb 0x784155481d898a))) (q (q (w 0x205640a8686903f 0xfbc22848218b12 0x20961d388029047 0x1742413c0c10a35) (w 0x71c11545d18b52 0x4440f882ec9053 0x1a8c2c4482b845a 0x20be2e785a7105b)) (q (w 0x20c62f186730b99 0x5c2419c0d50555 0x7e411648358252 0x67c1368016906f) (w 0x17b634785ec9073 0x150a41dc0fb02f9 0xdc4211483d851a 0x20c40b8483f86d2)))) (q (q (q (w 0x210e06e81729083 0x15f2422c28304dd 0x16ca423c21b043a 0x10f42b045b38d0a) (w 0x212e16481ba9093 0x10ce2cb86350865 0x192a2cbc3150e49 0x19cc31346358c9a)) (q (w 0x18a2325c6a10c4f 0x168c2fa46298c9a 0x18de34d8636909b 0x169c302484f8c8a) (w 0x214e34b85fe90a3 0x214431e48558b92 0x1e8439e801690a3 0x1d4c3dc80168e7b))) (q (q (w 0x1e24398801690af 0x1a7e34f85888e63 0xb3442545a38b46 0x10de21b843a9097) (w 0x52a21dc5a50bc5 0x51a0a5c14d001a 0x11420a3c011002a 0xb6a0a6c32d065e)) (q (w 0x169c2fc48598492 0x15ea42dc5cf053e 0x172a42ec4b70972 0x1cb400b485f909a) (w 0x19cc350472d8ee6 0x8bc2f1c5890bc6 0x179e2d485e690c3 0x1a52431c477068d))))) (q (q (q (q (w 0x169c2e748658d2e 0x219e21e855c8b4f 0x7940dd48698a5e 0x21b6307833290d7) (w 0x21be0ce819f05d1 0x21c625b84b90af9 0x6ea425c86f1096 0x176a3a9c7e90ea6)) (q (w 0x15722d0c1a70b42 0x86417445db8a5e 0x21aa3f4c301063e 0x15742b084b90a66) (w 0x12e428a486b8336 0xc14175486f8966 0x66c0cf82ae90e7 0x4f409c873c90eb))) (q (q (w 0xcbc21248778282 0x214c2f948798656 0x21f6297851490f7 0x1914311c69b0c45) (w 0x220634b863890ff 0x1c8a441c6270b99 0x163c3c148858b1e 0x201e40385f4910f)) (q (w 0x10ce19984330c21 0x1ca6394875b002d 0x21d643c8875002d 0x1cee3cf873b002d) (w 0x1c84444c4a70e3d 0x223614380d29117 0x144a447c58f0fdd 0x5ca448c4b30972)))) (q (q (q (w 0x742449c22f1062 0x45c37e41d18336 0x1a8a44ac7930e3a 0x5ca2e7c5cf0c9a) (w 0x98417446a3905e 0x12e42ad489785fe 0x1a6c32f4899896a 0xbec0fc82dc8cbf)) (q (w 0xdec1ee845a9137 0x19e63458678913b 0x1a6c33a489f8c02 0x22862d4867e8ceb) (w 0x1f320e7c1e1039d 0x17ca451c777038e 0xba2452c6770d2e 0x12dc27948a78492))) (q (q (w 0xa0c14582ea9153 0x8c4403829a9157 0x201e4038230915b 0x174c457c68f0b21) (w 0x7ec458c1a70006 0x14842a648b383ea 0x22d6218854c8a43 0x19da45bc51f0e45)) (q (w 0x7e411848b98d2e 0x19dc34b86509177 0x22fe0c386d8917b 0xa45bc8b70e49) (w 0x19422c8c5930b22 0x1a5c2ef459390a6 0x121a2ffc5ff0ca3 0xc5c18f48c182ce)))))) (q (q (q (q (q (w 0x6c4462c2431187 0x7e43b548c7835e 0x122c3e248c98f32 0x233624587749197) (w 0x1f22467c48b0f8d 0x50422a48d18916 0x122424587ba91a7 0x235e0e3829e91ab)) (q (w 0xb7a20fc349083d 0x71c11848d984aa 0x16a62d4860691b7 0x5f2303c2bb1169) (w 0x71c26248b581aa 0x237e2fe869291bb 0x1c522d2c5a50bed 0x15ea470c48b091a))) (q (q (w 0xbc42bf48e38a3a 0x11d443148e58a3a 0x1e7a473c45110c7 0x104429f48e98916) (w 0x23b6144857e91d7 0x238a33bc6510ced 0x15fa471c50909c2 0x1152477c45d0a3a)) (q (w 0x19cc33248f18286 0x195247ac60311e7 0x164c46c45a58b4a 0x95416d4593898a) (w 0x23de34b86608cab 0x122c39d48f98be6 0xb7447a84da91f7 0x23f6160831e91eb)))) (q (q (q (w 0x198247fc5a905b1 0x122c3c546518ca2 0x240620985808cc3 0x240e196832f08b5) (w 0x22fa482c48b0f81 0x22fe46782bb0916 0x183c317c68f0c5d 0x1876347861c920f)) (q (w 0x15fa347c51f0f91 0xfbc22d4909860a 0x194e34586529217 0x109240fc81f03a1) (w 0xd1a486c0350072 0x20fc210890f881e 0x22842874911875e 0x228615084a70bf6))) (q (q (w 0x1082489c0390845 0xdac21049158176 0x246609d817c922f 0x246e2088377068d) (w 0x15642b0828d0a81 0x238e47184d8923b 0x247e263851d0ab1 0x5a40fc81f055d)) (q (w 0x183a366c6d70d9a 0x183e1998003115e 0x22be12582531161 0x24862bb828f0a85) (w 0x156a0d4c1a9002d 0xc041764923898e 0x249e208857a924b 0x12a2494c5a905b5))))) (q (q (q (q (w 0x122c3e144a98966 0x24b6245875c9257 0x120e24183410909 0x144a242c3ef08a9) (w 0xfb422a892f8826 0x15640f6855c9263 0x245e48b84249267 0x127249ac0810d61)) (q (w 0xea422a49379022 0x9a428d493988b6 0x24f634b85c89277 0x153249fc85502e1) (w 0x147c40ac589102a 0x250e40b849c9283 0x111c4a2c8810d39 0x163423189478b12))) (q (q (w 0xe1430749498912 0x1841c8437d86fa 0x5ca1c2c45508a2 0x14fa4a5c29d10be) (w 0x13ca4a6c2890a22 0x50417544f38766 0x137c16b850e929f 0x254e094816e92a3)) (q (w 0x254c31cc93d0c71 0x18ea49ec1290896 0xba2332c6650ce6 0x1282339c289051e) (w 0xf3c0b889559022 0x45c0b749578106 0x256e231844a92b3 0x2576224884f0939)))) (q (q (q (w 0x173e2c485cf02e1 0x168e14e85a30be9 0x17d6250887f0781 0xa72417c82f02dd) (w 0x25540b7495f90be 0x25861e684a092ab 0x16224b1c4310939 0x11c44a149658d3a)) (q (w 0x1db418586ee92cf 0xab24b4c46308ca 0x250a163c1cd058e 0x1a5c34e496b88c6) (w 0x15ac34ac5890d2a 0x186630c83328d2f 0x7ba34ec4d30ab5 0x16a4352496d8086))) (q (q (w 0x25c62c482df12df 0x10822fdc60d0bf5 0xb6a01bc41d006e 0x90c18f497385f6) (w 0xdc1aa841c92eb 0xaac01a81d092ef 0x20842a749798552 0x185c32186829043)) (q (w 0xaa24bdc3330a56 0x98c28a497d8582 0x184c199497f8a66 0x2606297857a8c27) (w 0xb7a4c1c645093d 0x1a6c4c149858252 0x112a34cc5890d32 0x3bc21f469b8252))))))) (q (q (q (q (q (q (w 0xcca4c1c41d084a 0xa242a146178c2e 0x133a4c3c5130a36 0x76625f84c503b2) (w 0x10c421080e70d9d 0x241c1994989884e 0x262e12386ae920f 0x116a31ec64d0c79)) (q (w 0x25bc2c4498d828a 0x11d623a857a92df 0x1db24b7c96f05b5 0x263e22e84630af6) (w 0x25162c489450891 0xc7a4c8c30305d5 0xb143aa499383da 0x192e3258588932b))) (q (q (w 0x22324cbc2c50ab9 0x68425440b7816e 0x9d60cf82748953 0x14fa0e9c19b03a5) (w 0x12e42a0453f8972 0x9ce0cf82728a83 0x8121fbc32f07ed 0x6741034205833a)) (q (w 0xd561958354840f 0x9c229ec4b90a79 0x67c1374271833e 0x20f625c883c84df) (w 0x8222a1c4b90a85 0xcb41c84209833a 0xe3e196838e8723 0x20921c9c32d0725)))) (q (q (q (w 0x12d426a4825865a 0x21160cf884489ab 0x246a0e7c19b039d 0x12e4475488d8972) (w 0x246e25c894c91d7 0x7fa490c4131241 0x12b426641ff832e 0x14ae258852a899b)) (q (w 0xe2a1a8c32306a1 0xc941c4438b864a 0xe1e19283868713 0x133a100c1970401) (w 0x12c429644cf895a 0x97e0cc825e8a5b 0x96a12ec19904b9 0x12bc275425b8332))) (q (q (w 0x13a625784e889d7 0xf9a1f2c32707c9 0xc8c1a743e7864e 0x210e2468842869f) (w 0x254a303c58f0c0d 0x3ac163494d8922 0xb1e244895a81d7 0x244245fc8bf11c1)) (q (w 0x65c459491190f2 0xdf6192837c9167 0x255a2fac48b0be9 0x12244b549538926) (w 0x2556246895492af 0xa4adc48912b9 0x167c001459d8b3a 0x16562ca80028b3f))))) (q (q (q (q (w 0xa2ccc5990005 0x174c0d340038b36 0x174e2ea81a68b37 0x69a2eac5d7034d) (w 0x184419941a78bb2 0xcce30a83328baf 0x16222ecc6a50b11 0x1a2c2dd45898d42)) (q (w 0x16f632685bc8b77 0x16fa2e1c64d0b85 0x18342e245bf8c1a 0x165634885948b8b) (w 0x175a2e9c6910ba5 0x1a142d645d78d22 0x166634285988b5b 0x184a2eac6850ba9))) (q (q (w 0x19c4001460d8d0a 0xcce33883328007 0x185a2cec6430b39 0x182c2cf46118c86) (w 0x66e0cd80168b3f 0x5a0d6c1ad002d 0x67400b41a18342 0x67e0cf8016833b)) (q (w 0x5a0d5c1ab002d 0x1d0400b460b8e6a 0x185638480168c27 0x5a30bc745002d) (w 0x1bb400b46438e9a 0x19c63a880168c9b 0x5a342c749002d 0x240dd40178d5a)))) (q (q (q (w 0x3e00781ba8013 0x6ea009c0130375 0xcc425441bb8e6e 0x1a46206891a8d17) (w 0x682350c4b91241 0xc8430541a18662 0x184e3d286128c17 0x18520ddc7a70375)) (q (w 0x1eac30b46158e26 0x190e3d886428c2f 0x19c2326c6f50c99 0x1eb434246718f6a) (w 0x5e35a80168d0b 0x24f2352c3051095 0x16344ab46ad8922 0x1bb644086248d6b))) (q (q (w 0x1082384c11f12e5 0x240cf4735817a 0x22044b24737801e 0x1d161c189468e83) (w 0x81a3a4c553063d 0x2fc40f474d80be 0x17c0a44751800e 0x86c10347a785d6)) (q (w 0x30c3d8c2ef05d6 0x16742f8484b801a 0x24862fd829c9237 0x146a497c40b125d) (w 0x113249ec515081a 0x16c10349478c72 0x255e17582ef0602 0x18ca49fc93f05b9)))))) (q (q (q (q (q (w 0x2439446338b3e 0x112a4aec00f0026 0x237c16e47418e82 0x3c415548df8ae2) (w 0xc142c040f184d6 0x25ce0ef82a892d7 0x266603f834d0789 0x112422583e306f9)) (q (w 0xb3c4ae437d891e 0xf1a4cdc7630596 0x141c224499d8c4e 0x1c2a384c56f0e12) (w 0x354211499f82de 0x20ce12488329343 0x196a4d1c51d0a11 0x167c32e49a58c22))) (q (q (w 0x19b6308866c934f 0x1ca210ac21509d2 0x13a621080370176 0x13a24d4c82f0e15) (w 0x26ae228845500c2 0x4ec39449ad87d2 0x14e42bd49af827e 0x26ce1ee84209363)) (q (w 0x1c26233811f0e11 0x11224dac2c50ac1 0x1d424dbc11908ce 0xa3c29f4751818a) (w 0x26ee17f82ec9373 0xcc21249bd84e6 0x15ec4dc8580937f 0x27061ee841c9373)))) (q (q (q (w 0x83c27549c38692 0x1602107c4df09b2 0x91c28049c5862a 0x25763b1895c938f) (w 0x241c1f349c9861e 0x27361c184469397 0x25a622e89690b01 0x27121a8c02306a1)) (q (w 0x273e23286ef08ba 0x20542a481dd0999 0x1a7c40684a70a0a 0x183432c866b041e) (w 0xe0c3a283df0bae 0x1362107c96511ee 0x13843b38383094e 0x274607484208a0b))) (q (q (w 0x11ee23d847d068d 0x25dc3b383dd0e89 0x19be2d0866e93a7 0x2572493c40f124d) (w 0x254422649d5847e 0xf0430d835092a3 0x10b424a85d70786 0xf341e5820e86a3)) (q (w 0x2fc1fb420f8932 0xdf24ebc423083a 0x4644178171003e 0x62c0c286ef0e16) (w 0x1d8424f83cf0d5e 0x10a421886cf0e4e 0x18d431e85a7085a 0x69a1bec76b105a))))) (q (q (q (q (w 0x15bc13f81dd09ca 0x250430885490ad6 0x1d1410783df0a3e 0x12641e683cb0ece) (w 0x18d4406886506fa 0x1d84416869f12ca 0x83e3b587270eb2 0x14143b3838306a1)) (q (w 0x117c23087590ec2 0x118c4e7876c84ff 0x259431488f704fe 0x9fe107876b105a) (w 0xdf61e7818f0d5d 0x1bbc41686350942 0x83e13f820f08ca 0x1c2c091863107cd))) (q (q (w 0xf2c4e8844b0666 0x259434c83dd1102 0x1d643b083830e8a 0x10a421886cf0ece) (w 0x1dac1078427085a 0x27444d4427f9286 0x110e1ee8443015a 0x1134091817f0e15)) (q (w 0xd34027859f0886 0x13741a883c10786 0x20b444088f70c52 0x13843b3838312ca) (w 0x109c23286ef0e4e 0x1d842168619092a 0x1b3c22f84610eb2 0x1bbc22e89c50862)))) (q (q (q (w 0x1dac231876d08ca 0xa04295417f84fe 0xfac28942818a9e 0xd42221c41106a3) (w 0xa042a443518a6a 0x12ec1be83c08503 0xd5c19986810502 0xe0c26c8351068e)) (q (w 0x138427687670952 0x1d643b087630eb6 0x1bbc22f84610ed2 0x2034231876d08ca) (w 0x18a44b288f70d3e 0x1dac4e28765105a 0x1db423286ef08ba 0x5fc107827f08c6))) (q (q (w 0x83e29b851482ff 0x1d6c4dc83410709 0x14161d5839084ff 0x9fc2bd840d1371) (w 0x1834320847284ff 0x142405983e488e7 0xdf437746418a16 0x1441c5437d88e2)) (q (w 0x12ec25383c50782 0x187c317837d0c82 0x1524264860d10da 0x19e43ac87610a3e) (w 0x20b4314869f101a 0x1b3a1bec46908da 0x2242cf80d70316 0xf3430c817102de)))))))) (q (q (q (q (q (q (q (w 0x11b439387590ec2 0x6423886ef08d2 0x1ca44a986af0942 0x4c403081330e16) (w 0xfbc22884550222 0x4ce23886ef08ba 0x1da43b5837d0ec9 0x174441686350266)) (q (w 0xdf60bf875f0bb2 0x2541a980410075 0x6f438589af01f2 0xeec35784c502e2) (w 0x44425083cf0772 0x129c26c837b08ae 0xe141f483470eca 0x9fc27084ed0ece))) (q (q (w 0x174422e87630eb6 0x23dc34f86530bb2 0x1db4416863512ca 0x140c0bf875f06fa) (w 0xe1427689c68083 0x18443418281098e 0x11743ac87610eb6 0x10fa04ac76d0ebe)) (q (w 0x1bbc1c2833b0316 0x1abc04a83f908d6 0xf241e683cb079e 0x184274876b0eb6) (w 0xfbc22e845508a2 0x104250875f0ed2 0x20b4406863506fa 0x1bba020c17f0d3e)))) (q (q (q (w 0x10c43678471031a 0x354074899e80c3 0x12fc1a48422812b 0x14240888547012a) (w 0xe141bd83dd08ae 0x26e427084ed09b2 0x109c3b5875b135a 0x1d7c3b384a70a06)) (q (w 0x19e432985d90ba2 0x1d944b288f70d3e 0x5fc22e80610eda 0x1dac02084310d9e) (w 0x2561f789aa80c3 0x109c04a80610ed1 0x5fc3af845d0082 0x1862d0865c8083))) (q (q (w 0x250a074c573138d 0x241c320418b8082 0x15ac3b384a709c6 0x1a7c4b2867910ca) (w 0x1d843b4851f0eca 0x9fe214842d0eb2 0x254254892f130d 0x1d6c2b1827f07de)) (q (w 0x1d7c21380410ec6 0x1063b5818b02fe 0x142c32080b30c65 0x11c2a381cb0a12) (w 0x1ca43aa84bf098a 0x107401b80ef0692 0x1c9c3ac89890842 0x10c43678429084e))))) (q (q (q (q (w 0xdfc27384d88397 0x167c2c886190b36 0x1ca412b81c3008e 0x108c07780ed0eaa) (w 0x12fc2608349069a 0x142428785470a46 0x1d840e583dd07e2 0x10b421387270eb2)) (q (w 0x10c4367875f0852 0x19e447b8765094e 0x1d9c34f89650ca6 0x5fc3b5818b0ed2) (w 0x20c4c58500808f 0x12a428986a30ae6 0x3541b4836d0e16 0x108420e89d110c6))) (q (q (w 0x1db402383ef012a 0x109c3b1875b0082 0x10c4367817f0ebe 0x43a020c76b0316) (w 0xc141764047816e 0x2de09b82ea812b 0x9ca0bfc0d50849 0x26f4177418b850a)) (q (w 0x145c08888588397 0x314425427f88aa 0xcf41b489d68503 0xe2e06a89b286fb) (w 0xaa21fcc51d1029 0xb1418f44bb84d2 0x13a62b284d889cf 0x145e1e781890d5d)))) (q (q (q (w 0x60c3774523893e 0x18d428b849f08e2 0x151e3b6870b105a 0x238a2b2c4ed0af5) (w 0x115422b83dd06f6 0xab414182748c3f 0x244c1574633855e 0x92412a875501ee)) (q (w 0xb6c472850a8e53 0x26bc21387570e52 0x187c25081110282 0x19e442988f70c6a) (w 0x129c34f8965105a 0x1d9c3b485170eca 0x145e38585470ebe 0x1c2c41686350a45))) (q (q (w 0x3a42ac452388ba 0xf3c21386af09a2 0x117424f89430792 0x218c41686350082) (w 0x145e291851681d3 0x148e21c8435068d 0x151e20783af1005 0x1ca619e84d11239)) (q (w 0xe12401c2d10ac1 0x24742ac8341081a 0x1642425c7630eb6 0x1a8c41780af0112) (w 0xe54292886d10b3 0xd1c06a85090a1e 0x10744d6842307ba 0x12fc1a4834d0696)))))) (q (q (q (q (q (w 0x1d6c394884b098e 0x1c9c3ac87610ec6 0x194c253876d0082 0x1da43b2869f0cf2) (w 0x13a4320484b8ece 0x196c31781d90772 0xf2c234861110da 0x129c2508943079a)) (q (w 0x19e432985ab0c8a 0x109c4b288f70d3e 0x1d843b687651096 0x1da402085450eb2) (w 0xee63b385170ebe 0xd24284891f097d 0x354210842307ba 0x10430f8111105e))) (q (q (w 0x23dc34f86790ca6 0xee43b284a712ca 0x1da43af85170ece 0x167c1fe861889d3) (w 0x35c0448509079a 0x1474250894301b6 0x1d842bd882f02e2 0x16ac32287270eb2)) (q (w 0x1a7c33c882d0b4e 0xe54367811109da 0x23dc291843d0c3e 0x129c34f89650cf2) (w 0xee427484270eca 0x1d7c3b480410ec6 0xee63b3875b0a2e 0xd3421180d510b1)))) (q (q (q (w 0xf3425f886d0692 0x127c29284c7072a 0x1424287891d068e 0x1ca44bb83dd0816) (w 0x1a7c32286530cf2 0x1d6c3b284a70b56 0x1c9c3ac87610ec6 0x11743b387690082)) (q (w 0x109c4a144e98eda 0x3a422e84e90a4b 0x1d7c3b1875b0772 0xc1c2bf40e98a2e) (w 0x30413943b98a76 0x1422274c2e905da 0x130a28bc69f0cf2 0xa3c2a044c3898e))) (q (q (w 0x190616785608c3f 0x183a367c99b0ac1 0xd341a5805309c6 0x129c25f84df09b2) (w 0x194c47b82c70eca 0x25941ef83e30c7a 0x1d843a2882d0d3e 0xe0c3b487270eb2)) (q (w 0x131c07484630ece 0x247419e89769097 0x1d8c3ad874507ba 0x3a423187670082) (w 0x167a425c76d1096 0x1d5c4a881fd07c6 0x118422f89690c32 0x137c39387590ec2))))) (q (q (q (q (w 0x1d120fec4d909c2 0xd341a581fd1382 0x1d9425384bf0692 0x18f4329867911ee) (w 0x1da4416869f12ca 0x212c07487670706 0x9544ca4727898e 0x15642b0851d0a16)) (q (w 0x136427089690eae 0x19e447b8765094e 0xe0c3b4869f12ca 0x10442580e90ece) (w 0xbbc3ab484b8e4e 0x1474285824905ae 0x137c08881f10ab2 0x18f433c88f70896))) (q (q (w 0x129c416869f12ca 0x104393884b0eca 0x3a43b383830ed2 0x1c9e21386b485af) (w 0xb5a425c0e905ae 0xd2c0fe42d78a4a 0x21662538383069a 0x13141e6802103f9)) (q (w 0xb5c42c83c1078e 0xe0c253884b0eda 0x194c33c88f70ece 0x1a7c4b286290c7a) (w 0x1da40748765105a 0x7f61fa851a81d3 0xb5e278823f0a01 0x25721fac4ed131d)))) (q (q (q (w 0x5ba425c28b0626 0xeac228485981ba 0x11dc4c048e38766 0xfbc471852291cb) (w 0x241e1b6897691c7 0xd1a489c41d0eb6 0x9a4175491d875e 0x169c0998942923f)) (q (w 0x109c2d5882d0c8a 0x1db407487270ebe 0x1c9e22e89428267 0x144c1ee83f50e89) (w 0x1d8c3ad85230952 0x3a409980410a5e 0x238c47243f58ece 0x4cc1fa875f0a46))) (q (q (w 0x10407487630eb6 0xfd61ee89768267 0x238e15285a30ea9 0x1043ad84d113a5) (w 0x23963b684630266 0xf041fd835b1395 0x79c4ea43c18932 0xf241e785010d5e)) (q (w 0x138c16380b10782 0x13843b383830e8a 0x158428e85330ad6 0x18a431e88e50ab2) (w 0x16ac41686450d26 0x3a428187590ec2 0x1db423181330082 0x12661f789128783))))))) (q (q (q (q (q (q (w 0x12a428d824911c5 0x35424c85610562 0x1043ad83ef0842 0x3a41e0875f0266) (w 0x1266277857c8783 0x1574499899b1096 0x3a409983c10a5e 0xc0418f40418082)) (q (w 0x4ce134897881d3 0x1c221e0c00501fd 0x1043ae44a985f6 0x21b430e83888083) (w 0x138e26981d08713 0x1424287827d0a59 0x187629c83468a5b 0x1abe43189b1068d))) (q (q (w 0x1c26293824d0a15 0x15ba2c1c6910b05 0x1a2424e47618a3e 0x212e2eb861a8d13) (w 0x1202471c3131391 0x70c26048e5867a 0xea448741c38996 0x14c629885128997)) (q (w 0xa14137491387d6 0x25a631c817492a3 0xfda12dc5ef04b5 0xeac2c045ef8812) (w 0x214642882dc9313 0x148a4c5c53b0ab9 0x13b430e498f89da 0x134c47185810afe)))) (q (q (q (w 0x18763b1875b09a2 0xebc2be8413068d 0x13fc269861d11c6 0x13fe3b1875b06e6) (w 0x15f24cac575063d 0x13d427e88e30e92 0x14ec2ad474989a6 0x8f4121899b12ba)) (q (w 0x266c4ca855a933f 0x15624cac99f09de 0x126a4cdc57b0a8e 0x47c232844b109e) (w 0xc5418286ef0eae 0x1d6c21385470b02 0xf242c6876d0ec6 0xebc1be83468ddf))) (q (q (w 0x158416788e30b02 0x266c29785390dde 0x1d244cf89950a02 0x1dac3b687670706) (w 0x1d8c3ad858f0b1a 0x252a377c75d0ebe 0x14dc2be475f81ba 0x26a62d482dc909f)) (q (w 0x1402377c6ef0081 0x18744cac99f132a 0x163c21c876a8c3b 0x1d8c3ad861d10c6) (w 0x16343b6858f0ed6 0xd1c20483848c3b 0x95449449ab89da 0xaac28487550cfe))))) (q (q (q (q (w 0xfc420c84a704ea 0x1d9c3ab811107ba 0x155422b84510eca 0xbc418783050a3a) (w 0x16042bd83a70ed2 0x151c4d586af1302 0x1dac3b6861d06e2 0x1d8c3ad858f0b1a)) (q (w 0x265230ec6ef0082 0x16343b5876d0e92 0x1db23a4c0410b1e 0x238a3b6c0410b1a) (w 0x1b3a471c5810c82 0x1b3e27f88e309de 0x1d5c33f82551241 0xf7413982eb0a12))) (q (q (w 0x107406a80f302ee 0x1d543b48369107e 0x1d9c3b48193094e 0x15dc15882c50eca) (w 0x158428e852f0a76 0x11e427f88030ab2 0x1874367886307b2 0x1bbc3ad87630eda)) (q (w 0x163c3b544ff8e92 0x1502020c04109fe 0x1d227fc55b0822 0x47c2244075875a) (w 0xd405f819a8c3b 0x1bbe02f819c8d9f 0x167a3a4c4310d69 0x16723aac121024a)))) (q (q (q (w 0x116a3abc123024e 0x3c396475b8282 0x1ac23b2c77b0026 0x4dc1764767879e) (w 0x1d9600487648edb 0xf0a471c26505d1 0x1dec3b2492190fe 0x265613682ea8ecb)) (q (w 0x1dcc396883903f9 0x994299851483fb 0x26b608f889a9357 0x26be08c849102e1) (w 0x11608681eb0089 0x198c2bf86791345 0x6f4117410d85e2 0x22f645e85088cc7))) (q (q (w 0x9ca331c5e70cc5 0x229414f49a38512 0x158428e82b10a12 0x1b3c21148a58ab2) (w 0x103c22a46cf883a 0x26c605e80c10842 0x222d2c5a50989 0x179c11649b3859e)) (q (w 0x26f61d383da9373 0x67a48cc0f31231 0x102c48e49c1817a 0x9ba48ec45b08ae) (w 0x271e28d85130512 0xd52413c3f3104d 0x109421089c986d6 0x27461f7851a939f)))))) (q (q (q (q (q (w 0xfbc28982890a35 0x274c137851a93a7 0x42c21f49d587de 0x1084208855506a6) (w 0x9d41f78513084a 0x238407c82af055a 0x4fc09d88fa8217 0xa8209dc8d511c2)) (q (w 0x1cf22d2c4a70b4a 0xb724ecc0f901e6 0xabc46649db8bfe 0xb624eec24904aa) (w 0x129c2c945ff8bfe 0xaaa2c9c1c703f2 0x7440d881e104ea 0x70445841e18c66))) (q (q (w 0xecc24049df8392 0x14224f0c57f0afa 0x1e044f1c2dd113e 0x129c28449e58ede) (w 0x27a616e879713cf 0xb6c44fc89f0a19 0x1dfc3ca87f304aa 0xbc428e89e293d7)) (q (w 0x1f924f1c5810af6 0x212c1a749ed9132 0x22e4286484b8646 0x27c62f9825513df) (w 0x15f24f9c5e70455 0x8f407449f58512 0x27e624587be93ef 0x108a4fdc83f1239)))) (q (q (q (w 0x232a4fec37506da 0x1a2c08549ff93aa 0x42e31982af04c6 0x161c23882fb11bd) (w 0x16642d7806c91bf 0x23d408687c880db 0x43624588df09b6 0x19c1e480a30d6d)) (q (w 0x57c2518233013e 0x170c31a822b0462 0x226c30186050876 0x278c468847105f6) (w 0x7e4253810d09c2 0xfbc21388cb1256 0x1b3c48283dd089e 0x6f40158039121a))) (q (q (w 0x24b447485870216 0x1e2c09f813b0222 0x4c424586f70282 0x19e47088d502fa) (w 0x143c085c4a71209 0x7e446c86010cf2 0x232c4958255125a 0x43646a83dd07de)) (q (w 0x24ac345859313fd 0x4342128349120a 0x122c3c5892d11aa 0x4440a08067119a) (w 0x246446a88e102fa 0x2752033c8d511c2 0x3cc16a80fb0d16 0x43646a88e100ce))))) (q (q (q (q (w 0xd2448281c70b49 0x24b44748523083a 0x232c12a80d513f2 0x238403380fb119a) (w 0x23cc08584de8263 0x4c445f829d0bee 0x7e408688cb04aa 0x3ec46680d5125a)) (q (w 0x116c495837b1272 0x2354470806702ee 0x121c345892e8217 0xa140b38273060a) (w 0x42c33082ef05da 0x116c22a893900c6 0x23ec07d817711aa 0x238403380f301f2))) (q (q (w 0x24140e388a08217 0x24b4124810d9256 0x238407d88cd01aa 0xfbc465806707ba) (w 0x2342098c8d50216 0x17cc43283050ec2 0x157209dc2f10b0e 0x15dc30f44a38632)) (q (w 0x4ec46b89048b27 0x117449688cf117e 0x18c22b85930946 0x35409882ef05d6) (w 0x23ec07d88cd02ee 0x106447080f301f2 0xfbc46583e900ce 0x24b2098c8d50216)))) (q (q (q (w 0x9541ee80d5021a 0xfbc46581310cc2 0x3ec46688d50216 0x192033c8e100ce) (w 0x1bda085c21d044e 0x238417d81830916 0x155c4888500821b 0xab42298421119e)) (q (w 0xdec27083dd0a3e 0x143c2858233037a 0x8b411884df09b6 0x180421d88f30cf2) (w 0x5e403c82d90c06 0x2354470806702f6 0x43449681f913f2 0x2774018881e8263))) (q (q (w 0x19c0bd81310492 0x4c648284a711c2 0x233446d82550bfd 0x1e40fc810d0262) (w 0x436482892d00ce 0x22e426f889d0a1d 0x129c46d85df11ee 0x26c449c88c08263)) (q (w 0xa1413983f111e2 0x4c40f882ef05da 0x19c0bc8079119a 0x2354465892d11c2) (w 0x108401989c88277 0x1a740074453884a 0x1d8446783010632 0x23ec02e845708ba))))))))) (q (q (q (q (q (q (q (q (w 0x23844fc81790b0e 0x2344086866100ce 0xab22d2c2f111aa 0x187c2d280310632) (w 0xbbc176826704c2 0x4ec46a83e902f2 0x1a4c468810d0cc2 0x114c1ee850f0cea)) (q (w 0x129c03388e102f6 0x233a2d2c8cb120a 0x16be2c38761058a 0x153446785570a01) (w 0x117421385af0ace 0x115c4fd84230562 0x6f41bd8033055a 0x136c47d821d0432))) (q (q (w 0x16c103823109be 0x1a1c34985a503e2 0x19ec33a85e711e6 0x161c09d850f0cfe) (w 0x24b443c817900f2 0x114c1f883dd13f2 0x129c03388e102f6 0x232c0868661120a)) (q (w 0x255a09dc8d511a2 0x434330813b0492 0x238403381791196 0x114c1f7892b11a2) (w 0x2384033817b11aa 0x7840188632821b 0x155e2ff82308277 0x95449581f90261)))) (q (q (q (w 0x1e4330813b119a 0xfc4482892d02f2 0x5ec22983ef1196 0x4c646a806711c2) (w 0x235423b84ed12d5 0x115c2c982ec8277 0xcc47d805d00b6 0x148c4fe84230ab2)) (q (w 0x27e443c8179068e 0x114c1f783f107d2 0x235403388e102f6 0x4c4086813b0262) (w 0x81c34888468277 0xc1417682eb00b6 0x114c08681310276 0x2384033817b02f2))) (q (q (w 0x43602d820880cf 0x2702098c1830905 0x4ee15682a901ee 0x6c40d781df1185) (w 0xaac15480f703a2 0x92c17a82d881ef 0x1566114800e85eb 0x1a6034806b1161)) (q (w 0x148a035c4a70a15 0xc142be4587865e 0x21404986aa8b27 0x1c5404086b68b4b) (w 0x37435145af8b4a 0x178e2f182308bff 0x218230fc0930d45 0xfbc2894661838e))))) (q (q (q (q (w 0x1c5408b86f68ceb 0x11c424e48618f16 0x2286033894a913b 0x157e1b883730abd) (w 0x190a45fc8ff0bb1 0x23063f0800f0012 0x1e4400780090e61 0x1bb637683c29187)) (q (w 0x1852461c0131185 0x4c38d8009001e 0x24f441e46158e36 0xf3c24f48cb8a2a) (w 0x1a242a648cd88e2 0x233e14582e88d13 0x81a468c9010a7d 0x8741034847908e))) (q (q (w 0x235642384130b02 0x14f2467c283119d 0x1194382453d91a2 0x10c436348d188c6) (w 0x10c436d48d78e06 0x27f426a48d98fa6 0xec21c804491b7 0x188c1e148df8846)) (q (w 0x116c49c839091c3 0xd244ce863a91d3 0xb2c4d948f5888e 0x1161bb804491f7) (w 0x5f21bbc14105d9 0x9cc17548ff8066 0x23fe07c88fe9203 0x1f52480c8ab1201)))) (q (q (q (w 0x234646886f908e2 0x24163e383cf0d85 0x15f2488c68f0f89 0x14bc2be491989f2) (w 0x24b6253877c9257 0x3fa4abc0850d61 0x12024cec421006e 0x104c23d83af10c6)) (q (w 0x8fc12286149363 0x1db6185876c9367 0x16024e0c305063d 0x14024d8c57d1362) (w 0xc1c2be44d589aa 0xb2c2ae49c98a76 0x1104240840f13bb 0x1d34455444182a6))) (q (q (w 0x1baa4f1c55b119e 0x218c23d87170882 0x1c6c38989e309a2 0x27241dc83b30a76) (w 0x110626986408773 0x79c4e4c98f0a01 0x1c4c38d854709a6 0x15cc121850083cf)) (q (w 0x11042a381e70ab6 0x79e269871b0e26 0x1c6c389898f0af5 0x1c6c389898e93c7) (w 0x27ee12189c093f3 0x19040f389e30aaa 0xee61dc861509a6 0x110430a853b13b9)))))) (q (q (q (q (q (w 0x263c18785848c83 0x27f62a887130e36 0xd1c276830f0af9 0x154430a89fd081e) (w 0x1c6c38984d309a2 0xa2c2ad49fd8c82 0x15f2500c53b13ff 0x27e629d8a0113f2)) (q (w 0x19044fc81e70c29 0x1c4c4e441e793fa 0xaa438649c98e36 0x214c16c824904aa) (w 0x16bc178822d0bbe 0x13e44d981df0b02 0x1c2c0fc89c90466 0x1c842aa870f0e3e))) (q (q (w 0x64a385c9e30a5e 0xd1c1eb843d0b2e 0xdc427b89b1124e 0x1c6c38986150e16) (w 0x27f432083b90ac6 0x27fc2c243b983ce 0x79c1dc898f0a76 0x1c6c389864113fa)) (q (w 0xee61c1844a83cf 0x11522c2c3d9068d 0x22f425f4597826e 0x1c2e0fc84da8c83) (w 0x3a245ec4630e2d 0x163c3fe40e9858a 0xb1415449278b1a 0x129c40e8588931f)))) (q (q (q (w 0x1d0608f8740903b 0x9d24e4c4310d91 0x278e1448511018a 0x10724fcc3830fed) (w 0x2f413a4907920e 0xab24fec2ad0552 0x18524ffc1df01de 0x1a12500c243047a)) (q (w 0x1f7447d800f0026 0x158247dc2cf0596 0x1d92501c41d06da 0x1dd2502c23b0482) (w 0x255c3ba4a078126 0x16403a495787b2 0x13ce25b84f280eb 0x11d2265c32d0995))) (q (q (w 0xf5c16b44758a6a 0x14d6248869a85af 0x1d8234dc0130e6d 0x12444db47378b16) (w 0xdf61b8837c8ec3 0x1ca2248c4911069 0x19c0204729867e 0x26de21c8a02906b)) (q (w 0x261a1c2c14d0709 0xc9c4e549879122 0xe2619283889397 0x250248ec9031239) (w 0x6544ef49418b16 0x264002809a93bf 0x26e0dd869a8133 0xc7a34dc48f0e89))))) (q (q (q (q (w 0x1e44461428d851a 0x24f42a185148e8b 0x26fe01789be9187 0x1302501c0791169) (w 0xc3c18f4a09894e 0xf3c3624a0b857a 0xf3c37b4a0d8f92 0xaf418f4a0f8d52)) (q (w 0xb0415e895c9423 0x285606082749427 0x285e13a800703a1 0xab250cc3550845) (w 0xa2450a4a1b805e 0x156a50ac17d0556 0xa241554a1d89fa 0x4c3384a1f8ab6))) (q (q (w 0x19c63f28009001e 0x137a510c13f1075 0x10342104a238706 0x289e0b18192944b) (w 0x24ea074c23d01d1 0x2ec1754a298832 0x225c3a682ea9457 0x23f244bc2ff036a)) (q (w 0x3bc15548fd8486 0x28be13488ca945b 0x1602332c66509bd 0x1a2c4614a3189de) (w 0x1baa51ac2691467 0xf3c23886ab031e 0x13bc29e8498946f 0x4cc0ef84ba9473)))) (q (q (q (w 0x1ce03982289477 0x2400780130341 0x98404d44b38966 0x28fe009819a947b) (w 0x1e0a2a0c40d0a81 0x32c0344a418a3e 0x1a60af815d0192 0x167a521c3ef006d)) (q (w 0x4dc22b4a4581b6 0x29260c686c8948f 0xaaa525c26905d1 0xd613484bb006a) (w 0x243a29ec53d0af9 0x1084212887906d6 0x286e0188a1a921f 0xdce1b983710ac1))) (q (q (w 0x1a562c586950e6d 0x134c39bc4ff1369 0x14a629481a6949b 0x100449986110e46) (w 0x15c42b784e50a3a 0x1a4c1af83cb084e 0x1c7c2d586991286 0x1c6438387110e2a)) (q (w 0xbfc30a81d505e2 0x11c42c680670602 0xc0c37583050e4a 0x24ce12a829c8803) (w 0x293e02f80631215 0x1b7c00780130d99 0xb7a366c6df0012 0x114408883dd113e))))))) (q (q (q (q (q (q (w 0x24342489f88ae 0x29463ee8013001e 0x294e00980090339 0x4c00780090e75) (w 0x20449f4a558f7e 0x24fe3c5871510c2 0x295e3e081c70ee9 0x4ee00581bd0276)) (q (w 0x56c06580c91161 0x170c118807b013e 0xb7430186050876 0xe9c280409f846a) (w 0x32e1c884ed0193 0x218c2bb855f0a01 0x47c3dd84570af2 0x1b6409d809f0222))) (q (q (w 0x1efc35b893f030e 0xbc43ce87bd0e72 0xb3c0ea83150dee 0x7e400c800b0196) (w 0x90c26987c30eba 0x1e2c189830f14aa 0x212a04fc067060a 0x142c1ae839b07fe)) (q (w 0x130426f84db0a1e 0x206c4798679098a 0x129c16c86030c02 0x1a2c43e87c504aa) (w 0x7343ba826f0f82 0x1e2c3e187bd037a 0x4444ed40cb8032 0x24fc09d817d0456)))) (q (q (q (w 0xa418a8067013e 0x7bc01f86b7004e 0x1d743c581f90196 0x90c17883050f86) (w 0x295439d84d3059e 0x126a013c313061e 0xa604283831242 0x5c424881170df1)) (q (w 0x142c33b822a807f 0x193c2f38836813f 0xf3c174849b0e62 0x29540ce8017010a) (w 0x4c007800914a2 0x109c033809b0376 0x267c2b0845d0a76 0x13e42c089ed0ab6))) (q (q (w 0x8cc123823d09fa 0x32e2a28975063e 0x8c426283bf09bd 0x180c21d881b11e6) (w 0x129c0e381f905b2 0x257430b8a5114aa 0xc143a282f104aa 0x12cc04d887d1182)) (q (w 0x27b4009800f0012 0x32c18783130a8a 0x4ec15487648277 0x26c00980090336) (w 0x6ec2a289ed001e 0x4ee065830f0626 0x3cc0f78a1503a5 0x56e00381930086))))) (q (q (q (q (w 0xb6c0fc81170dfd 0xfc2e4885305b2 0x25c21e815a8337 0x14041b9834707ae) (w 0x15842ba852f0a72 0x1c00a800d0ab6 0x134c0d98315060a 0x56e09d82430196)) (q (w 0x64a1d3c52f0ab5 0xc5409d84d31092 0x2694267455f8196 0x19de43f849a8c07) (w 0x1acc3c584650051 0x19c3ca86f30f1a 0x1f4425387cc8053 0x197c16e84df023e))) (q (q (w 0x197e32786450b52 0x197e32f84650935 0x14032817b139d 0x3e447f842482f7) (w 0x24741fb817b0352 0x144e7417b8366 0x27a237cc3f7029e 0x27923aec8531172)) (q (w 0x8c41e281c7097a 0x12f63ae85df0c4a 0x1d763c986b3010a 0x12f404289e70d81) (w 0x1fb412a889e897b 0x180433c84bd0efa 0x11441ee875d05ba 0x11ac1a58602897b)))) (q (q (q (w 0x206c03483c50982 0x19fc33d85c50c4e 0x129c04281c70a12 0x1e4c35986d30ede) (w 0x1e5c3c787870de6 0x19c25e819703f2 0x644f5845107ba 0x4fc1ee81a9004e)) (q (w 0x5e450a86f908a2 0xec40bd811102ee 0x1041ed8337072a 0xf241b989bd040a) (w 0x15dc2ba85390a02 0x157c0c3855b0a3a 0xc4c18282f10a8a 0x90c06581d5062a))) (q (q (w 0x4ec26983a702b6 0xf5c1a3401980ce 0x15d429c850106e6 0x134c12181b30196) (w 0x1eb42ad80278276 0x1a609d84d30032 0x197a0bdc69d0275 0x1041c1842703f2)) (q (w 0x1cf4398864d0ac2 0xcdc1e483850e76 0x1404005832f0022 0x5ec2bb8575004e) (w 0xbc4033801900d2 0x90c0658315060a 0x4ec26983a702b6 0xcbc195841c8033)))))) (q (q (q (q (q (w 0x1c2c47c829a804f 0x13bc4ae4069838e 0x32e00c82cf0596 0x1a612a84a700d1) (w 0x1d1409dc30505d1 0x674065861700d2 0x24528887d0c86 0x6ec007809b0026)) (q (w 0x138427787650966 0xb1416582b1096e 0x2692065c019059e 0x76c267839b07fe) (w 0x137c287850b06ba 0x1a411584c1098a 0x206c21d84a703f2 0x17cc45c85f711e6))) (q (q (w 0x1a60e382550536 0x4ec3a2815b91f6 0x182c30b887d1182 0x15140cf819d0c26) (w 0x12cc16287650562 0x6416582cf0376 0x21f40ad88c082f7 0x151416a815b908a)) (q (w 0x12cc16287650562 0x81600c82cb059e 0x1f6410285930f21 0x2425c84ab0f46) (w 0x6416782cb02f6 0x56c3a2417b8196 0x12ac3d187d90b26 0x15140bd800f0972)))) (q (q (q (w 0xb143b280cb0562 0x6416582cf0966 0x120433a87e082b7 0xc54528857b00d2) (w 0xb143b282b10a8a 0x1e8c25583430966 0x164c3a283450fb2 0x32c0ad80130972)) (q (w 0x15f400c82cb059e 0x32c0ad80130972 0x257400c82cf0596 0x56e00c82cf0596) (w 0x12040c7837d07b5 0x14041d785391256 0x64189857d0aa6 0x5ee065815b047a))) (q (q (w 0x218c19780151339 0xb44162819307b2 0x154c2808555036e 0x32c00c83130afa) (w 0x5ec23c815b047a 0x240406288e8840b 0xddc0a0820305d6 0x64162817b040a)) (q (w 0x32c0ad83131256 0x1ce104807282f7 0x143425382550f29 0x2143e24205914a) (w 0x1b040fc82310457 0x22e410287f30f2e 0xa7c2fb85f30876 0x27c44994205838e))))) (q (q (q (q (w 0x81610287930fda 0xdfc275842b0cd9 0x18d41e184db0936 0x19ec33e862711e6) (w 0x7e41a5c4a70a12 0x1df44ab86d10eea 0x1dfc3c087710ef2 0x3541ee82050ede)) (q (w 0x15c02c817d08b6 0xdce1ab83c900ce 0x255c368834b0ee9 0x1e043b887790efa) (w 0x3541ee82050efe 0x434031817d08b6 0x19c1b9822903e2 0xd5c28083c90416))) (q (q (w 0xf6c2408073027e 0xebc22e81890306 0x275a086c23d0a02 0xf6c0c9836908f2) (w 0x82209fc3af1256 0x120411488630022 0x4fc0c780a107b2 0x14e428083af021a)) (q (w 0x15f428e85530aaa 0xb4416282b10ac6 0x24ac11e81b70032 0x20d4065815b0626) (w 0x56c189858102f6 0x163c34c40a18196 0x1934232873c8197 0x4fe2c78818821b)))) (q (q (q (w 0x56e08f81290dd5 0x5ee0e380dd0dc1 0x81611688310921 0x3c00980090c2d) (w 0x4c460434b8fb2 0x13841bd84dc86af 0xdf607d82aa86e7 0x1fba1bfc9f30bb1)) (q (w 0xa21cac783038e 0xa6359878b079e 0xfbc49c890f08a9 0xdb41ba87fe874f) (w 0xda41b887fe86db 0xdb4265890686e3 0xfbc22a89031216 0xf66132820e8763))) (q (q (w 0xffe07380ed0339 0x156222dc0931125 0x261a02bc05b00ae 0x16e198832f0672) (w 0x126e18082031495 0x192225ec8510895 0x2040b844cb8b76 0x11a430c450d8252)) (q (w 0x10b44b0446988da 0x14e647984da88db 0x16421f3c3fb07cd 0x26a42ec4553824a) (w 0x157e1e786988ab3 0x135e2b884d70895 0x5d616e885502e9 0x16422bac53313b9)))))))) (q (q (q (q (q (q (q (w 0xd7c307457b81c6 0x12420380a5003e 0x127424f856f0742 0x57c0ae817102de) (w 0x170c2d386350d26 0x11c416d86050bfa 0x163424682fb022e 0x296232861c8093)) (q (w 0x1a620aec52f0afd 0xd7426743a188ca 0xa6a2e1c4c1098a 0xa822fec2b9037e) (w 0x154a301c23102da 0x7140df859b0242 0xb6417a860305f2 0x16a42fd85e712e2))) (q (q (w 0x3842bd42f58bb2 0x7140df88ae85f3 0x15ba0f9c1f303ee 0x7e445f455388c6) (w 0x234043859c8af7 0x184e062826e8c17 0x1612321c8310459 0x7e416c458587ae)) (q (w 0x197e04283c28c93 0x13aa107c263041d 0x19742e1466d8cde 0xa1414582a88cdf) (w 0x19ee04984908517 0xab233ec081106d 0x8c40b981bd01aa 0x118c49b850c8cff)))) (q (q (q (w 0x85c036469d8b1a 0x35c06d83a50096 0x25640af82dd0ae2 0x17442e285a910ca) (w 0x45c17d864f0c8e 0x1b648d825e8097 0x4b62cc85c10259 0x57e0b988310461)) (q (w 0x1b60cc80af00d9 0x1eea10bc8810ec1 0x128423183a5879e 0x281c3864571893a) (w 0x1be604981728b8b 0x1d760dd800f14a5 0x26a3ecc4b70af9 0x1f8211fc23f048a))) (q (q (w 0x1f841ab42459122 0x1f861848a3086af 0x1a6a282c0630a09 0x1054069483188c6) (w 0x118c35c40b5816a 0x22f439240d38d8a 0x11bc2358618882b 0x198e33182ac908b)) (q (w 0x198a428c129105d 0x198e35185d901aa 0x28b243ec1f90ab1 0xe7c10a487f8492) (w 0x112a10ac56b0ade 0x259434c8881072e 0x28f44bc456b88c2 0x1400381489123))))) (q (q (q (q (w 0xcdc24384588293 0x11661978339065a 0x546002800702a1 0x27f244fc1290edd) (w 0x23243fa48a583ca 0x22f62698848915f 0x39245fc00506a9 0x201c15040e58b6e)) (q (w 0x201e12a896e8b6f 0x2c42cc85c10255 0x166623c85808257 0x17063fb84630f9d) (w 0x156a460c0c305d5 0x7e44c248c98a66 0x7e4332853491f3 0x23ee10c875c8ccb))) (q (q (w 0x28e247fc1c71411 0x45c0b849018626 0x1fdc05087f49207 0x247635289c09237) (w 0x1e5438f850d0d7d 0x1c5428686b69243 0x1bfc0498902927f 0x240e3ca87c30e3e)) (q (w 0x1eec38b8093007d 0x8f433849578f1a 0x1acc0fc86be92bb 0xc4c187867092c3) (w 0xa3e1478514930b 0x1ff438189ad0fa5 0x255a4cfc7990fea 0x20dc3e149a5935e)))) (q (q (q (w 0x124439248378f16 0x11c51649a98f36 0x24c387404781de 0x7e42ab49ad8f16) (w 0x26964d286f28aaf 0x27fc18f403f807e 0x276e19e804693af 0x4ea490c9210f9d)) (q (w 0x8f418f49dd8492 0x1b4c33d86c893cb 0x1cf24f3c6d90db6 0x4e009800f0012) (w 0x1cf618f82470325 0x27a636c84310f8d 0x1ae24f5c7270b01 0x4a4f8c6b30cf6))) (q (q (w 0x10c43cc40138f96 0x27a44f3867b0f97 0x10c435349f391b2 0x127c4f483cf0d86) (w 0x1d7409d49ff893a 0x1ba421887fc940f 0x1c3c4d689a4942b 0x1f2e3e586d2934b)) (q (w 0x1f22518c4710e05 0x2832529c6f708e2 0x2966250849d08c6 0x296e4ff84631429) (w 0x29623feca310ff9 0x1d243914a3194b6 0x51e0a384588e93 0x1e1c3cc87570a51)))))) (q (q (q (q (q (w 0x5c424880db0e5e 0x1ae222cc4b102e6 0xd5a294c7bb010a 0xa2c4fe4a5b9282) (w 0x5c431c83b894bb 0x118c49b894c94bf 0x25e44bf809a94c3 0x27b404d497f8d16)) (q (w 0xc44186801294c7 0x1e2c53087ba861b 0x187c430882e94c3 0x24060da890090c3) (w 0x28f417488970eb9 0xc1443880a11202 0xd1c2a882d694cb 0x12e44db891312ee))) (q (q (w 0x1a841a0838485af 0x51c0c982d70a86 0x26c11e831f0622 0x98c33a83ef0972) (w 0x10820a3c68b12f2 0x19d41f7883d0822 0x51c16288cb054a 0xe44e741478d16)) (q (w 0x261a2a8c2ad084a 0x10444bb4a678886 0x4040a34411867a 0x19d4208883c828f) (w 0xb1402d868b07de 0x20f634585128823 0xc5c0b081670909 0x6bc0d88243063e)))) (q (q (q (w 0x64a0a3c1470582 0x6c418b831f0482 0x8840b44241835e 0xc7a110c311063e) (w 0x8ee11d80a30446 0x8ec23f82210325 0x203c19d833f0136 0xe40158423087e)) (q (w 0x54407e8a1b055a 0x1d1423186ac82a3 0xe4a110c0130ea6 0xab41db81d1000a) (w 0x10642c384fb0906 0x156c1888223044a 0x8f44f1831f132e 0xb1444c897f12f2))) (q (q (w 0x1ee4025864c8477 0x4419087330f12 0x109c24e809d05ae 0xc4420e88d10326) (w 0x9ac07e831f06aa 0x25e42a88513047a 0x2264080868b12fe 0x12e11d82c5136e)) (q (w 0x295452883830441 0x85c3c642218026 0x66c2e4879b0de6 0xdec3564217807e) (w 0x24c4d680650f76 0x23440a5821700f2 0xbc418882230436 0x354110823d063e))))) (q (q (q (q (w 0x5440e8819f055a 0x25e4124826301a2 0x52e1f583f307ba 0x295452888310ea5) (w 0x15c435c41518026 0x19142508a59141a 0x42c08881710b8e 0xcec280819f071e)) (q (w 0x105c21f880f0076 0x15c201dc427008a 0x28c406987d511b2 0x11fc0b4404593fe) (w 0x67c1aa806f0676 0x13c4038822881a7 0x141a98209068e 0x17440b8811101a6))) (q (q (w 0xec21180450c9e 0xc440c785af0132 0x267a01dc23d036e 0x171c429864512c6) (w 0x256a038c8d10b92 0x27cc4d289570252 0x34e08088d100e2 0xea085c9a90fa9)) (q (w 0xa940a880d111b6 0x52c46582bd0546 0xfcc1f580d30d16 0x12c02d810107ba) (w 0x110c4bb403b828e 0xec3458987067a 0xee0a3804b00b6 0x12e2d788130089)))) (q (q (q (w 0x16e3e489e914c1 0x5ca068c18f0095 0x16c0c7809300e2 0x902038c1010096) (w 0x1a2c28d40d181a2 0x6bc4be886b0832 0x10644cb40d38582 0x134c0f7414b93c6)) (q (w 0x52c4db80430486 0xb0407e80d3054e 0x7944f1855a8087 0x10c15582ad0aa2) (w 0x10e1608241031e 0x342069c18f0481 0x34602182c101aa 0x1941c783ab0191))) (q (q (w 0x193c2f3823103e2 0x5842d78099008a 0x90418f80d302ca 0x7940e681df10ea) (w 0xaac156826b037a 0xec02182c101a2 0x5a201dc1470202 0x1aca021c31100de)) (q (w 0x5bc04086b90252 0xd0421f406582e6 0x2660d88a3280df 0x9a4064c2c512f1) (w 0x2ec07e81a081a3 0x12cc180849b05d6 0x9a444b80d11186 0x51e3458a2e81a3))))))) (q (q (q (q (q (q (w 0x52e13482ab058a 0x28a44da40d181a2 0x79451a82ab0d16 0x225c06882c112fa) (w 0x24da01dc03b04d2 0xf3c4b040d188ba 0x139a0a8c22d0942 0x9d41428289143a)) (q (w 0xec16280c9017a 0x235c25487f88193 0x1f2c50a843111b2 0x22044328645093a) (w 0x5cc2e485c710a6 0x16c0c7809311a2 0x19c2025c1010096 0x27a202dc75314b6))) (q (q (w 0x21820b2c1010c3e 0x187c3df41ef831e 0x6ac09a80428413 0x28342388a0f029a) (w 0x41402d84a1018e 0x19144ff845d02ca 0x5cc2e585c70b76 0x1c42d780f501fa)) (q (w 0xec06480d50202 0x10e4bc82bd0562 0x10e02180d503dd 0x191441b816502a1) (w 0x5cc2e685c70876 0x8cc12380d50b5e 0x9d4153828b1422 0x324021803b017a)))) (q (q (q (w 0xb1450f87368087 0x1f141e786c080e3 0xa1427e84e6818f 0x1c4271800704ea) (w 0x1c616282ab055a 0x3263c5893f0f75 0xbc418684590aa5 0x8cc11b8235063e)) (q (w 0x42c06489f1045e 0x179c2e88865007e 0x16bc022864f0c8e 0x1d422b403f8202) (w 0x27fc088845d02d2 0x17942d3863502e2 0x284439e8233045e 0xaac0da8285050e))) (q (q (w 0x1162d782ad037a 0x341f880c111d1 0x1c401f804504ea 0xab40de82ab0202) (w 0x285a01fc03b0086 0xfc123831f050a 0xec02182ab055a 0x1c06289ce807f)) (q (w 0x16a022c633055e 0x1f1a02dc6710862 0x250408886c312a6 0x117450680c708ae) (w 0x28c40b89ff0942 0xcec2808391044e 0x10241fb843f101e 0x243411e8423084e))))) (q (q (q (q (w 0x1c01580390062 0x74446d805b000a 0xfc15882bd008a 0x40401d804300e2) (w 0x1e6c0fc87f68057 0x22a41d584568063 0x191425083c90a02 0xfe0b9804b0b8e)) (q (w 0x784021c7510aa1 0x6bc2d7803f01aa 0xc7c0b3816101a6 0x73408082410486) (w 0xb044fe81e50e6e 0xfe01d802b0362 0x3540f087510841 0x26d436180810d46))) (q (q (w 0x6c44fe81cd03ca 0xb0406984270582 0x404015803f0862 0x3a4448402b8076) (w 0x1f1a01fc2c51132 0x82451e404b8c3e 0x2052038c97913ee 0x1c4158861f1222)) (q (w 0x1c601f80d50096 0x1401c843f0d9d 0x6ec0e8833f068a 0x27dc1568261147a) (w 0x1b0a03ac03f12f2 0x250c1e787fd031e 0x294a064c7c71032 0x5c404985af031e)))) (q (q (q (w 0x140410e82ed0222 0x250c41683c90b4e 0x8f418080c9027e 0xac415e805b11b6) (w 0xfc080807100ea 0x225a02dc03b0056 0x6c4526407184c2 0xe3445440758582)) (q (w 0x79413381a90a02 0xab41558457039a 0x5340b880d50222 0x23442d380930c3e) (w 0x20b41e4845d14a6 0xc0c0d788191286 0x3261608243063e 0x238202dc02b00b6))) (q (q (w 0x183a069c645079e 0xf1c1e2839700aa 0x36c0b884230692 0x12c04980d501ae) (w 0x10bc215842713d2 0x1f8c3a787b30202 0x20b42d386290862 0x16c015803f0097)) (q (w 0xec03a804a8057 0x1602015c02b00b6 0x24c277817301a2 0x2844c287c70ce2) (w 0x12e18989e48077 0x16e025861f14a9 0xac415283f90a29 0x83c06a803b00b6)))))) (q (q (q (w 0x20fc4d8403b8d16 0x16e277823d0a02 0x1f943da867111b6 0x207a068c0a1130a) (w 0x16a06dc09b0012 0x1a2c10780db0626 0x16e05088db10f2 0x19d42be83150901)) (q (w 0x12e41a184b710ba 0x1a2c01d835100b6 0x3a606a88608077 0x26944ab88f91205) (w 0x20b42ec85a70b52 0xaac124855107de 0xc7c18a80e901eb 0xee01d82c10486))) (q (w 0x3a60b1844f0291 0x67410384ef12d6 0xbac197875100be 0x9a4182893b0276) (w 0x1dc68b0076 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,657604719695413264),(12,16980582584),(19,1769667),(20,65893320060433422587740207),(21,623977093985826667558624026649),(24,1135009369000632363),(26,1094477526137757831),(27,14497235079),(29,5132051323897151307081267766747167),(31,136901748514984),(32,770094),(33,101167351906451),(34,1089973376687325334),(35,65289816507440175504367752),(36,309515235402071392051897032733),(37,16980050093),(43,584376614251204040031361687691),(45,9335147001363092013206),(48,13318999609771288756258),(50,708167595791243879978815971350),(51,95),(52,19940752678828459972228400124432670767),(53,13651113095330943262770),(54,282270278373146871828672757766),(55,1117012018358452376),(56,12550856885),(57,4787153802824199158615353953747082),(58,1135044011536867497),(74,139100771664026),(76,1135043461848121513),(77,1026919683100868776),(79,287236849347309189185243791398),(80,2072825),(82,12765570287405265018909),(90,1103480875222524053),(91,986391685037965469),(99,133050571571281),(100,5111630265009505502436153423683615),(101,66526762467408),(104,1139509673046753400),(105,13023824697839591759886),(109,8412539555310954938518),(114,14462490561363849658374),(116,995411526730080391),(117,100616656593031),(120,1094475876803010707),(122,330785368930470686665056873663906475008031),(123,76169189653280006656483484),(134,8043483057952845250653),(149,1683603422718953213516427619811334),(150,1825580289944514897476308764278790),(152,138553297944735),(153,1094477526137757864),(157,139100771729578),(159,66526762434640),(163,9298276039460415545527),(165,1135040709310996630),(173,711654509138894875),(174,1139547611231649980),(175,28411490944058791454490638),(186,232750863449850680044907839502),(189,5608057922228349820951),(191,14094483479),(197,1089975025887764626),(205,4421951559300291827038769018822670),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(225,13208413748962376736809),(229,8929066404872709161106),(231,12416630951),(232,11275657350),(233,12215181446),(236,891425031574011810672575840326),(240,8929061901821495361670),(243,1139547606466412574),(249,2028404386284037923464322595741730),(254,601707171482019217629267410998),(255,10994736874783114616842),(256,10994736881380184383498),(258,27505239328232134907518990),(259,11544125578),(263,1139544311555612853),(266,517250467903347457704092858406200857395266),(277,1089933785140699151),(287,1026919683100909713),(290,15369650290),(301,14757656497436332810258),(302,11289920813158069854226),(303,11289920815357093109778),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,1089973376486105234),(319,777500098112323837167787278395),(320,14161502355),(326,134702792351920),(327,1094498966950027442),(355,1558314196654440474),(378,1427417850506677007530128195947216313386287135),(380,117570471175457090184601610),(409,14794739153262386675778),(421,98967590600806),(423,1468216364308684806),(424,139104530219221),(426,13423403142),(427,1089970077414260850),(438,133606300934345),(440,133605361328329),(441,1630433370859986986),(443,986391685037899935),(446,101167352135839),(447,4722789847626051567654),(450,120960977617100),(451,12175256455500821782538),(452,262473514573395310948597170186),(453,14496194583),(458,1116992771199459367),(464,576512435457490973),(466,119852807888913),(467,1094500068474699926),(472,1094502817858281626),(476,104576031423286146071388186),(480,6715326495144419672203),(492,1139544311555645621),(498,1522266157712302098),(499,1522279352187379730),(506,118760679161939),(507,1089990970819895442),(511,873792346222944394),(512,103916399476766),(520,1135040711458496695),(522,1135026963468754974),(527,118761349890119),(537,297135835857880420980431011864),(539,1026940025743884441),(541,3481903),(544,16711876777),(545,133605831155925),(553,14094090383),(557,28412671562706054902177814),(564,15053106169082238533698),(566,12987084355170590122057),(569,2515266406971510306941989988876316),(570,1139544312226996437),(573,9335079443521531822237),(577,138553297944732),(584,1288079525166702606),(588,139104597016749),(589,1094477526070567051),(593,136905573990589),(605,1094477526137757862),(606,232760536037143348928926007322),(609,1612416766616059942),(613,2892057),(614,1621353597059530792),(615,1621361843598065704),(618,9150648024434629542056),(619,517286689427102108695301729244003095109658),(627,136901815623856),(628,8929070911221921120426),(629,1639378441399271468),(633,138554371711148),(639,76171514204269013099806900),(642,15906463915),(646,86441664500191848225300497),(651,4722888963654916227154),(656,113643749955256794804297784),(657,1121521666105114818),(658,119305602318428),(660,981863889644150799),(661,13724936101522781667380),(662,921139219441970303187357958226),(664,1121529913046376658),(666,12765561280205473407007),(668,1914089222441812010),(670,9335169527061367193780),(671,1117027414004367540),(672,1135041812513841332),(673,1135043461982617780),(675,1026942225639678146),(680,115461070446742),(683,32340979549720044529565710),(684,4722789854223926640666),(687,576512435524591633),(690,139104597278925),(693,576512435457466394),(698,136905506881717),(701,38689574254271261716135983),(705,76473708738656327737770163),(706,1026937277300359313),(708,28455207006),(712,14351864145614343323654),(713,139104597409979),(714,14499438098204019736582),(715,990912328639144093),(716,1139540462795194525),(717,14315123789751604543522),(718,14942159955973048975366),(719,15089733908562725388294),(720,15089887040847405711394),(721,4722789852024635015190),(722,711647911263723535),(723,3514655),(724,3547451),(725,27717009502),(726,3252489),(727,86871082655759),(729,3252501),(731,16624574905800796888285198),(733,3449113),(734,3514649),(735,3547417),(736,138553095700573),(737,108816532174561988472799270),(738,819741997224288271),(739,3383583),(743,576512431430516750),(744,3547423),(745,14499591230488700059682),(746,14647165183078376472610),(747,14499591248083033849922),(748,28992077918),(749,1139547611231617208),(753,4722789847075960176654),(755,3547439),(758,3186995),(759,1089990971155439762),(762,4722762843622621134918),(765,3547447),(766,11437526291494759424041),(767,4722789851473268383758),(769,6288294709540321106910483858055195),(771,1693419988129865753),(773,122406174417886809864421391),(774,14647165200672710262850),(775,2028448957264014187361744988487686),(776,14942313105852063088706),(777,950361788171845811),(778,810742502202261534),(779,80273610948710),(780,15052993570294320398402),(782,104575551798932480008347677),(783,4722789864668481708054),(785,3383631),(787,3481935),(788,3514703),(791,3187027),(794,3514721),(795,3383643),(796,2842911),(798,3514715),(800,35063091988392191936053318),(801,1292559484488859662),(804,11585037196439035723823),(805,22482518110),(806,702641815480746012),(808,2973999),(809,3449191),(810,11585073225236054728730),(815,100948774286038799349047313),(816,38689426680315922522431502),(817,455617247536057158073671999502),(818,264948790484262715057731133471),(822,307042076661049923723839471650),(823,123323642009937538569273382),(824,1116991675178483832),(825,134702725243050),(826,134156727894235),(827,1508757558390358096),(828,3449203),(829,10551947481162623344671),(830,91277847249875045982658577),(831,6125995857622615339517438234714126),(834,80273610948714),(836,38690090862203211298308152),(837,227),(839,1134973634403524686),(840,136355885244595),(842,4612231017210527318076),(843,4722929496601989464156),(844,70375053164624),(845,4722848418613416312911),(846,309513422935809783131481038865),(847,28186771550),(848,136355885326525),(849,576512431430483982),(850,1139513522478481561),(855,626472924218563573681246240962),(858,8389353560),(870,810742502202212376),(886,12802463769505168965646),(887,873792346357121158),(892,10551960991960700018710),(900,13651153627726985224245),(901,13355929156955920621615),(915,121504625573976),(916,1135044011537137865),(918,819735405792378934),(920,837749804301860922),(922,118761350127763),(925,80273610948686),(926,846777895619887256),(928,38689094629935189449990173),(930,837768498281513018),(932,9150296698026646028313),(934,11544125595),(937,1135006073687965820),(938,123615100291544634567647238),(939,122407096840658888262115334),(941,986403780672577695),(942,1026919682631098536),(943,28411823044005510452027406),(944,12765709898993713274909),(946,819754099772031030),(947,819734302455095350),(950,1139531114798727325),(979,539798683541831705747122258066),(984,102816283836554),(997,1116994972370542650),(1004,139104597352636),(1008,139102986395821),(1012,102816686686381),(1022,1135043456009175133),(1023,133605361385670),(1024,1504246261309063238),(1025,136904768684185),(1026,11142049619144025038865),(1027,38689869402176441069002778),(1028,2941231),(1029,136349643227225),(1030,3449209),(1031,1117012018828288152),(1032,2892063),(1034,4722911482202540408888),(1036,70375053131856),(1037,3481959),(1038,38689869460746878073749542),(1040,4722911475605470642232),(1041,133605428519114),(1042,1026940026280878283),(1043,133605830647955),(1044,11142297321521979711530),(1045,91280836198875739233411086),(1046,28723642462),(1047,576512431430516758),(1049,101167351095319),(1050,46),(1052,8965991420966902775942),(1053,100615985512590),(1054,16376553682),(1056,1364642366220353550),(1057,1288059732078305294),(1058,15052993575241854238749),(1059,139104596877450),(1060,136904768422041),(1061,30226244894692669781499910),(1062,3449143),(1063,1139544312226742453),(1064,4722789871266356781078),(1065,3416379),(1066,2580767),(1067,1134987379708313724),(1068,10551960978765486702617),(1069,1292563883072208918),(1070,16980418780),(1071,2547999),(1072,460561452939996903544759509014),(1073,9335079443522806939842),(1074,3416445),(1075,136905573728409),(1076,1139547611231355033),(1077,9187573042176412975271),(1078,14315123807345938333762),(1079,16309330098),(1080,16980418748),(1081,139100771729562),(1083,842260551895662682),(1084,1597590),(1085,2580791),(1086,38689574254271261716111386),(1087,101167351930931),(1088,3416411),(1089,2744607),(1090,136350046101534),(1091,136351656714294),(1092,711631969956159518),(1093,1089957978155278366),(1094,1103501219409182857),(1095,16644055142),(1096,8412557571909225906344),(1097,28411527860064937010446350),(1098,837756402579324955),(1101,94905289007684416478355482),(1102,12987084357369613451293),(1103,6863008500583537827867),(1104,2066283061724846407694),(1105,981884780365078567),(1106,73148609107194111763841193),(1107,103366643761203),(1109,102816753819802),(1110,16926990841658739207225358),(1111,136351925076011),(1112,2028404384168011861222355525255174),(1113,2170465435547780508135207559380998),(1114,87421510336535),(1115,9298275992726473170974),(1116,3416435),(1117,11142315338119445266446),(1118,136901547073689),(1119,13423403147),(1120,950362888019001491),(1121,9298276039463032750258),(1122,76169189653278356986470556),(1123,1135009373028163740),(1124,1121529913448792245),(1126,106390195055571872789012497),(1127,102816753819818),(1128,138553096110173),(1129,990912328639144095),(1130,1139527816330961034),(1131,1116978479696125980),(1132,1117012564556595289),(1134,13208332681418425950255),(1135,616553988218233288327626342535),(1137,1094478076094881962),(1138,995415378108162204),(1139,76472970792326687528386754),(1140,120410617364618),(1141,1117027414004408500),(1142,1139531664621740211),(1143,139100838338653),(1144,990912328639144083),(1145,3481963),(1146,492728548786953075409384194062),(1147,3416427),(1148,94904624852840169098043423),(1149,1026919682966642856),(1150,12617965737),(1151,108203104088588605979025455),(1152,139104865894573),(1153,86445059002895916090507311),(1154,136349106503761),(1155,128107601871042),(1156,139104597278907),(1157,133605361270938),(1159,1026942225169875094),(1160,1135040155125456974),(1161,136905506963669),(1162,118761349931155),(1163,14094508182),(1164,139104597016753),(1165,8322482282),(1166,1139513521874501785),(1167,1094478076094898330),(1168,708167595791306957865349791791),(1169,136905573728361),(1170,102815948423322),(1171,16913465473),(1172,1950091627960090650),(1173,1139547611231781052),(1174,819718361281486902),(1175,133605831188693),(1176,1094498968963555482),(1177,11437499272096421175318),(1178,6715263390866586460175),(1180,120410617782426),(1181,1094498968359362743),(1182,133605831123122),(1184,4612231017210527285304),(1185,70375053164632),(1186,4722789871818260496410),(1187,10588854486707538051098),(1188,68725584314442),(1189,28411823044005510452002830),(1190,1288079525166702614),(1191,986391685037965471),(1192,851282596369686674),(1194,4722762843619399516182),(1196,10551960980964509982742),(1197,4722780864069048614938),(1198,1116991675514028152),(1199,1292563883072307222),(1202,27918336094),(1203,576529478089113629),(1204,12802463742563576889358),(1205,139104060407995),(1206,4706014259679983407852216439144582),(1207,4722789854223926706202),(1208,4722789853673566847002),(1209,828762948696940713),(1210,12617973929),(1211,118761350299842),(1212,101167352135848),(1213,2515308503280075497729613917339700),(1214,100617260703910),(1216,1139547611231781084),(1217,9150539939143084458167),(1219,9298276039463033012434),(1220,1139531665762771132),(1221,1139547609419415733),(1222,986403780672577675),(1223,136901480038566),(1224,102816283861146),(1225,128105722544297),(1226,1094478076094660755),(1227,136905573990583),(1228,100949106390483070995275783),(1229,626472924513747514806054297794),(1230,7969939295830436675730),(1232,14497136663),(1233,1103514961828012178),(1235,13318846477486608433158),(1237,1121529913046163637),(1238,837756396002205711),(1239,1288079523287638030),(1240,76473265980763713637466300),(1241,810745250310135838),(1242,136904768684215),(1244,1950085030084952078),(1245,102816485294234),(1246,114912589840528),(1247,14094033031),(1248,139100771778736),(1249,14496194631),(1250,139104060407965),(1251,8966135548799832473746),(1252,711652312129151006),(1253,34458075586179676921987090),(1254,104576031423286146071412815),(1255,14094090374),(1256,133605831172274),(1257,133605831172277),(1258,8966135553747634798738),(1259,846777897297715353),(1260,981872140075745370),(1261,65289410679070553894232200),(1262,139100771663923),(1263,2089335797133173826439968242941962),(1264,9335151499467107565724),(1265,134704335896755),(1267,86446239720618525666435096),(1268,136349643120718),(1269,9335115454171776270424),(1270,15369437304),(1271,1878064824006098994),(1274,1139540460714762419),(1275,12550865069),(1276,1134975281925840971),(1277,139100771778729),(1278,8929061902373466046630),(1279,106394622395774244099965020),(1280,98967926063134),(1281,87421509361679),(1282,819754100107386934),(1283,76472970648195005167272104),(1284,13208386729564038815782),(1285,139100503318704),(1286,138548129792081),(1287,85771571306524),(1288,103366375415984),(1289,101717107900462),(1290,1135043455740772441),(1291,8929061900174174257319),(1292,118760678801542),(1293,101167351849095),(1294,136905573728433),(1295,9187523484988258820246),(1296,986388934379552907),(1297,13355924648408021327914),(1298,134704671662230),(1299,995382389470593168),(1300,8966135552648190288023),(1301,846779546229465235),(1302,101167352135833),(1307,5829734128378366779422),(1308,9335169527058145902765),(1309,1094477526137757873),(1310,8412557571359201657000),(1311,564559297457987292910505246854),(1312,9150404784419448447030),(1313,133605361385607),(1314,1012654900665982928595003260938),(1315,990912328102273181),(1316,86871954931736),(1317,1094478076094898346),(1319,133605361016971),(1320,98967590600810),(1321,138548934844494),(1322,98967590600782),(1323,100060793004071),(1326,8929075414271926919334),(1327,264947581558443103175456276494),(1329,6789212565475876470904),(1330,1139543759182553256),(1331,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577036,get4 s2577036 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577036 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c0dd8009147d 0x3f618788ec8013 0x2182085c0bd04ea 0x25e4121831f062a) (w 0xf40d180cc826b 0xf5431685ad0b66 0xd8c2028155014e 0x4d41588107020a)) (q (w 0x1a8c040808d0216 0x117406a861f105e 0xf641685bd073a 0x3f4021c04304e9) (w 0x217406d410b8556 0xaf416080a11202 0x206422e803d0216 0xf6015803b1286))) (q (q (w 0x42e53282c113f5 0xee015803b007a 0x3d408b80d502e9 0xc7c178831511ae) (w 0x1f2c02586710486 0x24c345820f115e 0x187a01ec0a113d2 0xf416080d101aa)) (q (w 0x28434589e9041e 0x7644e1852c807b 0x175c19986590d02 0x194c26f84db0736) (w 0x259434f88f71172 0xf43fc880b094e 0x1ecc2138563115e 0xf605087f50fc6)))) (q (q (q (w 0xf740b88383128d 0x146c049811111b2 0x1a2c4f482eb13a2 0xf4182810b04d2) (w 0x10ac21784310fea 0xac08080a10076 0x10941b5843e8057 0x1c13a403b8842)) (q (w 0x27f40f281d112f2 0xf64da855d0a76 0x3464758a250a7d 0x3a64b580e90339) (w 0xaac15681df1479 0x4d618288711382 0x250a0a4c2c101b5 0x1c543928819146e))) (q (q (w 0x278c4bb414d8056 0x157426984d112f2 0x10c439182c5136a 0xac389814d084e) (w 0x25e41318614829b 0x534162801882a3 0x9244e887168033 0xc542ac857b02b6)) (q (w 0x90c0fc831f05e2 0x12c34581510e3e 0x586015814d0e1e 0x10c418984ef13d5) (w 0x58415e82c10c2a 0xac00c8723029a 0x185407e897882c3 0x229428041658096))))) (q (q (q (q (w 0x13840b281b10486 0x1c3c38f888b0e16 0x250c1e4845d0e3a 0x23dc218814d027e) (w 0x64391816112ca 0xc4c24c41618056 0xb0440a86150a3a 0x10c40b082b1057a)) (q (w 0xac0a680190e46 0xaac05d86ee8033 0xd420082eb05d2 0x280201ac71304d2) (w 0x4dc18f82eb04c2 0x1c5c23886eb0802 0xfa05dc6b51286 0x10c4391807580ea))) (q (q (w 0x1c9400c80350176 0x51c39040bb8056 0xb1439184311282 0xac39280bb0562) (w 0xd408540bb8032 0xd601580190176 0xbac10e80c301d1 0x9a424d8a4b1276)) (q (w 0x1a2c08580c3860a 0xd415e82c10c2a 0xac38980190176 0x1bfc33e86f28033) (w 0x250c2f384710d52 0x2042e7402b8bb2 0x1c143628035822e 0xae119802b0f36)))) (q (q (q (w 0x226a05dc0810cfd 0x1a9a074c5c910a6 0x3140f0414d831e 0x108c21082ad0072) (w 0xe621380ef145a 0xab41f581e3008d 0x2562023c0ef0842 0x1b7436380491066)) (q (w 0x27f2062c6d50d96 0x3a2077c979142e 0x31636380c5022e 0x169c2f380bb0299) (w 0x7e4062882d0bb2 0x6436986e90dc6 0x1acc2bd86be8177 0x3a60c680ba818b))) (q (q (w 0x1cfc3d180490df5 0x26c3a287530956 0x35407a40498492 0xbc406280810d46) (w 0x98c024823d063e 0x12607489790492 0x6c40d7831713ad 0x11e2138046818b)) (q (w 0x3a405d80c50091 0xaa024c0bb0322 0x3bc1428a110072 0x12405d80c512f2) (w 0xae05d819101d2 0x12601580191491 0x1b2438f887f0af5 0x1bac17d870f0032)))))) (q (q (q (q (q (w 0xac38787250092 0xe0405989ca8057 0x220447c82c70892 0x10a421685c910a6) (w 0x118c34e81290a1a 0x12420886da8093 0x1b740c786e30d4e 0x1ba416286e70d92)) (q (w 0x6401582c30da6 0x6f402240498a06 0x7e42f380d50462 0x20437185d90d46) (w 0x1b4c364818f0d4e 0xac00c82c30092 0x1b8c17d887c808b 0x1ba402286c7022e))) (q (q (w 0xac16186c90da6 0x13bc2cc402b8032 0xc7c16086cd13ce 0x169c2f3822d0466) (w 0x7e4049882d0bb2 0x1a2c371820f0db2 0x11636986c9062a 0x63c11988050d4d)) (q (w 0x1b32024c315063e 0x12415e82c11202 0x1b8c0fc85d90bce 0x6436486d3008a) (w 0x1160c6802b0142 0x1cf4178887d0dc5 0x1b4c36486c7022e 0x187c06a805a8093)))) (q (q (q (w 0x1b3448086df0db2 0x28402482bd0582 0x6402286c90056 0x2ee16188688093) (w 0x25c2023c047027d 0x6f40fc823102da 0xaac15689030492 0x176406a85a70bce)) (q (w 0x1b0a062c861105a 0x6443cc8703006a 0x10f401e40358142 0x11401a8048807b) (w 0x211406540358056 0x11b41e789990b3e 0x1e2c3598113022a 0x1e3c3c386f30f26))) (q (q (w 0x16bc06281710e5e 0x169c2d586450322 0xb0c01a882d0c52 0x1c9a01ac0450092) (w 0xf3c02340c5884e 0x12c35581510e2a 0x2ec39182c30322 0xd402480450056)) (q (w 0xf6161803c808b 0x1c541e78039027d 0x1c8c16181910d56 0xac0248045007a) (w 0x28a4435402b806a 0x12ec3f482ab0d16 0xd603a82c504d2 0xe601580190dce))))) (q (q (q (q (w 0x79408489b50131 0x9a425d81330556 0xf601580390586 0x2412022c0750055) (w 0x1143fe86990322 0xe601c818d007a 0x8cc35380810cc5 0xf6181831f031e)) (q (w 0x1c43f480990d99 0xf4015404584d2 0xbc439e403d8032 0x11c402286e50d2a) (w 0x1514015803d0d8e 0xf601c80190dd2 0xf7428484a70dc5 0x22e435180d50842))) (q (q (w 0x24c36c404592ca 0x147c4a08427008a 0xac37081470dca 0xac437480390a8a) (w 0x233201cc019007a 0x295437d86bb0c8a 0x6443a9809b0b56 0x25e4130818d13ee)) (q (w 0xf601580390586 0x108c0f189db06a9 0x1a8c21380d5055a 0x6340c885af0192) (w 0xf4075802b0586 0x210411640398072 0x42c51d89c0807b 0x30a022c02b0072)))) (q (q (q (w 0x1b3408586d70d16 0xe401582c1057a 0xe600c80450586 0x100418f82431121) (w 0x1b2416189f70e36 0x6601580190072 0x1450d814f1075 0x154415683ef03a2)) (q (w 0x640c180f101f6 0xac0d788c48057 0x640c180f704c6 0x28342388a0e8057) (w 0x1164a188190073 0xc7c023c2891439 0x3dc46380ef050a 0x235a024c0190306))) (q (q (w 0x1144ff8a1508e2 0x124022c5ab0c8a 0xae01580190306 0x61c01581890031) (w 0xfbc4df402b8032 0x640c180448093 0x62401582c50586 0x3ec0a5402b8032)) (q (w 0x1b0c04287c68133 0x30e11586c08177 0xec205ac2910169 0x122405240c9896a) (w 0x32e2468958814b 0x287a074c0a11201 0x2f451540eb857e 0x3c6249845a81df))))))) (q (q (q (q (q (q (w 0x28e207ac48b08d9 0x6640f940f7836a 0x44e257866c8217 0x3d2099c4930c3d) (w 0x123c1dc40f58b1e 0x52e1e783c2828f 0x5361d983af0a01 0x6240c180750089)) (q (w 0xac00c8099030e 0x11604d8a068057 0x1acc3c580850295 0x26610c820680eb) (w 0xc1443881490269 0x6bc02d80f6826b 0xc144388071026a 0x10e02182aa826b))) (q (q (w 0xb0418c87d901b5 0x27d2021c0d10086 0xc3c50882ab09f2 0x4d40748043057a) (w 0x25bc08f86fe8087 0x14a42ab40d18af6 0xa601480d10f9e 0x29408f89290c7d)) (q (w 0xa446b87cb11b2 0x14440de89e105e2 0xd4415582ad0492 0xa61f783dd0d16) (w 0xc6402d84b913c1 0xec1f780290582 0x60c345804306a2 0x3ec09a81870312)))) (q (q (q (w 0xac050802b0032 0xa609b89908033 0x26ba015c32f0a25 0x1b043e887010102) (w 0xbfc1ab40438e42 0xc12d40d18602 0x4d600c804081b7 0x25e20a4c3491341)) (q (w 0x92447c415192e6 0x4e4097864c82c3 0x5a623c845482cb 0xfdc19e84091431) (w 0xe9435c4175939e 0x1c7c0a387148347 0x7361c684508377 0xe120e8c3f111e1))) (q (q (w 0x129c32041cd839a 0x14bc251815c83bf 0x78e12688b083c3 0xcc41978015138d) (w 0x7be03385aa83cb 0x1fdc3e481470fa9 0xcc017842283e7 0x1dec06e86de805f)) (q (w 0x1c5434d871e8067 0x4a422442098e2e 0x20c362421780ce 0xf7434d42198786) (w 0x253431c82168437 0x108c0178354843b 0x812110c0fb1076 0x2804528801303f2))))) (q (q (q (q (w 0x312102c2430466 0x19c09a422380ce 0xcec19e847e844f 0x214069849e8453) (w 0x1b12069c067079e 0x19c3e48a0d0cbe 0x19c0e385e28457 0x22041fa82168477)) (q (w 0xf74104424192ca 0x4c4114845d12ee 0x19c114845d0482 0x7e411d42418b1a) (w 0x1ae212dc7770126 0x1174130c18f0abe 0x163403387bb0906 0x283410c42418482))) (q (q (w 0xe0c31d8627031e 0x120c22e87f703e6 0x4a403387d50f92 0x4c412087d50e4a) (w 0x86610b82088263 0x1452120c3f304dd 0x18fc25285a902c2 0x4a41c181470cca)) (q (w 0x1454165824082c3 0x9064cb855d0a26 0x1c7a133c0670d31 0x63421f426b939a) (w 0xa1e042801684eb 0x250a145c58d0445 0xa8e2c6829180ce 0x261a145c28b0261)))) (q (q (q (w 0x19dc115421b8436 0x11740c78a0d0082 0x1f243ea87f70706 0xa2c241842700ce) (w 0x187437f41318262 0x259444080670d36 0x22fc211428b80ce 0x53e11080fb029e)) (q (w 0x8863dd80a50ded 0x10844e380bd0a35 0x19c10b826a854b 0x19c42d816e84d7) (w 0xabe19d88e48557 0x22143e381611235 0x5862c787d30b1e 0xc3c1378135029e))) (q (q (w 0x14541a8856313c2 0x104345851307e6 0x19c22e813105aa 0x96c3e6414f855e) (w 0x18f410c87bb0f9e 0x8660338209105a 0x1040c181610032 0x20f41ee856308ba)) (q (w 0x53e033814f0262 0x1ddc30381870db5 0x18f4110828b0fa6 0x19c2d5882d0d0e) (w 0x96e2c787c68443 0x9be26a89930a01 0x8f4145c58f0ce1 0x26c4110826f0486)))))) (q (q (q (q (q (w 0xa941ee82af08ba 0x15cc25c851d0d16 0x4c40a785370d42 0x8f4102422185aa) (w 0x221412d826f0126 0x26c44bb83dd0432 0x1a842b984b908ba 0x4c4020814f0a6e)) (q (w 0x88615780670442 0x8f41ee821d0025 0x26c41378977110a 0x4d429b857308ba) (w 0x23f402d80fb01aa 0x4c40a784b90d42 0x4e15780670442 0x22ba10ec68b0549))) (q (q (w 0xafe16a82218b1e 0x85c163c58f0fa5 0xafc11885df1102 0x96c4438093038e) (w 0x10410c8885111e 0x8741ee818300ce 0x85e00982d508ba 0x26c10cc23d0a01)) (q (w 0x107428d890706d2 0x9ac094896885af 0xb5c1ee82c700ce 0x35407d88850126) (w 0x1a2c47e804100b6 0x11ec10b813504b6 0x15cc35085370026 0x4c422e814f0972)))) (q (q (q (w 0x1a2c120401380ce 0x4c416a80130a5e 0x16e27782188027 0x53e03380c50025) (w 0x9bc29b824312b9 0xe0c25e82f113c2 0x96c38187f5023e 0x11740a7858f057e)) (q (w 0xecc1d782af0262 0x19c009840f0902 0x14dc1028500829f 0x22140b080930ae6) (w 0x16c111825b0306 0x117421f880f06ea 0x53c009840f0ac6 0x10dc03381310082))) (q (q (w 0x4c418a887108fa 0x3120a7c013029e 0x4c0a787d30b1e 0x19c24e401380ce) (w 0x4c0508130818b 0xcdc19c847e8027 0x4c429789828263 0xcac19c81e50a26)) (q (w 0x4c1988335065e 0x71c358401385aa 0x1cd44ce414f8d7a 0x13403f812a82c3) (w 0x18dc1e18447028e 0xf3c24f86450c46 0x1c1c35580670706 0x297a03fc71f0e22))))) (q (q (q (q (w 0xf7420f412b80ce 0x19c1c1869b078e 0x108c1ee88f4840b 0x109c10bc0670842) (w 0x1a2c497821a8433 0x1e543cd87990b16 0x86e009845d0f16 0x220421d882b0891)) (q (w 0x1042d789650b12 0x9bc11982470306 0x249c23f83af0766 0x24bc4c383dd0452) (w 0x117410d83030d16 0x1d210dc0670906 0xe0c2c6818f0c96 0x1e2c3ca879b0082))) (q (q (w 0x17fc36c407580ce 0x88e03387150eea 0xf3c06a82050d7d 0x250c34c8133084e) (w 0x19c2c4862700fe 0x1f2203fc5af0446 0x220c42142058b1a 0x283437483830786)) (q (w 0x16343fb87250f0a 0x1042d7807f040a 0x6340a9845d0306 0x19c2418013031e) (w 0x1fc47e803e80ff 0x4c10d80750606 0x1634130403f8906 0x117401f87bb0faa)))) (q (q (q (w 0xb4a01fc0670906 0x103c4bb4075831a 0x5ec38e407f8816 0x1d7c36d4153838e) (w 0xf74292821c8437 0x1e642c787950d36 0x1e2c3c6845d00ce 0x87601f80a10026)) (q (w 0x1be2111c0670d3d 0x146a114c06710b6 0x374114424182c2 0x1fac37181c70453) (w 0x8f402242618e3e 0xebc1d9826f0486 0x1a2c03f83d90902 0x1fe01f830510e2))) (q (q (w 0xe0c10b426b843a 0xac41bc82610836 0x13e404d89c103d6 0x164c24c851509ea) (w 0x1a2c1ec830510e2 0xc143d3813a83d7 0x986157826a842f 0xa6a135c0671289)) (q (w 0x5ee033894b02f6 0x9be12d89e90521 0x188c0bd87670789 0x27fc32786450bf6) (w 0x19c2d7826f0412 0x221c0f5821a82f7 0x108c1a4817b110a 0x144e080ff0562)))))))) (q (q (q (q (q (q (q (w 0x164c42384f709f2 0x1a2c12083dd0a22 0x1042d7826f0492 0x163c373417b80ce) (w 0xa4444288870ebe 0x26c12189c10562 0x109c2a3837500b6 0x11ec02085af02f6)) (q (w 0x2544ca818f10e2 0xf640b182eb0492 0x9840c183050d16 0x19c22e803f043a) (w 0xfc0508261031a 0xe0c37684468083 0x163c09a417b80ce 0x10400980670f32))) (q (q (w 0x4c157807e8027 0x10413482eb02c6 0x28401f8013060a 0x9d42404013807e) (w 0xcdc19c8335004e 0xcbc09885130a5e 0x1f1a009c0130662 0x19c344403f9222)) (q (w 0x1fe033816e8083 0x1282098c06702e5 0x19c0b8413580ce 0x5be033844a82c7) (w 0x127a0b8c0670891 0x19c226417380ce 0x82603383c283d7 0xf1a10dc0670789)))) (q (q (q (w 0x19c351421d80ce 0x98603388928483 0x168a134c0671281 0x19c40a426f80ce) (w 0xb4e03385d884eb 0x20b216bc06712c9 0x19c2c4430d80ce 0xc5e03389708623)) (q (w 0x2662190c067105d 0x19c40c433980ce 0xd060338740867b 0x20721a2c0670c39) (w 0x19c28b435580ce 0xda6033885886af 0x1a521b5c0670d2d 0x19c09f437580ce))) (q (q (w 0x66e033819a827f 0x15ea1bcc06709ad 0x19c17a438180ce 0xe3603383a085eb) (w 0x19821bfc06706fd 0x19c2b5438f80ce 0xe4e03385588723 0x1d7a1d0c06713fd)) (q (w 0x19c40343ab80ce 0xece03389208763 0x6201ec0670079 0x19c0af401980ce) (w 0x52e033814a82bf 0x2272032c06700c9 0x19c41043b780ce 0xf0e03389668773))))) (q (q (q (q (w 0x1be21e2c06710a1 0x2843fd406780ce 0x13fc22043c78b1a 0x2840d884d3059e) (w 0xae198802a859f 0x16da131c26314c5 0x20c0984331838e 0xfae040813087ab)) (q (w 0x18620a4c1490435 0x272a1fac42b085e 0x11840b943f987f6 0x45c0b1440b8796) (w 0x104606b859e881f 0x105e04086430261 0xff61fe80b10c1d 0x101620280a70c1d))) (q (q (w 0x35c08280a700fd 0x10662e882d2814f 0x31220dc1f9062d 0xf1c3fc441d8862) (w 0x2fc47443c78b1e 0x79c39140bf8286 0x107e25387f483cf 0x51a21bc8cf09d1)) (q (w 0x95404f44478c7a 0x5400b409f838e 0x2040b144498022 0x113642a82dc8897) (w 0x31222cc9ef05ad 0xe0c0a5445b88c6 0x11ee16588c888db 0x5ba23ec8f30621)))) (q (q (q (w 0x19cc2be447f88ca 0x1d341744307860e 0x1a2c147848385d6 0x183a132c265036a) (w 0x14d405683fb00a2 0x7c31e8391068a 0xc8418685a702c6 0x99c148835f022e)) (q (w 0xa3e0508784803f 0xd162c6847104cd 0x137a1c8c11f08fd 0x15e4279447d88fa) (w 0x95418b447f844a 0x1a9c15d86c2862f 0x50c14088e8890b 0x3bc2104281801a))) (q (q (w 0xf1606e83c481df 0x872244c81100fd 0x10341fb448b8126 0x621fbc5ef0aba) (w 0xaf43388a130b1e 0x106424842bd8582 0x96c05082048583 0x10362c6872484b7)) (q (w 0xc436284170e49 0x12364938226882f 0x62247c58f0d85 0x4a248c83504b6) (w 0x13bc2c0891f089e 0x24ea184c93b0612 0x113e0ce81a1065e 0x59205bc30b016d)))))) (q (q (q (q (q (w 0x14bc2894165827a 0xede2c683b68927 0xaf222dc58d08b5 0x3405f42bd858a) (w 0x12660138976817f 0x10224dc8711361 0x16341e140418b1e 0xc9e19383fc8787)) (q (w 0x8c21fec43d1485 0x127e26e849d8ca2 0x1c0a250c58f044d 0x19ec1c887230306) (w 0x18ac31285d11102 0x1c8c0ad812a8723 0x1b0c24b8189031e 0xe0c2c7814b0412))) (q (q (w 0x2ec0c487228257 0x163c1c8812b0126 0x1274385412b8706 0x1fe44fe84a7037a) (w 0x11fc1c283ef0f32 0x13b427782bd063e 0x1f4c15f87ef09c2 0x89c3cc87f50256)) (q (w 0x282c248876b0176 0x9244be4391891a 0x16a41188649037a 0x15dc33a447f8bce) (w 0x18ac104837b1046 0x19c418f82f108fe 0x1f4c34582bf057a 0x89c3cc87f50256)))) (q (q (q (w 0x1b0c1e7876b0176 0x11fe2468a0b0922 0x64c03980571441 0x1604161847708f2) (w 0x1f4c0d783130096 0x1f943b587f50256 0x282c24882270f32 0x269a02bc391091a)) (q (w 0xb742e18339023a 0x179442986530c52 0x8c412c85df0bc2 0x129c0de87030aae) (w 0x1fe44fe82f1062a 0x19c423f831f03aa 0x1ecc5058057057a 0x1e6415f87ef0e9e))) (q (q (w 0x2ec24687f5044e 0x124436183cf0ed6 0x54427089f480af 0x23dc3fc84a70e16) (w 0x8b433885df041e 0xc6c18e823d0486 0x1fbc05d80570466 0x89c3cc82bf0ed6)) (q (w 0x15e246868b0fea 0x7042ea85eb0471 0xb7c118827b05ee 0x1734429843b05ba) (w 0x24c207803d0b92 0x63c3918703022e 0xafc02b809d0312 0x1f8c3a784910f32))))) (q (q (q (q (w 0xf63b582270fde 0xc1407b868b0611 0x15c038867080af 0x123401e830511fa) (w 0x21c4022403d8942 0x241544045860a 0xb142a289ed14c6 0x10541334009807a)) (q (w 0xf4050803480af 0x1c940c486c4806b 0xdf2038c093010a 0x246a039c03d058a) (w 0x151403982490aae 0xd43cd84e705e2 0x124401e80a100e2 0x155c419815e80e7))) (q (q (w 0x1cc39287f70062 0xd4050879b00e2 0xb1427382f10922 0x163400c4073807a) (w 0x1ce0de807301ef 0x54601e82c502a1 0xf1c2638a090fe1 0x544153826301d6)) (q (w 0x194c16285450fee 0x3dc038822f0bc2 0x28411e82430012 0x640de8233007a) (w 0x105a004c0730922 0xc7c119824701f6 0xb1415680d514ba 0x6601e80a101ee)))) (q (q (q (w 0x151411e824304c5 0x1c92039c03d058a 0x18142d3806701f6 0x1cc27382f10c92) (w 0x3dc3cd87f70032 0x92424880350142 0x2415680d5131e 0x2641a803d058a)) (q (w 0x6619e80390521 0xd6442841d0e45 0x1c9201cc0fd0135 0xf636487170e92) (w 0x1ce36d80dd0eed 0x1e2a075c2bb04e9 0x3de38a87bb0252 0x3ee1f9826d0a35))) (q (q (w 0x1f5207ec41902c5 0x96c2c6815193f2 0x7061e78266837b 0xfe2107c0dd0481) (w 0x119400f40b18162 0x5741128980803f 0x4d41e6846882bb 0x189c10e4225818a)) (q (w 0x9661c18208844f 0x1dda131c1f90725 0x11940d14275913e 0x68e148833d141e) (w 0x1362153c5030e51 0x1302154c397073e 0xdaa0ebc1dd03ae 0x129c3c942ad8b1a))))))) (q (q (q (q (q (q (w 0x24b43bf42bd8f2a 0xb0e1b18404857f 0x802162c65d099d 0xd3430742018bba) (w 0xf8c1ef8a2300a6 0x51c10e82a906b2 0xe0c12c869b094e 0x18f418888f30c4e)) (q (w 0xbfc471421d861a 0x26f41d784508553 0xb7e1b883ef07b6 0x246a184c3cf0679) (w 0xda19cc58f0b1a 0x230410b435994ce 0x188c400436b860a 0x118c133437d8c8a))) (q (q (w 0x40c18443918b1a 0x61c0c486e50d82 0x213414d82a1078e 0x243c083c70446) (w 0x1fb43e281c70492 0x40e00487810ed2 0xf1c1c9c1330f89 0x169c0e88042872f)) (q (w 0x634133830d08ba 0x31c1cb80dd0dca 0x1c840048781078e 0x1da2021c7690206) (w 0x1b9406e83c70726 0x10c0c880090f02 0xe4a021c1030e42 0x1da4081872101ba)))) (q (q (q (w 0x7461e380090f02 0x166a1c9c3c70481 0x8c411681bf046a 0x4540e582f903e2) (w 0xb4c2f385d102c6 0x1f7c3d7874b0726 0x1c041e380090f02 0x63439086c10102)) (q (w 0x1da40e886e50322 0x10c13982770206 0x64437240438012 0x1e0419080dd022b) (w 0x112a0e8c1110012 0xf1c0e886c10832 0x44408187210ed2 0xaec4af40438086))) (q (q (w 0x120a081c0dd06d2 0x8d618281d181d2 0x162c16943698086 0x17443fc83690ff6) (w 0x64422586c086d3 0x1fb21b4c76906d2 0x20400487810476 0x7c43fc858b0d82)) (q (w 0x1fec3b4819105de 0x10c1b4811110e6 0xda40c3872086d3 0xe4e16780d086d3) (w 0x1fb4004838f0f01 0x8cc1e387210102 0x1b040c38393063e 0xda416887690322))))) (q (q (q (q (w 0xe4e0f882e886d3 0x83e004820f0f01 0x1fca1cbc0dd0265 0x1f1406180c704b2) (w 0x18a41cb87210312 0x1da43e887c5061a 0xda437280090f02 0x3444a7872087bf)) (q (w 0x10c43fc8441072e 0x1b940048781084e 0x11c411a87fa81a3 0xda41ef80d10522) (w 0x1c043e287690086 0xf1c1ef80430052 0x1e041e281148087 0x1e5c39083c70012))) (q (q (w 0xb02068c7d10086 0x1c8406886c10102 0x1f4402187970ed2 0x41c440d1878e) (w 0xf4c14883fb1396 0xd041c680a507a2 0x62438086c108ca 0xc3431e87df0306)) (q (w 0xfec12989ca8003 0xf441e9841b0522 0x47c232838d014a 0x60c0c487010d82) (w 0x18f400487810fbe 0x3443e88001061a 0xf1c02187970ed2 0xe340c480c68003)))) (q (q (q (w 0x1e5a068c1830e02 0x169c3e880430cf6 0xf1c3b48001061a 0x406887208003) (w 0x108a000c7d1078e 0x11741a4845702ee 0x99c10d837b084e 0x31c061814b0612)) (q (w 0xc3431481890d82 0x600083c70ed2 0x30e04983c7041d 0x169c207818d0e01) (w 0x24c06186e5061a 0x1e5c1e380010e42 0x63e287690086 0x291a021c0dd00cd))) (q (q (w 0xf3430c40c388f2 0xfd4148833d08be 0x31e18686350816 0x48c19080ad03d5) (w 0xfd2068c30d0c7a 0x20c0a441158822 0x159c285414987aa 0x9441f0850e83d7)) (q (w 0x19a433585910c1a 0x84c0ed84eb0226 0xdfc1ae80510046 0xb4c2f38a090462) (w 0xb5c45c83111036 0x44e253847d0736 0x83e00083ef04fd 0x86e22f846110d9)))))) (q (q (q (q (q (w 0x211ac1f905e9 0x284373425193a2 0x94e2c686e90b1e 0x20e35880830ee9) (w 0x4d213fc2cb0525 0xb9418342938b1e 0x90c27c80450906 0x28411042c1860a)) (q (w 0x8842c680308443 0x95c12688b28063 0xa7c14e81bf038a 0x8862c68752838b) (w 0x92417483030325 0xc40b581f10756 0xba60808081013a 0xe5415082491185))) (q (q (w 0x7c400482a90d16 0x20409885cb109a 0x129c2e142f58062 0x400483950fde) (w 0x4c42e5865305ea 0x168432e82bb0102 0xadc19c81f50566 0xe2159c19705d2)) (q (w 0x2544e08243144e 0x7c43f282b30276 0xaec080809d02d6 0xba401882b113ee) (w 0xace2c687f08073 0x8cc13082b7838e 0x2840c98303063e 0x5ac17482b10072)))) (q (q (q (w 0x404040809d0062 0x2842c687b68073 0xc94245879c84c3 0xba62e686270646) (w 0xaec3f389dd0755 0x16343f342f58b16 0xbd43f180a10607 0xc404081f10072)) (q (w 0xaa445e82208073 0x196413c85d285eb 0x129c15081dd0b86 0x7143f881c711fe) (w 0xce40fa81970002 0x71605083030a8a 0x94c16889f705ea 0x21340f880a10b1a))) (q (q (w 0xb044e041dd8ca6 0x228415882f593ee 0x249c09d80950492 0x172c174803903ba) (w 0xc40f880810262 0x2704123848e8073 0x172c426829d0562 0x284124811100fe)) (q (w 0x7120eec13b012a 0x213413089ab0b1a 0x3c410241c58ca6 0x7542ea85eb0472) (w 0x9e434581c50442 0x27dc15b829f0542 0x249c19c81f5032e 0xc401c81dd0606))))) (q (q (q (q (w 0xa72078c84d03e2 0x3c41588319114e 0x3c60f88031109a 0x8820e2c58d0d89) (w 0x19c10241d585fe 0xe40ee80f10b96 0xa3a01cc1f10062 0x3c600488870b1a)) (q (w 0xd244d581df0001 0x1474345822107ba 0x134c3f884210846 0x10f443389f7098e) (w 0x249c37482d11092 0xbd404a41dd8b1a 0xa6c42f816283bf 0x223c12d81c70126))) (q (q (w 0x92408881df0562 0x77409d80950142 0x3c401c80dd01aa 0xe601881f10672) (w 0x249c04a823d0581 0xea0efc03103e2 0x4c1a889090d22 0x77c4e084370d16)) (q (w 0x4ec04a837702ee 0x22144938187060a 0xc401c81f10012 0x17dc1a482268077) (w 0x73c0cf829b11be 0x4f418f88790562 0x24171817902ee 0x5f20bbc2490312)))) (q (q (q (w 0x74c4b6417988a6 0x10e4288817901f2 0xc6426984410ab6 0x2449282ed0442) (w 0xaa40c481870142 0x5040de817682f3 0x8140e3808502f2 0x7c4078826d0566)) (q (w 0x10340c481c50062 0x3c601d80390142 0x241718437063d 0x26ec492822082ef) (w 0x7c407882cf02ee 0x3c601d80a10062 0x5040bbc1bd0295 0x3c41778205010a))) (q (q (w 0x6240e2803103e2 0xec0508039081a 0x22042c681f2839f 0x50446881cf0c4a) (w 0xc40f882ef0222 0x28401c840d0306 0x75201cc0f10076 0x280c15041cf8602)) (q (w 0x8f4023822083a7 0xec05080f1063a 0xc61c980308077 0xee07882430075) (w 0xc201cc31b0071 0x23fa018c0390076 0x1e1201cc8291012 0xe201dc0090b1a))))))))) (q (q (q (q (q (q (q (q (w 0x13f423d40479246 0xacc01d80470002 0x249c11082cb0512 0x11e11e82430466) (w 0xa2401883391232 0xce402380a10516 0x11e121823d0062 0x22140c4858f0175)) (q (w 0x75611880f18126 0x71c14d85f70876 0x24443888f04b6 0xac412480310142) (w 0x8120efc047063e 0xec1d582278126 0xa3e04282048513 0xa242068189038a))) (q (q (w 0xac449382d104a6 0x77c1248047063e 0xa2415b88ac8513 0xc418f82b10076) (w 0x11e0ef80470492 0x284442809304b5 0x89e113840c83bf 0x163c3cc41df83be)) (q (w 0xbc41d3819a8513 0x6cc1448249008e 0xa2c44280bd0182 0xc4c050895104e2) (w 0xa140048305062a 0x155a0cdc1df008e 0x9c601d82f1056e 0x772142c58d0f35)))) (q (q (q (w 0xacc19880d501ba 0xec19c82490062 0xaa413882848553 0x9240ef819b081a) (w 0x155a0cdc339008e 0x223c0e381d383a6 0x30416c8601109a 0x2844a888870512)) (q (w 0xbc41248009060a 0xb6443d81d283bf 0x244a882850182 0x74e01d82f10492) (w 0x73c1218179059d 0x71c0e982e105c6 0x77c493803b0566 0xc402383390336))) (q (q (w 0x18a44e88176808f 0x71404282310bca 0xc40c482cf040a 0xec0e38927008e) (w 0x5ec3ea41778d16 0x814042858d141a 0x71419c89d111a2 0x1a2c023851b07ba)) (q (w 0x155a0bcc1890306 0x5e40008255051e 0xbc419c8189038a 0x73c142803b038e) (w 0xa120bbc2b302ee 0x156c28e809f0906 0x425381b5008e 0x8cc159833908f6))))) (q (q (q (q (w 0x5dc49382cb063e 0x33a0bdc0310076 0x9fc28c84090172 0xe400085330aea) (w 0x1a2c159817b098e 0x60c18f8233030e 0xce402380310596 0xe60bb803b124e)) (q (w 0x1ec06c819903c5 0x6f426f407b80fa 0x8dc03d40b98672 0x20a4118829f0536) (w 0x2e433385e70bf6 0x94c0348285129e 0x71413081870562 0x6240e384a7063e))) (q (q (w 0x884159820b047a 0x11c0188503059e 0x151401d83030672 0xe601c8177124e) (w 0xe601c81790001 0x57a034c58d0e09 0xc415981c7044e 0x103401d825301ba)) (q (w 0x774142407b8072 0x112c03480d5022e 0x6440c681c502be 0x89c11885e50b4e) (w 0xacc0e3807b0202 0xce401d8039081a 0x146c00040398062 0x6bc03a804a8077)))) (q (q (q (w 0x12e0508009036a 0x120a034c58f0f69 0xc3c1454075860a 0x140c29e407b8626) (w 0x120205cc1b10142 0x1614442818305be 0x94c280814d0452 0xc7c15882cd03da)) (q (w 0x42c0857d0826 0x90c0d980690172 0x284443888f038e 0x242c16340b98012) (w 0x82412c811106f6 0x1794429862905ba 0x123c04282310bbe 0x71c03483c90b0a))) (q (q (w 0xb1a034c009110e 0xb7408880c90256 0x14040ea85df10a6 0x6cc023893d00d2) (w 0x223c0e3868b0486 0xa241788009110e 0x96c19c80b9060a 0x1a601c80a10062)) (q (w 0x71c12a80f10aad 0x2067c009110e 0xbc444780cf00d2 0xce405c83050512) (w 0x1a601c80a104b6 0x2e61c189d1058d 0x11c01880f1093e 0x1a4270833904b6)))))) (q (q (q (q (q (w 0xe40508887038e 0x284447868b0012 0x194426d40cf8072 0x4ae0e384a70462) (w 0x33c00080f1111e 0x96c018806909c2 0xe405088870672 0xdc400040698012)) (q (w 0x127c05c8000819f 0x1a2c44781c70256 0xce412d80470062 0xe40508009110e) (w 0x120c04f82888173 0x223c253857d0a3a 0x244438339008e 0x213c00080310466))) (q (q (w 0x2e4270823d0516 0x1a403d825b01e2 0xa2a018c0390142 0x1ec074857d051a) (w 0x4a04fc5030142 0x42c0868b13a2 0x2e42708031013e 0x11c034807b01e2)) (q (w 0xc612d80390142 0xe638b815b0375 0x21cc10b836b1229 0xbcc12782da808f) (w 0xc6018883480d3 0x3f203dc8c30001 0x1cea04fc0310126 0x21452b40b9850e)))) (q (q (q (w 0x130c2b040f1829e 0x212c07887c101fb 0x10ac217865307a2 0xf0c1118345084e) (w 0x1adc03e86d90f7a 0x2437b87c90062 0x61c05081830596 0x3f435e407d8b5e)) (q (w 0x109c32983bd01e2 0x1aa41e18223068a 0x2403e808500e2 0x16bc05081830596) (w 0xa42038c2470062 0xc421880eb11de 0x10c413486c500fb 0x21435884850d4e))) (q (q (w 0x10207ec0010012 0xaec03e803f14a6 0x3f43ba89e90db2 0x2ec18d8183030e) (w 0xfe03880090b5e 0xfa05dc9c90e45 0xfbc000403f848e 0x4ae281853e81fb)) (q (w 0x9ca0a6c8390001 0xc409a415b8a06 0x31601880c4826b 0x15320afc52f0001) (w 0xc42a741778062 0x5ee018854882f3 0x20cdc0310a95 0x144400041b187da))))) (q (q (q (q (w 0x716018856c837b 0x15ba0b9c03102e5 0x9b400041cf8062 0x756018824083a7) (w 0x14820eec90b0001 0xc414841df8062 0x7b6498800083c7 0x17d2102c9870001)) (q (w 0xc413742178062 0x89e01889548443 0x2114c03112b5 0xc40f7423786a2) (w 0x90601882d283df 0xb5a111c0310445 0xc4186424f8062 0x96e018831084a7))) (q (q (w 0x2130c0310d35 0x11d4000426d925e 0x9c6018832084df 0x2139c9130001) (w 0x110c000427f8ffe 0xa1e4ea8000850b 0xcf2144c9d30001 0x26ac000428b8062)) (q (w 0x72e28181ca851b 0xd520fec1fd0001 0xc41ab428f8062 0xaa652180008523) (w 0x99a159c6750001 0x24ac00042678062 0xb064e38000856f 0x2163ca4f0001)))) (q (q (q (w 0xe9c00040c98192 0xb4e1ec8000859b 0xde216bc36d0001 0xc41c042db8062) (w 0xb862ed800085bf 0xdfa174c0310719 0xc41c742ef8062 0x856018821485e7)) (q (w 0xe82099c0310265 0xc41d842f58062 0x3a628180e88607 0x5d2186c0310771) (w 0x209c00041758a06 0x34e01880d2861f 0x8ea009c0130001 0xa94000423b8062))) (q (q (w 0xc464118000854b 0x9aa0c5c5030315 0x794000426b8062 0xb3e28182ce83cb) (w 0x13a218ac0310815 0x124c00043198a06 0xae01580008637 0x150218ec5031345)) (q (w 0xc418b43218a06 0xc96018847c862f 0x7a132c2650001 0x140c1fb401f8062) (w 0xce622780008663 0x219ec5030bdd 0xc400c434187fa 0xd4601884588033))))))) (q (q (q (q (q (q (w 0x21aac86f0001 0x57400043578a62 0x68e01881a282bb 0x3aa1b4c0310835) (w 0xc411240eb8062 0x15e0188056844b 0x98a07dc0fb0001 0xc410e42638062)) (q (w 0x70601881c0843b 0x2063c031018d 0xd6400041e183c2 0xc26018830886b3) (w 0x342000c0490001 0xc408940498062 0xc6018823481a3 0xfa089c50303a1))) (q (q (w 0x2344133403f8a06 0x119c223825283a3 0xdae07e88e8846b 0x1f240a8814b0d89) (w 0xbec16d82dc86db 0x14e208fc11f08ce 0x1e4a16dc25b094e 0x1c2a1b8c795051e)) (q (w 0xde638e871f1112 0x1e543c988ff0edd 0xe0612a836886ff 0x16a037c33b00dd) (w 0x6dc43182d7019e 0x9c084843e80b7 0x13bc13781b7121e 0x16c197833508ee)))) (q (q (q (w 0xb041878454804f 0xa543f0868b01fa 0x266c2804027804e 0xac10f86af09a2) (w 0x5740af82b708ee 0x3a427781b7004e 0xae19b8480804f 0xac157849b09a9)) (q (w 0x6bc2c0857d0826 0xc4c11e80a109de 0xb32013c04b004e 0xa1c128830f017a) (w 0xbb416380988057 0x81402082b11382 0x109c29187830d42 0xac159851d0ee6))) (q (q (w 0x24e434581ed0ef6 0x10607e845508ba 0xf3c358823f0145 0xdf40b9404b8ef6) (w 0x1dd402e80590096 0x9fc396834906de 0xdec06780410552 0x77449c834708ba)) (q (w 0x3f43b981ed08aa 0xac12881d30512 0xe12020c77b0d16 0x3b413f831b00de) (w 0xac22a814503fa 0x16607e84250ef6 0x1643c28489076d 0x234c37881110e1a))))) (q (q (q (q (w 0x109406a859708aa 0xac13f842701fa 0x281405140598ef6 0x1e4212802d0106) (w 0x1c3403f816301aa 0x31432281410b8e 0xebc1da82a9084e 0x4dc0a2848703fa)) (q (w 0xa2407e80410222 0x9b422e877b0056 0x174406a807e80b7 0x31423b864f121e) (w 0x1c34154842700b6 0x3f40a2814103fa 0x44422e877b0056 0x12c10b40418082))) (q (q (w 0x20941a38775075a 0xd4c0168427050a 0xd240fe80010552 0x115402c837b028a) (w 0xa2401580410622 0x3f43bd877304a2 0x9241aa40418d16 0xd5430982448097)) (q (w 0xb7c3ee40598372 0x1dec02c8255106a 0x6dc02287910012 0x21c417881b30372) (w 0x129c1ee829080b3 0x147c13484270932 0x1f7402c8753067e 0x6e40d981b70696)))) (q (q (q (w 0x164025829a80b3 0xd2c0e382410bf6 0x1dec0dc81b3036e 0xbca025c8350012) (w 0xf6c04285010466 0x12d41a1833f0d76 0xd2c004877b096e 0x1d8c0dc81b70366)) (q (w 0x1c6a02dc19100b3 0xac414f80330312 0x9042fd8059038e 0x6e40d981b70696) (w 0x16c004877b0ec6 0x27b415d804a8067 0x1dec02d86df0066 0x1afa019c7bf0012))) (q (q (w 0xa3a025c71f07d6 0x1cb430b8685038e 0x140c680fe80b3 0x3c44dc405b8012) (w 0xd1a02ec2ef0482 0xcc43140798066 0x3e019800e8107 0x26a042c0330a45)) (q (w 0xcc47340998066 0x2f601982cc8137 0x8fa067c0330eb9 0xcc2c240f18066) (w 0x42601988fa81ff 0x41a015c0330055 0xce1ce81050586 0x13140aec81b04b5)))))) (q (q (q (q (q (w 0xc8c3d48759038e 0x35405e41738652 0x7842b28084835f 0x243b841b382be) (w 0x121c1c2417382e6 0x2240938162836f 0x5cc06b8a448113 0x6ce00981b281af)) (q (w 0x78a01ac0350d91 0x113403f41b98862 0x118422f897a83a7 0x14c17c41ed82e6) (w 0x5ea0fec173013e 0x5ee26484bf06b6 0x1702102c0410eed 0x86a0f0c45d03c2))) (q (q (w 0x169c1e6808905f2 0x5cc129828b03c6 0x704222814a842f 0x1fa10dc2530c52) (w 0x7b210fc29d10be 0x31422d827d06c2 0x2034322817702f2 0x89c10f85cb0b8e)) (q (w 0x39c21041ed80fe 0x8fe0b988b2847b 0x1672001c1730005 0x5cc2cf424582e6) (w 0x9fe0b9847284df 0x1842142c1730665 0x5cc436428782e6 0xaa60b985908523)))) (q (q (q (w 0x1d5a157c1730b29 0x5cc3aa42b782e6 0xb0e0b989de8583 0xbe2166c1730c15) (w 0x5cc08542d782e6 0xbe60b988448217 0x852096c1730259 0x5cc036421582e6)) (q (w 0xc3e0b9840480db 0x7a188c1730865 0x5cc112401f82e6 0x8760b9821c844b) (w 0x36a063c173018d 0x5cc06840db82e6 0x4560b9811481a3 0xca018c1730061))) (q (q (w 0x3402d403382e6 0x5ce00481ca80b7 0x1af2089c3050225 0x53e35f814f051e) (w 0xa42189c0fd08a9 0xa740ef82570552 0xc6e07d802a83bf 0xc3a0aec15d1411)) (q (w 0x4d41b1801b08c2 0x18d40838105018a 0x87c02685f90b7a 0xc3e06e83ab053a) (w 0x4d400d81270065 0x41c03f8843018a 0x3742de85a70c6a 0x118428382288037))))) (q (q (q (q (w 0xaa4142825f024e 0x3342d885b50bda 0xd9c00e80a9080e 0x2a613e8107020a) (w 0x11841b081df00d9 0x31409a81270042 0x171c327807f1086 0x9f405485b90b7e)) (q (w 0x17e43038179053e 0x374187801b0d1a 0xaa42cd401b8862 0xa8406a88788153) (w 0x49e0048772819b 0x88c42681c70199 0xec1248835019b 0xcbc30b83390e5a))) (q (q (w 0x1e7a0efc19d0342 0x16425384df077e 0x185c12d88f30d0a 0x185c0f882950476) (w 0x49c0ce81df106a 0x240f24059833a 0x1cb412a80cc824f 0x1cc441a81270012)) (q (w 0x16630b819d00b2 0x9c4047812304dd 0x1de406380d703aa 0x94c2d380890e56) (w 0x8241cc8266819b 0x35e12986290796 0xa42072c2af01c9 0x22416b82170852)))) (q (q (q (w 0x69a091c2530b4e 0xabc30d4127859a 0x6840cf807a83bf 0x108c19e84248343) (w 0x21e448b807883cb 0xc6c0a286848413 0x3261a080c90056 0x1d84114c18d0dfd)) (q (w 0xe7c31e831107f6 0xe4412982ad06be 0x1c7c08087db0d6a 0x3243e781e1030e) (w 0x2417087f70d16 0x147421e88030a8a 0x9aa064c2d110ce 0xc7a080c2710716))) (q (q (w 0x11c40e782f109fa 0x7bc349851d0fee 0xc640f48108839f 0x73c4c583051382) (w 0x219c004818d0dfe 0x32421e880305a2 0x1a1402d86fe8213 0xdc06a80e70196)) (q (w 0x9541a883dd0842 0x94c2d381090f2a 0xb44433851d0192 0x1c7c004877f087a) (w 0x17f40ff405b830e 0xb5c122859b0bba 0xc0c034804f05ee 0x45c07180e1062e)))))))) (q (q (q (q (q (q (w 0x8a412a80cb081e 0x1dfc3ed87470f2a 0x17440c3871f0012 0x1fd412085a90bf6) (w 0x10a410a404f80b6 0xf0c1a28471085a 0x7bc34987db0a3e 0xb4164810e80d3)) (q (w 0x1a1405a812b0846 0x50c42388d507fe 0x4ec439804700be 0x92403487f7060a) (w 0x16c3fa81870f5a 0xb60c686ff009e 0x147421083dd06a1 0x21cc02f884707fe))) (q (q (w 0x3bc18e40478276 0x246448e405f8d22 0xc14023805f004e 0x1a43fb40478012) (w 0x63437f802d008e 0x243bf87ad009e 0x1afa016c05b0fea 0x1f0c14583cf0322)) (q (w 0xb60168427008f 0x2401581910765 0x13e0168835030e 0xb4c35289750089) (w 0x94c2d3804f060a 0xb4004877f004e 0x7f414840458d16 0x17ec124860301ae)))) (q (q (q (w 0x27c04981330bce 0x1f0c0e3824100f6 0x1f6c3a3883504ca 0x61c38f80090efe) (w 0x10b43f5868b005a 0x16c3fa80470852 0x4a4080404f808a 0x1e5401587cf0b82)) (q (w 0x11c2138045009e 0xb40c3871f0012 0x62435f402d8d16 0x1bfc48d8345079e) (w 0x169c021871f0306 0x1b8c004877f04a6 0x20d43e18545005a 0x4a412a81ec8087))) (q (q (w 0x1c7c06e801b061e 0xaec3ed87470306 0x1fd421880090efe 0x1bfc01686e30086) (w 0xe742b4827e8037 0x5e4062840306c2 0x74c40686450c0e 0x1fc08585cb0b8e)) (q (w 0xaec113821f0556 0xca022c0dd0862 0xa7c14980c5003a 0x16ec4268645020e) (w 0x10c415d85cb0b8e 0x740c7804a803b 0x1f6c3a38045024a 0x1bfc02187f5106a))))) (q (q (q (q (w 0x1dfc38f80dd0036 0x7601686e30012 0x16f42d380a70259 0xeac2fc804d011a) (w 0xa41248103053a 0x1c7c06e801d0f2a 0x1dfc15d88350e8e 0x10c3fa84310012)) (q (w 0x1f3c37f802d0dc6 0x6e37f81830036 0xbc408e81f705b9 0x9bc484807d0f2a) (w 0x117417c87f710a6 0xf0c12783610a3a 0x4fc075830d03c6 0xaec41a87db0e8e))) (q (q (w 0x6c02187f50862 0x243bf80d901be 0x88200ec02d0dc6 0xa1c341852b04fa) (w 0x4d426581068053 0xc34014836106ce 0x1fd400e84310576 0x1dfc01686e30086)) (q (w 0x11bc23587db0012 0x10c4075801b08e2 0xb437180430fea 0x10c40f180090efe) (w 0xb437180430fea 0x10c0dc87f48053 0x1952019c02d0dc6 0x214c082815502b2)))) (q (q (q (w 0x24cc2fc85f30b7a 0x1e54182807c808b 0xcc23887f7008a 0x10c400d801d0052) (w 0x1b8c02187f50576 0x6e004877f005a 0x760108023051d 0x8602980550649)) (q (w 0xd5a011c1110375 0x65411840298362 0xeec0b7402d832e 0x3d4091403384ce) (w 0x1e3c3cc876f0087 0x1161298635062a 0x17c2023c4270291 0x166a025c25d059a))) (q (q (w 0x18a4023404f85ae 0x904129828b0ba2 0x38c0984047879e 0x18f4232803280ab) (w 0x7340cf403384a6 0x109c080403b8076 0x15202dc4630d6a 0xf9c4a44055811e)) (q (w 0x1e240d9879b0d6a 0x22402a80030c62 0x94c1c185a70092 0x1cbc3c5876f0f2a) (w 0xfa421a84988007 0x15621c82a68093 0x214c3e1811f0ded 0x271202fc8651102)))))) (q (q (q (q (q (w 0xdcc22b406988f2 0x9d2034c47900d2 0x1fc203dc0090082 0x1f5c44a803100d2) (w 0x180c0ca88a3038e 0xe0412a81110252 0x21340fc816b0012 0x23dc12085e70446)) (q (w 0x8ec3e64031849e 0x226088816d035e 0x4a4044802b00c9 0x169c0fc868b0012) (w 0x19641a803104a6 0x19404f844b0d6d 0x19641a82530b4e 0x5ac004802b01ed))) (q (q (w 0x22412985a700ce 0x19e0fc80310252 0x1eec00f805b05f9 0x18241088239034a) (w 0xb5c177802b0bd2 0x6641258299010e 0x27c131827102c6 0x19404e806706d2)) (q (w 0x2412985a70062 0x7e41a81f90d16 0x5ac00485c51175 0x4540724031906a) (w 0xe1c3c28133044a 0xb04378862100d2 0x4a4092812104ea 0x1cac3bc8111022e)))) (q (q (q (w 0xb6c1cd81ef0c8a 0x93c47b81f90efa 0x27c3ba405b8012 0xc40e4805b00cb) (w 0xafc12083250bce 0x7c3be883503f2 0x7c03d40318012 0x12c0b1405b8062)) (q (w 0x9c42d380ab04f6 0x16c129836904c6 0x20d400f872b0062 0xd3a00fc0090036) (w 0xc607180e103be 0x21c025c27900d9 0x754150829f011a 0xc022405b84e2))) (q (q (w 0xac3c6872f0f16 0x16c00f80090d16 0x21343b78793038e 0xe004801f0446) (w 0x20d2022c04b053d 0x125412c40038006 0x1e2c4d68217043a 0x1e54397878f02d6)) (q (w 0x1e4c3b782530c52 0x12e00f80030012 0x17a411c82f90381 0x7f40ed812d04de) (w 0x8ec179802103ea 0x12c3c589ad013e 0x71c1bf837106ba 0x1e4c397878f02d6))))) (q (q (q (q (w 0xaf411186530f2a 0x1dbc07080e30006 0xe41a8009003e 0x75441a816b1359) (w 0xa82001c01f0006 0x1340e3808d008a 0x8341228200803f 0x5b411d82f300a6)) (q (w 0x4c2022c0e101c6 0x17442fd807f003e 0x1eec02f87c8803f 0xde425381ea8097) (w 0x34446e404d8e3a 0x1c741bc84a7038e 0x93c47b82230ca6 0x14e0fc87070e32))) (q (q (w 0x1aa02dc3f10479 0x17e3e087c70d1e 0x95416f804d00a5 0x93c47b82230cf2) (w 0x14e119805c809b 0xb7a025c04b0f15 0x19e41a838102ae 0xa9446c83dd0149)) (q (w 0x1ae2034c4270056 0x1ae36286a9023e 0xac036c04d1069 0x1bac1e782e90e2e) (w 0x240c8818d0d56 0x1c54387868b0036 0x134107407b8006 0x119441a82f10e2e)))) (q (w 0x1aac0c786eb00fa 0x181c184845d0a3a 0x1ec36480bb006a 0x6c01380a103ce) (w 0x94c31a87150e1e 0x7bc34382410b52 0x358006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,120406120915058),(1,1523743),(4,183),(7,98967590600843),(9,14832844914),(11,657604719695413264),(12,138548935262296),(13,106),(14,517972787932028935),(15,1072090532207288853196399960086),(16,58830448975883),(17,12765858552966460170270),(19,16979959863),(20,1121520566727778418),(21,1017933924792713330),(22,166029410197518),(23,14496686215),(24,193140409412957761349448032266),(25,409870998746382351),(26,139100704456759),(27,14497235079),(28,104580126888736070182592542),(29,559615396757690455727971287154),(30,9298276025714573770782),(31,815248847051022351),(32,120408737988662),(33,58488486233713854094288963519931211799),(34,2150190451166623591223145204506647),(35,5301854225),(36,136903896244424),(37,15385719584439114367054),(39,2028377149487147582856308617043978),(41,819752448624549930),(42,138555176853619),(43,1135026963468648478),(44,94018043199622),(45,120411020009619),(46,819734300240240682),(47,111834936590322284962103346),(48,13318999609771288756258),(50,819684822149750810),(51,34760565336019567246721053),(52,57494141414884436640258211438244880413),(53,63145348291008882482235112238170464272),(54,5829689100077197877278),(55,136354006147224),(56,1121495824896221199),(57,8043600154838469697559),(58,139100771729580),(60,116561924391106),(65,1139532216458084546),(66,136903761952962),(74,139100771664026),(76,98968060395688),(77,9335038905077705801922),(79,43433863667738),(80,2072825),(84,247603725516224686323537100806),(88,34458075608697675058839579),(91,1139531114798792861),(92,5387097863744825712655),(94,120406859235442),(95,120409073836179),(97,1139531115805499549),(99,1837523629656104985),(102,6715024713830700933145),(103,98967590625448),(105,414374601393823761),(107,5302231054),(109,143617366974359995321851920390),(116,16979959923),(120,98968060436625),(125,124257364500594),(126,14698569842),(127,116562259886225),(128,972828103154065434),(134,8043483057952845250653),(137,139100771729523),(147,2028369720335754596056372753874959),(153,43433863667734),(157,139100771729578),(163,12765628834750780792858),(165,1504245711217238030),(166,7158178972145177116786),(167,6715263424403234742288),(168,1135026961186938955),(169,5829855704675302826007),(173,819754100241612915),(174,517972787999858726),(175,139104933027954),(176,7969939295831846011032),(177,157232243359758),(178,842260551895662620),(180,1139531116342124698),(183,1558296054712582170),(184,1558296054712647706),(185,842266599142604915),(186,981867191937843315),(187,1693419988130136120),(189,113652235457531251960594505),(191,14094483479),(197,851280397144834163),(205,1693419988130267192),(206,873792345753075846),(207,873796743799586950),(208,623996740358795194363834056818),(209,119857237590104),(211,14905419600110310195234),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(219,9298145418030335230108),(222,134704335839346),(224,6174662673),(225,13208413748962376736809),(226,1711436585663037500),(229,6899902032168378056819),(230,120960977617035),(232,138553096110160),(234,2080555022),(235,1612345298024603689),(236,891425031574011810672575840326),(238,120410080493682),(241,753752),(242,981893580485443699),(247,413),(249,12766281925968196763674),(258,100063209275446),(259,11544125578),(260,116562327077014),(268,45338112846334656269336590),(269,409870998612090894),(270,2332742054721878788405404268511246),(272,30790016974870),(273,420),(277,12323560027517237149743),(282,4612167953620597448730),(283,139103389261938),(285,463901001343385614),(287,264949393471234821048244518918),(288,432),(290,1823976541990764550),(295,416),(296,124259512238194),(297,428),(300,12322906976431257542670),(301,424),(304,481935743771099215),(306,12550840434),(307,753744),(308,563016481593032760),(309,50583642456090),(310,124259646742642),(311,1841990940500246534),(312,2080587798),(313,136904366006386),(320,14698373267),(324,124259512262770),(326,1121520564580032626),(327,517972787932479526),(337,8389361752),(339,1135044009792184435),(342,68727262249052),(345,134155586986098),(347,14942272545964605792262),(351,100063276458038),(353,255045873156951779398740230154),(354,1837534625711849512),(355,120407999996018),(359,16711491699),(363,14351814606019314769930),(365,517973337956999210),(375,26391433527334),(377,463901001410535438),(378,1585403418477985884),(387,1139540460647653546),(388,5906227217),(393,120960977158258),(395,517946396431958042),(397,1017933924523991154),(400,1135041810433212531),(402,58830449360938),(403,2028471242300489109506482273075206),(408,9187460449436949430387),(416,1121516714007257202),(418,8389263389),(424,63779392602162),(428,9298276030116109803634),(437,120406859137138),(438,12323560068200509964302),(442,563016481593065532),(443,986391685037899935),(466,119852807888913),(480,6715326495144419672203),(481,8389328925),(498,1522266157712302098),(512,103916399476766),(522,1135026963468754974),(527,1116958686003912803),(541,3481903),(544,16711876777),(548,107212048482320),(549,1288055334031802385),(566,12322906976431189925902),(577,103366643826860),(588,14497235144),(614,1621353597059530792),(615,1621361843598065704),(642,15906463915),(673,1135043461982617780),(705,76473708738656327737770163),(722,711647911263723535),(723,3514655),(724,3547451),(727,86871082655759),(738,819741997224288271),(787,3481935),(788,3514703),(791,3187027),(794,3514721),(798,3514715),(823,123323642009937538569273382),(828,3449203),(834,80273610948714),(837,227),(858,8389353560),(900,13651153627726985224245),(925,80273610948686),(937,1135006073687965820),(941,986403780672577695),(946,819754099772031030),(950,1139531114798727325),(984,102816283836554),(997,1116994972370542650),(1008,139102986395821),(1012,102816686686381),(1037,3481959),(1050,46),(1062,3449143),(1067,1134987379708313724),(1081,139100771729562),(1083,842260551895662682),(1088,3416411),(1092,711631969956159518),(1094,1103501219409182857),(1109,102816753819802),(1114,87421510336535),(1115,9298275992726473170974),(1128,138553096110173),(1131,1116978479696125980),(1134,13208332681418425950255),(1145,3481963),(1151,108203104088588605979025455),(1156,139104597278907),(1163,14094508182),(1170,102815948423322),(1178,6715263390866586460175),(1180,120410617782426),(1205,139104060407995),(1220,1139531665762771132),(1222,986403780672577675),(1230,7969939295830436675730),(1241,810745250310135838),(1248,139100771778736),(1253,34458075586179676921987090),(1260,981872140075745370),(1264,9335151499467107565724),(1275,12550865069),(1280,98967926063134),(1286,138548129792081),(1287,85771571306524),(1290,1135043455740772441),(1312,9150404784419448447030),(1322,98967590600782),(1323,100060793004071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577036 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xc004802b00ad 0x11c40158038809b 0xf3c355818f0dd6 0xd4392806d009a) (w 0x1c3c38a82530c7a 0x1a2c00d80030012 0x1e2c3e58308806b 0xc2437b40398d66)) (q (w 0x19a026c6a911ae 0x18d417a801b04aa 0x284026803904a6 0xd40c381890306) (w 0x1a401581a280cf 0x18f401c804d00ce 0x61c345800904a6 0x28401a81830312))) (q (q (w 0x1e2c1e783448073 0x19e3cd86b30de6 0x13450a847105e9 0xf7424c404d8032) (w 0x1bf425380550a1e 0x28341334069884e 0xc5c16c82fb02ae 0x1b612a82410b52)) (q (w 0x1a203dc1f91069 0x19e400c825500da 0x70402540198446 0x16a412788d100d6) (w 0x19c0f786930482 0x13403d80190056 0x94c31e863500ce 0x61c0c481830072)))) (q (q (q (w 0x6c004868b006a 0x94c31a804c8033 0x10c405087828057 0x1dd40c386d10612) (w 0xc38681890d62 0x1e1201ac0090032 0x60c3788035068a 0x6243588775079e)) (q (w 0x2400c80030e1a 0xa9c02480788007 0x10f402d4019810a 0xe603084ce806b) (w 0x12637b83c30f91 0x160a025c2d50005 0x2dc23c81690a0a 0xc09b830b0186))) (q (q (w 0x18617f800280b7 0xa033c14d0005 0x5040014069828a 0x1b609e800280d7) (w 0xa03cc2e50005 0x4bc001407b85c6 0x1fe09c800280fb 0xa042c2ed0005)) (q (w 0xb9c001408985d6 0x2761828002811f 0xa052c3010005 0x21dc00140a78406) (w 0x2de3f48002816b 0xa05dc96b0005 0xa3400140c3931a 0x3260b98002818b))))) (q (q (q (q (w 0xa04ac0950005 0x270400140cb86ee 0x366492800281a3 0xa06fc76d0005) (w 0x100400140e59156 0x3ae09d800281cf 0xa077c9f70005 0x1ec400140f582ca)) (q (w 0x40e484800281ef 0xa05fc0bf0005 0x120c0014105860e 0x4261408002820f) (w 0xa085c2650005 0x72c001410f8eb6 0x3ee07d8002822b 0x36a08bc8730005))) (q (q (w 0x1f8400140db8096 0x44e0898002823b 0x112001c0750005 0x12c00f40458096) (w 0x2b415f850e803f 0x682025c0e10156 0x3f418d828906b2 0x20c4c4809a80eb)) (q (w 0x732041c9170412 0x3f403a854304da 0x142203ac2890566 0x26e15f87851482) (w 0x762055c41f0fdd 0x2b616b80310cae 0x38625884af0559 0x1cea08fc465028d)))) (q (q (q (w 0x44407a80b5046a 0xc7a05ac07f00da 0x3d60c5815b0506 0x402090c2cb063d) (w 0x882080c4270232 0x88c426829b02a6 0x75402281628233 0x56c0068206808b)) (q (w 0x3a604a811701d2 0x94c2d3802d0089 0xa6a022c25b0876 0x69a08bc24d056a) (w 0x23fc12281c3095a 0x38c0fd81f5094e 0xb411d80450096 0x96c40d843b03aa))) (q (q (w 0x21340e381170cf2 0x1ce409341238446 0x8fc16d82ef0426 0x1ef425382570386) (w 0x23404987c300be 0x96c40d81170246 0x71c1118679109a 0x9bc337405f906a)) (q (w 0x12c07181db03f6 0x19e40ea82f30476 0x206c0e384c10446 0x24c3e3412384b6) (w 0x1d3c05587f50246 0xf9202fc83500be 0x195c32d862f056e 0xd441fd8365099a)))))) (q (q (q (q (q (w 0xa5c14c82690336 0x147c0f78687037e 0x76c0cd40ab81c6 0x8bc118823f0572) (w 0x12c07180ab022e 0x94c2d381d502c6 0x96c21d81ef0d0e 0x1d0c1118679109a)) (q (w 0x2ae28f87eb0fae 0x2ac071c0930f81 0x20d402f87ef0fe2 0x139402880a880bf) (w 0x8ec16d8325003a 0x8fc1a68714803b 0x142c08b8257003a 0x22240e381c311ba))) (q (q (w 0x22dc391871f0e4a 0x17c38387190e3a 0x19e4426825b1036 0xc9a028c8350446) (w 0x9ec1ba81c50746 0xa3a02fc0b301b6 0x8402f81c9004a 0x94c2d381d502c6)) (q (w 0x88c33c850b0d26 0x1a1c12d881b02f6 0x29043bf85c503de 0x26c3c282bf0f06) (w 0x1cac3bc877d0e1a 0x20d4111867900a2 0x6402b405f81d2 0x11425381228033)))) (q (q (q (w 0x11612d843b005a 0x9e40eb823f0039 0x9c414f82a1015e 0x23fc147835d015a) (w 0x1f243de8739094e 0x23404980870f86 0x206c2a281c7008a 0x20d4111884d04b6)) (q (w 0xc84168855c803b 0x374370843d0842 0x38c00e81d501aa 0xe200ec835003a) (w 0xbcc11d81db03ea 0x14041eb80188073 0xefc1de84d909c2 0xe42d787151366))) (q (q (w 0x2374263835d0e12 0x1c7c392888911fe 0x7438387190e3a 0x88c40d88f30cf2) (w 0x1514074883504b6 0x294044401980be 0x149c2858249003b 0x19e43bc820b0586)) (q (w 0x9bc16240458446 0x8bc012835d03b6 0x1d92012c28f02ba 0x840128045059e) (w 0x15140ea81630096 0x94c2d387850e56 0x88c33c825b0876 0x17143bf82bf0efa))))) (q (q (q (q (w 0x3a402f80190e1a 0xd740184019906a 0x960e382ee8043 0xc612d843b0459) (w 0x11612389350459 0xc7a025c0610241 0x21407281f1008a 0x39418f404580c2)) (q (w 0x6fc027405f80c2 0x8bc0ea81f503f6 0x13e12d843b0062 0x12a030c2470095) (w 0x91c02f40858466 0x9dc02780810d7a 0x17a027c7d70e86 0x1fac027805f8466))) (q (q (w 0x13e41a80190e3a 0x6417980610b5d 0x2140288835009e 0x252028c01900a2) (w 0x14402f802503e2 0x9641a8019009e 0x1c3412d843b0089 0x6441a802500be)) (q (w 0x1af40c886e08033 0x169c13880dd0896 0x96088883504a6 0x1ce447f8021051d) (w 0x206c01281c70f86 0x21c138809f04b6 0x44412985a702c6 0x8fa010c8350032)))) (q (q (q (w 0x147c0e1850b04ae 0x19e4384823b0072 0x71c147835d0446 0x9612d881b11fe) (w 0xef40c783450dd5 0x1c6438380250b4a 0x20d40e3828f069a 0x1c7c39288890e2a)) (q (w 0x412010c0210e3a 0x1e40ad80f509f2 0x84012c1130182 0x19438640218032) (w 0x20d400c81110042 0x3d400e80ce8033 0x7c401882330096 0x37a00ec1090192))) (q (q (w 0x2400c402180b6 0xc60ce81148033 0x4540ad81b5040d 0x67c047403981ee) (w 0x47c3bf404580b2 0x13e3ba86f10eee 0x3d40f8818900a5 0x6441a8113012a)) (q (w 0x1c402540518012 0x7401880a7019e 0x7600488350192 0x2e400b846d13b1) (w 0x21402e40178e76 0x240f880a7019e 0x126421382a28063 0x12c01f833106da))))))) (q (q (q (q (q (q (w 0xc406c800f0596 0x5d400b818311a2 0x6c02a82cf003a 0x62402882530c52) (w 0x132007c8350032 0x94c31a80190306 0x61c0288189001e 0x62404b400f8032)) (q (w 0x3c00680f302fa 0x2401c400d8032 0x160068007000a 0x3ac3a980b50035) (w 0x6740d481ad0356 0x1403f806d033e 0x2401240078032 0x53c13583a4801b))) (q (q (w 0x794210834907ba 0x7cc1518267084e 0x18f40c4800d11a2 0x2441a80f904a6) (w 0x1ac03f807d0222 0x160038019000a 0x1b434280b510ad 0x2fc1e0400780fe)) (q (w 0x32a006c0bd06d6 0x24e403181b702ce 0x3f40ee831306d6 0xb1c1b5400f80d6) (w 0x82200bc06b0196 0x9240de822101aa 0x16042bf810709da 0x660028027046e)))) (q (q (q (w 0x223403b80010145 0x3c403380ff00de 0x1a40c9899d004e 0x3f402082b304a2) (w 0x3ec004800d0042 0x1408580a1046e 0x4640bb87828003 0x6f40b082b1084e)) (q (w 0x147400180d10492 0x40c08e868709f2 0x400981ef0176 0x2441a868b0142) (w 0x7c3e04001800a 0x20d400282410266 0x26200ec0dd0007 0x1554077831f0486))) (q (q (w 0x944159899d00f6 0x42c004800d01fa 0x86435a400d81f6 0x1cc37484630706) (w 0x3409980d501ba 0x1a2c00280010012 0x3600d88350126 0x36006801d0db1)) (q (w 0x2410280090199 0x343ba801f8da2 0x8a006c0050012 0x9440448717082a) (w 0xc7c15881190492 0x2204345800501ce 0x20d4004870d049e 0x14085800d1402))))) (q (q (q (q (w 0x35c021400d8002 0x1d436e86e700e6 0x191421d80dd005a 0x140f7825b0006) (w 0x20d404980090d16 0x340008005003e 0x743ba40038012 0xe00480030db2)) (q (w 0x1a2c00180750079 0x240028001001a 0xac405b81068003 0xe150829f0492) (w 0x363e481510455 0x2740af82b313c1 0x14007401d84e6 0x10ac08d89ca801f))) (q (q (w 0x1ae43538261046a 0x7e1af83cf0796 0xc022802f1169 0x295405280d9014e) (w 0x283c070801f14ae 0x109c2208189001a 0x99c0f1884d0c4e 0x6c004822304b6)) (q (w 0x3c46880fb018a 0x60c345801d04e6 0xe41a80050002 0x38400f81710f75) (w 0xdc0f98a0f07ba 0x1c44084270312 0x444127826703c6 0x3c468801b0006)))) (q (q (q (w 0x60c345801d04e6 0x1d2001c0050002 0x240028017013a 0x13e415880d0800f) (w 0x3604e80bb0032 0x4c00681890055 0x43458183000e 0x34a001c0050006)) (q (w 0x62435887750706 0x1043bb8465106a 0x2400281830de2 0x600180010036) (w 0xec06183a9090d 0x3f401a825100ce 0x1401480010682 0x1a416380948007))) (q (q (w 0x3b40334007800a 0x3f400382510106 0x1411b809d0002 0x63410d804e800f) (w 0x22043ba86b10eee 0x1c009824f001a 0x2441a85af0d16 0x61c00280010322)) (q (w 0x4040f140078002 0x3635586b90d52 0xa007c1910001 0x1a2c0038001031a) (w 0x1c002868b00ea 0x4043dd40038012 0x283c02388d10092 0x63446881d1001a)))))) (q (q (q (w 0x40038003001e 0x1c541e78056800b 0x1c00180050d56 0x61c0004003801e) (w 0xe00580018006 0x2002c32f0001 0x4400040078656 0x2e00a80008013)) (q (w 0x2006c32d0001 0x1e94000400f8e66 0x1e7c0bf81328023 0x1c4c0008007000a) (w 0x78a003c8350002 0x874130816f0162 0x18f40c087ab021a 0x112412c83cb079a))) (q (q (w 0xe0c12986290296 0x1eb4003810f0f42 0x2400780110f3e 0x14000800b0006) (w 0x46c1374013801a 0x1b5c37a80c70066 0x1e843cf81850302 0x440078007021e)) (q (w 0x24400680050002 0x1e7c00980b90116 0x400580030012 0x106a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h48 h55 h56 h59 h61 h80 h95 h96 h107 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2577036 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1048,(R u34 Z2131 34),Z3593⟩,⟨Z308,(R u18 Z1303 18),(R Z2377 u112 112),Z3847⟩,⟨Z565,(R u96 Z1528 96),(R (R u120 Z2911 120) u128 128),Z3958⟩,⟨(R u80 Z805 80),Z1860,(R (R Z3227 u125 125) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z100 1),(R u82 Z1114 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3670⟩,⟨(R u80 Z394 80),(R (R Z1367 u31 31) u59 59),(R u48 (R Z2460 u16 16) 48),Z3884⟩,⟨Z630,Z1659,Z2968,Z3978⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z3328,Z4084⟩⟩,⟨⟨Z174,(R u96 Z1225 96),Z2276,Z3745⟩,⟨(R u65 Z449 65),(R u96 Z1425 96),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z660,(R u98 Z1739 98),Z3016,Z4003⟩,⟨Z924,(R Z1979 u55 55),Z3445,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1262,(R u48 Z2331 48),Z3803⟩,⟨Z524,Z1478,Z2753,(R Z3934 u115 115)⟩,⟨(R u80 Z700 80),(R u34 Z1811 34),(R (R Z3122 u123 123) u128 128),(R Z4026 u87 87)⟩,⟨(R u82 Z998 82),Z2074,Z3539,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1075 u87 87) u117 117),(R u98 Z2145 98),Z3598⟩,⟨Z315,(R u82 Z1323 82),(R u63 (R u48 Z2385 48) 63),Z3860⟩,⟨(R u80 Z598 80),Z1535,(R (R Z2933 u59 59) u61 61),Z3962⟩,⟨(R u96 (R u80 Z811 80) 96),Z1875,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4052⟩⟩,⟨⟨(R u65 Z116 65),Z1126,(R u48 Z2235 48),Z3686⟩,⟨(R u1 Z414 1),(R (R Z1389 u95 95) u123 123),(R (R Z2537 u115 115) u117 117),Z3896⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),Z2978,(R Z3982 u87 87)⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z3339,(R Z4091 u115 115)⟩⟩,⟨⟨(R u1 Z195 1),Z1235,(R Z2299 u61 61),Z3760⟩,⟨Z460,(R u96 Z1432 96),Z2655,Z3919⟩,⟨Z666,Z1746,(R Z3092 u59 59),(R Z4008 u117 117)⟩,⟨Z936,Z2011,Z3462,(R Z4113 u103 103)⟩⟩,⟨⟨Z249,Z1274,(R u48 Z2341 48),Z3810⟩,⟨(R u107 Z545 107),(R (R Z1495 u95 95) u125 125),(R Z2776 u56 56),Z3939⟩,⟨Z722,(R u98 Z1826 98),Z3196,(R Z4031 u87 87)⟩,⟨(R u82 Z1009 82),(R u107 Z2091 107),Z3545,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1087 18),(R u98 Z2157 98),Z3633⟩,⟨Z319,(R u82 Z1334 82),(R u63 Z2398 63),Z3868⟩,⟨Z618,(R u96 Z1540 96),Z2948,Z3967⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z1901 u103 103) u117 117),Z3317,Z4058⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1155 u31 31) u55 55),(R u48 Z2242 48),Z3703⟩,⟨(R u1 Z424 1),Z1394,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z648,(R u98 (R u65 Z1695 65) 98),Z2994,Z3986⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3412,Z4098⟩⟩,⟨⟨(R u1 Z207 1),Z1245,(R (R Z2323 u111 111) u125 125),Z3786⟩,⟨(R Z509 u66 66),(R u96 Z1439 96),(R u120 Z2690 120),Z3923⟩,⟨Z670,(R Z1770 u43 43),Z3111,Z4014⟩,⟨(R (R Z966 u87 87) u115 115),(R u48 Z2026 48),Z3467,Z4130⟩⟩,⟨⟨Z293,Z1283,(R u48 Z2345 48),Z3823⟩,⟨Z550,Z1500,(R u120 Z2795 120),Z3944⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1836 98),(R Z3201 u61 61),Z4036⟩,⟨Z1023,(R u107 Z2103 107),Z3560,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1103 82),(R u107 Z2200 107),Z3641⟩,⟨(R (R Z350 u87 87) u103 103),Z1355,(R u48 Z2456 48),Z3880⟩,⟨Z622,(R u96 (R u80 Z1644 80) 96),(R Z2962 u123 123),Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3321,Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1208 u32 32) u56 56),(R u107 Z2257 107),Z3735⟩,⟨(R u65 Z441 65),Z1403,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨Z656,(R u98 Z1732 98),Z3003,(R Z3993 u103 103)⟩,⟨(R u82 Z914 82),Z1959,Z3432,Z4102⟩⟩,⟨⟨(R u65 Z227 65),Z1254,(R Z2327 u125 125),Z3794⟩,⟨Z515,(R (R Z1469 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),(R Z3928 u103 103)⟩,⟨Z690,(R u34 Z1800 34),(R (R Z3118 u123 123) u128 128),(R Z4020 u87 87)⟩,⟨(R u18 Z974 18),(R u120 Z2056 120),Z3495,(R Z4142 u115 115)⟩⟩,⟨⟨Z300,(R u18 Z1290 18),Z2365,Z3837⟩,⟨(R u107 Z556 107),Z1509,(R u120 (R u119 Z2889 119) 120),Z3951⟩,⟨(R u80 Z752 80),Z1850,Z3223,Z4042⟩,⟨Z1038,Z2117,Z3578,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1057,(R u34 Z2134 34),Z3594⟩,⟨Z309,(R u82 Z1316 82),(R Z2378 u112 112),Z3848⟩,⟨Z575,(R u96 Z1529 96),Z2912,Z3959⟩,⟨(R u96 (R u80 Z806 80) 96),Z1866,(R Z3228 u125 125),Z4048⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1119 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3680⟩,⟨Z402,Z1369,(R u48 (R Z2461 u16 16) 48),Z3885⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),Z2969,Z3979⟩,⟨(R u18 Z891 18),(R u34 Z1922 34),Z3333,Z4088⟩⟩,⟨⟨(R Z189 u66 66),(R u120 (R u96 Z1226 96) 120),Z2283,Z3756⟩,⟨(R u65 Z450 65),(R u96 Z1426 96),(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z663,(R u98 Z1740 98),Z3017,(R Z4005 u115 115)⟩,⟨Z926,(R Z1982 u55 55),Z3456,(R (R Z4109 u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1265,(R u48 Z2332 48),Z3805⟩,⟨Z529,Z1479,Z2761,(R Z3935 u117 117)⟩,⟨(R u80 Z701 80),(R u34 Z1812 34),Z3177,(R Z4027 u87 87)⟩,⟨(R u82 Z999 82),Z2083,Z3540,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,(R u98 Z2148 98),Z3613⟩,⟨Z316,(R u82 Z1325 82),(R u63 (R u48 Z2390 48) 63),Z3861⟩,⟨(R u80 Z610 80),Z1536,(R (R Z2934 u59 59) u61 61),(R Z3963 u87 87)⟩,⟨(R u80 Z814 80),Z1877,(R u63 Z3265 63),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1151 u31 31) u55 55),(R u48 Z2236 48),Z3688⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2541,Z3897⟩,⟨Z639,(R u98 (R u65 Z1689 65) 98),Z2990,Z3983⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3341,(R Z4092 u115 115)⟩⟩,⟨⟨(R u1 Z200 1),Z1236,(R Z2300 u61 61),Z3762⟩,⟨Z471,(R u96 Z1433 96),Z2656,Z3920⟩,⟨Z667,Z1752,(R Z3093 u59 59),Z4011⟩,⟨Z937,(R u48 Z2013 48),Z3463,Z4126⟩⟩,⟨⟨Z261,Z1277,(R u48 Z2342 48),Z3813⟩,⟨Z546,(R (R Z1496 u95 95) u125 125),(R Z2779 u56 56),Z3940⟩,⟨Z724,(R u98 Z1827 98),(R Z3198 u61 61),(R Z4032 u87 87)⟩,⟨(R u82 Z1010 82),(R u107 Z2093 107),Z3547,(R (R Z4153 u115 115) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1089 18),(R u98 Z2160 98),Z3635⟩,⟨Z320,Z1337,(R u63 Z2402 63),Z3873⟩,⟨Z619,(R u96 Z1541 96),(R (R Z2959 u123 123) u125 125),Z3968⟩,⟨(R (R u80 Z825 80) u112 112),(R (R Z1904 u103 103) u117 117),Z3318,(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R Z2247 u43 43),Z3706⟩,⟨(R u1 Z426 1),Z1397,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),Z2995,Z3990⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3415,Z4099⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R Z2324 u111 111),Z3787⟩,⟨(R Z510 u66 66),Z1444,(R u120 Z2691 120),Z3924⟩,⟨Z671,(R u107 Z1781 107),Z3112,Z4016⟩,⟨(R (R Z969 u87 87) u115 115),(R u48 Z2029 48),Z3488,Z4131⟩⟩,⟨⟨(R Z295 u66 66),Z1285,Z2354,Z3830⟩,⟨(R u107 Z551 107),Z1506,(R Z2804 u117 117),Z3945⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1837 98),Z3220,Z4037⟩,⟨Z1025,(R u107 Z2106 107),Z3574,(R Z4159 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1107 82),(R u107 Z2211 107),Z3644⟩,⟨(R (R Z351 u87 87) u103 103),(R (R Z1363 u31 31) u59 59),(R u48 (R Z2457 u16 16) 48),Z3881⟩,⟨Z625,(R u96 (R u80 Z1646 80) 96),(R (R Z2964 u123 123) u125 125),Z3974⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z3323,Z4064⟩⟩,⟨⟨Z139,(R u96 Z1222 96),(R u107 Z2258 107),Z3738⟩,⟨(R u65 Z443 65),Z1404,Z2597,Z3911⟩,⟨Z657,(R u98 Z1735 98),Z3004,(R Z3994 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1962,Z3434,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1256,(R (R Z2328 u111 111) u125 125),Z3799⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨(R Z692 u16 16),(R u34 Z1801 34),(R (R Z3119 u123 123) u128 128),(R Z4021 u87 87)⟩,⟨(R u18 Z983 18),(R (R Z2059 u103 103) u112 112),Z3496,(R Z4143 u117 117)⟩⟩,⟨⟨Z303,(R u18 Z1293 18),Z2374,Z3839⟩,⟨(R u107 Z557 107),Z1510,(R u120 (R u119 Z2891 119) 120),Z3954⟩,⟨(R u80 Z755 80),Z1852,(R (R Z3224 u125 125) u128 128),Z4043⟩,⟨Z1039,(R u34 Z2119 34),Z3579,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1071 u87 87) u117 117),(R u34 Z2135 34),Z3595⟩,⟨Z310,(R u82 Z1319 82),(R Z2379 u112 112),Z3854⟩,⟨(R Z588 u16 16),(R u96 Z1530 96),Z2920,Z3960⟩,⟨(R u80 Z808 80),Z1867,(R Z3229 u128 128),Z4049⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1120 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3682⟩,⟨(R u1 Z408 1),Z1370,Z2488,Z3886⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2971,Z3980⟩,⟨(R u18 Z893 18),(R u34 Z1924 34),Z3335,Z4089⟩⟩,⟨⟨(R Z193 u66 66),(R u120 Z1227 120),Z2285,Z3758⟩,⟨(R u65 Z452 65),(R u96 Z1427 96),(R (R Z2620 u55 55) u59 59),Z3917⟩,⟨Z664,(R u98 Z1742 98),Z3071,(R Z4006 u115 115)⟩,⟨Z934,(R Z1983 u55 55),Z3458,(R Z4111 u103 103)⟩⟩,⟨⟨Z244,Z1268,(R u48 Z2333 48),Z3806⟩,⟨(R Z536 u43 43),Z1490,Z2762,Z3937⟩,⟨(R u80 Z711 80),(R u34 Z1813 34),Z3194,(R (R Z4028 u87 87) u115 115)⟩,⟨(R u82 Z1000 82),(R Z2086 u43 43),Z3542,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1077 18),(R u98 Z2151 98),Z3620⟩,⟨Z317,(R u82 Z1329 82),(R u63 (R u48 Z2392 48) 63),Z3863⟩,⟨Z611,(R u96 Z1538 96),(R (R Z2935 u59 59) u61 61),Z3964⟩,⟨(R u96 (R u80 Z815 80) 96),Z1887,(R u63 (R u48 Z3267 48) 63),Z4055⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1153 u31 31) u55 55),(R u48 Z2240 48),Z3691⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨Z643,(R u98 (R u65 Z1692 65) 98),Z2991,Z3984⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3353,(R Z4094 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1239,(R Z2302 u61 61),Z3763⟩,⟨(R Z484 u2 2),(R u96 Z1437 96),(R Z2670 u56 56),Z3921⟩,⟨Z668,Z1765,(R Z3094 u59 59),Z4012⟩,⟨Z951,(R u48 Z2016 48),Z3464,(R Z4127 u115 115)⟩⟩,⟨⟨(R Z270 u2 2),Z1280,(R u48 Z2343 48),Z3816⟩,⟨(R u107 Z547 107),(R (R Z1497 u95 95) u125 125),(R u120 Z2793 120),Z3942⟩,⟨Z735,(R u98 Z1828 98),(R Z3199 u61 61),(R Z4033 u87 87)⟩,⟨(R u82 Z1011 82),Z2096,Z3553,(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1094 18),(R u98 Z2163 98),Z3637⟩,⟨Z331,Z1341,(R u48 Z2446 48),Z3874⟩,⟨Z620,(R u96 Z1542 96),(R (R Z2960 u123 123) u125 125),(R Z3969 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z3319,(R Z4060 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1185,(R u107 Z2252 107),Z3726⟩,⟨(R u65 Z437 65),Z1398,(R u98 (R u82 Z2583 82) 98),Z3905⟩,⟨Z653,(R u98 Z1730 98),Z2997,Z3991⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3417,Z4100⟩⟩,⟨⟨(R u1 Z212 1),Z1248,(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨Z512,Z1447,(R Z2697 u115 115),Z3926⟩,⟨Z678,(R (R Z1795 u103 103) u115 115),Z3113,(R Z4017 u87 87)⟩,⟨Z970,(R Z2034 u56 56),Z3489,Z4132⟩⟩,⟨⟨(R Z296 u66 66),Z1286,Z2361,Z3833⟩,⟨(R u107 Z554 107),Z1507,(R u120 (R u119 Z2886 119) 120),Z3948⟩,⟨(R Z750 u31 31),(R u98 Z1839 98),Z3221,(R Z4038 u103 103)⟩,⟨Z1027,Z2109,Z3575,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1109 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3661⟩,⟨Z353,(R (R Z1364 u31 31) u59 59),(R u48 (R Z2458 u16 16) 48),Z3882⟩,⟨Z626,(R u96 (R u80 Z1649 80) 96),Z2965,(R Z3975 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z3325,(R Z4079 u103 103)⟩⟩,⟨⟨(R Z164 u2 2),(R u120 (R u96 Z1223 96) 120),(R u107 Z2259 107),Z3739⟩,⟨(R u65 Z446 65),(R u96 Z1421 96),Z2610,(R Z3912 u115 115)⟩,⟨Z658,(R u98 Z1736 98),Z3013,Z3998⟩,⟨Z917,Z1965,Z3437,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1259,Z2329,Z3800⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3932⟩,⟨(R Z694 u16 16),(R u34 Z1802 34),(R (R Z3120 u123 123) u128 128),(R (R Z4022 u87 87) u103 103)⟩,⟨(R u18 Z985 18),Z2064,Z3524,(R Z4144 u117 117)⟩⟩,⟨⟨Z306,(R u18 Z1297 18),Z2375,Z3840⟩,⟨(R u107 Z558 107),(R Z1526 u32 32),(R u120 (R u119 Z2892 119) 120),(R Z3955 u115 115)⟩,⟨(R (R Z776 u95 95) u111 111),Z1854,(R (R Z3225 u125 125) u128 128),(R Z4044 u115 115)⟩,⟨Z1043,(R u34 Z2122 34),Z3589,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1072 u87 87) u117 117),(R u34 Z2137 34),Z3596⟩,⟨Z314,(R u82 Z1322 82),(R Z2381 u112 112),Z3858⟩,⟨(R Z590 u16 16),Z1533,Z2922,Z3961⟩,⟨(R u96 (R u80 Z809 80) 96),Z1874,(R u63 Z3235 63),Z4051⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1121 82),Z2223,Z3684⟩,⟨(R u1 Z411 1),Z1381,Z2499,Z3895⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),Z2972,(R Z3981 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z3337,Z4090⟩⟩,⟨⟨Z194,(R u120 (R u96 Z1228 96) 120),(R Z2297 u61 61),Z3759⟩,⟨Z459,Z1428,Z2647,Z3918⟩,⟨Z665,(R u98 (R Z1745 u66 66) 98),Z3085,(R Z4007 u117 117)⟩,⟨Z935,(R Z1984 u55 55),Z3460,(R Z4112 u103 103)⟩⟩,⟨⟨Z247,Z1273,Z2339,Z3809⟩,⟨(R u107 Z542 107),(R Z1494 u95 95),Z2763,Z3938⟩,⟨(R u80 Z713 80),(R u34 Z1815 34),Z3195,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u82 Z1007 82),(R Z2088 u43 43),Z3543,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1083 18),(R u98 Z2154 98),Z3632⟩,⟨Z318,(R u82 Z1332 82),(R u63 Z2396 63),Z3866⟩,⟨Z615,(R u96 Z1539 96),(R (R Z2938 u59 59) u61 61),Z3965⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R Z1899 u103 103) u117 117),(R u63 (R u48 Z3270 48) 63),Z4057⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1154 u31 31) u55 55),(R u48 Z2241 48),Z3697⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R Z3900 u87 87)⟩,⟨Z647,(R u98 (R u65 Z1694 65) 98),Z2992,Z3985⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3375,Z4097⟩⟩,⟨⟨(R u1 Z206 1),Z1242,Z2309,Z3764⟩,⟨(R Z507 u66 66),(R u96 Z1438 96),(R Z2673 u56 56),(R Z3922 u87 87)⟩,⟨Z669,(R Z1768 u43 43),(R Z3096 u59 59),Z4013⟩,⟨(R (R Z965 u87 87) u115 115),(R u48 Z2020 48),Z3465,(R Z4128 u117 117)⟩⟩,⟨⟨Z281,Z1282,(R u48 Z2344 48),Z3817⟩,⟨(R u107 Z548 107),(R (R Z1499 u95 95) u125 125),(R u120 Z2794 120),(R Z3943 u87 87)⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1829 98),(R Z3200 u61 61),Z4034⟩,⟨Z1021,(R u107 Z2102 107),Z3559,(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1095 18),(R u107 Z2198 107),Z3639⟩,⟨(R (R Z349 u87 87) u103 103),Z1349,(R u48 Z2449 48),Z3875⟩,⟨Z621,Z1551,(R (R Z2961 u123 123) u125 125),Z3971⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3320,Z4062⟩⟩,⟨⟨(R u65 Z129 65),Z1188,(R u107 Z2253 107),Z3733⟩,⟨(R u65 Z440 65),Z1402,(R u98 (R u82 Z2586 82) 98),(R Z3906 u103 103)⟩,⟨Z654,(R u98 Z1731 98),Z2998,Z3992⟩,⟨(R u82 Z912 82),Z1955,Z3424,Z4101⟩⟩,⟨⟨(R u65 Z221 65),Z1251,(R (R Z2326 u111 111) u125 125),Z3793⟩,⟨Z513,Z1464,Z2710,Z3927⟩,⟨Z681,Z1799,Z3117,(R Z4018 u87 87)⟩,⟨(R u18 Z972 18),(R u120 Z2053 120),Z3491,(R Z4141 u115 115)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,Z2363,Z3835⟩,⟨Z555,Z1508,(R u120 (R u119 Z2888 119) 120),(R Z3949 u103 103)⟩,⟨(R u80 Z751 80),(R u98 Z1840 98),Z3222,Z4040⟩,⟨Z1037,Z2115,Z3577,(R Z4161 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),(R (R u107 Z2218 107) u111 111),Z3665⟩,⟨Z356,(R (R Z1366 u31 31) u59 59),(R u48 (R Z2459 u16 16) 48),Z3883⟩,⟨Z628,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2966,(R Z3976 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z3327,(R Z4080 u103 103)⟩⟩,⟨⟨Z173,(R u120 Z1224 120),(R Z2275 u112 112),Z3741⟩,⟨(R u65 Z447 65),Z1424,(R (R Z2615 u55 55) u59 59),(R Z3913 u117 117)⟩,⟨Z659,(R u98 Z1737 98),Z3015,Z4002⟩,⟨Z922,Z1971,Z3439,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),Z1260,(R u48 Z2330 48),Z3801⟩,⟨Z520,(R (R Z1473 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨(R Z695 u16 16),(R u34 Z1810 34),(R Z3121 u123 123),(R Z4024 u87 87)⟩,⟨(R u82 Z997 82),Z2070,Z3538,Z4147⟩⟩,⟨⟨Z307,(R u18 Z1299 18),(R Z2376 u112 112),Z3841⟩,⟨Z559,(R u96 Z1527 96),(R u120 Z2897 120),(R Z3956 u117 117)⟩,⟨(R u80 Z804 80),Z1855,(R (R Z3226 u125 125) u128 128),(R Z4045 u117 117)⟩,⟨Z1046,(R u34 Z2125 34),Z3591,Z1046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
