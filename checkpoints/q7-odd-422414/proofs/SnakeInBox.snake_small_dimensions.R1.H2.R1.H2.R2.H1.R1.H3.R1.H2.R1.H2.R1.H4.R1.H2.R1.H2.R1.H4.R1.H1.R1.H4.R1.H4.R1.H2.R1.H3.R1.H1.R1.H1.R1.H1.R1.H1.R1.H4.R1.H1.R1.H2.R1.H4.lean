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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 85772107743256) (lf 90119) (lf 90119)) (lf 56628540203047) (lf 7047094345) (lf 202317119488048)) (node (node (lf 918828892453732493) (lf 16241279011) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315267629) (lf 1712209) (lf 1139544861982818492)) (node (node (lf 1237015) (lf 15705350250) (lf 1237015) (lf 1237015)) (lf 8929061900174174208146) (lf 6241869909) (lf 3309873)) (node (lf 8043492070650799079562) (lf 103916399583387) (lf 1612345298024710182) (lf 3342697))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 58829174317131) (lf 68727329415221)) (node (node (lf 87420906365067) (lf 136351119769646) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417126) (lf 1990869) (lf 3547567)) (node (node (lf 10671546515) (lf 138555109113976) (lf 10671546515) (lf 10671546515)) (lf 16443154581) (lf 139103053717661) (lf 3522875)) (node (lf 12684861581) (lf 12685107381) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 15637815465) (lf 1053962173263995018) (lf 9298276040562678857908)) (node (node (lf 7600842271574581174410) (lf 12483076154) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288702993) (lf 16443449557) (lf 3490073)) (node (lf 1269787) (lf 100617260679318) (lf 1585318752055656528) (lf 3342663)) (node (lf 1302685) (lf 1548473) (lf 15906726059) (lf 3187075))) (node (node (node (lf 10403045515) (lf 11677319203) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 14027432077) (lf 1121530463204868280)) (node (node (lf 10403094675) (lf 15369617486) (lf 10403094675) (lf 10403094675)) (lf 63225610002451) (lf 14564368537) (lf 3326245)) (node (lf 87421711769739) (lf 16711622837) (lf 827491) (lf 3375457)) (node (lf 434217) (lf 56630151028807) (lf 1067481769849749676) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 95667712540696) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 7047028745) (lf 1666395641519816754)) (node (node (lf 17043571204103) (lf 16912449571) (lf 17043571204103) (lf 17043571204103)) (lf 12684992683) (lf 5436465225) (lf 3195139)) (node (node (lf 30238650343447) (lf 16644874360) (lf 30238650343447) (lf 30238650343447)) (lf 7852171315) (lf 68725718605853) (lf 3391797)) (node (lf 8043618172539877081226) (lf 103366643826842) (lf 15504007335) (lf 3457387))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (lf 2751782921) (lf 99740291179273090748661770) (lf 112434676543674628493180980)) (node (node (lf 96216999387271) (lf 113261912113206) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510375) (lf 133055538430098) (lf 3244301)) (node (lf 12282224791) (lf 30239992635415) (lf 1135028616763703452) (lf 3326269)) (node (lf 1288046537603203086) (lf 139100906021045) (lf 1117020816129425576) (lf 3506547))) (node (node (node (lf 1138699) (lf 100066161770526) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 7315497035) (lf 66527500640313)) (node (node (lf 10035389090457605750792) (lf 133053390143546) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879702697) (lf 1777815) (lf 3490077)) (node (lf 50029859676187) (lf 31339772715033) (lf 193520355442768) (lf 3342667)) (node (lf 1286297) (lf 581699) (lf 1941613) (lf 3416479))) (node (node (node (lf 13624369291) (lf 12482723875) (lf 13624369291) (lf 13624369291)) (lf 102816082649227) (lf 1695823) (lf 68727329366077)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (lf 92487031319405306755432466) (lf 1117012018828214424) (lf 3424553)) (node (lf 120407060603027) (lf 9150418326558640242840) (lf 1876195) (lf 3490145)) (node (lf 1482915) (lf 13893181639) (lf 1925295) (lf 95667175669776)))) (node (node (node (node (lf 89070240874630) (lf 113259898847256) (lf 89070240874630) (lf 89070240874630)) (lf 100616656707719) (lf 14564335817) (lf 16443662515)) (node (node (lf 43432789811215) (lf 11677491246) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 663629) (lf 3285391)) (node (node (lf 10256632912558071889926) (lf 133056342933606) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 93091568025198314593337364) (lf 6241755165) (lf 3473719)) (node (lf 51131384569883) (lf 33539064504349) (lf 8121032807) (lf 3285391))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (lf 7046766601) (lf 129207314784459) (lf 136905641320629)) (node (node (lf 96217938911371) (lf 126456051843126) (lf 96217938911371) (lf 96217938911371)) (lf 11745452175) (lf 7852499029) (lf 3522833)) (node (lf 48929945346057) (lf 1396146124410372118) (lf 778319) (lf 3195205)) (node (lf 1288081172555022350) (lf 12685058205) (lf 59930565173323) (lf 3309941))) (node (node (node (lf 1812062219) (lf 119857371365406) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 7315628109) (lf 1693419987324829752)) (node (node (lf 7674638247921714299016) (lf 14630469699) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879653521) (lf 1777753) (lf 3440927)) (node (lf 50029725442059) (lf 12416639157) (lf 106993846205060452603936802) (lf 3539279)) (node (lf 319523) (lf 1679561) (lf 68726792478765) (lf 3359103))) (node (node (node (lf 9887797121270329483274) (lf 14630469667) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8633913991695816810658) (lf 12322848423588720623686) (lf 1711436585663037500)) (node (node (lf 1466515) (lf 126458467762266) (lf 1466515) (lf 1466515)) (lf 102816485367955) (lf 1558297154291458074) (lf 3309867)) (node (lf 102815008776339) (lf 33539064422427) (lf 1892455) (lf 3309923)) (node (lf 1482925) (lf 13893165191) (lf 128658297176238) (lf 113259361976336)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 14564270217) (lf 68727597867123)) (node (node (lf 25840603750407) (lf 15369355310) (lf 25840603750407) (lf 25840603750407)) (lf 8707709976289488486540) (lf 114912858316945) (lf 3416479)) (node (node (lf 100615582834823) (lf 136355146301546) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 121510733455517) (lf 3391803)) (node (lf 10478164998020038606860) (lf 68723570860061) (lf 66527500754985) (lf 3457393))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 11342766217) (lf 120410416439435) (lf 136905641074869)) (node (node (lf 113810124955783) (lf 138550679928886) (lf 113810124955783) (lf 113810124955783)) (lf 26941189365777) (lf 1810645) (lf 3277077)) (node (lf 14563877015) (lf 100617327796375) (lf 6375989279) (lf 3342661)) (node (lf 87421577519247) (lf 16980091037) (lf 1630362445917470762) (lf 3424633))) (node (node (node (lf 5033385995) (lf 128653464518686) (lf 5033385995) (lf 5033385995)) (lf 90067113590792198824411146) (lf 15906480331) (lf 136904835801273)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 63225610018867) (lf 5973286937) (lf 3178789)) (node (lf 32437673615371) (lf 12416639129) (lf 1053968771944571042) (lf 3490139)) (node (lf 1368227) (lf 1876173) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 112711552966797) (lf 15435874339) (lf 112711552966797) (lf 112711552966797)) (lf 3288703019) (lf 14027448463) (lf 139104597410012)) (node (node (lf 29139004497941) (lf 138553095848026) (lf 29139004497941) (lf 29139004497941)) (lf 133602945163411) (lf 14832853147) (lf 3440943)) (node (lf 120409073901723) (lf 1414163272302936090) (lf 56631493189671) (lf 3424615)) (node (lf 1368103) (lf 5436416071) (lf 7047094321) (lf 128652524994576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871619387416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 5436416009) (lf 1990771)) (node (node (lf 1171471) (lf 16241680498) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 5436465229) (lf 3129438)) (node (node (lf 17044108140563) (lf 16241279077) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 6241869901) (lf 3162419)) (node (lf 8043618172539944263826) (lf 102816351084699) (lf 15638257891) (lf 3359083))) (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 58829979639883) (lf 68727597867093)) (node (node (lf 96216999387275) (lf 138550143057966) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899417102) (lf 1990875) (lf 3383707)) (node (lf 12282159251) (lf 9002857885867424759956) (lf 139103053652125) (lf 3178813)) (node (lf 8117414155484147122316) (lf 12685107373) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 10603487262) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524425) (lf 1679437) (lf 2039929)) (node (node (lf 7600842271574581174406) (lf 15369453626) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 3288670225) (lf 16443482325) (lf 3522841)) (node (lf 17044376608787) (lf 1515577) (lf 1585318752055656528) (lf 3162443)) (node (lf 1302681) (lf 1548465) (lf 15772442795) (lf 3219847))) (node (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (lf 102815948431499) (lf 15906611405) (lf 136904768684216)) (node (node (lf 12013707411) (lf 126457662455886) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 16711885001) (lf 3211559)) (node (lf 102815008792731) (lf 12416524441) (lf 860261) (lf 3408225)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 1135037413527748780) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 14027399367) (lf 203417436708914)) (node (node (lf 25839664226311) (lf 16912769148) (lf 25839664226311) (lf 25839664226311)) (lf 11611234445) (lf 663631) (lf 3219847)) (node (node (lf 30238247673863) (lf 16912449637) (lf 30238247673863) (lf 30238247673863)) (lf 4094107701) (lf 8389369941) (lf 3359031)) (node (lf 1286173) (lf 103366643761306) (lf 15503777959) (lf 3506539))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 3825606697) (lf 99740291233316286277107722) (lf 112434676557187076642734132)) (node (node (lf 113809185431687) (lf 119858981978166) (lf 113809185431687) (lf 113809185431687)) (lf 11879702699) (lf 1744981) (lf 3244303)) (node (lf 12282159239) (lf 1396146674501828646) (lf 1135028616763637916) (lf 3350935)) (node (lf 10551960965571011592206) (lf 103916399599773) (lf 1049465172316979368) (lf 3539315))) (node (node (node (lf 1006739467) (lf 102265185058846) (lf 1006739467) (lf 1006739467)) (lf 32438747504683) (lf 6241787981) (lf 1693419988130267224)) (node (node (lf 11879456911) (lf 136351925076026) (lf 11879456911) (lf 11879456911)) (lf 97318524493969) (lf 14564253847) (lf 3522845)) (node (lf 32437539397651) (lf 66524279136297) (lf 193520221225040) (lf 3359055)) (node (lf 1286289) (lf 614467) (lf 8389501035) (lf 3473789))) (node (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (lf 129205167055019) (lf 44535523139655) (lf 68727329235005)) (node (node (lf 1237139) (lf 138552290541646) (lf 1237139) (lf 1237139)) (lf 102816619602099) (lf 1794139) (lf 3162411)) (node (lf 102814874558603) (lf 1531963) (lf 1908965) (lf 3514795)) (node (lf 1417385) (lf 15503794375) (lf 1892559) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 15638077641) (lf 16309313715)) (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 12684992653) (lf 663625) (lf 3293443)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 12416622771) (lf 8389369885) (lf 3506487)) (node (lf 51131384569877) (lf 68723570860085) (lf 7047274569) (lf 3375473))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 89464347826477860678582280) (lf 120410282221707) (lf 139104664576181)) (node (node (lf 113810124955787) (lf 128655075131446) (lf 113810124955787) (lf 113810124955787)) (lf 11745419407) (lf 6241820693) (lf 3490067)) (node (lf 48932092846103) (lf 101717107957927) (lf 778271) (lf 3227973)) (node (lf 10671579287) (lf 16980091061) (lf 59930565173291) (lf 3252619))) (node (node (node (lf 2885804043) (lf 10604027934) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 7315496973) (lf 13872496542763149099064)) (node (node (lf 1543675923) (lf 1876035) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 8120901717) (lf 3473695)) (node (lf 50031738724379) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3211609)) (node (lf 352291) (lf 1745097) (lf 8389501005) (lf 3383707))) (node (node (node (lf 95117487743115) (lf 14631067738) (lf 95117487743115) (lf 95117487743115)) (lf 8633859947400709554314) (lf 12322848423588720623630) (lf 1711436585662906428)) (node (node (lf 1220629) (lf 128657491050586) (lf 1220629) (lf 1220629)) (lf 133603213615283) (lf 12765570287955624935450) (lf 3326251)) (node (lf 120407194820755) (lf 32439015923739) (lf 57731273482311) (lf 3342691)) (node (lf 1876141) (lf 15503777927) (lf 7315726417) (lf 119856431841296)))) (node (node (node (node (lf 2617368583) (lf 128653061865496) (lf 2617368583) (lf 2617368583)) (lf 6715398561535624495238) (lf 15638012041) (lf 66528306159701)) (node (node (lf 43432789794823) (lf 126455514972206) (lf 43432789794823) (lf 43432789794823)) (lf 1433647) (lf 114912858284177) (lf 3449251)) (node (node (lf 10268893319) (lf 138554169589866) (lf 10268893319) (lf 10268893319)) (lf 12685090997) (lf 139103053766861) (lf 3440955)) (node (lf 10537361549) (lf 68723570810909) (lf 8121032777) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 128653330300956) (lf 22541666230281) (lf 22541666230281)) (lf 15637749927) (lf 129207314768011) (lf 9298276040563618513076)) (node (node (lf 113811198828687) (lf 12482797626) (lf 113811198828687) (lf 113811198828687)) (lf 3288719405) (lf 2007253) (lf 3211543)) (node (lf 14564139161) (lf 101167352135846) (lf 6376104025) (lf 3162439)) (node (lf 87421510402190) (lf 139100905971869) (lf 1630362445917274154) (lf 3449251))) (node (node (node (lf 5033517067) (lf 133051511095326) (lf 5033517067) (lf 5033517067)) (lf 90068884478223274941366282) (lf 13758980237) (lf 136905574121688)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 63225878454323) (lf 8120901657) (lf 3227941)) (node (lf 50029859659787) (lf 16711622839) (lf 1089997568963535010) (lf 3244381)) (node (lf 1400995) (lf 1876181) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 918820095555379338) (lf 15436374118) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094009387) (lf 13893198023) (lf 139104597409980)) (node (node (lf 10182981059645553156114) (lf 15435874405) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213598867) (lf 14698504347) (lf 3457327)) (node (lf 120409073868947) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3457383)) (node (lf 30239724216359) (lf 5973286983) (lf 202317388120144) (lf 133050571571216))))) (node (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 7047159881) (lf 64329148555315)) (node (node (lf 17043571204107) (lf 16643981347) (lf 17043571204107) (lf 17043571204107)) (lf 7315234829) (lf 5436465229) (lf 3162371)) (node (node (lf 30238247673875) (lf 16242221170) (lf 30238247673875) (lf 30238247673875)) (lf 3825639475) (lf 8389369947) (lf 3277107)) (node (lf 8043618172539944263818) (lf 846779546229620890) (lf 15638257831) (lf 3391851))) (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 58829174300683) (lf 68727597867061)) (node (node (lf 113809185431691) (lf 102266795671606) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899384334) (lf 1794195) (lf 3178761)) (node (lf 100615985488007) (lf 1499191) (lf 1135028616763703500) (lf 3244349)) (node (lf 1302559) (lf 12685107357) (lf 128108608430249) (lf 3424627))) (node (node (node (lf 900812294652502150) (lf 10940039198) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 5436448843) (lf 66528306077785)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 16443416725) (lf 3244315)) (node (lf 17044376608779) (lf 31339772813337) (lf 193520355475544) (lf 3195211)) (node (lf 1302673) (lf 1515697) (lf 15772246187) (lf 3375485))) (node (node (node (lf 13624270987) (lf 12214255651) (lf 13624270987) (lf 13624270987)) (lf 129205167038635) (lf 14832738445) (lf 2072701)) (node (node (lf 1220755) (lf 128656685744206) (lf 1220755) (lf 1220755)) (lf 92484965266054652776169490) (lf 14564270233) (lf 3309863)) (node (lf 120407194837147) (lf 16711622825) (lf 893029) (lf 3440993)) (node (lf 1384611) (lf 12027628456416746422278) (lf 1925351) (lf 9663963152)))) (node (node (node (node (lf 1335435) (lf 102264782405656) (lf 1335435) (lf 1335435)) (lf 100617059377319) (lf 15638012103) (lf 203417369460786)) (node (node (lf 43431850270727) (lf 100067235512366) (lf 43431850270727) (lf 43431850270727)) (lf 15906218155) (lf 5436465169) (lf 3227907)) (node (node (lf 30238650327059) (lf 16913309820) (lf 30238650327059) (lf 30238650327059)) (lf 7852204085) (lf 6241820701) (lf 3408183)) (node (lf 51129237069845) (lf 102816283967642) (lf 1044962122311188646) (lf 3178861))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 120410416455883) (lf 139104933028083)) (node (node (lf 113810124972175) (lf 12214640694) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 6241853525) (lf 3457297)) (node (lf 6715326495144419672198) (lf 1396146674501828630) (lf 1135028616360984732) (lf 3547567)) (node (lf 1288081172555055126) (lf 139100906021037) (lf 1117020815994978472) (lf 3178869))) (node (node (node (lf 1812045835) (lf 10603749406) (lf 1812045835) (lf 1812045835)) (lf 58827026571307) (lf 7315529805) (lf 1693419988130267192)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 11879702673) (lf 1630359) (lf 3359007)) (node (lf 50029725442067) (lf 66524279136281) (lf 1859683) (lf 3457359)) (node (lf 1253521) (lf 811075) (lf 7315742797) (lf 3506557))) (node (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167022219) (lf 44535523106831) (lf 68726792364093)) (node (node (lf 12013756563) (lf 14630559834) (lf 12013756563) (lf 12013756563)) (lf 100617462112403) (lf 51133398212635) (lf 3195179)) (node (lf 120407060603019) (lf 33539064487979) (lf 1941733) (lf 3539297)) (node (lf 1482921) (lf 13490512007) (lf 1892527) (lf 102264245534736)))) (node (node (node (node (lf 1006706695) (lf 10201374744) (lf 1006706695) (lf 1006706695)) (lf 100617059360903) (lf 14027399305) (lf 134156727894194)) (node (node (lf 25840603750411) (lf 119858445107246) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 5436416017) (lf 3326211)) (node (node (lf 10268893331) (lf 138553901154406) (lf 10268893331) (lf 10268893331)) (lf 12685058227) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 51131384569869) (lf 33539064438813) (lf 7047274537) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 10469810204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 129206375243915) (lf 139104933028053)) (node (node (lf 113811198697611) (lf 133053121708086) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 7852433429) (lf 3522835)) (node (lf 10330573028832560988180) (lf 101717107957911) (lf 6376087631) (lf 3260741)) (node (lf 10671579279) (lf 12684992669) (lf 58830516477995) (lf 3375481))) (node (node (node (lf 5033287691) (lf 15369224222) (lf 5033287691) (lf 5033287691)) (lf 58827026554891) (lf 14027432139) (lf 136905641238745)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 5973385241) (lf 3490079)) (node (lf 32437673615379) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 417827) (lf 1876169) (lf 8389500973) (lf 3408255))) (node (node (node (lf 112709673787531) (lf 1876003) (lf 112709673787531) (lf 112709673787531)) (lf 8633913990596238000266) (lf 12322848423588720590862) (lf 1711436585126035516)) (node (node (lf 15944596496403) (lf 133055537627226) (lf 15944596496403) (lf 15944596496403)) (lf 102816619585683) (lf 1558297154224209946) (lf 3359023)) (node (lf 102815008776331) (lf 1414163272303001642) (lf 57731273482279) (lf 3359079)) (node (lf 1876149) (lf 1035941177416278150) (lf 7315726385) (lf 9664503824)))) (node (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 8486322024707362447522) (lf 8560262142083443769480) (lf 66528306159669)) (node (node (lf 43433863667727) (lf 128654538260526) (lf 43433863667727) (lf 43433863667727)) (lf 26941189349391) (lf 114912656949392) (lf 3482023)) (node (node (lf 12282175639) (lf 136355683172466) (lf 12282175639) (lf 12282175639)) (lf 16443187381) (lf 121510733389981) (lf 3473723)) (node (lf 12684861595) (lf 11658617006051033448476) (lf 8121032745) (lf 3506545))) (node (node (node (lf 9740205143287027277830) (lf 133051376877596) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12416589993) (lf 981897982156300426) (lf 9150688575524852891828)) (node (node (lf 6420178585566483398790) (lf 113262180548666) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288719401) (lf 1745045) (lf 3375385)) (node (lf 119309428007049) (lf 101167352135830) (lf 6376071249) (lf 3211591)) (node (lf 10671595673) (lf 139100905906333) (lf 1630361895557480490) (lf 3473785))) (node (node (node (lf 10403029131) (lf 136350046027806) (lf 10403029131) (lf 10403029131)) (lf 90068884532266470469812234) (lf 14832771277) (lf 136905574121656)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 32439284424723) (lf 12691900403601361141784) (lf 3260709)) (node (lf 50031738740763) (lf 136901614297257) (lf 1089999767986790562) (lf 3342685)) (node (lf 1466531) (lf 125358554317000) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 918828891648401546) (lf 15704342563) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 13893165199) (lf 139104597278908)) (node (node (lf 954862087250813074) (lf 15436914790) (lf 954862087250813074) (lf 954862087250813074)) (lf 6863008549520194945170) (lf 120960977551514) (lf 3506479)) (node (lf 120409073868939) (lf 103916399648939) (lf 1612345848116297766) (lf 3211625)) (node (lf 56628003282983) (lf 7047028807) (lf 202317388120112) (lf 136349106503696))))) (node (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 5973286921) (lf 203417436708962)) (node (node (lf 25839664226315) (lf 16644333688) (lf 25839664226315) (lf 25839664226315)) (lf 11879686315) (lf 5436465225) (lf 3187075)) (node (node (lf 17044108140551) (lf 16643981413) (lf 17044108140551) (lf 17044108140551)) (lf 4094074931) (lf 6241869853) (lf 3309875)) (node (lf 8043618171440365453450) (lf 103366643826858) (lf 128108608413863) (lf 3441003))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 99739700883462732043010058) (lf 112434528969722038816768052)) (node (node (lf 87420906365063) (lf 12214362166) (lf 87420906365063) (lf 87420906365063)) (lf 1360112928808026126) (lf 1990803) (lf 3211529)) (node (lf 10671546503) (lf 31339772796951) (lf 995415378645057692) (lf 3309885)) (node (lf 17044242358287) (lf 16980091067) (lf 136904835670185) (lf 3473779))) (node (node (node (lf 900812294652559497) (lf 95668115193886) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749897) (lf 6241755211) (lf 66528305946681)) (node (node (lf 10035389090457605750796) (lf 128655343566906) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11879702701) (lf 1777863) (lf 3391773)) (node (lf 32437673631771) (lf 66524279136309) (lf 193520355475536) (lf 3244363)) (node (lf 10537345169) (lf 12617973936) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (lf 129204227498123) (lf 8707854109071898132620) (lf 68727329366109)) (node (node (lf 10403111059) (lf 133054732320846) (lf 10403111059) (lf 10403111059)) (lf 92487031301390908245950482) (lf 16711884953) (lf 3326247)) (node (lf 102814874558611) (lf 16711622809) (lf 958565) (lf 3473761)) (node (lf 1417379) (lf 12027736542807803314182) (lf 1925327) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 13490512009) (lf 134706483716275)) (node (node (lf 25840603766799) (lf 102266258800686) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 5436465169) (lf 3260675)) (node (node (lf 30238650327047) (lf 128658296356966) (lf 30238650327047) (lf 30238650327047)) (lf 7852236853) (lf 8389369933) (lf 3424567)) (node (lf 51129237069837) (lf 1548349) (lf 1908841) (lf 3244397))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 113813212455051) (lf 136905641320661)) (node (node (lf 113811198713999) (lf 15369420854) (lf 113811198713999) (lf 113811198713999)) (lf 11745452199) (lf 7852466261) (lf 3490065)) (node (lf 1253401) (lf 1396146674501730326) (lf 778331) (lf 3178821)) (node (lf 1288081172555055118) (lf 139100906021021) (lf 1925227) (lf 3277173))) (node (node (node (lf 2885787659) (lf 113260301500446) (lf 2885787659) (lf 2885787659)) (lf 58827831877675) (lf 5436448781) (lf 1693419988130136120)) (node (node (lf 14027202705) (lf 13825065027) (lf 14027202705) (lf 14027202705)) (lf 11879686289) (lf 14497136790) (lf 3408159)) (node (lf 32437539397643) (lf 66524279021593) (lf 63229100089443) (lf 3490127)) (node (lf 86871888822416) (lf 11953940565911115726914) (lf 7315742765) (lf 3539325))) (node (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (lf 6862972516324592599178) (lf 43435743043599) (lf 1711436585663037532)) (node (node (lf 1269907) (lf 15369715802) (lf 1269907) (lf 1269907)) (lf 133602945179827) (lf 1558297154291458122) (lf 3244331)) (node (lf 120409073885339) (lf 33539064487963) (lf 2007269) (lf 3162467)) (node (lf 1876137) (lf 15503843527) (lf 1695919) (lf 9664225296)))) (node (node (node (node (lf 2617319431) (lf 15369175064) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 15638143177) (lf 2007157)) (node (node (lf 43432789794827) (lf 11677769774) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 663569) (lf 3350935)) (node (node (lf 10671562903) (lf 133056611369066) (lf 10671562903) (lf 10671562903)) (lf 12148170901) (lf 139103053766869) (lf 3359035)) (node (lf 10478164998020038606868) (lf 68723570860077) (lf 66527500755017) (lf 3441009))) (node (node (node (lf 1122313) (lf 15369207836) (lf 1122313) (lf 1122313)) (lf 12416524455) (lf 129207314800843) (lf 139104933028021)) (node (node (lf 96217938911367) (lf 136351656640566) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 1777877) (lf 3178773)) (node (lf 10330573028832560988168) (lf 101717107859607) (lf 6376087583) (lf 3293509)) (node (lf 10671546511) (lf 16980091053) (lf 1630362445917470794) (lf 3408249))) (node (node (node (lf 2885902347) (lf 126454441230366) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 14832738507) (lf 136905641107641)) (node (node (lf 3422724115) (lf 15704342595) (lf 3422724115) (lf 3422724115)) (lf 32439284441139) (lf 8120901705) (lf 3522847)) (node (lf 50029859659795) (lf 12416639145) (lf 133606435250403) (lf 3391835)) (node (lf 811043) (lf 1745101) (lf 110016824868412175078228012) (lf 3441023))) (node (node (node (lf 95118293049483) (lf 1876131) (lf 95118293049483) (lf 95118293049483)) (lf 1417261) (lf 12322848423038629232654) (lf 139104664395965)) (node (node (lf 46731190509587) (lf 136354072559706) (lf 46731190509587) (lf 46731190509587)) (lf 133603213631667) (lf 14832853195) (lf 3408175)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 57731273252903) (lf 3408231)) (node (lf 1026919682631073954) (lf 1646665) (lf 7315529777) (lf 126453501706256)))) (node (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 1663051) (lf 68727329415253)) (node (node (lf 81605370723237347941498886) (lf 133052584837166) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 25841409253391) (lf 1794261) (lf 3514795)) (node (node (lf 100615985488019) (lf 138554706460786) (lf 100615985488019) (lf 100615985488019)) (lf 16443220149) (lf 139103053766813) (lf 3506491)) (node (lf 14832345243) (lf 11658900734476825231388) (lf 108807751456828358694338600) (lf 3539313))) (node (node (node (lf 9740205152083657170950) (lf 136349911810076) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879653513) (lf 1053955576194228362) (lf 9298262528114529304756)) (node (node (lf 7600842263877932630150) (lf 119859250413626) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288719377) (lf 14832836821) (lf 3424537)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 6241853521) (lf 3293511)) (node (lf 10671595665) (lf 9298010295745849426076) (lf 15906726115) (lf 3506553))) (node (node (node (lf 13624254603) (lf 138549069316126) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 15906513101) (lf 136905573990584)) (node (node (lf 10109040946669330530323) (lf 13825253454) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 63225878470707) (lf 16711885013) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 12416622745) (lf 1876069) (lf 3318163)) (node (lf 1859747) (lf 1630279) (lf 1135037413930598604) (lf 83572547584016))) (node (node (node (lf 918828892453707914) (lf 15704809578) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094042157) (lf 936862535504150670) (lf 139104060407996)) (node (node (lf 954862087519248530) (lf 15704342629) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929043885775664726162) (lf 1810525) (lf 3522863)) (node (lf 6862900449933387776138) (lf 103916399648923) (lf 1612345848116068390) (lf 3309929)) (node (lf 30239724199943) (lf 5973352521) (lf 202317387923504) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175a491c5650bad 0x24962fd86010502 0x122c493c53108e1 0x24962b289249253) (w 0x24ae1e483cd0af5 0x24b60e881d70af9 0xa8a497c41107b9 0x1f4c3ba4931811e)) (q (w 0x1b363e986cc9267 0x206249ac7bb0df1 0x24e62c8893789b6 0x244a49dc0630179) (w 0x1eec3dc4937926e 0x1ee43dd8796927b 0x250620884e8927f 0x1bd2272c4e507b9))) (q (q (w 0x1eec3b246f58fa6 0x250e2a487b98f72 0x23124a2c5910c95 0x1d824a3c8f102ba) (w 0x252e0d889498d9a 0x253635187d10d05 0x1f424a7c7d30f69 0x1a0c3b089518fa6)) (q (w 0x1ed24aac54912a7 0x25142bd89579266 0x1f4c38b49598b22 0x257624b87f692b7) (w 0x1b7a4afc4970fc5 0xf3c0f187370ebe 0x258e34e877a92c3 0x8dc19e49658b02)))) (q (q (q (w 0x25464a887b492cf 0x253c38549698d06 0x25ae22a892e929f 0x1f444b6c7d30f25) (w 0x126424d83dc92df 0x1b5e35086d692e3 0x175c39987b30f1d 0x1dac35745d7879e)) (q (w 0x25ce10082a08d5f 0x1a0a4bac6f50f25 0x1b5434f87db8fb6 0x1bec3cd86d292ef) (w 0x25ee080833c92f3 0x133a4bec4970a91 0x5740d7497f8236 0x260e03084fc9303))) (q (q (w 0x2616297853310a1 0x212c4c3c2530545 0xbec0084989908e 0x1f0438142fb83ba) (w 0x1c0e0f182e70db2 0x19024c5c1290375 0xe4c338498d863a 0x16742fe498f8c4a)) (q (w 0x9c0224991857a 0x102c20884ce9327 0x10464b687748817 0x6ba3bac58b099d) (w 0x4240d8496d92f2 0x265e18982fc932b 0x2666144828d0cf5 0x7da4cdc4e70cc5))))) (q (q (q (q (w 0x1f243b1499d86be 0x1d4c26e499f8f8e 0x1dac3b444dd8d16 0x1d4e3cd874c8d17) (w 0x1dac3a749a18fb2 0x1c3a4d1c6fd0e9f 0x25242a349a58d36 0x5a40b68010934f)) (q (w 0x1d563e9875482d3 0x1f2438c49a98ec2 0x22fa4d6c6cf1357 0x420b4c86b02d2) (w 0x59c0b5887390e6 0x1f120b4c16902de 0x222c00849af8eaa 0x21ae43580109363))) (q (q (w 0x1b841e786970e71 0x1f5e3eb86829367 0xd8c4ce49b58d36 0x146c21684fc933b) (w 0x138627084e4936f 0x139643980b311b9 0xcba4dcc69d0df5 0x2c0c149bb8686)) (q (w 0x21dc0084183830a 0x21de29788ee830b 0x1c2a4dec52f11f1 0x1a7c38949bf8fa6) (w 0x19e24e0c6d5065e 0x1b424e1c56d0ade 0x1a843cf49c5934a 0x219c00849c78c02)))) (q (q (q (w 0x27263cd87d890cf 0xa9437dc6830df6 0x273635086fe9397 0x1f1a4e7c51b07b9) (w 0x1a7c36a49d18f92 0x1b56273865e8d3f 0x8ec0fb49d38c5a 0x228c16381f693ab)) (q (w 0x1c124ebc90d1116 0x1a4636e82e90d22 0x275e4eb82c91145 0xe1a4ecc72f079d) (w 0x19ea4edc1db03ba 0x26744eec56d0ade 0x222c0fb499d93b6 0x1a5c370488b921a))) (q (q (w 0x10e427e469783c6 0x276e316865e8dc3 0xe8c1e38287070d 0x15bc31889d493bf) (w 0x27560ec865f0cc6 0x27862b4856f0c29 0x21ca4f1c3a70711 0x1bd43b049e58a5e)) (q (w 0x7741a049e7854a 0x5c443949e983b2 0x6ea4f5c17902ea 0x27be0ba89ed8162) (w 0x152a4f8c9ab0e19 0x18b430a49f3933e 0x1d2e3e9874a93eb 0x1f243ab49f78ec2)))))) (q (q (q (q (q (w 0x27ee316865a93f3 0x11d44fec7530da5 0x24d649a870e93ff 0x13761e784dd0e61) (w 0x15fa0c1c18300d9 0x10443004a018b22 0x218e43180109407 0x424f4c9e90021)) (q (w 0x14cc42b486f90de 0x281e2a78858940b 0x282e2998a0990b6 0x2152506c31701fd) (w 0x14cc4224a0f8a66 0xa944bc81b09423 0x284e0ec821e92f3 0x231442b81471071))) (q (q (w 0x285e4bb81b0942b 0x28661d082eb070d 0x286e2b5856f0cb9 0x44e08982f50679) (w 0x193a3ccc69d0f31 0x1f4c3c14a1d8c32 0xde250fc7b50f07 0xda2510c39904a6)) (q (w 0x1e92511c1eb03e2 0x289e38d8a258f76 0x1eaa3d0c7d30f41 0x8dc10e4a298d42) (w 0x28b61f880349457 0x28be455820111e1 0xf72518c7a10f25 0x28d620e8a33893e)))) (q (q (q (w 0x28de3d187c90e19 0xe2251cc45d0a59 0x1eda51dc3130636 0x26fc3e247b793a2) (w 0xa9c49a832a937f 0x1a1251ec2df04a6 0xc36c8a3f8f82 0x93412a8a4183c6)) (q (w 0x290e30d864e84ab 0x2172522c4db0c9d 0x1f243d14a478c32 0x253e4a7832a9493) (w 0xcc2525c7a10f69 0x1dda526c609146e 0x2042527c7a30f92 0x291c42f4a518386))) (q (q (w 0x1a1c3428002948f 0x1a1e26d854a8d0b 0x1e52529c9ab0eed 0x18643054a5593a2) (w 0x1c744dc82a094af 0x296e3e486f694b3 0x12e42964a5d8e32 0x8760ec821c94bf)) (q (w 0x8745168415008d 0x29861df83c6882b 0x298e46582531141 0x22a2532c53111cd) (w 0x14c44744a678a62 0x29ae29888ea94d3 0x29b6297853111b9 0x200a537c201065d))))) (q (q (q (q (w 0xb7c1bd4a71869a 0x29d610082a694e7 0x19ca350c6a10e41 0x2912390c5130732) (w 0x15a42ad4a45869a 0x256c3e2455b83be 0x29e6289866e94ef 0x29ee1958a370c15)) (q (w 0x1ee62a587b90ca1 0x29f624b82bf0c01 0x213a53fc5910ca1 0x10dc540c5310a66) (w 0x185c33c4a83930a 0x8d411f8a2c950b 0x185c1c7867c847f 0x2a262998802950f))) (q (q (w 0x273a545c5331091 0x284400845178a2e 0x2846260863c939f 0x19f251ec2011479) (w 0x296c3d14a8d8632 0x181c2e48a848f47 0x2a3e299884694b7 0x2a4627f86170cf9)) (q (w 0x1e22549c53310b1 0x2a5e38e8a958f36 0x19fc33c831f0c79 0x16045298a729533) (w 0x2a7616f83769537 0x1e1254fc2530b75 0x14c443747858f92 0xde454b85b89543)))) (q (q (q (w 0xe3c38c8378952f 0x172433f4aa38d32 0x1e943dd8786954b 0xdd23d2c6070b7a) (w 0x25d41514aa78d42 0x2aa629888bc92eb 0x11a405c852f09c9 0x14bc45f44e594da)) (q (w 0x2ab629788f09557 0x19fa557c52f11e5 0x14c44714ab18986 0xd342988a509567) (w 0x16443dc4ab594d2 0x1f043a147b9892e 0xf3c213872f0e87 0x2ae630c88ea956f))) (q (q (w 0x2ee05c80bb10c5 0x17fa55dc3a70cf9 0x172c33a4abd856e 0x2b0616a833c957f) (w 0x17fa561c3e9099d 0x1eec3bc4ac58b96 0x259e4b38a128ef3 0x2b1e23f83e907b9)) (q (w 0x2b26016803308fd 0x153c38a8a290c19 0xcc2674a298662 0x1e8e3d1860c9597) (w 0x17f2566c1730375 0x2b3e150857d0b66 0xcbc49ac9350541 0x2b4e16a834095a3))))))) (q (q (q (q (q (q (w 0x18643278a4b0c15 0x29fc4ab857c9497 0x198c18e863e92af 0x15d42dc4ad58cb6) (w 0x1bdc3c485fd0542 0x1a8c34c869d0f26 0xde438b87190e3a 0x1a6612983990b96)) (q (w 0xcb238bc2d50719 0x296c2db471993e2 0x27c630b865a8f13 0x163c3314a5b8b1e) (w 0x1be43bd8ace95af 0x1a8c34d869d0f26 0xcbc385870f0e22 0x1a6e100834d0b22))) (q (q (w 0x196c32f82450b55 0x1804208857e8d3b 0x1c2e15f869a8d47 0x1bfa567ca950b75) (w 0x259c1a046ff938e 0x201e403801092cf 0x1c6653982df0e31 0xf3c0018a3f0e5d)) (q (w 0xb5c16e8a408e5f 0x804501857c938f 0x7940084a038b22 0x196c2b78ad483cb) (w 0x2b661298a96947f 0xe3256dc2f70681 0x87c19d4add85ee 0xe2a10fc1ed06a2)))) (q (q (q (w 0xe3c33f4adf8746 0x2b8e260867895c3 0x23c4479869b11ed 0xcc2572c8951026) (w 0x156249ac201126a 0x14c447245598ad2 0x2ba6298889295cf 0x14a629483d70a55)) (q (w 0x1e72295c6110cf1 0x10c427e479d8ed6 0x13844bf4aeb8a36 0x169c271865a92ff) (w 0x196c122865e8b4f 0x223404787ea95db 0x1a4634881e295df 0x2bc622e846501a1))) (q (q (w 0x2bce0d689490a89 0x193a57ac7c90d9d 0x18644a8c68312a2 0x2be64a9854495ef) (w 0x13bc57dc9f90fa9 0x14bc2828afd8d06 0xcb44e281b095ff 0xc64308863c9603)) (q (w 0x2c160bc83889607 0x16f4583c3730c19 0x2c2e2e585b69613 0x103e014840f0089) (w 0x5740d64b0d8486 0x1d5e57a8756961f 0x2bd60ae84f3161e 0x6bc588c9490a91))))) (q (q (q (q (w 0x2c560a381ac9627 0x164426d89430ca1 0xf7424f843c9287 0x13c44d48544962f) (w 0x1a5439587489633 0x1da258dc0030852 0x124c2fd47698f3a 0x12bc4d9479d8b26)) (q (w 0x26d438749b383c6 0x25dc0d6470f865a 0x2c764e2832c936b 0x17ea588cb110359) (w 0x9b456e4b1f8916 0x2c8e24385489643 0x1522592c4db0a89 0x1f543414b278916))) (q (q (w 0x2cae2898af89653 0x228c596c3af1051 0x2be2597c5050a0e 0x1f243ea4b318a0a) (w 0x1f5634187c78f8e 0x1ce41e74b338cde 0x2cd63e286708e73 0x15ec34189c90ef5)) (q (w 0x2cc0dd477b8b22 0x17ec208857a9393 0x1a0c3e38674966f 0x2ce635087dc8f8f) (w 0x19d259dc68306f6 0x2cf61cc837714ee 0x1c5259fc9490359 0xe641bb47158e5a)))) (q (q (q (w 0x2d0e4a481ae9683 0x284a5a2c9691289 0x2d1e19d833d0062 0x19425a4c7790af5) (w 0x25bc341496992d2 0x1cdc3af87b092df 0x15ea5a5c3cf0c52 0xd5c19d4b4d8b22)) (q (w 0x1cce39983ce969f 0x29562fd8a550cdd 0x15025a8c4350b8d 0x18b433c4b5392a6) (w 0x2d5e3b0854696ab 0x2d5a5acc15d06f5 0x1f4634187d10fa6 0xf3a3e9c23b0b55))) (q (q (w 0xd6419e47378e6e 0x175a5adc2f7023a 0x2cb44474b5d8502 0x1d62596c15d0292) (w 0x2ce434147598ed6 0x1dee3bd889a9673 0xdda5afcb451135 0x13fc3e84b399672)) (q (w 0x2d8e1c783c696c3 0x2bee3418afb09e1 0x15f25b2c3a50711 0x24450b4b6783f2) (w 0x2dae1ad888c96d3 0x6ba4d0c9a10d05 0xf7c23a4b6d8122 0x1e6c267874d16df)))))) (q (q (q (q (q (w 0x1a0c50b87d90202 0x2dc65af88a08e9b 0x264a5b9c35b0cbd 0x38c50649938472) (w 0x15660ef855881c7 0x86a180c1dd0601 0x15bc31e421b83b2 0x18fe2b7863e8c7b)) (q (w 0xbfa2aec1df0ab9 0x76c13742ff83ba 0x9c60ed827084df 0x9ca13ac1db04e9) (w 0x764110427383b6 0x18ee2b7863a8443 0x263217ec1dd05f9 0x15bc320498d8ade))) (q (q (w 0x17862b685e08c83 0x16aa2d4c56b0b51 0x15ac2d645ab8ad6 0x178e2b685e28b5b) (w 0x265a2efc56d0bbd 0x13944c2499783ba 0x2ee05980ba89cb 0x2842506c1d91455)) (q (w 0x15bc5814a118ade 0x96e0e9825a9457 0xf9a314c5670c51 0xf2c21543e78792) (w 0x10a61e584288857 0x972213c3cb084d 0x158c2cf425d83a6 0x18ae2b3862a8b3f)))) (q (q (q (w 0xba2313c5670c4d 0x75417342e983aa 0xb960ea82e485cf 0x962103c1d1040d) (w 0x744105425983a6 0x8260e882088417 0x154a1f2c3c907c9 0x75c2a8455383ae)) (q (w 0x15560eb85548aa3 0x2c3a4cac5331329 0x2ad45404b038a6e 0x1c0e0ea8702956b) (w 0x2c6a10fc1e9043d 0x74c12a4b0f8796 0x2c6e2978b3084ab 0x2c62588c5331621))) (q (q (w 0x1a4c0014b198a5e 0x1a5634a80028d27 0xa344c6890005 0x1a3c001468d8d1a) (w 0x1a3e35980de8007 0x78a06fc6b501bd 0x1b6c0f146b38db2 0x1b6636e81e28d6b)) (q (w 0x8ca0f1c6df03c5 0x1c2418842338dd2 0x1b6e39883ce8623 0x1a0a1e7c735079d) (w 0x1f6434146dd8fba 0x1b1e3e486c68d07 0x1afa188c7c90621 0x1eec11946bf8f76))))) (q (q (q (q (w 0x1ab63cd86ac8467 0x1b22360c76b0d81 0x1dac34746c98ed6 0x1ac639686b08d1f) (w 0x1b2a361c72d0d85 0x1cb406f46cb8e5a 0x1b7e3e0876e81bf 0x1baa374c7c10e75)) (q (w 0x1f0c37646eb8f82 0x1c263e187448ddb 0x1b6a344c7c30d11 0x1ecc34646db8f86) (w 0x1ad63d986b48d1b 0xa396c7b30e65 0x1e4436c40038f22 0xf3e3c883ce8db3))) (q (q (w 0x1a4a398c75f0e7d 0x1d7c39b46938ebe 0x1b9e39586e68e67 0x1ca2379c72b0de5) (w 0x1cac34a47298e56 0x7660ec80108d2b 0x420f4c1e90021 0x76c00841df83be)) (q (w 0x7760ee801083b7 0x420f3c1e70021 0x21ec008472b908a 0x1cde44180108e6b) (w 0x4239dc8270021 0x21fc008473f910e 0x463f380108e8b 0x7da004c00903ed)))) (q (q (q (w 0x3c0fb400d801a 0x7de1e68552801f 0x15522a8c3cd0aa1 0x15840fb4553879a) (w 0x15462b0855083ef 0x15722a9c5610aa5 0x12ec51545558ad2 0x1d7e22f85e08abb)) (q (w 0x2bd23b5c3a71339 0xfcc0ee476f8a6e 0x54c5a0479181e2 0x3400481dc8f37) (w 0x1eee4fc8b288f67 0x25823e0c42315f9 0x16644b047c387fe 0x19c13945978b2e))) (q (q (w 0x1c07589668b33 0xe2403381808f93 0xe2414482728fb3 0x2c07787dd871a) (w 0x209e1ef847e8fcf 0x1c1a422c96f0bfd 0x1c54196487b8d26 0x220e25d861490ff)) (q (w 0x1a0a443c1af108d 0x2274585899d952a 0x2bd614a85e09457 0x26842394afd8cfa) (w 0x2cc603182729343 0x2d061c4838d0746 0x218a5bac5eb1125 0x2dde006800f0012)))))))) (q (q (q (q (q (q (q (w 0xe241c385dd0b31 0x172c3e34b798cfe 0x1eec27947c7913a 0x19d453b837896f7) (w 0xbe408f833c96fb 0x2e061d3867e96ff 0x21125b1c34316c5 0x5bc44748458b96)) (q (w 0x2e1611a833a9707 0x2e1e04683e308e9 0x211a55ec5c91579 0x4042674b89835a) (w 0x25ee16a897a9717 0x1dfa5c6c6170c0d 0x287c5854b8f8e66 0x287e30c854f128a))) (q (q (w 0x25825c8c01d1481 0x218a5c9c5d50ba6 0x17ea5cac17702e6 0x172c2fd4b9792de) (w 0x2e6e0a081ac9733 0x13f25cecafd0cf1 0x185c32f4b9f8282 0xd6c3314ba18686)) (q (w 0x52428484f09747 0x1f2607887c8974b 0xe2a5d3c31f0c79 0x2eae17f8ba98742) (w 0x2e9e33c8ba70cfd 0x19fa5d6c73d07cd 0x22645bb4baf8772 0x2ec61dc867c96ef)))) (q (q (q (w 0x2cbe27f8b2f0cfd 0x24a45d9c01d07cd 0x2ede2458bb588e6 0x2d4a5dcc5c9175d) (w 0x148c1ee4b538916 0x20a433f8bbb8a42 0x2ef644c8149165a 0x2b8a5dfc48b0fa1)) (q (w 0x13d2571cba7097e 0x1cf45d94bc19612 0x14fc36d847308e2 0x8ac3264bb389ae) (w 0x19ba5e1c59d0c02 0x7244044bc58b96 0x152428384db1052 0x8940f14bc78a8e))) (q (q (w 0x1f6c3458bc69793 0x12a25e3c8a10916 0x133a5e5c4cf01d6 0xc343144bcd822e) (w 0x12841ee4bcf8ca2 0x2f3e5e7864a97a3 0x11c25e9c6330c29 0x1a525eac44b088e)) (q (w 0x11d423880550032 0x17fc13f867097af 0x2f6e1dd8b7697b3 0x1d6e396875b0a29) (w 0x13f4252816d10c5 0x11c402a842a97bb 0x1a2c5934bdf88ea 0xfac4bf4be18fb6))))) (q (q (q (q (w 0x10c421d83dd10c6 0x12944314be39132 0x10c444c897f17cb 0x7244144be78876) (w 0x2fa626d88090a26 0x10ac5ef800107cd 0x1cb45d9873d0e8e 0x14fc26984d70db6)) (q (w 0xf7c4bf8bdc8003 0x110c2888bd51052 0x16bc2528be30002 0x202444888971132) (w 0x225444d849f09b6 0x45c5c4400189fe 0x16d459d4b898202 0x26d45eb82e30c1a))) (q (q (w 0x2e540be8847111e 0x133c1ef83f310c6 0x13f425281411712 0x225c39c8bb3083e) (w 0x134427f88611122 0x202429f84d309ae 0x289436e86d709b6 0x226c3ed874f0fae)) (q (w 0x78c16d82589713 0x14c13c860b0dda 0x19142ce873d0e62 0x17fc2398bb50b76) (w 0x2e2422884470bf6 0x218444b8001113a 0x1f5c512853f09ae 0x1f6c3a78b290f0a)))) (q (q (q (w 0x22845f086830f32 0x2d72000cbc7112a 0x1bb62fd860108a2 0x225c2d787318b22) (w 0x133a5aec8a11122 0x2ece2bd8b8987be 0x2f5e22884470b6d 0x17ec30085cf1791)) (q (w 0x181c30e86450afa 0x22742a78bd70e66 0x1e143cc800116ba 0x2ca43418779144a) (w 0x224444b8be90fae 0x14fc26984d710c2 0x128c44f88a117c2 0x1e02000cbc7112a))) (q (q (w 0xa2413747818d2e 0x2f1e30c8bc496bb 0x13f2000c001177d 0x2f8e0be8bc98876) (w 0x11ca5f4c0e3027d 0xeb41394beb883e 0xe9c1c54bed871a 0x19f4308838897df)) (q (w 0x2fce1f984ce97e3 0xe325fac31505fd 0x14443974bf79756 0x6b25fcc1af012e) (w 0x5ac1c54bfb934e 0x3b419e4bfd84da 0x300607887e697ff 0x300e1c482870b31)))))) (q (q (q (q (q (w 0x30161d182650715 0x1214603c5d30bf5 0x302e20f84fc9813 0x11ca606c2f70675) (w 0x144c2a349fd93fa 0x147428c83dc981f 0x14760938bf28a33 0xfb4608c127099d)) (q (w 0x2c5e21d8b1710c6 0x59427e84a50862 0x152428984d11052 0x122c3ed868b0a8e) (w 0x228c42384691132 0x305627f8bbe9827 0x1d0c4ec4c139826 0x129458b4c1797be))) (q (q (w 0x2c5e44c84fd15d6 0x185c34682e30c15 0x2f7c34e80550e8e 0xf7c1f6892908ea) (w 0x49c288888f099e 0x594009882902f2 0x15242688b17172a 0x1d4c345848b0a8e)) (q (w 0x1f5c34187db144a 0x218444888990bca 0x2254423889f08d2 0x304c60a80010b5e) (w 0x2e3c2cf4b17912a 0x1014285850f171f 0x17fc2a38549045a 0x1f6c3cc868b0bf6)))) (q (q (q (w 0xd6c1e34c138d06 0x306e0e287e89833 0x307e2a38c1d891a 0xe642a3899f0ce9) (w 0x704414499f8a26 0x30742a385131843 0x228c42387db0d16 0x13f420f87889847)) (q (w 0x27643748bb68f13 0xfec0e088290a22 0x225c27e841f1252 0x225425685711122) (w 0xcfc1898300976f 0x49410c8c258682 0x8b42028960984f 0x19fc2e485fb0bfe))) (q (q (w 0xddc1c783950722 0x1444613888d05be 0x5cc0b2888f1052 0x2edc0a08179172a) (w 0x1a2c2a38549095a 0x1f6c4d587530f32 0x224444b8b290d06 0x2ede44a889f10c2)) (q (w 0xd02613c4d10a91 0xb7c44681251596 0x2a1c3044acb85aa 0x13444478acb06ee) (w 0x15240a08179172a 0x26ac3c2868b0f12 0x1f5c59487db144a 0x30745db889b0a9e))))) (q (q (q (q (w 0x308c44a889d113e 0x307a565cb17108e 0x13fc42387db0d16 0xfac27184ce962f) (w 0x3076268865e976f 0x2b2a60fc48b0a8d 0x20c5b74acb962e 0xf7258bc1bb099e)) (q (w 0x1a1226fc4e309be 0x22344ec860b05c2 0x151c09584d50cce 0x202425288630a92) (w 0xf8404b8be7099e 0x2fca611c3df07c6 0x308c2384c298256 0x225c20f843b08e6))) (q (q (w 0x2e0a611c8611122 0x144c336882906f2 0x171c12485470282 0x30242e48c2309fa) (w 0x226456a858f0bf6 0x26ac3eb8a251146 0x1a0c3cc87531652 0x122c44f87db0d16)) (q (w 0x122c6138001093e 0x1a2c2ad88951596 0x19b62f2889b0fb6 0x24ba5c1c4c315a9) (w 0xde2497c4bf08ba 0x18fc32f4c09828e 0x19b660a866c9847 0x196a613c4d117c1)))) (q (q (q (w 0x163c2b98c2b971a 0x15242a384d50dda 0xf7c1f08be71012 0x224444b841f08e2) (w 0x1e72376c48b0b5e 0x1cb43c68405124a 0x2f545ef87470e86 0x40425684cf07be)) (q (w 0x122c2a481ad0a8e 0x225c37684fd0282 0x289433285af1122 0x1a0c3cc87530fae) (w 0x22543ed868b0d3e 0xd9c33146ed8002 0x226c61386ec924b 0x19b4565889f0bca))) (q (q (w 0x225c609466d982a 0x1bb62b886431122 0x4c606481310361 0x2e3a3bfc77f0b3d) (w 0x161c19f4b8f845a 0x161e08e8663099e 0x4451848b0dd9 0x2f742198be48ddb)) (q (w 0x228c2e586ec97bb 0xb6c30446ed913a 0x1bcc34b82590c42 0x19ba379c861112e) (w 0x1bcc39c850b0c3e 0x17ec2ff82790b2a 0x1094210879d0b72 0x225c515848b0b96))))))) (q (q (q (q (q (q (w 0x1f143c9854f1122 0x1e143eb8a25129a 0x1bb444d889d1652 0x19b4376c89f1146) (w 0x181c52d857a8de7 0x26d408084cf07be 0x1de400087890282 0x2ca43c287d7144a)) (q (w 0x223a5f2c89b0a9e 0xef41d688291812 0xe3c3038b770b66 0x19e433f86170c6e) (w 0x163c2d185fb0b92 0x8dc19b821a97cf 0xcde267858d0062 0xb840a0840517f1))) (q (q (w 0x223427e85fb1052 0xd0420f85b117ba 0x162c266892907ba 0xcdc1ef83f307d6) (w 0x185c303860b05aa 0x26c5f386630cb6 0x151c256849f0e9a 0x224444b88990a92)) (q (w 0x25343c9876110c2 0x28943ed874f0d3e 0x122c59489ab0fae 0x19b444e85550de6) (w 0x444f88951596 0x2274565889f17ca 0x19b644a86f30cda 0x1bce31b83550cb9)))) (q (q (q (w 0x2be2336cc270cd9 0xcdc331474d89a2 0x19b25eec3eb1597 0xeb433f466d982a) (w 0xea433e4be58bb6 0xe042e34be78c6e 0x10c457585d90cfe 0xe2c07682fe97f3)) (q (w 0x17942ad4c09870e 0x2b5260acbf91827 0x962616c3d30826 0x181a617c6b30dd6) (w 0x2efa618c7d7144a 0x228c3368c338a0a 0x19bc52d85fa986b 0x1d8c4e887670f32))) (q (q (w 0x30de1aa865e94b7 0x26d261cc31f0c7d 0xef433f4c3b8282 0x2bb45ed4c3d8bb6) (w 0xd943314bdb8cfa 0x17242fd858f187f 0x18dc5bb848b175e 0x141c4148c3d17b6)) (q (w 0x1e4c61a800109fe 0x2d5a5edc66d129a 0x2d5e4a68bdb0916 0x2f6e2d581ed0c7d) (w 0x2dda376cb570dd9 0x2f2a1ddc3bb077a 0x20a41dd86810c6a 0xf7c27584ff0a0e))))) (q (q (q (q (w 0x17ec2e484ef0777 0x42d1848b1252 0x1e4c2c786ed0846 0x1f6c3ac874f129a) (w 0xef63368b57113a 0x17245978bc1111d 0x226c2a787c10b6e 0x1d645128785077a)) (q (w 0x227c3ed87d71652 0x19b45ab889d0846 0xff45c743bd8dda 0x122c49485ff0bf6) (w 0x190c44888970b92 0x8dc2c64b8f8ae2 0x2e3c49483df0776 0xeee28085030cc6))) (q (q (w 0x185c30482df16d5 0x2cbc447865b0cc6 0x226c2a785b70b92 0x1d3c51287850776) (w 0x1f6c3eb8b290f26 0x108c2aa889f129a 0x1bb43368b57113a 0x22721ddc3bd0002)) (q (w 0xeec3368b570f82 0xef62c78a3e8777 0x30da1ddcc270775 0xa5433e466d8c62) (w 0x2cbe2e4867a8ddb 0x2d5e18d83b716ed 0x1e2a5b5c1090359 0x11741ee478b8d16)))) (q (q (q (w 0x2e3e17b838896ef 0x2be25e0c48b1731 0x30cc4514c3589fe 0x30cc25188949867) (w 0x2d5c5974c338776 0x149a597c7930bf6 0x18b45aa867b075e 0x122c4a68b2e96af)) (q (w 0x196c2c7865f15da 0x30cc1dd8c270c5a 0x25bc30040018002 0x309e1d183c68777) (w 0x13c2619c2f7168d 0x6fc4144c37834e 0x30f60ae8153108e 0x2ada620c2410b55))) (q (q (w 0x2ec4434c4380b6 0x153c2bd48878106 0x18e432f4c4587be 0xf4c31a869c8c73) (w 0x2ac0528862988f 0x27643a184289893 0x1834184862a8853 0x176c33d4c4b8c0e)) (q (w 0x2dd60008b74989b 0x181c36d84af15f1 0x15f401183e50e7a 0x444888970af6) (w 0x313e3eb8a250ef2 0x313c615c58f1855 0x28942a384910926 0x153c4a687d70ec2)))))) (q (q (q (q (q (w 0x444985e7113a 0x1d345ba889b113e 0x313e3b485fe8e9b 0x1822628c51909f9) (w 0x224a629c62105b2 0x2f2a62ac0010bce 0x19ca62bc3d307d2 0x124436d4c598c32)) (q (w 0x8c2a383e50e7a 0x181c322857b0afa 0x225c57c84d709a6 0x1d842a780011122) (w 0x1f5c5128779129a 0x316e44f88a11136 0x173c2fe82790b71 0x15f4399822703c6))) (q (q (w 0x124430d861d0ca2 0x225c5af85910926 0x1e4c2a788611122 0x1f5c3bc894d0f6a) (w 0x2d7e44d8b290f0a 0x1cf262dcc5b1139 0x2dd462d4c5d8db6 0x149a3a6c74d18aa)) (q (w 0xc143814c5b87a6 0x1ccc3d886268e07 0x13dc57e8b5498bf 0x317a57ec62d085a) (w 0x19d4337830f095e 0x165413f86d898bf 0x189c2fd85ff0f5e 0x317c257830f0922)))) (q (q (q (w 0x1e4c3e2879d0cde 0x22742e5894d0f8e 0x228c5ba889b18aa 0x180c4308891112e) (w 0x2252313caf90e9a 0x11fc20f8afd09de 0x1d6424b87e91892 0x224c4a687db165e)) (q (w 0x1854078862d0002 0x1a742ac840d0826 0x2bb42c78c5516ea 0x189c316865f0cb6) (w 0x13443a688991142 0x7343f4462795f2 0x25343c985fb092e 0x228c62a889d0b96))) (q (q (w 0x226c2c884db1012 0x189e3138af916ea 0x2cb45de846317e1 0x6ec61e8847111e) (w 0x11fc1f484cd07ba 0x13bc6248141083e 0x125c3f484a709e2 0x128444c87d10902)) (q (w 0x444987db0eb2 0x1d3431384a3112a 0x1b6618a82fc8c4f 0x1ec2172c70505c9) (w 0x1da42a447058e66 0x1e74621474d8bf6 0x28ac3c287990b72 0x225c2a78b290d06))))) (q (q (q (q (w 0x22742e580011122 0x1f1c2f5889a8f8f 0x142c000889318aa 0x227c31385050a1e) (w 0x141444a84a31146 0x12a23e3c6271146 0x2d7c6254861896e 0x292444d86650a9e)) (q (w 0x124c39987b11652 0x140c2808891112e 0x315444e48a38c4e 0x25343b085491146) (w 0x225444f8b750f8e 0x15ec61588a09147 0x29242a784d10ef6 0x226c3eb87791652))) (q (q (w 0x15f42c88c4a9457 0x1ba43d883e50046 0x28ac1fd89d90e66 0x1f1c3328891112e) (w 0x431385010a06 0x1de45948a490a9e 0x22742f5889b0fae 0x444988a318aa)) (q (w 0x192a374c895113e 0x5cc42348a38f6a 0x20c0a08887035e 0x221e3828c4a908f) (w 0x2d7c24986070962 0x1e14524854917ae 0x153c4a68b290ec2 0x224444b85e7113a)))) (q (q (q (w 0x224c3e386650c4e 0x227c5ba889b0002 0x1dec34e88a0912f 0x11fc30b83df07d2) (w 0x224c44c84fb0c0e 0x117c57a477b8002 0x181c30b867d0cf2 0x29243c488470ef6)) (q (w 0x1f6c594869f0f0a 0x13442f3889d0a9e 0x1ba45ba889b112e 0x13fc0008893113e) (w 0x2dc2374c7c70c4e 0x17ea3bdc6170c5a 0x16444a687931772 0x141c41487c709fe))) (q (q (w 0x211e313889b0a7e 0x20a43e384ff1761 0x2282313c6270a0e 0x1f1c316877b108e) (w 0xf5c2f0477b8dd2 0x17ac3bd86268f8f 0x644a80011126 0x600084a30dd1)) (q (w 0x25f4313c7690c01 0x13845e646e9892e 0x20a616a833a8ef7 0x196a423c6370cbd) (w 0x2c02449c679125e 0x1a841bc48978212 0x1eac16f887e9457 0xbfc1c48607111e))))))))) (q (q (q (q (q (q (q (q (w 0x102c08081210366 0x19ea43fc88d113e 0xadc1e34af58522 0x2c06260863e95fb) (w 0x313c4be4b2d8cba 0x54c2784b2f892e 0x2dc62c7860096bf 0x2dd601880eb03b1)) (q (w 0x141c45c83af1055 0x45c4054bb18a0a 0x2dbe5b784ce977b 0x19c0ed4bcd8e96) (w 0x30ae26d8b1a97e3 0x2ef645b84db1779 0x2e4a61ec3990ce9 0xe32621c59b0b3a))) (q (q (w 0x4840dd4c4984da 0x315621188aa989f 0x31860aa81590d29 0x318e0ab815b0d25) (w 0x22bc007800d10cd 0x319e0b7838a98cb 0x19f2632c00918c9 0x3bc27e4c69862a)) (q (w 0x31b64fb847298d7 0x3192382c705179d 0x8ec1104bcf915e 0xe2c076838698cb) (w 0x31be0a98a2081db 0x31c60a48537035d 0x215a639c5ef151d 0x17ac5404c758bd6)))) (q (q (q (w 0x31e65698a8a98ef 0x2a3c1298a7306f6 0x2a042f38a930bde 0x4f4121804698f7) (w 0x217427381ce827b 0x4f419f8a8b1406 0x28b463d884b02de 0x282c42d83f1099e)) (q (w 0x28144c284a30bce 0x50423c84810bd6 0x17bc54787e3057e 0x18fa09ec6a11502) (w 0xbfc32e8387074e 0x87450181ed10ba 0x17bc5478a8b141a 0x17ac50285e71416))) (q (q (w 0x1e6456242439502 0x183433f87a710be 0x2223cc2d506fe 0xe1c19e831b0746) (w 0x212c121821108f2 0x1f4c150824904a6 0x1c4e6813d03f2 0x282c549885b093e)) (q (w 0x28144c284a30bce 0x133c49784810bd6 0x1f8c15f8a0f07e2 0x4f654085ef151e) (w 0x2b143038a8510bd 0x4f4121c79f0f56 0x117c27e87e3057e 0x283c240892f0932))))) (q (q (q (q (w 0x2a3c42d83f1099e 0x179c5058a930bde 0x17ac50289850946 0x31a09ec3d11502) (w 0x119c03782430d62 0x80463c406f892e 0x27343d082a50c1a 0x1ba23cc79f0f26)) (q (w 0x17fc42f85c90a2e 0x125c15f8479158a 0x2b2404180ab0fc6 0x283c1e8813d08fe) (w 0x17bc547885b07e2 0x128c2f38a0b1526 0x2a042f58a05130a 0xafc23c8a7c80df))) (q (q (w 0x2b2404180ab0fc6 0x21744a0859108fe 0x282c03784df09c2 0x17bc2f38a05151e) (w 0xfc42678a0f0bd6 0x2a04251885b093e 0xe3c1bc406f930a 0x4f6121867f0d42)) (q (w 0x126c4c28a0f1465 0x2cda121ca810932 0x153c52389590a7a 0x2b6229ec85d0b22) (w 0x29dc55f49598732 0x2e3253bc3991442 0xe3c3c3867d144a 0x256454b85b910be)))) (q (q (q (w 0x212c41185c904a6 0x13e40be816d08ce 0x163c5a449598282 0x14f42dc8a3f0f0e) (w 0x26dc124885f0b96 0x282c03a895900da 0x179c1ee8a8f1526 0xf7c1f484c70bde)) (q (w 0x281450780a508fe 0x127c1218a810bd6 0x14f64c284a310b6 0x2a161f880ab08fd) (w 0x273a54bc4a51309 0x2a045428a970a7a 0x7e4152453d8486 0x48c09589ce952f))) (q (q (w 0x1e14524878895b3 0x107426f885c9693 0x2a2a63cc58f0b22 0x7e41008a2d15b2) (w 0x2d243bb8c790afa 0x17bc5028a8f1416 0x216c05580410bd6 0x13ec25184f7139e)) (q (w 0x90c50783e9094a 0x2a044c28439085a 0x28cc29e8a831526 0x261429e842d141e) (w 0x11ec54040419502 0x128c42d447b8a7a 0x217c42e84db143e 0x1e1c3bc857c943f)))))) (q (q (q (q (q (w 0x2a2c63c8b0b0402 0x2b640128a0b07ba 0x137c26784a3093e 0x2a242f78a8f143e) (w 0x283c25289cf12fe 0x10e4216841f0486 0x2a0c5498a81130a 0x11ec020885f0a7a)) (q (w 0x2afa020cc77140a 0x196a121c49713e6 0x2f6c34e447b9706 0x28c42fd453d95aa) (w 0x217452385910c0e 0x25fe30b86608f0f 0x27ce1ee84df1859 0x90e1cc85130485))) (q (q (w 0x5f40b6884b1046 0x1344264806f139e 0x10b422e84fd0a7a 0x2a0450789f307a2) (w 0x129442f80410fc6 0x27ce4c284a3093e 0x11e4502c9cd152d 0x132415f8ac50f3e)) (q (w 0x17bc041853d151e 0x283c1e8842d08fe 0x127c25185711502 0x93434b4479930a) (w 0x1d042f78a8f03fa 0x181c011862107ca 0x1e0c3d0857d0b72 0x2cdc2fd87931266)))) (q (q (q (w 0x214c4218a8108d2 0x172c02087e3092e 0xf7426f83f7077a 0x15c450789f308f2) (w 0x1f8c24b8787093e 0x2a4c42f85cb0082 0x2614251885b1416 0xfa4263853c877b)) (q (w 0x125c2e58787077a 0x128c24f885b1416 0x26145408a0f1526 0x217c2b880410fc6) (w 0x11e62f38a80877b 0xef654085e70779 0x26ca3c3c31905fd 0x17342e783090462))) (q (q (w 0x1834064854b14fa 0x1a2c3c985b90c0e 0x1bd43c28a490d5e 0x210c4c486f70dfa) (w 0xafc24b8853109a 0x1a3a118c84b04a6 0x1cb407b814b05c6 0x1ea421387470d1a)) (q (w 0x224c30b86070f4a 0x17fc2c885cd10ba 0x214c426884314fa 0x3de12982bf092e) (w 0x109c18486b50e8d 0x18340fe85cd0b9e 0xa842dc85bd0c0e 0x1e4c4e687830f42))))) (q (q (q (q (w 0x40420542e38f3e 0x11fc171841301ee 0x94c11880830116 0x214c42184691096) (w 0xbfa07bc3f7057e 0x19dc31b8389066a 0x137c32d8663099e 0x8c62c7859110ba)) (q (w 0x1e8412487170c19 0x8c453e879305c6 0xafc42d88531086 0x172417185fe8463) (w 0x212c07b825305c7 0x146c28f88230462 0x11a427f84f90a2e 0x1294429884309d6))) (q (q (w 0xafc24b84a310b6 0x8c62e485fe81ef 0x212c12982e30279 0x3dc27e814102fa) (w 0x210c27584690092 0x125c251885b10a6 0x28dc19740f7857e 0x198c30b83430c0e)) (q (w 0x10442be42e38cb6 0x2174171858f14fa 0x2a2454582010e16 0x46c09581010992) (w 0x2a3c07b89cf00de 0x1f8c5408a0f0bde 0x216c2528a930082 0x11e44c284a31416)))) (q (q (q (w 0xafc09e406f877a 0x5044ac848108be 0x5f4425825300ba 0x2a4c02087e309fa) (w 0x11e42518a0b10b6 0x145c25283f1139e 0x1bc1f483dd077a 0x283c4c2849f1502)) (q (w 0x2a02037ca8118e6 0xe9c42540f78bde 0x19fc30b87a504a6 0xafc2ff85c90cf2) (w 0x2a3c5a48795092e 0x107c27d84f701ee 0x128c42d8a0b00de 0x2a4c4c280410fc6))) (q (q (w 0x133a020c3bd08f2 0x10463a406f96ea 0x293c30440419502 0x4f6551867e81ef) (w 0xa921dec9cd0545 0x94c4ba44118dfe 0x14cc0204479958a 0x1a3e0908acc8083)) (q (w 0xfc437fc861099d 0x224e07481dc8f4b 0x256627e84b916ed 0x19c24bac35b09d1) (w 0x129455045d18ba2 0x29b402080b1016e 0x153c30649858bde 0xd0425183009367))))))) (q (q (q (q (q (q (w 0x26ca4e7c041024e 0x27ce539871b144a 0x2acc5738a6505be 0x5042f685e90946) (w 0x49c0dd8179117a 0x14c45368041016e 0x2d8c1bb4a0b8492 0x1eac38a86a10656)) (q (w 0xb7c0fc82ad0c1a 0x17fc27c8aa4941f 0x1fc43d384970f32 0xe6447581c51366) (w 0x20c40bc88bd071e 0x2dc09381bb02ca 0xadc298804114da 0x28c6512860c943f))) (q (q (w 0xad450f83770e36 0x29942a782df141e 0x282c2518ab315ce 0x5e445e85ed0bd2) (w 0x2dc09381bb0282 0x282e53685310082 0x71430084970fe1 0xd0c55a86630b1e)) (q (w 0x18343d58715065a 0x92415a82b70992 0x28c438d879706f6 0x21bc0bb81bb0202) (w 0x10450589850d1e 0x17a4573854f14da 0x283e29885ed1566 0x1a4c30082c103c5)))) (q (q (q (w 0x20c43f8814b092e 0x198c2c781c1038a 0x2ad41a48345040a 0x1c5419683310686) (w 0x237c264860d0f56 0x2044080886d119e 0x283c2988041022e 0x6ec51887970092)) (q (w 0x2614347886f02ee 0x153c53680411416 0x17b455985e915ce 0x9a45fb47978a62) (w 0x22f416f87968f57 0x1a3c43781770f56 0x29b42988041130a 0x1e5e5328a0b064a))) (q (q (w 0x1e5a1e1c3c30715 0x2a823cbca6d0946 0x29b4020817702e6 0x7041218830941f) (w 0xacc34742438a62 0x1e5c536804103b2 0x2ad450e42b39416 0x26fc55f4a1d94d2)) (q (w 0x20c416f83990662 0x14ec25181c114ca 0x7e453687f10486 0x2c40dd81010f2e) (w 0x282c50780410566 0x90e5738531117a 0x13fc29dc4db0f71 0x19745a48a69156a))))) (q (q (q (q (w 0x293419886170e1a 0x29942a7823705be 0x128c5598c650442 0x2b9c12188eb0bda) (w 0x7143f8832514da 0x40408b8811117a 0x7e415980b10376 0x1045058a0f0f2e)) (q (w 0x1eaa110c5e90a62 0xacc00582210946 0x29b41928a0b141e 0xcfc18989ce8443) (w 0x5e450782150682 0x29b44c2868f0376 0x1041108a670252 0x4ec4ba42218bde))) (q (q (w 0x49c09088728277 0xace52e83788487 0x1e5e1f884b7099d 0xb5416f834114cd) (w 0x1ee652e83748f57 0x80415249758546 0x26fe16f886a930b 0x19724e7c121100d)) (q (w 0x80439a4a0b8b56 0x94c2a78a9a943f 0x1cd412989f29467 0xb7c2f385eb0e8a) (w 0x128c39b89e910ce 0x5dc0b98b9510d6 0x28ca4f9c14102f2 0x144c59e4a338402)))) (q (q (q (w 0x2936180833c946f 0x309450981ed046e 0x28cc1ef86fe846f 0x23cc55682371156) (w 0x50430185e70bd6 0x5d429788bf112a 0x8840d989f313ca 0x4f44de4a338082)) (q (w 0xafc15086990dee 0xf7422f84990fe6 0x11fc250892f0816 0x1040d98141099e) (w 0x88444a825310ee 0x125c15f86a2827b 0x71447b87f30b22 0xb544de86150c5a))) (q (q (w 0x94c020837b1442 0x293e110852f112a 0xafc52ec1c50fe5 0x1c744dc82a11503) (w 0x80409e83df149e 0x23cc2ac8aad04a6 0x1040a085e70bd6 0x1a4110852f112a)) (q (w 0x14bc45f81611066 0x5d411081b313e6 0x29f43f94a838082 0x1c74544c799038a) (w 0x5041a082d506f6 0x15fa545c52f0366 0x2a2c0fc8a4f14a6 0x225412981410082)))))) (q (q (q (q (q (w 0x1a72527c2210a5e 0x164447b862d098e 0x21dc1ef83e9149e 0x1045408699137a) (w 0x14bc44a8aad0282 0x117c2954a4f8442 0x102c0fc83dd0682 0x133c23f813d125e)) (q (w 0x1a644de8a4f0942 0x23cc2ac8aad1502 0x2a0c45585e70bd6 0x20cc45f8a3311ea) (w 0x21dc0a0852f112a 0x27940ba806902c2 0x10411081b313e6 0x80c0fe8a40827b))) (q (q (w 0x80e2f388f282c3 0x3bc09e452b8a5e 0x2b143b4854a827b 0x1a6424b8a5c8d33) (w 0x20ca4f9c52f0a26 0x14bc54089f30382 0x19ec231852693e7 0x18541bf8a338cfa)) (q (w 0x251454487bc949f 0x185c31688f70b22 0x26f40e08187149e 0x23cc2ac8aad13e6) (w 0x12a444a85e70bd6 0x1e5c00380050442 0x4f41f884cf09a2 0x1ef629780410366)))) (q (q (q (w 0x94c2d986071191 0xde45138606937b 0x8042ba88a5116a 0x143462e45758542) (w 0x1a2c2c0854b07ca 0x229441687a90402 0x94c2d989bd1176 0x158c4dc89630aea)) (q (w 0x23242a786068aeb 0x1e9c4de837913e7 0x17fc2c985750e3a 0x22922bac2bf14fa) (w 0x27341bc82a10402 0x94c4f949bd8d42 0x1e7c3c987a1137a 0x182a2bac2bf0aea))) (q (q (w 0x245c16f8377144e 0xdda4dec8b3118e 0x153c16f8607144e 0x223444f888f13e7) (w 0x1fb44f987ea944f 0x26f451385750ff6 0x185c32b8301067a 0x19e454c838f063e)) (q (w 0x110c24c845f0cfe 0x134423489c307ba 0x11a2bac4810bce 0x87451681c3038a) (w 0x7ac20a49bd83da 0x26f41df81c3038a 0x102c09d833c937b 0x27ce2898a768277))))) (q (q (q (q (w 0x1f4c18083190cb9 0x13a4612813b06b6 0x4ee20580410386 0x105411f8365078d) (w 0x70c274813b137a 0x17ac0e2849d07b2 0x13ec23f840b0aea 0x5e40b284a309f2)) (q (w 0x1e5c1f884cf0f7a 0x6cc09e80070026 0x4ee11081410082 0x182a11fc2bf0fd9) (w 0xcf451288b105be 0x195c1bc83010e36 0x2a641c78617063e 0x27cc48a867f0cf2))) (q (q (w 0x20e41ee825308be 0x23f448888c5121e 0x504110813b1136 0x5e42678797000e) (w 0x179c27c84a302ca 0x13ec23f840b0bd6 0x6cc09e83f10f7a 0x92438b413b8082)) (q (w 0x242209ec2a10662 0x1a6410144159436 0x172c479457589a2 0x185c2c78a550bce) (w 0x125c2ba865f0cc6 0x71441987f30a26 0x80a2bac52f0382 0xcbc3888799158a)))) (q (q (q (w 0x1fcc24b85750686 0x14bc0808a81038a 0x14ee1a6853a8407 0x144c29d820311ed) (w 0x7040e288330fe6 0x225447c88130402 0x6ec08b852f0442 0x1aca101c0410276)) (q (w 0x19cc12e839b0dd6 0x134432d86170e42 0x163c2ca85d5010e 0x17fc152854b0ac6) (w 0x1a2c4e88a7d158a 0x1c4c38687991372 0x2b4419781d30e22 0xf922bac201092e))) (q (q (w 0x22c32bc3c918ba 0x104435185650ba6 0x198c30b858f14aa 0x134426c84d50cbe) (w 0x1c8412e408b892e 0x1acc32e86eb0c2e 0x21c2b1858f0baa 0xa9453e85ff03a6)) (q (w 0x27343cc89d10542 0x1a643b687670ec6 0xd241a2808b0a96 0x125c10085750686) (w 0xe645fb888e810f 0x27442dc86750492 0x10463c987950f06 0x22742e5854f158a)))))))) (q (q (q (q (q (q (q (w 0x11a404384a3113e 0x11ea043c5e7092e 0x17ec2c784fd0992 0x128c44f854f0822) (w 0x218c44e84390b96 0x179c04382bf1132 0x49c09081010442 0x26ea043c4970082)) (q (w 0x1a643cf808b0e2a 0x7042f3883b158a 0x21c6108201057e 0x4042348221092e) (w 0x2fdc3f640878082 0x2e42045c24904a6 0xaec15e830505c2 0xa9c198832f0b02))) (q (q (w 0x1bdc38687770542 0x153c04585b90f0a 0x1fe425185cb0ff6 0x1f9400885e70092) (w 0x8040e287ef0fea 0x8840438c1b0117 0x10409381210202 0x10462c7857c810f)) (q (w 0x13441a189330cc6 0x1a642ba854f0f26 0x125c15f881b158a 0x70404588010bce) (w 0x202410084a3103a 0x4840808221010e 0x21e0208127022e 0x13f421c81c10e75)))) (q (q (q (w 0x262c04384ff0a26 0x4ec0dd81270242 0x11fa043c2030082 0x22e266849f1472) (w 0x11ee21c84fd0382 0x6ec09381211362 0x15d610180410276 0x49c090847b0e7d)) (q (w 0x80c020813b0376 0x13f2043c575010e 0x1c2c008408b8116 0x10e443188070e8a) (w 0x7040e2808b086e 0x45c09081010442 0x10409d81bb024e 0x219a043c0870406))) (q (q (w 0x22ac090812708f6 0x4ec4c580870a5e 0x10409d81bb0082 0x135455b85bc810f) (w 0x17fc2a582530b9a 0x1e6454a868b114a 0xbfc3d387a90712 0x185c31b86770c0e)) (q (w 0x22d445688a70cb6 0x22bc28b83f709fe 0x189c2a542039156 0x80c45b8bbd0b22) (w 0x104c24d87eb057e 0x13342a7847f0902 0x22d427f85170992 0x10e445984a309fa))))) (q (q (q (q (w 0x219c40585e70092 0x6ec0908117024e 0x22bc446852f1156 0x4ec4c584690442) (w 0x298a101c0870082 0x232a23dc24917ee 0x24d416a82df13c6 0x11ee34d891d08f6)) (q (w 0xd3426d854f12ad 0xafc3fe87fb0b22 0xb8a23dc20108f6 0xafc56845758a9e) (w 0x15d446487fb04a6 0x19dc1a182ff0712 0x11ec32d86630c6e 0x2924305447b8402))) (q (q (w 0x231c38682df0aeb 0xd0c17f8389065e 0x198c30b86370cee 0x245c29d89190cb6) (w 0x1274209847b0ff2 0x13fc1108041038a 0xafc501447b8402 0x126c17187df103e)) (q (w 0x207428b854f0826 0x80423d88171036 0x21fa23dc481136e 0x185c31b86770686) (w 0x14ec450865b0cc6 0x153c209849b0fd2 0x202444f889d0a2e 0x404110847b1132)))) (q (q (q (w 0x13fc02081170242 0x1324266847f0bce 0x262c21c84a309fa 0x10410180870276) (w 0x14bc5408ae488f7 0x16bc2b882210082 0x132462384a8893b 0xe9c1db82708d33)) (q (w 0x117c230867f00da 0x137c217847f125e 0x15c434c445f8996 0xf04293867c88c3) (w 0x18b434e865f07a2 0x21dc62380410382 0x10409084608d33 0x2734150446190ee))) (q (q (w 0x118623080868d37 0x1182351c52f0fe5 0x16bc24e845f0d32 0x45c2b8813b0442) (w 0x80c080808710ee 0x11ec295847b0082 0x117e2978894810f 0x21e110847b010e)) (q (w 0x1cdc16f82531269 0x128c43582bf0e8a 0x7141c680110bce 0x218c4f281db1126) (w 0x4040908127010e 0x80c020813b0442 0x80e16f832a810f 0x4ec02080870375)))))) (q (q (q (q (q (w 0x11862f588fc810f 0x29f42a584db0b3d 0x1a243cc868b0efa 0x7ec38887130296) (w 0x2b44196871903fe 0x244a23dc2df057e 0x12761a1834d0cc6 0x94c23d81c11071)) (q (w 0x226c488887911aa 0xbfc18c867a88f7 0xe9c13183890bc2 0x23140e0808b17ee) (w 0x126c3fb849d08f6 0x11744ac83f70826 0x1324266847f0902 0x13f427f85e7121e))) (q (q (w 0x206402484390946 0x49c2f587351162 0x6ec3478101022e 0x10409d898b0442) (w 0x22aa045c08708c2 0x88422f413b8a5e 0x22c2f58aac88bb 0x14bc47a4087810e)) (q (w 0xf342b08a408117 0x11ee29888e088bf 0x103620b840d099d 0x2aca24ec247008d) (w 0x7e4100803507e6 0x14ae110808715d2 0x17c234cc4a31849 0x29fc534470b8442)))) (q (q (q (w 0xde438d893d06b6 0x29ac19e83990686 0xa240f8867f0602 0x1c5e110826f0b82) (w 0x1c66289839916f9 0xd4419e855d18d1 0x176c2ec800909be 0x172438c88eb0e43)) (q (w 0x84423d87170b8e 0xcc03784d11566 0x864251855b0e16 0x29b429888bd0d32) (w 0x1c6623d87208e2f 0x1c634686a900e1 0x152c22780d7092e 0x1a2c0cc819706ee))) (q (q (w 0x1f3c3e686cb0d42 0x29ac28983990cea 0x9442e385c90e32 0x1c2c38b82490496) (w 0x233c009822115d2 0x1bc268821110da 0x864251855b0066 0x29b429888bd0d32)) (q (w 0x283c0a084fb09f2 0x14c4418817902ee 0x21c53681bb02ca 0x253c53f46998082) (w 0x171a354ca69156a 0x1974137863f0bb2 0x8743e981ed03d6 0x29aa10ec55b141a))))) (q (q (q (q (w 0x1c5e2e485d9146e 0x7ac23380cd008d 0x1c5c2e3826f0516 0x139c271821d006a) (w 0x11ec11084c709be 0x127c27c84fb02ee 0x299c3858a6505be 0x5944188a0f0d32)) (q (w 0x5040bc8531117a 0x128c2ad80410376 0x171a023c08714da 0x14f438b867f16ba) (w 0x11c26783ed07ba 0xb7c24f84f908f6 0x1c2c251855b14ca 0x5040b28831141e))) (q (q (w 0x22f434c8a6709f6 0x6ec0bc81770a62 0x8840438a6d0082 0x1aa426d8a50808f) (w 0x15c4100804714d2 0x299416f822115d2 0x5e429888bd0946 0x299c53680410376)) (q (w 0x2b9a023c0870d32 0xa84066c2530bca 0x14ac19587111372 0x13a43f88419057e) (w 0x2ba455a81c3038a 0x299416f849f0442 0x5e429888bd0946 0x2fcc34c8a6714da)))) (q (q (q (w 0x6ec50780471566 0x29ca10ec0870082 0xafc573825314b2 0x1040e287f10bca) (w 0x1632137c22115d2 0x7e42958555093a 0x138c0e2826f0bca 0xfcc5f9821d09ce)) (q (w 0x128c53280471566 0x14c445e869914ce 0x6ec0a08a0f02f2 0x1a3c0438a6d0082) (w 0x11e0438a6d0082 0x15d210ec5311021 0xcb4535870d0c32 0x17845348ab50cf6))) (q (q (w 0x299c080858d0b42 0x11c26680410252 0xf74251855514ca 0x21c536849f08f6) (w 0x119e1008a2884df 0x9bc1e8865f0b59 0x15542338ab30b1a 0x86c1c5826d15ce)) (q (w 0x7c418a83130632 0x2ba416a82ff03da 0x299c0d981010442 0x4840938aa10252) (w 0x11c26684c90082 0x21c53684a314ca 0xe9c62c8a6a8437 0x9be1c7870d13a2))))))) (q (q (q (q (q (w 0x145c1d485a50019 0x31643db864c893b 0x163c24e8a6b0c32 0x9bc19781f90b1a) (w 0x11ec5368a69156a 0x197a24ec4ff071e 0x19dc61c452b8782 0x9bc5378ab28b4b)) (q (w 0x2ba45348ab5093a 0x169429584ff0442 0x1ac131855509fa 0x86c1c6838904da) (w 0x4a453381b30202 0x10409081271542 0x127c02384cd0992 0x21c53684a314ca))) (q (q (w 0x146c1db80808437 0x31641248a6b00da 0x1c344d589d106ea 0x14ac5348ab5065a) (w 0x29b427f84f70b4a 0xe3c02081c50382 0x9be5338a6505be 0x182c55a86170a55)) (q (w 0x1c6c4d28a25065a 0x10ec573825306ea 0x29b41c7826f09fa 0x299416f822115d2) (w 0x1684565426f94ce 0x19a45d38a6a893b 0x16ec1ba860b0b92 0x1c3454a89ab1492)))) (q (q (q (w 0x127455a832d0e22 0x155412984671566 0x10cc21d83dd15ce 0x88457484fd083e) (w 0x2a840d9810108f6 0x13342648121024e 0x86c55482df093e 0x299c53684a314ca)) (q (w 0x21c02080470252 0xa3414b806c88cf 0x29ac28d85e0893b 0x1c34524860b0c32) (w 0xb7c0808ab5065a 0x4a4533821b1552 0x12742518a6514d2 0x2a84536846709ee))) (q (q (w 0x6cc0908087024e 0x202334c041008e 0x19a42e0806d038a 0x127c137867b093a) (w 0x4840938aa10992 0x146c30b84f70366 0x182c30c8a6b0a3e 0x2ad4196870d1492)) (q (w 0x86c55482df0202 0x104023812914ce 0x29b42518a6514d2 0x182a040c467010e) (w 0x2694512832d1742 0x19de29888308cd3 0x1b412483750732 0x29ac0e0852d08ca))))) (w 0x1684559468f8082 0xcc41a182010cc6 0x1a661108ae9065a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(32,1294431),(35,10067492959),(55,118760544723082),(56,1541626551262151097847801211600902),(64,16644161631),(67,13892698207),(69,133055537627231),(93,932332543839166510),(102,8523323555807813296171),(111,15975105562108967944211),(113,116560246309013),(118,103366643761299),(123,1616856045618741298),(137,842274297670213779),(152,47525417897482564647499574857294815246),(157,119858982019126),(158,6288294749438710112992674367979542),(176,17115838850114959986196219847254360074),(180,707150362641645626),(193,4422065477593258662771390460035211),(194,125903880405126),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,194621209362531),(257,11437499272096421175334),(259,10846928735012546469894),(260,10847144907794660253702),(261,10847144912192706764806),(269,12550520927),(270,113259898986520),(271,8486326532155951661190),(272,1433695),(280,202326044966960),(281,127243279689435022388150280),(283,599232499111764944048062873734),(287,837748699420827695),(289,981872140075745370),(298,2170465435547780508135207559380998),(300,10994520702001000833034),(301,10994736874783114616842),(302,10994736881380184383498),(311,2698684208215945623633223799612464832532930582),(312,1053944579064430763),(313,1053937981860438154),(314,1053944578930204810),(345,1364623676401860634),(369,616564265231168433071331786774),(370,14757656497436332810258),(371,11289920813158069854226),(372,11289920815357093109778),(381,1094477525801844870),(382,837769598330101906),(383,1089971177462849682),(384,1089973376486105234),(392,126034796609696959604080660),(411,70126220951342822276407470),(477,57180913532976),(478,1950085030084952078),(481,102816216858778),(487,14794739153262386675778),(498,1468216364308684806),(499,1468229558448218118),(517,14027399318),(518,15638012054),(519,109412682498185),(520,1612416766616289318),(522,15369437304),(531,12175256455500821782538),(532,2150183031385254387290908018622474),(533,12175328519691929477130),(558,14630510638),(559,245127845437653925773738852358),(560,15369625702),(563,14765113439),(572,37782879826509344557883406),(573,15369617503),(590,8744666513181148037259),(622,297135835857880420980431011864),(623,136904500256972),(624,125358889861273),(626,119856566493279),(651,1139536064883155144),(652,1026942225773822109),(654,127008089825415),(660,138553297944732),(661,136905573990589),(669,4464575987180556722193),(670,623997044361362754163825082568),(680,194620672491619),(681,194621209395299),(682,16242262243),(684,15705358563),(685,16242229475),(686,16645005491),(698,229255959961650),(707,9187518998980884619417),(715,20106703344301110340738612848971055138),(716,1053937981860438171),(719,13282196222757367775272),(722,1103514964445528253),(723,136905573867689),(724,136355080093864),(725,128108541313192),(726,136355079848104),(744,14020088509751536091181),(747,2515288693821595292415957181939756),(751,138554371817676),(752,130307833036972),(753,138554371571884),(787,194070782279728),(788,13724936101522781667380),(789,13724936103172250435636),(796,1121515068766748853),(797,1135043461982863540),(798,1117027414004367540),(799,1135041812513849524),(800,1135043461982617780),(811,30226244894692669781499910),(820,127248629965829173116551190),(822,1121529912375042229),(827,113260167421980),(833,3473502),(834,14351864145614343323654),(835,1585333595462565913),(836,14499438098204019736582),(837,3514721),(838,14647012050793696149510),(839,3501560037519387903678906615211605140137533490),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,6288163536561177173824647027114006),(845,1950085030084952102),(846,9187577553475574890696),(847,3514655),(848,3547451),(849,119856431882256),(852,614080522965715939283433832486),(854,3481873),(855,3514641),(856,3547409),(857,14315123789751604543522),(858,14647165183078376472610),(863,3449113),(864,3514649),(865,3547417),(867,3416349),(868,3514653),(869,3547421),(870,3383583),(874,136905573728409),(875,3547423),(876,851282596369686674),(877,14499591248083033849922),(878,3539038),(879,3187043),(880,990912328437547147),(883,3350823),(884,468426044199010321),(885,3186987),(886,1139544862049927341),(889,1139547610493149365),(890,3383599),(893,2482270),(895,1089990969879871634),(897,282280554205729115229634494482),(898,511805285337479959051515661745160391819330),(900,3219787),(901,128658297176159),(903,423369154989801494),(906,3547447),(916,3350845),(917,711649014735487006),(918,14647165200672710262850),(919,2028448957264014187361744988487686),(920,500916249595990120877827675837286534676546),(921,14942313105852063088706),(922,1035908187906162790),(923,1089951383434608754),(924,15052993570294320398402),(925,702641815480746012),(927,1116972981198831736),(929,3187019),(930,1053922586415644778),(933,3383631),(934,486445940669612112),(935,3514703),(937,3481935),(938,3383643),(939,2842911),(940,3514715),(941,2515266406971510306941989988876316),(943,130307833077932),(948,3023201),(949,1139513522478481561),(951,3394610777814538117142),(954,127008089890966),(956,3449191),(957,1026932878515363993),(959,14905509701243808317480),(960,13318999609771288756258),(961,3383659),(962,3416427),(963,1103514961828012178),(964,7505387898412236316570225952514146),(965,2974049),(968,127006949138570),(971,117111881121927),(972,3481969),(973,11585118278274758623261),(974,202317388111945),(976,3383667),(977,166583729930290),(978,8929206030203710750855),(981,62265804704789046468501555),(985,8412526043962317013138),(988,1364623676401926186),(989,2842718),(992,481936843349909583),(993,16617155289764583561958767352223170594),(995,130307833110700),(996,126456119541907),(1000,6308986960),(1001,1049465172316979367),(1002,3121246),(1003,3440734),(1004,539798683541831705747122258066),(1005,3506270),(1006,8633918497494601515146),(1011,1053945129088696467),(1027,684627416971264024),(1043,936862535503691847),(1044,101167352037427),(1058,563008783602286640),(1059,1139547609419415733),(1072,133055538471058),(1075,819735405792378934),(1077,837749804301860922),(1079,927821796849270862),(1081,981864992377716826),(1085,11326598117525976858630),(1089,133605831123122),(1091,61479310120983581664529046251669880898),(1093,1135006073687965820),(1097,98416425255046),(1099,28411823044005510452027406),(1105,1855549574715605080),(1169,13429788191944845393964),(1170,136904768684185),(1171,1504246261309063238),(1172,183623744045126),(1173,196819561537603),(1174,196819561537571),(1176,11142049619144025038865),(1177,3383655),(1179,1117019161626460249),(1180,1035911485299957849),(1181,6420237140058287759494),(1182,3449209),(1183,3088753),(1184,1117012018828288152),(1185,4464575988281746325529),(1186,1693419988130259032),(1187,8486484160886587252763),(1188,2892063),(1189,1589822347588845582),(1190,3383390),(1192,544999332895195192),(1193,2891870),(1194,6308954192),(1196,8412701700842472407194),(1197,3383611),(1198,126453501706321),(1199,86871082934302),(1200,2028448957264014187371642338213922),(1201,3481959),(1202,1914086473058533414),(1203,8486326530506415587462),(1204,544992735825428536),(1205,1026940026280878283),(1206,1364642366220353550),(1207,3022942),(1208,1026937277300465809),(1209,11142297321521979711530),(1210,18136064235226508149735438),(1211,2351198),(1212,28411527860064937010446350),(1213,101167351095319),(1214,193520355442705),(1215,1121523865061097589),(1216,10551960998558575091726),(1217,990912328101912715),(1218,11142297321521979711502),(1219,11142315338119512449038),(1220,747772005199160331514836926478),(1221,100615985512590),(1222,1135043461982617785),(1223,14020088512500382261301),(1224,1657391190573965353),(1225,109962371203209),(1226,1288059732078305294),(1227,837771247731761298),(1228,139104596893867),(1229,136904768422041),(1230,2973790),(1231,4612172458869559615517),(1232,423382350740144142),(1233,2744623),(1234,3449143),(1235,157786227572816),(1236,2892123),(1237,3416379),(1238,2580767),(1239,3121499),(1240,1134987379708313724),(1241,1666395091227172914),(1242,51679127093270),(1243,1139531116141191322),(1244,3481903),(1245,1396217593001721878),(1247,56220437682920203387068467),(1248,1292563883072208918),(1249,16980418780),(1250,2547999),(1251,16616688732438838669006218255830958086),(1252,932332544376094859),(1253,423364756406321166),(1254,3547439),(1255,5866749245605387747352),(1256,3416445),(1257,1139547611231355033),(1258,9187573042176412975271),(1259,1135006074023149614),(1260,14315123807345938333762),(1261,1139547611231617208),(1262,16980418748),(1263,102816686686381),(1264,16309330098),(1265,139100771729562),(1267,1589797059895279630),(1268,824241204979908742),(1269,842260551895662682),(1270,788217356300238987),(1271,842269348257251467),(1272,136904768684149),(1273,4612167936026263920666),(1274,1139547611231699122),(1275,2892111),(1276,3416411),(1277,1139547611231748312),(1278,10588854480660022771726),(1279,10588854480660022738958),(1280,1612355193964904486),(1282,1950150451093954574),(1283,8633787858466026315806),(1284,8929278060856559296542),(1285,9187577553473695580328),(1288,1117027414004408500),(1289,1035923583082487942),(1290,8486340030308973068315),(1291,51679127060494),(1292,102816619602090),(1293,16711983288),(1294,931005870544043645283024437303),(1295,69518621698681120282239015),(1296,94905289007684416478355482),(1297,1116994424628682904),(1298,3449203),(1301,1950091627960025114),(1302,7637699726526800527495),(1303,8486484158686758821927),(1304,231454915969074),(1305,9335151499467107565724),(1306,574473095080781277583348646024),(1309,102816753819802),(1310,284758551601607176909421404174),(1311,9298280542513307254996),(1312,2028404384168011861222355525255174),(1313,13872496542212319518776),(1314,1693419988129865753),(1315,9298275992726473170974),(1316,3416435),(1317,4612231017210124369970),(1318,73146875104243433853862034),(1323,1666400589724934194),(1325,106696891032385978261798992),(1327,138553297830044),(1328,76169189653278357254930588),(1329,9150422825756194070571),(1330,133054732320863),(1331,113261912252470),(1332,136353267253343),(1333,138552290541663),(1334,14631419999),(1336,5829855740959857762334),(1338,11142297321521912561678),(1339,37782879880552540019073050),(1340,1711436585663037469),(1341,4280162569847780556838),(1342,202317119217681),(1346,936862535503716487),(1347,139102985822269),(1350,1139531664621740211),(1352,139100838338653),(1354,3481963),(1355,1360178899908419598),(1356,76473708765686722736128212),(1358,11585073225236054728730),(1359,13355929156954310008879),(1360,927821796849270879),(1362,139102986403949),(1363,1950091627960090666),(1364,113262180687930),(1365,119859250454586),(1366,126458467762271),(1367,128657491050591),(1368,1139545411738575036),(1369,126457662455903),(1370,1117005963661353015),(1372,9298086821201158496334),(1373,139104597278907),(1374,202326045761616),(1375,1711436585058926652),(1376,101167351906355),(1377,118761148981398),(1378,1657393389530382384),(1379,68916594074383651446538382),(1380,936862535503896711),(1383,1914089222441615402),(1385,100616455241779),(1387,136903694680169),(1389,1094477526070509718),(1390,1094477526070542490),(1391,102815948423322),(1392,139104060407869),(1393,9335169527061367455961),(1395,128656685744223),(1396,113261375381550),(1397,1139539913039519898),(1398,136905573990569),(1399,6715398548333900587023),(1400,8154384215269987958920),(1401,3468402265403705999382),(1402,1139544858761240749),(1403,4612231017210527285304),(1404,6308986968),(1405,51683221266458),(1406,12617973809),(1407,8389353546),(1408,1135041812513890484),(1409,1288079525166702614),(1410,986391685037965471),(1411,13651108582382245339163),(1412,916185041101089603360024649755),(1413,1630371791766306890),(1414,109413823348873),(1415,262466865186225991416331452422),(1416,396360749754302486),(1417,3468384246607150006286),(1418,10551960980964509982742),(1419,827009234103651465859982557263),(1420,50583642505242),(1421,8389353560),(1422,1292563883072307222),(1423,202317388120143),(1424,8966176068551893532811),(1425,1585318751787147337),(1426,1585333595596881945),(1427,193520355442767),(1428,3407966),(1429,68725785690141),(1430,76171514204269013099806900),(1431,486440442708492305),(1432,1053937981860438159),(1433,563013732344250460),(1434,1855551773738893372),(1436,423371354281492506),(1437,423370803921633306),(1439,1589822347588878358),(1440,8633918497494601515151),(1441,1589822347588878350),(1442,544999333499224152),(1443,8486331036855090659496),(1445,2515308503280075497729613917339700),(1446,1612355193965133894),(1447,100617260703910),(1448,8707921672961913077899),(1449,51683221241935),(1450,1139547611231781084),(1451,626472924476854018960980017339),(1452,11584965138294637936671),(1453,133603213631641),(1454,851282595832750218),(1455,12765570287955624812573),(1456,14831829072),(1458,102816283861146),(1459,1612380482799722594),(1460,423381797762678801),(1461,10551960978765486702617),(1462,10551960991959626235921),(1463,100953275606853005135699982),(1464,202325776531504),(1465,136905573990583),(1468,626468390156340608628134658222),(1469,423388948615217178),(1471,1094475876803010707),(1472,139104060407995),(1474,828762948696940713),(1475,100949106390483070995275783),(1476,14496743495),(1477,14497136663),(1478,203426093752418),(1479,1094478076094898330),(1481,2535571101611267883558907536539682),(1483,59380607991888),(1484,1657393389530579024),(1485,1288114711887601686),(1486,1139544861848600780),(1487,120960977551387),(1489,136904768684215),(1490,12765709900643584696349),(1491,9335169527061367455956),(1492,102816485294234),(1493,73146911988722182323912850),(1494,1765467133854670854),(1495,139104060407965),(1496,6973711533054328791094),(1497,13208841616765903233122),(1498,827042477460491789297842208840),(1499,136904701452438),(1500,139102986149997),(1501,1139536064882999453),(1502,9150404803113427607606),(1503,6308986959),(1504,1657393389530579023),(1505,13873608934620693921833),(1506,1711436585663029340),(1507,14020088512500852416604),(1508,1058466873409224843),(1509,1089990971088339142),(1510,124829560544241931336146958),(1511,819754099772031030),(1512,133605965267144),(1513,1139544311555596466),(1514,12322848430735546228806),(1515,1630361895557636173),(1516,114861530230041754171211821),(1518,75264192600716640591093934),(1519,6775141880085588885621298107613254),(1520,6308954191),(1521,1058466873409495179),(1522,1139539913106481325),(1523,1139547609687875765),(1524,534854176828931903333271257224),(1525,12323339323644752551950),(1526,626468389012561405766419038346),(1527,139100771664026),(1528,94018647244934),(1529,127008089751687),(1530,1089975025887764626),(1531,8929066404872709161106),(1532,76473229078274415552733371),(1533,3468402261005659488278),(1534,1058449279075721355),(1535,828762947153215635),(1536,128655411232915),(1537,70729097265498520244568235),(1538,129205167038618),(1539,1657393389329055821),(1540,8929070911221921120426),(1541,120960977158219),(1542,1094477526137757862),(1543,1585335794620039197),(1544,118760544657543),(1545,16242270435),(1546,76473487373223844132790459),(1547,3724368744495445259213762556098501381221564482),(1548,136901815623856),(1550,136905573728345),(1551,193520355475535),(1553,76171514204260216671240372),(1554,8929061901822569136274),(1555,102816686669997),(1556,127008090022023),(1557,68727597654041),(1559,2028384577127457100133599765872650),(1560,63779392733278),(1561,73450729886136926427529384),(1562,14831829080),(1563,104575551798932476585500687),(1564,1135041812513849533),(1565,85218459639830),(1566,14020088505352482938909),(1567,136904768684201),(1568,128108541313201),(1569,2535600814893068716180202670424098),(1570,13208765036330985783399),(1571,9335174024063388156117),(1572,1058448728715903115),(1573,112443752373287390525800532),(1574,1139544861915447469),(1575,87421510377614),(1576,8412701696994047139994),(1577,13651153627726985224245),(1578,8043600130098720235574),(1579,1089990971088298185),(1580,14020088512500852293692),(1581,995415378108162204),(1583,517249969341432039186687935647780430217282),(1584,123615100291544634567647238),(1585,122407096840658888262115334),(1587,986391685037899933),(1589,120960977551507),(1590,13023824698389683585038),(1591,94905289007702009469853725),(1592,1288079523287638030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec24e83610019 0x182c30b865f15da 0x145c34c870d1492 0x204334871b0d1e) (w 0xb7c137846709ee 0x127c532821b1552 0x11ec53684c90946 0x4a453381b30202)) (q (w 0x11c09081271542 0x19da023c0870082 0x20602083990382 0x2a54043c5cb0b71) (w 0x2ba412983750e3a 0x259a10dc0810442 0x86c16a87ab005a 0x10402381b70442))) (q (q (w 0x1ee210dcab30a9e 0x86c5338a7505be 0x11c04182530102 0x86e559822115d2) (w 0x9be2a787a314e9 0xe2c18a84a505fd 0x299c1378249071a 0x10402381b50106)) (q (w 0x29b4532822115d2 0x13f427f8abe88cf 0x1040da8aa100ca 0xe3c5368a6b008e) (w 0xb41e0833e893b 0xe341c582f5093a 0x86c5548467036a 0x18343d087c514d6)))) (q (q (q (w 0x153c0238041036e 0x29a2233ca651566 0x924043449d86b6 0x18343d38a9508ce) (w 0x29ac5328ab30a9e 0x21c16a8b40810f 0x884532821b1552 0x29ac0208047036a)) (q (w 0x104432e40878b5e 0x13fc33983c10c0a 0x287426f843109fa 0x1be44e8893d0ef2) (w 0x13441008a750dee 0xbc1a084cf14ce 0xe3c61c8aa1005a 0xe341c4824900c6))) (q (q (w 0x2ba40da808305aa 0x127c559847b0442 0x2b9c5358a65094a 0x1040db84a3010e) (w 0x152a10dca6d008e 0x2e4c2c9857f07f2 0x13f41a484ff0cea 0x137c2738431043a)) (q (w 0xf342b0861f0c42 0x182c50e832b03ae 0x26943bc868b0c1a 0x1bf452489d1127a) (w 0x80453a86f70df2 0xe241a0838f14ce 0x88457481b50106 0x29ac5328ab308f6))))) (q (q (q (q (w 0x86c251808715ce 0x133c268802d0492 0x12940318aa1005e 0x10402381b714da) (w 0x119e2718a0a8823 0xc6437c893d143a 0xbfc53a81ed0626 0x884574808314ce)) (q (w 0x29ac53284a51566 0x134453680470946 0xd745258a6889ef 0xcfc17583430012) (w 0x133c268841109ee 0x994550802d005e 0x129423d824900c6 0x21c5738a6b14ca))) (q (q (w 0x11c02081b70946 0x2512208c21b14da 0x2a8401784cf09a2 0x1f1462c84ff17c6) (w 0x186430587a10f6a 0x29ac53284a51566 0x10441c5838f0436 0x6dc251808715ce)) (q (w 0x10402381b514da 0x13f423185c68437 0x103451f44f78862 0x13de27b83dd09be) (w 0x6d4208821b14d2 0x2b9c2ad849f08f6 0x1040db84a3010e 0x2b9a10dca6d008e)))) (q (q (q (w 0x128c2ad808709ee 0x29b424f847b036a 0x21e0208047036e 0x80416f8ab514f5) (w 0x3092208c22115d2 0x104227bc237005a 0xa9a208ca690c32 0x104404382490f72)) (q (w 0x13dc533820105be 0x29ac10d8aa90102 0x2acc1108ae90106 0x6dc2518a65094a) (w 0x21e53680470082 0x15fc10dc4d11711 0x1c444b185910d52 0x8045348ab50656))) (q (q (w 0x299c16f8ae91566 0x299411084a509ee 0x11c02081b70946 0x27c2208caa914da) (w 0xf7426f860b081a 0x2b9c3868aeb1492 0x6d40418a3d0656 0x2acc100849f08f6)) (q (w 0x13dc53382df15d2 0x128c5328221094a 0x29b40238041036e 0x152e04384111552) (w 0xf7426f840d0cc5 0x9be129826e8c0b 0xd0c3028aeb15ce 0x299c16f84110a96)))))) (q (q (q (q (q (w 0x6d40418aa909ee 0x2acc23d822115d2 0x128c53284a5093e 0x21c0238041036e) (w 0x16941c5441194da 0x2a84032806309fa 0x1034267865b005e 0x11ec0da83dd09be)) (q (w 0x6dc25184a5093e 0x104453680470082 0x13dc57585f089ef 0x11c02081b50442) (w 0x19ea27bca6d010e 0xe2c1c485c10aba 0x21c0da870b074e 0x10402384f70822))) (q (q (w 0x104629887f0810f 0xa9437e868b0d0d 0x138c0fc821d14d2 0xfac267858d0ef6) (w 0x20c28b851b081a 0x88457482bf08f6 0x13fc0508411092e 0x21c2f2855509fa)) (q (w 0x29b40da80650946 0x8760208047036e 0x94c1c7838b1551 0x27344e882a3157e) (w 0x29ac562879f0f2a 0x13fc2f28ae7043a 0x29b40da808309fa 0xafc0318065010e)))) (q (q (q (w 0x104424b822115d2 0x28602080470142 0x2043d580cd12e9 0xb42518a650106) (w 0x2a840538411057e 0x29b40db8087094a 0x2ba402380410142 0x127419f40818442)) (q (w 0xc5430582ff0c32 0x9241c6838b05aa 0x1e4c4e687a10546 0x16342c785fd0f3e) (w 0x179457385550b96 0x20c53580811552 0xbc01684a314ca 0x2a840538411057e))) (q (q (w 0x6d40db8087094a 0x11c02080a114da 0x19e2040c22115d2 0x13f422c8ba70caa) (w 0x163420683dd0a2e 0x2fcc017802d0aaa 0x129455080810bca 0x21c05084a3093e)) (q (w 0x6dc0da8a6d08f6 0xa92040c041008e 0x2aac10082df0f46 0x259c3f3854f0276) (w 0x129c07882bf0116 0x13943518aaf155a 0x2b4041822108ba 0x6dc04085eb0172))))) (q (q (q (q (w 0x9ba043c041008e 0xe34435408b85be 0x219c3a287350116 0x27a40ee81db0176) (w 0x21c25184a50e6e 0x6d404185e70bd6 0x20405c80b3036e 0xa92020c041008e)) (q (w 0xe22023c9cd15fa 0x13fc27e408197da 0x19ec14885e0810f 0x7e4414408b878e) (w 0x273435082a106ea 0xcec09288928143 0x8d453040cd867e 0x284c0f6813b83d6))) (q (q (w 0x49619e833b024a 0x87616b839306e9 0x19c2110c1f915a5 0x1b8c105426f8b96) (w 0x3d40cb420b8d12 0xdf417e414d829a 0x19ec22b83150b8e 0x3c426f85d90cf2)) (q (w 0x19ea1c9c62d0c2a 0x15b417e8411874e 0x1854078839303ea 0xeb433d43938c5a) (w 0xc4c2b587b30bb6 0x197c576865b132e 0x18b430a80f10726 0x24c04e87e28727)))) (q (q (q (w 0x213c04787f088bb 0x123c300447b88ba 0x139637d82a6893b 0x1d3227bc37d078d) (w 0x27450b454b8916 0x181610089ca8b4b 0x19a62458c6d0a91 0x22f442781471061)) (q (w 0x1a1e28985448cef 0x1b72347c48b08e5 0x1a4c3784699954e 0x2439b46a384b2) (w 0x2e02354c905001a 0x2237cc5c909fe 0x1eca37dc2c9058e 0x9d2385c2c9058e))) (q (q (w 0x2443542758512 0xe32388c8c3001a 0x3c388471782f2 0x13e425c84a88e23) (w 0x24006872a8e33 0x1c6e42a800f10aa 0x1c8633d84c30c79 0x1d3630a88831319)) (q (w 0xeb42ed872117c9 0xeb61d68c088e43 0x17823bbcab10c79 0x1dee33e867b08c6) (w 0xa342f0477d9332 0xf5c261867f0f2b 0x1bb433c479f8efa 0x18ee3bb863a8ddb))))))) (q (q (q (q (q (q (w 0x1dde28285071081 0x20023d0c5dd0cf5 0x204a3d1c83f09b6 0x250a3d4c8f709b6) (w 0x141c41647ab892e 0x1a5c3b981f68f6f 0x11c621184708f73 0x1fb23dec42308e5)) (q (w 0x71400847cd838a 0x1bfe01986fe8fcf 0x1fa609380b70375 0x5e43f484a503b5) (w 0x4a44f4480984d2 0x218e0bc838a9053 0x6ea43bc2ff0711 0xf5c254487f9126))) (q (q (w 0x21de51d8876911b 0x1ddc419851311f1 0x223e55c88e68eef 0x22663ff86190ff5) (w 0x19ea44dc2ff0719 0x153c458489d8c5a 0x24be04987ea9143 0x2cba49ac5cb10b1)) (q (w 0x28c395494f89b6 0x2a415a49578152 0x1f4a054c2cb041e 0x83e32e865f082e) (w 0x13041e987d30cc5 0x1f0a165c20f0c7e 0x9fc115830b0896 0x17f4338866f0bf6)))) (q (q (q (w 0x10ec0b684fc8f87 0x101c00b803e92eb 0x294055872a807f 0x26362c885fc880f) (w 0x26824ccc3a7078d 0x19ea4d0c5350846 0x197a1d4c6370752 0xd944cc49bd86c2)) (q (w 0x279631b89bc9397 0x27c659487850b71 0x13ca501c42310a1 0x179c42c4a0b8846) (w 0x2f2c00383f4941b 0x172c5cb43f58952 0x91420b85ac941f 0x94c2dc42458cb2))) (q (q (w 0x287628288508cb3 0x19fa513c74d0679 0x1a40c44a2989fe 0x28e61ad8c26946f) (w 0x1a0a51ec35b0675 0x2dea4b2c54f12ca 0x81c2be4a4b82a6 0x293e26d8802840f)) (q (w 0x1844528c0f10601 0x104c2d54a538632 0x2956211891a8827 0xcf252cc3190675) (w 0x258c2be4a5d94a6 0xedc1e347a78f4e 0x3a41804a61858e 0x303a532c33f0676))))) (q (q (q (q (w 0x7243f18823092e 0x47419f4a67839a 0x1c6a535c23514d3 0x27a2536c36506c2) (w 0x4a44c5817502e2 0x29ce24588a894df 0x29d616782d1179d 0xc8a53dc09d1151)) (q (w 0x19cc07982d50c2e 0x26ac4e8819706ee 0x1d7a079c3990d8e 0x3bc38c43238522) (w 0x1c662b587d28d8f 0x101a01fc229007d 0x3c3d940ad815a 0x101e29b8ba48453))) (q (q (w 0x26023afc53916d9 0x10400045378a6e 0x152e298854a8f67 0x1c8222fc1d708bd) (w 0xf6c623472183e2 0x10a61e584288fa7 0x83a351c1d30d45 0x15945c9420f9436)) (q (w 0x29fe2b18c429303 0x165a0b0c1d102c1 0x14c459345978ac6 0x30400280c29503) (w 0x30e2718c568183 0x307a347c5310d1d 0x146c5fc4a838a62 0x19a629886689513)))) (q (q (q (w 0x1f02545c53116a5 0x146c60a47c18a6a 0x299e0e18a66951f 0x2a4e34686ab013d) (w 0x1c4254dca23184d 0x190430a47119186 0x1c0bf46419106 0x9d415a4aa1800a)) (q (w 0x2a8e2f788a884eb 0x1faa554c54f0af9 0x2ab60e28aab892e 0x1efc289868b0a89) (w 0xd441d983c6955f 0x23ac24687fe9563 0x1f8424688309567 0x2ade1a883c6956b))) (q (q (w 0x2ae618080071425 0x83a565c02b067d 0x340ec4217842e 0xcf45298216959b) (w 0x85c19f4ad1867e 0x24542c8892095a7 0x2b6628387f295ab 0x167a046c08d0191)) (q (w 0xc6419e459f8f02 0x164448e47818cba 0x164448c4ae59222 0x3c39a4ae7921e) (w 0xb2416386fb001a 0x34007873e95d3 0xd6c575c9090012 0x8f611e82c706a2)))))) (q (q (q (q (q (w 0xcfa08fc11f17fd 0x108c2de4b37855a 0x27f621189fc967b 0xe2220dc41b0089) (w 0x16641c44b4181ce 0x2d261d081f11432 0x1d325a9c11d0679 0x84c2ac4b6385ee)) (q (w 0xbdc6068b6d8c82 0x2dde0e5882296eb 0x2dee24685130fc6 0x2df661982351819) (w 0x242448286191219 0x26c430c86a89707 0x24006800f0e7e 0x1ec14c4b899706))) (q (q (w 0xccc1c3407b8bbe 0x3c0ef4b91856a 0x15a62b48009001a 0x7625c9c2eb0451) (w 0x28640068b95801e 0xb1c6134b97855e 0x2e9625d863e9743 0x2e9e3fd848f11cd)) (q (w 0x2f3e41f850911ed 0xe8450c82a9078d 0x2f8e30c88b697b7 0x2fb61b282c9078d) (w 0x1932261c4c30a79 0x50c34a4bf98b22 0x41c34a4bff828a 0x30560b784fc981f)))) (q (q (q (w 0x2e4a60dc2d10e35 0xeae1c6838b0756 0x2e4a609cc130b8d 0xe1a60fc2cf05a2) (w 0x59c1c24c2185ee 0x48c19e4c2d874a 0x310e2688ba29873 0xbdc60680310679)) (q (w 0x311e4ef871a8063 0x216262ec1cb05a5 0x1843954c658bca 0x31ce31d867a98d3) (w 0x31d62ae86c70cf9 0xe8c1328c210e41 0x31e62f5884e98ef 0x1dec63987c70c79))) (q (q (w 0x2b2a63dc31d0f8f 0x132c2c6402d805a 0x3de07b857c9597 0x31ca634c02b18d1) (w 0x1f8a63ec7c70522 0x84c5c94c7f857e 0x3162640c33d067e 0x16442be47d58faa)) (q (w 0x2cb45d14c599412 0x213c55f8a0c965b 0x1f444a6848b0f8a 0x217c2898041071e) (w 0x320e1d28823074e 0x2c0632e8b010cc5 0x1972642c3650b46 0xb7c1964c8786ca))))) (q (q (q (q (w 0x321c1b085689913 0x17041394c878cba 0xa8a645c28d0bda 0x49c4e742b38566) (w 0x340078806939f 0x323640b8009102e 0x3c00680090e89 0x97c0764c8f9202)) (q (w 0x3c00481da9923 0xd5c2b486409927 0x244374c9586b6 0x325e470800f001a) (w 0x326647182011151 0x24c2118c6d0a85 0xcfc08c81ce8a87 0x51c41940cd819a))) (q (q (w 0x31b60d785370233 0x150a64dc62d0cb9 0x22fc3f688bd0a0e 0x150e02088c7105a) (w 0xe1a08cc15d0231 0xb7c4634c9d874e 0x328604988e6993f 0x328e45282531165)) (q (w 0x329639d850710e5 0x329e006800f0012 0x32a60a9815d1045 0x1cd2655c1491059) (w 0x23f4006800f0012 0x1aa600786a8995b 0x268e15189a308e5 0x32be2e4841f0b75)))) (q (q (q (w 0x244a34dc69b0db9 0x150a658c8b70402 0x150e3f688bd091a 0x32ce541809d1295) (w 0x308265ac14716d5 0xc340f14cb784ca 0x76a65cc567044e 0x30fa08ac1150236)) (q (w 0x2744bc4c3f8b46 0x32f60a38b389977 0x15ae2b7856b0cb5 0x308265fc5cb0cb1) (w 0x2112660c3a304c6 0x1afc3b24cc3891e 0x57404781ae8ecb 0x331e2858732998b))) (q (q (w 0x1ce2603c491180d 0x2c8a664c50f0a16 0x143c6634b2389ae 0x332e3b881f6998f) (w 0x1a5a666c01f0411 0x6b2667c34b068e 0x11442eb4cd18202 0x334e54a85b88baf)) (q (w 0x332266ac5050a8d 0x1d041f34cd78d2a 0x5643424cd98d2a 0x27c62e589f099b7) (w 0x15ea515ca2b0db9 0x1d845414cdd88d6 0x338666381e299bf 0x26f2671c1f90569)))))))) (q (q (q (q (q (q (q (w 0x125c66a49bd8c62 0x339628987d099ab 0x1a12673c10f0d09 0x33a60aa81590136) (w 0x34c00c83ff0e5d 0x19cc227804b096a 0x6bc0d685450a8e 0x1a2c3e28199032e)) (q (w 0x1c7c4ad86c90d3e 0xe640a3851306ee 0x14145fd404b8a66 0x2d7a069c53302ba) (w 0x185c305444f8a0e 0x256e316867c8d93 0x250a675c3950d65 0x25dc3af4ced8916))) (q (q (w 0x33be28387d08ebf 0xcaa678c5c90cb1 0xcc2679c34b03f6 0x336a67ac2a7034e) (w 0x7ec3598cdb82aa 0x87467a839703fe 0x1c544e68b3b06ea 0x339a67bc6dd0d42)) (q (w 0x7ec4e34ce7821a 0x33e6125825103fe 0x183234cc2530d31 0x33ee35986df0aa2) (w 0x18222abc5570725 0x1dc40f185510c3a 0x33fe28b867c99fb 0x340604c80950d25)))) (q (q (q (w 0x1632681c0f105f9 0x3182682c5e50aaa 0x94c1ba4d07820e 0xdd406e87029a13) (w 0x153c4f8437586f2 0x83c18c82ca8e07 0x326c20b8c409a17 0x105c5dd4c4193b6)) (q (w 0x34364ed8c9b12b6 0x18dc2d584170cbd 0x24c23946f38de6 0x34461778bd29a1f) (w 0x193432884af0c51 0xc5418d833a895f 0x344e04e85368637 0x2a7a68ac08f130d))) (q (q (w 0x8345324a9f8846 0x346631b8a649a2f 0x6c40fc8101067d 0x94c1594d1b854e) (w 0x13c14280708567 0x19d4081810708a6 0x274458a819906f2 0x1d8c36b86cb0d42)) (q (w 0x13e0a383990eda 0x1c641e86191081 0x23da0ccc87b05d1 0x1522142c9210a0a) (w 0x1b140af42e99296 0x3740cc415f8d1a 0x110c1ee419983aa 0x125c24587f088a7))))) (q (q (q (q (w 0x21ee0a08b3e8d8b 0x1f42579c14915e5 0x123446e4b3f892e 0x15142a485051a3b) (w 0x29ee53d88489a3f 0x324a690c09d0361 0x2ffc39c4c93801a 0x5242838afa9a47)) (q (w 0x2bca693c83b1a4b 0x24143544af38a0e 0x34a60ec833a8d53 0x3fa695c5271385) (w 0x2a0a070c0e1098a 0x1fca07fc48b0c4e 0x217a262c7ff0a0a 0x23b43ad4627943a))) (q (q (w 0x14442868738943b 0x2816502833e9a5b 0x2812697c15d1369 0x281650b86dd0202) (w 0x192a698c21314c9 0x13ca699c5670ac6 0x2ca43e889f9088a 0x1c0c04d358a06)) (q (w 0xc641144d37800a 0x1400381889a73 0x34ee58d88b88313 0x34a269ec15d1149) (w 0x298c48c4d2983ba 0x44635d81109a7f 0xd4e1a982ef16a5 0xe2235dc2df1671)))) (q (q (q (w 0x172c4724d4185e6 0x2dc63c98b709a87 0x34004800f0e75 0x351e28f867e9a8b) (w 0x352648d850511e5 0x19726a5c0ef0711 0x94c5ac46318c62 0x26be4d7866e96b3)) (q (w 0x3514129815306f1 0x19fa6a6c711191e 0xa1c6494d4f8a4e 0x354e2c7899a9aa3) (w 0x1f1a6aac2011551 0x141c5254d57874e 0x35660a381ae9497 0x35324cdc3671335))) (q (q (w 0x1fe26a6c38f076e 0x356e4638859198a 0x35764278cc50fe1 0x216441d809d1ab1) (w 0x31b26acc8c711ca 0x22fc46e8851013a 0x243c5fc89189abf 0x23145fc88ca9ac3)) (q (w 0xedc1d985689ac7 0x141c4d38c709acb 0x359e2d18d64934f 0x35a61db83b315d5) (w 0x7c46b5c3b30ef5 0x2d865b08b809adb 0x1b5c15281af18fd 0x31bc47b4d6f939a)))))) (q (q (q (q (q (w 0x232c48c8921107e 0x21740a38a2098df 0x35c64658921107e 0x2d4a6b9cc711abd) (w 0x2a9a5f4c11d17d2 0xb4a553c76d04a6 0x212a6bac1ed03e2 0x1fc26bbc8bd013a)) (q (w 0x122c4d34d79857e 0x1edc63688229af7 0x1f4434f8d5f0a0e 0x35cc4164d7d8fb6) (w 0x2a0a6bfcc6d1ae7 0x51c3f04d818a26 0x20c26c1c2bf0fda 0x233c46f88eb0096))) (q (q (w 0x11ec3628d7c9b0b 0x361e21d81e49afb 0x23ca535ca6b078d 0x153c32c4d5b9ab6) (w 0x362e09c833e9b13 0x200a6c6c1011629 0x2044409880d1a26 0x3400488729b1f)) (q (w 0x2bcc41f400f801e 0x51c5894d9191ee 0x2044406809d0916 0x136c4744b139002) (w 0x108c6ac4d939022 0x15243b686d71abe 0x35ea6cac48b0cd2 0x2746ca4d7b813a)))) (q (q (q (w 0x1fb468987f29b2f 0x16740e8820a9b33 0x82e15f8601054a 0x366e47b815d1195) (w 0x232a007c8ef001d 0x363c6898d9d89b6 0x2baa6c7c7a91b26 0x136c3ef4d9f89b6)) (q (w 0x151c6c9848d0ffa 0x1ac40984da18a8a 0x324c64e41318dae 0x27746d2cb931b47) (w 0x208426d89209b4f 0x212c6bb8d729b53 0x36ae3bb8af89ae7 0x20fa6cecd9d1019))) (q (q (w 0x144c4754dad8a26 0x14145594daf9062 0x36a26d8c5490a8a 0x24826d9cda10a0a) (w 0x36cc6d84dad9b5a 0x30ae615885c9b63 0x2cb26c0cd811001 0x7b411a8241181a)) (q (w 0x342c19f4db386ae 0x151c2458d929b6b 0x36e64a98db78a8a 0x36ee46e80930fe5) (w 0x1fcc6dd82bf0549 0x36fe6a188ea9b7b 0x29926e0caf70d51 0x1eac4714dc38636))))) (q (q (q (q (w 0x371640888e90fe2 0x371e4758d430ce9 0x3cc19e86cf19a1 0x40465940f3828e) (w 0x2640aa8cd699a3 0x285c4da8493012a 0x3726467886d11be 0xba26e5c4150451)) (q (w 0x26d2174c47b0d8a 0x73a6e6c5a50cee 0xf1c16782911a8e 0x373e25887049a8f) (w 0x2d1a6e8c3a3196d 0x27433b4dd3983e 0x11e26eac1b1035a 0x11e60478497057e))) (q (q (w 0xefc1e382d1039d 0x2dca6ebc1eb03da 0x357a6ecc35b08ce 0x1db436b8d731606) (w 0x2d1c5298dd89bb7 0x37762f2829b06b6 0x171c14a8291078d 0x14146594ddf84ce)) (q (w 0x377c0078c971116 0x284c0ee833f0202 0x68a6efc29b168e 0xa3e1da83c7051e) (w 0xb3c0688293078d 0x149414781ce8527 0xf441ea82290526 0x9c26784e91282)))) (q (q (q (w 0x4ac016833f0066 0x14143b740278312 0x626007888b0e22 0xa4e3bb8ddb1b6d) (w 0x4042928189051e 0xcfc21a841f146e 0x9c50981dd1bbe 0x2d1c177861301fa)) (q (w 0x129c6ee85e50536 0xf1414c41898942 0x40414983b500ee 0xa3e14d896703be) (w 0x1b5c15282bf1b31 0x37142a4876d139a 0x357a21ac47b0d8a 0x1b5c3aa8d7f186e))) (q (q (w 0xa4c6db876d0ec2 0x72c21a476f8eee 0x7e401984cf09a2 0x16fc147812b0682) (w 0xd0c3a68c950b86 0x33b447e428f86a2 0x28de1148c9715d6 0x1d842a48db10f51)) (q (w 0x11ec36281af0d9a 0x30de0d181410396 0x30dc292846316a1 0x99e1da807704ce) (w 0x1e414b843d0b8d 0x13a45e6443d8516 0x11ec3628dc50ec2 0x14940e58db707a2))))))) (q (q (q (q (q (q (w 0x99c21e8c3709fe 0x184c19a8a37076a 0xd4407e876f051e 0x129c25081890686) (w 0x128c6ee85e5025e 0x13242c28ba28313 0x99e1ad833d147a 0xa3e2648585067d)) (q (w 0x99c5298b730cba 0x347a21ec35b0be2 0x36c426288f90f52 0x1b5c6bf45c79b42) (w 0x1514068876d0106 0x31ba3b7c4d10832 0x1b344d58761164a 0x2c625a8c7770d9e))) (q (q (w 0x363c6b98d5f02ba 0x2f36097877716a2 0x7c418f8c5d156d 0xcec2c486410c2a) (w 0x57426d8b1898bb 0x1c446e58c6f8a0a 0x1b2676c00f1116 0xa1c292819f08ae)) (q (w 0x72c1e38c370182 0x77467683b500ee 0x317417780fd004e 0x2f3425084a7025e) (w 0x128c0c4829b087a 0x20c1678af098bb 0x1b5c6c781b105d2 0x36dc1e8876d008a)))) (q (q (q (w 0x1dc61b84ff0a4a 0xd04080812b03ce 0x1d3464a8589076a 0x2baa676c35101fa) (w 0x3c445871118de 0xa8c23a8d7898df 0xa642c6824907be 0x14941e884630b5a)) (q (w 0x1b1423d83b5186e 0x1d843a5876d139a 0x10342c645ad8b8e 0x1dc1ee8791186f) (w 0x16b203cc1f300f2 0x31bc03c81cb078a 0x33b43098333066a 0x4bc62e835101fa))) (q (q (w 0x10f45e684a1094e 0x17c425181890536 0x325203cc29b0312 0x171a0c4c3510452) (w 0x10f60e5847b1296 0x73c4bc83b515f9 0x72c14945ad88f6 0x10f621e8dd68527)) (q (w 0x2d3c4ea84d105d1 0x1e46080835703d6 0x294c4a5c4c916e5 0x19723c8c791179b) (w 0xcf419f823b14a6 0xd5c6eb81cb0f22 0x31760e58dd68f23 0x1e441ab81010879))))) (q (q (q (q (w 0x1b142398d78887b 0xa9c124806d083e 0x1d844e6874b054a 0x11ec06085c70eda) (w 0xf1c62e81a1033a 0x8d44f4829b1bae 0xcfc17c81f90422 0x1e441ab843d067a)) (q (w 0x1e6251812f00f2 0x1514060c4970989 0x2d643fc419d8a92 0x6c404787f30fda) (w 0x6743b686d70d42 0x23340ae88f88343 0x17ac5e68b46887b 0x11e43fe47918536))) (q (q (w 0x36a426d8ced9232 0x4bc0d08d1f9b3a 0x367458a87a28343 0x1ddc5a88af91abf) (w 0xb540d081cb16a3 0x4bc14d85eb168e 0x1e4403c85e70946 0x1ff20d0c10100f2)) (q (w 0x36a426d87a919aa 0x37640134791825e 0x284c3cb8a5301fa 0xbe4177833f0bd6) (w 0x4bc14d81a1067a 0x1e2013c0790946 0x15643a641a18bd6 0x2d460978b508e9b)))) (q (q (q (w 0x1de1da80770345 0xd6c19a81a10e99 0x68603c85e7004e 0x57415182bf0fe5) (w 0x2734350837b034e 0x6763c8819c8e9b 0x6723a6c2530e99 0x289a3c8c4a312a6)) (q (w 0x72c6d54a278ab2 0x2c3420c84ce9aff 0x12645e84b0d808a 0x1cc06844998936) (w 0x126e4f48b0d014a 0x133c516841909d1 0x126c1f887970156 0x31bc0f982cf0932))) (q (q (w 0x1e4451382f90666 0x4bc2f381a10bd6 0xd6c1a880790946 0x13244ea4027804e) (w 0xd5c0f58b4f00f3 0x5743f640ab979a 0x6c40d6808f0fe6 0x6743b686d70343)) (q (w 0x317425181010156 0x2ae097802706ae 0x1e440ceca53041d 0x2ac19e833f0426) (w 0x9c1ab812f18ba 0x2ae1eb84e8804f 0x126e0f68b6d169d 0x2e6a3c8c3511929)))))) (q (q (q (q (q (w 0x7643b68b210dae 0x1ddc2648ba31b6e 0xf1c11d8123074a 0x17946198b7d0946) (w 0x4040188c0d0bce 0xbdc6e88791067a 0xd6c1338b468f2f 0x4ac0ef426785ee)) (q (w 0xe8c660838901ce 0x2d2413386410ad2 0x1562133c2f70f2e 0x2b6c1ad8b630b12) (w 0x1e5c13382f7067a 0xcf42648ba284cf 0xd5c5a7823b16ea 0xbdc3cb8b4904ce))) (q (q (w 0x9e097829b004e 0xb4c0e783b1156d 0x17945a349d583e2 0x3cc4184a278536) (w 0x32ec45e88eb1b5e 0xc7c0e58c19056e 0x1614596865d13aa 0xd6c14d8b470bd6)) (q (w 0x29da079ca3d03f2 0x1cec516c513028e 0x2db643589b10e8a 0x404013812f01e5) (w 0xc0418c894a81e7 0x3ce01380f301d2 0x2baa4a5c47b142d 0x3425bac88b1b82)))) (q (q (q (w 0x79c039843b1306 0x152401b84ff0902 0x1afc3b081371b6e 0x375409786d10d9a) (w 0x260e5ba82cf0396 0x4bc5cdc5a51b25 0x2f344c18292979b 0xa4e09785e71296)) (q (w 0xa4a4c1c9770341 0x4ac513834306a2 0x3cc08080270246 0x289e6b889188527) (w 0x367a5e8c1cb1b99 0xa6c4ea82e90b5a 0x169447045ad825e 0x4045e885ac98df))) (q (q (w 0x2d1c2f581f901e6 0x1ffa2d6c29b0676 0x23c3fd87fd15ee 0x4bc68f4c958362) (w 0x32ec4bb8c949977 0x103c0684c958202 0x1cc4aa848108fe 0x72c5b68439014a)) (q (w 0x103e5ba8d7f059e 0x1c0e48c8a630e05 0x36a426d8937123a 0x4ac5e885eb081e) (w 0xd0c1a88c950246 0x4bc14d82930b5a 0xa4e0798101004e 0x2f34207cb271b5d))))) (q (q (q (q (w 0x375436687611b6e 0x27540e585e7025e 0x3cc080812f0536 0xa4c01380e90602) (w 0x10e4266847e8b5b 0x4ac5b68dcd16a2 0x275406780cb0396 0xc0418d8ab70b5a)) (q (w 0x3cc14980e90672 0x9c097829b0202 0xd6c3c08b2c8197 0x33c2c28d0a819f) (w 0xd6c50d833d067e 0x22f46ae88dc819f 0x2bac26d8b7481e7 0x2484025883e8527))) (q (q (w 0x232c46d8885120e 0x309407883408b5b 0x36ba531c0270196 0x103c2a24b278916) (w 0x35dc0e98d84881f 0x2d4615282a1013a 0x2d4437e868b081d 0xc541e381cb056e)) (q (w 0xd444ea833d05aa 0x1b144aa4b6d8536 0x36b4027883e96eb 0x232c46d88851242) (w 0x19a604e8668809f 0x19a44738af711d5 0x13f420f840f009e 0x3140e58aa10a5a)))) (q (q (q (w 0xc0419e834316ea 0x13a42f383d116da 0x133c26884b70952 0x179450980070066) (w 0x33c14d8a6303f2 0x13e09780270196 0x33c0278cbb16e9 0x36b2296c0270196)) (q (w 0x254c6db840f09b6 0x4bc06580cf0396 0x14b62f5852d004e 0xcf419f89d51571) (w 0x232c676892093ab 0x254424b889894c7 0x27541a18a6312aa 0x4bc06580cf1976))) (q (q (w 0x14b414d804f004e 0x1c42898ad493ab 0x1f5c49e89510ca2 0x1c44a2883894c7) (w 0x2334129891a80e3 0x1a6c49e80710a26 0x254c2d685450fae 0x13441e381cb056e)) (q (w 0xcc18084cf062a 0xb540fc8a13000e 0x1c614d833d067e 0x298e2a28a631b59) (w 0x51c6d68a771231 0x36746d484db0f46 0xd0c0e5895314c6 0x13c29689d500e2))))))))) (q (q (q (q (q (q (q (q (w 0x9c09780cb019e 0x22f46e488ea809f 0x254c2a285490916 0x2474381891280e3) (w 0xfdc1f340cb9242 0x13f441f87410a32 0x23dc0a0814718c2 0x344c0d78475020e)) (q (w 0x1d8436b874b0362 0x19a42a4841f0eda 0x242446d809d0916 0x335c47540cf910a) (w 0x124c46f886d119e 0x8644f4452d8916 0x33c4744703984a 0x15c0d740cf9196))) (q (q (w 0x2f8447449d5854e 0x1a7c4e689d494ef 0x275604a87db0dba 0x2334464834315ed) (w 0x6bc0fc8159067e 0x1a7c296809513aa 0x255457c8103020e 0x1c653b80710fb6)) (q (w 0x1f246128033046d 0x29de26884cf13ab 0x252a550c1ed1a61 0x3622038c0710202) (w 0x1fec3ff87ed0b96 0x1e144be894b8ff2 0x1f6c594895d0d16 0xb2c03885e712aa)))) (q (q (q (w 0x2a840f7812f18ba 0xd5c01381ed14ca 0x1f2411b4071809e 0x1ff40478a170202) (w 0x2994108823b1746 0xd5c55081ed0536 0x136c1ab8c5d09a2 0x9c097804f00e2)) (q (w 0x1c62d288e8809f 0x28e255cc2eb1691 0x2cb25a4cb93183e 0x17941ad8ab90b0a) (w 0xba45a48a3d16db 0xd6c50d829b0202 0xd6c5b6833e979b 0x32542f58bcc992b))) (q (q (w 0x307c6134bcd8536 0x277c5664c959726 0x2ae4566cc950676 0x103a637c29b18de) (w 0xe8c0e5838910f6 0xd0c1a883350526 0xba4095812318de 0x13c2f28bcd0202)) (q (w 0xe94023487b804e 0x1b142a481cf0eda 0x2f84470404788f6 0xcfc0fc8047192a) (w 0x9142c64c6f867a 0x98c4f483f317e6 0xe241c582f50666 0x1b5c0d78141048b))))) (q (q (q (q (w 0x11ec36285490eda 0x103a65dc3a30aaa 0x32ec0e5895392a6 0x31bc1a183510526) (w 0x13c5e685e510f6 0x325a43dc12f004e 0x22342ef4bcd97c2 0x21ee2f5887a9977)) (q (w 0xd6c50d8b491479 0x286c6da8b469693 0x105c6114cd786b6 0xbac59685ab07a6) (w 0x23f2611c35b168e 0x2bac5c98b89128a 0x22644a24ced85d6 0x325268fc7fd12ba))) (q (q (w 0x308c5a38ced03e6 0xd0c0e58a6299db 0x1ed43ed868b19da 0x347a531cc23129a) (w 0x1a2c3da8a6312fa 0x308c4aa87db129a 0x13c013887b0536 0x16946d78af890f7)) (q (w 0xba416883c7074a 0x320408085eb14c7 0x33b61ab81ef03d6 0x13f422d843900fd) (w 0x120427f877701a2 0x285c4aa8af90106 0xdfc08081cf12a6 0x91c19f8a3d074a)))) (q (q (q (w 0x36cc59682cb1832 0xd5c0f781eb03da 0x4045314d3199da 0x41c2964d5d86ae) (w 0x298c4aa8af90206 0x84417a89e90092 0xd5c6ae833f067a 0x342296c04f10f6)) (q (w 0x10b40f2807f004a 0x1ddc27e87c90872 0x347c16883c7074a 0x285c0a08083011e) (w 0xd5c0f58101136a 0x2be427f89550902 0x1fe14d894d0f6a 0xe941bf86e10eed))) (q (q (w 0x8d417a89e9078e 0x1fc19f833d0422 0x34c42968af909fe 0x13c43d835719da) (w 0x1cba03fc12f004e 0x11dc23a844500b2 0x41c0d784cf07be 0x1c404e81010206)) (q (w 0x136426a84d11b26 0x241c44288db025e 0x2ae45d2407189b6 0x17941ad865f0536) (w 0x2fac27e452d89a2 0x1b4c3d481690ea6 0x6c427f85051b5a 0x2746d4836b1966)))))) (q (q (q (q (q (w 0x12944f441698916 0x14140af87a90092 0x1d840d78db70a26 0x11d43a8874b0dae) (w 0x40c08384cf07be 0x27424581690202 0x236c4428d931852 0x9c097852d1b52)) (q (w 0x136c268804f06d6 0xfbc267487b80fe 0x21ee2f5887a94c7 0x16042ff84910cad) (w 0x172c2dc829f053a 0x179c48c4beb8a9e 0x285c04c8beb19db 0x25343c989070202))) (q (q (w 0x1f5c3bc8b290f0a 0x153c6764beb88d2 0xfc44b382d50c1a 0x29240388beb099e) (w 0x1f6c594869f0e9e 0x308c6d48937123a 0x9c097829b10f6 0x136426a84d1009e)) (q (w 0x23a243dc07f09b6 0x40409581690bd6 0x7ac2688c3f1902 0x197a0b4c35703de) (w 0xd5c0f684d1174a 0x7e44b28cec9abb 0x2fac267833f07be 0x1f6c34f874f00e2)))) (q (q (q (w 0x35746d48937123a 0x136c43d835702d2 0x1fc26884d509b2 0x9e0978027009e) (w 0x13e114800912cd 0x1c60cf84f91a6d 0x1fe00680091729 0x5a618083b31519)) (q (w 0xcfa43dc1010b49 0xa3c4ed4a8d8992 0x2bcc418428f9936 0x128c5cac48b11ba) (w 0x375436687610a92 0x17ac08082e90396 0x33b6211866897d7 0xf5404583b70451))) (q (q (w 0x128452984e907a2 0xbbc109858b099e 0xa3c5f5833d067e 0x33c4472408b8bca) (w 0x13fc245867f117a 0x1e143b085450a92 0x72c6ea86cf0d9a 0x23722c5c2e90a9a)) (q (w 0x6b404e8d7702ba 0x163c19b4beb8362 0x185c26484cd0ca6 0x179414d858b0cfa) (w 0x13fc368893d0686 0x2fac36687610a8a 0xedc65343378202 0x270c19b858b8772))))) (q (q (q (q (w 0x1b343b0854509fe 0x17ac08084a317d6 0xcde045835706a2 0x1dc3b681411add) (w 0x1b140e7847b0a92 0x2374283883080ef 0x3443b780831b2a 0xf1414b80770396)) (q (w 0x3ca03bc3b70cfe 0x1d2c6de8d5b0f7a 0x1b1423d89cd0dae 0x15140e5876d0ec2) (w 0x3403b84ff0a4e 0x13a44a0856f07a2 0x7643ba8b0d0c2a 0xd040fc82190b12))) (q (q (w 0x128c1ab85eb0bca 0x129c1a884a101fa 0xee46cb407786b6 0x30da079c77b192e) (w 0x19ec23183dd07d6 0x3cc0f983b70cfa 0x1dc199861314a6 0x33c19b84a10946)) (q (w 0x22c1a8835b06ae 0x4bc2b885e50bd6 0xedc6a34077804e 0x33e57a877a8117) (w 0x23c2079c4c913b5 0x1c1214bc83915e6 0x164469984b11256 0x1de42488493168a)))) (q (q (q (w 0x25343eb89550f6a 0x72c6c8829715f2 0x199425180f31306 0x19fa199c1010c06) (w 0x19fa19bcd650b7e 0x10741ee85d90b16 0xcdc44184c9099a 0xdc27f84811386)) (q (w 0x1d8409b85450a92 0x2fac36886cd0d7e 0x40414d85f10946 0x25446c843378b52) (w 0x185c25189830396 0xcdc2f385590c2a 0xd441ad8357066a 0x9c08083330686))) (q (q (w 0xedc626433380ee 0x162e4bb8bea866f 0x23a447b8d7b107d 0x20c45878a4a8c27) (w 0x124445e886d11ba 0x40c08389550916 0xf1c02483b90b16 0x2f34108823513d2)) (q (w 0x16bc2518a53066e 0x1dc013829b0be2 0xcf417c82ef067e 0x18b410742118666) (w 0xf442208ac88b17 0xfc403784e91282 0x17c5634653800a 0x126405280d100ea))))))) (q (q (q (q (q (q (w 0xf1c1dc81ce80bf 0x7bc11c823500be 0x162c32989e91426 0x8442f384a30942) (w 0xa6c19e833f05f2 0xccc03b8027025e 0x176c0e58d4e80eb 0xf441ea804f076e)) (q (w 0xcc21a806f09d2 0xd044b381f9000a 0x84614d85f10946 0x84451b8a53066d) (w 0xd44199812f0942 0x9c14d85f106ae 0x1dc03a834306b6 0x10d62c889688423))) (q (q (w 0x12661a0865312cd 0x232c46287ab0fd9 0x356c3b6874d0e0b 0x13fc4bb89830a8a) (w 0x1d361dc867d0396 0xedc11483d91a55 0xb54529874d1466 0x179c25084a30932)) (q (w 0xd441ad83570422 0x1dc19980750686 0x1d6013812f0536 0x40403bc775067d) (w 0xa3c6c9809d142e 0x2762108c5eb09a2 0x1a1425083eb08a6 0x4040818107099e)))) (q (q (q (w 0x2740f38a170092 0x364c5758c29094e 0x242446d8885120e 0x8441a8835b06ae) (w 0x1354268812f0bd6 0x2e6a108c4db09b2 0xcce08084d113b6 0x2bac65985db1451)) (q (w 0xd6c1ab8d931ad2 0xa6c2f8833306a2 0x8d41e343338202 0xb541c7833b168e) (w 0x1b3c4d58b5906f2 0x128c3d4815d1606 0x276c6ce8d3f1232 0x179c08084d10536))) (q (q (w 0x140c396872488a7 0x113c2788307073e 0x26ac4fc8b5906f2 0x1ea40ae8b030d9e) (w 0x246457584a304ee 0x367446d89071a7e 0x3444229835b06ae 0x40419985e70ab2)) (q (w 0x363a199c6650536 0x122c25183df13fe 0x114e6c984cf013a 0x114a392c4d113b6) (w 0x114e268872506b6 0x8d4662805f0ff9 0x264c39f8a130d3e 0x2d641f483f10e3e))))) (q (q (q (q (w 0xbe43d484cf0942 0x128c6ce891905aa 0x276c20a833d067e 0x114c2f384d10536) (w 0xf7452987a080bf 0x12841f484a30932 0x24246b48aeb099e 0x344402f835b06ae)) (q (w 0xccc22985e70ab2 0x135426c84db0422 0x4bc14d807509a2 0x161468c405f804e) (w 0xba203acba30cbe 0x8462f5810117a2 0x1b343b08b950a91 0xbe61748beb0396))) (q (q (w 0xecc2f084b90d01 0xc0444684a903e2 0x2ada199c0f114a6 0x294c18083b3019e) (w 0x84402f833d01e2 0x323a340c0270bca 0x1c9664b800f19da 0xedc396cc350cf9)) (q (w 0x1dd427483d5001a 0x127c61287030c7a 0x28443964703894a 0x179419983410eea) (w 0xd5c3818725076e 0x4bc340835106b6 0x84401385e500be 0x134403a42118bd6)))) (q (q (q (w 0x6c468381ae8d03 0x1bf4210869f0e72 0xf1c15b89871346 0x34fc48c809d0916) (w 0x35a446d8885120e 0x2a843408d9d1b26 0x135414d85e5025e 0x363a210c4db09b2)) (q (w 0x364c04e87a913fa 0x1cb625d863c8e07 0xfac5c5474d8cfa 0x1d3427f85171966) (w 0x242448c848b0e06 0xd6c1ab8d931ad2 0x1794097842106a2 0x8442f584db09a2))) (q (q (w 0x342108c05f004e 0x361c27e806100ba 0x2d1c11c823503b2 0x13fc24081690676) (w 0x1b343b085450a92 0xba417c81cb1baa 0xa6c080812b0246 0x1f2461a816880bb)) (q (w 0x17614d805d067a 0xcda17cc29b0be2 0x10861db85db0c76 0xd6c1ab8bcd0be2) (w 0xbe614d82f906a2 0x284c5a380070601 0x197c31b8a650476 0x1d3c5b7463b9746)))))) (q (q (q (q (q (w 0x169424587db0202 0x1c0e2688d93013a 0x1344381835b0c75 0x9c097829b05f2) (w 0x18ea17cc21100be 0x67419f47038992 0xa6c381819d867a 0x13f421c81d88e07)) (q (w 0x26d40b481410676 0x1dbe080812b0246 0x1dbc19e87c902d1 0x31845ff882c82d3) (w 0x24b449584b10e72 0x34cc2498591168a 0x72c04c8d91052e 0x1ed44c189b5142e))) (q (q (w 0x112c3eb8779129a 0x22fa3b7c95515f2 0xccc19e47a18f6e 0x13fc0b4876f0202) (w 0x1c0c14d85e715f2 0x16f422488868667 0x153c3c28a490cb2 0x241c69f89191652)) (q (w 0x367449b891d11b6 0x136c31d87038bce 0xccc26884d509b2 0xcce14d8665025e) (w 0x26dc26684c91469 0x26d409b8141006e 0xde3ed86c10202 0xdc02783b70e99)))) (q (q (q (w 0x10d414b40379386 0xa5e4c181cb1b22 0x20da3a6c4ff0cf9 0xedc027800f1a4a) (w 0x404396874d0772 0x120427f8037052e 0xd0c14d895515f2 0xd6c1ab85a906a2)) (q (w 0x136c381400f8666 0xd6c00784d509b2 0x17c10882f90666 0x9c332812f0536) (w 0x86460081d8801f 0x1b5c0d6810115b6 0x2e0427f85450eda 0x50414d85e51916))) (q (q (w 0x308417b838900ce 0xc40ed4037874e 0x344464987c906ae 0x27742f88dd10b86) (w 0x308417b838900ce 0x30a439f405f874e 0x227426884db094e 0xa6c02f8c8b006e)) (q (w 0x308417b838900ce 0x1c40ed4037874e 0xa343e480719702 0xdc2f385eb04e6) (w 0xbdc610838900ce 0x9c00783a70536 0xba41688acc806f 0x2ae4080812b0246))))) (q (q (q (q (w 0x12a2108c29b0bca 0x320419e8d4705ea 0x306406786350422 0x17941d389dd06b6) (w 0xe1c63a8bee8423 0x1f1c14bcc73051a 0x2ae41d3821105f3 0x2e02108c29b0bca)) (q (w 0xa1c14883ab033e 0x2d24199cb93039e 0x30fc5d18585147a 0xeae1d389dd1832) (w 0x2ae410884d105f2 0x8461d3829b0bca 0xcfc60f81f9008d 0x87c5664047867a))) (q (q (w 0x4ac09182d1183e 0x87e023810105d2 0x277414d835b1832 0xb446e94585874e) (w 0xa6c10f89988b53 0x369210fc3a713ba 0x1c8410f835106ae 0xe9c4ee829b0be2)) (q (w 0x30122c2c2110b0a 0x2e4c0e78be5033e 0x2e8c1208b47183e 0xe9c4ee835b1832) (w 0xcfc11a8b928b87 0xe9c4ee8999067a 0x13e1ab804e8c6b 0x1c8443d863506a2)))) (q (q (q (w 0x13442f885c31b26 0x4bc14d82110b0a 0x9c00783a713ba 0x2b341994585806e) (w 0x30641ad89dd168e 0x27745dd4333874e 0x20c50b4703874e 0xc8c22c847f0e43)) (q (w 0x132c3818b810bc2 0x9040e78ba309c6 0x48c19981eb05a2 0x2ae42f581010256) (w 0xc8e1d38c190bce 0x73c0618bbb1701 0x18d460f8d470522 0xd6c60c8323067a))) (q (q (w 0x2ae417c83a713ba 0xdc14d83a70bce 0x9c2c2800f025e 0x25545bd8af8801f) (w 0x9e007884f10be 0xde0078bbf109d 0x208c0e58c7f0775 0x163c42f80370a26)) (q (w 0x136c42e8ba30916 0x3c427802709a2 0x1f8a01bc5eb004f 0x1512199cc7f165e) (w 0xb542898399154e 0x31740e58b471046 0x4bc14d85cb0666 0x3c1ad884b10be)))))))) (q (q (q (q (q (q (w 0x9c0078a0d006e 0x1f8c24b83ba8667 0x13445d1858f18fe 0x2d1a2c2c00f0666) (w 0x161462e870394a6 0xccc268865f0bd6 0x9c097829b06b6 0x331c15d81e28667)) (q (w 0x124c3c9834f131a 0x25344b486250cce 0x16445a2895515f2 0x210c42685eb10ae) (w 0x217426d885f10a6 0x9e00780270666 0x2622199c35b051d 0x161614d8c7f08f6))) (q (q (w 0x138c1d9863719fd 0x215404580750e36 0x1d61ad83331542 0x108c2838ca909e5) (w 0x72c411807510a2 0x1d844e687550b0a 0x213c24585490eda 0x9c2f288591096)) (q (w 0x1a042f5800f025e 0x1d61ad80270666 0x162c045c0f3067d 0x2b84050433386b6) (w 0x94c32c85c90bee 0x213c2f388591412 0x2ca424584ff0f0a 0x13444aa8af90dba)))) (q (q (q (w 0x1d442b83330c76 0x3c425829b06b6 0x136c4aa4075804e 0x213c245807510ba) (w 0x31e2199c00f0bd6 0x124c6e745f78916 0x2be45a287b50922 0x1a062c8894d12aa)) (q (w 0x136c3328853109a 0xccc42b80270c06 0x9e007807510ba 0x92c15d83950141) (w 0x1ccc0e581e31046 0x186c30e87e3069e 0x2d144be849312d2 0x255457c844b0b22))) (q (q (w 0x136c4298843109a 0x216c4a687610dba 0xccc42b884b004e 0x9e007807510ba) (w 0x215c01383430869 0x1d442e84db0666 0x39c5f84027801e 0x320c1c48387067a)) (q (w 0x255203ac2f70062 0xd3e00783338bee 0x189c55c849f0c7d 0x17de30b885f0cde) (w 0x1f2c3cc8bc118f1 0x197c2c785cb0bee 0x134426d885d1746 0xa6c2f28859069e))))) (q (q (q (q (w 0x3c013807510be 0x208c0e5895e869f 0x1a2c57c85490a26 0x320c60c45f78fb6) (w 0x21745d18c230482 0xd3c2fb84d109b6 0x217c013829b00ea 0x15645b1434f801e)) (q (w 0x2bdc42d85f7996e 0x21741d184db006e 0xd441ad83570e36 0x3c42f834f0686) (w 0x84c6234037804e 0x11c265858d0672 0x31f41d584d10caa 0x17ac55c80cf0aaa))) (q (q (w 0xe9c4cc88550bca 0x4bc013803700ea 0x306a023c00f0536 0x2e045f387e30522) (w 0x2be44aa84ff092e 0x16a43f1434f9332 0xd3c42e85910dd2 0xdc4cc82b710aa)) (q (w 0x11c42b829b004e 0x185c618434f801e 0x21742e1865f1412 0x215c1a784d109b6) (w 0xa6c03a885b008e 0xdc013800f025e 0xa340778070804f 0xbdc6608c210712)))) (q (q (q (w 0x10d442b4037874e 0xd6c42e84db0666 0x3e00780270686 0x28b4013c1cb1001) (w 0x11e40d84790fbe 0x25f2038c80d1042 0x1fe40a3808f1686 0x1f8203ac8c71076)) (q (w 0x172c59787ed145a 0xcf436b8d8c8667 0x12c2a282d50eda 0x23fc0e4883b0a26) (w 0x231c48d88d710fa 0x1fb44f987e0869f 0xcce19982bf1b06 0x51c04782bf0565))) (q (q (w 0xccc46688410ffe 0x19743078aca8567 0x30fc2d1833f147a 0x179402343ab8426) (w 0x11e007880d1042 0xccc4e689871199 0x103c23d80750eda 0xf1c0e682b70bd6)) (q (w 0x35ca199c5e50392 0x2d4c16a85eb1a12 0x15143b686d70d42 0xd3c1c781c90eee) (w 0x128c2f280470666 0x25f415f89e68667 0xa44169440f811e 0x163602587e08997)))))) (q (q (q (q (q (w 0x168e4168149117d 0x1f8441d8d151059 0x1b7457c89cd0a26 0x1ffc0fc840e8b87) (w 0xadc6ba85c314ca 0xacc1a745c38536 0x7242e183c7071e 0x1c40e6800f00e2)) (q (w 0xace19985e5001e 0x2882199c08f1a35 0x82a1a7c6cf1356 0x94406c801f803e) (w 0xccc0d78a17054a 0xc940478497057e 0x1a7c4a687930ae2 0x82e36e89cd0fb6))) (q (q (w 0x30622e1c1cb0fbd 0x1ff2307cd75063e 0x4fa32acdad167e 0xc061808043062e) (w 0x208440d84790fbd 0x10c5f44317901a 0x128410983eb0392 0x474614833f099e)) (q (w 0x11a23cc4d1062e 0xacc0078479039a 0x3c418040478bca 0x2d4c61484cf07d6) (w 0x2a842688317023a 0xc040e680708603 0x3c15985e5008e 0x1c624b8954808f)))) (q (q (q (w 0xace15f896f0939 0x13445d1858f0775 0x1f7c24b82bf00e2 0x360c5a84071801e) (w 0xcfc0d782d503f2 0x4044e686d7067a 0xba62a482e90eda 0xc06362847b0392)) (q (w 0xc0426887030cbd 0x11c038829b0bce 0x9041df8c1888f3 0x19b40e4847903d6) (w 0x179c18084d11746 0xb2c532430180e2 0x4e45b944799436 0x11e40f6860f19ae))) (q (q (w 0x11c14d80710602 0xb54025802680e3 0x20344108c5d168e 0x73440a8805101e) (w 0x11c007829b00e2 0x1c62c88a7c804f 0x2064180c94d0f26 0x3c40f87df0c1f)) (q (w 0xcc07882368cdb 0x4745a984cf067e 0x284a337c4d1046f 0x724336470387e2) (w 0xba23a6c047004e 0x1d342f3847b0d8a 0xcfc0198a1285d3 0x1dbe268811d099e))))) (q (q (q (q (w 0xcfc250823917d1 0x13443b787bd823a 0x19b414d874d05d2 0xba23a6c047004e) (w 0x19b414d874d0cde 0x2c52013c047004e 0x2054400804b12f6 0x72c174c80f100a)) (q (w 0x203441087db0d3e 0xeea336c027001e 0x73433643bb8b22 0x51c1a74027804e) (w 0x170a174c80105d2 0x1b7434f89cd0666 0x206c12982e90fb6 0x9c007880d1042))) (q (q (w 0xba62e5898c804f 0x1fe21a7c7ff0ff2 0x9a2e1c7ed0d32 0x12c41c466d8392) (w 0x245443c88d511f6 0x294c32f466f918a 0xa6c0138b4709ce 0x16343f6474d808e)) (q (w 0x24b449587f50ffe 0x1e4c3bc859100e2 0x1d342d6894d0fae 0xa6c5a382d50cde) (w 0x29aa023c0470cda 0x11c0f681eb077e 0x9c0e6866d004e 0x243c30c826e804f)))) (q (w 0x161a023c9151222 0x1d84533426f89ce 0x217c0078803129a 0x72c18b4027804e) (w 0x9c1ac88030bca 0x317801e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,824245599536013337),(8,657604719695413264),(15,275397879692077958039271749543023013045769365102903306),(19,76169189653280005313773615),(22,101167351849095),(24,1094477526137757831),(27,9335146978823103684766),(31,1188999232510689289),(32,95),(35,940910601112802831001526779964),(37,309515235402071392051897032733),(39,569521333669112525288623145110),(46,23112693350367568988693811890353522158636884156447),(47,76473524244186294685982894),(55,118760544723082),(56,1657391190238421009),(58,4746544408102525145362928893288479),(59,1040450273527914646),(60,9187573024583421583511),(61,41875428456208466523339295935941443722),(63,1026919682631073959),(64,76473192009122789901680778),(67,120410080493661),(69,9335174031207260676262),(70,82209907568657337390530567),(80,1072111691360620170398830813226),(84,788223404620783751),(85,1117012018358452376),(86,932325396946477086),(93,932332543839166510),(96,1135026962529230929),(97,1121529362753642697),(101,5111781311528352694292798984093790),(102,55617339958287229447651463),(103,1139544861848338609),(105,4612095889977903407126),(111,15975105562108967944211),(112,1103480875222524053),(113,116560246309013),(118,103366643761299),(121,1139547611231355031),(123,35063091988392191935791142),(127,57180779307056),(136,14462490561363849658374),(137,842274297670213779),(138,94018513068170),(140,981870484633411611),(143,828762947421692051),(146,5111736728760132059917142681968796),(152,8782516118010110126727959729545230),(157,76169189653278356785127580),(158,6288294749438710112992674367979542),(166,85837127803408787347546131),(175,1825580289944514897476308764278790),(176,2089335797133173826439968242941962),(180,2821373699165070847046341602766908894466523167),(193,4422065477593258662771390460035211),(194,125903880405126),(196,76171292780263892996948136),(204,282270278373146871828672757766),(206,9187514478888582832278),(208,708167595791243879978815971350),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,194621209362531),(257,11437499272096421175334),(259,7261830578286269596016752739024902),(260,10847144907794660253702),(261,38385190794779145590233114176995450897),(263,1121530463070388391),(264,344405969156608924993846174456798326939679),(267,9187577528183787217063),(269,10067058759),(270,11585118260682304167978),(271,2821357361623105248465369898894201461622038559),(272,100615380688935),(276,1026919683100868776),(280,202326044966960),(281,127243279689435022388150280),(283,599232500218583104769291042969),(286,833266548257185912),(287,837748699420827695),(289,981872140075745370),(290,4685796224167706297253756023292054),(298,2170465435547780508135207559380998),(300,10994520702001000833034),(301,10994736874783114616842),(302,10994736881380184383498),(307,5111768915503348000681904252370975),(311,1121523313157791897),(312,1053944579064430763),(313,1053937981860438154),(314,579413066993516285054074077322),(322,1135043460169924701),(327,9335174031210414801079),(329,5111781311526360184714158991147033),(331,76473708765660331705270445),(345,468426043595022353),(357,623997044361362754161677336743),(369,616564265231168433071331786774),(370,14757656497436332810258),(371,11289920813158069854226),(372,13577366654731286274096),(380,76473708765685620539875508),(381,1094477525801844870),(382,837769598330101906),(383,1089971177462849682),(384,544992186069278737),(392,126034796609696959604080660),(395,623991602128927444407715348527),(397,103916131229862),(401,344407131744280363376844169654843753611295),(409,6125995857622615339517438234714129),(411,139104597401773),(423,911200039874400415333539512336),(425,133602945179801),(442,52174511276858908223245567086349860904),(457,9335174031210683580598),(468,1139547610761617589),(469,9187573050422750273705),(470,76473487157030168680571050),(477,544992186069549104),(478,1950085030084952078),(481,102816216858778),(487,14794739153262386675778),(498,1468216364308684806),(499,1468229558448218118),(506,73148498570862451714801864),(515,1558314196654088221),(517,14027399318),(518,15638012054),(519,3468384228465677950993),(520,139104597409979),(521,128108541386920),(522,15369437304),(525,1049431082355728518),(528,9335169527061300019373),(531,12175256455500821782538),(532,262473514573395310948597170186),(533,12175328519691929477130),(538,544992186069614648),(542,9298140900131283918875),(551,1558297154224087069),(553,2821375056306164852372430256390075900475334687),(558,711647911263723535),(559,29922832695026112912244742),(560,15369625702),(563,9187577553474836431016),(568,100949253964441708053258310),(572,623997044361362731071933178036),(573,927828394320977935),(588,337598992569941679322668886115013115445398),(589,76171477315285562537951401),(590,1657381842778980369),(599,931043344219167655751412285492),(609,5111783788315420777692592915284168),(610,1135026962529230864),(613,1067450430144184464),(622,297135835857880420980431011864),(623,136904500256972),(624,125358889861273),(626,423364206314962958),(635,842274297401966763),(651,1139536064883155144),(652,1026942225773822109),(654,127008089825415),(660,138553297944732),(661,136905573990589),(662,623997044361367235221248483375),(667,1288079525166702606),(669,4464575987180556722193),(670,623997044361362754163825082568),(673,4746623651378161906593047882711087),(677,59380607942735),(680,194620672491619),(681,194621209395299),(682,16242262243),(683,9335174031210683621558),(684,15705358563),(685,16242229475),(686,16645005491),(692,124806650757288),(693,16711983320),(698,229255959961650),(706,747778050270980282774664372254),(709,9335174031210347692199),(715,2454431560583041301546289728946210),(716,1053937981860438171),(719,2434149150677748454006948261855266),(721,8043618171433854951451),(722,423381798836494358),(723,136905573867689),(724,569521333742904006832557506705),(725,128108541313192),(737,579412158749255713491442327568),(739,871585959134110393705593700446),(744,14020088509751536091181),(747,2515288693821595332952751874785324),(751,138554371817676),(752,130307833036972),(753,138554371571884),(763,5111781311830436386093232746324141),(770,3800452647788931833870),(775,69518842983026820361945105),(777,614084153543478799527198449695),(787,1135026963468754974),(788,13724936101522781667380),(789,13724936103172250435636),(792,1121529913448792245),(794,9334894775594703487126),(796,1121515068766748853),(797,5132066197011935298474312245633198),(798,1117027414004367540),(799,1135041812513849524),(800,9298276039463032750258),(809,614088989689731365225714876551),(810,9298275991628773523550),(811,30226244894692669781499910),(812,13355929156955920621615),(820,396360202884341791),(827,7600896314770914394139),(832,307045703955139225256804941890),(833,3473502),(834,14351864145614343323654),(835,1585335794620104733),(836,14499438098204019736582),(837,3514721),(838,14647012050793696149510),(839,183623744045070),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3948026603128125538351),(845,423364756406353958),(846,9187577553475574890696),(847,3514655),(848,3547451),(849,163425616307353245215308726278),(852,1089970077414260850),(854,3481873),(855,3514641),(856,3547409),(857,14315123789751604543522),(858,14647165183078376472610),(861,4243174508307478405146),(863,3449113),(864,3514649),(865,3547417),(866,13825605713),(867,16242155675),(868,203426093752370),(869,3547421),(870,3383583),(874,136905573728409),(875,3547423),(876,851282596369686674),(877,14499591248083033849922),(878,3539038),(879,3187043),(880,990912328437547147),(883,3350823),(884,468426044199010321),(885,3186987),(886,139104597278893),(889,76473745605103084304244904),(890,3383599),(892,139100771164253),(893,1026919682966675591),(895,8929206008213478195335),(897,8486434628442344718503),(898,614087779583013822974745051161),(900,3219787),(901,8412526043962652614802),(903,423369154989801494),(904,837768498281513018),(906,3547447),(907,986391134678106271),(908,128108541313191),(909,810742502202261534),(912,78621389873174),(914,4746623651377940617734951545462815),(916,3350845),(917,711649014735487006),(918,136355885498548),(919,2028448957264014187361744988487686),(920,500916249595990120877827675837286534676546),(921,14942313105852063088706),(922,1035908187906162790),(923,1089951383434608754),(924,15052993570294320398402),(925,702641815480746012),(927,1116972981198831736),(929,3187019),(930,1053922586415644778),(933,3383631),(935,3514703),(937,3481935),(938,3383643),(939,2842911),(940,3514715),(941,2515266406971510306941989988876316),(943,423381797762711569),(946,2892057),(948,3023201),(949,1139513522478481561),(954,127008089890966),(955,138553096110173),(956,3449191),(957,1139544861848338604),(958,1139544861848338603),(959,14905509701243808317480),(960,9187523484988258820246),(961,3383659),(962,3416427),(963,1103514961828012178),(964,7505387898412236316570225952514146),(965,2974049),(968,9298253489576172994732),(970,130307833036971),(971,5111768930010605450545739206475807),(972,3481969),(973,11585118278274758623261),(974,202317388111945),(975,1139539362880913579),(976,981886983817895994),(977,1116978479696125980),(978,8929206030203710750855),(979,1670892643272114214),(980,1117012564556595289),(981,4464575988280135458833),(985,1425454),(987,837755298839748666),(988,282281160255261575416230772770),(989,2842718),(990,73450213363791512982487193),(992,58830046847055),(993,4237642504136466479389822913818292476390613026),(995,76473708765685620539818156),(998,102265252167696),(1000,6308986960),(1001,1139547610359202005),(1002,4612231017210527318076),(1003,3440734),(1004,539798683541831705747122258066),(1005,3506270),(1006,8633918497494601515146),(1011,716152614362857488),(1012,96217939001479),(1027,684627416971264024),(1028,986391134476787871),(1043,936862535503691847),(1044,824246152782233734),(1058,563008783602286640),(1059,1139547609419415733),(1072,133055538471058),(1073,986391685037899935),(1075,819735405792378934),(1077,837749804301860922),(1079,927821796849270862),(1081,981864992377716826),(1083,73146948904731627220058258),(1087,6604650535400697315462),(1089,133605831123122),(1093,1135006073687965820),(1094,133055538372754),(1095,9298248997517256466510),(1097,98416425255046),(1099,28411823044005510452027406),(1100,9298248963432396005392),(1101,73146911988722732079726738),(1102,1139547611231781052),(1104,8486321992267675230262),(1105,1855549574715605080),(1169,13429788191944845393964),(1170,136904768684185),(1171,1504246261309063238),(1172,183623744045126),(1173,196819561537603),(1174,196819561537571),(1175,6715263404610951700495),(1176,11142049619144025038865),(1177,3383655),(1178,1053929182612791326),(1179,1117019161626460249),(1180,1035911485299957849),(1181,6420237140058287759494),(1182,3449209),(1183,3088753),(1185,4464575988281746325529),(1186,1693419988130259032),(1187,8486484160886587252763),(1188,2892063),(1189,7342856271450350525787717704736784),(1190,3383390),(1191,4464598506277735440401),(1192,544999332895195192),(1193,1135020366264778840),(1194,6308954192),(1195,6457072074813548388382),(1196,8412701700842472407194),(1197,1139547611231649980),(1198,126453501706321),(1199,86871082934302),(1200,2028448957264014187371642338213922),(1201,3481959),(1202,4243233078744483151910),(1204,544992735825428536),(1205,1026940026280878283),(1206,1364642366220353550),(1207,3022942),(1208,1026937277300465809),(1209,11142297321521979711530),(1210,1058466873409249419),(1212,28411527860064937010446350),(1214,193520355442705),(1215,1121523865061097589),(1216,309517956149306867213540851746),(1218,11142297321521979711502),(1219,11142315338119512449038),(1221,100615985512590),(1222,1657391190574424112),(1223,14020088512500382261301),(1224,1657391190573965353),(1226,1288059732078305294),(1227,837771247731761298),(1228,139100771778736),(1229,16712007833),(1230,2973790),(1231,4612172458869559615517),(1232,481935193277063182),(1234,3449143),(1235,3468397757406032142350),(1236,2892123),(1237,3416379),(1238,2580767),(1239,1562817797959811164),(1240,1134987379708313724),(1241,1666395091227172914),(1242,51679127093270),(1243,1139531116141191322),(1244,3481903),(1245,1396217593001721878),(1246,136905506881717),(1247,56220437682920203387068467),(1248,1292563883072208918),(1249,16980418780),(1250,2547999),(1251,16616688732438838669006218255830958086),(1252,932332544376094859),(1253,1139547607473193129),(1254,3547439),(1255,716155913770188824),(1256,3416445),(1257,1139547611231355033),(1258,73148498485277564173926550),(1259,1135006074023149614),(1260,14315123807345938333762),(1261,1139547611231617208),(1262,16980418748),(1263,102816686686381),(1264,16309330098),(1265,139100771729562),(1266,139104932790453),(1268,824241204979908742),(1269,842260551895662682),(1270,788217356300238987),(1271,842269348257251467),(1272,563008783870836778),(1274,1139547611231699122),(1275,2892111),(1276,3416411),(1277,1139547611231748312),(1280,1612355193964904486),(1281,8043492043707663343646),(1282,55617339633968676138639374),(1283,8633787858466026315806),(1285,104576031423286146071388186),(1287,563008784273490000),(1288,1117027414004408500),(1289,1035923583082487942),(1290,8486340030308973068315),(1291,51679127060494),(1292,102816619602090),(1293,16711983288),(1294,4421872330836653025046226767724572),(1295,69518621698681120282239015),(1296,94905289007684416478355482),(1297,1116994424628682904),(1298,3449203),(1299,6369300612288459074867893543829551),(1301,423371354281426970),(1303,8486484158686758821927),(1304,231454915969074),(1305,9335151499467107565724),(1308,1121499123834814637),(1309,102816753819802),(1310,136901480038566),(1311,9298280542513307254996),(1312,2028404384168011861222355525255174),(1313,13872496542212319518776),(1314,1693419988129865753),(1315,9298275992726473170974),(1316,3416435),(1318,73146875104243433853862034),(1319,711652312129151006),(1320,133053390684339),(1321,16443195571),(1322,9298212923638247186507),(1323,1666400589724934194),(1324,1103483076057931942),(1325,106696891032385978261798992),(1326,1103484175636684950),(1327,138553297830044),(1328,139100570378413),(1329,127008090218646),(1330,8929061902373466046630),(1331,1585351189863317534),(1332,101167352037529),(1334,1121498023584841758),(1335,842273746303697030),(1336,5829855740959857762334),(1337,113261912137782),(1338,819754100107386934),(1339,73148498426729119146491993),(1340,1711436585663037469),(1341,7600878300365559554063),(1343,309521583849251543470790049826),(1344,23623041103),(1345,23623073871),(1346,936862535503716487),(1347,139102985822269),(1348,9335110971468977643707),(1349,6174736463),(1350,119309361143974),(1351,9335142501614171562171),(1352,139100838338653),(1353,1582191371073917348503010435743750),(1354,3481963),(1355,1360178899908419598),(1356,76473708765686722736128212),(1357,9150427333757626589336),(1358,11585073225236054728730),(1359,109411771653779054783848495),(1361,100067302817846),(1362,139102986403949),(1364,13208386729564038815782),(1365,100065222467638),(1366,100066229100598),(1367,1697925785304367133),(1368,139100503318704),(1369,1135020365459718225),(1370,927827294809628700),(1371,103366375415984),(1372,1053945129424298158),(1373,139104597278907),(1374,202326045761616),(1375,1711436585058926652),(1376,101167351906355),(1377,118761148981398),(1378,1657393389530382384),(1383,1914089222441615402),(1384,9187316319405399728278),(1385,9187577528183787217046),(1386,1135043460975263849),(1387,136903694680169),(1388,981863889845329936),(1389,1094477526070509718),(1390,1094477526070542490),(1391,102815948423322),(1393,9335169527061367455961),(1394,1117025763930816617),(1395,1117021365884239977),(1396,8486529193589360418918),(1397,1116991675178483832),(1398,136905573990569),(1399,6715398548333900587023),(1400,8154384215269987958920),(1401,3468397761804078653462),(1403,4612231017210527285304),(1404,6308986968),(1405,51683221266458),(1406,12617973809),(1407,8389353546),(1408,9298280542513306992820),(1409,1288079525166702614),(1410,986391685037965471),(1411,13651108582382245339163),(1412,916185041101089603360024649755),(1413,1630371791766306890),(1416,396360749754302486),(1417,4178636939200573467351088395182104),(1418,10551960980964509982742),(1419,827009234103651465859982557263),(1420,50583642505242),(1421,8389353560),(1422,1292563883072307222),(1423,202317388120143),(1424,8966176068551893532811),(1425,1585333595596775497),(1426,1585333595596881945),(1427,1135020366264770641),(1428,3407966),(1429,68725785690141),(1430,76171514204269010885206196),(1431,486440442708492305),(1432,1053937981860438159),(1433,563013732344250460),(1434,1855551773738893372),(1435,828762948629815446),(1436,423371354281492506),(1437,423370803921633306),(1438,13355924648408021327914),(1439,6308986897),(1440,846779546229465235),(1442,544999333499224152),(1443,8486331036855090659496),(1445,2515308503280075497729613917339700),(1446,1612355193965133894),(1447,100617260703910),(1449,101167352135833),(1450,1139547611231781084),(1451,626472924476854018960980017339),(1452,94904624852840169098043423),(1453,133603213631641),(1454,851282595832750218),(1455,12765570287955624812573),(1456,1139540460646940752),(1457,76171477315281164759933111),(1458,102816283861146),(1459,1612380482799722594),(1460,423381797762678801),(1461,10551960978765486702617),(1462,623997044361367235221249179815),(1464,226515032342576),(1465,136905573990583),(1466,113259362107480),(1467,86871149625372),(1468,626468390156340608628134658222),(1470,73450729886136926427553966),(1471,1094475876803010707),(1472,139104060407995),(1473,1135043461781430389),(1474,828762948696940713),(1475,100949106390483070995275783),(1476,76171477310752275358351477),(1477,14497136663),(1478,203426093752418),(1479,1094478076094898330),(1480,465521978879489530049099808910),(1481,8412557571359201657000),(1483,564557181948496944749679534214),(1484,1657393389530579024),(1486,1139544861848600780),(1487,120960977551387),(1488,102816686661805),(1489,136904768684215),(1490,138554908754100),(1491,1089984369185931345),(1492,102816485294234),(1493,73146911988722182323912850),(1494,1765467133854670854),(1495,139104060407965),(1496,6973711533054328791094),(1497,13208841616765903233122),(1498,827042477460491789297842208840),(1499,136904701452438),(1500,139102986149997),(1501,1139536064882999453),(1502,9150404803113427607606),(1503,6308986959),(1504,1657393389530579023),(1505,13873608934620693921833),(1506,1711436585663029340),(1507,14020088512500852416604),(1508,1058466873409224843),(1509,1089990971088339142),(1510,7600869300870537003096),(1511,9150566931049000927325),(1513,1139544311555596466),(1514,12322848430735546228806),(1515,1630361895557636173),(1516,114861530230041754171211821),(1517,6899911046516270555303),(1518,75264192600716640591093934),(1519,6775141880085588885621298107613254),(1520,6308954191),(1521,9150404784419448447030),(1522,1139539913106481325),(1523,1139547609687875765),(1525,5801308950768048777618013661945878),(1526,136901815558313),(1527,139100771664026),(1529,127008089751687),(1530,1089975025887764626),(1531,8929066404872709161106),(1532,1693419988130259000),(1533,3468402261005659488278),(1534,1058449279075721355),(1535,123615100178952994481725446),(1536,128655411232915),(1537,70729097265498520244568235),(1538,129205167038618),(1539,202318528970829),(1540,8929070911221921120426),(1541,120960977158219),(1542,1094477526137757862),(1543,1012654900665982928595003260938),(1544,118760544657543),(1545,1090000867967975594),(1546,990912328102273181),(1547,3724368744495445259213762556098501381221564482),(1548,136901815623856),(1550,136905573728345),(1551,8412557571359201697937),(1552,1094478076094898346),(1553,623997044361362731621621809320),(1554,8929061901822569136274),(1555,102816686669997),(1557,9150296698026646028313),(1558,842270998262947987),(1559,2028384577127457100133599765872650),(1560,63779392733278),(1561,73450729886136926427529384),(1562,14831829080),(1564,101167352135827),(1565,85218459639830),(1566,14020088505352482938909),(1567,136904701575337),(1568,9335174031210347692209),(1569,136904768413785),(1570,13208765036330985783399),(1572,1058448728715903115),(1573,112443752373287390525800532),(1575,87421510377614),(1576,8412701696994047139994),(1577,13651153627726985224245),(1578,8043600130098720235574),(1579,1089990971088298185),(1580,886438216774206823657403367454),(1581,995415378108162204),(1583,517249969341432039186687935647780430217282),(1584,123615100291544634567647238),(1585,122407096840658888262115334),(1586,127004197077022),(1587,986391685037899933),(1588,5829869268257387700254),(1589,120960977551507),(1590,86446239585475346231975950),(1591,280423744779671270209349889772048972709935),(1592,1288079523287638030),(1593,9335169527061367193780),(1594,9335169527058145894555),(1595,9335169523209788121261),(1596,127004196847646),(1597,626472622319213121990771024044),(1598,76473708765685620539818161),(1599,711647909250457630),(1600,69823878640316744065187990),(1601,103916399476766),(1602,9298280542513239851177),(1603,1121530463204958380),(1604,11437499272096421175318),(1606,810742502202212376),(1607,1053941280395296874),(1608,846779546028318867),(1609,1026919682631098536),(1610,68915671629080379094532241),(1611,927840490828922958),(1612,8486430115490425069607),(1613,1139547611231748280),(1614,139100771729578),(1615,8633913959255793655859),(1616,8929151935873978343439),(1617,8633913996085943459883),(1618,8043483057952845250653),(1620,711654509138894875),(1621,6862891406993494630427),(1622,1035926881885814886),(1623,1630433370859986986),(1624,9150620988537844391975),(1625,3468402260456977457174),(1626,86441664356074460052430873),(1628,14905496164052754554914),(1629,9298249014567270826130),(1630,3468258134273986650141),(1631,13356005718149585920047),(1632,1094477526070567051),(1633,4612167955269865046033),(1635,14942425704639981224002),(1636,15053106169082238533698),(1637,222109000056931),(1638,10847144907794660253719),(1639,123617129618052973334986786),(1640,5571340099208094277663),(1641,1914089222441812010),(1642,1585335794620129297),(1644,252561531298705554139634548742),(1645,117570471193471488694116358),(1646,108202698242201285848326219),(1647,27649605711),(1648,2535548816574497813501294384840738),(1649,792729753094307879),(1650,68725785624605),(1651,117570471175457090184601610),(1652,963141229284199191599173033999),(1653,960671695881713977011655163933),(1655,51683154067485),(1657,11437526291494759424041),(1658,6288294709540321106910483858055195),(1659,170157800717126471842226497721177003540511),(1660,2028404386284037923464322595741730),(1661,61479127544630898690383651207710572578),(1662,549957784193497929607120731413282958934050),(1664,122406174417886809864421391),(1665,102266796671155),(1666,1089998668676251814),(1669,623997044361362754161677328551),(1670,76473745663674069051441309),(1671,100948774286038799349047313),(1672,1139544311555612853),(1673,10551947481162623344671),(1675,73146875104243433854066857),(1678,981897974504890385),(1679,7626810007715157987208484935573520),(1680,10551960991960700018710),(1681,16617053857906804222867422093791944710),(1682,51683153666077),(1683,8633778846318365204511),(1684,828762946549137542),(1686,15052993575241854238749),(1687,423388396711567382),(1688,2810232856465251906769835365355762114604949535),(1689,206716307021912),(1690,51683154042906),(1692,1103507265045233832),(1693,1135007167763120182),(1694,6863008500583537827867),(1695,9150639005139001606187),(1696,1094478076094881946),(1697,1053955570891857998),(1698,8412526040113757782044),(1700,1135035763588415581),(1701,103366643826835),(1702,427436694434713813115492078768543872278575),(1704,1026919682966642856),(1705,136901546942569),(1706,108203104088588605979025455),(1707,76473708765685620472709292),(1708,5801348564849305909820899254321199),(1711,5801383221124669970695344217120790),(1712,113648177682804466787369016),(1713,113648177664765879021682744),(1714,139103456174248),(1715,9335174025712857014461),(1716,1139547057851531384),(1717,1139544861848281260),(1718,139104597393589),(1722,99517682008208),(1723,7600896314764337471503),(1724,927820693310414895),(1726,539804123671036403191164682287),(1728,12987210473004667101208),(1733,977382286491435161),(1737,1117005967486820430),(1741,9150566947541339070491),(1742,1116994972370542650),(1744,106394622638973023098224732),(1745,76472970648195005167272104),(1747,76471494908670757804802216),(1748,1135043455740772441),(1750,1135043456009175133),(1751,1135020366264770638),(1753,9298280512273448837289),(1755,12987624833859011199068),(1756,1117005967486861404),(1757,8043708236831480209423),(1758,91281943089141334170525734),(1759,1135035762783133774),(1761,8929075414271926919334),(1762,614087780320919642210352873528),(1763,114857251076358489888112700),(1765,6789212565475876470904),(1766,510087517066062494029352001558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc15280150079 0x1a9c0f181fd057a 0x193436d87330c4a 0x134c26b8071180e) (w 0x25a43c987b5139a 0x16444a686dd0fae 0x20541a183171032 0xd6c40f880f100a)) (q (w 0xd5c1a88c8d04ee 0x3c01383591042 0x5640aa801e807b 0x125c50b81af054a) (w 0x1f6c34f808f057e 0x2bec2518812803f 0xe640a387d5103a 0x207c01e88010a26))) (q (q (w 0xd6c401880d1042 0x9e007802706b2 0x207c407820b0c1d 0x200c40b8d0d007b) (w 0x7240e587df101a 0x7f600780270772 0x134437a8b711745 0x29940fc840f054a)) (q (w 0x7f401e8497011e 0x72c15b87df1aea 0x2034401829b078e 0x3c01383b90392) (w 0x2734038801e807b 0x1f7c4a686dd0f26 0xf41ad881f0396 0x7244078803101a)))) (q (q (q (w 0x206a00fc00f064a 0xdec40882530bce 0xcf40d782d5013a 0x1b74080869f0d42) (w 0x20040a389b50fb6 0x3c4068803003e 0x114c27f8cd0807b 0x176c4088b130cfe)) (q (w 0xedc00f88030bce 0xf41a88357191a 0x1c1a0fec027001e 0xe440d782e71a02) (w 0x2cec515869f01b6 0x206c12989b50fb6 0x2014192860303fa 0x7c4008147101e))) (q (q (w 0x7f6007880d1006 0xaf440c81610d35 0x340440881e30bd6 0x36c16d809d012a) (w 0x94c34f8b3b035e 0x108440d89b50fb6 0x323413b81fd103a 0xf41a8835b06ae)) (q (w 0x200c4068801028e 0x3c40a8805101e 0x362a01ec01f004e 0x5861ac89db0b16) (w 0x179c0b084a30c25 0xd644e941618bca 0xccc0e687fc83fb 0x1c7438f89b90d3e))))) (q (q (q (q (w 0x34fc5a982d506f6 0x20fc0a3829b02c2 0x7c1ac81fd1196 0x1c920b0c027007a) (w 0x128c2688a33076e 0x84c3ba84a114a6 0x4745a98353067e 0x2cea105c5eb06b2)) (q (w 0x7e412982a7034e 0xcf419f8d5905aa 0x1b74080869f139a 0x82a119cdcd0fb6) (w 0x9c01e801f0bca 0x128c0e68d7c8417 0xf400f85e7062f 0x51c41786808667))) (q (q (w 0x73403a4353942a 0x34cc1a98b3b04a6 0x133a03ac94d0f6a 0x47419f87bd0e06) (w 0x180c332807486a7 0x22ec34088c480eb 0xd4c26880751182 0xccc2f88b5305aa)) (q (w 0x7c332829b0416 0x9c301803d06b2 0x2c0c419407582c2 0x349c4794161962a) (w 0x7c2f582328417 0x8ce2f2803d06b2 0x172199c4e70c75 0xdea02ec23709a2)))) (q (q (q (w 0x94c0d381011582 0x22fa1bdcc6d02c2 0x82c1bd882d1a4a 0x1b7435087db0d3e) (w 0x255426887748417 0x22f4080848b067e 0x7c11985eb1b9a 0x172119c03d06b2)) (q (w 0x1d4119803d06b2 0x17601385e70536 0x5a41bdc4d11869 0xa6c10585f1046e) (w 0xf41ac801f004e 0x17603a823300ba 0x161203ac35904dd 0x1b744e685eb039a))) (q (q (w 0x17401e85e510b2 0x13441a9831682d3 0x217434083590536 0x9c332860303fa) (w 0x214c426803d003e 0x7e02e816910ae 0x21720fec3590665 0x25340fe879300e2)) (q (w 0x1f8c0b4801f10ae 0x9c01e805d039a 0x277c646401f8536 0xd6c17b83ab1572) (w 0x14b459740278bca 0xf1c0e582b70fbe 0x9c2e5835b074a 0x7c2f2881b0536)))))) (q (q (q (q (q (w 0x31ba01ec00f1042 0x296c08084d11a62 0x20446c0848b1966 0xa6c01385cb06b6) (w 0x144c00f85e51036 0x3c410803d1002 0x1e419e40278bd6 0xd6c17b8c0d13be)) (q (w 0x179c55f881a807b 0x360440088110a26 0x1d843e2838f074a 0x308c6d9894d1832) (w 0x208440f8027007a 0x9e00f800f0536 0x195201ec5cb1665 0x1d402ec1c9039a))) (q (q (w 0x5f43094075804e 0x126c39f85e71642 0xcf411d81391746 0x30340188c330226) (w 0x72403a829b05ee 0xc600f802706b2 0x308c0f682cb14d1 0x7c1ac829b1436)) (q (w 0x1d4013803100ba 0x1f7c0478a04804f 0xe941e381cb056e 0x277c24d8c8c8063) (w 0xf202ec2f71572 0x17403ac81d0c32 0x206c01888010a26 0x190c00f829b0bca)))) (q (q (q (w 0xc60078821004e 0x20640e583010fbd 0x1e5c02e4079801e 0x179c01e881a80bb) (w 0x18644a687611b6e 0x2004289805d103a 0x190c00f829b00f2 0x9c00780311042)) (q (w 0x204424684748063 0x40426783df07de 0x1f6c50b84d10e9e 0x23c133881d15ee) (w 0xd0c013829b0fbe 0x208400f803106ae 0xa6c133405d801e 0x1d40188357003e))) (q (q (w 0x1740e588010a26 0x208401385e51036 0x1e5c2ac405d801e 0x24e4326407596c6) (w 0x186457b894d0f6a 0xa6c02e8075103a 0x20840138643003e 0xc600780310686)) (q (w 0x254c268811d00ed 0xc41ac81c90bd6 0x1d6289883680bb 0x1cec3a28513178d) (w 0xc203cc9b10e6e 0x339209cc01f16b6 0x8a464b88370916 0x26e454b41699116))))) (q (q (q (q (w 0x6bc69486d3019a 0x304c0a0847b00d2 0x301464a82b70522 0x5a40f98c2704ca) (w 0xbac08981c90bce 0x4e402e829b168e 0x33600f803106b2 0x323c1148075178d)) (q (w 0x1fda03ac6a91116 0x5040d7808f069e 0x325415b828715be 0x1a7c03a81f3184e) (w 0x25343ed87930f8a 0xa6c5a382eb019a 0x7c01883590392 0x1d6013805d0272))) (q (q (w 0x8e409f84bd01c5 0x134408e833d067e 0xc41ac81c912a6 0xc2066c5e700ea) (w 0x2aa43fd40e3823a 0x11c03885910ff2 0x7e411a83c7071e 0xc41ac80e3067e)) (q (w 0x25343e2879300ea 0x4e406687d70ef2 0xc40e6802700ba 0xc64b682a2804f) (w 0x347a02ec8371a89 0x25343da8955092e 0x2f4c4ef8c9280eb 0x30346108b7d0b12)))) (q (q (q (w 0x26641d389dd05ee 0x38e0cf8bee819b 0xb4c26582871702 0x842089c1cf1332) (w 0x4e600f80270bd6 0x18d42688323043d 0x7c013829b1746 0x5a4180881e82d3)) (q (w 0x90460681391032 0x1f7c08981eb046a 0x9c4cc800f0536 0x1b1c5f74113803e) (w 0xb4c26582871702 0x9c4cc829b019a 0x47431a40cd803e 0x334089813983d6))) (q (q (w 0x2042066c027003e 0x504018809d0bce 0x32741c48ab90492 0xb3c1688c1f191a) (w 0x266415b80cd039a 0xe9c4ee800f0536 0xa5a018c027003e 0xd6c1ab8c8d006e)) (q (w 0xe9c018835106b2 0x9e00f800f004e 0x7244118513167d 0x1f8c007880310be) (w 0x132c5b04031804e 0x266409c87e3092e 0x200c1ac81cd0062 0xa6c007801f004e))))))) (q (q (q (q (q (q (w 0xb40c3898a801f 0xcfc2518a13000a 0x2ad200fcb7f0252 0x2554013cab30a26) (w 0x144c3d1403195f2 0x1d840188da11b52 0x70400740cd929a 0x4e624b87e08227)) (q (w 0xc4268812900ed 0xc6089800f0bd6 0x4a400f813b067d 0xc4007812505de) (w 0x17c200fc1130536 0x2cac09c40778536 0xc541e3413b92aa 0x49623c81251aea))) (q (q (w 0x1e6426d80710fbd 0x5a63418655126e 0xa6c2f2812500ea 0x61e089801f001e) (w 0x1e6454a80711295 0x1d40658683126e 0x44c0c38031024a 0x7e007829b003e)) (q (w 0x4ec4aa84970ffd 0x7c0e2800e8063 0x203200fc00f0386 0x2a7c41840758e0a) (w 0x20e2089c8331076 0x496400883f1286 0x17c209dc5e70199 0x79c0c441878172)))) (q (q (q (w 0x3320c2c18506ae 0xd641ad81c10bd6 0xc2066c00f003e 0x3c0e080cd02d2) (w 0x71400f835b06b2 0x24c474401f801e 0x32843fd40318ffa 0x5a6123841a819b)) (q (w 0x31a2070c32101c1 0x45c4e741898372 0x82e0e88cb883fb 0x11c2108c8fd15d1) (w 0x14bc227421f8a6a 0x8de2998b148467 0x1e0211cc1f10841 0x3a45a0424786aa))) (q (q (w 0x9be0f68c8484cf 0x335214bc5311645 0x158c2cf43018a5e 0xc860e98c2e862f) (w 0x33e2191c5650bad 0x234450e433383aa 0xd4e2998bfa869f 0x271a1d5c5311965)) (q (w 0x14bc57943ef83aa 0x106e29c85a4881f 0x269a210c35b1659 0x286c165444f8a5e) (w 0x114e50d8d0a8597 0x622238c5390ebd 0x14d450540e781ce 0x126e1a88bda8313))))) (q (q (q (q (w 0x2b7a25ec48d08e5 0x29e2265cc27050e 0x222c5c4805d0b96 0x2cc0ee405d991e) (w 0xcf401685f105ea 0x125c2e587f88a5b 0x14b2297c6010bfa 0x70456f805d0426)) (q (w 0xbac3b189d1067e 0xbd401681d900c6 0x262c094833f067a 0x36dc04385c68a5b) (w 0x76405980650a5a 0x70c0e2898b005a 0x4a419e82f5067e 0x5e437f8a6e810f))) (q (q (w 0x2232296c129036a 0x304c2f1846309fa 0x18c0328087180a 0x14b44c5802d03b2) (w 0x4a419f833d05ea 0x1945b682ca80cb 0x4a419e833f05d6 0x9140c389e880cb)) (q (w 0xe24598806305ea 0x18e4c581290716 0x3232043c29b0aaa 0xd041c1807b0526) (w 0x5d40b8852d111a 0x704094808702f2 0xd5c1a181c3038a 0xf041ad83c506a2)))) (q (q (q (w 0x70c032835b0276 0x3c14d81c1038a 0x5c40c24065803e 0x33042fb83890432) (w 0xcf43c8835b0746 0x4a403282f715b6 0x1cfa00fc00f003e 0x1964038011129e)) (q (w 0x1ee3f985070fc1 0x2b62043c28d1925 0x2be44aa8139092e 0x6161148da28277) (w 0x1ba20c3cd7518f9 0x232c3f682bf0b22 0x10dc5ba4245918a 0x4ec57c84ff09fa))) (q (q (w 0xecc6ba8ab68277 0xb2e4be85c28527 0x9ca1c1c5bf0ab1 0x1b1c0314437850e) (w 0x61c2aa867d078e 0x18e1d382930e5a 0x27a410c86530be1 0x19c3cf817902e2)) (q (w 0xbdc56d8c210712 0x71409483a700c6 0x2b0416540638386 0x1d8433e838f0782) (w 0x1cb457c84ff129a 0x18c0e282930252 0x61e14d800f003e 0x141c11989a91b6d)))))) (q (q (q (q (q (w 0x1dd41a042cb8f52 0x134426789d514a2 0x7141498129030e 0xa6c007801f00c6) (w 0x6ec0a08b38830f 0xcfc32989e90166 0x1844519838f0782 0x128c253849905aa)) (q (w 0x4a412285f10942 0x18c0e181c50382 0x7c0c3829b001e 0x13a41ea8d4c8933) (w 0x84c3ba8a331b7a 0xcf419f861103f2 0x128c2f5829b0526 0x149c55242138942))) (q (q (w 0x13a411983d10226 0xd040fc87751b7a 0x84c1e08a330aba 0x273435087550f06) (w 0x150c2a4876d0ec2 0x17ac25184a10d8a 0x7140e081290932 0xa6c00780630386)) (q (w 0x8ca089c01f030e 0x367425187a90f76 0x18c0c381130f46 0x70c0e0801f0536) (w 0x13c31a4113801e 0x13e1d389dd18ee 0x4ec1ab811f1499 0x13c2f381c1179a)))) (q (q (q (w 0x3c09481c50526 0x44c2f282390536 0x17940278a77003e 0x4a40e282930226) (w 0x47e14d801f001e 0x20fc41a86811071 0x128c6de8233105e 0x2734301833f03f2)) (q (w 0x15243b087550eda 0x1c447b413b8d8a 0x8cc0c3c8f10fe6 0xd0c3aa8799024a) (w 0x152409d87610ece 0x3672092c6c5048a 0x128c09287a30596 0x179c2f2804f023e))) (q (q (w 0x199414d82930226 0x7140e08129003e 0x132a027c00f0386 0xcf431a82f50a5a) (w 0x2944089c129067e 0xa4c094835b067a 0xa3c2c5411f838a 0x13c1ad833f023e)) (q (w 0x3c094801f0536 0x13e0b78b64803f 0x31cc5f7828d1aad 0xafc3fc411f874e) (w 0xbd4616412584a6 0x25a457b8ad48277 0x21040478c708427 0x91642f87ff11f2))))) (q (q (q (q (w 0xa3e1d183a115d5 0x1082165c3a518cd 0x1ee21a0c1ed0482 0x32fc4c8898f0ac2) (w 0x54c47843d58b96 0x24fc4a244219072 0xbd40ee4499931a 0x2c40da80b7070a)) (q (w 0xb920dac25f1722 0x84c57240038006 0x2abc416421392d2 0x1d42c881cb0ca2) (w 0x1d646588cd118a 0x2cac4ae81cb1071 0xcea172c91512aa 0x7c000452796ce))) (q (q (w 0x15f401186568a5b 0x1fda299cb4d0a63 0x83402e4535857e 0x2e8419e833f05d6) (w 0xf040da805c8a73 0x14e41a88357078a 0x25343e281290382 0x32ec14c41b58a5a)) (q (w 0x4ec56f819b02de 0x323a09dc25f039e 0xb2415b821105d2 0xa6662c88568337) (w 0xa641d08c3b0709 0xcec08081f90552 0x1e4c0cd82eb067a 0x2e843eb8779129a)))) (q (q (q (w 0x9a405182b48553 0x4ac091820d00f2 0x2e840e7853900ba 0xaa41e383a50742) (w 0xad202ec94d0f8a 0x4ac0ee82690e42 0xbd4175870b0202 0x15f40fc833b067e)) (q (w 0x245456a885f0a9e 0x1de448f890d1236 0x40461d40798fae 0x2e4c147833d070a) (w 0x13f2154c9090592 0x13fc5e7833b06fe 0xe941478abf041a 0x92415483c7071e))) (q (q (w 0x172c58585b9083e 0x244c48c885d0a9e 0x2e8403c805d123a 0x25343e281b50a5a) (w 0x66a02ecb290f0a 0x16446564079858e 0x20420cdcb890c9a 0x136c0e580af1b02)) (q (w 0x84c3b081b50276 0x66c1d1825f1722 0x1e43da834306ae 0x25343c9805d06a2) (w 0xf7c5c540af8a5a 0x153c2bd81b10277 0x245456a885f0106 0xb1c5c8891f1236)))))))) (q (q (q (q (q (q (q (w 0x66c1d1825f015e 0x6d4296821309a2 0x25343da86dd0dae 0xd441a187d70ef2) (w 0x1a32057c05d06ae 0x6bc0d880d9020e 0x16c12c80830dde 0x97c58585b91722)) (q (w 0xa3c2a785cb04ee 0x246411e885d15d6 0x236c4908913103e 0xd5c057891d110a) (w 0x1b5c3c2805d06a2 0xdac0da86dd1652 0x190202dc52d0536 0xbdc60682af1432))) (q (q (w 0x17a42ac805b16c6 0x153c07b405b8a5a 0x2e245c988fd0b22 0x8345758c8f0d52) (w 0xbac16a852d1742 0xbdc08e833f03f2 0x16e02d835916a6 0x16c02ec5e90a59)) (q (w 0x275c4b7807880b7 0x24dc17240798536 0x2bc2c8852e815f 0x195a07bc94d0f26) (w 0x173424a801b0c36 0x285c3048b4d0afa 0x153c4c6849d0c02 0x245456a885f0ffe)))) (q (q (q (w 0x3dc48f890b1236 0x25343c981010252 0x2ca452487d70ef2 0x245456a8aa88337) (w 0x30920dac91f1236 0xb54176819b055a 0x16c03c82cd056e 0x8f63a083e48337)) (q (w 0xcec0fc80f70369 0x1de429682cd0336 0x109a07bc2b70fae 0x17bc474419b89d6) (w 0x24643fe8cc3036b 0xadc16680f71242 0xc5452840f78a5a 0x2c541da883a8553))) (q (q (w 0x195a172c8c7191e 0x112c23683f90c46 0x172c55f8a0f0ce2 0xec441d42e9803a) (w 0xba446382e5162a 0x15f42bf8a170ac2 0x4a40fc820d0532 0xaa419e833b0202)) (q (w 0x1f1436e86d70b22 0xe3c3eb8779129a 0xe3c4a687c5008e 0x1de41548526808f) (w 0x245456a854f0fae 0x258214cc91f1236 0x7e42be85950b26 0x187c5eb824f1b86))))) (q (q (q (q (w 0x19c433a85b90c42 0x153c3e28963152a 0x24644a686830b96 0x236c48389131196) (w 0xa64023891d110a 0x16c29683c7071e 0x3dc08e8b36808f 0x2072023c0470a5a)) (q (w 0x1934109861909b6 0x16446d4894d0f6a 0x11c1a1821306b2 0xd641a18213126e) (w 0x18844b040f7808e 0x30f43388bd70962 0x188430342138732 0x125c3e88cc703c6))) (q (q (w 0x84c41f81cb0ffa 0x236c44285950b26 0x9dc2a785cb120e 0x1a0c54a894d0f8a) (w 0x6d2109cb291492 0x84c507857b08d6 0x153c4b18a950b6e 0x32c57586830b96)) (q (w 0x248448988cb1232 0xd441ab80f7123a 0x2afa023c05b008e 0x302065c38f0eee) (w 0x164450780cb0396 0xf1c251838f157e 0x3062e5898d056e 0x4040948b0310bd)))) (q (q (q (w 0xbbc251833d11f2 0x217a03cc8cd00f2 0x2d4c0e182d5197a 0x242c6d486808197) (w 0x1de449580cb01ef 0x3da065c5910fae 0xe3c06588410392 0x180c4668079078e)) (q (w 0x1de449586dd0dae 0x2caa03cc5910fae 0xb5402540cb89b6 0x32c40d8b5314ce) (w 0x12e47f894d0ec2 0x206c3fc84db12f9 0x12c41d81c90396 0x403c80c1118e))) (q (q (w 0x1de4495892d003e 0x1f5c3b087930f8a 0x11c02d8591129a 0xf541cb80a08097) (w 0x2c0c42b407984a6 0xcf447881010252 0x410882ef0946 0x21e430182b700f2)) (q (w 0x141447840798dae 0xf1c1c78abf0946 0x1e6454a87c500f2 0x243c34186dd129a) (w 0x16c0258915118a 0x367403a404b808e 0x16c02583590686 0x136c24b87de80eb)))))) (q (q (q (q (q (w 0x1e8a050c1cb00f3 0x172c0508777187a 0x10d43e284a3141e 0xd0c0238075129a) (w 0x1d62c8804b06b2 0x1d440d84db0869 0x1d602583590686 0xd0c03a8da90869)) (q (w 0xd64057804b06b2 0x128c5e7404b8096 0x23da03ac83f187a 0x72c3fe83010946) (w 0x1f1403a894d0ec2 0x24642e588cb129a 0x16c023804b1242 0x12e2f48000808f))) (q (q (w 0xf1a02dc1ed1a2d 0x11a03ac3b5058e 0x51c1bb404780ba 0x17b4296405d8732) (w 0x16a023c0470143 0x2ae417c405b86ae 0x2ff403240af874e 0xa4c63985c9039e)) (q (w 0x47409581230b52 0xadc1e281130c6a 0x2bc11c83a713ba 0xd5c6d34065808e) (w 0x8e40328999156e 0x19602383a7015e 0x179c1398063006d 0x308402f838900ce)))) (q (q (q (w 0x11c1d3806505ee 0x31f41558a18806f 0x31d464e405f874e 0xd5c639811f010e) (w 0x277402f8999156e 0x11c01b85e9074e 0x97c5a78da680bf 0x30842ac8bd3055e)) (q (w 0xdc02f85e905ee 0x2d1a01bc047074e 0x8a430a405f970a 0xcdc33d85690ada) (w 0xab452c877a80c7 0x153c30d853280cb 0x1aa46478591128a 0x23544b040af995a))) (q (q (w 0x2b9430e861b10f2 0x25a44a884350b3a 0x2bc13b8a610686 0x2554225848b0926) (w 0x1de449e8d3315f2 0x122c0da40af8fae 0x19455840c192aa 0x2bc0f883b306a2)) (q (w 0x14b4060803700b6 0x19629685e9008e 0x2f84467868111c5 0x1f5c060893d1a66) (w 0x1942f786030cca 0x1832032c0470a5a 0xcfc16a81f90f4e 0x164408e835916a6))))) (q (q (q (q (w 0x2314463880d0a9e 0x311440d40af9192 0x4a40e184cf103a 0x153c0808bb28183) (w 0x200c40e881b162a 0x2802065c4d10f46 0x133c19f83df03f2 0x195a07bc11d06b2)) (q (w 0x133c5eb810116d2 0x1f7c1ef80230fa2 0x72c2bd857d00f2 0x206c40a80cb0a9e) (w 0x30407b8803103a 0x134c26d84d10b22 0x1e143ed869f09ae 0x1e63eb87791652))) (q (q (w 0x29842ae8d6b1959 0x1e449b835916a6 0x16c03284db015e 0xdc023852d0bd2) (w 0x50428f878880f3 0x1ebc28883ce815f 0x135426c8c4b0fa2 0x1ff441f881f092e)) (q (w 0x236c0e281c10386 0x3065948a49120e 0xf7c30682210b01 0x2bc3d440cb899e) (w 0x47458189b51abe 0x30442e80cb0202 0x1a7c3c28a490ef2 0x153c3ed8b290fae)))) (q (q (q (w 0x244c48e89191196 0x17a401b866500f2 0x19426880470a5a 0x1ef4530871080f3) (w 0x2be40683590392 0xb142d98b87040d 0x1c043268bc306ea 0x1ccc30b838f0dca)) (q (w 0x17342e786790cfe 0x2c7c27f86010b92 0x20546c98db70916 0x1e6407b892b1036) (w 0x1a2c350893d0ef2 0x1b743eb86830e9e 0x134c26b80af0fb6 0x17a414d832509b6))) (q (q (w 0x11c2f7860309a2 0x298411440af8b22 0xd640e48b530f7a 0x30626888fd126e) (w 0x7043fe809110b9 0x1d3c41f84730396 0x122c21187db19de 0x2bc48c88e911ee)) (q (w 0x622057c5e90bde 0x141c065ca831352 0x128c05740f782a6 0xdc03c8d110182) (w 0x11c29685e90ab2 0x209a01bc0a100ca 0x235c4c040478902 0x5b4628406590fa))))))) (q (q (q (q (q (q (w 0x2862d8857a80f3 0x2be1f489b707b9 0x3060b881630e75 0x44e45e8d2f11b9) (w 0x1fca08ec5071071 0x1c3d2411f9a3a 0x6d60bb89c88247 0x81e219817d09f9)) (q (w 0x1a720d4c9ad0351 0x172c03242118986 0x84e0bb8bc880cb 0x2292110c3f11821) (w 0x8e6459882b1442 0xa4e316852b12b5 0xa6607c82d70621 0x6ea07ec0e501f9))) (q (q (w 0x253205cc1270172 0x62447c42a98082 0x23ca162c91b11d6 0xac26742e5957e) (w 0x2443f9402f805e 0xba60208d2f142e 0xbb64578109102d 0x44e02082e90225)) (q (w 0xba6020815d09e1 0xba217cc0910ffd 0x2444ca43118f76 0xc96020837a862b) (w 0xda19bc1271125 0xf4c29240378082 0x343c3ff433d87a2 0xd5e02088eb1566)))) (q (q (q (w 0xd66020820109c9 0x283a1bac3df043d 0x122c545803d0c8a 0x23dc479837b8082) (w 0xed60208db68763 0xf562e589af0311 0xeaa1fcc56b0d39 0x296c18043ab8212)) (q (w 0x10ce6a187f10d8a 0x1f42188c311109d 0x11b627f846b8082 0x237224ac5cb153d) (w 0x3c02544c38916 0x10457c400f8082 0x2464592881a8097 0x1043ed87c10d16))) (q (q (w 0x1043d48af889cb 0x237411988308a4f 0x1044e081ac8a5b 0x14ce1e88c5a8a5f) (w 0x1f4229cc48b109d 0x13fc0e280410d8a 0x1043dd852c8a87 0x15a61548cde8a5b)) (q (w 0x2372296c4ff0a5a 0x7045df80410622 0xc46020852d09fe 0x2b4a296c0410a89) (w 0x714362454581e6 0x161e0a08afa8b0b 0x217445b814916d5 0x1626020881f107e))))) (q (q (q (q (w 0x162e4188c71109d 0x16363fb82010fd5 0xe24179825f0451 0x1f04463459f8716) (w 0xbec3ee45a5917a 0x8640958ada8b53 0x19c0b381da8433 0x1fe22d6cc21171e)) (q (w 0x1043e8848d0f82 0x23946a185b88b63 0x76c1c345bf91d6 0x16b20b3c2fb02ce) (w 0x5ac0b345c38432 0x1044ce85be82cf 0x33d40ff8c6282d7 0x26944dc877109e2))) (q (q (w 0x1f5c34181f713f2 0x213c454816b1652 0x5ae02088cf10da 0x13fc0b581c909c9) (w 0xe2c12485710c06 0x40b3838905aa 0x1041d285ad0382 0x13fc18885ed0b4a)) (q (w 0x13fc2c341678a52 0x7241b4416b8082 0x9cc17981eb0996 0xe940b5838b0712) (w 0xc442d28219000a 0x59c29485ed09fe 0x23741d888f882cf 0x2cba0b3c4ff02ce)))) (q (q (q (w 0x1fc42198d7909a2 0x72c02088eb1a86 0x13fc0e585b082d7 0x5ae3d984ff02d6) (w 0x70442842198bda 0x204c44a88ab0756 0xe940e485ed0b86 0x59c10c88dd117e)) (q (w 0x59e294831109fe 0xed210cc1630fd1 0x1044a687610392 0xec629482f389fe) (w 0x76a1dac4ff0b49 0x18441fc443384d2 0x2fb40cf859e8997 0xf640b584e5874a))) (q (q (w 0x14a418883b50a4a 0x14a20b5c3b10972 0x5ac45f88ef09ca 0x59c2f883b10622) (w 0x5ae0cf838882cf 0x22f21dac0411b71 0x10418884ff177e 0xe94265816a89cb)) (q (w 0x132e268804a82d7 0x14a427f84e502d6 0x59c2f2833d0762 0x231c27f87c082cf) (w 0x5ae18888bd117e 0xcf607f81c5047d 0xcf44258d77089d 0x17a4000848b0b22)))))) (q (q (q (q (q (w 0x232c45e88bf09fe 0xc442f288c5105a 0x203219ec16b0082 0x70442583ab0392) (w 0x22f427f85e90002 0xcf4188816b114a 0x3e40cb433d8082 0x1e3c34286b502a2)) (q (w 0xa0449182050f1a 0x163c07f854b0afa 0x53411183651936 0xe3c6b286cb1266) (w 0x2034221876d0ec2 0x139c26f85411466 0x20b41fc84d1097e 0x230c33284ff0a66))) (q (q (w 0x22ec46088bf10d2 0x122c462854d0c5a 0xd8403140f98082 0x2eec1dc85a71a1a) (w 0x18b41c9855701f2 0x22940b585af067a 0x59c18888c3117a 0x3e602087d680c7)) (q (w 0x5240a6c04115f5 0x2374418884f02a3 0x65e0208dc482d7 0xe9c3bd80cf1535) (w 0x70c27f83b4819f 0x8142b4816a840b 0x1f6464e416b89fe 0xbcc0b54205874e)))) (q (q (q (w 0x88e501885882d7 0x18c1d384b91465 0xa060b3816b0c5a 0x169c1b0808701c5) (w 0x2d5c4ee8bbb1a1a 0xa042918521075e 0x59c031816b0c5a 0x2071c03700c7)) (q (w 0x18b41ad801f0a8a 0x1040b3806301c6 0x425c83f48003 0x38e44788e880c7) (w 0x6c20b3c0410359 0x1042a4416b8082 0x6be02081ae835b 0x25f20d5c0410355))) (q (q (w 0x10427941b18082 0xbce02084f08503 0x151a188c04109dd 0x1042a0433d8082) (w 0xebe02084f48757 0x11d21d8c04108e5 0x10423b43f58082 0x11ce0208a16889f)) (q (w 0x2bda23ac04112f1 0x1044a144778082 0x1396020870e897f 0x1b72277c04112a1) (w 0x10459444f18082 0x13d602087da89e7 0x2f7a290c0410d05 0x1045da45238082))))) (q (q (q (q (w 0x14a60208b3a8a4b 0x2f522a0c0411369 0x10458b45458082 0x1526020899e8a8f) (w 0x25522a6c041182d 0x1045af45698082 0x167e0208a0e8b0f 0x30c22d2c04112c9)) (q (w 0x1043d545a78082 0x16c60208b448b5b 0x299a2e1c04116d5 0x10459945d78082) (w 0x178e0208c6c8bb7 0x32d22fbc0410fa9 0x104661460f8082 0x188602089f08c27))) (q (q (w 0x2112311c0410d31 0x10467b46258082 0x18ee0208cee8c6b 0x1812329c0410d35) (w 0x10469a46058082 0x195e0208a2a8cab 0x3682336c04116d1 0x104098466f8082)) (q (w 0x19d602088968263 0x1a02341c0410d75 0x10400f46818082 0x10d60208434803f) (w 0xaca01ec0410079 0x10425e42b38082 0x5860208160897b 0x1a1a0d0c0410341)))) (q (q (q (w 0x1042e346878082 0x1a6602089688b8f 0x2faa34dc0411b99 0x104595469d8082) (w 0x1ad60208be08d4f 0x34ba1ddc0410775 0x10469046bb8082 0x18e61b086388083)) (q (w 0x1b2e41c83991189 0x1b760b38b031955 0x1ba61ad8a5d16e5 0x5aa377c09102d5) (w 0x4ec1fa46ff811e 0x1c064a4833c8277 0x1c0e26a84d90e71 0x1c1609381210e6d))) (q (q (w 0x197a387c5ed0f65 0x17fa38ec35514b2 0x1d843c9833d08a2 0x2741fa44518922) (w 0x120c281833c8e3f 0x1c9624b80c88e43 0x6ba396c40d0b55 0x40c34a4741828e)) (q (w 0x332402c86948e9b 0x6b23afc33d0762 0x122c3b7c6cd0ec2 0x35439747758082) (w 0x3540b344b38966 0x6aa06ac103026a 0x1b5c278472f8282 0x31220d5c1ab0f03))))))))) (q (q (q (q (q (q (q (q (w 0x2744279478982ea 0x1e3e24588e68f1b 0x1123c8c5e90f65 0x94c29447978832) (w 0x6b44fb83f48f4b 0x176426f47a78916 0x1ee615f89308f57 0x13f23ddc27f0d2d)) (q (w 0xf7c38f47bd82f2 0x1d5e3ab83ae8e3f 0xde2295c52b0cf9 0x226a141c28304fa) (w 0x6ba3e4c00b00d6 0x26b41bc47cb811e 0x58436e88be8fa3 0x1f563cc85208dbb))) (q (q (w 0x170a2bac57509e5 0x2b3c29047d78292 0x1f6e282852c8fb3 0x212c42880f710b1) (w 0xe2a403c823109e 0xd84318480f874a 0x209e54a85208c63 0x21162e582a91669)) (q (w 0x4f64e687150279 0xbfa426c5051505 0x125c19e485581e2 0x21ec37c85fe90f7) (w 0xd140cc46f9892e 0x1f1c5f68c92910f 0x223612f877b0632 0x223e0f886370ef5)))) (q (q (q (w 0x1f6244ac74f09e9 0x43c5ff47d98846 0xe1a44bc1af02d6 0xeba2ccc3890b32) (w 0x49411f489b8846 0x161a092c2a5054e 0x109a2c3c4f50eb2 0x93c5204427888a)) (q (w 0x6bc1bc80530032 0x26ac27a869f0a82 0x121439c444589e6 0x144c23544858912) (w 0x234630c85da8913 0x28fa486cd75078d 0x16f2206c40d0946 0x9b45d54827904e))) (q (q (w 0xb7c29447898f12 0x1f7c1a687fc9247 0x1740a381a89257 0xf342db88d680bb) (w 0x94c32941a98796 0x1aea46bc8c9122e 0x122c25f49318212 0x99e13381ba897f)) (q (w 0x11d2499c09d089d 0x297c27e4475811e 0x5a420980d09273 0x2c0411d8a8c82d3) (w 0x104e2398c828477 0x9041e380830202 0x2e9249fcba3066a 0x307c05e806117de))))) (q (q (q (q (w 0x8a46138ba1050e 0xbac17b8b73127e 0x24fe19a8a1b0056 0x307c05e806115bd) (w 0x8a46138ba1050e 0xcd450d802b05d6 0x2f40308bee9283 0x1864e58c1f1276)) (q (w 0x1841a08413078d 0xcd450d80830202 0x18617b802b1282 0x18416489990475) (w 0xbac17b893f1282 0x122c3124061866a 0x213c5e0885e817b 0x13dc15a423b90b2))) (q (q (w 0xa2c13943418e16 0xbd41a0428b81a2 0xcd450d833905d6 0x12a2030c12900c2) (w 0x1843d942f58976 0xbd432f4061803e 0x3204229433590c2 0xbdc114835d067e)) (q (w 0x1d02114c06105d6 0x1e0429b42f78f02 0xd7624783f48683 0x104e2398ce90a81) (w 0x2b42247c061006d 0x213a27bc03706b6 0xad404181b700ba 0x17608082d50672)))) (q (q (q (w 0x4a42518161109d 0x185c33887cf0dae 0x350c02e8a3d042e 0x20c41c782890bd2) (w 0x17b41e3847911d6 0x7c41638a6100ea 0x13dc080803706b6 0xab455b405d917a)) (q (w 0x83410b8c97063e 0x58602e803706b6 0x197420b85ed0b55 0xb24385871d0632) (w 0x28f4074835b1436 0x128c46e41b7806e 0x70442786c501a6 0x22f447583bf0396))) (q (q (w 0xf1c18d8dc301e6 0xd6c02e8161036e 0x17bc27b8101006e 0x34e00f87b280bb) (w 0x18dc6b6405d80ba 0xd6c5308c9701e7 0x28f420b871882c3 0x6de17789bd0c62)) (q (w 0xd4455c85e500bd 0x58202fcab105d6 0x17a42f7803717da 0x586069805d074e) (w 0xcec1068215172d 0x286c0698ba10452 0x1740b0803706b6 0x28f4030833e80bb)))))) (q (q (q (q (q (w 0xeb20b0c35b00c3 0x1e542f0821783e2 0x21e2b680868453 0x1a72060c1750181) (w 0xe4414c4289834a 0xbae03487c88533 0x1e22114c2290bbd 0x15ac29e42ef8016)) (q (w 0x8462b582108673 0x10321a8c26b1119 0xd1414c43ad89c6 0xd561aa86f28533) (w 0x261b1835f0011 0x17421b1ca2313bd 0x27740c2440d872e 0x1fc19d4185874e))) (q (q (w 0xd6c32184151b96 0xbe442f407f806e 0x16c106808a85f3 0xdc1ad8a6100fe) (w 0x7b42f683548117 0x1fa19dc08b006e 0xdc51c8c190742 0x266404580d286ab)) (q (w 0x22e01b835b1562 0x2e0219dc33b01a5 0x2fbc03f82910d8e 0x17c6a883a71842) (w 0x8d43218415055a 0xdc045835b00c2 0x17a4069405f8676 0xc64233871c8117)))) (q (q (q (w 0x17c1ad847900b6 0x58451e80d30bda 0x9d460c405b806e 0x1054016808b0df6) (w 0x6dc0b0835b0c86 0xdc06985ed00b6 0x28f419f80e91a52 0x1522016c03706b6)) (q (w 0x1cec02dc48b0b96 0x129c4d8874510d6 0x6dc03f80751742 0x17c01b835b00ba) (w 0x17b40168215041a 0x30e40ec407581a6 0xd6c02f807508a6 0xb410a80370bda))) (q (q (w 0xb606985e901a6 0xdc1ad81290339 0x404396824680eb 0xd6c23c81ed08e6) (w 0x244251805f006e 0x1344374408b80ba 0x1d843778a810202 0x1743a8874b0dae)) (q (w 0x2f0447c4161806e 0x352433184230b1e 0x1d84540887b09a2 0x5ac36986cd0f32) (w 0x58434784f70202 0xdc1ad808b001e 0x17c00f87b300ea 0x310a007c05d0122))))) (q (q (q (q (w 0xdc2cf85690b1e 0x11a436287f90117 0x17a402f87ff00ba 0x3e007801f0f66) (w 0x17c00fc62708d5 0x208c4ba885882c3 0x11ac244808b09fe 0x17c007885f02c2)) (q (w 0x11a43628075005a 0x126c03f400f80ba 0x1840698ba1041a 0x3e01b835b001e) (w 0x34c10682cd06a9 0x3c01b835b00c2 0x25ac251818280bb 0x5a45d1879701a2))) (q (q (w 0x1fc31782af00e6 0x83c106831f08f2 0x1402f8643082a 0x306401680a300ba) (w 0xb340e681cb038a 0x186007803706b6 0xc6c15a8261077d 0x28c60c81cb00c2)) (q (w 0xb402f8037059a 0x3e069805d001e 0x3e00785ed01a5 0x24c42f81c50ffd) (w 0x9c025402d813a 0x30ac42f40278ad2 0x22aa01bc80310a2 0x10a02ec8130212)))) (q (q (q (w 0x13ba021c13f039a 0x57445e405f869a 0x226a030c84f11ba 0x168c0d7407382ba) (w 0x1e040d740758bc6 0x22e52a88f880ff 0x11aa051c1090a81 0x42423940d3891a)) (q (w 0xcbc182819882c3 0x141401e41698662 0x215c5fc885c8307 0x19fc55e83c6833b) (w 0x7662838586836f 0x1f8c0f6c34d0b59 0x215c424885d1006 0x83e3c58a82841b))) (q (q (w 0x8564ad829516a9 0x23aa11ac76f035d 0xd3425f42478a0a 0x91e12388dc84c3) (w 0x36fa13ac1410a81 0xa4630085fd0916 0x15fa03cc43900f1 0x20c2fc847f07be)) (q (w 0x12041ac89730402 0x19c3d58c12855b 0x304a157c43b09fa 0x10c42ec867f16ba) (w 0x2afa157c51b055e 0x108c1d8431b8f1a 0x524654882c863f 0x2bb208cc119117e))))))) (q (q (q (q (q (q (w 0x94c32b433b8c5a 0xd5669e88aa867f 0x20aa1adc5310af5 0x21dfc34d001e) (w 0x141c08f44178946 0x47e0258569156a 0x1ce21dfc3bf1001 0x339c352443187f6)) (q (w 0xfc0d7882b009a 0x3c39280c7054a 0x1ab44dc81310d3e 0x23c23984f509e2) (w 0x209415f85210ad2 0x31409c8823105e 0x13604782f6807f 0x217c098c4970911))) (q (q (w 0x31a01fc03f009a 0x1abc345887b031e 0x153c462404d892e 0x2284459418f918e) (w 0x20f4307885a85ef 0x1bb221dc1cb038a 0x1a5c27f82990c2e 0x216c0e0883d1a5a)) (q (w 0x1ecc2f788e7062a 0x21ec2ff82bf0586 0x1b5c21d87fb092e 0x1e4c27984f10f3a) (w 0x244446482a90ec2 0x220446c88b5103a 0x9de13b82171206 0xe2c27c819f1465)))) (q (q (q (w 0x27d425c80f1132e 0x288c13b82150c5a 0xa5414683830b92 0xa56129897284ef) (w 0x97214cc4030965 0xe846a0425d8de2 0x10ee4ae846a8587 0x1802229c48d0ad1)) (q (w 0x10dc14544678faa 0x676523819c8517 0x11e628584d31515 0x332453f8bd9199d) (w 0xd1c2458a8b08f2 0x192c2cd87c50f26 0x234224dc2a90f6a 0xaa43b083ab0be6))) (q (q (w 0x12fe0e681388757 0x19c42ff830b0f75 0x29fc1828cfc89ef 0x12fc27b85cb0baa) (w 0x8bc2cd8cc9198e 0x209441a85b10c96 0xefc2858619105e 0xaa43e287b50f26)) (q (w 0x20aa117c0f9144a 0x175425fc00f199e 0x14fc6648bc309ee 0x1ed43e2822f09ae) (w 0x209441a82a90f26 0x12fa117c619105e 0x209441a882d072e 0x12fe23b883e872f))))) (q (q (q (q (w 0x9fc34b830714ad 0x181c2a888450c4a 0x2fe42ce80f9144a 0x1dc415487b50c9a) (w 0x135c29f8cc9198e 0x209441a822f097e 0x8be41f8619105e 0x167453f830719f9)) (q (w 0x175430c864d17f2 0xe5c1b5839c897f 0x1ccc39484bf0616 0x28942ea85d30e72) (w 0x20d407c85f711a2 0x186401e882f104a 0x134c26b82a90f6a 0x228a185c22f107e))) (q (q (w 0x8bc18582a90756 0x332a117c83f0c32 0x94c4c389731a02 0x34041ac81f68617) (w 0xaf435981e30dbe 0x94c65f830b0576 0xe9c6a582048617 0xe5e6b38c86840b)) (q (w 0x1cfa1cec59f10bd 0x1b621d5c1270242 0x256c3168615094e 0xe601c808c897f) (w 0x74c0eb8b3d10f9 0x13de282846a811b 0x13e60e981d70b71 0xbfc18981c51219)))) (q (q (q (w 0x146e078800f17ea 0x4f4298c2011221 0x106c47384f10bd6 0x216c1e382b70212) (w 0x2fd445a889f0a36 0x3c07882ff0626 0x7ec15c86b28a6f 0x339c12482a70546)) (q (w 0x1b5c0d7814517ee 0x220423984f1139a 0x3c45a890311b2 0x216c3fd808f107a) (w 0x14dc40e81cd0392 0xbfc181851b113e 0x20720a2c00f01e2 0x150408482b9839a))) (q (q (w 0x14de0a0800f116a 0x14dc3fd87810f95 0x50428d885b113e 0xd3458e4145828a) (w 0x1fea28dc1090b86 0x227c3c081cd0f96 0x13c44e687b88a6f 0x7341c682490ff6)) (q (w 0x51429b8141113e 0x14f60e1885a8a6f 0x58445a45378a6e 0x152640e8161801e) (w 0x21ec2b6c1c50ff5 0x1dfa2bfc4f50d16 0x181430087330076 0x136425684510192)))))) (q (q (q (q (q (w 0x15b40d882bf092e 0x1ac434587990afe 0x13c427a85210552 0x3c45a890311b2) (w 0x190c2a4885b103a 0x1fec24b85688077 0xec48e84db038a 0x14dc40e854910b6)) (q (w 0xe9c582403b913e 0x141c28988f5123e 0x3240e0883c8193 0x245a064c1450afe) (w 0xe242f3838f0636 0x152648f82750a26 0x20f42a4827513c5 0x2743fd88e70396))) (q (q (w 0x32442d808f0212 0x3c45a889f0076 0xee29b881d028a 0xae2064c1cb1079) (w 0x216c00788b51262 0x51647a803b1192 0x5143fd808f0681 0xec464889f10b6)) (q (w 0x8cc41e414591ea 0x23d427a87590382 0x51601d88c9028a 0xf7c27e81b3099d) (w 0xfd420f84d109fe 0x33425e845308d6 0x1d3c0e287fb174e 0x51444f846909ea)))) (q (q (q (w 0x51604e8160819b 0x1a7c3a081c91079 0x2740a2881d09ea 0xec46480cd10b6) (w 0x179c47340cd913e 0x14c446b4145819a 0x3c45a82bf0bd6 0xec0a280cd11ce)) (q (w 0x183c0644145913e 0x15b2064c00f116a 0x1e040644161828a 0x5143fd816110b6) (w 0xae4064c03b1192 0xd64047853c828b 0x24442f3891704a6 0x232400788b5113e))) (q (q (w 0x207406688e70076 0x17ac0a287fb0192 0x10201dc0cd11ce 0x121c39c40c98212) (w 0x1c0c02585690a02 0x33627a868b0e42 0x51627f8c0b0d1d 0x13d43ac8157075d)) (q (w 0x6ce2f4803a82c3 0x4242a0836f0659 0x19fa15cc4f10e2a 0x125c23584ff04ee) (w 0xae442d81c50ff6 0x29841a18367103a 0x3c45a888f0d52 0x15c401d838f17da))))) (q (q (q (q (w 0x17bc01d42778366 0x2fdc247838c8573 0x9a40ba800b06df 0x2fda1d7c03b0e0a) (w 0x123e134800b001e 0x2c134827506dd 0xebc42d81010076 0x3a40958bf484eb)) (q (w 0x5041c6838b1126 0x87a074c1010a82 0x27640fb848707c2 0x239c3428771104e) (w 0x140c631850109da 0x220447a85ef02ae 0x245c01d890311b2 0x342095c4f50e9e))) (q (q (w 0x7de21f845b08aa 0x504012812b09fa 0x11cc04d854100a2 0x404473866d0ff6) (w 0x3ac39b412b89fe 0x1d84541812b06df 0xac42f782a911ce 0xec07482490556)) (q (w 0x17a413a83af10b6 0x17bc47340e98076 0x9d624584888257 0x247c15c88e7107a) (w 0x2074051885a8563 0x3c45a81c90382 0x1802051c6650562 0x9dc48f42b195ca)))) (q (q (q (w 0x28e32b89110146 0x25c04d81610d29 0x14843a98423063e 0x14843a9821f0862) (w 0x240c46c88810256 0x140c2b484ad0076 0x9de0d9891708d6 0x1f4c47383751795)) (q (w 0x13ac01d85ed0bde 0x6f440e84db123a 0x6cc48b827710b6 0x1414283891f107a) (w 0x11ac26885210ea6 0x92415a42778ad2 0x232439b80a30066 0x50401d87bd02ee))) (q (q (w 0xae63a687028147 0x137420280a10f39 0x216c04d81670572 0x31ac27e81410146) (w 0x151420f84250106 0x22041ef892907ea 0x3e43bc890311b2 0x14843a982a90f26)) (q (w 0x12b427f84f50d3e 0x9dc47a856908d6 0x2c7a050c9110c86 0x17342a28bd70ae6) (w 0x3d416e80de8147 0xdbc02486850296 0x216c0948127116a 0x13744ec875b0826)))))))) (q (q (q (q (q (q (w 0x236444083fb07c6 0x239c33284ad1206 0x37e07488c90202 0x216c093817706dd) (w 0x107c27e81410a82 0x133c08080df1252 0x15a426884f10142 0x239c051864309fe)) (q (w 0x23d42f689110bde 0x11ac48b803b04ee 0x1e4c2908753152a 0x127c54c40a18552) (w 0x2b9458f85c9120a 0x11ac27f82a90f26 0xec2f6827711ea 0x28601d812b0142))) (q (q (w 0x134432d84bb147d 0x247c2cf85690b1e 0x2b92051c9170142 0x247c2cf80a30bda) (w 0x6cc01d89170142 0xec2f682b08143 0x28415b82a90f26 0x18041b08ad68147)) (q (w 0xec16382c90d52 0x15a426882a90f26 0x28605180a1056e 0x28401d85ef0f1d) (w 0x1bbc048813a8077 0x2aa42fa86528143 0x33a051c52112c6 0xe642fb40df801e)))) (q (q (q (w 0x3d644a821e81d3 0x2762095c5ef0f65 0xea0d9c5010a06 0x94c31a42778726) (w 0xb5c16e830a8563 0xac44e68a9505be 0xea16ec4f10a42 0xb7c2ba430b8946)) (q (w 0x1e4c3b086f886df 0xe4e63d877a86eb 0x2463f580911151 0x207c3ef80711031) (w 0x6c403d852c875f 0x10c62b78d388827 0x166221fc00b086d 0x180c6394455874e))) (q (q (w 0x14c63dc87f8897b 0x35b229bcc031939 0xb6c1bb453d8c66 0x155c62043778722) (w 0x176426f88468a8b 0x155e320803a8a93 0x24ba2b6c6150075 0x15be00788a914ea)) (q (w 0x15ce48c89a111ed 0xf8434281b30f81 0x236c2b980f50136 0x5844898885120e) (w 0x23dc47489190846 0x23a4251848b0bd2 0x338a1f0c0490bde 0x1c54198828f0592))))) (q (q (q (q (w 0xb5456e88b709e2 0x404058838b071a 0x2c61f0885d13de 0x248405486c50911) (w 0xe941d3828f107e 0x2c417d838b0bde 0x3c5fa40a9871a 0x2c61c580070152)) (q (w 0x123c05880f10e7d 0x1c5a054c38d0152 0x129c01d40b181e2 0x1fe04e807e81e3) (w 0x1bba147cb4d1189 0x1fb2164c48d0e02 0x22f4388809305a2 0x6da1dbc3a7076e))) (q (q (w 0x7141e286c50002 0xf861db82a90f26 0x10fe604843f05fd 0x14dc21f84a307c1) (w 0xf8614d800f076e 0x11ec16782d10309 0x1f321f0c3e1059f 0x10fe45e8d770126)) (q (w 0x218c604800117c9 0x123e0078d51030a 0x198c251c4d10d69 0x1f7c3fb82610062) (w 0x98612085e50126 0x1514283853b0061 0x9244318c091b76 0x1fc41ba86f50542)))) (q (q (q (w 0x238c64c88111062 0x70c2f2848f04c2 0xadc00781c1038a 0xf8416783c50ade) (w 0xc61db89dd087e 0x9862c680931931 0x18dc33d85390461 0x1e4c13a802d0766)) (q (w 0x72c411884f0552 0x3cc2a483a8805b 0x348a118c36103ea 0x150426a84d908a2) (w 0x1a6a150c6a70552 0x42415088eb0462 0x237c43688311022 0xb404e8099119e))) (q (q (w 0x71453d81cb039a 0x35d2016c2b7001e 0xb601682a18536 0x136c02f8a910095) (w 0x14e426d8568859f 0x21721d4c85d1006 0x18cc01d43b3949e 0xf16301863c876f)) (q (w 0xea1f0c6030c7d 0x180c2aa42fb85f6 0xbfe30182fe891f 0xea253c6030951) (w 0x128401d44a98c5a 0x14de308803a8943 0x284229dc6030ab5 0x180c51f45458c06)))))) (q (q (q (q (q (w 0x15565aa803a8a93 0xea2adc6031795 0x180c547456f9106 0x15fe3018c568ae7) (w 0x30a2c3c60315c5 0x180c19c40c38c06 0x16663018bf68673 0x21da2d1c6030d8d)) (q (w 0x27d401d45ab8c06 0x174630188988b73 0xea2e9c6031705 0x180c3e345df913a) (w 0x9be301826e8bc7 0xea307cc9b0075 0x276c01d461192b6 0x48e30181228c2b))) (q (q (w 0x2fd2000c0010075 0x180c108462d8c06 0x16a62d4803a8423 0x3412071c60301c5) (w 0x180c604462f8c06 0x18ce4fd803a8c63 0x1e1a175c60305d5 0x180c5d246358c06)) (q (w 0xd4630183508c6f 0x8a2177c60305dd 0x180c19a42298c06 0x18f63018860866b) (w 0xbd231fc9e10075 0x180c10b42f58c06 0x85610a803a842f 0xea20bc4170075)))) (q (q (q (w 0x180c157433b8676 0x12fe25f803a855f 0xea161c2c30075 0x180c42a42938526) (w 0xe4e30183928c83 0x49201dc53d0075 0x269407c412588f6 0x71436285688a7b)) (q (w 0xcc03784d10bde 0x1ddc2354033800a 0x1fa40bc821900df 0xad2301c5ef0d8a) (w 0x2fb437d818504be 0x2dc1d3823113ba 0xd2301c6030066 0xd627484c70832))) (q (q (w 0xd426080cf00dd 0x1ea201ac00f0d8a 0x47c0cb8d61043e 0xedc37d89990686) (w 0x33c4e1861705ea 0x11ac3da874f0eee 0xfb403182a909ea 0x70c01a84cf07be)) (q (w 0x49c10c8007001e 0x5e42f485ed016e 0x17bc36280330fd2 0xbea019c1c50c06) (w 0x27744f1826906a2 0xd60198bef074e 0x1662031c7770769 0x2c600788090162))))) (q (q (q (q (w 0x1ba05bc3fd043d 0x71436281c10162 0xc2c03740b1806a 0x1b1405881c1019f) (w 0xd62f78035038a 0x18c2058c5090195 0x7a41d3800f03b6 0x3040a080b11362)) (q (w 0x21bc2f4874513d6 0x5c401981750bde 0x14241ea40b1806a 0x32742b689b10c2e) (w 0x21bc058843303ba 0x27ac0ef87450bde 0x5040b881750182 0xce01985e9006a))) (q (q (w 0x334a01ac82910cd 0x2394058c5210a9e 0x169446240cb91c6 0x281c32c411f918e) (w 0x20fa10cc85710b2 0x164455442fb8466 0x23146aa88a486a3 0x1e8402543b7918e)) (q (w 0x10660e5882a87ab 0x22a2260c6b51179 0xb7c3d244e98d6a 0x192e35388b88c07) (w 0x197626886b51545 0x15cc17f83a716f1 0x22bc26f8be7094a 0x22ac283804a8ae7)))) (q (q (q (w 0x197419284d10ae6 0x20ac268864b1056 0x1ad42f588a88ae7 0x1a9a32ec4d10c97) (w 0x1262336c82b09a2 0x172418e8999056e 0x2aec5c086170a8a 0x22dc268866d1172)) (q (w 0xc942b9865d1162 0x2ae1e880aa863b 0x1874213859719b9 0x181c2db8257049e) (w 0x219445882f70162 0x2a5407c8a250ef2 0x22b44ec87430a42 0x192c24cc5af114e))) (w 0x15161fb84d10ad2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(1,1338782651207984607975840436797446),(4,1026922431410020487),(6,1026919682631073931),(7,183),(8,657604719695413264),(15,1135026963468648478),(19,1135020366265188440),(22,9187406389748275994639),(23,14496686215),(24,76472158959928907233878031),(25,12550791327),(26,716152614362857526),(27,9298276025714573770782),(28,82209907568657337927475207),(29,139103925870706),(30,68727262240860),(31,9297870667656605327377),(32,1288072927291629590),(33,534850550051423518200377278598),(35,932356183070220359),(37,753752),(38,15827522603969639751694),(39,120409074057373),(45,563008782595481629),(46,8043600154838469697559),(47,544999332492271641),(48,8043708259925788049435),(49,9298276025717795029144),(50,70726772624412777812230184),(55,138553096110160),(56,1657391190238421009),(57,12765628834200219508767),(58,10552519497145680912398),(59,128658297176111),(60,8412701699742826209419),(61,981870490338172944),(63,43433863667738),(64,76473192009122789901680778),(67,130304208887976),(69,9298212975317508284491),(70,1630431714076123171),(72,7600878292668978028559),(80,100955858448253203230482449),(81,34760639186070445586989094),(84,74961887160650264221007992),(85,136354006147224),(86,932325396946477086),(87,76472970792327787375550618),(88,517973337956999210),(91,100949254013981303954333769),(92,113810125045895),(93,932332543839166510),(94,68726658031664),(96,842260551895662620),(97,1121516167875862643),(100,10551893424772149927961),(101,70730646877534465519370282),(102,15052993574142812373017),(103,138548935016528),(105,6174662673),(106,86448526675474818955157523),(111,9335169528160744595608),(112,134700644655253),(113,9298276019114752237646),(115,85222285762590),(116,4612231017210392829981),(118,103366643761299),(120,1204338),(121,139104932937909),(122,481935193277063238),(123,481935193209790493),(124,420),(126,116560313385109),(127,57180779307056),(136,14462490561363849658374),(137,65894058065304357844541462),(138,94018513068170),(140,8043618172539943247899),(142,1035913683048046683),(143,70730646787462470421659686),(145,981898528287678579),(146,747786513489713456615900176422),(149,1695790),(152,8388845585),(156,85771571306524),(157,12323397862743259406350),(158,1072112596985051201050039861270),(162,12323411414225011728398),(166,6174760986),(168,50583642038301),(175,1825580289944514897476308764278790),(176,50032745373715),(179,157232243359766),(180,51509897194785923004818461721001803782),(181,157232243326990),(193,68727262240859),(194,1139513522142937256),(195,111230326025554214737625135),(196,12765628834750780792858),(199,8634112156672665083962),(203,74961887246206011011874872),(204,282270278373146871828672757766),(205,12175837419852752576522),(206,931007081019862663705517293598),(208,86446239720610822038478870),(212,199027308986435),(213,17044175241230),(214,23623041104),(215,157232243359758),(216,23623041041),(217,14315123812294747291714),(218,986402128519151755),(219,13577943169914851754064),(236,6107389981),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(246,544992183451852817),(251,579418205555438929239906271368),(254,87421308977176),(257,11437499272096421175334),(258,9335034388832083755164),(259,990912328303599755),(260,10847144907794660253702),(261,1819518574713471015),(262,74961887138122919027277854),(263,24361271375),(264,76171514150219770190430323),(265,1058466873409265803),(266,1139547609687761010),(267,9334894774494520754291),(268,7342811701979354568379362254905374),(269,10067058759),(270,11585118260682304167978),(271,12322906976431257542726),(272,118761148637319),(273,8634058098081557733406),(276,8744810645413869043827),(279,1116978477884399644),(280,139104932552885),(281,190221618995229),(282,396360749754302478),(283,1288061931101593622),(284,6369256027706776000641441565368346),(285,111230473617514606793392158),(286,1837511533753065478),(287,837748699420827695),(289,981872140075745370),(290,708177872841365309530366246959),(291,1135026966689980494),(298,2170465435547780508135207559380998),(300,10994520702001000833034),(301,10994736874783114616842),(302,14905446625006609326090),(304,69520835506133846053937167),(307,6936818032266620067982),(311,1135044010798555251),(312,1053944579064430763),(313,1053937981860438154),(314,8389255197),(315,9335174026812032729202),(320,1558296054712582170),(321,1414190210337841178),(322,1135043460169924701),(324,86446239810705904330072086),(325,579418808948415062281202778248),(327,108207347195519275251580986),(328,13577938674013013082160),(329,1139547609688113266),(330,91277847448039477437923375),(331,193522167308361),(332,136128400686889749762659555718424179056646),(336,99517681762351),(340,413),(342,7261850416460390495037289012781098),(343,42041886268590009063016522328831279219),(344,20771357899574858552920570202153041951),(345,57179906629649),(348,16617155269953007911884985071055224838),(353,102816485163122),(354,856730678146176996341057290266),(356,414374598507937809),(357,120409073991837),(359,1139514067938369561),(366,2535566149850446600698311590821919),(369,616564265231168433071331786774),(370,114856586921469712085499964),(371,11289920813158069854226),(372,1558296054712459295),(373,7490220367124035100787),(374,1031424380426772503),(375,71031291804385585078034547),(377,190221686366234),(378,134704805331059),(379,8634112154473641828406),(380,9297870661063897899023),(381,12766263877484558377019),(382,837769598330101906),(383,819754100241612915),(384,193522435842065),(389,1794162),(392,190221686366282),(394,10551893424771076136977),(395,297137347494716228791800496162),(397,68726658138172),(398,8006729201186291736630),(399,12322906976431257542670),(400,247605539200129040543652315146),(401,307042076882487431396084695084),(402,1810649),(409,247607957310063223079140941863),(410,1121516166331908211),(411,98416962232458),(412,76171514150217021142925427),(413,1139547609419292786),(414,23623073872),(415,481918149437284378),(416,50031738740750),(423,539779337260333621221463228444),(424,13208413755560050876454),(425,414375148263784470),(426,8043618185727237677083),(427,100954604024655382099607599),(428,463901001343385614),(429,7261360160768999016160686343028808),(430,1504245710948802574),(433,9150427333757760807064),(439,63779392413751),(442,1855622147247308817),(443,11585073224685896048666),(445,563016481056194639),(449,15906685155),(457,76473708729631534552023155),(459,76473745668179320563540140),(462,9297870640721590616094),(468,1117005967889989662),(469,1116980128896860280),(470,9298280529867581235350),(471,111230326025517930853556248),(472,1504246261309063182),(473,1116979579207753758),(474,136353267515484),(475,7261682063565781206096727329161263),(477,66527366348848),(478,1950085030084952078),(479,702645112874147868),(481,102816216858778),(482,1117027411990839411),(487,14794739153262386675778),(490,981886983817855034),(496,1135041810500321395),(498,1468216364308684806),(499,1468229558448218118),(503,2028404386284037923462673126735878),(506,1504246261309030414),(508,1121530463070650568),(515,1558314196654088221),(517,14027399318),(518,14020088509751536082989),(519,409875946682949654),(520,139104597409979),(521,1585386926072004696),(522,15369437304),(523,14832746610),(524,100065289355292),(525,43433863667734),(528,8486484144393913065499),(531,12175256457150223441930),(532,262473514573395310948597170186),(533,12175328519691929477130),(536,134702188298408),(537,842269349062525062),(538,66527366414392),(539,1053939631262097546),(541,126453501706332),(542,9298140900131283918875),(543,927843781712404495),(546,145657469730896578290034604044681771958290),(551,1504245711217672206),(552,27649482800),(553,5906227217),(554,9335106446426121814188),(558,711647911263723535),(559,29922832695026112912244742),(560,15369625702),(563,6979977264),(565,753744),(566,1810512),(568,43432789884945),(569,2080555022),(570,1771099121151404851217),(571,563016481593032760),(572,68727597604943),(573,927828394320977935),(578,15052993570294656000066),(580,8389263389),(583,15705333875),(586,109412398843077560908603439),(588,21011115569160571168822657269323517963945697042486),(589,20771641892933667872924650071403192354),(590,1657381842778980369),(592,1745010),(593,1777743),(595,119860995702899),(596,139104933027954),(599,931043344219167655751412285492),(601,16617236399593237087901235419493253126),(606,9335169523759611019379),(607,76473745587108477205397618),(608,113262180630586),(609,119860592590929),(610,1135026962529230864),(613,1777756),(622,297135835857880420980431011864),(623,136904500256972),(624,125358889861273),(626,30790016974870),(628,113261912195126),(631,66528238829624),(632,432),(633,416),(634,428),(635,8389353552),(636,199018853261347),(651,1139536064883155144),(652,1026942225773822109),(653,4464359791307088150553),(654,127008089825415),(656,424),(657,827043686533867342118183862342),(658,100957333674368742474727496),(659,1117012564556611674),(660,32438948806682),(661,1139547611298758872),(662,23623073880),(663,2066283055127776673814),(664,91282533105707622372556831),(665,121510666248348),(666,1035907085977919535),(667,16443138162),(668,113260301525022),(669,15436898419),(670,311),(672,2080587798),(673,14832746655),(674,2419904471305968405808981927225290743236485174),(675,100953275647418391828496463),(676,9298280537014675341427),(677,59380607942735),(678,454634856505781752285016908601761049657410),(680,194620672491619),(681,194621209395299),(682,1139547610761887858),(683,9298276030114096889970),(684,15705358563),(685,981903480251269235),(686,16645005491),(692,720976),(693,16711983320),(694,134155586650226),(695,124259109585010),(698,7785570354),(703,981903479915749491),(706,13825728593),(707,9335169523761758806131),(708,708176662587380121594640662619),(709,86445796872658863465807886),(710,8486322008206566809616),(716,6899902032168378056819),(719,68726658236496),(721,14832328819),(722,517972787932479526),(723,7785570402),(724,70729060313450380912541810),(725,56826413437437135541125235),(726,544992183518961681),(728,66528238952536),(732,1139547610090455154),(735,109417084888092659004588074),(737,1288059732078313497),(739,106394770402113085169139856),(744,9297807598024261525520),(745,1135043460908097651),(747,193524315168798),(749,68727262249052),(751,1139547610761625714),(752,130307833036972),(753,76473708729631534216478835),(763,563016481593065532),(769,4243233054552609906714),(770,463901001410535438),(775,1139547610493157490),(776,1139547609687883890),(777,563008782595391505),(778,1139547609419415666),(784,68726658187306),(785,481918149437308975),(786,68726658039856),(787,1135026963468754974),(788,13724936101522781667380),(789,13724936103172250435636),(790,851280397144834163),(791,1044962120431878259),(792,6936818044912748806259),(793,1139547610493419634),(794,1103481976277581939),(795,138554908246131),(796,136903694917813),(797,6107562013),(798,119861331247219),(799,15369388146),(800,100067639189619),(805,127005807542326),(809,26391433527334),(810,6107537434),(811,32989308600346),(812,13355929156955920621615),(820,396360202884341791),(823,12987624833859011608668),(826,2066283061724846432270),(827,7600896314770914394139),(832,37481165033586331208056898),(833,517946946456313882),(834,14351864145614343323654),(835,193522435817501),(836,14499438098204019736582),(837,3514721),(838,14647012050793696149510),(839,183623744045070),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,66527433523256),(847,3514655),(848,3547451),(849,163425616307353245215308726278),(851,8389328925),(855,3514641),(857,14315123789751604543522),(858,720975),(861,50031738740758),(863,3449113),(864,3514649),(865,3547417),(866,13825605713),(868,203426093752370),(869,8486340029207381065789),(870,3383583),(874,136905573728409),(875,3547423),(877,14499591248083033849922),(878,10552519497145680912406),(879,3187043),(880,990912328437547147),(883,3350823),(885,3186987),(886,139104597278893),(887,1288072926217814033),(893,1026919682966675591),(895,1288055334031769617),(897,15052993573043099418649),(900,3219787),(903,1892398),(904,837768498281513018),(906,3547447),(909,810742502202261534),(911,12323321301549594304543),(912,193520154042445),(917,711649014735487006),(918,128108541051030),(919,1288114707659669518),(920,500916249595990120877827675837286534676546),(921,14942313105852063088706),(922,1035908187906162790),(924,15052993570294320398402),(925,702641815480746012),(928,1288061931101593614),(930,1053922586415644778),(933,3383631),(935,3514703),(937,3481935),(938,3383643),(939,157786026098714),(940,3514715),(941,2515266406971510306941989988876316),(943,32156760415885819247750630546248960430440540389382),(946,2892057),(948,3023201),(949,1139513522478481561),(954,396360201072271382),(955,138553096110173),(956,3449191),(957,1139544861848338604),(958,1139544861848338603),(961,3383659),(962,3416427),(968,1925166),(972,3481969),(973,11585118278274758623261),(974,202317388111945),(975,1139539362880913579),(976,981886983817895994),(977,1116978479696125980),(978,481917599077490714),(979,48383813795854),(980,1117012564556595289),(985,1425454),(987,837755298839748666),(988,1360112928807968785),(990,990912328102273183),(993,4237642504136466479389822913818292476390613026),(997,1288055334031802385),(1000,1292566082363932698),(1001,1139547610359202005),(1002,369),(1003,10551947467966604615705),(1004,486447589735653418),(1005,193522435842136),(1006,8633918497494601515146),(1011,716152614362857488),(1012,96217939001479),(1027,70730204155715732508999710),(1031,102815746990234),(1043,58830449360938),(1059,1139547609419415733),(1062,193522435842127),(1073,986391685037899935),(1075,819735405792378934),(1077,837749804301860922),(1079,927821796849270862),(1081,981864992377716826),(1085,23623073809),(1087,6604650535400697315462),(1091,18942837722587165978532398015749111814),(1093,1135006073687965820),(1097,98416425255046),(1099,1012721392766761445256419581966),(1128,563016481593196636),(1169,517946396431958042),(1170,136904768684185),(1171,1504246261309063238),(1172,183623744045126),(1173,9150269686871960772624),(1174,196819561537571),(1177,12322780866295170981919),(1178,1053929182612791326),(1179,1117019161626460249),(1180,9298145413631751454874),(1182,3449209),(1187,8486484160886587252763),(1195,6457072074813548388382),(1196,8412701700842472407194),(1198,126453501706321),(1199,86871082934302),(1201,3481959),(1208,1026937277300465809),(1209,11142297321521979711530),(1215,1121523865061097589),(1216,309517956149306867213540851746),(1218,11142297321521979711502),(1219,11142315338119512449038),(1222,1657391190574424112),(1223,14020088512500382261301),(1224,1657391190573965353),(1226,1288059732078305294),(1228,139100771778736),(1229,16712007833),(1234,3449143),(1236,2892123),(1237,3416379),(1240,1134987379708313724),(1241,1666395091227172914),(1244,3481903),(1245,1396217593001721878),(1247,56220437682920203387068467),(1249,16980418780),(1250,2547999),(1252,932332544376094859),(1253,1139547607473193129),(1254,3547439),(1256,3416445),(1260,14315123807345938333762),(1262,16980418748),(1265,139100771729562),(1266,139104932790453),(1269,842260551895662682),(1270,788217356300238987),(1280,1612355193964904486),(1283,8633787858466026315806),(1290,8486340030308973068315),(1295,69518621698681120282239015),(1297,1116994424628682904),(1298,3449203),(1299,6369300612288459074867893543829551),(1303,8486484158686758821927),(1304,231454915969074),(1305,9335151499467107565724),(1309,102816753819802),(1313,13872496542212319518776),(1314,1693419988129865753),(1315,9298275992726473170974),(1316,3416435),(1321,16443195571),(1323,1666400589724934194),(1325,106696891032385978261798992),(1329,127008090218646),(1334,1121498023584841758),(1336,5829855740959857762334),(1337,113261912137782),(1340,1711436585663037469),(1341,7600878300365559554063),(1343,309521583849251543470790049826),(1344,23623041103),(1345,23623073871),(1346,936862535503716487),(1347,139102985822269),(1348,9335110971468977643707),(1353,1582191371073917348503010435743750),(1354,3481963),(1358,11585073225236054728730),(1364,13208386729564038815782),(1365,100065222467638),(1366,100066229100598),(1373,139104597278907),(1375,1711436585058926652),(1377,118761148981398),(1378,1657393389530382384),(1386,1135043460975263849),(1391,102815948423322),(1395,1117021365884239977),(1398,136905573990569),(1399,6715398548333900587023),(1400,8154384215269987958920),(1406,12617973809),(1407,8389353546),(1409,1288079525166702614),(1411,13651108582382245339163),(1412,916185041101089603360024649755),(1413,1630371791766306890),(1416,396360749754302486),(1420,50583642505242),(1421,8389353560),(1423,202317388120143),(1427,1135020366264770641),(1438,13355924648408021327914),(1445,2515308503280075497729613917339700),(1446,1612355193965133894),(1452,94904624852840169098043423),(1458,102816283861146),(1467,86871149625372),(1472,139104060407995),(1478,203426093752418),(1484,1657393389530579024),(1486,1139544861848600780),(1487,120960977551387),(1488,102816686661805),(1492,102816485294234),(1494,1765467133854670854),(1495,139104060407965),(1496,6973711533054328791094),(1497,13208841616765903233122),(1499,136904701452438),(1500,139102986149997),(1502,9150404803113427607606),(1505,13873608934620693921833),(1506,1711436585663029340),(1507,14020088512500852416604),(1515,1630361895557636173),(1518,75264192600716640591093934),(1521,9150404784419448447030),(1522,1139539913106481325),(1526,136901815558313),(1527,139100771664026),(1529,127008089751687),(1532,1693419988130259000),(1535,123615100178952994481725446),(1536,128655411232915),(1539,202318528970829),(1541,120960977158219),(1543,1012654900665982928595003260938),(1544,118760544657543),(1546,990912328102273181),(1550,136905573728345),(1566,14020088505352482938909),(1567,136904701575337),(1573,112443752373287390525800532),(1575,87421510377614),(1577,13651153627726985224245),(1578,8043600130098720235574),(1583,517249969341432039186687935647780430217282),(1584,123615100291544634567647238),(1586,127004197077022),(1589,120960977551507),(1596,127004196847646),(1599,711647909250457630),(1601,103916399476766),(1603,1121530463204958380),(1604,11437499272096421175318),(1608,846779546028318867),(1609,1026919682631098536),(1612,8486430115490425069607),(1614,139100771729578),(1615,8633913959255793655859),(1617,8633913996085943459883),(1618,8043483057952845250653),(1622,1035926881885814886),(1623,1630433370859986986),(1624,9150620988537844391975),(1631,13356005718149585920047),(1635,14942425704639981224002),(1636,15053106169082238533698),(1637,222109000056931),(1638,10847144907794660253719),(1639,123617129618052973334986786),(1644,252561531298705554139634548742),(1645,117570471193471488694116358),(1648,2535548816574497813501294384840738),(1651,117570471175457090184601610),(1653,960671695881713977011655163933),(1657,11437526291494759424041),(1658,6288294709540321106910483858055195),(1661,61479127544630898690383651207710572578),(1662,549957784193497929607120731413282958934050),(1664,122406174417886809864421391),(1665,102266796671155),(1673,10551947481162623344671),(1686,15052993575241854238749),(1689,206716307021912),(1693,1135007167763120182),(1700,1135035763588415581),(1704,1026919682966642856),(1705,136901546942569),(1706,108203104088588605979025455),(1713,113648177664765879021682744),(1716,1139547057851531384),(1718,139104597393589),(1722,99517682008208),(1723,7600896314764337471503),(1724,927820693310414895),(1737,1117005967486820430),(1741,9150566947541339070491),(1742,1116994972370542650),(1748,1135043455740772441),(1750,1135043456009175133),(1751,1135020366264770638),(1759,1135035762783133774),(1763,114857251076358489888112700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151445985e709d1 0x12dc1ee44e989a2 0x161c2e480ab09d2 0x13fc28385110a1a) (w 0x22dc353804b1172 0xc7445284d1115e 0x312a055c82b025e 0x17ac15784b785ee)) (q (w 0x22a41e785ef0f5e 0x143445586b50926 0x15a451288b90a0e 0x22b407c86a70096) (w 0x20ac18e84d1114e 0x2ac26f84430c86 0x144c07440ab915e 0x192c249849881d3))) (q (q (w 0x17242ec88b30ad2 0x14b4283850d0b0e 0x1d8407488b9064a 0x139c22188b70552) (w 0x2294055880b09c2 0x20ac26888af063a 0x3a6333846a8157 0xabe46582951225)) (q (w 0x23da18ec08f0c09 0xc2434842fb85f6 0xc96195832f01b6 0x110e1968ccd0655) (w 0x229445583411091 0x13a62f380008933 0x15a405581cb1555 0x9d445e40ab89a2)))) (q (q (q (w 0xcf22a2c8cd105a 0x5dc43545739352 0x172c058417382e6 0x7d4681863e8b0f) (w 0x1f407e81a28b2f 0x6fc3de81bd00d6 0xf640f981f510c6 0x1eca03ec16f07b6)) (q (w 0x179c2f789010c46 0x3c457859705be 0x13fc54140fd9186 0xaa43b080fd11c2) (w 0x7bc0fa81f3030a 0x3f64e189dd071e 0x191c4c682bb0649 0x172c5e389910402))) (q (q (w 0x17bc48087b3007a 0x15ac48484610bce 0x12c54184d111c2 0x3c45788750abe) (w 0x7cc0f780fd1116 0x1e4c3b0836b03ea 0x13c438a82a90f8a 0x3f444585050347)) (q (w 0x6f60fa81f303de 0x13941a1834d0829 0x1c6c0e4881705da 0xe94027807d05aa) (w 0x68c27f8513106e 0x3c45781bd11de 0x7cc0f780fd1116 0x32fc095407d83ea))))) (q (q (q (q (w 0x2a542cb84610a9e 0x3f4461888b0a42 0x7d400781f300fa 0x103467041a383de) (w 0x174c1bd898f0b36 0x234c43a855f1212 0x2c7c05e822d0f8a 0xaa43c981a311c2)) (q (w 0x3c03e85971186 0x7bc07e888b0b96 0x2a020dec1f503e6 0x23840de856b09a2) (w 0x68e27a868b0346 0x23820dec4a30ad5 0x68c48081bd0bce 0x68c2f38900837b))) (q (q (w 0x157c24d8476837f 0x222c45788d310ea 0x24240f781f503e6 0x165c07e81bd0ba6) (w 0x6fc470800f00fa 0x19244c08b1e85db 0x22bc4698875068e 0x7d40f9888b08f2)) (q (w 0x1e4c3da8bc303de 0x165c07e85d30552 0x2384245800f00fa 0x242417684d7037e) (w 0x179447e41bf837a 0xaa43da81bf17f2 0x24040de89090ba6 0x3c03e85970346)))) (q (q (q (w 0xafc18e407d81fa 0x40439780e681fb 0xd6401a40e78106 0x2ec059802b0106) (w 0xd42f58cac806b 0x1c442f3874504a6 0x79c0f481e5071a 0x2cc05d889303b6)) (q (w 0x11fa01ac0eb0056 0x11ca052c0a512e2 0x5743ab40bb811e 0x1f405241a39606) (w 0x6f65cf8540814b 0x1fac3fb8d550ff1 0x9cc0f882fe837f 0x1fe20f3c5990fba))) (q (q (w 0xe720f4c8590dfe 0x7be42c87e3092e 0x243c10082bf08e9 0x26fa0f9c8b30ff2) (w 0x1cd42a7860d0b32 0x39c3a281db10ce 0x42073c0eb0056 0x1cac433873501fa)) (q (w 0x6f623681bc83eb 0x804171c58f05c5 0x31fc42b84670a9e 0x7a40de8849041a) (w 0x25c43d981f50236 0x39c23f85ef0902 0x13d407c869f144a 0x3c07581010bd6)))))) (q (q (q (q (q (w 0x127c2f3830b0992 0x2172073c07d099a 0x119c2a7820105c6 0x257c63f885700e2) (w 0x6f642488590fc6 0x163c2d3897f0ff9 0x1fe40df854f06a2 0x80407c877901fa)) (q (w 0x13c438a82011376 0x2ee05d87f6837f 0x2ec0df8aef08e5 0xaa43c981bd037f) (w 0x2942f787b30bd6 0x1324007810101ce 0x179c185849f099a 0x4040df87b281cf))) (q (q (w 0x37400141bd8992 0x183458480510612 0x4c23985410b4e 0x229c43388b305ee) (w 0x1e1407c8a2510ca 0x17bc0de400389e6 0xc2c00785e70bd6 0x153c584860281bb)) (q (w 0x6f63a2873510d6 0x206432f834d1961 0x182c1a182010c2e 0xedc16f8c890662) (w 0x9408d841d0b1e 0x17bc0f387b3037a 0x1c543bc8a250f0a 0x13c407c84f30006)))) (q (q (q (w 0x3ac08080dd12e2 0x13ec20f84cd0992 0x17ac24f842d07ba 0x3c2f380e70872) (w 0x212a001c07d0616 0x16f416f82490b32 0x281c51287850c1a 0x216442b80f909e6)) (q (w 0x13ec2f580031092 0x3ac18580e7083e 0x217a001c5e7001e 0x185c06ec627007a) (w 0x217419a865f0c2a 0x8041978343069a 0x46c2f788030f66 0x132407581010e56))) (q (q (w 0x215c278871510b2 0x179c001800f1092 0x1ecc63f860081cf 0x11fc2f780a50902) (w 0x141c0e48822837b 0x16440de841f0622 0x156442885b910ba 0x13d43ac82a90f26)) (q (w 0x37642c885701ba 0xb5419882010255 0x133408080dd037b 0x212442b84f10e2a) (w 0x1409685e70006 0x1284075800f01ce 0x4040de856c81bb 0x156406e86171092))))) (q (q (q (q (w 0x3c42b84f10e2a 0x31fc30240dd8bce 0x20c05a80ad0f66 0xd0c330885c815b) (w 0x355419783510b1e 0xbd42f787b30402 0x40407380ad01ba 0x1c5442c84c901d6)) (q (w 0x215c07c877909e2 0x179c001800f1092 0x68c45240ad8bd6 0x71c36e40b59156) (w 0x1ecc27a869f0342 0x1409680dd8bde 0xc07580ad0202 0xb7c51840e7801e))) (q (q (w 0x21ac0dec54f01f2 0x1ea20dfc7450e6a 0xfe421e856909ee 0x11fc2408541173a) (w 0x71e080802b0236 0x71c0fac1bf10cd 0x15fc05680e70882 0x12e41eb80eb05ea)) (q (w 0xc26484cd0ab6 0x39e00785e70bd6 0x71e2a081410b31 0x17bc2a0814103cd) (w 0x3c05680eb0202 0x71a106c5e701ce 0x2e743bb41c780d6 0x71c23f8481067a)))) (q (q (q (w 0x11cc04182a90ec2 0x834002812d0392 0xbd41eb84b901ce 0x3c07581010ab6) (w 0x179c00184cd0992 0x16340b440e7815a 0x2bbc04780990fde 0xdac02485ef0f66)) (q (w 0x13c42a084730e2a 0x2b408081cd0bd6 0x3c002812d01ce 0x684095416981d6) (w 0x3720d0c4f50d3e 0x2b400181690202 0x3ac0078005025a 0x1fe416e87fe81bb))) (q (q (w 0x1fb43f787f50fca 0x1fb417487f282d3 0xc08081a0838f 0x23c09541a1815a) (w 0xcba008c01108e6 0x1fbc3ef8331110e 0x144577808f0402 0x13c42a084730e2a)) (q (w 0x46c2f787b30176 0x6841b580110026 0x2b400780eb0202 0x4607380dd0bd6) (w 0x2d41888bb10715 0x22ec0cc40b59156 0xcbc09e8373060a 0x2d410089730662))))))) (q (q (q (q (q (q (w 0x273438a814100a2 0x13c42a084730eb2 0x59a05ac01309ea 0x23141e181410eae) (w 0xadc05a88f10346 0x11043d9845b01a2 0x2a142f7828b083e 0x3c08080250056)) (q (w 0x17ac05685e70006 0x1284008897101ba 0x16a2008c07d01ce 0x1aec0a0886b0bde) (w 0x40400888730a82 0x2b42f3800301d6 0x4a4001c0e701ba 0x2b143b483008023))) (q (q (w 0x219c3ee81be8057 0x13ec2f583370bde 0x44075830b0872 0x35a2056c003024e) (w 0x24f433f8293148a 0x185c57f80f91362 0x90c2b6845708b2 0x219c0f281df0882)) (q (w 0x44075833703fa 0x2b42648127083e 0xbec46540b58006 0x2ec52283ae8177) (w 0x23cc01e88f881a3 0x34414987770622 0x15642b6838d0c2e 0x3e449e84f50eb2)))) (q (q (q (w 0xc42068c2a90f26 0xcc45178201023a 0x13d43ac80d105aa 0x21ea068c0f9134a) (w 0x1fac455882b0a0e 0x1ecc34580d101bb 0x14cc2f585ef09ea 0x1ac1ee81c50382)) (q (w 0x40405a8069085e 0x13342ad841f0022 0x1f400180ad0992 0x1ddc188852680d3) (w 0x13d43ac8b9d07f2 0x12ec25c81c10bd6 0x2b403483d307ae 0x179c2648003083e))) (q (q (w 0x11aa034c003022e 0x13fc266847f0902 0xc01a806909fa 0x2b6301830a806b) (w 0x3ac43381730e8a 0x5dc2f787b30282 0xc01a85e702f2 0xd600181270022)) (q (w 0x26c205aca5b0679 0xeac1a186150306 0x24f44d28a45065e 0x1d140fe861701f2) (w 0x1cd410085e70ada 0x21cc449886703be 0x132400880eb0202 0xc2f787b3006a))))) (q (q (q (q (w 0x7043bb40d18bd6 0x70c49540e788d6 0x15bc4b84117838a 0x139419782d50b1a) (w 0x179c2ac82bf022e 0x45e03e80f9134a 0x19246b18421067d 0x185c1c783b90776)) (q (w 0x19e433f8b81055e 0x17fc23385c915ce 0x24f424085e7022e 0x2734154879301f2) (w 0x13fc2b487b309e2 0xa4c5de848108d6 0x1324235856909fe 0x2cc23f848101ce))) (q (q (w 0x1a426685ef0bd6 0x4040018011006a 0x45c09380d0822f 0x39c00140d18006) (w 0xf5c17a85e7173a 0xd406884a70972 0x79c0fa403581d6 0x120423f81b90166)) (q (w 0x442f585e7006a 0x49c03484cd0bde 0xe00180eb01a2 0x1692008c4970055) (w 0x219c39a87450402 0x13c413083bc8057 0x1f41ee40358ca6 0x2ce03e84e080d3)))) (q (q (q (w 0x32068c07d0a2d 0x1f426f400d80fa 0x3ae03e851881cf 0x1bea08bc07d12b1) (w 0x1f4649411b80fa 0x2be03e80ae823b 0x22094c07d1aa1 0x1f403c400980fa)) (q (w 0x1a141c88cea80f3 0xb7c0a7814b0c46 0x1f60fd81ff0c06 0x112c09a8299026d) (w 0x134427f8292827b 0x7e429e832a8297 0xe1c4ab82d5056a 0xd0c536825f1922))) (q (q (w 0x3c42482cd078e 0x85400f41739906 0x2b7c318816f033e 0xd8453681cf04be) (w 0x5cc641800f078e 0x1c6c118885e8307 0x60c15b82c70c26 0x320c5f685e910b2)) (q (w 0x213c0b987e3091a 0x354c07f41738bde 0xadc118885f0a26 0x320c5f683c70e36) (w 0x17bc5d08823109e 0x212c0b983670392 0x5ce0018a6281ff 0x8042c089630a41)))))) (q (q (q (q (q (w 0x60e46a83cd0792 0xf2429087531251 0x17ac0c1419f8796 0x60e448819f119e) (w 0x17a40d4419f8bde 0x2a542bd89270be6 0x3e429087790ea6 0x60c1e683cb0792)) (q (w 0x67e46a819f119e 0x60e0cf85ed0305 0x60e0c1800f114d 0x6ba0cfc3eb00d1) (w 0x303a0d0c09702b6 0x33620d1c1830206 0x36401083fd00b2 0x19a43ba87a7046a))) (q (q (w 0x860c1848b013a 0x29e09380a70375 0x5fe27e8c6b02fd 0x59a0d4c4db0095) (w 0x14045a541b98fa2 0x130a0e7c1830a06 0x77e02585690a0e 0x22aa05ac5cb0169)) (q (w 0x339c0d941e58616 0x12c34f84870342 0x79e0c184f50ad2 0x14fc0d983fb01e9) (w 0x121c5d641f58306 0x43c1d8844f0d12 0x60c27a84730e9e 0xcb44e2816683f7)))) (q (q (q (w 0x7fe0e686c483fb 0x1f6c1848401039d 0x1d8432786510a5a 0x7f436886cd127a) (w 0x9520e7c1671622 0x60c346420d8306 0x90e0c18692846b 0x1cc212ac1830d29)) (q (w 0x60c3ad42618306 0xa660c183ce8517 0x2762157c1830e65 0x60c39c42c78306) (w 0xbb60c186da85c7 0x1a2217ac1830d09 0x60c62f42fb8306 0xc760c1854c8623))) (q (q (w 0x29fa192c1831301 0x60c63043378306 0xe460c186a286f7 0x2ffa1d5c1830f85) (w 0x60c66343af8306 0xef60c18cc88777 0x339a1e1c1831a01 0x60c1f743c98306)) (q (w 0xf360c18cda8797 0xcca191c1830645 0x60c69643338306 0x57e0c1815e879f) (w 0x1a020ccc1830331 0x60c38143d78306 0xf6e0c1875e87b3 0x11121eec1830965))))) (q (q (q (q (w 0x60c44b43ef8306 0x10760c184dc882b 0x2a4a210c1830909 0x60c066442d8306) (w 0xb760c182dc819b 0xae20d9c1830365 0x60c15842b98306 0x1f60c1807c8563)) (q (w 0x1eca09ec1830279 0x4620c1c5ed0836 0x3c5564119834a 0x11060078598885f) (w 0x44a1b1c00f06c5 0x26412a411386d6 0x113e2408624888b 0x11fa22bc87b0fd5))) (q (q (w 0x12e400180af0816 0x5a43f1440b89fa 0xfc0c7828e82d3 0x1e41088a2702d2) (w 0xf7c1f484c7015e 0x1ecc235848108fe 0xc0da84b90bde 0x3e43bc84f10d42)) (q (w 0x179c27a868b08ae 0x10e427e84ff0bd6 0x1ee4523403f801e 0x153c2988a0680f3) (w 0x1ff2057c7b30876 0x11fa03cc0790ba2 0xeb419c8117098e 0x12e42f787b300f2)))) (q (q (q (w 0x273400181b509fa 0x278c21c85eb09e2 0x2bc2d3860d05aa 0x289401f85990492) (w 0x2c27880f9139a 0x13f427f85e70bde 0xc0da800f0bd6 0x11201fc30b0872)) (q (w 0x7ac1438af1039a 0x24e4232806d04e2 0x1437080eb01a2 0x179c2f7803f0872) (w 0x2454156846a808b 0x17dc48c406d9172 0x13c44e6806d0636 0x24da036c0f90ef2))) (q (q (w 0x12c17b846b055a 0xe3c1c482d50c1a 0x166412481cd00da 0x13c44e684ff0016) (w 0x84407c8a250ef2 0x17ac068847f098e 0x10e402284fd022e 0x179c01f87b3001e)) (q (w 0xfa405240458bde 0xfc21c804507a6 0x132c267403f8616 0xfc27e84ff08fa) (w 0x217a01fc0030872 0x1fb2022c8230912 0x1f2c57787f90c06 0x1ecc27a869f035e)))))))) (q (q (q (q (q (q (q (w 0x5f40a0800f0616 0x1b62f785e7007e 0x17241c785a30cfd 0x229432c83791172) (w 0xbdc4598ca30472 0x13c4350816d0282 0xfc0be84f30f0a 0x17bc3d985e7001e)) (q (w 0x164c11e85a480f3 0x21a41db820104aa 0x206a052c603118a 0x43408480a5039a) (w 0x1de40d7801900f2 0x13d407c85410d3e 0x124234806d0616 0x179c2f787b30282))) (q (q (w 0x126007803f02fa 0x212442c80ad1095 0x1ecc00785e70092 0x5dc0be81410bde) (w 0xb1a01fc5eb007e 0xcb452182e105ea 0x10d410d8a008093 0x1e613e839080db)) (q (w 0x2962118b3d0b6e 0x4dc06a801502bd 0x140c1ee40ad80a2 0x14b40d68403002a) (w 0x1b043458137026a 0xcb40fe80510e26 0x4f2057c1090cea 0x14b40d6801502b6)))) (q (q (q (w 0x1a2c09b8167132a 0x5608486c10d3e 0xa640ad85031631 0x3ec35b86b905ea) (w 0x102400b80d7096a 0x35e1848137026a 0x140c20080490331 0x14b40d6815b0036)) (q (w 0x1b343b68167132a 0xc2406b86bd0d86 0x1c4c5228651065e 0x42405780150f7e) (w 0xcec396404989b6 0xd3440840d78c66 0x28c05840eb91d2 0x45e2c88b1e81f7))) (q (q (w 0x5a627f867f0c4d 0xa5c0b6c3c90365 0x242c34f868b0342 0x10b20bec5051112) (w 0x52443d828100aa 0x21b4418858b0a0e 0x22b412a80cc836b 0x324083810310ca)) (q (w 0x13d434f81a10836 0x26c0ab82548207 0x3340d184730a82 0x1a7c0d08865115a) (w 0x111c235410789ea 0x13d43a784830762 0x26c0ab82f48423 0x6840d184730a82))))) (q (q (q (q (w 0x6ca0d1c4f50d3e 0xec400e83fb05ea 0x6840ab84ed124e 0x44617d81108437) (w 0x12a11cc50511a1 0xb1a11ec2c709a6 0x6841e481e709a6 0x106a138c4f50d3e)) (q (w 0x136c34c427d8212 0x14d2140c7fd1256 0x142411742878402 0x1cf2147c6430bee) (w 0x8bc42042ad85f6 0xcee1cd85f6845f 0x8040368101065d 0x71e26281c680db))) (q (q (w 0x129a1cdc63d099d 0x139c14940ef81de 0xad615a87b2875b 0xb8a1eec1411245) (w 0x18ec47942e38d2e 0x1754667864c87d3 0x9842fd80e9077a 0x21f448c8ae709ae)) (q (w 0x3a6256890f11fe 0x101c201c1c91075 0x70c42c84f50eb2 0x185448d830b11e6) (w 0xa42203c36709ce 0xadc0e68d750bde 0xe3c25583c707c2 0xffc2268673083a)))) (q (q (q (w 0x1a9c2448a790a26 0x185c09788ff1236 0xaa43e287930b1e 0x18c41208128825f) (w 0x4bc42383a71332 0x190c00781c91076 0x139c49283670daa 0xdbc4634129880e)) (q (w 0x1b5430b84070252 0x4a600788b306ce 0x1acc3788cf304b5 0x14c1ca83c90486) (w 0x434491868306ee 0x8dc3a08147021e 0x21f4463840305be 0x216400788b311fe))) (q (q (w 0x1a8438a86d70386 0x4be094891909e2 0x19419b834b0c99 0x1a9c53c84d709a6) (w 0x1f143da887d0c32 0xd7c09f40658552 0x3841e284cf0052 0x1df43cf81150e8a)) (q (w 0x278c102806702f6 0x19448d83a7193a 0x3c45982d505b2 0x4bc09489190386) (w 0x15d2014c1c91076 0x32743be80678c2e 0x118c11440e1874e 0x3842ae84111576)))))) (q (q (q (q (q (w 0xcec03240e1801e 0xa4070891b0a26 0x22cc09781c91076 0xa60948919001e) (w 0x1fe2032c6b511c9 0x15a424b80e1839a 0x3522014c02909a2 0x38208ac04b0616)) (q (w 0x216400788b301fa 0x2a0a070c90f0386 0x154c1ad848b01d2 0x135c26982c70dbe) (w 0x23fc48d8115180e 0x1d8457389191166 0x1de415487b50f26 0x2a0a074c90f01f2))) (q (q (w 0x134c472848b04c2 0x19941eb85ef09ae 0xaa43b0879301d2 0x243c48c800f11fe) (w 0x4a401480e10f66 0xa6014830a81c3 0x140c10d82710a81 0x135c235869f0e9e)) (q (w 0x239435a848b09ea 0x17ac074c8ff10fa 0x2464070802911e6 0x216400788b30252) (w 0x15e449440298386 0x404306841f0662 0x3860bb89ed09fa 0x20ec1ef85110639)))) (q (q (q (w 0x1fa40938165099e 0x1d1208ac4eb11fe 0xb7c0708115094a 0x13d43a78033118e) (w 0x13c438a84f31492 0x386245846b09fe 0x4b4002802503ed 0x129449483df099e)) (q (w 0x50416684fd083e 0xc542a080830ff2 0x38442c8109132a 0x11ac34f874f09fe) (w 0x2394245830b09ea 0x22cc2f685ef121e 0x136426a84d1001e 0xdea012c0291036))) (q (q (w 0x17bc03240e18136 0x4a60e5883a822b 0x2162012c0250229 0x20ec0d981a30382) (w 0x122c06683e908d6 0x23cc47f887d11ca 0x454014881b09b2 0x1d12012c5ef004a)) (q (w 0xfc26784a507e2 0x2bfc0ad8428822b 0x12440e28859029a 0x13dc26a84d90ff2) (w 0x23fc58d83010a0a 0x1d8423480291036 0x4a40f9412d8552 0x1a7c45981090fae))))) (q (q (q (q (w 0xc8a097c00f09ea 0x194c2ff88c70496 0xafc1ba84d509b2 0x1fe424b81b110f6) (w 0x246c0978859038a 0x804014881b025a 0x22cc01287b3121e 0x17ac15487930ec2)) (q (w 0xc08a412d801e 0x327c185411589a2 0xcc40a082d50102 0x71442c81090a82) (w 0x6c43fc803f1036 0x1c5409688f3022a 0x943d9820109e2 0x1d844598029121e))) (q (q (w 0x20600785eb0552 0x20448d86a70251 0x23cc08a81b10ff2 0x2061548761025a) (w 0x3cc175406580ca 0x13fc48d84fd0616 0x14743a28a8304ea 0x20ec0bc82a90ec2)) (q (w 0x1a7c06488590382 0x300403284d109ea 0x204472800f1166 0x943d980291036) (w 0x12340e287f880cb 0x20403285f081e7 0x4cc35a4065804a 0x80416f82030662)))) (q (q (q (w 0x3c459890f0616 0x231c47280291036 0x204278871500ca 0x33ea08ac0250f66) (w 0x198c2c784670576 0x32241a18349068a 0x151c185810105be 0x129428e874502ee)) (q (w 0x15c4540848b09a2 0x1c540648859022a 0x1d8434f874f1492 0xaa427a84f309e2) (w 0x3c45988ff10fa 0x20447280291036 0x19446380250f66 0x20ec07983e880cb))) (q (q (w 0x23cc08188590382 0xa440d800f00ca 0x943d9808111ca 0x57416f81ce80cb) (w 0x21640848049015e 0xd3447f887d0382 0x246426d800f1166 0x20ec014881b00ca)) (q (w 0x112c335828a8093 0x194429684b10802 0x6e449e8761148a 0x59c19986d10d9a) (w 0xd3458881fd0a5e 0x4f2040c10909b6 0xcbc0d6852d002e 0x1afc4d28761026e))))))) (q (q (q (q (q (q (w 0x136c1a686d10d9a 0x5c0e581e8802f 0x23fc43e808102b2 0x19448c80250f66) (w 0x216408480491076 0xa440d800f1166 0x1a7c06a815e802f 0x1c4c02880990d82)) (q (w 0xb5428d832d0cea 0x42400b88c7009e 0x943d9887d10b2 0x136c00788b3069a) (w 0xa440d80651232 0x70402488f31076 0x9441bc40179076 0xb3c463838f029e))) (q (q (w 0x246c4d582551576 0x100430b84ff079e 0x1a6402586a709e6 0x23fc43e856900be) (w 0x136c1a680250f66 0x42c00b80651232 0x206c00788b3020a 0xc2427240258052)) (q (w 0x12615787b10c52 0x10240d68765026d 0xd3434c80490802 0x19448c802509b6) (w 0x3c45980291036 0x144c288850d11fe 0x246426d805f002e 0x22cc014881b00ca)))) (q (q (q (w 0x246426d804b001e 0x126014881b00ca 0x206c03281a91231 0x64c54e405f8052) (w 0x1b044d58135031a 0x20664487130e1a 0x20446383a7059d 0x12402f85131236)) (q (w 0xd3426d8017004a 0xa440d80651232 0x150200bc00f1166 0x742d2402582ae) (w 0x164413401d8036 0x97c3d9402980ae 0x17e2378b0a8093 0x20610482430dc9))) (q (q (w 0xbec04b81590355 0xcc41a582090dc6 0x13c438a82df1912 0x35635a88e2815f) (w 0xa9a079c4930ad1 0x22ca081c1d303a2 0x22a4452882b00b6 0x154c12a877280b7)) (q (w 0x42e6998906820b 0x229441581d91155 0x4a614b8270822b 0x1c8446088cb114a) (w 0x282096c4f50d16 0xf0c38340a189a2 0x4be18380db05ce 0x4ce241850f0679))))) (q (q (q (q (w 0x15a436b874f0141 0x28624684f109ea 0x4d62b18565163d 0x150209bc10f02d5) (w 0x952070c47301c2 0x386070810f021a 0x1aca09ec61706dd 0x4fe0ae83cd11da)) (q (w 0x1e4c26984d704c1 0xa5c2698260829f 0x4d424586b51506 0x122c10d8a8282af) (w 0x5ee282814c82cb 0x1a60598ac300d1 0xaa435a814f08d5 0x173422585fa8167))) (q (q (w 0x1d741088514829f 0x64e3ea8134831b 0xeb20d1c48b1179 0x2e6429141a98002) (w 0x1c2417683fb080a 0x26e04d81368357 0xf8c0b081a105e9 0x11ac211869f03ea)) (q (w 0x231c27a856901ea 0x21a446288bd0346 0x1f4c2ad40f59182 0x1b5c09d816a826f) (w 0x4ee3b0874b0eda 0x20440d4817b11d5 0x73e2718bdc8373 0x6320f4cb8d07f1)))) (q (q (q (w 0x1884444418d895a 0x7ce0e981d710fa 0x20611381d10101 0x6b60d687db0985) (w 0x1b740fbc1cb0fe5 0x8541cb41fd9606 0x3c25484bf0c22 0x2d60d180b4840b)) (q (w 0x134420781cb1059 0xb243f68065016a 0x233445f8505117a 0x8262f28001040a) (w 0x19440684e70169 0x141410485e50212 0x410288bf119a 0x44c06281fc816b))) (q (q (w 0x71a062c4f50d3e 0x1cc02e80a1039a 0x44e27a8759001e 0x2374475850505d1) (w 0x3142f280650226 0x81405a84f50eb2 0x60c46e40b58002 0x60c45e41138d76)) (q (w 0x7dc03a41138226 0x17b43d9809d1a26 0x1d627a869f0142 0x1ecc32c83c31995) (w 0xee433f85ed0b92 0xd040bd883111d6 0x21b403088e503b2 0x15c40d2807511ba)))))) (q (q (q (q (q (w 0x1e1408685e50002 0x22f203ac11309e6 0x1d443488bf025a 0x1d605a800f0226) (w 0xd0440581cd0121 0x22ac45488a5020e 0x1d60078075016b 0x13d434f8d130e1d)) (q (w 0x133c38f87b28227 0x17426184e70bda 0x13d43a7800f0226 0x72441841c78202) (w 0x237440881d903ef 0x3160628109038e 0x3340e3c1cd1019 0x9437782550fda))) (q (q (w 0x1a7c0d088691182 0x39419a40cd89ea 0xd9c61f8bf30086 0x79c40684d1176e) (w 0x26c06681010212 0x230443488bf117a 0x1d427a869f018a 0x21c400d80ae8087)) (q (w 0xcc46cd806102aa 0x11cc2a086bb0512 0x269427a869f034a 0x110a030c2df01f2) (w 0x7841a38cfd0c06 0x237c0ec817b073e 0x1c8c371811311d2 0x14c1e482fb0486)))) (q (q (q (w 0x248c34181d304f6 0x26942b8815d0682 0x43416f80f9144a 0x7343f940af821e) (w 0x2bc46e805d0142 0x1d42b8800f00c2 0x6cc11e40618086 0x684096802505ea)) (q (w 0x22f414b87210136 0x230443488cb117e 0x1d8434f804300c2 0x9600782a909ea) (w 0x96012800f0169 0x1ad454184ad0a29 0x7ec215819305ba 0xdec0ac87490eba))) (q (q (w 0x40c03f82110e82 0x2734021c70f013a 0x13d427887610d3e 0x43427585710552) (w 0x68c1ed4061821e 0x1d614b88691182 0xfac49980d11815 0x134426040af87be)) (q (w 0x1d446680af099e 0x1ecc6bb807f0282 0x13d43b0874f0bda 0x43c08681a50552) (w 0x9403088cb0202 0x133c24f819e80c3 0x186030818280eb 0x180c12583c319f9))))) (q (q (q (q (w 0x13d434f8923035e 0x3e44d28cf3144a 0x72433b40b585be 0x20442f687b3016a) (w 0x15c40d2810d0212 0x21b445e88df11d2 0x72407540b580c2 0x2d42a084e50cee)) (q (w 0x69403088bd05be 0x1b52030c0250616 0x10a05ac3670d92 0xaa43b084eb0ae2) (w 0x1a7c04d84f1139a 0x7343f6404389ea 0x284021880d018b 0x10e012810d0212))) (q (q (w 0x32240aa80810661 0x10c0c1408185be 0x42405a88108087 0x11ea05ac8bd05be) (w 0x19dc00d80810396 0x11cc2a0833100a2 0x10c45e82df016a 0x69407c89a5144a)) (q (w 0x9418580610ae2 0x29ec3a08418804b 0x2843f585ed0f66 0x13d434f88a9034a) (w 0x9400788a5001e 0xf7c31740258bd6 0x12741ae81f90b1e 0x10e11f87ed054a)))) (q (q (q (w 0x22cc65186211171 0xac448a406185ee 0x33d40e8820111f6 0x94c03082df0c06) (w 0x13c44e680f9134a 0x2d628f8bae80c3 0x34404185a30815 0x2d4415817f0e82)) (q (w 0x2c42de85c9083e 0x1a7c12988b105ee 0x184279878509ea 0xfc0d2800f004a) (w 0x72c3fb40cd802e 0x51c10088390f72 0x33416f860319ea 0x3e44d2801704a6))) (q (q (w 0x33601284f1139a 0x1d042e480b51055 0x3c4588a7b0162 0x632072c253034a) (w 0x38406a8a83013a 0x5640e882011932 0xb7c3018cf5028e 0x1d8412980cd01ca)) (q (w 0x269427a869f0552 0x199427889cd01f2 0x3c012801700c2 0x90c39340cd89d6) (w 0x25406d82db073e 0x2d6419f82830132 0x1264058818b0d76 0x219408a88ab06aa))))))))) (q (q (q (q (q (q (q (q (w 0x1a8412981a51162 0x356012800f09e2 0x180c5ac8a2f19e9 0x199406680d505be) (w 0x26944e686a100c2 0x9400780f909e2 0x2452030c01704a6 0x13f2066c8fb05ba)) (q (w 0x35628f80b5195e 0x38615e82bb0795 0x3963d980610615 0x1aec3d2812f067d) (w 0x22ac43281a50932 0x3c417e411386aa 0x3c089412d8b72 0x3943d98061002e))) (q (q (w 0x21c447682dc8227 0x15f2097c15d087a 0x33407085630ac2 0x194c0ea80f90ef2) (w 0x43c194809504a6 0x4bc2a087a5035e 0x382066c4f50d3e 0xd644768cf50132)) (q (w 0x5740ac82950402 0x3e44d28253128e 0xf2a097c4f1139a 0x2ec2578563045a) (w 0x1ec413f839f0316 0xf0c2dc86530e4e 0xb5c1948327012a 0x43408781d505aa)))) (q (q (q (w 0x15043d2833f035e 0x1d640668665025e 0xaa427a87b50d3e 0x94c01285590226) (w 0x3943d98061002e 0xbdc583858680c3 0x289400b830b1162 0x3c45c802501f2)) (q (w 0x2440e5805a8177 0x6bc00780610bde 0x13d434f88b90176 0x15d4185405b801e) (w 0x35433e83730c2e 0x51c415851f0772 0x3c27987850282 0x13fc15c804a8177))) (q (q (w 0xe3c02a867f0222 0x16f42e4844901b6 0x22b405885290cae 0x13cc3c2800f10ca) (w 0x13d434f81af0032 0x28c407c40cd8a82 0xfbc2ca8bb281cb 0x39406d82db06da)) (q (w 0x22c417b80ab019a 0x3c43288ad004a 0x150408080f90ef2 0x5c02d80bb0616) (w 0xae40e4880a80b7 0x72c3f581b1010a 0x1aec32a87610032 0x69415481150932))))) (q (q (q (q (w 0xd544558865115a 0x4b202dc00f00b6 0x72440c40858076 0x940d28a150177) (w 0x3e451281091366 0x93c05840cd85be 0x153c304820b0b9e 0xcc400d82430102)) (q (w 0x7cc06684731912 0x3e451289a50536 0x6e16f815502b2 0xc2a040c4910621) (w 0x16c03080170036 0xdc421385ba8037 0xef4172846b1506 0xaa43e287610e92))) (q (q (w 0x172c47684f30f0a 0x11cc04481fc819b 0x1e74066837b021e 0x251c21e88710b96) (w 0x5c0ae81590036 0x13d434f82a90f26 0x266a00dc02500b6 0x1b2a044c9130e5a)) (q (w 0x18342a789150176 0x2894185868305be 0x5ec48a40bb81f2 0x21ec04f40cd91e2) (w 0x95435583bd1506 0x14c2dd409f846a 0x1e74476809f00aa 0x1e4c3b085cb02f6)))) (q (q (q (w 0x6bc27987850552 0x2102088c4f50d3e 0x23e441081d90392 0xa6c00b81f30222) (w 0x1504084810f021a 0x150408480bb019a 0x16c03080170036 0x724511401b804a)) (q (w 0x17840db85750b72 0x11644ae861714a6 0xdcc0e584fd0cfa 0x3541dc851f016a) (w 0x15640d2800f142a 0x13cc3c282a90f26 0xc2a05ac141004a 0xa4a05ac0b5037a))) (q (q (w 0xd3c47b8bd70a9e 0x17241a1879d17f2 0x19f433f81b70c2e 0x6c427f84ad09a2) (w 0x72c3f9849710f6 0x2d44a381190772 0x1e4c3b0814702ba 0x13cc3c282a90f6a)) (q (w 0x22205ac665004a 0x17f2044c91317da 0xd2c2ce8203044a 0x72441c83770d66) (w 0x153c2d988190112 0x95c17a860d0ac2 0x248c1c7827b03a6 0x1e4c185868305be)))))) (q (q (q (q (q (w 0x3e451289a50552 0x20e2044c4f10d42 0x23c440c81d90392 0x9541e7834e8177) (w 0xa5c2c884d3029e 0x23dc35a8a83012e 0x1d8443888ed11ba 0x204206ac2a90f26)) (q (w 0x35403981b50392 0xaa43b0829b034a 0x12fc27a87590d3e 0x2ec0de85ef0002) (w 0x43408781090112 0x2d42a081af0202 0x13d434f801b0cca 0x942ac800f00b6))) (q (q (w 0x17a400dc061002e 0x106c64c833080b7 0x117c186857480c3 0x1814101824b0456) (w 0x18342a8820106b2 0x69c081837b0ee6 0x28942d7815902aa 0x18408784f1139a)) (q (w 0x269416f801b0bce 0x9402d87b301f2 0x7343f84073801e 0x1fc3e580899022) (w 0x179c030810900e6 0x1a7c3d9801b001e 0x16c07c89a509ea 0x25ca030c2df004a)))) (q (q (q (w 0x266a039c37301c2 0xd1c2be8d9b0b1e 0x1dcc195813f0aa6 0xdec1b9824b057a) (w 0x43c02e83590c0a 0x3e43bc89a5034e 0x3c0128a2f128e 0x1ca05ac15d10e2)) (q (w 0x2d423983310132 0x5644a38a2f11da 0x3e44d2800f02ba 0x1ce01284f1139a) (w 0x41205ac1b911b9 0x164447440bb83ae 0x238c64c80b50afa 0x179c03f80f90ef2))) (q (q (w 0x43c08480950176 0x1cc2a081af021a 0x16bc00780610616 0x13d434f87b30036) (w 0x2a0a030c02500b6 0x179c4548a7b028a 0x1ecc0d2814106aa 0x1f4c31b83f880e7)) (q (w 0x3ca05ac3d30c72 0x179c45440bb89ae 0x1cc070c07f01ab 0xaa427a87610e9e) (w 0x6c02d800f0f66 0xfec1e7401b80c2 0x1304541815f07ea 0x230445e80f50346))))) (q (q (q (q (w 0x13d43a782a90ec2 0x4340878255034e 0x231c0c78029114a 0xff41f2405b90d2) (w 0x231c462811f1552 0x184194860c80c3 0xbec39e805b08d2 0x2294434810f021a)) (q (w 0xa407c8a250ef2 0x1e202dc8c7031e 0x183441385b705c2 0x22fc27f84fd083e) (w 0x229445e80f51506 0x3e451282a90ec2 0x740c784f30f0a 0x2314463800f08e6))) (q (q (w 0x16c2f780250036 0x3c463818f0052 0x50414d801b004a 0x59418588be803b) (w 0x21a446088bd0d6a 0x1d3c34f82a90ec2 0x6c00e85ef09ea 0x22f423880c4803b)) (q (w 0x742a08109101a 0x17bc00d800f114a 0x43415683e4803b 0xb64106405b821e) (w 0x11cc198809905c2 0x2032030c0f9134a 0x3ec03081091336 0xd442c785951196)))) (q (q (q (w 0x1de446388c1076e 0x3c452820101f2 0x71a030c025118a 0x231407e87ed0212) (w 0x1ce00788a5004a 0x1e600d801d0f66 0x254062c3050331 0x11cc198832f0132)) (q (w 0x80403080790a82 0x2294462801d0f66 0x9400780f9134a 0x314197401d8036) (w 0x14410080990662 0x9e4121825c804b 0x69c1ac860500ae 0x1ca02bc10d021e))) (q (q (w 0x16434740618036 0x1e4202cc097035e 0x72030c01d00c2 0x35dc3c840738bce) (w 0x694030847300e6 0x1a200dc01b003a 0x940b5401d8006 0x9636b871502ce)) (q (w 0x5a2030c93510bd 0x13fc5dc40698b92 0x18ec23585ff1046 0xaa43c9895f18fe) (w 0x86410080a280e7 0x94c279878510ae 0x6c039885080f3 0x16341808914812f))))))) (q (q (q (q (q (q (w 0xc0446640a38402 0x217a062c8bf0fda 0x3ce42887e30602 0x11b2008c2bf0021) (w 0x367426040f58d8a 0x44e29c801e820b 0x26c443782750e75 0xb7c503860c822b)) (q (w 0x3e4512884b10ae 0x163c2cf8c4a8233 0x169a08fc6430cb6 0xa643d7811f0c2e) (w 0x12b45eb81e907ee 0x13040d18a8309a2 0x13d434588c1031e 0x13cc3c280f9144a))) (q (q (w 0x14141858850825f 0x215c429846b0166 0x213c09fc5af18ca 0x44a0a2c01b0a72) (w 0x134427f82930616 0x51442e86b508d6 0x78a0a2c84f0a72 0x19141dd898f081a)) (q (w 0xa5c54185cb0b3a 0x217442f823b0d6a 0x214c421884b109e 0x1f143c984f50d16) (w 0x36741ea41478552 0x51600d814482ab 0x52e35a814b08d5 0xaf415d821d05c5)))) (q (q (q (w 0x1a8428784ad080a 0x1ad4235839d017a 0x94c421885309e2 0x1a43ec415990be) (w 0x213c1dc885108d6 0x83c24a40698036 0x201c034885f0c4e 0x213c29c830b10a2)) (q (w 0x6c425801704a6 0x57627b88aa80d3 0x22b40a580b3116d 0x1e6c3f9414b8cca) (w 0x31416f84970ffe 0x11ac34586a10272 0x3163bb84f509e2 0x5962688173126d))) (q (q (w 0x5c09585eb00f1 0x1e62f3801b1096 0x6c20b4c5131879 0xa520b5c7ed1b3a) (w 0x1ecc32c8d550bea 0x13c44e6854f0bde 0x13cc3c280f90ef2 0x5944ae856882ff)) (q (w 0x5ac00b85eb02fe 0x7142f384f50d16 0x312a0bfc0790386 0x5cc14c818f0f5e) (w 0x12b428884d109b2 0x1fb4416887b0362 0x1a2c33288c1101a 0x190c07c8a2509ea))))) (q (q (q (q (w 0x2e425281be8307 0x4ac2f586030282 0x5c0bf8183007e 0x1e40e081c50386) (w 0x180c095417f8bce 0x5543d487a302a6 0x1e8443d87ec82ab 0x20e44ae863a8307)) (q (w 0x185c304854f11e2 0x2894061817307f2 0x5540c182df01f2 0x1a2c0bf841309a2) (w 0x70c2f3801709ea 0x55603c81c1038a 0x20b20b4c5cb02d1 0x4c646687ed0262))) (q (q (w 0x8844d881690e75 0x1ffa0bfc03f094a 0x12c0d881390a26 0x1a2c0bf84d10ad2) (w 0x4e615487c509ea 0x5fe24b81690ffd 0x55406281390261 0x7040e285e7002e)) (q (w 0x179442b407980f2 0x213c429885d0166 0x2ce33285af0a72 0x2cc1b380670da9) (w 0x31fc22840678036 0x214c0c581cb0516 0x3224186862a8167 0xf7c26781010aea)))) (q (q (q (w 0x144414c831d0f5e 0xb7c42980b31046 0x13d43a784d10552 0x11ac25684f10e2a) (w 0x2ddc03940b38d6a 0x17a43d980b30c76 0x19c40184d909b6 0x212c16f85390cca)) (q (w 0x16bc00d884f0d6a 0xe430283e680cf 0xc743d98c7f08ba 0x1f8c26c85e90e7a) (w 0x143c0e588030356 0x217c02285d709ee 0x1abc42985af00ce 0x1e4c27a868b0e9e))) (q (q (w 0x14e423584ad0552 0x1e400d884f0d6a 0x1c3c03e81248073 0x214c0e681c91046) (w 0x13c44e6884b1086 0x1e401c80170232 0x4f437640678036 0xecc4f28c3f0e36)) (q (w 0x1344425811900ce 0x11ac27f884f0d6a 0xe400d80790a72 0x1b9c1a1844280cf) (w 0x200c1ec86630ae2 0x143c2c7822d0232 0x51c0ac80bd0bae 0x5c033885f0476)))))) (q (q (q (q (q (w 0x1a2c38a87930072 0x13c4154846b09a2 0x14e416f86b509ea 0x6c429884b109e) (w 0xd14101403980f2 0x15d4306862b0af2 0x136418e82990f5e 0x64c49b8157103e)) (q (w 0xb7c31d85110bca 0x16bc6c9816b0f46 0x13d4345874f0cca 0xaa43c984f10e2a) (w 0x11ac25680f9144a 0x21aa033c6c50ad2 0xc7425283df1822 0x1edc10984d90a22))) (q (q (w 0x22f43d0880d105a 0x12b427f85af1182 0xafc4c2407389a2 0x20c43f088390126) (w 0x49c50f833080fb 0x185c29540b38202 0xb7c26884ff0aea 0x13d43a7806700e6)) (q (w 0x714362846b0ad2 0x1e401c81c30382 0x8bc13a8da880cf 0x133c1f6833880e7) (w 0x1ecc0598115016a 0x1cc2f285e9094a 0x1c5427f8daf0426 0x314278846b09a2)))) (q (q (q (w 0x19c2a282df004e 0x71436281c10386 0x188a033c0790072 0x17b43d986030322) (w 0x18342a789370167 0x70c08287a305be 0x3e451280170382 0x1b14033846b0ad2)) (q (w 0x41603c8039038a 0x18342a780b311c5 0x70445e883105be 0x11ac07c8a25002e) (w 0xe40e286c500ce 0xf7427e40b380f2 0x1cf4292841f0b6a 0x206428884d905da))) (q (q (w 0x1d3c306854f1072 0x13fc07c8a2509ea 0x4da08cc2df095a 0x1344419821f07be) (w 0x3dc4d988f0824b 0x4bc16f8119024a 0x3e451284f50e9e 0x1e4c09a856908d6)) (q (w 0x10fc02141198552 0x13d43a785ed0f66 0xaa43c984f1139a 0x188c543836e8087) (w 0x10c16f85ed0f66 0x5c0e081c30232 0x1b14033846b09fe 0x41403c8039038a))))) (q (q (q (q (w 0xf4c2a440438166 0x167c2a7858f03d2 0x47a059c8411072 0xa6430487af0c2e) (w 0x208448a84d90a9e 0x289405984890a22 0x1cc26884ad01f2 0x2ce2358daf0ad2)) (q (w 0xb041ec83450d2d 0x119c0a788210ffe 0x89c331858f0b3e 0x40464483310686) (w 0x147408a81770a8e 0x7cc03984a50166 0x3146d782df0326 0x15a426880430a8a))) (q (q (w 0x1b140e081c308d6 0x1d3c00b8039038a 0x1e4c278871509ea 0xe603380790552) (w 0x1fb446581ed1189 0xefc2d64043901a 0x1f844008839107e 0x14e409f885c80cf)) (q (w 0xe42f3801b109e 0x1e618587a880e7 0x70c033863b0ad2 0x1cc0e286c50382) (w 0x1552039c0390bce 0x5141c181c501ea 0x179c2f2807304ee 0x36a2039c039001e)))) (q (q (q (w 0xa02059c5690912 0x125c3fe87df0b22 0x31603380b312ba 0x3d601c85e70289) (w 0x7042f386c5019d 0xe403980f5038a 0x201c04b812a80e7 0xecc18581cd0392)) (q (w 0x214c01c866507ae 0x6c42b885d00e6 0x7bc0b48b76812f 0x16443e2809710be) (w 0x212c42e88570552 0x25e039801b002e 0x33e18582330f51 0x42c4ae83d70ff9))) (q (q (w 0x1ed406785690362 0x13d415487590d16 0x7140e1804300ce 0xe433280970382) (w 0x70c0e281c1018a 0x17ac0344043812e 0x10c2f687b300e6 0x3dc03c40678072)) (q (w 0x15a46c98d9d0f46 0x7140e085eb0d8a 0x5c01c80670386 0x39a021c04300e6) (w 0xf0410a85df08c6 0x160c3078633190e 0xec254812d0ab2 0xe40218073001e)))))))) (q (q (q (q (w 0x72c18580f28077 0x212c42f81691046 0xc2c41940438036 0x19e42087e10602) (w 0x18ec0b4830b11f1 0x19c15487c502fe 0x70409884f50d16 0x1a2c3e28043038a)) (q (w 0xe401d84f50552 0x20c201cc073002e 0xee3f087a308a6 0xec6d485130cdd) (w 0x9ac3d9403b804e 0x19e14d80be8087 0x1eca034c29b04e5 0xaac3d9407384d2))) (q (q (w 0x25e14d82d280f3 0x1eca05fc29b1801 0x2fb43d940c58236 0x3ce14d87dc819f) (w 0x10da07ac29b0b51 0x2a43d940f78536 0x41614d84548153 0x1eca085c4330f65)) (q (w 0x3fc3d940338066 0x45614d81ce81ff 0x1a5a042c00f0109 0x13412586a106ee) (w 0xd4278814b07b2 0xafc2b4821109ea 0x179445882b30b2a 0x179c454848d0126)))) (q (q (q (w 0x22b443288a50f22 0x7143f581c11056 0x6c42481c31016 0x46601c800f1166) (w 0x144c2f380d31151 0x70441581191172 0x6c42481c50fd6 0x34e01c800f1166)) (q (w 0x15dc25282210055 0x13443008653010a 0x1c40d882bf116e 0x1e4c0958ca3085e) (w 0x1fac01f82a90ec2 0x22c400d8849038a 0x16bc2ac800f0072 0x125c31d402b81a6))) (q (w 0x704415802b1156 0x6c42481c50fd6 0xae2f5800f0072 0x144c1cc831b01a5) (w 0x704415802b1172 0xe4452801b1092 0x2b801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(1,1695895),(4,101716369547399),(6,98967590600843),(7,183),(8,563008783400689681),(10,8701401335480732963349955216662553),(11,1917034),(13,1523743),(14,116562125750425),(15,1135026963468648478),(16,31738066297035253656862751),(18,1072090532207288853196399960086),(19,1135020366265188440),(20,58830448975883),(21,1695930),(22,9187406389748275994639),(23,14496686215),(24,76472158959928907233878031),(25,12550660142),(26,69520835506133846121111594),(27,9298276025714573770782),(28,1523767),(29,106394770402106484743930000),(30,68727262240860),(31,14698537099),(32,1288072927291629590),(33,129205167022126),(34,1134993977985597470),(35,932356183070220359),(36,102815948431406),(37,753752),(38,15827522603969639751694),(39,120409074057373),(43,2150190451166623591223145204506647),(44,1504359511006371851),(45,193140409412957761349448032266),(46,8043600154838469697559),(47,109412398843081409199398927),(48,1135035759561908254),(49,9298276025717795029144),(50,16712024170),(51,7600707155339020124207),(52,1053936882281431087),(54,108210298381827194577412143),(55,138553096110160),(57,102815813951534),(58,1040451924943011990),(59,128658297176111),(60,11879669806),(61,981870490338172944),(62,747785304563758726295350272028),(63,43433863667738),(64,63140865398124028221031242144504488008),(67,130304208887976),(68,113254932348944),(69,9298212975317508284491),(70,1630431714076123171),(72,7600878292668978028559),(75,797231703320035375),(77,1288072927828500487),(79,58488567363346525085653209428936179718),(80,5301854225),(81,7140032171785137712140367245467687),(82,60149737269758787654810196241998233606),(83,87421510361223),(84,74961887160647514367918126),(85,119309226369078),(86,26127463994133958726140578879988668452342176333839),(87,6774951275103082976967594053328927),(88,517973337956999210),(89,1135043455740411933),(90,1121522765549707379),(91,100949254013981303954333769),(92,113810125045895),(93,991305),(94,68726658031664),(95,128655411011631),(96,842260551895662620),(97,1121516167875862643),(98,98967925874734),(100,10551893424772149927961),(101,70730646877534465519370282),(102,1135033564565127194),(103,136901815509038),(104,139103053766856),(105,1523818),(106,129204830715958),(107,9335174024062582308978),(110,12987489712676319395894),(111,9335169528160744595608),(112,8670789399465639010330),(113,9298276019114752237646),(114,7718322226),(115,16711885004),(116,70729761051008010191036447),(117,9150512885651294593079),(118,103366643761299),(119,119860995776627),(120,1204338),(121,8633918497493259206703),(122,70729060223369592003510319),(123,1053939631060500527),(124,420),(125,4243233078741328805926),(126,463901001343295505),(127,1121483172526538782),(129,166029410197518),(130,9335106446426121797679),(131,6715024713830700933145),(133,842267148361449518),(136,36223998451289713939611785541495963654),(137,1135026966690512926),(138,9187523510829667917871),(139,1657391190574424143),(142,98967590625448),(145,981898528287678579),(148,58488486233713854094288963519931211799),(149,1695790),(153,193522435743821),(154,24696889423),(157,13024374137544222433294),(166,6174760986),(168,50583642038301),(174,981884782714159158),(175,222846737750257574251306500102),(176,50032745373715),(178,1117006517242740825),(179,157232243359766),(182,2028471244718193098221957549318154),(185,15503917263),(189,8389353498),(190,8701777678319803991143162963025943),(194,1139513522142937256),(195,111230326025554214737625135),(196,12765628834750780792858),(203,74961887246206011011874872),(205,12175837419852752576522),(206,931007081019862663705517293598),(208,1288079526508879883),(212,9335174017464841478258),(214,1585386929427292248),(215,157232243359758),(237,94018043199622),(238,98416089710726),(239,119860592574493),(241,14905419600110310195234),(242,100063209275446),(250,117269752556261899925921871),(251,113259965956124),(255,13825679441),(259,990912328303599755),(264,5302231054),(267,9334894774494520754291),(269,454664764135694342648345186766440924176411),(272,118761148637319),(273,8634058098081557733406),(279,1135043456009134108),(280,139104932552885),(282,1787947744971800582),(284,563016481593196635),(285,111230473617514606793392158),(290,708177872841365309530366246959),(291,1135026966689980494),(300,10994520702001000833034),(307,6936818032266620067982),(311,1135044010798555251),(314,8389255197),(318,355814610286403609),(322,1135043460169924701),(323,8486150822492593578023),(327,5755947167478973161532),(328,13577938674013013082160),(336,99517681762351),(340,413),(343,1824012830304206920),(346,792727004046802990),(353,102816485163122),(354,856730678146176996341057290266),(355,1747451636638908488),(357,120409073991837),(359,1139514067938369561),(375,71031291804385585078034547),(377,190221686366234),(378,1751918947952836614),(379,8634112154473641828406),(380,9297870661063897899023),(383,819754100241612915),(389,1794162),(392,63140865398124028221031242144504447048),(395,297137347494716228791800496162),(399,12322906976431257542670),(400,247605539200129040543652315146),(402,37782953631507184999530530),(412,76171514150217021142925427),(414,23623073872),(424,13208413755560050876454),(425,414375148263784470),(427,100954604024655382099607599),(428,463901001343385614),(429,7261360160768999016160686343028808),(433,1116995523871875224),(456,17531121683048928624328710),(457,76473708729631534552023155),(461,981893580485443699),(468,1117005967889989662),(469,517290344743221005784890492409459530735650),(471,15089589791726120427526),(472,1504246261309063182),(474,136353267515484),(477,1824026575273435208),(484,14351814606019314769930),(487,1837523629790265373),(492,1837523629521862681),(508,1121530463070650568),(519,409875946682949654),(520,139104597409979),(521,1585386926072004696),(522,123623216840922668260892686),(523,14832746610),(525,43433863667734),(528,1837523629186359375),(536,134702188298408),(544,842266599142604915),(546,123614399202678192780468234),(551,114907354587184),(552,27649482800),(553,5906227217),(559,29922832695026112912244742),(565,753744),(569,2080555022),(573,927828394320977935),(580,8389263389),(583,15705333875),(592,1745010),(596,139104933027954),(603,61816606874977397543443053778834194486),(606,9335169523759611019379),(613,1777756),(628,129207449108594),(631,66528238829624),(632,432),(633,416),(634,428),(635,8389353552),(636,199018853261347),(654,127008089825415),(656,424),(662,23623073880),(666,1035907085977919535),(667,16443138162),(668,113260301525022),(669,15436898419),(672,2080587798),(673,14832746655),(677,59380607942735),(683,9298276030114096889970),(684,15705358563),(692,720976),(697,23287529552),(698,7785570354),(706,13825728593),(707,563013182521401386),(708,708176662587380121594640662619),(710,8486322008206566809616),(716,6899902032168378056819),(722,517972787932479526),(725,56826413437437135541125235),(728,66528238952536),(732,1139547610090455154),(735,109417084888092659004588074),(737,1288059732078313497),(739,106394770402113085169139856),(749,68727262249052),(751,1139547610761625714),(753,76473708729631534216478835),(770,463901001410535438),(776,1139547609687883890),(787,1135026963468754974),(790,851280397144834163),(792,6936818044912748806259),(794,1103481976277581939),(795,138554908246131),(797,6107562013),(800,100067639189619),(809,26391433527334),(835,193522435817501),(837,3514721),(839,183623744045070),(843,15089887040847405711394),(847,3514655),(851,8389328925),(855,3514641),(858,720975),(866,13825605713),(875,3547423),(885,3186987),(903,1892398),(906,3547447),(909,810742502202261534),(933,3383631),(935,3514703),(937,3481935),(938,3383643),(940,3514715),(949,1139513522478481561),(955,138553096110173),(956,3449191),(957,1139544861848338604),(961,3383659),(962,3416427),(968,1925166),(972,3481969),(974,202317388111945),(977,1116978479696125980),(980,1117012564556595289),(988,1360112928807968785),(990,990912328102273183),(997,1288055334031802385),(1001,1139547610359202005),(1003,10551947467966604615705),(1005,193522435842136),(1011,716152614362857488),(1031,102815746990234),(1043,58830449360938),(1062,193522435842127),(1075,819735405792378934),(1079,927821796849270862),(1085,23623073809),(1087,6604650535400697315462),(1128,563016481593196636),(1174,196819561537571),(1177,12322780866295170981919),(1178,1053929182612791326),(1180,9298145413631751454874),(1198,126453501706321),(1201,3481959),(1209,11142297321521979711530),(1219,11142315338119512449038),(1222,1657391190574424112),(1226,1288059732078305294),(1228,139100771778736),(1234,3449143),(1237,3416379),(1240,1134987379708313724),(1244,3481903),(1252,932332544376094859),(1253,1139547607473193129),(1254,3547439),(1256,3416445),(1265,139100771729562),(1269,842260551895662682),(1280,1612355193964904486),(1283,8633787858466026315806),(1298,3449203),(1303,8486484158686758821927),(1305,9335151499467107565724),(1309,102816753819802),(1314,1693419988129865753),(1315,9298275992726473170974),(1323,1666400589724934194),(1336,5829855740959857762334),(1337,113261912137782),(1341,7600878300365559554063),(1345,23623073871),(1348,9335110971468977643707),(1354,3481963),(1373,139104597278907),(1375,1711436585058926652),(1378,1657393389530382384),(1386,1135043460975263849),(1391,102815948423322),(1398,136905573990569),(1406,12617973809),(1413,1630371791766306890),(1421,8389353560),(1427,1135020366264770641),(1446,1612355193965133894),(1458,102816283861146),(1472,139104060407995),(1484,1657393389530579024),(1492,102816485294234),(1506,1711436585663029340),(1507,14020088512500852416604),(1521,9150404784419448447030),(1522,1139539913106481325),(1527,139100771664026),(1529,127008089751687),(1546,990912328102273181),(1550,136905573728345),(1567,136904701575337),(1573,112443752373287390525800532),(1575,87421510377614),(1577,13651153627726985224245),(1578,8043600130098720235574),(1596,127004196847646),(1599,711647909250457630),(1601,103916399476766),(1614,139100771729578),(1617,8633913996085943459883),(1618,8043483057952845250653),(1693,1135007167763120182),(1706,108203104088588605979025455),(1718,139104597393589),(1724,927820693310414895),(1750,1135043456009175133),(1759,1135035762783133774),(1763,114857251076358489888112700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xabc18587b1096d 0x135426c84db0a22 0x3e4229846b144a 0x202c0e0882b115a) (w 0x123406985af0386 0x7143f5802b1152 0x3c01c801b1092 0x6541bc40718cca)) (q (w 0x1a2c02680c71506 0x1bdc37e89ab0d5e 0x328c04982bf130e 0x70441580710e1e) (w 0x123406985af114a 0x7143f5802b1152 0x3c01c801b1092 0x13424488b8809b))) (q (q (w 0x22a424681c11056 0x21240e287eb0056 0x13600780390036 0x54c28385730311) (w 0x22a4246804d1156 0x20ac3f580d30056 0x229442481c1038a 0x6e00d800f0072)) (q (w 0xae2b385610c11 0x45201cc00301ad 0x842a5404d8b42 0x1c60ae88b88043) (w 0x21641886a711d5 0x2662049c36b0035 0xe9c024839300f2 0x18d43bd40c78036)))) (q (q (q (w 0x85c64e80ed01a7 0x31e00d83a7018e 0x2a0c2378415079d 0x4663c880c6822b) (w 0x16ec27f841f1829 0x244c48a85cb11a2 0x13c16a80e50a9e 0x46e00d8521152a)) (q (w 0x47e48985871241 0x22e442f88890229 0x16fc4138b4d0aca 0x1d842a780b10b0e) (w 0x258c27886d70552 0x2ee05d8521152a 0x45648a827511c5 0x8bc08f80bb8176))) (q (q (w 0x4ac12480170236 0x496165801a8237 0x11cc06c80290721 0x9e415a8083035e) (w 0xa440fc8023056e 0x16441a88b4d0476 0x1b5c15487930a9e 0x24c290896309e2)) (q (w 0x2a0a011c0bb022a 0x8bc01188e91b5a 0x1d8400b812b024a 0x1e4408c811b0552) (w 0xe9c06781848053 0x307206cc01b0462 0x129421885690b56 0x13c0e580cf0d8a))))) (q (q (q (q (w 0x6c024816f074a 0xbe40e68820809f 0x5040d785c3019f 0x13fc413841f09fa) (w 0x23ac48a8a830a9e 0x1b5c15487611172 0x20e208ac24909e2 0x46e2c388e304ea)) (q (w 0x3640278249022a 0x3fc3c880170092 0x24c00d812b0052 0x6c10b80d8809f) (w 0x312c1e487ac822b 0x107c27e81410a82 0x153c27f84ad104e 0x245435a8a8300b2))) (q (q (w 0x1d8445c888911d6 0x1d4c27886d70552 0x46c07c8a250a42 0x2ea4320838c8237) (w 0x424067412d8036 0x27a067c8b911d6 0x20ac41a809f821a 0x237c04f412f8032)) (q (w 0x6409782751152 0x124c2448838813f 0x14c2e5809f0f3a 0x1e4c3b0811b03a6) (w 0x6bc2a080cf0552 0x49408a812d0282 0x3fc00b812b009e 0x190c3c884f10dae)))) (q (q (q (w 0x217a014c0930052 0xbc400d404f8b0e 0x27e1d0801a80a7 0x6a067c2650035) (w 0x10c00d411584da 0x46e0b7801a8087 0x6a092c1790035 0xdfc00d412d82ea)) (q (w 0x4c60b1801a825f 0x6a09bc1710035 0xe2c00d4139870e 0x4fe1c4801a827b) (w 0x6a0a2c38d0035 0x24c12c4147870a 0x126024801a8297 0x6a039c0730035))) (q (q (w 0xe8c00d414f874e 0x5561be801a82a7 0x6a0abc2630035 0x1dac00d41598702) (w 0x58e4f5801a82bb 0x6a05fc0bf0035 0x2f9400d41699512 0x3b6076801a82d7)) (q (w 0x6a0b7cb810035 0x2fbc00d41718882 0x5de4cc801a82eb 0x6a0bcc5ab0035) (w 0x272c00d417f95be 0x61651d801a8307 0x6a0c4c0930641 0x320c00d418b8822)))))) (q (q (q (q (q (w 0x63e64e801a831b 0x6a0afc09302bd 0x30400d4193840e 0x37e06f801a8183) (w 0x6a079c0f30035 0x305400d40f581ea 0x666318801a832b 0x6a0cfcabb0035)) (q (w 0x203c00d41a38f7a 0x69e5b2801a834b 0x6a0d5c2ef0035 0x99c00d41b186c6) (w 0x6d62cc801a8367 0x6a0dbc2170035 0x278c00d41b98586 0xc60498030837b))) (q (q (w 0x6a054c0a90035 0x8c400d41bf9752 0x416082801a838f 0x6a085c10b0035) (w 0x24c07f401b8066 0x29604980a48067 0x15a056c0930159 0x24c01240578126)) (q (w 0x36c17b860c804b 0xa41854093821a 0x161c45c4029801e 0x72c2e340db9162) (w 0x73e11780ff8392 0x1e4415487610176 0x4ac3c88017023e 0x2ee01481190492)))) (q (q (q (w 0xaa43b08023039d 0x5c05487910047 0x46405d812b0f22 0x14dc3bd40a98052) (w 0x124021814f037a 0x18a08cc1750152 0x5541e380ff0012 0x1240dc80c50aae)) (q (w 0x10c15487610ab2 0x10e09a88de8013 0x42a031ca7300e1 0x46405480f10012) (w 0x11aa004c12b0052 0x6943bb83b503fe 0x2409581190052 0x23a41428a828013))) (q (q (w 0x1d8400b80c70046 0x4ac3c880bb0552 0x34c09c40238052 0x7d4277407181da) (w 0xf240cb83b500ba 0x1540e483430122 0x16ec0c081770396 0x13e4124807300f2)) (q (w 0x6bc2a08521152a 0x1560a084f10dae 0x154039c537031d 0x10c07880170012) (w 0x185c3c882a90f26 0x40b785c9033e 0x15609580230052 0x154427811710ad))))) (q (q (q (q (w 0x5bc2e482a90f26 0x4ac01180290002 0x2a0c02c816c80ab 0x23a447b85410f3a) (w 0x15442e8913116e 0x5bc02185c909f2 0x1d843c9874f152a 0x13d429080010dae)) (q (w 0xa400b84f10552 0x8c09580090282 0x5f416240238f22 0x24b408888f911d6) (w 0x258c27a87590b22 0x1504087810d0a42 0x2214088892080ab 0x1504087810d00aa))) (q (q (w 0x246407488f280ab 0x44c03180cd00aa 0x50401487910046 0x362004c12b0012) (w 0x86a011c1750092 0x122c35a8a83011a 0xaa43b084f10dae 0x148454a84f50e9e)) (q (w 0x12615487930086 0x153c3d684ad1895 0x1641e486b51506 0x237443888f111e6) (w 0x1d8427886d71156 0x289427a874f0552 0x41c454405581f2 0x8c00440798212)))) (q (q (q (w 0x2363e980ee8047 0x139c2b4848b1021 0x15403c808d09a2 0x504332864302ce) (w 0x1e4401984f10dae 0x430840338256 0x8c01985b9025e 0xa409587910ab2)) (q (w 0x172c18840238012 0xce45688b30922 0x16404d81610149 0x246c475808b0a9e) (w 0x1b5c3c888f9122a 0x2a5427a874f09e2 0x1bac0a540558a42 0x142c3ce8279058e))) (q (q (w 0x1642c385cb017a 0x23c447981331506 0x13c436b88dd11da 0x1d3c15487930ec2) (w 0x36fc065407989ea 0x16541ad40918916 0x9ec187861f0312 0x23946e385db0a9e)) (q (w 0x12424888e31b7e 0x1f143c987910086 0x13dc29089630552 0x2440bd815b0a0a) (w 0x6b403c84f707fe 0xaa4031876100aa 0x20ca02ac1130f22 0x28413a87f30396))))))) (q (q (q (q (q (q (w 0x7d203cc8dd11f2 0x26c541816105ea 0x23ac04586b50342 0x13c436b88891236) (w 0xaa43c980430ec2 0x12446df83108123 0x13dc28283ff0916 0x10c03c80910fb6)) (q (w 0x1f143c987610c86 0x44c3c880630552 0xa4011812b00aa 0x2600d800f0012) (w 0x6e42b804f10b1 0x23c447c858711e5 0xbfc18983c68047 0x36c45940298c5a))) (q (q (w 0x1fe42c387f68087 0x21045e2883a809f 0x6bc00c854080ab 0x2200cc4f50d3e) (w 0xd841e340098e1e 0x1e8c28387a880f3 0x1632048c46b0ad2 0xd41538c7f0f72)) (q (w 0xd629089b908f6 0x23da04dc6410379 0x28c51740a18b12 0x29619283aa8147) (w 0x2a61da8b270165 0x8ba059c641034d 0xd40e680b30152 0x26c12480090bce)))) (q (q (q (w 0x28414788208153 0x73402782448143 0x5243eb87cb0142 0xe3c117803f0046) (w 0x10c09f81a701e6 0x13e27a869f0036 0xda419581cd0b19 0x1a41e381eb0686)) (q (w 0xbfc00587b901ee 0x269402782d502aa 0x6c29080f91372 0x2405480770086) (w 0xfe2027c09b0492 0x18dc1e884ff0996 0x2bb2050c93909fa 0x2843bb84cb0c6e))) (q (q (w 0x179c01a81cb0b8a 0x92400480cf023a 0x15201ac04f0136 0x5341fc81490c2e) (w 0x134415487c50186 0x8c0e587770096 0x14d42c387fe80ab 0x28c1538653011e)) (q (w 0x1a2c00d804300ca 0x28629089b909ea 0x2a601f864101e5 0x2202ac24900a9) (w 0x13c05480550142 0xd404d82490036 0x2401a80770012 0x13e3208144806b))))) (q (q (q (q (w 0x217448980fd0ff9 0x246c56a8d5480ab 0x13a050c8b9122a 0xb441e34035806a) (w 0xa342f1404f86ca 0x15c0d740a9897a 0x13d434f810308e6 0x4fa02bc5211372)) (q (w 0x17040c540b382a6 0x2f657e89728177 0x295a062c5211372 0xf62063c0f9144a) (w 0x170c3538451075e 0x72c15b88191072 0x31c4898079039a 0x21e448a87b90fee))) (q (q (w 0x13d434f82a9018a 0xac04f85211372 0x4e00980f9144a 0x2ec00980bd10ad) (w 0xb54029831903ba 0x61409f8249022a 0x26e401a809f037e 0x22da009c0090a42)) (q (w 0x2ec45c865f14ae 0x61409f82d50632 0x3e4512809f037e 0x4e01a80130156) (w 0x7c408283191ad9 0x2ee2c380168057 0x5c0e68351103d 0xa408482a1017b)))) (q (q (q (w 0x51c16a80530662 0x258c05080bb0492 0x27c07c89a50a42 0x8a029c2010056) (w 0x16ec20f84fd0472 0x13fc2e58521152a 0x1f1448a890f178e 0x9240df40238552)) (q (w 0x14c48980230143 0x2844b940238056 0x14e04f8079056e 0x1440a1844507b1) (w 0x170c3538451132a 0x23ec48a88191072 0x7340e5805310f2 0x8c03c82b70542))) (q (q (w 0x1a7c154809f0056 0x8e29089b909ea 0x8041a8805310b9 0x26e4011885710b2) (w 0x2f8a011c52112c6 0xc6418986090cbe 0x10c124814705aa 0x289404f802b1172)) (q (w 0x8c17b80ab01f2 0x4e01a80090026 0xa8a011c2010ca5 0x1e201ac5211372) (w 0x73440c4051813e 0x179c01640538fee 0x28604f8079005b 0x2ee50083fb00b5)))))) (q (q (q (q (q (w 0x38c474886d0b62 0x14c10080a10bce 0x1fc29089630212 0x6bc04a85410f96) (w 0x4c0a084f50d3e 0x50403f80d50012 0x1812050c0090026 0x27c03c82b7005a)) (q (w 0xfec26980a4805b 0x1644500834b0b62 0xb442e8a47033a 0x215c424885f0402) (w 0x258c050884310a6 0x14843c987b50f8a 0xb618180090552 0x22203cc1cd1021))) (q (q (w 0x150403f81090bce 0x50427a869f0f96 0x354044c0090026 0x24009814100fe) (w 0x2174538819c813f 0x47463f804f039a 0x9240ac80cf0046 0x8e15487b510ae)) (q (w 0x2124011818d0331 0x4c004802d013e 0xb604180348047 0xadc1248029031d) (w 0x3b204fc2a5054e 0x8041ac809f0492 0x5ac38d409f829e 0x217427f81c7009e)))) (q (q (q (w 0x73440182cf1506 0x27c2f3847b109e 0x13d4290868b1372 0x53c004808910ae) (w 0x50407040238046 0x8c00980091092 0x4243e580528047 0x2427a869f0a82)) (q (w 0x164c02d404f8282 0x1fe43f28d550b4a 0x139c40240898402 0x164c1ef805b099e) (w 0x40400b8d550b4a 0x22405e82010212 0x1f2c03f852112c6 0x6bc04a85410212))) (q (q (w 0x8040a084f50d3e 0x240098023009e 0x17e41dd833c809f 0xff427a868b0c0a) (w 0x9340f182010b4a 0x281c62988530036 0x210c07c8a2510be 0x258c42c8d550b2a)) (q (w 0x13c42b80230a42 0x113c23f405b8012 0x107c02d8083053a 0x148454a801b1616) (w 0x16941ef885f140e 0x215c100802310b2 0x16a00dc009009e 0x2a5400d884f00be))))) (q (q (q (q (w 0x169442f8a070a42 0x215c100802310b2 0x206a00dc009009e 0x6640e6824901f6) (w 0x258c0a7802b0112 0x80404a81090a42 0x1fc0d7810900a6 0x1b5c0a085410f96)) (q (w 0x1c2027c00909e2 0x3ec124814f036e 0x13c42b88590402 0x8c00480130036) (w 0x234224819a8037 0x92405488270162 0xbdc0a7802b0332 0x1fc45988b10156))) (q (q (w 0x150404982350e8e 0x6bc04a80f9144a 0x6443284f10dae 0x504004801b1092) (w 0x160200cc0230026 0xa742ff841f008e 0x10c2e58b0b053e 0x3e43bc82a90f26)) (q (w 0x22c417b84f30f0a 0x6445c80831166 0x212403f81af1152 0x50427886d70036) (w 0x4e00480130046 0x59c16a81410379 0x20441a18109065a 0x1c5401881cd078e)))) (q (q (q (w 0x13c4015847b0dae 0x2404e814f0bd6 0xac04d40198026 0x13c436b81af0282) (w 0x5ba00cc0190012 0x60c428808701a2 0x122c02682b7063e 0x66412480a9006a)) (q (w 0x123c009814f0056 0x2442c84f50e9e 0x640098c790032 0x13fc043816e8037) (w 0xc40548a830306 0x213c0a7802b0332 0x6c00482a90ec2 0x6600985eb0032))) (q (q (w 0xf7c0578c551265 0x4040a08009099e 0x13d4239807f0e9e 0x22cc05588a90012) (w 0x6442480130bd6 0x6c0b98a7a8037 0x4c00480190156 0x4a00cc0130bca)) (q (w 0x2cc08e401b8bca 0xd415b80510052 0x8e05f81710492 0x8a014c0491025) (w 0x1a7c0d7814104de 0x4c00c801b09ea 0x12441ec40318012 0x2142e183af0912)))))))) (q (q (q (q (q (q (q (w 0x7340e588111062 0x27446f886d11d6 0x64018847b0132 0xc600484f50d3e) (w 0x117c21084250761 0x15d430e861b0d2e 0xaf415d832901ca 0x5c41248035054e)) (q (w 0x40c27a874f017e 0x248400484f1139a 0x43c086891b1216 0x12402c815e806b) (w 0x13d43a7869f04ea 0x43427889cd0206 0x1a7c0d78473021e 0x11cc01a800909ea))) (q (q (w 0x13d434f81af0282 0x19c40c881f6806b 0x38c474881111a2 0x42401a88eb1b7e) (w 0x13d434f8473035e 0x20c201ac2a90f8a 0x2423d81910396 0x150408480788087)) (q (w 0x38c338847b0086 0x36fc46882a90f8a 0xd404e88eb11d2 0x2400d80190062) (w 0xd6111868e8063 0x8c29c811b0089 0x213c27a874f006a 0x4c00c826f0012)))) (q (q (q (w 0x11420f81948047 0x1d3c01a85390d1e 0xf427f884f09ea 0x6c42c8023148e) (w 0x6e018801910be 0x6429c81cb0089 0x24018801b08f6 0x20aa00dc0130bd6)) (q (w 0x144c20f84ff032a 0x1db43a8868f1506 0xcf427f81928047 0x2fcc03a813b10ce) (w 0x1b5c0208101094a 0x22a40558a730046 0x4ec42640238012 0x8c4558a730063))) (q (q (w 0x29ec45488b90156 0x6c42480130012 0x6c05581730032 0x6d2009c00f0026) (w 0xfcc1cd401983b6 0x24033887e8037 0x6cc124802c8047 0x7c4034402d827a)) (q (w 0xf607981b505fe 0x240338c4f0031 0x3ca020c0130356 0x8e00980090046) (w 0x3044d8827510dd 0x48a021c137025a 0x49400d4045824e 0x10200dc127026e))))) (q (q (q (q (w 0x1060078013038a 0x3c01582ff0379 0x25c028811c8057 0x150c0d1404784de) (w 0x4c0b8801900d6 0x55c0234019801e 0x25c028800c808f 0x11e137804702fe)) (q (w 0x11c27a868b0b8d 0xac00c81c50046 0x4c0e180410012 0x8e03b80088033) (w 0x8a023c6c500dd 0x19a00cc0190082 0x2c09081bb038a 0x2e00980090032))) (q (q (w 0x13440738169004d 0xa8417f4019805e 0x53c0de8179078e 0x6401d4023801e) (w 0x8c27a80470d16 0x179429d81c1014e 0x1401e81270376 0x2c0e18009000e)) (q (w 0x10a002c00f0026 0x4b40ee81db031e 0x1e0098005026e 0x1f404684d103bd) (w 0x71427a868b01ba 0x2400784f1139a 0x1c00d81250262 0x61a005c013000a)))) (q (q (q (w 0x2c15487930c76 0x4c436280dd00fa 0x13c44e684f50d16 0x1400d81250012) (w 0x4c00381c5001e 0x140928131008e 0x179c002c013038a 0xb42a78534800f)) (q (w 0x2401f81db01ca 0x7140de82d502ea 0x372005c013029e 0xb404182a7050e) (w 0x714005802b0366 0x7040a781750492 0x13d434580050026 0x2400b84f1139a))) (q (q (w 0x12940ee400b801e 0x2e4004803f01e6 0x134405a83388033 0x30c27a868b0826) (w 0x21ec1a887fc8037 0x28c00d841302ca 0x13d4345877701ba 0x3c00b80f90ef2)) (q (w 0x242f5800b0032 0x7040e280070386 0x1e00980050172 0x5040b18ca50299) (w 0x49409b8131025a 0x4c0038125008a 0x106c0044005800a 0x1418540078212)))))) (q (q (q (q (q (w 0x16ec14e8ac48017 0x67c2e080728027 0x2c000816f0033 0x105c308401b800a) (w 0x3244744023800a 0x1fa013c85d103e 0x291440188110052 0x13c43da86d7004e)) (q (w 0x136c01040278552 0x2194454880b116e 0x5bc2e480271092 0x37c30b800b0002) (w 0x3c00485710046 0x1dc00d8005029e 0x238a00dc01b0012 0x14278841b004a))) (q (q (w 0x4242f280278012 0xa600d800b0226 0x204440c809d00ad 0x6c00581130052) (w 0xa600485e50b5e 0x3c014830b00c5 0x9a014c0050036 0x2744040402b8212)) (q (w 0x52436784d906a6 0x72c41887d7081e 0x237412380110fe2 0x42432180050012) (w 0x239400588eb11be 0x1c6df80290036 0x204a003c0290036 0x134409d884d0616)))) (q (q (q (w 0x27440280050042 0x462e5848b0012 0x1c40888211036 0x1e2b880290036) (w 0x1e0c3cc80130069 0x21343b087670e96 0x2400588510446 0xa400d885f10b2)) (q (w 0x6c030884f0916 0xc445540138052 0x122c010830b09a2 0x172c43280050012) (w 0x29ec45488b91166 0x15c400980070043 0x24014801b001e 0x7940078106800f))) (q (q (w 0x1da009c80b001e 0x1e0048029000e 0x15c413e80111041 0xa400d8009002e) (w 0x1af434f80ac8023 0x5423985410d4e 0x42415484f509b6 0x204447480eb11d6)) (q (w 0x6c00888df10da 0x6c0078021000e 0xea42b880090052 0x8440944011800e) (w 0xc2c40a881f00ba 0x1d844dc81090206 0x141548521004e 0x4c004809d001e))))) (q (q (q (q (w 0x3c0038011000a 0x204401588a88027 0x4600780110026 0x1c008830b006d) (w 0x792003c0050036 0x17ac00340119a76 0xc07380d68027 0x53c30885df08c6)) (q (w 0x6c40824015800a 0x6e06f85370012 0x1c00285e7002a 0x136404040158026) (w 0x20e428986870912 0x24543fb81cb0b96 0x11cc012808f11f6 0x13c400280090212))) (q (q (w 0x8615487c50ec2 0x141458d808109ed 0x172c3ce800b1026 0x8440a88211032) (w 0x1940098643002a 0x1f143c980070bce 0x12a010c0050552 0x2c313801f0102)) (q (w 0x215c42f89350f3a 0x1e4c3e2802110a6 0x179c32180150552 0x7e0098007000a) (w 0x22ac282803309ed 0x190c00884d90016 0xaa43e288b91016 0x1c2f3800f003e)))) (q (q (q (w 0x23c2008c005002a 0x7e48a81651636 0x5ec58d815b0175 0x1744028821103e) (w 0x7c10080250212 0x3e427887790016 0x1c23480050012 0x3c0098011002a)) (q (w 0x26943bc806c800f 0x215c42e80f9069a 0x4400480071006 0x2c6c0f240078026) (w 0x202c45b88b909b6 0x1400a8011000e 0x6433f4007801e 0x14185814f09d2))) (q (q (w 0x179c0e280468023 0x140e0830b0022 0x53c0114011800e 0x55c0bf40138bd6) (w 0x30fc28e80f5001a 0x3600281b90012 0x56475808b06ad 0xafc18b80b70fe5)) (q (w 0xc3c13f82bd1af2 0x2f145628b9909f2 0x1b1400a85cb157e 0x1e0c3cc89d1038a) (w 0x1d843b387630e96 0x5c00684d10a5a 0x17ac2b886430012 0x4c0e0800b0eee))))))) (q (q (q (q (w 0x562c2833c801b 0x2b1415f82f30fe5 0x1e6416281c50d8a 0x543b087670eaa) (w 0x5c004800d0282 0x70400587770bd6 0x3600880070026 0x53c254830b1465)) (q (w 0x3403b40138942 0x2722006c0110012 0x2405c80f50006 0x8843f34003800a) (w 0x11ac025849709a2 0xc096800501e2 0x34001c1c10eee 0x1c0e080130016))) (q (q (w 0x242006c011000a 0x70418581c50d8a 0x4e0068005000e 0x14008800d0035) (w 0x341858002801b 0x4400380050026 0x139c01c81a88007 0x11aa003c003000a)) (q (w 0x1e642ff82bf00f6 0x17240e4800d8a42 0x1b14005800102de 0x1400181cd0012) (w 0xadc4c6895c8003 0x1774006815d02ee 0x1e64250801d0b92 0x72406e80550a42)))) (q (q (w 0x1c00782a90ec2 0x1400085eb0016 0x60048003039a 0x1f8c3f981510fc1) (w 0x5bc27f887b000b 0xc0e681c90002 0x70c00582a90ec2 0x73400140018006)) (w 0x14345887a800f 0x2c3bb800709ea 0x70c00181c90002 0x6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h31 h48 h55 h56 h59 h61 h80 h95 h96 h105 h107 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3918,(R u1 Z8 1),(R u1 Z8 1)⟩,Z935,(R u34 Z1811 34),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R Z299 u66 66),Z4011,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1089 18),Z2011,(R Z3229 u128 128)⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,Z1286,(R u48 Z2330 48),Z3550⟩,⟨Z666,Z1481,(R (R Z2620 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,Z1855,Z2972⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,(R (R Z1151 u31 31) u55 55),(R u107 (R u105 Z2093 105) 107),Z3339⟩,⟨⟨(R u107 Z551 107),Z4167,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u82 Z1334 82),Z2374,Z3596⟩,⟨(R u80 Z711 80),(R u96 Z1527 96),Z2681,Z3833⟩⟩,⟨⟨⟨Z174,Z3960,Z174,Z174⟩,(R u82 Z1009 82),(R Z1903 u97 97),Z3017⟩,⟨⟨Z350,Z4057,Z350,Z350⟩,(R u56 Z1198 56),(R u98 Z2157 98),Z3437⟩,⟨Z618,(R (R Z1393 u95 95) u123 123),(R (R u48 Z2456 48) u64 64),Z3651⟩,⟨(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z1644 80) 96),(R u119 Z2730 119),Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3981,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1052,(R u98 Z1944 98),(R Z3121 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4107,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1251,(R u107 Z2253 107),Z3496⟩,⟨Z646,(R u96 Z1433 96),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u18 Z891 18),Z1752,(R Z2802 u120 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z305,Z4015,Z305,Z305⟩,(R u82 Z1107 82),(R u56 Z2017 56),Z3319⟩,⟨⟨Z518,Z4150,Z518,Z518⟩,(R u18 Z1297 18),Z2339,Z3564⟩,⟨Z670,(R (R Z1496 u95 95) u125 125),(R u119 Z2633 119),Z3806⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z973 18),Z1875,Z2990⟩,⟨⟨Z332,Z4038,Z332,Z332⟩,Z1156,(R u105 (R Z2115 u97 97) 105),Z3375⟩,⟨(R u107 Z557 107),Z1355,(R Z2378 u112 112),Z3604⟩,⟨(R (R Z745 u16 16) u31 31),Z1533,(R Z2695 u120 120),Z3840⟩⟩,⟨⟨⟨Z194,Z3964,Z194,Z194⟩,Z1023,(R u34 Z1911 34),Z3091⟩,⟨⟨(R Z378 u16 16),Z4062,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u96 Z1213 96),(R u107 (R u105 Z2200 105) 107),Z3456⟩,⟨Z622,Z1402,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3670⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 (R u1 Z1663 1) 34),Z2753,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3985,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1063,Z1958,Z3195⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1260,(R Z2275 u112 112),Z3510⟩,⟨Z651,Z1444,(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨(R u82 Z903 82),(R u107 Z1777 107),(R u127 (R u119 Z2847 119) 127),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3928,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z951,(R u98 Z1836 98),(R u105 Z2948 105)⟩,⟨⟨Z309,Z4020,Z309,Z309⟩,(R u82 Z1115 82),(R u56 (R u48 Z2025 48) 56),Z3324⟩,⟨⟨(R Z536 u43 43),Z4155,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1311,(R u48 Z2344 48),Z3577⟩,⟨Z681,Z1506,(R u56 Z2652 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z986 18),Z1886,Z2995⟩,⟨⟨Z340,Z4044,Z340,Z340⟩,(R u119 Z1171 119),(R u34 Z2134 34),Z3399⟩,⟨Z574,(R (R Z1367 u31 31) u59 59),(R u63 (R u48 Z2390 48) 63),Z3633⟩,⟨(R (R Z749 u16 16) u31 31),(R u96 Z1538 96),Z2706,Z3848⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3971,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,(R u34 Z1922 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u96 Z1225 96),Z2223,Z3463⟩,⟨Z627,(R u96 Z1421 96),Z2511,Z3688⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2762,Z3880⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3997,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1071,(R Z1979 u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u105 (R u65 Z452 65) 105),Z4127,(R u105 (R u65 Z452 65) 105),(R u105 (R u65 Z452 65) 105)⟩,Z1267,(R (R Z2299 u41 41) u61 61),Z3524⟩,⟨Z656,Z1455,Z2594,Z3773⟩,⟨(R u82 Z910 82),(R u107 Z1790 107),(R (R u119 Z2855 119) u120 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,(R u98 Z1840 98),Z2966⟩,⟨⟨Z317,Z4027,Z317,Z317⟩,Z1126,Z2041,Z3331⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,(R u82 Z1323 82),Z2362,Z3591⟩,⟨(R Z695 u16 16),Z1510,Z2656,Z3829⟩⟩,⟨⟨⟨Z146,Z3955,Z146,Z146⟩,(R u82 Z999 82),Z1893,Z3007⟩,⟨⟨Z344,Z4049,Z344,Z344⟩,Z1185,(R u105 (R u98 Z2148 98) 105),Z3417⟩,⟨(R u80 Z598 80),Z1381,(R u63 Z2402 63),Z3641⟩,⟨Z761,(R u96 Z1542 96),(R (R Z2722 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3976,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1044,(R u98 Z1937 98),Z3117⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1239,(R u48 Z2241 48),Z3488⟩,⟨Z632,(R u96 Z1426 96),(R Z2537 u97 97),Z3739⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2787,Z3884⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,(R u18 Z1077 18),(R u119 Z1994 119),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z471,Z4132,Z471,Z471⟩,Z1277,(R u105 Z2309 105),Z3539⟩,⟨Z660,(R (R Z1471 u31 31) u61 61),Z2610,Z3787⟩,⟨Z917,(R u34 Z1800 34),(R u56 Z2878 56),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3919,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,(R u34 Z1812 34),Z2912⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,(R u18 Z1094 18),(R u48 Z2013 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,Z1288,(R u48 Z2331 48),Z3553⟩,⟨Z667,Z1490,(R u119 Z2621 119),Z3801⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3940,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z1866,Z2977⟩,⟨⟨Z329,Z4033,Z329,Z329⟩,(R (R Z1153 u31 31) u55 55),(R u107 (R u105 Z2102 105) 107),Z3341⟩,⟨(R u107 Z554 107),Z1337,Z2375,Z3598⟩,⟨Z722,(R u96 Z1528 96),Z2682,Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3961,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1010 82),Z1905,Z3071⟩,⟨⟨Z351,Z4058,Z351,Z351⟩,(R u56 Z1201 56),(R u98 Z2160 98),Z3439⟩,⟨Z619,Z1394,(R u48 (R Z2457 u16 16) 48),Z3661⟩,⟨(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z1646 80) 96),(R u119 Z2739 119),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3982,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1057,(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,(R u107 Z2257 107),Z3500⟩,⟨Z647,(R u96 Z1437 96),(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,(R Z2805 u120 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,(R u98 Z1826 98),(R (R (R Z2935 u41 41) u59 59) u61 61)⟩,⟨⟨Z306,Z4016,Z306,Z306⟩,(R u82 Z1108 82),(R u56 (R u48 Z2019 48) 56),Z3320⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,(R u18 Z1299 18),(R u48 Z2341 48),Z3572⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),(R u119 Z2639 119),Z3808⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z981 18),Z1877,Z2991⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,(R u119 Z1159 119),Z2117,Z3385⟩,⟨(R u107 Z558 107),(R (R Z1363 u31 31) u59 59),(R Z2379 u112 112),Z3613⟩,⟨(R Z746 u16 16),Z1534,(R Z2696 u120 120),Z3841⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3965,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1025,(R u34 Z1916 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u80 Z387 80),Z4063,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1214,(R u107 Z2205 107),Z3458⟩,⟨Z624,Z1403,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3680⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 (R u1 Z1666 1) 34),(R u56 Z2755 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1064,Z1959,Z3196⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4113,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,Z1262,Z2276,Z3517⟩,⟨Z652,Z1447,(R u98 (R u82 Z2583 82) 98),Z3763⟩,⟨(R u82 Z906 82),(R u107 Z1780 107),(R u127 (R u119 Z2849 119) 127),Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z952,(R u98 Z1837 98),(R u105 Z2958 105)⟩,⟨⟨Z310,Z4022,Z310,Z310⟩,(R u82 Z1119 82),(R u56 (R u48 Z2028 48) 56),Z3325⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,(R u82 Z1316 82),(R u48 Z2345 48),Z3578⟩,⟨Z690,Z1507,(R u56 Z2653 56),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z995,Z1887,Z2998⟩,⟨⟨Z341,Z4045,Z341,Z341⟩,(R u119 Z1174 119),(R u34 Z2135 34),Z3408⟩,⟨Z575,Z1369,(R u63 (R u48 Z2392 48) 63),Z3635⟩,⟨(R u80 Z751 80),(R u96 Z1539 96),Z2707,Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3973,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,(R u34 Z1924 34),(R Z3097 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1231 u120 120),(R u48 Z2235 48),Z3464⟩,⟨Z628,Z1423,Z2512,Z3726⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R u56 Z2767 56),Z3881⟩⟩,⟨⟨⟨Z276,Z3998,Z276,Z276⟩,Z1072,(R Z1982 u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,Z1268,(R Z2300 u61 61),Z3525⟩,⟨Z657,Z1464,Z2597,Z3774⟩,⟨(R u82 Z912 82),(R u107 Z1792 107),(R u56 Z2871 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3935,(R u1 Z100 1),(R u1 Z100 1)⟩,Z964,(R u98 Z1841 98),Z2968⟩,⟨⟨Z318,Z4028,Z318,Z318⟩,Z1129,Z2044,Z3333⟩,⟨⟨(R u107 Z547 107),Z4161,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1325 82),Z2363,Z3593⟩,⟨(R u80 Z699 80),Z1519,(R u56 Z2664 56),Z3830⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,(R u82 Z1000 82),Z1898,Z3013⟩,⟨⟨Z346,Z4051,Z346,Z346⟩,(R u56 Z1186 56),(R u105 (R u98 Z2151 98) 105),Z3424⟩,⟨(R u80 Z610 80),(R (R Z1389 u95 95) u123 123),(R u48 Z2436 48),Z3642⟩,⟨(R (R Z776 u95 95) u111 111),Z1545,(R (R Z2724 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3978,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1046,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1242,(R u48 Z2242 48),Z3491⟩,⟨Z633,(R u96 Z1427 96),(R Z2538 u97 97),Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2788,Z3885⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4006,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1081 18),(R u119 Z1996 119),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4141,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1280,(R u105 Z2320 105),Z3540⟩,⟨Z663,(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z922,(R u34 Z1801 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3920,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u34 Z1813 34),Z2921⟩,⟨⟨Z302,Z4013,Z302,Z302⟩,(R u18 Z1095 18),(R u56 Z2014 56),Z3317⟩,⟨⟨Z515,Z4148,Z515,Z515⟩,(R u18 Z1290 18),(R u48 Z2332 48),Z3559⟩,⟨Z668,(R Z1494 u95 95),(R u119 Z2627 119),Z3803⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),Z1868,Z2978⟩,⟨⟨Z330,Z4034,Z330,Z330⟩,(R (R Z1154 u31 31) u55 55),(R u107 (R u105 Z2103 105) 107),Z3351⟩,⟨Z555,Z1341,(R Z2376 u112 112),Z3601⟩,⟨Z724,(R u96 Z1529 96),Z2683,Z3837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3962,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),(R u34 Z1906 34),Z3085⟩,⟨⟨Z353,Z4059,Z353,Z353⟩,(R Z1203 u32 32),(R u98 Z2163 98),Z3445⟩,⟨Z620,Z1397,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3663⟩,⟨(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z1649 80) 96),(R u119 Z2742 119),Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3983,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1058,(R u98 Z1949 98),Z3177⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4109,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,Z1256,(R u107 Z2258 107),Z3505⟩,⟨Z648,(R u96 Z1438 96),(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R u82 Z901 82),(R Z1768 u43 43),(R u127 (R u119 Z2843 119) 127),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3924,(R u65 Z29 65),(R u65 Z29 65)⟩,Z948,(R u98 Z1828 98),(R (R (R Z2938 u41 41) u59 59) u61 61)⟩,⟨⟨Z307,Z4017,Z307,Z307⟩,(R u82 Z1109 82),(R u48 Z2020 48),Z3321⟩,⟨⟨Z524,Z4152,Z524,Z524⟩,(R u18 Z1303 18),(R u48 Z2342 48),Z3574⟩,⟨Z678,(R (R Z1499 u95 95) u125 125),(R Z2644 u123 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),Z1880,Z2992⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,(R u119 Z1162 119),(R u34 Z2128 34),Z3395⟩,⟨Z559,(R (R Z1364 u31 31) u59 59),(R Z2381 u112 112),Z3620⟩,⟨(R (R Z747 u16 16) u31 31),Z1535,(R Z2699 u120 120),Z3842⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3967,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1027,(R u34 Z1917 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u80 Z397 80),Z4064,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u96 Z1216 96),(R u107 (R u105 Z2211 105) 107),Z3460⟩,⟨Z625,Z1404,Z2488,Z3684⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 (R u1 Z1669 1) 34),(R u56 Z2756 56),Z3878⟩⟩,⟨⟨⟨Z244,Z3993,Z244,Z244⟩,Z1069,Z1965,Z3197⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1264,Z2285,Z3519⟩,⟨Z653,Z1452,(R u98 (R u82 Z2586 82) 98),Z3764⟩,⟨(R u82 Z907 82),(R u107 Z1781 107),(R u127 (R u119 Z2850 119) 127),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3932,(R u1 Z89 1),(R u1 Z89 1)⟩,Z960,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z314,Z4024,Z314,Z314⟩,(R u82 Z1120 82),(R u56 Z2030 56),Z3327⟩,⟨⟨(R u107 Z542 107),Z4157,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1319 82),Z2354,Z3579⟩,⟨Z691,Z1508,(R u56 Z2654 56),Z3827⟩⟩,⟨⟨⟨Z139,Z3953,Z139,Z139⟩,(R u82 Z997 82),Z1888,Z3003⟩,⟨⟨Z342,Z4047,Z342,Z342⟩,(R Z1176 u95 95),(R u34 Z2137 34),Z3410⟩,⟨(R Z588 u16 16),Z1370,(R u63 Z2396 63),Z3637⟩,⟨(R u80 Z752 80),(R u96 Z1540 96),Z2719,Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3974,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1039,(R u98 Z1932 98),Z3111⟩,⟨⟨(R u1 Z411 1),Z4091,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,(R u48 Z2236 48),Z3465⟩,⟨Z630,Z1424,Z2513,Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R u56 Z2768 56),Z3882⟩⟩,⟨⟨⟨Z277,Z4002,Z277,Z277⟩,Z1074,(R Z1983 u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z460,Z4130,Z460,Z460⟩,Z1273,(R (R Z2302 u41 41) u61 61),Z3536⟩,⟨Z658,(R (R Z1469 u31 31) u61 61),Z2598,Z3784⟩,⟨(R u82 Z914 82),(R Z1795 u97 97),(R u56 Z2872 56),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,Z965,Z1850,Z2969⟩,⟨⟨Z320,Z4029,Z320,Z320⟩,Z1132,(R (R Z2063 u112 112) u120 120),Z3335⟩,⟨⟨(R u107 Z548 107),Z4165,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1329 82),Z2364,Z3594⟩,⟨(R u80 Z700 80),(R Z1521 u32 32),(R u56 Z2665 56),Z3831⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3958,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u82 Z1007 82),(R Z1900 u97 97),Z3015⟩,⟨⟨Z347,Z4053,Z347,Z347⟩,(R u56 Z1189 56),(R u105 (R u98 Z2152 98) 105),Z3432⟩,⟨Z611,(R (R Z1390 u95 95) u123 123),(R u48 Z2440 48),Z3644⟩,⟨(R u80 Z804 80),Z1546,(R (R Z2726 u55 55) u61 61),Z3862⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3979,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1048,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1247,(R Z2247 u43 43),Z3493⟩,⟨Z634,Z1429,(R Z2539 u97 97),Z3749⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,Z3886⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4007,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),(R u119 Z2003 119),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4142,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1282,(R (R Z2326 u111 111) u125 125),Z3542⟩,⟨Z664,Z1478,(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z924,(R u34 Z1802 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u34 Z1814 34),(R (R (R Z2933 u41 41) u59 59) u61 61)⟩,⟨⟨Z303,Z4014,Z303,Z303⟩,(R u82 Z1103 82),(R u48 Z2016 48),Z3318⟩,⟨⟨Z517,Z4149,Z517,Z517⟩,(R u18 Z1293 18),(R u48 Z2333 48),Z3560⟩,⟨Z669,(R (R Z1495 u95 95) u125 125),Z2630,Z3805⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),Z1874,Z2989⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,(R (R Z1155 u31 31) u55 55),(R u107 (R u105 Z2106 105) 107),Z3352⟩,⟨(R u107 Z556 107),Z1344,(R Z2377 u112 112),Z3603⟩,⟨Z735,(R u96 Z1530 96),Z2693,Z3839⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3963,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1012 82),(R u34 Z1910 34),Z3087⟩,⟨⟨(R Z377 u16 16),Z4060,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1210 96),(R u107 (R u105 Z2198 105) 107),Z3452⟩,⟨Z621,Z1398,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3665⟩,⟨(R u80 Z814 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2751 u125 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3984,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1059,Z1955,Z3194⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1259,(R u107 Z2259 107),Z3506⟩,⟨Z650,(R u96 Z1439 96),(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨(R u82 Z902 82),(R Z1770 u43 43),(R u127 (R u119 Z2846 119) 127),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,(R u98 Z1829 98),Z2947⟩,⟨⟨Z308,Z4018,Z308,Z308⟩,(R u82 Z1114 82),(R u56 Z2021 56),Z3323⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,(R u18 Z1306 18),(R u48 Z2343 48),Z3575⟩,⟨Z680,Z1500,Z2647,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z1882,Z2994⟩,⟨⟨Z336,Z4043,Z336,Z336⟩,(R u119 Z1168 119),(R u34 Z2131 34),Z3397⟩,⟨Z565,(R (R Z1366 u31 31) u59 59),(R u63 (R u48 Z2385 48) 63),Z3632⟩,⟨(R (R Z748 u16 16) u31 31),Z1536,Z2700,Z3847⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3969,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1032,(R u34 Z1918 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u80 Z399 80),Z4079,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u96 Z1222 96),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3462⟩,⟨Z626,Z1414,Z2499,Z3686⟩,⟨(R (R u80 Z825 80) u112 112),(R u34 (R Z1729 u2 2) 34),(R u56 Z2757 56),Z3879⟩⟩,⟨⟨⟨Z247,Z3994,Z247,Z247⟩,Z1070,Z1971,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4126,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,Z1265,(R (R Z2297 u41 41) u61 61),Z3521⟩,⟨Z654,Z1453,(R u98 (R u82 Z2587 82) 98),Z3765⟩,⟨(R u82 Z909 82),(R u107 Z1789 107),(R u127 (R u119 Z2852 119) 127),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3933,(R u1 Z91 1),(R u1 Z91 1)⟩,Z961,(R u98 Z1839 98),Z2965⟩,⟨⟨Z315,Z4026,Z315,Z315⟩,(R u82 Z1121 82),(R u56 (R u48 Z2031 48) 56),Z3328⟩,⟨⟨(R u107 Z545 107),Z4159,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u82 Z1322 82),Z2361,Z3589⟩,⟨(R Z694 u16 16),Z1509,Z2655,Z3828⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R u82 Z998 82),Z1892,Z3004⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,Z1182,(R u105 (R u98 Z2145 98) 105),Z3412⟩,⟨(R Z590 u16 16),Z1375,(R u63 Z2398 63),Z3639⟩,⟨(R u80 Z755 80),(R u96 Z1541 96),(R (R Z2721 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3975,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,(R u98 Z1936 98),Z3113⟩,⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1236,(R u48 Z2240 48),Z3467⟩,⟨Z631,(R u96 Z1425 96),Z2525,Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2778,Z3883⟩⟩,⟨⟨⟨Z281,Z4004,Z281,Z281⟩,Z1076,(R Z1984 u55 55),Z3222⟩,⟨⟨Z466,Z4131,Z466,Z466⟩,Z1274,(R u105 Z2307 105),Z3538⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2604,Z3786⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R u56 Z2875 56),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,Z966,Z1852,Z2971⟩,⟨⟨Z323,Z4031,Z323,Z323⟩,Z1141,(R u107 (R u105 Z2091 105) 107),Z3337⟩,⟨⟨Z550,Z4166,Z550,Z550⟩,(R u82 Z1332 82),Z2365,Z3595⟩,⟨(R u80 Z701 80),(R Z1526 u32 32),Z2671,Z3832⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3959,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1008 82),(R Z1901 u97 97),Z3016⟩,⟨⟨Z349,Z4055,Z349,Z349⟩,(R u56 Z1192 56),(R u98 Z2154 98),Z3434⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),(R u48 Z2446 48),Z3649⟩,⟨(R u80 Z805 80),Z1551,(R u119 Z2727 119),Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3980,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z429 u41 41),Z4106,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1248,(R u107 Z2252 107),Z3495⟩,⟨Z643,(R u96 Z1432 96),Z2541,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R Z2800 u120 120),Z3895⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4008,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1087 18),(R Z2006 u111 111),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4143,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1285,Z2329,Z3543⟩,⟨Z665,Z1479,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨Z934,(R u34 Z1810 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
