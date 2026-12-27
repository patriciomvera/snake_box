import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213615283) (lf 1126029664987136170) (lf 9518817198302440800262)) (node (lf 114910844559501) (lf 12953551024) (lf 8255332459) (lf 114910844559501)) (node (lf 121508719730829) (lf 122609439662223) (lf 113259898847256) (lf 121508719730829)) (node (lf 129204361732267) (lf 1810525) (lf 15369453626) (lf 129204361732267))) (node (node (lf 11208351879) (lf 1499191) (lf 15839592656) (lf 11208351879)) (node (lf 14161436819) (lf 1876169) (lf 1056879) (lf 14161436819)) (node (lf 794641) (lf 14027448465) (lf 123155772080156) (lf 794641)) (node (lf 12685025453) (lf 123710025179345) (lf 1597526) (lf 12685025453))) (node (node (lf 11476770955) (lf 66524816023577) (lf 1126033512673722546) (lf 11476770955)) (node (lf 100615582834823) (lf 14027399305) (lf 3350935) (lf 100615582834823)) (node (lf 1482925) (lf 14832804051) (lf 16241680498) (lf 1482925)) (node (lf 97318524477583) (lf 15638225095) (lf 1876054) (lf 97318524477583))) (node (node (lf 43433863553039) (lf 68723839311931) (lf 7986667575) (lf 43433863553039)) (node (lf 3959660571) (lf 13758980237) (lf 13087408144) (lf 3959660571)) (node (lf 12282290311) (lf 53332287348761) (lf 12214362166) (lf 12282290311)) (node (lf 106114751766673) (lf 16712016073) (lf 15704490090) (lf 106114751766673)))) (node (node (node (lf 1597575) (lf 133602945163411) (lf 1941613) (lf 1597575)) (node (lf 7674638247921714299016) (lf 1581232) (lf 8255266875) (lf 7674638247921714299016)) (node (lf 990895282651873420) (lf 999913480378695822) (lf 128653061865496) (lf 990895282651873420)) (node (lf 102816082649227) (lf 68725987057749) (lf 12483264570) (lf 102816082649227))) (node (node (lf 13356032135) (lf 531455546046595094) (lf 1990771) (lf 13356032135)) (node (lf 99516339658901) (lf 1026937276964864194) (lf 70376932425838) (lf 99516339658901)) (node (lf 6510092313) (lf 15101206729) (lf 136349911810076) (lf 6510092313)) (node (lf 15906349229) (lf 123709958062288) (lf 16241942642) (lf 15906349229))) (node (node (lf 11476885643) (lf 549471593488007194) (lf 136905641320629) (lf 11476885643)) (node (lf 100065692762246) (lf 8560262142083443769480) (lf 3195205) (lf 100065692762246)) (node (lf 1368103) (lf 14564368533) (lf 102266258800686) (lf 1368103)) (node (lf 96768768655502) (lf 15571108038) (lf 1015894) (lf 96768768655502))) (node (node (lf 96216999387271) (lf 68723839311901) (lf 4722911483303528431672) (lf 96216999387271)) (node (lf 102814874558611) (lf 15906611405) (lf 15369109520) (lf 102814874558611)) (node (lf 11342766217) (lf 123709622493337) (lf 123157516910646) (lf 11342766217)) (node (lf 12953460905) (lf 61030211084363) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 1335443) (lf 8929061900174174208146) (lf 1067481769849749676) (lf 1335443)) (node (lf 10134659219) (lf 1728707) (lf 16846250171) (lf 10134659219)) (node (lf 237593) (lf 123709085573325) (lf 10940022812) (lf 237593)) (node (lf 6862972516324592599178) (lf 123160135106764) (lf 123158187999296) (lf 6862972516324592599178))) (node (node (lf 92919001325703) (lf 12282380438) (lf 4501537041969656250418) (lf 92919001325703)) (node (lf 954862087250813074) (lf 13893165191) (lf 8658067553) (lf 954862087250813074)) (node (lf 1400995) (lf 8265082710607389065360) (lf 12483584058) (lf 1400995)) (node (lf 61026049810471) (lf 16309379299) (lf 123159127523406) (lf 61026049810471))) (node (node (lf 112709673787531) (lf 138001260044443) (lf 1117027414004498612) (lf 112709673787531)) (node (lf 84122707067016) (lf 129206375243915) (lf 3219847) (lf 84122707067016)) (node (lf 96218610196615) (lf 9003002018649834406036) (lf 11677646894) (lf 96218610196615)) (node (lf 97318524526737) (lf 15168225446) (lf 136354475212896) (lf 97318524526737))) (node (node (lf 113811198697607) (lf 103916399665309) (lf 16712106216) (lf 113811198697607)) (node (lf 102265051635850) (lf 1695823) (lf 9664692240) (lf 102265051635850)) (node (lf 15637749897) (lf 136904298930329) (lf 133053121708086) (lf 15637749897)) (node (lf 1466419) (lf 4501501009324950700074) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 12685058197) (lf 15906709713) (lf 9597689991)) (node (lf 12013723795) (lf 1679555) (lf 4722929499901061201980) (lf 12013723795)) (node (lf 204817) (lf 14027448521) (lf 105563585773596) (lf 204817)) (node (lf 11879686315) (lf 1843297) (lf 136352327729216) (lf 11879686315))) (node (node (lf 900812294115631238) (lf 35737953558553) (lf 1126034063570518226) (lf 900812294115631238)) (node (lf 5838675991) (lf 14564270279) (lf 8657838145) (lf 5838675991)) (node (lf 1482915) (lf 133055135768770) (lf 704547) (lf 1482915)) (node (lf 495422350444249102) (lf 1876195) (lf 136353267253326) (lf 495422350444249102))) (node (node (lf 918828891648401546) (lf 1126003273486385306) (lf 8121147479) (lf 918828891648401546)) (node (lf 118757524668552) (lf 1053955576127045770) (lf 95667175669776) (lf 118757524668552)) (node (lf 11342766215) (lf 531473140380385302) (lf 133052584837166) (lf 11342766215)) (node (lf 11879702697) (lf 1908937) (lf 16644874360) (lf 11879702697))) (node (node (lf 79724190736521) (lf 864795044787683500) (lf 8389615731) (lf 79724190736521)) (node (lf 103914386186389) (lf 122609573945547) (lf 100065759117336) (lf 103914386186389)) (node (lf 32438747488267) (lf 67076383981642) (lf 13087752250) (lf 32438747488267)) (node (lf 102816619602099) (lf 130307900334251) (lf 102816619602099) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133602810945683) (lf 1062978719843958954) (lf 1138823)) (node (lf 114910844559497) (lf 12953551024) (lf 1007731) (lf 114910844559497)) (node (lf 846763051944411276) (lf 999913480378728646) (lf 10201251864) (lf 846763051944411276)) (node (lf 102815948431499) (lf 8389402717) (lf 128655343566906) (lf 102815948431499))) (node (node (lf 13355835527) (lf 65424633258023) (lf 15839592624) (lf 13355835527)) (node (lf 7748434236364146507923) (lf 1745101) (lf 1007735) (lf 7748434236364146507923)) (node (lf 794689) (lf 15101206733) (lf 15369207836) (lf 794689)) (node (lf 11879686285) (lf 1013431976714764496) (lf 15033983072) (lf 11879686285))) (node (node (lf 10403045515) (lf 549472143847866410) (lf 2007157) (lf 10403045515)) (node (lf 83573018345606) (lf 15638143177) (lf 3178789) (lf 83573018345606)) (node (lf 1876141) (lf 16443416787) (lf 16644333688) (lf 1876141)) (node (lf 96218744414351) (lf 15638225063) (lf 15704342614) (lf 96218744414351))) (node (node (lf 3154239495) (lf 68723570860085) (lf 2039929) (lf 3154239495)) (node (lf 3959644179) (lf 14832771277) (lf 113259361976336) (lf 3959644179)) (node (lf 6715398561535624495238) (lf 66526426882073) (lf 13087719478) (lf 6715398561535624495238)) (node (lf 12953460909) (lf 16712016041) (lf 136355683172466) (lf 12953460909)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 15906726093) (lf 1204363)) (node (lf 936845489248256140) (lf 811075) (lf 1007675) (lf 936845489248256140)) (node (lf 8117414155484147122316) (lf 999912930287337614) (lf 133051108442136) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 68725987057741) (lf 13087801408) (lf 129205167055019))) (node (node (lf 7305658333200028598407) (lf 531454995955236886) (lf 4501537042520553046098) (lf 7305658333200028598407)) (node (lf 117108525703317) (lf 1630279) (lf 2056415) (lf 117108525703317)) (node (lf 6510092305) (lf 123709085524113) (lf 10469998620) (lf 6510092305)) (node (lf 8707709976289488486540) (lf 123709823844560) (lf 16644595832) (lf 8707709976289488486540))) (node (node (lf 13624369291) (lf 103916399648939) (lf 134706483601589) (lf 13624369291)) (node (lf 1253401) (lf 1663051) (lf 3342691) (lf 1253401)) (node (lf 30239724216359) (lf 16443482325) (lf 105564793733166) (lf 30239724216359)) (node (lf 96218677297294) (lf 15571108006) (lf 15369764960) (lf 96218677297294))) (node (node (lf 113809185431687) (lf 106115557187765) (lf 4722911483302723125304) (lf 113809185431687)) (node (lf 102814874558603) (lf 14832738445) (lf 128652524994576) (lf 102814874558603)) (node (lf 15637749927) (lf 136903762026649) (lf 12214640694) (lf 15637749927)) (node (lf 11879653521) (lf 61030076801099) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 1597587) (lf 12685058227) (lf 7449960527) (lf 1597587)) (node (lf 10403094675) (lf 1859779) (lf 68726792364093) (lf 10403094675)) (node (lf 237585) (lf 14027448525) (lf 95667980976156) (lf 237585)) (node (lf 8633859947400709554314) (lf 121510263619740) (lf 15369502784) (lf 8633859947400709554314))) (node (node (lf 92919001391241) (lf 12282282134) (lf 138005152948451) (lf 92919001391241)) (node (lf 954862087519248530) (lf 927851487757353094) (lf 8658067521) (lf 954862087519248530)) (node (lf 1466531) (lf 1728595) (lf 12886237248) (lf 1466531)) (node (lf 61026049777679) (lf 8929278099347788546210) (lf 15369617486) (lf 61026049777679))) (node (node (lf 112710479093899) (lf 846779546229620890) (lf 1103514964915290292) (lf 112710479093899)) (node (lf 972861642219094152) (lf 129206509461643) (lf 83572547584016) (lf 972861642219094152)) (node (lf 11745435815) (lf 65426915254355) (lf 123156980039726) (lf 11745435815)) (node (lf 11879702701) (lf 1908841) (lf 15033401440) (lf 11879702701))) (node (node (lf 783705509597364358) (lf 103916399599773) (lf 16712106200) (lf 783705509597364358)) (node (lf 102264984453258) (lf 61028331806795) (lf 85772107743256) (lf 102264984453258)) (node (lf 1044931881915957384) (lf 136903761928345) (lf 136351656640566) (lf 1044931881915957384)) (node (lf 32439284441139) (lf 4501501009324950503466) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 10134560903) (lf 16443220149) (lf 15906709681) (lf 10134560903)) (node (lf 14161207443) (lf 1745091) (lf 4722929499900524331068) (lf 14161207443)) (node (lf 532505) (lf 114912858284177) (lf 13087506460) (lf 532505)) (node (lf 12684992683) (lf 576514084792107088) (lf 12885917760) (lf 12684992683))) (node (node (lf 900812294652502150) (lf 66524816023607) (lf 1126034063570518194) (lf 900812294652502150)) (node (lf 47832447000599) (lf 15638012103) (lf 3162371) (lf 47832447000599)) (node (lf 1417385) (lf 116562394103954) (lf 1335382) (lf 1417385)) (node (lf 495421800352890894) (lf 1908965) (lf 13825441870) (lf 495421800352890894))) (node (node (lf 1171471) (lf 9224218816401005428890) (lf 8121147447) (lf 1171471)) (node (lf 1269787) (lf 14027432139) (lf 100065222246416) (lf 1269787)) (node (lf 100617059360903) (lf 531472590289027094) (lf 136351119769646) (lf 100617059360903)) (node (lf 106114751783057) (lf 1908905) (lf 1876092) (lf 106114751783057))) (node (node (lf 97316511015053) (lf 851282596235411612) (lf 8389615723) (lf 97316511015053)) (node (lf 103914386137229) (lf 122609573945543) (lf 102264782405656) (lf 103914386137229)) (node (lf 58827831894059) (lf 67076383981594) (lf 113262180548666) (lf 58827831894059)) (node (lf 100617462112403) (lf 138004616011979) (lf 100617462112403) (lf 100617462112403))))) (node (node (node (node (lf 1204359) (lf 102816619585683) (lf 1126029664986939562) (lf 1204359)) (node (lf 792713258540826760) (lf 1581244) (lf 8255332411) (lf 792713258540826760)) (node (lf 990878240020267148) (lf 936862535504150670) (lf 123155503644696) (lf 990878240020267148)) (node (lf 129205167038635) (lf 6510321693) (lf 133053390143546) (lf 129205167038635))) (node (node (lf 11208417415) (lf 531455546046693414) (lf 15839396016) (lf 11208417415)) (node (lf 86321931657363) (lf 1876173) (lf 1007727) (lf 86321931657363)) (node (lf 6510092317) (lf 123709085556881) (lf 128653330300956) (lf 6510092317)) (node (lf 15906250925) (lf 123709958095064) (lf 1876163) (lf 15906250925))) (node (node (lf 11476787339) (lf 549472143847866394) (lf 68727597867123) (lf 11476787339)) (node (lf 100065759912082) (lf 14564270217) (lf 3326245) (lf 100065759912082)) (node (lf 1876149) (lf 14832836821) (lf 1335420) (lf 1876149)) (node (lf 96768768688294) (lf 15637995687) (lf 16241279062) (lf 96768768688294))) (node (node (lf 5301985295) (lf 68723570860077) (lf 4722911483303528562776) (lf 5301985295)) (node (lf 3959644171) (lf 15906513101) (lf 9664380944) (lf 3959644171)) (node (lf 7046897705) (lf 66526963769369) (lf 113261912113206) (lf 7046897705)) (node (lf 11879686289) (lf 136904835670185) (lf 16241361010) (lf 11879686289)))) (node (node (node (lf 1335435) (lf 6863008549520194945170) (lf 15906726061) (lf 1335435)) (node (lf 936845489248256136) (lf 1630403) (lf 16846315755) (lf 936845489248256136)) (node (lf 990895282651824268) (lf 1712209) (lf 136349643374616) (lf 990895282651824268)) (node (lf 129204361715851) (lf 123709890928797) (lf 113262583201856) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 100617260679318) (lf 4501537042520553046066) (lf 84122371432583)) (node (lf 117110136316053) (lf 13893181639) (lf 2048222) (lf 117110136316053)) (node (lf 811043) (lf 14027399313) (lf 11678277678) (lf 811043)) (node (lf 1433647) (lf 1859683) (lf 1597564) (lf 1433647))) (node (node (lf 13624500363) (lf 102816351084699) (lf 136905641074869) (lf 13624500363)) (node (lf 84122774184073) (lf 7181295691) (lf 3211625) (lf 84122774184073)) (node (lf 30239724199943) (lf 14832803989) (lf 13087653934) (lf 30239724199943)) (node (lf 1450033) (lf 127558517047462) (lf 128657893703776) (lf 1450033))) (node (node (lf 113811198713999) (lf 106115557187757) (lf 136905641238745) (lf 113811198713999)) (node (lf 85772310036618) (lf 15906480269) (lf 133050571571216) (lf 85772310036618)) (node (lf 11879653513) (lf 136904298930377) (lf 15369420854) (lf 11879653513)) (node (lf 12953460881) (lf 61030076604459) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 873787397950750854) (lf 12148170901) (lf 7449960495) (lf 873787397950750854)) (node (lf 14161191059) (lf 11953940565911115726914) (lf 4722929499901061333084) (lf 14161191059)) (node (lf 532509) (lf 114912858316945) (lf 100066027552796) (lf 532509)) (node (lf 8633913990596238000266) (lf 15101321423) (lf 128655746220096) (lf 8633913990596238000266))) (node (node (lf 110511187435657) (lf 100617260679318) (lf 134706483716275) (lf 110511187435657)) (node (lf 1237015) (lf 1646665) (lf 8658034785) (lf 1237015)) (node (lf 1859747) (lf 7718232147) (lf 1597603) (lf 1859747)) (node (lf 495422350444281894) (lf 827491) (lf 128656685744206) (lf 495422350444281894))) (node (node (lf 95118293082253) (lf 1126003273486450858) (lf 1117027413064843444) (lf 95118293082253)) (node (lf 118757524684948) (lf 927853687049044106) (lf 85771570872336) (lf 118757524684948)) (node (lf 100616656707719) (lf 531473140380483654) (lf 15369355310) (lf 100616656707719)) (node (lf 106114751783081) (lf 1621353596925313064) (lf 15705350250) (lf 106114751783081))) (node (node (lf 927820697673220230) (lf 106115557138589) (lf 16712007896) (lf 927820697673220230)) (node (lf 1286173) (lf 61028197556239) (lf 10939990040) (lf 1286173)) (node (lf 1400875) (lf 1117015867454554312) (lf 12214829110) (lf 1400875)) (node (lf 32439284424723) (lf 138004616012003) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 11208302727) (lf 16443154581) (lf 15906513073) (lf 11208302727)) (node (lf 12013756563) (lf 1679561) (lf 1056891) (lf 12013756563)) (node (lf 794649) (lf 15101206735) (lf 113260167282716) (lf 794649)) (node (lf 11611234445) (lf 123710025212121) (lf 13826023502) (lf 11611234445))) (node (node (lf 9597722763) (lf 66524279136297) (lf 1126034063570387122) (lf 9597722763)) (node (lf 5838921751) (lf 14564335817) (lf 3187075) (lf 5838921751)) (node (lf 1482921) (lf 133055068520594) (lf 15033720928) (lf 1482921)) (node (lf 97318524510375) (lf 1941733) (lf 15033172054) (lf 97318524510375))) (node (node (lf 3154255887) (lf 1126002723126591642) (lf 7986896983) (lf 3154255887)) (node (lf 3959660571) (lf 14832738507) (lf 102264245534736) (lf 3959660571)) (node (lf 12282355879) (lf 1777753) (lf 11677958190) (lf 12282355879)) (node (lf 12953460911) (lf 16712016073) (lf 133056611369066) (lf 12953460911))) (node (node (lf 114910844559503) (lf 1581121) (lf 1024123) (lf 114910844559503)) (node (lf 121506572181645) (lf 122609573945487) (lf 105563317338136) (lf 121506572181645)) (node (lf 102816082665643) (lf 67076383916058) (lf 12482953274) (lf 102816082665643)) (node (lf 133602945179827) (lf 130307900137643) (lf 133602945179827) (lf 133602945179827))))) (node (node (node (node (lf 1335431) (lf 133603213631667) (lf 1126029114627145898) (lf 1335431)) (node (lf 936828446616682632) (lf 12953551024) (lf 1007723) (lf 936828446616682632)) (node (lf 990895282651873428) (lf 999913480378728590) (lf 15369175064) (lf 990895282651873428)) (node (lf 129204227498123) (lf 8389369885) (lf 136351925076026) (lf 129204227498123))) (node (node (lf 13355901063) (lf 531455546046693398) (lf 15570960560) (lf 13355901063)) (node (lf 117110136283283) (lf 1876181) (lf 974959) (lf 117110136283283)) (node (lf 4362280977) (lf 14027432081) (lf 133051376877596) (lf 4362280977)) (node (lf 12684992653) (lf 123709958095056) (lf 15705071722) (lf 12684992653))) (node (node (lf 13624270987) (lf 549472143847800858) (lf 136905641320661) (lf 13624270987)) (node (lf 100065759912070) (lf 15638012041) (lf 3350935) (lf 100065759912070)) (node (lf 1026919682631073954) (lf 16443449557) (lf 100067235512366) (lf 1026919682631073954)) (node (lf 96768768688270) (lf 15235342503) (lf 16643981398) (lf 96768768688270))) (node (node (lf 113809185431691) (lf 68723570860061) (lf 4722911483303528562744) (lf 113809185431691)) (node (lf 483355) (lf 14027432077) (lf 123154966773776) (lf 483355)) (node (lf 11879653543) (lf 136904298930389) (lf 12214517814) (lf 11879653543)) (node (lf 106114751733905) (lf 1925227) (lf 16644014200) (lf 106114751733905)))) (node (node (node (lf 1597579) (lf 8929043885775664726162) (lf 15906480301) (lf 1597579)) (node (lf 936845489248239752) (lf 1663171) (lf 16846315707) (lf 936845489248239752)) (node (lf 1745010702) (lf 53331750412305) (lf 10201563160) (lf 1745010702)) (node (lf 129205167022219) (lf 123709890863261) (lf 12885606464) (lf 129205167022219))) (node (node (lf 92918464454791) (lf 12282380454) (lf 4501537042520552914994) (lf 92918464454791)) (node (lf 117110136348821) (lf 113812943986823) (lf 8658067577) (lf 117110136348821)) (node (lf 1368227) (lf 15101206673) (lf 12215148598) (lf 1368227)) (node (lf 61026184060943) (lf 13060772240729089523746) (lf 13825130574) (lf 61026184060943))) (node (node (lf 86321394720907) (lf 138001260109995) (lf 1117027414004498644) (lf 86321394720907)) (node (lf 119307280490633) (lf 129206509478091) (lf 3187075) (lf 119307280490633)) (node (lf 100617059377319) (lf 16443416725) (lf 113261375242286) (lf 100617059377319)) (node (lf 106114751783085) (lf 15570878630) (lf 133055940280416) (lf 106114751783085))) (node (node (lf 113811198697611) (lf 106115557187741) (lf 136905574121688) (lf 113811198697611)) (node (lf 102265051635858) (lf 8707854109071898132620) (lf 136349106503696) (lf 102265051635858)) (node (lf 15637815465) (lf 123709622395033) (lf 128655075131446) (lf 15637815465)) (node (lf 7084346957107568115856) (lf 4501501009324950700106) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 2617434119) (lf 16443154611) (lf 7449731119) (lf 2617434119)) (node (lf 10403111059) (lf 1646787) (lf 4722929499901061333052) (lf 10403111059)) (node (lf 794653) (lf 123709085573321) (lf 102265050841116) (lf 794653)) (node (lf 8633913991695749628042) (lf 15034212558) (lf 133053792796736) (lf 8633913991695749628042))) (node (node (lf 110512261177481) (lf 66524279136309) (lf 138005018599603) (lf 110512261177481)) (node (lf 3691192343) (lf 14027399367) (lf 8658034753) (lf 3691192343)) (node (lf 10773348927599370633250) (lf 133604958691475) (lf 13825761358) (lf 10773348927599370633250)) (node (lf 495422350444281870) (lf 860261) (lf 133054732320846) (lf 495422350444281870))) (node (node (lf 112710479126669) (lf 1126003273486450842) (lf 8121147507) (lf 112710479126669)) (node (lf 118757524684936) (lf 1053954476615417994) (lf 10939924496) (lf 118757524684936)) (node (lf 12282306727) (lf 531473140380483606) (lf 128654538260526) (lf 12282306727)) (node (lf 97318524493969) (lf 2040041) (lf 16242221170) (lf 97318524493969))) (node (node (lf 927837190347636870) (lf 106115557073053) (lf 2056315) (lf 927837190347636870)) (node (lf 4093878299) (lf 114912858300615) (lf 95667712540696) (lf 4093878299)) (node (lf 32438747504683) (lf 1117012018828214424) (lf 105565599039546) (lf 32438747504683)) (node (lf 63225878470707) (lf 130307900334283) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 10134610055) (lf 1098981675319574676) (lf 15638077617) (lf 10134610055)) (node (lf 14161240211) (lf 1745097) (lf 1056887) (lf 14161240211)) (node (lf 532497) (lf 123709085573265) (lf 10469687324) (lf 532497)) (node (lf 15906218155) (lf 123710025212113) (lf 704579) (lf 15906218155))) (node (node (lf 10403029131) (lf 66524279136281) (lf 1099011914909499570) (lf 10403029131)) (node (lf 100615582834835) (lf 15638077641) (lf 3326211) (lf 100615582834835)) (node (lf 1876137) (lf 14564368595) (lf 15704809578) (lf 1876137)) (node (lf 97318524510351) (lf 2007269) (lf 827478) (lf 97318524510351))) (node (node (lf 5301739535) (lf 1548349) (lf 7986896951) (lf 5301739535)) (node (lf 237595) (lf 15906480331) (lf 105562780467216) (lf 237595)) (node (lf 11745419399) (lf 66526963769431) (lf 105565330604086) (lf 11745419399)) (node (lf 11879702673) (lf 16712016041) (lf 136355146301546) (lf 11879702673))) (node (node (lf 97316510998665) (lf 576496490458316848) (lf 8389615675) (lf 97316510998665)) (node (lf 121508719730837) (lf 122609439695047) (lf 13087473688) (lf 121508719730837)) (node (lf 96218878664843) (lf 67075712827418) (lf 123157785346106) (lf 96218878664843)) (node (lf 102816485367955) (lf 1126029664987136202) (lf 102816485367955) (lf 102816485367955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc1a2f4c2bd0551 0x17b603685eb862a 0xf222f7c0e70afd 0x8ec11245f18762) (w 0x17d622d84668be7 0x17de18482db0bd1 0xc6e18a831b0551 0x8ca2fcc18b0395)) (q (w 0x11922fdc0c102b6 0x11642a845fd87a6 0x11842b945ff8ab6 0x116c2b3460188b2) (w 0xc2a301c6010b8e 0x5ec0db45f78bee 0x48c08f84e68c0b 0x4cc10580148c0f))) (q (q (w 0x182e130827e8c13 0xf2a306c01d0075 0x157c1eb860f82ba 0x9bc2c446118a96) (w 0x77414446138b36 0x185e18e83a88c2b 0x18662d0853b0029 0xea230dc1e90511)) (q (w 0x11f42c4461d8652 0x188625985d28c3f 0x188e2a285ad0029 0x14ce2c585330029) (w 0x14f629e85a30029 0x14c62bc85310029 0x3be078800b01dd 0x912078c3110551)))) (q (q (q (w 0x11642f3462583e2 0x25c06446278b92 0x163c230855e8c53 0x158c29780148c57) (w 0x18b60e782868a5f 0x163c2b3823b0b8d 0x18c60b581468c5f 0x15a42c8823b0ba1)) (q (w 0x16f422c85d08c67 0x18de23c84988c6b 0x14ee2e0853b028d 0x15162ed8545028d) (w 0x18e62be84590b0d 0x131231dc3710c05 0x72a260c1370982 0x66412a44c58086))) (q (q (w 0x18c231ec26d0506 0x11cc23a83bf0892 0xefc21d4631825e 0x952320c3b90c7f) (w 0x712321c2570092 0x62c20246458316 0x115c2cb46478922 0x11742cb46498b32)) (q (w 0x774141464b8b1e 0x193e1d884008c9b 0x1662328c3950959 0x1742329c4b3095e) (w 0x166232ac4b1095e 0x174232bc591096a 0x195e32b84b9096e 0x19660a983db079d))))) (q (q (q (q (w 0x8641a680ff0165 0xc0c023807281ff 0xb74154465b8612 0x19761d38303051e) (w 0x160a32fc213045d 0x1972330c4870916 0x24407f46638622 0x199e0ae81ca8ccb)) (q (w 0x19a62a584170b19 0x19ae146829307a1 0x12ac0c484c504b1 0x167429b8014898b) (w 0xee41df84388a6f 0x19be20784208cdb 0x19c61dd83bf08e1 0x19ce05f82050461))) (q (q (w 0x19d615e82c3084d 0x19de2a8835f0ab5 0x19e62a984150b99 0x19ee29083870ba5) (w 0x19f60cd81a90809 0x91a33fc2b10611 0x15fa340c26702f6 0xd8c234468384ae)) (q (w 0x1a1e0fb82448d0b 0x1042344c1f70859 0x133c25d468b877a 0x133e09b80010986) (w 0x18da346c2c50071 0x12ec000468f84ce 0x110c24b44bb897a 0x1a46222842e897b)))) (q (q (q (w 0x91a349c1f70485 0x6640ca469582ea 0x1a660f882268d2f 0x156a34dc1490451) (w 0x11a234ec58702f6 0xc64154469f847e 0x12402584068633 0x11402384068d43)) (q (w 0x8960fb82248d47 0x1a962c5823b0b55 0x71a353c1f7044d 0x1082354c19b0342) (w 0x11142dd46ab87b2 0x1abe18e83a28d5b 0xaa2358c3450551 0xae415446b386da))) (q (q (w 0x1ade20484948d6b 0x1840db46b98842 0x10be0fb842e80c3 0xfba35dc16f08e9) (w 0xc5c07846bd875a 0xc5e18e830281e3 0x5235fc49107fd 0x133a27ac4ff09ea)) (q (w 0xaa20f9c1f303ea 0x81c11a41f58652 0xea417183a4899f 0x1b0614e82a306ee) (w 0x962361c20704b9 0x68414246c584da 0xdc15446c78512 0x12e42cd4037827e)))))) (q (q (q (q (q (w 0xae415944b98962 0x1b2e1a584388d93 0x1b3624782070881 0x912367c1fb0461) (w 0x115c25446d184c2 0x1b5619a837a8da7 0x1b5e15f82b7079d 0x49c2b4832f09b5)) (q (w 0xba420841278252 0x1b660f484228823 0x109a18bc395062d 0xda415446db87ae) (w 0xd9c35946dd86de 0x7d619181f48d67 0x121c16680df06f9 0x10840d284108dbf))) (q (q (w 0x5fc0a34411884e 0x5fe0af8153002a 0x1b8610b821b04a9 0x13ca371c48f0959) (w 0xea372c4d30226 0x66047808b0032 0xee23e838306f9 0x1b9e18480210cb5)) (q (w 0x1152374c4170951 0x10e4220821708ea 0x1b2414f82bb0676 0x1bae1d8848d0566) (w 0x112c376c40d028d 0x10ec0fe86ec8ddf 0x5ac24682a90dde 0x1bc62a6833a8ddb)))) (q (q (q (w 0x10e4220821708a9 0xa7c1ee86f10de7 0xf440b581630dda 0x15342aa852d0792) (w 0xb4437583b1091a 0x1554203840105a6 0x2c1d8848d0a9a 0x63c225820c8dd7)) (q (w 0xec437584390882 0x1bb6005848d0a5a 0xd62378c1ed0511 0x12bc2ae46f58176) (w 0x1be605e83588def 0x157237dc3830ab9 0x1bc42a546fd8962 0x1bfe090812309b2))) (q (q (w 0xf2a380c47d0ab9 0x1c160ab870387b6 0x10e40c3844b028e 0x155429683b10dd6) (w 0x79c14446eb891a 0x1bae37586ec8e0f 0x12a2376c6fd0aa5 0xe0c24a46fd88fa)) (q (w 0x18240cf81908e13 0xec42468441080e 0x1c2e296854d0dd6 0x11fc1ca87090aa5) (w 0x15742a486f705aa 0x110c22386090ab6 0x1c2c1fb84390882 0x1024246854d0dd6))))) (q (q (q (q (w 0x9bc14246eb8546 0x1c2e23f84a88e13 0x5660a381590e05 0x1bba381c0290795) (w 0x10e422581590276 0x14b4375848d0762 0x123425641598aaa 0xe6a0acc1590dd7)) (q (w 0x63c30446ef8706 0x89e11f82268e1b 0x1a7a387c30d0735 0x1c340c8469f86c6) (w 0x102c154470d808a 0x15542a681590e23 0x1c4e073837a82b3 0x1c3e1c184b10e1d))) (q (q (w 0x36c07b81070a25 0x107414440f784be 0x1c5e04d82308e2b 0x11d238cc2cb080d) (w 0x644203471b87be 0xf7c0ab83ca8e3b 0xf2c01482b28e3f 0xac41e847218792)) (q (w 0x1c9607382468e47 0xc1a393c3d708dd 0x5416984070e1a 0xc22386c3b1091a) (w 0x1c3415883d10042 0xb5438e470d8762 0xacc0b183d08e3b 0x7f4100871d0006)))) (q (q (q (w 0x123439083db028e 0x19dc387471d8762 0x14b4357870d0aa6 0x1c362ae840d0a9a) (w 0xe5437fc6ff0aa5 0x10ec393871d0e1a 0xcdc19f83430682 0x14b4206840b0552)) (q (w 0x564246854d0aaa 0xe0c1bc41598762 0x1c360738248866f 0x7f421e470f8a92) (w 0xc9c212471d8892 0x1cae25984a88e53 0xb52396c0ab06a1 0x1cbe20083ff009a))) (q (q (w 0x11f401d80f70931 0xd141d440f78706 0x66c0c84731874e 0x153416a47338496) (w 0xe543574735809a 0xd1c1a587350d5f 0x1c3a39ac4390546 0x1c841ef8147030a)) (q (w 0xb3c2ae86f308fa 0x15342aa87350552 0x10e410b81f102ea 0x193c1d8844107fe) (w 0x1c3e2968159091a 0x157421c844301ed 0xb2c21c834f0696 0x12340ac83b107fe))))))) (q (q (q (q (q (q (w 0x90a07bc70f0aa6 0xa0c2a4854b04c2 0xf7c0a38199030a 0x7c40ba85550a5a) (w 0x1bcc23e8721042e 0x13439984390aba 0xb3c296864f0882 0x15542a680f70552)) (q (w 0x12340ac83b107fe 0x14b61eb842081ef 0x1cd415482db0de6 0x3dc376854d0aaa) (w 0x12341d8864f07fe 0x37c1bd40f782b2 0x8ba399c5130e1f 0x183239ac231004a))) (q (q (w 0x4cc108460d82d2 0x58e09781628423 0xcea227c3bf089d 0xefc229433b8522) (w 0xece09a83b288a7 0x83a159c28d0565 0x4c40c8420f8266 0x65609881948323)) (q (w 0xb520c9c1310325 0xa4419c42d5851e 0xcf6148833c8673 0x832228c3bf08a1) (w 0xefc22a420d8266 0x65e098819688ab 0xb6216bc28f05ad 0x4c434b42d9851e)))) (q (q (q (w 0x1b2614686c88d2f 0xf52327c48d0c9d 0x4b41d743b7876e 0xebe23f8680825b) (w 0x1b420bfc13102fd 0x118437c43d588fe 0x19761ca865c8d03 0x12a2331c29d0cc5)) (q (w 0x12fc00046d188c2 0x4de26181368003 0xa5626884c90529 0x52000c4c70001) (w 0x4e400a412f825e 0x4d609a80148273 0x52098c1310029 0x150400a41338266))) (q (q (w 0x130e2888014897f 0x52263c5430029 0x135c00a44c98a7e 0x1e0038146802b) (w 0x51a006c00d028d 0x14d40a340118022 0xed4145812c828f 0xa2e1dc83b2825b)) (q (w 0x51a09ac2930269 0x16a425f41478b4a 0xed628d84c28767 0x132225fc5ab098d) (w 0x138400a44c38b4e 0x131e259860a802b 0x198a264c45b0be5 0xaac18144d1854a))))) (q (q (q (q (w 0x1446050833a89af 0x5ac29ac23102c5 0x26c05082b307a2 0xb54151833b000a) (w 0x13437583950e42 0x3dc1d8864f07fe 0x14fe2a6848d02b2 0x150600680070265)) (q (w 0x9122a1c4870951 0x1bdc2ad45f381ce 0x198e1a086ca8c17 0xd0e21d83430881) (w 0x12a2365c4130a85 0x11c16b46f98826 0x12a239bc3090606 0x116425447398bfe))) (q (q (w 0x109c0d2868a8e77 0x104082473d8842 0x1be637c85568e7f 0x1ce4393c4470e4d) (w 0x1d0e13b82868e83 0x104c3a086b30e71 0xaa429f85570a9e 0x12b423b854d0aaa)) (q (w 0xf04312843e8e8b 0xb2c18e83170e7a 0x157413383410696 0xdf41c6851301c2) (w 0xe041c6851301c2 0xc741d343418d5e 0x14fc3a28341068a 0x11dc2a685550552)))) (q (q (q (w 0xd06256848f0a92 0x15342aa87410551 0x121c1ca854f0826 0x10fe29f85570682) (w 0x9142ae849306f9 0xfbc103854901ce 0xeb40f886d10a8e 0xcfc1a38439087a)) (q (w 0x104c1668487087e 0x12ac1ca85510a9e 0x15542a682a90682 0x8ca1a0c53f0aae) (w 0x121c39c43ef82c2 0xe3c19283a6887f 0x1d0606d81088927 0x1af23a2c3330879))) (q (q (w 0xf5c21087210812 0x1af421f85568d7b 0xe542a78413059a 0xd042a68323095a) (w 0x10fe29f8557090e 0xd023a3c24108d1 0xfa424d47498646 0x99c1c084870e72)) (q (w 0x121c1be838f0a26 0xe3c28980e10702 0x157429f85570682 0xd0621f848f0a92) (w 0x12ac1a08749074d 0xf0c1174341887e 0x126e1eb841087d3 0xd043a48555074e)))))) (q (q (q (q (q (w 0xd0629f843f0956 0x1c9a21fc47b0951 0x12bc2ad854986ce 0x15342aa82a90aba) (w 0x126c2ad47398682 0x14fc2aa855d095e 0x1d261a087390646 0x156a37bc6f70681)) (q (w 0x153c16686f70d7a 0x155c2a684ad072a 0xc8c250849d0a7e 0xe9a1a0c3410e72) (w 0xc8c3a483410956 0x120c36a43418e72 0x154419a870e8a7f 0x120c1c685130702))) (q (q (w 0x15342aa82a90ab2 0xeb421546bd8682 0x1c3e05c83568def 0x9a424c473986c6) (w 0x9a62228483070e 0x1c3a3a4c40907fd 0x84097474b88ae 0x1d3e24186d28e9b)) (q (w 0x1bdc39784190e41 0x10aa2abc4130aae 0x155c3a747518886 0x154419a855d088a) (w 0x153435783ab0a9e 0x120c2ad84570d7a 0x1d2a2abc3410ab2 0x15642a8833506ba)))) (q (q (q (w 0x155c1b484f70682 0x156c2a685550552 0x1d4e38784f68aaf 0xe92240c4810951) (w 0x155e35e85570956 0x1d2a347c3870d1d 0xd742ad8551066a 0xaa42ab836909ee)) (q (w 0xd042ac854d0aaa 0x1af613682868aaf 0x1034211474b83c6 0x1d5e1eb84748eab) (w 0x15342aa82a906ce 0x11742a845578aae 0xe041c787328eb3 0x156419a84830aae))) (q (q (w 0xe1c1bd47338682 0xc8c1d5475b81be 0x1cce2ab85510e66 0x2c23aec48306f1) (w 0x1d7e08681090126 0xb8c2fec5fd0841 0x11141ae845705d2 0x1d8419183a68ec3)) (q (w 0x1d861a085590aae 0x111422b840b0bf9 0x1d841d086f90bfb 0x115c241854f0aae) (w 0x156c1a0855906ba 0xe6a399c7330aba 0xbce254837905e6 0xbca0b2c165076d))))) (q (q (q (q (w 0xa142a543b7866a 0x85c12b47618246 0x18dc12f87608ec7 0x1d862ad855d088a) (w 0x1d823b2c1ed050d 0xafc21147618df6 0x7b421342bf884a 0x12341d886f28ecf)) (q (w 0x15540ac829f0ed3 0xbcc19987610ab2 0x1cba0acc6f90cee 0x123407b829d0762) (w 0xccc2ac82f10a9a 0x1d840ac86f905e6 0xffa0acc5ff0cee 0x1bec0ac42f38762))) (q (q (w 0x11940b2846882b3 0x320b2c295099a 0xa7c07b429584ea 0x12b207bc5550ed2) (w 0xcc0b944cd88ee 0xf4415d83ca82e7 0x1bee09d81628cef 0x1cba3b0c21b08a9)) (q (w 0x1cbe1d882f305ba 0x97412c8213041d 0x1db607582588ed7 0x1c040ac418f831e) (w 0x1c0604e823082b3 0x1d4a3b7c1f5074d 0x14d23a9c35d06de 0x59c014809b0142)))) (q (q (q (w 0x19dc2f8833b084e 0xa7c1d880f707b2 0x14d61ec86b881ef 0x14d235cc4910959) (w 0xca43a983ab0702 0x156422283350e66 0x15442ae855b05e2 0x14d60ac85530bfe)) (q (w 0xca41ec80f70e79 0x154c29a8341053a 0x3de2ae847d02b2 0xa1406b866501b1) (w 0xa741ec873c82b3 0x156e103822e8a6b 0x35c06c80910165 0xf2401481628167))) (q (q (w 0x102c1ff45ff8796 0x1cce1f082a88ccb 0x1c823a9c3dd0791 0xaa23b8c3c90572) (w 0x17a23b9c37306d6 0x11d2171c34505c6 0x102c21045e987c2 0x96404e820e8eeb)) (q (w 0x1d5c07b477784aa 0x1dee22684728ef3 0x1df613881f904ad 0x35a3bfc21b08a5) (w 0xa8c2ab47818066 0xedc2a84783853e 0x1de41ae85590906 0x15742ac87590706)))))))) (q (q (q (q (q (q (q (w 0x9c36447598aa6 0x1e1e1eb80f68f0b 0x1e0c3bac1f50ee9 0x1d642a685550d66) (w 0x1be43c3877901ee 0x1564241855108ba 0x1d6622484728df3 0x11c23c4c71b0bfd)) (q (w 0x1e2e07b86f90866 0x12b23c6c2bd0a69 0x1e1c3b8878b072e 0xea3c3c54d05e2) (w 0x1e1c3bc403b81ce 0x1e1e06083ee8ef3 0x10f23c5c20704ad 0x2123c7c4490402))) (q (q (w 0x144421d479180aa 0xdb42f445118872 0x3dc3bc86f90682 0xde416584d681ef) (w 0xcd41aa44d786aa 0x1be616782a886ab 0x10923bcc19f0321 0x135a3c9c40d03ca)) (q (w 0x39c0874795866a 0x199616786648f2f 0x18da3cac4830f29 0xb743584637888a) (w 0x1e6e16983068f33 0x10822f5c2cf0bd5 0xb3c181479d85be 0xc6618983188f3f)))) (q (q (q (w 0x1e8614e82a306e9 0xa123d1c01d0071 0x6a414347a58436 0x1cf23d3c1e3084a) (w 0xf6c36c473d8f3a 0x1ea6105825c8f3b 0xf3a3d5c1610e45 0x1d4a3d6c1610562)) (q (w 0x59c0b14753855a 0x1ec619a83568f5f 0x13dc08d87670a95 0x124c2ab86dd0586) (w 0x1e0c07883950752 0x15342aa80f70a9e 0x182412b45578dfe 0x1ece05c87b08ecf))) (q (q (w 0xe541d347b588ba 0x1bfc3c187b781e2 0x15342aa80f70a9e 0x1eee13a81028f73) (w 0xea436e811909ed 0x153c3c180f1072a 0x13642a6855501ee 0x1bfc3dc838f0aae)) (q (w 0xcd422e84d689b3 0xe541d4835d0aa2 0x153c37f878301e2 0x11e42a6855501ee) (w 0x1364289855d070e 0xe541c983a689af 0x3dc2a7878301e2 0xa7426c854d0aaa))))) (q (q (q (q (w 0x1bfc26b85590682 0x135e15c873681ef 0x1d7226cc34708e1 0xba42104513866a) (w 0x7dc115454d8552 0x15561eb83c88a9f 0xd0427b87b30ab1 0xd7424f836d06e2)) (q (w 0x182c07b86ed0aa2 0xd2c3bf44f781ee 0x1d5a1a5c473050a 0x3de07b860b09ee) (w 0x13de238834708a5 0x10ea2abc21b08e1 0xe0c2ba455d8762 0x15bc20985648c17))) (q (q (w 0x1bfe0c5825c8ddb 0x23aec3b1080d 0xaa2000c0e301ca 0x9723c1c38f071a) (w 0x14ba3d9c2590426 0x1ee62b68011001a 0x15cc21084450d6d 0x12842b685630d66)) (q (w 0x17c42b8829d094a 0x104c2b785750572 0x136a35bc2c3057a 0x19d40ef839b061e) (w 0x105c2a384a106ba 0x157a187c6b70ad2 0x4a42af46b78246 0x13e42b4867503ba)))) (q (q (q (w 0x15b42b1877306da 0x1ef620b8547053a 0x12841c5838902c9 0x1d1c27c4165894e) (w 0x157c0b2856906de 0xd742b5856103ba 0x151c15a84a70942 0x15cc222830f082e)) (q (w 0x17c42b885750f7a 0xb0c15c84130ade 0x59615e82c3084e 0x70601081c10f5d) (w 0x108215ac3cf084e 0xad4182830f87ee 0xf240b28565057a 0x1ada1c4c2b90586))) (q (q (w 0xaf4161842703ba 0xe242b784150a8e 0xe2e13882588713 0x10840e083f70799) (w 0x15941ca8303084e 0xfde3da85708383 0xe542fb81c10e6d 0x5942b283890ad2)) (q (w 0xa7c16182b9057a 0x5962b68563053a 0x157a0e0c2a30e6d 0xb7c21281dd023e) (w 0x1b426d81c10552 0x15b42b183030612 0x159420a854702ca 0xc120e0c56f0826)))))) (q (q (q (q (q (w 0xad421082bd85be 0x7041ca87a107ae 0xad62b784130aca 0xe26036812109b5) (w 0x7740ef86070abd 0xc1416b804d038e 0xe542b482b50712 0x104c2a385650382)) (q (w 0x1ee20e0c56f082a 0x1bc42af42b5800e 0xe26090812309b6 0x17f436e870f09f1) (w 0xe242b48567066a 0xd742b685630ae6 0x15860e084a70942 0xd9c35983d70ee9))) (q (q (w 0x15a22b5c56d0ac6 0x7042b0856b0712 0x10e22b0c5750ae2 0x151a2b5c347067e) (w 0x193c2b281bd082e 0xaa42058665084a 0x12341d883d10ad6 0x5942b685630ac2)) (q (w 0x76c14441c18382 0x13e436e85688ac3 0x17f603481c88bef 0x1ade18684a10ddd) (w 0x136c377c1210ad1 0x1c3e0e083270646 0xe842b486b70ae9 0x1ade25681c106ba)))) (q (q (q (w 0x15a42b38383076d 0xd742b685630dba 0xede25384a50942 0x1ebe20b86150a8d) (w 0x13e43d781270abd 0x12342ba8571076e 0x49e38781c10d6e 0x157a1dbc1df038d)) (q (w 0x182c1cd46b78256 0xfda1cdc4a106ba 0xda42b384f90dd6 0x7041ae839501e2) (w 0x49c2b285630ada 0x704186839a824f 0x15aa093c1270ad2 0x74c0e3430d8762))) (q (q (w 0x136c18e86ee8737 0x15940e083f78642 0x49e093856f0826 0x159a0e0c33f0675) (w 0xaac253835d06aa 0x12341aac571024e 0x102c1e084208c17 0x49c30586650626)) (q (w 0x182c18683548627 0x15b40b283130552 0x1a5c0e543138ac6 0x44c26d43558392) (w 0xe541c785ed0a2a 0xba416e852d06ea 0x158c1a282e30552 0x10542a381650ada))))) (q (q (q (q (w 0x1e822f6c3130ade 0x15b42b182a30f6e 0x67c34545ed8bda 0x109c21283c5038a) (w 0x48c2fb469783ba 0x17b434b855f0236 0x151c093856d0ac6 0x17b6189856f082a)) (q (w 0x17de2af811f09b5 0x109c34bc1dd03be 0x151c1fb85ed07ae 0xc4e189856f082a) (w 0xfde1b387750d65 0xc9c0ee86b709b5 0x151c205852d0846 0xf5c1fb8569082e))) (q (q (w 0xc4c2b284130ade 0x7222f6c5630ada 0xcc619886b783be 0xcc429683f90395) (w 0xacc39080230052 0x158c1eb83f70bda 0x15bc09381650ada 0x159420b85470826)) (q (w 0x54c1e543318626 0xe8434b84248bdb 0x15a420b8547095a 0x1a5e18985650712) (w 0x1594209860b0add 0x1d1c2af460b8626 0xa422281c903ba 0xacc27c85710046)))) (q (q (q (w 0xaa436e8575061a 0x15a430586970816 0x151c19885730712 0x159420984170ade) (w 0x129c0b281270626 0xd742b685630942 0x100416f82d4824f 0x15b415a4165880e)) (q (w 0xc4e18f83a6856b 0x1d0a198c2750509 0x124c36e438983c2 0x9dc13a82b48c17) (w 0x424049810c8d2f 0x5c416380188127 0x54c0e242c7811e 0x96404e82548ddf))) (q (q (w 0x1d0e22e87b08e1f 0x41408381a700b1 0xebe07083ae834f 0x11ba3a3c1490371) (w 0x1a6c1e8446f8ea2 0x1d4604c81328d37 0x110421c82170419 0x1ec60c4876a8f5f)) (q (w 0x72a3dbc15d0465 0x108a3dcc131025e 0x5ac0b147bd833e 0xffa3dfc3c907a2) (w 0x17623bcc4070ef2 0xc840f747c18ce2 0x1f160bd82428f87 0x1f1e010802307a1))))))) (q (q (q (q (q (q (w 0x90a3e4c3d70795 0x13643c447cb83e2 0x1f3602d81b889b3 0x101a388c6750e21) (w 0x14423e7c40105be 0x17427147d18ad6 0x48426f47d380ca 0x103420047d58b22)) (q (w 0x1f463e884728faf 0x175c00680070765 0x3400385308767 0x4bc0e247d98b02) (w 0x51c00680070262 0x714021874c8fb7 0x443ec474d838e 0x94c247820e8fb3))) (q (q (w 0x1c3c3a6420f84b2 0x1f6e00887da8fbb 0x5f43eec7dd04b1 0x3400885328fbf) (w 0x1a2a3f0c593000e 0x1f8e211842705ca 0x1f9612e819b04ad 0xaca3f3c2b10055)) (q (w 0xec41e847e98cee 0x1fb61d883ca8fd7 0x1fbe0e5818106a9 0x1fc60be86a904b1) (w 0xe161c183850a55 0x5923f9c1f5084d 0xe0c1bd47f58922 0x1ab635685b68fef)))) (q (q (q (w 0x1fe6278844509d9 0xa123fdc4910325 0x62c3fa47fd84d6 0x1ffe0c584068feb) (w 0x19ea3a2c4430e89 0xeb41f84385870a 0x19ee0af81c887e3 0xaa20a8c1510bf9)) (q (w 0x722192c3250656 0x1d442fec01f004a 0x200e0c087d69003 0x86c370804904ad) (w 0x652402c4ab042e 0x14d2403c1c9008a 0x202614f829703ea 0xaa2405c3d70845))) (q (q (w 0xe0424c480d865a 0xb0c15c85f0901f 0x20461ef83ca8587 0x204e15980050675) (w 0x205616a80030565 0x205e01382330419 0x102c40cc3d90551 0xc7c03683069037)) (q (w 0x12d42f3481d872a 0x164232ac6550ba6 0x13ea25cc4b90c42 0x1412310c58706c6) (w 0x174240fc35f06c6 0xd8640f850d06c2 0xd962de83650a05 0x171a40fc1d50511))))) (q (q (q (q (w 0x8ba1b0c36106ca 0x1140e24365842e 0x8bc04c82109043 0x20840e448238466) (w 0xa7436e861c9043 0x11c41a387108c3b 0x1f42388c4750fc6 0xf8c3f14825891a)) (q (w 0xee40a987da904f 0x9640c487509053 0x1134154482b84ae 0x7840f382b4889b) (w 0x20b630184a883c3 0x6c01c482f88fe 0x20ce05480d89063 0x12a241ac0b5021d))) (q (q (w 0x10543024837882a 0x20e63b988328c0b 0xbca145c2930515 0x123418642f3891a) (w 0x1f5630387d4861b 0x63a3ccc28f0f31 0x123c3d4418f8922 0x150600885408f53)) (q (w 0xe6a31bc4af0c6d 0xef440d483b8302 0x134615184d09037 0x1a7a336c66d0de5) (w 0x4ec413469f88c2 0x209e0a288388de7 0x1cba134c4af04d1 0x104c3a7472f891a)))) (q (q (q (w 0x1a6e22d869a9073 0x31a237c45f08dd 0xb52062c0c5000a 0x31e1ff8401009a) (w 0x1d6a2a0c1470a81 0xe54268475b88fa 0x1ec600587b089a3 0x1c2a39cc4590e71)) (q (w 0x1174240483d8966 0x1f662c087d88903 0x20fe1a184550875 0x17c41d887030565) (w 0x20840cf81948e07 0xb6c16a4841838a 0xa941de80c69087 0x108a423c3b9108b))) (q (q (w 0x8ca424c3bb077a 0x27c220484b803e 0xc1c165837e909b 0x21463cc83a6909f) (w 0x642429c6630a21 0x215620083ff009a 0xbcc02681990321 0xf5c23848578c9e)) (q (w 0x216e19a837e90b3 0x12fa3dcc0110f71 0x1764003800d0022 0x1fa63f483d090bb) (w 0x217e2e787430b79 0x1714430c4450b91 0x219620e83fe90c7 0x1f6a433c1810389)))))) (q (q (q (q (q (w 0x21a6326826d04d6 0x25c12987fb04ad 0x7a414142538016 0xfe61fc84228ff7) (w 0x952435c3870c6d 0x55c2ad486d891e 0x175c22285da90df 0x11141d945d98bb2)) (q (w 0x3400884bf0c46 0x4d225fc5d9000e 0xee4003800d0022 0x21c60fc85408bb3) (w 0x34439c011025d 0x1af243bc14710eb 0x7541414879839e 0x96402580ec90f7))) (q (q (w 0x9cc438487d8e1e 0x72a43fc25d04b2 0x81c436488180d2 0x156c012823090db) (w 0x21c41184883840e 0x1d0a442c02502aa 0x84425488786c6 0x81c0fc84529097)) (q (w 0x222e35185f89113 0x1262446c15d045d 0x11d224cc37b0e8a 0x13dc38d474589ee) (w 0x75437744f787be 0xe940b68158911f 0x136435a48918512 0x13d226cc3d70f12)))) (q (q (q (w 0x1c283800d0022 0x1c26144f58a0e 0x141e2ea8011001a 0x4c2449c17d0e1d) (w 0x20fa44ac011000e 0x1c29b48978bb2 0x22662d98011001a 0x6e244dc3d70bfd)) (q (w 0x10541f9489d80ba 0x1a1a1f9c48902f6 0x2dc2814687890a 0x1c29e40b7817a) (w 0x16244fc00d0022 0xfe0868107007e 0x2dc27c80b90acd 0x46408e84e680b3))) (q (q (w 0x228e00680149143 0xeca44fc5cb113d 0xd8c3da43b38022 0x229e1908426914b) (w 0x8a2187c30f0821 0x6144364229817a 0x22ae44282329153 0xc8420083c30841)) (q (w 0x125c3ea81750812 0x39c2e98261048e 0x129433c84170b62 0x8bc2a984430956) (w 0x15fc25c8591042e 0x22be23f85d2915b 0x12e42bf88ad0952 0x2014129812e915b))))) (q (q (q (q (w 0x8c4012821b0282 0x173a402c217045e 0x16f431a845d0892 0xa142d18805115a) (w 0x11242e848ad8436 0x116e22f845b0b9e 0x12a2458c47d0ba5 0x22c4456856908b6)) (q (w 0x174c3ad85209167 0x3641a3844e916b 0x18a402b801b104e 0x86c3ea8107021a) (w 0xdec1c080c5043a 0x173c19a88b50b46 0x1a0a062c8b10b7a 0x1a0e25580db01ce))) (q (q (w 0x41c08180570721 0x22de08a8520916b 0x22e62c887d5116a 0x3cc37087690325) (w 0x25c314833b0006 0x314224844b1172 0x8740a084ab0b96 0x85c10d8683115a)) (q (w 0x2062062c21b050a 0x16c41d885ff0cca 0x168c2e58679082e 0x16c22a9c5530956) (w 0x12e445946298dd2 0x1bdc44d46838f4a 0x20662de85cf066a 0x1a7c1a380d50a09)))) (q (q (q (w 0x4f440c85d1089e 0x15a422d821d0886 0x1e9425c80c5115a 0x31634185bd094a) (w 0x1a0c062844b0aa5 0x10ba062c8ad027a 0x11842e2442f866a 0x10542da445b88be)) (q (w 0x168436e4553882e 0x16d62e0851f071e 0x19b2341c1db050d 0x1a7e14982910536) (w 0xdf240cc2070879 0xae41d448ad8916 0x7d41548317072a 0x1c8a459c5c10b42))) (q (q (w 0x7fc12b472382be 0x8f411b84c09173 0x8f60748618846f 0x1a22260c0e904ad) (w 0x172423f85c510c6 0x22ee1d8845a8d13 0x19fa45ec05b0611 0x1f1c3f4467f80d6)) (q (w 0x23060b385fe917f 0x230e130847f0e49 0x131a072c0e50975 0xdc423944bb839a) (w 0x1a4e34985c4898f 0x2042462c1230b1d 0x231e1d8881182a6 0x230e0ba88c30b1d))))))))) (q (q (q (q (q (q (q (q (w 0x15f2464c81b0849 0xb2c01d48c39186 0x102425e843a8077 0x12cc23f864f0762) (w 0x12f62e1858f04c2 0x984465c47f0be5 0x132a466c5c503ee 0x1a2400b812d0002)) (q (w 0x167c26486a7048a 0x116c130847f0a72 0x171c31785c503ee 0x163a000c5670b1e) (w 0xea200bc567119a 0x5a122c395063e 0x214440e4017897a 0x202418e8395048a))) (q (q (w 0x48c08f85bd09ca 0xf9c20985af0b82 0x182c12243e78b1e 0xe3419244bd872a) (w 0x182e1d483a50993 0x16f2353c4930dba 0x12ec3f948518246 0x16842e083d70a92)) (q (w 0x1394353851e8977 0x20f425d8602919b 0xdc43ab44bb90a2 0x8e42818851119f) (w 0x159c1f384bb0c5e 0x163a11cc0170b1e 0xf9c2b3845b107a 0x15f446180170472)))) (q (q (q (w 0x8e61f385c2802f 0xea427284c90a3d 0x47c08a8371074a 0x16842e0811b0a06) (w 0x20f430181230b7a 0x45446685bc87cf 0x16842e08123023e 0x8e41f344bb8a06)) (q (w 0x8e6255858f091a 0x17ca1f3c11b0975 0x5c11c85c503ee 0x163c130847f0ace) (w 0xd0c19d40178afa 0x15240fa42398882 0x132640386ee8977 0x170a317c21b04f5))) (q (q (w 0xcc428f48078826 0x73c272853b0226 0x5c14481d503b6 0x5c0f888ca802f) (w 0x7562be858f04c2 0xcb43b987270551 0x1b72461c6db064e 0x97c2f943118622)) (q (w 0x15f42f9c47f050a 0x5e0ea801703e2 0x354068801d0d19 0x2a410f401d8432) (w 0x1a3619283aa83ab 0xe9200bc0170b91 0x432466c76f06ce 0xda419243498692))))) (q (q (q (q (w 0x90a468c3a5074e 0x234e0da82438446 0x194246ac8c50b79 0x170c2d788d7891a) (w 0x20f420a84170002 0x1e22000c58f0c06 0x19441fb852d07ea 0x170c1eb85af063a)) (q (w 0x16842e08415082e 0xb341f943f58aa2 0x46c467850287e7 0x15442e480010b1e) (w 0x600b857d11aa 0x17041eb85490fe5 0x199426c483d8b42 0x234a26cc3b10be2))) (q (q (w 0xba415448d388fe 0x20fa46cc4250cea 0xec4246843b0f4a 0x42be847f0f96) (w 0x154420a85c30b92 0x11fc2b38693002e 0x1d72349c5c90afa 0x172401d875d891a)) (q (w 0xec11285c48077 0x1a4c0ba81b1094e 0x170c2de857d0ace 0x89600b8551082a) (w 0x132c096803b0d11 0x1a4c0ba8177046e 0x159c29c85bf044a 0x170c25385bd0afa)))) (q (q (q (w 0x171c00b8551082a 0x4b612f82848077 0x136201dc0010076 0x7dc2f94225891a) (w 0xec1eb82250b8a 0x105420b85c30b5e 0x159c2be85a10b82 0x172400080170aa2)) (q (w 0x16f4258882e8077 0x89601d857d0b92 0x1724258870b0af9 0x11fc12181ba846f) (w 0xf5c45342438b92 0x139446985af039a 0x1544121806500ba 0x8dc2be85c9002e))) (q (q (w 0x38c07242438ace 0x88c0a581370492 0x167c0dd814d01c7 0x11fc2a885390b7e) (w 0x39613182650ace 0x4de0da81cd0501 0x14e42df859f01c5 0x39409b806308fe)) (q (w 0x90c12f826504c6 0x5c2a88567046e 0x18e000857d0b92 0x16f42e484b10e15) (w 0xb0c3c440e38afa 0x111c3e782a907ba 0x123407188bb104a 0x18c0ba817b0b86)))))) (q (q (q (q (q (w 0x159c2be85a10b82 0x18e2de80170aa2 0x894031845b0951 0x159c2de84b10076) (w 0xee2be85c908fe 0xab418786e70799 0xddc45981ed07b2 0xe9c2da838f11b2)) (q (w 0x170428f87310752 0x16bc18e83950b42 0x1a1a031c551082e 0x18c06ec26701ba) (w 0x235c1fa85c50b92 0x105420b85c30b5e 0x1c2c031c5510ace 0x171c2578603002e))) (q (q (w 0xec000857d0b92 0x396257870a81c7 0x6dc09bc1cd1079 0x91424986b2836b) (w 0x1742d784e5072a 0x99c28f81b500ca 0x11fc2d085c1048e 0x4dc0dc41b581ce)) (q (w 0x5340a581f2826f 0x167c09b817702f2 0x232c2b385390b7e 0x18c07181b5025a) (w 0x15f42e480010076 0x912096c0170aa2 0x13941ca85eb0d66 0x16c032805d0b5e)))) (q (q (q (w 0x4b409bc5a10b82 0x38c0da817b0b86 0xec03185c90aa2 0x38e2be80170002) (w 0x39622d80e50b91 0x7dc2e4847f0e19 0x185a096c5c50ace 0xd3c3bf414b872a)) (q (w 0xdc406a84c7050a 0x39c08780b500b2 0x159c07285c7026e 0x18c096817b0b86) (w 0x15f401d80e30aa2 0xea2000c001002e 0xe341c780f10d66 0xea41c786b2802f))) (q (q (w 0xd1446c403b874e 0x38e18e842680c7 0x1262072c25f0d0d 0x189423f838301ce) (w 0x1cca096c47f01ce 0x4de2128427081e 0x4dc0a6c3271019 0x7ac0f2853a82ef)) (q (w 0x6d602a808a82f3 0x1edc11788211001 0x115c2e241bb82ba 0x88e19686aa83e7) (w 0x8961ec832d084d 0x8de1ee837308e9 0xf5c121c3f708e9 0xb52131c5a10b82))))) (q (q (q (q (w 0xe541f34265808e 0xea187c58f11aa 0x6ea01dc38d03ea 0x115c232432783be) (w 0xf4c42b85c510c6 0x17042058775084a 0x170a196c5c70b42 0x1544032832d0c0a)) (q (w 0xdc41b486dd064e 0x42d085c106ba 0xc3c2d785c90966 0xcbc08d85030afa) (w 0x23542c7811f09ca 0x20cc0bc8224861f 0xe341c782a9006a 0x140c197830f0756))) (q (q (w 0x47c08d851f09ca 0x23542d085c1022a 0xfcc2a8430f8b1e 0x1b7420583270b86) (w 0x42be85a10b82 0x235419784250812 0xe3c11282a8864f 0xcbc19383ab071a)) (q (w 0x46c28f84e50a06 0xe542d78115023e 0x170418781cd07ce 0xc3e2c788d50b42) (w 0x147a193c0fd01b1 0x74116432d822a 0x108a00ec213027a 0x104c2db422d8e22)))) (q (q (q (w 0x11742f1434f8bba 0xe0c2f3437388b2 0xfd60c4876c87e7 0xf6c453440f8956) (w 0x6a40cf82588927 0x120620a84808933 0x1fa221fc415087d 0xf8c21344cb82ba)) (q (w 0x14e6038867a89b3 0x1f3a2a8c41501ed 0xf8c11645678762 0x193c292459f83d6) (w 0x62c44045b5882a 0x6a40d0880a8b7f 0x5460eb81508b8b 0x72a2f5c4830bc9))) (q (q (w 0x13dc2a045f380e2 0x1af40cc86c489ef 0x11f42f546178956 0xeec2d287208bd7) (w 0x190a2d2c3b90542 0xf7c1e746438956 0xf8c0f584268cf7 0xd1c44446898642)) (q (w 0x1a4e1eb885908ea 0x1aae0a3800d1129 0x3b6008800d01d9 0x1af624184870bb9) (w 0x1afe35f828f0df1 0xeca362c4870b99 0x4bc11743b38bae 0x1c36003800d0df3))))))) (q (q (q (q (q (q (w 0x1c4633880c11155 0x1d8a24cc4ab0931 0x972399c4ab04e2 0x3b625586ab01da) (w 0x12a212ec2f90849 0xbfc1e842f98cc2 0x1d8e23e84f085ff 0xf223b6c5eb0951)) (q (w 0x6d23bfc293051a 0xbac3b941b583ca 0x1ccc083810308e6 0x21a399c0a904e2) (w 0x35c02a8773062a 0x19c401680c10e22 0x96218ac06b0012 0x5843f347118306))) (q (q (w 0x1e2601680c100d6 0x8f23bec4ab0ef9 0xcc042423d81d6 0x12640c284008f4b) (w 0x150407647cb8956 0x12ac139871081db 0x1c00888a28e23 0x200610b85408fcf)) (q (w 0x11ca406c3210369 0x209c3b98035089a 0x209e0f28754889b 0x412417c21b10b1) (w 0x17a4154483d80ae 0x220601c80d890c7 0x1c32444c0a901a1 0x4cc37c470d8a82)))) (q (q (q (w 0x5a60b482328df3 0x1efa34ec69d0bbd 0x22561498009051a 0x113230fc48b0c3d) (w 0x209c296889f0816 0x168c2e583210d12 0x12a4226c67907ae 0x16f423085d1072e)) (q (w 0x12e408a85210c0e 0x227a451c1230ad2 0x3ac38887330d12 0x168c2e583150a7a) (w 0x148445183970ce6 0x48c2e881150c0e 0x124e0f58492862b 0x228e1398271113d))) (q (q (w 0x63c29e82050981 0x1e2424988a30956 0x116425b84a90cf2 0x116434c821e831f) (w 0x15a42de80a9018a 0x19e41908793113e 0x1e4c44f82710926 0x12a433c83210926)) (q (w 0x181c22c84b7072e 0x15a405e81150a42 0xc5423186330b7a 0x3a429e42058246) (w 0x63c18a44c181d6 0x45429086070b7a 0x116431482050246 0x16f407b8315096e))))) (q (q (q (q (w 0x31444f418f8246 0x63c09188b0840b 0x43c0d7827e831f 0x984395844d0c66) (w 0x48c07380f70966 0x118405e86070ba6 0x63c2bf85bd0ad2 0x2fc11c41af8246)) (q (w 0x81213fc4ab0462 0x1a24461885903ca 0x1134254845d0b9e 0x12cc2de85a30b96) (w 0x2a4312821e840b 0x124c3c9889f018a 0x18d425486790642 0x39c2598261040a))) (q (q (w 0x63c2bf86070ba6 0x81609188b70246 0x6be09181af116d 0xc141e38695080d) (w 0x2fc29e82d300ce 0x227c109865f0462 0x124c19087930f12 0x87e12f84ab0cf2)) (q (w 0x39c10f84b90951 0x195c254421f8afe 0x6bc10f8606862b 0x6be091818f040a) (w 0x21640f280c504f1 0x173c2d185cb1186 0x181c0d7863508ba 0x814091818f0b7a)))) (q (q (q (w 0x63c2bf88af072e 0x10340d5418f8246 0x5920d5c055030a 0x7cc2e341658956) (w 0x102c39441af86e6 0x11f424385e083e7 0xad411d885c840b 0xdce05580d8843f)) (q (w 0x3400380110769 0x1136205852c878f 0x10c22cfc6710b3d 0x1f8a303c1f7066a) (w 0x2152312c4230352 0x100625584010336 0x35a314c44910b1 0x181c2cb416982d2))) (q (q (w 0x18ce24583ad0762 0x110411c809f04ad 0x1a6623e859a8d2b 0x11c2394c6891135) (w 0x7943f084718892 0x164c1eb88c30d12 0x18ac2a1472b8b16 0x63c2a58595082a)) (q (w 0x19dc46082248a87 0x8043f048a387b2 0x1dcc23748ab8686 0xc8421083ad0816) (w 0x164c19a83d70e52 0x1ca62c7855f0b16 0xaa424a82cf0e91 0x1d4c22184470706)))))) (q (q (q (q (q (w 0x165c1d887d10b36 0x162c2c984ab0e52 0x1d263a1858e8e53 0x36406a802d0191) (w 0xc341a180ad0406 0x228c3c982a90fc2 0xec424983210cca 0x16641af87490b2e)) (q (w 0x162c2c984ab0e52 0x137c2af858f017a 0x1dca394c54b00ba 0x164c25587570cca) (w 0x1ccc3f047498b16 0x36c28c8689104e 0x164c08781170faa 0x163c05e858b0b22))) (q (q (w 0x1d241eb86330aee 0x1ca42af858f0c56 0x16442a183970d32 0x2f43a1462b831e) (w 0x18ac2cc835f0abe 0x18ae0c785910b1e 0x163c319c0bd0f2d 0x1f2c45582a88e93)) (q (w 0x1f5406d88a30926 0x2f42c58593021e 0xec4332855f0b1e 0x165c3a485770956) (w 0xe5c34c87290c56 0x63c2af85910a86 0x45c28c45438972 0x14cc0c187e08c57)))) (q (q (q (w 0x15dc339873310fe 0xdec28c80db01ce 0xa2c19a871f0eb6 0x162c2c984ab0b2e) (w 0x1654243858f0f0e 0x60c39587d48307 0x150c2c8859b0706 0x11320c1c18f072e)) (q (w 0xdac3b9837b8632 0xe5c0c183d708ea 0x60e0c7858b0b26 0x166432b873b0b1d) (w 0x11ec2a584150306 0x11360c785950b36 0xc5223dc1a90845 0x16642c784590cd2))) (q (q (w 0x63c34c818f0306 0x97612e867c8307 0x1df418ac0eb0a65 0x1c4c2bb46578ce6) (w 0x124c3c987e10cae 0x120c2c783350642 0x45c3ea85190f12 0x60c2cb859b0706)) (q (w 0x63c2c88543089a 0x61c38287e08caf 0x7f429982d30eba 0xec43c3827f0412) (w 0x150c22681830cae 0x6643554183831e 0x145a0c7c16f030f 0x78c2ec427f822e))))) (q (q (q (q (w 0x45c09084d4889b 0x195e2a082388a87 0x12ac109821b0875 0x179c1d785288877) (w 0xdd234cc5870bbe 0x150444b433f867e 0x44386471f8956 0x9bc076470d828e)) (q (w 0x1ff43a582871092 0x3b2394c1ed0e0e 0x3b62ec84ab108a 0x12ac0b288450d55) (w 0x44c290472b8bb2 0x1d2614481828e67 0x17342bf817b0e49 0x118425888368e4b))) (q (q (w 0xcc434b85450a0e 0x3dc00085430cc2 0x60c3a481ed0342 0x97c33080f70e4a) (w 0x1d2608b85248e4b 0x1c943a9c2850305 0x101c0b182fe8e4b 0x10041de86ab000e)) (q (w 0x12ac19882770bb2 0x78c206825c85ff 0xbfc2a1425d8956 0x60c1cb87250de2) (w 0x227c198873285ff 0x1bc412e82ff09ce 0x1d4c1cb81830e4a 0xbfe378854284bb)))) (q (q (q (w 0x60c39487090a85 0x1d2c44f472584ba 0x97439287298ffa 0x9760c1861b0306) (w 0x10040d7843f0a0d 0xa9c1de86710a22 0x151438685d9077e 0xcc4384828504ee)) (q (w 0x60c12e82ff0956 0x1c3217fc1830c36 0xa14144827703d2 0x484278443f8662) (w 0x60c17f84b10de2 0x8cc02e883485ff 0x227c383816709ce 0xa242bf827701ce))) (q (q (w 0x1761988709050a 0x1484378811309cd 0x97407b82ff00ba 0x47427e405d8306) (w 0x176432b41838246 0x45c279425d8022 0x13a43f342ff823a 0x1d740cf82f28caf)) (q (w 0xd743ab83608e4b 0x1df622c853a8ea7 0x13d21c2c3850c6d 0xbfc13a8277023a) (w 0xa141cc81ad00ba 0x48408e84d28c6f 0x17431b87070f13 0x170a31bc399035a)))))))) (q (q (q (q (q (q (q (w 0x1a6422c851f075e 0x60a1d7c6270c72 0x18dc1cc81ad00ba 0x4241a680b08c6f) (w 0x1f042a040b18206 0x1a6613a83b2869b 0xa0a3e5c01f099d 0x162223dc1e308f6)) (q (w 0x9dc14a47d181ce 0x209e1eb8744852b 0x20d62c4817b0bc1 0x340a3800710e5) (w 0x7a41ed87e2908b 0xcc43f348738276 0x1f9e090854309d2 0xa1414481a103da))) (q (q (w 0xa0243fc28903d2 0x9dc1424295852a 0x13d619884f4912f 0x1b3a451c1af0951) (w 0x44c29446cf817e 0x68431748ab89de 0xf1a317c289050a 0x5bc1e548af83ce)) (q (w 0xf1a459c1571163 0x9b445743c78a46 0x148c142828904d6 0x21f420348af8e12) (w 0x10de21b88b290fb 0x1c4240cc48f1031 0xa84404471181d6 0x1e3e247878e9013)))) (q (q (q (w 0xc4a445c4911115 0xa943ba4313872a 0x26604c82528eeb 0x8a2129c2970c39) (w 0x1164342422988c2 0x6ae0f281aa852f 0x10ba30ec4890f89 0x120c303442f8906)) (q (w 0x167e09d859e8c0f 0x5a234c4b508d1 0x50c09b4017872a 0x5de0a18176826f) (w 0x8b225ac45d0f29 0x123421c422d9092 0xa643ba46858762 0x94e15082528eeb))) (q (q (w 0x10ba0d5c2730355 0x1184303442f88c2 0x18e42480628c0f 0x4b20bbc1e502ed) (w 0x67c355412d8962 0x139422c84ee8f2b 0x1df63be885c8f8b 0x19e20ccc1990325)) (q (w 0x1ca245dc1ad0dd6 0x1a3c29047298c36 0xdde39883769183 0x18842be48c38752) (w 0x99e133886a8c43 0x145a435c0e10a55 0x1a3c28e48cb870e 0xdde33a837691a7))))) (q (q (q (q (w 0x174a33ac11909a9 0xe162e885cf070a 0x235627881130a55 0x2172451c5eb1145) (w 0xea246bc26d04d6 0x9d414048d98dba 0x1b94088867491b7 0xe941b4876e8ceb)) (q (w 0x141405c885e8dcb 0xea21b0c5bd06c2 0xdde19781ed06ee 0xa8415c80070cb5) (w 0x22640a5831d1186 0x19d41bb889704ea 0x6b4142836106ee 0x228c20b861b10fe))) (q (q (w 0x15fc13a88c08543 0x174c394889f088a 0xd8630d85d10b9e 0x186c13586b90a0d) (w 0xdde14282890342 0x196e18e880f074d 0x111432d88d30af5 0xddc12f84a511aa)) (q (w 0x21fc14481a106c2 0x1bc420b8415050a 0xf1432f46759146 0x177415484d10eea) (w 0xda433a85a90b6e 0x74060803901b2 0x186c13d81450432 0xd841bb82530de2)))) (q (q (q (w 0x21fc14282890342 0x228c20b84150542 0x12fc32d8898803b 0x86612f83310a8a) (w 0xd8410c801d1155 0x1bc414282890342 0x186c45184a5082e 0x20bc413401d90fe)) (q (w 0x230a00ec01d050a 0x86636083a909ae 0xa8600e86e305f1 0x59c11784370959) (w 0x1df413a83ae85f3 0x1b8c0d082a105f2 0x72150c01d050a 0xa8614482a10dd6))) (q (q (w 0x34008812f0fd1 0xbe62ec8147000e 0x6841e2865f0a0d 0x1cc403184110cba) (w 0x20240a5831d074e 0x22ec2a985a70baa 0x1bac30d82a1082a 0x7600e887f050a)) (q (w 0xa862be835f0afd 0x6ee0ae866b0375 0xd862a1873309cd 0x18b21bbc61501ed) (w 0x7740dd43af84ee 0x7600e80f70823 0x13ba21bc1110a41 0x9dc44f44bf8232)))))) (q (q (q (q (q (w 0x10b6222842c89a3 0x135e28581110a4d 0x3c14780730615 0x161a039c009051a) (w 0xccc39c42a18542 0x15fc24485cc8afb 0x196e0f382808c5b 0x21c411781bd04a9)) (q (w 0x146407483148ceb 0x19c3cd4315822e 0x1ca605280d08d83 0x18aa399c48b0aed) (w 0x48c2c6462b8246 0xc5609183148f37 0x1cca407c1230a65 0x1a7412347338246))) (q (q (w 0x1b0e24786c2904f 0x4d409c8133107d 0x53c0e2485f891a 0x28438b48a383b2) (w 0x1c5e04f833c8143 0xcea3fbc3350fed 0x27442648ab813e 0x1b0619086c0909b)) (q (w 0x164a45dc2090461 0x46c28048c18246 0xa34147830291a7 0xeec1de842091ab) (w 0x237e0f186aa91bb 0x1dc2470c05b0c09 0x59c37948e387ae 0x1bce44d83d70796)))) (q (q (q (w 0x1eba113c1f1044d 0x226e14982910026 0x1352420c8410849 0x1412472c11f022a) (w 0x16c23c4c7891142 0x48c2ca45b18f36 0x13f2450c5cd0f37 0x13ca473c5190222)) (q (w 0x46c2c548e98236 0x1634209859491d7 0x77c0ae884091db 0x23c6198889e91df) (w 0xa22195c32b0751 0x45447448f38d76 0x163408f84e291d3 0x4fc1dd85fe91eb))) (q (q (w 0x22dc2c848f78772 0x77c112462b8c56 0x1c4e2458712916f 0x194c2f384b70b35) (w 0x194e47488e6896f 0x239e29581150b35 0x1502474c2050951 0x1d9a47cc20102fa)) (q (w 0x23e412b476787ea 0x237424d48f984b2 0x3a4098874c8937 0x3a409848dd81d6) (w 0x1e2e436878b0092 0x21b62bb81230afd 0x130247dc0e90269 0x54c33d4315862a))))) (q (q (q (q (w 0x3a409882548cf7 0x18261fa87670c12 0x14da3b3c0eb11f5 0x32075c0eb01d2) (w 0x62409847118e22 0xa9415383908313 0xe4608a8522854b 0x15a247dc1230ba1)) (q (w 0x121c28448fd8246 0x237e0f488de91ff 0x24061d4832f11c9 0x177a356c6ad0b71) (w 0x1782481c5b90826 0x1792482c5bb0826 0x12cc2f249078962 0xd2c1d549098b2e))) (q (q (w 0x3d41b884d68697 0x179425985970696 0xd2e19883b281eb 0x149c485c61b112e) (w 0x1794259859701ea 0x2426485890881eb 0xcbc485c11309d9 0x3d607a89090a4e)) (q (w 0x163a484c49f06ad 0x157a486c5c90966 0x143a487c5750966 0x3da488c4fd0966) (w 0xa34471491383ba 0xee40fa49158aaa 0x12cc2c549178526 0x127c37a49198b5a)))) (q (q (q (w 0x7d433786b29237 0x21d223dc47b1232 0xc7446a82b102ce 0x1f8c48a85550796) (w 0x12ac246843308f6 0x21642368449077e 0xf2c0bd83f08867 0x18142bb447b8682)) (q (w 0x7a41a087d30b2a 0x1dc42ec81d90b3e 0x10cc22484ad072a 0x11b41b687e3039a) (w 0x59c23d434190b2 0x17842c4854503b2 0x128424e83410966 0x10241b687e30892))) (q (q (w 0x11b41df81f50842 0x1bd4487434190b2 0x59c1e7855b0556 0x12cc486850f0a8a) (w 0x11ee3f1849f04fa 0x13f4155891b0abd 0x7a41e7855b121a 0xd0423d825d02ce)) (q (w 0x11241df837106ba 0x216423687e30866 0x1dfc0fa86b30cde 0xd0642c846d077e) (w 0x237c21383a10959 0xa4c1478919080e 0x11b4219834107ee 0xd0642c83bf0892))))))) (q (q (q (q (q (q (w 0x1d5a219c1e3026d 0x3d607a85490682 0xd061918419018d 0x149a20cc18b10f9) (w 0x5243e6447b8d4e 0x7342ac8395060e 0x1cf430788e30796 0xd9c191828b0fe6)) (q (w 0x175c3ab86b307ee 0x116c2b884a70b52 0xd94239445b87ae 0x116e22d81ae893f) (w 0x165a259c0630751 0x48c22d85cf10fe 0x216222dc45b0b9e 0x2c061436586ca))) (q (q (w 0xf6c0b940c38006 0x69436d417382ae 0x103440545558a5a 0xe240f383b28ae3) (w 0x33606680a9010a 0xa522cfc1ed0b2d 0x10c2cf80850066 0x142c2cb85d7009e)) (q (w 0x22bc079429589da 0x13b42cb8097052a 0xe6445a42958a4e 0x20cc08383450a4e) (w 0x1fc1d980a904ea 0x149c02a828903ce 0xecc0f387a48b3f 0x334081827704ea)))) (q (q (q (w 0x1eea066c5270b3e 0x1ec0f383b30152 0xa5406683890512 0x45c28584ed0a4e) (w 0x48c2cb811d0242 0xcc0a6808e819b 0x2ac05483b303ce 0x5361c485a90bae)) (q (w 0x34408180330d31 0xeca0a6c389029a 0x2a407d81e78cb6 0x1fc46d83b2852b) (w 0x53414a80d10066 0x45c27685270712 0x33409185970242 0x344019834a829b))) (q (q (w 0x3e405481e6852b 0x13b42938389052a 0x48c2cb8121022e 0x142a066c14d019a) (w 0x432066c0cd023a 0x18c1d340f98102 0x182c0f6832f029b 0x3342e785a90bae)) (q (w 0x79c08c84ec83cf 0x242a0f3c4d70a16 0xba4293842503da 0xea41d386dd0f06) (w 0x173c12985a90bae 0x149a14ac1e7019a 0xda41d287830226 0xa5419781f509da))))) (q (q (q (q (w 0x173c2d485d704a6 0x165a0f3c1e7019a 0x13b40f38295823e 0x165c08a847a8697) (w 0x175c1a585a903ce 0x23a1a5c0cd0b9e 0xece02b8105019e 0x165c1a5811b0a15)) (q (w 0x17428541e783ce 0x1b741d541298252 0x4a609485ce8697 0x4ca199c3331031) (w 0x13f2099c5f300de 0xaac1ad447b8232 0x135e24886fe86b7 0xcca1bcc33506f1))) (q (q (w 0x5741e843338886 0x181631b85908b3f 0x1062241c4830951 0xe5425587f5081e) (w 0xd743da80f48833 0x12dc1b88911121a 0xb2c1bc44b98972 0x12e43ab84b686f3)) (q (w 0xb7616e82d4896f 0x12e600680070f71 0x1ef41cd460b9076 0x2c0d3463783a6) (w 0x196e1eb877e834f 0x7d2337c1f70491 0x1dfc3904699877e 0x1642390c3d70dff)))) (q (q (q (w 0x12a23b8c1830236 0xb6c06347a5896e 0x121425447b987fe 0x1ef60e987de8f77) (w 0x1aa421d81530019 0x59420c80471116 0x62c1ca83b10eba 0x159e25585668833)) (q (w 0x1472354c289096d 0x12ac3f247cd822a 0x86c109843c8fbf 0x19d414142138956) (w 0x9ac43c84ab10f6 0x1b7c2834675828a 0x1c2407683c7070e 0x1e1423a40ed872a))) (q (q (w 0xc8421243878466 0x1a4016808c878f 0x186411e88b880d3 0x1b7e0ef83f500d2) (w 0x186435580330e51 0x1f7436f87bd1056 0x8f42e085a107ea 0xf9a1fac1df00d2)) (q (w 0x1a0c2c783f50956 0xcb6341858f065a 0x714176818b0d15 0x14ec019816b011e) (w 0x163c08a851f04e2 0x109419681a90512 0xc3a0d4c1df084e 0x1584462432d8512)))))) (q (q (q (q (q (w 0xcb40d4832f0b7a 0xa242c741a983be 0x6a428181df0236 0xcb6378830e8353) (w 0xfd6378811b0b1d 0x1a0e37881150b1d 0xcc022838b0a75 0x116027808f0116)) (q (w 0xbb401a87830695 0x1121c5c08b011a 0x12ac11e80770932 0x170402e838b072a) (w 0xbb436e40458b42 0xb400f808f01ae 0xcbc212838b008a 0x1a0c28f83e700ba))) (q (q (w 0x17042d083f50a06 0x1bc42c7832d0352 0x4341ce80d2808b 0x6a6016807b003e) (w 0xe2e02b86dd1065 0x9c401681a9010e 0x1fc1c541a98152 0x2a40d4823d0206)) (q (w 0x17042d0811b0a06 0x5e413886f10b1e 0xf9c197832d008a 0x163c42886f10b1e) (w 0x1a0c28f40458de2 0xe3c41e4045808a 0x1c2421f800080ff 0x13942e081130a3e)))) (q (q (q (w 0x1e0c3724179808a 0x47c2c741a984a6 0x11602284e502f2 0x6187801d0001) (w 0xc601880c101a1 0x1f720bcc3db084d 0x73e0be826d039e 0x1a5211ec0230565)) (q (w 0x94e24782010876 0xc3e0a988b10ddd 0x17ca195c36f0655 0xbec213432d82be) (w 0x70c3ee42fb878a 0xf3415b823c87cf 0xf6c0a981790392 0x72436b823c82f3))) (q (q (w 0xade3ed88290cb2 0xf3613982710fb5 0xc1c18482b90f31 0x10fe36384b687eb) (w 0x91a24cc3b102c9 0x1f1c333424784be 0x147e0ae855a89cb 0xc7c03683f50489)) (q (w 0xe5418f83a7072a 0xdbc3cc83128a77 0xf04201455b848a 0x17ce0f287750322) (w 0x17cc35f83c10ee9 0x1cc4195855b0f3e 0x91436e82e9063e 0x14ec033839511a2))))) (q (q (q (q (w 0x149413485dc8783 0x20dc2ca85e10bbe 0x9a610284b7035e 0x17762cc81150a51) (w 0x1164371869d036d 0x1b8c0008371072a 0xdc425b83950f4a 0x1652000c20501ee)) (q (w 0x42da8415022a 0x7341e0819904d2 0x1b741748371097a 0x16c1ca88d1048a) (w 0xc1c29d80f700ce 0x7b42ad831f072a 0x6de0ec86ee8003 0x3da134c3630de9))) (q (q (w 0x116c37443c18dd2 0x12bc07a85e2882b 0x71c0b385f8897b 0xb14358453b8316) (w 0x172162c0d101aa 0xff4182455b872a 0x17ce17180628b6b 0x714341c1d30a81)) (q (w 0x16b234ac1f91146 0x1dc428246b18962 0xf5c1e741838306 0x1b5e22e845a8d7f) (w 0x6740c946df8952 0x12443eb40898112 0x1bd646085ca8ddf 0x13de0fc820709ed)))) (q (q (q (w 0x7e43fd887f113d 0x21fc1c247298e96 0x1ca4137825f040e 0x118c3e084f68e53) (w 0x1c3227bc74b0e52 0x14f20a7c675029e 0x18f4321809910fe 0x13dc39a82310956)) (q (w 0x9ac0ab870c8133 0x12ac31e814f0132 0x172a04cc4f7045e 0x214a04cc09910fe) (w 0x19c4386414f8956 0x18f6383878889ef 0x18f43b284d10a41 0x17428287890222))) (q (q (w 0x12a2268c87f0c2a 0x19e442c86550c6a 0x18542688661018a 0xe1204cc87f0132) (w 0x2164142825f04ea 0x1854268887f018a 0xe140fe855c870b 0x1854255887f018a)) (q (w 0x167204cc09909a2 0x12ec2aa40c591aa 0x28411c43858286 0xdc423a44bb8d9a) (w 0xc3e387ee89a3 0x11d2290c15d0fd2 0xa3c185455d8d66 0x7c430e463d851a)))))))))) (q (w 0x190e32f82848c3b 0x8bc321843f0699 0x12bc2a2443f88c6 0x190c394c85d0ceb) (w 0x52c1d3806303c6 0x10fc32a831d018a 0xc7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68917073685218819629588625),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,75264044999739703767351453),(12,62871522110316104501043340),(14,1117014766332076160),(24,824251650810216583),(27,7822338328240803946633),(29,75264044999740254462689437),(31,66498447197157976588845200),(34,86),(44,12215058455),(46,123160269013145),(48,4058639506978097152017),(49,549707946475141362668815786062),(52,7674638264415126954119),(57,999912929817378960),(63,8301958157414907936913),(68,4746598883509989897574609851596936),(73,990895282651816076),(76,123160269168823),(80,14161469587),(88,56826155056903920744022156),(89,7969948301930045579400),(91,10200997911),(97,10201784459),(99,9224435015574619799756),(102,16241279073),(110,563013179299782685),(113,127558450012336),(114,851243555451494426),(117,7600900817820719300686),(118,4564094340416717814422663802626127),(119,12483526811),(120,8412728724089973891266),(122,136904298209394),(123,1425454),(124,66498631664601462463430801),(127,121508719665298),(147,119309226336310),(148,8929233060599178346561),(150,9224466480290213625915),(151,873790146729820294),(152,873792345753075846),(153,512565815771121345115649622159),(154,124804368777350),(155,9187433426190589100205),(156,873797843311214726),(163,107214464712872),(165,15101264079),(166,8302034751597546324144),(167,1099011914909606109),(168,96218610016391),(172,995414277857943688),(177,819750800968704134),(178,8670987650768647307402),(180,972878136168620182),(185,824255500174696593),(187,1121512868468334737),(188,1017926777295986857),(191,68915929865478613935382674),(193,15033958552),(195,1026919682966642856),(196,7158178969948368552070),(199,1049464069583937707),(200,837765199746654346),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(204,1053939631262097546),(211,66498447057536491931721872),(212,8412728729586524987545),(213,1058448728380383377),(215,16644980855),(218,936843840786145422),(219,11745444009),(221,12282364079),(224,14564352146),(231,9224245841297908555949),(234,9002857884217955819673),(240,7121262966551994310710),(243,16242163826),(249,129206375022737),(250,1026944424327389378),(258,1917051),(262,837769598330101906),(263,56826413423925238221193362),(264,1089973376486105234),(265,1094497319091937461),(268,74962034905765480811323544),(271,74960116241692341310070841),(273,15839338641),(274,13490323601),(275,6604479378817808539670),(276,47832514355238),(278,1121523863584637100),(283,16711753881),(284,1126033512673460370),(286,113263121064079),(289,9187537022178440257730),(290,123709555335313),(291,851247403742085146),(297,1094498969231777973),(302,9224466536920633409704),(305,136904970084438),(306,113263389532303),(307,563016481592795165),(308,4464643538427195088921),(319,102265051160634),(325,16242262243),(330,133053792796689),(331,4722911482202070384665),(336,1117015865373171770),(338,15369765085),(345,113263121064070),(346,819754099772031030),(347,564569272166063398861355212972),(350,8744693553474032943246),(351,15839338672),(353,133606435135689),(354,68916926097755429460426900),(355,8597119583838369095820),(362,113263389532298),(363,128656552321162),(364,128656686538890),(366,121509860958346),(369,1026942225639678146),(377,133606502392010),(380,1026933976819138728),(381,1004416529713201319),(383,10470228065),(390,133606435135701),(391,124256559382697),(392,68917073730263064254103705),(393,123709823770769),(394,8265006138965208817798),(395,123708951314630),(396,1026937277300465858),(397,8412670175645416308881),(402,8412728724089973784721),(403,8154433744421065433224),(405,1013431975439179921),(406,113811198918791),(408,12953493661),(409,1094477526070108243),(411,563017030140837962),(412,16242082003),(413,14228807826),(414,16242073746),(415,1117015867454546120),(416,75566534745091940000866510),(417,1126033512673747122),(420,8117544790661948219532),(421,68917073743773313179074713),(422,810746350761476216),(423,1089999766509469807),(426,8633913992245169733770),(429,896281202871910422),(432,15033663632),(434,136901480063142),(441,972894628037730440),(443,1581102),(444,914297802283778135),(445,75264303267662586780950722),(450,1121529912979112109),(451,9187523497083960484006),(452,106114483200145),(453,4624946521289839957597139598680200),(456,15369207873),(461,96218878656654),(471,106114617548957),(473,4462667441652123926058495919726737),(474,702641815480746012),(475,96218677125262),(480,783696712094892111),(483,129756265054353),(486,68915745429563624255717533),(490,562985691509047322),(499,619028659481759488578413715599),(500,128108339847346),(503,12282151047),(504,8375371309099063795754),(505,136347495702621),(506,68916963067817418620002446),(507,75264303285685782591512770),(508,1058473471016042667),(512,71335294344913888814252206),(519,8228094636420488208523),(520,12953510063),(522,8928800659505586757679),(524,73450914538247790918066351),(534,37783433413511580656353330),(535,522480784532529207),(537,9187433426190589239469),(539,123155772080153),(541,1094498969231794357),(550,1022423230366228648),(551,136355885498580),(552,136355885498548),(553,134706416484532),(554,136355885252788),(557,16241320050),(564,4464643554371925901368),(567,616564265231199967617458257975),(568,136905507012789),(573,105563317338129),(576,576523981403381807),(577,70376663965806),(585,13892919441),(588,8966176088344646467722),(589,136904902942928),(591,1121515066753458342),(601,8302034753796569579696),(602,67103057766454933328691287),(603,1572993),(604,68915929865478614002499726),(605,9224466535821591634098),(606,1089994813539852402),(607,136349106503705),(608,8264983604474263158880),(609,1053922586415644778),(610,8228094636420488282251),(611,136905574064281),(612,70729023428980979902259366),(613,1017926777765748870),(614,1818747),(615,1094477526070509718),(616,136904768757913),(619,1058448728716075162),(620,136903157743785),(626,1017914132845117575),(634,7121217923957308719128),(635,1121496924610199720),(643,1053941280395296874),(648,1126034063570518228),(649,63228093325386),(655,133603213631663),(656,8338856165106819391661),(662,16712040656),(663,819735405792378934),(664,837749804301860922),(665,864771402066083904),(666,15705178313),(667,927821796849270862),(668,113811266068615),(669,1058448728514699406),(670,1008886590141939808),(671,63228093325338),(672,1026919683100868776),(673,10470162529),(674,98967590600828),(676,136905506955477),(678,70126110248358183530201282),(679,4353949547791886106646),(680,11677851755),(681,128656685785135),(682,16711811245),(683,136904768463029),(685,122609439457433),(686,9187523509180333392066),(688,12953444497),(691,1094503917034250410),(693,1126033512673779925),(696,136904969683117),(702,116006597615641),(719,124258102993071),(722,1876174),(728,123159128309838),(730,71637525718743957326094478),(735,8670811983992216232071),(738,16711655597),(748,124806650757288),(750,136352328024184),(756,16711876809),(757,1982587),(758,127558516859049),(759,123157785346075),(760,133606435258566),(761,1026942225639555248),(762,4722911482203211235383),(763,105565331259446),(764,1058448728514674830),(765,100617059246215),(766,96768768532615),(767,1044959370579132584),(768,136351656632407),(769,16644489335),(770,1008928924962914351),(771,517967839056322615),(772,619043469044415206317259726982),(773,71032804491454371071328398),(774,109962371203209),(775,127558516924591),(776,9187496467780554113070),(777,851266649557827642),(778,1581231),(779,1004408832326475930),(780,80273610948694),(781,1581225),(782,806203161198420015),(783,1523835),(784,1116994972370542650),(785,80273610948732),(786,128658431254704),(787,16644014199),(788,16712097973),(789,15033958556),(790,1053965470590263392),(791,134703127937180),(792,1121529912374952103),(793,47832715681806),(794,136354475204704),(795,127555094290574),(796,136351925067834),(797,1013429225385042039),(798,122059683815566),(799,1126033512875180210),(800,137455262802098),(801,106115154485414),(802,1058448728581857446),(803,1062978718233223343),(804,1117025761380720704),(805,133053792837696),(806,12953551023),(807,133606502391978),(808,16779059407),(809,12886179992),(810,16644833409),(811,810742502202146832),(812,13288988841),(813,2040003),(814,68917073707744516361486534),(815,103916131229862),(816,15704998011),(817,1126033512673812693),(818,1126029114627186893),(819,100617059385486),(820,927847088032440384),(821,1597606),(822,9224489063168194805970),(823,4501523500381562552346),(824,2040037),(825,102816619372691),(826,810742502202024057),(827,15168250022),(828,1053965469784858720),(829,136902486646953),(830,1126029113016426669),(831,999913480378261639),(832,48384350666807),(833,8412526043962652614824),(834,134156727967954),(835,517946946456313882),(836,136903090577553),(837,130307833036972),(838,68917073743777711762456721),(839,4722929496602458939421),(840,37783433413511580656222258),(841,136901748514995),(842,68915671624574580175487142),(843,7121294492848293650486),(844,1103505617992687810),(845,8338820100567148716054),(846,9150639005139001606187),(847,137455598461123),(848,1126029114626760843),(849,1126029114626662539),(850,1116999922856960055),(851,68917073752772812697968785),(852,1441921),(853,1026919682631098536),(854,1117025762320228430),(855,123709823844559),(856,13087285345),(857,9187505493132019597506),(858,8412692695292619317442),(859,96218408689806),(860,15772401851),(861,136903694622889),(862,16242262139),(863,16711729318),(864,1058467972115472523),(865,1094477526070542490),(866,128657893843040),(867,1581229),(868,119310837670022),(869,70376663900239),(870,1094498968359362743),(871,100617461899411),(872,576527829895405623),(873,576527830633832558),(874,549502382632525850),(875,16241320023),(876,129757942915241),(877,16711811248),(878,8412728726838417309849),(879,1089941486756020311),(880,1126034609567867050),(881,16309272763),(882,8412728729588270121113),(883,67103057766500568564818064),(884,576527830432210991),(885,16309379294),(886,1053955574717079606),(887,1058470169796780202),(888,1581201),(889,1121524965243797678),(890,15369765056),(891,8375371313497647243346),(892,873798942822842502),(893,819750801304248454),(894,70377133752430),(895,127558517113032),(896,100615717044371),(897,1094503917638238408),(898,15168102569),(899,12953395345),(900,12953542813),(901,576529479699906619),(902,1026921332435419304),(903,1126003273486385299),(904,68916999808162835058630795),(905,6174687291),(906,15906513089),(907,16242073755),(908,1126029114626883659),(909,16711876777),(910,9224493566766748197045),(911,74962366960670154341843112),(912,136904365949128),(913,124258706907271),(914,133606435012781),(915,136905506881749),(916,1116991675178483841),(917,71032620078056829302931594),(918,73752592536779443454320793),(919,8966180598542350532802),(920,123709958037712),(921,105565599522913),(923,8634076139976448901318),(924,66526292623385),(925,576527830633791575),(926,128658431410379),(927,8117337594290481823883),(928,990895282651758619),(929,63227824889878),(930,136905439903924),(931,752161614132011022),(932,128653330301025),(933,12953542829),(934,7158129430352400441490),(935,70376865292398),(936,873796744135131270),(937,15033630809),(938,129208186962093),(939,2040024),(940,136905506881717),(941,8389279773),(942,133606435012778),(943,66498742345067553988214924),(944,136355885252797),(945,9664684048),(946,12953550993),(947,1022419930287661190),(948,9150679564477307453650),(949,75566792792319196128297106),(950,133049497862254),(951,8412728729588270268610),(953,9187505488733100589209),(954,1058473470882119885),(955,75566792796825545340256426),(956,75566534713553545852207242),(957,136903694917813),(958,1116991675178483831),(959,1900739),(960,972870438513459345),(961,8412728729037172129949),(963,12282175623),(964,15033630864),(965,619043469044415206317796597894),(966,15705252041),(967,1121529911972421813),(968,6494033123002691993736),(969,129206576324753),(970,1067478468093370536),(971,3959603214),(972,1026942225639629000),(973,128655746220129),(974,15839273129),(976,136354476007629),(977,900812295659192457),(978,105561304514670),(979,13960224941),(980,1094477525197996179),(981,124258706972807),(982,127557241856135),(983,75566829861463123251609746),(984,75566792792319196463841419),(985,1126002723327918234),(986,63227824889881),(987,12282355862),(988,9224435015574619824334),(989,576525631207882811),(991,1017922379652120710),(992,1876088),(993,63174011891699337045311656),(994,136349106495504),(995,15167774855),(996,16711958694),(997,8965959893569615552647),(998,113260167282753),(999,1126029114627170474),(1000,12483264539),(1001,113259361722383),(1002,15033958544),(1003,1126029114626908330),(1004,837768498281513018),(1005,8412526042313250930856),(1007,1004405533187612826),(1008,864790096045736000),(1011,869289297357963361),(1012,124258639724678),(1013,133606434980006),(1014,133606435258534),(1015,6862977020473640075402),(1016,9224214306203972616334),(1017,8560316194625559216304),(1018,8670987641421523443850),(1019,4612235520810355974170),(1020,1089950282781990928),(1022,12953542837),(1023,9224430507025579335855),(1024,1103507265045233832),(1025,1126029114626924717),(1026,74054934573054055740252334),(1027,128650310238287),(1028,15705317577),(1029,16712040624),(1030,932340241158774926),(1031,864771402066083937),(1032,136904365695145),(1033,954879133305340103),(1034,927853687049093319),(1035,60150922525369571753476231),(1037,1067482319941173442),(1038,1013423729169260689),(1039,12953444521),(1040,96768768655499),(1041,1089973376687440038),(1042,1121530463943221474),(1043,5030616993865470451630607920750618),(1044,8375632554165831827623),(1045,619028659481759488027248484486),(1046,1116992771736944750),(1047,16711655605),(1048,900812294585450633),(1049,972877035851686024),(1050,1053944575707963435),(1051,576527830432440367),(1052,576527280475299919),(1055,9224489063168194543794),(1056,8634013077484957196454),(1057,114912791191690),(1058,1026919682631073959),(1059,137454725931214),(1060,1876144),(1061,12282093703),(1062,1126033512673271955),(1063,67103057766469778748882970),(1066,75566571647587284057178284),(1067,8966180598540001484974),(1068,2040052),(1069,549502382296875034),(1071,74962366992179406532853894),(1072,66528306159702),(1073,9187505488183881728194),(1074,9224430507026049220785),(1075,1058442681200779430),(1076,8412584595155787833512),(1077,85770228949019),(1078,123158188736570),(1079,133603213631657),(1080,8412557571359201657000),(1081,15705055401),(1083,8412526040113757872262),(1084,106115422871725),(1088,65289373713508319225839750),(1089,133603213631623),(1090,8412557571358731853959),(1091,544998782669103126),(1092,815237854485725320),(1094,12282380463),(1095,106114617524393),(1096,8302034751046783672473),(1097,9224218816400804126867),(1098,13087719598),(1099,12953428125),(1100,927840490828922958),(1101,1126033510593151158),(1102,495422350444249105),(1103,1008905284121591904),(1104,128657894408298),(1106,66528171712537),(1107,127557241798801),(1108,8966176069101918019757),(1109,14228807835),(1110,50582501416986),(1113,124257096310953),(1115,13490315409),(1116,9224218816401206624403),(1117,133602944925843),(1118,999913480378695695),(1119,124258639724687),(1121,9150598492535846928536),(1123,1121529913650045097),(1124,8671019169918859362480),(1125,837755300987248698),(1126,9187505493132355272898),(1127,16711950489),(1128,68917073752787108832157841),(1129,113259898847297),(1130,122059751022787),(1131,9150454359204419666040),(1132,68917073752780512433815705),(1134,58639802126322834567553158),(1136,644073574545883183),(1138,10470162497),(1139,12886179964),(1140,128651451351150),(1141,13087801369),(1142,1053955575388168256),(1143,8634013077485426958481),(1144,8265010634319237193824),(1145,136903694753961),(1146,113262583742542),(1147,15369420974),(1148,619043470298793803329509327002),(1149,136354475212865),(1150,123157516656694),(1151,128653062004760),(1152,1013431976445837377),(1153,1117021364273741935),(1154,128656685891695),(1155,133049564938337),(1156,581012736281559062),(1161,12953460782),(1162,136904366039246),(1163,124809670983889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190c14481e30699 0x18c00e8463045e 0xc1c1fd873c80c7 0x942e28876818b) (w 0x17141a642318462 0x19c423182830462 0x8c40f188448463 0x20bc14242318ce2)) (q (w 0x312118c231069b 0xf1421081b900b6 0x3dc0e681ed0dce 0xc742508149095a) (w 0x316118801d0caa 0xc0c16f83fb0e6d 0x3140718425078a 0x8c400e8655063a))) (q (q (w 0x1792031c4ad00c6 0x195400e40c5897a 0x18e30d806281c7 0x740dcc4af0b71) (w 0x20bc0f188988463 0x8c430d82850512 0x18e20880630b76 0xcc4118c1130a39)) (q (w 0x7b40f484e31132 0x2641ca828903c6 0x1a4c117406380c6 0x9ac33a88d685bf) (w 0x186c1fdc74b050a 0x8601087ca8823 0x1b3221fc5d90c7d 0x12f609881350522)))) (q (q (q (w 0x1aaa2f2c3bd0f29 0x44c26f443f887e 0x1dd231fc8e50a32 0x12443ff46758546) (w 0x1aae0c286ee8d27 0x5ca094c12903cd 0x196c1c2417383d6 0x1a4622b8690870b)) (q (w 0x1e2a304c48f0c11 0x123c47c46e7891e 0x17ce42485f28ddf 0x12e239ac45d0905) (w 0x7640bc44b9828e 0x1cde20986fc82f3 0x11c21183c30805 0x6040e2840d0736))) (q (q (w 0x11e4348404783a6 0xd0618e83408737 0x38a23cc45d0e6d 0x1f1425440998132) (w 0x1a4602f810e81c7 0x1cde27884af09dd 0x18c17887d306ed 0x19407b47718ac2)) (q (w 0x1622032c0630ee2 0x14a22c3c587095e 0x386070886b095e 0xa2432181cd0e8d) (w 0x1ff407685448ee3 0x9ec3a3864281db 0xa1414481cd01da 0x186c0328099003a))))) (q (q (q (q (w 0x18c3638377082e 0x743b88728803b 0xddc20b861b00ca 0x12a200ec0630d8e) (w 0xddc20b877d0e52 0x74198848b00c6 0x32031c6c70c36 0x196255872b108e)) (q (w 0x7419880630fb1 0x7438486c70c36 0x18e0ba8718803b 0x15fa04cc4f70039) (w 0x262076c5d308fe 0x186c14481a1105e 0x210a00ec01d050a 0x10dc282404b8096))) (q (q (w 0xf6c2f6409985fe 0xec4255880300ca 0x1094421840484f7 0x10340c0804703a6) (w 0x10940c78420808f 0x63e3e7840b0f72 0x12ac0b286a1041d 0x1016073857a841f)) (q (w 0xffa0c0c1810931 0xb8625582ed05c2 0x1e2221bc04301e5 0x23ec2cc447f80ba) (w 0x12661a384548917 0x11fe1c483af08fd 0x108227bc8d30b19 0x1322321c42502de)))) (q (q (q (w 0x1a0a264c13b1052 0x4cc0e5468383b2 0x72e19883608267 0x2fc3a8818d0265) (w 0x4ce3db888d02ba 0xffe1ff85e5080d 0x179636785fb0df1 0x165a363c2f710c9)) (q (w 0x1532384c577090a 0x1f522a6c34505c6 0x76426c4719903e 0x1cae224882489b3) (w 0x914468832b0f31 0x1b4a195c395103a 0x153423a46d38d7a 0xdc4122474787ae))) (q (q (w 0x1dc647286530ea3 0x37e06f80e70a2d 0x162a2c2c6d50b09 0x109a28dc51b022a) (w 0xf6c2f681d9056e 0x4ec09e855301ee 0xd2e197834a856f 0x141a11ec23d079d)) (q (w 0x17b644c80650826 0x1b56329834b0c7d 0x9543878435041d 0x95624387a4841f) (w 0x1b6a243c6d70089 0xb9436d46d79226 0xa8c1bd470f9016 0x1136439844c86f7)))))) (q (q (q (q (q (w 0x11ea3bac8ed0951 0x164c2c584df0352 0x138427481a88efb 0x1df408d811f09a6) (w 0x1e1619a87128efb 0xc3618682c30551 0x1ada3c5c3d70f59 0xe5430280f702b6)) (q (w 0xc220adc06b003a 0x14cc0ad806b0642 0x7429982b1003a 0x181600e818282b7) (w 0x1e562ca84b7106d 0x2223ccc1fd0d05 0x743ea40898332 0x178c3da850c8333))) (q (q (w 0x46c28645e38b8e 0x34c1a280f88f3f 0x684043831b0156 0xdd23c8c79100aa) (w 0x1e0401580ab055e 0x1e4400381550062 0xb431586f51112 0x74004819900d6)) (q (w 0xae30280c10f16 0x143a018c2070975 0xec4018415588fa 0x187c2f58477040a) (w 0xabe25885e08333 0xe6a1bac3910b25 0xea4315439183e2 0x2fc45d439b803a)))) (q (q (q (w 0x3ba25dc01d0ca6 0x33c1c880a30ce6 0xce42ee808f066a 0x1b741b4837105d6) (w 0x2fc18f80450736 0x18ac00988e70002 0x7431f865306ea 0x4c46884bb03ce)) (q (w 0x18fc31583750ca6 0x4541da40a3803a 0x2320adc15b01df 0x24035802d0002) (w 0x14446c406b863e 0x3c03380010116 0xc7c051806b02b6 0xdd431f86530c56))) (q (q (w 0x3bc2994051803a 0x147420b87a480d7 0xc441d240a388fa 0xcd448440ef874e) (w 0x21142ec87c882b7 0x5d60ba824885d7 0xc4613a82770021 0x1f6218fc1fd0471)) (q (w 0x3142e74339875e 0x17ac20a40c5920e 0x16dc1ca81e68723 0xe4606285590722) (w 0x173c378812109d9 0x5340a5439b8722 0xed625983a6829b 0x234412280010be5))))) (q (q (q (q (w 0x4a42cb4245872a 0x17e2094c3910736 0x1dda1c8c025003e 0xe54077439b8922) (w 0x116c062876c882b 0x6dc1ed83f8818b 0x3342e7417982f2 0x1e0c1a543f9872a)) (q (w 0x142c27681f3044a 0x45408d811f0a4e 0x3342e782890b2e 0x16a42eb83f9069e) (w 0x77414a40c5818a 0x31409481df09da 0x3360ec8178818b 0x4a60e483c50611))) (q (q (w 0x109a062c0c503cd 0x57c2df41298252 0xc74132840283cf 0x108c21283c30646) (w 0x164c34a888c844b 0x9960c5815d003a 0x163c05c87430189 0x2e43cb4295803a)) (q (w 0x1f8400587ef00b6 0x166424f871b0422 0x57414a835d06c6 0x9942c7888d0aee) (w 0x7ec4114295803a 0x152c132888d02ba 0xeb421641fb803a 0xd943f485990b36)))) (q (q (q (w 0x162c0fd82110266 0x31444681f102ba 0x13f42fd864b0e12 0x742a58265052a) (w 0x1f840d2864e83e3 0x7f40dd816f030e 0x57400e85930fda 0x742a581f1111a)) (q (w 0x740dd854a830f 0x69600e854b037e 0x61c14582210c21 0xe543ea41bf803a) (w 0x77c20f8775060e 0xd5402681bf0c92 0x57425b81a50392 0x61c145860f0d7a))) (q (q (w 0x17f20d2c01d0a96 0x21c4119882b1166 0x5f4127824b049a 0x5742c9858b034a) (w 0x742a581870516 0x69600e854b111a 0x1394333806f0fd1 0x5740d281870516)) (q (w 0x11ea037c01d0a96 0x1f840378139017e 0x162c0ef81d309be 0x1394187815d038a) (w 0x152c0d281870516 0x742a587b7003a 0x22343cc81ba80df 0x1bc2a58593030f))))))) (q (q (q (q (q (q (w 0x1cec2cc41a5803a 0x1434257850e837f 0x7ee36980c483e3 0x8460ee86250505) (w 0x312119c6eb0189 0x48c282424f8fd6 0xa5634380c484cb 0xc3e383838909e9)) (q (w 0x1a4a096c12d0189 0x1bca1a7c293051e 0x3d607a84290516 0x173425b801d035a) (w 0x12bc41a4365855e 0xd960d683650d3a 0x186c3a587fd0a0d 0x20d21b2c4b706ca))) (q (q (w 0xd940bd857f0962 0x16b425785aa87f3 0x51409f87288807 0x6e60dc85ba885b) (w 0x12da22dc61b096d 0x116c07a83fb87f6 0x116e25b81ad003a 0x7422d80f50b0d)) (q (w 0xd940bd81ad096e 0x227c258854482f7 0x1d2c30d87fd06cb 0x5ee0bd83f9096e) (w 0x3121fcc48f0189 0x12c4273445b8dc6 0x12bc2ba448f89e2 0x12c42ba449f8ae6)))) (q (q (q (w 0xabc2e644b38ad2 0x12dc00e84b2855f 0x200225dc0bd0967 0x10241f844e5877e) (w 0x139e14184b687e3 0x127e25b801d093d 0x12c62bf84b10b11 0xf5c37984710515)) (q (w 0xfc421144ed803a 0xf5c37984ed089a 0x12dc00e84a1093a 0x5ec0d682af0caa) (w 0xe5418e814c855f 0x7407a82ae829b 0x177a07ac4b7035a 0x12da1f8c5e1095e))) (q (q (w 0x312208c0f50822 0x128403044238882 0x7b439b817b039a 0x18607a84b70d52) (w 0x52c1d388e107e9 0x1840dc8395063a 0x10b41f884110b0e 0x1aa40e681e301ea)) (q (w 0x1672030c4b7055e 0x3d6146828f062e 0x6b425b801d1129 0xf5c47b824282f7) (w 0x1840d684b7003a 0x78c2b8417b82f6 0x6e41a680648373 0x12dc30d8061072a))))) (q (q (q (q (w 0x19421d82828373 0x17fc063840d0836 0x6b425b801d0762 0x1cda121c4ab00c2) (w 0x7c425b81190de2 0x1cbc062417b82f6 0xabe1ae874283e3 0x1ff442b815b0189)) (q (w 0xe843d3842500ca 0x1e7403081ad06ba 0x56e24f80bd096e 0x161c3a587fd00c9) (w 0x90c1d680c50c0e 0x56c1d583230f72 0x105402286e50956 0x5ec25b879d093e))) (q (q (w 0xa520adc0610806 0xa2412f80e110ae 0x127c0d682850662 0x1843ce83fb0b0e) (w 0x12dc3ce8729096e 0x31407284e6852b 0xc743c1872f01c2 0xa540f18425057e)) (q (w 0x18424f840302b6 0x12dc3ce83fb0b0e 0xa560a1842c82b7 0xa5425b871511b1) (w 0xcc407080e4857f 0xfec3948587050a 0x90c062849f096e 0x52c20682bf0c36)))) (q (q (q (w 0xa540ad840b0dba 0x12dc0bd80610806 0x352072c1b901c3 0xe4002801b01fe) (w 0xea40ac80830582 0xa240728891074a 0x5ec0708371050a 0x1dec4314039896e)) (q (w 0x1d5c35a83ce8107 0x2272070c1490cb6 0x1ac42d140e58942 0x31421784b081ff) (w 0xaa41b284470e96 0x12cc1f083e30106 0xefc221803901fe 0x1d52041c4b7008a))) (q (q (w 0x11d20acc4b703c6 0x38407240838106 0x8b40e681ed091e 0x20c1a3846d02b2) (w 0xe425b80ff00c2 0xabc0624083877e 0x12ec3ab80450892 0xe41b28039008a)) (q (w 0x123433e828281c3 0x78c219845305b6 0x39615184b70282 0x39407083e30db1) (w 0x3fc03080830816 0x195442c8039096e 0x1643a140398072 0x12dc01c837680c3)))))) (q (q (q (q (q (w 0x312041c4a90073 0x27c1a840e18f52 0x29e05387b30dc2 0x11422c88cf0bb9) (w 0x166a072c62b0ca6 0xd2a07fc0390e16 0x10940f9881b0cc6 0xec445b81df0dfe)) (q (w 0x9144768669091a 0x18fc1ba80ff065e 0x3fe2c5862b0ca6 0x77c36d82670b31) (w 0x162c2cd82450cd2 0xe43854159865e 0xdd42cd815901ca 0x146431586530c7e))) (q (q (w 0x39407f4159818a 0x1d6417540e582b2 0xdc438d80ff8aaa 0x18ac197865306ea) (w 0x11642ee41598c7e 0x16320acc159008a 0x564254415b8f9a 0xe408a852b08fa)) (q (w 0x6e601c86fc82f7 0x1340c8880502c5 0x14440c7864303be 0x7cc2b382f30fd6) (w 0x12ac3c983b10816 0x63e14e82b30546 0x63c1a586630551 0x77c03488b70762)))) (q (q (q (w 0x105c20980f70a4a 0x12ac1ca815b02f6 0x18ac28d8115065e 0x5ee1ba863f0ca6) (w 0x40ef80a301ed 0x240436e82e9084a 0x454295817b11a2 0x56432983750a36)) (q (w 0x28e31f862b065e 0x40ef86690371 0xea436e82e9084a 0x239c197815911a2) (w 0x194c31f83750b16 0x19a2000c0a30c56 0x5ee1ca88ed0832 0x239c23e80010952))) (q (q (w 0x56405180e50aee 0x601c83750c56 0x16ba051c03911d1 0xe43744159900e) (w 0x31c20d81c6831f 0x4e4151818d0d46 0x9ec10b82030a22 0x97209cc3b10956)) (q (w 0x94c25586ab07b6 0x136407b41b98762 0x73613284fc838f 0xbfc3c4811d061d) (w 0x1b41cb422d8732 0x10d41f4424380ba 0x9ee1d0875684cb 0x15da14ac0390da1))))) (q (q (q (q (w 0x11e426140e581ca 0x4c14785ad07fe 0x12ac1498009001e 0x9b400042bf8072) (w 0x22a4107426d84e6 0xe54255818504da 0x9b61ca82f8841f 0x1942a284790a0d)) (q (w 0x1d7a16dc039072a 0x14420d0c1a30342 0x12ac13d8455122e 0xb0441880d48347) (w 0xb0609e88330152 0xbe608f811b09a5 0x1a7c0d1814503e9 0x162a0d1c4ab04f6))) (q (q (w 0x16ca17fc4e1023e 0x51409f814305b6 0x31417f81f5061f 0x68e02283950346) (w 0x18ca17fc395061d 0x13842bc856300be 0xe5417f81f50b3a 0x17e0d1801d008a)) (q (w 0x31434f86990a21 0x9ec255891700be 0xcf404f81a680bf 0x2bc01f821b06a2) (w 0xf5204fc2a30282 0x5e415b41a383ee 0x105c07b839503b2 0x23b40d1856e82f3)))) (q (q (q (w 0x5e416d83af008e 0x3dc20983950956 0xe7c04f80c5082e 0x39c02f82a70742) (w 0x99c2924179808a 0x2f434841a39206 0x99c28a84d5034f 0x374294426781ce)) (q (w 0x3140bc82670ae6 0x206ec04504f6 0x47c27541798c2a 0x11c187c8ed04cf) (w 0x104c1ca84ab112e 0x14221a3c41701ee 0x112c16083510afa 0xadc481871f015e))) (q (q (w 0x9ec1d0839f072a 0x104c02f82a7008a 0xec41a08702869b 0x5e41a3834d06cb) (w 0x12ac20b80f701ba 0x3761ca805f053e 0x2ac1608279007d 0xd920bcc2a309ee)) (q (w 0xe5402f829f0956 0xfc13a81788583 0xb0415b871f015e 0x9ec1d0839f072a) (w 0x225c02f82a3054e 0x37447a84e30462 0x2ac01f40af872a 0x314356842e807f)))))))) (q (q (q (q (q (q (q (w 0x9ec06e8565015e 0x69a057c395008a 0x15d42dd84f10fa2 0x2be1ca8045015e) (w 0x27c06f88cb0b09 0x11c06683650fb2 0x105c20980f70b06 0xe7c25585890af6)) (q (w 0xa7c30f80450742 0x1b5206ec39500be 0xe7c06685ed013e 0xa8c14d82a70742) (w 0x11c06e80af003a 0x3dc1ca84ab00be 0x27c2f640df882e 0xadc14581a30a42))) (q (q (w 0xe7c1ca80c501be 0x17c153827b0742 0x3dc20980dd015e 0x7418740df882e) (w 0x12ac06f83650826 0x2bc1ca805f053e 0x741ca88f501ba 0x220206fc0dd015e)) (q (w 0x1ce428785fb015a 0x334023833505b6 0x105c1b280f7018a 0x37c2f385bb120a) (w 0xe8425580dd015e 0x17c14f804504f6 0x47c0df405f872a 0x2b601c801d008a)))) (q (q (q (w 0x5a406987a30469 0x17c05680e2815f 0x20b401c827b0c3e 0xe413d861f00be) (w 0x1d8c13d882c80bf 0x1d6c26a40ad8072 0x31432b8335013e 0x7d41b280cd008e)) (q (w 0x104c07b84eb0652 0x13c427080ad082e 0xe5425584e309d2 0x2b602283a1073e) (w 0x1d3420e804b0c8d 0xe5425580a70f66 0x62c1a783a1073e 0x12c06685ec8097))) (q (q (w 0x169425581f5008e 0x17c025c34f072a 0x185408f8594814f 0x3dc20980ad014e) (w 0xd942f540a7882e 0x180c05384a90652 0xe4255839504f6 0x9ec30180a711d2)) (q (w 0x12c07b40a78072 0x9bc01f404b882e 0x44c3a585010a3a 0xc8c0fa88f50232) (w 0x2b4053859d0b66 0xfe02f839f072a 0xe5401f801d11e9 0x1ce41998296814f))))) (q (q (q (q (w 0x2e41208887018a 0x1c5c08340ad8072 0x9cc0fa80ab0e5a 0x114402f83a1073e) (w 0xf02069c27b0282 0x12ac3ad8525008e 0xafc0698039072a 0x6bc2f581410276)) (q (w 0x11e419a82ff04f6 0x34e01c80a7018a 0x37601f801d0c7d 0xd440b480bf0679) (w 0x27c05582db08a2 0xfc13d83a1073e 0x1dfa04fc0c5014e 0x7d448b85a70682))) (q (q (w 0xbfc25580dd013e 0x34c05380c508f2 0x47c278409f8072 0x1cfc361409f813e) (w 0x30405f81350ece 0xca40fa80ab015e 0x9ec34f83a1073e 0xee4103801d0002)) (q (w 0xfc255805f0062 0x17a04fc09f015f 0x170c3a780a70096 0x29c04f85c71072) (w 0xe413d80af018a 0x9ec3a785988097 0x17e01c803f003a 0x12c02f84170349)))) (q (q (q (w 0x29c01f80af018a 0x17e23d84de8097 0x12c01f82f9003a 0x12e13885d8807f) (w 0x1a1201fc32f007d 0x219a04fc7690896 0xe43dd40a783a6 0x34e0fe80c4815f)) (q (w 0x31206ec2010189 0x10e406240df8406 0x41e21e80c481c7 0x3120b4c48d0189) (w 0x10a422741798762 0x69e214828a8347 0x11920dfc03908d5 0xe423341fd8072))) (q (q (w 0x80e01c84948403 0x312118c039092d 0x111c0624207840e 0x82e10580c484f7) (w 0x312104c2090189 0x1b34062428b8c62 0xafe33680c4852f 0x312160c4cf0189)) (q (w 0x1da406242ff8e3a 0xc8e39380c4861f 0x312194c5490189 0xe434743338be2) (w 0xd0601c86ca867b 0x3121a3c6630189 0xbcc06243438686 0xd3628880c485e7)))))) (q (q (q (q (q (w 0x3121a7c7590189 0x209406243518ad6 0xdd621487b086cb 0x1fe2161c2c30189) (w 0x20fc062439f8852 0xec638180c48743 0x3121e0c8830189 0x1a7c06243d590de)) (q (w 0xf8e3c780c487c3 0x3121f4c7af0189 0x1d7406242398472 0xfd646380c487e3) (w 0x6ba1fdc0390901 0x1c9406241af8852 0x104642f80c48807 0x31220ac84d0189))) (q (q (w 0x1b9c062441d8c12 0x10ce37780c4885b 0x1ab221ac89b0189 0xe439a44398852) (w 0x10f636180c48877 0x31212ec25d0189 0x1064062425384a6 0x110628f80c48833)) (q (w 0x312223c03908f1 0xe42fa444988e2 0x84e10980c48897 0x113621480390dbd) (w 0x312227c6290189 0x10a42f5414f829e 0x114e214874488a3 0x3121c2c3850189)))) (q (q (q (w 0x12f4062443f887e 0x119e214876a88cb 0x312010c0210189 0x10a4243446b8c82) (w 0x6060c080c488e3 0x31223cc72b0189 0xc34062431f863e 0xe6e214839a861b)) (q (w 0x31223dc4290bc5 0xe424140318062 0x1be214806e8903 0x7ea0c3c1870189) (w 0x31201cc4290072 0x5ec06240ff81fe 0x600080c482f7 0x31209cc1390189))) (q (q (w 0x99406241b98372 0x83e10780c483f7 0x20a04fc09f0189 0x104c04140c588be) (w 0x75c0e8800c84cb 0x120e23080448853 0x24e04980f30211 0x10ea079c4090461)) (q (w 0x157a093c045024e 0x1bc426d4231850a 0x157a243c5150226 0x121e28a8487022a) (w 0xc9e36e83270755 0x23f42af833103c1 0x23f42af448d890e 0x125605481e1091f))))) (q (q (q (q (w 0x23402b83270919 0x121c2b1856d010e 0x3ec140848e891b 0xa242af40fb890e) (w 0x125e04088fd0513 0x125c36e83730649 0x121c2b1856d05ce 0xc9613a81e085cf)) (q (w 0x36417180f9091e 0x125424385630ada 0x123417380850d4e 0x21624385630ada) (w 0x157c14087070d2d 0x1a9c042807d11fa 0x1f62b68563090e 0x40a03fc07f0db9))) (q (q (w 0x3e6243808f064a 0x1ec14087070621 0x1fc47e855f01f2 0x158c2b6852f012e) (w 0x7c06c807d090e 0x32204bc08501a2 0x34400f80970016 0x1a9c47e401f810a)) (q (w 0x158c2b681e10abe 0xc9c07d4085890e 0x158c2b6808f00ae 0x1f600f807d090e) (w 0x1f424380a90109 0x274083401f803e 0x21634b848e80fb 0x15b424385630d4d)))) (q (q (q (w 0x2ac067868c812f 0x121a04ec0350f06 0x25c00f8033010a 0x25c47e8230803f) (w 0x6a42b4401f803e 0x121c2b1856d0242 0xad200fc01f09b6 0x21619883af103e)) (q (w 0x156c1ca88fd0abe 0x121a04bc01f090e 0x7c02e848f010a 0x23c02b8326810b) (w 0x7c01f803303d6 0x15b42b18487010a 0x2ac30d85f68157 0x17dc34b82848157))) (q (q (w 0xd3a067c0ab090e 0x11431d860308ba 0x22ac093821281f3 0xda403f8057021a) (w 0x20a03fc39d0dba 0x105c0f282b501f2 0x11f404b85650a8e 0x33c0558575010a)) (q (w 0x158c2b6807e81f3 0x2a40678085003e 0xd4419407f890e 0xad403f83ab0f06) (w 0x158c2b680f903a2 0x7c042803f090e 0x23a07cc0cf0156 0xeac3c180350716))))))) (q (q (q (q (q (q (w 0x121c2b1856d00fe 0x33c00f8085007e 0x22ac03e407f81f2 0xda41b887610a5e) (w 0xeac0868043024e 0xb404e8783020a 0x154047808b006a 0x33c07c807f056a)) (q (w 0x12ac042803f0156 0x121c2b1856d003e 0x13e408d8288803f 0x46c2af407d803e) (w 0x7c27c807d03c2 0x1f408c84da80fb 0x157a03ec01f09f2 0x7c27c811b0662))) (q (q (w 0x107200fc48700fa 0x1b2433d407d80d2 0xf1415e868a80ff 0x72419088a7078e) (w 0x187c041408580da 0x4c40785a2813b 0x240a055c009001e 0x802067c083037e)) (q (w 0x1f5207cc3d30476 0x90c35b40fb8396 0x48400a412780ba 0x25421141bf8a7a) (w 0x72e0f38766812b 0x4ba0e8c1df0e1d 0x1adc034808b009e 0x1114217412f83be)))) (q (q (q (w 0x62c0d388be83c3 0x17420e2c1c50392 0x24542f4420187e6 0x1b5c48142138e42) (w 0xfec07b42318aa6 0x212419781ee8477 0xeec0a1813f0842 0xeec1dc860f077a)) (q (w 0x514338821e850b 0x176a10fc143027e 0x8a42e0428988fa 0x51409f87e1043e) (w 0x87e142856d0286 0x5241dd83b90795 0xa243d2421f843e 0x77c09584e88453))) (q (q (w 0x50c0a2813f0fc2 0x4ae424821f0b96 0x16cc1e484910d8d 0x105c21088490baa) (w 0xef41dd83b90aa2 0x115c3e0428581ee 0x4ac14282298452 0xa141fc834c850b)) (q (w 0xa1615383bf0772 0x108442487c30b65 0xeec0a1813f082e 0xa2609580f7077a) (w 0xb3445687410a45 0xa942ea8383024a 0x87c2e5822902d2 0x50c09f85450fc2))))) (q (q (q (q (w 0x18742354125828a 0x51409f87e104c2 0x175411480f70286 0x2042d9812510aa) (w 0x108442481ef0642 0x9e41de83bb0772 0x4fc2a282850b02 0xa2409581450286)) (q (w 0x21240ee85fe8103 0x741dd813f0772 0x9bc14340818102 0x4ae407853c824b) (w 0x18fa033c7d500ce 0x10e021803d020a 0x18e209fc081030d 0x11142254143904e))) (q (q (w 0x61e151833a828b 0x19720f7c0810551 0x204078421f8102 0x5fe040817e81e3) (w 0x1aca0fac08103e9 0x20436e42298102 0xa26040830e850b 0x32008c0810021)) (q (w 0x204003400d8102 0xa96040876e800f 0xfda153c0810ee5 0x2042a042a98102) (w 0xaf60408318856b 0x1f6a166c0810fe5 0x20443842e38102 0xc3e040888485cf)))) (q (q (q (w 0x1c3200bc081002d 0x20421943118102 0xc9604087108633 0x182a193c0810f05) (w 0x20425c43698102 0x976040825c86e7 0xf321a5c0810695 0x2040d4438b8102)) (q (w 0xee604084188353 0xc6a162c0810589 0x204434431b8102 0xef604088448777) (w 0x15321dfc0810d29 0x2042ae43c58102 0xf2e04086828793 0xdea195c0810655))) (q (q (w 0x20415b437b8102 0xf360408746856f 0xbaa186c0810619 0x20412242eb8102) (w 0x3be04080ee848b 0x6e21f9c0811199 0x20413641b98102 0x27e040809e84db)) (q (w 0xea07fc08101fd 0x2040bd403b8102 0x206040842882f7 0xa921fbc0a90205) (w 0xa64151829d064e 0xa9633c80828533 0x722187c30f05bd 0x116404141d983b2)))))) (q (q (q (q (q (w 0x106601f84ac87f7 0x1d5a214c3510699 0x83c10642a98552 0x1de2106c21709ca) (w 0xd3415182d50372 0x19442568239041a 0xccc0b5817902d2 0x14127815f02c2)) (q (w 0x4e411c420d8006 0x4e60b4843502f2 0x6f406f83431191 0x2c0c0816500ca) (w 0xe541dc84350272 0x5a43df8233007e 0x93c199816b02f2 0x2540854065841a))) (q (q (w 0xb842008209082a 0xb5416e83fd0262 0xc43bc8165051e 0x1343eb409582d2) (w 0x2c18f83ff077a 0x5a41ca8001012a 0x834199816b02f2 0x93c032815d003a)) (q (w 0xf24144404d8466 0xcec0bc81690f9e 0xab415d82d50016 0x5e43e783f103de) (w 0x196026828d02d2 0xc341f886af1029 0xa7c026828d0f9e 0x5e40b48065068e)))) (q (q (q (w 0x25607887b880cb 0xa3415682cf03dd 0x86c0cd827881bf 0xa2423683b08217) (w 0x5e40b4881301c6 0xa440b40e3809a 0xacc1078423000a 0xe8c12e834d1026)) (q (w 0x5e40b484790e36 0xa22071c0e3009a 0xa74071c0e31026 0x25406f80c703e2) (w 0x134146817902d2 0xbdc1d1409585e6 0xd441a380c7072a 0x5a417980950546))) (q (q (w 0x1de204ac04d02f2 0xa420d81b90392 0xacc1d880030f8e 0x1abc14f804d0746) (w 0xd1c032809507fa 0x10640bc816906a2 0xb94071402982d2 0x13414681ef05d2)) (q (w 0x642063c029012a 0x17fc11c80310016 0xd340b381bd09ca 0x5a433b82bb059a) (w 0x67c026828d02f2 0xa60148065012a 0xa406383950465 0x64c01886fa8053))))) (q (q (q (q (w 0x1b2438d404d832e 0x2c2032c7bf02c6 0x40848327046e 0x19400e80310216) (w 0xcec10b82bf02fe 0x2c02480410472 0x19441a68003001e 0xc40ae81968083)) (q (w 0xbbc193800080cb 0x17fc1ee81ef0c2e 0x4ec0cf819d0012 0x19401f8193009a) (w 0x54c18c40958052 0xfa4126824b012a 0xb6411c833b057e 0x10403284ad0ca2))) (q (q (w 0x1f7c21f40658052 0x25620a82530416 0x1152058c1030725 0x6540a0819f0a5a) (w 0x140268153012a 0x104256803f00ca 0x2020c34d0052 0xc9a026c14f0c5e)) (q (w 0x104070804d1012 0xcec45580050fd2 0xa41ca83470522 0x1424d82be800b) (w 0x161a3803f0052 0x69a020c2711171 0x762026c3f90922 0x12c18c406582a6)))) (q (q (q (w 0x3a43b382388097 0x2561e0820707f2 0x14ec3f887b306e5 0xf9419340c78316) (w 0x41b884750756 0x17e17c805e81bf 0x8a402b823d010d 0xdb41ca803f0b16)) (q (w 0x5b40b3805f0236 0xf3a043c6bb02de 0xb7c00f86810556 0x8a402b875f04f2) (w 0xe741b3808709fe 0x59c35d816f06ba 0x17c022813b027a 0x15c1638426810f))) (q (q (w 0x38627f803f0452 0x23c011804f00ed 0xdc1f282c9011a 0xeac13d838f064e) (w 0x13fc070802388e6 0x1de0008395007e 0x8e1ca803f0045 0x183401786c9079d)) (q (w 0x8a402b808f058e 0x46c2c5802306da 0x17c1ca8001007e 0x402f808700ee) (w 0x8e30d81830c36 0x1fa017c8eb09fd 0x60c1ca805f02a2 0x132203bc0230c36))))))))) (q (q (q (q (q (q (q (q (w 0x4041fa8811083a 0xe3c0a88037011e 0xeac35d805f005e 0x9ec09e803f0002) (w 0x8c03b818308e6 0x19c03a40238c36 0x20840e485fd0486 0x47c00a403780ba)) (q (w 0x24007858b011e 0xfc1d580df01fa 0x2cc06b8091006e 0x9ec0b8816f01b2) (w 0x11cc479828b08ea 0xde011813b027a 0x1b404680ab0635 0xe5c38c81d70066))) (q (q (w 0xdc402e881f00ba 0x8e011803706d6 0xce1ca82b70145 0xf7c0ab8387079d) (w 0x1142308032806f 0xce1ca8037003e 0x11401bc295003d 0xce014803280cf)) (q (w 0x11f40aa811d0ba5 0x1de255842880eb 0x1fe15586810089 0x21e2f382270741) (w 0x174c065839900e9 0x8c1b28545041e 0x128c23b8253010e 0x2ec102861f08a2)))) (q (q (q (w 0x5e410240758b92 0x81203ac07508a2 0x10415a40878052 0x95c12c87f10312) (w 0x9c4139825c811b 0xdd2047c4ab085a 0x24625587f50d42 0x2ce13981850735)) (q (w 0x32e077836f064d 0xea41d2838d01e1 0x25421e40cb8196 0x31e24880c6812b) (w 0x9a2018c3f90061 0x118411540df88b2 0x38e0a081a081c3 0xd5a01dc03b07e5))) (q (q (w 0x50405940ef88b2 0x3c620982548167 0x3f63ea877d0c7d 0x18ac31f832b0ca5) (w 0x42e05e854e8203 0xa209cc6010105 0x2840e0413b8e86 0x1ada050c34f05fe)) (q (w 0x3c20a0c15d00da 0x3c62cc859508b2 0x1143cf84590139 0xfec2cc41518f0e) (w 0x544022861f003a 0xda42f2805e82a3 0x3dc35b835500ca 0x5840048003003a))))) (q (q (q (q (w 0xfbc06084f682c7 0xe5400e8163082e 0x20a0a8c1511096 0x9c35f41638aa6) (w 0x960a883ef004a 0x30404a808900bd 0x8400080290036 0xfc001845d0582)) (q (w 0x742c78161004a 0x11f404181a5035a 0x16340d284170b36 0x63a001c01d072a) (w 0x1554187401b88a2 0x6c28080ad0b72 0x941ca803f0f0e 0x63c2d740038006))) (q (q (w 0x11c422883950006 0xe440d383d08007 0xf2a010c161004e 0x714010823503f2) (w 0x941ca800301ee 0xf04012400382c2 0x63c07b40038006 0x225c30d87e68043)) (q (w 0x5e2013c543004b 0x1f52044c3ad0c0e 0x166a013c399004e 0x17641ff40958246) (w 0x3060c587be815b 0x14dc2d084610681 0xf4426181c30c7a 0x10d425581690f7e)))) (q (q (q (w 0x4c4146852f026a 0x52405e822a82a3 0xf420b0c1f708be 0x4c409a8161051a) (w 0x884298852f02a2 0xe040494161808a 0x186419a87130a36 0x167c0c8819d0336)) (q (w 0x4d40b08563003a 0x24e2988131051a 0x167c0cb84030321 0xa3409a809302a2) (w 0x8ea049c131051e 0x186409a828d0b3e 0x24c23281850986 0x7403541518262))) (q (q (w 0x68c0ea802e80d7 0x9c400e829b0cb6 0x55c173814700d6 0x4d4232815107a2) (w 0x1ae0498131051a 0xf440be816b0779 0x51e14687bf0efe 0x5120a8c41301e9)) (q (w 0xeec32d85ab0d4a 0x4f609e813504a6 0x5161fc80dd0845 0x14dc0a2845f0681) (w 0x70c0de813d0c7a 0x1dfc1e884c307a6 0x4d406081470f7e 0x24c098828d0522)))))) (q (q (q (q (q (w 0x1ae311806b0a5e 0x24e04883c30c89 0x306343825f0505 0x232098c0e70aed) (w 0x54c0af838b07ce 0x117c240408d8956 0x184c1434135803e 0x6fa09ec27d0706)) (q (w 0x516004800f0026 0xd840f18025113d 0x340df402583d2 0x1ccc0764007800e) (w 0x25604a85d2801b 0x14ca076c1150a2d 0x3da00ac015023e 0x1e7c2cc411580da))) (q (q (w 0x54e0ef80f6828f 0x40e05482710205 0x9d413b87070a0d 0x9c3cd87650f36) (w 0x154c07b41578e92 0x37e15580de82c3 0x12ac0f281eb04b9 0xeac1c0820282cb)) (q (w 0x16ec07a8675050a 0xe5401f84210812 0x69c40486fe82cf 0x2294280416b872a) (w 0x10e42dc85af02ce 0xf240b584a5072a 0x3d607a816b0cea 0x1120b3c1cf01ed)))) (q (q (q (w 0x6bc240416d8876 0x5c644680f682df 0x7e42d7817f882e 0x7e40bf85b88303) (w 0xd8c0bf8500830b 0xe540fc8181030a 0xf5c0b5417f8ea6 0x3dc45b83268303)) (q (w 0x16e408884170a52 0x1d5c1b185ab097e 0xfc1d58045072a 0x4463a9816d06ba) (w 0x17a0c2c3810f09 0x18543d986530396 0x18840bf80910316 0x1d5c06682db030a))) (q (q (w 0x104c07b8509008e 0x5b40888501082e 0xd7425580450756 0x4463a98395007e) (w 0x412e87670fbd 0xc1a782070062 0x5fe01984ab003a 0x20c23e80750ae9)) (q (w 0x140c1fd850c80eb 0x64601489028313 0x3fa0acc02902b1 0xd741b181910066) (w 0xce1ca8159007e 0x140420980290a11 0x4443a983950066 0x4e600e81388067))))) (q (q (q (q (w 0xd8c2f3814708fa 0x1c4a0acc033008a 0x742bb808306a6 0xfc1d58381008a) (w 0x46c30f875306ba 0xcc02280370066 0x118403a41938c3e 0x5640c9817f003e)) (q (w 0x1141ae87530222 0xcc0c440758066 0x13ea0acc07502aa 0xd4c00f817f0e26) (w 0xe04022811108c2 0x1d41ae803f0756 0x55404181590ea6 0x20a019c03300ea))) (q (q (w 0x21842344075835e 0x16f400e858f0482 0x11ea088c1af0b8e 0x1d0c08841598066) (w 0xcc08880b90066 0x11402c88868223 0x20a088c1590222 0x5e434d41598d8a)) (q (w 0x31c07b40df81be 0x64e139831882ff 0x2ec06f404b8096 0x7c08e85d1047e) (w 0x2ee0888605008a 0x56433c86150305 0x114300811d0176 0x1d0c02240bb8c0a)))) (q (q (q (w 0x11405c80df8066 0x16e2088c0bb0052 0x221c2ef85e7088e 0x44402283950172) (w 0xf5404740b98176 0x64409c8146811f 0x4440228205072a 0x23b205cc0b90176)) (q (w 0x8141ca80830236 0x44402280b908b2 0x1bb4041411d8176 0x8441e980ce8273) (w 0x8fc041855301ee 0x116410283950272 0xcc08880450172 0x2e605d811d003a))) (q (q (w 0x1edc01040bb839a 0x2e4281850d08b2 0x140409d80b500b2 0xcc05d839502aa) (w 0xe5a010c0b90a06 0x140c01980590276 0x2e41788021003a 0x140c0198060816b)) (q (w 0xce05c8021003a 0x97c137812d09f5 0x13cc01987890eca 0x14041ca8505022e) (w 0x12ac010850f016a 0x99427b40218172 0x116447f81cd072a 0x8428485030a1a))))))) (q (q (q (q (q (q (w 0x23fc0c440338172 0x1542030c0b90042 0x8428480610c2a 0x84a010c0330172) (w 0x9ec15e4033834e 0x284188406190b2 0x16406f40a18956 0x42445583e280b3)) (q (w 0x8a417685ed0aae 0xe1432d832907ae 0xa407f852d0936 0x2d61ca803f0046) (w 0x8c02280a1006d 0xde0c180870042 0xdb41b380e30031 0xc9a00cc0550756))) (q (q (w 0xdc00c839d0bd2 0x194c02f802f007e 0x840b680230306 0xc8c1a283488033) (w 0xbe02a81770b8a 0x105c07b81df0db5 0xfc1ca805f09ee 0x6601080190306)) (q (w 0xde00c801d00b1 0x23c202ac0290461 0x2643c4847f0e0e 0x20a02cc019045a) (w 0x118c02a8087810e 0x74022801f08c2 0xdc1ca803f0032 0x10200cc02100b2)))) (q (q (q (w 0xc54063402181d2 0x1740f3839700da 0xde3ea862b0032 0xb2c1d68175080d) (w 0x39c0fb885b0862 0xe5c0a08097066a 0x174255803710da 0x5b425384a50032)) (q (w 0x23201bc7d5008a 0x1740ef812711ba 0xfb412440418032 0x21b407381f710b6) (w 0x50439180970082 0x22840d384130b62 0x129400c805d006e 0x1f54315804502da))) (q (q (w 0xbec2da40378156 0xc8409383c7076e 0x6402e806d03be 0xa3c03584068083) (w 0x15625580090026 0x2034097800b0329 0x16600c83b70642 0xdc228826300e9)) (q (w 0xeaa035c451089a 0x84c03a408d86ba 0x69c01b8451072a 0xc9c1a5406b80d6) (w 0x640ef88b703e6 0xe5400184ca80eb 0x3dc03a84f0812f 0x166c2d68417023e))))) (q (q (q (q (w 0x2661ca85bb11ce 0xf41c6838f0161 0x199c4728043086e 0x634262821503be) (w 0x179432f888d0376 0x11c06685d90d9e 0x5741ca80190956 0x6b403780970526)) (q (w 0x14c177403d806e 0xd2c37c840b05a2 0xf6413683270d9e 0x3d40ad879302e6) (w 0x3dc20b859d11ea 0xe5401f8019007a 0xf601b800300d6 0x69c2a9809701ed))) (q (q (w 0x1ac01b8395007a 0x3b403a84dc807b 0xfc04984268087 0xe7c2154047872a) (w 0x10c02381df09de 0x114414983ad0112 0xf400f806b094e 0x644678045066a)) (q (w 0x3b2023c11f006e 0x10ba029c5dd03c2 0x10c03a84ef073e 0x644678053023e) (w 0xf400f806b0132 0x152021c037008a 0x11c0488043001e 0x10e01e8037072a)))) (q (q (q (w 0x1ac25384510ded 0x216a023c045066a 0x15dc098866f00c6 0x166422280470122) (w 0x7c02284510086 0x233c0358099007a 0xdc1ca84ab0032 0x3bc193808c8087)) (q (w 0x56c46783d90b72 0x6420b859d01ea 0x1ac01b8395007e 0x11401e801f017a) (w 0x5ac22280f8808f 0x60448288ed1206 0xe5402380f70086 0x7c03584a7006e))) (q (q (w 0xde0228335007a 0xebc003c011000d 0x158440f80fb06c2 0x10e30a8036807b) (w 0x10e42bd833d0b75 0x9b4198818f0a3a 0x117430d88cf0f4e 0xdc2ad80f7008a)) (q (w 0x10c02e803f08a2 0x1e9c13640478032 0x1ff4029c03f0c36 0x10c01b805d008e) (w 0xf402e40378032 0x34c11740438032 0x113a023c03702ba 0xdc09f4055806e)))))) (q (q (q (q (q (w 0xf5c17e863680c7 0x1962035c25d0aaa 0x1aa032c0650602 0xdc01184ab00aa) (w 0x10402c405580ba 0x41cb801900ba 0x1f5412180ab006e 0x1541cb40418032)) (q (w 0x10c02040558032 0x10e01b84408083 0x7f202cc0370001 0x110c1be820106be) (w 0xb2c16b8187020e 0xf3c20f83d3060a 0xac4038853902be 0x814207841d01b6))) (q (q (w 0x9c414981790096 0x12ac12980dd0042 0x10402180450c02 0xdc1cb806500b2) (w 0x203a021c01900ba 0x5f4139832d1126 0x194021832504ba 0x10401b83970956)) (q (w 0x10e02c801900ba 0xf8c01081c1069d 0x10a010c0370956 0x64c12e404380aa) (w 0x40202ac0370956 0x6402e83970b46 0x77c3ea40598086 0x168c138841d0a72)))) (q (q (q (w 0x1740208037072e 0x1ae02c80430032 0x227c260817d0659 0x6402e806b00aa) (w 0x1641cb80430082 0xe5c00c805d00ca 0x174135864c8087 0x15602180410032)) (q (w 0x12ac02a806504b9 0xe5c00c805d10f2 0x1060208043006e 0xadc42081d304d9) (w 0x1040148395007e 0x10e023815d006e 0x1041ca80f10b19 0xa42a94047808a))) (q (q (w 0xe5401b861501ee 0xa4c04740558082 0xdc02080030062 0x1ff402980408007) (w 0x14e30f80668063 0x189c07382610285 0x187c02284590c72 0xa4023861f0106)) (q (w 0x14c03180370082 0xeac0fd8004808f 0x11c1b884c709a2 0xdc00c84ab00a6) (w 0x53a002c041007e 0x10401b838d08aa 0xeac24c8076808f 0x10c07b4047808e))))) (q (q (q (q (w 0x582021c005082e 0xdc01f802911de 0x10c47a8041072a 0x10e0208395000a) (w 0xf0c0e184150e99 0x109c42083b30116 0xeac1a581df00ae 0x23b4193826700a7)) (q (w 0x6425580290a6a 0xe5401b8001007e 0x105c07b84130082 0xdc2558043086a) (w 0x14c07b4059800a 0xa429a8553064e 0xdc01f80190956 0x16447a8041072a))) (q (q (w 0x1041ca80050002 0x12ac01b8043086a 0x7c2308086800b 0xdc00080050006) (w 0x11a001c0450082 0x10401f803704a6 0x77c1c5807c8087 0x640148267056e)) (q (w 0x1041ca8037007e 0xf8420b80f70826 0xdc05a80370956 0x1a407540478082) (w 0xadc07b804b03be 0xdc01f80190aa6 0x10c0148041072a 0x4da021c041006e)))) (q (q (q (w 0xeac2f68165071a 0x10c1b880230042 0x5ec023859d11ea 0xfc00c80050006) (w 0xdc0208001072a 0x118402a809c8007 0x114001801d003e 0x140188002800b)) (q (w 0x122a002c2330007 0x36022800d07f6 0x1e3419383fb0b55 0x419783a70752) (w 0xa4330804501fa 0x36001800d02de 0x43a00cc1df0375 0x7c05e837f05ea))) (q (q (w 0x21b419a80e70032 0x3dc252804501fa 0x66001800d082e 0xed41c087850af1) (w 0x3f419781df074e 0x105c07b8019008a 0x35a00cc003001a 0xd4144833b0136)) (q (w 0x322010c29f0586 0x36406a802d0136 0x97404f80a9067e 0x200c01083b107b6) (w 0x60c450817902d2 0x1cc40f740218002 0xa6419788090b4e 0x409f80210052)))))))) (q (q (q (q (q (q (q (w 0x104c178801901fa 0xc006841701ee 0x66001884e801b 0xc46a832100e5) (w 0xc7c20180ac8043 0x5a40bc800b05a6 0xab41ec83328017 0x1044104834303de)) (q (w 0x1eac33283e10016 0x2e0bc81690e0a 0x56a011c44501e5 0x13dc2ce85b10352) (w 0x6a427d402d8006 0x412018c00310da 0x1e43d082c50e02 0xc8446a80d101aa))) (q (q (w 0x6400180a5017e 0xc8433f86c10256 0xc0c18045066a 0x660d78141054a) (w 0x230c13080230445 0x640d481470a1e 0x48c08d803101ce 0x14407e832111aa)) (q (w 0xc228800d005a 0x1143fb85908033 0xe9c1c0853e8047 0x64098859b0046) (w 0x3f4190804508a2 0x66001800d005a 0x862011c6350549 0x48c00580230352)))) (q (q (q (w 0x504028832111aa 0xb40cc801901fa 0x1e52018c003001a 0xc42cc84590016) (w 0x50407b80190332 0x3401680fd008a 0x78404a400b8006 0x66022886d0916)) (q (w 0x9141d3818509f5 0x2354022811b0032 0x3401680fd0642 0x66001800b003e) (w 0xb2c183805b021d 0x114400c813110b6 0x3f4006802d0642 0x114005801f017a))) (q (q (w 0x6d404240198006 0x14011806d03be 0x8e000861f0642 0x235401482450431) (w 0x8a014c0030642 0xb400c80290246 0x8e00180fd001a 0xd7c03f88bd021d)) (q (w 0x122c07380230b22 0x2f400c802910da 0xb4190800b003e 0xc006804501fa) (w 0x30c32f83f68017 0x1edc0408049009e 0x5740e483550cce 0xc256400d80da))))) (q (q (q (q (w 0x32c189805e8033 0xc26640238006 0xc12280fc8053 0xd622482ea8063) (w 0x18b201bc4830139 0x524085403f82ae 0x10e00e80668083 0x4d2023c461015d)) (q (w 0x6cc0704049803a 0x7a025c0bd021e 0x11e022801d008e 0x207c00381db05c5) (w 0x145a003c3af0662 0x46408984fb0196 0x13e001857909ba 0x145c40f83310671))) (q (q (w 0x55c33c40518226 0x91c14040538aa2 0x114230810b0362 0x39c00e801f090a) (w 0x15602380f703da 0x11401385ef0095 0x11c00e801f03ee 0x9e01e805501ee)) (q (w 0x12e1ae87570541 0x15ec190813d0969 0x7b40258049082e 0x48400384dd01ee) (w 0x114013857f04fe 0x105c1bb40078006 0x2f4157814a804f 0x7400f80450097)))) (q (q (q (w 0x42c0d8824880ab 0x1660fb848508c2 0x16407b81dd0181 0x11c0138055080a) (w 0x1c022801d003e 0x13c0f6814c804f 0xcbc26e40478af2 0x3dc0ee8051076a)) (q (w 0x124023857b082e 0xc00380270af2 0x9e0ab85cc800f 0x8cc0218489007d) (w 0x14a01fc003000e 0xc01f80070466 0x1c1c3ec403d807a 0x137413f83890662))) (q (q (w 0xf601e857f0242 0x14d41ae807f043d 0x7c18e814b0e62 0x3dc0b18003003a) (w 0x1984022801f08c2 0x8cc30a803d003a 0x4a2003c003000e 0xf6001832100da)) (q (w 0xc0a01fc0030745 0xc18440438006 0x12600183a6808f 0x116a027c0030615) (w 0xc35c40518006 0x166001867e80ab 0x1b0202dc0031185 0xc0d4405d8006)))))) (q (q (q (q (q (w 0x19600183b480c7 0x3f201dc0030075 0x62c07b40038006 0x1a60ae80f680cf) (w 0x3da035c74d01ed 0x135c07b406d903a 0x1c60db80f680df 0x3da039c3bf01ed)) (q (w 0xf2c07b40758266 0x1e605380f680ef 0x3da03ec1d101ed 0x223c07b407f8202) (w 0x14e0d680528103 0x3da010c1ad0041 0x3407b403d807a 0x216003800a801b))) (q (q (w 0xf200bc0170045 0xa9c3ab402382a6 0x1f540c1807d007b 0x1f604280070cb6) (w 0x60c01ec65b0079 0x16c2043c65b06f6 0x1f404380c5082e 0x1f6042861f000e)) (q (w 0x1c2c5801701c9 0x1fe00b807e810f 0x4c147806d0029 0x2603f8009001e) (w 0xf5c32d82a900f9 0x169a002c005010a 0x54c032400f82a2 0x18c31f4013865e)))) (q (q (q (w 0x144c1f5846e802b 0x1d0c1ae8383066a 0x160c2c4857f017a 0x1402280370cc2) (w 0x1f22031c08507ae 0x129c03181a70082 0x140428045006e 0x15540e380348083)) (q (w 0x196c020806107ae 0x9c20985b1010a 0x14c01b8005000e 0xd6201ac037000a) (w 0x11401b84a7016e 0x126c01f837106ba 0xf5c39e83170556 0x140428035063a))) (q (q (w 0x7d424d8048806f 0xd401b80330652 0x1600280850cb6 0x19ac01580750305) (w 0x34315402b80d2 0x1400f802b0faa 0x1c0428009000e 0x3600b87708013)) (q (w 0x87402b85570219 0x21641e2803d05d6 0xf5c2aa82370eae 0x18ac3ea83210d12) (w 0x2401080070306 0x34043402b810a 0x2400380210056 0x15c0864009810a))))) (q (q (q (q (w 0xf3415385570152 0x18ac11b875708a6 0x2141eb80070306 0x2410981a70552) (w 0xa004c08507ae 0x5cc175400d800e 0xec0c1844f005e 0x7c00680090002)) (q (w 0x60028007010a 0x1c000865b0015 0x2002c1ff0003 0x1244000400784e2) (w 0x2e03380008013 0x2006c2510001 0x96c000402b81d2 0xd614b8000805f))) (q (q (w 0x201bc0510001 0x6ac000403b80aa 0xfe0378000807b 0x2020c1670001) (w 0x119c000405180e6 0x15e3d9800080ab 0x2030c1250001 0x5fc000404d809a)) (q (w 0x196059800080c7 0x28a000c1030001 0x3400c40678076 0x4c00a805e801b) (w 0x15402080108027 0x25200ac08100ae 0x1f54011802d088e 0x1141bb8013004e)))) (q (q (q (w 0x18aa005c00b0047 0x19403c840d044a 0x15c00a82b500ee 0x1c40048063007e) (w 0x5601b80230016 0x4c3ea400d801a 0x54c015806a8047 0xddc00980230c56)) (q (w 0x62006c00d002a 0x1440b84013809a 0xdc00680690016 0x3601d80328017) (w 0x340d7801b0015 0xec2a98038802b 0x5400685b90016 0x563788360801b))) (q (q (w 0x1bc403080fb0049 0x1d4431f4015802a 0x109200bc0170ca6 0x14017807b07fa) (w 0x124c44f80070002 0x11c015803d0012 0xb2c19b83210086 0xcd422883210086)) (q (w 0x4ac04a835b008a 0x2f40b6805300ba 0x16422e800b003e 0xc31581830642) (w 0x60228335001a 0x17409586cf0021 0x160c1862b007a 0x5cc002805302d9))))))) (q (q (q (w 0xc8400580590002 0x60c1800d0006 0xe0415c8379062d 0x5c024805b08a2) (w 0xc8400080310296 0x600680450006 0x7400a804b003d 0xdc022800d0002)) (q (w 0x2001c2910003 0xa3c0004005851a 0x117401a8562800f 0x4c001800108c2) (w 0xa402280830007 0x167401d85a70826 0x8400040098002 0x13c004400b8012))) (q (w 0x452002c007000a 0x1600280090016 0x1600281450001 0x1401d800f0001) (w 0xe00180448003 0x1800100cd 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h45 h79 h92 h95 h107 h109 h115 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1268,(R Z2748 u119 119),(R (R u1 Z18 1) u2 2)⟩,⟨Z395,(R (R (R Z1653 u80 80) u92 92) u95 95),(R u63 Z3135 63),Z395⟩,⟨Z717,Z2002,Z3928,Z717⟩,⟨Z1053,Z2329,Z4058,Z1053⟩⟩,⟨⟨(R u65 Z126 65),Z1341,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z452 65),(R u98 Z1737 98),(R u63 Z3234 63),(R u65 Z452 65)⟩,⟨(R u16 (R u15 Z786 15) 16),(R u120 Z2047 120),Z3952,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u82 Z1113 82),Z2466,(R Z4082 u107 107),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1413,(R Z2964 u123 123),(R u65 Z226 65)⟩,⟨Z546,(R u98 Z1838 98),Z3328,Z546⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z4012,(R u82 Z910 82)⟩,⟨Z1161,(R u115 Z2623 115),(R Z4117 u107 107),Z1161⟩⟩,⟨⟨Z310,Z1504,(R u63 Z3037 63),Z310⟩,⟨(R u45 Z628 45),(R u98 Z1938 98),Z3905,(R u45 Z628 45)⟩,⟨(R u115 Z963 115),Z2230,Z4036,(R u115 Z963 115)⟩,⟨Z1222,(R u120 Z2690 120),(R Z4161 u126 126),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1277,Z2753,(R u65 Z27 65)⟩,⟨Z402,(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),(R u63 Z3139 63),Z402⟩,⟨(R Z721 u80 80),(R Z2009 u119 119),Z3935,(R Z721 u80 80)⟩,⟨Z1063,Z2341,(R Z4064 u126 126),Z1063⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1366 u31 31) u155 155),Z2912,(R u65 Z130 65)⟩,⟨Z497,(R u98 (R Z1745 u66 66) 98),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z497⟩,⟨(R u16 Z796 16),(R u120 Z2054 120),Z3959,(R u16 Z796 16)⟩,⟨(R u82 Z1120 82),(R (R Z2486 u80 80) u128 128),Z4098,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1473 u31 31) u157 157),Z2995,(R u65 Z237 65)⟩,⟨(R (R Z564 u79 79) u107 107),Z1850,Z3633,(R (R Z564 u79 79) u107 107)⟩,⟨Z917,(R u98 Z2158 98),Z4018,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u115 Z2641 115) u119 119) u123 123),(R (R Z4123 u107 107) u126 126),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1516,(R Z3094 u188 188),Z332⟩,⟨Z650,(R u98 Z1948 98),Z3911,Z650⟩,⟨(R u82 Z999 82),Z2262,Z4041,(R u82 Z999 82)⟩,⟨(R u120 Z1226 120),Z2703,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1286,(R Z2804 u126 126),(R u65 Z31 65)⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1694 65) 98),(R u127 Z3165 127),(R u65 Z434 65)⟩,⟨(R u16 (R u15 Z778 15) 16),Z2039,Z3942,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1070,(R (R Z2376 u109 109) u126 126),Z4070,Z1070⟩⟩,⟨⟨Z175,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2938 u185 185),Z175⟩,⟨(R Z509 u66 66),(R u115 Z1791 115),(R u63 Z3267 63),(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2059,Z3986,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1142,(R u115 Z2525 115),Z4105,Z1142⟩⟩,⟨⟨Z277,Z1493,(R Z3013 u126 126),Z277⟩,⟨(R (R Z612 u80 80) u92 92),Z1888,Z3868,(R (R Z612 u80 80) u92 92)⟩,⟨Z949,Z2166,(R Z4023 u107 107),Z949⟩,⟨Z1211,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4139,Z1211⟩⟩,⟨⟨Z345,Z1532,(R (R (R Z3119 u92 92) u123 123) u128 128),Z345⟩,⟨(R (R Z668 u79 79) u109 109),Z1958,(R Z3917 u126 126),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),Z2268,Z4047,(R u82 Z1012 82)⟩,⟨Z1235,(R Z2722 u181 181),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1331 82),(R u120 Z2897 120),(R u65 Z115 65)⟩,⟨(R u65 Z446 65),(R u98 Z1731 98),(R Z3200 u190 190),(R u65 Z446 65)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u120 Z2043 120),Z3946,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u82 Z1103 82),Z2435,Z4077,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1400,(R Z2959 u123 123),(R Z190 u66 66)⟩,⟨(R u15 Z519 15),(R u98 Z1827 98),(R u63 Z3274 63),(R u15 Z519 15)⟩,⟨(R u82 Z903 82),(R (R Z2111 u107 107) u109 109),(R Z3995 u107 107),(R u82 Z903 82)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u98 (R u82 Z2577 82) 98),Z4112,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1497 u95 95),(R u63 Z3024 63),(R Z296 u66 66)⟩,⟨(R (R Z617 u80 80) u92 92),(R Z1904 u109 109),Z3900,(R (R Z617 u80 80) u92 92)⟩,⟨(R u115 Z953 115),(R (R Z2195 u47 47) u171 171),Z4031,(R u115 Z953 115)⟩,⟨(R u120 Z1215 120),(R u120 (R u115 Z2679 115) 120),Z4150,(R u120 Z1215 120)⟩⟩,⟨⟨Z380,(R Z1548 u126 126),(R u63 Z3125 63),Z380⟩,⟨Z703,Z1986,Z3923,Z703⟩,⟨Z1037,(R (R (R u45 Z2297 45) u47 47) u173 173),Z4052,Z1037⟩,⟨Z1262,Z2733,Z1262,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1271,(R Z2749 u119 119),(R u65 Z24 65)⟩,⟨Z398,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u63 (R u45 Z3136 45) 63),Z398⟩,⟨(R Z718 u80 80),(R Z2005 u119 119),(R Z3929 u107 107),(R Z718 u80 80)⟩,⟨Z1057,(R u45 Z2332 45),Z4060,Z1057⟩⟩,⟨⟨(R u65 Z127 65),Z1356,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u65 Z127 65)⟩,⟨Z455,(R u98 Z1739 98),(R u63 Z3237 63),Z455⟩,⟨(R u16 (R u15 Z787 15) 16),(R u120 Z2051 120),Z3954,(R u16 (R u15 Z787 15) 16)⟩,⟨(R u82 Z1114 82),(R Z2482 u128 128),Z4086,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1469 u31 31) u157 157),Z2965,(R u65 Z231 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1839 98),Z3488,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),Z4014,(R u82 Z912 82)⟩,⟨Z1167,(R u115 Z2624 115),(R Z4119 u107 107),Z1167⟩⟩,⟨⟨(R u15 Z317 15),Z1507,Z3071,(R u15 Z317 15)⟩,⟨(R u15 Z630 15),(R u98 Z1942 98),Z3906,(R u15 Z630 15)⟩,⟨Z964,Z2233,Z4037,Z964⟩,⟨(R u120 Z1223 120),(R u120 Z2691 120),Z4165,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,(R u120 Z2782 120),(R u65 Z28 65)⟩,⟨(R Z403 u80 80),(R u34 (R u1 Z1669 1) 34),(R u63 (R u45 Z3140 45) 63),(R Z403 u80 80)⟩,⟨Z722,(R Z2010 u119 119),Z3937,Z722⟩,⟨Z1064,Z2343,Z4066,Z1064⟩⟩,⟨⟨Z139,(R (R Z1367 u31 31) u155 155),(R Z2933 u185 185),Z139⟩,⟨Z498,Z1746,(R u127 Z3255 127),Z498⟩,⟨(R u16 Z797 16),Z2055,(R Z3960 u126 126),(R u16 Z797 16)⟩,⟨Z1126,(R (R Z2487 u80 80) u128 128),Z4100,Z1126⟩⟩,⟨⟨(R u65 Z238 65),Z1478,Z3001,(R u65 Z238 65)⟩,⟨Z565,Z1852,Z3774,Z565⟩,⟨Z922,(R u98 Z2160 98),Z4019,Z922⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u115 Z2642 115) u119 119) u123 123),Z4134,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1527,(R Z3096 u188 188),Z333⟩,⟨Z652,(R u98 Z1949 98),Z3913,Z652⟩,⟨(R u82 Z1000 82),Z2265,Z4042,(R u82 Z1000 82)⟩,⟨(R u120 Z1227 120),Z2712,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1319 82),(R u63 Z2820 63),(R u65 Z32 65)⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1695 65) 98),Z3197,(R u65 Z437 65)⟩,⟨(R u16 (R u15 Z779 15) 16),(R u120 Z2040 120),Z3943,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1072,(R (R Z2380 u109 109) u126 126),Z4072,Z1072⟩⟩,⟨⟨Z184,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2943,Z184⟩,⟨(R Z510 u66 66),(R Z1794 u107 107),(R u63 Z3268 63),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3988,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1148,Z2539,Z4107,Z1148⟩⟩,⟨⟨Z282,(R Z1494 u95 95),(R Z3016 u126 126),Z282⟩,⟨(R Z613 u80 80),Z1894,Z3895,(R Z613 u80 80)⟩,⟨(R u115 Z950 115),Z2173,Z4025,(R u115 Z950 115)⟩,⟨(R u120 Z1212 120),Z2647,(R Z4140 u126 126),(R u120 Z1212 120)⟩⟩,⟨⟨(R Z347 u79 79),Z1534,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z347 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z1961,Z3918,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1021 u92 92),Z2269,Z4048,(R Z1021 u92 92)⟩,⟨Z1236,(R Z2724 u181 181),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1332 82),(R u120 Z2898 120),(R u65 Z116 65)⟩,⟨(R u65 Z447 65),(R u98 Z1732 98),(R Z3201 u190 190),(R u65 Z447 65)⟩,⟨(R u16 (R u15 Z783 15) 16),Z2044,Z3948,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u82 Z1107 82),(R (R Z2456 u47 47) u176 176),(R Z4078 u126 126),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1401,(R Z2960 u123 123),(R Z191 u66 66)⟩,⟨Z522,(R u98 Z1828 98),Z3317,Z522⟩,⟨(R u82 Z906 82),(R (R Z2112 u107 107) u109 109),(R Z3996 u107 107),(R u82 Z906 82)⟩,⟨(R (R Z1155 u31 31) u151 151),(R u98 (R u82 Z2583 82) 98),(R Z4113 u126 126),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z300,Z1498,(R u63 Z3025 63),Z300⟩,⟨Z618,(R u98 Z1932 98),Z3901,Z618⟩,⟨Z960,(R (R Z2196 u47 47) u171 171),Z4032,Z960⟩,⟨Z1216,(R u120 (R u115 Z2680 115) 120),(R Z4152 u126 126),Z1216⟩⟩,⟨⟨Z382,(R Z1551 u126 126),(R u63 Z3126 63),Z382⟩,⟨Z714,Z1989,Z3924,Z714⟩,⟨Z1038,(R (R (R u45 Z2299 45) u47 47) u173 173),Z4053,Z1038⟩,⟨Z1264,Z2734,Z1264,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1273,(R Z2750 u119 119),(R u65 Z25 65)⟩,⟨(R Z400 u80 80),(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),(R u63 Z3137 63),(R Z400 u80 80)⟩,⟨(R Z719 u80 80),(R Z2007 u119 119),Z3931,(R Z719 u80 80)⟩,⟨Z1058,(R u45 Z2333 45),Z4062,Z1058⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u31 31) u155 155),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u65 Z128 65)⟩,⟨Z486,(R u98 Z1740 98),(R u63 Z3238 63),Z486⟩,⟨(R u16 Z793 16),Z2052,Z3956,(R u16 Z793 16)⟩,⟨(R u82 Z1115 82),(R (R Z2484 u80 80) u128 128),Z4090,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1470 u31 31) u157 157),Z2966,(R u65 Z232 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1840 98),Z3496,(R (R Z561 u79 79) u107 107)⟩,⟨(R u82 Z914 82),(R u98 Z2154 98),(R Z4016 u126 126),(R u82 Z914 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u115 Z2630 115),(R Z4121 u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z320 15),Z1509,(R Z3092 u188 188),(R u15 Z320 15)⟩,⟨(R u15 Z632 15),(R u98 Z1943 98),(R Z3907 u107 107),(R u15 Z632 15)⟩,⟨(R u18 Z985 18),Z2242,Z4038,(R u18 Z985 18)⟩,⟨(R u120 Z1224 120),Z2693,(R Z4166 u126 126),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1282,(R u120 Z2783 120),(R u65 Z29 65)⟩,⟨(R Z404 u80 80),(R u98 (R u65 Z1689 65) 98),(R u127 Z3161 127),(R Z404 u80 80)⟩,⟨(R Z723 u80 80),Z2011,Z3938,(R Z723 u80 80)⟩,⟨Z1065,Z2368,Z4067,Z1065⟩⟩,⟨⟨Z172,(R (R Z1388 u92 92) u95 95),(R Z2934 u185 185),Z172⟩,⟨Z501,(R u115 Z1778 115),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z501⟩,⟨(R u18 (R u1 Z840 1) 18),(R u120 Z2056 120),Z3982,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,Z2488,(R Z4102 u126 126),Z1129⟩⟩,⟨⟨(R u65 Z239 65),Z1490,Z3007,(R u65 Z239 65)⟩,⟨Z593,(R u45 Z1866 45),Z3794,Z593⟩,⟨Z934,(R u98 Z2161 98),Z4021,Z934⟩,⟨Z1182,(R (R u115 Z2643 115) u119 119),Z4136,Z1182⟩⟩,⟨⟨Z336,Z1528,Z3111,Z336⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1950 98),Z3915,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),Z2266,Z4043,(R u82 Z1008 82)⟩,⟨(R u120 Z1228 120),Z2716,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1322 82),(R u63 Z2821 63),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),(R Z3198 u190 190),(R u65 Z441 65)⟩,⟨(R u16 (R u15 Z780 15) 16),Z2041,Z3944,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1074,(R u127 Z2416 127),Z4074,Z1074⟩⟩,⟨⟨Z185,(R (R Z1393 u95 95) u123 123),Z2947,Z185⟩,⟨Z512,Z1799,(R u63 Z3270 63),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R u45 Z2076 45),Z3992,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u34 (R u18 Z2551 18) 34),Z4109,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z287,(R Z1495 u95 95),(R Z3017 u126 126),Z287⟩,⟨(R (R Z614 u80 80) u92 92),(R Z1900 u109 109),Z3896,(R (R Z614 u80 80) u92 92)⟩,⟨Z951,(R (R Z2191 u47 47) u171 171),Z4027,Z951⟩,⟨Z1213,(R (R Z2670 u51 51) u56 56),Z4144,Z1213⟩⟩,⟨⟨(R Z348 u79 79),Z1538,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z348 u79 79)⟩,⟨Z671,Z1974,Z3921,Z671⟩,⟨Z1023,(R Z2270 u107 107),(R Z4049 u126 126),Z1023⟩,⟨Z1247,Z2731,Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1334 82),(R u120 Z2901 120),(R u65 Z117 65)⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R u63 Z3232 63),(R u65 Z449 65)⟩,⟨(R u16 (R u15 Z784 15) 16),(R u120 Z2045 120),Z3949,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u82 Z1108 82),Z2462,Z4080,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1403,(R Z2961 u123 123),(R u65 Z221 65)⟩,⟨(R u15 Z531 15),(R u98 Z1836 98),Z3318,(R u15 Z531 15)⟩,⟨(R u82 Z907 82),(R (R Z2116 u107 107) u109 109),Z4000,(R u82 Z907 82)⟩,⟨Z1156,(R u98 (R u82 Z2586 82) 98),(R Z4115 u107 107),Z1156⟩⟩,⟨⟨(R u15 Z308 15),(R Z1499 u95 95),(R u63 Z3030 63),(R u15 Z308 15)⟩,⟨(R u15 Z621 15),(R u98 Z1936 98),Z3902,(R u15 Z621 15)⟩,⟨(R u115 Z961 115),Z2223,(R Z4033 u126 126),(R u115 Z961 115)⟩,⟨(R u120 Z1217 120),(R u115 Z2681 115),Z4159,(R u120 Z1217 120)⟩⟩,⟨⟨Z389,Z1606,(R u63 (R u45 Z3127 45) 63),Z389⟩,⟨Z715,Z1993,Z3925,Z715⟩,⟨Z1051,(R (R (R u45 Z2300 45) u47 47) u173 173),(R Z4054 u107 107),Z1051⟩,⟨Z1265,Z2736,Z1265,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1274,(R Z2752 u119 119),(R u65 Z26 65)⟩,⟨(R Z401 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 (R u45 Z3138 45) 63),(R Z401 u80 80)⟩,⟨(R Z720 u80 80),(R Z2008 u119 119),Z3933,(R Z720 u80 80)⟩,⟨Z1059,(R u45 Z2339 45),Z4063,Z1059⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u31 31) u155 155),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u65 Z129 65)⟩,⟨Z495,(R u98 Z1742 98),(R u63 Z3241 63),Z495⟩,⟨(R u16 Z794 16),(R u120 Z2053 120),Z3958,(R u16 Z794 16)⟩,⟨(R u82 Z1119 82),(R (R Z2485 u80 80) u128 128),Z4094,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1471 u31 31) u157 157),Z2994,(R u65 Z233 65)⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1841 98),Z3613,(R (R Z563 u79 79) u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2157 98),Z4017,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u115 Z2636 115),(R Z4122 u107 107),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1510,(R Z3093 u188 188),Z330⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1944 98),Z3909,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u82 Z997 82),Z2261,(R Z4039 u107 107),(R u82 Z997 82)⟩,⟨Z1225,Z2700,(R Z4167 u126 126),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1285,(R u120 Z2795 120),(R u65 Z30 65)⟩,⟨(R Z405 u80 80),(R u98 (R u65 Z1692 65) 98),(R u127 Z3163 127),(R Z405 u80 80)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2020,(R Z3939 u126 126),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1069,Z2370,(R Z4068 u107 107),Z1069⟩⟩,⟨⟨Z173,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2935 u185 185),Z173⟩,⟨Z504,Z1779,(R u63 Z3265 63),Z504⟩,⟨(R u82 (R u65 Z859 65) 82),(R u120 Z2057 120),Z3984,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1139,(R Z2511 u51 51),(R Z4103 u107 107),Z1139⟩⟩,⟨⟨Z275,Z1491,(R Z3012 u126 126),Z275⟩,⟨Z606,Z1881,Z3866,Z606⟩,⟨Z948,(R u98 Z2163 98),Z4022,Z948⟩,⟨Z1210,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4138,Z1210⟩⟩,⟨⟨Z342,Z1529,(R (R Z3118 u123 123) u128 128),Z342⟩,⟨(R (R Z667 u79 79) u109 109),Z1955,Z3916,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),Z2267,Z4045,(R u82 Z1009 82)⟩,⟨Z1229,(R Z2721 u181 181),Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1323 82),(R u63 Z2826 63),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),(R u98 Z1730 98),(R Z3199 u190 190),(R u65 Z443 65)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2042,Z3945,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1075,(R (R (R Z2430 u79 79) u107 107) u109 109),Z4076,Z1075⟩⟩,⟨⟨Z186,Z1398,Z2956,Z186⟩,⟨(R u15 Z518 15),(R u98 Z1826 98),(R u63 Z3271 63),(R u15 Z518 15)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2100,Z3994,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u34 (R u18 Z2557 18) 34),Z4111,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z288,(R Z1496 u95 95),(R u63 Z3019 63),Z288⟩,⟨(R (R Z616 u80 80) u92 92),(R Z1903 u109 109),Z3899,(R (R Z616 u80 80) u92 92)⟩,⟨(R u115 Z952 115),(R (R Z2193 u47 47) u171 171),Z4029,(R u115 Z952 115)⟩,⟨Z1214,(R u120 (R u115 Z2678 115) 120),Z4148,Z1214⟩⟩,⟨⟨(R Z352 u79 79),Z1540,Z3124,(R Z352 u79 79)⟩,⟨(R u16 Z674 16),Z1985,Z3922,(R u16 Z674 16)⟩,⟨Z1025,(R Z2273 u107 107),Z4050,Z1025⟩,⟨Z1248,Z2732,Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1337 u92 92),(R u120 Z2904 120),(R u65 Z125 65)⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R u63 Z3233 63),(R u65 Z450 65)⟩,⟨(R u16 (R u15 Z785 15) 16),Z2046,(R Z3950 u107 107),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u82 Z1109 82),Z2463,(R Z4081 u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1404,(R Z2962 u123 123),(R u65 Z225 65)⟩,⟨Z541,(R u98 Z1837 98),Z3327,Z541⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z4008,(R u82 Z909 82)⟩,⟨Z1158,(R u98 (R u82 Z2587 82) 98),(R Z4116 u107 107),Z1158⟩⟩,⟨⟨(R u15 Z309 15),Z1500,(R u63 Z3031 63),(R u15 Z309 15)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1937 98),Z3903,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u115 Z962 115),Z2229,Z4035,(R u115 Z962 115)⟩,⟨(R u120 Z1218 120),(R u115 Z2682 115),Z4160,(R u120 Z1218 120)⟩⟩,⟨⟨Z391,(R (R Z1628 u31 31) u160 160),(R u63 Z3128 63),Z391⟩,⟨Z716,Z1995,Z3927,Z716⟩,⟨Z1052,(R (R (R u45 Z2302 45) u47 47) u173 173),Z4056,Z1052⟩,⟨Z1267,(R Z2747 u119 119),Z1267,Z1267⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
