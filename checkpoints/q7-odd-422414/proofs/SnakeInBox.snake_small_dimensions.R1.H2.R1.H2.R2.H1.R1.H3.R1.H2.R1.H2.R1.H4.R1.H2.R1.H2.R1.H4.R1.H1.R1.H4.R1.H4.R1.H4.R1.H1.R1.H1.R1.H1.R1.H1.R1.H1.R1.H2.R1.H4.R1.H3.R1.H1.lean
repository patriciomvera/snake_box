import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11216124826914660876304) (lf 123709890863261) (lf 3440987)) (node (lf 82209907429036952849072136) (lf 6912925767) (lf 108807751488355205353373736) (lf 9664503824)) (node (lf 1946378251) (lf 6510223433) (lf 7852679253) (lf 16107462768)) (node (lf 88859811120682653817520134) (lf 118761685827734) (lf 3178789) (lf 15369683030))) (node (node (lf 9597689991) (lf 30239992635415) (lf 15101296856) (lf 3457383)) (node (lf 5570256915) (lf 14027399367) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 1286173) (lf 1080978823225868432) (lf 16712016089) (lf 131953073193006)) (node (lf 1908905) (lf 66526426767385) (lf 3211569) (lf 126458870415456))) (node (node (lf 1138699) (lf 32439015923739) (lf 958565) (lf 3391859)) (node (lf 1677910023) (lf 58829979607051) (lf 132507057627309) (lf 117658213859356)) (node (lf 2214830097) (lf 120410953375891) (lf 1056881) (lf 12482797626)) (node (lf 129205167055019) (lf 136903761928345) (lf 3522875) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 1663171) (lf 127008828350631) (lf 3408255)) (node (lf 963870386017198214) (lf 15906513101) (lf 1990771) (lf 1335363)) (node (lf 10773348927599370633250) (lf 14564368533) (lf 3547567) (lf 1876035)) (node (lf 1360113478899417126) (lf 53332555817037) (lf 3457359) (lf 1360113478899417126)))) (node (node (node (lf 1597575) (lf 63225878454323) (lf 995415378645057692) (lf 3318163)) (node (lf 79724123619464) (lf 127008023060679) (lf 136904835915945) (lf 131951059927056)) (node (lf 50031738724379) (lf 7583965201) (lf 112434528969722038816768052) (lf 16644333688)) (node (lf 127005875364007) (lf 66526426882133) (lf 3309863) (lf 133055269191766))) (node (node (lf 10134610055) (lf 1396146124410372118) (lf 1859683) (lf 3342697)) (node (lf 12013723795) (lf 14564335817) (lf 130307900334251) (lf 126454038577176)) (node (lf 10537361549) (lf 63228026200147) (lf 1990843) (lf 12214362166)) (node (lf 58827026571307) (lf 123709622509769) (lf 3326259) (lf 136354475212896))) (node (node (lf 2885804043) (lf 1414162721943142426) (lf 2007269) (lf 3375481)) (node (lf 3691175955) (lf 1053954476615417994) (lf 1974385) (lf 15369207836)) (node (lf 6509830161) (lf 1744981) (lf 8657969249) (lf 123157785346106)) (node (lf 8633913991695749628042) (lf 1794139) (lf 3195205) (lf 133056611369066))) (node (node (lf 3154255887) (lf 1646787) (lf 127558852591782) (lf 3539327)) (node (lf 48930482233367) (lf 8707854109071898132620) (lf 1666395641519816786) (lf 14630469667)) (node (lf 1876141) (lf 1761367) (lf 3211543) (lf 15436636262)) (node (lf 96218677297294) (lf 6241869901) (lf 3195219) (lf 96218677297294)))) (node (node (node (lf 1335443) (lf 63225878437907) (lf 53332287299617) (lf 3473761)) (node (lf 114358941221000) (lf 1035937878814244998) (lf 8855486620552901755048) (lf 10200834072)) (node (lf 6107127819) (lf 132506252353741) (lf 2039929) (lf 13087653934)) (node (lf 8486322021408760414342) (lf 66526426882121) (lf 3309867) (lf 15369715802))) (node (node (lf 13355901063) (lf 1499305) (lf 133606435250403) (lf 3539307)) (node (lf 7748434236364146507923) (lf 14564270217) (lf 1941613) (lf 136349643374616)) (node (lf 2214813711) (lf 63228026183699) (lf 133056612221114) (lf 123157516910646)) (node (lf 58827026554891) (lf 119311441666201) (lf 3473719) (lf 15705350250))) (node (node (lf 5033517067) (lf 1417373) (lf 57731273252903) (lf 3219847)) (node (lf 5838921751) (lf 7315497035) (lf 13577380161132188794928) (lf 133051376877596)) (node (lf 319523) (lf 5704933397) (lf 3227907) (lf 128655343566906)) (node (lf 7315267629) (lf 1558296054712647754) (lf 3342661) (lf 136355683172466))) (node (node (lf 122891) (lf 1745097) (lf 62129454243913) (lf 10939924496)) (node (lf 10268893321) (lf 5033746447) (lf 16443662547) (lf 1876003)) (node (lf 56628003282983) (lf 1540279456911474758) (lf 3490077) (lf 16107724912)) (node (lf 11745411214) (lf 6510321741) (lf 3359063) (lf 11745411214)))) (node (node (node (lf 2617368583) (lf 1089973376620322978) (lf 12987084341976047943712) (lf 3162467)) (node (lf 1812127763) (lf 7047028807) (lf 59930565173323) (lf 102264782405656)) (node (lf 120407060603019) (lf 123709085524113) (lf 1693423836756607064) (lf 11677769774)) (node (lf 1384615) (lf 66526426865689) (lf 3457327) (lf 133055537627226))) (node (node (lf 40133852274697) (lf 2039977) (lf 1876069) (lf 3441009)) (node (lf 116558702747794) (lf 7181279307) (lf 7584194637) (lf 100066027552796)) (node (lf 157232310468622) (lf 120410953392339) (lf 208915800162396) (lf 128655075131446)) (node (lf 102816082665643) (lf 136903762026649) (lf 3391803) (lf 16242221170))) (node (node (lf 9887797121270329483274) (lf 614467) (lf 1612345298024710182) (lf 3441021)) (node (lf 118209782161559) (lf 7315628109) (lf 16175169768) (lf 12214255651)) (node (lf 1368227) (lf 14564368595) (lf 3350935) (lf 14362001475)) (node (lf 1417357) (lf 14832853203) (lf 3342667) (lf 1417357))) (node (node (lf 96216999387275) (lf 1026937276964864194) (lf 66528037642313) (lf 13087408144)) (node (lf 14563877001) (lf 183623408467982) (lf 16309182643) (lf 15436374118)) (node (lf 56628003266567) (lf 119311441649815) (lf 3440927) (lf 16644595832)) (node (lf 62125695688745) (lf 123709890978005) (lf 3490135) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 1008927827197329612) (lf 3473755)) (node (lf 114908697059469) (lf 5839052807) (lf 136905372803303) (lf 15369109520)) (node (lf 3959660571) (lf 7583965257) (lf 7852679221) (lf 16241279011)) (node (lf 100617059377319) (lf 118211594469526) (lf 3309861) (lf 126458199326806))) (node (node (lf 10134560903) (lf 170427993702438) (lf 15101296848) (lf 3506535)) (node (lf 5570453523) (lf 14564270279) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 51129505521691) (lf 1728595) (lf 136905574121688) (lf 133052584837166)) (node (lf 15637749897) (lf 123709622509781) (lf 3162419) (lf 128657893703776))) (node (node (lf 1006739467) (lf 172627285393450) (lf 1876195) (lf 3424627)) (node (lf 3691192343) (lf 99740291233316286277107722) (lf 1080994218402152620) (lf 119857237147676)) (node (lf 6509830173) (lf 133605092909203) (lf 1056865) (lf 13087752250)) (node (lf 129204361715851) (lf 8265118743802991411352) (lf 3350935) (lf 133056342933606))) (node (node (lf 1171471) (lf 1728707) (lf 127558852821190) (lf 3441023)) (node (lf 963870385950048390) (lf 14027432077) (lf 64329148555347) (lf 1597603)) (node (lf 1417379) (lf 16443482325) (lf 3383707) (lf 1597541)) (node (lf 1360113478899417102) (lf 6510321755) (lf 3490127) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 1843297) (lf 3375457)) (node (lf 936828446616682632) (lf 118210990497927) (lf 136905372803273) (lf 133050571571216)) (node (lf 3959644179) (lf 62127843418129) (lf 136905641320661) (lf 100067235512366)) (node (lf 127005875298439) (lf 53332287348809) (lf 3326247) (lf 136353804124246))) (node (node (lf 11208351879) (lf 12282388647) (lf 63229100089443) (lf 3391851)) (node (lf 14161207443) (lf 15638077641) (lf 15906726059) (lf 128653061865496)) (node (lf 14832345229) (lf 63228026216531) (lf 1925339) (lf 13087719478)) (node (lf 58827831877675) (lf 136904298930391) (lf 3359031) (lf 15435874405))) (node (node (lf 5033287691) (lf 1532075) (lf 1892455) (lf 3424633)) (node (lf 5838659603) (lf 1679437) (lf 62129454063665) (lf 126454307012636)) (node (lf 18143888220177) (lf 5973385299) (lf 3162371) (lf 12483076154)) (node (lf 1417261) (lf 51133398278171) (lf 3227973) (lf 136355146301546))) (node (node (lf 139279) (lf 1679555) (lf 127008761233574) (lf 83572547584016)) (node (lf 48929945346057) (lf 5436432455) (lf 1666395641519816754) (lf 14631067738)) (node (lf 125355869667490) (lf 48934106587207) (lf 3375385) (lf 15704342595)) (node (lf 11745444006) (lf 6241869853) (lf 3277139) (lf 11745444006)))) (node (node (node (lf 1597587) (lf 92484965266054652776169490) (lf 12987084341976316444752) (lf 3490145)) (node (lf 1204243) (lf 1646665) (lf 9150634525732254580904) (lf 10939990040)) (node (lf 6107389979) (lf 123709085556881) (lf 66528306077785) (lf 117659421818926)) (node (lf 3288670247) (lf 66526426882073) (lf 3326251) (lf 126458467762266))) (node (node (lf 13356032135) (lf 1499289) (lf 8634112179769926238370) (lf 3285391)) (node (lf 15944596496403) (lf 15638012041) (lf 7584194667) (lf 10469269532)) (node (lf 1812127759) (lf 102157552558725185994768402) (lf 7852630109) (lf 12214640694)) (node (lf 58827831861259) (lf 136903762043033) (lf 3506487) (lf 16107044965))) (node (node (lf 11476787339) (lf 12483657884) (lf 1612345848116297798) (lf 3375485)) (node (lf 84023517546404981246148614) (lf 6241787981) (lf 13577380161131920359472) (lf 136349911810076)) (node (lf 352291) (lf 6241853525) (lf 3260675) (lf 131953878499386)) (node (lf 7315234829) (lf 1558296054712647706) (lf 3211591) (lf 7315234829))) (node (node (lf 3154239495) (lf 1876169) (lf 62129454243881) (lf 95667175669776)) (node (lf 14563877015) (lf 183623811153990) (lf 134706483716307) (lf 1335397)) (node (lf 56628540153895) (lf 1540279456911474710) (lf 3522845) (lf 16241279043)) (node (lf 96218677297294) (lf 53332555702301) (lf 3408215) (lf 96218677297294)))) (node (node (node (lf 4764852231) (lf 1089973376418857106) (lf 106390194929469984315408416) (lf 3309923)) (node (lf 3422740499) (lf 5973352521) (lf 59930564976683) (lf 10201096216)) (node (lf 120409073868947) (lf 132505178546321) (lf 1693419988130267224) (lf 15369355310)) (node (lf 11342766217) (lf 66526963769417) (lf 3506479) (lf 136354072559706))) (node (node (lf 84122371432583) (lf 2039961) (lf 827491) (lf 3457393)) (node (lf 1237015) (lf 7181393995) (lf 7584194605) (lf 102265050841116)) (node (lf 157232310435854) (lf 133605092925651) (lf 208915800096860) (lf 131953610063926)) (node (lf 129204361732267) (lf 136904298930377) (lf 3440955) (lf 16643981413))) (node (node (lf 86321394720907) (lf 680003) (lf 128108608643271) (lf 3539325)) (node (lf 118209782145159) (lf 7315496973) (lf 16175169744) (lf 12215148598)) (node (lf 1400995) (lf 14832804051) (lf 3449251) (lf 14362894422)) (node (lf 1941677) (lf 990912328639266970) (lf 3359055) (lf 1941677))) (node (node (lf 96216999387271) (lf 1630279) (lf 66528037642281) (lf 117657408552976)) (node (lf 972861642219094152) (lf 1712209) (lf 1099011914909499570) (lf 15704342563)) (node (lf 56628540137479) (lf 118761685926086) (lf 3473695) (lf 119861129461846)) (node (lf 62125695688721) (lf 123709890977997) (lf 3539287) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 1008927827197329564) (lf 3490139)) (node (lf 114908697059465) (lf 6912794631) (lf 132506789404873) (lf 126453501706256)) (node (lf 6107144219) (lf 7584096337) (lf 8121131093) (lf 16241680498)) (node (lf 96218610196615) (lf 1777753) (lf 3326245) (lf 128657222615126))) (node (node (lf 11208302727) (lf 170427993702422) (lf 15101264080) (lf 3178857)) (node (lf 12013707411) (lf 15638012103) (lf 1630361895557480490) (lf 10201374744)) (node (lf 10478164982626875818004) (lf 50033618231379) (lf 1990891) (lf 136351119769646)) (node (lf 1400875) (lf 136903762043093) (lf 3277107) (lf 131956428636256))) (node (node (lf 2885787659) (lf 172627285393434) (lf 1908965) (lf 3342709)) (node (lf 5838675991) (lf 129207314784459) (lf 1067481769849749676) (lf 123155772080156)) (node (lf 2214797329) (lf 8043744303020015894674) (lf 8658034801) (lf 117660227125306)) (node (lf 8633913991695816810658) (lf 9150562459341049888920) (lf 3547567) (lf 136354877866086))) (node (node (lf 1140973579) (lf 1859779) (lf 127558852821158) (lf 3473791)) (node (lf 1253401) (lf 15906611405) (lf 64329148424243) (lf 14362001443)) (node (lf 1417385) (lf 14832803989) (lf 3244301) (lf 1876163)) (node (lf 1360113478899384334) (lf 53332555816989) (lf 3539279) (lf 1360113478899384334)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 53332555800657) (lf 3408225)) (node (lf 114358941237388) (lf 127008023044231) (lf 136905372803241) (lf 136349106503696)) (node (lf 6107127827) (lf 62128917192777) (lf 134706416615636) (lf 102266258800686)) (node (lf 6715398561535624495238) (lf 66526963769431) (lf 3162411) (lf 123159932829786))) (node (node (lf 13355835527) (lf 12282290327) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 12013756563) (lf 14027399305) (lf 15772442795) (lf 131951596797976)) (node (lf 990878240020267148) (lf 50033618214931) (lf 1925307) (lf 117659958689846)) (node (lf 32438747488267) (lf 123709622509721) (lf 3408183) (lf 15436914790))) (node (node (lf 2885902347) (lf 1532077) (lf 57731273482311) (lf 3449251)) (node (lf 3691175943) (lf 5436448843) (lf 13577380161132188991568) (lf 128653330300956)) (node (lf 53328528777241) (lf 6241820755) (lf 3187075) (lf 15369453626)) (node (lf 3288703019) (lf 51133398212635) (lf 3260741) (lf 133057014022256))) (node (node (lf 3154255887) (lf 1745091) (lf 1908841) (lf 85771570872336)) (node (lf 10330573015638421454868) (lf 5436432399) (lf 1666395641519685682) (lf 15033172003)) (node (lf 1368103) (lf 48934106587159) (lf 3244315) (lf 15705071722)) (node (lf 96218677297294) (lf 6510321749) (lf 3293523) (lf 96218677297294)))) (node (node (node (lf 873787397950750854) (lf 92487031301390908245950482) (lf 12987084341976316444704) (lf 3514795)) (node (lf 1543675923) (lf 5436416071) (lf 9150666052578913616040) (lf 95667712540696)) (node (lf 85232590957988797898440714) (lf 132505178579089) (lf 13872528070710125199448) (lf 119858445107246)) (node (lf 7046766631) (lf 66526963769429) (lf 3359023) (lf 128657491050586))) (node (node (lf 7305658333200028598407) (lf 2039991) (lf 8929260084949279064226) (lf 3375473)) (node (lf 29139004497941) (lf 1663051) (lf 7315742797) (lf 10940022812)) (node (lf 1288047087359016974) (lf 102158438002440724053245970) (lf 1711438234930479196) (lf 15369420854)) (node (lf 90067113590792198824411146) (lf 136904298930389) (lf 3522871) (lf 16108003440))) (node (node (lf 13624270987) (lf 1597507) (lf 1612345848116297766) (lf 3391869)) (node (lf 118207768879251) (lf 7315529805) (lf 132507057856721) (lf 11677319203)) (node (lf 417827) (lf 7852499029) (lf 3293443) (lf 133053390143546)) (node (lf 1417387) (lf 1558296054712582170) (lf 3195211) (lf 1417387))) (node (node (lf 122887) (lf 1745101) (lf 66527500755017) (lf 100065222246416)) (node (lf 119307280490633) (lf 183623811153934) (lf 16309313747) (lf 1876131)) (node (lf 30239724199943) (lf 1540279456911376406) (lf 3359007) (lf 16241942642)) (node (lf 62125695688749) (lf 6510321693) (lf 3424599) (lf 62125695688749)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 123709890961617) (lf 3342691)) (node (lf 5570224147) (lf 7047094345) (lf 58830516477995) (lf 13087473688)) (node (lf 981886983818403986) (lf 132506252353681) (lf 1693423836756508760) (lf 126455514972206)) (node (lf 15637749927) (lf 53332287234073) (lf 3522863) (lf 15033213024))) (node (node (lf 900812294115631238) (lf 136351657033880) (lf 860261) (lf 3482023)) (node (lf 1677910035) (lf 6107521035) (lf 132507057873101) (lf 10469531676)) (node (lf 157231907782670) (lf 118211795902611) (lf 3129472) (lf 133053121708086)) (node (lf 129204227498123) (lf 123709622395033) (lf 3473723) (lf 16644874360))) (node (node (lf 95117487743115) (lf 811075) (lf 128108608643239) (lf 3359103)) (node (lf 819738705199775878) (lf 14027432139) (lf 16175136976) (lf 12482723875)) (node (lf 1466531) (lf 14832836821) (lf 3482023) (lf 14631329882)) (node (lf 15906218125) (lf 1810525) (lf 3408207) (lf 15906218125))) (node (node (lf 79174434898054) (lf 5839069255) (lf 108807456308923179341512744) (lf 119856431841296)) (node (lf 1269787) (lf 6510223437) (lf 2007157) (lf 15704809578)) (node (lf 88858040197222780681601030) (lf 972895731106496662) (lf 3490079) (lf 123159664394326)) (node (lf 62125695639569) (lf 123709890977949) (lf 3359067) (lf 62125695639569))))) (node (node (node (node (lf 1335431) (lf 63225610018867) (lf 1008927827197264028) (lf 3539291)) (node (lf 114908697043081) (lf 98531217821732469624815622) (lf 132506789404841) (lf 128652524994576)) (node (lf 50029725442067) (lf 6510223377) (lf 8121131061) (lf 16643981347)) (node (lf 127005338443943) (lf 53332287348821) (lf 3211559) (lf 131955757547606))) (node (node (lf 13355786375) (lf 170427993604118) (lf 123709823844560) (lf 3309929)) (node (lf 10403111059) (lf 13490512009) (lf 15906726115) (lf 15369175064)) (node (lf 10478164982626875817996) (lf 63227757764691) (lf 1990875) (lf 102266795671606)) (node (lf 32438747504683) (lf 119311441764505) (lf 3309875) (lf 133055940280416))) (node (node (lf 1812062219) (lf 172627285327898) (lf 1941733) (lf 3252619)) (node (lf 47832447000599) (lf 981896882577490058) (lf 1080994217999302828) (lf 10469810204)) (node (lf 6509830169) (lf 8929206032956583854226) (lf 8658034785) (lf 119859250413626)) (node (lf 8633913990596238000266) (lf 9150593986187708924056) (lf 3178821) (lf 131957099724906))) (node (node (lf 1140973575) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3506559)) (node (lf 48929945346069) (lf 14832738445) (lf 63228563054643) (lf 14362632278)) (node (lf 1876137) (lf 9003002018649834406036) (lf 3522833) (lf 15435874371)) (node (lf 1360112928808026126) (lf 6241869909) (lf 3162451) (lf 1360112928808026126)))) (node (node (node (lf 1597579) (lf 63225610002451) (lf 53332555800609) (lf 3440993)) (node (lf 114358941237384) (lf 963880284776317062) (lf 132506789159081) (lf 85772107743256)) (node (lf 3959644171) (lf 62128917192721) (lf 136355885383892) (lf 11677491246)) (node (lf 8486285992611741450374) (lf 53332287348761) (lf 3244331) (lf 14630559834))) (node (node (lf 11208417415) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 14161436819) (lf 15638143177) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 2214813719) (lf 63227757748243) (lf 1794235) (lf 119858981978166)) (node (lf 58827831894059) (lf 136903762043081) (lf 3424567) (lf 15704342629))) (node (node (lf 5033385995) (lf 1532061) (lf 57731273482279) (lf 3187075)) (node (lf 5838659591) (lf 6241755211) (lf 13577380161132188991536) (lf 131951865233436)) (node (lf 53328528744465) (lf 7852433491) (lf 3195139) (lf 126456320278586)) (node (lf 7315234859) (lf 50033349713947) (lf 3293509) (lf 136355548954736))) (node (node (lf 3154239499) (lf 1679561) (lf 66528037642343) (lf 9663963152)) (node (lf 10330573015638421454856) (lf 5436399631) (lf 1666395090623021106) (lf 15033720928)) (node (lf 30239724216359) (lf 48934106488855) (lf 3391773) (lf 16107044931)) (node (lf 11745443982) (lf 53332555767837) (lf 3342675) (lf 11745443982)))) (node (node (node (lf 1543626759) (lf 837769598262853778) (lf 12987084341976316379168) (lf 3539297)) (node (lf 3422724115) (lf 5973286983) (lf 1925227) (lf 100065759117336)) (node (lf 120407060603027) (lf 132506252353737) (lf 1693423836756607080) (lf 123156980039726)) (node (lf 7046832169) (lf 53332287332377) (lf 3440943) (lf 131956025983066))) (node (node (lf 22541666230281) (lf 1384601) (lf 8929278099347788546210) (lf 3408241)) (node (lf 86321931657363) (lf 6107537483) (lf 7315742765) (lf 95667980976156)) (node (lf 157232310468630) (lf 102158438020455122562727954) (lf 208915800162412) (lf 126456051843126)) (node (lf 90068884532266470469812234) (lf 123709622493337) (lf 3359035) (lf 16241279077))) (node (node (lf 7453250302387237781643) (lf 581699) (lf 1612345848116068390) (lf 3416479)) (node (lf 118207768879239) (lf 5436448781) (lf 132506990739664) (lf 11678277678)) (node (lf 811043) (lf 7852433429) (lf 3326211) (lf 136351925076026)) (node (lf 15906218155) (lf 1558295504352788506) (lf 3244363) (lf 15906218155))) (node (node (lf 385039) (lf 1876181) (lf 66527500754985) (lf 102264245534736)) (node (lf 14563877013) (lf 183623811121166) (lf 16309313715) (lf 15435874339)) (node (lf 56628540203047) (lf 1540278906820018198) (lf 3408159) (lf 16643981379)) (node (lf 26941189333009) (lf 6241755165) (lf 3473751) (lf 26941189333009)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 123709823844560) (lf 3424615)) (node (lf 3422773267) (lf 7047159881) (lf 1630362445917470794) (lf 117657945423896)) (node (lf 981886983818403978) (lf 1080987069898653896) (lf 16712114393) (lf 128654538260526)) (node (lf 1384585) (lf 66526963769369) (lf 3178801) (lf 15369764960))) (node (node (lf 900812294652502150) (lf 1531963) (lf 893029) (lf 3506545)) (node (lf 47830433718291) (lf 7181262859) (lf 132507057873069) (lf 13087506460)) (node (lf 2214830105) (lf 133605361377491) (lf 1056889) (lf 136351656640566)) (node (lf 102816082649227) (lf 136904298930329) (lf 3506491) (lf 128658296356966))) (node (node (lf 112710479126669) (lf 1630403) (lf 128108608413863) (lf 3383707)) (node (lf 963870386017198226) (lf 14832771277) (lf 132506990739664) (lf 12483584058)) (node (lf 1859747) (lf 16443449557) (lf 3514795) (lf 15033983072)) (node (lf 1433647) (lf 53332555817045) (lf 3440975) (lf 1433647))) (node (node (lf 95667109314694) (lf 6912811079) (lf 108807751456828358694338600) (lf 123154966773776)) (node (lf 1946378259) (lf 7583965261) (lf 8121131123) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 118761685926038) (lf 3522847) (lf 14362124374)) (node (lf 11215841098488869093392) (lf 123709890928797) (lf 3391835) (lf 11215841098488869093392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114a19fc33f06f5 0x11523e9c25704ba 0x9e23eac15102ae 0x197c2ba47d78552) (w 0x1f6632685968aeb 0x1f6e3d0846f0f51 0x1f3c3d2839f0d59 0x1f7e08981368fbb)) (q (w 0x18e23f0c64d0c95 0x1d2231cc64b0c9a 0xec413c47e38226 0x165632f85948763) (w 0x1064325864d0c1d 0x192e23785148c1f 0x1f963c981130e9d 0x4ec3f3c5750c15))) (q (q (w 0x158c32e853c8fd3 0x1fae32f86488ac7 0x182c3f6c65f0cb9 0x1fc620c87ef8a7a) (w 0x18822dbc65f0b6d 0x1fd622c87f38aba 0x14f43f6c7ed0c91 0x16ae3f585aa8fef)) (q (w 0x18d23fcc19d0929 0x15842bf47fb8cbe 0x1ff60bb81e08aff 0x14f22cac5950c69) (w 0x15f42af87ff8cce 0x14f42b086689003 0x166431e857a9007 0x201e0898138900b)))) (q (q (q (w 0x168a404c1af03c5 0x58410a85810c9e 0xa9422f84928b47 0x14fc28385369017) (w 0x137417084d8901b 0x7e423d84ce901f 0x96012803e9023 0x204e15082a90701)) (q (w 0x11bc28e8639099d 0x183231cc53f0966 0x5240ac6550cae 0x184a40bc75b0dce) (w 0x18f42f048198c2a 0x207612082289037 0x178a40fc3170849 0x156c2d745e38c2a))) (q (q (w 0x20863f384168ab7 0x182c2fec65f0bf9 0x20962af85be9047 0x15dc413c6570b71) (w 0x209641286049053 0x1bae3ae86eb0029 0x52415c5fd0ca5 0x52377c6ef0ebe)) (q (w 0x174236fc7430dbe 0x1614133882d8ab2 0x198e331853c905f 0xec2401c8030b69) (w 0x6240f543b1874e 0x20ce2ae85989063 0x47608f800b0239 0x47e13c86f50029))))) (q (q (q (q (w 0x89c37ac55f0b65 0x19342fa48358afa 0x17c632f85f08beb 0x5241bc55b0af1) (w 0x199236dc72b0db6 0x166629e85990c7a 0x15842ce483983ca 0x20ee0c4822e8b3b)) (q (w 0x1cc4396838d0e7d 0x20fe32b8654907b 0x166a420c55f0af9 0x157e2be81e50abe) (w 0x166e3c086e702d5 0x1612373c5c704cd 0xe0a2acc1610ab2 0x16b22c2c25f04c6))) (q (q (w 0x21161228843904e 0x197c2ed48478452 0x17fa425c60b1093 0x17ce2f9884d8cae) (w 0x206c2bd484f87a6 0x1e0a429c2f710a3 0x1ea242ac7870906 0x16ba42bc5430a7e)) (q (w 0x150435645af8fb2 0x1f0c19587928fb3 0x97c132846a90b3 0x2176237845690b7) (w 0x217e36b87110029 0xdfa430c1bf03dd 0x63a431c3a7067a 0xaac249418f82b2)))) (q (q (q (w 0x1b2a432c4db09b2 0x199a433c74f0206 0x15f62be86678c2a 0x1372434c8010275) (w 0x21b6154886b855e 0x1c92437c55d0c75 0x1e32438c713071a 0x131a439c6c507d6)) (q (w 0x91a263c44705c2 0x59411e4875835e 0x190e326864290ef 0x131243cc4b109b1) (w 0x68426e84d905c2 0x98c1be487b82ce 0x5dc3c9487d84be 0x195c2d6487f8e5e))) (q (q (w 0x220e22384c49103 0x152a2d7c5af03cd 0x42c088858c9e 0x6a40d8888782c2) (w 0x222e1cf85189113 0x79a320c6570c81 0x152c000488d835e 0x20fc31b454b8a9a)) (q (w 0x18de27f84ec8a9b 0x223e11385ab0a39 0x22463ab81af0e49 0x11622b0c5610b81) (w 0x110c21a45c182ee 0x16dc329443582be 0x22561fa85349127 0x176a2aec55d0b61)))))) (q (q (q (q (q (w 0x210c11147fb8ff6 0x225e10684ee9087 0x16f4317c63d0c5d 0x226e0ea81ee9133) (w 0x9122aec55d0c41 0x6bc2514621841a 0x128c44c8246913b 0x18ae32b862a9133)) (q (w 0x78a44fc5610485 0x12c426b45958b2a 0x179e32785e69143 0xac404848a38b8e) (w 0x229e259853a914b 0x187a454c4b309a1 0xfec13c461f8c9a 0xbc01983828c9b))) (q (q (w 0x22b61ae82789157 0x9e22edc7eb0bb5 0x9e23f5c3a30752 0x22042ff48af8776) (w 0x22c61ad82789103 0x1932286c50d0a45 0xe4c28c464d87f2 0x115c2ae82269167)) (q (w 0x11b427e85228abb 0x148c0d08490916b 0x22e631784a2916f 0x78a227c44f099d) (w 0x131a45dc5bd1066 0x6640c744c783b6 0x5245fc22f117b 0x171a349c69d0d26)))) (q (q (q (w 0x171e1338001110a 0x2216102820b110d 0xdfc460c35b0841 0x231618b82789187) (w 0x231e29184490a19 0x232621282df0841 0x232e1378275078a 0x1082417c82f02c1)) (q (w 0x1b02466c4230552 0x10ca467c77b0212 0x9d420344338886 0xc3c20c4405880a) (w 0x234630a863e880f 0x4dc3f3c7e70829 0x2356062813691a7 0x15da46bc4610869))) (q (q (w 0xc4c21148d98cae 0x14f43f6851891b7 0x105246ec4ff0fdb 0x213433048df8fde) (w 0x238e29e83d111c3 0x892472c54307c6 0xcac10683d31102 0xadc15e85c69103)) (q (w 0xaac150846891cf 0x23ae414824691d3 0x1312476c10311aa 0x90427744c585ca) (w 0x212c20948ef894a 0x127a425c30505ea 0xa9c01f48f18966 0x23ce0cf82a7804e))))) (q (q (q (q (w 0x17fa47ac48309b9 0xf543ef85ff91b2 0xc942e348d98226 0x199429e48f7865a) (w 0x9e247cc63d0ccb 0x22ba47dc3bd076e 0xc4446248af876a 0xaec08283d4918b)) (q (w 0x1364260827891fb 0x40c09b48ff90da 0xe7c307851c9203 0x504347460f88de) (w 0x8401f49038cd6 0xf52482c091011a 0x208c20a490787c6 0x15f409c482387a6))) (q (q (w 0x242603b857d8a7a 0x184a485c19f0079 0xc34266461391a2 0xc1420b430d88e2) (w 0x200e401822491a3 0x89437ac6f50bf1 0x243e47c85e0921b 0x200409b491185f2)) (q (w 0x20de41b82249227 0x133248ac06b10d1 0xc0420c4917860a 0x246e1cf84149233) (w 0x195c48ec6610a79 0x14dc490c655123f 0x24960a386949247 0x199e29e86670bf1)))) (q (q (q (w 0xfd446f492786ea 0x24ae1f188de9253 0x195632a86570cc1 0x99a330c9210a69) (w 0x34449345d18ba2 0x17e630a85f8925b 0x195629e86550a75 0x19a2497c2fb05e5)) (q (w 0x24c629e82490ac2 0x16d2499c29106f5 0xc41bf45b58b8a 0x24ce499803186f6) (w 0x133431dc8f90c75 0x24d63fb864a91f3 0x4da49bc28106e1 0x1fdc28e493981a2))) (q (q (w 0x24f623784529277 0x24fe244819908c9 0x14d22e5c5cb04cd 0xa3a2a6c4cd0a9a) (w 0x250623184650066 0x1fe623187f908d5 0x91c2dcc91f0b71 0x250e2418522923f)) (q (w 0x105a4a2c7ef0825 0x35449249478c16 0x1b5e38886d7002a 0x1a524a4c3ab1265) (w 0x105c4a5c1470476 0x14f432e865f0c16 0xbec211465d87c6 0x253603586728cbf))))))) (q (q (q (q (q (q (w 0xefc1ba80c50d29 0x44c1ea494f870a 0x109e17d842692a3 0x162a2e7c5cf04cd) (w 0x12022c5c267105a 0x6562298459032a 0x4e2416c7ef082d 0x17862f0863d0af6)) (q (w 0x181231ec8a304cd 0x34411246058c2a 0x254e1d189329147 0x20b24aac5b90489) (w 0x243c179495787c6 0x14f447083d292b3 0x10924adc10911c3 0xbca4aec42306ba))) (q (q (w 0x256c386495f8502 0x258e035813892c3 0x9221ac2650869 0x97c46b40258336) (w 0x10ce0af84328337 0x63210dc15d0435 0x98c1a2418d82b2 0x10de0af8436868b)) (q (w 0xd1a147c25f051d 0x56c0e2434784c6 0x71e0ad81c6838b 0x642163c261058d) (w 0x1114405419182b2 0xa4612f82909017 0x85a10cc15d0431 0x1124287421782ba)))) (q (q (q (w 0x7260ad81c88a1f 0x1242164c2610591 0x111424a4491888a 0x130e22384c2892b) (w 0x192a249c4450925 0x10f423e464b8a8a 0xa1e12b828688fb 0x6da161c2590585)) (q (w 0x10f423f41b782a6 0x120621e848088ff 0x852284c4410a11 0x554109421582aa) (w 0x5f60a8817c8427 0xcca19bc25b066d 0x96c19a433384b6 0x6d60a981b4866b))) (q (q (w 0x5fa0c0c1510301 0x55c217417f82a2 0x10b60ab842c885f 0x222a431c0d510c5) (w 0x1514408488b8a8e 0x101e2a484069023 0x212a2d1c1550b45 0xffc210484b8a92)) (q (w 0x22260a9888891af 0x23da473c25911cd 0x151c30748f784b6 0x15562aa80008c1f) (w 0x22abc5570001 0x1544000454f8a9e 0x62a980008aa3 0x5822a9c58102c1))))) (q (q (q (q (w 0x172413341618b06 0x99e2e682668b03 0x15ba29ec6690a79 0x18542b8456f8cae) (w 0x159e2e285668ae3 0x18622b9c5c50ae5 0x193c2c645838c9e 0x171632885d48b1b)) (q (w 0x153a2e4c6510bd1 0x19442c0454f8ca2 0x154632385508b03 0x22e5c6470b95) (w 0x18cc13340018c66 0x173630485ec84cf 0x173a2aac6090aa9 0x170c2c945cf8c12))) (q (q (w 0x16a62e185a88b27 0x522abc5c30aad 0x57c00a415982b2 0x56e0ad801482bf) (w 0x520aec15d0029 0x1b8400a416382c6 0x175637980148b87 0x522f4c6f90029)) (q (w 0x1c0400a45ed8e0a 0x185635a80148c13 0x5230cc7090029 0x19c400a46338dfa) (w 0x1e003816a802b 0x5aa006c00d02d5 0x1b8c0b540118022 0x10be12e842e82d7)))) (q (q (q (w 0x10ba216c25d0859 0x10ec216442f8876 0x191e1328432885b 0x202a21bc443086d) (w 0x9940af464f833a 0x95612a85c282bf 0x5aa2e1c7630ba9 0x1da42f4416b8eca)) (q (w 0x17a63ba85ec8bab 0x18522f6c7710c11 0x1de430c46098d7e 0x18663b686328c2b) (w 0x23b200ac6790029 0x150c4954633827e 0x195e2a189568ca3 0xf5c1bb813305f1))) (q (q (w 0x199442685f51036 0x257a334c91d0cc6 0x199440d86718576 0x1b8625984cc8d6b) (w 0x1b8e292871f08de 0x2552379c84d0bb9 0x80c1ff86b70212 0x1bf632f86e28df3)) (q (w 0x1372380c2fb0ce1 0x136c44181650926 0x1bf439087010e0b 0x1be4332881b10de) (w 0x1c4438d82790e4a 0x1c34292871f0e2a 0x91237cc71d0e26 0xffc35b86fd8212)))))) (q (q (q (q (q (w 0x206c4138701083e 0x1be41da8665123a 0x1c6c13c871d0e26 0x149438f87150e22) (w 0x9e44a9870d0406 0x10cc29484fb0e36 0x89237cc5250e22 0x1adc0638109108a)) (q (w 0xd9c1bf83ff0e26 0x85c34a80a50152 0xed411a823b0e16 0x1c3437c853f0e4a) (w 0x10cc27d85290406 0x1c54388871b04f2 0x206c38040a58a4a 0x1c7438a87130cca))) (q (q (w 0x1c94499841f0a7e 0x2941af850b06c6 0x1c7c388871b04f2 0xd6446040a58a4a) (w 0x1c4438d8279014a 0x1c0ae40a58a4e 0x1b8c3904367801a 0x100421182fb0622)) (q (w 0x21bc41386fd0d6e 0x1c341018665123a 0x1c4421984fb0a52 0x1c742928715014a) (w 0x1be615d83d68dc7 0x42435b47098226 0x1d8e1ee840107a6 0x1c7c3ff86050e11)))) (q (q (q (w 0x14a438683230a4a 0x1b8e38a87250dc6 0x1004380c7010845 0x206c41386fd0d6e) (w 0xeac3898665123a 0x14a4101870d1192 0x1c44219871d09f6 0x149438f8715014a)) (q (w 0x213448e44338dc6 0x211615d88e29017 0xc8c188841f07ba 0x1c7c052871b116e) (w 0x22fc38548b78a4a 0x1ffc2fc8373018e 0x1a5400280ab015e 0xeac1df8713068a))) (q (q (w 0x10cc19188b7070a 0x1c5405282750dc6 0x10ce17284da868b 0x1c8418884230622) (w 0xaec46c46e38a82 0x2943718344916f 0x11d423b882e868b 0x29413a850e8dc7)) (q (w 0x1ad438948c1868a 0x1ad620f82fb1266 0x85419a85cd0b4d 0x173649085388b4f) (w 0x1c4435a88e387ba 0x149438f87150e3a 0x14e235ac34509fa 0x206c38088ed87ba))))) (q (q (q (q (w 0x1c4c2b186650ca6 0x1c7446086b50756 0x13f4292871f0e2a 0x2ac45f46b5868a) (w 0x18ec2684701800a 0xd1427886b48c77 0x230629f87248d6b 0x294460851f1191)) (q (w 0x29629383450d6a 0xd1618885410e41 0x1ad63ff860511f9 0x1c84478862f0cc9) (w 0x202c1ea48c18e3e 0xffc35b81091257 0x257e15d870d07ba 0x42429d882b07a9))) (q (q (w 0x9ec3fc482b87d6 0x23042f1842905e6 0x22bc4b2c71b0ffe 0x20ac35b865f11ae) (w 0xaec38687210966 0x14a4293871512be 0x294388871b04f2 0x250a32fc5250e3e)) (q (w 0x9f42e349678a16 0x253417a49698506 0x178c21182fb063a 0xaec4af865f0ffe) (w 0x1c6c13c85250e3e 0x149c38a85290e22 0x25361f588fc8cbf 0xbd235ac3eb0d69)))) (q (q (q (w 0x100446d495f921e 0x25b62ab85ee92d7 0x34008800710bd 0x25be0b6846890bf) (w 0xaec2f1806b05e9 0xbec18986730ffe 0x178417a49718e3e 0x23522f0c06b0612)) (q (w 0xaec38f48d5820a 0x12cc32a49738a4a 0x25d638f87210cab 0x4241ee89731255) (w 0x14a438684010d6e 0xaec4b2492b8cbe 0x197c05282fb0622 0x24ac21185250e3e))) (q (q (w 0x14944b8865e9257 0x12cc15d882a92cb 0x1adc47a872112e3 0x259438f84230802) (w 0x1494294870d1256 0x18ea32fc65f014a 0xc8c1b9463b8966 0x259629387149257)) (q (w 0xed44b3465f8cbe 0x14fc390872512e7 0x1c6c38882790a82 0x1c924bbc65f014a) (w 0x1504390853f11ea 0x197c4bb8345014a 0xf44302863e814b 0x188a1a2c2bb099a)))))))) (q (q (q (q (q (q (q (w 0xa0422983d10c0a 0x188e38f842b0576 0x18fe38d823910bd 0x253232fc4ff0b99) (w 0x206c17c4979909a 0x1c941ee865e92f7 0x25824bec0a50e46 0xbec1a2497f8656)) (q (w 0x1c7c21284b307ba 0xf74390897f0a5a 0x188a1a2c32b0d6e 0x250c38e89610a5a) (w 0xf74389832b068a 0xfe438a83ff0d6e 0x148c23680a50e46 0x9e41ae836312fa))) (q (q (w 0xf4a1a2c7110e36 0x188e29c86fd09ca 0x24743298827109a 0x258638681090ac6) (w 0x1fee26687fb05e5 0xaec3fd82fb0849 0x2584296871f0966 0x1adc05287230e42)) (q (w 0xdec13d852308da 0x1fec4a189488ff7 0xffc1ad83dd068a 0xd8c4be83f90e2a) (w 0x1c4438d827906ba 0x1fee05d8380868b 0xdca4b0c6530a6d 0x3143ff897d8bf2)))) (q (q (q (w 0x239a4bfc695070a 0x189a4c0c28304fa 0x3141b949838b9e 0x15f6082857c930b) (w 0x244a4c3c4b31245 0x25624c4c0c5027e 0xd1421049598576 0x9f405f88e69317)) (q (w 0x12e441740bf8506 0x192428e44bb8976 0x29446e8722931b 0x262c4c7c3850e4a) (w 0x262608189889317 0xdfa4c8c5610df9 0xed421049938646 0x1c4438d8279132b))) (q (q (w 0x13621a2c98b068a 0x8b41bf498b897e 0xfac0848622932f 0x4141f583d28c47) (w 0x266e46483449333 0xd1c380c0af0e01 0x267e0168382933b 0xa1a4c7c98f1335)) (q (w 0x1c6c42f49a18ba6 0x18f631e833490bf 0xdc41e882eb0825 0x1ffc2fa884d1032) (w 0xa1a4d1c663123a 0xc144a249a58036 0x269e19589a2928b 0xf5417a8131082d))))) (q (q (q (q (w 0x1ffc42685e31032 0x1c7c4d4c2bb123a 0xaec4a849ab8a4a 0x26be48e884d135b) (w 0xbd417985d31349 0x26961cd840d0b02 0x14d24d8c2fb09b5 0xf8c32f49b38966)) (q (w 0xc8c1bd49b58e4a 0xd1a4dbc3d104f6 0x26e61c0837b0156 0x118a4ddc4ff0a71) (w 0x1c7a4dec289090a 0x26ac39149bf8a4a 0xcd24d5c305136a 0xf54133810d0bd6))) (q (q (w 0x24744d4884d05fa 0x1c3c38c82bb108a 0xe6c1c68395137e 0x149439149a98e46) (w 0x1c944da89a89383 0x136c15584d89353 0x271617584529387 0x18f4258834f0a69)) (q (w 0x104c050830105fa 0x213441f881907aa 0xaec422891d0ffe 0x1c3c38c89c10e3e) (w 0x26d44e049c786d2 0x145423684de9393 0xc0417e863d069e 0xf5420980a105f6)))) (q (q (q (w 0x1ffc3f0884d1032 0xaec4228663123a 0xda44e389c90e3e 0x26d4392870f0e32) (w 0x26ae4d587211352 0xa0c1ba801705f1 0x1294140842e938f 0x152c023804d05f2)) (q (w 0x173c373861b138e 0xf54209830105fa 0x213431585e31032 0x198c48e87ff0bea) (w 0xc944e0871f0576 0x268e38989a3065a 0x1b5438787191356 0x26a61f189a9136a))) (q (q (w 0x26ae16982cf05e5 0xbcc02580170aad 0x259439149b585ee 0x27064d4872511ba) (w 0x28c199487190e2 0xb0a051c4eb09d2 0x271e17b82f30096 0x1b5e36b80d71249)) (q (w 0x2694216849912c1 0xfc42e7861b06d2 0xe6c1ca870f0e32 0x10ac295871e8933) (w 0x190c2f180a30932 0x179c33187ff0ac6 0x1c641f884ff0dce 0xe6c1b487150e1e)))))) (q (q (q (q (q (w 0x21c439289c1072a 0xb3c24f44999352 0x1264391487185b2 0x12664d487150a4e) (w 0x1c8a492c52b0e29 0x1c5424c85270cbe 0x152a24cc7251352 0x13fc4d949618082)) (q (w 0x11ac1528464934b 0xa3614683809353 0x108a410c821026d 0x12cc29b49b3918a) (w 0x263c47188cc9383 0x1c5c392872309fe 0x263e29288e38932 0x1c44462886b0849))) (q (q (w 0x238c05282710e36 0x25d2435c4990e2e 0x2332435c86b131e 0x238c052886b07ba) (w 0x239a24cc4990e2e 0xddc1e8810d019e 0x12e4266486b87a6 0xe8c21044b985fe)) (q (w 0xc441a248e39366 0x26e24bac41f062e 0x26e24c7c2710542 0x13724e4c2710512) (w 0x2ec4c949cb890a 0x15dc42689989327 0x273e038813c939b 0x20b2428c85105e9)))) (q (q (q (w 0x260c23f49d1860a 0x65c14f83ed07e2 0x133426884170832 0x19943ff886f1032) (w 0x260e299849e88ff 0x119423180330319 0x86e10d822e93a7 0x9e24eac48b04f1)) (q (w 0x25021d2c3af074a 0x9e21d7c4630546 0x14321dcc3c10772 0x120c4a183c186c6) (w 0xd7416f87d693af 0x9c4245850c8faf 0x276e25e84d693b3 0x11944e98339132d))) (q (q (w 0x276449f850d1282 0x252c23f49978906 0x112c288870f0e32 0x204075813a93bb) (w 0xc1425989dc93bf 0x1c6c38889970e42 0xbec47a49978932 0x12642b1860b0832)) (q (w 0xebc1d98695028e 0x265c1c284990906 0x265e38f8711086e 0x12cc23f894b0931) (w 0x112c4cb8721060a 0x1264288870f0e32 0x12c429b447f8e3e 0x265e29184fd09b2))))) (q (q (q (q (w 0x21a448982f111dd 0x18ac33186430856 0x258437348ef923a 0x84416588ef0dae) (w 0x13a427782790a02 0xe0419183390176 0xa1413f871306f6 0x11b4229827b0502)) (q (w 0x14bc4ec870d132e 0x1c3c38c871b0e22 0x194c21584990daa 0x198c321861f0ac6) (w 0x1c8c38b847f0e3a 0x82427542118e3e 0x164c2ac81b50a06 0x14d22c9c6d50e32))) (q (q (w 0x164c2e883ed0a02 0x133426881cd08e6 0xafc15c830d0942 0x1c8446083050966) (w 0x18d4215870f0e32 0x198c32185630ca6 0xae638f891d0c56 0xa0417589830145)) (q (w 0x189c2f38195832a 0xbf41f685cf0dce 0x10ac20c88df0602 0x190c30f85630c16) (w 0x252c48e862b0cc6 0xae42648211070a 0x1c3c38c847f0e3a 0x1c5439184990a22)))) (q (q (q (w 0x846492871f0e2e 0x5f60be85550b11 0xafe13882ab0a19 0x1092175c4210421) (w 0xbac1fd8345057e 0x1c6c24c82110e2a 0x198c32184e885d7 0x152c08789ce88ff)) (q (w 0x9f4193832f0dce 0x3144a783730506 0x1c3c38c852f0e1a 0x1a5416583850daa) (w 0x1ffc2fc8841077e 0x1c54388871b115e 0x126417583ab0e26 0x1332108c7230422))) (q (q (w 0x18444378535116a 0x217a175c60d107e 0x136425384bf127e 0xc1432e45898906) (w 0x12642c485938e42 0x21aa2c4c7170422 0x269c140838b070e 0x17e436a87190656)) (q (w 0x1c8c10887ff0c0a 0x1c844ec89328daf 0x19741e983050646 0x181436b87130226) (w 0x1c342c4871d0ffe 0x1c6c38883e30a5a 0x162638b82110932 0x14b4386876312e9))))))) (q (q (q (q (q (q (w 0x27641a287ff0c0a 0xcac24c85890e36 0xd1236bc2110e46 0x26d21a2c27104ea) (w 0x173c13e83770136 0x5f23b1c61b0c3a 0x64c00e8221057a 0xddc22b82f30136)) (q (w 0x13b43b1842d0502 0x134c266853309d2 0x1c641ee83e7084e 0x12e419586d50e1e) (w 0x14b4089870c803b 0x187c321801d07a6 0x18d42f185f90c0a 0x11b42b187ff0cc6))) (q (q (w 0x1c6c36b850d0e42 0x16241a28499092e 0x7610887230656 0x1c6c28682a51335) (w 0x1c4c1a283c91372 0x8442c48499003a 0x12cc271854c803b 0xaec39088c1060a)) (q (w 0x1c8c10883e3108a 0x12d42e3417d8e3e 0x127c142827f009a 0x1c742158453094a) (w 0x18ac483817d0906 0xca419886050c3e 0x21143ff8663123a 0x126436a870f0e32)))) (q (q (q (w 0xf8c38f82bb0e46 0x1c820bec46d0422 0x14d425884b309b2 0x158c329852309fa) (w 0x8441f1871f0932 0x12e600e871702fa 0x14d2213c3dd084d 0x1334213884509c6)) (q (w 0x158c46086350ca6 0x12e410882bb0e46 0x7438f87210966 0x1c6c286846d0906) (w 0x138e25c83450932 0x9ec14089b90e25 0x114c23688c68a9b 0x10ac331861f0a9a))) (q (q (w 0x1c8c1e484e30e3a 0x1264108801d0e3e 0x137200ec4b9068a 0x19440a78673062a) (w 0x120c1d283b30d2a 0x25144d387210e26 0x1c8c24c871b0e22 0x8441f1801d070a)) (q (w 0x12f426d44b98e2e 0x1c8438982fb074a 0xf8c4a289a70826 0xe1424c871b0e22) (w 0x158c3058717003a 0x24da271c7230422 0x138c0be454d8656 0xbec26f417d8e2e))))) (q (q (q (q (w 0xf8c15c84130b13 0xe142b1860b0e2e 0x127c258817d003a 0x1c8c48e862b0856) (w 0x1c7c15d84b90e3a 0x276a0bec21109c6 0xefc4bf42b9918a 0x5f41d587130656)) (q (w 0x844391801d0932 0x5f6333854c803b 0xe0a108c0c3026d 0x51c32844b98176) (w 0x1c5c24c83b30d2a 0x149400e44e3870a 0xf8c27189a28a9b 0x138436a870f0e32))) (q (q (w 0x138e1c28717003a 0x2592333c3050dc1 0x2282271c01d09c6 0x194c209853505f6) (w 0x158c339c3e30c16 0x1c84241894309fa 0xf8c2718499128a 0x199c4df46d78e2e)) (q (w 0x120c2b187210c6a 0x1c5c00e849908da 0xc0414b82f28dc3 0x241c1a580a10c7a) (w 0x1c7c15d8845096a 0x148c27e85350a4a 0x1ffc32985e30c0a 0x138438787190ac6)))) (q (q (q (w 0xf8c2718499003a 0x1b5e37086d70e2e 0x21143b1c3231265 0x164c38b486b8e3e) (w 0x149443545938932 0x7438885930916 0x1c5c1f184e30932 0x12622c9c6d70e26)) (q (w 0x197638b83050cba 0xbcc1a582970c79 0x241c05085890826 0x1c7c15d8845096a) (w 0x12c432e87210a9a 0x164c29184fd0a6a 0x182c32985e30c0a 0x1c3c38c85630ffe))) (q (q (w 0x138c24c801d09c2 0x171a2c4c71707c6 0xc0417e80470032 0x241c17c8325065a) (w 0xf8c15d88450ce2 0xa043ff86050bc6 0x187c1408457137e 0x11b437086630e3a)) (q (w 0x7436a870f0e32 0x148c24c45938e2e 0xdac49744e389c6 0x14d4258867309ae) (w 0x12cc39083e30ca6 0x153438f82bb108a 0x178c27184fd0a6a 0xf8c2b187ff0ca6)))))) (q (q (q (q (q (w 0x25942c485930e2e 0xaac21244e3803a 0x7427180a50776 0x153438f45898932) (w 0x158c32985350966 0xeec2c4852309fa 0x1264271801d014a 0x153624584dc8a6b)) (q (w 0x1c4429a8721118a 0x7405283450e36 0x10821a2c49909c6 0x2941dd834507ba) (w 0x7624c801d09c6 0x1152052c61309a1 0x4ea1a2c47702e6 0x2ec495449981a2))) (q (q (w 0x14d606887de89c7 0x84a2c4c48709b1 0xa7422942138b4a 0x164e1ac8346853b) (w 0xdc22d2c32b06e5 0x2094123465d8656 0x1b562a187168ce7 0x14fc392848d10bd)) (q (w 0x1b5e00e85410e42 0x742a084db0e41 0x22bc26086d68dc3 0x1504390871b0e22) (w 0x109400e853f0e4a 0x137400e86d50dc2 0x1b5e00e85410e42 0x1c3406381091101)))) (q (q (q (w 0x2524126870b0e26 0x8ec31f82350d2a 0xffc1ad86b70e22 0x1c54241842107ba) (w 0x1c6c38888c5076a 0x25dc391853f0e4a 0x1b5436b83170622 0x18fe00e85410e42)) (q (w 0xed429183630841 0x18fc00e853f0e4a 0x150439086d7118a 0x7436a871b0e22) (w 0x1ade2da82268c7f 0x1b5613c82e509ad 0x26ca370c5430039 0x1c9445783b507f6))) (q (q (w 0x1c442a0853f0e42 0x7437087170e36 0x149c28646e18c7e 0x23141fc84208a1b) (w 0x1c6c38885410e42 0x1c5c370863f0dae 0x101a00ec01d0a86 0x12ea052c30f014a)) (q (w 0xf4a187c5070a0a 0x2ac0ac44078212 0xeb41c040ab805e 0x1b5e0d281ee8c7f) (w 0x12ea370c2bb07a9 0x168a25dc47908f6 0x43c2ab470b813e 0x4442aa470d8216))))) (q (q (q (q (w 0xffc13c4711821a 0x3436d47158802 0x1c5e00387350022 0x213a38cc07b03e1) (w 0x22ba38dc65d0656 0x119215cc3b50572 0xaec252471d830e 0x1c5e39a87168e3f)) (q (w 0xacc482472184a2 0x6420d1c0910346 0x61c0f542b3833a 0x21ae1268716909f) (w 0x220639c85250e79 0x1c5a45ac10910e9 0x41409c48c1846e 0x21d444988a6918f))) (q (q (w 0xf061e0852291df 0x2ae1bd80ab0701 0x11ac236816d111d 0x594432488f88c6) (w 0x22a40d78594920f 0x24962c983808b2b 0xa420aec0a902b9 0xe0c1bf892b8546)) (q (w 0x56c0ac81f2925f 0x11ac0ce818c83e7 0x6bc3d1418d88c6 0x676297852b0e92) (w 0x86a421c8430489 0x5c444348bd917a 0x184c20d417182f2 0x7ec33b441b9152)))) (q (q (q (w 0x221e32084ec8c27 0x88a49fc59d03c1 0xa941c04949841a 0x159402c42a5855e) (w 0xb449540598aa2 0x1e822b2c38306fe 0x814121492b82ee 0x153c2c381809297)) (q (w 0x41c0598124929f 0x41e21584ea8167 0x134a4b0c28105ed 0x16640f349658612) (w 0x25de03b886892eb 0x1cc241cc1771071 0x3441b9492b9256 0x1d4c08186ce92ff))) (q (q (w 0x265e1fa84149307 0xbd24cdc5410999 0x152448b49a3860a 0x227e44f853c922f) (w 0x269e0da85550b21 0x1ee400680070bd1 0x7ac0ea81c6937f 0x3400386de939f)) (q (w 0x1bcc17a49db8e9a 0x56c0ac81ea93bb 0x27860b5800d000e 0x27824edc01113b5) (w 0xb8444149e18022 0xdf24f1c4d909ba 0x26a414749e58682 0x27a6218846493cf))))))))) (q (q (q (q (q (q (q (q (w 0x10624f5c19903d5 0xe7c34749ed860a 0xe7c35049ef8da6 0xa9424949f18f36) (w 0x27ce46284dc854b 0xb2616483db0a61 0x10ba4fac1990321 0xbca2acc5590c3a)) (q (w 0xaec17a49f78576 0x1024138832093f3 0x27f61a1892e93f7 0x180a4ffc27b05f1) (w 0x25ee1e8827b12f6 0x1b0a500c3070831 0x1f22501c3e307ea 0x13fc3454a0589fe))) (q (q (w 0x10844648408940f 0x282e21587369413 0x22404782e300c1 0xaf415b88f680c3) (w 0xb8e12589ea857b 0x283613782710811 0x2332439ca0310e5 0xe142104a0f941a)) (q (w 0x61438c4a1187ba 0x14a421b8464830b 0xc6413c47198a5a 0xbc0f84a138626) (w 0x149421a402f8052 0x14c0e34a15895e 0x6640b289eb03e2 0x133e23784ce942f)))) (q (q (q (w 0x9c413488c51395 0x286624184d89397 0x107a4afc2bb12bd 0xbec3f84a1b918a) (w 0x247442686e0943b 0x288618d8278943f 0x288e21083631411 0xd1c4dc80050521)) (q (w 0x150425988f88523 0x6841578494868f 0x6bc25048f98a42 0x12262448464944b) (w 0xde01c8037105d 0xe621587f50cc9 0x1fd63ab83930d31 0x289e39f83930d2d))) (q (q (w 0x28a634983930c29 0x5a4515c1db10c9 0xe341c986a2945b 0x1ac41c787a8945f) (w 0xe7c34f4a31945e 0xa0422b4a338efa 0x9c413a8320946b 0x28c4519878a946f)) (q (w 0x1e8c1c786aa9473 0x7c402981ea871f 0x9bc47d881e9477 0x28fe24689e2947b) (w 0x1cea108c13f0421 0x1dc09e4a41860a 0x29163f584249487 0x155a523c0770275))))) (q (q (q (q (w 0x10da524c5d100de 0x111c262443784ca 0x230611988c0898b 0x22a2517ca2f1465) (w 0x441b348a98a82 0x26ee29f89ba86cf 0x7ba519c541114d 0xaa44c74a4b8376)) (q (w 0x276613989d8931f 0x234246ac13f11a9 0x96c31e48d18a92 0x199e2a486668c7b) (w 0x269a477c54111dd 0x59451f49a782a6 0x24d62a28934947f 0x23fa46ec53f11b9))) (q (q (w 0x15244a248ff82d2 0x2962a480a4928b 0xc3a25dc43d0975 0x5440b8430f887e) (w 0x1b8e21e86e282e3 0x263220dc5410835 0x1504175498d8a8a 0x37c00280e085d7)) (q (w 0x3860b5836681bf 0x2692186c5490619 0x5a448343678a8a 0x16562a08594920f) (w 0x267a4d2c74d13b5 0x10ac22a499f8052 0x28ec0eb81c693b7 0x9bc4414a4d83d6)))) (q (q (q (w 0x29460b681f0949f 0x217a16ec2dd058d 0x111c26c485f8462 0x20c44834a53888a) (w 0x219252ac1db03aa 0x124a0c1c1890306 0x12b421b4a4f949e 0x11944d48494895b)) (q (w 0x295e1f58a329353 0x29663e1846f0fa1 0x18520f9c01103e5 0x1ef4003800d0022) (w 0x279e4f3846a94b7 0x1df2052c4b30149 0x29763d3878d0b4a 0x297e29c830f0a75))) (q (q (w 0x2142530c4ff0f11 0x278209ac1350576 0xcac2744851849a 0x299620087ea94c7) (w 0x299e3de84ff0f71 0x4430a84ff137d 0x29a65338007001a 0x1c006801102bd)) (q (w 0x440ac4a6b8886 0x29be27f87cc94db 0x29c636983eb0f35 0x1cb2539c4ff0e7d) (w 0x11bc28b4a27944e 0x40407f855694eb 0x406060855681ff 0x22b2175c2eb11a1)))))) (q (q (q (q (q (w 0xdfc1c185850546 0x29de26084da915b 0x197a527ca4f13c5 0x20544dd465f8a7e) (w 0xa0422c4815882a 0x29ee106822494f3 0x1a9c00680110d25 0x1862349c6a7000e)) (q (w 0x1ec4008800d000e 0x29fe400880694fb 0x2a06008800702b5 0x1b0a541c06d1011) (w 0x4e44038a858206 0x274a2afc55f150f 0x16744044a898906 0x22660d788989517))) (q (q (w 0x2a12546c2bb0f19 0x294c4f04a858226 0x5b40d281ea951f 0x2445880309523) (w 0x344061869e9163 0x15760bb855c9527 0x2a5639381af0e71 0x3400880070ddd)) (q (w 0xac0e381ee952f 0x41435d4a998006 0x2a7654c81909537 0x2a7e34c80c50e89) (w 0x2a4c34b80c50e59 0x5140a3867e9543 0x2a9600680149547 0x175254bc79f152d)))) (q (q (q (w 0x2a9e0068011000e 0x444df4aa98f5a 0x22ee45d8246937f 0x14f249fc93f0a79) (w 0xcfa545c0691516 0x199219fc2a10552 0x1dc17c4aab8a82 0x2abe0688226955b)) (q (w 0xd2558c1030421 0x17e452e403584f6 0x14242d4864494bb 0x58210ac21d042a) (w 0x21401e45098a06 0x11142914085855a 0xaec3df44498892 0x16a617b82f50502))) (q (q (w 0x18ea322c4b31449 0xf52559c5410612 0x1a409c4ab58ce6 0x1fdc28b4ab78226) (w 0x2ae61f685ce8fef 0x2aee1f883ed0ba1 0x2ae248cc39b1231 0xb44f34ab987e2)) (q (w 0x10ba55ec46b03e2 0x640c04abf8c36 0x145a0c0c1e103c6 0xad44a841e194c2) (w 0x70e0e181ee9583 0x1282430c07910c1 0xd2c19a4ac38c5e 0x2b16087854a866b))))) (q (q (q (q (w 0x1222563c3050fe1 0x75c4f14489830e 0x2b0c5554ac99432 0xc7426d4acb8966) (w 0x21e62368878959b 0x2b3e21083ff1425 0x25ac47d8ad1884a 0x2b561c2896695a7)) (q (w 0x2b5e3bd811312a9 0x8a256cc3071059 0x2b7605d8adb82da 0x126e29d849b07a9) (w 0x1b5a56fc2510b35 0x2b8609c824700c6 0x2b8e12882370b35 0x2b82572c16d03d5))) (q (q (w 0x2b7a570c57f0ac2 0x25343604ae78472 0x14f429f878b15ce 0x44c3c28ae10c0e) (w 0x1d1429285270ef6 0x2ba611d8aa095c3 0x16fc3c588410fbe 0x44c56b82450a7e)) (q (w 0x2bae396820d0ef6 0x2b7a0f4c16d03d1 0x7545724aed942e 0x16ec2ad82530446) (w 0x2bb43608103048a 0x1d143968789041a 0x2b843c48aeb0a56 0x20a409e4ae18e8a)))) (q (q (q (w 0x1ad43c24ae5848e 0x14fc29385250ef6 0x2b8c11d86c10f16 0x1b042928aec8d6b) (w 0x2b8435a869f027e 0x40c29f89548d6b 0x2b8c11d86c10f16 0x14fc4014ae38e8a)) (q (w 0x4fc3608ae70f16 0x834571869f1542 0x1cb457086b50f12 0xfd441646b58e8a) (w 0x2b8e51c88de95c3 0x152a573ca130849 0xa6c2e34aeb819a 0x10c1ab8095002e))) (q (q (w 0x105420b853905ae 0x49c0928139026e 0x15c442088190ca6 0xfd412285bf0b6e) (w 0x2082021c5430206 0x2562a1811307c6 0x44c16bc5270ef5 0x15c62ff88fc86af)) (q (w 0x1fb22dbc02b0565 0x26544d945ff9472 0x108c1db8a1291fb 0x8344aa4aed8842) (w 0x2bc62a28a7495df 0x2262579c0cd0275 0x25cc4f948998576 0x1d6c3c0878710aa))))))) (q (q (q (q (q (q (w 0xa6424049738f06 0x9e222cc45508b2 0x2bd626d886d05ca 0x89a57bc1a309bd) (w 0x1e0c0bb81e70266 0x10bc0e88a2495f3 0x1c342a5861d0aa6 0x20240f3817502de)) (q (w 0x43c57c844b00ee 0x1dfc3ac82470216 0x6bc4a584e10dca 0x1c4c39685250f0a) (w 0x15842da859d0d6a 0x150c48e862b0a7a 0x2b5a4a5c7450efa 0x1e12512c20d0a56))) (q (q (w 0x83444f8a25035e 0x1c4c396894b0f12 0x1df42a187450d6a 0x2b160858ac49297) (w 0x6bc56bc5250f09 0x1d141ab891e95f3 0x2baa57dc78b0a7e 0x2be457d4aeb8192)) (q (w 0x2bee3a286b50e26 0x1dc0f3817712e5 0x209c419891d0a82 0xd5c39682470b7a) (w 0x5d40b7888486af 0xd5a0d3c1a7035a 0x1d144a58afb15f2 0x227a0d6c6b50e26)))) (q (q (q (w 0xd5e3c4820d0a7e 0x156c11d8aa114f5 0x23f24b9c72d0b76 0x40c3bd86c107fa) (w 0x2be63ad87810226 0x1e1c57c89730491 0x227a4b9c72d041a 0xd5c3c589730a82)) (q (w 0xd5e3968789041a 0x14fc4b9ca250f11 0x25ce4b9872c944b 0x912574cae90279) (w 0x2be45748577104e 0x8344b985410f0e 0x28943c580770f12 0xd5c0d787850e5a))) (q (q (w 0x1d144a581ad0e26 0xe6c20941ad8d6a 0x1ad61f1853886af 0xc3a396c1af113d) (w 0x22bc40f489f83f2 0x25ce45784249297 0x108c2128401115d 0x1cc0378554944b)) (q (w 0x2be618e842295d3 0x4f257ac35d15e9 0x13044ea4afb9002 0x2882260c4db09ba) (w 0x130626089d5862a 0x2342510c42b1595 0x60c0f54afd87c6 0x28ec0e381ea8307))))) (q (q (q (q (w 0x121418d84dc95ff 0x247431584a48637 0x11663148458890b 0x201a580c3fd0845) (w 0x2c162bf8b0380ee 0x2272247c48f04f1 0x22bc210489d8576 0xffc4628a24960f)) (q (w 0x22ee0d788ba9613 0x150c1f187e7156d 0x1140e980588fcf 0x14ec05e80c105b6) (w 0x20fc4808127048e 0x18342bf85730ac2 0x2b7a022c1030c2e 0x1e6a02cc1ad0462))) (q (q (w 0x15b408a412787c6 0x20140f341158aa2 0x7c400e41d38276 0x34441b893885b7) (w 0x170614085c08adb 0x1d408a48058c3e 0x76c50c483780e2 0x1cdc241873a956f)) (q (w 0xc1c18286889617 0x234e08288d2961b 0x1732587c5410f49 0x17c42b545cd87c6) (w 0x5ac0068a808ad7 0x18141b683d28be3 0xb340398a4886db 0xf5446383310696)))) (q (q (q (w 0x213414d857f07a6 0x2474416853d11be 0x244a524c10507ca 0xdb646f87ff06da) (w 0x26fa469c3e511a5 0xf8c33e49bf8f72 0x1b3c08287969503 0x15c62b888c69623)) (q (w 0xfbe1f983ef0ba1 0xdb21f9c57f118d 0x44c489436d8226 0x2c560d789309627) (w 0x145258bc1af123d 0x1cba58cc441087a 0x171a58dc77b01a2 0x97c2314b1d821a))) (q (q (w 0xb341ea4b1f84ca 0xf8448e882d109a 0x1c0088aa49643 0x2c8e0898726954b) (w 0x1f2a1b6c3e306d9 0x97c0c64b259122 0x34a593c2650012 0x5440f340d38ad2)) (q (w 0x12ec269456982a6 0x16be2d782289653 0xd5a595c2811279 0x5dc51a43578602) (w 0xd741b280fa946b 0x1c0088608965b 0xdac4224b2f801a 0x442f6436b93ee)))))) (q (q (q (q (q (w 0x13ba598c00d000e 0x20ba599c20d0656 0x2cd637f87b30ede 0x278a385c70b123d) (w 0x1e5259bc4d903b6 0xc9c2e34b3987c6 0x2cee4198808864f 0xf5a59ec1db09b1)) (q (w 0x1aea160c1110582 0x5dc4ed4b3f8286 0x2d0e08181389683 0x17821f9c3f30c0d) (w 0x2a1a2f0c2bb020a 0x1d1c36180770286 0x50c0a4866c968b 0x1b4c45a879a968f))) (q (q (w 0x21125a4c7570f96 0x40c43a4b4b8646 0x2d3e3ab86d3169b 0x1f1a5a8c8c71689) (w 0x25325a9c753035e 0x184c3a943f387e6 0x20064008a868c27 0x2a1c5a8cb510d75)) (q (w 0x176e2ed82f496ab 0x19b25abc1410d89 0x260c0fd86770206 0x1f9e0a487e696b3) (w 0x14e404b83510429 0x49437e89990c46 0x15bc413884d107e 0x1a40a088c70aee)))) (q (q (q (w 0x1a845818698812f 0x3400386ea842b 0x50c34743518022 0x1ed45984b5b828e) (w 0x2d7614087c09663 0x2d7e33b8b030cf9 0x79423d8151129d 0x1e5a4a7c1fb09a6)) (q (w 0x253a5b0c7531606 0x44c3ab460f8c1e 0x1e441a8494f8f36 0x2d8e1cf875686a3) (w 0x2d964f882151606 0xc1c346839f0cd5 0x277a5b3c415082e 0x2a924efc57f0ace))) (q (q (w 0x1dc5a846838d06 0x2d4643988de954b 0x1b4a5b1cb630d31 0xf8c20a4b6987ea) (w 0x2c16582861696d7 0x1f725b6c3e316cd 0x102c20a8417060a 0x5240a3866a96df)) (q (w 0x1f3c20d87ca96e3 0x2dce036867c8837 0x1b3a5bac8dd137d 0x14e25bbc6ad029a) (w 0x26fa5bcc78b14c2 0x94453e4b7b84a2 0x51c4bb4b7d8d9a 0xd425c0c0c516ff))))) (q (q (q (q (w 0x7ec0524b8384a2 0xf8c5408b390f2e 0x21343708ad6814b 0x44c1f18b030aee) (w 0x236256bc77b0e8a 0x23661a889a507c6 0x2c165528b051689 0xd4453e82bb11b1)) (q (w 0x2a044f88a0091b3 0x2d22500cb6716da 0x15d4413860b1236 0x246e20588730aee) (w 0x2a945a281131045 0x102c439891b16ca 0x208a540c14701ca 0x296c1f18113073e))) (q (q (w 0x208e0a38351134a 0x1fa603b87e91401 0x95c027860f0835 0xbdc17a80a503f6) (w 0x2d9409c8b6116be 0x16742bf884910de 0x182c30880bd0182 0x2c3450087e90c2e)) (q (w 0x2960a380e500ee 0x9e41c0845f101d 0x106e0b489bd078e 0xc8c54082511045) (w 0x8d429285270c1f 0x4ec128891a8c23 0x1fa60a388d900ee 0x11841e3835f09f5)))) (q (q (q (w 0x8bc1c1837f0512 0x2b5c072840b0c22 0x1fa405d81471702 0x18462938525046a) (w 0x21cc48d8b050829 0x11141c280e104a2 0x13e4115846506fe 0x1fa405d861109ee)) (q (w 0x149c56b840b046a 0x8ae29281471702 0x8bc45f860f1155 0x51c5c08ad703be) (w 0x8d43f480bb0456 0x23a307c5270a4a 0x38451580a5063e 0xa2c1e3827704ea))) (q (q (w 0xdfc4978565054e 0x2ec30784f90706 0x149411582350fd2 0x2b5c072840b043e) (w 0x8c40a38b810a4e 0x11412886c0814b 0x28e41f187e7082a 0x1b943ac87450b36)) (q (w 0x51c072840b0ef6 0x23cc1588380808b 0x44c33b422b807e 0x4ec09b80690cfa) (w 0x29629480a48517 0x1f42153c0bb16fd 0xe7c4f889ef0c46 0x1ad218fc41516c6)))))))) (q (q (q (q (q (q (q (w 0x13e6128835114d2 0x182c27c8873063d 0x15d4413884d107e 0x102c03b813b0aee) (w 0x296a18fc14701ca 0x2d3c3e544f996ea 0x2a9409982488acb 0x6942bf856116aa)) (q (w 0x106412884af0c2e 0xbec22d831f058e 0x12fc43284db09b2 0xf1c13b827501c2) (w 0xe0c1bf82a3070a 0x8bc00580af0406 0x14ac022840b0436 0x51c05282a7046a))) (q (q (w 0x13e2124cb8101ca 0x15fc5b28b5504a2 0xb1e50080770c2e 0x11740448055095d) (w 0x1740de84bf09b2 0xe0a02eca53001a 0xc543278279067a 0x4425f84db09b2)) (q (w 0xc6c115805d02b2 0x17652985850316 0x63c43284bf000d 0x9241638a5300ba) (w 0x8d40ef852b008a 0x51c5c080a5054e 0x23743c4404581ca 0xb2202ec78b1472)))) (q (q (q (w 0xa8c1e3835d04ea 0x2b4057838306fe 0x2be10d822f0016 0x62e52d839f09f1) (w 0x117c1c28a1d09b9 0x106c19c838306fe 0x10dc072840b0316 0x39405785310b0a)) (q (w 0xd6447f41bd8816 0x62c01988ab0702 0x16140de818f054a 0x77c022805d015e) (w 0x29415382350816 0x11607281471702 0x1e1c3c18a611269 0x1f3202ec78b1472))) (q (q (w 0x27b45b480af91ba 0xe7c5b4418f882a 0x9443f78b6f031e 0x3940a382350316) (w 0x22f2022c045014a 0xe04380821b0066 0x8c4022418f86fe 0x62c1288b50808b)) (q (w 0x29411a852f028e 0x1f3a022c40b008a 0x8c402240a5815e 0xb3402785c6808b) (w 0xe0413d82f905ee 0x2ec05e80c10272 0xe140a3897700ee 0x102c51c839d072e))))) (q (q (q (q (w 0x1eec383877701ca 0x1ffc42085e3073e 0x29b2022c045046a 0x2be006816b000e) (w 0x62e13d881b13ed 0x278a0dec46f1275 0x22ea115c165090e 0x1f1c4c1868900d2)) (q (w 0x4143a342498ea6 0x4e454382a38d76 0xa9e59484d0854b 0x1b4c3cd8103012d) (w 0x159204bc7570d1a 0x11bc1a342c78b72 0x1f1c53781068593 0x12cc50241078f9a))) (q (q (w 0xc7e27f89c0862b 0xcf63e087c30f7e 0xe0e11882510d25 0x1aba1e3c0450466) (w 0x2c5c355865f0a4a 0xf1c34783f50206 0x8cc11a86990d62 0x1f7c36143c7808a)) (q (w 0x12cc330441b9202 0x159629483c689a3 0x1abc524852f0d41 0xf1c128868f0aca) (w 0x1a4c34d86910d4a 0x2d6a1e3c0450462 0x11602283c70706 0x1121c1c6c9165d)))) (q (q (q (w 0x21cc57140458466 0xe3e1c78784878f 0xfa2b2c4ff1269 0xfe044808d055a) (w 0x175430a81bd0bd9 0x1f44311879a8aeb 0x1a322dcc7570da6 0x8404245ed80da)) (q (w 0x216224850c8043 0x28f2286c2731395 0x150c44a460f84d2 0x133e2a284ce8c23) (w 0x21921abc54706ad 0x9cc15f461594a6 0x69e0aa81a6857f 0x10a2f0c1410bc1))) (q (q (w 0x55444240438286 0x13060b484c08c9f 0x277a2e6c5430b99 0x14fc153469b828a) (w 0x183e139860e854f 0xafa2a3c5471231 0x150431d42bf8552 0x1ad65298af48c77)) (q (w 0x137a372c14311a5 0x1f02172c2e505be 0x2492083c7cf020e 0x17c2380c99f005a) (w 0x12cc3d1475983ae 0x22d4293878c8fcf 0x16e23f4c53d0ac2 0x7ec34345b98a56)))))) (q (q (q (q (q (w 0x209c12381af16a6 0x93454b47ef8aee 0x25741e2480f8462 0xc84411c425078b) (w 0x2cec55548659196 0x22163aa87cd0f92 0x197c44aca1111b9 0x22fe1f5865e9177)) (q (w 0x1e2c3bd8adf0d82 0x1d1c1f586ba91a7 0x21bc3b582a691b3 0x256a479caab0c76) (w 0x1e6c53887570656 0x166c1c987ec91ff 0x24663498a6914b6 0x1b4a48dca290ae9))) (q (q (w 0x21b41e248ff91fe 0x137c1578822878b 0x29743ff4925884a 0x1df451c86a3018a) (w 0x19f40a286a0925f 0x1e2446a86d0926b 0x514336495b8d5e 0x166c46a83828cdb)) (q (w 0x93c11883510d26 0x23563ff8841049a 0x1ea43d388730cbd 0x1a40a088c692bb) (w 0x267e34587990da2 0x246246ac23311a9 0x272e12889198462 0x23fc4efc25114b5)))) (q (q (q (w 0x256a469c8d31176 0x8c4469879916f6 0x24bc46a87ff1082 0x1b3a469c233008a) (w 0x93452d48d5827e 0x234e29788d2925f 0x1143d48a3911b9 0x4fc48048bb9176)) (q (w 0x256e4ef86d29203 0x1ac43ab80c51202 0x210411888bb0f16 0x1b4245dc8d30ffe) (w 0x1d5406289011396 0x210445d86af0f12 0x109245dc8d30ffe 0xfec50988d391f6))) (q (q (w 0x22ea4e5caed07f2 0x4fc33648bb8466 0xedc4d9466d9206 0xf1421249038842) (w 0x8d445d43c5863a 0x169414087929177 0x9742c549ed86ea 0x19142518181059a)) (q (w 0x60625981af1152 0x14140c0852514f9 0x10f423d846f08f2 0x1fb443788330c5e) (w 0x26941c98aab1276 0x296c2cd8b310d26 0x162e11988bb043e 0x11ec23c830b105d))))) (q (q (q (q (w 0x147431d85070a0a 0x1fd433b87511166 0x1d2c3a086dd0ea6 0x19243a286990eae) (w 0x14140c048a98ac6 0x2c6423d846f08f2 0x192431a893b0fda 0x20cc48e862b0ac6)) (q (w 0xbec31d41818cca 0x27be0c08385084a 0x1f14259844f0c89 0x18d40d7893f13de) (w 0x113e48e862b0ac6 0x1aac3df83930379 0x133a227c44f0f96 0x1e2c3c187850966))) (q (q (w 0x113e2b18635089e 0x2044406843b0ab1 0x18d4267c4b30c8a 0x247431585630ca6) (w 0x6bc49f81510896 0x199441988090bda 0xa9c18585ce8ab3 0x141423d847902c2)) (q (w 0xe4c459893b0a0e 0x1bec3b586ab0f5e 0x15643e587850d0e 0x192431a821f089e) (w 0x2a0c3e342a78ac6 0x20cc45482a70d12 0xc244b042a78cca 0x156618485948617)))) (q (q (q (w 0x8ba2cac4cf0f45 0x1d22271c4fb09c6 0x1f1a2f6c7a30e5a 0x297a408c7530e5a) (w 0x22a614988cd07ba 0x2a7c03b813f10d1 0x94435d82330d32 0x22ec2948231134a)) (q (w 0x1e8c517818093df 0x60610f82a70f52 0x1ea43d18a2f0c71 0x1652153c44f0f42) (w 0x133a227c7a90dda 0x2412267c72d02aa 0x23cc23d82fb1152 0xe4c28385051276))) (q (q (w 0x1bec3b586ab1166 0x192431a84cf0f0a 0x247431585630ca6 0x18d4153844b089e) (w 0x247431585630ca6 0x11410f8181058e 0x9440ec81cb09c2 0x14a44f782310b16)) (q (w 0x91a0c0c2331176 0x9440c08b531306 0x247441382310b16 0x60645d852913de) (w 0x203404f843b0b45 0x1cb40d782470c8a 0xfdc29d42a78966 0x11e425d85cf089f))))))) (q (q (q (q (q (q (w 0x141c282893b02c2 0x2df435588b30726 0x1e1437d876b0f5e 0x158c3298649054e) (w 0xa9e48e862b104e 0x8c452d8251058d 0x7e40fa82a70a52 0x8cc11884e1043e)) (q (w 0x65c2d142a79176 0xe4c283809f1276 0x1ab445982470396 0x1ecc5a988111662) (w 0x60415387cf0f0e 0x158c48e8649104e 0x8c4270821f13de 0x60645d85290466))) (q (q (w 0xa9e51787db1275 0x133e21288a51209 0x162e0b083f70b9d 0x60645d85250301) (w 0x11b415d85db0a39 0x1b42938b3d0e8e 0x249417d831d0cee 0x8cc4d287f503b6)) (q (w 0x1d143a487570ea2 0x8c42948525008a 0x138a2cac8bb0302 0x80c27e893f02da) (w 0x28bc2f685ff035e 0x17d43d4877d0f46 0x220c30a44e38cc6 0x22ec29288cb145a)))) (q (q (q (w 0x173e11981810462 0x24ec0cb85070e15 0x138c2ff81af0396 0x1e8c54b8a2f0bda) (w 0x191c2e787a90f3a 0x14a42708045043e 0x165445d85250462 0x22d436244e38466)) (q (w 0x1e8c54b878d04a2 0x440ac89e68b9f 0x29ac0b58007001a 0x2dcc1b588ce8bb7) (w 0x20cc0d78809123e 0x1aaa1b5c6651036 0x19aa2f6c7850726 0x233c2d1839303ee))) (q (q (w 0xdac10e891f013e 0xf742f6872d035e 0x145c1c284410842 0x2cf45a4846d1276) (w 0xbec2ed81cb04a2 0x173c28683c51046 0x209c271852714a6 0x87c2b1891d0c92)) (q (w 0x8c429484e1008a 0x165445d81810a4a 0x4448d41818466 0x7de2cd8007001a) (w 0xdae36581090f25 0x1e821e2c1891351 0x138e3d387a50aca 0x16563a2838d0e91))))) (q (q (q (q (w 0x2962109c0010425 0x1aa22d1c93b11ba 0x1aba2e7c7830726 0x192c55445db9376) (w 0xe4c29b86590fc2 0x29a459886930966 0x18e61268a7d0b36 0x13e2325ca4f0c29)) (q (w 0x8cc51c824d0462 0x1c2e0d089a88cb3 0x62442d84370e32 0x2d5c33f47458a5a) (w 0x2da44534783968e 0x194c2d187a90f96 0xf1a406c563014a 0xf1e51c84e316b6))) (q (q (w 0x14ac1e388ff0fa1 0x20c451c805d101a 0x176129823303aa 0x9441e3c2331231) (w 0x60400e865900ba 0x1d14296863880bb 0x8cc118885f14b6 0x292271c181049a)) (q (w 0xe4c2ed45a38b46 0x10841ee892116f2 0x1b4a31cc5a3070a 0x1e2c35887571312) (w 0x1741e382510c72 0x7aa02ec23309c6 0xf140c483c7895a 0x60400e823100ba)))) (q (q (q (w 0x8c4547801c80bb 0x76c0ea818289c7 0x1742718169003a 0x109c519405d8302) (w 0x11bc2f68385068e 0x149c3cb4427837a 0x58231cc7a50ca2 0x237c55c81f70396)) (q (w 0x11e437b87670f5a 0x6f4153850708f6 0x2c6411885ff0a3a 0x17fe51c85630c92) (w 0x28e42ff8ac70f51 0x17fe51c805d0c72 0x7da153c2a70f51 0x19663d6863984a2))) (q (q (w 0x1d1651c8231037a 0x1d14406c23113bd 0xa9e2ff82a716b6 0x2ddc11882511661) (w 0xa9e2ff82a70f4a 0x7dc29d81cb0b15 0x1d9c3d686cb061e 0x11e428385050dee)) (q (w 0x147428c81bd08f6 0x194c3248b190462 0x149c53845198ac6 0x1f2c259858b8a76) (w 0x146421385ce8bff 0x158c32985250bfe 0x1962213c2a700ba 0xbec1a345198462)))))) (q (q (q (q (q (w 0x6f41c285ed084a 0x18e228cc51908de 0x14643de85cf8462 0xa9c02e8525084e) (w 0x1b8c25a844e854f 0x147428385050396 0x1b3c11888b303ee 0x1bfc2b186530c92)) (q (w 0x1f1c3e087b50ede 0x1ab41c9805d0a4a 0x173c15387870f9e 0x1ab20fbc2a70f6a) (w 0x28ec4e742a791aa 0x8cc0fb44278312 0x14a400e8525084e 0x27820fbc05d0302))) (q (q (w 0x113e5298231145a 0x7de0fb8181003a 0x7dc29484270039 0x17602e85250302) (w 0x299c3da84d10f61 0x263c4dc825f04f2 0x10841ee83ff07fa 0x1e8a0c0c8c9084a)) (q (w 0x7de3d387a5063e 0xc7e27f87db0fed 0x2cc453e8a69130d 0x1b1228cc24d0462) (w 0xc7c3d445cf827e 0x1a3218fc7a70f4a 0x14b428c45ed828a 0x41409a45198a52)))) (q (q (q (w 0x145c2378aa8826b 0x1fea2ffcb3114d2 0x109418f463984f6 0x1abc266839f05f6) (w 0xe1431a84ff062a 0x158c32485170b46 0xcf218ac23308de 0x198219ec5630ca6)) (q (w 0x1b8c36784b507ee 0x145c1cc82090302 0x1ab408387530fba 0x1bfc3b78a6f0f8e) (w 0x72c19e83150f9a 0x192432083850bfe 0x1742b1891d0b46 0x82611882330a32))) (q (q (w 0x21c41aa8503105d 0x11cc238853b0a6e 0x12cc3dd87770e0e 0x158c32981cb0856) (w 0xd1a18acaab0c5e 0x18bc24f8315138a 0x2aac259842b0fe6 0x1f3c3e287cb14b6)) (q (w 0x82611882090fa2 0x1e4a18ac94d0d75 0xcf629d83eb0a4e 0x10341aac251152d) (w 0x149c2128a3310e6 0xd1c329838505f6 0x8c41048563037a 0x80c27d439988de))))) (q (q (q (q (w 0x1024366833b0dfa 0x1e54464842104a2 0x145c3d184fd0a4e 0x15843248385073e) (w 0x29f429e8563037a 0x1741cc87510d56 0x8cc10485190c8e 0x2a9a1ccc46f0462)) (q (w 0x194c19e86cb04a2 0x1eb43df84b30ac6 0xcf611882090732 0xfac084849b123d) (w 0x194c3e385270f2e 0xe6648e884d0ac6 0x2cc41cc82510d9d 0x1464118833d0ea6))) (q (q (w 0x20342c5433d8412 0x1f2c25985630ca6 0x826104833d0f9e 0x145c269889f0999) (w 0xcf623787d30faa 0xe8419e865f0f85 0x108417d83dd0bb6 0x8cc022831f084a)) (q (w 0x194c32485a3070a 0x2aac3f9886f0ac6 0xe0415a89fe863f 0x76c031822d095e) (w 0x740dd81ef03d6 0x10d4555881b063e 0x19242ff85a3070a 0x8c402e82090ac6)))) (q (q (q (w 0xcf61ee865e863f 0xc7c3ee87cd0842 0x149411985a3070a 0x4fc09c431f8412) (w 0x8221ccc10300ee 0x194c29e85610b72 0x146448e884d0ac6 0x149418f880d063e)) (q (w 0x281c4e042098412 0x24840fb431f8d0e 0x7dc295895c83ef 0x20407586aa8743) (w 0x22141848ab311ba 0x194c09c8b59063e 0x14f42b1857f0ace 0x7ec2ac408180ee))) (w 0x206040897681d7 0x2d7c30983090d35 0x267c10a88dd1002 0x85603b853d0afe))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(14,1425454),(16,114910240563337),(18,109962371203209),(23,11745288327),(24,118761685926023),(26,6124994650490130194503),(27,16617053857904990317674203731435069449),(28,4722884455657577693222),(31,6198790635633893277830),(33,30226724455986043375861789),(34,100613904670767),(44,117660227706966),(46,136353804640384),(48,6346382602622079156360),(64,2698716878978141292229051995171619127502954528),(66,1121523865262686420),(74,3579078221850168524822),(75,41210489895186836158535692127285198895),(81,916177787583101432530488442964),(82,1117025764601888856),(85,7969961822627082592394),(87,125355869667495),(89,85837127803393394184757267),(95,2028466291749552949036331521220631),(105,118477903405421912725274630),(111,117659959230615),(112,125356339462312),(117,4169446078257234583566),(127,15089733908563463725062),(128,123615100178949695544115210),(131,916150591401302634678472015922),(138,1825580289944514897476308764278790),(142,119859250954395),(143,64080595611984007657504902),(147,1117012562409168989),(154,32342123342418309883805710),(172,873790146729820294),(173,873792345753075846),(174,873796744135131270),(175,124804368777350),(176,14905419600110310195234),(177,873793445264703622),(181,13087637672),(184,2089335797133173826439968242941962),(190,4722884453457749278807),(191,10847144907794660253702),(192,5030636817228811655724893891436672),(193,74962293209725405503021226),(194,96218610016391),(197,1914139250220818512),(198,8523413684433464967302),(199,599232500218713710257996415126),(200,1035927981128999046),(202,152227352245898735853383168925775443311276603399633691749269512264),(205,133056142303399),(206,1008926719497068587),(209,1049453072588349580),(211,247607957310063223079140941863),(214,117660227911766),(218,10994520702001000833034),(219,10994736881380184383498),(222,576527280341049432),(225,129204361478283),(226,1053944579064430763),(227,1053944578930204810),(228,1053944579064422538),(233,1734183115005916004366),(240,113647956231747514967851094),(244,96218677100583),(249,564559297273519852171732009094),(251,73148867577805912352432224),(260,1117024664419754112),(264,1288059731944095769),(265,1338782651207984607975840436797446),(266,2698716876319685300659220249364005006942265376),(267,102266796662930),(268,133053390700723),(269,8929061901822569136274),(277,132506856513705),(292,594281947880321423892476723247),(298,80273610948675),(307,14794739153262386675778),(323,12027736550504451858438),(325,86446239720610822038487062),(326,1040450275608019079),(327,117661167575174),(328,599232500292505206097327055048),(334,13208332681419164295238),(337,981886983817609243),(338,10552519497145680920590),(339,1080949682677350433),(345,1049465169229701254),(348,616566986015765833424005963970),(350,247615514129579596624601300998),(351,136905439715529),(352,1558304301049856011),(353,12175328519691929477130),(355,74962034730088806090735663),(356,544997684500291664),(363,133605024809046),(365,11141234734),(366,119860794843274),(369,12550791337),(370,132506722214093),(373,616559425727829169625801293856),(389,12322934004626560786446),(390,13577312604388663763017),(391,299616854756740847033538379810),(394,12765984654306788991034),(397,132506654941329),(403,156546505898354161178027518096747805097990),(409,12470404365078758055954),(410,12470512453119216607250),(411,12470512453668838203410),(414,14832050291),(415,1094495120404390089),(418,13208413748962376736809),(419,62129588469840),(424,119858311528538),(426,123156577886304),(427,1585333595798208585),(435,14020070494803673833564),(437,8486484144393913065499),(438,4722803382067118170144),(449,94569275555868),(455,8634085150470546735193),(460,1288061932175335449),(464,614091408353081348882648997984),(466,9187505488733838868674),(471,8560329705974532849858),(472,8412692696941886718105),(476,9187505488733100589209),(480,9187568547375831818456),(482,74962256293718160435437736),(483,133056142106790),(503,123314123386407213708361757),(505,481935190055428110),(514,123160135155868),(515,12765561280206010277917),(525,10552519480646496944150),(531,1053969318881452207),(534,194620672491619),(535,194621209362531),(537,132505983910093),(539,16242262243),(548,16711983320),(551,1117025214175568047),(556,1010267275345448851108805279782),(574,13282160193960348811304),(575,576524531696156754),(576,13282196226605859799080),(578,576519582752784426),(580,1121523315976298665),(583,72846377841457033391915177),(584,1080992019110232232),(585,1117020816129196200),(586,1117024664621220008),(588,1288077325875019790),(598,16242204843),(604,118211594469399),(605,299615645683329272013247643682),(608,9187564032778806075537),(609,131957302050988),(610,130307833176236),(611,16108069073),(615,8301971674260969758860),(616,576524531562012764),(625,132503433478190),(636,1117025760038944856),(644,122105824837159730362515490),(646,132506655137993),(647,16645005524),(666,10551947485560669921312),(670,3539072),(675,1585333595798052896),(677,14351864145614343323654),(678,136905372598473),(679,14499438098204019736582),(680,14647012050793696149510),(681,14315123789751604543522),(682,14942159955973048975366),(683,15089733908562725388294),(685,3449143),(686,3837386676579804241942),(687,539789007412322769714746228750),(688,3547451),(689,3383424),(690,544998784414572632),(692,166029410197518),(693,2810137),(694,391843407506702362),(695,3416349),(696,3948017612969488916494),(697,3547421),(698,614090803520885369427733774424),(702,576510782230208526),(703,3547423),(704,14499591248083033849922),(705,3187043),(706,14430003350),(708,132506990731433),(710,3186987),(713,1089990971155439762),(714,8265105217604838694970),(716,2482304),(717,117659288272982),(718,3547439),(721,74962330121229047251804248),(722,12618090910408166268950),(723,282276323961615250046836957202),(724,100953940049925980071526414),(725,3088695),(727,16624574905800796888285198),(730,3547447),(731,1049465169229701263),(732,63145348291007674442215020610649587832),(736,13208332681419566800943),(737,80273610948709),(738,3219787),(739,2028448957264014187361744988487686),(740,3219795),(741,14647165200672710262850),(742,7785422939),(743,1008892084880678937),(744,15052993570294320398402),(746,1035908187906162790),(752,508965587872096273),(753,3514703),(755,3187027),(756,1089951383434608754),(758,1116971880478416921),(760,125355869692072),(761,2842967),(762,3449175),(764,3514711),(766,3383643),(770,3514715),(772,702641815480746012),(775,132506252288153),(776,1711431637323751453),(777,8855274904080005603375),(778,1117025214578606248),(780,1053922586415644778),(783,3449191),(784,1414193508872806426),(785,940939013525417476616874319901),(789,3416427),(791,3481963),(793,391845605993062425),(795,1666398390298755122),(796,118761684787223),(797,62129588273200),(798,282280555275775397087943393298),(799,1013428126947156118),(800,3416435),(801,3449203),(802,13355951674954057474095),(803,15705358563),(805,9150670556728430788776),(806,8412728729038447247554),(807,2028404386284037923462673126735878),(808,53332421574688),(810,70376328355932),(811,53332421509152),(814,12618090910408166268998),(815,8121114716),(816,70376529690716),(817,3440768),(818,3473536),(819,1657386792460812385),(820,4722776358269995270214),(822,85772108693537),(824,12322906983029065572432),(825,190769227186202),(833,94569275457552),(841,94569275523096),(858,1085489020795486402),(859,238047958712342),(874,596757225045801650684908077250),(875,11745214507),(877,819735405792378934),(879,837749804301860922),(880,1558304301117038618),(882,4722803382067185033238),(883,14315123807345938333762),(885,981864992377716826),(887,1008886590141939808),(889,2842959),(890,2810167),(892,1558304301049856026),(894,1414180314733232157),(896,73148055835457595490033799),(898,74962293200719307437867208),(900,1558304301049856059),(901,9150666052579115155622),(902,15089733922307694616582),(904,14942272563556993163270),(906,8412728729037172129949),(907,100067102228534),(908,1044962120163614886),(909,34760011924706101771681818),(910,1044962122311000233),(911,1630361895557619754),(912,100066833702966),(918,576519580135342127),(940,130307430113448),(945,8486475169636829118547),(961,123155772473377),(1003,1026942225639678146),(1004,131951596937240),(1007,1288079525166710806),(1008,3449209),(1009,1008908577555570715),(1010,1035947773545725979),(1011,1053965465691201632),(1012,601706563661441653645049716765),(1013,8412728726839155589314),(1014,70376865300568),(1015,5821645838195909679006824595316762),(1016,576514084523606048),(1017,3481959),(1018,9150422813659485626426),(1019,70376865300584),(1020,74962256293719262832951494),(1022,11142297321521979711530),(1023,3506304),(1024,8043483048051938164750),(1025,70372435574806),(1026,15532622434706970304559),(1027,1288079525166710798),(1028,11142315338119512449038),(1029,2842752),(1031,123157853167712),(1033,118211527385238),(1034,38690090857701260938379296),(1035,963850593868234838),(1036,3514721),(1037,3481935),(1038,93693927983656080322551830),(1039,132506252411081),(1040,38689205310393581574504470),(1041,9150598488137800417432),(1042,2842939),(1043,3416379),(1044,2580767),(1045,4722852921662146830365),(1046,576514084792041504),(1048,127005875364010),(1049,3481903),(1050,157783609884694),(1051,222849156487367541195838472207),(1052,4722830383871055749134),(1053,1040432131183337622),(1054,9150593984536427307062),(1055,3416445),(1056,3514655),(1057,265742617940377626),(1058,576519582350270546),(1059,2176963526167573512214),(1060,3383631),(1061,4169401060405654667278),(1062,3416411),(1063,127005338452137),(1064,125356876357800),(1065,157785287868430),(1066,9187528005075795230806),(1067,16644833409),(1068,8929260079443331440723),(1069,15503745190),(1070,13208413754460270542886),(1072,102816082436235),(1073,118211795427475),(1074,74962256266689966742110352),(1075,1035930179346415643),(1076,70370891841550),(1077,102816552386614),(1078,16175014089),(1079,3481969),(1080,1630361895557636173),(1081,123159933321309),(1082,1414189110826229786),(1083,136351657074840),(1084,16174129257),(1085,132506856030377),(1086,118761685803158),(1087,8486484158686758821927),(1088,100063209406518),(1091,1878064824006098994),(1092,2170465435547780508135207559380998),(1093,1693419988130209817),(1094,11142315338119445266446),(1095,571996609764141094019411664918),(1096,9150422825756194070571),(1097,3121467),(1098,123703179239517),(1099,13651108582383788974135),(1100,3984978655113130663962),(1101,11745468558),(1102,13355929156955450859567),(1104,132506722107501),(1105,170430141227058),(1109,118211594215559),(1110,8412710711340798935190),(1111,9187505493132019597506),(1112,68916926151810173283926151),(1113,13872528070710125060121),(1115,3948017612971300880406),(1116,1914089222441615402),(1118,599232499111764944048062873734),(1119,66528171745309),(1120,11543978038),(1121,1013428677844312214),(1122,8892357587952331268290),(1123,1288079523354746894),(1124,15101264077),(1125,1117016417008984216),(1126,15101296841),(1128,1585329197751697440),(1129,8412728721890614984857),(1131,123709555384477),(1132,981886983817895994),(1133,123709823754385),(1134,8121114712),(1135,576514084792107040),(1136,576511335945879578),(1137,8892357587952868188354),(1138,53332421525578),(1139,247615514018863101733507317766),(1140,127007620407462),(1141,157783878352922),(1142,208922041385076),(1143,4169446096399981994010),(1144,1630365194696540234),(1146,136905372786896),(1147,2028466291749516060052333485178886),(1148,16108036313),(1149,8412728726838417309849),(1150,9187564041576979857602),(1152,1288061930967343126),(1153,8892357587952868016281),(1154,7674746346957826039948),(1155,1117025214578606253),(1156,70371898556442),(1157,109960827576454),(1158,188569935560726),(1159,2744448),(1160,70373710807054),(1161,70370891874326),(1162,70370891841553),(1163,1657386792527921249),(1166,3408000),(1167,70372703944730),(1169,8590884972),(1171,576509136654090262),(1172,576514084523212829),(1173,8486511180284925698087),(1174,576509136654090295),(1175,136351992578168),(1176,576493191252230170),(1177,8486475169637500256450),(1178,981868291314892833),(1179,1540287703315832914),(1180,1288077325875019802),(1181,70376865202264),(1182,13208413754460270772294),(1183,576487143736950822),(1184,8560329705974331408578),(1185,1121530463808970968),(1186,62128917282904),(1187,15200693630821462573088),(1188,1396179110363324454),(1189,75264524628598617919791298),(1190,190222692999197),(1191,1117012566838542363),(1192,1558296054712582203),(1193,69521536631065378811347138),(1194,70372704010266),(1195,576514084724932640),(1196,576519582283071558),(1197,136350717116444),(1198,9150675054829694582880),(1199,576519582283071502),(1200,1504258906229702670),(1201,157232310468625),(1202,13577380161131920097297),(1203,9187573055923462799573),(1204,2028456387322249135360833805762570),(1205,123708816728209),(1206,12507189738243388162054),(1207,127558852591655),(1208,4722875448457517555741),(1209,9187505493131415617730),(1210,576486593645559822),(1211,70371898556438),(1212,229255355785245),(1213,7342218522535402225678),(1214,1932092624492707862),(1215,1540279456911474743),(1216,247615514129584100224161562642),(1217,1080966175620202523),(1218,1540279456911474713),(1221,132506923630765),(1222,1855549574514278488),(1223,1089990971021205705),(1224,1950108670390321181),(1225,118761684885527),(1226,136904298954965),(1227,12987084341976047550493),(1228,190221619183645),(1229,1657386792527921232),(1230,73148498570860252624249006),(1232,14462706768234112671750),(1233,1504264404458881038),(1234,102266125484090),(1235,163425616307353245215308726278),(1236,9150666051479267508390),(1237,183624683593798),(1238,1558304301117038651),(1239,576519582350270523),(1240,16175169617),(1241,8892357587952868163778),(1242,1012735900393173226457181380626),(1243,104580053358429769665429575),(1244,8929206035155875692742),(1245,208915330392156),(1246,1085494518957662409),(1247,133052451061874),(1249,16175169737),(1251,100957481266341228285886534),(1252,8929264583050610270409),(1253,8412728727937257513105),(1254,157786026164253),(1256,576522881220706336),(1257,8560329705972183711912),(1258,8892357580805304238225),(1259,75264561580636860640370904),(1260,1121529364297220297),(1261,13208386729564038815782),(1262,190770636734478),(1263,136350717419640),(1264,125356071026856),(1265,132506856521900),(1266,8080646800015084404883),(1267,1040455773099180166),(1268,1094503917638443174),(1269,11745444009),(1270,103371644061172647422779414),(1273,8892375604000980631746),(1274,126456052375686),(1275,1504261105521393734),(1276,1504261105521393678),(1277,72543703619657961527541904),(1278,8966153565944704819334),(1281,119857237205085),(1284,1013429777423040668),(1285,8486321992267675230262),(1286,121510666248348),(1287,123709689503900),(1289,8412728724089973784721),(1290,1062978720112394410),(1291,128655344132265),(1292,136905372827879),(1293,72846193360509896266252482),(1295,576519582350270490),(1296,517976086736068650),(1297,1103505618395398300),(1298,9187505493131415535773),(1299,9150548930945954291766),(1302,1117025214175486120),(1304,1117015863091470423),(1305,208914793455708),(1306,13208337187767973240879),(1307,131955691233424),(1308,1117015867252736089),(1309,11745411211),(1311,136905372811433),(1312,1080963972637270070),(1313,157233317101590),(1314,8412728725739174199490),(1315,157233317150742),(1317,129204361732238),(1318,1067481767030939814),(1320,11745214503),(1321,1974501),(1322,1117025211021385901),(1323,1711429987989151773),(1324,9150675058121249792105),(1325,136350985945208),(1326,1062225701984066208323351543830),(1328,1089988765688963158),(1329,13651113095330339184727),(1330,68917073748281861346967709),(1331,136355684065397),(1332,1117025760038944885),(1333,15235121320),(1335,1090003059340124272),(1336,1117012564825276509),(1337,1116992770998689846),(1338,13872528070710125273191),(1339,132505111470253),(1340,1612345298024849446),(1341,1396179110363324438),(1342,128654404550762),(1343,576510784042172430),(1346,119857236893723),(1347,10552519480646496944142),(1348,75264524642109965081100456),(1349,4722848400468588486673),(1350,1008926170479853643),(1352,11744403495),(1353,117657945169943),(1354,8633913996085943459883),(1355,123156846411872),(1356,8633913992245572591751),(1357,837755298705260571),(1358,579425458483194356601281904807),(1360,117659959230487),(1361,123154966257689),(1364,126455381295206),(1365,3473521),(1366,183623408468015),(1367,170430141227046),(1368,1288061932712206361),(1369,62129588011025),(1370,3394610777814538207258),(1371,136905372786861),(1372,14942313113000029519938),(1373,15052993577442286829634),(1374,1040455773099253926),(1375,222109000056931),(1376,1558357077675171899),(1377,1914089222441812010),(1378,14351864159359312551942),(1379,576522881220673568),(1380,9187564044875984593067),(1381,62129588420650),(1382,132506990682257),(1383,68917073725759463754014865),(1384,8412728726287990104209),(1385,8412728714190879137937),(1386,9187573055923462774873),(1388,576514084791648273),(1389,1396207697397170198),(1390,1396207703839662130),(1392,576514083986341917),(1394,265735469504053262),(1395,8412728726289198366865),(1396,14942159963120948363279),(1397,14351864157160289263626),(1398,8412728728487013326993),(1399,576523978181894170),(1400,1693419988130340967),(1401,1288059732145324039),(1403,8892393607399474339980),(1404,132506252443793),(1405,70370489188366),(1406,1585329197751689248),(1407,1053944579131539622),(1408,123709756670109),(1409,1288079525166833696),(1411,9187505493132220924098),(1412,75264524628598619060584605),(1413,9187527987483609186358),(1414,131951059804241),(1415,131956428775520),(1416,1080983767806246939),(1417,576510784042172438),(1418,4722848400468722704410),(1419,576519580135317530),(1420,1693423836756484184),(1421,981902378725490711),(1422,16617195854582279560451134473835200518),(1423,15571148995),(1424,4722803382066446860314),(1425,837769592356388891),(1426,9150639005139001606187),(1427,127006680727726),(1429,13208413754460270772311),(1430,995412625906122888),(1432,131952939434096),(1433,111829881506892948957519927),(1434,594245071879327059109264850984),(1435,16175153384),(1436,1053962166686457949),(1438,16175136941),(1439,837755299107913761),(1440,108203104088588605979025455),(1441,1288061931168702478),(1445,950329897300754523),(1446,1414189110826229789),(1452,72542412068313880431288347),(1453,85772108308513),(1454,1080990361923018823),(1461,12987084341976249335840),(1464,83572548182049),(1469,133052182536306),(1473,119858043002970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ca18fc7e90f45 0x1e8c08188ef0a4e 0x9121fbc6c50e92 0x4fc36844358206) (w 0x204c19044718d5e 0xe1405d88c9084a 0x2963d280a512ee 0xe1421083dd09a1)) (q (w 0x2cc45348a7d152e 0x74022824d09f2 0x29224dc2310a5a 0x230a040c66d0102) (w 0xc4c2c28a130fd6 0x133411689a8899b 0x94c0ec8169099e 0x20421b82310466))) (q (q (w 0x174119820903ee 0x20624d801d008a 0x14ac33682150149 0x26fc45f8350814b) (w 0x214c48041f78706 0x197c35786d10eaa 0xde4031842107ba 0x36c234803f04f6)) (q (w 0xbec26680bb045a 0x7dc0b481d9099e 0x283c24a82310466 0x20429583a1014a) (w 0x8c424d801d008a 0x206104805d0466 0x19da052c3f70f49 0x26a210ac7511566)))) (q (q (q (w 0x25dc05d822f09ee 0x2d643f78a86845b 0x5b42af422f8c26 0x8bc124822d042a) (w 0x4d210ac0770cda 0x1d4434c8747027e 0x2a1409e41358d76 0xdec13d813510a6)) (q (w 0x3c50987eb0676 0x36c01f806300fe 0xbec18984cd0176 0x94c0ec8169099e) (w 0x11405282310466 0x8c42938215003a 0x1494294801d0466 0x1fe104805d0102))) (q (q (w 0x7ac12581d504a5 0x1fe104807f0312 0x13e454b83850301 0x296127807e8103) (w 0x17411880450101 0x20603f8251003a 0x15fc58180e90279 0x1fb4089853d00ee)) (q (w 0x269453483510d26 0x944040852b0466 0x29400e807f0462 0x12cc08988988103) (w 0x26945988a7d06a2 0x149411882510a4e 0x1fc052801d0102 0x8c41e383c480ff))))) (q (q (q (q (w 0x1fc10480818312 0x10c42948426814b 0x8c41e280a501b7 0x24ba03fc20900fe) (w 0x133421140a58462 0x23bc57283dd0176 0x3ac346895b0206 0x1ef43e58b2500ee)) (q (w 0x1d5c11887250f9e 0x8cc3584181814a 0x1b4c03b8801027e 0x14ac4ef807f0eae) (w 0x17405282310302 0x1fc39280450f52 0x3ae03480ea80ff 0x36c104808100fd))) (q (q (w 0x1fc0c482311352 0x207c3b1407f8412 0x2aa41c2842b08fe 0x5ac53e89bf14d2) (w 0x114407808189f2 0x14b4118824d09c6 0x63a06dc07f00ba 0x23741c28a470176)) (q (w 0x60600e87ff1082 0x1b443aa8b4d0f91 0x8261cc8748831f 0x1a8c10483550d89) (w 0x1143ff82331082 0x19b40c042098462 0x108a0c0c01d031e 0x63c0c0831d067a)))) (q (q (q (w 0x14f42b08233003a 0x124c59e81f68303 0x8c40c0852b141e 0x7402e820900fe) (w 0x20402e418181b6 0x20603f82510462 0x108449983ff1339 0x14ac27c8385103e)) (q (w 0x5ac00e82090102 0x604128805d01b6 0xb1a040c07f0462 0x18142b089df0b72) (w 0x158c3ff853d0ca6 0x2043928231014a 0x25740ce891e8103 0x1d2436281030e92))) (q (q (w 0xa9206dc01d008a 0x141c2d341818a56 0x2cc4cc85390a0a 0x10d4295879907d6) (w 0x209c426883f031e 0x40c09c85770ade 0x63e35786d10eaa 0xd420cec3eb1375)) (q (w 0x1ffc4208383118e 0x8cc349813f00ee 0x8c412683830a5e 0x2cf41ec81f68413) (w 0xe14236842106fe 0x2ec27f88dd0a2e 0x63c2b188690c92 0xda410f80770cda)))))) (q (q (q (q (q (w 0x63e10482330462 0x241426d81dd04a5 0x63c0eec31b063a 0x8c410480db0466) (w 0x36e03f805d0102 0xff40c7ca5311c5 0x3a434941f782d6 0x201c09e823311ba)) (q (w 0x82608987ff1082 0x2a5c10481f706a1 0x1dc12889a5008a 0x36c128824f137e) (w 0x36e02e807f0462 0xfe41fd850d04f1 0x8cc0ee809683ef 0x7dc1ee80a5043e))) (q (q (w 0x1ef43bc805d11c6 0x277c03f80450f52 0x204118801d01b6 0x1d2418f86c480bb) (w 0x231a022c01d008a 0x1d1c35d867700d2 0x20403b8a868103 0x20633687ff1082)) (q (w 0xc7426d81db04a5 0x7402282330102 0x1fc29485250a4e 0x44c48f404580ba) (w 0x149c1a84081835e 0x9444d28a7d0102 0x14a400e8231008a 0x1b82022c05d0a4a)))) (q (q (q (w 0x113c022405d8c0a 0x7544f0408180fe 0x2040c481eb0462 0x11603f804514a6) (w 0x1d5a03fc42b1655 0x2ec48a40818b2a 0x1e603c81c2812f 0x13ba052c6f313ed)) (q (w 0x241a06dc15502ae 0xd7449941c3897e 0x826215871e83bb 0x1c0210ac32f064d) (w 0xeac224422d800a 0x98c12f837a845f 0xa9615f83208493 0x9e2163c4c509b5))) (q (q (w 0xeac1d487bd0ef2 0xc6e2d58a7a8627 0x3b407780b5006d 0xcec10b84fa806f) (w 0x120c1d740b58a16 0x3be51f8a8881db 0xc7e1ad836309f5 0x94a193c2a106f5)) (q (w 0x1dc413c432f90ee 0x2e407d43798f6a 0x29605286e08173 0xdea1ccc7470ea2) (w 0xaac150852309e2 0xebe29f85168743 0x202a1e2ca4d09b5 0x1aec3a9894d0a82))))) (q (q (q (q (w 0x106a1e3c7470ea2 0x202a1ecca8511d6 0x1dc00e43f78a7e 0xfde1fb86e0884f) (w 0x10c629f85410f9d 0x214c145444f808a 0xc7417d852900ee 0x7c4230831e8517)) (q (w 0x28ea0aec15d00fa 0x2c10b831f08c2 0x22c4145801d02ba 0x2ec49988c904ee) (w 0x283418e852906fe 0x28241ad837b04f6 0x2cf4535415d884a 0x85c11b831f08b6))) (q (q (w 0x14a40ae866d01aa 0xd6c1bd837f1266 0x28245068425063a 0x126e0f7801c82bb) (w 0x206c17b806300ee 0x106c1ec857b034a 0x1b0c4ac86cc89a7 0x1aac4b886a089e3)) (q (w 0xb6a27bc13f054e 0x4f227cc06300ee 0xc7c23084f910a6 0x13c427b80d5042e) (w 0x9ec05d84d30862 0x11862928a850a52 0x116c05a80a9063d 0xdfc1bd85290a46)))) (q (q (q (w 0x57423040a986b6 0xdec1bf842505f6 0x28341ad89330152 0xe62054ca091446) (w 0x2d63a386bb020a 0xf6400e81a51061 0x14a417d80b50516 0x57618e866d0a4a)) (q (w 0x13dc36180a50d99 0x134c1538541150a 0x2d405480d902ba 0xdec1bf827b0176) (w 0x282417d835b1266 0x14941ee8a0d084a 0x44c1fb40a58a52 0x1e4422487b10f7a))) (q (q (w 0x14941ee8425118a 0x1ec2054c0a507fe 0x19f205ac791116e 0x366589886900d6) (w 0x57639a80c30d4d 0x1e4a145c11307a5 0x1e543cb879b0592 0x118c3ff86050516)) (q (w 0xdec218832309ea 0x149415582a10742 0x15044d742c985f6 0xde43c887b10733) (w 0x109416483798e2a 0x10041ff852507ba 0x1c52054c0a9014a 0xdea164c74d103e))))))) (q (q (q (q (q (q (w 0x150421282a11696 0x1d4438a82c90ea6 0xf74054874d0e8e 0x29605285290a4a) (w 0x27da054c251058d 0xaec42485fd136e 0x2dc455186a2858f 0xb7c18f811e8593)) (q (w 0x29ac00689c301c2 0x6840548011000e 0x94452984c513c6 0x294054c4050a4a) (w 0xe861638946823f 0xa2a1ecc9d10f2d 0x182c1bf85fd0646 0x150c04a84170176))) (q (q (w 0x18c36b801c812b 0x18bc4038b030946 0x254430386030afe 0x1e343d18a8d0966) (w 0xb9c04643f78f4a 0xd6c403840300c6 0x2ec303837f0afe 0xbec58688b712a2)) (q (w 0xf641ee83a10576 0x2521d0c54307ba 0xe843ca87c7060a 0x25629283dd07ee) (w 0x17f41d0c6531465 0x1e343d18a8d12a2 0x150c4d743d98f4a 0x118e32a879688c3)))) (q (q (q (w 0x29f2230c54308c2 0x1aac12884d3846e 0xf6423084f1828e 0x101429283dd012a) (w 0xe8204ac0a5023e 0x47c3a98305058e 0x2543a487470ea2 0x14a429283dd014a)) (q (w 0x2960d7801c812b 0x47e15d81091569 0x118a163c4311015 0x107435a43a18862) (w 0x2a60548095080b 0x2a1416386e10741 0xe860618b12858f 0x1aac218844f0e72))) (q (q (w 0x572230c2c70f2a 0x118438a80b5089e 0xf741d583ad0752 0x14941ee80a907ee) (w 0xb7c35a40b5812a 0xd74202815d8806 0xb1c27b86cc87ef 0x10041bc42c78862)) (q (w 0xeac1d683a9058e 0xfdc1ec835d07ba 0x25429283dd016a 0x2d4205815c816b) (w 0x1e5a0aec09506ba 0x20fc51942c7935e 0xb1c18284130c1a 0xb1c4a287c6858f))))) (q (q (q (q (w 0x5742a1838507ba 0x2d604a8525016a 0xf1a0aec7d70d69 0xb1e3a683a90e2a) (w 0x18c035808d0ced 0x100c3a482e71096 0xaec0548753058e 0x1d343a387510fae)) (q (w 0x2541c2835d016a 0x236294852507ba 0x1b6c44787050ae9 0x10741d5853f008a) (w 0x100c18983850176 0x4c13582490b0a 0x9a412f826d001e 0x149404682650012))) (q (q (w 0x2560bb8974811b 0xa2a054c2df0865 0x1e8a05ac1130ce6 0x8e41aa42c7943e) (w 0xf1e18c842486f3 0x68e16f82e70345 0x23c21ecc7e70f49 0x2c0c3c643f78576)) (q (w 0x59c22289d28807 0x20d409b44058886 0x2dc06a80fa88c3 0x13d60a0801488c7) (w 0x254a27bc42907ed 0x41410844f986b6 0x1ac4369873f0a17 0x146606189768a2f)))) (q (q (q (w 0x25ea2acc3950c79 0x157e1bf83810646 0x56a2b3c0c3148d 0x16840ff456f837e) (w 0x7761ad81dc83ff 0x25122bac543161d 0x1ac33b458b870a 0x16860a386988b2b)) (q (w 0x169e0618835148d 0x23449981dd0521 0x67444986fc83bb 0x1c5453289c88523) (w 0x91444989ba8b57 0x176e32681dc8b73 0x10942fec6b50845 0x642306c7750bff))) (q (q (w 0x226c0f5802b046a 0x26fc0b28ab703aa 0x31c2ae46138472 0x108427c87890502) (w 0x8d411d873d0d5e 0x184c39184d908da 0x2adc3e181db062e 0x23141da8239137e)) (q (w 0xed63ba87b90c1a 0x26ca27cc90d06e5 0x136a2aec7810eb6 0x19c43c8460d83b6) (w 0x26cc17d87ad0f62 0xdcc2fb881b0846 0xe1427d82631542 0x14943238235077e)))))) (q (q (q (q (q (w 0x15761d585270aba 0x85c0098a531365 0x8d4294855d0bef 0xc8c2fb84fa8abb) (w 0x149432382350aba 0x5ac076455d8a52 0x120c1158b3d14d6 0x147c29283ab0aba)) (q (w 0x25e439c40ed8842 0x15b42bb86b90e5e 0xfac45b451f826e 0xa043df86cb0f26) (w 0x80c27d832306ee 0x2a142bc851f0bea 0x4d2101c6470836 0x3b209ac2030b2a))) (q (q (w 0x137a076c3b5132a 0xdda101c165098a 0xc5c2a6451f8502 0x19b455081348a9b) (w 0x8ec11a8943035a 0xed429485251446 0x94404682fb063a 0x4d61da80ed084a)) (q (w 0x5ac18f87151411 0x112409a8a6b01c2 0xed4076854d0472 0x1aea070c3b50a4e) (w 0x4d63a387510ae2 0x38420e852109b9 0xac0c840e181da 0x3b611c89e08057)))) (q (q (q (w 0xed60f585b703dd 0x157615d85a90f09 0x15b63c989610ef5 0x1e4c3bd8a350e5d) (w 0x4dc3ef8a9a8ae3 0x15de4c88606826f 0x8e42d4c5411661 0x17de035813a8b6f)) (q (w 0xbda116c0290459 0xff42d546138c72 0xe5c1ce85d08b57 0x18e603b82f6872f) (w 0x191e17e83e1082d 0x155a32cc0bd0aad 0x105c17a8abb009e 0xd3405085c68ce3))) (q (q (w 0x4a60948088869b 0x944339c237137d 0x1abc34dc6d10d0f 0x24235ac1470286) (w 0x26fa36bc0fb0fae 0x17a2094c129033e 0x664058892d006a 0x16c04389bf0432)) (q (w 0x93c1b08359025a 0x1e241c284231426 0x1514022873d0fd6 0x25ac56888af0fa2) (w 0x1ad43d387b90eea 0x1c54158808e806b 0x21dc0948035083a 0x1fac2a2804501be))))) (q (q (q (q (w 0x25ac56888af0fa2 0x1ee43ba86b50f4e 0x23c1588822806b 0x1fac01a87cd063a) (w 0x1e9c4b58ad1115e 0xd63dc87750d6a 0x24202dc31d0bf9 0x108c043c2b10256)) (q (w 0x2b4445787eb1046 0x1dd435a87a712d6 0x3f457d40df8f72 0x20c3eb8361025a) (w 0xd403180df1426 0x15143578789018a 0x1f443f5805b0f9a 0x1dd44b58ad1115e))) (q (q (w 0xd635a87a70f72 0x1abc01a81450d15 0x10cc47d403588e2 0x1dd43dc84250846) (w 0x16e01a86b50f4e 0x108438a81410da1 0xc74462868b076e 0x1dd43dc860f00b6)) (q (w 0x16e01a86b50f4e 0x50434586d715d9 0x3e40ec82510da2 0x1e9c3ba87b901ee) (w 0x20e01a86730d6a 0x17a43028ac100ad 0x2c43ff80210076 0xd6c3cc811d01f6)))) (q (q (q (w 0xc64509864d06ca 0x86436881410d16 0x7640ea82510eaa 0xf743ba87b9049a) (w 0x15140418421084a 0x8dc11d86730fa2 0xd435a87a70466 0x4f202bc05b0f9a)) (q (w 0x18c57d40839082 0x40c0a0868b0112 0x76412887550da2 0x3c43e88545049a) (w 0x1f3401a823b0ce6 0xd602b80bb00b6 0x24202bc3bd078d 0x16e02f812d01ea))) (q (q (w 0x22ca048c18908d5 0xcac47040df89fe 0x3ee19583d681eb 0x7ca08ec42b0f95) (w 0x292c094c00d000e 0x4b62418b1e8257 0x1d6a0f9c20d09f1 0x2c7c4a042b18492)) (q (w 0xd86195837686b3 0x4de20d81370e8d 0x26121b2c0631135 0x17e41bb43bd8726) (w 0x11c62ae82f48837 0x2c7227cc8871239 0xfa41f383d70582 0x2114141827d109a)))))))) (q (q (q (q (q (q (q (w 0xb0615d8669123a 0x1576220843b08fd 0x12960a981570949 0x19a42ae82570581) (w 0x247431584a50656 0xbc41bb42c18576 0x1952178c3d7027a 0x11740f544a58a82)) (q (w 0x1ec01d808e8abb 0x23e11b88508077 0x8cc2fec13f0d3d 0x1660d680590d82) (w 0x166c36082370bf9 0x16602c824d049e 0x240a2fec8b90cc9 0x137234fc60f0e2a))) (q (q (w 0xb414746b5890e 0xa3e126859a805b 0x1b8e25985411245 0x7aa31dc3050c75) (w 0x6b2015c1ef0056 0x8e414746f38a5a 0x2982380c1ad0dfb 0x28cc29b83eb05ae)) (q (w 0x1c043c585630ca6 0x93c36085410966 0xb5e0d686f30f0a 0x7c423382a10059) (w 0xb624381870d6a 0x6b4379822b051d 0x1fda147c2d70f0e 0x7040dc89e308da)))) (q (q (q (w 0x14b44f144678a7e 0x1c0601583b502ca 0xb5c3c381ad08ce 0x6e40764467851e) (w 0x1e2c380c7010f02 0xb5c3c381ad08ce 0x1c040d64467851e 0x13fc3c582d70f0e)) (q (w 0xa3e3c4828f08ce 0x20b41fa824f0d81 0x1640d6831d0efa 0x119e17d82d70f0e) (w 0x1dec15d852d0f09 0x19ec03682f50a5e 0x119c17d87ff0bc6 0xa3e1478713035a))) (q (q (w 0x10ac42a81e10f15 0x14bc3bd82bb093e 0x137426d846d0962 0xa3c3c482d70f0e) (w 0x18bc2b186490f0a 0x7860d686f30cca 0x78429f86fd0f15 0xaec2fe41e1835a)) (q (w 0x4ec06680fe851f 0x14a40f040ff8272 0xcac37c41ad835a 0x10820f0c72f0e72) (w 0x12c2e342d78c9a 0x101c4a8809d0696 0x4e400b86051642 0x40c48987ff1082))))) (q (q (q (q (w 0x119e41688df0536 0x17f61c3838b0ba1 0xc0e18182ff0ba1 0x249a33dc54315c1) (w 0x13fc33046c18502 0x1bce18b864c8cc3 0x1b3237cc2c10f2d 0x2c6c1ba46fd87d6)) (q (w 0x44c3a9465d8cba 0x76c26247018f2e 0x17063f985c0898b 0x152a382c7f31469) (w 0x83449847138096 0x142e4e6850a8e4b 0x83455888290869 0x1d8e2a087fe8e8b))) (q (q (w 0xdd41bb834b066d 0x1f3407087d08ecf 0xb723bec5410a7e 0x51c35442dd80aa) (w 0x25ac58347d38f42 0xa041b047d58e2a 0x1f6e2fc89ec86c3 0x135a3eec44915cd)) (q (w 0xc2417b44d7918a 0x1fa603586748fcf 0x1dc23f7c1891579 0x31c1ba47f7825a) (w 0x200629287a28ff7 0x112405c53f14b5 0x14fc497480d90ae 0x123e24789f2901f)))) (q (q (q (w 0x1372408c38d0829 0x111c3ac4823891a 0xc4e1d183128eb3 0x2daa417c543132d) (w 0x92405548318a86 0x47e1f5811e8157 0x28ea06fc53f01bd 0x294c0ae48358332)) (q (w 0x212e124893282bb 0x80a1e0c4490781 0x5ac09442038342 0x13462a084d08253) (w 0x2052429c5431251 0x9240ee48158a7e 0xd3612d834c83bb 0x85232ec3690cb9))) (q (q (w 0x9242ed421584b6 0x168e29f85a28bb7 0x19c201bc14b006d 0x117425746718a86) (w 0x15450a84d908bb 0x6ec0f584bf03de 0x21560e081ee80ab 0x6f22dbc5b70861)) (q (w 0x14fc33041bd8a8a 0x15262a48ac68cc3 0x1a2d1c5110b45 0x34428f485f846e) (w 0x13ce279837a8a3f 0x131421282af09bd 0xabe0228431101a 0x1852441c53f0089)))))) (q (q (q (q (q (w 0x1bcc157488583ae 0x220c3de877904f2 0x11421883fb07f2 0x192a157c52b101a) (w 0x2334249852b167a 0x1142188231055e 0x2c9431943f9901a 0x202c12887ef0da6)) (q (w 0xfe42958527086e 0xedc49786b10eae 0x26cc21082310f16 0xabc3de877911c6) (w 0x14fc40680450862 0x14fc3cd42af808a 0xfe629f868c876f 0x138a238c4710ad9))) (q (q (w 0x1dc00e84311136 0x1ac34144e380c6 0x138e27180448adb 0x18ce118880b0089) (w 0x18cc0ec81db15ed 0x18ce406831d0466 0x1b4c3e58891023d 0x1d5a3f7c1df0a7e)) (q (w 0x260417b48838a7e 0x180c2b9881b0166 0x1e2c19583d30c0e 0xad4257845b06f6) (w 0xf52059c7bb0e0e 0x424059860393ba 0x14fc35886d30296 0x75411985250efa)))) (q (q (q (w 0x220c1db863307f2 0x2cf41ad834907ba 0xc44204841d0c2a 0x93430682fb008a) (w 0x203415784e304a2 0x72059c23103b6 0x5a405987ef0306 0xedc0ed81d504a2)) (q (w 0x9340228883055e 0xdc2b585a48167 0x1eec35886d30f16 0x96415b853f0e0e) (w 0x42429f86d2806f 0x146c5384183876e 0x2cf43be846d09ca 0xf5c0d786fd0a4a))) (q (q (w 0x21343f08247048a 0x17942ee85df0ac2 0xbec27182f50c06 0x10841c283b70c1a) (w 0x295400e880d0166 0x11412688830306 0xda123c2af04a2 0xd243be871b017e)) (q (w 0xc4c46285250f16 0x1eec3588a710f96 0x5a429f87790e0e 0x183418882330396) (w 0x10841c2863307f2 0x220c0c1880d0166 0x91c15d8251049a 0xde1578045076e))))) (q (q (q (q (w 0x11401b82311015 0x44c0414037889e 0x20e2a086ce808b 0x200201bc235006d) (w 0x1e943a4878d0732 0x243c18540b390e6 0x2d6c2e786a2817f 0x8ce11b87d28463)) (q (w 0x8d635080c30e5d 0x1cc435180c31005 0xabe0dd802a848f 0x1f6002800b00f9) (w 0x1cc435180c31225 0x1e8c1ec828e856f 0x2b621ccc5750f1a 0x4c417a43d98292))) (q (q (w 0x21a220ec6e10576 0x18f2227c1470186 0xf9423344e38696 0xd7e1af850e87cb) (w 0x119e55185f70cfd 0xdda058c0d50161 0x1cda28dc2290dea 0x1f5c36a456b81a2)) (q (w 0xdc0d6435d86ba 0x177603182f88b9f 0x15aa2efc3050ea5 0xdc61b983710502) (w 0x105420c83011575 0x289418c87d4882b 0x29143f58ace8833 0x234298456b92d6)))) (q (q (q (w 0x120c1ae89d68bcb 0x101c412862086bb 0xa4610682908c67 0x182231ec3ab0bb5) (w 0x3c00984f589ea 0x178439c467f8012 0x178639d86b90cea 0xdda36ac9b90f11)) (q (w 0x101e19584070be6 0xa8a2f9c4b31335 0x8dc0b542a3950a 0x21044b1867482d7) (w 0x1bd648987ff01a2 0x1e4a37ecb230e5d 0x1e6c3ca877b00fe 0x1dee293808c80ff))) (q (q (w 0x1b023c5c00513f9 0x13844ec47ef818e 0xb3416a849e9003 0x286417088f4859b) (w 0xcec1d3837e85ab 0x1d44215874e85c3 0x20365058738874f 0x2012240c6290901)) (q (w 0xbe404a8663093a 0x6da24ec281121e 0x1c4408981b78b22 0x20e457d81cd0222) (w 0xa142e34591812a 0xcc4194871f009a 0x1b8417c82cd052a 0xaec4fc88450856))))))) (q (q (q (q (q (q (w 0x1814332862f1036 0x69c48f42cd8ffe 0x9c44f941a792aa 0x122e24587690f5a) (w 0x53e183814f0fe1 0x1e3c3db8a630efd 0x2972314c4410876 0xb5a370c7ff0fe2)) (q (w 0x1c2c23242d780ae 0x1dfe46e86d28e17 0x190c05186e30859 0x158c3248a750cc6) (w 0x2ae4373861b0bce 0xfc43bf838d0736 0x1af436383e307da 0x1b1436984ff0a8a))) (q (q (w 0xe6e32f86d28147 0xe1446e40a38146 0xe6c44a80a28d7b 0x2ba455f40a38da6) (w 0xe6e0d788090ffa 0x160c5748095085d 0x7d40fc855302c2 0xe6e0d786450736)) (q (w 0x26f20f9c32b03e5 0x137413c82a109e6 0xb541d289671286 0x13ce241812d14a6) (w 0x212a2a9c3ab0849 0x9440084327864e 0x49407383768023 0x181c30085730bea)))) (q (q (q (w 0x39e195871b07a6 0x148a092c2511349 0x15ce2108a0906c6 0x160e0ea8ab70769) (w 0x54c0ab871f0df5 0x191612689e28c03 0x294c12681a113c1 0x7ac0b684608eff)) (q (w 0x19163bf8644900b 0x294c01b858301d9 0xed644283b48b07 0x74a412c1a114b5) (w 0x934339488580d2 0x108446d88ae8ce7 0x1c8c01a8518910f 0x19cc35780370e7a))) (q (q (w 0x150c3be87a68ce7 0x89a339c673111f 0x69e29e85b5034e 0x1ffc42080351605) (w 0x19cc39187990eaa 0x113c39e4891911e 0x113e03b8543006e 0x1ffc4208b430d35)) (q (w 0x1dc22786af006a 0x1c8c33987550a86 0x183c3268902889f 0x1f243be8a8a8d37) (w 0x2bb434581fb0a56 0x1ee43ba869b0f9a 0x3ac29587c883f7 0x7ec32680570d16))))) (q (q (q (q (w 0x1ee43ba869b0f9a 0x1df428c40eb8eaa 0x1e9c07586af006a 0x1cf43398891089e) (w 0x1932075c723006e 0x7ee47e83fb1296 0x17421fdc52f0ea9 0x237c3f883df0602)) (q (w 0x1ffc40c8647072e 0x244c04e83d6889f 0x14663ff8605021a 0x1a2a1fdc3fb0f31) (w 0x2ec01a891510c2 0x7ba339c0eb0a86 0x2ec075886900c6 0x211447b84e28e47))) (q (q (w 0xf8c14d80750c8e 0x1c0c3cc86570ca2 0x158c30587c90f6e 0x150c4898869008e) (w 0x17a4049852f006a 0x3ac01780bb0ce6 0x17dc345402f8a5a 0x1ffc42080eb10c2)) (q (w 0x1e9c01a877d0176 0x1df4391429b805e 0x138e01787a7006a 0x1b9c30d827f085d) (w 0x194033854b0aaa 0x27e44fb868b0692 0x1c0c17d831d118a 0x1dd43dc87b70ee6)))) (q (q (q (w 0x12cc25a87cd09b6 0x1f2438f828f0962 0x69414d85e90126 0x178c297879909c6) (w 0x1df4332862f0ffe 0x196296802f0f4e 0x1a2c127824d00c1 0x19c01a809680cf)) (q (w 0x19400180230052 0x8e01787a70efa 0xcdc0bf85c90b0d 0xbe182867a8053) (w 0x247a032c3930ff5 0x7540154067911e 0xdc075825302ca 0xcb406582f0812f))) (q (q (w 0x19e033875482ff 0x9fe07581a50382 0xa6e2a1803512ad 0x1b8a178c659072d) (w 0x11b41c2852309fa 0x150c3e483470fe2 0x144c371432d806a 0x1f241a3832d0fa2)) (q (w 0x14ac2a180350fe2 0x1e6214dc29b0f32 0xd441683e30a56 0x120c564432d8a86) (w 0x28ec01b81908693 0x75407581c70006 0x1f341968a3f0a5e 0x20b41f187990536)))))) (q (q (q (q (q (w 0xaa1cbc543006a 0xcb451f8397006e 0xe5e14d87cd01d6 0x1f341cb8483166d) (w 0x1aba14dc32d0536 0xa6c3e8839f0d0e 0xd43f8867b0da2 0x76c4df429b8a86)) (q (w 0xbec18287cd09b6 0x1f3426e81a10536 0xa6e14d82fb060a 0x19a016c4a90059) (w 0x19e0f78855034a 0x1ee4471432d81d6 0x1e2414d87a70eea 0x12bc25f89be872f))) (q (q (w 0x7ac42782dd0336 0x424212827f065a 0xdfc01187550a62 0x1c541ad86d106f6) (w 0x5743cc89c904f2 0x1ee41cb81f70152 0x3ac14d87a70eea 0x2ec09b40238f12)) (q (w 0xc843ff84cd1082 0x14b429589c90e2a 0x1dd43dc87d705be 0x1e2414d87a7006a) (w 0xcba054c023111e 0x42413f81eb0312 0xeb41d58a650da2 0x1e9c3ba87b9084a)))) (q (q (q (w 0x2a43c480eb0536 0x14ac3cc852d0eaa 0x2a432a87c88153 0x8c3e6888f07ba) (w 0xa6c21087a68153 0x12b438e40a98152 0x9444df88f913d6 0x8e07580a90046)) (q (w 0xdc19782e30479 0xeac07580230337 0x1e9c3c480a9075a 0x210429a40238536) (w 0x151401b873d0ffe 0x1e643aa80350fa2 0xe82054c0230a56 0x7de4478799006a))) (q (q (w 0x7dc196c0370e79 0x1d5405483bf0d5e 0x232414d87a70a56 0x1172054c29b0f4e) (w 0x226c0f581f785ba 0xf0426389bf0376 0x22bc11c8421084a 0x1e9c3ba87b90a56)) (q (w 0x1f3405480eb0536 0x2cb405d8460872f 0x1b44504816d0212 0x8f40dd825103d6) (w 0x1cf401a8021137e 0x109421083c9006e 0x8614d87a701d6 0x6644f584ad0e15))))) (q (q (q (q (w 0x1174010875488bb 0x19a010c39701d6 0x1d5407580210226 0x9fc4f589be8043) (w 0x23ec1cb887701d6 0x1f3405487b90042 0xdc14d87a70eea 0x89a010c7550226)) (q (w 0x82c23d83730052 0x17e42da85050506 0x1fb449388031276 0x1abc06387ff0a7a) (w 0x1dd43dc838511f6 0xa6c3d380eb03be 0xa62a280230896 0x12ec18781fd12c9))) (q (q (w 0x14e429d85050a0e 0x2aac48e886f107e 0x193414983190d16 0xa4210842507ba) (w 0xdc39e80210f32 0x1dd43dc87730e06 0x2a43aa829b0f4e 0x1f341cb87d10a8a)) (q (w 0xb42c440218a5a 0xda412889bf13d6 0xa601080eb0046 0xa6014852d04a5) (w 0x7da016c2dd095d 0x7ac26c84db0a56 0xa40dd84bf1136 0xfea010c02101d6)))) (q (q (q (w 0x1b42014c103020a 0x61c230802916f6 0x344075803502da 0xa601b873d0046) (w 0x10dc01183691579 0x8607580290042 0x2452011c5ef0ecd 0x11b459b4029806a)) (q (w 0x1e2201ac93b0b46 0x8ec1d586af0fde 0x1f0c1c280350fa2 0x223c14d87a70042) (w 0x13643bf8096806b 0x1c542628a330f9a 0x194c01a842107ba 0x1dd43dc888f0ac6))) (q (q (w 0x8414d87a701d6 0x30c01440358f92 0x123c1da864a8053 0x9bc46284dd0a9a) (w 0xa4345406784e2 0x6f41c28029878e 0x843e1829b0f4e 0xa435740a9806a)) (q (w 0x1e9c01a826f11a6 0xa63dc87750536 0x19c3e680a90fa1 0x1abc0758021043e) (w 0x1e9c01a826f11a6 0x2a63dc87750536 0x9bc05488af0051 0x1dd414d87a7006a))))))))) (q (q (q (q (q (q (q (q (w 0xafc52c40298f72 0x1f3401482fb068e 0x3ac3ba87b900ce 0x87c010829b0f4e) (w 0x1e9c3be80350f92 0x2fc36a40298536 0x843e1806b0a56 0x1f3415082a904e2)) (q (w 0x1e9c18c868b062e 0xd6014888f0536 0xa6c3d3886d103d 0x10941c281bc80cf) (w 0x19c3e689730fa2 0x1dd43dc826f006a 0x843e1829b0f4e 0x1c542968096806b))) (q (q (w 0x843ba87b90842 0xd4014829b0f4e 0x843e181bd070a 0x136425589ea806b) (w 0x70c4df81a100cf 0x1f3407580290042 0x3b201ac511006a 0x843dc802b0376)) (q (w 0xa410f823901d6 0x8619680350fa2 0x4f2014c1450bed 0x237401040358226) (w 0xeac3588385012f 0x14a404b40a98a4a 0x3ae1d586b1070a 0x11b435684b109ad)))) (q (q (q (w 0x1a9c28a86e30a6e 0x149c01041878d3a 0xe140c384ff0377 0x19241d586b10746) (w 0x2a435585630ca6 0x61e1d586b10a7e 0xc243fc818b0cc9 0x238a0c5c4c90a8a)) (q (w 0x820e1c6a70d3a 0x70c1ee808d0cbe 0x70e0c383ab0d62 0x19940c5862f09ed) (w 0x1a3c2b5866b0a7e 0x70c35684b31056 0x61c35082bb0a7e 0x1a7435380eb0d32))) (q (q (w 0x1aac1d586b10752 0x13fc37140eb8152 0x149c04688da830f 0x1fac1a383090cd6) (w 0x2a435586a70d3a 0x1aa41d586b108de 0x1592054c6ad01d6 0xeac35886ad070a)) (q (w 0x3ac35480a90042 0x25e04b86b08153 0x25c293808d11c5 0xeac353869d0152) (w 0x14a40104097870a 0x194c47684208153 0x1ac429f80970ac6 0x286c19d83268317))))) (q (q (q (q (w 0x13fc010877b083e 0x25c34e86a70316 0x25c210418b8d62 0x176c3bd89d88387) (w 0x62c04b86a70386 0x7de04b84248317 0x1a74358833d11c5 0x10820fec0210d4e)) (q (w 0x62c35381fd13ae 0x256435041fd812e 0x149429f86ab0a4e 0xcec358837b04f6) (w 0xbec46281fd12ce 0x1a74353818b03ee 0xcfc326418b812e 0x10ac1fb41f7811a))) (q (q (w 0x12cc33080a883fb 0x14b435581c307ba 0x9fe358818b0d5a 0x9fc11c824d0d25) (w 0x1ac30985f684ff 0xb760fb84208537 0xc3e04b869d0d4e 0x2bba152c2df0549)) (q (w 0x1a3c35085410212 0xa941e3856b0c9a 0x1a9c18780210386 0xdc34b80970d3a) (w 0x62c356827f0d32 0x1a820e1c097084a 0x1a3c210864d0522 0x1a74353827111ae)))) (q (q (q (w 0x1a6401b8697012e 0x9c60e186b104fe 0xaac4098add08d1 0x232419042ab8542) (w 0x16d41388a130556 0x1a9c010820d0a7a 0x9fc34c80970d3a 0x1a5c0e186b10a8a)) (q (w 0xb740c586ad006e 0x9c604b869d0d4e 0xc9c155c3230c6d 0x190c34c8021041a) (w 0x1a5c13f830f0cc6 0x70c3588545006e 0x25c0c586ad04e2 0x13e204bc097084a))) (q (q (w 0x83432f8aef0796 0x2a44121418b89fe 0xf8437341c39292 0x82c1cd427187be) (w 0x1674317820d040a 0x81629e86650e5a 0x2782105c2390d25 0x8343968695142e)) (q (w 0x94401086990d56 0x150c293852f0a56 0xdc34b86a30d4e 0x8216ec6a316b6) (w 0x150c35142df8a4a 0x1ab4063873a861f 0x211c06381ac864f 0x1b3450781090c7a)))))) (q (q (q (q (q (w 0x1efc0bb88fd1612 0x8ec3ca80ef0d56 0x138410681fb086e 0xdc39c81df01c2) (w 0x150c3d187b10eda 0x14fc592432d8f8e 0xcee0ef8751065a 0x1f2c11c824d14f9)) (q (w 0xcee2a0833b0a7e 0x6bc19ec5430e91 0x14fc3bc433f8676 0xe5e0b3880a868f) (w 0x1fac462843311c5 0x10c41268347072e 0x202a1cdc3ab0746 0xe8e218824d10f6))) (q (q (w 0xed611385c10b61 0x31c55481770856 0x29ac349871701de 0x77c01b80e1049a) (w 0x9342d443e1877e 0xcec1d1823907c2 0xe6e01b839b035a 0xed60bb80c70769)) (q (w 0x1c5c55486930856 0x9341f0c0370476 0x138421b80ef01c2 0xdc43d880f01c2) (w 0xfee126833b03be 0x11242ed81f706b9 0x8ac2ed435d8562 0x207c1ae8397101e)))) (q (q (q (w 0xfec0d684250842 0xe6e1cd8037049a 0x22221fdc24d0b6d 0x1cea219c20f040e) (w 0xfea22ec0370a82 0x8ec34c439b8736 0x1d3c44183b507f7 0x207c1ae43b5835e)) (q (w 0x6b41d588e3084a 0x10dc07783a7076a 0x15043a980e109c2 0x2a543a1874d1106) (w 0x6bc0ef80370736 0x150c54b433b8676 0x215c126839b8472 0x9fa19dc33b067e))) (q (q (w 0x1e8213fcaa10186 0x964556433f8a86 0x14fc35843b584ae 0x11ee29f873e88c3) (w 0x1e8a247c5430e61 0xdc24744a98a86 0x12b62a082a6891f 0x133a25dc0c3012d)) (q (w 0x13163ee8a13077e 0x252223dc03708f5 0x83412185bb0ab6 0x2b541ba44cf82ee) (w 0x11a4474827b04f2 0x16d42fa8aaf02da 0x6b455086310c5a 0x12c4279823b0942))))) (q (q (q (q (w 0x1374214843705aa 0x3bc096840509b2 0xde2096c0370906 0x1dc0e98231028e) (w 0x215c096833f02ee 0x30c0ef833b0952 0x215c11d848f061e 0x8ec516880a825b)) (q (w 0x21ea0e9c44b046e 0xc3e01b823d10ee 0x7ec35c811f0e5d 0x133c39a872b0e42) (w 0xc3c0708239065a 0x4b4264833b006e 0x52c0368134861f 0x269412886bb11b2))) (q (q (w 0x19dc34c823903f6 0xc3c44187430e9a 0x221209ac1d3025a 0x5dc0a5803704fe) (w 0x21ac1c186830d26 0x93c01b823b0472 0xcec0968135049a 0x156c13f82268297)) (q (w 0x8dc03681e70b2e 0x11ec40783f902ee 0xcec01b81350296 0x14fc3e24135825a) (w 0x74e407822b0297 0x8e45548a6b01dd 0x74e01b824d03a6 0x94426f848d1551)))) (q (q (q (w 0x27e436584b105f6 0x18bc036811f113a 0x1e4c12185bd1036 0x1da43df81fb041a) (w 0x1eb4342874f0e6e 0x384270843701de 0x4d40e9833b006e 0xcba121c1df025a)) (q (w 0x1b4c08f83b70d36 0xcec01b882504a2 0x77c0e98883068e 0x4d45298b37025a) (w 0x47e121853f0f96 0x4d60b283a304a5 0x23d41f085530359 0xdc4058a7d01c2))) (q (q (w 0x2b320e9c12d063a 0x4b408f81d303b6 0x47c11c8134823f 0x1f141878756825b) (w 0x8ac29f8239046e 0x47e096824f023e 0x1f1a096c5410ea5 0x15043cb41358a82)) (q (w 0xdc2a0832683a7 0x21d441482108487 0x15044c187530d5a 0x16a4128824d0106) (w 0x117421882390476 0x16a208fc11f026a 0x146a09ac16702d2 0x9fe06382810656))))))) (q (q (q (q (q (q (w 0x9a4187c3ab1095 0x9fc0d6432784c6 0x1da41068177064e 0x6343a1875d0042) (w 0x1a74296852b0a4a 0x994004825f0e56 0x99608f81df006e 0xdd423683850ae5)) (q (w 0x1fcc2fc8b090ae2 0x1e442d885b311fa 0x5dc140827f0452 0x47c29280210a56) (w 0x9fe01b81ad018e 0x1b2c1b5857707a5 0x122c47e871507ba 0x9fc3d6879310b2))) (q (q (w 0x1494010852b041a 0x9fe01b81ad023e 0x101c38d80e901cd 0xf7458486b90212) (w 0x1cbc39b88fd0502 0x84295827f0e6a 0xdc0d6811f0a4a 0x2c2428586ba81cf)) (q (w 0x1c9c3a388fd0656 0x14b413280e70e9a 0x47c29280210a56 0x23f2073c037035a) (w 0x120c20282b913ae 0x47c29281df006e 0x39e13280e701d3 0xeac40f81dd0841)))) (q (q (q (w 0x14ac13280e901ce 0xb401f40e7823e 0xdec0ea81d908b6 0xa9413c88b106b6) (w 0x131c15f85b70922 0x232421282390782 0xb609a83ab0842 0x209c122810903a5)) (q (w 0x1c5411280830b5a 0x4d42108425057e 0xfe010845d041a 0xfc1c281f308b9) (w 0xb40d6824303a6 0x149401080e7025a 0x47c01b852d0a56 0x424319402d84ca))) (q (q (w 0xf7458486990d1e 0xcac34b88fd0a5a 0x6b435381fb0d42 0x47c0708037012e) (w 0xb43ec802d04ca 0xfe01b823c805b 0x17fa070c31d0bfd 0xb401f40e789aa)) (q (w 0x52c0bb85a681d3 0x426016846108f6 0xbdc13d896f0b4d 0x42435a848705f6) (w 0x15ec40d80e90862 0x118423d80c30276 0x11840a28069005a 0xd1c21880e107f2))))) (q (q (q (q (w 0x10c4481802d805a 0x16244054069868e 0x2ccc0d640e98862 0x10a422d864306f6) (w 0x75431084af0b76 0x1b43018021056a 0x1c54292835b0306 0x270c0ae82fb118a)) (q (w 0xf7407484db09b2 0xdc34d83b700d2 0x2b341fc847b068e 0x16244078883023e) (w 0xe5a034c02d0862 0x129c4e9406d82d2 0x77c01b80e7046e 0xb4036843100d2))) (q (q (w 0x202a034c11f068e 0x183c2498b3d046e 0xb4218823700d2 0x16c2016c02d0476) (w 0x150c3c640698e0a 0xd603b803481cf 0x2522074c02d0735 0xcf4292802100d2)) (q (w 0x11b419f81770a5a 0x123c25f8a191316 0x1a601680e9023e 0xe04084c0bb0069) (w 0x1a40d6852b01ce 0x1fcc420845704f6 0x844a485b10b66 0x14842968525067a)))) (q (q (q (w 0x2864236833f02ee 0x123c07484bf1316 0x15d4016811f006e 0xb60168857005a) (w 0xc2a034c4bb1525 0x19c50b40e780d6 0xb400e84310342 0x10c42968b3680cf)) (q (w 0xfc033c1a100ce 0x19c0ed880a807f 0x8418f842081d3 0x1f44218217041a) (w 0xc44462816d11f6 0x2b3408981eb0aba 0x2cf4483889b0c1a 0x202c07483b703aa))) (q (q (w 0xfc047869b1106 0x11ec1a38857006e 0xb400e843100da 0x2adc015403f80ce) (w 0xdc529823901da 0x19e01f802d003a 0x12b409681031009 0x1a4128824d0106)) (q (w 0xb400e823b0b6e 0x19c22e8575007e 0xfc0ea80ec80cf 0xb400e8a5300ce) (w 0x19c0ea85b6805b 0xfe360802d805a 0xb43e5895f0f35 0x2114299847e80cf)))))) (q (q (q (q (q (w 0xaec332862f093e 0xa744ac406d805a 0x269c2c782850b96 0x187c15d8485036a) (w 0x19a041c02d0cc6 0xca404180491362 0x12d425b806d0662 0x7f424f87cf0962)) (q (w 0xaec33284850c5e 0x1f2c297842b0f36 0x1f1429480210a5a 0x77c11f87bb0eee) (w 0x1e2c0104067805a 0xb5c0468aec80db 0x68424a4083875a 0x47e016890881d3))) (q (q (w 0x1d4a096c2510461 0x1cba09ac7510c76 0xb43ff414b8bc2 0xb437c87c682bb) (w 0x74e01689148307 0x54c0aa81510b5d 0x7ce1c488e683bb 0xbd20fec0a30d9d)) (q (w 0x9f415e88f700e2 0x4340bf42438506 0x91627d802082ff 0x1472132c4e1086d) (w 0xb428a427d805a 0xa0e1a1802084ff 0x14da14ec02d0a75 0xb420b42b9805a)))) (q (q (q (w 0xc2e0168412857b 0x14c2188c02d0a71 0x138410c431f89c2 0xc9e01688688433) (w 0x200a194c02d11bd 0xb4496432d805a 0xcee27089b88663 0x158a19ec02d0cd1)) (q (w 0xb43f6433f805a 0xd1e016853c8687 0x24721b5c02d0cc5 0xb43324379805a) (w 0xe6e0168844872f 0x244a1d1c02d1261 0xb431143b7805a 0xafe27082be8783))) (q (q (w 0x5f21e9c4e1131d 0x138445e417d805a 0x86e270821a87c3 0xe21fcc02d0fe1) (w 0xb423f4039805a 0x104e016882c880f 0x299a20bc02d1041 0x1384537443189c2)) (q (w 0x116e2708a68886f 0x244222ec02d12a9 0xb43964461805a 0x11fe016893e88f7) (w 0x1b92243c02d1631 0xb441c448b805a 0x123e0168976891b 0x2bba248c02d123d))))) (q (q (q (q (w 0x13840834493805a 0x1256016893a820f 0x8b2253c02d1625 0x234010422d89c2) (w 0x2560168094811b 0x362254c02d11c1 0xb432340d9805a 0x3d601680f4895b)) (q (w 0x1c92257c02d0b31 0xb41d044b5805a 0x12ee4f480208743 0x15f2160c02d0581) (w 0xb424244bf805a 0xa3e016828e890b 0x20421f2c02d07c9 0xb457d44c7805a))) (q (q (w 0x13560168926899f 0x164a1b6c02d06d9 0x2cc01044d789c2 0x138e01684f88167) (w 0x1bd205fc02d017d 0xb44d744f7805a 0x13ee0168b1489f3 0x29fa123c02d048d)) (q (w 0xb420a44fd805a 0xade01682b6882b 0xb1a282c02d162d 0xb42c842c7805a) (w 0xb3601682cc8a0f 0x12721ecc02d07b1 0x1384314449d805a 0x113e016844e8a17)))) (q (q (q (w 0x69a170c2e10041 0x13cc01041a7805a 0x53e016814e89e7 0x144e01684e10dc1) (w 0x16aa28ac02d0a31 0xb44ac451989c2 0x7de0fb80208a37 0x62a152c4e10549)) (q (w 0xb4102418b805a 0x860418020805b 0x1d2409083c10165 0xde441f884d104e) (w 0xb1a041c6c50f1a 0x59443d40b390e6 0xfac02e815c840b 0xb1e106832c80bb))) (q (q (w 0x13861cb842b1585 0xdc51d82b313c5 0x71c0e284c30006 0xace255824b03ae) (w 0x714029818903e1 0x79a029c4ab03ae 0xebc39f4189895e 0x16d43f0894914e6)) (q (w 0xeba28ec34706d6 0x1d5c1b584ff0fc2 0x11b451d816d0a3a 0x130c029834913c6) (w 0x12ac0eb81c50566 0x834068822880a7 0x14e12580528567 0x12ac029824b038d)))))))) (q (q (q (q (q (q (w 0x285c3ac405383ae 0x2a40eb84ab038a 0xe43a7405380a6 0x11bc4ed41c58ea2) (w 0xd262fc815c83af 0x1d443a78b410e4d 0x1d4c2a487488957 0x14762a4873a8987)) (q (w 0x148639d85490e61 0x4f2292c1430d99 0x534429452780ea 0x14a646e873e829b) (w 0x214a298c6bd0e7d 0xecc11886b9070a 0x14ce29883ab0e62 0xfa29ac3f50cbd))) (q (q (w 0x2a8229bc7371542 0x24043934539877e 0x1ae41df86970a5e 0x17e42d2872f1082) (w 0x14cc0d6838502ba 0x1cc40a188528a77 0x14ee35c83850a76 0x1cc40a6823b0d2d)) (q (w 0x14ec29c86b9070a 0x5361c285290a66 0x21043ea80290ce9 0xefc550869702ba) (w 0x1af439f83ab0776 0xa60a6872b0e6a 0x16921dfc7e909f9 0x93c0a643498692)))) (q (q (q (w 0x14e612888c08a67 0x19d229dc1430e61 0x50434b873115da 0x1cac39a813f0286) (w 0x14ec35c453d8d72 0x8ec32f873e8a77 0xf7439587350042 0x17407a88808043)) (q (w 0x1f5c16b872f020a 0x6b41ee872b0e6a 0x1a5c0a086750042 0x14ec29e8425027e) (w 0x3e436b40218d72 0x23ec17380f301ee 0x50434b86750042 0x1cd429e853b027e))) (q (q (w 0x14e4010c6b90e56 0x3de2bf834681e7 0x90a07cc077099d 0x6ec397841d07d2) (w 0xef41ba82df0e72 0x178c2fc86051542 0x1a5c36c873302ba 0xbec014838501e6)) (q (w 0x15ac0d684190e7e 0x90e01087350e56 0x108a022c04502b9 0x1f5c04342438486) (w 0x1cac39a82430e2a 0x51433a40878042 0x3cc34b80870487 0x1c5418c8242810f))))) (q (q (q (q (w 0x1cac39a8421084a 0x21c07986970042 0x840a387308043 0x2b2a010c0f30d2e) (w 0x93c3934087952a 0x3ce01080c50fbe 0x2632121c62b06f1 0xcfc39f873708de)) (q (w 0x9ec21487f885af 0x1cba173c51b07ee 0xb7c39c82e70376 0x1cd4555862f05ae) (w 0xaa418e873b0052 0x10645698a2705f6 0x1cd43958ad10ad6 0x210407986968553))) (q (q (w 0xff439781ad02ba 0x2b4c2b582a90846 0x4e2079c7350e56 0x9ec19d42a981ee) (w 0x39c18482f7035a 0x19d41fe83ff0fd2 0x1cec01480f30842 0x1cdc39d87630bc6)) (q (w 0x107c17d829a85af 0x1cfc0f983d08537 0x5fc195817d019e 0x17e430281ad1002) (w 0x1cbc0ae8a451082 0xff41938293062e 0x1fa41ee87150802 0x1cdc16b80f30842)))) (q (q (q (w 0x1cac39a86d90e66 0xa6a0f9c0290042 0x17dc34f8aa10a32 0x1cac39a80f30cea) (w 0x21040f980290042 0x84a14dc15d0bc6 0x10b427484ef043a 0x7c1e787110c36)) (q (w 0x27e417a80990222 0x17dc4b187e709fa 0x1ca436c86750fd2 0x5742f188410042) (w 0x19d4184836b0c86 0x1cbc14d873b01e6 0x108204cc1f30896 0x26604c802907fa))) (q (q (w 0x1fa20f9c3fd0119 0x1c9c010880701e6 0x1cbc04c81ba81e7 0x26405480f701e6) (w 0x3de3f9839681e7 0xaa109c1030925 0x2cb210ec1650372 0x8dc006429b9216)) (q (w 0x1bbc0a18608801b 0x1bbc0a4801485af 0xb9e1c681bc802b 0xcb41a4820d0e8d) (w 0x3c00982d68613 0x50c3c642d78012 0x3bc29443178d86 0xc66132873b070a)))))) (q (q (q (q (q (w 0xe1401082fb07f1 0x6b219dc0290e62 0xcec47a83850a6e 0x1cac39a83b9074a) (w 0x841fc83050e76 0x14c40148731070a 0xe1401085488677 0x20321d2c0290e62)) (q (w 0x1944397852b0632 0x841c280290e62 0x65439b43b9874a 0x14c428887390632) (w 0x18ac1b586430c3e 0x2ae431383b906f2 0xe9418082670bd6 0xfb439983f90ca2))) (q (q (w 0x1cc401083850652 0x1ca419d82cb0052 0xb1425e82e8832b 0xc1c33a805f032a) (w 0xf7417d83a50e76 0x194419483f90e5e 0x1cc40a68021070a 0x2c2a0cac33b0052)) (q (w 0x1cea133c46d0cce 0x1b6a162c30505aa 0x16c01d81170232 0xca41ee83070cea) (w 0xe1401083f905f6 0x9bc1e18195029a 0xa4398833b04ea 0x1b9c38980fa8077)))) (q (q (q (w 0x44c14a801f0196 0x19741a484fd07be 0x17d4426803b0e5e 0xca41b5837907f2) (w 0x1b643998385035a 0xa439880210e52 0x14cc393833b0596 0x8403884fc8077)) (q (w 0x16c2ab844e80b7 0x1ccc25380c1017a 0x1cc401087290db2 0x1a5c29987270052) (w 0x22a02dc03b0766 0x13040e381ed004a 0x1cec02f807b0a56 0xc0a785490cea))) (q (q (w 0x1a5c13a826f0e56 0x9601083f905f6 0x208c29581910789 0xb1401280210a3a) (w 0x16c39783f905f6 0x841c2803b0766 0xcec0148731029a 0x962988533032a)) (q (w 0xee139844506b1 0x1cc202dc0210a41 0x190c1b5405f8ca2 0x22e10681c280f7) (w 0x104a01dc4430075 0xe141a440c1860a 0x46609387a881f7 0x1ef2093c48f0039))))) (q (q (q (q (w 0xf8c252414d927a 0xb7c3d881bb0f22 0x64652987b4829f 0x2ae4284414f829e) (w 0x10ac18681ab09d6 0x14ac3d884b31442 0x1bc421c83e30f22 0xcfc31a820d0ec2)) (q (w 0xdac321814f0e9a 0x5b42328aa902e6 0x59c0b48443088a 0x11220b9c0370e6a) (w 0x25240b981958b16 0x53c1a385b50e6a 0x2bc20b9c74d006e 0x2aa40b987bd0862))) (q (q (w 0x110c4a4816d08ca 0xcfc3248735088a 0xd1c2da814f0e9a 0x53e0b3803702d2) (w 0x6420b9c1771291 0x65422d414f829e 0xf8c52987b509a2 0x2a429687910f62)) (q (w 0x5a40b3814f0a5e 0x5dc4ed81ba829f 0x1a20c8c0370e6a 0xa1428380bb0c7e) (w 0x1cd43b086f104f6 0x53c3cf801d00ee 0xdc2028aa9092e 0xa043c0816702d2)))) (q (q (q (w 0x5a401b84051552 0x137c3da419582ce 0x115c31c82fb0996 0xdac30f8447088a) (w 0x12340bb83971036 0xdc00e80770e6a 0x65429587908387 0x59c2028aa90386)) (q (w 0x13aa0cac03702d2 0x11dc226845b0866 0x5a40b381910376 0x187c39a87610872) (w 0xa1401b836b0c86 0x53c3cf822f0f7a 0x253412786c88323 0x1e043a681910f22))) (w 0x127404a81c3111a 0x167403b873502ee 0x741bc884d068e 0x6460ca87b1006e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(6,125355869544587),(8,125355601141907),(10,8264798949741574537249),(14,1425454),(16,12214255649),(17,1010262439420710375717817466898),(18,119309226369078),(20,1013429225384730678),(21,1035927981598785704),(22,279806791333816718214226632738),(23,62128916791325),(24,118761685926023),(26,1288079525166833686),(27,183),(28,517972787932479526),(29,15504023766),(31,56630755123222),(33,30226724455986043375861789),(34,50031738667022),(41,1941675),(42,1085496714558021771),(43,123708548259985),(44,14362001441),(45,1080987068085764150),(46,58829979230234),(47,8264961050187745640480),(48,6346382602622079156360),(50,12618117929805699014681),(51,1117019163975868536),(52,123705259122711),(54,1035946121862733938),(60,129204361502859),(61,371),(62,9866182799),(63,7261716727097430492021553269448794),(64,9150593984536695742522),(65,8855446081556366721120),(66,1121523865262686420),(67,579412160151293857328032825391),(69,11585951490389068701751),(70,121510666362994),(71,125356876357785),(72,1040455772025577647),(74,463901001343385614),(75,123709487775768),(76,1013409982253522998),(81,1116978477213294620),(82,95664692748331),(84,1532018),(85,972895730300936330),(87,125355869667495),(88,64987511238522682488291475),(89,70730425570671315716366362),(90,414381199000559658),(92,65289816381322892860866696),(95,508963388580306958),(96,62128917282848),(105,118477903405421912725274630),(108,981863887563653142),(109,203417369329699),(111,1693419988063019033),(112,132506252230801),(115,1504264404861640721),(116,136355549880520),(117,8523409191281412472856),(118,136904499912876),(119,75264524655623515695136942),(121,123707273224246),(122,517964540790104090),(123,359),(124,3154329622),(125,977344347165614102),(127,1012721392766761445256486690830),(128,123615100178949695544115210),(131,916150591327488634579128811570),(132,1288112512663248943),(138,1825580289944514897476308764278790),(140,1117015867520909405),(142,9150638968851158327395),(143,3154378778),(146,102265856958522),(147,11677204502),(148,1026916933852004494),(149,8670996642022903054478),(150,123156913389601),(154,8855491099954480889904),(155,10552519497145680920598),(165,72544183234989031347585078),(166,108208011471956315061633094),(167,1876065),(172,873790146729820294),(173,873792345753075846),(174,428),(175,124804368777350),(176,14905419600110310195234),(177,873793445264703622),(181,13087637657),(184,2089335797133173826439968242941962),(185,11437499296285878313007),(190,517970588104065111),(191,12766687287315840819219),(192,10552596058339346219022),(193,8855491117547875336279),(194,96218610016391),(195,66528171925611),(196,25841342136334),(197,544998782937817143),(198,8523413684433464967302),(199,1085491220020125890),(200,15369355367),(205,136351187173528),(206,1711434386572533789),(209,1049460222970757265),(211,30225580726326076767420438),(214,14362787926),(218,10994520702001000833034),(219,14905446625006609326090),(221,1794162),(222,66528037625944),(226,70730646787462470421659686),(227,1053944578930204810),(228,1053944579064422538),(233,2147663889),(235,108203325485551235583762470),(238,247723820377620494),(240,856725237389530740534217719834),(244,96218677100583),(249,1013431426622922866),(251,68917073748280761432686706),(253,9187564041576979849410),(254,1117024659453141020),(255,14462468055461750177808),(257,1085496167889502377),(258,16175153321),(260,13355960682153648021546),(261,136900741627928),(264,1288059731944095769),(265,63225878470685),(266,2332724718724998253256490438705158),(267,102266796662930),(268,102266796662899),(269,6863013045421294633075),(270,1035930730847658157),(277,132506856513705),(278,981902925864427635),(279,136904567431383),(280,123155772538913),(281,1035951070939758625),(282,981884784526180375),(289,363),(290,1099002567986659442),(291,1008906382290452530),(292,14497276099),(298,80273610948675),(306,15705333875),(307,911199133143313345303431356470),(312,117269494288334069109948482),(318,206716307046488),(319,1693419988130267224),(321,118211661160562),(323,12027736550504451858438),(325,1558296054712647739),(326,1040450275608019079),(327,59380809293866),(328,4464630029826598035485),(333,66801010747487710352638086),(334,25502253148),(337,119859250954267),(338,9187559534127987425395),(339,1080949682677350433),(340,2147696654),(341,1666447868724928562),(343,8671005642625088069800),(344,14497112150),(345,11437499287489785290790),(347,8264961083723386978330),(348,25502318700),(350,1585320401323032608),(351,136903225057395),(352,63229099991127),(353,12175328519691929477130),(355,63225878470678),(356,123155504037921),(358,2332742054721878788405403396096014),(363,123158389817377),(365,11141234734),(366,1008926723255050264),(367,1925234),(368,968391028141899890),(369,12550791337),(370,132506722214093),(371,544997684231807063),(373,616559425727829169625801293856),(376,16617317561419301641822431885672923142),(385,15053052125886106181698),(388,65893319875755051472838678),(389,1585320401323098192),(390,13577312604388663763017),(391,9187514500331140169928),(392,25502318684),(393,1013429227600052344),(394,12765984654306788991034),(395,1008926173768138785),(397,1697920285397147670),(399,128657491705971),(403,2147663886),(404,53332488683552),(406,3691397142),(407,1116994974384357528),(408,48384350666807),(409,12470404365078758055954),(410,12470512453119216607250),(411,12470512453668838203410),(414,409875400350056518),(415,413),(417,8121122904),(418,13208413748962376736809),(419,432),(420,517963990832963606),(422,2028471242300489109506482273075206),(424,119858311528538),(426,123156577886304),(427,1585333595798208585),(430,5050916746418433275954568686534742),(431,16645005529),(432,12618090917005437362198),(434,11745468431),(435,14020070494803673833564),(437,420),(438,436899197472956448),(440,12618608874393092939858),(444,416),(449,94569275555868),(455,8634085150470546735193),(459,424),(460,8855491120853322301482),(461,58830046847058),(464,409860005374984217),(465,32438948806682),(467,8634112156672665083962),(471,206716307144808),(472,8412692696941886718105),(474,22414909487),(475,2147696662),(479,6715263411208357068832),(480,114860719424482289627127837),(482,8892384600202501546150),(483,123709555286161),(489,981902930294153331),(492,6510313489),(496,569508639874179046496250413171),(498,247617327665806401165731299357),(503,123314123386407213708361757),(505,481935190055428110),(508,53332220182560),(509,136901680381976),(513,86446461225628507155324960),(515,63779392733266),(521,53332488618016),(522,123323420558933362301485088),(523,3579082725447983906838),(524,9187505493130475708561),(525,1932092074401251350),(526,104584406303642405363646497),(531,1425423),(534,194620672491619),(535,194621209362531),(538,172627285393437),(539,1080930438875078768),(551,123314123386406113793802265),(556,1010267275345448851108805279782),(558,3959832602),(560,4966629390),(561,7969961800084342595720),(563,10552546495649674371094),(568,100953940049995807582715918),(573,58827831918639),(574,13282160193960348811304),(575,26391433527334),(576,15053083657681976754216),(578,58830449360938),(579,206716307021912),(580,1121523315976298665),(581,436899197539819542),(582,463901001410535438),(583,3154378774),(584,3959767066),(585,63225878470682),(586,8121024600),(588,1288077325875019790),(589,11409670190),(594,7584178268),(595,50031738748950),(596,50583642456090),(597,7261682063565781206096727329161263),(598,1585320401255899168),(599,303),(602,517946396431958042),(604,118211594469399),(605,1058473471284396146),(607,50029926785038),(609,8855446063957603205152),(610,616563056637827113716926259340),(611,12987052816778924843040),(614,8412728725739240865937),(615,1745010702),(617,128654404427882),(618,48384350666774),(619,981904029939548275),(624,517973337956999210),(625,63779392602162),(632,1053928631581810721),(633,1121528813870309490),(634,5756041755717075517473),(635,819734302857363482),(636,58830046847035),(637,481917599077490714),(642,58827831894042),(645,1666451723256750181),(646,132506655137993),(647,16645005524),(649,554663031952743786333545431062),(650,50032745381907),(651,86447346507247450219020379),(653,58829979648070),(655,1540287703248683063),(658,1053928081825996833),(659,157231907782663),(660,1116992770864250934),(666,66528171794461),(675,1585333595798052896),(676,62128917250080),(677,14351864145614343323654),(679,14499438098204019736582),(680,14647012050793696149510),(682,14942159955973048975366),(683,15089733908562725388294),(684,20106885878558996460207921833785753618),(685,3449143),(687,65289927034732198289293326),(688,3547451),(690,544998784414572632),(691,1288059733152104473),(692,166029410197518),(693,8412728725738234290321),(694,94569275457551),(695,7158178969948368552070),(703,3547423),(704,14499591248083033849922),(705,136905372803247),(706,14430003350),(710,3186987),(714,102264245534735),(717,117659288272982),(718,3547439),(720,837753100084658209),(730,3547447),(732,4464630030376353808410),(737,80273610948709),(738,3219787),(739,2028448957264014187361744988487686),(742,7785422939),(743,1753174),(744,15052993570294320398402),(746,1035908187906162790),(749,69521647356570215791648968),(750,183628039012422),(751,1080966171660525626),(753,3514703),(754,1053963823471059130),(755,3187027),(758,1116971880478416921),(760,125355869692072),(761,1657386792460812368),(762,3449175),(763,157232310435857),(764,3514711),(766,123314123386405015691821122),(767,132506252345538),(768,199027308847139),(770,3514715),(775,132506252288153),(776,1711431637323751453),(777,12323397936960361390094),(778,1117025214578606248),(780,1053922586415644778),(783,3449191),(784,1414193508872806426),(789,3416427),(791,3481963),(796,183623811121199),(797,62129588412464),(799,1013428126947156118),(800,3416435),(801,3449203),(802,132506856153263),(805,9150670556728430788776),(806,8412728729038447247554),(807,2028404386284037923462673126735878),(808,53332421574688),(811,53332421509152),(815,8121114716),(819,1657386792460812385),(822,85772108693537),(824,32156760381857084095141031881339835385907098271750),(829,53331682918429),(831,107212853870625),(833,94569275457552),(841,94569275523096),(845,8892357587952800907417),(847,8892357587951122882713),(859,238047958712342),(877,819735405792378934),(879,837749804301860922),(883,14315123807345938333762),(885,981864992377716826),(887,1008886590141939808),(889,72846193360510446223368386),(894,981886985562406939),(896,1080983769819512859),(900,1558304301049856059),(902,15089733922307694616582),(904,14942272563556993163270),(906,8412728729037172129949),(907,100067102228534),(908,1044962120163614886),(911,1630361895557619754),(912,100066833702966),(930,517946396431851545),(940,15906201768),(961,123155772473377),(1001,1035951069798907937),(1005,129665780637790831972638742),(1006,9187491977384999534737),(1007,1288079525166710806),(1009,1008908577555570715),(1010,1035947773545725979),(1012,100065222246415),(1013,8412728726839155589314),(1017,3481959),(1018,9150422813659485626426),(1019,136904701403248),(1022,11142297321521979711530),(1028,11142315338119512449038),(1030,8634112154473641828406),(1034,4464630033127347781664),(1035,963850593868234838),(1036,3514721),(1037,3481935),(1038,93693927983656080322551830),(1039,132506252411081),(1047,1585320401054203933),(1048,1585320401255989280),(1049,3481903),(1050,11745435787),(1051,222849156487367541195838472207),(1053,1040432131183337622),(1054,9150593984536427307062),(1056,3514655),(1057,265742617940377626),(1060,3383631),(1063,127005338452137),(1064,125356876357800),(1069,15503745190),(1070,13208413754460270542886),(1071,125355869544583),(1072,102816082436235),(1073,118211795427475),(1074,74962256266689966742110352),(1075,1035930179346415643),(1080,1630361895557636173),(1081,123159933321309),(1084,16174129257),(1086,118761685803158),(1087,8486484158686758821927),(1091,9187505493132220842129),(1092,2170465435547780508135207559380998),(1093,1693419988130209817),(1094,11142315338119445266446),(1099,13651108582383788974135),(1101,11745468558),(1104,132506722107501),(1105,170430141227058),(1109,118211594215559),(1110,8412710711340798935190),(1112,68916926151810173283926151),(1119,66528171745309),(1122,8892357587952331268290),(1124,15101264077),(1125,1117016417008984216),(1126,15101296841),(1128,1585329197751697440),(1133,123709823754385),(1134,8121114712),(1138,53332421525578),(1139,247615514018863101733507317766),(1144,1630365194696540234),(1146,136905372786896),(1150,9187564041576979857602),(1163,1657386792527921249),(1173,8486511180284925698087),(1175,136351992578168),(1178,981868291314892833),(1179,1540287703315832914),(1180,1288077325875019802),(1186,62128917282904),(1188,1396179110363324454),(1191,1117012566838542363),(1192,1558296054712582203),(1200,1504258906229702670),(1201,157232310468625),(1204,2028456387322249135360833805762570),(1206,12507189738243388162054),(1214,1932092624492707862),(1215,1540279456911474743),(1217,1080966175620202523),(1225,118761684885527),(1232,14462706768234112671750),(1233,1504264404458881038),(1234,102266125484090),(1235,163425616307353245215308726278),(1236,9150666051479267508390),(1237,183624683593798),(1238,1558304301117038651),(1242,1012735900393173226457181380626),(1245,208915330392156),(1251,100957481266341228285886534),(1253,8412728727937257513105),(1257,8560329705972183711912),(1258,8892357580805304238225),(1261,13208386729564038815782),(1264,125356071026856),(1266,8080646800015084404883),(1267,1040455773099180166),(1269,11745444009),(1274,126456052375686),(1276,1504261105521393678),(1277,72543703619657961527541904),(1281,119857237205085),(1284,1013429777423040668),(1289,8412728724089973784721),(1291,128655344132265),(1296,517976086736068650),(1304,1117015863091470423),(1305,208914793455708),(1307,131955691233424),(1308,1117015867252736089),(1309,11745411211),(1311,136905372811433),(1312,1080963972637270070),(1313,157233317101590),(1314,8412728725739174199490),(1315,157233317150742),(1320,11745214503),(1321,1974501),(1323,1711429987989151773),(1325,136350985945208),(1333,15235121320),(1337,1116992770998689846),(1339,132505111470253),(1340,1612345298024849446),(1341,1396179110363324438),(1342,128654404550762),(1350,1008926170479853643),(1355,123156846411872),(1356,8633913992245572591751),(1358,579425458483194356601281904807),(1360,117659959230487),(1364,126455381295206),(1366,183623408468015),(1373,15052993577442286829634),(1378,14351864159359312551942),(1381,62129588420650),(1384,8412728726287990104209),(1385,8412728714190879137937),(1389,1396207697397170198),(1394,265735469504053262),(1397,14351864157160289263626),(1401,1288059732145324039),(1404,132506252443793),(1406,1585329197751689248),(1407,1053944579131539622),(1408,123709756670109),(1412,75264524628598619060584605),(1416,1080983767806246939),(1421,981902378725490711),(1427,127006680727726),(1430,995412625906122888),(1432,131952939434096),(1434,594245071879327059109264850984),(1435,16175153384),(1436,1053962166686457949),(1439,837755299107913761),(1440,108203104088588605979025455),(1441,1288061931168702478),(1453,85772108308513),(1454,1080990361923018823),(1473,119858043002970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110c0c889d30f59 0x64601b8167088a 0x1d343c8818b05bd 0xdc39a852d0a56) (w 0x53c3cf822f0f7a 0x10841ee84a48317 0x1e7c52987b5075a 0x8f40c587b1029e)) (q (w 0x1e7c117803702ce 0xee01d818b829e 0x1cd421283850661 0x2aa44b082fb0502) (w 0x59c0b4859b0076 0x53c3cf83971036 0x7c20cac18b006e 0xdc16f80a9153a))) (q (q (w 0xec0b381690322 0x15b20c8c19500c6 0x6560ca816702d2 0xe1427387dd0299) (w 0x34419888a306ee 0x294c3da8191032a 0x187c01d8aa90502 0xd1c1b585b50bea)) (q (w 0x53c3cf818b0b36 0x9dc3b280370e6a 0x57201dc16702d2 0x944006414d8836) (w 0x3720b3c03b029f 0xec01b8003029e 0x53e07c801c8007 0x1baa0b4c03b0ad5)))) (q (q (q (w 0x69c16381130376 0x95400e824f0dbe 0x62e01b86db0b86 0x64601d825113c1) (w 0xc05d80d70315 0x94442f418b8322 0xec01b818b01c6 0x35c124816281c7)) (q (w 0x58e01d827881af 0x1faa0c5c03b0761 0xec46241958076 0x1e01d8006834f) (w 0x27820e1c03b1425 0xec42841ed8076 0x95601d88ac845f 0x2b4a139c03b1161))) (q (q (w 0xec2f842778076 0xb1601d84cc84f3 0x1c5216ac03b0c99 0xec09542e98076) (w 0xc1e01d89d48257 0x3b2094c03b0251 0xec2ed40ed8076 0xcc601d869e8633)) (q (w 0x1bca19dc03b1489 0xec05743598076 0xe9601d885e815f 0x23a1d8c03b0831) (w 0xec008408f8076 0xee601d869a8023 0x221a0fdc03b03f5 0xec47e43bd8076))))) (q (q (q (q (w 0xf7e01d89ca8787 0x7da1f4c03b0989 0xec58441f78076 0xffe01d8ad087ef) (w 0x89a006c03b0019 0x285c0f6403b818e 0x2ce059878c880b 0x9343a48103056d)) (q (w 0x2a5c128812d0d8a 0xade01b823b0472 0x20a20cc2130e91 0x2a5c0dd80a904a2) (w 0x1ea43d187a5030e 0x93c1184083856e 0x18423342b7864e 0x20d415b8063049e))) (q (q (w 0x91c2bf820d0e92 0x30c0cf8165068e 0x1cc404182370d46 0x20c50b80a9006e) (w 0x8340dd80b280c3 0x64436281031086 0x5b43a480370e62 0x285c54b81d503d6)) (q (w 0x192a030c0610c8a 0x25b419b4083840a 0xfc0a6834b0142 0xedc02380750502) (w 0x90c47840a1864e 0x5742f183b48167 0x534322870e829b 0x6bc242414d892e)))) (q (q (q (w 0x1d0412e8259003a 0x6942ee81ee840b 0x90e0ae84850bc6 0x812123c2510809) (w 0x96412b814d0486 0x8dc0c8414d84ba 0x96c12e88968323 0x1d0203dc2df00f6)) (q (w 0x1daa03dc07b0a5a 0x1daa0a6c07b029a 0x97412c807b0166 0x1ca203dc14d0ede) (w 0x8a03dc07b006e 0x44409c40238aae 0x2f408040b380e2 0x14b413240bd80f6))) (q (q (w 0x59415741018152 0x8161a68372829b 0x652121c4990e55 0x134575425791b6) (w 0x89a12cc07b023e 0x9fa12dc0cd02f6 0x97623a8453052e 0x171a13fc4b305d5)) (q (w 0xf441eb80471356 0xe441c488e708c2 0x1bda157c07b0656 0x5460a8815714f2) (w 0x9c215bc3f51029 0x210418080b315d6 0x1ec0ae83f90652 0x9c414b851a85d7)))))) (q (q (q (q (q (w 0x268219bc07b081a 0xbd417c854f0602 0x57419385e3019a 0x6941d142f980f6) (w 0xe2603d896886e7 0x67e1d6819f08c5 0xe463a987450d9d 0xf7c344814112c5)) (q (w 0x10d43d285bf1082 0x1ecc37f80130086 0x1ab43a9820d0d9e 0x3f408d81170722) (w 0xdc08dc73b00f6 0x1b6053806c8723 0x2d7403880750045 0x34449c85790bea))) (q (q (w 0x1bfc049806d0f0e 0xdc39d80fd0792 0x3f4154807b0722 0x1e941ef86888047) (w 0x1b3c15381430282 0x45c009802300db 0x29c41d811a8047 0x72011c023015a)) (q (w 0x6ec0118093823e 0x4c08b806d01fa 0x135417783f88047 0xdc10c81ba80db) (w 0x2b62578808814f 0x29a08bc0d504a9 0x10ac3e340a78a5e 0x14bc16387528237)))) (q (q (q (w 0x8663c380d10376 0x1cea154c2371661 0x86610c82ef806e 0x83435680c30659) (w 0x260c22e43918e76 0x8341c880b1016e 0x1d4c01180370e76 0xd0405381bb0a5e)) (q (w 0x11a43e040238432 0x5b4236827b08a2 0xe1401d827d00ca 0xec41ff87870f9e) (w 0x16d42fc868902d2 0xd1c0ae81450c92 0x2a43a983a1067e 0xee01187970026))) (q (q (w 0xdfa032c1f70841 0x1e1c06a8283075a 0x133c0548700814f 0x29c34480d100d6) (w 0x9dc011803b0d5a 0xbbc009803b0d5a 0x29e00982768077 0x344380806b0279)) (q (w 0x25fc2fd857f049e 0xe141d687870656 0xdc39d80230f2e 0x2c605386890076) (w 0xec011852d0305 0xec1ee80f4816f 0x8c05b87010f2e 0xcea05bc0b10842))))) (q (q (q (q (w 0x67c01e826f055a 0x2c405b878708c6 0xf60098005014e 0xdc39d806903a5) (w 0xf43568689028a 0x1cec03480fa814f 0x1e5c01d803d006e 0x29c00983ff0046)) (q (w 0xec0b487868077 0xeda01dc013014e 0xf6011803b1622 0x23c3e782910ea5) (w 0xa9c07c801d0476 0x2c443678797007a 0x109201ec0230076 0x1a405d83ad058a))) (q (q (w 0xf601e80d10f0e 0x1a240a0806b097d 0xec3678797007a 0x1f1a01ec2ef0046) (w 0x1b3c3cb805d05be 0x8c01d803d1622 0xee03d88888047 0x201ec07b0aa1)) (q (w 0x1ec2aa400180f6 0x2c603d8556814f 0x174205bc07b0dcd 0x1ec2c0419f80f6) (w 0x86603d854a83ef 0x26d2137c07b0a9d 0x1ec388427d80f6 0xa4603d870c8507)))) (q (q (q (w 0x5c2177c07b134d 0x1ec55d417180f6 0x10e03d80428723 0x193a1d0c07b15d5) (w 0x1ec56243a380f6 0xf5e03d83ee876b 0x20da08ac07b0229 0x1ec33843ef80f6)) (q (w 0x3fe03d80fe8837 0xc0a20fc07b0bf9 0x1ec1f2430380f6 0x105603d841487cb) (w 0x113a166c07b0599 0x1ec016442980f6 0x9c603d8270805b 0x282178c07b05e1))) (q (q (w 0x1adc1a3407b80f6 0xeb403284248143 0x10c601b872080cb 0xf0a001c00b0005) (w 0x2a6457f400b87ee 0xf960a183e48787 0xbba197c037065d 0xaec38f849f039e)) (q (w 0x3de07b89da839f 0xcb40ae84e512f9 0xc9a063c0c70686 0x129c3cd406d80da) (w 0xa740d088a085df 0x194c18582fb047a 0x1ab40ae833f1032 0xa7635083e3128a))))))) (q (q (q (q (q (q (w 0xc2e12882370d05 0x6321a1c2510d05 0x12cc147418d8382 0x85c122850f0fee) (w 0xb7c0dd86190dd6 0x9b4131815f034a 0x16142e7426d82b6 0x156c11480bb01a2)) (q (w 0x5b436f820d06d6 0x57c0ad825f08d6 0xfde01b872a851f 0x722147c15b051e) (w 0xa3c136809105be 0x9b60ad825f02be 0x1dc42d816d0311 0x57c12f8091003a))) (q (q (w 0x9b2048c15b034a 0x2ec11441898a5e 0x205c2ad84e70b0a 0xb041cd836b090a) (w 0x18640b682bb0152 0x57c0d2818d08d6 0x1b6c136815b04be 0x1bac37783e30122)) (q (w 0xeb406e428f8312 0x205c06ec5850492 0x63430c82c10867 0x2a40c486eb04be) (w 0x57c0ad826d0122 0x8243754091851e 0x57e296852f0c32 0x254395810907c1)))) (q (q (q (w 0x72429586eb084e 0x2104317815f0dbe 0x56c0d2815d072e 0x42604885d5003a) (w 0x42416f80a90391 0x205c10d82428213 0xc9c05d85850a5e 0x239a0afc15d1082)) (q (w 0x5fc19e838b070e 0x2104140817d0656 0x6260ae86050bf2 0x63608984b507ed) (w 0x72610f80d10865 0x82601b89f503e1 0x42603181090122 0xc3c1d9812d02bd))) (q (q (w 0x3dc40b82b102da 0x136417d846d12c2 0x28843b884db0c2a 0x71c30c85e302ca) (w 0x6ec029852b02ba 0x56c1318269034a 0x14bc08480910baa 0x57e140846080a7)) (q (w 0x694242842b0151 0x186404885d50576 0x24602986eb0a5a 0xb7c30c83e31359) (w 0x24436f815d0c0a 0x1b7c0c680530dd6 0x14c37581a50122 0x72409e418d82b6))))) (q (q (q (q (w 0x1b7c01b86db0226 0x1d7c0ae88410122 0x42402986eb031a 0x16fc310405382b6) (w 0xbd416784128123 0x4260ae85e305fa 0xedc03a810d0431 0x210405980bd064e)) (q (w 0x864138413d82ba 0xbcc17a801b052e 0x56e059810d079a 0xca2069c26f01a5) (w 0x2da0c6c0b7072a 0x2cc1d082eb072a 0x123a0e3c15d1082 0x51c10541c98186))) (q (q (w 0x1aaa105cb5b04a2 0x178c302841d05be 0xdc14e815d0822 0xb7435083e30416) (w 0x16e210dc40b028e 0x1a64089820d07c6 0x1a84358821b049e 0x82c01b802105ba)) (q (w 0x82e205814716b6 0x1d5a04bc0970d45 0xf4c174421b91ba 0xfac051421f87fa) (w 0xac2121c5110cbe 0x9a613583690626 0x87e212821f03e5 0xda415f835d0549)))) (q (q (q (w 0xdec22f81ea84d7 0xc641b1835b0a46 0xeac1f483bd078e 0xcbc0b281d503b2) (w 0xe0a0b2c16904a6 0x594126813f05c6 0x9b60b4820b012e 0x14c28889eb0479)) (q (w 0x24007801304d2 0x19e2134c03704da 0x14ac33e426d828a 0x6940318ae50226) (w 0x9440f58aff03e2 0xd0c0cc824f0cee 0xdc01081450186 0x9a4336820b012e))) (q (q (w 0xa3e16f806084d3 0x30c2968749058e 0xdc010826900c2 0xd52134c20b012e) (w 0x2cdc3d2429d8416 0x6841278749005a 0x1e8c3ce86ed003a 0x9a410580370042)) (q (w 0x24ac05042a5853a 0xafe01b82c70976 0x66415f824f0e91 0x30c14e82a50342) (w 0x82c04b80370042 0x3720ccc269003a 0x6640b480090026 0x28c16f40dd806e)))))) (q (q (q (q (q (w 0x3741058097027e 0xb405486ba8333 0x1b1c35980210146 0x1b3401b8269003a) (w 0x6641058097027e 0xea41e340a381ba 0x68612b84208333 0xe0c267824d0545)) (q (w 0x68416a823900ee 0x7405186bf0332 0xdc01080c304d2 0x25c06e8231027e) (w 0x68c17240a38416 0x28c153831d0676 0x8c409f86bf0342 0x28e105809701ba))) (q (q (w 0x10041fe83d30675 0x25c13681f305d2 0x28c164866d0416 0x13c13785d281bb) (w 0x6f423c8175050e 0x89c04f82f705ea 0x133c3378689044a 0x178c24a81450186)) (q (w 0xda41a385b502ba 0xeac17d85ed00ee 0x1084211818f070a 0x28c164826d01ba) (w 0x82c04b8269003a 0x7ca04fc0370042 0x1082051c2e907a6 0xeb412483ad043e)))) (q (q (q (w 0x109446489fa81bb 0x197c346418f8842 0x109413581fd0282 0x3741d6842107ba) (w 0x3427a4199813e 0x23241268273022e 0x19fc0d3835b0c1e 0xeb4210842501ba)) (q (w 0x1540a741a1813e 0x95427a80bb001a 0x23242f28273022e 0x68415181a706b6) (w 0x37433f842506b2 0xeb421081990c1e 0x37433f8065013e 0x21840ac4055813e))) (q (q (w 0xdc080871913a6 0x94c03c80d680cb 0x17941d68425058a 0x19415180f9003a) (w 0x9cc18c83df046e 0xb1405d88631192 0x10840e1823b01d2 0x15c1d68425063a)) (q (w 0xeb402a824900af 0x9440b54065813e 0x27c02a806504ee 0x19611b809e80ab) (w 0x1545c183e306a9 0x237452d407980ca 0x2a5c0dd840f0476 0x15404f807904a2))))) (q (q (q (q (w 0x16d453d407980ca 0x26ec2dc865b025e 0x6ec106823b14b6 0x8404f8251134a) (w 0x35e03c8065006e 0xb7c20280a514f9 0x2d430385610c42 0x2964d281130516)) (q (w 0xd7c52d865f0489 0x294191837f0766 0x2e0c10b8a6b01c6 0x1e406b82510022) (w 0x19404f80370042 0x50c54b4079849e 0x1e403280a58706 0x14943d1406580aa))) (q (q (w 0x16d456d81ea816b 0x11741a3801d025e 0x8459f820d08f6 0x106436240d7806e) (w 0x8405a80d701c7 0x14ac15140d7806e 0x35c0718b3f0926 0x75412680370042)) (q (w 0x196032807900aa 0x8401682df0f45 0x1d243ce86ed006e 0x154032828f003a) (w 0x38e11b80a481af 0x35e02a80d70f49 0x2d425281bb10e5 0x50c367805505be)))) (q (q (q (w 0x2d6032807901ae 0x2d406bc24d01c5 0x2d602a8079013e 0x18c0dd82a3099d) (w 0xb8405d80f10112 0x19416b84db060e 0x76404f80b501ae 0x38c03c805503b6)) (q (w 0x19602a8079013e 0x1e63d281430d9d 0x1943c182370021 0x52008c09f00aa) (w 0x9441d28011001a 0x27c02a80650f06 0x461448162801b 0x563d180ad0e91))) (q (q (w 0xcec0ca80a30841 0x196278852480ab 0x2261db89930951 0xc406a80030c31) (w 0xde432082ab06fe 0xdc39c8751041a 0x1ce43a882130d9a 0xe11d87cb006e)) (q (w 0x14bc3ca84ff0b99 0xe001823b0f96 0x1940c882b70d99 0xc1c2823b0f96) (w 0xf42eb82c28063 0x42c08782f9019a 0x47c03b848f05d6 0x1ebc37d8031003a)))))))) (q (q (q (q (q (q (q (w 0xda401b873900ca 0xc0c582cb070a 0xca2018c44b0eda 0xc43a8852f1672) (w 0xc6001838500ca 0xfe417d8a7709a5 0x1db40c5838500ca 0x15943e3403d8006)) (q (w 0x1f2c01887bf007a 0xe00183850476 0x19419481bb1671 0xc05440318006) (w 0x2ce40898088807b 0xf43a881bb0f2a 0xc0328031070a 0x34425387948007))) (q (q (w 0xdc39c80030f0a 0x3043e3403180ca 0xc43a88b390c8a 0x344032848f003a) (w 0xdc39c80030f0a 0x34416387508063 0xc3c280370e72 0x107a001c0310a5e)) (q (w 0xc0dd403d8162 0x1d414840038062 0x27e52882288063 0xd1c19385b500c6) (w 0x83403280c30147 0xdc39c81bb0ea2 0x2b600186ab0a5e 0x2b43ca80650ca1)))) (q (q (q (w 0x13643ac802a816b 0x191418f858309e6 0x3063e58037147e 0x10a4209813d04e1) (w 0x1943d786fb060a 0x3043e3839d0f2a 0xc1c786ab073e 0x2b620580ad016a)) (q (w 0xdc39c80650391 0x2b400e80030d56 0x2b608683b68007 0x2d6026804f0909) (w 0x306065836f04f9 0xbba065c1b90039 0x812062c393018a 0xa5400d804705a6))) (q (q (w 0xedc19383290bf2 0x144c3c6815d09aa 0x3561a486e90f1e 0x532001c0030f45) (w 0x13c0af40d7806e 0x24dc10a80710272 0x17d440d89ab0602 0xca41fc80cf0afe)) (q (w 0xfc1a3836b072e 0x1f8c3c640e38502 0x3c62fb867681d3 0x5b4270887901ed) (w 0xb043974117834a 0x1c4f3412f8e72 0x4f649c81e0800f 0x290a0a6c1d503d9))))) (q (q (q (q (w 0x2c4181414f8546 0x1e4c01a874e82b3 0x58e24387ba806b 0x1cba0b5c02d0f29) (w 0x1b6439386b907ca 0xbb41ea418b8e66 0x62c39841958826 0x1c9c2a381c68317)) (q (w 0x2064256874b0eae 0xf8c0ca419982ba 0x6560ae88410272 0xe6a0ccc1990e91) (w 0x1d4426383570ab2 0xf8c418874b0eae 0x3a4089810d095a 0x57430281948343))) (q (q (w 0xfc415e41958226 0x83c1f741a385fa 0x6e603b888c834f 0x70e21e843f122d) (w 0x151c0cf83950829 0x11ec00e41c78346 0xc9c01883b68393 0x33406480b08063)) (q (w 0x1b740d341d98062 0xb1c1968327076e 0x1c409c41218242 0x6ac0e884a0834f) (w 0x7460348a7a8357 0x23420edc3ad0b9d 0x2220f0c30502b6 0x7ae1f18651070a)))) (q (q (q (w 0x5fc1b080cf055d 0x178c420817d0502 0x33e0ae86050bf2 0xa040af83cf06ed) (w 0x5f632b874682bf 0xa5c14f85f3138d 0x2bca0f9c5c503ee 0x2cc10c41f780ea)) (q (w 0x210419b82850a2a 0xfe428d84130576 0x1d3c2ef875102ba 0x4ea102c74b0dba) (w 0x212430b857f0c26 0x44c0f5420b8c16 0x5f62ef817c8427 0x239210ac1eb0b9d))) (q (q (w 0x85e1b48651066a 0xa04068841f06e9 0x2c42f582170b9e 0x12b405981f70002) (w 0x182c42085f90a2a 0x1d4419f815d0576 0x1d2c36e874f0e4e 0x87e1ee83da842f)) (q (w 0x1bea071c41f01c5 0x54e0a981571596 0x156c0abc3ad03a1 0xd6c20441d186d6) (w 0xdfc21088c900aa 0x8961b482b10176 0x89409b88c900a9 0x86a02ac3690562)))))) (q (q (q (q (q (w 0x210402a838503a2 0x3ec1ff41d182ba 0xb1c3a187470cee 0x173c06881370bee) (w 0x3ee0ae884103a2 0x264397819d0d71 0xcfc32980fb0e7e 0x91c00e40fb806e)) (q (w 0x1a42b38137033b 0x210421083ad01d6 0x3ec04682df02ba 0x3ae523819c811b) (w 0x5741db88410546 0xb7c04685cf01a2 0x17435c408d81f6 0x1bf40798739033b))) (q (q (w 0xb7c04681d18e5e 0xb52046c03701f6 0x1a431f84210512 0x3ee1b482b10176) (w 0x86e1b5855b14f6 0xdac2ad808d02ae 0x19dc1ef816482af 0x123c193801d00d6)) (q (w 0x23407d81658e86 0x1a40b2424582ae 0x2340ab8245075a 0x91606882c682af) (w 0xf7c34c87f5018d 0x344193806b0cee 0x173c12287570e86 0xb520abc08d02ae)))) (q (q (q (w 0x1fa4124c421078e 0x57435c88411686 0x264014872b0e4e 0x23401b81570053) (w 0x47a046c08d0376 0x1c9c07986b90206 0x1561d5805482af 0xb1c33b87430761)) (q (w 0x173c06881370bee 0x2340ae884100aa 0x18142b083c084ab 0xcfc0ae83470ca6) (w 0xdc04c86b90e5e 0x95601b82550e4e 0x7412bc89b0809 0x34424c8a4700c6))) (q (q (w 0x57442080550b9e 0x74412a82df011a 0x15601b825505be 0x86c0b241d18376) (w 0x15404683ab01f6 0x14ac12b408d83a2 0x1264031848f003a 0x210404685cf01a2)) (q (w 0x744014805502ba 0x2e0a014c03700aa 0x1563ef81370472 0x13cc2ef827f0ea5) (w 0x185c2bf80ea811b 0xe1424588310d76 0x1d1c1f18003011a 0x3ae16f80290e92))))) (q (q (q (q (w 0xc34c83b30119 0xf8c07582df0186 0x23601487490e8e 0x3ae0ae884100a9) (w 0xc8c384823b0469 0x574302803706fe 0x194435140fb8176 0x3ec1c283b3046a)) (q (w 0x3ac16f80c30006 0x2360148037011a 0x7dc05684ad0079 0x1d2c36e874700da) (w 0x3a4023860b1082 0xedc19f815d01d6 0x2342e780d1064e 0x182c0e3403d8052))) (q (q (w 0x1e3c374833f0062 0x129c3cd878d094e 0x682023c03d0052 0xb7c19f83b70c16) (w 0xf401480470e8e 0x1b6030801c808f 0xa440d3408d8806 0x1ba43c781c703b2)) (q (w 0xcfc30581950f36 0x23407dc15d1082 0x57442080cd05be 0x236023803d0052) (w 0x23436e81990e8d 0xf40148037008e 0x1cbc0ca8726807b 0xdc01e80478e62)))) (q (q (q (w 0x84c351403d8052 0x30c01b823b046a 0x3ac06885cf011b 0x10a41fd40eb8052) (w 0x1b743a580ad0162 0x4de0ae88410166 0x4dc0b2c0c307f5 0x3ac3a4874703ee)) (q (w 0x3ae0ae88410052 0x1e3209bc1130925 0xb1c066813701f6 0xf6075803d0052) (w 0x2b410c82710319 0x12b40fb80b30332 0x1d5c3a487470a8e 0x3ac01e874b0dba))) (q (q (w 0xcfc0ae860b1082 0x11a01ec029006e 0x23d45204047806e 0x11a056c03705f6) (w 0x1e8a01ec029007a 0x83429580610392 0x2ce01e80290e92 0x11041808501016d)) (q (w 0x36c27682f7076a 0xdfc1c0832304f6 0xdac321815d0bc6 0x1acc0c8869081b7) (w 0x3ac148839081d7 0xfe419481630602 0x40c08480db070a 0x2ec00e84930266))))))) (q (q (q (q (q (q (w 0x192410680c3019a 0x11ec16140db867e 0xa4408785d905f2 0x1dc2b4811f0212) (w 0xd1c2ce80db01f7 0x3441e4844b041a 0x1aea06dc0cd0192 0x2c403880ff0322)) (q (w 0x3fe36e874b038e 0x177c26e846d075d 0x1d2c27f841b05f6 0x1dc08f85470dba) (w 0x21042f180ff003a 0xcfc0ae860b0c92 0x1a643ab80cd0192 0x2cc06885cf01b6))) (q (q (w 0x4206dc0c3007a 0x461bf83810672 0x156c031809f0039 0x8341b58327091e) (w 0x83c05881c6813f 0x740f8816d0452 0x156c031807100ea 0xdac193848f0c16)) (q (w 0x1d5c36e874b067e 0x1d605980db013e 0x1d404fc1bb0079 0x2ce11d86a280eb) (w 0x1a3a06dc30b0cd5 0x8ec35286910086 0x72021c52b048e 0x112c106804301f6)))) (q (q (q (w 0x7dc1a3859d0792 0x2cc1fd815d1082 0xa406880c90186 0x89a021c075007a) (w 0x7403ac1f102da 0x10c193848f00c6 0x10e04f836b0ab6 0x1ae405e81670d2d)) (q (w 0x1b643998535038e 0xd0436d8041006e 0x1cfc012828d06fe 0x2ec01b833f0c16) (w 0x10441e85288083 0xdc0148731007a 0xc40e340418086 0x1cfc19f860b0082))) (q (q (w 0x1c9c39980290e62 0xc601b80430db2 0x106042845f1475 0x14ac04282670e71) (w 0x7431c88490c6a 0x9ec1a086db0082 0x441c0837f04ea 0xdc395844b051a)) (q (w 0x26ac0cf4011815a 0xe1c1c5836f0182 0x57420983f90bc6 0xf405d80110b9e) (w 0x2b401286d90e66 0xdc01487310062 0xfd420b40118086 0x10c435c40418206))))) (q (q (q (q (w 0x8e405687270082 0xa43988031006e 0x6ec0088043006e 0x6443624011807a) (w 0xc6c44540299462 0x8d43cd86a109fe 0xf60c882a28063 0x10611283ad00d1)) (q (w 0x5640480650029 0x16401b82450041 0x2160088043801a 0x10c3ab808111b9) (w 0x2692040c011001a 0x8ec11c8a7b025a 0x344040836b0ab6 0x3402c80370042))) (q (q (w 0x31c34c40818022 0x16412483df070a 0x1d0c01b8021001a 0xef41dd82d4813f) (w 0x91402c40ad8492 0xc82059c021001a 0x49205ec423119a 0x1a6435d80c1846e)) (q (w 0x1d5a063c1450282 0x27e3a1809f015a 0xffc1ee82a301e9 0xc243a383850842) (w 0x1d0c0638677013e 0x840688081010a 0x440068059006e 0x1aec18e8b008103)))) (q (q (q (w 0x1a640a2813f0cee 0x19da042c7430772 0x27e06385ff063a 0x5aa032c0650f45) (w 0x44c38081dd0f1e 0x3402c80d10262 0x13e2056c0370042 0x19412383171406)) (q (w 0x6ea07dc01100c2 0x2b452140ff8102 0x3440ae884101fe 0x3402c80370042) (w 0xb7c056c01d0022 0x18c03a41098102 0x156c06884cf024b 0x84006805906d6))) (q (q (w 0x3fc07d4137806e 0x42604082df0212 0x1874100842f0355 0x5d41da82910b3e) (w 0x22340a481418326 0x4c407481dd002a 0xd1c2ce806501a2 0x3402c83790c56)) (q (w 0x57442080ff1486 0xdc01080d10896 0x204008800d00b2 0xb7c00e81090992) (w 0x6ec07d40158102 0x56040801505be 0x19659f80c10b41 0x5600880150e92)))))) (q (q (q (q (q (w 0x133c031889b0251 0x34411b82470546 0x3402c80810376 0x30601b80110042) (w 0xa8c26783650809 0x34405681bb048e 0x3402c80370042 0x20416f80810022)) (q (w 0x344198814e815b 0x16400e815d1082 0xdc59381bb0042 0x340408015015a) (w 0x11449a40fb8022 0x3441748af900ee 0x53c286800d00b2 0x57442081bb01f6))) (q (q (w 0x84068801d164e 0x204008800d00b2 0x11600a8037015a 0x2cdc24180c10335) (w 0xb7c0568045048e 0xc944bf40458102 0x2ab42128389070a 0xaec08882fb05fe)) (q (w 0x6ec3a3817f13f2 0x34400e80771486 0x1d4436e874b0102 0x17e42f18841008a) (w 0x16400a815d0c0a 0xdc0088021001a 0x1d1c1238314815b 0x57430280ad0376)))) (q (q (q (w 0x1143a980810ea2 0x1d0c04f808105be 0x460088015008a 0x203439c80870e75) (w 0x116106847a802b 0xc0088037002a 0x2063d5802c802b 0x21e0fc81f50745)) (q (w 0x5600e80150375 0x2540ee80810f81 0x4c4282409f835e 0x27e01b8021013e) (w 0xc01b86fd0a09 0xb2056c015003a 0x44c38086e90f1e 0x10f421d8454805b))) (q (q (w 0xdac30f8081010e 0x2060d7847f02aa 0x1e94060c1eb0f2d 0x334110806f0102) (w 0xedc27d81390b9e 0x574420802d1272 0x740018011015a 0x34404f4015802a)) (q (w 0x5400680590042 0xc0088037003a 0x28cc191821e802b 0x23c412082b509de) (w 0x3f439b880d1442 0x194c39d80030376 0x18ac1b58643067e 0xb601b801106f2))))) (q (q (q (q (w 0x11bc34b823b0e7d 0x16c33381a305e2 0x1840018a210366 0x1b643998737002a) (w 0x18d430580370e76 0x6ec00b8011067e 0x210401683b70272 0x2242e7402d82ba)) (q (w 0x17c1b683e3070a 0x1cbc37e801500c2 0x219a016c037005a 0xcca02dc011048e) (w 0x17e27784eb069e 0xa442f7805b0856 0xdac32180d1019a 0x54c106810b0226))) (q (q (w 0x16e1b5855b14f6 0xccc2f5825b0001 0x13bc27588a3069e 0x16c3e086ff0856) (w 0xdac321855b041a 0x42c08781130022 0xb400a80030376 0x16e1c888d08003)) (q (w 0x1be3c7833f0c16 0x6c02a885d129d 0xa44066817b064e 0x1ba4259830d00de) (w 0x44c00087e50e02 0x18d400a80610006 0x187c0ae8841067e 0x6008802d06d6)))) (q (q (q (w 0x1e4a00dc4930375 0x2c402d406f83d6 0x12c02484a280b7 0x7ac186878f00b6) (w 0xcfc31a860b0966 0x210409c83790c56 0x184001815302ba 0x3041db80cd0192)) (q (w 0x24e42e7801b00de 0x210400a80610002 0x6008802d02ba 0x6e12882371551) (w 0x1a4a016c7d30d96 0x12611d8239025a 0x1e435682510551 0xb9c12386d28097))) (q (q (w 0xb40a380490096 0x3402c80610286 0x600880150002 0x23402a40158a56) (w 0xd42016c15d1082 0xdc0168031046e 0x54008800101ae 0x6402d402d8226)) (q (w 0x35424c82b30716 0x1e3c01685cf1636 0x44c00a87010dd2 0xcfc305810b021e) (w 0xdac2ad815d1082 0x14ac37e4019806e 0x401b8019005b 0x3a200cc00105be))))))))) (q (q (q (q (q (q (q (q (w 0x400c80318a56 0x1cc410a872e8033 0x1cbc0c480370926 0x1cdc39986d90e62) (w 0x210409c80170926 0x4401b815d076e 0x416f80150032 0x44c43f8948802f)) (q (w 0xdac2ad801d006e 0x7400a811f0022 0x21c3fe4015802e 0x90411140198482) (w 0xdac2ad8133012a 0xdc008887f0fca 0x1cc00c404b8226 0x1e3c02583270452))) (q (q (w 0x43c3f2870110fe 0xdac2ad80370226 0x47c00883470b3a 0x5c00e80150376) (w 0x74016811e802b 0x1bf2016c0370033 0x5c016404b8376 0x25200ac0150002)) (q (w 0x3e200bc177103a 0x4c400b402d81a2 0x5e006805901a2 0x5601b80b30029) (w 0x1560f781a50921 0x6000801505bd 0x10ac43381910d51 0x3ac14885ef00be)))) (q (q (q (w 0x4406880cd0186 0x42c0898103041a 0x8341b586430146 0x18c1b981ee802b) (w 0x16e04888410272 0x6ec01ec03d0469 0x18c02a406f806e 0x1e60ae88410272)) (q (w 0x16a025c0370095 0x10c200ac20d002a 0x21e4270405b942e 0x7c408b81ee8103) (w 0x16c35c8b4300c6 0x5439b815d1082 0x49200ac011006e 0x1bc1b583270ab6))) (q (q (w 0x62a037c0790226 0x1bc02d80370376 0x560018001002a 0x4cc0dd80950f25) (w 0x114089848f00b7 0x7408f8011035e 0x21e0dc801c80df 0x105407182f101a5)) (q (w 0x43c0858291091e 0xcfc30586d90e66 0x6bc39b84e105a2 0x5e408f8011006e) (w 0xd1c242859d010e 0x1cdc00e81af101a 0x21e01b801100de 0x1414043806f0095))))) (q (q (q (q (w 0x560018015003a 0x5401b852b0079 0xb7c10680a30226 0x11a01ec079002a) (w 0xf601e80150a56 0x17bc02f81730859 0x4cc2b482910c3a 0x42c089820d019a)) (q (w 0x16741b586430ab6 0x125c09380d1068e 0xf400e811f003a 0x156c1114047802a) (w 0x21fc02d824106d6 0xdc04981130376 0x11c093801d0022 0xdc01e8019007a))) (q (q (w 0x11400e4015802a 0xdc398800300c2 0x1cc200cc0150062 0x6400a80370926) (w 0x640dd80e88033 0x24c03c8015802a 0x660218015802a 0xdc50b814d0055)) (q (w 0x504446403d8022 0x4c400b81dd03c6 0x6bc010805901a2 0xd1c2ce836b0ab6) (w 0xdc00683790c56 0x740ae88411486 0x42648003007a 0x84006805901a2)))) (q (q (q (w 0x6400a8149006e 0x8dc51c803e8003 0x12406b81ed0466 0x84006805901a2) (w 0xb7c0004045806e 0xb402c40018032 0x6601b8021001a 0x156c0d780170921)) (q (w 0xc030836b003a 0x5e3d080370042 0x4400a80010062 0x4fc014803e805b) (w 0x34402280d701da 0xdc010800d00b2 0x6400e40298f42 0x400b802d0052))) (q (q (w 0xf5a000c011002a 0x234408a82f7052e 0x1d2c10285df0986 0x178c19f860b0e92) (w 0x2c4099875302ba 0x2d439380c9019a 0x5636e8751074e 0x7cc0e6847303fd)) (q (w 0x1d2c09a8a210cce 0x178c19f86350ea2 0x21c42ef875302ba 0x130c46881d306a6) (w 0xcfc3058749040a 0xe9c3a983790c56 0x44000874f0ea2 0x40088037002a)))))) (q (q (q (q (q (w 0x6ec3a3401583be 0x1b743a5854903c2 0x178c420833f0c16 0x1d2400a875302ba) (w 0x151c3ab40158002 0x21c41d0823b016e 0x130c468807106a6 0x1d443a486dd0e96)) (q (w 0xde4315833f0c16 0x57442081390ea6 0x541db80c30d32 0x441d380370e4e) (w 0x6ec0be40158002 0x43a48015002f 0x83c103803a802b 0x156c193822900e6))) (q (q (w 0x1d5c510816506d6 0x1d2c25581d708e6 0x5dc1b5861f0ea2 0x443a780370e4e) (w 0x6400b87488033 0x43a98015003a 0x56000874900ca 0x1d240dd82170e8d)) (q (w 0x5e0008011006e 0xbac166840d13f1 0x1d2436e874b00ee 0x1c9c0ae85e30ea2) (w 0x4400b80370e9e 0xf5c1ec40198002 0x454058859f0402 0x2d40d48259032e)))) (q (q (q (w 0x1dc08f8095091a 0x12ac0e282990032 0x1d3c36e874b02ee 0xdac30f87510e92) (w 0x5c1d380150992 0x1c9c06480cd0022 0x19ea00cc0370002 0x2c2014c3c505f6)) (q (w 0x138424f83d700a2 0x136417d84b10826 0x276c14c846d09ba 0x1aec014816d038a) (w 0x1a6400c801d0322 0x1d2c06680c30192 0x1d24393874f0dba 0x18ac1b5861f0ea2))) (q (q (w 0xe9c00a803706f2 0x660008011002e 0x5b40d2808113b5 0x1dc00e81f103de) (w 0x5c00c832700c6 0xdac30f87510e9e 0x5600a80110002 0x7400bc177044d)) (q (w 0x3402c803d01a2 0x1d3c1b5855b002a 0x401b87270022 0x73405381b6802b) (w 0x4cc04a848d009a 0x268a00cc0c9019a 0xa60388139009e 0x60403182370255))))) (q (q (q (q (w 0x210400a87430322 0x1c9c061869902ba 0x47a016c001006e 0xb4018c01d0032) (w 0x1c9c008874f0dba 0x5424b80370002 0x156c03a8726802b 0x54193806306d6)) (q (w 0xc9c21380370002 0x5dc0504015802a 0x16840c880d1003a 0x540068059167e) (w 0xdc39380110e9e 0x2692000c0010e92 0x1a4008823701ae 0xc400080370e4e))) (q (q (w 0x443a786dd092e 0x7b200ac0370e4e 0x19dc10480d7030a 0x123c2fb8063003a) (w 0x5744208015064e 0x3140de40158022 0x1c043f2894f0d42 0x2e2016c3b7094e)) (q (w 0xc8415682a113ca 0x37421288c9146e 0x1a42e783df075a 0xc605d800101a2) (w 0x406880410b9d 0xf0435c403d8a56 0x14ac01e80990e5e 0xd1c32986050ac2)))) (q (q (q (w 0x401b833f02ba 0x1bf201ec2df002a 0x14ac01b83b7058e 0x173a022c015007a) (w 0x1d74374816900f6 0x129c06c82a30fca 0x1140008011076e 0x5600a803d0a56)) (q (w 0x39c1c282490ced 0x43a78753007e 0x178c010805901a2 0x4401b800d02ba) (w 0x1d3c1b08746807b 0x17e42da852b14f6 0x344008815d068e 0x54010800d00b2))) (q (q (w 0x19da00ac2df006e 0x1a044734045818e 0x12a44a8806b064a 0xa4c1ee84cf0a4e) (w 0x2f4089817f02a2 0x344465893510ca 0x17e4420800d00b2 0xdac30f815d0c0a)) (q (w 0xe1401f8034808f 0x57442080d107fe 0x82444d83c2806b 0xc4193804b80c6) (w 0xdc00a80110e4e 0xc416381ba809b 0xdc00080f3009f 0x13c0264051809a))))))) (q (q (q (q (q (q (w 0x1ae40258b42809f 0x21040268051009e 0xdc00a801102ba 0x16d404581ba8097) (w 0x8401e83470ac2 0x123a025c0370096 0x55c025801d0062 0x12c00e80370002)) (q (w 0xf402181ba8063 0x10c04240318062 0x3cc03481bb0242 0xc41dc80370792) (w 0x7ec197403d8002 0xf400080310772 0x1d4c0de87568063 0x3440ed403d8e9e))) (q (q (w 0xb401e404380d2 0xffc2e78aa1070a 0xc40b482770762 0xb60088001006e) (w 0x1a406880dd0b9d 0xf6000803701e6 0xb401e80d901e1 0xb60ae88410062)) (q (w 0x7401f87e5026d 0xc41ff8035070a 0x3402c80d10022 0x401b80f3005a) (w 0x2cc42b680be806b 0x94411b80db0036 0x8e42b6401b81ca 0x24d40238113099e)))) (q (q (q (w 0xd402282510036 0xb4006805901a2 0xc4000803701e6 0x15c2e7401b8022) (w 0x41db806901a2 0xb6018801b0546 0xb439c819d0e5d 0x6c1518015006e)) (q (w 0x10c0c7402d8062 0x6c1518001076e 0xb40a5802d0062 0x6c0188015006e) (w 0x89c0ea81e8805b 0xd1c2da842704a6 0x16406884cf00c6 0xdc010800d0546))) (q (q (w 0x6e01680310036 0xc7457c82030479 0x2e0058331006e 0xb619380d90b29) (w 0x164098815f0fc9 0x1540224035801a 0x18c01ec077003a 0xb449a8035099e)) (q (w 0x1a4005815d0bf2 0x5400880f30662 0x6c0188001006e 0x6c07080008017) (w 0xa6c013837c8023 0x207c504835b165a 0x10c03485cf0842 0xdc1db84f70176))))) (q (q (q (q (w 0xc400d800b0546 0x1cba00ac0110002 0x4400a8727077e 0xf2008c031006e) (w 0x344267806301c2 0x4400680590042 0xa8c00d8001006e 0xf6a005c0310016)) (q (w 0x40c3ae86bf07fa 0x98413180fd0226 0x10c43e85ce8023 0x21041db89390176) (w 0x563a1801102ba 0x4c0298a430935 0x133c031800f0012 0x54006805901a2))) (q (q (w 0x1cac0ae88410022 0xdc000800b0e86 0x2632b872e8003 0x72005c1c10039) (w 0x77c4e9400f837e 0x4e4f5801c8023 0x3ba00ac22f0039 0x122400e401b83be)) (q (w 0xb6076801c804f 0x72015c02b0039 0x23c00e4031909e 0xf6033801c806b) (w 0x7201fc56f0039 0x191400e4043843a 0x76104801c808b 0x1a023c00d00b1)))) (q (q (q (w 0x46c3e0400794d6 0x13625b8b348097 0x2027c7db02b9 0x14bc0004051847e) (w 0x18441ca804c80a7 0x151c4178345040e 0x12c08384370346 0x182c017873b0f82)) (q (w 0xe5c3f9833f0ca6 0x122026c36b0c86 0x14b40004049828e 0x2e005800080ab) (w 0x6d202bc24f0001 0x2a4000405980a2 0x17e125800080b7 0x2030c0cb0001))) (q (q (w 0x934000400f801e 0x5600a800080cb 0x452033c1010001 0x24bc000406b80a2) (w 0xd601a800080df 0x201ec03d0001 0x10c000403f807e 0x602280008087)) (q (w 0x62022c051039d 0x2034277401980a2 0x146064809b013a 0x20f41c6851f0f89) (w 0x13a2038c1ad06e2 0x1f12039c80d14e6 0x135c4554075823a 0x8b416d80330156)))))) (q (q (q (q (q (w 0x15c0fe4005800a 0xcac58d804e8067 0x340238071071a 0x154026803280e3) (w 0xc0368071007a 0xf402a815d0bf2 0x2904004403d80a6 0xf601e805a8013)) (q (w 0x56a026c05500d9 0xc142a488d10c02 0xcfc30583470afe 0xe5c317815d0bc6) (w 0x1b619f86350386 0x73405b858d00b1 0x12cc31d83ed061a 0x68c46880291442))) (q (q (w 0x1e3c3cb87930f2a 0x18d430583470afe 0x1660ae85e3067e 0x112038c05500d9) (w 0x1c402587c703ee 0x1540f5810d0222 0xe5c31783470afe 0x126417683d0808b)) (q (w 0xf8c02281ad0656 0x15fc30280590cae 0x1541a3815d0012 0xf4024805300b6) (w 0x10c0414009809a 0xb2004c0550012 0x2601b80090086 0xb63c98a210f29)))) (q (q (q (w 0x5a401a80690d71 0x18c03e813b097e 0xb40ae8841003a 0x1540d2803f0046) (w 0xca00ec0530012 0x740d6813d020a 0xb40ae86051082 0x1540d2803f0046)) (q (w 0x15400080530012 0x8e0168796803b 0x1efa002c00f0009 0x142c16087cb019e) (w 0xdac3218005035a 0x18bc0d280230c02 0x740008055072e 0xaa002c05300aa))) (q (q (w 0x16c002800f8026 0x1fc09880f4800b 0xf7417d818308e2 0x13c1c28421084a) (w 0x2400080d100a6 0x140068021008e 0xe5c3f9815d0bc6 0x9e2002c05b00aa)) (q (w 0x3c00280610472 0x1940574005806e 0x17c03380311352 0x172000c001000a) (w 0x1ce439786b9020a 0x602a80008013 0x9e2007c0630935 0x140058265004e))))) (q (q (q (q (w 0x52000c00100c2 0x16c00080050062 0x1628b879a8003 0x2e0c382430f29) (w 0x14c002823700dd 0x22fc3cb400580ae 0x15c0fe80050016 0x154029815d1082)) (q (w 0xd4452b8382800b 0x19402b823914fa 0x4e11d86ac8017 0x1cec58886cf0422) (w 0x57442080570016 0x14c02a833f0ca6 0x6409c4005800a 0x5744208569064e))) (q (q (w 0x88a005c3971066 0x10f40b04015840e 0x10ac5a080a7068a 0x14406681b10352) (w 0xc9c2b480950016 0x190c1cb87f31066 0xdac2ad8177002a 0x116200cc00100ee)) (q (w 0x3340cb81b10162 0xc9c246809500a2 0x5dc22a836b0c86 0x1dc00ec3970fe6) (w 0x6438380750f96 0xcca00cc0010992 0x189431385e70506 0x138c1a5829f08fa)))) (q (q (q (w 0x5bc11088dd075e 0x33427f833f0c92 0xec0cb83ae8047 0x8c00a81e503ce) (w 0x4e402880cd002b 0x57442083270932 0xe5c419833f0c92 0x1bdc1b586430ab6)) (q (w 0x1dc27f87bf0f56 0x132400080190f8a 0xae416c834c8033 0x7c01c40238cbe) (w 0x4e405a802302f2 0x194c0ae8841064e 0x19241cb87f304ba 0x29cc39c8077067e))) (q (q (w 0x1cdc039880d0e7e 0x190c00c86d90e66 0x14000805506d6 0x2c215801c8033) (w 0x1dc1cb88330ad2 0x2e00085110992 0xc9c061823b0d51 0x15400080770016)) (q (w 0x1cba005c0050032 0x101c18883cb00a6 0x1ccc0e581710a06 0x120200ec33f0ca6) (w 0x7c14c81970162 0x7e01c80f703ca 0x7c00e82390e2d 0xc9c09c8051016a)))))))) (q (q (q (q (q (w 0x210436c85110992 0x190c1cb883302ba 0x1ce4406873706d6 0x64005805500ee) (w 0x5a002c0050002 0x156c023802101a2 0x1f12005c00106d6 0x8dc11c86a901be)) (q (w 0x192400580651552 0x160028047067e 0x8ec04b806d0d41 0x6b409c80530026) (w 0x30c0ae88410932 0x403b8055064e 0x1b4014806a8017 0x5742f18841005e))) (q (q (w 0xbd41f381588027 0x1e743c683670362 0xc3d48399151a 0x178c00980530082) (w 0x16742b4833f0ca6 0xc9c06680c9068e 0x40ae88410272 0x1f3c21b80148027)) (q (w 0x16d400987b30f8e 0x15a4225833f0c92 0x33406483470b3a 0x4e424c81ad064e) (w 0x1dc000815d1082 0x15400080050016 0xca41c2855e8017 0x1e6c08c87a90576)))) (q (q (q (w 0x4c27f83ae8027 0x11b402980410006 0xcfc324822b0022 0xc9c05d80010036) (w 0x5744208499035a 0x14005807704ca 0x2bf2001c0550002 0x3cc3988a410416)) (q (w 0x4bc1f981ad0d72 0x9439d80530e5e 0x22005c0550e72 0x2c11580530862) (w 0x14000807700aa 0x292001c0370006 0xb04361400980ca 0x28cc3ca400b8d9a))) (q (q (w 0x290c00581050246 0x194c0ae88410306 0x14c02b8047067e 0xc023802101a2) (w 0x22000c0550002 0x2602b8231046e 0x19b411b80af000d 0x38402b8065001a)) (q (w 0x1400080030012 0x98c000c05b006e 0x1612f80008007 0x1d6c02384b9064d) (w 0xe00080050006 0xa002c05f001d 0xb0402d400780ee 0x402a876d0013))))) (w 0x400380530eba 0x1c0028002800f 0x14c004875c8007 0x402a876d0006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h62 h79 h80 h88 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1208 u32 32),Z2370,Z3737⟩,⟨Z378,(R u39 Z1763 39),Z2673,Z3910⟩,⟨(R u15 Z620 15),(R u39 Z2016 39),(R u62 Z2971 62),Z4010⟩,⟨Z941,(R (R Z2221 u111 111) u123 123),Z3488,Z4117⟩⟩,⟨⟨(R u65 Z115 65),Z1355,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3789⟩,⟨(R u1 Z424 1),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨Z671,(R Z2060 u103 103),(R u92 Z3117 92),Z4030⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2243,Z3546,Z4135⟩⟩,⟨⟨Z194,Z1464,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u15 Z517 15),Z1872,Z2795,Z3950⟩,⟨(R u15 Z779 15),Z2103,(R u63 (R u62 Z3266 62) 63),Z4051⟩,⟨Z1064,Z2269,Z3596,Z4154⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R u65 Z1692 65) 98),Z2636,Z3882⟩,⟨(R Z563 u79 79),(R u98 Z1943 98),Z2912,Z3991⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2158 98),Z3339,Z4088⟩,⟨(R (R Z1151 u31 31) u55 55),Z2331,Z3684,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1242,(R Z2380 u126 126),Z3756⟩,⟨(R (R Z400 u80 80) u88 88),Z1780,Z2682,Z3914⟩,⟨Z628,(R u39 Z2021 39),Z2989,Z4014⟩,⟨Z961,Z2226,Z3505,Z4121⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1367 u31 31) u59 59),Z2488,Z3800⟩,⟨(R u65 Z446 65),(R u98 Z1836 98),Z2733,Z3934⟩,⟨(R u94 Z705 94),Z2070,(R u127 (R u125 Z3163 125) 127),Z4036⟩,⟨Z1027,Z2254,Z3561,Z4139⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨(R u15 Z524 15),(R Z1901 u103 103),Z2859,Z3954⟩,⟨(R u15 Z786 15),Z2117,(R u63 Z3272 63),Z4056⟩,⟨Z1075,Z2276,Z3633,Z4159⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1730 98),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨Z572,Z1955,(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u82 Z912 82),Z2170,Z3424,Z4092⟩,⟨(R (R Z1176 u88 88) u95 95),(R u62 Z2337 62),Z3699,(R (R Z1176 u88 88) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1254,Z2453,Z3761⟩,⟨(R (R Z405 u80 80) u88 88),(R Z1795 u103 103),Z2696,Z3920⟩,⟨(R u15 Z633 15),Z2051,Z3071,Z4021⟩,⟨Z967,Z2231,Z3524,Z4126⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u92 Z1425 92) 96),Z2525,Z3809⟩,⟨Z455,(R u98 Z1840 98),Z2753,Z3938⟩,⟨(R u15 Z726 15),Z2083,(R (R u125 Z3175 125) u126 126),Z4041⟩,⟨Z1039,Z2258,Z3577,Z4144⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u94 Z1540 94) 96),Z2604,Z3868⟩,⟨(R u15 Z531 15),(R u34 Z1911 34),(R Z2883 u55 55),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2126 34),Z3321,Z4060⟩,⟨(R u18 Z1089 18),(R (R Z2297 u47 47) u61 61),Z3641,Z4165⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u98 Z1736 98),Z2653,Z3899⟩,⟨(R u92 Z599 92),(R u39 Z1971 39),(R u125 Z2944 125),Z4002⟩,⟨Z924,(R (R Z2191 u47 47) u59 59),Z3456,Z4096⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u62 Z2343 62),Z3716,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1283 u90 90),(R Z2460 u47 47),Z3765⟩,⟨(R u1 Z417 1),(R u34 Z1802 34),Z2706,Z3924⟩,⟨Z653,Z2055,(R (R Z3094 u28 28) u59 59),Z4026⟩,⟨(R u92 (R u82 Z998 82) 92),Z2239,Z3540,Z4130⟩⟩,⟨⟨Z159,(R u96 (R u92 Z1438 92) 96),Z2541,Z3828⟩,⟨(R (R Z510 u66 66) u90 90),(R u39 Z1855 39),(R u62 Z2767 62),Z3944⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2091,(R u62 (R (R Z3200 u30 30) u61 61) 62),Z4045⟩,⟨Z1051,Z2265,Z3591,Z4148⟩⟩,⟨⟨(R Z270 u2 2),(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3876⟩,⟨Z548,(R u34 Z1922 34),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3983⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2145 98),Z3328,Z4081⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u125 Z2308 125),Z3670,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z329,(R u98 (R Z1745 u66 66) 98),Z2664,Z3905⟩,⟨(R u92 Z611 92),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u125 Z2957 125),Z4006⟩,⟨Z936,Z2205,Z3463,Z4100⟩,⟨Z1189,Z2356,Z3722,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R Z2376 u126 126),Z3738⟩,⟨Z383,(R u39 Z1764 39),Z2678,Z3911⟩,⟨(R u15 Z621 15),(R u39 Z2017 39),(R u62 Z2972 62),Z4011⟩,⟨Z948,(R (R Z2222 u111 111) u123 123),Z3495,Z4118⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3791⟩,⟨(R u1 Z426 1),(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨Z675,Z2064,(R (R Z3118 u123 123) u128 128),Z4031⟩,⟨(R u82 Z1012 82),Z2250,Z3553,Z4136⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R u15 Z518 15),Z1877,(R Z2801 u126 126),Z3951⟩,⟨(R u15 Z781 15),Z2106,(R u63 (R u62 Z3267 62) 63),Z4052⟩,⟨Z1065,Z2271,Z3613,Z4155⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1694 65) 98),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R Z564 u79 79),(R u98 Z1944 98),Z2920,Z3992⟩,⟨(R u82 Z902 82),(R u98 Z2160 98),Z3341,Z4089⟩,⟨(R (R Z1153 u31 31) u55 55),(R u62 Z2332 62),Z3686,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,Z2435,Z3758⟩,⟨(R Z402 u88 88),Z1781,Z2690,Z3915⟩,⟨(R u15 Z630 15),Z2027,Z2994,Z4017⟩,⟨Z963,Z2228,Z3506,Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1369 92),Z2499,Z3803⟩,⟨(R u65 Z447 65),(R u98 Z1837 98),(R u125 Z2735 125),Z3935⟩,⟨(R u94 Z717 94),Z2076,(R u127 (R u125 Z3164 125) 127),Z4037⟩,⟨Z1032,Z2255,Z3572,Z4141⟩⟩,⟨⟨(R u1 Z207 1),(R u125 (R u94 Z1482 94) 125),Z2594,Z3860⟩,⟨(R u15 Z525 15),Z1905,Z2878,Z3955⟩,⟨Z788,(R u34 Z2119 34),Z3317,Z4057⟩,⟨Z1076,Z2283,Z3635,Z4160⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 Z1731 98),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨Z574,(R u39 Z1959 39),(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2172,Z3432,Z4093⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u62 Z2339 62),Z3703,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1256,(R Z2456 u47 47),Z3762⟩,⟨Z406,Z1799,Z2697,Z3921⟩,⟨(R u15 Z634 15),Z2052,Z3085,Z4023⟩,⟨(R u18 Z971 18),Z2233,Z3525,Z4127⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1426 92) 96),Z2537,Z3823⟩,⟨Z460,(R u98 Z1841 98),(R u62 Z2755 62),Z3941⟩,⟨(R u15 Z735 15),Z2086,(R u62 Z3194 62),Z4042⟩,⟨Z1043,Z2259,Z3578,Z4145⟩⟩,⟨⟨(R u65 Z232 65),(R (R u94 (R Z1551 u90 90) 94) u126 126),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z536,(R u34 Z1916 34),(R Z2884 u55 55),Z3959⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2128 34),Z3323,Z4061⟩,⟨(R u18 Z1095 18),(R (R Z2299 u47 47) u61 61),Z3644,(R u18 Z1095 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1737 98),Z2654,Z3900⟩,⟨(R u92 Z601 92),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2946,Z4003⟩,⟨Z926,(R (R Z2193 u47 47) u59 59),Z3458,Z4097⟩,⟨(R (R Z1181 u95 95) u119 119),Z2344,Z3718,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1286 u90 90),Z2461,Z3773⟩,⟨(R u1 Z420 1),(R u34 Z1810 34),Z2710,Z3926⟩,⟨Z663,Z2056,(R (R Z3095 u28 28) u59 59),Z4027⟩,⟨(R u82 Z999 82),Z2240,Z3542,Z4131⟩⟩,⟨⟨Z172,(R u96 (R u92 Z1439 92) 96),(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z512,(R u39 Z1866 39),(R u62 Z2768 62),Z3945⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2093,(R u62 (R (R Z3201 u30 30) u61 61) 62),Z4046⟩,⟨Z1053,Z2266,Z3593,Z4149⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1668 1) 34),Z2623,Z3879⟩,⟨Z558,(R u34 Z1924 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3984⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2148 98),Z3333,Z4082⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2324 u111 111),Z3680,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z332,Z1746,Z2665,Z3907⟩,⟨(R Z613 u80 80),Z2011,(R Z2962 u123 123),Z4007⟩,⟨Z937,(R (R Z2217 u111 111) u123 123),Z3464,Z4114⟩,⟨Z1192,Z2357,Z3724,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R Z2378 u126 126),Z3739⟩,⟨Z386,(R u39 Z1765 39),Z2679,Z3912⟩,⟨(R u15 Z622 15),(R u39 Z2019 39),(R u62 Z2977 62),Z4012⟩,⟨Z949,Z2223,Z3496,Z4119⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3793⟩,⟨(R u65 Z440 65),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨(R Z694 u30 30),Z2065,(R u127 (R u125 Z3161 125) 127),Z4032⟩,⟨Z1023,Z2252,Z3559,Z4137⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨(R u15 Z519 15),Z1886,(R Z2804 u126 126),Z3952⟩,⟨(R u15 Z782 15),Z2112,(R u63 Z3269 63),Z4054⟩,⟨Z1071,Z2273,Z3620,Z4156⟩⟩,⟨⟨(R u39 Z304 39),(R u98 (R u65 Z1695 65) 98),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨Z565,(R u98 Z1948 98),Z2922,Z3995⟩,⟨(R u82 Z906 82),(R u98 Z2161 98),Z3375,Z4090⟩,⟨(R (R Z1154 u31 31) u55 55),Z2333,Z3688,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,Z2446,Z3759⟩,⟨(R (R Z403 u80 80) u88 88),Z1792,Z2691,Z3916⟩,⟨(R u15 Z631 15),Z2028,(R (R Z3016 u90 90) u126 126),Z4018⟩,⟨Z964,Z2229,Z3517,Z4124⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1375 92),Z2511,Z3805⟩,⟨(R u65 Z449 65),(R u98 Z1838 98),(R u125 Z2744 125),Z3936⟩,⟨(R Z719 u80 80),Z2077,(R u127 (R u125 Z3165 125) 127),Z4039⟩,⟨Z1037,Z2256,Z3574,Z4142⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u94 Z1528 94) 96),Z2597,Z3861⟩,⟨(R u15 Z529 15),(R u34 Z1906 34),(R Z2880 u55 55),Z3956⟩,⟨Z790,(R u34 Z2122 34),Z3318,Z4058⟩,⟨(R u18 Z1077 18),Z2285,Z3637,Z4162⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1732 98),Z2647,Z3896⟩,⟨(R Z588 u28 28),(R u39 Z1962 39),(R (R Z2935 u59 59) u61 61),Z3999⟩,⟨Z917,Z2174,Z3445,Z4094⟩,⟨(R (R Z1178 u88 88) u119 119),(R u62 Z2341 62),Z3704,(R (R Z1178 u88 88) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1259,(R Z2458 u47 47),Z3763⟩,⟨(R u1 Z408 1),(R u34 Z1800 34),Z2699,Z3922⟩,⟨Z643,Z2053,(R Z3092 u59 59),Z4024⟩,⟨(R u18 Z974 18),Z2235,Z3536,Z4128⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1427 92) 96),Z2538,Z3826⟩,⟨Z471,Z1852,(R u62 Z2761 62),Z3942⟩,⟨(R (R u15 Z746 15) u47 47),Z2088,(R u62 (R Z3198 u61 61) 62),Z4043⟩,⟨Z1044,Z2261,Z3579,Z4146⟩⟩,⟨⟨(R u65 Z233 65),Z1659,(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z542,(R u34 Z1917 34),Z2897,Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2134 34),Z3325,Z4062⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2300 u47 47) u61 61),Z3663,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u98 Z1739 98),Z2655,Z3901⟩,⟨Z606,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u125 Z2955 125),Z4004⟩,⟨Z934,(R (R Z2195 u47 47) u59 59),Z3460,Z4098⟩,⟨Z1186,(R u62 Z2345 62),Z3719,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),Z2472,Z3774⟩,⟨(R u1 Z421 1),(R u34 Z1811 34),Z2719,Z3927⟩,⟨(R Z667 u79 79),Z2057,(R (R Z3096 u28 28) u59 59),Z4028⟩,⟨(R u82 Z1000 82),Z2241,Z3543,Z4133⟩⟩,⟨⟨(R Z190 u66 66),(R u92 (R Z1444 u90 90) 92),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R u15 Z513 15),(R u39 Z1867 39),Z2782,Z3947⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2094,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4047⟩,⟨Z1059,Z2267,Z3594,Z4150⟩⟩,⟨⟨Z276,(R u34 (R u1 Z1669 1) 34),Z2624,Z3880⟩,⟨(R Z559 u79 79),(R u98 Z1932 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3985⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2154 98),Z3335,Z4084⟩,⟨(R u82 Z1121 82),Z2329,Z3682,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z1751 39),Z2670,Z3908⟩,⟨Z618,(R u39 Z2013 39),Z2965,Z4008⟩,⟨Z938,(R Z2218 u111 111),Z3465,Z4115⟩,⟨Z1201,Z2359,Z3733,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1239,(R Z2379 u126 126),Z3741⟩,⟨Z392,Z1770,Z2680,Z3913⟩,⟨Z625,(R u39 Z2020 39),(R u62 Z2978 62),Z4013⟩,⟨Z950,Z2224,Z3500,Z4120⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2487 u80 80) u128 128),Z3799⟩,⟨(R u65 Z443 65),(R u98 Z1829 98),(R u125 Z2731 125),Z3933⟩,⟨(R Z695 u30 30),Z2067,(R u127 (R u125 Z3162 125) 127),Z4034⟩,⟨Z1025,Z2253,Z3560,Z4138⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z522,(R Z1900 u103 103),(R Z2805 u126 126),Z3953⟩,⟨(R u15 Z784 15),Z2115,(R u63 Z3270 63),Z4055⟩,⟨Z1074,Z2275,Z3632,Z4158⟩⟩,⟨⟨(R u39 Z307 39),(R u34 (R Z1729 u2 2) 34),(R Z2643 u119 119),Z3885⟩,⟨Z569,(R u98 Z1949 98),Z2932,Z3996⟩,⟨(R u82 Z909 82),Z2166,Z3399,Z4091⟩,⟨(R (R Z1155 u31 31) u55 55),(R u62 Z2335 62),Z3697,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1251,Z2448,Z3760⟩,⟨(R (R Z404 u80 80) u88 88),(R Z1794 u103 103),Z2692,Z3918⟩,⟨(R u15 Z632 15),Z2031,(R (R Z3017 u90 90) u126 126),Z4020⟩,⟨Z966,Z2230,Z3521,Z4125⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),Z2512,Z3806⟩,⟨(R u65 Z452 65),(R u98 Z1839 98),(R Z2749 u119 119),Z3937⟩,⟨(R u15 Z725 15),Z2080,(R u127 (R u125 Z3166 125) 127),Z4040⟩,⟨Z1038,Z2257,Z3575,Z4143⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u94 Z1529 94) 96),Z2598,Z3866⟩,⟨(R u15 Z530 15),(R u34 Z1910 34),(R Z2881 u55 55),Z3957⟩,⟨Z795,(R u34 Z2125 34),Z3319,Z4059⟩,⟨(R u18 Z1083 18),Z2294,Z3639,Z4163⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1735 98),Z2652,Z3898⟩,⟨(R Z590 u28 28),(R u39 Z1965 39),(R (R Z2938 u59 59) u61 61),Z4000⟩,⟨Z922,Z2179,Z3452,Z4095⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2342,Z3706,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1282 u90 90),(R Z2459 u47 47),Z3764⟩,⟨(R u1 Z414 1),(R u34 Z1801 34),Z2700,Z3923⟩,⟨Z651,Z2054,(R (R Z3093 u28 28) u59 59),Z4025⟩,⟨(R u18 Z983 18),Z2236,Z3539,Z4129⟩⟩,⟨⟨Z158,(R u96 (R u92 Z1437 92) 96),Z2539,Z3827⟩,⟨Z486,(R u39 Z1854 39),(R u62 Z2762 62),Z3943⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2089,(R u62 (R (R Z3199 u30 30) u61 61) 62),Z4044⟩,⟨Z1048,Z2262,Z3589,Z4147⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z547,(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128),Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2137 34),Z3327,Z4063⟩,⟨(R u82 Z1109 82),(R (R Z2302 u47 47) u61 61),Z3665,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1742 98),Z2656,Z3902⟩,⟨(R u92 Z607 92),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u125 Z2956 125),Z4005⟩,⟨Z935,(R (R Z2196 u47 47) u59 59),Z3462,Z4099⟩,⟨Z1188,(R u62 Z2349 62),Z3721,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,(R (R Z2482 u111 111) u128 128),Z3787⟩,⟨(R u1 Z423 1),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3929⟩,⟨(R Z668 u79 79),(R Z2058 u103 103),(R u92 Z3113 92),Z4029⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2242,Z3545,Z4134⟩⟩,⟨⟨(R Z191 u66 66),Z1447,(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨Z516,(R u39 Z1868 39),Z2783,Z3948⟩,⟨(R u15 Z778 15),Z2102,(R u63 (R u62 Z3265 62) 63),Z4048⟩,⟨Z1063,Z2268,Z3595,Z4153⟩⟩,⟨⟨Z288,(R u98 (R u65 Z1689 65) 98),Z2630,Z3881⟩,⟨(R Z561 u79 79),(R u98 Z1942 98),(R (R Z2911 u88 88) u128 128),Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2157 98),Z3337,Z4086⟩,⟨Z1129,Z2330,Z3683,Z1129⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u39 Z1752 39),Z2671,Z3909⟩,⟨(R u15 Z619 15),(R u39 Z2014 39),(R u62 Z2966 62),Z4009⟩,⟨Z940,(R (R Z2219 u111 111) u123 123),Z3467,Z4116⟩,⟨(R Z1203 u32 32),Z2368,Z3735,(R Z1203 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
