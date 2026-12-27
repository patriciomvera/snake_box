import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351119769646) (lf 90119) (lf 90119)) (lf 90067113590792198824411146) (lf 132505178546321) (lf 2007277)) (node (node (lf 3154255887) (lf 126458870415456) (lf 3154255887) (lf 3154255887)) (lf 32439284441139) (lf 66526963769417) (lf 3359035)) (node (lf 100615582834823) (lf 833265998702641304) (lf 106390194929471084095537184) (lf 3441003)) (node (lf 1368227) (lf 5436416071) (lf 1630362445917274154) (lf 10201374744))) (node (node (node (lf 2617368583) (lf 14362001466) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 116562394103954) (lf 3162371)) (node (node (lf 82209907429036952849072136) (lf 131956831289446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094107701) (lf 136903762026649) (lf 3293509)) (node (lf 972861642219094152) (lf 4094009373) (lf 827491) (lf 3424627)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 62129454063665) (lf 123155772080156))) (node (node (node (lf 110511187435657) (lf 1876035) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417102) (lf 16443482325) (lf 3162395)) (node (lf 5570453523) (lf 30239992635415) (lf 12765570287405265141786) (lf 3408215)) (node (lf 51129505521691) (lf 614467) (lf 1612345298024710182) (lf 3408255)) (node (lf 127005338427527) (lf 14832771277) (lf 1666395641519816786) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 15369683030) (lf 11476885643) (lf 11476885643)) (lf 3288702993) (lf 972895731106496662) (lf 3359023)) (node (lf 954862087519248530) (lf 8120639543) (lf 14832803997) (lf 3490145)) (node (lf 10335993998) (lf 1876181) (lf 108807751488355205353373736) (lf 126453501706256)) (node (lf 15637749927) (lf 6510223433) (lf 66528306077753) (lf 1335410)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 95669055742114) (lf 1728595) (lf 1941693)) (node (node (lf 9731956875) (lf 136354475212896) (lf 9731956875) (lf 9731956875)) (lf 32439284424723) (lf 103972048137830297449857048) (lf 3277117)) (node (lf 118209782145171) (lf 33539064422427) (lf 123709823844560) (lf 3178861)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 62129722712109) (lf 131951596797976))) (node (node (node (lf 4765048839) (lf 1876026) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 7852433491) (lf 3326211)) (node (node (lf 936828446616682632) (lf 933994) (lf 936828446616682632) (lf 936828446616682632)) (lf 12416622771) (lf 136903761928345) (lf 3342663)) (node (lf 1269787) (lf 103915929829532) (lf 1876195) (lf 3277173)) (node (lf 56628540203047) (lf 7181262859) (lf 13577380161131920359472) (lf 10469851164))) (node (node (node (lf 900812294652502150) (lf 15436636262) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218744414351) (lf 1761367) (lf 3522845)) (node (lf 14161191059) (lf 1396146124410372118) (lf 53332555816989) (lf 3178841)) (node (lf 121506572230797) (lf 1663171) (lf 1044962122311188646) (lf 3539327)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 2007157) (lf 15033172003))) (node (node (node (lf 112709673787531) (lf 14362230870) (lf 112709673787531) (lf 112709673787531)) (lf 7583703057) (lf 118211594469526) (lf 3506479)) (node (lf 30238247673863) (lf 8120639541) (lf 6510338135) (lf 3309923)) (node (lf 2214830097) (lf 6912811079) (lf 136904835915977) (lf 136349106503696)) (node (lf 12416524425) (lf 6510223377) (lf 13872528070710125199416) (lf 11677417518)))) (node (node (node (node (lf 1335435) (lf 15369420854) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 63227623530515) (lf 1056863)) (node (node (lf 11745239183) (lf 1876074) (lf 11745239183) (lf 11745239183)) (lf 92487031301390908245950482) (lf 123709622509769) (lf 3473729)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 123709823844560) (lf 3285391)) (node (lf 1417385) (lf 14564270279) (lf 16175177901) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 933946) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 7852499029) (lf 3514795)) (node (node (lf 936845489248239752) (lf 16643981426) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416622741) (lf 9150593986187708924056) (lf 3457359)) (node (lf 50031738707987) (lf 3825606689) (lf 1892455) (lf 3375481)) (node (lf 88859811084653856798556166) (lf 5436448843) (lf 132506789224625) (lf 11677319203))) (node (node (node (lf 5033287691) (lf 16107724912) (lf 5033287691) (lf 5033287691)) (lf 96768768655502) (lf 47834326425623) (lf 3260709)) (node (lf 12013756563) (lf 101167352135846) (lf 53332555702301) (lf 3440987)) (node (lf 990895282651873420) (lf 1646787) (lf 66528037642343) (lf 95667175669776)) (node (lf 3825541159) (lf 1504253957957566534) (lf 13724904574675183108148) (lf 1876131))) (node (node (node (lf 112710479126669) (lf 1876058) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 48934106603545) (lf 3408183)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 778327) (lf 3424615)) (node (lf 53328528744465) (lf 56630687883271) (lf 8855486620552901755048) (lf 95667712540696)) (node (lf 1400875) (lf 62128917192777) (lf 136905641238713) (lf 11677679662)))) (node (node (node (node (lf 873787397950750854) (lf 12214747190) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094042157) (lf 63228026183699) (lf 1056889)) (node (node (lf 44532435656719) (lf 1876082) (lf 44532435656719) (lf 44532435656719)) (lf 3825639475) (lf 119311441666201) (lf 3178821)) (node (lf 48932092846103) (lf 4094124077) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 1876141) (lf 14027399305) (lf 1974385) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 737347) (lf 13356032135) (lf 13356032135)) (lf 26941189349391) (lf 14295916693) (lf 3326223)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 52232909905947) (lf 3277139)) (node (lf 10537361555) (lf 1441222253529727008) (lf 56631493189671) (lf 3219847)) (node (lf 100616656707719) (lf 7315529805) (lf 132506722107568) (lf 475171))) (node (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (lf 3288719401) (lf 12617996332616565440534) (lf 3211559)) (node (lf 117108525670547) (lf 1515577) (lf 123709890928797) (lf 3277149)) (node (lf 10335993998) (lf 1745097) (lf 66527500754985) (lf 117657408552976)) (node (lf 7046897705) (lf 1712209) (lf 16443416757) (lf 1335402))) (node (node (node (lf 918828892453707914) (lf 933978) (lf 918828892453707914) (lf 918828892453707914)) (lf 797232803100295312) (lf 48934106505241) (lf 3522871)) (node (lf 100615582834835) (lf 136901614297257) (lf 70925010313297) (lf 3228009)) (node (lf 319523) (lf 1035945575462789314) (lf 59930564976683) (lf 13087473688)) (node (lf 32438747488267) (lf 123709085556881) (lf 136905574121656) (lf 126455514972206))))) (node (node (node (node (node (lf 155655) (lf 12214288438) (lf 155655) (lf 155655)) (lf 90068884478223274941366282) (lf 132506252353681) (lf 2007261)) (node (node (lf 3154239499) (lf 15033253984) (lf 3154239499) (lf 3154239499)) (lf 63225610018867) (lf 53332287234073) (lf 3391803)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 106390194929471084095471648) (lf 3457387)) (node (lf 1400995) (lf 5973286983) (lf 1630361895557480490) (lf 15369175064))) (node (node (node (lf 4764852231) (lf 737338) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 1744981) (lf 3187075)) (node (node (lf 114908697059469) (lf 15435972710) (lf 114908697059469) (lf 114908697059469)) (lf 3825639445) (lf 136904298930377) (lf 3342661)) (node (lf 972878684850667668) (lf 11658617006051033448476) (lf 860261) (lf 3506547)) (node (lf 56628003282983) (lf 6107537483) (lf 13577380161132188991568) (lf 10469810204))) (node (node (node (lf 110512261243017) (lf 1597541) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899384334) (lf 14832803989) (lf 3244315)) (node (lf 10134659219) (lf 1396146674501828646) (lf 1810525) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 680003) (lf 128108608413863) (lf 3441023)) (node (lf 127005875298439) (lf 15906513101) (lf 1666395641519816754) (lf 14362632278))) (node (node (node (lf 7453250302387237781643) (lf 126458199326806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7583703085) (lf 118761685926038) (lf 3408175)) (node (lf 1237015) (lf 66524279136297) (lf 14832738461) (lf 3514795)) (node (lf 18143888220177) (lf 1026937276964864194) (lf 136905372803303) (lf 9664544784)) (node (lf 12416589993) (lf 7583965257) (lf 66528305946681) (lf 16643981347)))) (node (node (node (node (lf 1335431) (lf 12214550582) (lf 1335431) (lf 1335431)) (lf 94569476931722) (lf 50033618231379) (lf 1810621)) (node (node (lf 96216999387275) (lf 15435874405) (lf 96216999387275) (lf 96216999387275)) (lf 63225878470707) (lf 123709622509781) (lf 3350935)) (node (lf 12282159239) (lf 32439015923739) (lf 15101296856) (lf 3244397)) (node (lf 1384611) (lf 7047159881) (lf 13429720636300764741676) (lf 10201481240))) (node (node (node (lf 9597689991) (lf 15435874362) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 6241853525) (lf 3350935)) (node (node (lf 7674638247921714299016) (lf 16643981418) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058227) (lf 9150593986187843240136) (lf 3359055)) (node (lf 50029725442067) (lf 4094107697) (lf 1908965) (lf 3309941)) (node (lf 56628003266567) (lf 58829979607051) (lf 132507057856721) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 868419) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 48934106587207) (lf 3178789)) (node (lf 10403111059) (lf 101717107957927) (lf 51133398294557) (lf 3211609)) (node (lf 846763051944411276) (lf 1728707) (lf 127558852591782) (lf 83572547584016)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 66528306159701) (lf 15033720928))) (node (node (node (lf 95118293049483) (lf 136353804124246) (lf 95118293049483) (lf 95118293049483)) (lf 97318524526737) (lf 1777753) (lf 3522863)) (node (lf 47830433718279) (lf 3825541145) (lf 794719) (lf 3342691)) (node (lf 53328528777233) (lf 6912925767) (lf 136904835915945) (lf 85772107743256)) (node (lf 15637881001) (lf 7583965201) (lf 13872528070710125068344) (lf 11677491246)))) (node (node (node (node (lf 1597579) (lf 126456051843126) (lf 1597579) (lf 1597579)) (lf 4094009387) (lf 63228026216531) (lf 25636634718)) (node (node (lf 11745222795) (lf 16107044965) (lf 11745222795) (lf 11745222795)) (lf 100617462112403) (lf 136904298930391) (lf 3506497)) (node (lf 7896026202252887867526) (lf 1414162721943142426) (lf 1859683) (lf 3375473)) (node (lf 1482921) (lf 15638012103) (lf 132507057627309) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 16643981370) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 14564368595) (lf 3547567)) (node (lf 1204243) (lf 16443187381) (lf 51133398278219) (lf 3490127)) (node (lf 50031738707979) (lf 8657444897) (lf 57731273482311) (lf 3424633)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 132506990739664) (lf 11678277678))) (node (node (node (lf 2885902347) (lf 933955) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 12617996333166656897094) (lf 3309861)) (node (lf 14161240211) (lf 101167352135830) (lf 12839352759550854397980) (lf 3473755)) (node (lf 8117414155484147122316) (lf 1679555) (lf 62129454243913) (lf 100065222246416)) (node (lf 7046766631) (lf 1504253957957566478) (lf 13724918087123332661300) (lf 15435874339))) (node (node (node (lf 112711552868493) (lf 15435874394) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849681) (lf 53332287348809) (lf 3424567)) (node (lf 10256632912558071889926) (lf 101717107974297) (lf 1843297) (lf 3457383)) (node (lf 6509830169) (lf 98531217821732469624815622) (lf 9150634525732254580904) (lf 100065759117336)) (node (lf 32438747504683) (lf 53331750363153) (lf 136905641107641) (lf 123156980039726)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 102157552558725185994768402) (lf 8657969249)) (node (node (lf 44533509398543) (lf 16643981413) (lf 44533509398543) (lf 44533509398543)) (lf 4094074931) (lf 136903762043033) (lf 3195205)) (node (lf 48932092846089) (lf 4094124061) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 1876149) (lf 15638143177) (lf 62129722695761) (lf 13087506460))) (node (node (node (lf 9740205152083657170950) (lf 1597530) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189316623) (lf 14832836821) (lf 3490065)) (node (lf 5570224147) (lf 1499191) (lf 12765570287955625001034) (lf 3293523)) (node (lf 10537361547) (lf 1441222253529661472) (lf 1612345848116297798) (lf 3416479)) (node (lf 127005875314855) (lf 5436448781) (lf 1085497268139327664) (lf 1335354))) (node (node (node (lf 10403029131) (lf 14362034262) (lf 10403029131) (lf 10403029131)) (lf 3288719377) (lf 119311441649815) (lf 3162411)) (node (lf 99516339658901) (lf 3825655861) (lf 15101305037) (lf 3318163)) (node (lf 1261718) (lf 1876169) (lf 66528037642281) (lf 9664413712)) (node (lf 11879653543) (lf 6510223437) (lf 1117027413064843444) (lf 16107044899))) (node (node (node (lf 1171471) (lf 16643981402) (lf 1171471) (lf 1171471)) (lf 1080961229026328744) (lf 66526426882073) (lf 3211577)) (node (lf 10268893319) (lf 136901614297241) (lf 53332555735073) (lf 3309929)) (node (lf 352291) (lf 963880284776317062) (lf 58830516477995) (lf 117657945423896)) (node (lf 58827831894059) (lf 132505178579089) (lf 136905573990584) (lf 11677810734))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884532266470469812234) (lf 1008921229187940496) (lf 2007229)) (node (node (lf 3154239495) (lf 131956428636256) (lf 3154239495) (lf 3154239495)) (lf 63225878454323) (lf 66526963769369) (lf 3506491)) (node (lf 12282159251) (lf 1116994424494424216) (lf 106390194929471083827036192) (lf 3506539)) (node (lf 1466531) (lf 7047028807) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 2617434119) (lf 15033172026) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 5973385299) (lf 3227907)) (node (node (lf 114908697059465) (lf 136354877866086) (lf 114908697059465) (lf 114908697059465)) (lf 7852204085) (lf 123709622395033) (lf 3162439)) (node (lf 972878684850667656) (lf 12685058205) (lf 893029) (lf 3178869)) (node (lf 56628540153895) (lf 7181393995) (lf 13577380161132188991536) (lf 15369207836))) (node (node (node (lf 756688309946753158) (lf 1876163) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360112928808026126) (lf 16443416725) (lf 3375389)) (node (lf 10403094675) (lf 1396146674501828630) (lf 53332555817045) (lf 3473751)) (node (lf 85837127663781805736280076) (lf 811075) (lf 127558852821190) (lf 3473791)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 1666395641519685682) (lf 737315))) (node (node (node (lf 86321394720907) (lf 14362165334) (lf 86321394720907) (lf 86321394720907)) (lf 3288670225) (lf 972895731106496662) (lf 3440943)) (node (lf 30238247673875) (lf 66524279136281) (lf 1008927826794610844) (lf 3539297)) (node (lf 2214830105) (lf 1630279) (lf 132506789404873) (lf 131951059927056)) (node (lf 11879653513) (lf 5436416017) (lf 66527500640313) (lf 16644333688)))) (node (node (node (node (lf 1597575) (lf 123157516910646) (lf 1597575) (lf 1597575)) (lf 95668988559498) (lf 63227757764691) (lf 16443613405)) (node (node (lf 9731956871) (lf 15436914790) (lf 9731956871) (lf 9731956871)) (lf 63225610002451) (lf 136903762043093) (lf 3375425)) (node (lf 14429642887) (lf 1414163272303001642) (lf 15101296848) (lf 3309933)) (node (lf 1417379) (lf 5973286921) (lf 13429734148748914294828) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 868410) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 7852466261) (lf 3449251)) (node (node (lf 936845489248256140) (lf 16107061360) (lf 936845489248256140) (lf 936845489248256140)) (lf 16443154611) (lf 8265118743802991411352) (lf 3408207)) (node (lf 50029725442059) (lf 4094107681) (lf 1941733) (lf 3342709)) (node (lf 56628540137479) (lf 13691871426) (lf 132507057856689) (lf 10469916700))) (node (node (node (lf 1812062219) (lf 1597546) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 48934106587159) (lf 3195173)) (node (lf 12013723795) (lf 101717107859607) (lf 51133398229021) (lf 3359067)) (node (lf 990878240020267148) (lf 1859779) (lf 127008761233574) (lf 85771570872336)) (node (lf 1384489) (lf 5436432455) (lf 66528306159669) (lf 1876003))) (node (node (node (lf 112710479093899) (lf 15033172058) (lf 112710479093899) (lf 112710479093899)) (lf 132503030849709) (lf 53332287348821) (lf 3162419)) (node (lf 47832447000599) (lf 8120639529) (lf 6376087639) (lf 3359079)) (node (lf 6509830173) (lf 5839052807) (lf 136905372803273) (lf 10200834072)) (node (lf 15637749897) (lf 62128917192781) (lf 13872528070709319761976) (lf 13087653934)))) (node (node (node (node (lf 1335443) (lf 12214681654) (lf 1335443) (lf 1335443)) (lf 3020251149) (lf 50033618214931) (lf 8658034801)) (node (node (lf 11745222791) (lf 16108003440) (lf 11745222791) (lf 11745222791)) (lf 98968060313746) (lf 123709622509721) (lf 3522881)) (node (lf 1253401) (lf 1548349) (lf 63229100089443) (lf 3457393)) (node (lf 1876137) (lf 14564335817) (lf 15906480301) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 14832804051) (lf 3383707)) (node (lf 3422724115) (lf 12685058197) (lf 51133398278171) (lf 3539279)) (node (lf 10404224881745549475850) (lf 1441184869865881632) (lf 57731273482279) (lf 3449251)) (node (lf 100617059377319) (lf 7315497035) (lf 132506990739632) (lf 12214255651))) (node (node (node (lf 5033385995) (lf 1597554) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 12617996333166656897046) (lf 3326245)) (node (lf 14161436819) (lf 101167352037526) (lf 12839366271999003951132) (lf 3490139)) (node (lf 990895282651824268) (lf 1745091) (lf 62129454243881) (lf 9664151568)) (node (lf 3825606697) (lf 1504253957957533710) (lf 16712114389) (lf 15436374118))) (node (node (node (lf 112711552966797) (lf 868442) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 66526963769431) (lf 3473719)) (node (lf 10256777027746147745798) (lf 136901614297269) (lf 53332555800657) (lf 3506535)) (node (lf 6509830161) (lf 127008023060679) (lf 9150666052578913616040) (lf 10201022488)) (node (lf 58827026571307) (lf 62128917192721) (lf 136904835801273) (lf 11677769774)))) (node (node (node (node (lf 2617319431) (lf 548922) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 118211795902611) (lf 1056881)) (node (node (lf 44533509398541) (lf 16644874360) (lf 44533509398541) (lf 44533509398541)) (lf 3557187605) (lf 136904298930389) (lf 3227973)) (node (lf 119307280507029) (lf 33539064504349) (lf 125359560868002) (lf 3359091)) (node (lf 1026919682631073954) (lf 14564270217) (lf 62129722695729) (lf 117658213859356))) (node (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (lf 25841409253391) (lf 16443449557) (lf 3162391)) (node (lf 3422773267) (lf 31339772796967) (lf 12765570287955625000986) (lf 3342675)) (node (lf 85772310036618) (lf 1441222253261226016) (lf 1612345848116297766) (lf 3359103)) (node (lf 100617059360903) (lf 7315628109) (lf 64329148555347) (lf 1597475))) (node (node (node (lf 10403045515) (lf 123159664394326) (lf 10403045515) (lf 10403045515)) (lf 7583703087) (lf 118211661586583) (lf 3244331)) (node (lf 117110136348821) (lf 3825655849) (lf 123709890863261) (lf 3375457)) (node (lf 1261710) (lf 1745101) (lf 108807456308923179341512744) (lf 123154966773776)) (node (lf 12416524455) (lf 7583965261) (lf 2039929) (lf 16107462768))) (node (node (node (lf 1140973579) (lf 15033213024) (lf 1140973579) (lf 1140973579)) (lf 1080961228892078224) (lf 66526963769429) (lf 3277113)) (node (lf 12282175639) (lf 136901614280857) (lf 53332287299617) (lf 3342697)) (node (lf 417827) (lf 1035937878814244998) (lf 1630362445917470794) (lf 10201284632)) (node (lf 58827026554891) (lf 132506252353737) (lf 136904768684216) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 96218878664843) (lf 1080978823225868432) (lf 1941725)) (node (node (lf 9961448974183116652550) (lf 15033319520) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 63225475784723) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 14429642899) (lf 33539064487979) (lf 123709890961617) (lf 3539307)) (node (lf 1859747) (lf 5973352521) (lf 62129722712141) (lf 10201415704))) (node (node (node (lf 4764917767) (lf 827450) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 6241820755) (lf 3293443)) (node (node (lf 792713258540826760) (lf 16107044970) (lf 792713258540826760) (lf 792713258540826760)) (lf 7852236853) (lf 136904298930329) (lf 3211591)) (node (lf 972878684850651272) (lf 12684992669) (lf 958565) (lf 3228021)) (node (lf 30239724199943) (lf 6107521035) (lf 13577380161132188794928) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 15435874371) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3490077)) (node (lf 12013707411) (lf 1396146674501730326) (lf 53332555817037) (lf 3490135)) (node (lf 121506572230805) (lf 1630403) (lf 127558852821158) (lf 3506559)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 1666395090623021106) (lf 1335386))) (node (node (node (lf 95117487743115) (lf 131955757547606) (lf 95117487743115) (lf 95117487743115)) (lf 7583703081) (lf 118761685827734) (lf 3457327)) (node (lf 47830433718291) (lf 3825639449) (lf 6510338139) (lf 3162467)) (node (lf 53328528777241) (lf 5839069255) (lf 132506789404841) (lf 9664610320)) (node (lf 15637815465) (lf 7584096337) (lf 13872528070710125199448) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 12214640694) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 63228026200147) (lf 134156258083004)) (node (node (lf 96216999387271) (lf 868453) (lf 96216999387271) (lf 96216999387271)) (lf 63225878437907) (lf 119311441764505) (lf 3440961)) (node (lf 14429905047) (lf 1414163272303001626) (lf 15101264080) (lf 3342701)) (node (lf 1482915) (lf 14027399367) (lf 16175177933) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 16107044922) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 5973385237) (lf 3482023)) (node (node (lf 936845489248256136) (lf 136355548954736) (lf 936845489248256136) (lf 936845489248256136)) (lf 12685090997) (lf 9150562459341049888920) (lf 3440975)) (node (lf 50031738724379) (lf 4094042145) (lf 2007269) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 132507057660081) (lf 136349911810076))) (node (node (node (lf 2885804043) (lf 16107044931) (lf 2885804043) (lf 2885804043)) (lf 96768768688270) (lf 48934106488855) (lf 3227941)) (node (lf 14161207443) (lf 828762948696850582) (lf 53332555767837) (lf 3391835)) (node (lf 990895282651873428) (lf 11953940565911115726914) (lf 1908841) (lf 10939924496)) (node (lf 3288670247) (lf 5436432399) (lf 64329148440629) (lf 1335397))) (node (node (node (lf 95118293082253) (lf 827482) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 66526426882133) (lf 3359031)) (node (lf 47832446984211) (lf 8120639513) (lf 778331) (lf 3408231)) (node (lf 2214797329) (lf 6912794631) (lf 136905372803241) (lf 10939990040)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 136905641238745) (lf 117659421818926)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 63227757748243) (lf 8658034785)) (node (node (lf 783705509597364358) (lf 933989) (lf 783705509597364358) (lf 783705509597364358)) (lf 1482805) (lf 136903762043081) (lf 3547567)) (node (lf 48930482233367) (lf 4094124085) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 1482925) (lf 15638077641) (lf 1080994217999302828) (lf 10469457948))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 26941189349415) (lf 16443416787) (lf 3293449)) (node (lf 1812127763) (lf 16443154581) (lf 51133398212635) (lf 3162451)) (node (lf 10404368996933625331722) (lf 1441222253529727024) (lf 57731273252903) (lf 3187075)) (node (lf 127005338443943) (lf 6241787981) (lf 132506990543024) (lf 12215148598))) (node (node (node (lf 5033517067) (lf 16643981379) (lf 5033517067) (lf 5033517067)) (lf 3288719405) (lf 12617996333166656798742) (lf 3162407)) (node (lf 86321931657363) (lf 100617260679318) (lf 15101305045) (lf 3244381)) (node (lf 10335993998) (lf 1679561) (lf 66527500755017) (lf 13087408144)) (node (lf 7046832169) (lf 1504253957554880526) (lf 16712114357) (lf 868387))) (node (node (node (lf 918828891648401546) (lf 16107044954) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030800529) (lf 53332287348761) (lf 3506487)) (node (lf 10268893331) (lf 101717107875993) (lf 53332555800609) (lf 3211625)) (node (lf 1335331) (lf 127008023044231) (lf 59930565173291) (lf 10201096216)) (node (lf 58827831877675) (lf 132506252353741) (lf 136905574121688) (lf 15369355310)))) (node (node (node (node (lf 1543626759) (lf 1597498) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 117661972979906) (lf 1056865)) (node (node (lf 82209907429036952849072140) (lf 15435907174) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852171315) (lf 123709622493337) (lf 3260741)) (node (lf 828746454143238280) (lf 4094074909) (lf 1876069) (lf 3391859)) (node (lf 1368103) (lf 15638012041) (lf 62129722499121) (lf 10469720092))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417126) (lf 14564368533) (lf 3293463)) (node (lf 5570256915) (lf 31339772698647) (lf 12765570287955624935450) (lf 3359063)) (node (lf 1286173) (lf 581699) (lf 1612345848116068390) (lf 3383707)) (node (lf 127005875364007) (lf 14027432139) (lf 64329148424243) (lf 1597603))) (node (node (node (lf 11476787339) (lf 14362124374) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 118761685926086) (lf 3309867)) (node (lf 954862087250813074) (lf 3825655833) (lf 15101304989) (lf 3440993)) (node (lf 1228942) (lf 1876173) (lf 108807751456828358694338600) (lf 15369109520)) (node (lf 11342766217) (lf 5436448785) (lf 66528306077785) (lf 933923))) (node (node (node (lf 1140973575) (lf 15369764960) (lf 1140973575) (lf 1140973575)) (lf 1466419) (lf 53332287332377) (lf 3326265)) (node (lf 14429659287) (lf 136901614182553) (lf 106390194929471084095537232) (lf 3391851)) (node (lf 811043) (lf 1646665) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 58827831861259) (lf 123709085524113) (lf 1121530463204868280) (lf 11677876270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ce3ae825f0fe5 0x1d4245ac5250b15 0xf4245bc26904ba 0x14ea45cc3e709d6) (w 0x14f245dc33f068a 0xd8a45ec17902fe 0x22dc2d448bf872a 0x1bb639f86ec9183)) (q (w 0x2222461c7350cc9 0x1e12462c8810aa2 0x1cfc34648c7890a 0x221424287889193) (w 0x18cc34a48cb915e 0x229446388808d2b 0x233639a8732918f 0xcf42f4868f8d1e))) (q (q (w 0x2346134833c919f 0x1982469c49906c5 0x1cd436f48d58e7e 0x1b7e2f585050e66) (w 0x184a399c5510bcd 0x1cc231ac6350e7a 0x1cfc36e48d78e7e 0x236e39f873c91b3)) (q (w 0x141446ec6130dba 0x1a0639f868091bf 0x238645083f50ec1 0x1504379c62f0de5) (w 0x236e46d873091c7 0x232433048e58c26 0x235e46b866e8cc3 0x15d2473c2d905a5)))) (q (q (q (w 0x1cfc38948e983c2 0x16a4476c73d11d7 0x1cbc38548ef8c26 0x23ce2c5864f11e3) (w 0xd3c2c588f10d39 0x18ee371863a8b17 0xcf2478c1a9047d 0x13243d548f584ba)) (q (w 0x1d1c30948f790ee 0x184c319874891f3 0x23f618d87aa91f7 0x902460c5511181) (w 0x17942d448ff83f6 0x1c4c19e85050bcb 0x19b2480c68d0dba 0x624148864b0e6e))) (q (q (w 0x19b608781608523 0x15ca481c2e10585 0x16d2482c3930a86 0x122483c5b90786) (w 0xe542334909805a 0xe3c1be490b871e 0x243e340868c921b 0x1a72488c5630b69)) (q (w 0x244e1a786d70e5e 0x17f248ac1bf0a8d 0x129428749178936 0x246e07f815e9233) (w 0x1fbc48ec0ff02b5 0x3f407f8808923f 0x1f0c00c492182b6 0x24960498923906e))))) (q (q (q (q (w 0x201c3db80930031 0x126409049278fce 0x1b8c370492981fe 0x140c496c6931257) (w 0x24c638b86b0925f 0x143a499c4a70bfd 0x1b8c359493587fa 0x19ca334c6690d67)) (q (w 0x1cfc366462d8c5a 0x18c434246cd8dba 0x24e639d8682926f 0x209249bc9370da9) (w 0x187c436493b8c3e 0x20ec3e38018927b 0x24be497833a8f8f 0x1f2e3e5883f0031))) (q (q (w 0x1eee40f87bb0031 0x1a8a49fc1390276 0x250632a834f0c56 0x19e23a1c7430c25) (w 0x135c1b148fb91f6 0x234a4a2c4db1287 0x13c442d48d3891e 0x18bc333494789de)) (q (w 0x252e34882431293 0xd8c3e8c7d10031 0x19be39f866e929b 0x1b0a318c6310ced) (w 0x1cfc35f46c38e6a 0x1edc00c46bf8e62 0x1c5c3a247b7900e 0x90c333c6130cce)))) (q (q (q (w 0x19ae319866a929f 0x93a4a8c6c30d5d 0xb844354953840e 0x6fc16b49559012) (w 0x202423a881a92af 0xb844444959901a 0x1ce4326495b901a 0x67233dc1890cf6)) (q (w 0xd3a3e1c8610f86 0x18ac32a495d8d32 0xa8c351862b8312 0x24c0ae4655869e) (w 0x258607b815a92bf 0xb5a4b1c92d0675 0x5824b2c181030a 0xd2c23449678126))) (q (q (w 0x23cc0c44969868e 0x252e4a5833a91e7 0x25ae36e873f0d55 0x1b3a4b6c3fd1289) (w 0x25c6360896f8e76 0x25141b183f70a11 0x17ec2fe85d50ada 0x25d630c886a92e7)) (q (w 0x201c408896d102d 0x187c30c888892db 0x19ce461867292ef 0x1aba461c5651289) (w 0x6fc12949798e6a 0x25f6209887292f7 0x232439e497f9146 0x1e9a464c6130676)))))) (q (q (q (q (q (w 0x20c24c0c82b0636 0x15324c1c7ad0636 0x14fa4c2c347069a 0x19ec17849878aa2) (w 0x1fb400c467b9136 0x259400c49898f66 0x51c070496592d2 0x220a4c5c0c50886)) (q (w 0x24342dc498d8a2a 0x138c1938152921b 0x264620e8462931f 0x15ca0e4c1810391) (w 0x264e2db85b5072e 0x17e23a3c6e30e8d 0x16e24cac52b0a5e 0x1c524cbc3950736))) (q (q (w 0x11d440049998c5e 0x7ec188499b8fde 0x267e12d833c933b 0x21b24d0c7350e41) (w 0x1cfc38e49a389de 0x6440cb83028e3b 0x26960f182788e7f 0x11820e3c1dd038d)) (q (w 0x21ca4d3c3470696 0x19c24d4c80b0352 0x4e40ad49ab8e76 0x26be39885ec935b) (w 0x26c608681070031 0x26ce19c890f061d 0x192c4dac7370c41 0x7f44dbc189000a)))) (q (q (q (w 0x172c2f541fd83ea 0x26ee24285ea9373 0x91238fc73b0e3d 0xe7402349bd83f6) (w 0x270617088aa937f 0x188631186210009 0x188e16388d70bd9 0x235e16f82e10f19)) (q (w 0x2002487c90f0621 0x1f9a4e1c83303f6 0x13ac4d149c585c2 0x271e0d482449347) (w 0x26ea319c6330d0d 0x38c0b0468785ca 0x27260d485409377 0x16d42db83970809))) (q (q (w 0x2736170833c9397 0x1a42355c8eb0d55 0xc6c4d9462f8c5e 0x18bc38a48eb8c22) (w 0x1c5614588ea8c5f 0x171a475c2e110b1 0x33c0ad49b38516 0x274621e85da939f)) (q (w 0x93a4e9c7170e05 0x93a4eac2230452 0xa2c18749d783b6 0x276e0fd858093b3) (w 0x19c437fc73b0dfd 0x277e2d7859693bb 0x15f439087350e01 0x18cc18647218b82))))) (q (q (q (q (w 0x278e2b285b293c3 0x16e24f2c1a90585 0x1cdc35b49e784aa 0x234630888d08d6f) (w 0x27a63fe825b0ec9 0x27a24f5c23504ba 0x153c2fb49e9916e 0x1cd639a86f093db)) (q (w 0xd8a4f7c06102b9 0x242c23189f18876 0x79c2b949f38782 0xd8a4fac5b30b6e) (w 0x12441b149f7887a 0x19cc11f49f98916 0x27ee25183628ce7 0xb5a367c9ab0d9d))) (q (q (w 0x64418249ab84fe 0x27fe23d85ea93fb 0x17da500c1e30601 0x153c2fe4a038b92) (w 0x15c2503c2d9140b 0x28262fb85fb03d6 0x722505c9d30b01 0x283616b82d303ba)) (q (w 0x4140ad8a0f81a2 0x1de43b780189423 0x284e27787c68edf 0x1a6250ac4ef10e1) (w 0x1a661a78005136a 0x142a4dac4ef10f5 0x6250bc463086a 0xff41b1418b8316)))) (q (q (q (w 0x286e044815c9433 0x1df250ec4ef1015 0xf042854a1f89de 0xd742578a218a1e) (w 0x25040c44a2386ae 0x14341ca850a9283 0x289e27887ee944b 0x28a642d812f0f39)) (q (w 0x1402515c39106f5 0xfd4282496392c6 0x1c663718718945b 0x28be2fb81eb0bf5) (w 0x1432518c29305a5 0x236c2f54a3387f2 0x237428048db8c26 0x28de4b78740946b))) (q (q (w 0xb1251cc6130976 0x104c14584bd0d9e 0xe8c1d386988d9f 0xe5c1c7854a9477) (w 0x160c18585c6947b 0x29062b185b8947f 0x105620a840b0d31 0x290e252849f06c5)) (q (w 0x954522c54f0b71 0x291e177833d0bda 0x28624fdc49d13f5 0x1c5c3694a1987ee) (w 0x160c25d87038e06 0x164c1b14a49874a 0x122525c9970b6a 0x293605880ad0056))))))) (q (q (q (q (q (q (w 0x14024ebc9d704a5 0x1c8a366c4bd0d9a 0x293e36a85c10dc6 0x1b82528c1e9008d) (w 0xf9c2d346e18e32 0x294e1f385028e33 0x55a47dc8fb0589 0x18c43634a558112)) (q (w 0x184a52bc2c50c63 0x1ac438b87458e8a 0x1c5e1f385a28d63 0x29660dd85670a8d) (w 0x1b1a52dc3e10a09 0x184a3a3c6130e8e 0x1a8c1a747418e82 0x297609187708d47))) (q (q (w 0x17da52fc1030ee1 0x236427f4a618b56 0x1b8c363473d8e7a 0x23661ec83d08d8f) (w 0x184c18986330e91 0x29961be845e94c7 0x118a33cc6970cf1 0x28d2533c45f006e)) (q (w 0x299c5324a6982e6 0x29ae17c85fc94cb 0x1cca536c4930a11 0xd40e448e591ca) (w 0x1e4a537c2d105a6 0xdac2294a71829e 0xf1c1e1850894e7 0x29de530850894eb)))) (q (q (q (w 0x14ea476c8ed0c25 0x33c1694a798aa2 0x151c0ee85fc94f7 0x6ec2a34a7d8ad6) (w 0xd3a540c56b14ff 0xe41bd469d8d3a 0x1532541c5450a8e 0x1d02474c54511d2)) (q (w 0xc44341c6830e76 0x2a162b185f68e77 0x15c2543c1750ea1 0xf642864a8983c2) (w 0x2a361ec85109517 0x117c23481030961 0x1a86350834e951f 0x15822c5c21d0b15))) (q (q (w 0x74e29d854103a6 0x6239ec73d0c25 0x26c40af8139011a 0x247c3c987510276) (w 0x1fb43d9816d02ea 0x1b8c36a47518892 0x1a0e341830e8dab 0x1ece4e282ef14bd)) (q (w 0x140a378c9790de1 0x28dc25e497991ba 0x10ec28749b18c26 0xdac1e849c58a1a) (w 0x297e1b588b8946f 0x56a548c5630b65 0xd941ea4a938252 0x2a5e16f833c952b))))) (q (q (q (q (w 0xa520efc1df1211 0x6040e24295830a 0x176e29785da838b 0xde228ec1870a39) (w 0xd1c1bd4379868e 0x10861a5842086f7 0x82a104c1830411 0xd2c20f420b8306)) (q (w 0x72e0c081ca883f 0xdf2482c52b1209 0x60c106437d868e 0x165e2968596841b) (w 0x15c21a4c3490759 0x14ac2ba43ad8a56 0x15ce29585728ae3 0x27420e3c181038d))) (q (q (w 0xd1c51545758a5e 0x80e0bd82029213 0x1572399c6150e65 0x149c2e8455d8a46) (w 0xdce19f83728ba3 0x157a102c17b0409 0x148c2b0455f8a46 0x174e29385d28ac3)) (q (w 0x16320d7c179035d 0xd0c20d458d8a4a 0x8060bd82008837 0x6c20d9c1790365) (w 0x5fc28c41b182f2 0x145e0bf85168a33 0x263a28dc17f0a35 0x185c343498f80ea)))) (q (q (q (w 0x274629689de8d0f 0xa424efc61b1459 0x1f8c33d429182fa 0x27ce4b489f28cf7) (w 0x28ea0fec17b03f9 0x187c4b14a2b8682 0x10561a1841492c7 0x25ca366c4e70d99)) (q (w 0xd1c4864973932a 0x240630c8900921b 0x12313c6270009 0x189400246298c52) (w 0x18963258188800b 0x622325c64d0311 0x19440c4464d8c9e 0x62632981888c9f))) (q (q (w 0xd3a328c69b069d 0x1d24309434f8d3e 0x191e37186468c27 0x1b9a324c6970c91) (w 0x1cdc35246538e6e 0x18f639b863c8d2f 0x195a320c7370c81 0x1cdc32d46578e6e)) (q (w 0x192e39c864a8cb7 0x1be2328c7390ca1 0x1cbc393469b8e5e 0x1639780048d3f) (w 0x1a72326c72f0c99 0x1c44327469d8e5e 0xd3e388834e8c9f 0x18fa31bc6db0c6d)))))) (q (q (q (q (q (w 0x1b6c35d463f8db6 0x189e36d86268d4b 0x18e2350c6db0d41 0x1a2c33f46398d16) (w 0x18a634586288cff 0x620c0c1810031 0x61c00c418f831e 0x5de0bb8018830f)) (q (w 0x620c1c1830031 0x63400c4185830a 0x1a2e3e78018831b 0x6235dc7d50031) (w 0x1f7400c46db8fc2 0x1b9e3c880188dc7 0x6237cc7e50031 0x1d3c00c47118fb2))) (q (q (w 0x2e005819c8033 0x672008c0110339 0x1efc0ce4015802a 0x14661a28518833b) (w 0x146a28bc3450a2d 0x148428c451b868a 0x145e29085168a33 0x1f4228dc5210a35)) (q (w 0x14a428e4727908a 0x1cbe0f089048a3b 0x5da0c3c34d030d 0x210c34541778f7a) (w 0x676422819c8d17 0x1aea39bc3c313a1 0x215436d46bb9092 0x1b8e42886e28db7)))) (q (q (q (w 0x1be2373c79b0dcd 0x213438846f990b2 0x663ab80188e23 0x1b3a39cc6151181) (w 0xfe439c46cf89da 0xe9451b473987b2 0x1d3e4b786ac8e93 0xce23c8c3a50981)) (q (w 0xe9451c47bf8636 0x1f461e385b68f9f 0x155e2ab85591281 0x1f5600480cf1419) (w 0x11523ecc6350d19 0xf5a35fc5eb0d7e 0x163c4fa47dd92a2 0x1f964b884c08fc3))) (q (q (w 0x1ec460c12902b9 0xdb41b38698920b 0x57402c814c93a3 0xad406f4a0d8276) (w 0x56c0a681510186 0x28b631486ea856b 0x28ca358c6b107a5 0x75c3154a3789ba)) (q (w 0x28ee3ec833c9473 0xa4254cc12902a1 0x1a3c2f64a9b83aa 0x2c4c4468f867a) (w 0x152a54ec011002a 0x26ea54fc54f033e 0xfac2d34aa18252 0x2a9608784669547))))) (q (q (q (q (w 0x57a553c0090279 0x9fc4734aa980f6 0x2aae37f857c91cf 0x2ab62e089a10d5d) (w 0xf42557c4191455 0x1a5419c4ab186ca 0x1afe07686be9567 0x12ec55ac6d50de9)) (q (w 0x2ade1d2836b0a76 0x250e3f687f71285 0x10242598ab108bd 0x1ecc1778a5c9573) (w 0x3b422a4a5d85b2 0x2af601881809577 0x28aa35fc2e50d7d 0x2b061b68abf86ce))) (q (q (w 0x1bea561c5c90b81 0x1bdc2ae46fb8d42 0x28b428b4ac58c96 0x15f44e986c4945b) (w 0xe941b5851508a6 0x2340af4ac78826 0x289e2458a269593 0x57a565c9430a15)) (q (w 0x1154566c07b01c6 0x1b4449886c307a6 0x56c09484c10da6 0xd9c07180e71456) (w 0x1fd4229845506da 0x1d1c3f784130f62 0x127c3b8846b0846 0x122c4a1850d07b2)))) (q (q (q (w 0x1fb43fb83631596 0x38c0ad4acb8ffe 0x236a568c129159f 0x2b2c3f84ad385de) (w 0xd8c513850a9597 0x2b2c4a187ed0fee 0x289e094814e9287 0x142a565c40908c5)) (q (w 0x18bc2d44ad5893a 0xdac29d462f867a 0x1f5606a87d495af 0x12ea368c9a10da1) (w 0x4740a64a4f949e 0x31406f411d82b6 0x11a256cc15502a2 0x153c2d94adb8066))) (q (q (w 0x23a439c87f895bb 0x1acc38983d106ca 0xe943fe88f90c6a 0x1fec28e83d907ee) (w 0x20043fb87ed0a1a 0x2b7e3f8894309b6 0xcea570c40908bd 0x16cc12a83fb150e)) (q (w 0x85c2c64a878b6a 0x2a72571c5830afa 0x5b44b14a9d8fee 0x2b9e05b862895cb) (w 0xe942c084c100a6 0xd9c1b684c70d46 0x1bfc22984550976 0x1d0c3a086c312de)))))))) (q (q (q (q (q (q (q (w 0xd8c3fd8423074a 0x1fdc3f685850b1e 0x2ba63d887eb0fea 0x22e4575c02306e5) (w 0x1cf2576c3e707a6 0x7642ae473d87ce 0x14542de88db0bce 0x1c2c5718743119a)) (q (w 0x103c328869d0dee 0x1d0437f83a50f9e 0x118c07f87708abb 0x15f2571c50102e6) (w 0x16143fd83a50a2a 0x8c31486a895df 0x2bb420c80530d53 0x160425f88b907a6))) (q (q (w 0x1bfc4b783a50f9e 0xf9c47c86b30e82 0x106402686a895e3 0x12fc45c83d315da) (w 0x118a354c3e70976 0x2bd62048af381fe 0x1a8437485170b82 0x154457886a90746)) (q (w 0x1fac3fa85a30bbe 0x11f423a84810f62 0x1d0c4d084850ee2 0x23e4359874112de) (w 0x2bc61f386350e26 0x2bde27084e306c5 0x2be6094807b02b1 0x168a57acaf50f9d)))) (q (q (q (w 0x15f457688b90a66 0x18d437f86b30e26 0x1c3a299c74111f2 0x104c5744afb8c56) (w 0x2bf651f84c095d3 0x2bf420784190d31 0x168c2c1858703fe 0x1fe42a8851506d2)) (q (w 0xf4c1b2802311d2 0x1fdc3fe83e71172 0x20043d887eb0fea 0x1644c44aff874a) (w 0x364533815d02a2 0x4bc22387ef0f26 0x12fc20484130252 0x1d044b783a50f9e))) (q (q (w 0xf443538aea81b3 0x120427a865107a6 0x151c0ed85b89313 0x2a741e8856707b2) (w 0x111c22f80dd06ca 0x10e451384c081bb 0x266c5744a278812 0x1e4c51380dd0fde)) (q (w 0xd8c3fc80d90992 0x181c2c7859115de 0xe943fb86010c12 0x1acc3a2899915fe) (w 0x1d044b786ff11f2 0x14743f487431342 0x3663ff87fb0fda 0x247c57184850ee1))))) (q (q (q (q (w 0x102420981290fde 0x25bc1d287cf097e 0x37647c892b0e82 0x262455c851515f9) (w 0x131426383a509ea 0x1ecc2f64a678892 0xf441ec85b30a9e 0x1ece231845f06ca)) (q (w 0x2ae619c81730ee1 0x289c18a8a5d123e 0x130409484490872 0x273c210491f8812) (w 0x10242608129123e 0x1fac3fa8a670f66 0x26843098695074a 0x1bfc4b78743119a))) (q (q (w 0x130c47c86b30e82 0x1ffc06e84c90f26 0x2b4422a40dd8fe2 0x266c20987b38982) (w 0x36406e491f8fde 0x1acc3a2899915fe 0x14744d086ff11f2 0x1d044b7891f0fda)) (q (w 0xe9440087430d86 0x1fc43ff87e90ff6 0x4a40978a7081b3 0x13042de8ad281bb) (w 0x234c21f877101ba 0x181c2c7857d06c6 0x1fdc3f685850c12 0x1bfc4b787e90ff6)))) (q (q (q (w 0x37623587ff0e82 0x13fc1f083db0ab9 0x273e0b983388abb 0x183c3b8831505de) (w 0x16ca247c43d091e 0x179c0aa854f078a 0x183c2e48575056e 0xf644fa4a2788d6)) (q (w 0x1d4454385050ace 0xc541938325153a 0x123c1b184b1144e 0x157426184c90f26) (w 0x247c06c846b01ba 0x24ac4cc8aff0b32 0x23344b786ff0d66 0x1d1434a86c31342))) (q (q (w 0x184c3a1874111f2 0x1fec28e87e9074a 0x1fd43fb87ed0ffe 0x1fc440087f30fd6) (w 0x2bc206ec4f301b3 0x2b842e0448f88d6 0x177c3fc851706ea 0x22d410e85a90aa2)) (q (w 0x1a74350870b0dd2 0x11ac1bf87eb0fea 0x289e1b28ae0923f 0xe8c52ec8b90976) (w 0x11f423583e7123e 0x1acc57a88011336 0x3743a189a10daa 0x12143b8846b11f2)))))) (q (q (q (q (q (w 0x266439e899b091e 0x2bf2247c8010e8a 0x13c10086290832 0x16241b785150b06) (w 0x14cc45c83d31312 0x1ec423a87fb074a 0x1d0c4d086d50d66 0x1a9c35187410dfe)) (q (w 0x131c34e865d0ca2 0x3741bf87eb0fea 0x131440083e711f2 0x73c0c4491f891e) (w 0x14f42d485cd1313 0x16242a885150e66 0x1cd41f3853315da 0x1d144cc8743119a))) (q (q (w 0x13040268ae68a67 0x8c299841308aa 0x1fec1d288b907a6 0x1a8435186a7123e) (w 0x123c26384c50ca2 0x1b1c36a80dd06fe 0x1fd41f388f90d66 0x37640087b10fd6)) (q (w 0x119c22f80cf0841 0x14ce2b28544891f 0x2bd43fd46a786ea 0x11ac4cd84850ee2) (w 0x15743fd491f9002 0x1fd447c892b123e 0x157606e88010fd6 0x1bfc3fd8a670fd1)))) (q (q (q (w 0x1d0435986d51342 0x1fac3fa88f90e86 0x266c235855d1002 0x1fe435380d88abb) (w 0x13cc3f68aef0a3a 0x16cc1c9848e8d4f 0xf6406c83590932 0x126627987510a0a)) (q (w 0x5cc28283d9148d 0x24ac35384990ee2 0x151224cc80111f2 0x1fe406c85650a3a) (w 0x104c229836b06ca 0x233437f84990fde 0x1d0c3a086c70d2a 0x13cc3f688f90c26))) (q (q (w 0x3662ae80dd0ffa 0x3761c9838f0b65 0x12662db83970b69 0x15761e98aeb07a1) (w 0xdb422b801f07ad 0x36606c87fe8d4f 0x179c2f682a50ba1 0x247e08184668ea3)) (q (w 0x266e1db83b307a1 0xf44028801f0c51 0xd942a24a6787aa 0x2a1e1f086a094e3) (w 0x134e34e86d709a5 0x170c2e080c10835 0x1b5e37485168183 0x168c2d483bd0b15))))) (q (q (q (q (w 0xd94233458b8aa2 0xef41d9857c95a7 0x1a6e34d870a8767 0x1402571c62b0df9) (w 0x1fc2496c339125a 0xe4c2a340d981b2 0x2b7429d4ae78a9a 0x2b9618d8ae495bb)) (q (w 0xb4a574c68d0679 0x28642864aeb81a2 0x2bbe1b5845695db 0x2bc6576848b0a15) (w 0x2bd61ac838f091d 0x2bfe1ac8375091d 0x2b2a580caf50a1d 0x10242e24acb81c6))) (q (q (w 0x2b7e5128ade9607 0x1164237836d1455 0x4ac0ad80e308aa 0x25bc25e84bb0252) (w 0x104c3a187410d86 0xdfc40087b10fea 0x1fbc2488b0088df 0x137c3c987f108de)) (q (w 0x1fb456f84c3128a 0x1ffc06c87f30fee 0x49c06180e081b3 0xb6419c446f824a) (w 0x193432e820295bf 0x19361f389788407 0x572580c6fb0abd 0xe40e24b0580f6)))) (q (q (q (w 0xa52583c5470a8a 0x2c2616b82d50552 0x2c360858b0b8386 0x2c3e1ba849708cd) (w 0x2c4616c846b0bf5 0x2a52589c2d90679 0x2a560b0846700f6 0xd8a58ac56d06c5)) (q (w 0x2a0a58bc497091a 0x2c4a58cc5450722 0x12841b14b138d2a 0xf0445f44a18952) (w 0x75c58048bf8876 0x77416681c49603 0x2c6e2338549006a 0x2c762eb82f50bf1))) (q (q (w 0x80258fc4270d45 0x1702590c6250cb6 0x1512591c7431342 0x29f454e4b258a9e) (w 0xd641ae8942964f 0x13409886289287 0x104c1b384c10d46 0xc9c54e4b298046)) (q (w 0x17542474b2b864a 0x2ca43f78b2b0c1e 0x131426487930fd2 0x1ec43f587f50986) (w 0x1aa2594c3650ffe 0x1f3c39e84130706 0xf4c2c285871652 0x1ff41f388b90b46))))))) (q (q (q (q (q (q (w 0x1fac29885630ad6 0x1fcc1d280d90f62 0x1acc31a87130a9e 0x1fc43fd88f90daa) (w 0x106431446a98ffe 0x1a8c3f48afd03fe 0x1fac3fa84c7098a 0x1f3a3d8c5830f62)) (q (w 0xda43f787b115c2 0x14ec1b2836b06de 0x1bfc35487f90a2a 0x1d0436a87351342) (w 0xe943ff88f90e86 0x153c3f987f10ff6 0x2b862c88b268d53 0x169c2d183851601))) (q (q (w 0x2b843fe83e71172 0x17743f587f50b0a 0xf6455847eb8a62 0x1522558c5b30a8a) (w 0xf4c1b28b2903ba 0x2ac43fe83e71172 0x17dc2fe85d70fd6 0x2ae22a4c4c5098e)) (q (w 0xc1c14587e705f6 0x17f42e482d90b86 0x14542c187e90bee 0x268437f85490ff2) (w 0x1a3438986b30daa 0x18d447c87430e82 0xe943f6851d0ffe 0x3643f987f10ff6)))) (q (q (q (w 0x2ac43fe45498d52 0xebc3f58a5d1563 0x103c3f78aff06c6 0x1c4c35986d50826) (w 0x1fdc31a88f90f9e 0xe943f6851d0ffe 0x15243f987f10ff6 0x1aa42fb85d70baa)) (q (w 0xc2c3f447eb81b2 0x160c2fb85c90b86 0x1b544d086ff097e 0x145447c87430e82) (w 0x1aa42a487eb0ff2 0x1fec1d287ff01b2 0x123c3f745498fe2 0x142a354c36506d6))) (q (q (w 0x1fb43fb87e9928a 0x1fae06c85690a92 0x130c5468a7107a1 0x23e435984130f9e) (w 0xe942a487eb0ffe 0x1fb428e87fb0fe2 0xd9446c8a6c94bb 0x1fbc57f8b1b128a)) (q (w 0x1fdc47c86b314ba 0x1fec1d287ed0a3a 0x15243f585fd0fe2 0x1a6c2c647eb81b2) (w 0xee42cd821703a6 0x14ec2be85830712 0x1acc39a86ff07a2 0x1aa447c87430e82))))) (q (q (q (q (w 0x250c3f587f90a2a 0x1fd43fd83a50a92 0x1ffc3f880d90bba 0x15262078aae83a7) (w 0x16143c98b2b0c1d 0x1cf42d184c30992 0x18d43fe871307ce 0x153c2f785630ad6)) (q (w 0x3640e9846b0fe2 0x22e42ca8ab08b37 0x15145408365153a 0x1fdc3f68b17163a) (w 0x1acc2cd81d301b2 0x2c640e9469b91f2 0x1aa63f6851d0b36 0x1ff439ec3d90b71))) (q (q (w 0xd940ed88b907a2 0x1a6c2a28547160e 0x147447c86b30d52 0x1fea2cdc59b0fda) (w 0x166e3f8859b074a 0x1fca34dc07b1541 0x5cc280459b8b36 0x1e4e2098a728d53)) (q (w 0x18d436e86a90fe5 0x1e4c3f7849b0ee2 0x166c3fc88f90d8e 0x74c3ff87f108d6) (w 0xda43d846a981b2 0x1fae28a83a506de 0x15041f080210f61 0x1aa43f583d107ae)))) (q (q (q (w 0x1bfc3fd83a50a2a 0x1acc36a87351342 0x1fe447c87430e82 0x1ffc3f887f30b36) (w 0x1aa63a387928b37 0x23e436386d50f65 0x1fbc20987fb074a 0x74c235859b0926)) (q (w 0x36606c87ff0fe2 0x16ea0e9ca7d160d 0x1754504459b84ea 0x10dc1b147b186b2) (w 0x171c14f85d28f67 0x1bc0a547eb8b82 0x1fd623b8aba8fe3 0x1fe62fe82fb03a5))) (q (q (w 0x17fa3fdc04d136d 0xd6427248b98b92 0x98c133862a89cb 0x15640d2853c91b3) (w 0xa4614c82909287 0x152a52ec0310389 0xd742554a6d8a9e 0x1a8439544ab86ae)) (q (w 0x168c370850494e3 0x2a3623a850494e7 0x108254ec3890a75 0xe6c4744aa18866) (w 0xbfc2fe4aaf8a8a 0x168419e42ff8ad6 0x233434685050bda 0x23e43a186351256)))))) (q (q (q (q (q (w 0x277c37085a89563 0x104c22a46e187ea 0x2aee09c81589573 0x56a570c41308a5) (w 0x25c422c4afd820a 0x24dc18849718976 0x2c0613f82d0926f 0xd8a58dc5d70bf5)) (q (w 0x187c3f944418882 0x3b409786ce8fe7 0x143425189448d9f 0x18743fe4b278a1e) (w 0x18342fb47fd81b2 0xe6c4a2850c9653 0x1432595c7f70fda 0x2cac596c5b30c0e))) (q (q (w 0x1ff406c87f30a1e 0x27ec30c88009657 0x1fdc3f683f701b2 0x2cc63598704965f) (w 0x286426b8b2f0a15 0x1fdc3f687fd1656 0x16ca06cc0d90fe6 0x15123f6c363078e)) (q (w 0x189c39547f38ac6 0x1ff62f785b28fef 0xb4416a81050529 0x2cbe07e815e9657) (w 0x2664599c3e70b51 0xe6c0f38570966b 0x2ce609784bc966f 0x33e01a80cf0301)))) (q (q (q (w 0x196e312865b0409 0x86c1dd842f0ca9 0x86e0a2814303aa 0x206a1ddc1390f6d) (w 0x8d404b442f85de 0x2cee07f87728cab 0x2cea59ec0610305 0x13cc40d8959090a)) (q (w 0x2cfe1d284be9677 0xeea5a0c3e90a05 0x121451a43bb8276 0x1214177892c9687) (w 0x95c12c8624925b 0x137426c8362968b 0x2d261dc858c968f 0xce2572c4c915c9))) (q (q (w 0x6225a5c31705ce 0x1eda5a6c25704b2 0x2d3e40880150022 0x18aa5a8c3e90ea5) (w 0x2c5a74b5385da 0x23e0478250969f 0x93a5aac2730809 0x9b41274b5784e6)) (q (w 0x2d6e105824c96b3 0x151a5aec27304a1 0xe942c14b5f836e 0xdac3ee879296c3) (w 0x104c3f287928fbb 0x1d4653887508fcb 0x1a3a538c811169d 0x552347c25d0aa2))))) (q (q (q (q (w 0x29325a7c151018a 0x2c605881ed073e 0x9320f6c1e10395 0x8a42db4b63836e) (w 0x1f9c0488b5096cb 0x256c24d877e96cf 0x1bcc56e4b6985be 0x1c0439a853c95bb)) (q (w 0x117c067846696d7 0x6441368992819f 0x2dbe335824096db 0xcea5b5c19f16d5) (w 0x2a84233490f921e 0x2dce066818496e3 0x118c5bac39106f9 0x9541254b7788d2))) (q (q (w 0x2dee10989b696f3 0x94a5bec1bf05a9 0x1f1a5bfc1830302 0x7125c0c10d020e) (w 0x7162a2854d03c2 0x8fa5c1c1730ef9 0x4340af4b8583f6 0xc6c0b4833a970f)) (q (w 0x2da65b4880c9713 0x56a468c16f11a1 0x41c3b74b8b820e 0xa541694b8d8ef6) (w 0x2c240e4819303ba 0x6ac0d189b6971f 0x2e46340830e936f 0x17125c9c25f0ea9)))) (q (q (q (w 0x1c7c2e24b958516 0x2e66335823e972f 0x2a5a5cdc28b0585 0x198411f4a9784ba) (w 0xe6c1c984668cc3 0x1a3433782c2973b 0x2e860408242973f 0x11a4231803316e9)) (q (w 0x2e8e0188b0896eb 0x11ac5694ba5971e 0xc4019854c95a7 0x42c0828922974f) (w 0x1c00781129753 0x2eae5d481608227 0x8fc186819f1601 0x2eb633586331603))) (q (q (w 0xb54168810b16e5 0x2ec62b18546975f 0x29125d9c19f047d 0x3ec3e34a4587b2) (w 0x67c4d54bb581ee 0x2ee61198010976f 0x16ca5ddc5150b85 0xdac1ea4bbd8ada)) (q (w 0x2f061f585a8977f 0x29ca5e1c6670489 0x253a539c61b07ce 0xfac3ae494f8352) (w 0x27964f280d8978b 0x184a38bc61b0e2d 0x189c32f49e193c2 0x2c36d4bc78402))))))))) (q (q (q (q (q (q (q (q (w 0x9325e4c8990022 0x674008800b0306 0x2f2e008800b0302 0x20a4008800b0f75) (w 0x2f2e0ce8bca979b 0x2f3e07d809502bd 0x2af25e8c5b7102d 0x2af6127824d00ba)) (q (w 0x2f2a5e6c0151799 0x3f40ad4bcb802a 0x2f56573837a97a7 0x2f5e16b80d115f9) (w 0x2f660f181dd0499 0x57a5edc59116d9 0x6fc04b4bdd821e 0xd742024bdf96ea))) (q (q (w 0x1ebc242876a97c3 0x21ec242877c97c7 0x2f9e5ce857297cb 0x1e5a5f4ca190b71) (w 0x72a5f5c8250992 0x93c126809503ba 0x2fbe1d283d097db 0xf4a5f8c9ef04a5)) (q (w 0x4e45c54bf3874a 0x14341e281549717 0x24c00c4bf589ba 0x25925fbc0950122) (w 0x2344b24bf9821e 0x204a5fdc10f0112 0xe8c20a4bfd8a2a 0x11ac28543a7874e)))) (q (q (q (w 0x2e7c19b4bff8986 0x3006253850a973f 0x300e1fc83ff06c5 0x3016017803504a1) (w 0x17e42fd839b1511 0xe3400e803a980f 0x7431b8188803b 0x7604f80a1042a)) (q (w 0x82a01dc35917c1 0x6445ec825100be 0x169204fc1e303ba 0x18de12e838d8aa2) (w 0xf425ecc0410241 0x1ac25f0c45312a2 0x1422358c4ef074a 0xf6446f4c099432))) (q (q (w 0x183c15785f89817 0x10041b14c0d8bae 0x123c004837c981f 0xe6c2b84c118842) (w 0x30562fa81eb1827 0x151a60bc1fb0afd 0x19a41214c198ad6 0x1afe23d86be9837)) (q (w 0x307657b83270c1d 0x5cc30f82df1475 0x14544718744983f 0x25c6209897091c7) (w 0x3086419847b0ee9 0x308e3b7847b0df1 0x1dfa612c181175d 0x2222613c47508f6))))) (q (q (q (q (w 0x309e613878d08ee 0x30a642e84850ef5 0x11025ebc10517ad 0x143c510850b072e) (w 0x30ae1b5853e8883 0x30b61ac835d080d 0x30a66138c2910d5 0x248a617c2ad05a1)) (q (w 0x34c2314c3192ca 0x117c1c98a649867 0x220c23b8786986b 0x1e2c23b8886986f) (w 0x30ee02f824c9873 0xd7426b85970c1d 0x30fe1be8466987b 0x24d261dcc3b04a1))) (q (q (w 0x2dfa620c3571486 0xe4c2fe4c43820e 0xf9c40b4c4588be 0x2cce3898b32988f) (w 0x24ba624c9f90a1d 0x1eda497c31b02da 0x49a625c0f701f6 0x49e2b9839b073e)) (q (w 0x1cda1cfc34d0a39 0x14ac544451d845a 0x1cde0878ba88ae7 0x2ae2544c0fd1895) (w 0x3ec5644ab989da 0x2f6e0cc8bda9753 0x2bd23a4c4ef0e91 0x13bc3c94af5872a)))) (q (q (q (w 0x29ce2758a728f27 0x294a5d5c66d1755 0x185431b4a538c36 0x273e30f89ce8c6f) (w 0x1ec2622c4971889 0x2458647b186c2 0x1aa627786a8961b 0x11025e3c17b178d)) (q (w 0x265460344418a56 0x30760cc8c1c980f 0x2922472c61511c9 0x6645254a4989de) (w 0x1a9e27886a69497 0x24b23f2c4ef0fc9 0x5e44db492d8c2e 0x155e2918556936f))) (q (q (w 0x29a25f0c4f117c1 0xc45ef4a698c3e 0x2ade2788ab697bf 0x1fd2523c619148d) (w 0x13b457047f589d2 0x294e2758a5295c3 0x2db2572c4e715c9 0x187454b4b6d8332)) (q (w 0x1f3e27787ce952f 0x1f72496c1731259 0x13b44b847dd89e2 0x2b1e2788ac692e3) (w 0x18d2347c61d0d1d 0x18542c54c4b89e2 0x313618d88c88b17 0xdac1f4808107a9)))))) (q (q (q (q (q (w 0x20a45e644e989d2 0x2b6e0178ada979b 0x2502627c1bd1611 0x145429e4c51843e) (w 0x2a9e0038aa698a7 0xa40d74c5582c2 0x31661f4874c98af 0x93461d82270415)) (q (w 0x31764fd850e98b7 0x942518c1051461 0xa5262fc07b033e 0x240e44c6181a2) (w 0x14b42da41c9852a 0xdac5f04c638a56 0x6fc0da899298cb 0x31a601782d498cf))) (q (q (w 0x3182635c13915f9 0x31860b082d3055a 0x15c255ec0611579 0x52636c54715ce) (w 0x2bac57e4a319462 0x4ec0ae4aeb820a 0x2752638c09318df 0x2440af4c7397ee)) (q (w 0x31de264875a98eb 0x157a0d7c659035d 0xe7c2a2455f95c6 0x31ee2b185f898f3) (w 0x31f60878ba50cd9 0x31fe5d781bd0301 0xb4a640cb7305a1 0x22c2641c5f9055a)))) (q (q (q (w 0x22aa642c8a30aa2 0x1be2643c89f0aa2 0x22740058011002a 0x2f565ea854c9913) (w 0x34491873712d1 0x21b455c885c9917 0xdac4514c8d910e 0x3246082815e991f)) (q (w 0xb4a649c43708c5 0x104c2e04c958206 0x326626e89f8992f 0x2c0088015030d) (w 0x540c04c9b8a52 0x327e1f58766993b 0x17a2344c64f0d11 0x23643514ca18aa2))) (q (q (w 0x31a60188c689947 0x32961cb83950bf9 0x31b20d7c64b035d 0x4241694ca783ce) (w 0x32ae0df82d09953 0x188a656c36b0a81 0x188e172847b01da 0x2f52657c10f16f9)) (q (w 0xe7c658cb0d037e 0x32d614582c49967 0x32de224810d1719 0x32e6082810b0edd) (w 0x54008800b0e21 0x2c0c14cbb9122 0x158c5834cbd802a 0x33061d2886c997f))))) (q (q (q (q (w 0x16ca661c5d51431 0x33162fb860f0a0e 0x17dc2ea860d1811 0x305c4ee82c2998f) (w 0x277614585150352 0x15841da84290df5 0x171c2e1838503ae 0x8fc29e85410b06)) (q (w 0x252428a81fb13ba 0x1c7c33a89d30de6 0x6a414582c30ce2 0x67c0f8824c8ce3) (w 0x200c0fd88148df7 0x33261e0840493bb 0x221c3c586171685 0x2c3e54b439346))) (q (q (w 0x1d2a665c011002a 0x1da666c16b02ce 0x333e0aa814f00b6 0x93a668c61711bd) (w 0x334e00380310416 0x1e425f7c4ef17dd 0x334c0e5479189de 0x20520e3c1dd038e)) (q (w 0x4400c4bf397e6 0x332e43f8cca99ab 0x4400a800b0d75 0x545e44cd7911a) (w 0x90433483d29793 0x2e665cc86128cd3 0x2dea66cc0bf0b8d 0x2dee121823f009e)))) (q (q (q (w 0xcea330c661066d 0xa241644cdb84ba 0x744152818899bb 0x104c5ca4cdf8a4e) (w 0x17ec22085fc972b 0x2940234441894e 0x31409080a58732 0x338607b815f02b6)) (q (w 0x338e297852b0bed 0x17e02f80591771 0xf4c1b583a5113d 0x6a444f4bb987aa) (w 0x339612188ff102a 0x339e30e8619115d 0x2eba674c2e11475 0x2445ab4ceb9876))) (q (q (w 0x27f60cb89fc99db 0x219a49bc937097d 0x1cdc0ad4cef87ce 0x33ce17789ce99e3) (w 0x248a59acb350e89 0x33de5e78cf58276 0x314267accf502b9 0x33e62d485a507da)) (q (w 0x33ee23e84810d41 0x174467ec8d90e59 0x17b42f4847d054e 0x161c67d4cff8672) (w 0x1d144cc85a319a2 0x1f0a2d1c18907ce 0x296a67dc26b04de 0xcc5ea4a5b8902))))))) (q (q (q (q (q (q (w 0x329a680c54d04a2 0x2a0a653c915037e 0x6ca681c545071e 0x6ce11f82410042) (w 0x2402682c0250361 0x172c2f34d0787ce 0x2d4a67cccf908fa 0xcec47a8319062e)) (q (w 0xdc5ea4b5384ba 0x4e44b04bd58a9a 0x189432b81b29a13 0x6cc21887329a17) (w 0x19ac23e8657146a 0xc6430986a30c4a 0xba419d81fb16a6 0x5720d9c8f505da))) (q (q (w 0x315c29e47338122 0xdea5a9c55114f2 0x2e9e573854d174e 0x315e183859d0afd) (w 0x286a686c9d30afd 0x2544914d0f8276 0x344e1fb85b69a23 0x17ec4fd84a3075a)) (q (w 0x129c2fd4d158bf2 0x34661f388de9a2f 0x16da0dbc1b71831 0x9b43e14c198806) (w 0x13646014d1b84e2 0x290c68ec50f0a16 0x9a45e04d1f946e 0x1dec684879c9a43)))) (q (q (q (w 0x1d64491816f02d2 0x348e04880950126 0x2aea692c0611245 0x19344334abb81ee) (w 0x349e1f487588c9b 0x3492694c9470c69 0x3496065824f180a 0x5a43bd8cf70f39)) (q (w 0x57c0ae80cb02de 0x2b441874cf79a46 0x21ac6148cd09a57 0x23ea696c85d1346) (w 0x34be0af80e3128e 0x251c698ca290d05 0xc9419387c29a67 0x34de1f68ca29a6b))) (q (q (w 0x2ce20f6c03103d9 0x10a42e94d398992 0x34f632b86249a77 0x2c0a69fc5910f85) (w 0x15b45f44b038b92 0x350e14588689a83 0x24926a2c8091042 0x24960ad815d01ee)) (q (w 0x84431286210036 0xce418682dd05b6 0x18cc09481330262 0x184c46486830d2a) (w 0x217c41a885b09de 0x351440488210f82 0x208469582c48037 0x1a3433786811012))))) (q (q (q (q (w 0x6c3bd82df0672 0x2bb200dc8091a8a 0x21ac4338d2b95aa 0x187c30c861d10ba) (w 0x1a0a6a3c83710c2 0x36c277814f0252 0x23045c84d4990b6 0x1dec16f83370d1a)) (q (w 0x34d43e1828b1a92 0x954135826f10d2 0x33dc3ac80911a8e 0x2aec5e78cf49723) (w 0x3496692815c99eb 0x33dc3ac809118ea 0x20246a3801b1722 0x4e4491401b9042))) (q (q (w 0x2f3c67a89250126 0x33d6692815e9723 0x56c0af81391a21 0x34960998a629a23) (w 0x344409c80c3029d 0x30e04a80931246 0xb7c434828b1a5e 0x351c4048b910ef6)) (q (w 0x6e410801b062a 0x21a2688c43f02a9 0x2f3c492812913b2 0xcec34686811012) (w 0x208400d879d0636 0x30044354d2f84aa 0x34bc30f861910ba 0x143424f8c029803)))) (q (q (q (w 0x34d642e8d2f8a16 0x300467b816d0eb2 0x6c3ce883710c2 0x21a451489d89803) (w 0xcd46a3c68d0d02 0x1dec0b2880905be 0x6c3ce831b1802 0x34c2600c2551042)) (q (w 0x1a0a698c8690516 0x2f3c4928129128e 0xb7c38a8682924b 0xa2c492877b1452) (w 0x1e7418d880910d2 0xca238ac8210036 0x34541578bed0446 0x18142da89110ade))) (q (q (w 0x330c2db46058c12 0x27ec53b46098c1e 0x181430486010b1e 0x187442e886b10ce) (w 0x20dc430861f0c32 0x1dea302cc010036 0x5940b687591a6a 0x2184302871519ee)) (q (w 0x6e00d879d106e 0x4f2302c28b0d05 0x57406589190226 0x21844a28c7507fe) (w 0x1c56048801b106e 0x5cc4d182551475 0x2e443bd84df10ba 0x2a140e385fe924b)))))) (q (q (q (q (q (w 0x316c51a8c290ada 0x265c24c860d0b22 0x218441b8af70986 0x137c42e81731346) (w 0x2e443bd82df124a 0x5cc326801b1012 0x2e444d1885d0ef6 0x71e00d84c309be)) (q (w 0x268c49782731a4d 0x1e7442e801b0986 0x33bc12a8821038e 0x130c4d1885d125e) (w 0x20840e3879d0036 0x34a434645ff84aa 0x1c543ac8b890c9b 0x71c3ce82550bfe))) (q (q (w 0x351c19c45ff9042 0xc6c404885d02da 0x255441081c70f3a 0x5a43268338924b) (w 0x255449287150eb2 0x20840e3879d0636 0x268c18d8d308c9b 0x20840e388090f3a)) (q (w 0x9a46a3833a924b 0x20dc4308d4110ce 0x1d643ce81690636 0x24944a284d70e2a) (w 0x21840e385ff0c9a 0x6c4048821106e 0x1a3434089d8838f 0x181e30385b28bff)))) (q (q (q (w 0x251426b8a190ada 0x217443588670c9b 0x71c30f86190c3a 0x6e00d883710c2) (w 0x183a0e3c3cb02a9 0x34fa1e5c50d0a3a 0x1854650451d813e 0x249626489788e2b)) (q (w 0x146a497c43d1495 0x9c122854103f6 0x194c31e80f5003e 0x2e6c1408289168a) (w 0xa060d482c3058e 0x14f42a083850ac1 0x265c1e383628513 0x2c42dd4a298b6e))) (q (q (w 0x27ec25383c70792 0x1d64201850f0a1a 0x95412e825b10ce 0xb0a058c83710c2) (w 0x2192171c2e30342 0x7ec4f043c783f6 0x143c26e89fa8793 0xf2443249e18a1a)) (q (w 0x187c4d188690516 0x1fbc410880910ba 0x4cc42d4a3b8036 0x170c69d85c694ef) (w 0x194c396851717db 0xb6c600c6250c56 0x10c42e84ca185ba 0xa04242868714d2))))) (q (q (q (q (w 0x8fc12c862b0e5a 0x1cd44818b9b060e 0x1d0c3358679119a 0xc6430f81a90c26) (w 0x7e46924281862e 0x172c05d841b0c4e 0x1d0438f85c30b8e 0x2d242c046878d4a)) (q (w 0x5cc02a8d2d152e 0x2dc07a8627022a 0x1a1c28b81fb14c6 0x18ac31f86530e1e) (w 0xb8c0d381890c4a 0x1bfc34a86791736 0xa2c3a0861311f6 0x217c41a828110d2))) (q (q (w 0x6c3f788090f82 0xc6442e861f1346 0x21ac4108a3b062e 0x19cc481428192aa) (w 0x10b421886cc85c7 0x2ec2e285d310b6 0x7e4184801f0c4e 0x18ac11f82430e5a)) (q (w 0xb74196832b0312 0x21a41458b9b0592 0x184c38f866b0cf2 0x217c41a81a90e82) (w 0x217430f89a30f82 0x18fe2ee83170632 0xb0c1958b851941 0x216a339c28b0632)))) (q (q (q (w 0x298c53b86270262 0x1cb45f6851703f6 0x624312862b0ca6 0x19e433981a70342) (w 0x1d04309871f0cd6 0x20d431f88690516 0x187c4d187c110be 0x177418b831910ba)) (q (w 0x20244108a3b0502 0x278a140c01b0fde 0x7cc11f463f947a 0x2bc1ce89448ce7) (w 0x218403d850f0a1a 0x2b441634687906e 0x199449c862d0622 0x100c34389c70cc6))) (q (q (w 0x97412d88670eb2 0x21940fd866104aa 0x1432330c1a90c32 0x219c3ac86638806) (w 0x8fc332c25d04b6 0x19d44a4886503f6 0x1e7426f8d431206 0x19860d486610636)) (q (w 0x100c2dc88c30a19 0x97412d88670eb2 0x1a04346833704aa 0x351443281fb061a) (w 0x218c30c883710c2 0xa0443589550cc2 0x2084404801b0fde 0xb8e33282e28cc3)))))))) (q (q (q (q (q (q (q (w 0x298c05b8a770c4d 0x251c3e0883511f6 0xb8c0d381a10312 0x137c6a2886503f6) (w 0xc6418d83170f3a 0x217c4aa86190cc2 0x1fbc40488210f82 0xb8e43582810036)) (q (w 0xc4a330c43b1451 0x1d62332c939078e 0x21840b78b270806 0x12e420d4675906e) (w 0x145c2e185c70b9e 0x18a460086e90d7a 0x7ec0fc81f30c4e 0x32d44ec830d016e))) (q (q (w 0x19bc340871d0c6a 0x1a340d481a70342 0x12e61458337173e 0x2d3c30785d701bd) (w 0x12745fa83c50786 0x278428589fb094e 0xc5418d879d09be 0x1fa22e7c83710c2)) (q (w 0xc32343c4a71882 0xcd43468681078e 0x219c343877b0cea 0x217c41a84b90c3a) (w 0x177441b87c110c2 0x202414587ef0162 0x187469943c78b9e 0x1a1c285886709be)))) (q (q (q (w 0xf1c16f877b094e 0x2184434828b0b9e 0x6c4048821106e 0x142a00dc2e30502) (w 0xbe43e142818be6 0x1b2c24342e385ea 0x164c58a43c78ca2 0x303a243c5b70b72)) (q (w 0x164e24384b987f6 0xa4233ac1fb0619 0xa46188830d017a 0x2dca35ec54f1229) (w 0x2df41688c3b180a 0x2c642fe46cb837e 0x1ba66058a468d9b 0x1a34435877b1852))) (q (q (w 0x217430f86350e62 0x14542e3471d9346 0x230e61d8b5a9013 0xbcc6598bdb0f85) (w 0x255600d809f0e3a 0xcf446f82550e79 0x170c2a785e10bbe 0x67c43185150a7a)) (q (w 0xb4c16a8b7d04fe 0x1a3438f873501fa 0x18d43a087430e3a 0x187c4d1886510d2) (w 0x2554435801b10ba 0x132442d473d90ce 0xce4349892b0a06 0xf6460e879d0636))))) (q (q (q (q (w 0x16d42db84990be2 0xbd41718d1b0a3a 0x187c410883705b2 0xc5446449558036) (w 0x130c18a860e938f 0x11ac51a88c913c7 0x2c742eb85ad0bf6 0x219c30f82551a36)) (q (w 0x24bc3e14a3b8036 0x153c58e85fd0bf2 0x14543a187350a7a 0x218c0cf81b510d2) (w 0x219451d86cb19d6 0x20dc433873d12aa 0x217430f89a30036 0x1cc467f833c8e7b))) (q (q (w 0x3462497c61f0d1a 0x18d448049559852 0x29de07c89229477 0x27c0df839f18d9) (w 0x34f45a94b158036 0x14541338263062e 0x24bc39a833d0672 0x154431a87430d1a)) (q (w 0xaec3e0885f10c6 0x2084435861f0036 0xb644328b15125f 0x1cf42cc885d1346) (w 0x98c2d14b158fde 0x15443e0885f106a 0x187c4d182e905da 0x33e443445a390ba)))) (q (q (q (w 0x168c464890107e2 0xbb417487130e62 0x218c49785510c6a 0x268c3e0885f106a) (w 0x168e435885d0c3e 0x20dc365839f194d 0x21942d1801b0b32 0x168e3f7873d162a)) (q (w 0x14f429d80290c4d 0x15fc2c1859d0756 0x1cb45f6828f060e 0x2d2c13388d90312) (w 0x1c7c39a833d0672 0x1d043a1868d0dfe 0x21a442d85150c6a 0x1f0442f883510c6))) (q (q (w 0x219441085dd0c3e 0x83c17d877b05b2 0x16a2497c01b05c6 0xfd41cf89990d7a) (w 0x33ec19e87590d22 0x1a4600d861f04aa 0x1a44128839f174d 0xb6417a892f037e)) (q (w 0xe6c2fd46918036 0x1af658e85d7075a 0x237c51a83ed163d 0x17f4142846b0c56) (w 0x155410785c31646 0x1f0c2e4854f0aa6 0x67c0da8c070a7a 0x1f0442f88351656)))))) (q (q (q (q (q (w 0x1c7c434801b0b32 0x218c3a187350e82 0x64c35e492f9042 0x218c4348515125e) (w 0x166442e89a30036 0x2df41cf8bd4925f 0x2194348892f037e 0x6c3f7873d0b46)) (q (w 0x168e42e861f1346 0x1742348c1eb14fd 0x17462f485ed085a 0xbb439ecafb0b19) (w 0x232419e8319062e 0x1a72497c6350d1a 0x1c2c29d842306d2 0x16342a783fb06c6))) (q (q (w 0x16d42db84990eb2 0x24bc12a825b04ae 0x305c2c18585076a 0x20d42cc88690a2a) (w 0x20dc3e0886110be 0x1bfc43181fb10d6 0x268c3a187350e82 0x24be42e861f1042)) (q (w 0x24041f683f10365 0x24bc433825d0367 0x20d431a868d0e62 0x6c15d87c110be) (w 0x21ac42e861f1346 0x1632497c8651042 0x305c2c18a7f876a 0xbb46854afb8dfe)))) (q (q (q (w 0x19ac18c8317067a 0x18d430988c90d1a 0x6c15d87c110be 0x21ac42e861f1346) (w 0x2c56298882103f6 0x1c1c0f7869515bd 0xdec2898c17007a 0x151c2a58585147a)) (q (w 0x159c0dd85b50b72 0x159420085b8807b 0x6c15d892083df 0x7ec289c3110252) (w 0x176415c4a3d9042 0x1c4332836304fe 0x36c0a781550252 0x2bdc00d882105e6))) (q (q (w 0x144a2ecc861106e 0x176a289c821062a 0x30740aac155088a 0x17643e1859100de) (w 0x28f418d879d15ee 0x1c743198a590a26 0x7bc1cf86130e82 0x2c5412a825b0eb2)) (q (w 0x268c00d883710c2 0x21940fd885d0c3e 0x23220f7c92f1042 0x1cc40d9451384ba) (w 0x97430f86350d1a 0x21ac43281ef10ce 0x20843e0885f106a 0x21744d1801b0576))))) (q (q (q (q (w 0x68c39e41b38b46 0x305c2c1823f076a 0x1d043a286ff1292 0xc6418b88690a2a) (w 0x16643e0885f1192 0x16320f7c82103f6 0x160c31583b50e1e 0x1bfc14285d9982e)) (q (w 0x21a428a87410792 0x7ec2cc87c110be 0x7bc12b82591042 0x145457d87408ccb) (w 0xc5c315870f10d2 0x7bc12c82570cca 0x217c431886503f6 0x166430f88210f82))) (q (q (w 0x164401e87c283df 0x95412d89110eb2 0x158c58e88211192 0x2a0a01ec8650036) (w 0x15143e1859101ba 0x158c58e839f1502 0x21744d1883703de 0x187c46441ef8036)) (q (w 0x97430f89c68e3b 0x271e3968bec925f 0x1444db862b051e 0x160c47f823f03a2) (w 0x1bfc38f8949067a 0x18d43a087450d1a 0x217c41a88690a2a 0xc6418b81fb0f82)))) (q (q (q (w 0x9742ee88631192 0x2c0251ec86510ce 0xcec34688d50d02 0x21940fd825d0c3e) (w 0x2b7e00d82e31042 0x11ac307858514e5 0x153c2b485fb15ee 0x2a043e18b1d0bae)) (q (w 0x2b7c18d879d073e 0x28f441b886105c6 0x6c0f78867125e 0x20844d1885d0c3e) (w 0x1c7612e871c925f 0x1a3419e82d90d99 0x151c0cf823f11aa 0x97442e861f106e))) (q (q (w 0x2cca366c1ef10ce 0x2cac0cf823f11aa 0x153c2b48c1d0be2 0x217430f88370d9a) (w 0x7bc433825d0036 0x187c33346cd832e 0x1c6c5898b2a94e7 0x67c2a3854f0b4a)) (q (w 0x1b342c28a73047e 0x1c7418d879d073e 0x7ec51e892f032e 0x7bc433825d10ca) (w 0x6c41085a30366 0x6ce42e861f1346 0x218c0f7c55111dd 0x26ac18945a390d6))))))) (q (q (q (q (q (q (w 0x1ec0cf81570252 0x1b360fd88ff047e 0x57c5d4805d1245 0x3f415d8c6b1242) (w 0x19ac31986cc8e37 0x1d0437f85828d9b 0x1c6c3ac471d8a2a 0x5cc0ba879d0ef6)) (q (w 0x217400d81b302da 0x18ac37e82888367 0xaac15782d08e37 0x2714514850e91df) (w 0x1d64497c4030a1a 0x23040498cf09453 0x254a460c01b0252 0x2e443bd49538126))) (q (q (w 0xcf462682ef0f3a 0x30c67a4a3d8c32 0xc5418d879d09be 0x67c1b788e28187) (w 0xa3c312824d0c42 0xba40f881ff03ee 0xce4188830f05da 0x24e451e82550186)) (q (w 0x1f0442f88350e82 0x32c443140c38c32 0x230431a868d0186 0x21a443586190366) (w 0x6c1cf88651042 0x28f630c86348187 0x1ec1778b2f0ef5 0x186441088ff067a)))) (q (q (q (w 0x28a44334a738036 0x29cc12a825d04b6 0x28f434686130cd6 0x6cc41b886110ca) (w 0x30c3f7886b0c32 0x23fc48283108187 0x16d2514c0b10b9e 0x2c7468d87c30b22)) (q (w 0x218c28a853d0a9e 0x28f60cf81bf036a 0x94c16b80930e6d 0xc4418781f104fe) (w 0x21a451e85cf1182 0x208437686810036 0x28a2376c1b310ca 0x219c37687ef03f6))) (q (q (w 0x208443286350c3a 0x1a0446a80c30366 0x93c1348bf68d03 0xb4c0f88867020a) (w 0x1cd413f8311147a 0x184c3a186830c66 0xce412a82d919d6 0x20dc2e788c10676)) (q (w 0x219443488210366 0x6c06186810d1a 0x15f40fb873c8ddb 0x1bbc1d286ff0b06) (w 0x17bc30788ef147a 0xfdc2db85b31a36 0x25cc4fd83af0b1e 0x217c16c82e705d6))))) (q (q (q (q (w 0x1dec43488210f82 0x6cc433801b0d0e 0xf4a343c861106e 0x9341d28a3d0de2) (w 0xf644ea822300f6 0xb8c28e85b70c12 0x6c41b886105ea 0x27ec2c78d128a3b)) (q (w 0xcd412a851d12e6 0x173c41b88610d0e 0x32cc43185151042 0x1a3443288670366) (w 0x6c43480c30d02 0x182c2b68cc48a3b 0x193428e46098c06 0x2184376861d10ce))) (q (q (w 0x216c06181b3106e 0x199401e88628a3b 0x219419d825d10ce 0x14743f781b30b9e) (w 0x30c340868d1042 0x25cc24e8aec807b 0x2184058833505b2 0x219c3f781b3106e)) (q (w 0xb8c4b940b18c3a 0x21842c7859113f6 0x18244a242e3906e 0xb8c41b88610162) (w 0x6c0d9861d10ce 0x208428e803d0b9e 0x30c340868d0366 0x2c61d289da807b)))) (q (q (q (w 0xf2061c1b51655 0x2ecc2a3403d928e 0x142a171c54f03f6 0x14341fc851d93f6) (w 0x173c1ff89448b9f 0x5bc3bd4609964e 0x2bb43ac849f0c17 0x20dc43086630a16)) (q (w 0x136450c89e08c9b 0x59448c877a8ccb 0x137c4a2879d07fa 0x6cc41b88610c9a) (w 0x5943ce464d807a 0x34bc39b877b0276 0x348c3ac815f02ba 0x1a0641b886119ee))) (q (q (w 0x173c253860b0eb1 0x173e285883710c2 0x16a2305c2fb0881 0x19ac432839f05c6) (w 0x168c31a86130e26 0x173c1ec87ef04ba 0x6c410850d0d02 0x219c30e803d0366)) (q (w 0xffc48c42e38c9a 0x5a43bd87590b47 0x137c4a2879d02ca 0x6cc41b886105c6) (w 0x1e5201ec947007a 0xd942a541b385c2 0x173e13688ac85c7 0x1162326ca53115d)))))) (q (q (q (q (q (w 0x362340c33f0686 0x1ec0cf823b04a2 0x99419e423b84aa 0xc8e34483228d0f) (w 0x2442344c36b1391 0x1da2118c2310452 0x1bb65a0850108ea 0x1f063d78c591519)) (q (w 0x1fbe4098563102d 0x23061f483e70ec9 0x267a477c3e90ec1 0x1dca4edc6350d1a) (w 0xb8a217c8d7085e 0xfa43ad42e3833e 0x6740088cbc9453 0x175c17e85fa947b))) (q (q (w 0x2a060ed8b0694e7 0x2f22546c36b11c5 0x2043b34adf9132 0x1bb426487c095f7) (w 0x1da417087528ddb 0x1c6612e87188f83 0x1c22546c19f1519 0x133c3514b018c42)) (q (w 0x1f3c42544d189a2 0x2172425c3431072 0x2fc3104b138c3e 0x20c1e784bf0976) (w 0x67c61540bf810a 0x2c560dd8b2a879f 0x179e29385230bcd 0xba417683190311)))) (q (q (q (w 0xfcc4cf88c90d42 0x67c16c82d4963f 0x17f2599c243067a 0xd1c2a24b418ac6) (w 0xec425f4b49869a 0x131c3a0897912de 0x2d6e037815096a7 0x2dce005801519a9)) (q (w 0x2d6a5c2c5d50bf5 0xc940a74b5b864e 0x131c4a04b9181b6 0x270e4e188aa973f) (w 0x33a25d9c00706f9 0x144a5e4c61904ba 0x190c09a45138c3a 0x5d43a64005800a))) (q (q (w 0x13a4452413582da 0x2f561b58a788c87 0x12fe25f85490979 0x17b22a4c1a91855) (w 0x302e30f82e108ea 0x303e21d84430241 0x328600980170d75 0x55e07d808d02ad)) (q (w 0x32220d9c1b30f5d 0x1b9a653ca7105c2 0x32f6008800b002a 0x313252ac13b14a9) (w 0x7ec5b04c4d82da 0x11cc1f088de9987 0xa2c20985c6998b 0x313630f8c4c99ab))))) (q (q (q (q (w 0x21bc3e288391281 0x224c427894099df 0x1d244094cf18fb6 0x4c4099862699eb) (w 0xd94592871699ef 0x33e62068698964b 0x28f267dc58f1521 0x6a462942218442)) (q (w 0x20cc0fd88aa947b 0x20bc0fd88a699ff 0x2e4e5c9882e9a27 0x305a68ac4e91141) (w 0x5cc3c44d1b8a2a 0x4400587c69a47 0xdac4504d25802a 0x34964388d249a4f))) (q (q (w 0x2c6a694c4851065 0x31dc62c4d2d85ea 0x1d7c5b94c5987d2 0x1dac0b8874c96e7) (w 0x34a43ba4c77999a 0x140c1f388ca999b 0x1e12694c4f30a02 0x190c4354d3188ee)) (q (w 0x10c43a846438ed2 0x12c61ae84b08ea3 0x1d9a699c3e71159 0xe45c74d3587d2) (w 0x2c5269dc7d51612 0x14ac2a24b158326 0x6740058c9c9a7f 0x18d44d74c9d8022)))) (q (q (q (w 0xa526a0c551135f 0x2fac4114d43855a 0x15d464985da97d7 0xfb41f887509927) (w 0x334451a88e50e62 0x1b723a8c5510c6a 0x312e1f385051896 0xde01b845b1211)) (q (w 0x23b612f88ed1781 0x72653781c91655 0x32f2370c25f0dc1 0x11dc4334cbd8f4a) (w 0x30dc4324d458f12 0x1dd423b8820986f 0x30940e18bae9a8f 0x2ebe0858ac88387))) (q (q (w 0x25a6a4cbfb17b9 0xe64024409780ba 0x1b8a053c0a7015a 0x352e35d86f91a82) (w 0x57a6a6c13b02b5 0x25e087815b012e 0x2926a7c0810ed1 0x3fc65b402b8056)) (q (w 0x32de07e8cb8814b 0x322a65cc17919bd 0x13c45df4c8b8026 0x2efe30e8d2089e3) (w 0x320a273c4e71a71 0xd446204c8385ea 0x23d630e88f499bf 0xe32275c4eb14b5)))))))))) (q (q (q (w 0x318c4c9438d8c2a 0x157e291855e9327 0x338252dc17b1641 0x149439e4b218012) (w 0x1b7e30b86de8e7b 0x121a276c4ed1771 0x6642c944878332 0x2fe27780be8b27)) (q (w 0x322a00ec17b0039 0xd6c66f4bb9802e 0x13ae30b84ea9917 0x1c6259fc4ef167d) (w 0x186467447198c3a 0x1986631866099bf 0x12fa2c9c2750b25 0xfa427844bf89de))) (q (w 0x214c570883499c3 0xcc5b84ce9867e 0xe3443b4adb95b6 0x34862c885b696e3) (w 0x19ac0948b0511fd 0x1a73 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,14362787926),(14,24846642993039092099235815724867576661325478240270),(21,114910240563337),(27,14564253847),(29,123159598211216),(30,1753174),(47,584376614251204040031361687691),(71,792729752825897095),(75,968374536876720262),(79,12416573609),(82,118207634554904),(83,53198934853679317580349574),(88,13355929156955450859567),(95,7890714018136336801451453955981327),(96,916177787583101432530488442964),(97,828762948831142057),(103,7969961822627082592394),(108,11677712430),(110,132506990485703),(137,963870386017198219),(142,8117544759873340907660),(147,74961998034774438123348116),(154,85771571437601),(170,74962440711598410707476620),(171,84672664182919),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(215,2028374673607142817089751238328326),(216,10847144907794660253702),(217,1116992773615460380),(219,1121523315976298665),(225,8523269561548874596490),(226,8523413684433464967302),(227,8744747595568908574868),(228,8486331036855224877224),(229,1035927981128999046),(233,75264192600716640590938286),(239,109962371203209),(246,1049465169229701263),(247,38690090848697360352673840),(254,2170465435547780508135207559380998),(256,10994520702001000833034),(257,2150183021712667094620374800023562),(258,10994736881380184383498),(260,11678351531),(261,11544125578),(262,11678343306),(269,212523165492200682788326650029407069528578917757329434),(272,1026919682966642856),(280,1121528813870096557),(285,51680335159311),(320,1121531012490952889),(324,891425031574052344718489354278),(328,52174511276858908223245567086349860904),(330,12081062034),(346,8117522241875204046988),(369,127558851551271),(383,1121523315305160857),(401,247606446115881701997610811420),(420,1671371),(423,14794739153262386675778),(441,12027736550504451858438),(444,126458200129735),(445,117661167575174),(446,126457260597382),(454,13577348635934797389872),(463,227),(467,247615514129579596624601300998),(470,1080992019110232232),(473,1630361895557636173),(477,819741454247182390),(483,2434136767347830231678982132613144),(484,38689574254271261716135983),(485,1099002018902016177),(487,1612380482799722583),(522,2028466291749516060052333485178886),(525,12470404365078758055954),(527,14363033811),(528,14228807826),(535,136351656902713),(544,1121520015294005401),(567,65289816507438526236926088),(579,75264524556531677361733805),(583,118761685942470),(588,132506990485680),(592,9187505488733100589209),(597,1117015867454570701),(600,9150593986187239162008),(604,8892357580805304238225),(607,7017998479299053705291418459914246),(616,123314123386407213708361757),(617,247616118703174372530829410332),(626,1008927826257715356),(627,12765583798204147130397),(628,12322888965331752443921),(629,1585333595798052896),(630,12323460919185893883918),(632,1504258906229702670),(649,508958438966288416),(651,194620672491619),(652,194621209362531),(653,194621209395299),(654,9187505493132220924098),(665,1085494518957547718),(676,13208337187767973240879),(683,2454431560583041301546289728946210),(686,827042477460491792596444201032),(687,297137347494716228791800496162),(688,13282196226605859799080),(696,1117024664621220008),(697,1080992019110232231),(698,136355885293748),(709,500915750973232424705161973518060919259202),(710,1639371844329504812),(713,9187564032778806075537),(715,131957301805228),(717,8892393620597372199057),(721,123708548259985),(743,797233352922775664),(744,931043344366741608341088698420),(745,1675405039931916340),(748,4036587345214876296287292840751223722029154338),(749,136355885252788),(754,911162559004888571988586995760),(755,1693423836756484184),(767,11843327642267988451354),(770,38689869402176441069002778),(771,132506722214096),(772,1121521666641903761),(773,1121520015293997209),(777,28992077918),(784,14351864145614343323654),(785,38690090808156164995727385),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,3449143),(791,38689795660247137419395104),(792,2810167),(793,3547451),(794,27717009502),(795,13577348635934797389871),(796,3350799),(797,3514641),(798,3186967),(799,1085497268072161446),(800,3186971),(801,827018908129916254040988852271),(803,3514653),(804,3547421),(805,14499591230488700059682),(806,106394622792077815088644128),(807,14794739135668052885538),(808,14499591248083033849922),(809,3187043),(810,648596970684858415),(811,3186983),(813,2150183023526277184971203076702218),(816,8892326058356624605360),(817,132506252443793),(818,75264524628598619060584605),(819,20335034462),(820,28412708573288342992797710),(821,3547439),(822,118209782169742),(823,3383607),(824,163354646046384696539016463816118745096239),(825,11142099159290017587238),(826,11585037196439035723823),(828,3547447),(829,614054529363309102598229131288),(831,3350841),(832,1540282755446235158),(833,4722789854223926706202),(835,11806492698715493761041),(836,13208332681419566800943),(837,80273610948709),(839,36574175471422334782791712),(840,1040455771153162409),(842,3547457),(843,3187015),(844,2028448957264014187361744988487686),(845,1812127759),(846,14647165200672710262850),(847,3252597),(848,14942313105852063088706),(849,15052993570294320398402),(850,3318099),(851,12619077197077225750535),(852,4722884453457749278807),(853,3023183),(856,576519582283071502),(857,3514703),(859,3187027),(861,1035908187906162790),(862,75264487744095128357609640),(863,316949224343168704206558650393),(865,3449175),(867,3514711),(869,8523269561548874842287),(870,130872972157213357795311663),(871,2332704912893443004169322554957849),(872,3039579),(874,3514715),(875,222108463186019),(877,80273610948722),(879,299616551934922587820161171488),(880,2596428235151942711924780200886289),(881,1080944184179867760),(883,702641815480746012),(884,62480206769690003587344522273074970649),(886,58491062238398822331380805706124550176),(888,2941263),(889,3481959),(892,1116972981198831736),(893,96768767647783),(895,3416427),(897,2974043),(904,80273610948714),(906,13872496542763753201720),(907,1657386792527921249),(908,1657386792527863855),(909,487304290122605574901487157182466651111458),(910,38689869460746878073782314),(911,3416435),(912,35063092006408789468790858),(915,125903880405126),(919,136355079839911),(921,11745312913),(922,3449191),(923,100615448510550),(924,911191878703055561616668893287),(925,4722789854223926640666),(926,33853944681719847509622818),(927,136351858475181),(928,27918336094),(929,28186771550),(930,28455207006),(931,23019389022),(932,12322906983029065572432),(935,2842959),(936,174244678749431240544524034151255879729184),(951,684627416971264024),(968,1558304301049856026),(969,12618090917005437370455),(984,1121528264047395029),(985,9039931532844889342146),(987,819735405792378934),(989,80273610948666),(991,11806492700365767835677),(992,1116992772810154000),(993,963869287847886934),(995,80273610948698),(997,1008886590141939808),(999,576519582350270546),(1000,1085489020191482032),(1002,1035943925054292115),(1004,21542994014),(1006,34760417753075723381850126),(1008,74962293182703809416765640),(1010,34760417753075723381850138),(1012,1026944424595751106),(1013,112443752355270242096283730),(1014,596757225045801650684908077250),(1015,9187527987483609186358),(1016,6936754980772325261457),(1017,1121528813870399686),(1018,12618009843415447429145),(1019,13761568335255637671942),(1020,75264192600716640590872729),(1021,16616688715104353167133541411229655046),(1022,9187582063123053093072),(1028,13651108587333000773682),(1061,8590688323),(1113,8264925050529462878257),(1114,1639370194860736556),(1115,95667176218673),(1116,1121523865061097589),(1117,196819561537603),(1118,196819561537571),(1119,1026942225639678146),(1120,131951059804241),(1121,96768768704678),(1122,9150621011627119288416),(1123,9150621011629736509529),(1124,576512433376854048),(1125,9150666047626010296409),(1126,3449209),(1127,38690090862208706440200224),(1128,11806425166162566520849),(1129,8412692696941886718105),(1130,3383599),(1131,136349642858551),(1132,15089945614031377539106),(1133,4722911482202540408888),(1134,23690477662),(1135,4722803383716452892704),(1136,8855473062466563088465),(1137,38689869460746878073749542),(1138,4464634545523806421080),(1139,100615380738099),(1140,74962256293719262832951494),(1141,136352528539703),(1142,4722875446808451342353),(1143,1035907085978312785),(1144,11142297321521979711530),(1145,269902968788123804504984715298),(1146,1441214006924009504),(1147,1080949679992873053),(1148,28723642462),(1149,4722789852024635015190),(1150,1080949679992578107),(1151,11142315338119512449038),(1152,1020099166546597750554042433568),(1153,1396182408629731366),(1154,221199),(1155,132506722082992),(1156,119311374540934),(1157,118211527385238),(1158,8892375605098747134086),(1159,38687840102695747849551898),(1160,1121528814205984944),(1161,12876277769596593307714),(1162,1044962122311065775),(1163,1121523864993988761),(1164,123709018415257),(1165,14429659278),(1166,14429667481),(1167,972895730301067417),(1168,84672663699510),(1169,963850593868234838),(1170,38689205319406831364472861),(1171,6715272446999947296814),(1172,968384431072116872),(1173,3514721),(1174,4464548966684787441689),(1175,8892357587951123038353),(1176,3481935),(1177,9187577554574884929689),(1178,132506252411081),(1179,232760536037143348928926007322),(1180,3416379),(1181,15033442362),(1182,15033442394),(1183,86322065752122),(1184,2028448957264014187371642338213922),(1185,13208413748962376736809),(1186,1026944424931295426),(1187,1753183),(1188,3481903),(1189,38687840053155601924227086),(1190,64080595611984007657504902),(1191,38689426680315922522431502),(1192,2810191),(1193,96768768712843),(1194,5030592243526353851606022897778720),(1195,1040432131183337622),(1196,9150593984536427307062),(1197,1117015865104793657),(1198,14315123807345938333762),(1199,11745312907),(1200,10336018579),(1201,29319919527920163138961440),(1202,7932924192900087103622),(1203,96217603424395),(1204,14430003350),(1205,2892111),(1206,8302030243598126940214),(1207,3416411),(1208,34760011924705551143452694),(1209,9187564039927108223160),(1210,136353804197974),(1211,16644833409),(1212,4722803383716721328160),(1213,1040432130981970062),(1214,1035891143059628115),(1215,126450683011155),(1216,126454307012669),(1217,10469916733),(1218,15503745190),(1219,13208413754460270542886),(1220,122105197364106410166902818),(1221,121508115734677),(1222,1008869545362612320),(1223,923333041904107668),(1224,972895731307430035),(1225,9150670557827942449320),(1226,16711983288),(1227,132505715417264),(1228,3481969),(1229,1504253958830006342),(1230,11585037196439035699226),(1231,11806492698715896414225),(1232,3449203),(1233,1835103),(1234,833263249520951440),(1235,118761685803158),(1236,1035927975893524519),(1237,100616455241779),(1238,10537320595),(1239,4722911475605470642232),(1240,4722789871818260496410),(1241,13651108582383788974135),(1242,16643981407),(1243,2089335797133173826439968242941962),(1244,113643749955256794804297784),(1245,10335928343),(1246,11142315338119445266446),(1247,977373487780929670),(1248,136346555850807),(1249,136351119769643),(1250,15101239504),(1251,123324084731801904668377138),(1252,13208332681418425950255),(1253,8892393616199057277072),(1254,11806492734450561318944),(1255,1441205211099496473),(1256,2028456387322249135360833805762570),(1257,3481963),(1258,103915594293390),(1259,96218677321870),(1260,11585073225236054728730),(1261,4722789852024097996817),(1262,100059182391339),(1263,106389641527148872540094481),(1264,9187505493131415535773),(1265,134156257042493),(1266,93698170950993854387904562),(1267,132506722107441),(1268,131953073455153),(1269,131951059410991),(1270,136905573990505),(1271,11476779147),(1272,8412710712439907877058),(1273,8412710711340798976150),(1274,74962293209726508034818248),(1275,9039931536143424225474),(1276,8412728726839155589314),(1277,9187505493132019597506),(1278,136351858401432),(1279,113643749955257344492765209),(1280,833265998702715032),(1281,136904768684149),(1282,136903694680169),(1283,136903694032953),(1284,75264635363109006095352008),(1285,1914089222441615402),(1286,120956816359563),(1287,69519986919883712622649478),(1288,1035928531287302278),(1289,80273610948703),(1290,1876063),(1291,1013428677844312214),(1292,8892357587952331268290),(1293,10335953035),(1294,12214591542),(1295,10201325592),(1296,15101264077),(1297,1117016417008984216),(1298,15101296841),(1299,118761684885575),(1300,79171347497041),(1301,247615514018863101733507317766),(1302,262474119589653374185372729350),(1303,136905573990569),(1304,8412544060559849750675),(1305,123709823754385),(1306,4722803383716721393696),(1307,123708816728209),(1308,123616539322239865447612450),(1309,316949224232501754411339874336),(1310,108203104088588605979025455),(1311,7505387856700126030729720984199195),(1312,1121528813870252208),(1313,8412728726838417309849),(1314,132502963167313),(1315,931027632500442595834974175257),(1316,3948044635120968810538),(1317,72846340898429289400500397),(1318,62871522110316104501043340),(1319,287236849347507371761057022026),(1320,900821639964467334),(1321,1585329197751697440),(1322,86321730297995),(1323,1544765462205054998),(1324,1085494518957400233),(1325,247605539200129040543652315146),(1326,819750800968704143),(1327,12322934004627232448586),(1328,9187577559523492823249),(1329,4722789853673566847002),(1330,8486475169637500256450),(1331,8296332500252484392701897606357010),(1332,436900847076179993),(1333,1121523865061089449),(1334,127006881923177),(1335,8486331036855090659496),(1336,819754099772031030),(1337,136903694655641),(1338,130307229155533),(1339,64684283546847403920375894),(1340,13208413754460270772294),(1341,950360688727310483),(1342,1121523315976634537),(1343,1639371844329496620),(1344,70126220951324129169359015),(1345,8560329705974331408578),(1346,1121530463808970968),(1347,122407429021691294629068866),(1348,84122774093878),(1349,15101296721),(1350,50477375853366425621872727),(1351,614085967264501865862003212471),(1352,1121528814205984976),(1353,1228827),(1354,100953275899619970961358928),(1355,11806425144171730042905),(1356,990895282651758619),(1357,2312442300053332916468614301057042),(1358,13208332681419164295238),(1359,127006881423399),(1360,14564352146),(1361,13577380161132188532753),(1362,118761685827767),(1363,10470252679),(1364,1228815),(1365,1878060425422848074),(1366,1508769654561849426),(1367,74962256293719262833090758),(1368,316949224232501754411876810784),(1369,1950129011422593056),(1370,2941275),(1371,264950604278852041718247383122),(1372,12618090910408166268950),(1373,86321931640974),(1374,7158129430351393734795),(1375,2028466291749552949036331521163270),(1376,247615514129584100224161562642),(1377,1666466560019808338),(1378,2271889873848535090615370251567138),(1379,34760602292582301121052759),(1380,10067517575),(1381,118761684885527),(1382,188431),(1383,1261591),(1384,221207),(1385,118207567044679),(1386,136904298954965),(1387,1612345848116297815),(1388,66498742345067553988214924),(1389,968356393055805575),(1390,128457260727661745998151750),(1391,98967590600818),(1392,12618090910408166268998),(1393,13318999609771288756258),(1394,3579078226248215167005),(1395,127008761258150),(1396,1855553418979311648),(1397,12349530259),(1398,8892357587952868163778),(1399,12618036868861905264662),(1400,8892357587952868188354),(1401,118761685926041),(1402,14430118089),(1403,1026942224498704541),(1404,10066550799),(1405,79172487995407),(1406,12282183827),(1407,127008090284233),(1408,13466420430076284846086),(1409,1666466566462398514),(1410,1261583),(1411,8560329705972183711912),(1412,100616455241874),(1413,1040432129304051847),(1414,15503646855),(1415,1121523315238314134),(1416,136905572950073),(1417,123159664664662),(1418,127005942538409),(1419,9187505488733838868674),(1420,8560329705974532849858),(1421,136903694680245),(1422,136904768413877),(1423,16070165170858910993386618386117497103260125338451893719138321),(1424,972892429752672403),(1425,4722888963654916227154),(1426,111229698818183583327068231),(1427,1121521666642018498),(1428,1121526614914212056),(1429,101167352152230),(1430,132506722246864),(1431,12282175630),(1432,2974031),(1433,6491118844266153752427700827717646),(1434,4722875446808653054000),(1435,1117024664621359281),(1436,104575551798932480008347677),(1437,9150404798711757217846),(1438,873792346357121158),(1439,1558304301117038618),(1440,1121528813870317752),(1441,8264825958693344084000),(1442,14315123789751940145186),(1443,8412728729037172129949),(1444,15571148995),(1445,11806492700365566509081),(1446,14905419600110645796898),(1447,990895282651816076),(1448,819734303528853558),(1449,38689205319406831163146266),(1450,72846045714490915384860847),(1451,1085463728873414798),(1452,1085463729074946190),(1453,990887036314665105),(1454,1085463728604979342),(1455,1044962122311000233),(1456,1630361895557619754),(1457,1040428282691272873),(1458,1085497266528559277),(1459,6715258910908740976686),(1460,8265118744350733107257),(1461,1634898480936575074),(1462,9150670557827942441133),(1463,1950085030084952078),(1464,111230030386696200110424112),(1465,810742502202146832),(1466,1035946125889290383),(1467,1035946125889290374),(1468,788223404419432497),(1469,3367548648892260790728930442054176270729756678),(1470,1040432681274695830),(1471,7158124910807975280774),(1472,118207634554970),(1473,83569394008097),(1474,136903694917816),(1475,14429569159),(1476,11806492700365230940177),(1477,14429692051),(1478,5608490317826732245016),(1479,8486326528305781686406),(1480,990891434361176217),(1481,1080943079298834479),(1482,111829918476942290041921591),(1483,1878064824006098994),(1484,4722789847626051567654),(1485,11437499272096421175334),(1486,128107534688406),(1487,136129065544313701107162930590431700123682),(1488,1360113478899384337),(1489,824241204979949703),(1490,8486326528305781686415),(1491,1040455773099180175),(1492,10268844167),(1493,824243403734728790),(1494,1072111691360620170398830813226),(1495,12282110087),(1496,1121528813870399654),(1497,126457260597387),(1498,84122774093914),(1499,100615380688935),(1500,13087727702),(1501,13651113095330943262770),(1502,1121528814205796553),(1503,202317723664401),(1504,13577380161131920097297),(1505,4722789847075960176654),(1506,1008885488952279121),(1507,163425616307353245215308726278),(1508,4464621024276342235168),(1509,8412526042313250930856),(1510,98967590600762),(1511,11745304711),(1512,8707800051580771631158),(1513,12282183833),(1514,13208413754460270772311),(1515,12282282131),(1516,7969898747490334834833),(1517,1117025214175502509),(1518,14429905038),(1519,532377692250503800826799186058),(1520,3247018815225808371782),(1521,9150287705671201398812),(1522,1116976276981891161),(1523,9150634525731381903510),(1524,72846340947976033335263408),(1525,123155772055610),(1526,112443752355270242096021554),(1527,1504261105521393734),(1528,96218408665227),(1529,100952020976052764485795854),(1530,1013422628717961364),(1531,96217066496016),(1532,968374534997622918),(1533,968374534997680271),(1534,8486321992267675230262),(1535,15100256345),(1536,503637843795665278203456558679590902759458),(1537,8412728724089973784721),(1538,96768768532615),(1539,9187577558973266985127),(1540,72846193360509896266252482),(1541,13872496536165609562167),(1542,1121526065158389941),(1543,995412625906122888),(1544,8486475169637634564296),(1545,1117024664621359272),(1546,131957033476281),(1547,13355929156955920621615),(1548,1085497267669303441),(1549,1508732266602610702),(1550,9003074067446503940253),(1551,436900844592824345),(1552,1116976276444995642),(1553,74959009283906837427200087),(1554,7158165463545855164550),(1555,1117015863091470423),(1556,1117015867252736089),(1557,1612345848116207654),(1558,131955691233424),(1559,1103483076057931942),(1560,6752183951195412414550),(1561,972895727415115923),(1562,8597218685024632193218),(1563,1008923974476578905),(1564,1008889887065841751),(1565,96768768655499),(1566,9003092095590183960748),(1567,8486475169636828758150),(1568,8892357587951592947865),(1569,64986920929199874894807174),(1570,1121514518809747640),(1571,1080963972637270070),(1572,8412728725739174199490),(1573,38689795628729638756999200),(1574,436900844861259805),(1575,824254949143756935),(1576,18112759891526742782501747786997104674),(1577,13208386729564038815782),(1578,85771974459527),(1579,7342512083313423121744144143638577),(1580,702640713217318993),(1581,130303940485286),(1582,9187505493131415617730),(1583,96768767614991),(1584,1103483076057677966),(1585,16175112368),(1586,3800425643785635627082),(1587,614091105974070521880817033383),(1588,101167351849095),(1589,12282208403),(1590,9150666051479267508390),(1591,10537255051),(1592,11745337483),(1593,851276548451483664),(1594,11745280145),(1595,702645114417979425),(1596,15571148998),(1597,1121530463808970936),(1598,8486470648443270545554),(1599,7158165463547801387146),(1600,58639691477378641496719494),(1601,1121523862846480534),(1602,1117019159076413545),(1603,1117019159009247337),(1604,1116991675178483832),(1605,132506252288153),(1606,12618581870388051640342),(1607,126451488317511),(1608,12282126478),(1609,1117027412192166038),(1610,968375087236792473),(1611,13651113095330339184727),(1612,68917073748281861346967709),(1613,124806650757288),(1614,1026919682631073959),(1615,79172488536145),(1616,126456924520550),(1617,2292159898610742275262896285294626),(1618,136903225057464),(1619,9150404814659709632569),(1620,968375087236792467),(1621,1040432681274720431),(1622,1612345298024849446),(1623,1040449723772100783),(1624,1040455773099319471),(1625,127007955804335),(1626,11437499272096421175318),(1627,100615448510488),(1628,1819518574713471015),(1629,98967590600810),(1630,810742502202245148),(1631,75264524642109965081100456),(1632,123152483745867),(1633,13355924648408021164079),(1634,4722803383716385726496),(1635,616566986089552809718844162242),(1636,1008927826593251472),(1637,1008905284121591904),(1638,1116976276981882938),(1639,66498447197157976588845200),(1640,4464548966684519170080),(1641,792729753228730503),(1642,111829881506892948957519927),(1643,1035926881885814886),(1644,13651108582381641228307),(1645,11806492730052850343968),(1646,11437247068317056942099),(1647,544987235649716256),(1648,12322888965331752198158),(1649,16711983320),(1650,91282385702865980080119822),(1651,16644964481),(1652,1540348726412509251),(1653,7158165463547868733606),(1654,132502896590993),(1655,27203930336646697224339496),(1656,594245071879327059109264850984),(1657,1441218407722090521),(1658,827013466192358642834184208438),(1659,122407096840672632358789126),(1660,156546505898354161178027518096747805097990),(1661,1121528813870252237),(1662,13761780040724289822754),(1663,136347495292971),(1664,8523413693229155344550),(1665,8560329705974331482306),(1666,10847144907794660253719),(1667,124523824041332733221666848),(1668,10537345171),(1669,411078048925814595148352666896638757109794),(1670,1914089222441812010),(1671,10537279627),(1672,8117544790661948219532),(1673,131948911910955),(1674,827016490277817631779909394449),(1675,1121530462734844057),(1676,4722875442960160981024),(1677,109412029912708484048576559),(1678,8412728726287990104209),(1679,8412728714190879137937),(1680,132505111232685),(1681,1080947480969617441),(1682,98967590600794),(1683,1080990361923018823),(1684,7140022271286031101436025530712096),(1685,9187564041576979857602),(1686,136903694672053),(1687,8412728728487013326993),(1688,8486186877131357364311),(1689,131949046538321),(1690,79172488405073),(1691,18777373921608059924081185396179214370),(1692,15975362285431414972443),(1693,8486452642841458229398),(1694,10884029392041627942946),(1695,127008962789574),(1696,38690090848697360352739384),(1697,16443138194),(1698,8855401009271242760281),(1699,963853889651286074),(1700,118209782104209),(1701,41210936217133817416515543696430268472),(1702,10537320587),(1703,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dd65ba8c5516ed 0x25926a8c12f0f51 0x57c02e8aeb18d2 0x13c24b2c10f02b6) (w 0x70a6a9c5a90d56 0x343c3e54d5595d6 0x143c4e284ae9aaf 0x288e51184071ab3)) (q (w 0x352a610cc211041 0x31a40af4d4b9846 0x34442854c698216 0x127c57644d989b2) (w 0x21ca6adc50b1a23 0x357622b8ab906d6 0x13c26afc3d909e1 0x22946a78d6187d6))) (q (q (w 0x1a0441a4d638ed2 0x1e9c09788728d03 0x359e0df8c6c9acb 0x208641084751049) (w 0x35a6431847b0f09 0x1b2e0df89850d95 0x2a3a0f0c1e11185 0x296a547c34706aa)) (q (w 0x2f8c3d04d6b80ae 0x93c0f8831097c7 0x30e0c980c29adb 0x25a460189f9142d) (w 0x2dc443d4a1787f2 0x14545ea4b7190e6 0x219c23a888497ab 0x20844194d6f915e)))) (q (q (q (w 0xd940cf89869ae3 0x171c5db85409ae7 0x118c233840906ca 0x35d616c8964976f) (w 0x2a3e1a8834b151d 0x29a6bbc1b51875 0xf9c2784225844a 0x35ee177876e9af3)) (q (w 0x1414372869511e9 0x35fe0ba8bf69afb 0x1dd26c0c1730edd 0x35ec6a54d8382e6) (w 0x3f46bf815e9a97 0x36412e8d069b0b 0x40c6184d078c6a 0xb5c06a8b089b0f))) (q (q (w 0x2cd62a88b349b13 0x1b8a6c5c0fd18e9 0x362c3b24d8d9a1e 0xbbc3a54d8b82ea) (w 0x1b862a8868f0dc2 0x1e1447082ef1af9 0x312c3bd46e18dc2 0x29da470c68f05de)) (q (w 0xbbc3c54a778206 0x23844c085129897 0x43c61486e11a1e 0x3462370c0d909e6) (w 0x1b84081803d08ea 0x230445b8a3a8dc3 0x314245bc1610112 0x22f417682e90a4a))))) (q (q (q (q (w 0x23d431b83ed1176 0x1a3438989010e6a 0x97431a87430a26 0x1b8445b48e18aa2) (w 0x2f4c50d874a8dc3 0x1b86370817502e6 0x11f43a885cb11c9 0x18dc45d88e10a4a)) (q (w 0x7bc389873507e2 0x154412e86350e86 0x2bf435d463781b2 0x1dba31bc6e10c6e) (w 0x5cc57e88b797a6 0xf231bc6e10c6e 0x1b86235847508c6 0x238606580d31a32))) (q (q (w 0x28ee0658a770edd 0x29de09d80fd0ed5 0x31460b9816d02be 0x35f631b805d1a0e) (w 0x1e9a59ac25d1669 0x5b459a86bb0272 0x18dc68380d91afa 0x1d944f58b1e8c6f)) (q (w 0xedc47b84c51a1e 0x213c3ed8cd1146a 0x21dc31a868d1126 0x11d449088ca963f) (w 0x36458f84f30576 0x2d32465c637105e 0x50c35083390546 0x11f4240831b189a)))) (q (q (q (w 0x4ec58f87ab11ee 0x1a34449884f0fb6 0x21dc5a986350c8a 0x232c41780d90252) (w 0x2bf437142a38c6e 0x28d409c88f69197 0x248606580d30dc2 0x18dc15186e31196)) (q (w 0x1d946358d8c8547 0xa8c0b681750f56 0x3f44aa42a38c6e 0x13cc04981610cda) (w 0x87c1c646378546 0x1a8c46c862b1192 0x239417682e90862 0x154445d88bd1a82))) (q (q (w 0x179c3a187350e26 0x1742465c6350e62 0x2f7401e495599fa 0x2c7e02e8d1908ea) (w 0x28d41f683f11195 0x2c7c31b48cb99a2 0x119c6b98d888c6f 0x1dba58fc1090dc2)) (q (w 0xf458f8b359b0e 0x232c2358475090a 0x1d8258fc7430e6a 0x1e9c13483150fe2) (w 0x139c19e833919ae 0x1a3436a82d905e6 0x23e40da8ca910e6 0x102406480d50c6a)))))) (q (q (q (q (q (w 0xf408186e11b12 0x20ac68c8475118e 0xa8c2798b1f0d76 0x45418247f18c6e) (w 0x2cd4612818b031e 0x30c2463c449151e 0x232c23a84851476 0x18dc3f888e10d76)) (q (w 0x1fc60b988b68c6f 0x18dc1518afd12be 0x5b40b9876a916f 0x232e0078d850276) (w 0x23861518d851a95 0x26fe09189bf023d 0x57c0da809118ee 0x32c0628c6b059e))) (q (q (w 0x350416c88e101a2 0x18dc45b88cb08ea 0x31ac5ba48e18546 0xf439b88c701a6) (w 0x2a3e63587a69477 0x28ec47086bb02da 0x18dc45b88cb09e6 0x36146c046378546)) (q (w 0x219c6b78aee916f 0x58433686c701c6 0x2284279809311f2 0x11ac54a8d6e9197) (w 0x230447c8cd10d66 0x1b8c08281610122 0x18dc15184f31196 0x191404e81449197)))) (q (q (q (w 0xc6c31a8c4d124a 0x1e2407e8c750eca 0x21dc47b831b125a 0x4a409d882f0f56) (w 0x19163198d6c813b 0x232c04e89210dc5 0x155a04ec6370546 0x33cc5a589af0632)) (q (w 0x232e31a868d05de 0x18dc04e8d8b1a45 0x154c5cf409d8546 0x16a44bc842b0aaa) (w 0x1c4c36e83f513be 0x286c3b442a38c6a 0x215c3f1887b0546 0x144c18b83191136))) (q (q (w 0x2004457825d1066 0x1be2151c09d114a 0x274151863795fa 0xa6465142a392be) (w 0x2d4c34183f1084a 0x24942738339146a 0xc6c2648c4d025e 0x23e436a86350d1a)) (q (w 0x1096049866c8533 0x12cc515801f08b1 0x13c452f8a5308da 0xf9c68c8cc506d6) (w 0x2cc44d87e310f6 0x1b7443582a30df2 0x23e436386b30c6a 0x238604e88af114a))))) (q (q (q (q (w 0xf9c68c846b1529 0x238408488f90d66 0x27445782a30df2 0xa6409d87ae8547) (w 0x226c42b87e310f6 0x27445782a31066 0xa6409c87ae91c3 0x20cc44d88570fc6)) (q (w 0x238437c88af10f6 0x1be2151c09d0546 0x1da463588579a1e 0xa8c0b681750f5e) (w 0x11d4354409d813a 0x13243d3879d0f5a 0xd642198c3e8547 0x5fc2e3479d8842))) (q (q (w 0x22c5ab48e182fa 0x202620988088117 0x24863d686a90f4d 0x1f6419e82551219) (w 0x2ae464784568fb3 0x24b65c780e3121b 0x11d447c86c7001e 0x43c5c74a3b807a)) (q (w 0x28ee51d800f15df 0x1f7c1b883810829 0x228c55c845708aa 0x1e745bb4b1f9572) (w 0x259a59ac10f0f3b 0x131c2f38b1f01c6 0x28d466886c7119a 0x11d402588f90e86)))) (q (q (q (w 0xbb43434b1f807a 0x28ec2128b1e8d0f 0x1f863f083629477 0x2dda58fc2711aed) (w 0x2d4e08487d58faa 0x1b1c01e8afd1259 0x291c079492d91f2 0x9c1c0895d0c7a)) (q (w 0x179c5abcab915c2 0x231a5bacce907b2 0x28ec279892d16a6 0x119c69d86e0925b) (w 0x11ac23a803d021e 0x1aa436d492d925a 0x30fe23a86bb173f 0x179c1ec82bb16ad))) (q (q (w 0x2f4c3c54b578166 0x33a461f8b57148e 0x1b1c26284c707b2 0x28d446f868d0e62) (w 0x11d404e863511f2 0xcf25abca3b007a 0x6d416c8be713ce 0x2ddc06a8d891952)) (q (w 0x237c34683d90212 0x27427988c70c6a 0x24b651d892d16ae 0x32a439782d90fb1) (w 0x1b8423380d51b12 0x231c084892d08d6 0x27451d84f316ae 0x1f6617789fe8e5f))))))) (q (q (q (q (q (q (w 0xa5415682ab0c1d 0x16cc2a78ad68557 0x14542bf858510e6 0x1cd437f83d903f6) (w 0x1d0c3a088df10ea 0x11d443c882310e6 0xfcc3508cb8925b 0x155c3ad89af0a7a)) (q (w 0x15fc0f881f70116 0x171c2e18585081a 0x21bc41c827f0556 0x268439a84750f8a) (w 0x208c3a086ff0e86 0x3572045c8790a2a 0xaae47c86c701c6 0xaac167ca8d059d))) (q (q (w 0x1df414b82f30116 0x2f6c5238d2510ea 0x1cc426183b707b2 0x18d451a88df0d1a) (w 0x2c7c23a887910e6 0xf449680d90f8e 0x6d4126408b813a 0xbcc16742ab84e2)) (q (w 0x3e415580150526 0x291c10588750efa 0x1a3439883d917b6 0x21cc438863511be) (w 0x3c01e847510f2 0xf449680d90116 0x2bba167c72f013a 0x40c3ce49e796a6)))) (q (q (q (w 0x1df45f286e893ff 0x18d4346873113fe 0x232c3be46e9813a 0xb6417983b31372) (w 0xa4c23582d3146a 0xaac28a8d25176e 0x1bfc5ed820b10ea 0x1d0439887351342)) (q (w 0x1f1441c86350e86 0x424007882310e6 0x21e416789e70dd2 0x29ea155c72f013a) (w 0x43c23140d581aa 0x66413c8c62859f 0x11d459a803c84f3 0x1cbe46389228dd3))) (q (q (w 0x28d459a82a30115 0x1aec354872e8117 0x22c09d87c70db6 0x22e37482ab09e6) (w 0x13242628b750f59 0xa8e1db803d125a 0x82c67686ed1451 0x1b1c15180d917b6)) (q (w 0x237c34686dd0e62 0xf431a88f9146a 0x34c0658b768547 0x27415d81390546) (w 0x34c37080b3001e 0x22e155808b0196 0x2992151c0d316ed 0x5cc3a542ab8876))))) (q (q (q (q (w 0x3f450d86ed82ea 0x22c57e815b0fe2 0x1fc602e8c508e5f 0x1ba435d8b9f0f8d) (w 0x24843cf46e98fe2 0x1ba423a813902da 0x283c61846e98116 0x22c3f886e90e6e)) (q (w 0x14545b046e98e5e 0x57c04881348e6f 0x1fc445b80cb0272 0x22e374808b0e5e) (w 0x1d144988c7d0c85 0x1be450d808b1002 0x1d1c55c46438116 0x38c07e8c291162))) (q (q (w 0x190c212896710d6 0x22c43d84f30df2 0x105c67c442595fa 0x190e473830e882f) (w 0x1a1634986850672 0x1a4e4a3811102bd 0x2efa374c4ef10e5 0x2456d472f8aa2)) (q (w 0x251c08886930e8f 0x1fc627788768d27 0x18ba400c4ef0eb5 0x21ae308855105de) (w 0x117a45bc0df02a5 0xc12463c34b068e 0x61461282d701fa 0xb5e0c7818b0302)))) (q (q (q (w 0x2bf2465c6030bed 0x43c5bb879d01a6 0x16ca490c693128e 0x268a491c52b0a5a) (w 0x13bc411492d8a1a 0x279e69f8aae9373 0xb5c1a8834711d1 0x279a393c1870e4e)) (q (w 0x12444a249ff9212 0x28544d1850f141f 0x24b44a384491772 0x34c02e8a129477) (w 0x284a53dc15b02be 0x25c02e81bf17ae 0x122c601815b02be 0x43c51d86931346))) (q (q (w 0x285449084491772 0x1a4e3498a7a9243 0x25a348c6911629 0x248428540979a92) (w 0x27ca490c9a3128e 0x28544a3810f0d26 0xd8a349ca3b1242 0x124c248889d10b2)) (q (w 0x9a41f5886a9243 0x4c00b8a1290d7 0x5a43a549f3801a 0x28ee0868ac89427) (w 0x268c50a89f31289 0x240a496c92d14f7 0x3fc63a4a8d8506 0x5940b7874c955f)))))) (q (q (q (q (q (w 0x284e509876a9593 0x2b5e3b2816f0f11 0x143a277c4ef10f1 0x251c4d1892d0922) (w 0x2bc1158078925b 0x9a455140798152 0x2a8e0b78018815f 0x2b6e24783931195)) (q (w 0x205a577cbbf0ec5 0x2c6258ac753177e 0x2bd453d4b1f8ac6 0x268a53dc92d128e) (w 0x27cc50a894715e2 0x287c24a850a966b 0x151c0cf8b9a943f 0x1a34374854f0cde))) (q (q (w 0x9a4468886b0c5e 0x24b41ec861102de 0x26e43498a1d05ca 0x142c2458c031002) (w 0x251c496839f09de 0x1fc44da89f3142a 0x287c4d18a7b166a 0x13be53d89471346)) (q (w 0x142a308ca610c1d 0x251c4d184ef0926 0x21441b144ef94f6 0xac4070462f912a) (w 0x28b2349c121024a 0x2bd44a246e9868a 0x20065648a128fe3 0x21ae3ba81650f2d)))) (q (q (q (w 0x16da31ac4ef0c69 0xbc23348d198b6 0x119c1be892d8066 0x1d6a4a3c10f0cda) (w 0x5d43b149a382ea 0x1df40b2879e936b 0x27ce0b987869373 0x220a509c935168d)) (q (w 0x5bc3ae49b5936a 0x1f2a376c6ed0efe 0x6a45e14a1582e6 0xf043e84a1d89de) (w 0x1f462b78a6a8783 0x143a50fc0891299 0x343c3884a2d87fe 0x28266718a0894f7))) (q (q (w 0x35224bcc4ef12f1 0x20400c4ac998d6 0x2d4e30c887a966b 0x43c09e8bb308cd) (w 0x27cc4414947928e 0x4bc18d893693e7 0x220c3d08cc103f6 0x224054493789de)) (q (w 0x13961ab84e496af 0x1e7a5bac1690eb5 0x97419b4b9f82da 0x232627788c89767) (w 0x2ede3b081a90ea5 0x23a333c4ef0ccd 0x1a5c1b9408f8382 0x2ee624a850e86e7))))) (q (q (q (q (w 0x2f0e1bb81c10a99 0x1d0a155c4350555 0x13bc66f474389de 0x30fe0f88b609863) (w 0x34a2628c16d0f51 0x1b7246ec4ef11ba 0x13bc4d84c778c6a 0x29941558c109363)) (q (w 0x114e27784528557 0x1402282c4ef0a09 0x13bc25e450189de 0x12ee27784ba897b) (w 0x13fa281c4ef0a05 0x13bc22b44ff89de 0x1166277845888af 0x130222ac4ef08a9))) (q (q (w 0x13bc48044c189de 0xf4e27783d29203 0xf421eac4ef07a9 0x13bc1eb43d189de) (w 0x28d62778a3487af 0x277a4b1c4ef12c5 0x13bc47d49df89de 0x236e27788da91f7)) (q (w 0x1d02309c4ef0c25 0x13bc47c474189de 0x1d16277874491f3 0x1572527c4ef149d) (w 0x13bc35f455d89de 0x299e2778a668d7f 0x266a531c4ef14c5 0x13bc54a499b89de)))) (q (q (q (w 0x36627780d8952b 0x279246fc4ef11bd 0x13bc59c49e589de 0x238e27788e29673) (w 0x1b7a591c4ef1645 0x13bc53446df89de 0x307e2778c1e94d3 0x2fca472c4ef11c9)) (q (w 0x13bc3344bf389de 0x1a0e27786828cd3 0xf2263ec4ef19a1 0x13bc49243c989de) (w 0x1c76277871c924b 0x253a5ccc4ef1731 0x13bc11d494f89de 0x1cee277873a8477))) (q (q (w 0x2f22626c4ef1899 0x13bc2894bc989de 0x181627786048a27 0x35023a8c4ef0ea1) (w 0x13bc4764c8f89de 0x328e2778d5c91db 0x1a024d7c4ef135d 0x13bc045468189de)) (q (w 0x276e27789da8117 0x272486c4ef1219 0x13bc68c409d89de 0x2ac62778ab09973) (w 0xa620f7c4ef03dd 0x13bc212429989de 0x13be2c88910884b 0xf7c03e807f0829)))))))) (q (q (q (q (q (q (q (w 0xdac1d2874907ae 0x215444c8b26998b 0x2d1c56a8a1899a3 0x2b561fe88551132) (w 0x20466fc24f01b1 0xf3c4344cf380f6 0x102406c8c35049a 0x1cd419a84c104b6)) (q (w 0x1ab4357869512de 0x88c67983d30d6a 0xe944188adf025e 0x183c43c8315055e) (w 0x29842a785b105b2 0x22a42fb8a2f0bf6 0x175454281691146 0x1d9c1fe83d9128a))) (q (q (w 0x226450c849d0806 0x334456a87ad10aa 0xf3e3638456866b 0x2c7a52bca5708a9) (w 0x286256ac7f3068e 0x16ea58fc34d0a52 0x28844a64a019402 0x2c00a8011033a)) (q (w 0x295e0768a568017 0x72a668c36b19ad 0x1ec2784cf98062 0x9340f6824e99fb) (w 0xe94276886483db 0x21cc278885a9a0f 0x216c2a4880a9a33 0x87c2af454990e6)))) (q (q (q (w 0x1d1a694c5a90b4e 0x120c351402f805e 0xacc180474788fe 0x34ee1b283d48603) (w 0x34fe1d281fb0cd1 0x17ea67dc3f719f5 0x143a617c2f5185e 0xa4c6544d418cc2)) (q (w 0x264608489909953 0x140c6a5c3bd0b4d 0xfb61f686dd0e26 0x17f42fd856d0f65) (w 0xf6c26385028f67 0x2e765ce83ac9abb 0x14126b6c1e30185 0x74411f4d7387ce))) (q (q (w 0x35f62c88b649aef 0x29026c0c5d51509 0x1f526c2ca91045a 0x7ec45a47d58012) (w 0x157e0ec855e916b 0x2cca6bbcd771a15 0x1b6a599c6950cd6 0x2ea46c3c15b0272)) (q (w 0xc5c19b4d8b94aa 0x7e4313818905b6 0x9040d081a703e6 0x363634a866b0486) (w 0x1d9a63bcc7709fd 0x5b43d681751b16 0x1b6a6c7c1730f16 0x364607b80fb1a1e))))) (q (q (q (q (w 0x1e2c3d687671b1e 0x363e0b9816d02ea 0x31de30b847518ed 0x364e07d80f70db5) (w 0x228a0a4c1490151 0xf540cf85370a96 0x97c57d82431782 0x24c5ac4d958ece)) (q (w 0x142c4c5812096b3 0x5a451687669b2f 0x137c4a287ad094a 0x363c44388551132) (w 0x362e6c88d8a9b33 0x34ba55ec00f1579 0x363c44388551132 0xf1408e4d919b32))) (q (q (w 0x36443b381690f5a 0x142c42a88991486 0x14346c788871b32 0x4766cc8d8f110e) (w 0xf542a783651b29 0x1c4c4a48931177e 0x22b457d86350e8a 0x290c45883f70c32)) (q (w 0x143428583d9094e 0x363c44388551132 0x1b6c5e787ff1b32 0x1eb408e81390276) (w 0x4766c8876702d2 0xd412581f10e75 0x32c41881290db6 0x1d9c0488c750e66)))) (q (q (q (w 0x95408e878b02de 0x284a125c32f0666 0x22b420186630cc2 0x95412587ff04ba) (w 0x363c44388551132 0x5943d6816f0ece 0x183a125c11d0f16 0x169c18a83338b0a)) (q (w 0xbbc3468713066e 0x27ec30e88b10c6a 0x22b41ec8c03087a 0x137c331850d0a16) (w 0x221c51b88551132 0x1eb40b787671b1e 0x92c08e878b02ca 0x92c0328b568497))) (q (q (w 0x34745a38507073a 0x5bc3b381650f5a 0x363c443811d0f16 0x532509c89910aa) (w 0x10fc12580650276 0x3474509850d1806 0x5bc0b287670f5a 0x363c443811d0f16)) (q (w 0x298a08ec8551132 0x25ac1ea424b83f6 0x1302509c3e70a0a 0x12ea368c5c70da2) (w 0x25443c94b57874a 0x6fc2a6495189e2 0x363e28c8b609a3b 0x26c25bcc19f16f1)))))) (q (q (q (q (q (w 0x1b1c5704d918826 0x366620984c09b2b 0x2ada381c7030af9 0x2c042c64d9b8a2a) (w 0xdbc4db8bc69603 0x149410b80bd053e 0x22ec29e8a3f00a6 0x15f42e085c70a76)) (q (w 0x1c7c39a84c116c2 0x1ab4357896f0dfe 0x332a05ec3a50a2a 0x18744424a3f8c3e) (w 0x19c44064d9d8c3e 0x20f44408883110e 0x36441ec61f10fa 0x6540cc8a3e9b3f))) (q (q (w 0x187c41f4da18336 0x369630c88329b47 0x22026d3c6191161 0x88c3074da98c3e) (w 0x18744564dab8b22 0x219c20988769b5b 0x187c4414daf8c3a 0x35f41578a3e9b63)) (q (w 0x36ce145882e9afb 0x367a489c91309a9 0x367e16c893b013e 0x36726dac61f110d) (w 0x22aa6dbcce70946 0x18646444db98c32 0x36ee30c86f89913 0x35426dec61d0c5d)))) (q (q (q (w 0x1eaa6a8c8750cea 0x187443b4dbf8c3a 0x370e30e87889b83 0x1b126e2c61d10cd) (w 0x2b1c3c9858515ba 0x1d7256ec51506d6 0x13e41a1869d07ca 0xc2c59f84c1084e)) (q (w 0x1a7c51f829717da 0x364385827304da 0x2d840fb81fb0b1a 0x1b5437f871f17de) (w 0x14ec37a86ef0d66 0x36742cc89770bba 0x13e62928515074a 0x188467b84190981))) (q (q (w 0x7dc2c687090e1a 0x1bfc5b0817b03fe 0xe9437a86ef0daa 0x106414786d08d3f) (w 0x7fc0fb8b008da3 0xc444f18b3e8deb 0x1c1431986d50623 0x1b4437a8b610e0e)) (q (w 0x10c42e049e3874a 0x103c3808a491342 0x188437a895d16c2 0x22f44f181330262) (w 0xcfc1b4836f0d3e 0x36742cc852509f2 0x10c4390469f8a2a 0x1c044d084b50fd6))))) (q (q (q (q (w 0x187c43e46f58afa 0x4cc0ff831093c7 0x1b4609886d08623 0x103c26086f50975) (w 0x1b44314872d0d46 0x14ec01483690622 0x1b5445d88bd0a7a 0x1c0438286330e6a)) (q (w 0x15bc34f857d0e0e 0x16dc2d9854f0bde 0x2c4c58b83af0b1e 0x3674235851515ba) (w 0x25dc2ee8da31b42 0x24f46da83a513c6 0xc4649d8da91b62 0x2c5c34fc39f1631))) (q (q (w 0xc442b18a910b1e 0x368c6d08d9d12ee 0x20430f875c8623 0x36c469f893c8da3) (w 0x9541ec893b0deb 0x254449e47078622 0x25dc4888da91b6a 0x24ea4f1c3d91b3a)) (q (w 0xf4c35686ff0162 0x36c41ec893d074a 0x123458989e30b0a 0x368c38389770972) (w 0xc446ce846b1b42 0x183c2f7890693c7 0xf4c5988582920f 0x36c428a83a503f6)))) (q (q (q (w 0x24446d4893d1276 0x278c20283c31b6a 0xf646ce89770e0e 0x36a2383c311072a) (w 0x2f841b2836b0fe6 0xf642358db50826 0xe944bb848d1626 0xc446d884b9127a)) (q (w 0xe7c6ce8da31b42 0x1c1e38386d10fe7 0x6dc606826d147d 0x36744bb85631222) (w 0x9c46068a3e93c7 0x36744bb85b104da 0xf4c378853c9493 0x2c06126807b033e))) (q (q (w 0x93a4eacdab13aa 0x2dac61d4b019602 0x2c040f8820b16c2 0x145449e83a513aa) (w 0x16d42a785ef1b62 0x278c6d48a49120e 0x10141e18db5073e 0xe5438380d90fe6)) (q (w 0x368c18883d9117e 0xc464bb8d9d1b42 0x1acc29e8c5f07a5 0x2d8438087050e6a) (w 0x27ec6dc47078a2a 0x1c1a3f9c311109a 0x7c45804707874a 0x1c1e1d285150e0e))))))) (q (q (q (q (q (q (w 0x27ea580c3351b4d 0xc4430c88a51092 0x20ec4fd8b529663 0xf643f98b010e0e) (w 0x2dae18883f718c6 0x3400980171b75 0x1e341458a5698bf 0x319c30c842f1036)) (q (w 0x104c5f083650a9a 0x317c4fc8a43007a 0x158c5a98da5074a 0xe7c3f98b011662) (w 0x318c2da854f16d6 0xc441fb83d908d6 0x2f841b58b3094af 0xe7c20983a51632))) (q (q (w 0x1fcc01e8b531602 0x317c644819b13f2 0xc441fb83d908d6 0xe942098c6496d7) (w 0x2b5465d8d2519ae 0x1274606803d163e 0x9c45b583350926 0x11ac52b85b104da)) (q (w 0x295e188850707b2 0x1f1c5638b491661 0x20dc0068013002e 0x11ac19a849313f6) (w 0x14b43f985ab0b0a 0x2c7e18883f714ae 0x27e42d58c5f0d3d 0x295c2968b1f18be)))) (q (q (q (w 0x25d234fc31107ee 0x1a7c5988b01158e 0x2c7c62f89f916a6 0x295c29685850fe6) (w 0x1a7e18883f708d6 0x353c12d8c1b07a5 0x15340cf86190ed2 0x2f841b2836b1662)) (q (w 0x2d4c1d289750826 0x122c24e87f3073e 0xfdc1ec846b06c2 0x2c0434f80d90806) (w 0x22745764a578622 0x158c5a44ac798be 0x2cc44a8883a963f 0x20dc00c8081163e))) (q (q (w 0x28640068013002e 0x36420183d908d6 0x2b1c1fb89210d3e 0x141e18885070c32) (w 0x141a13cc19504f1 0x1a7c13c8b0114ae 0xc4213cc3110806 0x2c62283c279138a)) (q (w 0x1a7e1b189f90736 0x1a7c4a8c4db0a19 0x248c62f85070622 0x2b744ba469f84f2) (w 0x1f841ab84911662 0x36e41cf8b530d3e 0x141c13c846b1246 0x141e62f83111602))))) (q (q (q (q (w 0x66c0ca81991911 0x20ec56e8ca08d3f 0x1fcc0068837163e 0x2c0413c846b13f6) (w 0x1f8618885070926 0x248c3f08353164d 0x9e613c83110a0e 0x205c5be85f51229)) (q (w 0x2c141e945079142 0x36f426d850d07b2 0x9e46db8ce7093a 0x22823f0c1290622) (w 0x1f8426047f38c3a 0x1b14360893112de 0x36b4209846b08aa 0x339c2498dc5074a))) (q (q (w 0x1f923f0c2790622 0x141a3eec7dd15f2 0x38c07687dd0c3a 0x11ac6d6839f0fc2) (w 0x129c6e184931b8a 0xe9413c831119ce 0x1f76601850c8a0f 0x1f744f58a8b0cd1)) (q (w 0x36f41af835309b6 0xc44673849d1b6e 0x1d94689808104f2 0xd4c1af87dd0c3a) (w 0x36dc24e8dbd09b6 0x339c28380d9074a 0x9e46e082790622 0xc4430e88a68623)))) (q (q (q (w 0x137c285427984f2 0xdec58683788623 0x14545564379871e 0x1fa21bdc4130e92) (w 0x1d3c25d4507945a 0x19a61b5841307a2 0x1d3e6ce82790a15 0x12f23f0cbef114d)) (q (w 0x24c44b783d5120a 0x56a360c6c50d82 0x48409282b11316 0x116407180ed0f12) (w 0xe646d68daf0d82 0x1d3c6e089450986 0x367444a88511b8a 0x36b2360c61d04f2))) (q (q (w 0x1abc36184591b5e 0x24646e180ed0fc2 0x1d3c6e089450d82 0x367444a88511b8a) (w 0x38409046c18c3a 0x1fcc2b48c7881c3 0x1b04362c36506d6 0x1d3c4a28ce7102e)) (q (w 0x367444a88511b8a 0x1b1467346c18c3a 0x187444a8851128a 0x1b166e28d9d0e9e) (w 0x2e4075c0eb1455 0x171425d845908e2 0x17246d78ae11b86 0x17f42fb8dad05f6)))))) (q (q (q (q (q (w 0x130c44987db04f2 0x2254428894506fe 0x36743a78dc10c3a 0x3aa3f2cce71b8a) (w 0x12f422c84710256 0x1f6c6d78ae10cd2 0x25141bf84c31126 0x370430e889510a2)) (q (w 0x36743a784df1b7e 0x1fcc6e18dad1b8a 0x1f941cb85691232 0x1abc4b7871f0d86) (w 0x1b0436287e10d5a 0x1d3c6e0894519ce 0x18746ce889510a2 0x153c6cd88a681d7))) (q (q (w 0x1d3c6e084c30c3a 0x36bc46587f31b5a 0x9e46738dc51b5a 0x20406c412b8e9e) (w 0x205c498891507ae 0x25c425d80ed0da6 0x15a4453839f074a 0x339c6d68daf0256)) (q (w 0x1d946e28dc10986 0x24646e182790a0e 0x1d3c4a280eb07b2 0x367430e889510a2) (w 0x7a401680448257 0x15a42fe83a10a96 0x4ac1b2836b0fe6 0x141c07583d91232)))) (q (q (q (w 0x1d3c4a28ce704f2 0x187444a88511b3a 0x251426b8adb1b8a 0x187442888950e9e) (w 0xb613c8ce71b3a 0x20da022c60d1401 0x30d42fb40eb918e 0x278c0e9412b950a)) (q (w 0x3746048a650ac6 0x4ac2ea86010c06 0x74e13c845f19c6 0x1a7c0f4c9350fd1) (w 0x9e44bb83a198be 0x17c40224669805a 0x338c4b98a191812 0x24ec2ea85d704f2))) (q (q (w 0x4ac5798463021e 0x1160168279118e 0x9e446386030255 0x231c1cf81d28d3f) (w 0xf4231810f04f2 0xb413c84130cd2 0xcd46da41d38812 0xb40e98da70cd3)) (q (w 0x14ec37884f083a7 0x3494111851519e6 0x16c442d887506d6 0x21cc158860f0a9e) (w 0x29842fb8a2f0256 0x17546c0844707b2 0x25cc6718c090a12 0x25142b688ca888f))))) (q (q (q (q (w 0x338c283875b088e 0x74c5a9833504f2 0x74c41d802d0812 0x17da0e9c1d3127a) (w 0x9e446544478baa 0x12e436846ad92ee 0x24ec6d885d51a7e 0x95452480d90bee)) (q (w 0x1ab42d985b507b2 0x36844bb802d04f2 0x107a356c93d1b46 0x10744a346af9822) (w 0xc9c06c8b13107a 0x16c451f87070e92 0xb646be82af07b2 0xd742ea87b30c1e))) (q (q (w 0x24ec6d880bd0d5e 0x36840e9859904f2 0x153c49e85dd1b46 0x158c6d4856f0ada) (w 0x25dc6da802d0d5a 0x1b162ea86ae8d83 0x158c36084350d5d 0xb413c86ad0ada)) (q (w 0xdbc67b46ad92ee 0x14ec45e88bb0982 0x174c39a86d50e56 0x15f439087010e0a) (w 0xa5c49d8db50a2a 0xd8c51f8da90846 0x153c2b6856f0ac6 0x17746d18da1005a)))) (q (q (q (w 0x1b066d883a512ee 0xe9428a8a030e41 0x25dc13c8db50de3 0xd8c1ba841e8e0f) (w 0x1c1c6d48d810a8a 0x163c6d886c1073e 0x9e435685850b22 0x36844bb81d3005a)) (q (w 0x2a1220fc93d1b46 0x1141bc46018c02 0xe7c69f8545160e 0x9541ec893d1b62) (w 0x28fc13680d90da2 0x175c2b185fd03c6 0x2a4425c8911150a 0x36046d1841f0c02))) (q (q (w 0x3684016827912ee 0x13e455586ee808b 0xdac55b83b70a76 0x30d405e8b130e92) (w 0x16cc2db893b0a9e 0xe946d181d304f2 0x36a46d88515127a 0x25dc20f8669008a)) (q (w 0x1d245894379805a 0x9e42a78c35017a 0x1bd205ecda91b46 0x175406c85930da2) (w 0x17dc12a8a49147e 0x24ec05e85b5181a 0x368c4bb802d04f2 0x24f40e9837907b2))))))))) (q (q (q (q (q (q (q (q (w 0x107c33480451b62 0x17f205ec02d12ee 0x25dc2ee82791b3e 0x9e405e856f0fa2) (w 0xb44bb80450b32 0x17244f68d9a817b 0x130c34f8a4f1626 0x36c41d28515017a)) (q (w 0x36a449e81d304f2 0x25dc20f8669008a 0x4ac58940bd805a 0x1c0439a853b06d6) (w 0x1c842be854f0b92 0x36c41d285150e0e 0x1146d480bd0b0a 0x368c49e841f0cd2))) (q (q (w 0x74c016827912ee 0x145438184ba808b 0x213441d8ca1074a 0x14242618945001a) (w 0x1614296856d0b56 0x4ae0268620817b 0x13041bccd651055 0x107e18883a50daa)) (q (w 0x1b4c4988cf307a5 0xf642d783790982 0xc4433185090ec2 0x16040f88b290c02) (w 0xe94378841f0e0a 0xcd430080bd0b0a 0x9e401681d3008a 0x2f45948c0886f3)))) (q (q (q (w 0x20ec19a860103a6 0x11413c802d0a5a 0x180405e844706f2 0xb40e98045066a) (w 0x2134663437984f2 0x180405e852d06f2 0xb40e98045066a 0xdec42640bd84f2)) (q (w 0x302442480eb1076 0xf642fb85c90a5e 0x180c22383350a12 0x17dc13c802d008a) (w 0x14bc50c437984f2 0x2a145a4837b9522 0xb413c844706f2 0x130205ec0bd008a))) (q (q (w 0x14541d2853b156a 0x207c426883b025e 0x212407586e706d6 0x7a40068013002e) (w 0x158c295854f0622 0x74c0228335017a 0x1141d08279005a 0x2a0a016c02d04f2)) (q (w 0x5c00c40459692 0x2b2c2e240bd8026 0x9e61cf8a7c83a7 0x307419ac5d50b25) (w 0x36041bd43798b22 0x18d4574437b950a 0x20ac4a788028743 0x104c25e441f99ca))))) (q (q (q (q (w 0x13e62098458888f 0xb441287bf0f41 0x16ae0858b088b27 0x4bc4ce45af8012) (w 0x19a64cc87448c03 0x1d141d089990bc9 0x1a7e36384588bcb 0xf4a356c25d0741)) (q (w 0x2e5c3a046c19a0e 0x1b4e01688c88da3 0x184a377c9310e89 0x282c3a246f19566) (w 0x1c0661682b48deb 0x1c0e6458b471ab5 0x16e2382c68d11e9 0x35c0a647078ace))) (q (q (w 0xd641ca80e08e43 0x17dc18085fc81c3 0x1d3e4e987448603 0x1ece1278cf90499) (w 0x1f8669785a31289 0x18d23f2c081129d 0x15945f447e9805a 0x2b122b2c94509ae)) (q (w 0xaf414447f383ae 0x9542a788ce8513 0x236a15ec5b70b66 0xe9437a483785ca) (w 0x20f620987908deb 0x1a8a45dc80b102a 0x1d2245ec46d08e6 0x1cc452348cf8dde)))) (q (q (q (w 0xf74351493b8d1a 0x186c50943dd87c6 0x94c4eb81ca87c7 0x5a418d86d2927b) (w 0xf3e1e788f8928f 0xeec0ad496f86d6 0x25d6544815a92e3 0x114a4bbc095170d)) (q (w 0x6ac2a04415882a 0x9541d041ab8a36 0x1d3e3a785828a37 0x90a4c5c2e11065) (w 0x16444c946678cce 0xa2c53149938322 0x8fe12e823e933b 0x3b422b86311969))) (q (q (w 0x48c1ce89f0938b 0x22fc33049d7823e 0x278e4d085c28cc3 0x22024f6cb6f0c25) (w 0x11dc3a5498d931a 0x2d1c51b851c93e3 0x13e61b584f88a3b 0x21d2334c6690b51)) (q (w 0x280e43c8a019776 0x1d663b0896f0eb1 0x2212505c02d11f1 0x104c5014a139a8a) (w 0x1b1c65145c58b8a 0x17ec21b84209407 0x12745c244219542 0x23045e28884945f)))))) (q (q (q (q (q (w 0x1c03380a6947f 0x21b46c8885c948f 0xfac1ea485d910e 0x293e1c4855e9493) (w 0x12b252bcb1f10a1 0x290421e89971432 0x10f66318c7b1682 0x11dc4cbc0ed08ad)) (q (w 0x2f2c0da88c294c3 0x150e2a18572836b 0x16e22b9c4750a01 0x9746894a7d8ade) (w 0x248624589209507 0x336a53bca77196d 0x4c55e4a918c3a 0x2ab626f850c9557))) (q (q (w 0x35ca103c20716b1 0x231c0674ab38c36 0x22e30b808a819f 0xdea1f6c61b07d9) (w 0x1864343437b963e 0x198663186608d0f 0x27d2523c191148d 0x231c53249239246)) (q (w 0x29964638c3493eb 0x340a508c0091421 0x5ec1014ab59692 0x1fce29187f28407) (w 0x7ba070c39901c1 0x231c15541ef8c2a 0x241e2c789068557 0x2ac220bc343082d)))) (q (q (q (w 0x24dc4364ab18c3e 0x85e10b88b4926f 0xaf2362c5ef0d89 0x5b414c42bd8c32) (w 0x1866016833a8533 0x323a045c5dd0115 0xbd435e48b58c2a 0x186e30d8cb88d7b)) (q (w 0xa62084c1090fa9 0x38c22a42998c3e 0x2ade09787a08fab 0x133626684cb0d41) (w 0x21ca360c6c11a31 0x216c3ad88771ac2 0x150e1c98542957b 0x2e82562c0810ec9))) (q (q (w 0x3582459c75d1166 0x1bbc3604ac78dde 0xd261df83489597 0x25fa1dfc25b0eb9) (w 0x1716368871f0b8a 0x20ca4bfcd831049 0x119256dc77505de 0xd61bb854d006a)) (q (w 0x11965af81e716c5 0x200a535cb1714d5 0xb84457498b9316 0x155c3f94add902e) (w 0x2ba61b584528aaf 0x62446c82eb0679 0x2be61e386a10d46 0x1fb621d88bf0fd9))))) (q (q (q (q (w 0x115440980ed0f09 0x5a43ae4b0195d2 0x17f2589c1350f42 0xf9c4174b1993f6) (w 0x29f61388a7c9653 0x80a598c9e91191 0xc3c18680530422 0x86e1c3821a8407)) (q (w 0x95c0f983191759 0x27841ff851c9693 0x2d6607188fa96a7 0x137c1888a2513ed) (w 0x1afe20986be93ef 0x354a5b1c2fb1a2d 0xa043074b6b8aa2 0xe5c2d883ac8503))) (q (q (w 0x165e53a85968b63 0x1de407582d90d9d 0x29cc58d8807103e 0x6743cd86db1a5a) (w 0x3400980171076 0x1b3e26184df128a 0x9f40ce851d0651 0x14ac2f8860f055e)) (q (w 0x28bc005419d83ce 0x14ac367819d1636 0x2e2b4856303ce 0x22aa0cec6b507a9) (w 0x19a228ec815139a 0x143c1ec86b5805a 0x9541bd85690c5e 0x153c28584db09ae)))) (q (q (q (w 0x16c4287422d845a 0x21a2116c191045a 0xb41d045b1891e 0x142c11688ca8d9f) (w 0x66446387f0845b 0x1ea23f8c50b0a1e 0xe941e948cb8636 0x4941588120939b)) (q (w 0x1e943cd8944824b 0x96c4a34a7589be 0x2e160fd873a96df 0x1df25c3c3af069d) (w 0x2efc3b34b9785be 0x1aa43c24ba1915a 0x1df25ddc77d0f16 0xb442d887b0fb2))) (q (q (w 0xce45488adc8fb3 0x2024450485b805a 0x219c4568877114e 0x1da43f0888895bb) (w 0x5940b4816d0f1a 0x2a6a44ec89d10b2 0xcec10a80b5053a 0x1a540a281430672)) (q (w 0xc6c39d40b58c92 0x5d43b44143825e 0x316446f41459112 0xbbc3b54215946a) (w 0x2d143398624853b 0x3372324c2db05ba 0xee42be467381de 0x74429e43b18762))))))) (q (q (q (q (q (q (w 0xf0c520453d83b2 0x5b43bf43c39222 0x5943d04a9b8ed6 0x20aa5a2ca9b02e6) (w 0x20525f0c82d0a2a 0x11d446f4be997fa 0x1d4623a875097fb 0x1432608c1fb11e1)) (q (w 0x3dc59e4c1b968e 0x31d43998ced179e 0x30d6087815a967b 0x2d84029836f0d31) (w 0xec41c08419081e 0x1f3c28a8b3f07ae 0x274c49883a5139a 0xec647c86d50e8a))) (q (q (w 0x2ec448881db197d 0x103e01688ec83b7 0x237a34ccc6704a1 0x22d20b8c3e902e2) (w 0x10cc09048ed85de 0x225c64b885e8243 0x10ce293852110de 0x1d8a2e2c5c50e81)) (q (w 0xe8242fc7611012 0x1b1c22a4c5993d2 0x313e0048c4e98bf 0x482632c269128d) (w 0x285c28741218872 0x179463e4a1799c6 0x40c5be45e584ba 0x151c0f58c6c98f3)))) (q (q (q (w 0x41408586e683d7 0x323e0808c4e9913 0x36625abcb570f51 0x1be264bc3a5025e) (w 0x2732650c13b0272 0x1d8a65cc3eb0102 0x326c5d84cbb84d2 0x126c5794c9b993a)) (q (w 0x343c621815e993b 0x34c44404c438122 0x25407d8c54998f 0x1aae3558bc098ab) (w 0x5ec0bf8b610fad 0x67c56782c89783 0x206c12a8129049a 0x1da266dc6130cf2))) (q (q (w 0x33764e181290e66 0x56c0b780f70f19 0x25404986f91192 0x339e12a8ce582ba) (w 0x336c01880930c6d 0x339c672824d049e 0x270c0f8802d19ba 0x20cc184830b0252)) (q (w 0xc2e57d89ec8613 0x16a421383851225 0x26645f78b3f0982 0x23e43a286b30daa) (w 0x1d144cc8d4b074a 0x18de47c86d5167e 0x27dc26c806f1879 0x137c2868a371806))))) (q (q (q (q (w 0xf1454c863689b3 0x13643b3840704d2 0x215444c889710a6 0x22b4279813f10f2) (w 0x14341ec8a25005a 0x312c458463789be 0x9a43b38b530fc2 0x18dc18a833b0672)) (q (w 0x47445688551132 0xcee01686130d2a 0x28ec6878b8b0db5 0x25404986da8c6f) (w 0x1e2c22088b08db7 0xe241ed85569227 0x237c15382190862 0x2d0c1d088db135e))) (q (q (w 0xb442987df0de2 0x1214177817309e6 0xcac14844318f16 0x1d1c1f088de8aaf) (w 0xc5c5a6862b0d42 0x307c378825704b2 0x131c41882df02e6 0x225c42987df098a)) (q (w 0xb0a4f6c02d0ffe 0x228c31581a90536 0x95c12c8a410d46 0x18b41ec83db04aa) (w 0x1bc4458847f0906 0x28d43a18979183e 0x225c42987df0862 0x1ffc16f86ad115a)))) (q (q (q (w 0x27b4016878b02e6 0x20c24f6c8790f16 0xfb457c89f78632 0x144c31a82e70d1a) (w 0x214c3ef825d0d5a 0x5cc01687ff112e 0x11fe242848308fe 0x1754261846b0c21)) (q (w 0xf6425c897911be 0x2b7c12a83151a42 0xbd417c833d139e 0x5cc42a889905b2) (w 0x273e01686350d1a 0x273c56f84ef0391 0x20642cc84311162 0x30aa277c78b13da))) (q (q (w 0x1bd44348561046e 0x19442c28a6b0dee 0xf8445185bb120e 0x296425c84c3098a) (w 0x22a42ea8a3511be 0x1f442fc846b073e 0x226444b88530ade 0x35743a1873510aa)) (q (w 0x166401688f91256 0x1ffc12c82551162 0x132405883228adf 0x1cf42358a351152) (w 0x15bc27782971a5a 0x274c44b87df062a 0x10c445889cf0e8a 0x23e44958d5d0b32)))))) (q (q (q (q (q (w 0x27b440c802d02e6 0x95c12a878b10f2 0x2a1a218c7ff04b2 0x1d1c51a88df098a) (w 0xce41738b4d0c56 0x1f7c12b82590862 0x18d4346889710a6 0x1ffc47c892b1aba)) (q (w 0xb443c878b02e6 0x13141f086a28863 0x35743a38a3511be 0x2322277c8f91256) (w 0xb43ff825713ee 0xb9c218833c8adf 0x18d434687df0c56 0x15bc429889709de))) (q (q (w 0x1e2c0b98879005a 0x96417583a085cf 0x186c61c847e8863 0x1ffc21882e7115a) (w 0x1e2c0b984f3005a 0x46c31d80a085cf 0x5cc0b889db11f2 0x1ffc04083e904b6)) (q (w 0x1e2c1738767005a 0x46e12d86ce8143 0x2154173cd410a19 0x100c12a80a1110e) (w 0xc2c5a9898288ff 0x20c40fd82910aae 0x18cc42a8899112e 0x15bc01684310c26)))) (q (q (q (w 0x22a417788b105be 0x284443811d0ffe 0x11fc45642918f16 0x267c35683a10ece) (w 0x184c34a811d0522 0x284443802d0ffe 0x267c3f087668143 0x2843ff88551132)) (q (w 0x47401686350d1a 0x22b449787668523 0x226412a825d04b6 0x260a185c7ff10aa) (w 0x28442a88990e06 0x2e846aa8c8488ff 0x1f845e98b2f00ba 0x22b405088551132))) (q (q (w 0x206418588c908fe 0x1d144cc88b105c2 0x47414882d9005a 0xb6442a84408617) (w 0xa46050830b0522 0x282185cd931b0d 0x180441840a19b16 0x184c05086330f5a)) (q (w 0xb412d87671152 0xb446487ff10f2 0x2844c1447f823a 0x2bec4e640a188fe) (w 0x21e414888871a6a 0x1ffc47c86b30142 0x2552050c8a9005a 0xa4644b87df0656))))) (q (q (q (q (w 0x243223fc3b911e5 0x38c6c988791872 0x18dc5a9815f10d2 0x215444c80911a1e) (w 0x2bac63f45578142 0x54a2b7c0a110aa 0x4ec03580df0c06 0x301c2ea856f001e)) (q (w 0x30c35e8adf1656 0x2843c582df1032 0x1d9c134833d0b32 0x1ae08e86350d1a) (w 0x2845e78c710615 0x2064080878a8617 0xb1a080c2e105de 0x75c2e8456f85ca))) (q (q (w 0x233410c83170c4a 0x1f7c3a18c310de2 0x1746392802d112e 0xae2300c47b132d) (w 0x1834667463785fa 0xbbc3c580db0572 0x9fc40c8b1d1162 0x36c31b460d85b2)) (q (w 0xb7c458878b0bae 0x163c306463785c2 0x2b7c31b82730b5a 0x9fc050827104da) (w 0xae42eb81268c1b 0x36e0508cab01b6 0x175c2b68af70c1d 0x36c3c582ef1162)))) (q (q (q (w 0x206416c88551132 0xc2c3c540db8c6e 0xae645882ef024f 0x206430680db163a) (w 0x2b7c4c183a10c6e 0x28412a826d04e2 0x221a06dc27f062a 0x18ac2f784ef0622)) (q (w 0x1e2c17782eb1162 0x225c42987df0616 0x29943a4886885d7 0x158c2f786c51146) (w 0x21e417585e91162 0xf64454860f0b92 0x12642db854f15ee 0x1acc42a88990b6a))) (q (q (w 0xbae3a188cd11f2 0x161445486f510f1 0x36c18c898305d6 0x298c39d83150536) (w 0x72c298851881b7 0x164462d857f19a6 0xbae45480a10b0a 0x36a0f0c19103c1)) (q (w 0x1d4443440db805a 0x1e2c3f08c95110e 0x1af445188b105de 0xb6431b88191956) (w 0x260c53183a104fe 0x9f456f890f062a 0x215444c889710a6 0x95406d88ad0142)))))))) (q (q (q (q (q (q (w 0x2814458427d805a 0x277c48085a908d6 0xb6438986dd07ea 0x221a28cc02d0742) (w 0x243c4c185190676 0x36c45688a90c6a 0x9ac3b3802d04aa 0x49a13ec27d0142)) (q (w 0xe84061881905be 0x9f40f1890f1306 0x9f612a80a1005a 0x136228cc2fb05a5) (w 0x260c2cc88551132 0x18741d082690ece 0x12cc1e8460d862a 0x36142b18ab48967))) (q (q (w 0xaa615489568c3b 0x2a5231bc16d1249 0x30e409c8869020e 0x284127830b0db6) (w 0x123a328c46b09e6 0x15741b285310f62 0x257434b83a517de 0x121424188691162)) (q (w 0x22a4185878b1872 0x214c26384c90f5a 0x1d1449884f3112e 0x237c4bc842b08d6) (w 0x21e42cc811d005a 0x1a5e18389028abb 0x36c09881330c51 0x8c32886a303e2)))) (q (q (q (w 0x2fbc41887ad0706 0x21e426384c9139a 0x47444b88530fbe 0x237c3a289310856) (w 0x22b4016811d12f2 0x21a206dc8a90aba 0xc2c61c455d86d6 0x14fc1b280cf10d2)) (q (w 0x1d0c39a84f3033e 0x22a067c46b005a 0x119c5be82d50072 0xe8440c82d90206) (w 0x95423580a11862 0x1e2c23a886901b6 0x47401688df090a 0x173c56f46299162))) (q (q (w 0x17f42a781e70b52 0xb6412a80a11636 0x36c12a86290742 0x1c4c08e88df08d6) (w 0x34d206dc02d0c6a 0x344063815300de 0x259a0a9c197052a 0x183c2d68c251556)) (q (w 0x175c58e86bd0526 0x313c169815315be 0x284061885516fa 0x93c51886da8527) (w 0x1bd445681f10b5a 0x153c2c288790b4a 0x2b7c2eb8b1d0c1e 0x130c31a87131132))))) (q (q (q (q (w 0x22b2127c0a11152 0x4140358c25040e 0x6f442a830b0aae 0x1ae05081971656) (w 0xa4c12781531956 0x1d0c36180a10186 0xe8416c831501b6 0x23244c18a350986)) (q (w 0x49a0a9c11d005a 0x54c093c819183e 0x47401688c91306 0xe8446489830572) (w 0x21a20a9c11d005a 0x4745a184750206 0x81e06d84f509e6 0x2cac56f81bf00d5))) (q (q (w 0x81c4588d2d0186 0xc543a186c30142 0x54c23583a105b2 0x47401688c91306) (w 0x350c00780ce80d7 0x17ec59582d30a9e 0x228c2358d2d0bfa 0x22a067c0a116fa)) (q (w 0x33c4588b43191e 0x13cc050806b16fa 0x54c27a83a105b2 0xb4464898301b6) (w 0x23244c18127023a 0x22a035c11d005a 0x33e36582d5037a 0x17b455883890fe5)))) (q (q (q (w 0x14c40df8d890dc2 0x22b2093cc4f0116 0x2ac42a781538b72 0xc5c09382070bda) (w 0x2843ef83390432 0x1a343a188cd023a 0x36c1ec802d0c6a 0x49e418806b04aa)) (q (w 0x1b2c06781010115 0x954050812705b2 0xa42067c8b100d6 0x1a5c17541018b42) (w 0x16e446881e1033e 0x194c08088ad0b6e 0x28441885d1062e 0x274c3a1862d119a))) (q (q (w 0xce412a83d90e8a 0x1a3408e881905c2 0x36c01680cf0c6a 0x2502067c8b100d6) (w 0x8641c3847d054e 0x233419c89af0bd2 0x40631a868d0e86 0xf6405088d11a65)) (q (w 0x34b458b855c824f 0x16dc2c8858f036a 0x228c29f83e7115a 0x2264093819f037e) (w 0x1d0c39a80a110aa 0x49e06d83d9005a 0xf3429f819f11a1 0x228c3d981f10b02)))))) (q (q (q (q (q (w 0x16dc52085851152 0x1d0c39a80a114fa 0xf64016874513a6 0x34cc12a812701b6) (w 0x16840a9412781b6 0xf6406781270a9e 0x1ae035825501b6 0xbbc40c8c790f15)) (q (w 0x33e16c80a105c2 0x33c45884931681 0xe84035888705b2 0x954434811d005a) (w 0x165c0058570819f 0x2cda005c7f115fe 0x57a005c00b0926 0x91c4a2850b006e))) (q (q (w 0x2c2a2854706ea 0x4bc13e81f108ca 0x20c443c833b0f5a 0x2264067839f1152) (w 0x1ac443811d10aa 0x221a005c8690142 0x327a067c06b0a16 0x1d144988bef18ea)) (q (w 0x124c01b88b10c2a 0xd941ba8945019e 0xe7c42a88990a8a 0x22a4456886910f2) (w 0x36e050806b110e 0x33a093c4931825 0x226442a8aff128a 0x28400581e1024e)))) (q (q (q (w 0x1ac443886901b6 0x33c2b28af0819f 0x1ac44388551132 0x244a005c00b10d2) (w 0x215416c82e105be 0x260a067c06b110e 0x1bc4076878b0616 0x67c3098679058e)) (q (w 0x33c016800b023a 0x2c22480a11a02 0x32c440c40db873e 0x112405080db024f) (w 0x49a06dc39f0016 0x2c22480a1019e 0x95408e83a1073e 0x2512005c02d01b6))) (q (q (w 0x1ac44388551132 0x1e2c253850b0143 0xb445883a105be 0x1ac443811d1862) (w 0x1e2c076890c819f 0x2bc424f886910f2 0x2c42a88991432 0x1ac443850b08d6)) (q (w 0x321421789ae81b7 0x221c24e849f1162 0x11ac016800b00d6 0x1d9c13480ce824f) (w 0x36c45681271806 0x215444c89450a16 0x1b1c15d806b110e 0x1432067c02d11f2))))) (q (q (q (q (w 0x33c03588870142 0x33e30686f08143 0x4742d1878b05be 0x36e050806b110e) (w 0x260c093c4df1449 0x36c3b382691192 0x2840358887023a 0x1ac620888681b7)) (q (w 0x1bc20a9c89910aa 0x54c3c582df1306 0x28406d88ad023a 0x36c4568a19155a) (w 0x1ac44380a106b2 0x16c2050c89910aa 0x2c45188790e92 0x28601680a081b7))) (q (q (w 0x11ac521893b0f15 0x221c08e88551132 0x23b43c5415380d6 0x22644fd8a431162) (w 0x228c035888710aa 0xc3a103c46b0016 0x260c0978143016a 0x18cc08e88971062)) (q (w 0x1eb4050802d0c26 0x232419d8982816b 0x1ac44388a9023a 0x1ec2127c599005a) (w 0x9a43b38c03093a 0x221c42a8899049e 0x93e2cc800b00d6 0x1f843c582ef019d)))) (q (q (q (w 0x93c4588c851742 0x47442a88990b32 0x1ac44386350e26 0x2a92127c00b005a) (w 0x2fbc434836513f2 0x22b41fb88790e92 0x22a447c86b3049e 0x206401688551132)) (q (w 0x228c03588870142 0x33a050c3d90016 0xb40358887023a 0x2e843f0878a819f) (w 0x215444c855105de 0x2c451806b110e 0x1d2443c411d8b32 0x2c451849310d2))) (w 0x93e03588871152 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1892466),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,14362787926),(14,24846642993039092099235815724867576661325478240270),(21,114910240563337),(22,129),(23,14429577351),(26,8523413694331284504711),(27,14564253847),(29,123159598211216),(30,1753174),(34,1044962122311319752),(47,584376614251204040031361687691),(53,933985),(60,62871669594184056575180936),(69,1035928528602734689),(71,1040428282691068039),(75,968374536876736646),(78,74962256289190918019350625),(79,12416573609),(80,1712242),(82,118207634554904),(83,53198934853679317580349574),(87,1657395039200706577),(88,13355929156955450859567),(90,85769558130779),(94,107212048482320),(95,7890714018136336801451453955981327),(96,916177787583101432530488442964),(97,101167352111273),(103,7651336248),(106,116010826260627),(108,1425454),(109,100953275886133358919245904),(110,132506990485703),(112,63173790476715710720688274),(117,14497112150),(128,11693362435305816404981554634462951514608517791776),(132,1035946124077547667),(137,963870386017198219),(141,30789479956497),(142,1657391190977159225),(144,959382729375531144),(146,972877035583225992),(147,15101141149),(149,117570471080877648846643206),(154,85771571437601),(161,576510784042254365),(162,1117015862554853409),(164,66800826086393288456257672),(169,124528251728345815038500978),(170,74962440711598410707476620),(171,84672664182919),(184,576514084523155473),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,237499880882190),(213,886472062269703258505560317959),(215,2028374673607142817089751238328326),(216,10847144907794660253702),(217,1116992773615460380),(218,8412539555311223431340),(219,1121523315976298665),(225,8523269561548874596490),(226,8523413684433464967302),(227,8744747595568908574868),(228,8486331036855224877224),(229,1035927981128999046),(233,111833608276130740463616023),(237,75264524664630714949877934),(239,109962371203209),(240,128104917229737),(244,1085492869623120066),(245,9150666051479267647654),(246,8597218666330316988586),(247,544997684231667760),(254,2170465435547780508135207559380998),(256,10994520702001000833034),(257,52174349017582079009859655311515041832),(258,10994736881380184383498),(259,119310702755953),(260,11678351531),(261,11544125578),(262,11678343306),(266,5756032739718975914016),(267,13429720619805338624043),(269,25942769225122153660669548427196984680334556897306),(272,1026919682966642856),(274,435807186179695350994978324614),(278,1121520016770343085),(280,1121528813870096557),(285,3288653839),(287,1360149213027319846),(293,4722848400468722704410),(295,1504339179302961232),(316,136904701575337),(320,9187541521929239756985),(324,59822521210098784730594229708680224808),(330,12081062034),(332,279804675603064522010156875805),(334,702645112874147868),(337,8486470633048497086598),(340,8523229028602338467990),(341,1035949424827359432),(346,8117522241875204046988),(350,72846488431799449416040480),(359,118761685926071),(363,9150458859502760444038),(369,127558851551271),(371,1085491219214647472),(383,1121523315305160857),(384,9187523502580377649304),(388,136347495260187),(392,15101264029),(401,247606446115881701997610811420),(409,134155184078957),(410,9187582063120234160273),(420,1712331),(423,14794739153262386675778),(441,14352026303791855362054),(444,75264524502480783842451601),(445,9187564045975429062872),(446,126457260597382),(454,13577348635934797389872),(463,227),(467,247615514129579596624601300998),(470,1080992019110232232),(472,21269980674613375845249318367881609230),(473,1630361895557636173),(477,819741454247182390),(479,1008885487811043375),(480,132505983885488),(481,1121528813870227632),(483,2434136767347830231678982132613144),(484,4722848401019082522671),(485,1099002018902016177),(487,576509136654090262),(488,183623811153990),(489,183623811153934),(490,183623811121166),(491,183623408467982),(494,15053052125886106181698),(497,4169401058205423108110),(502,15200626076826045120544),(519,62129386676241),(522,465522895143708307142464802077541291606022),(523,2332724718724998253256490438705158),(525,12470404365078758055954),(527,91282385702903913231278094),(528,136903359135890),(530,74961887142624318423302241),(535,136351656902713),(536,576486593578401817),(537,24832032869),(542,616566985868110797346587410584),(544,1121520015294005401),(547,12765664863547799822362),(553,1540279456911474758),(554,1540279456911474710),(555,1540279456911376406),(556,1540278906820018198),(567,65289816507438526236926088),(575,269902968788146322503121567778),(579,75264524556531677361733805),(583,118761685942470),(588,132506990485680),(592,9187505488733100589209),(597,1117015867454570701),(600,9150593986187239162008),(601,12322843926036675690566),(604,8892357580805304238225),(605,1558296054712647754),(606,1558296054712647706),(607,7017998479299053705291418459914246),(608,1558295504352788506),(614,122407429003680743806222365),(616,123314123386407213708361757),(617,247616118703174372530829410332),(620,72543961905591943441916049),(626,123160135016604),(627,12765583798204147130397),(628,12322888965331752443921),(629,1585333595798052896),(630,12323460919185893883918),(631,1010197761372883686389249736729),(632,1504258906229702670),(636,12618090917005437362198),(639,12987084341976316444752),(640,12987084341976316444704),(641,12987084341976316379168),(642,12987084341976047943712),(643,1026944424595701905),(649,62126433886240),(651,194620672491619),(652,1121496924475826326),(653,97315369451552),(654,96723215973956401953636384),(665,1085494518957547718),(670,1612345298024603689),(673,131957033328807),(676,108207347321653600325419055),(687,297137347494716231541116469282),(688,13282196226605859799080),(690,72846304054487886520139952),(695,11437526291493953937430),(697,106390195037559124419862560),(698,136355885293748),(709,500915750973232424705161973518060919259202),(710,1639371844329504812),(713,11806925099258993901600),(717,8892393620597372199057),(725,100616455209095),(727,12282282119),(738,8486078798438089809970),(745,1675405039931916340),(748,4036587345214876296287292840751223722029154338),(749,136355885252788),(754,38690090848694060877996064),(755,1693423836756484184),(767,11843327642267988451354),(768,12618117929805699014681),(770,4722884429816101527578),(771,132506722214096),(772,1121521666641903761),(773,1121520015293997209),(776,75264635367607107359219900),(777,3539072),(780,175925887369248),(781,62128917250080),(782,9187564043226314358957),(784,14351864145614343323654),(785,38690090808156164995727385),(786,14315123789751604543522),(787,14942159955973048975366),(789,15089887040847405711394),(790,3449143),(791,1080980472493310064),(792,2810167),(793,3547451),(794,3383424),(795,576514084724932637),(796,3350799),(797,3514641),(798,3186967),(799,1085497268072161446),(800,3186971),(801,94907429023652301324623898),(802,130872714015405558066536474),(803,3514653),(804,7870322672225898957079418149060642),(805,14499591230488700059682),(806,106394622792077815088644128),(807,14794739135668052885538),(809,3187043),(810,648596970684858415),(811,3186983),(813,2150183023526277184971203076702218),(816,1085489020795371696),(817,132506252443793),(818,75264524628598619060584605),(819,576487143736918030),(820,576522881690370096),(821,3547439),(822,118209782169742),(823,3383607),(824,163354646046384696539016463816118745096239),(825,11437373171306787553299),(826,11585037196439035723823),(828,3547447),(829,614054529363309102598229131288),(831,3350841),(832,188030850195478),(833,576493741612089370),(834,1059731987519132600452870570010),(835,1441218403963764753),(836,13208332681419566800943),(837,80273610948709),(839,36574175471422334782791712),(840,127008761110697),(841,65289816381322892860866696),(842,3547457),(844,614091105974070521880817033358),(845,1812127759),(846,14647165200672710262850),(847,1932092074401251350),(848,14942313105852063088706),(849,15052993570294320398402),(850,3318099),(851,12619077197077225750535),(852,4722884453457749278807),(853,12359895052267089690641),(854,576522878468874272),(855,1035946675779821768),(856,576519582283071502),(857,3514703),(858,62129386946608),(859,3187027),(861,1035908187906162790),(862,9187559539074045223080),(863,316949224343263281998092230681),(864,1504328733740892174),(865,3449175),(867,3514711),(869,1040432681274704047),(870,130872972157213357795311663),(871,3758489632),(872,576524531696025650),(873,4026925088),(874,3514715),(875,222108463186019),(879,36574286124865180886564896),(880,945838393240854617),(881,1080944184179867760),(883,702641815480746012),(884,32040297801453765893636102),(886,123155504037921),(887,2744448),(888,70372771168288),(889,3481959),(892,1116972981198831736),(893,96768767647783),(895,3416427),(896,594277717488507509180875276428),(897,8892357587951122882713),(898,1855545172642095136),(899,1085494517749383337),(904,80273610948714),(906,13872496542763753201720),(907,1657386792527921249),(908,1657386792527863855),(909,487304290122605574901487157182466651111458),(910,4722884455657577725994),(911,3416435),(912,8117274542246364078220),(915,74962256293694518452109446),(919,1657391190909968401),(921,11745312913),(922,3449191),(923,13355960682153648021546),(924,911191878703055561616668893287),(925,576493741612023834),(926,33853944681719847509622818),(927,136351858475181),(928,3408000),(929,3440768),(930,3473536),(932,12322906983029065572432),(935,576519582752784426),(940,69521130482893446224986128),(951,684627416971264024),(968,1558304301049856026),(969,12618090917005437370455),(974,1035946121862725766),(985,8486322025807343861928),(987,819735405792378934),(989,80273610948666),(991,11806492700365767835677),(992,1116992772810154000),(993,963869287847886934),(995,80273610948698),(997,1008886590141939808),(999,576519582350270546),(1000,1121528812863414441),(1002,1540314091594899538),(1004,13873068553795116367962),(1006,8412728728488221622417),(1008,1026944423118971025),(1010,4722830383871055749137),(1012,413),(1013,112443752355270242096283730),(1014,72846340947973834647601346),(1015,9187527987483609186358),(1016,123709555400877),(1017,277330306866150144393750085666),(1018,12618009843415447429145),(1019,13761568335255637671942),(1020,75264192600716640590872729),(1021,16616688715104353167133541411229655046),(1022,9187582063123053093072),(1024,85772108693537),(1028,111829881547431942942285874),(1040,1008923972396064826),(1051,4722911482202137485337),(1054,12765664871794137030682),(1061,8590688323),(1067,9150292205975515480184),(1069,96723216235194864068059168),(1070,8265105185717323792410),(1071,916145147618989501822013947920),(1077,85772107989025),(1102,136347495178269),(1113,747783489994383623398969696294),(1114,544997684231733304),(1115,4462655056206179551408873255616652),(1116,1121523865061097589),(1117,12765966617366948659226),(1118,123314123386405015691821122),(1119,1026942225639678146),(1120,131951059804241),(1121,96768768704678),(1122,9150621011627119288416),(1123,14497276099),(1125,85769021005883),(1126,3449209),(1127,4722848424660730306640),(1129,8412692696941886718105),(1130,3383599),(1131,136349642858551),(1132,15089945614031377539106),(1133,576527280542253112),(1134,74962255937879908031365152),(1135,576514084523606048),(1136,203417369329699),(1137,4722884455657577693222),(1138,544999334170386520),(1139,100615380738099),(1140,74962256293719262832951494),(1141,136352528539703),(1143,1035907085978312785),(1144,11142297321521979711530),(1146,1441214006924009504),(1147,1080949679992873053),(1148,3506304),(1149,576491542320398358),(1150,1080949679992578107),(1151,11142315338119512449038),(1152,124523824041332732282142752),(1153,1396182408629731366),(1154,221199),(1156,119311374540934),(1157,118211527385238),(1160,1121528814205984944),(1162,1044962122311065775),(1163,1121523864993988761),(1164,123709018415257),(1165,14429659278),(1166,14429667481),(1167,972895730301067417),(1168,1013429227600052344),(1169,9150670557827942711496),(1171,6715272446999947296814),(1172,968384431072116872),(1173,3514721),(1174,118761685377159),(1176,3481935),(1177,9187577554574884929689),(1178,132506252411081),(1179,8264843959346481553455),(1180,3416379),(1181,124528251687765581851000857),(1182,8486322025257252274310),(1183,86322065752122),(1185,13208413748962376736809),(1186,1026944424931295426),(1187,32438814482449),(1188,3481903),(1189,38687840053155601924227086),(1190,64080595611984007657504902),(1191,4722830383871055749134),(1192,15101198541),(1193,96768768712843),(1195,1040432131183337622),(1196,9150593984536427307062),(1197,1117015865104793657),(1198,14315123807345938333762),(1199,11745312907),(1200,10336018579),(1201,3579082729847909646368),(1202,14429913271),(1203,96217603424395),(1204,14430003350),(1205,2892111),(1206,8302030243598126940214),(1207,576517383058546710),(1208,819741453911638070),(1209,9187564039927108223160),(1210,84672664125494),(1211,14429839495),(1212,576514084792041504),(1213,1040432130981970062),(1214,1035891143059628115),(1215,123155503333409),(1216,126454307012669),(1218,15503745190),(1219,13208413754460270542886),(1220,122105197364106410166902818),(1221,136351656132665),(1222,1035951067315855456),(1223,923333041904107668),(1224,972895731307700371),(1225,1117025214175510701),(1226,16711983288),(1228,3481969),(1229,183624683593798),(1230,4722884429266077171738),(1231,11806492698715896414225),(1232,3449203),(1233,79171347496993),(1234,833263249520951440),(1235,118761685803158),(1236,1035927975893524519),(1237,100616455241779),(1238,10537320595),(1239,576527279736946744),(1240,576511335945879578),(1241,13651108582383788974135),(1242,123154966855713),(1243,2089335797133173826439968242941962),(1244,85772108251169),(1245,10335928343),(1246,11142315338119445266446),(1247,55616786497414924738887814),(1248,136346555850807),(1249,136351119769643),(1250,284752808613717738307371589657),(1251,123324084731801904668377138),(1252,13208332681418425950255),(1253,8892393616199057277072),(1254,1504261105521393678),(1256,2028456387322249135360833805762570),(1257,3481963),(1258,2721018982980051503254203709053361803550654538),(1259,564567458592812495182448738452),(1260,11585073225236054728730),(1262,100059182391339),(1263,12987016787981636993041),(1264,9187505493131415535773),(1265,1896079222515712050),(1266,11437765008663691845682),(1267,9150666051479267909830),(1268,131953073455153),(1269,131951059410991),(1271,11476779147),(1272,5608458770086332391440),(1273,123155503726625),(1274,1035946675981140168),(1276,8412728726839155589314),(1277,9187505493132019597506),(1278,136351858401432),(1279,74962256293718162717458566),(1280,13651113095330674720818),(1281,15828342306384915390486),(1283,136903694032953),(1284,9187577558973267247304),(1285,428),(1286,120956816359563),(1287,8412728729038313152706),(1288,126456119541907),(1289,8855446079355061403737),(1290,8264798946442770391065),(1291,9187491977385200500881),(1292,8892357587952331268290),(1293,10335953035),(1294,4722830383870988599310),(1295,524948239253372990730749993094),(1296,15101264077),(1297,74962256266689966742110352),(1298,15101296841),(1299,118761684885575),(1300,79171347497041),(1301,247615514018863101733507317766),(1302,123709555286161),(1303,136904298897592),(1305,123709823754385),(1306,576514084792107040),(1308,123616539322239865447612450),(1309,14429593735),(1310,108203104088588605979025455),(1311,131956428898385),(1312,1121528813870252208),(1313,8412728726838417309849),(1314,132502963167313),(1315,6494033120253912924299),(1316,1504264402646474766),(1317,72846340898429289400500397),(1318,62871522110316104501043340),(1319,297137347494756763937762803746),(1320,900821639964467334),(1321,1585329197751697440),(1322,86321730297995),(1323,136904701403248),(1325,247605539200129040543652315146),(1326,819750800968704143),(1327,12322934004627232448586),(1328,12618009843414642122777),(1330,1049465171511795922),(1331,1012735900393173226457181380626),(1332,53332488683545),(1334,127006881923177),(1335,8486331036855090659496),(1336,819754099772031030),(1337,136903694655641),(1338,123709890822172),(1339,824243954093621272),(1340,13208413754460270772294),(1341,707145415577878634),(1343,1639371844329496620),(1344,70126220951324129169359015),(1345,131944684052523),(1346,1121530463808970968),(1348,84122774093878),(1349,15101296721),(1350,11437526324480443850790),(1351,1035928529474994204),(1352,1441214007192444960),(1353,1228827),(1354,12323397936965328486480),(1355,11806425144171730042905),(1357,1008892088638775320),(1358,13208332681419164295238),(1359,127006881423399),(1360,14564352146),(1361,5387097863744825597977),(1363,10470252679),(1364,1228815),(1365,96768768565387),(1366,15101198493),(1367,118209245290641),(1368,4464621025927824343072),(1369,1585329197751664672),(1370,1044962122311319761),(1371,8264843959346414444571),(1372,12618090910408166268950),(1373,86321931640974),(1374,100954161410922488376541198),(1375,2028466291749552949036331521163270),(1376,247615514129584100224161562642),(1377,1666466560019808338),(1378,1080943082922696719),(1379,4722875446258225520654),(1380,118209782194321),(1381,1035945570629976078),(1382,188431),(1383,1261591),(1384,221207),(1385,118207567044679),(1386,9187564043226314383574),(1387,1080947483117223969),(1388,66498742345067553988214924),(1389,136349642866745),(1390,13651671604913836523570),(1392,12618090910408166268998),(1393,13318999609771288756258),(1394,3579078226248215167005),(1395,127008761258150),(1396,1540287703315832914),(1397,12349530259),(1398,8892357587952868163778),(1399,1657403835293712488),(1400,8892357587952868188354),(1401,118761685926041),(1402,14430118089),(1403,1026942224498704541),(1406,12282183827),(1407,127008090284233),(1408,103371643899063401802555474),(1409,1666466566462398514),(1410,1261583),(1411,8560329705972183711912),(1412,100616455241874),(1413,1040432129304051847),(1414,15503646855),(1415,1121523315238314134),(1416,136905572950073),(1417,123155772473377),(1418,13577884602226021564470),(1419,9187505488733838868674),(1420,75264192587205291147804856),(1422,136904768413877),(1423,136905372786883),(1424,972892429752672403),(1425,576524531696156754),(1426,111229698818183583327068231),(1427,1121521666642018498),(1428,131947905556538),(1429,101167352152230),(1430,132506722246864),(1431,12282175630),(1432,8855220860889174868000),(1433,1072111387911986396603986739214),(1434,5387097863744825712655),(1436,12765561280206010277917),(1437,9150404798711757217846),(1438,1085474174569488529),(1439,1558304301117038618),(1440,1121528813870317752),(1442,123155772538913),(1443,8412728729037172129949),(1444,15975709130773181620269),(1445,11806492700365566509081),(1446,14905419600110645796898),(1447,990895282651816076),(1448,819734303528853558),(1449,9187505493130475708561),(1450,72846045714490915384860847),(1451,12765849511132521971740),(1452,680113916235669554),(1453,990887036314665105),(1454,1085463728604979342),(1455,1044962122311000233),(1456,1630361895557619754),(1457,1121530462734835865),(1458,1085497266528559277),(1459,6715258910908740976686),(1460,8265118744350733107257),(1461,316949224232528772160813400078),(1462,9150670557827942441133),(1463,32438747373585),(1464,111230326070596805665177648),(1465,810742502202146832),(1466,79170877267997),(1467,1035946125889290374),(1468,788223402808057895),(1469,3367548648892260790728930442054176270729756678),(1470,1040432681274695830),(1471,7158124910807975280774),(1472,118207634554970),(1473,83569394008097),(1474,4722848401019082498074),(1475,14795212040019890470978),(1476,11806492700365230940177),(1477,14429692051),(1478,5608490317826732245016),(1479,8486326528305781686406),(1480,990891434361176217),(1481,1080943079298834479),(1482,111829918476942290041921591),(1483,83568923975735),(1484,576487143736950822),(1485,11437499272096421175334),(1486,8855486620552029077654),(1487,85768417263649),(1489,824241204979949703),(1490,8486326528305781686415),(1491,1040455773099180175),(1492,10268844167),(1493,824243403734728790),(1494,1072111691360620170398830813226),(1495,12282110087),(1496,1121528813870399654),(1497,11806492730052850417711),(1498,84122774093914),(1499,8486322008206566809616),(1500,123709488234649),(1501,8486186891424404529176),(1502,1121528814205796553),(1503,202317723664401),(1504,24294154275),(1505,1040455773166362759),(1506,1008885488952279121),(1507,163425616307353245215308726278),(1508,544997681010171936),(1509,8412526042313250930856),(1510,98967590600762),(1511,11745304711),(1512,8707800051580771631158),(1513,12282183833),(1514,108203325485551235583762519),(1515,12282282131),(1516,7969898747490334834833),(1517,1117025214175502509),(1518,14429905038),(1519,532377692250503800826799186058),(1520,126451555524666),(1521,9150593952648576835612),(1522,1116976276981891161),(1523,9150634525731381903510),(1524,1035927977571672118),(1525,123155772055610),(1526,112443752355270242096021554),(1527,1504261105521393734),(1528,96218408665227),(1529,12323244746403310125070),(1530,1013422628717961364),(1531,96217066496016),(1532,968374534997622918),(1533,968374534997680271),(1534,4722911471756710117408),(1535,15100256345),(1536,503637843795665278203456558679590902759458),(1537,8412728724089973784721),(1538,96768768532615),(1540,72846193360509896266252482),(1541,13872496536165609562167),(1542,1121526065158389941),(1543,995412625906122888),(1544,91277847448039477437923375),(1546,131957033476281),(1547,13355929156955920621615),(1548,1085497267669303441),(1549,8412728721890346549405),(1550,9003074067446503940253),(1551,53330005327897),(1552,1117010365533331514),(1553,74959009283906837427200087),(1554,7158165463545855164550),(1555,1117015863091470423),(1556,1117015867252736089),(1558,131955691233424),(1559,1121515066753458342),(1560,66524144861216),(1561,972895727415115923),(1562,14429905050),(1563,1008923974476578905),(1565,96768768655499),(1567,1630397080533745755),(1569,7932973746240621781126),(1570,1121514518809747640),(1571,1080963972637270070),(1572,8412728725739174199490),(1574,53330273763357),(1575,100617059221639),(1576,85769021300769),(1577,13208386729564038815782),(1578,96217737666695),(1579,7342512083313423121744144143638577),(1580,8855220860889174835232),(1581,130303940485286),(1582,9187505493131415617730),(1583,1932092624492707862),(1584,1103483076057677966),(1585,16175112368),(1586,62126366629905),(1587,614091105974070521880817033383),(1588,12349530247),(1589,12282208403),(1590,9150666051479267508390),(1591,10537255051),(1592,11745337483),(1593,851276548451483664),(1594,11745280145),(1595,544988887400505424),(1597,1121530463808970936),(1598,544988887132012576),(1599,7158165463547801387146),(1600,58639691477378641496719494),(1601,1121523862846480534),(1603,1117019159009247337),(1604,824244503850336284),(1605,132506252288153),(1606,12618581870388051640342),(1608,12282126478),(1609,1117027412192166038),(1611,104576326629737570555617309),(1612,68917073748281861346967709),(1613,75264524642111064458494120),(1614,136903627784345),(1615,79172488536145),(1616,1116979029653635192),(1617,12618608837559453409302),(1618,136903225057464),(1619,9150404814659709632569),(1620,968375087236817043),(1622,1612345298024849446),(1623,1040449723772100783),(1624,1040455773099319471),(1625,127007955804335),(1626,11437499272096421175318),(1627,100615448510488),(1628,12322934006825852723217),(1629,79172421369905),(1630,810742502202245148),(1631,75264524642109965081100456),(1632,123152483745867),(1633,13355924648408021164079),(1634,55497439296893703018447289698463531025),(1635,8486511163792654278743),(1636,1008927826593251472),(1637,1008905284121591904),(1638,1116976276981882938),(1640,8486313016408595423303),(1641,792729753228730503),(1642,111829881506892948957519927),(1643,1035926881885814886),(1644,13651108582381641228307),(1647,96768432914478),(1648,12322888965331752198158),(1649,16711983320),(1652,1540348726412509251),(1653,7158165463547868733606),(1654,132502896590993),(1655,27203930336646697224339496),(1656,594245071879327059109264850984),(1657,96768431890447),(1658,827013466192358642834184208438),(1659,122407096840672632358789126),(1661,1121528813870391501),(1662,1504280897536057424),(1663,136347495292971),(1666,10847144907794660253719),(1668,10537345171),(1669,411078048925814595148352666896638757109794),(1670,1914089222441812010),(1671,10537279627),(1672,72846193360509896333213849),(1673,131948911910955),(1674,827016490277817631779909394449),(1675,1121530462734844057),(1677,109412029912708484048576559),(1678,1040455772025577647),(1679,8412728714190879137937),(1680,132505111232685),(1681,1080947480969617441),(1682,98967590600794),(1683,1080990361923018823),(1684,4103511361042210280158765329497078970909524002),(1685,9187564041576979857602),(1686,136903694672053),(1691,18777373921608059924081185396179214370),(1692,15975362285431414972443),(1693,183631797157902),(1694,10884029392041627942946),(1699,963853889651286074),(1700,118209782104209),(1702,10537320587),(1703,1116971880478531599),(1704,777473496689163775217479573531),(1706,1040438178900009098),(1707,8264848490437457002592),(1708,9150598488137800417432),(1710,12987084341976249245728),(1711,1504317181419773966),(1713,827018908129600988872463540271),(1714,1035913683047768091),(1715,74962256293718160435437736),(1716,8486466127797655748697),(1717,247610677356250354299502420008),(1718,100617193644201),(1719,9150666047630171045977),(1720,1117015867252219962),(1722,14429904953),(1723,411078048925822023393198867443441444667426),(1724,12322934004627232448526),(1725,5608467799828595679289),(1727,788210208736026657),(1728,1121528813870317781),(1730,1121528813870252205),(1732,116010759012502),(1734,589390329183402363656569190938310137233422),(1735,109420847483397314911625258),(1736,4722884447410435317786),(1738,15827824379233628250182),(1739,68010047157495888950247560),(1740,12765664862997775466522),(1749,1099010814994915499),(1753,1080927140004159539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f44a2839301b5 0x28bc454824f0a12 0x33c16c811d1162 0x1ac44388551132) (w 0x1acc31a87130142 0x2d2067c02d11f2 0x142443c84c309be 0x1ac443824f016b)) (q (w 0xb447c86b30142 0xd5c2c7892281b7 0x4740a980b4823b 0x33c45680db1162) (w 0x18d4050806b110e 0x221a067c00b005a 0x2d6050806b016a 0x81c1ae84db0fb9))) (q (q (w 0x221c42a8899193e 0x33e05a80cf00d6 0x284458811d02a5 0x2d4005802d0c6a) (w 0x226459380cf115a 0x284035888710aa 0xb42f086f08017 0x63407c89fc80d7)) (q (w 0x1aac52440a18416 0xa1c20885c6816b 0x1c2438586210d3a 0x75c2ce858d0e7a) (w 0xe140288023043a 0x19ac62982451732 0x1c7c3a286f30c26 0x14543a783b50e82)))) (q (q (q (w 0xd944988bee80a3 0x18541f588e90e8a 0x2bc43c440cf8b32 0x28cc3a5839f019e) (w 0x1e1c249878d13f2 0x1e0c3bc89450efa 0xe7c06740db8922 0x16240fb857e819f)) (q (w 0x29e41b486a30c56 0xa9429e85cb13a6 0x26bc47287450e6a 0x2c28a87750e86) (w 0x1db43c486150aa2 0xebc23587810eee 0x1e1c3c1877913f2 0x124c3c680db0f0a))) (q (q (w 0x122c50c811c81f3 0x1de44fc80db01f2 0x2fba06dc4930f06 0x1e0c0f440f98dde) (w 0x1f9208ec0db0ef2 0x18140054153805a 0x4a409d876b0636 0x1dd4016877302ba)) (q (w 0xb8c524420797ba 0x2524498854f0486 0x253c3c287450cd2 0x27a41f58c350ee6) (w 0x24c02e874b0ee2 0x1e24103807b0112 0x56a103c02d023a 0x1dba127c207014a))))) (q (q (q (q (w 0x2940af427d9866 0x24b413e4287840e 0x81c052824f050e 0x93e6ac820781b6) (w 0x93c1cd8b2d0f11 0xb467d8bba849f 0x1de43c1824f13f6 0x11ac3c482070ef6)) (q (w 0x2e6c37d830c849f 0x9f614586790c66 0xa1e09d81390305 0x11cc27e83a707a1) (w 0x1acc1b5896f08b2 0x12f2148c8f90d8e 0xf52149c4f7089a 0x12ec515808506da))) (q (q (w 0x11cc27e846d09ee 0x1314263895c854b 0x116405b82928573 0xa4e1b58ae9054a) (w 0x113427880850521 0x1b1c36a829309fa 0x13fa148c8f90d66 0x6ac1d342938966)) (q (w 0x194c05f83d7074a 0xf841ed84fb12ba 0x1b5449586f30526 0x102c2098a0b0e8a) (w 0x2e2c3b740bf86d6 0x2a6c0d5ca3b1a1e 0xcbc39d42938dda 0x20c0fc81331b1a)))) (q (q (q (w 0x131c1ed84fe8107 0x1dec209800a85c7 0xa9422a42938526 0x2cc35986c70daa) (w 0x38c046876f11f2 0x6ac0ad815d0ef6 0x1ccc3b887810eda 0x12ec1e684fe85d7)) (q (w 0x9c1b386210572 0x1b54152845508a6 0x20c36e86b30d8e 0x187c309863511f2) (w 0x343c30f82ea8107 0x57c3ea877a854b 0x26c436384f70356 0x1dbc046861f11f2))) (q (q (w 0xa94094813b0272 0x1bb43bf8a9b0526 0x20c09889b08527 0x97460842a58c3e) (w 0x2e6c11b830c85d7 0xa4c3be430b8516 0xdd607d80e08677 0xe1e3c480ed102d)) (q (w 0x21ea1c9c6170a09 0x1164209877d08f6 0x3b464643a188ae 0x283c57843a78efe) (w 0x251468843d183d2 0x6a208cc8b03d2 0xe6c30344598826 0x11b6228801a88cb)))))) (q (q (q (q (q (w 0x12ea24ec39f160d 0x2a042a344b38826 0xc74142830e897b 0x124c55c801a863b) (w 0xea42c144f188d6 0xb44b744f783fe 0x22ac358887a89f7 0x2a7407c4509805a)) (q (w 0x2f1c32e836f0d3a 0x1cd41d2874f0402 0xcea100c02d0e86 0x5b43cd436f81da) (w 0x155e37783d48a7b 0x155a2aec02d1765 0x321c4534557805a 0x165e56083d28ae3))) (q (q (w 0x75414582db0405 0x16760168b588407 0xcda19ec02d0679 0xb42824337805a) (w 0x140601685008a0b 0x17b22d1c02d0bd5 0xb42f445ad805a 0x169e01685a68b63)) (q (w 0x140a2d2c02d0b49 0xb427f4503805a 0xce6016833889ff 0x28d22d4c02d0b51) (w 0xb447d45cf805a 0x17a601688da8ba3 0x1d0a2f5c02d0c25 0xb43a045ed805a)))) (q (q (q (w 0x184e01687448c1b 0x1aa230ac02d0f9d 0xb45a54617805a 0x18a601688de8c3f) (w 0x1ac231ac02d1711 0xb44714651805a 0x19a60168b228cbb 0x188a34bc02d12f1)) (q (w 0xb43414623805a 0xf2601683c88d07 0x2e6234ec02d0e39 0xb442546a9805a) (w 0x179e01685e68d57 0x253a358c02d133d 0xb439d46c5805a 0x1bd6016894a8db7))) (q (q (w 0x26ba302c02d0c09 0xb404e46f7805a 0x1a160168684813b 0x2872212c02d0849) (w 0xb44d846fb805a 0x1c2e0168d5c8e13 0x34a238ec02d1b21 0xb4599473b805a)) (q (w 0x1d0e0168d8c8e83 0x267220fc02d083d 0xb43df4745805a 0x1d3e016874e8e8f) (w 0x15ca3a8c02d119d 0xb41e74573805a 0x1d660168758879f 0x1b423b3c02d10b9))))) (q (q (q (q (w 0xb456346d1805a 0x1dde0168aca8ee3 0x237210ac02d0429 0xb4598477b805a) (w 0x50e01681428f17 0x2daa378c02d0de1 0xb405747ad805a 0x92e016824a815f)) (q (w 0x1afa3d8c02d106d 0xb428e46bf805a 0x146e016851a8a3b 0x2e12218c02d0861) (w 0xb435647bf805a 0x1f3e0168c588d5b 0x17921d8c02d0761 0xb42e245e5805a))) (q (q (w 0x13be01684ee8b8b 0x18da0b8c02d02e1 0xb40804637805a 0x2d601680b48203) (w 0x1423eac02d17f9 0xb407c4051805a 0x199e016866681f3 0xa42377c02d0ddd)) (q (w 0xb405f4291805a 0xb601682e2817f 0x48a171c8fd105d 0x31e16580cd018e) (w 0x21dc43a81fb047d 0x31c14a40cd9046 0x7ec3dd40c79a5a 0x1ec02e82450e22)))) (q (q (q (w 0x183a165c15b02be 0x153c2f883c113aa 0x22044c683d9080a 0x24442db84990b6a) (w 0x3304005826d0b22 0x23145df44059106 0xdac32e88828fbf 0x22040cf8bdf007a)) (q (w 0x2df400582d501aa 0x25404987cb020a 0x9a420288848fcb 0x5416c875d0d9e) (w 0xbec17c82f50dda 0x21fc64880910fca 0x1f9631685ec880b 0x1eda3ffc2df0de1))) (q (q (w 0x9ac008481997f2 0xf64281401184de 0x9be09d896684d7 0x140412a86450dc9) (w 0x1f945cd464592c6 0x38c3f282c68dcb 0x1b3c12a8aab12ce 0x1b944354831833e)) (q (w 0x20c40af8c7101fe 0x257a418c19f0126 0x20c45f8406180c2 0x10bc36748318126) (w 0xb240cf8bf0906f 0x1dd4049828b0fca 0x38c5e182df0ede 0x17423f2c0ff020e))))))) (q (q (q (q (q (q (w 0x20c43dd884b8516 0x41c0718bc30fca 0x184c28a8d0c8fcb 0x82c03082089063) (w 0x21b423a887a80c3 0x1abe35789f490a7 0x18242ac66b0bd5 0x2ce45ab4061844e)) (q (w 0x2176233803c844f 0x1e9a434c7e90d19 0x20aa43cc7a90cba 0x1b42443c82d0cba) (w 0x18cc1428675054e 0x139c3d748978bd6 0xb842e844e79112 0x21ec40588a38516))) (q (q (w 0xf2454c8230016 0x16b4235844b08be 0x172c2048cef05da 0xa5c13f8a010b8e) (w 0x2c28a8b2b05a2 0x21b2456c36510ea 0x1b3c23584fd0a1e 0xf6445682d90b5a)) (q (w 0x314c2d48381033e 0x15442c4858714f2 0x359c4398b710a2a 0x21d41cf82551ada) (w 0x184c379899910ee 0x17b4466860d0e3e 0x93227ec00b10f6 0x30141668c3b0142)))) (q (q (q (w 0x67c61d8c808143 0x1b2c439855118a6 0x20ec27e8c050142 0x184c379887710ea) (w 0x38c454800b10f6 0x145466c89b68143 0x31b41258873009a 0xb4418b819304fe)) (q (w 0xe7c5a48bad1656 0x183438f886f1072 0x97412080cd033e 0x7ec43b80e31152) (w 0x19ac43a80a101b2 0xb36411800b0bd6 0x29e41c085cb19dd 0x7bc0d187150b0e))) (q (q (w 0x2dc418c83170a2a 0xb640f5855d10e6 0x33412e819f059a 0x21d41cf80a101b2) (w 0x17ac335869510ee 0x233430986f31332 0x208c005887b0bda 0x171c4d588a88143)) (q (w 0x119c01e844b089e 0x22d453c846b06ca 0xe7c0f588730a2a 0x184c379887710ea) (w 0x2c43d860d0e3e 0x314a0f5c2d90142 0x359c43981ef8aa2 0x2e6c40580cd01b2))))) (q (q (q (q (w 0xb640f5819f03ba 0x19ac43b8875073e 0x184c37985eb0cf2 0x7ae411800b10f6) (w 0x67c0df80cd01b1 0x112e549824a859b 0xb34405828b1205 0x21d40cf81ef10e6)) (q (w 0x17ac33c866b10ee 0x2c43d86130de6 0x230c06c44fd9046 0x6440f3844b0e2b) (w 0x7bc4398c6d0a8e 0x1bcc43b8875073e 0x202c145887b0c26 0x7ac05084fd05aa))) (q (q (w 0x21720f7c8230016 0x171c235844d06ca 0x2c28a88b514f2 0x9743fd874290bb) (w 0x92c33a80b70632 0x7842d880d90b9a 0x151c0e6854f03ce 0xafc42e887318da)) (q (w 0x22a414581ef004a 0x7ac27e82d51016 0x1bcc38f88cd0142 0x184c30685ed0c66) (w 0x2c1cf887b0bd6 0x21d443787c51072 0x112a050c82310ee 0xc5c32541eb81c6)))) (q (q (q (w 0x83c0f88659061a 0x73c461824d0362 0xa2c43787c504aa 0x14c400585eb0c66) (w 0x7be41180d9033e 0x58404880b50eb5 0xd9407181290d36 0x174a05ac87701b2)) (q (w 0x10a415380bb0fee 0x15dc0ff85c30b8e 0x169405a87450c0a 0x15342a781eb03de) (w 0xb140cf80250a8e 0x1f1441c839f1736 0x2842ee887710ea 0x26642f586790516))) (q (q (w 0x2c306871f0c26 0x2ec3fb40b59046 0x16920f5c5c717da 0x106a0f7c5a7149e) (w 0x2ec39280f10d6e 0x171c5f681eb0852 0xa840f785770b86 0x1d1430281ff03ee)) (q (w 0x1c7c30989990516 0x1f1441c8a930c1a 0x14c441185dd10ea 0x1d6a0f5c00b01c6) (w 0x38c0f5826918ea 0x26f434d824a83d7 0x21d415f81eb01b2 0x2c2f5866b0516)))))) (q (q (q (q (q (w 0x97447f41eb9046 0x17ac335824b120a 0x7c4195830c83df 0xa9e4118255049a) (w 0xc3418d81370e89 0x2fb400180010aee 0x190432b872d0362 0x16942c486250c56)) (q (w 0x7bc06c82db054e 0x67c0e885470a9e 0x14c405a81eb0592 0x21d443787c5073e) (w 0xa2c05085dd10ee 0x26642f586330cf2 0x2c306871f0c26 0x79c0f040019046))) (q (q (w 0x28f41d680d90007 0x17e42fd854f0736 0x184c37980a110ea 0x44398a010b92) (w 0x208c306871f0516 0x114401e40b58016 0x38c2a78b9d0a76 0x1144234803c826f)) (q (w 0x6c6071840906ca 0x106c58b8b870d71 0x268c4ef41d1807a 0x31d4253875b10da) (w 0x154c0e880ed0efa 0x17dc23581b10a76 0x2ec06c809f026e 0x2e6c16289a901c6)))) (q (q (q (w 0x172421480b505b2 0x21cc28a8a010b8e 0x24ac379871f0002 0x282c309860d0cf2) (w 0x2c15d828b0bd6 0x20ec437883910e2 0x284411887710ea 0x187c46c89c68003)) (q (w 0x2d4c3ad40b5867a 0x5940b7886d0f3e 0x1df405a81379706 0x17242fc82d905f6) (w 0x21bc3e288711402 0x14542ee88231076 0x4da0d8c8750016 0x4de3be883b10e2))) (q (q (w 0x274c19e8c570de1 0x3f428c41d18c26 0x103435041e1826e 0x2c6424983af007a) (w 0x109c26884d283cf 0x21b45348629076e 0x18ac33e82f103ce 0x3494107864f0312)) (q (w 0x19a406680d90186 0x2cac23585c9033e 0x74416c85fd0bf2 0x6c413f828503c2) (w 0x153c2aa8553163a 0x21bc3e2883910e2 0x2842ee88771076 0x21d428a80011016))))) (q (q (q (q (w 0x17ac33587e90d1a 0x208c005860d0e3e 0x6c60c986bc819b 0xcf435681cf035d) (w 0x1df409b820f0c3e 0xb6417c82fb1a4a 0x67c01481b11656 0x1bcc0668c530a76)) (q (w 0x1fa428a86130d1a 0x21bc3e2800b0a62 0x284411887710ea 0x1e7a014c0011016) (w 0xc6c06c8c5b183a 0x1b3c37886ad04aa 0x2b9c2f888231076 0x349416c88770a8e))) (q (q (w 0xa4439869105ea 0x202c17d8137073e 0x362066c0a10002 0xb340df88d50e0a) (w 0xb6417d8137019a 0x440580a110ee 0xb32066c02910e6 0x21cc000880b10aa)) (q (w 0xf3c01e41af8052 0x38c617846b08b6 0x153416a8b2b06ca 0xa443980cd035e) (w 0xe7c05080011016 0xa63638a0a8003 0xe7c2a6836515c2 0x2c000803d08d6)))) (q (q (q (w 0xe6c00183ac8143 0x1c8c36387928007 0x104c4158be10b82 0x17141458be8819b) (w 0x175c0668b2b0cd2 0x33600584130b92 0x129c4c680831565 0x10cc674892b1602)) (q (w 0x104c22a80ef02fe 0x26842358a0b0d8e 0xa2c56e8be90bda 0x42f689a117d2) (w 0x26da041c03d0016 0x1a742c481af8756 0xa3c1428c53182e 0x205440b881313ba))) (q (q (w 0x104c0418cd50b8e 0x33a430989d30e6a 0x11ac0008a0b0d8e 0xf42f689a10866) (w 0x28f440140838016 0x20c0e8c82d1056 0x64c59585ed0e6a 0xe6c00183ad01b2)) (q (w 0x28406685f90a9e 0x2c01e846b0002 0x2794225889e8007 0x17b431682d90516) (w 0x282c363845501c6 0x20e06c846b0016 0x1a742c4828f035d 0x225c6298c171012)))))))) (q (q (q (q (q (q (q (w 0x205c4098be913ba 0x104c0e88083102a 0x33a430989d30e6a 0x11ac0008a0b0d8e) (w 0xf42f689a10866 0x142050c0d90016 0x2fa44ee8c170a6e 0x20c40a87b51026)) (q (w 0x364005861313a6 0x7f402888308107 0x6a42aa80ef0506 0x20bc41588031012) (w 0x284041882d0f72 0x26842198ce901b2 0x115457080270bda 0x42098a0b0d8e))) (q (q (w 0x20e01e846b0016 0x852050c6171055 0x16544c68c1d026a 0x128425384a918ea) (w 0x22343c2884919ae 0x33540768b9b0a72 0x268431685f305b2 0x11540718ae10bda)) (q (w 0x2c2098a0b0d8e 0x33604f803d08d6 0x2c09ac6171025 0x14e417e87848327) (w 0x33540768b9b019a 0xb6404180a10326 0x1b1c22a8ae10c5a 0x11ac00084131416)))) (q (q (q (w 0x2c01e85ed1342 0x38c5eb8b088107 0x20c005841308aa 0xf42358a0b0d8e) (w 0xc60a85470002 0xa645474003873e 0x1f4c415810f1612 0x34da041c8471116)) (q (w 0x18a430f84c507e2 0x1a540b98a69183e 0x33640980a18bd6 0x1e1445088810106) (w 0x20ac3e9888b108e 0x124c24d846b0002 0x2d142c940838006 0x30720c9c5eb0d2a))) (q (q (w 0xbac40641af8b2a 0x209404f82f901b2 0x71c60641e19106 0x78466582af0562) (w 0xd8c0c98af7035e 0xb6441f887f110a 0xa4a0e3c5eb0cd6 0x346c45341e182e6)) (q (w 0x316c06c86ad105e 0xc54261860f0b0a 0x1b3c37885cf04aa 0x274c04181c703c2) (w 0x11ac000800b0c26 0x1234249849b092e 0xc2f98c1505b2 0x71e0f08cca8107))))) (q (q (q (q (w 0x355a0f3ca3b0f95 0x1bb40f081eb9476 0x7be0008b451716 0x2282149c4930936) (w 0x222c4238785019a 0x186c41240cd8fa6 0x2fac2e742a7905e 0x1e6405042af904a)) (q (w 0x1dac3c787950f46 0x942050c4c911ee 0xb7c12a89e517ee 0xac62f6862d183e) (w 0x2e2c15881ab0e95 0xafe3948bec8563 0x1e2428a834f0c3e 0xfcc44988a7109e))) (q (q (w 0x2c14582b113be 0x17b44d08a0b1256 0x18a41db85eb0d2a 0x423585cf098a) (w 0xac430d88168563 0x42e780cd0142 0xa2c05a40cd88d6 0x26345b4877f101a)) (q (w 0x33444287c910fa 0x1a542f689a10016 0xa4c4b282a70bd6 0x126c24985dd0106) (w 0x2032041c46b0006 0x36205ac8170c36 0x1ab40c98bc51886 0x22144418b6901f2)))) (q (q (q (w 0x2932066c1ef0002 0x1c40d78c4304f6 0x173c1ec88c10142 0xa9c06680010c52) (w 0xddc1b182d503de 0x30542f78365006e 0x151c2a6852b0ad6 0x124c2468083130a)) (q (w 0x11ac00184970936 0xa2c1254003873e 0x2ea45448970806f 0x136c25540839a1e) (w 0x336097871c8143 0x64e0b18a330ea5 0x11ac2e784c91015 0x1bc20d7c79502da))) (q (q (w 0x1254103842f0326 0x6bc406849309b6 0x64e40187950636 0x2034217816d0de1) (w 0x20444fc8b1711a6 0x200c3ca831b100e 0xd5c25841938326 0x7be3f08752835f)) (q (w 0x1b54401812f1175 0x6c3ca880b1416 0x25406c41938326 0xa4e549871c84f7) (w 0x205440580cf19e9 0x129c40d84950036 0x347c3a98703102e 0x282c3598c1b07b2)))))) (q (q (q (q (q (w 0x64c4038811094a 0xd8c1e282b4819f 0x16405180768563 0x5340a78159045e) (w 0x4a455f8d9880ef 0x9c07180e700ee 0x1b1c36a845308aa 0x10fc00d8a0b0826)) (q (w 0x203c1ae84230916 0x202c3b9846b0f6a 0x1de0c9850d019e 0x6c051c0291571) (w 0x204a073c0e3021a 0x6c30b86b514da 0xcc06c825f005e 0xf640af80950062))) (q (q (w 0x2bb440b87dd0ea6 0xeec073850d00ee 0x64c40888071016 0x143403b82b108d6) (w 0x64c4038811144a 0xc60c984df019e 0x1a8c18c8a390d9d 0x172c2e6806b0bc2)) (q (w 0x1ae3fe860e8067 0x18a41ec861b17a1 0x1de2358031101a 0x24a423080c90d25) (w 0x251426b838f0732 0x32607f88bf0622 0x25143ca81671019 0x33e403881115ee)))) (q (q (q (w 0x28b4073c1930015 0x137c3ca81630ea6 0x1dcc0678173101a 0x5a40f7880c819f) (w 0x536403881102da 0x5d44064163819e 0x7be0b1879509be 0x29545ec80d70f6d)) (q (w 0x97e6878a88845f 0x201c4088af7045e 0x3ec0a38bd8845f 0x201c57b822f02ae) (w 0x2340a4422f9022 0x194544414982ae 0x25d2032c1590152 0x5241dd80650112))) (q (q (w 0x2bdc020822f117e 0x7bc3a98811100e 0x10606781630f2a 0x196041814d0f29) (w 0x59c40680e70a0d 0x1dcc40388110f2a 0xc400540cf80ca 0x53640681498622)) (q (w 0x33c032877302e6 0x1d4c0ba814c80cb 0x39c28540cf80ca 0x33c3ca816b101a) (w 0x10602080650ea6 0xcda032c255066d 0xf6455640cf90d2 0x53655d87b681cf))))) (q (q (q (q (w 0x5664128beb0d2d 0x3620b1c3090619 0x54e12a826d02a6 0xcda0b3c4010b35) (w 0x3644e182e10616 0x18cc18686790d2a 0x20842f4416b8516 0x7be2e8828b1066)) (q (w 0xc0c091822f81c6 0xac60c882bb032e 0x1b1c3988ab90fb1 0xdbc65a86770cde) (w 0x6c158897f1852 0x1c744d142b18576 0x52c26181290ece 0x8a41158b130c1e))) (q (q (w 0x6c2c8849904ea 0x6640f482b08297 0x51c117815a8563 0x9d41148b130c1e) (w 0x65c1ac85db0932 0x9d42db422f8b22 0xd8c60e8b1307f6 0x16440cc81970bb6)) (q (w 0xbae44e87ae859b 0x1134184c28b0da1 0xbac2f481ef1042 0x8bc1668445183a) (w 0xaec00d85910562 0x20820f7c19903d2 0x153c2f586f702d6 0x36ac18a8ced0b6a)))) (q (q (q (w 0x5ae2c882750c1e 0x8be63b89371049 0x33b404780910449 0x8bc06c8b6d167a) (w 0x16dc1ec816b0986 0x307458982eb04ea 0xaec00d85910322 0x7bc2e4819903d2)) (q (w 0x21cc4be861482d7 0x2974362863f113e 0x130c0a3815d00f6 0x8a458980d90c1e) (w 0x52c12a827504da 0x7bc2e4816b0932 0x16440cc819103d2 0x183a0a3c2bb0036))) (q (q (w 0xc9c1cd83950c0e 0x65c2ba8591183a 0x28423283628297 0x2860cc88bf0876) (w 0x8a42da854f0ded 0x52c17580a10c1e 0x65c0a3846b0aea 0x5a463940a18b22)) (q (w 0xc9c1e4879b01b2 0x51e4268017062a 0x183c0b5c4c30c29 0x176c209828b028e) (w 0xd5441d884d103e 0xaec00d81970142 0x5a405e40a18b22 0x7be53a800d028f))))))) (q (q (q (q (q (q (w 0x8961fe8a190806 0x7be26d81ef06c5 0x2bca050c0a10015 0xd5446981230872) (w 0x4bc3df422f81fe 0x20ec426879b103e 0xfec5a2822f0972 0x2c4c6768b6501b2)) (q (w 0xc9c18a85910332 0x6440cb83030446 0x100c0b48018845f 0x3400980170f36) (w 0x8a411783d10b6e 0x16440cc82bb064e 0x8be53a860e8453 0xd442f481650b92))) (q (q (w 0x231c2358495023a 0x16440cc83d110b2 0x123a08ec0a10452 0xac62708af701ba) (w 0x52c15881550c1d 0x65c13a822b1626 0x291a0aac5910332 0x2bcc083818d00be)) (q (w 0x17e0cc8191032e 0x10dc64980350076 0xac60cb860f0aea 0x2c4c01a805f08c5) (w 0xac42708661086a 0x12644c9839f059a 0xd62c881551a42 0x20fc0f080ff12d1)))) (q (q (q (w 0x8a408e80351076 0x29540a240358142 0x23ac0c682e105d6 0xb84175405f806a) (w 0x834119806f0143 0x23ac2c88275167a 0x47601a88d7001e 0x4e44c789d7029d)) (q (w 0x66408e8b1301ae 0xd447588d705b2 0x4760ba87c081af 0x2ea401a82bb12b6) (w 0xd446b80d700be 0x19c4f7823280bf 0x19e2c882750112 0x3ec07b818d023a))) (q (q (w 0x256c47588d700be 0x23ac20882bb006a 0x17e01a819911ae 0x17c01a83270141) (w 0x1e5c0b68824806b 0xa9414880be80bf 0x1e3c3d187990f4e 0x3542050cb9f02da)) (q (w 0xa2c30280bf8792 0x17ac319805f0016 0xc545898ced01b2 0x4da06bc223064e) (w 0x89208ec83b0822 0x1044287850b06aa 0x5943bc4137894e 0x135c11241558f36))))) (q (q (q (q (w 0x4dc0aa8d2b164e 0x66419380d7026f 0x234c15540d7806a 0x139449b80a10036) (w 0x183a050c2bb0986 0x8cc03980a1066a 0x19c06c805f041a 0x2d143098931167a)) (q (w 0x66458982751222 0x19e2c8803501ae 0x19e033853d107d 0x9d40378c3f0465) (w 0x145430980bd13a6 0x213441f884902ea 0x1664006883b14ae 0x59a037c5910016))) (q (q (w 0x1ce2c883790ada 0x634050cbcf01b1 0x544094813b0496 0x1d44e54167969e) (w 0x16444da81670456 0x2bd400d407580e6 0x2c48885bb0b8a 0x6a0b3c5c90ada)) (q (w 0x1b44204841315e6 0x12842b685f70b92 0xa2c03a84e315ee 0x5d40b9833b0eaa) (w 0x268c00581990576 0x19c06b806f00e6 0x2bfc22c4223806a 0x59c0a988810da2)))) (q (q (q (w 0x12842b685f70b92 0xa2c03a84e315ee 0x1d7443688250dda 0x19c03780730446) (w 0x35c00581990576 0x6a033c0350b22 0x124c52b88490c2e 0x137c2858d2b08d6)) (q (w 0x2c033811d026e 0x66415d8599006a 0x17b414589e2806b 0x2134424881f0a2a) (w 0x3022033c59914ae 0x17540338a1900d6 0x66426f860f0b92 0x1be19385910016))) (q (q (w 0x20944418c111101 0x12742f586290cd6 0xf6412a826d01b2 0x11ac2f7806b1496) (w 0x175401a81910576 0x2c30785c900ce 0x2bd435740678b22 0x208c3a8882a80e7)) (q (w 0x6c2e2828b105a 0x1ce1ec82bb00e6 0x644488826d197d 0x15245ca81d080eb) (w 0x9b42a7801b01b2 0x16cc39a89a10d5e 0x1cc2f68bbd0b6e 0x17541cf806700ea)))))) (q (q (q (q (q (w 0x2c15d860f0b92 0x35e03783270b22 0x212440f867101b1 0x9b416c8843109a) (w 0x2ef42db85fb15ee 0x17740cc85990c06 0x16440058d850d56 0x6a08ec0d70986)) (q (w 0x3e43a48365091e 0x24c443688831102 0x138426186130d2e 0x4dc3018a84826f) (w 0xd415d811d07b2 0x20fa08ec0d700de 0x1b0c1d341378b9e 0x128400d85ed0b9e))) (q (q (w 0x4742358137162e 0x1bc06b84c309c6 0x1be01a81990576 0x183c26184df026d) (w 0x65c235814b0aea 0x1bc19380350b22 0x476209861481af 0x4de41d884d01d6)) (q (w 0x2bda06ec0dd0a65 0x35c0cc84c3026e 0x3762c8839f01ba 0x4de2e88af311ad) (w 0x3e20a5c0e30516 0x262c41682bd07b2 0x208a0a5c2bb0296 0x118c071814b1146)))) (q (q (q (w 0x20946b886de8297 0x1dd415e870307b2 0x104c35f83091316 0x172401a81990576) (w 0x1bc0cb85db06aa 0x164419380dd0c1e 0x11d436f41538892 0xaf41ec831110da)) (q (w 0x35c01a815305c2 0xc9c06e860f0b92 0xd940a541538b22 0xaec0a9801b08be) (w 0x10dc2e480d7006a 0x183c03781970bb6 0x52e2c8832701ba 0x4de23180e3026d))) (q (q (w 0x4dc00d84130da1 0x52c43d88330516 0x183c2e485db086e 0x16440cb82bb01ba) (w 0x35e06b806f064e 0x30c44198c111149 0x17ac34a866b0a3a 0x2f6c4c980d904aa)) (q (w 0x1bc01a82bb01ae 0x2084157406f8016 0x139c43d40d79066 0xaec12a883681bb) (w 0xf5411d8836826f 0x24c40cf854d06ca 0xc6c2ff414b8c26 0x1ea4416812f0e8e))))) (q (q (q (q (w 0x16740ad415390ea 0x9340cf86e482cf 0xc4c06c81f104da 0x54c0b38129006e) (w 0x2c145803500de 0x59c49c860c82cf 0x6a0b3c2bb085e 0x5640a5862307a2)) (q (w 0x16dc2da83d90a9e 0x16440cc81371326 0xd403782bb073e 0x59c3ba881f1066) (w 0x16dc1ec8158826f 0x207c4c584110a36 0xd42c881990576 0x19420a5c13700de))) (q (q (w 0xc6c5cd879f0476 0x17ac37886cf0cf2 0x21ec31b888882b3 0x23ac17081b30822) (w 0xd40cc82bb02b2 0x52c09b800b00de 0xdc69c85ea826f 0x56612a826d01b2)) (q (w 0x5642db83d9026d 0x4de00585910296 0xd409b89c102a5 0x181209bc00b00de) (w 0x1ea4416812f0636 0x52e005806f10ea 0x19c30785c900e5 0x1d41ae83f70782)))) (q (q (q (w 0xaec005839f026e 0x1e7a033c5910b6e 0xc3428a831b16c2 0x1d1431989d31aca) (w 0x7c414585eb0c26 0x1d403781910f66 0xaec005839f026e 0x28f2039c5910296)) (q (w 0xdc2f68d650e6a 0x16d42a7807301b2 0xe7c09b807500de 0x52c15d85910016) (w 0x35940d486a880e7 0x9b406c803703f6 0x1d4037807304aa 0x1644005839f026e))) (q (q (w 0x2fb2039c14b0576 0x18ac39486fd0512 0x52e16d82dd0c9e 0x175426b89fb0c21) (w 0x19c31b8363104a 0x12642db831507b2 0x26840a5851b0de2 0x20ac5f085ed0e6a)) (q (w 0x1e5c41387b91046 0x177403a8073103e 0x1664005839f026e 0x164410781990576) (w 0x1c6a01ac06f006a 0x2adc436406784b2 0x1ebc097887a80df 0x48c5288c0e80e7))))))))) (q (q (q (q (q (q (q (q (w 0x341416140758886 0x11d445a4137858a 0x104c30a89f282b3 0xf419d817310da) (w 0x29520b3c4df0986 0x2e2c0f341918b3a 0x5cc16f828b0322 0x64456480408323)) (q (w 0x59c19d86ed12fe 0x1db4515416789be 0x3b429185cb0976 0x17a436a80ef01e2) (w 0x104c50580a30dee 0x11ac2ee8d5906fe 0x5943d241918a1e 0x64417541b38f06))) (q (q (w 0x2d140aa8c5d085e 0x64615d803d0366 0xa4a0f3c1290e39 0x572111c0891912) (w 0x1e603c80a900b6 0x5943b781e715f9 0x2ebc03c80890446 0x300c01e81910082)) (q (w 0x5540d98507073a 0x141c4fc8801168a 0x20040d989451372 0x5545a284d709b6) (w 0x2bca03cc1670986 0x5a465e4167892a 0x2c1420f419196e6 0x364335812913d6)))) (q (q (q (w 0x230c2a585eb0e3a 0x365c0ad41e78002 0x79c01e422381ee 0x32417b81dd03c6) (w 0xe5c1c7846f06a2 0x129448c8c8b0086 0x130c0c8819503de 0x10e58984d700f2)) (q (w 0x1ec5c986c51055 0x257c0ae822701b2 0x2ad450581290daa 0x41cf84130e3a) (w 0x32401e8c8b0986 0x1041a880f7031e 0xe6409280fb01fa 0x7bc2528919072e))) (q (q (w 0x2c4c02184d70336 0x88c0c6404380f2 0x241ba40fb832e 0x68439d855c824b) (w 0x1a0421989b7105e 0xa0c145828d058e 0x1c4c36389a102fa 0x17b42e886950cf2)) (q (w 0x27ac2f587e91416 0x5f44a980d882fb 0x10439f85dd045a 0x12c07080e301fa) (w 0xb6409280fb001e 0xf64064839908de 0xdfc25289191916 0x66410781ef06a2))))) (q (q (q (q (w 0x135c03c8043032e 0x103426940439626 0x203c4098b010f26 0x205c1cf8ad5100a) (w 0x4fc23583e707c2 0xedc018880d0326 0x201c58b801b0942 0x10431485cf1022)) (q (w 0x1b0c018880d08d6 0x4c418940c98bda 0x62407981f7051e 0x205415c86a10c7a) (w 0x28c57080270702 0xbb417488d30036 0x1ed4407842f05de 0x18a44088807100a))) (q (q (w 0x17b436184c7098a 0x200c40d860d1272 0xc440685cf0192 0x9e405804108d6) (w 0x1bdc2f483890065 0x20143da880f004e 0x200c40d84c70c52 0xc440685cf0192)) (q (w 0x9e405804108d6 0xc40d780830325 0x11ac3148b51004e 0xce018880d0082) (w 0x204282896b17e5 0x20e3f3804107d2 0xc94538827700ed 0x205c1bc858f00d6)))) (q (q (q (w 0x2034403804107ce 0x64c27183570062 0x20c3a983d9004e 0x2034405803308d6) (w 0x10423586290062 0x25dc019c031101a 0x31c45c5881880d7 0x1ae019819300d6)) (q (w 0x31c45e78b670299 0x11ac03584ad0c52 0xc440681930082 0x8d4013835d06ae) (w 0x35fc3e540278066 0x112018c093012a 0x2d2019c35b0a56 0x1324066406b8082))) (q (q (w 0x1dac3bf877d0eea 0x20e0768cb480ef 0x1f2a04ac9a10bd9 0x300205ac01902ea) (w 0x14a401940c98632 0x3864f8875c8067 0x2d0454282b31935 0xc0207dc27104da)) (q (w 0xe94388412584f2 0x53617083388263 0xf8a0bec83d10f5 0x2e8c16b419386ca) (w 0x45608a8a77165e 0x21c2015c02b1b2d 0x35d42ae41978146 0x2dcc0468a1e835f)))))) (q (q (q (q (q (w 0x6cc0b7815f18d6 0xd6c0cb86f101c6 0x654422836106be 0x1f0c3c181990336) (w 0x2d8c0ca819b0332 0xb64671846b0a5e 0xc6c117408d932a 0x14b4297835b062a)) (q (w 0x65c0468898832f 0x334407c408d9052 0x2f4c09d81148367 0x4fc6358311095e) (w 0x456422836106b6 0xca406684c30c1d 0x14b429781150f4a 0x66444c87c310e2))) (q (q (w 0x20a4046819b032a 0x33643481ae811b 0xb64635826f18fd 0x9a44a380cf0f4a) (w 0x33406c8c750ebe 0x3360878197108a 0x318c12a8d75019d 0x20a40cb80cd112a)) (q (w 0x2654653408d811a 0x6640ca819b05b2 0x18145688cb4819b 0x17ac33c80cd032e) (w 0x2264414808d1022 0x16cc5aa8c62811b 0x20445e98782819b 0x1b4c145812902e6)))) (q (q (q (w 0x23443f83c90f7e 0x318c12a811581b2 0xd7c1ad80cd1122 0x336046852d0a56) (w 0x2ea42358b211299 0x1e427f8b731a1e 0x1fa434b86dd02ea 0x1e94261860707b2)) (q (w 0x33418a831b0c1e 0xd841af852f06b6 0x654422852d0a56 0x23443f81990336) (w 0x2ac2066c8290016 0x313a0cbc2e108ea 0x6be04e81118222 0x21fc2958529122a))) (q (q (w 0x2dca0f3c0cd011a 0x6540ba81c7155e 0x23443f81990336 0x23443f8a53038f) (w 0x1f0a0f7c0cd112a 0x1b7426181ef023a 0x6640cd81950fd2 0xcc1f381b283df)) (q (w 0x6640ca819b0892 0x444a808d10fe 0x329a019c891019a 0xce416c899503ce) (w 0xc540198861038e 0x1fa434681ef0c1e 0x66c0ca852d0a5e 0x2244000800b0332))))) (q (q (q (q (w 0x10643844033819a 0x6241d5862119ee 0x14540d1874f0c4a 0x151c261802119ae) (w 0x19ac0cf860f11fe 0x1aa418a83170632 0x9740fd81150bd6 0x4448803301b2)) (q (w 0x147c29785290016 0x21043e6852d0a56 0x22540cc819b032a 0x245a019c829019a) (w 0x1ab4417408d85f6 0x45634f8a0a819b 0x20ca0cac2d905a1 0xcc1b140dd81ba))) (q (q (w 0x66e01989448333 0x28620d1c03313f1 0xcc4fd41b38066 0x79e0198a42838f) (w 0x2c5a00ac0330029 0xcc57841ef8066 0x88e0198aec841f 0x1282112c033164d)) (q (w 0xcc60142278066 0x8ae0198bca8453 0x2782116c03318cd 0xcc507422f8066) (w 0x8ee0198c988467 0x12e213ac033168d 0xcc28342898066 0x7a601981e8851f)))) (q (q (q (w 0x3122148c0330e05 0xcc2b242938066 0xaae01987e0854b 0x6d2110c0330441) (w 0xcc3f641b58066 0xaf60198b528563 0x1a62166c0331935 0xcc26c42d18066)) (q (w 0xbde0198d2a85d7 0x1992184c0330c11 0xcc008430b8066 0xce01980fa8023) (w 0xf5207dc0ed0add 0xd144d943138b2e 0x45204ac0950686 0xc9641a8343067e))) (q (q (w 0x196a193c6ef07ad 0x25440e43298426 0xcfc19340958016 0x43c19243358682) (w 0xcd403d815f01c6 0x2c4204ac095100a 0x1b442e880a30b92 0x168c2e687f2864b)) (q (w 0xf6c28143358b5a 0x97412c873c867f 0xa6c3154341843a 0x1744378843104ae) (w 0x5cc16f8c1f09de 0x28cc0d1429b812a 0xd160b287468687 0xd5e3f4868d10b5))))))) (q (q (q (q (q (q (w 0x25427784310c55 0x348c3c487db1126 0xc644174359910a 0xd6418b882e86b7) (w 0xcf21acc4f306b6 0x3e41eb80990136 0x1a543098931074a 0x4ac36440998bd6)) (q (w 0x28ac24483d70982 0x32b43e9412b812a 0x218a0bfc17902fe 0x11d41c9435b998e) (w 0xd7e23b850486bb 0x13d415c838301f1 0x2544e84361812a 0xdbe17186f086c7))) (q (q (w 0x229c1bac85511fd 0x2214509817086ef 0x145445343798f12 0xe3e4e688a68703) (w 0xc4e50586b30625 0x12541ec88671552 0x132c442850b0a1a 0x1f6c05984c311ee)) (q (w 0x1eac07b88771126 0x229a1c9c9610272 0x21dc50586d5167e 0xe4e1c989610252) (w 0xd141cac8e70d05 0x1a343d582e3025e 0xb7c1a243978fd2 0x1b6c10f858c8733)))) (q (q (q (w 0x1a8409980b10e1a 0xd9c1b188a71a26 0x1fd4530802d0816 0x224c3ed88851426) (w 0x1b1c3f486dd0f12 0x219c30989d31416 0x2a7c693402d812a 0x18042d680fb06ca)) (q (w 0xaf4457847b05ca 0x5c39980d9005a 0x1cc409c87890166 0x1b1c2f586790fd2) (w 0x2e2c43388771416 0x194c6c7402d8726 0xf7c1b1895d03fe 0xd9c2058313114e))) (q (q (w 0x2ae422b845509f6 0x282c36388930fb6 0x25443b861313a6 0xc4c1ec822e83ff) (w 0x7fc23d8471115e 0x1d941bc815d00f6 0x2e2c4338387005a 0x224c3ed80b3002e)) (q (w 0x4e443b83930f12 0x31ac40b402d8576 0x4141cb402d805a 0x21dc01683930f12) (w 0x1fa4346839883ff 0xb43d583930f12 0xb641781ff102e 0xa4a07dc1a901f5))))) (q (q (q (q (w 0x2540fe41ff92a2 0xc4e04a862683fb 0x134a1b1c0950b15 0x2541a74379812a) (w 0xe1e04a86a0869f 0x1a8a1c9c09512b9 0x2543104397812a 0xe6e04a8a668733)) (q (w 0x13421cec09516f5 0x25467b43a7812a 0x1604a80048757 0x1d0a14cc0950531) (w 0x2541e343ad812a 0xf0604a88bc876f 0x13321e3c09507b9 0x25410d43cf812a))) (q (q (w 0xec604a83b08437 0x4021e8c09509dd 0x2540284101812a 0x80604a820080a3) (w 0x1eaa04ac0950571 0x13cc0f042b982d2 0xbde18582f683c3 0x1eba185ccd31185)) (q (w 0x9a43e043d5853a 0x17ac34a86d30672 0x22d456989868673 0x96c040824087bb) (w 0x314c379861287c3 0xfc616c86f087c7 0x113c1cd899b0781 0xc5c39d439b81de)))) (q (q (q (w 0x1b3c369871303b2 0x317a1f9c7e90d6a 0x1ec42e88a0b0b7e 0xb121fdc2e501da) (w 0xff617085a30b7e 0x1b8a200c46b1945 0x1e2448e813b179e 0x2cc07780e5007a)) (q (w 0xb8c18b86250732 0x2ce3ed8893105e 0x3961868053061d 0xc6437989a10295) (w 0x184c2f686cf0a2a 0x224c4538c310da6 0xe64312430f8fb6 0x32d4196830c8817))) (q (q (w 0x17b42f5862d0c66 0x26ec164440d8516 0x1d142f681290c5a 0x67c3dd828b03e2) (w 0x60c1a3854d0492 0x61c15d81c5030e 0x832124c183068e 0x61c12488071a3a)) (q (w 0x8360058183068e 0x2132028c0511061 0x2c30989d30e6e 0x1f1c10686bb03e2) (w 0xdac19341838306 0x9266d98816841b 0x157a193c0170305 0xcf455982a10716)))))) (q (q (q (q (q (w 0xe2e34686dd0c32 0x10461e181ef1509 0x2c7c1e181ef1681 0x2c7c15984108787) (w 0xaa45be42b38786 0xf0e46c83968553 0xe2a13bc2770e0d 0x10462d485a7043e)) (q (w 0x2d3420dc6cb01b1 0x1fbc092442384aa 0x7ae5c581ea886f 0x8ce14782330685) (w 0xd0e245823b0569 0xd4c224892101d5 0xd4e57a827481d7 0xdd644183751049))) (q (q (w 0x10ee2338aa108d1 0x110e3b081751101 0xbe086802f02bd 0x94412981e30441) (w 0xf5c1d28c5083c7 0x11a41b28a0b0d66 0x34c5a280ff00f6 0x3fc0af8b9f027a)) (q (w 0x1efc4414221968a 0x4a411087a10636 0x2c4c63a80d900be 0x3fc0ad8b4501fe) (w 0x2240af4221968a 0x2d1407f8b130442 0x2a222c1eb0443 0xc438880d9006e)))) (q (q (q (w 0x57c5c58129127e 0x2b24020802f02b6 0x7845c0444b8442 0x343c222844b01fe) (w 0x79402441e18442 0x1c82024c0a9015a 0x1eec4bf81e58272 0xbc5c580b4888b)) (q (w 0x78437680ff1a9a 0xd4c28540b58442 0x5bc5c641e18346 0x4c3ab896902ce) (w 0x88601784490696 0x59c48584350331 0x142c0f0880101fe 0x1d520f0c2210346))) (q (q (w 0x1b41a1434b82de 0x36c55184950276 0x13745c58511092a 0x1254400406d805e) (w 0x1b414940db8a1e 0x246a036c22101b6 0x29424a891d0056 0x63c0c5816f040e)) (q (w 0x2e2c110802f0032 0x247410787008057 0x36c26e81e081b7 0xac09d8c6f00b2) (w 0x59a015c22100da 0x56c02e813d01a6 0xac40080ff1236 0x63c181402b816a))))) (q (q (q (q (w 0x1074091803f1a92 0x8a457984390242 0x12544d38a17005e 0x1b624a850f01fe) (w 0x7fa06dcced01b1 0x2ab43734121802e 0x81c017812102ca 0x231c147412180da)) (q (w 0x22d44f386ba8247 0xd341a380171af6 0x122c0d189210c5e 0xffc091846b0926) (w 0x1b4090840307f2 0x1b601580b5005e 0x4c1fc81a3051d 0x48605a802b00da))) (q (q (w 0x12440d180690091 0x4c0178bb90a1e 0xac03681210112 0xcb4425402b816a) (w 0x9cc06c402f8c0a 0xfc1a480a88093 0x29414d87c6807f 0x5dc345815f01c6)) (q (w 0x7ec38840699716 0x1a2036c6bb0df6 0x2e2c3dd806d00f6 0x2b2403487b680db) (w 0x1a651d8d0f1716 0xf5c5c581310f8d 0x282c35981c506ca 0x364036806900f6)))) (q (q (q (w 0x2e2c68781870f6e 0xb1a034cac91476 0x307c071867916f2 0x6ac0af85eb05be) (w 0x60c0348aaf0122 0x2e2c0f58d0f0f6e 0x1e22034cac91476 0x245c2358b690c36)) (q (w 0x1b616c802b0bfa 0x2960ad80f714f5 0x29409d81390e21 0x26d40b687a91752) (w 0x1bda052c4f313e6 0x2622054c629148a 0x20b42638b9b070e 0x223c3eb85cd10ea))) (q (q (w 0x11f424085eb0cf2 0x2e6c29a8516816b 0xe9c26383230182 0x18ac35283870dd6) (w 0x74c16241218312 0x16c40eb81210506 0x1cc444787d7016a 0x19e4306871f0fd2)) (q (w 0x11f4240846b0bd6 0x2d610c847510ca 0x153c2d085b9114d 0x4861ec82550b62) (w 0x17ac33c8b9b1059 0x73c1ed81008247 0x1a5c09085df0246 0x1f5c28e86f1016a)))))))) (q (q (q (q (q (q (w 0x1cc434682bb111e 0x197205ac5dd0fd2 0x1d3a080c0210046 0x362029c05300aa) (w 0xe1c211405584da 0x48e09a880a8243 0x1862098c3191aed 0xff422a41358632)) (q (w 0x4e6466862d0d86 0x328a0b3c42f0ba1 0x48c2f680ed0d86 0x60e195820282ef) (w 0x28a20d1c6911acd 0x186c45041ab8c2e 0x1c7c1248adc838b 0x256403541d38c1a))) (q (q (w 0x45620b811483c3 0x1d420f5c1e316f9 0x22bc45288ab07ce 0x34f409b41ff90f6) (w 0x9145418242826f 0x6fc15481ea8407 0x886177834483d7 0xcd2122cd890dc1)) (q (w 0x214c605835d0712 0x21ec17087c510da 0x40c0df82448493 0x1f545f280d9007a) (w 0x21b41f3861b0bca 0x2402081c87b10ee 0x16a2122c26907ea 0x2fba136c3e70716)))) (q (q (q (w 0x14942d24293944e 0x7ec6bb429b8a46 0xc0e189865e858b 0x179219ac71304d9) (w 0x68c06c434387ce 0xc5c13381368347 0x4d419a43498632 0x347406c41358d1a)) (q (w 0xd762b9864c86a7 0x266a1c5c45d1b11 0x1c5a1dec3bd164a 0x5321ebc5230a4a) (w 0x7dc18643498692 0x95416c841a87eb 0xff63f986f687f3 0xffe0bc823f0fb5))) (q (q (w 0x1e72168c2d101b1 0x105e5bb842501a6 0x1094045812902f9 0xe1c1d3833e82fb) (w 0xcfe18f81890c56 0x3540cf82d907b9 0x4445bb879d1b12 0x13ac23e836287bb)) (q (w 0xf5c1f3861b14a6 0x222c3e982c486c7 0x2f241a442c5913e 0x204c1458c3105c2) (w 0x1a34450888b0fa6 0xd262f6862d0fd2 0xc1c2bf8a7f0e9d 0x18ac387872d17da))))) (q (q (q (q (w 0x17b44d083170632 0x7dc10e857e87af 0x75c0e783e283ef 0x145437886cf07ae) (w 0x1e9c148878483af 0x20c46b5857c843b 0x8b462985850ab2 0x20b441388c3033e)) (q (w 0x6d60da8297046a 0x176210ec8490439 0x1e3c3d1851503f6 0x11fa14bc7a90f4e) (w 0xcac1c685a9043e 0x87e2a882e905da 0xe36171878f0f46 0xf8e2b885a9114d))) (q (q (w 0x205220dc383072d 0xdba211c80b0f22 0x21ea21ac78905de 0x83221cc8a509f2) (w 0xd3c36c444b874a 0xaac3ba444d89aa 0x16a2227c81f0eaa 0x11ac1ec88b50662)) (q (w 0x154426f83110a1a 0x2d0401989a488a7 0x2ad430e8ad51482 0x2c7465f44578ac6) (w 0x290413b82cd04e6 0x3602139c5631b0a 0x9cc1448ab5091a 0x662139cb1f0ac6)))) (q (q (q (w 0xe7c48a42778baa 0x2e9c0f18b2a8513 0x116669681bf073e 0x99e16e82670679) (w 0x16da19ec2f51951 0x9cc22b445b80c2 0xe2c2a6445d873e 0x30e17c80c28717)) (q (w 0x9ca17cca650bed 0x16445384273873e 0xcc18082fd1222 0x158c01382791682) (w 0x75c0fb814a8067 0x104436943018a2a 0x2b0a208c7e90e26 0x117e4fa8a090812))) (q (q (w 0x1ea2180c301061d 0x266c1cb446183f6 0x23fc052837488cb 0xfee1fd877488df) (w 0x11fe2868a25080d 0x7f2052c0a51105 0xa34141805106e2 0x74416488870aaa)) (q (w 0x20ac3dc88270352 0x1cd4316882d1006 0x13e441140518bda 0xa601483719056) (w 0x122607886e919a9 0xcca0fcc1f90e89 0x12dc36885810b92 0x183437f84c3096a)))))) (q (q (q (q (q (w 0x33541d586d68667 0x1a5c5578a3e8917 0xa8c0ad448d8ef6 0xbe420487ea8547) (w 0xa4c060448f8bba 0x1ca424785c90cd2 0xdfc1c9834f0d6e 0x11ac21583b308be)) (q (w 0x2f841538b2914a6 0x24ac3598827105e 0x1bfc2f689a11416 0x452060c4490c1a) (w 0xe6c4cd83a90202 0x297c6bc8a5308e6 0x20bc1538b2906d6 0x24ac35988271056))) (q (q (w 0x17b439a817f1416 0x1df41728082822b 0x33340b8408390f6 0x1da2149c7750eaa) (w 0x24d413a42e5998a 0x20ca107c20f0476 0x8ee01e8c2107f6 0x3620dec1bd01b1)) (q (w 0x93406c41c18382 0x94612880d8849b 0x822138c27101b1 0x94c06c4209846a) (w 0x6fe0df80d884a7 0x362049c09301b1 0x91c06c40918122 0xe4e11a8738848f)))) (q (q (q (w 0x2e3a1cdc2350ff1 0x2dfc06c43fb846a 0x124611a8ba4891f 0x36224acbdb01b1) (w 0x2fdc06c422b8456 0x126663f80d8892f 0x362116c22d01b1 0x31d406c449d92f6)) (q (w 0x129665980d88943 0x362254c91501b1 0x33ac06c44ab995e 0xc2e18580d8895b) (w 0x32fa258c23514dd 0x27c06c44b5846a 0x72611a81c8813f 0x25a25bc2351421))) (q (q (w 0x259c06c4097846a 0x6de0db80d88973 0x362047c08f01b1 0x1ccc06c41ed83da) (w 0x42611a8108898f 0x362265caab01b1 0x2abc06c44cd92ae 0x134e5af80d889a3)) (q (w 0x1e2a26ac2351165 0x8d40ed44d7846a 0x136611a87ce83b7 0x36226dccb101b1) (w 0x315406c44dd967a 0x13965ae80d889c3 0x362273c93d01b1 0x8d425e44ef98e2))))) (q (q (q (w 0x9f613e80d8846b 0x36225ec64501b1 0x4406c44f58fca 0x101620280d88023) (w 0x362137c26f01b1 0x78c06c40318062 0x2ce05980d883c7 0x362154c2a901b1)) (q (w 0x25dc06c41af835e 0xa2614480d889fb 0x362246c48d01b1 0x116406c40c38186) (w 0xf761ee80d888b3 0x3620dac1b501b1 0x44406c41eb83d6 0xce01980d88223))) (w 0x3660068013064d 0xc92193c02b0079 0x13bc3dd43258826 0x27fc0a11a12))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,17530678889124769464139782),(5,114),(8,810745249437671470),(10,98967590600851),(12,657604719695413264),(13,14362787926),(14,24846642993039092099235815724867576661325478240270),(19,119309226369078),(20,1035891142052757526),(21,1761313),(22,16107331696),(23,4243016879569996300310),(24,1008886590476763169),(25,75264524642085771328012334),(26,16174653495),(27,4243233054552609906714),(29,123159598211216),(30,1753174),(31,7490139286385475043468),(32,12214255649),(33,995381289220464673),(34,1044962122311319752),(36,132503030603822),(40,569507428439327483624784519190),(41,58830448975883),(42,132503030833198),(47,123155771768865),(48,1941675),(50,175933739204664),(51,3991996744684384869592982791661288652735299618),(52,123159732002961),(53,1080987068085764150),(54,616566683673594429377723441176),(55,1008892084880891931),(57,1116978477548396571),(58,547234787217611050929297162374),(59,8264843990134350864408),(60,121506236358689),(65,767597783366080039295002304567),(69,1035928528602734689),(70,1121523864993980569),(71,1040428280677720110),(72,9731956782),(73,9597706286),(74,14315123814493904920648),(75,968374534997590063),(76,481935192605786129),(78,9150666050926625734753),(79,12416524334),(80,10268762158),(81,517963990832963606),(82,15033253921),(83,53198934853679317580349574),(84,72844274430684240670031904),(87,202317723697169),(88,13355929156955450859567),(89,39879111654468394394336423746058928134),(90,299616250035522588836666728480),(94,107212048482320),(95,94906432494147804185616411),(96,41377089716630508794824012261551980576),(97,136901479964718),(99,9187451426844196528281),(100,4125801216374089959042716460785138797541392418),(102,1080895800164605984),(103,4026990640),(106,116010826260627),(107,9150593984534682222624),(108,1597611),(109,132502560841774),(110,12766263914870369878098),(112,8264825971336050040848),(114,1414163272303001611),(115,15100780625),(117,123709488128120),(124,58829979648070),(125,93696215596118192817561625),(128,517972787932028935),(129,74962256293717060923113504),(132,1035946124077326383),(136,118209782013998),(137,963870386017198219),(138,39881505382388214236516132190134132768),(141,30789479956497),(142,517972787194454103),(144,38385190794772798360790299043072188450),(145,8486321992266400063542),(146,9187523510828996673688),(147,15101141149),(149,2121223767992764310939437550431490912765405526086788464646),(152,3367551376800415157656411500290138221190660130),(154,8356649896469834682718156923093024),(155,421967084667289578646179748031015021772834),(156,127243907144467899847467030),(161,50031738830877),(162,1117015862554853409),(163,878281101167304733),(164,123707273224246),(165,4126125166018348756271647798104106132606124066),(166,1441218405239021600),(169,5755902123232402530336),(170,107212853936161),(171,84672664182919),(172,4464621029226963460152),(177,94909826965273894745161755),(179,9150404799258694139926),(181,121503216263250),(184,53332219731985),(187,8486321992266400063513),(190,7018327810642950255019833319759959),(191,196828017123363),(192,873790146729820294),(193,6368961373795883984928796530057262),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(200,6641602578040793202721),(201,7342313101426514198542),(202,100617260679225),(203,4464621025927757226016),(204,116561924391106),(205,123709890822338),(206,237499880882190),(209,9150666051479267631150),(213,43525572721187697325695057),(215,74962256289208513493475374),(216,1121528264047124661),(217,1085491219483205826),(218,270913263334214616653508156870447595856054926784708652),(219,1121523315976249390),(222,100616522227758),(223,127005875298350),(224,127004801294382),(225,8523269561548874596490),(226,8855473039376483287072),(227,1121520016837673154),(228,8486331036855224827951),(229,1035927981128999046),(232,108207347177501578609770543),(233,8855473100954838917232),(235,492748808054210104164368166965532556541984),(237,75264524664630714949877807),(239,109962371203209),(240,9150666047630171619382),(241,833264898251276334),(242,990878239953150092),(243,1013429226861772953),(244,132506252411074),(245,1040432129304018990),(246,8597218666330316947502),(247,1121515618656944322),(251,13355924648405873598509),(252,4243016879570935824395),(254,264949393471234821048244518918),(255,9150666050922397573207),(256,1193230081073897613502191509241534831472558090),(257,1360219032015650830),(258,10994736881380184383498),(259,123709487775768),(260,11544125487),(261,11544125578),(262,56630687907854),(263,1085491219684409501),(266,702640713217277984),(267,13429720619805338624043),(269,3166841946426044148029137236295895989476368410),(270,8892366595144202551320),(271,7464226349789387355821755966365730),(272,1441218405171699737),(273,1085491220020101314),(274,136904298856642),(275,1121515617918664857),(276,1013426478418247825),(277,810744701494034478),(278,74962293209700666021568558),(279,1121520016233611421),(280,1121528813870096557),(281,123709488119953),(282,8560329705972183736367),(285,9150548914450796593207),(287,1360149213027319846),(290,15200662114420499152913),(291,97317987409966),(292,34349213746028488669666871075028784128771798433824),(293,481917599077490714),(294,96768433111086),(295,8302012228647848378392),(296,96768164479022),(297,93469629595694),(303,707149264271319094),(307,1441214006856851488),(309,1585381974309830688),(310,68462706006797076615730122034721865760),(311,86321730248750),(312,132503030800430),(313,136905372786833),(314,1013431425616593053),(315,1121531011081502914),(316,136904701575337),(317,9597673518),(318,1072109271000223747116519317550),(320,9187541521929239756985),(323,873792346491412614),(324,127558852468782),(327,123709555228817),(328,1085491218274820249),(329,1116976280136065082),(330,12081062034),(331,492767085770738369657108538836518147784732),(332,34155844189827211689476125),(333,202317723639856),(334,702645112874147868),(337,1035946121862733958),(338,8892371098751817236656),(339,1080987061777285152),(340,1040432131384459310),(341,123708078497937),(343,1008892084344012832),(344,8892375600152152965314),(345,9187564043225575891120),(346,8117522241875204046988),(348,1080949679992348689),(350,1121520015293784209),(351,120906233092572646318964786),(354,50183022047647015859545163626417872940),(357,11142509040738016550950),(358,9187564043223227007144),(359,118761685926071),(360,74962293209700666021363758),(363,9150458859502760444038),(369,131951865233469),(370,3724562032191137713823446468547395112753758242),(371,1085491219214647472),(373,8855450571961988784273),(379,1121528813467484317),(380,9187577553474769576146),(383,1121523315305160857),(384,276899940642670942053008747548000673309535115587895328),(385,1346594981489491974),(388,136904298741905),(389,96768567074862),(391,594245979606831028252195553312),(392,15101264029),(393,1823976541990764550),(398,11585073224685896048666),(401,247606446115881701997610811420),(402,75259875432023017860251670),(403,704545),(404,2150183024433192946639856491315210),(409,465500215336639020521167863835),(410,8356649896469834682712109340704800),(411,175925887434800),(412,9150404794864540024864),(413,123155503128600),(414,1121514516997644435),(415,479134189942230395248570173881943402479645),(416,4021732510230953451554),(417,544997683828744224),(418,1441184320109912089),(420,594280738806770214743078035488),(421,79168729784345),(423,1805998431794724936),(425,1040455772025577518),(427,9150666024530091565088),(428,72541157491532648872910895),(429,8486511197880870289497),(430,106394622792065170369339424),(431,12986944724889504055321),(432,117269752556264099083411545),(433,911230258850787000569763209248),(439,1080949679992537120),(440,12618608837559386062870),(441,14352026303791855362054),(442,1008859096310734862),(443,8854941590977664901134),(444,30226576990133590396829724),(445,9187564045975429062872),(446,126457260597382),(448,1080927140004552803),(451,1824012830304206920),(453,8523413693781260034214),(454,7464520992515243253019105022124060),(455,12323505966727308115982),(457,911191878703055532479073804335),(458,6752183903911110189082),(459,1837523629186318408),(460,1751918947952836614),(461,75264192600716640590700591),(462,411077715827796721407849408258558233034758),(463,227),(464,103372307846721725492936726),(467,15052993577442286829597),(469,14942272559708702466054),(470,8782530964222715566986650928168974),(472,284758551601791844287768707086),(473,1630361895557636173),(475,297135835857889432578000748568),(477,819741454247182390),(478,911224822743391341560359264333),(479,1008885487811043375),(480,15052993577442018517068),(481,279804675123381625397363220514),(483,1837530777085706321),(484,481918149437308975),(485,1099002018902016177),(487,14942313110800872046621),(488,15052993577442152284185),(489,183623811153934),(490,1116978479695863836),(491,492748808054210104164257477494990757494818),(494,7261672155511884274923337537085486),(496,166029410254865),(497,111230326070596805530878000),(502,15200626076826045120544),(504,12415631392),(505,2434168957717639150332246824861728),(506,11585037196439035723821),(508,1040432123062132782),(509,8486326515111373619247),(510,20106845318688828603590038584048320546),(511,1360219032015683619),(512,12618608893636358365206),(514,9187487455639067426862),(517,247603725516224686323537100806),(518,4243016879570600337430),(519,62129386676241),(520,297139765346468063434265346080),(522,465522895143708307142464802077541291606022),(523,74961887286755450491551841),(525,15052993573043636371527),(527,11142869348493644128270),(528,136903359135890),(529,1558345532131688474),(530,9150620989089882620001),(535,136351656902713),(536,25841274978329),(537,24832032869),(538,8855139800493459374112),(539,616563963000015300279711612982),(540,103372308198005247086092310),(541,118210788769938),(542,616566985868110797346587410584),(544,1121520015294005401),(545,1035951069262037025),(546,554663634312837386727342948385),(547,12765664863547799822362),(549,481941791085092878),(550,30226687684108831536250908),(551,123698950635536),(553,111229477146510722905989153),(554,1540279456911474710),(555,9187564043226314358928),(556,9187518998982897885230),(557,132505111232683),(558,136905372786902),(559,7505108120034717828284770050531426),(560,702593980617285660),(562,123322756476144509465985094),(566,963870381386031127),(567,91282163787988294017753102),(575,1080987620392665232),(579,75264524556531677361733805),(580,4125794409231288888138392282597397246993645578),(581,503637012845616319352831089184252593659910),(582,614090803299835166374700105760),(583,7157994304219489812526),(584,8486326515111373692975),(586,1117025214175485998),(587,80273945772048),(588,7158165463545855164462),(590,1040432130646196270),(592,10067517486),(594,127007955804206),(596,1044962122311065646),(597,1040449723772100654),(598,7158165463547868659758),(600,8486331036855090610223),(601,12765664863547799822410),(602,75264524642109965081051183),(603,126456119320623),(604,84672462807086),(605,1558296054712647754),(606,2880342351894699312315700334559258),(607,7017998479299053705291418459914246),(608,1558295504352788506),(611,10335952942),(613,96767426256942),(614,1040432131183132718),(616,118207768829998),(617,1044962122310950958),(618,91282164170829999760597030),(619,1080943079433035808),(620,1080943079164600352),(621,1040455773099319342),(622,1085474173093027886),(624,85772175728686),(626,1085458779393343534),(627,8486322022506594091054),(628,12322888965331752443921),(629,1585333595798052896),(630,12323460919185893883918),(631,10537230382),(632,846826250805483333048840445974),(634,69823804979423092287135790),(635,1630361895557357579),(636,12618090917005437362198),(637,56630755123222),(638,14429511726),(639,86321930911790),(640,1585320401323098144),(644,136347495563278),(649,62126433886240),(651,194620672491619),(652,1121496924475826326),(653,11878727712),(654,11807033199944372977696),(673,131957033328807),(683,5369282574),(686,1441214007192518703),(688,13282196226605859799080),(697,12987052816778924843040),(713,11806925099258993901600),(721,1693419988130136120),(722,1657386792527921200),(723,1657386792527724592),(725,100616455209095),(726,1693419987324829752),(727,12282282119),(738,1035891693687857202),(744,30790016974870),(754,4464621025927287398432),(755,206716307021912),(757,432),(758,420),(770,517946946456313882),(773,1121520015293997209),(774,416),(777,424),(778,58830046847058),(779,517970588104065111),(781,62128917250080),(783,1441184319908610073),(786,14315123789751604543522),(788,53332220182560),(789,15089887040847405711394),(792,2810167),(793,3547451),(794,1441184319573041169),(795,53332421509149),(796,3350799),(797,3514641),(798,3186967),(801,94907429023652301324623898),(803,3514653),(804,7870322672225898957079418149060642),(807,14794739135668052885538),(810,648596970684858415),(814,517972787932479526),(817,132506252443793),(819,26391433494542),(820,63779392733266),(821,3547439),(822,118209782169742),(825,11437373171306787553299),(828,3547447),(829,614054529363309102598229131288),(831,3350841),(833,32989308665882),(834,129361814882669232803545114),(835,1441218403963764753),(836,13208332681419566800943),(839,36574175471422334782791712),(842,3547457),(843,53332488618016),(851,12619077197077225750535),(852,26391433527334),(854,62126165450784),(856,1441182670238515217),(857,3514703),(858,62129386946608),(861,1035908187906162790),(864,1504328733740892174),(866,463901001410535438),(867,3514711),(870,130872972157213357795311663),(871,3758489632),(872,63779392602162),(873,4026925088),(874,3514715),(880,945838393240854617),(881,1080944184179867760),(883,702641815480746012),(886,123155504037921),(887,335),(888,4026990624),(889,3481959),(890,2213825487468333629454),(891,66527433523256),(892,1116972981198831736),(895,3416427),(901,1585320401255899168),(904,80273610948714),(906,96768567328814),(908,1657386792527863855),(910,517964540790104090),(915,74962256293694518452109446),(919,1657391190909968401),(922,3449191),(923,13355960682153648021546),(928,130872972157180921396854798),(930,517946396431958042),(931,1441184320109936669),(936,481941791085092944),(940,8486466123397393989648),(951,684627416971264024),(952,508963388580306958),(955,126458199146510),(968,1558304301049856026),(974,1035946121862725766),(982,36574175471421786637598734),(995,80273610948698),(997,1008886590141939808),(1000,1121528812863414441),(1002,544988887064903712),(1007,111230326025557511192182801),(1012,413),(1013,112443752355270242096283730),(1016,123709555400877),(1023,32989040082969),(1024,85772108693537),(1028,111829881547431942942285874),(1054,12765664871794137030682),(1065,1117015858930720855),(1067,9150292205975515480184),(1071,916145147618989501822013947920),(1077,85772107989025),(1084,8486204898674880069660),(1091,1035891140911906854),(1114,544997684231733304),(1115,4462655056206179551408873255616652),(1116,1121523865061097589),(1117,12765966617366948659226),(1122,9150621011627119288416),(1125,85769021005883),(1131,136349642858551),(1132,15089945614031377539106),(1136,203417369329699),(1139,100615380738099),(1143,1035907085978312785),(1144,11142297321521979711530),(1146,1441214006924009504),(1147,1080949679992873053),(1150,1080949679992578107),(1151,11142315338119512449038),(1153,1396182408629731366),(1154,221199),(1156,119311374540934),(1166,14429667481),(1167,972895730301067417),(1171,6715272446999947296814),(1173,3514721),(1176,3481935),(1177,9187577554574884929689),(1181,124528251687765581851000857),(1183,86322065752122),(1185,13208413748962376736809),(1187,32438814482449),(1188,3481903),(1196,9150593984536427307062),(1197,1117015865104793657),(1200,10336018579),(1206,8302030243598126940214),(1209,9187564039927108223160),(1210,84672664125494),(1214,1035891143059628115),(1215,123155503333409),(1216,126454307012669),(1221,136351656132665),(1222,1035951067315855456),(1224,972895731307700371),(1228,3481969),(1232,3449203),(1238,10537320595),(1244,85772108251169),(1246,11142315338119445266446),(1247,55616786497414924738887814),(1248,136346555850807),(1250,284752808613717738307371589657),(1252,13208332681418425950255),(1254,1504261105521393678),(1257,3481963),(1260,11585073225236054728730),(1262,100059182391339),(1269,131951059410991),(1279,74962256293718162717458566),(1281,15828342306384915390486),(1283,136903694032953),(1285,428),(1286,120956816359563),(1289,8855446079355061403737),(1290,8264798946442770391065),(1293,10335953035),(1296,15101264077),(1297,74962256266689966742110352),(1303,136904298897592),(1311,131956428898385),(1316,1504264402646474766),(1321,1585329197751697440),(1323,136904701403248),(1325,247605539200129040543652315146),(1328,12618009843414642122777),(1330,1049465171511795922),(1337,136903694655641),(1338,123709890822172),(1346,1121530463808970968),(1348,84122774093878),(1349,15101296721),(1350,11437526324480443850790),(1352,1441214007192444960),(1353,1228827),(1354,12323397936965328486480),(1355,11806425144171730042905),(1363,10470252679),(1364,1228815),(1366,15101198493),(1369,1585329197751664672),(1374,100954161410922488376541198),(1378,1080943082922696719),(1380,118209782194321),(1382,188431),(1383,1261591),(1384,221207),(1385,118207567044679),(1387,1080947483117223969),(1388,66498742345067553988214924),(1389,136349642866745),(1392,12618090910408166268998),(1393,13318999609771288756258),(1394,3579078226248215167005),(1396,1540287703315832914),(1397,12349530259),(1399,1657403835293712488),(1409,1666466566462398514),(1412,100616455241874),(1413,1040432129304051847),(1414,15503646855),(1415,1121523315238314134),(1417,123155772473377),(1418,13577884602226021564470),(1422,136904768413877),(1423,136905372786883),(1428,131947905556538),(1429,101167352152230),(1431,12282175630),(1434,5387097863744825712655),(1437,9150404798711757217846),(1439,1558304301117038618),(1440,1121528813870317752),(1442,123155772538913),(1446,14905419600110645796898),(1453,990887036314665105),(1456,1630361895557619754),(1460,8265118744350733107257),(1463,32438747373585),(1466,79170877267997),(1467,1035946125889290374),(1480,990891434361176217),(1482,111829918476942290041921591),(1483,83568923975735),(1485,11437499272096421175334),(1486,8855486620552029077654),(1491,1040455773099180175),(1492,10268844167),(1493,824243403734728790),(1495,12282110087),(1496,1121528813870399654),(1498,84122774093914),(1499,8486322008206566809616),(1503,202317723664401),(1504,24294154275),(1508,544997681010171936),(1510,98967590600762),(1513,12282183833),(1514,108203325485551235583762519),(1515,12282282131),(1520,126451555524666),(1521,9150593952648576835612),(1522,1116976276981891161),(1523,9150634525731381903510),(1524,1035927977571672118),(1526,112443752355270242096021554),(1529,12323244746403310125070),(1530,1013422628717961364),(1532,968374534997622918),(1533,968374534997680271),(1535,15100256345),(1536,503637843795665278203456558679590902759458),(1541,13872496536165609562167),(1542,1121526065158389941),(1544,91277847448039477437923375),(1547,13355929156955920621615),(1548,1085497267669303441),(1551,53330005327897),(1552,1117010365533331514),(1553,74959009283906837427200087),(1554,7158165463545855164550),(1555,1117015863091470423),(1556,1117015867252736089),(1558,131955691233424),(1560,66524144861216),(1563,1008923974476578905),(1570,1121514518809747640),(1571,1080963972637270070),(1574,53330273763357),(1577,13208386729564038815782),(1584,1103483076057677966),(1586,62126366629905),(1588,12349530247),(1589,12282208403),(1591,10537255051),(1597,1121530463808970936),(1598,544988887132012576),(1601,1121523862846480534),(1605,132506252288153),(1611,104576326629737570555617309),(1614,136903627784345),(1616,1116979029653635192),(1617,12618608837559453409302),(1618,136903225057464),(1626,11437499272096421175318),(1627,100615448510488),(1628,12322934006825852723217),(1629,79172421369905),(1633,13355924648408021164079),(1634,55497439296893703018447289698463531025),(1636,1008927826593251472),(1638,1116976276981882938),(1642,111829881506892948957519927),(1647,96768432914478),(1648,12322888965331752198158),(1656,594245071879327059109264850984),(1657,96768431890447),(1661,1121528813870391501),(1662,1504280897536057424),(1663,136347495292971),(1668,10537345171),(1669,411078048925814595148352666896638757109794),(1671,10537279627),(1673,131948911910955),(1674,827016490277817631779909394449),(1675,1121530462734844057),(1683,1080990361923018823),(1693,183631797157902),(1699,963853889651286074),(1700,118209782104209),(1703,1116971880478531599),(1706,1040438178900009098),(1711,1504317181419773966),(1713,827018908129600988872463540271),(1714,1035913683047768091),(1716,8486466127797655748697),(1719,9150666047630171045977),(1720,1117015867252219962),(1730,1121528813870252205),(1732,116010759012502),(1738,15827824379233628250182),(1740,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9de2b482770bf5 0x56c189812903f1 0x28820fcc0e301de 0x5644174313894e) (w 0x1d520acc8251056 0x9146668bc909a2 0x1fa445a83270036 0x20bc415882502b2)) (q (w 0x56615d898b1066 0x1b4a281c031091d 0x1a46b84505862a 0x14466848b128a0f) (w 0x299228fc0a10dc5 0x148e2fe85fb1606 0x67c16380e30941 0x95413482510eaa))) (q (q (w 0x9462f586790d9e 0x19cc0bd80f10739 0xe760d488f10592 0x13c1944525860e) (w 0x1ee441586c511e2 0xe743e98c008653 0xa84194828b0632 0x97428982670d5a)) (q (w 0x19e433587e90d1a 0xca62f689a10bd6 0xe7629385210b85 0xc0a293c49b0a45) (w 0x5ec10982050172 0xb0c163804f003e 0x6a436288f11736 0xc5c0d08c008173)))) (q (q (q (w 0x1f4c14583191736 0x9742ae80b91056 0x97405c855c840b 0x9a404887548173) (w 0x148a128c6cf04a2 0x7c1cc43038926 0x6a436286730592 0x5ec0f98c010c4a)) (q (w 0xb7416d80e5061a 0xc9c12e8205065a 0x22e200fc28b073a 0x102429f86d10a9e) (w 0x38c233846306ca 0x1cd42f586790592 0x6c0f9c49b0bda 0x1d5449f84c68937))) (q (q (w 0x25fc02f81750142 0x11043ba4529904a 0x1492295c2d905be 0x1b3c47882a105ba) (w 0x17ac33c866b0da6 0xc640d2862a8a4b 0xb7c3ff861f1736 0x19e43f4868d07a2)) (q (w 0x17b44d0839d0bd6 0x342435d41a58516 0x1a2441543d18142 0x14be56883248a5b) (w 0x1d74299c2690d9d 0xaec4c582508a6b 0x5e409b4539905e 0x2e6c18c8317039e))))) (q (q (q (q (w 0x17ac33c86f10d9e 0xa2c2f689a1073a 0x44c065813c826f 0xac40084a1098e) (w 0x2474050893e8227 0x32844b086f8839f 0x2d1229ec4ef0142 0x1e7a29fcb1309ba)) (q (w 0x19413e454996ea 0x8f41d640658d2a 0x4a43418745065e 0x2e6c1ce817902b6) (w 0x19e44d080e301de 0xc9c2f585ed0ba2 0x69c164427d8516 0xc5c1fe432f81e2))) (q (q (w 0x1bc43ed8d6f04ae 0xeb617086ad1862 0x35bc3ea83890ded 0x6c35683ad110a) (w 0xb1a1c4c2e10576 0x89c53943ad8c62 0x89c13b85fc87fb 0x152e12e85a484ef)) (q (w 0x20bc594825d0821 0x4a434145538f72 0x99c16d80c88ab3 0xb32064c6ad0a26) (w 0x89c5a082ff05fa 0x207c295455f963e 0x1596094802e8a57 0xaec08a80c10035)))) (q (q (q (w 0x3060ac8825105a 0x229c4558363113d 0x1fa438986dd1106 0x12341ae801a822b) (w 0xd261a488a482b3 0x2ec13183170815 0x1b3c3788179035a 0x17ac33c8b9b196a)) (q (w 0x17b44d0828b073a 0x2ee3f4868d04ce 0x21ec1db836901f1 0x13dc05d85e305be) (w 0x1fa436e8ab307ce 0x170c2e38429073a 0xecc14585ed1342 0xd2428a860d0dfe))) (q (q (w 0x65c0ff42638576 0x7dc678419784c6 0xc3c4a185cd09d6 0x5641d98197115e) (w 0x1bfc39a87e90dba 0x170c2e384290c1a 0x268415d83490a2a 0x2ea0acc28b0bda)) (q (w 0x256c442819789ee 0xd2428a85c702b2 0x17b44d082bb022a 0x456145860d0dfe) (w 0x13bc0508d090e21 0x69414c87870f52 0x1f5c453889f10ea 0x2684145839d1106)))))) (q (q (q (q (q (w 0xe1c39541598bda 0xb6c00d8bed08e6 0x11ac1d980bb05f2 0x17245598a5309ee) (w 0x171c2e184090852 0x1fa436e82bb0a2a 0xa2c1ce860d0dfe 0x6962ee85ed1342)) (q (w 0x1c2c07c84c50835 0xb6c1f38a5311b2 0x4dc0e2813510e6 0x1fa436e81a50fa6) (w 0x17b44d0828b073a 0x22820d2c1590bba 0x1bfc39a87db0602 0x2684145839d0c1a))) (q (q (w 0x2da417c41c58bda 0x6c20485c90176 0x20242e385c309ee 0x694440886d131a) (w 0x4542ee8159038a 0x1bfc2f689a10576 0x306060828b0c1a 0x57c0ae80e30ac9)) (q (w 0x24451f86c0822b 0x282c359811500f6 0x30606085290056 0x183a0acc3811141) (w 0xf4c261859f0a0a 0x804029804f167e 0x170c21484190b92 0x282c36a86b30b8e)))) (q (q (q (w 0x161439b85ed1342 0xe942be85870b12 0xf1a0aec60d0dfe 0x2cfc26083d3084e) (w 0x296c3158053009e 0x15f42c4815d0506 0x1b543598737074a 0x1ee430686ff1416)) (q (w 0x20b45f0882b104e 0x1a3441782671046 0x124c17c404f8fd2 0x32ec18a82ea80a7) (w 0x270428e86f102a6 0x21343f4868d0576 0xc4416c815282bb 0x66a0a9c4930a46))) (q (q (w 0x10b4095850b06fe 0x3b407780f108d6 0x13e42098b950c2e 0x17740a9801b06d6) (w 0x213444f887502ba 0x1b1c35982bb0fae 0xe742798a0b0daa 0x4ae2f689a10516)) (q (w 0x1ca45f682e1032d 0xe7430686ff0c9e 0x171c3f4868d04ce 0xa2c2f689a10a2a) (w 0x1f120a9c319062e 0x18120aec17b0e6e 0x1fa4346814d02c6 0x58e14585eb0c66))))) (q (q (q (q (w 0xaec1a4815d02a6 0x24ca0a9c60d0dfe 0x14ec16c8b970a9e 0x202427b836b0176) (w 0x10242e480530036 0xaec28a85c70b86 0x1bfc2f689a10e6a 0x5aa029c28b0c1a)) (q (w 0x6c253850b12fa 0xb6416f83030f0a 0x54c029813710e6 0x17b44d082bb0256) (w 0x14e060804f0516 0x13dc65a81ad0165 0x250c170814d1206 0xc3c0e2815903ee))) (q (q (w 0x1a3402988a1114e 0x1cd42f586790fd2 0xa2c30686ff0bda 0xb04443404f809e) (w 0x208c014836b1012 0x217a014c82b105a 0x2443608abd07d6 0xa4145811500f6)) (q (w 0x282c35982bb03a6 0xc9c01585ed1342 0x1dc43b14029809e 0xa3415f404f913e) (w 0x84c08081fd0c9e 0x2a4416d8203047e 0x3340d485510aaa 0x2f840e8882d105e)))) (q (q (q (w 0xaec3dc88271056 0x17ac33587e90d1a 0xa42f689a10e6a 0x6a416c849a80a7) (w 0x227c10287870652 0x1fa434682bb114e 0x2684145839d0cf2 0x19ac2f6802900a6)) (q (w 0x2a5c45585dd0bd6 0x1fa434688a71792 0xcac5cd40b38052 0xa2c1e481a91822) (w 0x69c1d580008177 0x306133823f0312 0xc5c18c80bb1142 0x7ec01b83c907fe))) (q (q (w 0x14c145839d0166 0x19e433587e90d1a 0xa42f689a10bd6 0x171c14f866880a7) (w 0x3bc11f845103fa 0x6a44e4855501e2 0x744416882f00a2 0xaec413882b17c2)) (q (w 0x268439a85eb0cd6 0x2e2028c0290bda 0x229c44f801f05c2 0x19e433587e90d1a) (w 0x17b44d085eb0c66 0x14c19380510052 0xdc568840c803f 0x7c05cc1fb0167))))))) (q (q (q (q (q (q (w 0xa4029832700a2 0xa61b280f8803f 0xa9c5948ad301f1 0x20b41cf84f50002) (w 0x1042028c825003e 0xa9c59483c111b2 0xb7c3ba8277075e 0x6c12882d905b6)) (q (w 0x14c415d882500a2 0x207c41387b9003e 0x14629c85dd105e 0x14e4028852b04a1) (w 0x14f43d74051905e 0xb840b188d70636 0x119a029c531026e 0x4d423581830052))) (q (q (w 0xb8436e83e71566 0x1dfc268875c8053 0x1c4c5e08bbf0052 0x1bfc2f586330fd2) (w 0x2684145839d0c1a 0x153c09b82df0bda 0x1e242108c9c8053 0x13d40368029005a)) (q (w 0xb7c16c839f0576 0x1d72014c531026e 0x1b65df8ab30942 0x221431484a1147d) (w 0x17ec2a7846b00da 0xc942e480e30bf2 0x4014801b172a 0x1fa438986dd0576)))) (q (q (q (w 0xb642f689a10516 0x1440298531026e 0x11041034029803e 0x2efc3a5406d81d6) (w 0x345c250854f0f12 0xc942e480e30bf2 0x4036801b172a 0xb8416f80530052)) (q (w 0x144145813705b2 0x1fa42f687131342 0xa600f85310576 0x1a9c02680ef0009) (w 0xf6423589cd08aa 0x130c0a0850d0a16 0xe942098d990976 0x1ee441685291046))) (q (q (w 0x1b5436386b3064e 0x144437640059416 0x1f1a018c0910062 0x20c2a48bb5135a) (w 0xb8437c4051864e 0x56c56780f70ba2 0x15ec244406d8516 0xbc6cc805701de)) (q (w 0x335450586d50e8a 0x2684193841311c2 0x1b40b3402f8bda 0x1440178129159e) (w 0xa2c2f586790576 0x4297802e80af 0x9ec049809100ae 0x14c4002828b022a))))) (q (q (q (q (w 0xa60148327003e 0xffa036c0310229 0x14c42a9408382f6 0x3341898824819b) (w 0x262c16c881f04ee 0x1fa4346882f11ea 0x20bc5e48a970eea 0x1fa4346801f0576)) (q (w 0x97428e40cd8052 0x9b44ad40eb914e 0x14c412e88f51792 0x20c3f487130d1a) (w 0xd5c18c85eb0cd6 0x1a44f541018576 0x1eac4578c310712 0xaec1ab831b0202))) (q (q (w 0x32445341018a62 0xa2c1ce87e90d1a 0x19ac04185ed1342 0x1a3406040c98bd6) (w 0x17b44d0839d0fd2 0x7ec2f5866b0106 0xf2418c8317006e 0xccc25940c18516)) (q (w 0x1a400d8877074a 0x3043d583e10eca 0xdc1e483150636 0x4042ee80c903f6) (w 0x17ac33585310576 0x4061458a0b0daa 0x22bc17589eb1861 0xc6c06088510f56)))) (q (q (q (w 0xaec1ab80eb062a 0xe3a075c7e90d1a 0xbac43b83d9158a 0xc6c42887ab155a) (w 0x3241e480c1062a 0x14c408080eb0bba 0xa450586b3003e 0x1c62060c0cd0516)) (q (w 0x156c2e683230b12 0x35c4605855d0b46 0x1a3415d88331316 0x209c3f487310e26) (w 0x18a064c825105a 0x2f341048089007e 0x1c45c88b5b088a 0x25fc0ab805f09c6))) (q (q (w 0x4a441e8822807f 0x130c08e4063905a 0xbfc5e68b5b1046 0x18c01f83fd044e) (w 0x5b40ba87550192 0x1b54412897f00be 0x207c193802b1416 0x13c411d403f905a)) (q (w 0x130c15580ed0a16 0x104c30a8755089e 0x20bc01f88231972 0x7c15d881f105a) (w 0xac50586c70d66 0x19ac04180c1064e 0x102a01fc0290bd6 0xc5c18c80ef0342)))))) (q (q (q (q (q (w 0x136026840d047e 0x268443a848b005d 0x23fa017c3270bda 0x7ec01b83c9009a) (w 0xe74335825d005e 0xa2c19785ed1342 0xbe19385eb0cf2 0xbc4538d130165)) (q (w 0x7c2988083007e 0x30401485eb0cd6 0x15e41e9401f8016 0xf84057808107d6) (w 0xb4277851e8053 0xfe0f286f8805f 0xaac07b80130279 0xfa026c4a1098e))) (q (q (w 0x11fc1e883c508a6 0x28426f8aad09de 0x1d8c0b487a8807f 0x2be3a8876080e3) (w 0x2bc0b487510f4d 0x49c51140af864e 0xae2059c02b1002 0xbe56b8765005e)) (q (w 0xe9c1cb83ef0d2d 0x1d543cb86870c56 0x240c26881cf0506 0x35c4666847d0902) (w 0x86438a80a9033e 0x1bc4346867904aa 0xd43f485eb1862 0x20cc41387b9003e)))) (q (q (q (w 0x14a441282bb1316 0xb9c1fb81e68183 0xf3c59f40c983d2 0x208c1e9812d07ca) (w 0x82c66f807b0752 0x1dd407483990096 0xc8c31281890192 0x38c250875504ca)) (q (w 0xb0c163828d0506 0x95410c8715033e 0x1bc433c86b30daa 0x17ac50580051862) (w 0x209c3dc801f006a 0x262c419882d103e 0x3d2002c0c10576 0x1894054863d08ea))) (q (q (w 0x58c618831904aa 0x17ac33c8903004a 0x9600f828b0ba2 0x12e0cf82550e29) (w 0x75a060c9031862 0x1f8c45285150296 0x58c18c80c11156 0x17ac33c80350b32)) (q (w 0xe7430686ff0e6a 0x1414585ed1342 0x1b4029c053003e 0x14c00240c1800a) (w 0x13b4073807080a7 0x335402b85310a2a 0x9ec049809100a2 0x19e435989a100f6))))) (q (q (q (q (w 0x17ac50585ed022a 0x140608053064e 0x51c53a40058016 0x2bc1ec850d0336) (w 0x15242708c8b00e2 0x7c15d8113009a 0x14626f8662809b 0x20ac19181a91519)) (q (w 0x1d12029c7b9104e 0x2e6c07182371526 0xb843788053196a 0x96412b85eb0cf2) (w 0x14e09f80051862 0x20943aa85070151 0x306034875a80af 0xeac06082490035))) (q (q (w 0x69c11b81890e8a 0xa2c5cd839d02f2 0x14c2988057062e 0x24ac08d85990576) (w 0x19e43f487311416 0x9542f689a10bd6 0x14618825904ae 0x14e170801f0de2)) (q (w 0x1ee4413833f0f2d 0x1e3c05b802480af 0xc5c65a80370f46 0x11f424080570636) (w 0x164c05480b5090a 0x24ac17086f100a6 0x19e43f4868d1416 0x95c12a801f0bd6)))) (q (q (q (w 0x2c0028c3104b2 0x1a41f08768804b 0x2d32029c5eb0cd6 0x226c3678cb503f2) (w 0xaec00d832f0fc6 0x15e14585eb0cf2 0xb740c483ab10f5 0x14c00d832f00ae)) (q (w 0xa2c01b8319062e 0x226c41982bb02c6 0x1467f87e31156 0x2c01285eb0cf2) (w 0xc6c0b1800a80a7 0x9441980530f5e 0x9f45f0852c804b 0x18c5674053864e))) (q (q (w 0xac6b8800b0272 0x282c36a85ed064e 0x9f40054057804a 0x94170805700c7) (w 0x2e40054057800a 0x29402b8833016b 0x6a012c005004a 0x113c3aa80fb0466)) (q (w 0x1415d881f1056 0x198c5db4057804a 0xaec14b8b9b09be 0x1bfc2f586790b32) (w 0x1d1c18b800b0c1a 0xb84378811b00ae 0x17ac33c87e90d1a 0x94618825904ae)))))))) (q (q (q (q (q (q (q (w 0x198a02bc005003e 0x2e640f8755054a 0xeac3cf80510eb5 0x69c11b81890e8a) (w 0xa2c5cd839d02f2 0x17b44d085eb0cf2 0x2e43a383170016 0x95412b825900ae)) (q (w 0x30c408d86f10d1a 0x7c01280050fd2 0x10fc0a7405785c2 0x1ebc26f83110446) (w 0xdc18a831b0252 0x20cc00f802502c6 0x1402b88ab10b2 0xd2c3ba40378016))) (q (q (w 0x207c26f82910cc6 0x5940b4844e80af 0x1202bc0570f2e 0x9401b805700c6) (w 0x22aa031c2e1003e 0xdc02b8063016a 0x1600f8005004a 0x734012c2830645)) (q (w 0xc2c0cf81cb0586 0x1b3c12a82190e2a 0x1ee401a82bb0de2 0x17ac33c801f104e) (w 0x1dd416f800b006f 0x6a031c13f09fe 0x2f341b282b314c2 0x6dc2a282550d8e)))) (q (q (q (w 0x1dd41cf8c1f1416 0xaec031856309fe 0x7c4128005006a 0xe14571856080c7) (w 0x72c4438c53039a 0x95438a830b033e 0x1bc43678321063e 0x1ee42ee80350b32)) (q (w 0x1cd4415882d104e 0x7c002800b0bda 0x9843aa40b58576 0x1dd419084dd0da6) (w 0x2f8405a82df0296 0x17b439a89a10016 0x142ee85991056 0x7c40f88270f72))) (q (q (w 0x2a1205cc0630f2e 0x6dc2358bcd0bae 0x18c05c839f055e 0x18e002801f006a) (w 0xb0c10c82590049 0x17ac33c86f10d9e 0x7d412b88f0804b 0x9418f80668173)) (q (w 0x2f840a586f10d9e 0x1ee42ee801f0b32 0x268439a81a9104e 0x17ac33580b90bda) (w 0x96416882b000a 0x7bc21e40678016 0x163c13c81dd04ee 0x151c0ed84b5046a))))) (q (q (q (q (w 0x3261cf80c18ac6 0xaec40f806300ce 0x52a031c005003e 0x12c367406787ea) (w 0x17ac33c80351736 0x33f4273404b803e 0x28410583e90036 0x1ea43b184ef0a4e)) (q (w 0x60c3c38c4d09ba 0xaec4268883113e 0x1acc2f58633006a 0x2684145839d1416) (w 0xb6400f80050bda 0xf5c03340cd85be 0x1cd42f586330a2a 0xa2c1ce860d0dfe))) (q (q (w 0x19e16e85ed1342 0x2762073c4ef07a1 0x1e1407389811aca 0x18cc2ee859900ce) (w 0xb7c00f80050bd6 0x7cc23640678096 0x1f4c3b6865d0592 0x334033817911c2)) (q (w 0xa2c02582d905be 0x26842f586790576 0x2c00280630bda 0x2e6c16c8c7a819b) (w 0x151c166819f0bae 0x158c01a839f036e 0x19e4066800b01d3 0x1400f80630bd6)))) (q (q (q (w 0x3ae1d58872819b 0xc5c11b8b4d0e8a 0x1b3c0bc81a9034e 0x17ac33c8b9b0de2) (w 0x17b44d0828b073a 0x392077c063019a 0x19cc29283990656 0x19240f9801b01e2)) (q (w 0x2ec16487d70f0e 0x19e433582bb0352 0xa2c1ce85eb0c66 0xb7c16c85ed1342) (w 0x1aa401080ea8177 0xc64195818911fe 0x1f4c0fd824b0792 0xb6c16e80bb113e))) (q (q (w 0x19ac145839d01de 0x18c2f689a10bd6 0x8600580cd000a 0x3340108a570191) (w 0x1400f85990576 0x3b41d68a608043 0x1df2031c8250eea 0x3a44e286771b2a)) (q (w 0x163c0f7801b00c6 0xb6417e82b1181a 0x2a1463d846b0722 0x67c1b282cd0bae) (w 0x151c060854509a6 0x295c01a82bb073e 0x7c00285630b32 0x9405a803680c7)))))) (q (q (q (q (q (w 0x1b4c1908796804b 0x113c3ba82610522 0x20ac01282df0296 0x1ee4413881f17c2) (w 0x842ee801f0b32 0x142f689a10e6a 0x260201bc04b004b 0x6a4378876100a2)) (q (w 0x7c5cd80370d62 0x19e43f4868d0042 0x25ca01bc0250bd6 0xa44465404b8926) (w 0x18cc0c187870da6 0x2684145839d0bd6 0xb22028c2df0bda 0x23843e9865d08a2))) (q (q (w 0x6c028806702f2 0x8400f82bb0096 0x17b44d085eb0cf2 0x94145803705b2) (w 0x19c426401b800a 0x6e012801b0f7a 0x227c10e831b0791 0xdc16f801b0176)) (q (w 0x1400f80250516 0x49200dc00b0042 0x158c67d81c70abe 0xaec010801b14ae) (w 0x1400f80350b32 0x14c05c814a8037 0x209c2948be11056 0x177400f85990f72)))) (q (q (q (w 0x1cd42f5866b014a 0x6c00285ed1342 0x1cd4029806c8043 0x96010801b0bda) (w 0x9419683c900d9 0x6c05280210516 0x137c18a83ca8043 0x67c02680650e2a)) (q (w 0x19e401a8b9b04fa 0xa2c2e285c90bd6 0x7c010832700ae 0xf6436040258036) (w 0x94c026807b155a 0x67c0f88a0b0d66 0x18cc1868acf0592 0x9419686050252))) (q (q (w 0x8401580570516 0x6c2f58679003e 0xd411e841e806b 0xc340948acf0592) (w 0x94198832d0c0a 0x19e431980570516 0x8415d85eb0cd6 0x86005801b003e)) (q (w 0x15140f481c11211 0xe7c03185470182 0x295c00d802b0576 0x1401085630b32) (w 0x121a002c00b003e 0x124173401b80aa 0x2bc2a4401f8806 0x61c0c08bb08043))))) (q (q (q (q (w 0x1d5456d8532804b 0x8843cf4035905e 0x12e1cf81a2806f 0x21aa026c0fd0e81) (w 0x343c3d04051927e 0x1402029c6ed0f96 0x132409786370436 0x191c18d8c4d0e8e)) (q (w 0x1fa43468a0b1256 0x3284031c7af00af 0x109444d87e310f6 0xefc1ba40658116) (w 0x88408d874c80cf 0x1b63f4868d05de 0x33fc3b4825b0481 0x1be463587ae815f))) (q (q (w 0x85a05ac08b02da 0x17842a586b50772 0x1bac38785170b86 0x2684685862b060e) (w 0xc6417687130cd6 0x1fa42f585ed062e 0x2e612e85130d5a 0x1ab433583170261)) (q (w 0x2ee12e85eb0a26 0x220c44280c183f6 0x326002887d0f92 0x92066cb2f1689) (w 0x118405d4025963e 0xe2c16740bb8636 0x13443b940e5837e 0x1ac12284850ea6)))) (q (q (q (w 0x205c40d81e10fd2 0x11ac0c940e9800a 0x1ec2318469005a 0x6fc0f58d891612) (w 0x16aa075c1af021e 0x274004c009037a 0x3a4075839f09b6 0x102416c8c4481d3)) (q (w 0x1ca446c87eb0d9e 0xedc1cb834f0c3e 0x2fa41d9845f06fe 0x205c40787b50bba) (w 0x10ac2248815004e 0x268440187e90d1a 0x1430686ff0bda 0x8c1c1837281d7))) (q (q (w 0x44e680f906c2 0x1a5c35980eb0a62 0x203c074806b1416 0x11240028c47102a) (w 0x204c3a8880a8047 0xdb4099808681d7 0x3e44e688bb0c72 0x104400083c104d2)) (q (w 0x1b540758531077a 0x282c34b87130d66 0x8c01e87e900d6 0x205c623839f102a) (w 0x1440187b5101e 0x1192000c0e90bba 0xdfc290828511b2 0x19a436886cf110e))))))) (q (q (q (q (q (q (w 0x172416c836506fa 0x23842fb85fd08ce 0x1acc4d0846b0856 0x282c2f686290d2e) (w 0x28fc0878b770812 0x1e74069866d0122 0x2ddc5ce8d89033e 0x43c08880e90186)) (q (w 0x17d423140238002 0x6fc25584a90716 0x3a4000810f0046 0x31c5954023873e) (w 0x1ae17d80fd0a32 0x1df2043c0fd0941 0x1ac61b835b0ea2 0xf41cf84db0362))) (q (q (w 0x186c1af846b07ce 0xf43f486dd07ce 0x8e00080e90046 0x43c58481bf0f39) (w 0x284c27d406b8222 0x2c24074c0e301fa 0x349c453865d033e 0xb4035803d1142)) (q (w 0x1ac25280010046 0x60008023005a 0x1440683dd1101 0xb6404885348047) (w 0x1cd401184ab03d6 0x1ac20288890bda 0x8e002880d021e 0x309c3bf82ef0b59)))) (q (q (q (w 0x1f7c462875d010e 0x203402580eb9112 0x1fa43988713000a 0x44428023007a) (w 0x3be27c886c81db 0x19740cf8b0901c6 0x282c363888106d6 0x12944418005101a)) (q (w 0x8c01e80ed080a 0x14000880d110a 0x1ab450386b48003 0x179440d802704ba) (w 0x1440b8001188e 0x8fc1a18cfe8047 0xb6433582d5033e 0x8c08786ad0bd6))) (q (q (w 0x14c419a40ed8002 0x8fc14a82130362 0xb4c336819f01a2 0x20c16c807b05aa) (w 0x97435685130e82 0x43f485eb0cd6 0x3b42ee8023021e 0x3b63a0819c81a3)) (q (w 0x35c423b83190cf5 0x179435a81d90542 0xf9c35685130c36 0x974068803d000a) (w 0x19fc17840f18002 0xd7c20883c10aaa 0xfb41f3861b0d6a 0xa6c35685130542))))) (q (q (q (q (w 0x20c12e87e90e26 0x282c2f5892b0cd6 0x34401e80f10bba 0x57a068c001000a) (w 0xb400080f18922 0x3d6011810f01a2 0x1ec5fd89eb0e81 0x15c3d540f7821e)) (q (w 0x3dc336813b0206 0x8c07a8b0d0dc6 0xb441788930fb6 0x3de00080d10bd6) (w 0x133c16c82e90241 0x23f43d5836f0da6 0x2ebc371809d1a1e 0x1f541ae8a3f07b6))) (q (q (w 0x1b7427580f7007a 0x1f6c01188af0fd2 0x344016882f1126 0x2ac495826a81ef) (w 0x23dc094805b0d0a 0x2fec564866d11fa 0x43c016825513d6 0x28fc56280ec8157)) (q (w 0x1b5424184be81f7 0x1bd43428ae5010a 0x23f43d588f70252 0x3ec5fd8ac90cda) (w 0x2343c481df0156 0x21dc21d83650a86 0x3d45868b0f0dc6 0x40878b09033e)))) (q (q (q (w 0xb441788930fb6 0x21601180f701a2 0x1d940748baf07f5 0x1acc01688a11a2a) (w 0x135a046c03d1416 0x4ec6878bd306b2 0x1b8c43b80570f56 0xb4042808d161a)) (q (w 0x3443ed8893105e 0x2e2011c0010046 0x1dfc07e86cd043e 0x1f2443e880d05de) (w 0x1c4c35685eb04ba 0x1352042c5130fd2 0x6e40c5819f1a1e 0x20fc0d881c91656))) (q (q (w 0x144068c6b110a 0x23429880c8811b 0xc6c3d080851112 0x1ab4289866b05b2) (w 0x8c41288850bd6 0x600580050002 0x6f413d82f503c5 0x612011c6bb0932)) (q (w 0x7ac266827b0126 0x1e84110877e810b 0x1d7401e8ac909a2 0x1a5439887df01d6) (w 0x184c2f587e91332 0x2094002880d1112 0x1c4c1478b14811b 0x204c40d87e90aa2)))))) (q (q (q (q (q (w 0x144038817004e 0x9a43a640ab8002 0x81c01a86cf068a 0x34c63582d917a6) (w 0x2ddc250879d01aa 0x2ac0008111021e 0x1d5201ac5eb0d2a 0x2e6419882b0e5e)) (q (w 0x26642a88bd515dd 0x1dc2064c6130de6 0x3243b480d19552 0x39c3c240c98942) (w 0x1b3c36982ef1302 0x324452876104d2 0x35a465140c98942 0x3f41d0836b0872))) (q (q (w 0xd401e80c901c6 0xd60558a0b0d8e 0x57a064c02d1611 0x3240de81810126) (w 0x1ac01e84f901c6 0x228450586c710ee 0xd4064c851005a 0x260436940358156)) (q (w 0xa3c3a940ab84d2 0x1e5418d86d304d2 0x200c4038149004e 0x13e43e340e7800a) (w 0x29c0d8801081d3 0x43c01e80e900b6 0x21c071810b020a 0x1b1c25084c70122)))) (q (q (q (w 0x4601a80c31416 0x1ac19e87f10029 0x1b3a053c0c30926 0x9a45df846b140e) (w 0x1c4c41187550c2e 0x38c06840eb8fd2 0x31ac27780e90032 0x4bc1ca87468033)) (q (w 0x3463ad874d0636 0x153c16c8c610bf1 0x1dc45df86cf00f6 0x1c4c34680d104d2) (w 0x1d6a074c0eb0fd2 0x38c27c879f18ca 0x3ac004801901d2 0x39c00880a7007a))) (q (q (w 0x401a8a0b0d8e 0x128405580d08023 0x204c035810f18d6 0x17ac34a882b000a) (w 0x1b4c1d183c2814f 0x130430f847108f2 0x4a43c2898108aa 0x131c04382bd01c6)) (q (w 0x212400288130942 0x1a5444587d31056 0x282c36a86c70bd6 0x227c1b380f88157) (w 0x1d8413483eb07e6 0x29c01e897d0156 0x21cc3e9882b0bba 0x4601a80010022))))) (q (q (q (q (w 0x1400880c9102d 0x13bc00482d68023 0x44005403598d6 0x1e5418d85128023) (w 0x1440b88030292 0x2ae0008011014f 0x1a3a053c0a70001 0x20cc4158adb1842)) (q (w 0x1ab418d83d48193 0x32606480e78a26 0x2cbc0648435115d 0xb5c6a480891a1e) (w 0x440558baf096e 0x1e7401c8b088193 0xe608781090876 0x2ab423f83930589))) (q (q (w 0x1ab4150800509be 0x184c4a489eb1332 0x400885130632 0xe3465c879e81d3) (w 0x358c074874d1302 0x2e418d8039007a 0x144c35689991262 0x2e605580110c26)) (q (w 0x20bc074cac506ed 0x3244f580b901d7 0x28bc11440b98022 0x32635682d9044a) (w 0x8e402d8d5f0159 0x50c50d808904aa 0xb8c3d586e30da6 0x32441788a110ee)))) (q (q (q (w 0x2ebc25b8d49007a 0x2ac0088001057a 0x16e05c86131262 0x90a056c537081d) (w 0x2efc0408a490a6e 0x17e207ac82b0eaa 0x2fd41e28ad9056e 0x1ad40cc82750a9e)) (q (w 0x11041ec8c2d194a 0x2b44c040f7845e 0x1d340408a490486 0x407a831b01ee) (w 0x136416c89eb1332 0x252449884d7062a 0x4405c805b0c26 0x4402d89eb01d6))) (q (q (w 0x11ac30b800a80b7 0x144c18d879b0622 0x21245fc803d1076 0x4c00b881f10a2) (w 0x44055805b001a 0x132c54440118002 0x95421784a1098e 0xc6c36986f10672)) (q (w 0x200c40b81490f2a 0x4202dc001000a 0x1162025c05b0096 0x6fc001839f01ca) (w 0x132c24740038022 0x131c048808f0196 0x95413487530942 0x5243ca831b0da6))))))))) (q (q (q (q (q (q (q (w 0x40028803102e 0x61c5d3405b8022 0x31ac277806b091e 0x12a055c1bf0b5e) (w 0x29c001c05b0006 0x2cbc02e8d548097 0x137c0a8405b97a6 0x70c637805d00b2)) (q (w 0x16c56d80e718d6 0x144c356831505b2 0xc02580110002 0x2cbc110878880b7) (w 0x29e68780890f56 0x20bc056c9eb01d1 0x2ebc05386e28173 0x20bc3f4868d0172))) (q (q (w 0xc02d88af005a 0x2ec289404b8096 0x184c4cc825d0536 0x1d54014882c80b7) (w 0x32407b805b0053 0x144c356831505b2 0x14c4002825d0106 0x282c35980010022)) (q (w 0x12c30989491332 0x344c0a1405b8006 0x2e415e87ab10ee 0xc025805b105e) (w 0x30442640018002 0x201c40f885106a6 0xd341a387bd1086 0x1400885310002)))) (q (q (q (w 0x22468780cc8003 0x27404684b705ae 0x140008041175e 0xc412e87ac8007) (w 0x110c51f8b2f00f6 0x10419386ed028a 0xe00180050002 0x461938401051d)) (q (w 0x12840718a0b0d8e 0x12e00580030002 0x56c1f186cd00a1 0x4428680e307b2) (w 0x1045d782ab00f2 0x184c4cc85eb000a 0x9740008a0b0d8e 0x46005804b0006))) (q (q (w 0x1c401080431515 0x184c4cc80b3007e 0x44001800b0002 0x1b3403d804e8043) (w 0xa405980fd165e 0x17ac4cc89491262 0x1402083270c26 0x4401089eb0002)) (q (w 0xa1c5a240038006 0xc404384c7093a 0x9741214011975e 0x1743938bd7033e) (w 0x1045e98b2f00f6 0x43098949000a 0x31ac68782d68043 0x440108b448063))))) (q (q (q (q (w 0x1040018baf0062 0xa3a008c0050002 0x2ebc1cf802b13fe 0x402080030022) (w 0x11bc0144011800a 0x184c4cc89491262 0x2cbc042807b13d6 0x2c4c3768c6b01fa)) (q (w 0xc00280010082 0x3f404240218022 0x6fc01a8bd71002 0x17458686548053) (w 0xc0148bd3165e 0x4400080050082 0x405980208007 0x1e22001c0030022))) (q (q (w 0x2243d58b2f02ca 0xb45d786e30062 0x44056802e8023 0x40208003105e) (w 0x1746124003800a 0xbec5e98b2f15d6 0x31ac0b980528023 0x4419d8b45027e)) (q (w 0x35542484021975e 0xbec07e8b2f0932 0x1bb46358bd30276 0x1402080211626) (w 0x28c5ff871c8043 0x286c0af812901c6 0xc2401040298112 0x3092016c0010006)))) (q (q (q (w 0xf1415a813b18d2 0x182c652840704ea 0xbe1178c2d18d6 0xc9c27780190045) (w 0x66002804118d6 0xc545fa807908fd 0x37c16c89eb066e 0x182c635802f05ea)) (q (w 0x8bc61680050082 0x1fa4346802d0042 0x62011c0030002 0x10401680230012) (w 0x450586c7000a 0x182c56b800b0006 0x402080030042 0xa0200cc02d000a))) (q (q (w 0x1614067831500f2 0x27ac3f487130b4e 0xf643058ad70156 0xb401782d9045e) (w 0x1402080030042 0x200400580190002 0xc010802d0c16 0xe00280010082)) (q (w 0x3441f87270139 0x213200cc0170026 0x21c12e85eb0d9a 0xc428881f01fa) (w 0x8e00080050082 0xac01184af0621 0xc00c835506a2 0x6600080050082)))))) (q (q (q (q (q (w 0x640aa813d17a5 0x10400180170026 0x212200cc001000a 0x1ec32a877106a6) (w 0x2f40b78779165e 0xd1c006834d064e 0x67c33340238026 0x2cbc12e82d500f6)) (q (w 0xb617d80fd010e 0xc9c30b811709f1 0x212450586c70016 0x24146cc402f9076) (w 0x1b5442683a511fe 0x9743098a0b1292 0x20ec01783530016 0xb43bc8347069a))) (q (q (w 0x207c42880230032 0x419380050082 0xfe436940018006 0xca001c31b0de2) (w 0x42b180050512 0xdec2c882cc8033 0x2c7467d81c70fa2 0x121405440238ac6)) (q (w 0x203440d842f0ee6 0xb42016c001000a 0x131a017c00100c2 0x1240174033850e) (w 0xb400080db0122 0xb600084dd0092 0x118c09484090845 0x31f401e8b3b152a)))) (q (q (q (w 0xfa449886d50faa 0x9c3a986131416 0xbe002880d1036 0x328401fc08b0f95) (w 0x9bc5e980a118d6 0x44420b404381fa 0x1d8c1f487d48097 0xb9406e404f9156)) (q (w 0x11cc42987e3114a 0xf4219804f08ea 0x184c49882150096 0x17b44d08a0b0daa) (w 0x1bc18d86428097 0x12c41287a10b26 0x1a3401780fd0086 0x10e2f586330fd2))) (q (q (w 0x6f413d820b04a5 0x1941494007800e 0x9342c2822c8097 0x1b3c0f8857d04aa) (w 0x220c1778737074a 0x22044c6877f10da 0x10c003804b1112 0xb40178001092a)) (q (w 0x202a016c61313a6 0x274c40a89dd0e6e 0x10e00288130c26 0x20b43d482210f0d) (w 0x31f4174801c8097 0x46c34383e10486 0x1d54040825b07d2 0x1a34505863b104e))))) (q (q (q (q (w 0x762f5866b0fd2 0x13e3b18b6f0f51 0xc6c3a388e70619 0x13c0fd83e10e9a) (w 0x18cc33587e90d1a 0x353c05740518bd6 0x22c0be88aa80a7 0x282c36a8039007a)) (q (w 0x220a02dc043175e 0x2094436898d1986 0x2cba030c61313a6 0x19607e8c6b0922) (w 0x11d43ea81ab11dd 0x19ac030805b00a6 0x10c01c803d0bd6 0x2f5c035402d805a))) (q (q (w 0x12f2021c39f09b6 0x121418d84c9025e 0x206c40587730f2a 0x13940df8803101a) (w 0x1374024808f0066 0x400280db0122 0xbc0df80428067 0x1d8a017c02d0066)) (q (w 0x67c3a089bd04b6 0x43c3368b0900f6 0x2dc07940338cd6 0xf3449d863d1b32) (w 0x28c1ec809506da 0x25643ea857315c2 0x1b1c4078001007a 0x1b742758a0b0daa)))) (q (q (q (w 0x1440d880d0fd2 0x2041f48bf28087 0x1e5402180690ea6 0x202c30980571262) (w 0x200c3da880f101a 0x3522021c02f000a 0x11ac231815b01a6 0x16e06b82af021e)) (q (w 0x34c16c86e10151 0x1d0409e8d5504aa 0x57c0ad807b0112 0x1862f5800101fa) (w 0x2f8c3b6878100ad 0x1daa037c48517ca 0x24ec3b6877d00ae 0x1bc31485e707b2))) (q (q (w 0x1fa4398800100c2 0x2c34018802f00b6 0x21ea030c043005a 0x18e44d87e300c6) (w 0x2c34018805b00c2 0x220a02dc02d0086 0x21b43d0814303f6 0xbc018805b104a)) (q (w 0x16e0168043161a 0xf641f4893b0e95 0xcc01e8c290faa 0x4ec5e9829300a6) (w 0xbc0008c6b05ae 0x16c0168043161a 0xb62f5866b0fd2 0x7641984850039))))))) (q (q (q (q (q (q (w 0x20412d83e901d9 0x3f448f80d106ca 0x1a3423a806f007a 0x85400e846b0fd2) (w 0xb410a801d00c6 0x7602d8043005e 0x743ae808100cd 0xc200ec02f00b6)) (q (w 0x474025402d975e 0x130c11982ab007a 0x208c017c0010cc6 0x93c01780368063) (w 0x100c28785990556 0x43f4868d0062 0x100c2878027005a 0xbe00e80050002))) (q (q (w 0x1cc22382330079 0xb4017883310f6 0x9c2618a0b0daa 0x198c00284030a1e) (w 0x143a016c01d0002 0x14013850b12da 0x185a017c0010b32 0xf43e386bb1846)) (q (w 0x83c635800909de 0xc600e80010522 0x6cc24f80750a15 0xce07e8c8b05ce) (w 0x31436782d9137d 0xcc09e825504e2 0x2f4c59780a10126 0x6d201bc00101fa)))) (q (q (q (w 0x2f84367825504c2 0x43aa8adb1056 0x10e30989d30de6 0x6cc1238be70b71) (w 0x36240698bab013e 0x2ddc00780d5083a 0x4224810f00d6 0x1e7c23d861680b7)) (q (w 0x1bc43a389810ed6 0x1df2030c7e90d1a 0x184177829d192e 0x1c021805b007a) (w 0xdc346804b092a 0x1fa450586d5005a 0x7401780310002 0x12ac1548304800f))) (q (q (w 0xa242528567021e 0x40038035006e 0x1e00e802f005a 0x14241d883e5079d) (w 0x75467981891156 0x1d1c0f8821104aa 0x18cc18e8143128e 0x17ac03987af0d1a)) (q (w 0xbc45280310fd2 0x1f8c44d8833003a 0xb4003876910f6 0xd400187ae8063) (w 0xbc00388330062 0x2b6c3584003803a 0x2b3465140078eaa 0xc441ec846b0eee))))) (q (q (q (q (w 0xf450586c7155a 0xc00e802f0072 0x20b4040844a8063 0xd63aa88231056) (w 0x7ec07e83e10e95 0xd4027806d00a2 0xb401c803d0062 0x19ac00e802f0006)) (q (w 0x10fc50640318bd6 0x137c01ac3110446 0x2c340008c6b05ae 0xc600e802f0062) (w 0x1c040825b0099 0x50c3a640078eaa 0x17ac33583e10eb6 0xdc0fd804e806f))) (q (q (w 0x17ac3468031000e 0xbc001802d0fd2 0x19ac0294007803a 0xc003802d0bd6) (w 0xa440b7876e8007 0x13bc2478503092e 0x104004800118d6 0x14fc0004007800a)) (q (w 0xbcc08f401d800e 0x4f40c88047018a 0xcc049805504e2 0x3f45e98c8b165e) (w 0x1c00e801f1002 0xc02080010012 0x1940204007800a 0x343c50a401d800a)))) (q (q (q (w 0xb6376833b175e 0xc0208b0b05ad 0x4ec00e802f800a 0x31ac01680fd17a6) (w 0x140018041000e 0x328c1b58d68803b 0x38c078402d8742 0xc9c50586c7005a)) (q (w 0x41488c6b0056 0x140018041003a 0x1e401a402b800e 0x2c3416b80010522) (w 0x10400e8c6b0056 0x215a015c0050006 0x1e340b78769175e 0x31ac00e82910056))) (q (q (w 0x1400180410002 0x2ebc25b803e803b 0x2f4c597805d1626 0xae0028041168a) (w 0x2f5c0cf89bd0149 0x17403d80fd005e 0x1045a28bd3165e 0x1c2f5866b000a)) (q (w 0xb600e800300be 0xb405a802b1111 0x2ebc5e98b2f00ba 0x140208b13168a) (w 0xae00e80070006 0x2cbc02e82ab0ca9 0x14001804117a6 0x198a003c02b000e)))))) (q (q (q (q (q (w 0x1c400800100f2 0x1e015801d0006 0x1040858aa702b5 0x74003802b800a) (w 0x13bc4ba40038006 0xecc5b08378800f 0x139c5f4881503e2 0xf454a8107124e)) (q (w 0x1c3b9835f0906 0xfa431486970856 0x4fc1dd84c70ea6 0x1fa436e8027101e) (w 0x184c4e98931000a 0xf423b8122800f 0x14050877309fa 0x64002880d000e))) (q (q (w 0x8ac0ca851a800f 0x6340c08185031e 0x240618c6b09de 0x417b8021000e) (w 0x33843c240078006 0x13e43c2401d8e96 0x280c505402d8efa 0x2041f48d3a805f)) (q (w 0x1a407f875308ce 0xc6002880d007a 0x13a43a9825f02b5 0x417b880d0062) (w 0x24c440983bb004e 0x1c00280030c26 0xed41a086d28067 0x277460b83d70b06)))) (q (q (q (w 0x10c430f8be9102a 0x1a344e980330ee6 0x17742cc87e90c26 0x203c3da88030042) (w 0x14000800305ee 0xe7c1cd4033800e 0x400280270ac6 0x16640198531086e)) (q (w 0x9c0008003000e 0x1bbc0184033800a 0xb12018c005004e 0xa8418c84e91682) (w 0x1b4c335893105b2 0xc42f586130236 0x845d4875304b6 0xc17b880d1006))) (q (q (w 0x1c00280270002 0xfa42ab40318066 0x119c3a983650102 0x203401e8069021a) (w 0x5da01ac005004e 0x11dc0b8875304e6 0xcc0188773006a 0x417b8005101a)) (q (w 0x22da018c0070006 0x3614118803b1992 0x5846418059059a 0x4ec2b18b0f0376) (w 0x43c5fc83fb1612 0xce635800100d2 0x1dbc35d847709f5 0xde0708758806b))))) (q (q (q (q (w 0x2041f4835f0039 0x1b7401a8d0f006e 0xf430989310fd2 0x740778880803b) (w 0xfec50580e30d8e 0x76019803d18d6 0x94687839f08ad 0x840088033003a)) (q (w 0x31ac001800105ee 0x3c2008c0070062 0x31ac0088b0d0216 0x202a003c0070062) (w 0x17f40f681f10286 0x1b4c378825505b2 0x9c3ca80190636 0x4600288030082))) (q (q (w 0x137410a846b018d 0x8407e851905aa 0x4417d80010882 0x12e200ec003000e) (w 0x1e843e5831b0ab2 0x9fc00e8405104a 0x3f417d84410a32 0xc00380110012)) (q (w 0x43c151806a803b 0x12422d40098012 0xd7c10a83d901b6 0x13cc000807708ee) (w 0x2401e87e90dba 0x1c00884f30042 0x1502012c01d0006 0xb64256819f131a)))) (q (q (q (w 0x1b4c37886f304aa 0xf418d836b0c26 0x2441287a11102 0xc00380110042) (w 0x6cc00d4009804a 0x124c19e8991002a 0x44061800100d6 0x26200ac003000e)) (q (w 0x20b430b836b0232 0x208c41583710eea 0x6e50586c70eaa 0x1d1c012c1d70f51) (w 0x184c4e987e90d1a 0x17142de8ae88063 0x67c13f846b0a82 0xb6416a82d312e6))) (q (w 0x17742cc836b0062 0x1bcc0bf8a0b0d8e 0x1e4444f40318c26 0xc44398d6512fa) (w 0x4400084a10036 0x1b5401e801d000e 0x17b44d084331416 0x4600480150006))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,240),(1,16644587635),(2,55),(3,13020405875),(4,1035951072617586734),(5,114),(8,8486376054705193599008),(10,1013428126678409262),(12,136904700747822),(13,8486186900222309490746),(14,106662896492590),(15,1085491218274721838),(16,136904231632929),(17,9187564043226247086263),(18,4036647237071754145427026518155066881234698268),(19,119309226369078),(20,8301687931539043344471),(21,10470088737),(22,103371643763935071948701718),(23,1035891142120103958),(26,569498362639491122307791511574),(28,126458267099183),(30,1753174),(32,12214255649),(34,1044962122311319752),(40,55314112307139395025494048),(43,30226724568576032986365981),(75,968374534997590063),(88,13355929156955450859567),(94,107212048482320),(95,94906432494147804185616411),(108,1597611),(109,132502560841774),(124,58829979648070),(191,196828017123363),(205,123709890822338),(228,8486331036855224827951),(244,132506252411074),(262,56630687907854),(313,136905372786833),(327,123709555228817),(343,1008892084344012832),(357,11142509040738016550950),(403,704545),(425,1040455772025577518),(504,12415631392),(509,8486326515111373619247),(522,465522895143708307142464802077541291606022),(550,30226687684108831536250908),(558,136905372786902),(600,8486331036855090610223),(603,126456119320623),(636,12618090917005437362198),(713,11806925099258993901600),(757,432),(773,1121520015293997209),(777,424),(778,58830046847058),(793,3547451),(794,1441184319573041169),(810,648596970684858415),(817,132506252443793),(821,3547439),(833,32989308665882),(852,26391433527334),(867,3514711),(873,4026925088),(883,702641815480746012),(889,3481959),(891,66527433523256),(931,1441184320109936669),(936,481941791085092944),(1000,1121528812863414441),(1012,413),(1024,85772108693537),(1084,8486204898674880069660),(1176,3481935),(1244,85772108251169),(1246,11142315338119445266446),(1257,3481963),(1285,428),(1414,15503646855),(1423,136905372786883),(1434,5387097863744825712655),(1440,1121528813870317752),(1532,968374534997622918),(1548,1085497267669303441),(1617,12618608837559453409302),(1627,100615448510488),(1634,55497439296893703018447289698463531025),(1699,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x38c651846b03d1 0x450586c70022 0x460048015007a 0x24008801f1001) (w 0x6400e80070002 0x15c40540098006 0x1c3ca880f0f6a 0x4600280411006)) (q (w 0x4440684030a1d 0xc6c369825b0ea6 0x200c02080270f2a 0x240038001000a) (w 0x12c415681c88023 0x5600087d10bf6 0x1d1c3d180250f4d 0x184c4e987e90d1a))) (q (q (w 0x1e9c1b588788033 0x11ac071802e803b 0x164a00fc01505aa 0xbec00c82af1a8e) (w 0x1774000859905b2 0x1bcc0bf87e90d1a 0x1a0a012c03d0c26 0xc6c169827f017e)) (q (w 0xabc017801d01c6 0x5400f846b033e 0xf401285eb0c66 0xc00480070072) (w 0x14400d401d8022 0xbc0cd80e30cc6 0x7423584a3094e 0x40088039007a)))) (q (q (q (w 0x7e00180070012 0xb6417d80190035 0x5fc00f8015051e 0x742ee80010b32) (w 0xe401e86130de6 0xc00380090022 0x59401486e6802b 0x38c01688011372)) (q (w 0xac50583fb0d8e 0xc9c010860b096e 0x1c0018011002a 0xfc45a040118012) (w 0x200c01387950636 0x195200ac001000a 0x43c04b815f001e 0x540008b0d04e6))) (q (q (w 0xc00380090022 0x1c22e8000800f 0x82003c0030022 0x4400380410046) (w 0x2c00080050006 0x38c07e80348007 0x4c00b8bf9007a 0xc0028807001a)) (q (w 0xfa407c884c800f 0x20ec06c80db017a 0x2fe401e884906d6 0x340008013002e) (w 0x140018807107e 0x3441f800707f6 0x140018807002e 0x19ac65b82ca800f))))) (q (q (q (w 0x11d437b85eb05de 0x11442c819f0a9e 0x1c58f83530a9a 0x441f8bf9007a) (w 0xd1c1a8800d069a 0x1440380170026 0x10ac22640078006 0x331420a86350c2a)) (q (w 0xf9404d807d00fe 0xe943a8820d07be 0x36c05e883b109a 0x36442187bd0002) (w 0xf41b584f3103e 0x1a34002880717f2 0x1b1c30989310fd2 0x3400b80071416))) (q (q (w 0x2600188490026 0xf427c80e307f5 0x1b1c002880717f2 0x4c00680171416) (w 0xc41d80091092 0x95460c40098016 0x26f43548585166a 0x20ec42681fb0162)) (q (w 0x17ac309866b13a6 0x241a9854d033e 0x5c403881f000e 0xd3400683470026) (w 0x280010006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h62 h79 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4032,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1044,Z2056,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u39 Z310 39),Z4135,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1236,Z2240,Z3589⟩,⟨Z546,(R Z1441 u96 96),Z2458,Z3805⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4054 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R (R Z2115 u109 109) u121 121),Z3317⟩,⟨⟨Z378,Z4154,Z378,Z378⟩,(R u18 Z1299 18),Z2265,Z3639⟩,⟨(R Z613 u80 80),(R u32 Z1514 32),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z922,Z1850,Z2878,Z3952⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3441⟩,⟨(R u1 Z426 1),Z1355,(R Z2302 u61 61),Z3718⟩,⟨Z675,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨Z962,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4117,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1196 32),(R Z2218 u111 111),Z3536⟩,⟨(R Z510 u66 66),(R u32 Z1401 32),(R u126 Z2374 126),Z3762⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1742 98),Z2673,Z3912⟩,⟨(R u82 Z1000 82),(R u39 Z2016 39),Z3086,(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1071 u93 93) u117 117),Z2064,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨(R u79 Z328 79),Z4139,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1247,Z2249,Z3602⟩,⟨Z554,Z1455,(R (R Z2482 u111 111) u128 128),Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2757,Z3936⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3327⟩,⟨⟨(R Z401 u80 80),(R (R Z4159 u117 117) u121 121),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u82 Z1316 82),Z2269,Z3651⟩,⟨Z618,(R (R Z1547 u93 93) u96 96),(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨Z935,(R u39 Z1868 39),(R Z2884 u55 55),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4092,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1167,Z2170,Z3458⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),Z2333,Z3725⟩,⟨Z706,(R u98 (R u65 Z1692 65) 98),(R Z2644 u123 123),Z3886⟩,⟨Z966,(R u98 Z1949 98),Z2965,Z3999⟩⟩,⟨⟨⟨Z277,(R Z4121 u121 121),Z277,Z277⟩,(R u32 Z1202 32),(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨Z520,(R u32 Z1407 32),(R u63 Z2388 63),Z3773⟩,⟨(R u32 Z791 32),(R u39 Z1752 39),Z2681,Z3916⟩,⟨(R u82 Z1010 82),(R u39 Z2020 39),(R Z3093 u59 59),(R Z4018 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4043,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),Z2074,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z334 79),(R Z4144 u117 117),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1259,Z2254,Z3617⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),(R (R Z2487 u80 80) u128 128),Z3823⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R u126 Z2794 126),Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4062 u93 93) u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3337⟩,⟨⟨(R Z405 u80 80),(R Z4165 u121 121),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1328 82),Z2275,Z3684⟩,⟨Z637,(R u32 Z1623 32),Z2594,Z3858⟩,⟨Z940,(R u34 Z1906 34),Z2904,Z3981⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4096,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1180 u95 95) u119 119),Z2185,Z3493⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),Z2344,Z3737⟩,⟨(R Z721 u80 80),(R u98 Z1730 98),Z2652,Z3900⟩,⟨(R u18 Z972 18),(R (R u39 Z1979 39) u55 55),(R Z2990 u62 62),Z4004⟩⟩,⟨⟨⟨Z288,(R Z4126 u109 109),Z288,Z288⟩,Z1215,Z2227,Z3574⟩,⟨Z532,Z1418,(R u63 (R u39 Z2399 39) 63),Z3787⟩,⟨Z795,Z1766,Z2696,Z3922⟩,⟨Z1023,Z2028,Z3112,(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4047 u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1087 18),Z2083,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z362,(R Z4148 u121 121),Z362,Z362⟩,(R u18 Z1290 18),Z2258,Z3632⟩,⟨Z575,(R u32 Z1502 32),Z2512,Z3831⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),Z2859,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4083 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1132,(R u98 Z2152 98),Z3390⟩,⟨(R u1 Z420 1),Z1337,Z2289,Z3703⟩,⟨(R u79 Z645 79),(R u32 (R Z1629 u31 31) 32),Z2610,Z3868⟩,⟨Z951,(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4100,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1187 32),(R Z2196 u59 59),Z3500⟩,⟨Z492,Z1394,Z2368,Z3746⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1736 98),Z2656,Z3907⟩,⟨(R u18 Z985 18),Z2011,(R u126 Z3010 126),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4130 u109 109) u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1229 u96 96),Z2232,Z3579⟩,⟨Z541,Z1429,Z2449,Z3795⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1793 u103 103),Z2710,Z3927⟩,⟨Z1037,Z2052,(R (R Z3119 u123 123) u128 128),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4034 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1046,Z2057,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u39 Z316 39),(R Z4136 u117 117),(R u39 Z316 39),(R u39 Z316 39)⟩,Z1239,Z2241,Z3591⟩,⟨Z548,(R Z1442 u96 96),Z2459,Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4055 u93 93) u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),Z2117,Z3318⟩,⟨⟨Z383,(R Z4155 u121 121),Z383,Z383⟩,(R u18 Z1302 18),Z2266,Z3641⟩,⟨(R Z614 u80 80),(R Z1525 u62 62),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z924,(R u39 Z1854 39),(R Z2880 u55 55),Z3953⟩⟩,⟨⟨⟨Z187,Z4089,Z187,Z187⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),Z3445⟩,⟨(R u65 Z434 65),(R (R Z1363 u31 31) u59 59),Z2329,Z3719⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z2630,Z3883⟩,⟨Z963,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z244,Z4118,Z244,Z244⟩,(R u32 Z1197 32),(R (R Z2219 u111 111) u123 123),Z3538⟩,⟨Z512,Z1403,(R u126 Z2375 126),Z3763⟩,⟨Z788,(R u98 (R Z1745 u66 66) 98),Z2678,(R Z3913 u117 117)⟩,⟨(R u82 Z1007 82),(R u39 Z2017 39),Z3087,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4040 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1074 u93 93) u117 117),Z2065,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z329,Z4141,Z329,Z329⟩,Z1248,Z2250,Z3613⟩,⟨(R u79 Z555 79),Z1464,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3813⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R Z2778 u62 62),(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4059 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3328⟩,⟨⟨Z402,(R Z4160 u117 117),Z402,Z402⟩,(R u82 Z1319 82),Z2270,Z3680⟩,⟨Z625,(R u32 Z1617 32),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z936,Z1872,Z2897,Z3957⟩⟩,⟨⟨⟨Z194,(R Z4093 u117 117),Z194,Z194⟩,(R Z1176 u95 95),Z2172,Z3488⟩,⟨(R u65 Z443 65),Z1369,Z2336,Z3726⟩,⟨(R Z718 u80 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨Z967,(R u98 Z1950 98),Z2968,Z4000⟩⟩,⟨⟨⟨Z281,Z4122,Z281,Z281⟩,Z1211,Z2223,Z3543⟩,⟨Z521,(R u32 Z1411 32),(R u63 (R u39 Z2390 39) 63),Z3774⟩,⟨Z792,(R u39 Z1763 39),Z2682,Z3918⟩,⟨(R u82 Z1011 82),(R u39 Z2021 39),(R Z3094 u59 59),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1081 18),Z2076,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z340 79),Z4145,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1264,Z2255,Z3618⟩,⟨Z562,(R (R Z1473 u31 31) u61 61),Z2488,Z3826⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2795,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4063 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R u98 Z2145 98),Z3339⟩,⟨Z406,(R u82 Z1329 82),Z2281,Z3686⟩,⟨Z638,(R u32 Z1626 32),Z2597,Z3860⟩,⟨Z941,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4097 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2191 u59 59),Z3495⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),(R Z2354 u62 62),Z3738⟩,⟨Z722,(R u98 Z1731 98),Z2653,Z3901⟩,⟨(R u18 Z974 18),(R (R u39 Z1982 39) u55 55),(R Z2991 u62 62),Z4005⟩⟩,⟨⟨⟨Z289,(R Z4127 u109 109),Z289,Z289⟩,Z1218,Z2228,Z3575⟩,⟨(R Z533 u15 15),Z1423,Z2435,Z3789⟩,⟨(R u32 Z796 32),Z1770,Z2697,Z3923⟩,⟨Z1025,Z2029,Z3113,Z4025⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u18 Z1088 18),Z2086,(R u63 Z3272 63)⟩,⟨⟨Z363,Z4149,Z363,Z363⟩,(R u18 Z1293 18),Z2259,Z3633⟩,⟨Z585,(R u32 Z1503 32),Z2513,Z3832⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),Z2871,Z3948⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4084 u109 109),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1135,(R u98 Z2154 98),Z3397⟩,⟨(R u1 Z421 1),Z1341,(R Z2297 u61 61),Z3704⟩,⟨(R u79 Z646 79),(R u32 (R Z1630 u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z952,(R u34 Z1918 34),(R Z2911 u128 128),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4114 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1190 32),Z2205,Z3517⟩,⟨Z497,(R u32 Z1395 32),(R u126 Z2369 126),Z3756⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1737 98),Z2665,(R Z3908 u109 109)⟩,⟨(R u82 Z997 82),(R u39 Z2013 39),(R Z3015 u121 121),Z4009⟩⟩,⟨⟨⟨Z300,(R Z4131 u109 109),Z300,Z300⟩,(R Z1230 u96 96),Z2233,Z3582⟩,⟨(R u79 Z543 79),Z1430,Z2450,Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1794 u103 103),Z2719,Z3929⟩,⟨Z1038,Z2053,(R (R Z3120 u123 123) u128 128),(R Z4029 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1048,(R Z2059 u103 103),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R u39 Z319 39),Z4137,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1242,Z2242,Z3595⟩,⟨(R u79 Z550 79),(R Z1446 u96 96),Z2460,Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2753,Z3934⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4056 u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),(R u34 Z2119 34),Z3321⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,(R u18 Z1303 18),Z2267,Z3642⟩,⟨(R Z616 u80 80),(R u126 Z1545 126),(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨Z926,(R u39 Z1866 39),(R Z2881 u55 55),Z3954⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4090,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3451⟩,⟨(R u65 Z437 65),(R (R Z1364 u31 31) u59 59),Z2330,Z3721⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨Z964,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z275,(R Z4119 u117 117),Z275,Z275⟩,(R u32 Z1199 32),(R Z2220 u123 123),Z3539⟩,⟨Z515,Z1404,(R Z2377 u109 109),Z3764⟩,⟨(R u32 Z789 32),Z1746,Z2679,Z3914⟩,⟨(R u82 Z1008 82),(R u39 Z2018 39),Z3091,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1075 u93 93) u117 117),Z2067,(R u126 Z3220 126)⟩,⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1251,Z2252,Z3614⟩,⟨(R u79 Z556 79),(R (R Z1469 u31 31) u61 61),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3816⟩,⟨(R u82 Z902 82),(R u34 Z1814 34),(R Z2779 u62 62),Z3938⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4060 u93 93) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3333⟩,⟨⟨(R Z403 u80 80),(R Z4162 u121 121),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1323 82),Z2271,Z3682⟩,⟨Z627,(R u32 Z1618 32),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z937,(R (R (R Z1899 u103 103) u109 109) u117 117),Z2898,(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4094 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1177 u95 95) u119 119),Z2174,Z3489⟩,⟨(R u65 Z446 65),Z1375,Z2338,Z3733⟩,⟨(R Z719 u80 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨Z970,(R u39 Z1959 39),Z2969,Z4002⟩⟩,⟨⟨⟨Z282,(R Z4124 u109 109),Z282,Z282⟩,Z1212,Z2224,Z3553⟩,⟨Z522,(R u32 Z1412 32),(R u63 Z2394 63),Z3784⟩,⟨(R u32 Z793 32),(R u39 Z1764 39),Z2690,Z3920⟩,⟨(R u82 Z1012 82),Z2025,(R Z3096 u59 59),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4045 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1082 18),Z2077,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z343 79),Z4146,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1286 u93 93) u121 121),Z2256,Z3619⟩,⟨Z565,Z1500,Z2499,Z3829⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R u126 Z2799 126),Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u98 Z2148 98),Z3341⟩,⟨(R u1 Z414 1),(R u82 Z1331 82),Z2283,Z3688⟩,⟨(R Z639 u15 15),(R u32 (R Z1627 u31 31) 32),Z2598,Z3861⟩,⟨Z948,(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4098 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R Z2193 u59 59),Z3496⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),(R Z2355 u62 62),Z3739⟩,⟨(R Z723 u80 80),(R u98 Z1732 98),Z2654,(R Z3902 u93 93)⟩,⟨(R u18 Z981 18),(R (R u39 Z1983 39) u55 55),(R u126 Z3003 126),Z4006⟩⟩,⟨⟨⟨Z293,(R (R Z4128 u109 109) u117 117),Z293,Z293⟩,Z1224,Z2229,Z3577⟩,⟨(R Z534 u15 15),Z1424,Z2446,Z3791⟩,⟨(R u32 Z797 32),Z1780,Z2699,(R Z3924 u93 93)⟩,⟨Z1027,Z2031,Z3117,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4051 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1089 18),Z2094,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z369,Z4150,Z369,Z369⟩,(R u18 Z1296 18),Z2261,Z3635⟩,⟨Z595,Z1506,(R (R Z2539 u117 117) u121 121),Z3833⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2872,Z3950⟩⟩,⟨⟨⟨Z173,Z4085,Z173,Z173⟩,Z1141,(R u98 Z2157 98),Z3422⟩,⟨(R u1 Z423 1),Z1343,(R Z2299 u61 61),Z3706⟩,⟨(R (R Z669 u93 93) u109 109),(R u32 (R Z1631 u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z960,(R u34 Z1922 34),Z2920,Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4115,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1191 32),Z2211,Z3521⟩,⟨Z504,(R u32 Z1399 32),Z2370,Z3758⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1739 98),Z2670,Z3909⟩,⟨(R u82 Z998 82),(R u39 Z2014 39),Z3071,Z4010⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4133,(R u39 Z304 39),(R u39 Z304 39)⟩,(R Z1234 u96 96),Z2235,Z3585⟩,⟨(R u79 Z544 79),Z1436,Z2453,Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1795 u103 103),(R (R Z2721 u55 55) u61 61),(R Z3930 u109 109)⟩,⟨Z1039,Z2054,(R (R Z3122 u123 123) u128 128),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1052,(R Z2060 u103 103),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R Z321 u15 15),(R Z4138 u121 121),(R Z321 u15 15),(R Z321 u15 15)⟩,Z1245,Z2247,Z3596⟩,⟨(R u79 Z551 79),Z1452,Z2472,Z3809⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2756,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4057 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3325⟩,⟨⟨(R Z400 u80 80),(R Z4158 u117 117),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1306 18),Z2268,Z3644⟩,⟨(R Z617 u80 80),(R u126 Z1546 126),(R u34 (R u18 Z2561 18) 34),Z3845⟩,⟨Z934,(R u39 Z1867 39),(R Z2883 u55 55),Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4091,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1161,Z2166,Z3456⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),Z2331,Z3722⟩,⟨Z704,(R u98 (R u65 Z1689 65) 98),(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨Z965,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z276,Z4120,Z276,Z276⟩,(R u32 Z1200 32),(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨Z516,(R u32 Z1406 32),(R u63 Z2385 63),Z3765⟩,⟨Z790,(R u39 Z1751 39),Z2680,(R Z3915 u121 121)⟩,⟨(R u82 Z1009 82),(R u39 Z2019 39),(R Z3092 u59 59),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2070,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z332,(R Z4143 u117 117),Z332,Z332⟩,Z1254,Z2253,Z3616⟩,⟨(R u79 Z557 79),(R (R Z1470 u31 31) u61 61),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3817⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R u126 Z2793 126),Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4061 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1119 82),(R u34 Z2132 34),Z3335⟩,⟨⟨(R Z404 u80 80),Z4163,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1325 82),Z2273,Z3683⟩,⟨Z628,(R u32 Z1620 32),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z938,Z1905,Z2901,Z3959⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4095,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1179 u95 95) u119 119),Z2179,Z3491⟩,⟨(R u65 Z447 65),(R Z1388 u95 95),Z2342,Z3735⟩,⟨(R Z720 u80 80),(R u34 (R Z1729 u2 2) 34),Z2647,Z3899⟩,⟨(R u18 Z971 18),(R u39 Z1962 39),Z2975,Z4003⟩⟩,⟨⟨⟨Z287,(R Z4125 u109 109),Z287,Z287⟩,Z1214,Z2226,Z3572⟩,⟨Z528,(R u32 Z1413 32),(R u63 (R u39 Z2396 39) 63),Z3786⟩,⟨(R u32 Z794 32),(R u39 Z1765 39),Z2691,Z3921⟩,⟨Z1021,Z2026,Z3111,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1083 18),Z2080,(R u63 Z3270 63)⟩,⟨⟨(R Z349 u103 103),(R Z4147 u121 121),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1288,Z2257,Z3620⟩,⟨Z572,(R u32 Z1501 32),Z2511,Z3830⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R Z2802 u117 117),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1130,(R u98 Z2151 98),Z3357⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),Z2285,Z3697⟩,⟨(R Z640 u15 15),(R u32 (R Z1628 u31 31) 32),Z2604,Z3866⟩,⟨Z950,(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4099,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1184 32),(R Z2195 u59 59),Z3498⟩,⟨Z486,(R (R Z1393 u95 95) u123 123),(R u126 Z2367 126),Z3745⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1735 98),Z2655,Z3905⟩,⟨(R u18 Z983 18),(R (R u39 Z1984 39) u55 55),(R u126 Z3004 126),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4129 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1227,Z2230,Z3578⟩,⟨(R u79 Z539 79),Z1428,Z2448,Z3794⟩,⟨Z830,Z1792,Z2707,Z3926⟩,⟨Z1032,Z2051,(R (R Z3118 u123 123) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4052 u93 93),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),(R (R Z2111 u109 109) u121 121),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z377,(R Z4153 u117 117),Z377,Z377⟩,(R u18 Z1297 18),Z2262,Z3637⟩,⟨(R Z612 u80 80),(R u32 Z1512 32),Z2541,Z3835⟩,⟨Z917,(R u98 Z1841 98),Z2875,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3428⟩,⟨(R u1 Z424 1),Z1349,(R Z2300 u61 61),Z3716⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z961,(R u98 Z1932 98),Z2922,Z3992⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3524⟩,⟨(R Z509 u66 66),(R u32 Z1400 32),(R u126 Z2371 126),Z3760⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1740 98),Z2671,Z3911⟩,⟨(R u82 Z999 82),(R u39 Z2015 39),Z3085,(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4134,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1235,Z2236,Z3587⟩,⟨(R u79 Z545 79),Z1440,Z2456,Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨Z1043,Z2055,(R Z3123 u128 128),(R Z4031 u121 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
