import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568573 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783085) (lf 68725987057755) (lf 3440955)) (node (lf 720655664502898824) (lf 172627285327898) (lf 1612345848116297766) (lf 3539313)) (node (lf 120407060603019) (lf 120410282221707) (lf 132507057627309) (lf 128653330300956)) (node (lf 11879653543) (lf 48934106587159) (lf 1711438235534524524) (lf 128657893703776))) (node (node (lf 11208417415) (lf 8855301943827497320616) (lf 139103322218709) (lf 3342661)) (node (lf 12013756563) (lf 16979959965) (lf 66527500755017) (lf 3391869)) (node (lf 157231907782670) (lf 15906611405) (lf 8657969257) (lf 128655075131446)) (node (lf 10994736881380184383498) (lf 999917878962077846) (lf 8658034801) (lf 138554572243056))) (node (node (lf 2885902347) (lf 133053390700723) (lf 6376087639) (lf 3359067)) (node (lf 5838659591) (lf 1745101) (lf 1117020816129196200) (lf 105562780467216)) (node (lf 1008911880453062808) (lf 50033618214931) (lf 134156727894194) (lf 117660629778496)) (node (lf 11611234445) (lf 66526426767385) (lf 3547567) (lf 11611234445))) (node (node (lf 918828892453707914) (lf 16711688375) (lf 123709958095008) (lf 3211625)) (node (lf 7969714099905612644488) (lf 7047028807) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 96218610196615) (lf 1089990970954113170) (lf 139104664576213) (lf 2031736)) (node (lf 792729753094504590) (lf 9150593986187708924056) (lf 3326247) (lf 792729753094504590)))) (node (node (node (lf 9799024774) (lf 97318524493969) (lf 53332555767837) (lf 3350935)) (node (lf 792721505079361672) (lf 12550758555) (lf 128108608643271) (lf 3539315)) (node (lf 837755303000948874) (lf 119860459298954) (lf 1135039063399170220) (lf 138548935098396)) (node (lf 15637815465) (lf 12617996333166656798742) (lf 16980549869) (lf 138553498501216))) (node (node (lf 13745036271623) (lf 63225878454323) (lf 139103322218653) (lf 3162443)) (node (lf 46731190542357) (lf 138551351410844) (lf 13282196226605859799080) (lf 3539325)) (node (lf 1288081172219478030) (lf 6510190609) (lf 132507124990128) (lf 105565599039546)) (node (lf 129205167038635) (lf 66526426882133) (lf 8657969217) (lf 129205167038635))) (node (node (lf 10403045515) (lf 1499191) (lf 15101321431) (lf 3318163)) (node (lf 118209782161559) (lf 1468220762355195910) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 1417385) (lf 12470512451469814947858) (lf 2007157) (lf 128655746220096)) (node (lf 15906250925) (lf 123709622509769) (lf 3490073) (lf 15906250925))) (node (node (lf 3154239499) (lf 12953395353) (lf 63229100089443) (lf 3391851)) (node (lf 3959660571) (lf 14564270279) (lf 68726792478797) (lf 131951596797976)) (node (lf 127004935774343) (lf 7852466261) (lf 2039929) (lf 128657222615126)) (node (lf 1071952929991475342) (lf 12765570287955625000986) (lf 3457327) (lf 1071952929991475342)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 68725718491165) (lf 3506497)) (node (lf 3422740499) (lf 12953542813) (lf 131407143526567) (lf 3375481)) (node (lf 981886983751221386) (lf 630859) (lf 16040943847) (lf 136351119769646)) (node (lf 1400875) (lf 119311441748119) (lf 1056863) (lf 136354877866086))) (node (node (lf 110511187435657) (lf 63225610002451) (lf 9298167940976811344028) (lf 3244369)) (node (lf 1677910035) (lf 175930450911280) (lf 136904835915977) (lf 3441023)) (node (lf 123705863938193) (lf 7583899665) (lf 64329148424243) (lf 123157785346106)) (node (lf 129205167022219) (lf 66526426882121) (lf 3227907) (lf 129205167022219))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 6510321753) (lf 3539297)) (node (lf 963870386017198226) (lf 127008023044231) (lf 131407546245323) (lf 133050571571216)) (node (lf 56628003282983) (lf 120410819158163) (lf 68727329415253) (lf 138551351017536)) (node (lf 26941189349415) (lf 119311441666201) (lf 3408159) (lf 26941189349415))) (node (node (lf 96216999387271) (lf 105565331456152) (lf 133606435250403) (lf 3178861)) (node (lf 50031738724379) (lf 15638012041) (lf 139104396091627) (lf 100066027552796)) (node (lf 127005875298439) (lf 14564368595) (lf 1693423836756508760) (lf 138552827412566)) (node (lf 35737416622121) (lf 121510733439131) (lf 3359031) (lf 35737416622121)))) (node (node (node (lf 11208302727) (lf 106114751733905) (lf 123709890977949) (lf 3195205)) (node (lf 12013707411) (lf 16980074653) (lf 1071984270166769830) (lf 3539321)) (node (lf 10805813389) (lf 630797) (lf 1974385) (lf 117659958689846)) (node (lf 32438747488267) (lf 122609976533143) (lf 8658067577) (lf 136355146301546))) (node (node (lf 1006739467) (lf 133603213631667) (lf 1826911) (lf 3408215)) (node (lf 47832447000599) (lf 12953460897) (lf 132506789159081) (lf 83572547584016)) (node (lf 123708011454617) (lf 50033618231379) (lf 1666395090623021106) (lf 133053390143546)) (node (lf 3288703019) (lf 66526426865689) (lf 3350935) (lf 3288703019))) (node (node (lf 95117487743115) (lf 100617327796375) (lf 123709890961569) (lf 3359079)) (node (lf 1261056275853262868) (lf 126458200121478) (lf 131407411765419) (lf 100065759117336)) (node (lf 56628003266567) (lf 133605361344659) (lf 13724918087124272185396) (lf 1884262)) (node (lf 1360113478899417102) (lf 136904298930377) (lf 3522847) (lf 1360113478899417102))) (node (node (lf 95667109314694) (lf 1531963) (lf 1892455) (lf 3375473)) (node (lf 6107389979) (lf 58829979607051) (lf 139104127639725) (lf 117658213859356)) (node (lf 1035927981128999046) (lf 16443449557) (lf 16712016089) (lf 131956025983066)) (node (lf 62125695688721) (lf 999920078253801626) (lf 3506487) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 53332555816989) (lf 3473723)) (node (lf 792713258540826760) (lf 1414162721943142426) (lf 1612345848116068390) (lf 3359091)) (node (lf 120409073885339) (lf 129206375243915) (lf 139104127393965) (lf 131951865233436)) (node (lf 1384615) (lf 47834326425623) (lf 1711438235534524508) (lf 131956428636256))) (node (node (lf 13355901063) (lf 1466419) (lf 123709890928797) (lf 3162439)) (node (lf 14161240211) (lf 105565599924380) (lf 66527500754985) (lf 3416479)) (node (lf 157236471218198) (lf 14832738445) (lf 13577380161132188991536) (lf 131953610063926)) (node (lf 102816082665643) (lf 999917328870719638) (lf 8658034785) (lf 136355683172466))) (node (node (lf 5033385995) (lf 133053122240658) (lf 778331) (lf 3391835)) (node (lf 5838921751) (lf 14228750536) (lf 1117024664621220008) (lf 1179664)) (node (lf 1008911880453062800) (lf 63227757748243) (lf 134156727763122) (lf 119859653066816)) (node (lf 15906218155) (lf 123709622509781) (lf 3383707) (lf 15906218155))) (node (node (lf 1171471) (lf 12282306713) (lf 123709958062240) (lf 3309929)) (node (lf 1269787) (lf 729161) (lf 1071985919098699946) (lf 123155503644696)) (node (lf 127005338443943) (lf 5973385299) (lf 136355885498580) (lf 2064508)) (node (lf 1071953480082866342) (lf 1794139) (lf 3309867) (lf 1071953480082866342)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 68725987057741) (lf 3375425)) (node (lf 1543675923) (lf 102816351084699) (lf 128108608643239) (lf 3277173)) (node (lf 981870491076804746) (lf 128656552321162) (lf 16175194347) (lf 105564793733166)) (node (lf 1384585) (lf 12617996332616565440534) (lf 16980549853) (lf 128658296356966))) (node (node (lf 40133852274697) (lf 63225475784723) (lf 139103053717661) (lf 3195211)) (node (lf 116558434312338) (lf 1581121) (lf 136905372803303) (lf 3359103)) (node (lf 88521223381137) (lf 7583932433) (lf 132507124957360) (lf 1523770)) (node (lf 129204227498123) (lf 53332287348809) (lf 8657838145) (lf 129204227498123))) (node (node (lf 11476787339) (lf 170427993702438) (lf 14967070935) (lf 3375457)) (node (lf 118209782145171) (lf 1468229558448218118) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 1409192) (lf 120410953392339) (lf 68727597867123) (lf 131954281152576)) (node (lf 1417357) (lf 136904298930391) (lf 3490077) (lf 1417357))) (node (node (lf 3154239495) (lf 16711688361) (lf 194620672491619) (lf 3441003)) (node (lf 6107144219) (lf 15638012103) (lf 68727060930637) (lf 133051108442136)) (node (lf 100617059360903) (lf 7852499029) (lf 13872528070710125199448) (lf 131955757547606)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3522863) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 106114751766673) (lf 123709890978005) (lf 3522881)) (node (lf 5570224147) (lf 16980123835) (lf 1071984270166999238) (lf 3424633)) (node (lf 1279072873654468628) (lf 7315497035) (lf 16040943791) (lf 102266795671606)) (node (lf 32438747504683) (lf 122610110881991) (lf 25636634718) (lf 138553901154406))) (node (node (lf 110512261177481) (lf 11289920813158069854226) (lf 9298167940976811278492) (lf 3162451)) (node (lf 1677910023) (lf 175930450911280) (lf 136904835915945) (lf 3473791)) (node (lf 123708011454621) (lf 7584096273) (lf 63228563054643) (lf 126456320278586)) (node (lf 837765199746654346) (lf 66526426882073) (lf 3260675) (lf 837765199746654346))) (node (node (lf 13624500363) (lf 12282388647) (lf 12987084341976450695256) (lf 3162467)) (node (lf 963870386017198214) (lf 126458200129735) (lf 130307900334251) (lf 136349106503696)) (node (lf 56628540153895) (lf 133605361377491) (lf 68727329415221) (lf 1753174)) (node (lf 26941189349391) (lf 136903762043033) (lf 3440927) (lf 26941189349391))) (node (node (lf 79174434898054) (lf 136352328237224) (lf 15705358563) (lf 3244397)) (node (lf 3959644179) (lf 1044953874296258696) (lf 132507057873101) (lf 102265050841116)) (node (lf 819750800968704134) (lf 14832804051) (lf 136905641238745) (lf 123159932829786)) (node (lf 62125695688745) (lf 122610245066955) (lf 3408183) (lf 62125695688745)))) (node (node (node (lf 10134610055) (lf 132504104607913) (lf 139103053766869) (lf 3227973)) (node (lf 10403111059) (lf 12953428125) (lf 1071983720075411622) (lf 3187075)) (node (lf 14832378013) (lf 14832738507) (lf 7584194665) (lf 119858981978166)) (node (lf 58827831894059) (lf 999917878962176198) (lf 8658067569) (lf 138554169589866))) (node (node (lf 1812062219) (lf 133602945163411) (lf 6510338139) (lf 3424599)) (node (lf 3691175955) (lf 178126521466952) (lf 136904835670185) (lf 95667175669776)) (node (lf 123708011454609) (lf 63228026200147) (lf 134706483716307) (lf 136351925076026)) (node (lf 7315267629) (lf 66526963769417) (lf 3449251) (lf 7315267629))) (node (node (lf 112711552868493) (lf 100617260679318) (lf 123709958095064) (lf 3424615)) (node (lf 1261056275853262856) (lf 1646665) (lf 1071986469458690250) (lf 102264782405656)) (node (lf 56628540137479) (lf 981902380739747986) (lf 13724936101522781667380) (lf 1917034)) (node (lf 1360113478899384334) (lf 123709622395033) (lf 3178789) (lf 1360113478899384334))) (node (node (lf 1187857) (lf 32439015923739) (lf 57731273482279) (lf 3441009)) (node (lf 102814874558611) (lf 1486237360156401674) (lf 130307900154029) (lf 119857237147676)) (node (lf 1384489) (lf 16443482325) (lf 136905574121688) (lf 136354072559706)) (node (lf 62126769446953) (lf 999919527894007962) (lf 3522871) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 68725718605853) (lf 3506491)) (node (lf 792721505079378060) (lf 12550824107) (lf 1612345298024710182) (lf 3391859)) (node (lf 120409073868947) (lf 129207314768011) (lf 1080994218401956012) (lf 133051376877596)) (node (lf 15637749927) (lf 12617996333166656897094) (lf 1711438235534458972) (lf 133055940280416))) (node (node (lf 13356032135) (lf 32439284441139) (lf 139103322218701) (lf 3211591)) (node (lf 14161436819) (lf 138551351525548) (lf 66528037642313) (lf 3441021)) (node (lf 157236471218190) (lf 15906480269) (lf 132507124990184) (lf 136351656640566)) (node (lf 96218878664843) (lf 1777753) (lf 8658034753) (lf 138554706460786))) (node (node (lf 9597722763) (lf 133053390676114) (lf 778327) (lf 3490139)) (node (lf 118207768879251) (lf 1630279) (lf 1925227) (lf 117657408552976)) (node (lf 1008911880453030032) (lf 63228026183699) (lf 1099011914909499570) (lf 123158187999296)) (node (lf 1450157) (lf 136903762043093) (lf 3244303) (lf 1450157))) (node (node (lf 1140973579) (lf 16711606441) (lf 123709823844512) (lf 3342697)) (node (lf 1946378259) (lf 860233) (lf 1941613) (lf 126454038577176)) (node (lf 100616656707719) (lf 6241820755) (lf 138554908754132) (lf 123159664394326)) (node (lf 1071953480082866318) (lf 51133398278171) (lf 3359023) (lf 1071953480082866318)))) (node (node (node (lf 1543626759) (lf 106114751783057) (lf 53332555702301) (lf 3408193)) (node (lf 1812111379) (lf 102816283967642) (lf 128108608413863) (lf 3309941)) (node (lf 981886983818403986) (lf 128657491845258) (lf 16175194343) (lf 1425454)) (node (lf 1908905) (lf 122610110882003) (lf 16980484317) (lf 131956831289446))) (node (node (lf 92918464454791) (lf 32439284424723) (lf 139103053652125) (lf 3342667)) (node (lf 116558702747794) (lf 175930450911280) (lf 132506789404873) (lf 3383707)) (node (lf 123705863938201) (lf 7584096329) (lf 132506990739632) (lf 117660227125306)) (node (lf 102816082649227) (lf 66526963769431) (lf 3162371) (lf 102816082649227))) (node (node (lf 13624270987) (lf 170427993702422) (lf 123160269373654) (lf 3490145)) (node (lf 118209782145159) (lf 127008023060679) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 1368103) (lf 133605092925651) (lf 66528306159701) (lf 133053792796736)) (node (lf 1941677) (lf 123709622509721) (lf 3522845) (lf 1941677))) (node (node (lf 9961448974183116652550) (lf 16711688345) (lf 194621209362531) (lf 3457387)) (node (lf 50029725442067) (lf 15638143177) (lf 68727060930605) (lf 136349643374616)) (node (lf 127005875364007) (lf 6241820693) (lf 1693423836756607080) (lf 133055269191766)) (node (lf 35737416622125) (lf 12765570287405265141786) (lf 3162419) (lf 35737416622125)))) (node (node (node (lf 4765048839) (lf 132504104607917) (lf 123709890977997) (lf 3547567)) (node (lf 3422773267) (lf 12550774941) (lf 1071984270166999206) (lf 3449251)) (node (lf 1279072873654468620) (lf 761933) (lf 16040911023) (lf 105565330604086)) (node (lf 58827026571307) (lf 122609976631495) (lf 1958111) (lf 131957099724906))) (node (node (lf 900812294115631238) (lf 11289920815357093109778) (lf 9298154428528259072156) (lf 3277139)) (node (lf 3691192343) (lf 1581233) (lf 136905372803273) (lf 3506559)) (node (lf 106113677861009) (lf 1513262256455483408) (lf 1666395641519816786) (lf 128655343566906)) (node (lf 1053944578930204810) (lf 66526963769429) (lf 3293443) (lf 1053944578930204810))) (node (node (lf 7453250302387237781643) (lf 12282388631) (lf 123710025212121) (lf 3309923)) (node (lf 1253401) (lf 117661167575174) (lf 130307900137643) (lf 138548129792016)) (node (lf 30239724199943) (lf 120410953375891) (lf 68727597867093) (lf 1785946)) (node (lf 26941189316623) (lf 136904298930389) (lf 3473695) (lf 26941189316623))) (node (node (lf 95667176464522) (lf 136352328237208) (lf 16242229475) (lf 3342701)) (node (lf 3959644171) (lf 1663051) (lf 132507057873069) (lf 105563585773596)) (node (lf 1035927981531660455) (lf 16443416787) (lf 16712114409) (lf 126458467762266)) (node (lf 35737416622097) (lf 999920078253867210) (lf 3424567) (lf 35737416622097)))) (node (node (node (lf 11208351879) (lf 132503030800529) (lf 121510733455517) (lf 3260741)) (node (lf 12013723795) (lf 16980123821) (lf 1908841) (lf 3219847)) (node (lf 8117288054694580748428) (lf 15906480331) (lf 62129722695729) (lf 123157516910646)) (node (lf 58827026554891) (lf 999917878962176150) (lf 8658067553) (lf 133057014022256))) (node (node (lf 2885804043) (lf 133603213598867) (lf 6510338135) (lf 3490135)) (node (lf 5838659603) (lf 1679561) (lf 1117024664621465768) (lf 100065222246416)) (node (lf 864779649611399312) (lf 63227623530515) (lf 134706483585203) (lf 138550948364346)) (node (lf 11879686315) (lf 53332287234073) (lf 3482023) (lf 11879686315))) (node (node (lf 112711552966797) (lf 12953510057) (lf 1013431976714764448) (lf 3457383)) (node (lf 10805780631) (lf 598087) (lf 1071986469458690218) (lf 1245208)) (node (lf 10847144912192706764806) (lf 1089988771796639890) (lf 139104933028083) (lf 1966192)) (node (lf 1360112928808026126) (lf 136904298930329) (lf 3309861) (lf 1360112928808026126))) (node (node (lf 3288473615) (lf 172627285393450) (lf 56631493189671) (lf 3457393)) (node (lf 120407060603027) (lf 1486246156249423882) (lf 139104396091597) (lf 123155772080156)) (node (lf 7046766631) (lf 16443416725) (lf 2072701) (lf 138553095848026)) (node (lf 62125695639569) (lf 1810525) (lf 3359035) (lf 62125695639569))))) (node (node (node (node (lf 1204363) (lf 106114751783081) (lf 68725987057749) (lf 3522875)) (node (lf 792721505079378056) (lf 12550824091) (lf 131407277777123) (lf 3424627)) (node (lf 120409073868939) (lf 128657491853515) (lf 1135037413930401964) (lf 136349911810076)) (node (lf 1450153) (lf 12617996333166656897046) (lf 139104664527069) (lf 136354475212896))) (node (node (lf 7305658333200028598407) (lf 63225610018867) (lf 123709890863261) (lf 3342663)) (node (lf 15944596496403) (lf 138550948757660) (lf 66528037642281) (lf 3473789)) (node (lf 157236471185422) (lf 1062970472097464460) (lf 1085498367919587504) (lf 138550679928886)) (node (lf 129204361732267) (lf 53332287348821) (lf 8657969249) (lf 138555109113976))) (node (node (lf 11476770955) (lf 7852171315) (lf 15101321435) (lf 3539291)) (node (lf 118207768879239) (lf 56630687883271) (lf 59930564976683) (lf 119856431841296)) (node (lf 160532187676712) (lf 12470404365078758055954) (lf 133605831098546) (lf 126456722931776)) (node (lf 11879686285) (lf 119311441764505) (lf 3424537) (lf 11879686285))) (node (node (lf 3154255887) (lf 16711606425) (lf 1859683) (lf 3359083)) (node (lf 1946378251) (lf 598025) (lf 68727060930667) (lf 128653061865496)) (node (lf 127005875314855) (lf 7852433491) (lf 138555110105300) (lf 126458199326806)) (node (lf 1071953480082833550) (lf 12765570287955625001034) (lf 3408175) (lf 1071953480082833550)))) (node (node (node (lf 2617368583) (lf 132504104607919) (lf 68725987057693) (lf 3440961)) (node (lf 1812127763) (lf 12953542829) (lf 131407143526599) (lf 3252619)) (node (lf 981886983818403978) (lf 1679437) (lf 16175194287) (lf 131953073193006)) (node (lf 15637749897) (lf 119311441748167) (lf 139104597410012) (lf 133056342933606))) (node (node (lf 92919001325703) (lf 63225878470707) (lf 8265136760400524181660) (lf 3178833)) (node (lf 1237015) (lf 21475885121) (lf 132506789404841) (lf 3408255)) (node (lf 106113677893777) (lf 6510157841) (lf 1990771) (lf 119859250413626)) (node (lf 129205167055019) (lf 53332287348761) (lf 3187075) (lf 129205167055019))) (node (node (lf 11476885643) (lf 170427993604118) (lf 1843297) (lf 3514795)) (node (lf 819738705199775878) (lf 118210990497927) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 30239724216359) (lf 133605361361107) (lf 66528306159669) (lf 136352327729216)) (node (lf 1433647) (lf 136903762043081) (lf 3359007) (lf 1433647))) (node (node (lf 96216999387275) (lf 16711491737) (lf 194621209395299) (lf 3539307)) (node (lf 50029725442059) (lf 14564270217) (lf 13429788193594314162220) (lf 138548666662936)) (node (lf 127005338427527) (lf 7852433429) (lf 1693423836756607064) (lf 136353804124246)) (node (lf 62125695688749) (lf 121510733439179) (lf 3309875) (lf 62125695688749)))) (node (node (node (lf 9597689991) (lf 132503030833297) (lf 139103322218715) (lf 3178821)) (node (lf 5570256915) (lf 16980074669) (lf 1044962122311188646) (lf 3473785)) (node (lf 10805813403) (lf 893005) (lf 1080995317913796782) (lf 1490998)) (node (lf 58827831877675) (lf 122609976631447) (lf 1949918) (lf 133056611369066))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 9298167940976408625308) (lf 3342675)) (node (lf 5838675991) (lf 1581217) (lf 136905372803241) (lf 3539327)) (node (lf 123705863905425) (lf 1728595) (lf 1666395641519816754) (lf 131953878499386)) (node (lf 1417261) (lf 53332287332377) (lf 3326211) (lf 1417261))) (node (node (lf 42333143965709) (lf 12282290327) (lf 123710025212065) (lf 3342691)) (node (lf 48929945346069) (lf 126457260597382) (lf 131407411962027) (lf 85772107743256)) (node (lf 56628540203047) (lf 133605092909203) (lf 68727597867061) (lf 1835104)) (node (lf 1360113478899417126) (lf 123709622493337) (lf 3490079) (lf 1360113478899417126))) (node (node (lf 95667176464518) (lf 136352328122520) (lf 16242262243) (lf 3285391)) (node (lf 6107127819) (lf 58829979623499) (lf 139104127639757) (lf 1277980)) (node (lf 1035923583082487942) (lf 14832836821) (lf 16712114393) (lf 128657491050586)) (node (lf 62126769446959) (lf 999920078253867162) (lf 3473719) (lf 62126769446959)))) (node (node (node (lf 13355835527) (lf 132504104607889) (lf 139103053766861) (lf 3293509)) (node (lf 14161207443) (lf 16980123805) (lf 66528037642343) (lf 3375485)) (node (lf 1812127759) (lf 13758980237) (lf 7584194609) (lf 126456051843126)) (node (lf 10994520702001000833034) (lf 972895731106496662) (lf 8658067521) (lf 136355548954736))) (node (node (lf 5033287691) (lf 102266796662930) (lf 794719) (lf 3539287)) (node (lf 3691175943) (lf 1745097) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 1008894837687255184) (lf 63228026216531) (lf 134156727894226) (lf 1572928)) (node (lf 1417387) (lf 66526963769369) (lf 3514795) (lf 1417387))) (node (node (lf 918828891648401546) (lf 12953510041) (lf 1013431976714764448) (lf 3178857)) (node (lf 10268893321) (lf 5973286983) (lf 1071986469458493610) (lf 117657945423896)) (node (lf 100617059377319) (lf 1089990970819895442) (lf 136905641320661) (lf 1982578)) (node (lf 131403519221903) (lf 9150562459341049888920) (lf 3326245) (lf 131403519221903))) (node (node (lf 97316511015053) (lf 172627285393434) (lf 1612345848116297798) (lf 3482023)) (node (lf 102814874558603) (lf 129207314784459) (lf 139104396091565) (lf 126454307012636)) (node (lf 7046832169) (lf 1761367) (lf 14020102025498824900700) (lf 126458870415456)) (node (lf 62126769446929) (lf 53332555817037) (lf 3391803) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2a3d4c3530735 0x1b02385c1f903fe 0x1aee38586bb03ee 0x173a32cc6ad0cb1) (w 0x1c2e30586c18d5a 0x127c3c347ab8246 0x1ab430547ad8efe 0x1ec638582b08f5f)) (q (w 0x1e7c3c183bf0dd1 0x1ed607c81228f67 0xacc309c5c10c25 0x1ee634a86928f6f) (w 0x1a5433d47bb8c1e 0x11c4249467b8d26 0xf461e882c28d27 0x1a442f2c6ad0bc9))) (q (q (w 0x1efe24f856a8f7b 0x1f063ba80f90e65 0x164a360c6c10c95 0x1aaa3e1c5c30d56) (w 0x164c32587c58d5a 0x17f635685fc8f8f 0x51c30f86490bb9 0x16f432e47c98576)) (q (w 0x1a423e6c4850f97 0x1f3e2c987c58f8a 0x61426147d18f7e 0x1f5619382c28fa7) (w 0x7a22ecc5c10bb1 0x55c0eb47d7835e 0x1f6e0fb82b28fb3 0x16fc3eec6b50b25)))) (q (q (q (w 0x19fc2ea47df8bae 0x31c1d047e18bd2 0x1f8e07c8124818f 0x223f2c19b03b1) (w 0x1a6c2f647e7847a 0x8ce0a382330bb6 0x17b62cc85570b01 0x1fa60f984a70a45)) (q (w 0x1fae2b8867b0a45 0x1fb62cc84e7093e 0x4923f7c2050a4d 0x2d409347f18fc2) (w 0x1fd62fe860a8fe7 0x11823fbc4f10a49 0x1a3c30d47f9888e 0x1ff62ae85428ff7))) (q (q (w 0x1ffe3a882910e79 0x1ca2400c3db08c5 0x1ffe3ff829f0532 0x15ea401c3dd08c5) (w 0x170c34f4805896a 0x1936327864c8b87 0x16ec2fa48078c22 0x173e2e185ce8b77)) (q (w 0x17d635086a30c19 0x3f607e81010011 0x17fa080c6ad0c81 0x20262e886418d46) (w 0x2207ec0fd0e5d 0x3f407dc0fb01fe 0x3fe080869e81fb 0x164a405c5b90c41))))) (q (q (q (q (w 0x108416146b18d62 0x9a40a5480d884a 0xf1e1e383d0901f 0x1fe21e8c16d03c5) (w 0x16f42f44811882e 0x43c003810c9027 0x43e2228752821b 0x15ba2f8c6ad0be1)) (q (w 0x88c13f47bb8f76 0x93c2df85f8902b 0x1a5431d48178bae 0x20662dd85d28c77) (w 0x164c2f4867f0d65 0x17aa40ec1db1037 0x5b412d45eb8b82 0x208620f82c2903f))) (q (q (w 0x175a411c6a30d41 0xa3c40745bf8b7e 0x2096100814a8baf 0x177a413c6170575) (w 0x165a2dcc1470b72 0x81c41245df8892 0x20a640382b0904b 0x137a415c1ad0011)) (q (w 0x19042f9482d835e 0x20c62ae8540905f 0x18e4419c6a30c85 0x167c2cc874e8c73) (w 0x20de2ae857a906b 0x20e62d085a90e9d 0x20ee3b584ab0ecd 0x20f62ce85990f0d)))) (q (q (q (w 0x20fe2d085a70f0d 0x21063a285a30e9d 0x21042d585a50f0d 0x1c742d187249083) (w 0x16f42ea81269087 0x145424c45d58bd2 0x5b40f445e982da 0xac43d786aa908b)) (q (w 0x127c24146ab8b26 0x1bf407587728907 0x211e2ea81da8f5f 0x212639980e90dfd) (w 0x49a35ac64f0d69 0x168c3cf484b8fbe 0x14aa41fc83f0f06 0x16f433e484d85da))) (q (q (w 0x1e2420287728cfb 0x73426f484f8dfa 0x1ab43334851837e 0x214e24e852a8ccf) (w 0x1a1a42ac19b0501 0x1ab434146878d2a 0x215e0c181748d5b 0x21662c185f5055d)) (q (w 0x216e38d81570ee9 0x160c2e1c5c30d05 0x217634885708d07 0x9fa42fc60b055d) (w 0x52a430c2af0fea 0x1a6c2d64863830e 0x51c00085db10cb 0x21a60ca819d10cf)))))) (q (q (q (q (q (w 0x1a42342c6a30d09 0x16b4000486b8d5a 0x6f40da45ad8b5e 0x17fc35185e68b5f) (w 0x17fe1b984368bcf 0x1c423fac7f50501 0xa0a436c73b0336 0x1704303486f845e)) (q (w 0x181e27285848b83 0x1a7a438c54b0b05 0x16f42fb48738bfa 0x13c02884e28b7b) (w 0x12c02684e290eb 0x21e619986c290ef 0x15c242ec49f10b9 0x13c426e487b893e))) (q (q (w 0x21fe21f875690fb 0x15c2440c19103d1 0x106c41047bd8f7a 0x208643c875c8837) (w 0x4141fb48838eae 0x19b633f866c910b 0x7140f246038c06 0x16f432e467f837e)) (q (w 0x19762b1858e8b7b 0x180e26686030501 0x17cc334c6a30cd1 0x22262e0827c910f) (w 0x92a445c4ad0a49 0x7ac295488d82ae 0x185c34d8632911f 0x18a634d86288c67)))) (q (q (q (w 0x224615d82fb0c2e 0x15c2449c54b0ec5 0xbbc0444895893a 0x1c3c0fa86ce85df) (w 0x21ea387c1cf03ee 0x139c2c2487b8b22 0x226622c839c912f 0x116a32dc6950cb5)) (q (w 0xb0a44dc2c3082a 0x10541fa489d882a 0x22861bb82c2913f 0x130244cc89907ed) (w 0x228e29285290312 0x22961e183c90585 0xb0a453c1c50545 0x21ac2b748a987b2))) (q (q (w 0x22b60a482769157 0x10e4457c8a508b5 0x22ce1b982c29163 0x227245ac5650af5) (w 0xecc2b748b78826 0x20be417824c9173 0x15ea45dc43908b5 0x148c2bf849d0a92)) (q (w 0x22f62c886790d3e 0x12fe2bd818d097d 0x5da23dc47b0a45 0x230612d88bf8306) (w 0x20be437822f105d 0xaec00088650c2d 0x29c01580290c2f 0xa606c80db0152))))) (q (q (q (q (w 0xae28a851308e5 0x29e112822d10cd 0x10d2054c58b0acd 0x1502432c2930522) (w 0x8e412d486f88ce 0x231611c828c9187 0x1c32463c3790b1d 0xb0a464c6c303ea)) (q (w 0xba416a40338066 0x233641484529197 0x10c621882c10865 0x31a219c3530739) (w 0xdec29f40c7878e 0x23460c6857a919f 0x22469c3230105 0x114a46ac0cb019a))) (q (q (w 0xfda360c1230d82 0x42246bc3fb0636 0x48a46cc0a1050e 0x151a46dc445016e) (w 0x1a8c2e848dd8472 0x238609d846091bf 0x1f162c987c50add 0x1f1c22948e38a96)) (q (w 0x239e41986ae91cb 0x236c474c8090501 0x14418548eb81d2 0x52a476c3f707ea) (w 0x167c15748ef839a 0x158e29e856291e3 0x1eee2d287bb055d 0x1322479c3210a0d)))) (q (q (q (w 0x12ac29548f589ce 0x190e46f864291ef 0xcd415d87fb0c61 0x1fee2ca84608c63) (w 0x237e1a083390c2d 0x23e61ed83d70585 0xacc2b881eb10a5 0x22a61ea88a890a7)) (q (w 0x14ac29281c911e5 0x23f6074812291f7 0x2240428017006d 0x240620083ea91ff) (w 0xbf42db86090c59 0x8e42a0462d8002 0x24163ef81229207 0x2392483c8190499))) (q (q (w 0xff447249098806 0x1abe35785929217 0x18f2350c6a10d46 0x1a8e1c485930d6a) (w 0x15fa35ac7df0f69 0x1004472490d8d42 0x188631082ba921f 0x1a8a488c18b010d)) (q (w 0x17d42c246a38186 0x18f6327863c9227 0x118a48ac1b10fcd 0x170435b4917826e) (w 0x246e2c982831233 0x1adc2fdc6150bf5 0x2e448ec593049a 0xe6c011839c923f))))))) (q (q (q (q (q (q (w 0x248416b839a9243 0x24961d2839a9247 0x164a493c3cb08b5 0x30c09146b38d66) (w 0x24ae190845a9253 0x11fa496c7cf0ae1 0x14442cb492f893e 0x24ce0c184949263)) (q (w 0x186c15d49358966 0x24de061824c8c37 0x124c24a802505a9 0x124c3e9849a85ab) (w 0x24e6142823e8fa7 0x163a49dc4ab0af5 0xf2c491493d8aba 0x227e17f889e927f))) (q (q (w 0xaea4a0c0f907d5 0xbfc1fa461f8c3e 0x25162b3853e9287 0x178615d880b0bc1) (w 0x11fc242817d0951 0x202e285859682fb 0xaea4a3c4b70295 0x193c32246338c66)) (q (w 0x252608383fa8c8b 0x228a48cc9190b25 0xf0c491494b8a16 0x136c0298308929b) (w 0x246413f494f89ba 0x254e210858e92a3 0xe9423149558ac2 0x164c47383e892af)))) (q (q (q (w 0x118a4acc0f111cf 0x6ca4adc46106ee 0x116a4aec285037e 0x12ac292495f888e) (w 0x258e2ca845a92c3 0x2a24b2c0990159 0x112449340a986f6 0x1efe2d087be924f)) (q (w 0x1ed23f9c43f0fe5 0x10ec48047b58886 0x1fa62d087e89203 0x233244cc44b1131) (w 0x10ec48748cd8b56 0x259e2cf86aa921f 0x22dac5b50001 0x16c400045b78b6e))) (q (q (w 0x62d980008b63 0x51a2d9c5db028d 0x186415d41478bba 0xaee30e82ba8bb7) (w 0x171a2c9c6b70b25 0x193c2e445c78d2a 0x172e32785ca8b93 0x194a2e6c6150b99)) (q (w 0x1a6c31145dd8d36 0x186634e862a8c2b 0x16c22edc69d0bb5 0x1a3c30d45b18d1e) (w 0x633b80008c37 0x16d215dc6770575 0x192430f45b58c92 0x16de30485b68c3b))))) (q (q (q (q (w 0x24a22b1c3750ac5 0x16744874609888a 0x188e22286a28c3f 0x14aa315c4470b2d) (w 0x141c0e481490982 0x193e12a823e8c93 0x1182329c8230b01 0xff42304677884e)) (q (w 0x1a5641986ae8d1f 0x150234dc3210a51 0x1f2234ec35b014a 0x2302351c4a10946) (w 0x182a35bc005013e 0x190c092490f8f86 0x25a62da85ee9253 0x236a4b5c21b0295))) (q (q (w 0x25aa4b6c7dd0b7e 0x3ac304496f842a 0x25ce27e88a292e3 0x151a467c373119d) (w 0x165a4bac54106ea 0x72428349778a1a 0x1412283c5250a56 0x254e4a98505839a)) (q (w 0x49c06080bd0b6d 0x25ee2af893a92f3 0xac22e7c5cf0b09 0x16dc32b49139226) (w 0x109c098846092fb 0x260619b854292ff 0x53424c49838446 0x261e07588da930b)))) (q (q (q (w 0x23ea437c22310dd 0x7ac48949898956 0x12ac292852b09ca 0x262e19b83869227) (w 0xe1c071833707ed 0x16fc31e80b711b6 0xb441d1498d8fba 0x26461ea897a931f)) (q (w 0xfa24c9c6a10b05 0x243c478499581fe 0x24fe224893e932f 0xaba4ccc26b0295) (w 0x26542c1490f921e 0x266e38582ae932b 0x14224cec4f50a51 0x2bc1d0499f8386))) (q (q (w 0x268e00e80089343 0x198a4d2c5490a69 0x13ac3e446638c3a 0x88c29b44eb89da) (w 0x269e05b884a89db 0x26a62db86270595 0xe724d5c5050b1d 0x10141f449ad866e)) (q (w 0x29435b49af81d6 0x26c600f83a28d6f 0x189a1a4c6330691 0x10b416146338b6e) (w 0x714294442b8856 0x19d62dc8674885b 0x231e32e8377118d 0xd7a4d9c4e70afd)))))) (q (q (q (q (q (w 0x26d61d0839b013e 0xb3428684ad0925 0x26e61668492936f 0x2512349c5110d25) (w 0x11c426d49bb88e2 0x15841a6853e937b 0x270618e830a937f 0x270e27982ff09b5)) (q (w 0x263a3fbc50b0fed 0xb341cd49c5819a 0x201e4038452938f 0x112c2cb49c9855e) (w 0x26ce2a589b29397 0x2736083830507f1 0x273e24d82eb0929 0x114a4e8c58b0a85))) (q (q (w 0xc6c4a749d3881e 0xe824dec471137a 0x90c14649d585a2 0x276616782c293af) (w 0x276e1fc80a306b9 0xab222ec3a508b9 0x155c2aa84eb03f6 0x118a0fdc5850b06)) (q (w 0xb344da42ad8792 0x112423149dd857e 0x1434256850693bf 0x2bc4d649e1857a) (w 0x279627e865c93c7 0x28c4f3c30b07f1 0x27a6476835d000e 0x1fdc4a784ad08e9)))) (q (q (q (w 0x27424f5c4f10a16 0x8c1ad80e112ca 0xc417982d9000a 0xc844cf4023857e) (w 0x5ca018c4db09c6 0x13f42c742d9804a 0x125416c8492933f 0x2746122825a85b3)) (q (w 0x14924c4c50d1311 0x12d416149ed89e6 0xf3c1e282c293df 0x26e625889b8878b) (w 0xb524eac0cd13a9 0x22d216ac49305d2 0x12d445a49f186f6 0x22cc49149f3857e))) (q (q (w 0x276e4ed83f493eb 0x14aa4fbc51108e9 0xcdc1cf49f9830e 0x12dc0c3852693f7) (w 0x116a4ffc50b13fb 0x2d40914a0187fa 0xc8418e83f49407 0x107e20f893c940b)) (q (w 0xf12503c0af0745 0x107c1a9844b140a 0x13f449e441f878a 0x1a7429f4a098586) (w 0x282e28b85968d3b 0xbf6413862905f9 0x18a609280e712f1 0xe1c1c280130595))))) (q (q (q (q (w 0xb0c27b865c8597 0x3f607e83f692f3 0x52a2edc5db0c49 0xafc2174625853a) (w 0x128c0a98480941b 0x283e061812682a7 0xfa24c5c0af1315 0x32c1ce49ad935a)) (q (w 0x157c29f4a1186ae 0x192618e86489427 0x85450ac1cd0a51 0x192632488a2942f) (w 0x22ca451c23d0519 0xdc41af48b38636 0x124c17687d29433 0x279616089e49437))) (q (q (w 0x217250ec33f070d 0x20344bc485d8f86 0x287e2c3869c92f3 0x118c23083d91019) (w 0x288e2c3857a9443 0x93a512c5c10501 0x15542754a278bf6 0x3c41f44a298aae)) (q (w 0x28b61e683a09457 0x792517c1af0519 0x129c2754a318322 0x25411944eb894a) (w 0x27261df89c89467 0x28d607980f50b6d 0xb0a3fac7f50561 0x233251bc4270846)))) (q (q (q (w 0xdc429f48cd8806 0x8140f2437186f2 0x22761bb889c9473 0x16be0f385af03d1) (w 0x125251dc9ed1151 0xc741844a3d82c6 0x52a51fc4e309ba 0xbc447f4a418536)) (q (w 0x5e20c7c089031e 0x58c0f14a43830a 0x291e147814a948b 0x17e08e81cb00bd) (w 0x292607584430249 0x21ce42a8873112d 0x165a525c41b07ed 0x27c42bd4a4d8872))) (q (q (w 0x93c2de848493e3 0x29461028528949f 0x21ae3df886b0a69 0xe82529c1c50551) (w 0x8fc2a34a199432 0xe7417482d694ab 0x29661aa8a578746 0x295252dc3530a8d)) (q (w 0x6b44eb4a5d86a6 0x126c0c2817294bf 0x179c1404a618926 0x298e1668a608bcf) (w 0xb0a532c3210a11 0x22fc4e84a67859a 0x5640a8886694d3 0x29ae234853482a3)))))))) (q (q (q (q (q (q (q (w 0xb22536c40f10e5 0x17ac0eb45db8bb6 0x29c6117824a94df 0x29ce17682eb0741) (w 0x29d646882b704e1 0xbfc1fc832109c1 0x29e60e6850894ef 0x160253dc37306b9)) (q (w 0x11a429b4a7d89ce 0x2a0625a852494ff 0x163c18d893909c1 0xa14270493989ee) (w 0xfe2541c58f07de 0x165a542c4e30b2a 0x2a121f9c4d107e6 0xfcc142858d050e))) (q (q (w 0xf1434e823f1506 0x150429f80a51272 0x52a1f9c3710aba 0x234411f84d1852e) (w 0x150429f80a507e6 0xc7427143f38aba 0x17540ee493989ba 0x2a0e03386c28bab)) (q (w 0x772542c0b51095 0x55c40e481b9036 0x2a1e0618386903b 0xfe2544c5a90fb5) (w 0x2a2e22382ff082a 0x2662446c88d0e19 0x3a437b4a8d851e 0x3a43814a8f8e56)))) (q (q (q (w 0x13d426e4a918e6e 0x73426e4a938a16 0x2a5e0fb873e952b 0x2a0a54cc5d90249) (w 0x137254dc0630106 0x164a54ec93914f2 0x16d42f148899112 0x6fc0da419f833e)) (q (w 0x14540bc4a9f83c6 0x268a550c1e503c2 0x268e0f281e30092 0xfc61f8837306bd) (w 0x2942551c1a30295 0x25d42b34aa58a1e 0x143c0f14aa78a82 0x2aae287852a9553))) (q (q (w 0x9ca556c1bf0519 0x78a557c18304a6 0x163a558c1870306 0x13e426e4ab3839a) (w 0x61c0c181e0956b 0x10042018708956f 0x2aee01585409573 0x2af63bd83bf0dc1)) (q (w 0x16e62dc865708d9 0x19dc55fc8a508c5 0x2b0e1ab8a569583 0xc2a55bcab71541) (w 0x96a185c3fb11ae 0x144c51f4ac582d6 0x2b262888498958f 0x2ae437d840f0ef9))))) (q (q (q (q (w 0x2b36449875e9597 0x2b3e36a854b0da1 0x2b46285850d08e5 0x1ae238fc4690e3d) (w 0x60c0f34ad38666 0x2b1e0d78ac695ab 0x26023ebc5130fad 0xafc21a49818a92)) (q (w 0x2b2c4274ad7857a 0x2b6656b8460909f 0x33a22ec3fd08b9 0x2256dc39d1242) (w 0x7240f14add80de 0x6d256fc5950386 0x148a570c1e70096 0x2b960fb8ae3893e))) (q (q (w 0x43a573c13b08c5 0x28b2574c4390746 0x14344454a2d8892 0x12ac28685269117) (w 0x2bb622388ec95d7 0x1302577c0510211 0x2bc6294852d0a1a 0x113c43f85ab11c9)) (q (w 0x2bd60c3852c95e7 0xb5a57bc4b70a55 0x26d61af89b5000a 0x15e40c682ed0985) (w 0x76401d828095f3 0x2bee0cd85e50bfa 0x1a4a57ec19b0995 0x10b2349c2ed05d2)))) (q (q (q (w 0x168c3d34aff839a 0x1aaa41ec83d0f12 0x1f343594b018b56 0xecc36d47cd88d2) (w 0xecc36c4b038e76 0xecc3714b058e4a 0xebc3c34b07875a 0x1b7a584cb070dda)) (q (w 0x912585c765077e 0x1dba122c53d014a 0x1d4a586cb091616 0x2c4636e8b0f875e) (w 0x1602422c5151089 0xbac4914b138b86 0x12c0f14b158736 0x2c662898596962f))) (q (q (w 0x118a58bcb1703cd 0x58c0a54b1b91f2 0x14542cb4b1d88e6 0x2c8610a814a963f) (w 0x2272591c4190ff1 0x28c1f84b258792 0x1ea622587a887e3 0x20b24e1c50b1385)) (q (w 0x14344b0482d8a26 0x2c1e5838b0a92c3 0x21c24a0c4431281 0x166c44b48718b32) (w 0x2a1e2228a869617 0x2912220c4411439 0x3345624a1d8a2a 0x26be22189ae948b)))))) (q (q (q (q (q (w 0xaba3f1c4430fc5 0x11145074ac58b32 0x2b962d08ae4941f 0x28ea593c5ab055d) (w 0x166c4394a3b8a16 0x29b62d38a6c90e7 0x238a3e8c5a10fa1 0x167c42c48e38b32)) (q (w 0x27b628589ec90b3 0x165a4e4c5a31391 0x11144b64b298a1e 0x214e2d2885292db) (w 0x2b5a489c50d1225 0xc03b40238046 0x14069407580ea 0x111c44f407781a2))) (q (q (w 0x34e2d089b281a3 0x1fd244fc43b1199 0x1c52f47f58b3e 0x26ce285899c919b) (w 0x27aa4dec5111379 0x16ac48949eb857a 0x16c42e2806c9227 0x16c600d89b080db)) (q (w 0x4222e2c16b13a1 0xfda084c003000a 0x11a424049b187fa 0x2c5c0e181b494bf) (w 0x9740a54b2b83c6 0x2cbe5958528965b 0x1e9a598c50f0a51 0x6ca599c793093e)))) (q (q (q (w 0x6ce26e84db00a6 0x2cd626e89390a11 0x1e8e3c7849f0f45 0x1e143b984410ec9) (w 0x160c5148584966f 0x1db42a587709673 0x2cf627f85289677 0x42a59fc447163d)) (q (w 0x11245944b418136 0x26bc07f85829687 0x2d1622383f881ff 0x2a9a5a3c50b0a51) (w 0x12e42954b498472 0x2d3621388a49697 0x15925a7c3310c39 0x152c3ce437586ea))) (q (q (w 0x10143bd45658f42 0x2c1438c4b518e0e 0x2d4e24f856c960b 0x14fa051c0a30a8d) (w 0xd4c4904b5586a6 0x39c07285b696af 0x39e182894881cb 0x13824a4c2950295)) (q (w 0x22824fbc4df13ee 0xba61ce83a305d2 0x19fa450c3b30881 0x2c5a5acc28d0092) (w 0x144c2714b5b838a 0x2cd40e484dc89c7 0x26c619b89b0966b 0x2d762cc86a110e1))))) (q (q (q (q (w 0x26061f489810b05 0x1f743e186450d3e 0x2d86257852a96bf 0x8bc1264b638436) (w 0x2c4e589853696cb 0x52a5b3c2650295 0x112c3aa4b698306 0x1d640ab871696d7)) (q (w 0x2dbe07486fa96db 0x1c025b8c1250fc6 0x9f413f819b01d2 0x2dce5b885d10c82) (w 0x2dba301c19b0c05 0x221c1254b6f81f2 0x8bc234815715fa 0xb6628682d8910f))) (q (q (w 0x12a418983670cc5 0x14e429b82e102fe 0x75c2408485099e 0x204c234819b110e) (w 0x1a142fb866d0f96 0x55c117824b0be6 0x198e285887c8be7 0x1b7a16cc4ab05b1)) (q (w 0x266243ec0c3016a 0x66c3904887853a 0x3ac3794b758e26 0x1b6405b871896ef) (w 0x55c53846d990fa 0x29be537859290fb 0x2de639281570f21 0xfda5bdc50d0929)))) (q (q (q (w 0x112c1a988d705d2 0x2dfe01589ca96fb 0x93a5c0c59b0d65 0x6040f44b838186) (w 0x12042a4886e970b 0x16ec32d856d0496 0x6a455a486f8f72 0x16f62de8480956b)) (q (w 0x16d25c3c643135d 0x18f459b4b8980d2 0x1c3c35d874a966f 0x1c840ab878a8d77) (w 0x1e7a5c5c1db0fca 0x2bf25c6c5a90b4a 0x167c07f4afd89ce 0x9bc0a540ff880a))) (q (q (w 0x2e4611c8542971f 0x3e45c9c0670249 0x1f3e3e7856c972b 0x18825cbc4070c39) (w 0x2e5a5ccc40b080e 0x3c0ae4b978816 0x2242007c1d703b2 0x576200840b080e)) (q (w 0x572203c1ad16b1 0x18344118b0b065a 0x19b4265415d8562 0x289651285929123) (w 0x2d6610582050295 0x14aa5cdc43f121d 0x2aa40f2801d1486 0x151c4ba835a973b))))))) (q (q (q (q (q (q (w 0x2e7e0a6825086b7 0x131e2c284c707d5 0x265619b85491329 0x260641188331301) (w 0x203a518c0631461 0x4cc3fc480f8536 0x2b8450e47f98832 0x2e8e0a681e09743)) (q (w 0x11825d2c68f1615 0x12b42954ba78832 0x2eae05f85ac9753 0x22c00682e30c2d) (w 0x160c18c803906de 0x44c092812308a6 0x16fc326869f022a 0x9fc30285fd0b96))) (q (q (w 0x167421f80e9081e 0x22e150814a8073 0x52a18cc34907d1 0xdbe27e82c31696) (w 0x290a21fc8f908c9 0x2c343e24a43803a 0x2d2e5a582c2975b 0x11925d7c4031455)) (q (w 0x111c1fb4bb1825a 0x2ed625a852a9767 0x25425d6c87f1759 0x16845a94bb7845e) (w 0x2eee30982ae9773 0x120424282e10951 0x213419082c2977b 0x3e413f484d8a52)))) (q (q (q (w 0x2f060a7824a977f 0x2f0e0ee811f04a1 0x26725d5c0bb1755 0x10042c14bc5842a) (w 0x2f260cd8888978f 0x118421388a908c5 0x2f362788b469797 0x14da5cdc5ab1735)) (q (w 0x19540a3846b0a9e 0x2e260358b88979f 0x19525e8c0a5047d 0x51a32ac46d1712) (w 0xddc4264bd39712 0x1f863f081d8909b 0x205420080f91301 0x574266481581f2))) (q (q (w 0x199c0cd84e715f6 0x16ac0fb82b10c16 0x14ac28089ee82bb 0x13fc52849ef8a52) (w 0x2bee0c487f694a3 0x1aaa33ac67509dd 0x19945de4bd583ee 0x2f6621c897697af)) (q (w 0xb0a500ca011615 0x27ac4064bdb8972 0x2f76454845e93d7 0x1f925efc13708c1) (w 0x1c222f3c19b0bce 0x1d825f0c7050a96 0x25a411a4be3875a 0x2f96487873e92d3))))) (q (q (q (q (w 0x2e0a0fac1f50d55 0x2f8c22948199032 0xa340df82a897c7 0x2fa60f3870c97cf) (w 0x1c324b4c09512d1 0x241c3044beb82ae 0x17bc11a49078186 0x11c449c42358c3a)) (q (w 0x20ae415870c8bdf 0x1d725f6c67f0e19 0x85c4f749139226 0x232e00f88ca97df) (w 0x1d8a5f8c59d0ec5 0x2f8c5f9c6f7081e 0x2fd610d8af697c7 0x1b025fbc8250e19))) (q (q (w 0x12cc24c46c181d6 0x2fee2cd878297f3 0x114c5fec4010ea9 0x264e200899297ff) (w 0x30060d1820303c9 0x1b62601c0710011 0x6a45494c0586fe 0x300e58b8c029527)) (q (w 0x301e0af818703cd 0x30262ae88d10295 0x1b4a605cbab104d 0x98c0a54c0d80ce) (w 0x1b0620186c0981f 0x241431e83e5070d 0x2082608c7dd11ca 0x13544e04c138a52)))) (q (q (q (w 0xdf44b244d580a6 0x27062d6867086fb 0x188260ac5950a51 0x2922204c40d0812) (w 0x2a3c482440d8bb2 0x30662d58756982f 0x289260dc22312a1 0x74c3f14c1d951e)) (q (w 0x1f744b38a250b7e 0x2a3c092496781f2 0x149a60fc5930bb2 0x16fc52445278302) (w 0x308e2fd8b829843 0x1abc419831107d5 0x1408543ff87fe 0x6fc0a54c258006))) (q (q (w 0x30a607c8712984f 0xb5a436c86d0f31 0x30ae184839f0006 0x2f52616cb9b0ead) (w 0x167c4b34c2f8b4a 0x2f562d48bd492cf 0x24ce2ca818d1265 0x28fa618c5bf0fc5)) (q (w 0x61c1394a3f8b2a 0x1d6c273875c9867 0x30de2ca8a14986b 0x30e63cd84010eed) (w 0x30ee15281cb0239 0x6ca59ec1c51679 0x6ce2ca84dd037e 0x2f4629f8bd10a81)))))) (q (q (q (q (q (w 0x9423ffc7ff0de9 0x245449c4c3d8446 0x30fe20186f4922b 0xfb607b82f907d9) (w 0x52a616cc2d0e7d 0x31060c481bd837a 0x1892621c15714bd 0x311e6168c4584d2)) (q (w 0x191a5f8cbf10ead 0x2e54366440d881a 0x2dac3a94c498e6a 0x31362d187609897) (w 0x313e0a582131041 0x1c1c628c0e910a9 0x285c0a54c538e76 0x30b450bc59504d2))) (q (q (w 0x315e524875498ab 0x31662d3859d0f41 0x307262dc80f1859 0x1c343ad872b0336) (w 0x311c62a8c5b18b2 0x1cdc0cd8794983b 0x30742eb8c2c988f 0x7e436145d78eae)) (q (w 0x292437b4c1d8eba 0x316e2ca899c98ab 0xa9a62bcc570de5 0x175c6228c5b101e) (w 0x3116616896f185a 0x13403c80170111 0x52c0e58851010a 0x9a42eb8595026a)))) (q (q (q (w 0x3114441404d985a 0x84c0a5404d809a 0x9a4627804c826b 0x1363ab8c45185a) (w 0x9a40268a471859 0x7140a5404d985a 0x175e62487768427 0x2f325e2c5951789)) (q (w 0x2bc47e4c458436 0x24d62ca89349893 0x30461d780b71821 0x13436e80b7182d) (w 0xa4c3a9844f039e 0x316e12e8624989f 0x317636e83bf0ec1 0x313c37b890916d5))) (q (q (w 0x113c0e7804d18ba 0x3e439d490984c2 0x31742294b6b8ef6 0x1cfc14f8908989f) (w 0x114c20087629213 0x1bbc1df87a698bf 0x73c0268c5c98c3 0x112c55e4c63889e)) (q (w 0x1c1a632c44f161a 0x2fcc229440f881e 0x31a6033812698cf 0x31ae627840118c1) (w 0x317a207c40f0f4d 0x2dc6344c5f98d6 0x31ae5c986c498d3 0x73c0268c6518cd))))) (q (q (q (q (w 0x318c2294c65889e 0xa6c3e38c651572 0x35c0894ab98296 0x9741308ab881af) (w 0x2ae607586f68227 0x318e41185830ec5 0x1d8a632c7c7189d 0x31be2918c6d986a)) (q (w 0x31c63b18c350b09 0x1dc43b78b3b0b05 0x2424089873e9677 0x24261fe898c8227) (w 0x23924c6ca410e01 0x2d221d7c3af1212 0x48a484c59715a2 0xdc44a24c73951e))) (q (q (w 0x159c1bc87a886e3 0xd4c5538543091e 0xb041bd88ec98eb 0x1ed43aa4c778ace) (w 0xa6c5964c798e56 0x1df455e8bfe98f7 0x3e43be4bff98be 0x3e435f4c5f8e7a)) (q (w 0x49c09180670d8e 0x31f616083e08d8f 0x1e6263fc28f1659 0xa6c37b4c5398a6) (w 0x1e84471879c9903 0x319c1df840e9907 0x52c14d87c7189e 0x1e6a3e3c0d504c2)))) (q (q (q (w 0x29a2633c73d0336 0x321635b89d1004a 0x1f1a643c39d0742 0x320c3cf47c784ba) (w 0x1f1e62d87c69907 0x322639580f90ea9 0x1cba3efc7df0246 0x314a645c6f301d6)) (q (w 0x159453f49199232 0x29f2629c79d0f2a 0x1e3c3c58a7d8a96 0x52a3c7c78d0f26) (w 0x97c36e4c8d82ce 0x8544d947c78f8e 0x307e5418c1e9367 0x323e47e87b50df5))) (q (q (w 0x762485c3a51215 0x2c2c3bc47f18fe2 0x2b4e1df8ad29923 0x124612d8491154d) (w 0x2d5a026c4390099 0x73c35d4b578896 0x30161248c048d77 0x301a5d7c43b175d)) (q (w 0x110c1f64c078b2a 0x2b8e2d08ae287db 0x1b024c9c59d1325 0x111431446c18876) (w 0x10f621e8be2888b 0x7ea314c43b1029 0x16745e341fb8b52 0x254e2b08952902b))))))))) (q (q (q (q (q (q (q (q (w 0x264a5cac4431729 0x1674314443b8876 0x1d6456687be8c53 0x314c3c649938eba) (w 0xb044f34bc78f3e 0xd76185835d06e6 0x16c62d8801f1431 0x1ac03483431351)) (q (w 0x129409383870712 0x1b8c3e8856b016e 0x1f0c34887871612 0x1ac431d85930bb2) (w 0x19c4d386ee8687 0x1b3a4d4cacf0a96 0x269a4f3c6e918d2 0x1b4437589a780ce))) (q (q (w 0x1bb44d3876e8da3 0x26a43e249a78da6 0x10445ae46d18da2 0x1f742df84450c42) (w 0x1ae403383b10752 0x1b5c37586ef0766 0x2cea1d4c6d10766 0x31ac07286210822)) (q (w 0x16fc34f83b90782 0x1f743e188e30166 0x1db436280671096 0xea436f87710df2) (w 0xea61d986ee8167 0xfdc1fa823b15dd 0x2dc47e43b18a8e 0x118c4ad83de8783)))) (q (q (q (w 0x238a35ccad9088b 0x1bca22ecb5d08ba 0x1112362c72f080a 0x734231852d05da) (w 0x2dc59b87dc888b 0x1b463b28b0d0dc6 0x1b7e49688e31665 0x1e143c4884f16b9)) (q (w 0x19c52446f98f0e 0x97452086b892b7 0x97c3e386d1056e 0x1e0c2a583428d73) (w 0x1f1c3c387650f12 0x1cf41e087088687 0x117414d87710dde 0xd0c3ee85bf165a))) (q (q (w 0x1c1a1a1c2b718fe 0x1cec05b88fd1482 0x9741a1876f0dda 0xd0e63f87dd0b7e) (w 0x2dc47e8ba70e09 0x1e14375876d0e72 0x1ae415b87c70686 0x97c63f87dd0b7e)) (q (w 0x1e2458688e28687 0x2ca1e0c7870f0a 0xd0c10f825d1482 0x2ce1a1821f134e) (w 0x2cc22ec4451659 0xd0c15b87c70782 0x2dc2059c26104be 0x2ca1a1c7dd0b7e))))) (q (q (q (q (w 0xc442f040b398b6 0x139c0cd84cd001e 0x129419587c8801f 0xf062ab8555094e) (w 0x2c0c35f88b90ae2 0x1b6c39d873d0e6e 0x17863e186910e5a 0x127c2528555001d)) (q (w 0x24b43e28b33094e 0x1acc40986af0cd2 0x2bf2368c9570d73 0x1e9c3c884e708f6) (w 0x19e40cd8a6f0da2 0x11ee35786690f86 0x1b9c3c583b310b9 0x2b8a23dc47b0f32))) (q (q (w 0x1d9c3b486d189ce 0x19e423d87710ede 0x17b42dc447b8f86 0x16e62738afd0fd2) (w 0x19e42dc80670da9 0x1abc33487c30d3e 0x1acc40987e508f2 0x204c3f28c0d0e5b)) (q (w 0xf04496476d8d66 0x1b3437383b31172 0x1db43cc879b0ed2 0x1f0c348824908f6) (w 0xf044f3876a8783 0xf063ee85bf0bc2 0x1786496849f0eb1 0x1b742f083b30ea5)))) (q (q (q (w 0x16e43c046cd8ec2 0x15144c5825a8edb 0x1e045e487308a8b 0x1cdc5e487948edf) (w 0x11841fe8b388f93 0x31fc39547e985b6 0x2c1c39686b89317 0x9241e087870f02)) (q (w 0x1e0458387ec8783 0x11ee23d877f0f0e 0x23fa35cc76d0f0d 0xecc49684a70fd2) (w 0x19e42dc87690dce 0x1abc33487c30d3e 0x19e423d84790d72 0x1abc33487c30d3e))) (q (q (w 0x1bbc475870888f7 0x24622dcc77118ce 0x1f1c12483c108f6 0x16e40e581b70a5e) (w 0x262c12e814b0536 0xad412f80b318fe 0x2a4414043c1856e 0x52c14d83c1188e)) (q (w 0x262c357864104ba 0x17b451943c198fe 0x139c5e4819b0502 0x16e6208858488f7) (w 0x51c25284eb0c3a 0xecc2ab8555125a 0x1da44c686e71172 0x1f0c34f869108f6)))))) (q (q (q (q (q (w 0x246223dc6af0c82 0x31fc12e814b0536 0xa041238a3289d7 0x319c37788b91792) (w 0x13ac23d87710f36 0x14bc12481f303de 0x1f0c348825f04ba 0x2cc63f86af0c82)) (q (w 0x24b40bf823288f7 0x6dc1d98557012a 0x52c37488b90502 0x1e843b58c470f92) (w 0x19041e0847b0f3e 0x262c3e186af0d22 0x97c12e852f0492 0x24b204ac0b318fe))) (q (q (w 0x23fa119cb070f5a 0x1b32177c46305de 0x25604a893104be 0x1872177c1cb05dd) (w 0x16141e0c1470822 0x25604a875c88f7 0x97c15a84450295 0x97448487c70e62)) (q (w 0x11160598095056e 0x1524537814d0a89 0x1dbc5d6819b0446 0x1e1c3b28781160e) (w 0x1172275c6b10c76 0xad412f8095056e 0x155c5198a2488bb 0x66c0db892d02fe)))) (q (q (q (w 0x2c1c3b784eb175a 0x1e1c3c487810296 0x1f1c124847308ba 0x202c12e89090a5e) (w 0x97c22280b3012a 0x1da41d986e68167 0x2544bb80b2888b 0x2ce0e78516812b)) (q (w 0x1c3204acc5b0129 0x1efa22ec5970a2a 0x21aa275cae30cf6 0x1b7c3d1454588d2) (w 0xecc37245ed925a 0xea43b8467b8ece 0x1f0c34889928753 0x1bac43886ee8d73))) (q (q (w 0x1b341d98b3a8d9b 0x1f0c34f845b07fa 0x1c3235cc6b9074a 0xa9a366c0951652) (w 0x103c44b46df8402 0x17b43c387a70f32 0x103e3e18c830d3e 0x103c26ec51309b9)) (q (w 0x2c340df81cd08ea 0x5b428a81e2881f 0xa9c12f81bf081e 0x1c3463f8c7b0dbe) (w 0x17b4641440f812a 0x13745d287988bdb 0x1e9c3cf87c30d3e 0x2cb40e681bf0d72))))) (q (q (q (q (w 0x254386840f08ea 0x1c3458f82b704be 0x734598440f812a 0x103c59682150e1a) (w 0xac553440f812a 0x1ae62cb82390e1a 0x11141d483a51401 0xebc3bc43a990ba)) (q (w 0x1dac37487830c3e 0x6dc0a343af8f42 0x12944728b970296 0x15c41198557094e) (w 0x1f0c348825d175a 0x1e4a119c761161a 0x2c3411987a710ba 0xf02119cb0d075e))) (q (q (w 0x28a40a58585036e 0x12942ab85550dfe 0x15c42b7885d094e 0x1f0c34f869104ba) (w 0x139c3478584875f 0xea433d43c18f32 0xadc58c83c1075e 0x25438687c30d3e)) (q (w 0xea43c943af8466 0x1a7c58c83af0f4e 0x8cc04a870d0f86 0xea64ab885c8467) (w 0x16e2119cc7b0465 0x15540db86a309d2 0x22e40a585710aae 0x1a7c348870304ba)))) (q (q (q (w 0x1e543c687a10f86 0xecc04a870d1632 0x8cc3b5879f0dd2 0x2c5c54f423398f6) (w 0x5b615a816d0a2a 0x2c640b6825f0465 0x103c04a86b90e1a 0x5b62398b48812b)) (q (w 0x1b3404a42339016 0x1e2453e8780812b 0x1f3a15ac7850f06 0xebe3c4854b0f5a) (w 0xf0624080150bb5 0x1e143c183af0f0d 0x152c2348b12875f 0x111616289a0881f))) (q (q (w 0x118a2a6c54d0bb5 0x28041d745b98266 0x152c3758797077e 0x15b42f683a50d3e) (w 0xe8233dc7c30d22 0x16e41628be11892 0x318423483af125e 0x19ec3d2879b0e7a)) (q (w 0x97c04a849f0ada 0x1f0c34885930bb2 0x17b41d286b10cb6 0x1a7c3c7467b98fe) (w 0x1044486468f8f86 0x16e4351870309d2 0x1ecc2b683b90452 0x1e543748bc70e6e))))))) (q (q (q (q (q (q (w 0x19ec3ce87a10aca 0xe940a581b70d1e 0x1abc2f686910d0a 0x97412f8c7f0f86) (w 0x2d5436242298ec2 0xee62c085850a92 0x1dd4208c54916a9 0x19ee2c284050b02)) (q (w 0x1a3e0a3832b169d 0x11cc04a829b0771 0x9740a584e70452 0x7f434743b998fe) (w 0x1cc4231813b0d7e 0x15542ab83a5077e 0x1ee4291856d0ae2 0xee435386a50cfa))) (q (q (w 0x31fc0a586db036e 0x139c24f825d04be 0x1b2403e87e283fb 0x1f60978ad30ee6) (w 0x280403e884f0b09 0x213a03ec3a509ce 0x1f42318b0b1482 0x148c2b6854916aa)) (q (w 0x1764348869f074a 0x164c3e1885d0cfa 0x25427381fd1702 0x97412f822908e6) (w 0x101406b407d893e 0x4cc38080f9191e 0x15245aa84630eee 0xe941df856d0f02)))) (q (q (q (w 0x21742ec85cd0d22 0x1cd437385930f86 0x31fc239809500fa 0x1d8c24f825f0452) (w 0x19ec52086fe80fb 0x1e2c27387c30d3e 0x11cc04a807d0f26 0x1f63ae825d0452)) (q (w 0x16142c0841116a1 0x2543e1869f18f6 0x1e9c3cf879909ce 0x1f6239822900fa) (w 0x1b2a06bc54b0ebd 0x15b424f88491726 0x1f1c1d7813b01ae 0x1f0c34885930bb2))) (q (q (w 0x35c58c870c81af 0x35e3ae8c7f00fa 0xe943e38463075d 0x35e3b180d70bda) (w 0x2bc1a980e31131 0x2a0c4258b71024a 0x164c2ec87570276 0x28a423d41fd8e56)) (q (w 0x129c25285550aae 0x1f0c34f892d0f8a 0x1bfc0a581b712ae 0x260c51541b78752) (w 0x8a62fe810104fe 0x9740fe81b70ead 0x2c6438687c7012a 0x1d7463f807d01ae))))) (q (q (q (q (w 0x4cc3ab407d8ec6 0x2b043ab40d78f8e 0x25403e80d70f8e 0x1a8415a407d8ec2) (w 0xbd41a983f481af 0x21cc30183fd109e 0x1cc43c080e909ce 0x10144c041b78dfa)) (q (w 0x2dcc42a82230eee 0x2dc42e8864101d2 0x123c1d141fd8dee 0x31d463b82550a7e) (w 0xbbc153427f86a6 0x4d612e825f026a 0x1f1c15b80d7183e 0x1f44988c7f0e1a))) (q (q (w 0x1e240db878281af 0x2a0c0fe872a836f 0x9fc4e541fd8ec6 0x4d40db427f9262) (w 0x9fc0fe870d0f8e 0x35c4988c7f0e1a 0x2c7c15b807d012a 0xb0a03ecc7b00fa)) (q (w 0x1f43b040d7938e 0x31cc0578c8680fb 0x1f742df88e3074a 0x1ce46288796826b) (w 0x164c2e081350e0a 0x25403e880b0e1a 0x974520876318fe 0x29044058918826b)))) (q (q (q (w 0x4d4388825d18fe 0x4d603e897700fa 0x88c0788a5b0ee5 0x1e040cd8bc9144a) (w 0x1f1c23987310dfa 0x256c35f41b78e1a 0x2dc20fec72f0de6 0x1f742df81fd1506)) (q (w 0x233c4a2427f8276 0xbbe1a983b1056b 0x202c23981b704fe 0x1f4119870d012a) (w 0x2df43b943a9826a 0x2bc0928b9501c6 0x19c3ee884b0b7e 0x4cc09787310d92))) (q (q (w 0x8cc38687c70752 0xea603e8095026a 0x7f45b8811f10a9 0x16fc2e085d70d8e) (w 0xa9a1d7c7dd0b26 0xebc10f8af1039a 0xbbc38681b7055a 0x202c23983a904ba)) (q (w 0x25409a807d0466 0x1f44bb825d1482 0xec203ec07d1652 0x1f204ac353082e) (w 0x2b840f1413598b6 0x102403285b6836f 0xbbe31982c88467 0xe8a1d4c32b104d)))))) (q (q (q (q (q (w 0xfd4247805111aa 0xd4c20b809507ee 0x21c08c8082812b 0x75e54b81d68233) (w 0x145a1d1c8bf1185 0x2c9c39f43af860a 0xec609a87c30c16 0x6c44fb8a7714f1)) (q (w 0xebe23a8107075e 0x8de11b80cb1181 0x27421dcc60b1589 0x2a22204c25b014a) (w 0x26c00444118c26 0x17361a6854288f7 0xd222f6cc3f0e85 0x50c07045fd8126))) (q (q (w 0x18ce55c89048c07 0xb0a11bc2370011 0x12e40a5467b92e6 0x1a8627a8aa48d1f) (w 0x29a2351c6b714d1 0x28405146a78a1e 0x18a632086288147 0xa2308c611055d)) (q (w 0x22ec43f4029861e 0xd2c167889a8d6f 0x3341e5839d0742 0x1ae643f8439021e) (w 0x1ae4221c4430ea9 0x1b1627384ea8d73 0x2044363c1170211 0x23741e185670616)))) (q (q (q (w 0x10e41a98b5716aa 0x43c35c800310fe 0x1b36458887e8d93 0x2d1236fc4391415) (w 0x197418e84610d8e 0x10e420b86cd0582 0x1b2408786b910fe 0xd2c4ec46c788e6)) (q (w 0x10e445289210742 0x7dc27546cd90fe 0x1d74566876309ce 0x1b12275c3a50eb6) (w 0x1d745668763183a 0x13ac39f88e10eb6 0x116c43f8439074a 0x1ae43b0887f0872))) (q (q (w 0x10542e2870d0eb2 0x1443f86c70d9a 0x11cc364810f019a 0x145c1438a4489d7) (w 0xb0432e831d168a 0x10e420b85970d9a 0x43c06686b910fe 0xa1e27584730d92)) (q (w 0x16442b288ab178d 0x1d7c5668a7e89d7 0x21ec34886ad0eb6 0x1b7c522822309d6) (w 0x1d6435c8761074a 0xa1c366841508b6 0x43c066887f0872 0xe82143c4730d92))))) (q (q (q (q (w 0xae42964025804a 0x2bc4280814a89d7 0x145e15e82b904ba 0x1d6c3af840f0ec5) (w 0x6340c3852d09ca 0x164412d822304ee 0x1d8443f841513ca 0x103c0b28276881f)) (q (w 0x11cc36486b90a2e 0x118422d83cd0eb2 0x43c06686cd082a 0xa1e143887f0872) (w 0x126c24b850d15f1 0x2754168835308ee 0x10e41438171138a 0x3443664287821e))) (q (q (w 0x19da207c87f06a6 0x145e43f84390266 0x145c35d87bd03b5 0xe8424f8a83074a) (w 0x1d743b0870d029a 0x2744642897f0eb2 0x1b3454580d10212 0x1443f85910872)) (q (w 0x334143840f0d72 0x13ec4fb4109821e 0x974145814b09f7 0x6a427d425d84b6) (w 0x5960b2814a89f7 0x13ec43f8a8b04ba 0x43c066840f05fe 0xe943f5425d850e)))) (q (q (q (w 0xa2c4fb84e51256 0x21fc2c8843904b6 0x97439f81f702ca 0x1d84386849f09f6) (w 0x2a2c17f87590eba 0x1ae443f81090d9a 0x43c0668287081e 0x27440d789388213)) (q (w 0x4240b585130d9a 0xa1c2078475000a 0x2932084c10f019a 0xa1c084825d8a16) (w 0x2b244058af88213 0x4240b889d505a2 0x110c21c810f050e 0xa1e00285b08213))) (q (q (w 0x10e42a3825514ad 0x1cfa17fc3530212 0x15242b3826110b2 0x104c3b183fd0a86) (w 0x2418283f5082e 0x34445281091422 0xd4c43f82ff08e6 0xe7412a810f0872)) (q (w 0xbfc23980d1114a 0x43c21c835310fe 0x13ee2b085cc881f 0x8ec28bc3570a8d) (w 0x103e20784428477 0x29622b2c1090011 0x10e42b285b18196 0x1596221810f0212)))))))) (q (q (q (q (q (q (q (w 0x15ac16283371249 0x1ab43dc892f14d6 0x10e434f86a50cb2 0x15ae24f84690b22) (w 0x231a2e2c92710fd 0x10e41c888a5140a 0x19722e6c87f082e 0x105c576834b0a0a)) (q (w 0x173422d450590fe 0x249c43f84170872 0x103c087887f082e 0x10240af814a8cef) (w 0x2d1408381090d46 0x141432e83010a06 0x295c1a5887f082e 0x159408484390cee))) (q (q (w 0x105c493810f081e 0x34a282c10f10fe 0xc041fa456b8ad6 0x10e41c888a50cef) (w 0x43c35b86b990fe 0x152c2a246bb8aca 0x21fc1d283cb0ec2 0x295c19b86b70a8b)) (q (w 0x43c08484390d76 0x1d7c28287630eba 0x1ade3ac875b081e 0x29aa2b5c54b0ad5) (w 0x170e2c8857f0b86 0x52c02c81a500a9 0x1b7c130813d00de 0x118c1f883ef0192)))) (q (q (q (w 0x27c458a8a730976 0xb0c45284190872 0x21fc2098565082a 0x1adc1fe856b0ec2) (w 0x1d8c3ad840f0ebe 0x43c3ac875d0a0a 0x27dc27b88ae80b3 0x10e420b8b45009e)) (q (w 0x164182840f10fe 0x116a1f8c10f0aca 0x13c27186a30d72 0x10e44e683f5168a) (w 0xc1423a810910fe 0x43c2b28059081e 0x1a943dc856c89c7 0x141624f85910afe))) (q (q (w 0x13944fb81ab054d 0xff43ae87590a0a 0x10e41d7887f0832 0xc1427180310a26) (w 0x1d7c3b0854b08ea 0x1641f88763081e 0x88404142a78aca 0x11c02581ab0107)) (q (w 0x148c2088680808f 0x7dc02389f709ca 0x118c130873f027a 0x27c424e84bb05e2) (w 0xebc53480c9054e 0x229416185130e1a 0x105420984190062 0xc143ae83f109c6))))) (q (q (q (q (w 0x21fc2c8843900b2 0x43c20784750212 0x11e2218565000e 0x12e20b81cd118d) (w 0x166180810707f1 0x116c35c88a514d2 0x10e42d8800910fe 0x2b4417f850f0212)) (q (w 0x6ae0878443008e 0x2a3c42a88090241 0x1cfc09d8a830e56 0x21fc35380af10b2) (w 0x1c3408484390b62 0x152c285875b0a1e 0x2b4417f875f0ec6 0x4860878443008e))) (q (q (w 0xa34111868314fd 0x1a7c43842218b22 0xfec19b8a6b0d5a 0x484083822100a6) (w 0x118c4f987610a96 0x10643b188a50586 0xff420b84150826 0x1d6c17f875f0356)) (q (w 0x21fc023850b15a2 0x110c2d880090eb2 0x29340848439021e 0x28404a8490808f) (w 0x14400480cb020a 0x10e41a983f707ea 0x43c023810910fe 0x30742f3872a80a7)))) (q (q (q (w 0x256541875b151e 0x24065c3551109 0x252090c43900b2 0x1c3428881330276) (w 0x48423080470a2a 0x21fc21c845b114a 0x10220d5c109021e 0x140c1c88353191a)) (q (w 0x484023858f140a 0x21fc21c845b114a 0x14a110c109021e 0x1d7c007835301fa) (w 0x8843b1854b0aaa 0x15c42a484a7094a 0x179433387b90ade 0x7dc159860b0c1e))) (q (q (w 0x116c1d281ab0e7e 0x92443f85910872 0xf8c08784790212 0x145438687610eba) (w 0x3e02385110eb6 0xadc029ca890e7d 0x1d7c06986a90c26 0x116416182cd0f52)) (q (w 0x1d6c3ae810f008e 0x1d8c209841507fa 0x1f4a07ec87f082e 0x4261a9838f08ee) (w 0x23b2007c00f1499 0x3f438641ab8cee 0x10e428a851108c6 0x43c20a88a5008e)))))) (q (q (q (q (q (w 0x1d840078a4d10fe 0x12c43d489f0801f 0x105420982c3059a 0x3c1e58927082e) (w 0x110c087804710fe 0x3c5ec8046801f 0x23b418283f4801f 0x3f60078716808f)) (q (w 0x48439580b516c9 0x22941e487d305a2 0x1b742b786990bf6 0x3f4087887f079a) (w 0x1d842a58591074a 0x12740a684968443 0x148c0ed82d1054f 0x2a0c04a81f90242))) (q (q (w 0x1cfc099813b0d86 0x88428a870d1512 0x1a5c30985eb0cfa 0x152c273856f0d32) (w 0x22941d285910ec6 0x1d6c3b0810f10fe 0x2d441740958eba 0x20a110c0fd0336)) (q (w 0x125c0b4801d0032 0x4f40fb87eb093a 0x48408182930e7e 0x145438682210e56) (w 0xfe41c7810901c6 0x139418e8a05064a 0x1d7404a804b0cba 0x16443ad847717b2)))) (q (q (q (w 0xf0c1d284610ebe 0xf3436e88a50792 0x249c3b0843908b6 0x286a00cc10f10fe) (w 0x1ab429a84671386 0xe3c2a5856f0d22 0x25e40688763066e 0x1d7c2c880190a22)) (q (w 0x22941e483c3074a 0x249c3b0843908b6 0x1c3200cc10f10fe 0x2c267850f10d2) (w 0xfd409082f50c92 0x8bc11883370e56 0x54c53f8a6b044e 0x1a4432c86670d5a))) (q (q (w 0x27943b1854b0ade 0x22941e483a50b22 0x249c3b0843908b6 0x11a407e810f10fe) (w 0x2e3ac875f0eb6 0x151416e83650bb5 0x2294187837f0ad6 0x1964240892f002a)) (q (w 0x21fc1d2887b0d22 0x1d6c234849f021e 0xb742a6404b8ebe 0x1734574833714d6) (w 0xb1400a804b0ec6 0x1964356892f0902 0x1d7424f887b0d22 0x1d7c3ad84690016))))) (q (q (q (q (w 0x229418783a506fe 0x249c3b0843908b6 0x643ac810f10fe 0x55c05a824e8017) (w 0x17ec2cb85130e1a 0x270c3ae887b0d32 0x643ac84750016 0xe941e688a50dba)) (q (w 0x1d8407e843908b6 0x2e087887f124e 0x3441fb804708f5 0x21fc21c8921073a) (w 0x26c56d4019821e 0x3c21c83f7073a 0x2e0058442808f 0x93400480af131d))) (q (q (w 0x15242a182230142 0x19ac2fd87b90ade 0xe942c884390cde 0x2f643ae404b81fa) (w 0x14417a804b11ea 0x2c1a983f707ea 0x314004404b8872 0x12c5ab8047073a)) (q (w 0xb044a2846708e6 0x1d6c3b0876311da 0xd4c1fb83f500a2 0x11e08784390016) (w 0x1cac386819b099d 0x199c1498b7f08ce 0x2364348873f14b6 0x152408b856f0f76)))) (q (q (q (w 0x116c230858f074a 0x1d6c3b088ed140a 0xbd443f80470b22 0xd4c1fb83f500a2) (w 0x11e08784390016 0x11e02385c5021d 0xd4c06888a50031 0x43c023800b10fe)) (q (w 0xa9c2b6400b8886 0x1a942fd87b9049e 0xe8406980af0d52 0x10e44f082cd0eba) (w 0x3f400583fd0b22 0x663b1854b0eb6 0x141c527850f17d5 0xe6c58a80af058a))) (q (q (w 0x3f420b843905d2 0x21fc0058415114a 0x4ec54140478eb2 0x55c0ed873f0097) (w 0x143c0f5870d0566 0x15b424e85070a5a 0x139430985eb0d22 0x29ac2e186890d5a)) (q (w 0x15ac3ae8047066e 0x118c07e83fd0b22 0x152c21c8415114a 0x2c43f84170ec6) (w 0x643ad875908d2 0x229420982c3082e 0x6643f800b082a 0x1524023c0dd14e9))))))) (q (q (q (q (q (q (w 0x139c3ac83370b86 0x1d742588b1514e6 0x643b089f3116a 0xff4007843908c6) (w 0x1d6c23b87630ebe 0x105445284130586 0x66005887f082e 0x120a041c4391261)) (q (w 0x1c340ab824f088a 0x17ec32c8a4d0a26 0x127c2b686990d22 0x20c3ac825d0eba) (w 0x229407e85910872 0x1d8c2a58019082a 0x1d7c005887f082e 0x77402581d68107))) (q (q (w 0x12e07e887f02ae 0x139436181f91179 0x64439f84e10276 0x204c305804b1512) (w 0x55c12785f70be2 0x2bc01885130e1a 0x29cc3ac847507de 0x22d43ae84b1162a)) (q (w 0x118c041876113e6 0x1d8c07e83fd0872 0x105416188a5082e 0x6443f800b0826) (w 0x27406e8ada8033 0x2294174800f14b6 0x104c20a82c3055a 0x10e443f800b06a6)))) (q (q (q (w 0x55c5bf870c801f 0x2bc0078467149e 0xb1407e843905d2 0x22943d482cd0eb2) (w 0x2c20984150586 0x43c00c835310fe 0x251445980308017 0x2c221400f919e)) (q (w 0x665b782808017 0x9c2018ca670f51 0x12ac16a404b91a2 0x2dec0c08af68107) (w 0x24fa04ac2d90956 0x26e1e5897b069a 0x253a050c0ad01c1 0x2c3e140d189e2))) (q (q (w 0x1c84439872281a7 0x16643d040fd8e4e 0xc6c18341098b42 0x45e6488776821f) (w 0x208c419876307d2 0x6c1d041218016 0x23a464741d7803e 0x1832110c00b16de)) (q (w 0x166c3cf41218242 0x166c3ae425d8b32 0xab600587de854f 0xb5600580f907d1) (w 0xab216cc7b50c86 0x29cc25a80af106a 0xba609988fb146e 0xe6c057833705b1))))) (q (q (q (q (w 0x28dc1758a730efa 0xff423188fb05d2 0xbfe00587dc85d3 0x2d7a180c00b11c9) (w 0x10d2182c00b1836 0x26f42388321119e 0xe740578220860f 0x18143228a2b066e)) (q (w 0x2ca438688550336 0x1d5437b8b6f0eb6 0x202c1fe800b0892 0x23243fa42218892) (w 0x1d6c39f80f90336 0x4c438687630eaa 0xba428784630266 0x1eaa174c44904f2))) (q (q (w 0xe3e00582af016a 0x884224880b05d1 0xff407c83048443 0xe46005896685d3) (w 0x206a1d7c00b121d 0xb521f7c00b02ae 0xc844a543f18d2a 0x1674110875687eb)) (q (w 0x8863b1875505d2 0x1026110825d05d1 0x1d5a207c0f10609 0x1d52208c00b189e) (w 0x21cc3ad44098812 0x27432744398eba 0x24fc4ca84be8887 0x2c1fe8ad701f2)))) (q (q (q (w 0x15603a8054888b 0x1d62cd859f0e95 0x1c32174c22105d2 0x11241fe8b1f0872) (w 0x16e4110830701f2 0x63a21cc2e90892 0x122429f418f8646 0x9ac520447b8af6)) (q (w 0x10e424bc4310923 0x2f2a21cc40905d2 0x2d437844a78266 0x102421c84448977) (w 0xba422485b90442 0xfc600583f08873 0x10241748439092d 0xe6a110c221054e))) (q (q (w 0xdcc1bd82e988f6 0x8843aa44098892 0x42608487a68443 0x103a110c2210ec5) (w 0x1d543b086f70b32 0x8841fe83cb169a 0x1d5c2ce890a8873 0x88600582210872)) (q (w 0x1d8a21cc5d90fc5 0x229c29642218442 0x2bc41989ac888b 0x1d545b782ad0d5e) (w 0x10a41fe800b04f2 0x16943b044978442 0x1d2a282c73f09c7 0x31a283c839171a)))))) (q (q (q (q (q (w 0x141424b40c7859e 0x1dcc55e88e4859f 0x2ebc37b44978016 0x2f92291c7570eaa) (w 0xb3e167800b1082 0xe7452a809d0a8d 0xd2404988fc8a6b 0xb8c1b1800b0dee)) (q (w 0x1d5c16a845307fe 0x1f7441985bf0c9a 0x151600580f90d5e 0x153614081eb1461) (w 0x210429783fd0a89 0x48a2b2c44906fe 0xb522b5c00b102e 0xffc41983b50bfa))) (q (q (w 0xb6c35787df11ca 0x1d5c3b0842b01f2 0x88429783fd06fe 0x1594224884104f2) (w 0xb3e3aa800b059e 0x10ba2b2c0af05b1 0x26f42388321137e 0x164622487568adf)) (q (w 0x28322d8c50b0cf5 0x13c44a545c3857a 0x2bc4fd82d48b8b 0x2c3ee86b50c8a) (w 0x2c4ac86fc8b9b 0x1f7432285228bb7 0x12a2f2c00b089e 0x288406e854104aa)))) (q (q (q (w 0x20342588a7308e6 0x22025c55d0af6 0x275458f818f00aa 0x156191814104e2) (w 0x37c06e80891041 0x8fc41884890742 0x7140df805504ce 0xdcc21783230546)) (q (w 0x234425582e906ae 0x15742bd8757021e 0x884167804b021a 0x2a0c5b9405584f2) (w 0x50438681c511fe 0xc8c1338b290546 0xd5c2178223047e 0x248c25f89bf0a82))) (q (q (w 0x1574468805508e6 0x884167804b0b86 0x193a02ac00b04f2 0x11cc58a854106ae) (w 0x15421584b114e6 0xb3c2ae857b04f2 0x266c47e40558442 0x1d0c37d87790b52)) (q (w 0x12d453980af05b2 0x15742bd83fd101a 0x214415140dd8016 0x170c25f88b30a16) (w 0x24c42ae827901ba 0x16ac3a540dd866e 0x15943aa40df8b4e 0xcdc06e842b14e6))))) (q (q (q (q (w 0xff402a8931162a 0x884167855d0af6 0x8a42d4885e80ab 0x1d1437e878301f2) (w 0x1ff206ec00b0ee6 0x132086c3970886 0x9c40e281bf03c6 0x16545e8848b0546)) (q (w 0x11ec1cf410f8892 0x7140c788208453 0x8a41b9842f0546 0x37408782670282) (w 0x23442bd83fd0956 0x112413c810d0aba 0x52c0e2869a81bb 0x11cc25f89bf085e))) (q (q (w 0x157446885c301ba 0x234404584490b2a 0x15411082cf0aba 0xc6c4598c2a8117) (w 0x170c2b7814b10a2 0x11242ca855d11a2 0x1e0c2d485cc81bb 0x1d52087c7730e8a)) (q (w 0xbac08780df0b9a 0x22c06e842b096a 0x15ec02a8449021a 0x9e41fe82cf0aba) (w 0x31343ab40558442 0x203411f81350117 0x11cc29f83570a82 0x88402a827912ee)))) (q (q (q (w 0x66c14140dd8016 0x191c2ec85c10bae 0x2c13c80f907d2 0x2dc44048282821b) (w 0x4343bb819b16de 0x170c231813b1506 0x14fc111833701ba 0x1c344bb84730a82)) (q (w 0x2c02a83fd1652 0x150c062823e81bb 0x16843ae40c5873a 0x16843bc410d8ec2) (w 0x274067410f8ef6 0xe744908543018a 0x63e1f88754818b 0x9e40628337021a))) (q (q (w 0x14fc06b8472818b 0x4d206bc2bf057a 0xff406e80c5021a 0x63a062c00b00aa) (w 0xcdc21483fd0116 0x314110842b01ae 0x3e449483e8818b 0x31206bc00b1506)) (q (w 0x2c60b40c58152 0x21b42d1878081bb 0x63e13c870d0336 0x2c13c827f08c5) (w 0xe840108a608453 0x144423882cd139e 0x1e442d0878c8043 0x55c290872284ff)))))))))) (q (q (q (w 0x174c32d848508fe 0x2bc16284670252 0x9e41ce839b0a6a 0x10e432341298016) (w 0x9fc094833705aa 0x2a0c114810f01f2 0xff4406802115ce 0x3144058b190e1a)) (q (w 0x176a094c22100aa 0xcdc3aa883f0bca 0x4a42e1856f1246 0x88406283fd1016) (w 0x4a61108055053e 0x4a409a880b0219 0x3160058055018a 0xdfc04585450ea9))) (q (q (w 0x314224852f07fa 0x3161108055053e 0x4a62ae88d10c49 0x1561108055018a) (w 0xfd2062c3c91019 0x1cfa114c5c30ade 0x3143ab428395e6 0x227a167c22100aa)) (q (w 0x1d24380879503ee 0xb3c485805485ab 0xb3c227808b0016 0xb661e58756859f) (w 0xc8413c85790889 0xb3c1e58377085e 0x2e980aa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,95),(7,5111781311830805546181079336722632),(12,1414250140231229482),(16,4929207435329477451757677033472174),(17,2709856361877761173736569165707382805113282705),(18,8191327264455261339783),(20,693308382694825778796159967242),(21,16040878255),(24,73450766923757856256327884),(25,954875282531164297),(28,563003283695091741),(35,9187577545775906037911),(37,42041886288398863301695484351737422016),(38,123160269013145),(41,175934746271791),(42,8966113035201755668539),(44,8191345281055344517259),(47,544755278406032920444406988938),(54,1697181528371671154694),(58,131954281291901),(59,117659959230615),(62,76171477220687430374391902),(65,75264524673637914204905686),(69,16644833409),(74,75264524673637914204618926),(77,75264598474121708652110024),(80,534854175943384603354314457224),(81,133605830647955),(83,17833685210871661313736710),(84,16645005533),(89,1080995317913796655),(98,1139534415615697111),(99,8191322754810601742471),(101,8191345281056015605907),(104,76473450493254742402875596),(105,3383424),(107,5313076674427351425071),(110,102265051414550),(111,131954281291873),(114,224852074258438),(115,8670969634171383144587),(125,102814874558598),(126,5111761502067953406028900836171802),(127,4612208486017445404701),(128,3383643),(132,1135043461646393468),(134,16644964481),(135,1117024663614005338),(137,67404366528360639111888943),(139,114856808354507320143347802),(140,792719855811936392),(144,794833676403340975669575827482),(148,1139547611231617217),(154,9150584965792367902814),(163,222104838832168),(168,31131758528153741401669642),(169,13208413748962376736809),(174,37783101309056310873382959),(178,100616858034311),(182,76171477315285565692141751),(190,891425031574052344718489616454),(199,74962034901235487602073643),(207,17531121683048928624328710),(213,8634076146574324023435),(217,8707921672963121168558),(219,71939720181063231424790694),(222,11879669928),(235,999917878961627271),(250,576512433712390161),(253,940931148534689195368192213057),(254,86446239720617425618026543),(265,1450152),(272,9298253509369731407931),(276,344406966321081349235943626171366300557468),(281,240188477803131574358856818694),(282,282275719203508000156018958354),(283,69521167570066619963097222),(285,1094498968694874259),(290,134704335896755),(302,136355549028477),(319,1117024664419311718),(321,105559626580056),(323,73148203422956718444896391),(339,16107184253),(342,119859250724886),(346,9298276039463033086162),(349,220457719136328),(357,846849518089057878094811643976),(359,9150679556780054995003),(362,4868357718848981662804083787628591),(364,136903762042976),(372,601711705027769378517525168187),(375,3173164278885084381190),(382,3911088087781599674378),(383,3506304),(384,70375254491224),(386,73446966471072129072193562),(387,76171292811814381706494108),(389,8634076146023963771018),(396,470969739224293079701220480315445999779858),(417,8043483048054287196174),(420,34457559077345613054541842),(429,8966135553199758000274),(430,599233709365912283561411625098),(439,76473450493255840974635180),(440,9298276039463033053394),(442,138554908754131),(446,134702188167317),(455,576496490122526745),(456,562999985562935343),(465,73450729886136376067539078),(468,1747458783464456209),(471,1048641),(472,9150584960291118522462),(476,226507784921153),(480,7261360160768925175141195842125895),(482,136903762043084),(483,119311441690777),(488,8781690611216795689130),(502,1558304301049856011),(503,4722830383870988599310),(504,576511335945879611),(505,9335174031210683580598),(506,74962293205222907937661128),(511,4722803383716654194714),(515,8781492450084345192587),(516,616567590331070159102630617301),(518,190771374563342),(519,73446966471072129072193565),(520,12987624843754616127580),(525,139103053766856),(527,9335174031209609765079),(533,139103053611165),(534,132507124990125),(536,1135030266232520860),(537,8966117539351138853014),(541,68727262158939),(542,106394770402078995073736791),(543,1013430876128936089),(544,12618090910408166268950),(558,15503966254),(573,75264635376620353927921863),(577,13208413754460270542886),(584,16711688349),(587,74961665939320320952074330),(595,1121520017173127325),(605,819740895967649815),(607,9187577558973267247304),(611,63145347830456800377844449370605707290),(616,16980074664),(618,15906463915),(622,1062978719843737770),(625,16644055105),(629,1085497268139204769),(630,1666430276203339874),(637,1139544310817661106),(642,16644571265),(643,136355549544577),(651,1094498968694833299),(657,12766155825180777791547),(659,8892402629997260775591),(678,94909458278089849632407567),(689,136355885244595),(693,30239120113686),(695,5132051339615880619121600573923484),(712,14967038048),(713,28992077918),(726,213856219643910),(727,71939720181062681064751242),(728,76473708761182573487096008),(729,213308745809960),(730,222652312666118),(731,224851335921670),(732,1013431976446140573),(733,3449143),(734,1400676665629884454),(735,3514655),(736,3547451),(737,1008927827197239452),(738,9335169526511544615112),(739,3449113),(740,3514649),(741,3514653),(743,1292603470189002844),(746,3468199578132176617486),(748,3547423),(750,3187043),(751,15973753047),(752,8486078801186734719064),(756,1044962120432017583),(757,3547439),(758,8043645193034236928064),(759,8966189605742276354218),(761,297140370178357800864439525423),(762,3121473),(765,3547447),(767,9298167940976341516444),(769,4543794599349140874029354768793736),(771,1711498159119638620),(772,157236001693722),(776,28723642433),(777,3547457),(778,3187015),(779,3099395317538511470598),(780,3219787),(781,218258695880776),(782,222656742391880),(783,68725987041368),(784,224306009833544),(785,576509136654090295),(786,16980123816),(788,15385679000909204119611),(789,15973753051),(790,3911052058430999183366),(792,432391748816797712),(793,702631916922953750),(796,2842967),(797,3449175),(798,3514711),(800,3416379),(802,3514715),(806,3514721),(809,1878071421747232876),(810,4206317070396749398031),(813,3449191),(814,9335169527061367455956),(817,1139543212648317098),(820,3416427),(822,3481963),(826,37480832969660159670714408),(830,3481969),(831,130853629173902),(834,3416435),(835,3449203),(839,132506789159084),(841,1094503917571219657),(845,1085498366912733360),(846,9003105606939157643476),(848,132506923163821),(853,70375052943408),(855,27918336094),(856,28186771550),(857,28455207006),(858,576512435457318934),(864,4722803382067185033238),(872,111225787635561995961163824),(876,117659959230487),(892,623996742129880823407181561950),(901,2629919),(903,1080943079768596527),(911,8486321992267675230262),(983,1008926173768187931),(984,157788509052976),(986,157236270161942),(987,238052857880624),(988,3449209),(991,13872496542763753201752),(992,1035947773545725979),(994,576527280542302296),(995,869295341987176542),(997,3481959),(998,38689869460746878073749542),(1000,4464634545523806421080),(1001,74962256325246109491986630),(1002,8707854111270720045196),(1003,1058448728514674830),(1004,11142297321521979711530),(1005,1441222257086570543),(1008,1292559484488859662),(1009,157236270161934),(1010,11142315338119512449038),(1011,1094477525801844870),(1015,8892402629997260824749),(1016,3468204084480851525646),(1017,1288082823433101326),(1019,139104396075240),(1020,123709756547229),(1021,131406740816032),(1022,1139547611231568050),(1023,864759302471499804),(1024,1013431975439237273),(1025,1121520017172856985),(1026,1121530463808848073),(1027,11843386209406458495064),(1028,2580767),(1029,16175161566),(1030,139103322218696),(1031,12953297049),(1032,139103322202272),(1033,3481903),(1034,1711436585662947419),(1035,157783609884694),(1036,157785757507622),(1038,38689426680315922522431502),(1039,1040432131183337622),(1040,16107307105),(1041,3416445),(1042,12953460911),(1043,213310893555784),(1044,194072392769584),(1045,842267148361449518),(1046,1062978718233223343),(1048,1139547611231699122),(1049,3416411),(1050,136352327803005),(1051,1139547611231748312),(1053,9187528005075795230806),(1054,138555109933185),(1055,136355549806721),(1056,136354475802753),(1057,1117015865105063990),(1058,1040432130981970062),(1059,3468204084480583057422),(1060,1035930179346415643),(1061,70375052591118),(1062,1085498366912831664),(1063,1135030266030686301),(1064,130857655943341),(1065,113650834045480676736303169),(1067,126456052433063),(1068,68727262117953),(1069,8486484158686758821927),(1070,4722911480553876996184),(1072,576496490391158810),(1073,1450156),(1074,8154442781860312916155),(1075,1918659564040838266886),(1076,32340684347767820887670790),(1078,9150639005139001606187),(1079,1042418960044743255793500348454),(1082,1071985919098314891),(1083,1071985919098216587),(1084,9664602209),(1086,11437499296285878313007),(1088,1071952929722843179),(1089,16107962512),(1090,8191345281055680061587),(1091,16980582593),(1092,576512433309761578),(1093,132506990731465),(1094,1396211548909133874),(1095,132507124957233),(1096,1914089222441812010),(1097,138546586230899),(1098,1693481561586868312),(1102,1013431426891849928),(1104,103367622207080622914215958),(1105,1094477525197996179),(1106,123709622509772),(1108,136904298930380),(1110,136352328163480),(1113,121510196502728),(1115,123709890977992),(1116,13872528070710125060121),(1121,1094477526070509718),(1122,1094477526070542490),(1125,119311374540943),(1126,8929066404873044705419),(1127,133605831188693),(1128,136905573990569),(1129,8154384215269987958920),(1130,118209782145162),(1131,999919527894032538),(1132,98416760938634),(1133,157236001456153),(1134,1094498968359362743),(1135,27506272503542194532073478),(1136,1013431976714576017),(1137,563016481593081944),(1138,576514084926357592),(1139,4722789871818260496410),(1141,391845605993062425),(1142,8634076146574324023500),(1143,1941672),(1144,21475860545),(1145,1135037413930541228),(1146,13356005721448725102666),(1147,1121528814340202672),(1148,123709622419609),(1150,1288081174434127894),(1152,12765709902292852490266),(1153,1099011914909311159),(1154,70375052623894),(1155,47832447205402),(1158,4722929496601989464156),(1160,792726453888360590),(1161,75264155229784252521087041),(1162,601710798849949524908637053062),(1163,1013431976445812881),(1165,4722789853673566847002),(1166,576512433041326102),(1167,4722789869067065245721),(1168,999917878962176135),(1169,8486502191785355919560),(1171,136904298954967),(1173,1067476821644869837),(1174,576527279736995928),(1175,13208413754460270772294),(1176,15772475614),(1177,127008761438377),(1178,1121523315976691881),(1179,170430141227058),(1180,1071985919098724522),(1181,1121530463808970968),(1182,1139547611231781084),(1183,9187514500331140169928),(1184,1558296054712582203),(1185,8670969634721743126733),(1186,9298276039463033012434),(1187,136905372803244),(1188,12550733981),(1190,69521536662591675915976904),(1191,8781713157805590659276),(1192,576512433309761562),(1193,76473524289237686672859340),(1194,1139544312227045589),(1198,98417969029258),(1199,123709823869144),(1200,136905372827879),(1201,131406740816088),(1202,116560246309013),(1204,34456525915544701768908806),(1205,132504104607916),(1206,70374582861849),(1207,16174817457),(1208,1288079527045947421),(1210,133605831123122),(1211,16175128798),(1214,195164521971718),(1215,1013431975707648145),(1217,134156726722611),(1218,1071984270166769703),(1219,1288079527045734425),(1220,9298280541963685781725),(1224,9187573055923462873301),(1227,70377133555777),(1228,16711688364),(1229,19261292609),(1230,1085498367852019885),(1231,1139544862318362829),(1233,8781442908838840983698),(1234,1666466560019808338),(1237,9335151511563212128460),(1239,1558314196654506013),(1240,999919524135018579),(1241,132506923311277),(1242,4908912643605202259445476209877192),(1243,1085494518957662409),(1244,9187550532427432255689),(1245,76171477315286115515269330),(1246,8966180598543021744346),(1247,1139544311555875029),(1248,200662080110598),(1252,4464548966684787482649),(1253,15973703895),(1257,106390195055573523063570461),(1258,8523395679932774801543),(1259,8929066404872709161106),(1261,73148203431966121018425546),(1262,73148535482366097423524041),(1263,123709555400864),(1265,999917878961135639),(1268,599233709365916789913845137612),(1269,76473487400253688637006042),(1270,132506923630797),(1271,9187564047073665220781),(1273,9298280542513911234761),(1274,69521425977624183921279176),(1276,132507124957353),(1278,1121528814340243625),(1279,1121528814206017705),(1281,1288081174165667865),(1282,1067475172176052429),(1283,999917328870719511),(1284,76473745663681218024734920),(1285,1080992568866226350),(1287,157236001693710),(1288,8966117537701804040339),(1289,1121529913046376658),(1290,132507124498605),(1291,132506118004889),(1293,74962256325246109492125894),(1294,1040428282691272873),(1295,626471110866718633786099810516),(1296,1139547610023706784),(1297,9335174027911947329752),(1298,576512433309696026),(1299,238047958712342),(1301,104575551798932480008347677),(1302,1013428126947156118),(1303,1058448728716075162),(1306,224854087524358),(1307,123709890822301),(1308,8892402596458196713614),(1309,9187564045425740357849),(1310,8781695141208057569449),(1311,8670987650769452613770),(1312,12953387165),(1313,1049465169229701263),(1314,968374537145409671),(1315,12953542824),(1316,157236269916174),(1317,9335052420824927109274),(1320,1139543212849225901),(1321,138551351451804),(1322,8966135548799832473746),(1323,8486502191235264069766),(1325,1094498968963571890),(1326,73450582456316567458594962),(1327,13208386729564038815782),(1328,71939609680754869359984774),(1329,589329282504820461436558229638),(1330,1135039063399309484),(1334,309519165923789295375412863002),(1335,4722789847626051567654),(1336,1396179110363324454),(1337,1049460773398061206),(1338,9187577545775906037912),(1341,1089992620221554834),(1343,13651113095330943262770),(1344,1121528814340243657),(1345,9664061455),(1346,576512433041121294),(1347,1540279456911474743),(1348,175929444278319),(1349,1058469622188712090),(1350,16711688379),(1351,12483526683),(1352,1080966175620202523),(1353,1085496717980688557),(1354,1071985919098462378),(1356,238050575859726),(1357,792710509358342159),(1358,9298240007917839073450),(1360,55012618834602977764950150),(1361,102816082649256),(1363,1135043461848514738),(1364,1085464278964977830),(1365,132506721845423),(1366,102816283992218),(1367,136352328212647),(1368,130853629149353),(1369,139104597278893),(1370,9335124487216131694765),(1371,6715407572583371096198),(1372,10469728283),(1373,1099011915781652655),(1375,1013431976379121824),(1377,73450730043779953600913542),(1379,8670987648018593210506),(1381,1135026963334570077),(1382,138554706436213),(1384,16175194339),(1386,1071953480082858126),(1387,1135028616763613340),(1390,788210208870621318),(1391,1067475718978773158),(1393,13577348635934797389872),(1394,111225640025577860217970735),(1395,1013431976446140561),(1397,1121528814205984944),(1400,9150670557825929183400),(1402,132506990739625),(1403,1121528814339752105),(1405,1139543212647915689),(1406,109412398870107956040917039),(1407,16175186093),(1408,53332622712880),(1410,9150548930945954291766),(1413,1711436585461702748),(1415,117654254460953),(1416,117657945514073),(1418,8597218688323234226386),(1419,1071953480082833547),(1420,15772401839),(1421,1013431975640563865),(1422,1053967119119909031),(1423,15503966383),(1424,132504104607912),(1425,123709756276893),(1426,1013431426891849943),(1427,21475631169),(1428,16175055023),(1429,71939831077705953421156518),(1430,12953510060),(1431,72846562335905072721289382),(1434,76171182144862937689759914),(1438,139104396099757),(1439,127008694296751),(1440,981870491076845706),(1441,132506252402863),(1442,1013430877135913114),(1443,132506990764208),(1444,9298276039463032807607),(1445,8892402616801242251433),(1449,13872528070710125273191),(1450,1099011914909573335),(1451,1094495120471548039),(1452,16174686383),(1453,1071952930192801931),(1454,563016481593081948),(1456,1085498367583584425),(1457,1085498367583723689),(1458,1396179110363324438),(1459,16711606444),(1460,1409191),(1461,1117012566838542363),(1462,126456051392551),(1463,119857236893723),(1464,10552519480648845975566),(1465,579421830598534487744113401870),(1466,8633913996085943459883),(1467,837755298705260571),(1468,9150620988537844391975),(1470,1094495120403939478),(1473,170430141227046),(1474,8781447412438468468878),(1475,1292601818639646749),(1476,222654258888719),(1477,747786514375139103323181146126),(1479,16711516313),(1480,1099011913835569335),(1484,1837537373954220104),(1485,794689),(1486,72846562317888475188551850),(1487,1396207697397170198),(1488,4827792911429812183138106617438374),(1489,792729753094307879),(1492,1085498367583789232),(1493,213858702778378),(1496,1013430876934217881),(1497,1013430877135978650),(1498,1121528814339956912),(1499,4722884448507799199770),(1500,1693419988130340967),(1501,29059186753),(1502,891425031574052344718489354278),(1503,172629432950834),(1504,1396146124410445865),(1505,767614100285683728870908674075),(1506,1085496717779411117),(1508,4722848419710780194863),(1509,1121520017172856989),(1510,139104396075184),(1511,8195009592078595304595239553302568),(1512,1099011914909302966),(1513,1918673077040220094479),(1514,62128715735087),(1515,1010267275345448851108805279782),(1517,1085495617529675945),(1518,9187491980684071370912),(1519,1013431976714248337),(1522,12885950558),(1523,9298023807094353002650),(1524,1071953479478657070),(1526,130853494702126),(1527,9187564047073665196177),(1528,16913268865),(1529,138548934877277),(1530,1121528814339891369),(1531,12953460782),(1532,9187550532425552830630),(1533,1080987064529297504),(1534,119855156830301),(1535,871585959134110364017168752734),(1536,8781492448434943303822),(1537,71937580309205585711210639),(1538,83568722632727),(1539,1004403333962997902),(1540,1139547611231617196),(1541,3099395317540994605066),(1543,12282331289),(1544,4722803383716654276633),(1545,1071986465498595425),(1546,132506990665904),(1548,15033442369),(1550,131951059410991),(1552,235851351302158),(1553,238050106335270),(1554,119857237680263),(1555,1401000),(1556,837769592356388891),(1558,1835200),(1559,544997683627565103),(1560,235851351547918),(1561,136352328237233),(1562,131957099831405),(1563,132506117865645),(1564,9298212975316300472413),(1565,623988277804297944960393756820),(1566,1396214294466838550),(1568,15637815467),(1569,108203104088588605979025455),(1570,1139543212648046761),(1571,8855491099955487432747),(1573,14966014038),(1575,106394622395765445926568028),(1578,157240632500238),(1579,10552519497145681133582),(1580,138554572284001),(1581,16980123831),(1582,136349643186265),(1583,1135026965348057115),(1584,9298275989428407902297),(1585,1878139591669481564),(1586,9150269678078552424540),(1587,9298212957725321977899),(1590,138554573144173),(1591,911200040096166672033479721008),(1592,14020660535082456449116),(1596,157244794028054),(1598,9150593986187239162008),(1600,12953427996),(1604,14631256091),(1605,981886983817609243),(1607,10552519480648845975574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568573,get4 s2568573 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568573 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c32885c10031 0x2c06f84528033 0x6600c82d485d7 0x3e45df898307d1) (w 0x192c08086510b82 0xcdc29142d58016 0x1c3458f84730a7e 0xbac32581010032)) (q (w 0x157416c83a505d2 0x88402a82cf0796 0x2584175401987fa 0xe3429f82d508e6) (w 0x10bc19083a50032 0xf2c2ae837705b2 0xff41108055059e 0xba600584528033))) (q (q (w 0xb3c11088870031 0xf3c110842b0eaa 0x52a00cc055059e 0x1fdc28584b710a2) (w 0xc8c16a82ea8647 0x221c2ae83a505b2 0xff4217831b0eaa 0xb3c11083cb06ee)) (q (w 0xf3c215801900aa 0x661108055059e 0x1b5a02ac00b0d55 0x16943a842218976) (w 0x2c5f288350f4e 0x20cc55c83e8859f 0x27d216ac00b0d5e 0xb6622483f5114a)))) (q (q (q (w 0x1caa175c3cd08c5 0xdcc4a643238032 0x941d143c98892 0x2c5ea40259186) (w 0xfd64d786f68747 0x10ae00586af1066 0x1664383840d135d 0x4ec3b18a830856)) (q (w 0x10e62158762881b 0x110e578818d0a59 0x1c945bc80b5108d 0x10e43b185990dda) (w 0x7ac10f8a830016 0x103423183cd0886 0x10d44a28321066e 0x2b44386816d0792))) (q (q (w 0x165c56b8b2912ee 0x10c422482cf0646 0xe6c24782b482db 0xad622483730786) (w 0x18ca084c25d0211 0x123c503825d8016 0x1d8c2158337128a 0x11242cb82b50212)) (q (w 0xcdc21c42b58862 0x11cc1e489450787 0x2b5c0b68109056a 0x248a0b6c7550862) (w 0x280c19b86db079a 0x164c41985d907d2 0x1bcc38980eb0d5e 0x2c224810900fa))))) (q (q (q (q (w 0x2442aa8234856b 0x1f1412784a1048e 0x1c8c0ab892d111a 0x17ec1d2879f0f1a) (w 0x1d8211ac00b0b26 0x8d4206c00b0bc2 0x8d61d2882d0a5e 0x2a0c4258a490441)) (q (w 0x164c2ec813b0272 0x280a215c00b0212 0x1c24377872701d6 0x10ac23183cd046a) (w 0xc3c00c85930bb2 0xc6c190882d0e1a 0x1124084807d086a 0xff415a800b0862))) (q (q (w 0x2b5c16c83c90032 0x5b418382cf0862 0xf0c49f407d8eaa 0x8d630588f082db) (w 0x5b43be89970e85 0x10c403e89890016 0x167c39f416d95ae 0x167c3a142b58ec6)) (q (w 0xad40b643c38efa 0x1bcc5c381fc82db 0x49a0fec72f0e7a 0x191c2ec8a490442) (w 0x10ae005876307ea 0x7ac29684b7148d 0x1b840ab80b5108e 0x98421587750e36)))) (q (q (q (w 0x4e43868a8303fa 0xcdc0b68b290276 0x118c4c48321127e 0x2b5c00c809b086a) (w 0x1f421883cb0892 0x173c62a409b8016 0x1d8c5418075186a 0x1c5c075838e82db)) (q (w 0x1d439f86f70dba 0x71446940758ec6 0xdc085814b0092 0x8e450889d517ce) (w 0x5b409b807504ca 0xff458f870d0e56 0x26c2248ad70032 0x1f41e58409086a))) (q (q (w 0x17d43ed40758862 0x2c7c585870d02db 0x1d0c3bb87790786 0x11241fe80750efa) (w 0x2a8203ac09b0862 0x7140a481e104ae 0x12402783a10552 0x2f9c612810b05ae)) (q (w 0x282c1e584490e56 0xf2c25f853d0892 0x6403a893f06ae 0x26c218807d15ae) (w 0x20cc41184c6809f 0x315407587f10ba2 0x2a0c37b875b183a 0x1d8c3ae859b0016)))))) (q (q (q (q (q (w 0x112458f870d0eaa 0x166c2bf40758276 0x1a7c12bcc350eba 0x1d8c1fa83c38202) (w 0x139c2cd890c8813 0x10243be87770ef2 0x12fc49f8549066e 0x26c231804f00ea)) (q (w 0xf2c2248ad707fa 0x13e005843100fa 0x1d621884491016 0x26e36581570d79) (w 0x10260d8810b17cd 0x1bcc39480ff0e79 0x3fe00c84090e5e 0x4ec0fe81a91331))) (q (q (w 0x1384289870d01fe 0x152429e853b09b6 0x118c1908075097e 0xcdc1ab88b3086a) (w 0x13c183893f0792 0x10c4224807d0796 0x2d8200cc01915ae 0xebc39f404f8a1a)) (q (w 0x5c406688c280eb 0xf2c08d846280fb 0xa4419140ff8892 0x1c5c54286dc8237) (w 0x2a448141718016 0x7f61cb88c28153 0x132a0b3cb9102ce 0xc1e3b1875b186a)))) (q (q (q (w 0xf2628a816317f1 0x1454168816f0935 0x1d744038a8882df 0x102600587570e7e) (w 0x2c2a215c1830931 0xc6c416416d82da 0xa4416744318642 0x248a167c3230032)) (q (w 0x230a21cc37306ee 0x6c411b88d502ca 0xdec5c8416589be 0x3fc167423786e6) (w 0x55c39140ff8032 0x2fec3c442cf8f1a 0x2e6c39f437b98b2 0x46c07f8c2c8887))) (q (q (w 0x183c15940198032 0x8207fc1f710de 0x2d436e40218d26 0x4dc222c24f0237) (w 0x7d42c986c30bf6 0x118c386897716da 0x2c38b84491686 0x2c7c617870c88a7)) (q (w 0xbdc30b44898016 0xfa41f380ef01da 0x15241b4853f066e 0x127c437856d02b6) (w 0x1224239875910ba 0x1ac435787b91066 0x31416d84530eba 0x1d6c2828717101a))))) (q (q (q (q (w 0x1d5439f87610dee 0x2c00c844907fa 0x3be00586b081db 0xed441980bb0631) (w 0x1abc48283ff05c6 0x1b0218cc00b11ca 0xf9e36e8c5d016a 0x1d8437b80eb0631)) (q (w 0x14bc1bf87570eaa 0x3b607683fd1082 0x1c5a18ccb170fcd 0x8416140ed81da) (w 0x26fc2248425163e 0x8600c84710ade 0xb6414b868f0fed 0x2db407f42d98032))) (q (q (w 0x1d743ac849f0e2e 0x141c39f80ff8ec2 0xb642248b190e1a 0xb6607680210646) (w 0x10bc386822901fd 0x8400c84391632 0xb642e1884101da 0x7ac3d88c5481ff)) (q (w 0x6bc3eb81e300c6 0x5342de824a8453 0x17143ae849f0452 0x233c27d84670446) (w 0xf9c0268431085e 0x1d8437b87170eb2 0x16542e187570eaa 0x84191801901fe)))) (q (q (q (w 0x1cfc16c884101da 0x8414c83228043 0x2c63240218032 0x3fe00588e681db) (w 0x84114c2930645 0xf2c02540218032 0xe9414187568097 0xff45948b1f097e)) (q (w 0x8402585c30aba 0x37c20442838032 0x12dc57a40df8eae 0xe9406f42d98296) (w 0x1c342ae88d101bf 0xa5c16c84d107cf 0x12c19183fd0b1a 0x12e14180190042))) (q (q (w 0x14fc23983c907cd 0xb64468838d0726 0xff42c682970296 0x1342141c4490aba) (w 0xa0c02542d991a2 0x12e00c80210646 0x15ec53980471441 0x842ae83cb101a)) (q (w 0x27fc06f40478032 0x163414b814b11a2 0xff458c870d008e 0x84025855d0646) (w 0xe343fe40478032 0x137c0a5828511a2 0x10bc2c682970636 0x37e22485950aba))))))) (q (q (q (q (q (q (w 0x11c06f837705b1 0x842ae83230096 0x6419182930032 0x8600c83230532) (w 0x22b40a5818b05e5 0xb3424383a10192 0x2a4239880d018a 0xc8c01085970032)) (q (w 0x165c56880a8808f 0x10440fb88288097 0x326420873f0eba 0x1c3414b814b04c6) (w 0x12c00c83fd163e 0x11e0108323008e 0x11c025c4730151 0x59a023c0210646))) (q (q (w 0x11c02584d10b16 0x11e01083230032 0x1d74091870b0fb5 0x2bc386800b0e7e) (w 0x314462802501c6 0x177c4988b1909ae 0x6440585070152 0x960108323008e)) (q (w 0x10c460780c90e19 0x8dc1fe8025085e 0x11c00c880b052e 0xc8c14c80210646) (w 0x10c40b240258032 0x15bc21783210636 0x640108297046e 0x9414c84490b2a)))) (q (q (q (w 0x8a400c80470646 0xa5c5b340258032 0x6401080250646 0x248c21c89b48033) (w 0x2b343b040218032 0x11e0058122804b 0xe12025c00b024d 0x2c09240a98016)) (q (w 0x37e00583ea8193 0xe22091c00b07d1 0x2c1c541258016 0x5960058386824f) (w 0x211a0b3c00b1095 0x2c47142298016 0xa0e00588fc846f 0x247a16cc00b1239))) (q (q (w 0x2c3e2431b8016 0xc8e00585928643 0x1aca1bbc00b0d5d 0x2c48d43858016) (w 0xe260058904870f 0xb2a1c5c00b1391 0x2c51542cb8016 0xe8600587cc8727)) (q (w 0x1f421e4c00b1601 0x2c50143e78016 0xfae005890c87d3 0x2d72204c00b16e1) (w 0x2c4a844118016 0x10c60058b72885f 0x222221cc00b1791 0x2c53744538016))))) (q (q (q (q (w 0x1226005881c890f 0x28921ffc00b07fd 0x2c627448b8016 0x12860058a98891f) (w 0x44a25dc00b1821 0x2c5db41138016 0x132e005885c898f 0x1f1a26bc00b0fe1)) (q (w 0x2c37c44e18016 0x141e00585d489f7 0x323a1a1c00b0685 0x2c4e945218016) (w 0x14d60058bfe8a47 0x4d229dc00b1259 0x2c1d841358016 0x7d600581f48763))) (q (q (w 0x2d6a005c00b0d69 0x308417f45458b2a 0x15be0ab82288acb 0x26645b3818704e1) (w 0x13cc23984ab0a56 0xad22bfcad10a02 0x4922c9c3d91412 0x2c842c945a78c7a)) (q (w 0x15fc2948525096e 0xf7429f88a915a2 0x17ac5b681da8aff 0x164e54181650c7e) (w 0x164c38c856f1075 0x9843868a830db2 0xe9428c821f041e 0x164e0f583dd0796)))) (q (q (q (w 0x16ae3b8859f0e81 0x13cc29485930569 0x22a456884731476 0x14044cc82b48b27) (w 0x2824454859312c2 0x164e2bf833707b2 0x20e1e5850d0105 0xf2c2c9862b0d39)) (q (w 0x2664280852c8b7b 0x176402542b98572 0x594013863f00c6 0x9c40c586d900ee) (w 0x16400482b90b56 0x8fc42b84611152 0x111c1ee83a50af2 0x143c1ec83cb05a6))) (q (q (w 0x1dc13082b480ef 0x1a7405280830b7a 0x15fc19b85930a82 0x1de1ec8a090796) (w 0x1da041cb6d04a1 0x8544f740778aee 0x1dc4b1826b0296 0x15744028a088573)) (q (w 0x2a040e4886285a7 0xb4c15a41c9976a 0x302203bc0770572 0xad215cc93d09fe) (w 0xf5423282b9056e 0x14b203bc75f00ee 0xae60a4818711e6 0x1a7456881c91019)))))) (q (q (q (q (q (w 0x7262ae8421082e 0xf2c2bd84b51019 0x118a0e4c55d0392 0x72415a8447056e) (w 0x2b5a169c75f00ee 0xad413582d31482 0xb4e3af80770392 0x2644467899d08e5)) (q (w 0xad4135814b042a 0xf7603b875f0392 0x1a6c1ee829b0869 0xad4135814b042a) (w 0x18ac3af80770392 0x35c0cd8776842b 0x151c32083370502 0x2dbc20482230ba2))) (q (q (w 0xa3c541872b0862 0x52c14d84630276 0x2b44287870d116e 0xb4c10a85950a16) (w 0x72415a83fd04d6 0x1a7206bc75f00ee 0x1d7c2cb8ad10aee 0x35c22a83cb07aa)) (q (w 0xf6444e41c980ee 0x1dc06b81c9042b 0x8544f988b680ef 0x35e03b852f110e) (w 0xc74230857909d5 0xf541e589db13d2 0x14bc28580d712be 0x35e315844700ee)))) (q (q (q (w 0x7920e4c01d02f1 0xfd210acaa91486 0xb4e3b18755067e 0x35c3aa431d8ea6) (w 0x11c3da8b7687ab 0x174441982d287bb 0x1dc06b888707ba 0x98436c42d38266)) (q (w 0x4e41bf83d505a6 0x116a1eac75305a7 0x249a010c4490042 0x24ec010437386e6) (w 0xf2c1ce89f306ea 0x35c44383d50892 0xd7a010c0770a5e 0x35c04f836106e6))) (q (q (w 0x8601080770a5e 0xe6c4f9897705ad 0x14bc44384491242 0x27e169875300ee) (w 0xb4c04f83cb0ea5 0x1d8a010ca8d0042 0x6c143409f854e 0xedc1de86208037)) (q (w 0xa1e1e589de81af 0x322169c3fd1615 0x2c42db435f81d2 0xd862878a388163) (w 0x185a1b9c7e10095 0x185a1b2c365012e 0x23da046c36d011a 0x1764191436d8a1a))))) (q (q (q (q (w 0x1614069869e86eb 0xede069860a873b 0xa8a1dec19b070d 0x16941d742a3885a) (w 0x10c609b843e87ab 0x300221ac0730cfd 0x44c3a2443f80de 0x294c0a48aa089d7)) (q (w 0xcfc07f42a98552 0x15fe60c873e8af3 0x164e2ca84b713f1 0x16ae11780e9120d) (w 0xb044f684af0b61 0x2f6c3fb45b1857a 0x3e407587fe8b7b 0x171659e814a8b87))) (q (q (w 0x173639f85a90eb9 0x14a22e7c59513f9 0x52a2eac5250312 0x138c0e685938b26) (w 0x173c2e245d78e7e 0x175c39f84e30b2a 0x1d8c39f85a90eba 0x13ba271c73f0b3e)) (q (w 0x22a4282459f9382 0x105c4f445c58afe 0x10942bb899e8b9f 0x15fc28282b50b8a) (w 0x2c542bd45c58b9a 0x161c445880c8af7 0x105c4f545d788b6 0x177e511852c8bb7)))) (q (q (q (w 0x138c2e2845b0afd 0x8145c7813c8bc3 0x12d42ef84290422 0x171423185e1101a) (w 0x14142bf82b509c6 0xa5c39542118b9a 0x1c340c385f30296 0x16a42d287170422)) (q (w 0x203425a85df0e7e 0x14bc2f085db0eb6 0x17142bf850500ee 0x8463ac82b50b9a) (w 0x52c13382170279 0x177c214821104ca 0x203425a84e308c6 0x173428285e10afe))) (q (q (w 0x24ea09ec2b50b8a 0x15fc2e6813d0bae 0x138c15a85c50a0a 0x84603380c8827b) (w 0x2e2c39984890e25 0x14841ee872e842f 0x1b8c3d7838e856b 0xe3e09e87450e3a)) (q (w 0x3ba1eec13d00e9 0x1b7225ac5370d0e 0x223c02a44e384ce 0x122e0cd848a8a0b) (w 0x101420785790ebd 0x1d8c39586f7151e 0x1d5414e828f0536 0x26f42108a1e8a43)))))))) (q (q (q (q (q (q (q (w 0x15fe2388449088e 0x1bdc01189870db9 0x1d5422a8429101a 0x8e2248753088e) (w 0x115c011818d0979 0x3ac2bc875f06ea 0x111c3aa84290dee 0xff408684490ea6)) (q (w 0x147c2c2402388f2 0xddc411876307fa 0x76403482fc8b4b 0x11fc0c8870d05ba) (w 0xbd423384df105a 0x1d7c19c80df001e 0xc741fa8ad701d6 0x127c1fe87530dee))) (q (q (w 0x3bc32d82ff0c8a 0x139c18b84e51026 0xe1433e8ae3186a 0x1d843ae810d0eaa) (w 0x7ec39f400f8ec6 0x108c51b82db10ca 0x182c2d2800f084e 0x1d8c1bb80d31046)) (q (w 0x111c3ae85950046 0xff408684490ec2 0x1d7c27289bc801f 0x1d842088c710b0a) (w 0x208c3b183fd021a 0x18c2011c10d06ee 0x191419c80df05ee 0x15fc3ad82ff01fe)))) (q (q (q (w 0xb6c07585790ebe 0x8c214880d0dee 0x1d54227800f0eb2 0x4342248753088e) (w 0x1d8a007c3fd00f6 0x28dc40686f7081e 0xce4188863105b6 0x15e407f80df0ebe)) (q (w 0x1cac17f80f90c8a 0x1d5422783fd001e 0x4342248753088e 0x303c38b400f80f6) (w 0x2dc06186dd0047 0xb8c172853a83f7 0x88c18d42e58ec2 0xde45c885430e2e))) (q (q (w 0x1bdc395813108ca 0x16fc32289871282 0xcfc3af833705fe 0x111c3aa84490ea6) (w 0x10344c28b8285ef 0x1d8436e83b30e2e 0x2e4414c856685fb 0x4c423282ed05fa)) (q (w 0x250437b82c50e56 0x19142dd8987024a 0xbfc07785bf0c7a 0xecc22387550b2a) (w 0x1d4c36e80b70ec2 0x1b7417b82c30892 0xc3c18883150862 0xce43af82e50c62))))) (q (q (q (q (w 0x1d542278337067e 0x1ec2248753088e 0xecc05b816485cb 0xf9c1b580fe85ef) (w 0x18542d682cb01ee 0xb7431883350c5e 0x59405480bd0182 0x10c4232830f074a)) (q (w 0x18f417b86dd026e 0x1ec00782e505fe 0x111c3aa875d089e 0x43422487610ea6) (w 0x16b403280c8801f 0x1d5407f836b104e 0x2f436183310656 0x2a62df81650182))) (q (q (w 0x15543b1829703f5 0x3dc39585ad104e 0x1d843aa80a901f2 0x2f436183310656) (w 0x111c19081650182 0xbfc22487530ec2 0x2a431e82fe8153 0x4de0ff80548153)) (q (w 0x119409c82cb8e7e 0x2a636180a9074a 0x1caa16ac42905a9 0xfd2172c75507e2) (w 0x1d8c17f86450522 0x1d5409b873f05aa 0x111c1fe82e50d86 0xb2c36140a98152)))) (q (q (q (w 0x1c5c4b886f6826f 0x16fc09b825f0522 0x1d74086800f05fe 0x111c3aa84490ea6) (w 0x1c5c0618388826f 0x237c02b811484bf 0x2924156800d00ca 0x10a440686f705b6)) (q (w 0x3e41fe84490ea6 0x16fc2e587550e56 0x1d8a02bc44705fe 0x1cac07c8057060a) (w 0x1d7c36183fd026e 0x3c36e80a9067e 0x11243a9875d021a 0x211202bc4470eaa))) (q (q (w 0x64438685e91196 0x1d6c18384c30916 0x24bc3ac89bb04c6 0xab406183830e2e) (w 0xf6c1eb894508ce 0xcdc3b0812d08ca 0x1b74054833f0ebe 0x15c3a9875d001e)) (q (w 0x196c3aa872b01f2 0x111c1bb866901de 0x103a02bc449021a 0x1d8c02b86f7080a) (w 0x1b74054833f0ebe 0x1d4c3ae810d001e 0x1cac22387550892 0x15c425283a880af)))))) (q (q (q (q (q (w 0x3403283810b5a 0xce43618a49055a 0x1d5422487530682 0x3bc3dc82ff0b7e) (w 0x30c0114065888e 0x19437b82a1055a 0x1b74054876100ae 0x1d4c3ae810d001e)) (q (w 0xb2a011c4470892 0x2fb202bc6c30522 0x7ec52480631506 0x165417f83890b7e) (w 0x8c02b86f701d6 0x1d4c22387550eba 0x3e007810d0892 0x152423887bf0eb1))) (q (q (w 0x25b2011cb9111ba 0x31c202bc75501d6 0x1d843ae80230532 0x225417e4023821a) (w 0xf943af82c50046 0xbdc4508125066e 0x18f43dc85bb1046 0xbfc07783770712)) (q (w 0x2dc15680570dee 0x165400780d50766 0x1d4c22387550eba 0x3e08684490ec2) (w 0x1d8a011c22f0e2d 0x4f42cd826b0c4a 0x1d4a02bc00f0eba 0x15c22384490a42)))) (q (q (q (w 0x236c271871680cb 0x1cfc054c99b0c12 0x3c224875300ca 0x111c3aa872b01f2) (w 0x266439f406580ae 0x1d4c02b80650152 0x1cac07c800f0892 0x79a032c4470eaa)) (q (w 0x17ba054c595104a 0x19fc0a541158b2a 0x261c14886f6826f 0x11243a984470eaa) (w 0x9b436e406580ca 0x3e007806503f7 0x1d2032c1a30e19 0x15c19185d9001e))) (q (q (w 0x15e05b86dc801f 0xdda03ac63d024d 0x166c61a82cb8ca6 0x4f216ac75d0ec6) (w 0x4f417f42e58526 0xbf6250832285ef 0xbda182c0eb07d1 0x19b41c2431b8b7e)) (q (w 0x139c2cd82ca8657 0x7940e481e28597 0x90e05282428393 0x34a198c3db122d) (w 0x2ea44064335827a 0xd8c01f86168673 0xffc1c989410126 0x16fc064800d0c8a))))) (q (q (q (q (w 0xb8c074838905fe 0x65c43343418602 0x324140803d001a 0x190417f85bf0712) (w 0xeac310419786ee 0x1a444294363874e 0x61c0de436b8c16 0xde64438726837b)) (q (w 0x28fa1c0c5a705fd 0x7ac02a438388e2 0xcae19584ce8753 0xeae3bc80f90e6d) (w 0x28721c3c22f070d 0xb7c16443d78416 0x116022806087b7 0x2a030c0870112))) (q (q (w 0x2bec5e643e7816a 0xfc603384d687d3 0x144c0f281810fad 0xfa40a54405835e) (w 0xfe42ff83fa881b 0x18c0578166881f 0x11a425a4423827a 0xac42fa8814884f)) (q (w 0x113e5f983008863 0x18ec18089b102c9 0x4c45ee44a181de 0x1d72252ca3712fe) (w 0x1cfc02a84b583ee 0x15439f44c3827a 0xe8c39f44cf827a 0x1d540fb843089af)))) (q (q (q (w 0x1d743b187570e7e 0x16540d88a9c8863 0x14862a7886889bf 0x6226ec1af09b9) (w 0x19fa29dc5951396 0x30c417f45558b2a 0x15e60e68c128ae3 0x9843ab808b09c1)) (q (w 0x8a6541822889c3 0x21b40c785a30e61 0x15fe4438bf0831f 0x101c5a045a38116) (w 0x6da2d2c515103e 0x8a20afc14b02be 0x20440874229983a 0xfc607483f0821f))) (q (q (w 0x4d42d3c5990ec1 0x4d662d876304c2 0x9864b78b2d186e 0x4d4130800f09c1) (w 0x1b7405b8752826b 0xebe09e83ae84c3 0x2da22d4c13507b9 0x8e412d88c5037e)) (q (w 0x1d1c213874c8b8b 0xba2213c13d0e92 0x138409e45cb875a 0x17362ae853e89c3) (w 0x4f22ebc88707b9 0x112c06540218042 0x168e2d1813c8197 0x148a2edc2c112a5))))))) (q (q (q (q (q (q (w 0x14345b145238b3a 0x17864cc813c8bbf 0x28f2275c4e109d5 0xaf406345e58a2a) (w 0x179e0e684dc818f 0x8520b6c59b02d9 0x63415c42158a1e 0x17a62248abe8573)) (q (w 0x31c219cc50d0671 0x143c59745ef813e 0x10c604f84308be3 0x17ce155813d0561) (w 0x132a2faca470279 0x142c06844cb8b42 0x256286809481a3 0x173a2fbc20f0e19))) (q (q (w 0x111c47045cf888e 0x17fe099845e8bfb 0x168438380e90e75 0x168436746059522) (w 0x1664369460d8da6 0x166439e460f8daa 0x168438146218e76 0x168439d462b8e0e)) (q (w 0x51402f462f8e6e 0x11ee2af847a80bf 0xc6e395831b0811 0x1d522afc1350896) (w 0x17443ab87630c52 0x1012314c72b0812 0x2b1a318cac710ee 0x14244a7463389be)))) (q (q (q (w 0x14a462085248a13 0xe7a279c93909e6 0x2d438d4525803e 0x2164275463f8dc2) (w 0x19063b184490e1a 0x190e22584490c51 0x15243aa843b0ec5 0x26fc225834d0a7e)) (q (w 0xfd43b146478b22 0x125c247864b0202 0x29840b18949109e 0x20f419b83950936) (w 0x11242258595128a 0xc62080c2390c8e 0x6260b185e50312 0x125218cc5951229))) (q (q (w 0x13f40a584af0a4e 0x298a1fac595052e 0xc640a582c30c62 0x191c2258595156a) (w 0x286c1cf43198472 0x26ac161853d059a 0xc82247c53b0b2a 0x152436e8761077e)) (q (w 0xaf43e983950a7e 0x11242ca883f091e 0xefe11e8239019e 0xefc4db83f50585) (w 0x40608086470632 0xc6629f8573073d 0x24d40a5828f04e1 0x180a080c1010472))))) (q (q (q (q (w 0xdf421f8035806a 0x9b43f383991292 0x26e4224804d0926 0x24d40a583d30b2a) (w 0xe66080853f0aea 0x252421f89650069 0xe641cb87e7051e 0x24d44dc83d30296)) (q (w 0x40402686470b2a 0xa3c55740358892 0x52c224804d0a8a 0x62401a81010fce) (w 0x11242ca8101009a 0x1bda01ac4490eae 0x17e42df8305052a 0x112c05a8755187a))) (q (q (w 0x1c5c2ca849b029a 0x5a40a586dd0472 0x1342ca82d10936 0xd6224803502de) (w 0x1d8c20083c30245 0x15042a481018eaa 0x112c19b8aad01c6 0x151c1ca84930956)) (q (w 0xe0a091c2970b2a 0x5a62ca88750352 0x159c0b481230ead 0x6140a58aad052e) (w 0x15041ca84930936 0x112c2ca80350a8e 0x40201ac6470892 0xcdc64488310956)))) (q (q (q (w 0xe5424985410a92 0x165422580350a8e 0x4040df81148203 0x52c32389b90586) (w 0xe5424d8493030a 0x11243ab85950a8e 0x140c21687d28203 0x1ee42b68760822b)) (q (w 0x1274256883f01de 0x48c08a82c28247 0x126c24981850296 0x2a9c22483950b2a) (w 0x151c2a085490202 0x94c24d41018c8e 0x4041ca8357047e 0xe2a08ac595006a))) (q (q (w 0x1d8437b86dd0806 0x1c3427587550eae 0x4d4224844b009a 0x6fc0e283d10247) (w 0x5a62ca855d0542 0x5be2ca85750929 0x5ba0c4c3190925 0x52a0b7c53f04a6)) (q (w 0x5bc2b381691266 0x45429f81010c8e 0x52c14e827282d3 0x5a42ca8495031a) (w 0x5be08a853f0aba 0x5bc4998625155d 0x40408a853f0aba 0x6262ca818882df)))))) (q (q (q (q (q (w 0x19fc14d80630c85 0x5cc13882738b2a 0x2dbc430873e85a3 0x10d2182c37b0e56) (w 0x9b41828c3b0256 0x1124225859505a2 0x1fba095c1730a76 0x5cc246812b0a02)) (q (w 0x16c193412b8b2a 0x165456f85af00e6 0x16e225830d0a76 0x1d6c3b18a6d0ded) (w 0x1d5c395875d16de 0x4620b9c4490896 0x47414d8145038a 0x1e401b817300ba))) (q (q (w 0x112402d804d0e1a 0x6fc1c140378a76 0x4ac24a84ab006e 0x26e40a582c30312) (w 0x2740b78945126a 0x1400380a30132 0x88c08a816914aa 0x112c2ca80350202)) (q (w 0xdec0b840358c8e 0xf9c39840378892 0x16e3b9871d0dc6 0x16540a581a70391) (w 0xdf428b80ac80bb 0xc9418f84da8133 0x6f459a40ad8b2a 0x2b5402e41018b2a)))) (q (q (q (w 0x45603185950202 0x40402e826f006d 0xda02ec035022a 0x2b40c581011536) (w 0x165422581490a12 0x1743868449009a 0x52c6138a94806f 0x28fa01bc595006e)) (q (w 0x2f4426f863312ba 0x112c01b8aa70ace 0x6a45b340378c8e 0x137c4818a3f0ace) (w 0x17409a82a480bb 0x6fc2258647006e 0x315a01bc595153a 0x8f42a3405d8812))) (q (q (w 0x12e44fc40ad86ae 0x13d40a586470586 0xdc2ca84f3129e 0xe443b140378896) (w 0x1c34275872b0eaa 0x16541328b4902be 0x1d72080c149026a 0x1d5c3ad876302ba)) (q (w 0x1c3427581158e56 0x4760fe88dc8233 0x4ae1cb82550a8d 0x112422581870201) (w 0x112c2184101806e 0x220aec449026a 0x1c3458b81e7003e 0x15242bb839f02ba))))) (q (q (q (q (w 0x191c2ca853f128a 0x17c2af401f8476 0x24088806300e2 0x112c2ca8b1703ce) (w 0x46409a853b0892 0x12fc13382bd0156 0x112401b80350c8e 0x9141c681350476)) (q (w 0x17e12d811d003e 0x70400b82f30fa9 0x2cac1868009036a 0x13458b81e703c6) (w 0xe5402f8277097a 0x112c2ca801f071a 0xd4323853b0892 0x40411d8135006e))) (q (q (w 0x2cac0264017823a 0x27bc2ca82770a52 0x191c2ca80170296 0x40409a8449006e) (w 0x1240884017823a 0x4041098016803f 0x6940f440178256 0xe5c2a3405f8b5e)) (q (w 0x484159411184b2 0x1cac0f5873f16de 0x240d2836103ca 0x1524320813502d6) (w 0x151c2a0814b066e 0x40411d84e10b2a 0x4d4225884f002e 0xdc2af80630892)))) (q (q (q (w 0x159a08cc01704a6 0x94c2a0411d84ce 0x476323811d002e 0x7e61d801f0cfd) (w 0x7c0a28add0cfd 0x45200fc13502d6 0x13ac0e281cd0a52 0x4d42ca801f0e1a)) (q (w 0x46408e80ab0296 0xdc323853b0892 0x5c080823b0896 0x30942038176803f) (w 0x17140a589490216 0x5c088801f0472 0x112c2ca823b0202 0x11244414017806a))) (q (q (w 0x5e400e8554803f 0x52400b803502ea 0x1c342ca805e8157 0x4060318a8300bf) (w 0x17a088cc630ba1 0x44402e8063022a 0x17e09e884f0e7e 0x4065f781010c51)) (q (w 0x1124225859500be 0x159c2a480ab006e 0x17e323801717a2 0x78a080c5950201) (w 0x1341008115837e 0xf9c36e41198b2a 0x1c3407e8755023b 0x1cac5b780630152))))))))) (q (q (q (q (q (q (q (q (w 0x4041bd81190c86 0x1124225884f00be 0x2f442b380ab006e 0x17e14d8647002e) (w 0x2a6002800700e5 0x3f62ca82030229 0x2ac07e82051105 0x17c444141018892)) (q (w 0xdc22480fd0202 0x7142bc40ab8156 0x5c225859500b6 0x2ac026805f027a) (w 0x2fbc21840fd8892 0x17c055870d01fa 0x16545e885490ace 0x5c32384490896))) (q (q (w 0xa3c14a814080bf 0x5c2055c05f0892 0x14a4410808500c6 0x4f452981cb071e) (w 0x7340558295051e 0x5c22584490b2a 0x2d41c4408580be 0x7a055c71d0dc6)) (q (w 0x68c0e48203040a 0x52402f8085009a 0x5c01a84490b2a 0xed407b8c0a80bf) (w 0x18c3b080c90096 0x187c0f38af70b7e 0x82c17f832f0652 0x52c3b18bf10d86)))) (q (q (q (w 0x2162ca87550e2e 0x5c225801f0eae 0x7e224804d00be 0x3de1048c0303cd) (w 0x52c224804d0b2a 0x7e056805f003e 0x167419185fb0889 0x2fd441e40fd82ae)) (q (w 0x1d62080c13d06f6 0x1c5c07ec76301fa 0x52c05680f70e1a 0xd400b805f003e) (w 0x21441040f78b2a 0x3dc38b80fd0e1a 0x5c22580350892 0x40200fc01f00be))) (q (q (w 0x7c3ab40858b2a 0x2ff43b1401f8892 0x208c07ec5ef01ef 0x604295837b06ee) (w 0x16440a58595030a 0xdc224844b003e 0xb2c61c401f80be 0x1d8c1bb882304ae)) (q (w 0x11241bd844b0eba 0x85a080c4490eae 0x8742f5870d1506 0x2bdc19181eb0416) (w 0x4040a58595010a 0x7c5e885490ace 0x112401b801700be 0x65a00bc0350c8e))))) (q (q (q (q (w 0x1cac2178225045a 0x5ec38b8c890116 0x52c22584490eb6 0x2cf400b8bd10aba) (w 0x2cf200fc0170b2a 0x305201bc0170b2a 0x191c2ca803706de 0x154275405f802e)) (q (w 0x138409a820b0e1a 0x17c0a581eb0892 0x1e0a00fc01f006e 0xc8c30983a3164e) (w 0xde09a84e109d6 0xdc386818702bd 0x112400f81490b2a 0x17e477893c806f))) (q (q (w 0x18c39f899b00b9 0x7140df812303ca 0x138422585950542 0x17c0a581350892) (w 0xde00b80370a76 0x1763ac8b530ec1 0x3bc3dc85490eba 0x2f442ae883f006a)) (q (w 0x7c2248017006e 0xde2018340803f 0x1d7407787b900b9 0x152401a8449107e) (w 0x13cc068405d97a2 0x13ac572875c8117 0x18c33c8c070e1a 0x1cac09a857101a6)))) (q (q (q (w 0x1d843ac883f0eaa 0x253c27284f90296 0x11242ca844b0116 0x14f42928c0681a3) (w 0x98c52280cd07c2 0x6fc181814b0012 0x13dc2c784db0366 0x8ec06882bd1272)) (q (w 0x191c29d844900ba 0x5c00f808b006a 0x17a01ac5950896 0x7c01a83f304ca) (w 0x234200fc0170a76 0x15742e6805f071a 0xe3a01ac0170a76 0x1124225805d8886))) (q (q (w 0x336558804c80bf 0xa4c14c828500be 0x11242ca85411206 0x268a02fc01f002e) (w 0xa340858049170a 0x38403881428093 0x240b0802f004e 0x165404c8049035a)) (q (w 0x7c05686470896 0x17c29e8395072e 0x5c14c8449009a 0x7c00b8293003e) (w 0x1124149805c804f 0xa6400f844b002e 0x9e00f8017004e 0xe5c01381831185)))))) (q (q (q (q (q (w 0x33413a4027803e 0xbe2ca8293050a 0x151c01a80170892 0x9e00f802711ba) (w 0xe342a388dd005d 0x5c00f8035004e 0x5c00f84d10892 0x7e3348306802f)) (q (w 0x74004843f1105 0x9c4026867f03c6 0xa1411c823d0b2a 0xa3c14a84d114a6) (w 0x165429484490296 0xa5426881cd14a6 0xe7a00ec14b051e 0x150c16b85670aee))) (q (q (w 0x2d041ab82bd0582 0x309402880090612 0x1654238829510a2 0x7455682970896) (w 0x9c2013c0170296 0x322017c449009a 0x18c2a185490222 0x101c004867f06ae)) (q (w 0x4f40718595005e 0x30942248297109e 0x52c00e8aad0896 0x52c147814b052a) (w 0xd608d8716805f 0xe2c0b689130ec1 0x1d5c3ad87630dba 0x1694026870d09d6)))) (q (q (q (w 0x4d403e80fb109e 0x112c5568449005e 0x11cc0a5801d052e 0x174200ec017004e) (w 0x74139401f803e 0x2fc408e40278296 0x1d5439581350e2e 0x12608e872a805f)) (q (w 0x112c013804d005d 0x52c14e801d0892 0x9e0e6893c803b 0xbe3aa80490e2d) (w 0x7439f801d075d 0x14ac2698214803b 0x1752024c595168e 0x112461640518b2a))) (q (q (w 0x86c027847280bb 0x17e02e8017003a 0x34c325853500b5 0x2fd42258291026a) (w 0x74042805d0b2a 0x1ebc055405b8892 0x3184303805080fb 0x192c34f807d05d2)) (q (w 0x112c02d884f01a6 0x1742ca8bf5026a 0xfa4224801d010a 0x13202dc05f003a) (w 0x17c238805b0092 0x7400b84490436 0x17200bc05d026a 0x2e82024c01d04d2))))) (q (q (q (q (w 0x5242ca8473163a 0x17e149805c80b7 0xba02dc20700b5 0x112c02f826b107e) (w 0x17409a801d0892 0x10ea00bc049002e 0x187c1d288d10a92 0x214024840101da)) (q (w 0x1d8c224801d002e 0x1d5c00b844b0eaa 0x29ec1fd40178892 0x185432f401d87f2) (w 0x17654387168093 0x1f629484e50739 0x1d22042c97f0bd1 0x111c3aa40998566))) (q (q (w 0x22427f80448157 0x1fc0078529010e 0x115c21284290b2a 0x7ac159873e808b) (w 0x4f422b80450112 0x52a022c3350c16 0x2040438187038e 0x2922022c457008a)) (q (w 0x2d64386407f8f62 0x3c39f807f1506 0x1140f580ab027a 0x3a03fc4290dee) (w 0x60c0a581c30a52 0x2062ca81e703ca 0x10a42238a830635 0x224040870c8113)))) (q (q (q (w 0x52a040c07f008a 0x14ac27f8089831a 0x1654159870f0a52 0x1cfc1db870d027a) (w 0x60c55140cd827a 0x20406681e703ca 0x1fe022859500fe 0x1fc05484230141)) (q (w 0x108422b8455008a 0x141400740458852 0x114178813d0b2a 0x1894022c73f101a) (w 0x322a022c04504d2 0xcc030407f96de 0x14400740338432 0xa740a5858d00c3))) (q (q (w 0x2ac214825c8103 0x11241308081027a 0x15744684045808a 0xd0c2a682b08103) (w 0x28619185c10c26 0xa04386819b0eb5 0x3c39f80a109e2 0x165419185c10e56)) (q (w 0xa8c223807f027a 0xdaa050c595001e 0x1840a540a98766 0x186050829d0b12) (w 0x1b72040c8a90101 0x9a4386819b11d6 0x1cac278805b0eb6 0x2f440a586f7001e))))))) (q (q (q (q (q (q (w 0x114030858f1566 0x28409a84490ea6 0x1d7c2d5871680b7 0x11243a986f70e56) (w 0x16e02d80a1026a 0x16fc38b813505ed 0x11c2238c8880c3 0x11243a9805700c2)) (q (w 0x186150805a80af 0x1ee436e88b90ec1 0xaea050c13d01de 0x12bc34589ab061e) (w 0xb7c1b484990ab6 0xcdc0938165058a 0x15245e8854308e6 0x88c112814d0142))) (q (q (w 0x16542be82d9049e 0xc8c2fd852f0492 0x301409e82ff0c7a 0x12cc162842a8143) (w 0x2f441d28473024a 0x18f4050855d11a2 0x3014124859505fe 0x13dc04040a1827a)) (q (w 0x3a040c045127a 0x2060a580810b62 0x3c27889550b79 0x1840a580a10102) (w 0x15c02d8045053e 0x1d7a030c4490ea6 0x301409e82d9045e 0x184224875300ae)))) (q (q (q (w 0x15e395805b053e 0x119402884fd11f1 0x16c02b812d008a 0x16c150814b001e) (w 0x146614871a808b 0xeba02bc6090e2d 0xa4c39f80450526 0xf0423f4045808a)) (q (w 0x110431c839280b7 0x5c5614061867e 0xc5c2644081800a 0x5c2cb40a18622) (w 0x3362ef8b208157 0x1c82068c59d07d5 0x66c3ec40e18e3e 0x236173808c81f7))) (q (q (w 0x682080c6650951 0x1f9c517410b8bc6 0x45619888b68223 0x59208cc0271811) (w 0x1c4386411d8c7a 0x4861b8892080e3 0x66c3f287d90ca9 0x2e241f7846c8247)) (q (w 0x7cc2d981470bba 0x66c57e812303de 0x49e02284608247 0xe6a095c0451441) (w 0x5c1e282c308f6 0x50e14780888283 0x291c25b883d00f9 0x15f45558291109e))))) (q (q (q (q (w 0x21203ec50f07c6 0x144c54e40858262 0x83c03e4145835e 0x5240c281b680fb) (w 0x5760228b188293 0x35a0afc0450b2d 0x34c1dc40b18162 0x58615583ae81af)) (q (w 0x117a0b4c1391635 0x4d439f416b8832 0xbd416983f882db 0xcf429c416f91ea) (w 0x19cc2d6861b0456 0x147427786750ce2 0xfc00881bb02fe 0x297c0ee848705c2))) (q (q (w 0xe143e583230bd6 0xcac18983770d0a 0x152c165417188d2 0x5d6287870c82e7) (w 0x48a0a4c1490a55 0x19b41178225045a 0xc8c1c284390bd6 0x5de52d875e8247)) (q (w 0x1d4c0bcc3b30ec1 0x60609a871682f7 0x319a0c2c887031d 0x4f40c287310b3a) (w 0x6163ad819b039e 0x1d6c0c4c19b0e55 0x52a0c5c13d0526 0x4f4084828f0572)))) (q (q (q (w 0x65e546813c831f 0x14aa0c7c18b031e 0x52c10d818d0ff6 0x63609e8109051e) (w 0x63c0c6826b0be9 0x1d8a0c5c18b027a 0x166c367418d8b4e 0x89c434418f8daa)) (q (w 0x53c0aa81a18462 0x6220a7c24f049a 0x20f20aac75b0316 0x62609e81970526) (w 0x15ba0aac155030a 0x19c3d0879303f2 0xb9404f418b854e 0x1c8c2d08724832f))) (q (q (w 0x22a20d1c13d026a 0x1d7c09483a50052 0x174c2e385bb029e 0x319c05a80670096) (w 0x166c36d86f30d7e 0x18bc09c81330276 0x65c5ba8185188e 0x6740cd813d026a)) (q (w 0x1cca014c1550eb6 0x16ec127815712ee 0x19c022804b0ba6 0x4ec01086bf0c42) (w 0x1d6c0cd813d030a 0x1e4a094c02902aa 0x17d42ef8b790b32 0xa4c148813f0042)))))) (q (q (q (q (q (w 0xa409a824f02ae 0x16ec03d813d0252 0x554033804b0ba6 0x842bf407b81aa) (w 0x35609e802902aa 0x4e437785990dd9 0x1b72099c13d107a 0xa4c099413f8272)) (q (w 0x4a40aa807b01aa 0x624094407b827a 0x4ec010860e81ab 0x4a403d82e501aa) (w 0x1ee0148155027a 0x1c942cc82930e4d 0x35609e81350042 0x1c74421859d06f1))) (q (q (w 0x4f409a871301aa 0x2d409f85a281ab 0x55401480d500f6 0xa609e875b0336) (w 0x1ee39385990e49 0x4f423084250065 0x9f440482108067 0x35631786050c1a)) (q (w 0x352094c2b70279 0x52c094826b0066 0xa7c14e82410bb6 0x4f409a809f0526) (w 0xce00782230052 0x1dc2978a8d0481 0x634019813d026a 0x4f409a807a81ab)))) (q (q (q (w 0x4a64b5813c80f7 0xf7a099c4171765 0x14b409c80810972 0x16242b0845b08c2) (w 0x13c239853f0b16 0x4a40a58887008a 0x90411f80a5013a 0xa7401981350526)) (q (w 0xce2d1813d01aa 0x9f430085bb14e1 0x1d7a027c157045e 0x1ec0278081954e) (w 0x11e423980330052 0x1dc027871680f7 0x2fc4014813500f6 0x4f4546872b027a))) (q (q (w 0x16643c8404f831a 0x2543ac407b8f26 0x4d403b852f08ee 0x73c5f8804f027a) (w 0x14ac50a808880ef 0x1dc027807b0a1a 0x4f2027c13d12de 0x151c3af40778302)) (q (w 0x7ac19c8b6c80f7 0x2a0c05a83730a0e 0x1b7409a871715ce 0x114212813d02d2) (w 0x2b442c385408113 0x1b0a04ac84d0a5a 0x2540f5821f07e2 0x2e439580610ebe))))) (q (q (q (q (w 0x31417687530526 0x1bdc36e8089074a 0x20340b487170eaa 0xcc014813d026a) (w 0x105c21283fd008a 0x2db2019c04f0852 0x2a0c05a850712ee 0x49c09c813b0dba)) (q (w 0x4f401481350e2e 0xa60278033008a 0x168a019c6250279 0x13e04f80298052) (w 0xcdc233853300f5 0x4f4443804e80c3 0x26c0fc82ce809f 0x43a044c1dd03b2))) (q (q (w 0x43204ac83f01e2 0x4f2014c029009e 0x4ac04f404f910e 0xa45e2814a8137) (w 0x26c405813d04d6 0x24c4014409b8052 0x63c05a818a814b 0x11642c58a74818b)) (q (w 0x8a206ac13d026a 0x4d436c875902ae 0x4ec01080a5027a 0x354493809b027a) (w 0x8436e80a5018a 0x1dc04d813d0276 0x8604d8021001e 0x8403bc0450319)))) (q (q (q (w 0x2962d086e88137 0x24c2062c3370239 0x52a06ac0290136 0x4f401981091366) (w 0x202a078c0210052 0x8401481090136 0x29605286ec8137 0x15aa084c29f0279)) (q (w 0x35413f81a302ae 0x4f4149862f012a 0x26c01081090c56 0x25601081a3016a) (w 0x19c05a88170095 0x55c04a813b0c1a 0x8409e81a304fe 0x26c62280a501aa))) (q (q (w 0xa409e802101e2 0xa402289308043 0x2560b4813c80cf 0x252033c0670319) (w 0x4e440084c113da 0x43413480670052 0x9b403b813d0042 0x2fc4010c13d0042)) (q (w 0x1782033c13d110e 0xfa43124077853a 0x19c41f8029107a 0x20fa010c13d0042) (w 0x84386815d179a 0xa609e829d1332 0xa4033c2070065 0xa609e80210e1a)))))))) (q (q (q (q (q (q (q (w 0x4f401080670e19 0x13c594810c80cf 0x13e010870d008a 0x20fc28781490065) (w 0xa4010870d00ce 0x1dc09e804f0526 0x50c2954029827a 0x13e014818c8067)) (q (w 0x2e72033c5410ebd 0x1c34107850f026a 0x13c1b6813d0042 0x4f4010870d041e) (w 0x2662010c029013e 0x4f4010804f037e 0xbf2014c3750043 0x228c3af404f8042))) (q (q (w 0x256010816680ef 0x1d443a481730e95 0x8406982348137 0x116022873f0ec6) (w 0x83c019409f851e 0x2961a9875e8067 0x1d7a06ac53f0ebd 0x11c43af40f18a86)) (q (w 0x4363f3875e8213 0x1d7a087c55d0ebd 0xd3c3af4127869a 0x4ae1ac875e8253) (w 0x160209ec0210b09 0x842c1413f8042 0x52611c875e8287 0x11d20a7c021055d)))) (q (q (q (w 0x8418041558a5e 0x59e4a2875e82bb 0x188a0b4c02105b1 0x14bc32e41738042) (w 0x34e01080d2830b 0xc8a0c4c0210641 0x84077418b8042 0x636010837681df)) (q (w 0xe120c7c02105fd 0x233c3af41978042 0x6964ba875e8347 0x27720d3c0210711) (w 0x107c3af41b38a5e 0x6de52e875e836b 0xe820dec52f1199 0x20c43af41c18042))) (q (q (w 0x71655d875e8387 0x1d7a0e3cb570ebd 0x2e443af41c996aa 0x7665be875e8397) (w 0x1520f4c0210871 0xd6c3af40558042 0x7f6010845283f3 0x1222100c021090d)) (q (w 0x841ff42038042 0x81e010843c840b 0x44a107c0210975 0x8426341138042) (w 0x84e29784fa8423 0xec206ec02101b9 0x8430842158042 0x2e010800a842f))))) (q (q (q (q (w 0x1d7a00dc52f0035 0x643af40a38146 0x86e01083ee8033 0x3fa018c0310ebd) (w 0x8415640ff8042 0x962978024843b 0xd7210fc0210f6d 0x14bc2e742258a5e)) (q (w 0x8ae2e6875e8453 0xe1a116c8370ebd 0x841f342358042 0x8ee01085648473) (w 0xda11ec0210655 0x842e540378042 0x90601084a0847f 0x2eea122c0210701))) (q (q (w 0x14bc21342498042 0x94e29789d6849b 0x1d7a12ac021089d 0x14bc00e42579426) (w 0x9e013875e803b 0x3b212cc02104bd 0x30243af40ed8042 0x97e01083bc84bb)) (q (w 0x1d7a130c0210ae1 0x840174017802e 0x2b6056875e805f 0x262131c02118dd) (w 0x2ac3af40998042 0x9ae01083a88157 0x122a0fac02103e9 0x5043af426f8042)))) (q (q (q (w 0x46608c875e8283 0x1d7a088c1110ebd 0x14bc12142718866 0x486090875e8487) (w 0x5c206bc02101ad 0x8409141718042 0x45608a8bde8043 0xca091c1910469)) (q (w 0x29418540338a1e 0x65c234889084e7 0x9de09c811a84eb 0x1c5213ec49f14bd) (w 0x9fe3a387491886 0x31f212fc22f04bd 0x18ec0774281857a 0x88c078429b8882))) (q (q (w 0xa763e5819681e3 0x762150c26f0e19 0x6dc0bb80a3013a 0x3c62a480f08147) (w 0x63a0dbcb110ead 0x26c3a7407580ea 0xa8e069864a8137 0x1c32152c4e704e9)) (q (w 0x4c40b542a789ba 0x1cc4005877282d7 0x36404680da8557 0x334575408d862a) (w 0x3661eb814a819b 0xdb206dc20b03cd 0x10dc47642ad96b2 0x14540b180da855f)))))) (q (q (q (q (q (w 0x216224808481b7 0x58e37180b5034d 0x1d4a00bc0170899 0x152158c6dd11b6) (w 0x101409b41ff83fe 0x57415541378a26 0xace1b281648557 0x61c2ca8af7001d)) (q (w 0x2aa15bc017030f 0x56c12740ab8a22 0x13540c242b9817e 0xb0622387568577) (w 0x19341af8233047d 0x4d439f82170b7e 0x30c06080bd0e2e 0x1bdc395844b0ea6))) (q (q (w 0x1b0c547832f034e 0x1c5a05ec2c10ec2 0x3062ec860904ce 0x91c13380230ab1) (w 0x1d8c34681430072 0xe9c22885d70c3a 0x1b0c19783290ad2 0x148c2eb87628047)) (q (w 0x194435486f70046 0x1d4c3958a8f0182 0x8e05e82c10896 0xe65078063026d) (w 0x1e5205ec4470229 0x4e440140c188d2 0xb3c513818a822b 0x5a20a1c7230e1a)))) (q (q (q (w 0x9c2078c18901e2 0x112c13942178896 0x8fe13c821c8467 0x28a123c0a507ed) (w 0xa7452f4267815a 0x63c298811c84e3 0x47605c818902d2 0x4416e831506c9)) (q (w 0x1fcc304815d0076 0x18f405c81650b7e 0x12d42f94189831e 0x5c60b8827484e7) (w 0xa3c14ec14f0e7d 0x100c14c86f68583 0x1d5c1bf8c4b01ee 0x16a161c4490896))) (q (q (w 0x139424e80d10aa2 0x3bc32d85290a56 0xb8c33680a104d6 0x1d64234815d032e) (w 0x112c00b8595055a 0x1cfc161875b0eae 0x112402f876300fa 0x1d8203ec37f1896)) (q (w 0x17c3b1807d0822 0x112422580170586 0x10ec2c9802480bf 0x55203ec6a10ec6) (w 0x1a840d7866301b2 0x112c00b805f00fa 0x11243ab837f1896 0xfc1a2862c80bf))))) (q (q (q (q (w 0x1d8c07b890101fe 0x52a03ec18f0c8a 0x1f4045815501b6 0x2c1028063001a) (w 0x165426286a104c2 0x1d5c1bf8c4b002e 0x17c644872b0892 0x48c38b407d8896)) (q (w 0x16541058c0703ca 0xcec1a286168117 0x240407f82e305f2 0x8143b180f70c3e) (w 0x52a050c18f0c8a 0x3404580a114a2 0x1654130800b00c6 0x1d5c1bf8c4b002e))) (q (q (w 0x17c644872b0892 0x2e03e875b0896 0x1cac0c182c10295 0x17e0a6871714e2) (w 0x1b203ec2910e7d 0x3ac19980df007e 0x22e37b8c550806 0x1124225805f002d)) (q (w 0x62c2fd80d30c16 0xa441ee405f8b52 0x312c05f80bb0116 0x73c224875706fe) (w 0x63c32285bf0eba 0x2e2d487170016 0x1bdc0f58291099d 0x69c03180eb03ce)))) (q (q (q (w 0x312c2ca800b012a 0x1f2005c05f06fe 0x18c440407d8792 0x1cac64487e3046a) (w 0x16a438b805f0016 0x5c2ca818f0b7e 0xdfc62584490896 0x1c5c0b081128017)) (q (w 0xdfc625872b0472 0x13436e870d0eae 0x2c200bc4490016 0x1a40ae81a7040a) (w 0x315420180eb00d6 0x17e0c785bf0dee 0x14a429581cd128d 0x87c0f581f70eba))) (q (q (w 0x1c3408985950316 0x28622487570016 0x44c05083d50ec1 0x1124005870d0eae) (w 0x93c0ea807c8143 0x17c04a818b0bf6 0x5c0508717016a 0x2c386804d0dba)) (q (w 0x11241bf8c4b0eae 0x1cec11b873c8017 0x17e1e98118802f 0x165a03ec1e10e19) (w 0x278c07f40a18016 0x492058c00b034e 0x102c5cc836305ba 0x366071824081a3))))))) (q (w 0x8f206dc18902e5 0x1132021c0410086 0x2c3a940f78016 0x1b740058b0e81ff) (w 0x88c0b441138eae 0x2e40b180e3155a 0x106a091c00b0eca 0x46608c822d0962)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1827031),(7,16107970783),(11,9298276008119501520954),(12,121510666362994),(13,8191336271652905345139),(14,67103463626397585247453299),(15,10589566137372479602730),(16,4612194984013112729647),(17,8228234247457905778832),(18,138555109056627),(19,1139547609687761010),(20,287),(21,16040878255),(23,119859251167384),(24,69823546729544850863652978),(25,132504104689839),(26,12215058455),(27,53332421337117),(28,10552596058890377551927),(33,58830448975883),(34,15101321408),(35,19193348118),(36,2957639),(37,19193315342),(38,123160269013145),(39,213006),(40,981886985562406939),(41,175934746271791),(42,532528),(43,157242377297946),(44,8191345281055344517259),(45,886396504000112936418603008072),(46,1540331134025130066),(47,9335174018564957085810),(48,97863179329587),(50,102815948431406),(51,134155586650226),(54,1697181528371671154694),(56,79724190687278),(58,47834259308566),(59,842266599142613106),(61,124258908258418),(62,792727004046802990),(63,119859250954267),(64,1135043460707270770),(65,93700237342093039540494358),(66,123709487816849),(68,747788327763868571996120236046),(69,7018421871718225570233382137380870),(70,693274532771867561980013395974),(74,180238),(76,1441280536504778800),(77,76171477301774764259303488),(79,123710024933549),(80,1949911),(81,8338914727845095194738),(82,120410953375858),(83,17833685210871661313736710),(84,124528251822873570605277209),(85,129208120172658),(86,1017931725836279922),(88,972895723186774042),(89,1080995317913796655),(94,123709756219537),(96,8855491060922825105507),(98,1932160244524965910),(99,999917328266371207),(100,19193348110),(101,990912328974688403),(102,1121528814205984961),(104,123323051736641879130431510),(105,413),(106,134155586912370),(107,8389599297),(108,67103463099413752185053206),(109,436897548205482009),(110,12483526678),(111,1558296054712582170),(112,8634112154473641828406),(114,224852074258438),(115,8670969634171383144587),(118,136349643186268),(119,420),(120,7748177509190992322582),(123,15034212570),(125,91277847448039477437923375),(126,14020660535082457186401),(127,1826902),(128,15053083657681976754216),(132,129208120270962),(133,14905446625006609326090),(134,842271545871089778),(135,139104933027954),(136,71031291772857637833588850),(137,123160268832857),(138,1121520017173127321),(139,114856808354507320143347802),(140,9335174024612539990130),(141,10200997911),(142,4464630028179209642009),(144,623996741539576004203577925746),(145,554664542114155368603531534361),(146,1540279456911376406),(147,118211795902578),(148,120410819158130),(149,120410684416114),(153,1139534415481421978),(154,1581239),(155,129205167054990),(158,208915598770268),(159,208915598835820),(160,75264155635162102235725938),(161,8855473083362115977238),(162,9298240006267967332527),(163,222104838832168),(164,102816619585650),(167,2621505),(168,31131758528153741401669642),(169,13208413748962376736809),(170,15436898419),(174,6510313560),(175,16980492513),(176,65),(178,1540279456911474710),(179,9298276030116244635762),(180,3691397142),(181,8302034752697594519697),(182,1499200),(183,7708211985079540732558256110395490),(184,307043890308155370335036063782),(186,16175194158),(187,1017933926738837618),(188,136345415245849),(189,136353803870233),(190,891425031574052344718489616454),(192,1581110),(194,9335169523761758765171),(195,136904298979497),(197,432),(198,416),(199,428),(203,424),(207,17531121683048928624328710),(208,284758549830683712087677796358),(209,124259646742642),(210,124259109585010),(211,213014),(213,8634076146574324023435),(217,69823657419017042332819571),(218,9335174018015335997554),(219,123159664853081),(222,6899902034917157068915),(224,517972787932479526),(225,1139547610090455154),(226,1099009712664731762),(227,986407080079450226),(228,1099002568590942322),(229,1098993770350174322),(235,999917878961627271),(236,986406526230118514),(244,58827831918639),(250,4362461201),(252,8338910223695174844530),(253,16711688216),(254,3959832618),(255,7583834129),(256,26391433527334),(257,463901001410535438),(258,53332421484570),(259,12987642871347533324375),(263,53332421566489),(264,63225878470682),(265,76171477229708371712434272),(266,136354341511265),(267,986407080079573106),(269,463901001343385614),(270,14631256086),(271,29058670640),(272,819740904289173527),(274,579423041849184339849221587059),(276,626468390340871114055342456947),(277,1139547610090717298),(281,8634062633022300176498),(282,517946396431958042),(285,6107144206),(286,58830449360938),(287,14630215702),(289,116010692010099),(290,48384350666774),(291,8191345281056015335538),(292,3547201),(294,70730646814484620961644594),(297,6899902032168378056819),(298,138548934877272),(299,1121520566325100658),(300,12214525978),(302,1139547609419317362),(303,4243233054552609906714),(305,111230473644551594700505136),(307,8338914727844826472562),(311,58827831894042),(312,517972787999858726),(313,175937967104047),(314,517973337956999210),(315,1013416029835419671),(318,108203325485551235583762470),(319,7261682063566002567025611843829807),(320,1117015867454496920),(321,157234122432534),(323,136904298913952),(333,517963990832963606),(334,2621632),(336,95664692748314),(337,353),(338,4612203994514123972650),(339,1062978719843835950),(340,623979814954576226983569637510),(341,8265123232001402011670),(343,5111746643766643743996201659891868),(344,157244525314074),(345,56826383301802037027020098710056026118),(346,1288149352678916118),(347,1121518917392867442),(348,170431214968839),(349,76473708666594335116320883),(357,68727262290027),(362,138554573144180),(373,1013431976378761369),(375,3173164278885084381190),(387,13356577748428912345130),(389,8634076146023963771018),(398,12766281925974237085811),(420,34457559077345613054541842),(465,7583834159),(469,1080983769819512859),(483,119311441690777),(490,991297),(493,1468222412562161670),(494,192),(502,1558304301049856011),(518,139104396075180),(519,623989487837070846992120512666),(520,68727597850716),(544,12618090910408166268950),(558,15503966254),(577,13208413754460270542886),(584,16711688349),(594,9187491980682728808593),(595,1121520017173127325),(607,9187577558973267247304),(609,16107700271),(613,66528037625944),(615,1572912),(616,16980074664),(619,12885827631),(625,16711606296),(630,1666430276203339874),(656,2454461274771610029127131088437254),(689,136355885244595),(701,75264635318068610969821394),(719,307042983687456023622700843014),(724,183),(730,222652312666118),(731,224851335921670),(732,1013431976446140573),(733,3449143),(735,3514655),(737,864759304283488283),(740,3514649),(747,2072825),(748,3547423),(755,1058470169796796589),(757,3547439),(758,8043645193034236928064),(759,1711506412973932636),(761,21475369008),(763,132504104607790),(765,3547447),(766,1013430877135839377),(767,8302034753247350628509),(772,157236001693722),(780,3219787),(783,68725987041368),(798,3514711),(799,981884784526180375),(802,3514715),(813,3449191),(817,1139543212648317098),(820,3416427),(822,3481963),(831,130853629173902),(835,3449203),(872,111225787635561995961163824),(876,117659959230487),(991,13872496542763753201752),(992,1035947773545725979),(997,3481959),(1004,11142297321521979711530),(1020,123709756547229),(1029,16175161566),(1030,139103322218696),(1031,12953297049),(1033,3481903),(1036,157785757507622),(1043,213310893555784),(1045,842267148361449518),(1060,1035930179346415643),(1069,8486484158686758821927),(1076,32340684347767820887670790),(1082,1071985919098314891),(1084,9664602209),(1086,11437499296285878313007),(1089,16107962512),(1090,8191345281055680061587),(1097,138546586230899),(1106,123709622509772),(1115,123709890977992),(1129,8154384215269987958920),(1131,999919527894032538),(1132,98416760938634),(1133,157236001456153),(1160,792726453888360590),(1168,999917878962176135),(1169,8486502191785355919560),(1173,1067476821644869837),(1175,13208413754460270772294),(1176,15772475614),(1179,170430141227058),(1180,1071985919098724522),(1185,8670969634721743126733),(1204,34456525915544701768908806),(1211,16175128798),(1214,195164521971718),(1219,1288079527045734425),(1228,16711688364),(1234,1666466560019808338),(1237,9335151511563212128460),(1282,1067475172176052429),(1287,157236001693710),(1291,132506118004889),(1302,1013428126947156118),(1306,224854087524358),(1315,12953542824),(1316,157236269916174),(1317,9335052420824927109274),(1323,8486502191235264069766),(1327,13208386729564038815782),(1330,1135039063399309484),(1336,1396179110363324454),(1343,13651113095330943262770),(1345,9664061455),(1349,1058469622188712090),(1351,12483526683),(1352,1080966175620202523),(1353,1085496717980688557),(1366,102816283992218),(1371,6715407572583371096198),(1379,8670987648018593210506),(1381,1135026963334570077),(1395,1013431976446140561),(1403,1121528814339752105),(1407,16175186093),(1410,9150548930945954291766),(1420,15772401839),(1423,15503966383),(1425,123709756276893),(1426,1013431426891849943),(1428,16175055023),(1439,127008694296751),(1441,132506252402863),(1442,1013430877135913114),(1445,8892402616801242251433),(1458,1396179110363324438),(1461,1117012566838542363),(1462,126456051392551),(1473,170430141227046),(1476,222654258888719),(1479,16711516313),(1484,1837537373954220104),(1485,794689),(1487,1396207697397170198),(1489,792729753094307879),(1493,213858702778378),(1496,1013430876934217881),(1497,1013430877135978650),(1500,1693419988130340967),(1502,891425031574052344718489354278),(1504,1396146124410445865),(1505,767614100285683728870908674075),(1509,1121520017172856989),(1511,8195009592078595304595239553302568),(1513,1918673077040220094479),(1515,1010267275345448851108805279782),(1524,1071953479478657070),(1529,138548934877277),(1531,12953460782),(1553,238050106335270),(1554,119857237680263),(1561,136352328237233),(1569,108203104088588605979025455),(1583,1135026965348057115),(1590,138554573144173),(1596,157244794028054),(1600,12953427996),(1604,14631256091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568573 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b720b1c00b02f5 0x322446d417382f2 0x1d4c223818f0b7e 0x2bfc0a541798016) (w 0x5ee0c38595001e 0x58a030c22300c1 0x44e36e811302f6 0x1cfa030c06100e9)) (q (w 0x58e09a876107aa 0x1d4c3b0811d0e2d 0x476005811302c6 0x3c201cc0390e19) (w 0x1c5a062c18f018a 0x44c06d40f182c6 0x36e078800b0ea6 0x1e1a078c1370e19))) (q (q (w 0x1b6406d871d018a 0x58c3a9811d0226 0x2a400740db8016 0x4d439f859501a6) (w 0x36c07f87610e2e 0x47406287608153 0x44c07f80a90172 0xc5415940a98dba)) (q (w 0x18f416e80110076 0x63c0d3809502ba 0x2dc05cc2450eae 0x1d52062c11301fe) (w 0x44c07f80b70536 0x36c22380c481b7 0x476094825681b7 0x9c0e583fd0555)))) (q (q (q (w 0x16dc0684137821e 0xaac62f83e50ee6 0x69c0b280970076 0x63c31e81250022) (w 0x5245564097812a 0x59419b8137012e 0x63c0d3863d01c6 0x2a415b81130296)) (q (w 0x44c05c4045808a 0x2dc02284470173 0x9a022c0db01fe 0x9e155809707fa) (w 0x57204bc1230e39 0x4940088097011a 0x2542e4863d0076 0x9c022818f034e))) (q (q (w 0x3fc05b82b70296 0x9e08980a901b6 0x52c013809f02f2 0x9e06d80a9056e) (w 0x9c22380b70171 0x261c640402781fe 0x62c2ec814b0eaa 0x2c3a980a9030e)) (q (w 0x1b740628027088e 0x1161518206804f 0x4fa046c33300d9 0x203c0134097804a) (w 0x3c50b8026813f 0x58438a400f87ba 0x53440c8a0e8153 0x6fc03181e30302))))) (q (q (q (q (w 0x834134814b0cfe 0x9c02685950046 0xf74005875301ee 0x8c14980448047) (w 0xf740058753013e 0xf74013826d0eae 0x8e4be846e8017 0x2a013c0c318f1)) (q (w 0x3e4bb800b801e 0x1d4a022c00b1631 0x2c594404d8156 0x30c026409f8e1a) (w 0x2ae0058930809b 0x165a05cc00b163d 0x11438640c58016 0x36e208876281a3))) (q (q (w 0x69c1fe80e3048d 0x1c3207bc00b02ba 0x7643a940ff8172 0x2c06c81a68227) (w 0x48e005845a81b3 0x12c06e80851505 0x2a0a042c18f0b7e 0x16fc02580dd02d6)) (q (w 0xc2092c00b031e 0x4de2098415164a 0x1c320a4c00b0429 0x46c5b241639746) (w 0x5ae005880a82cb 0x44a09fc54b027d 0x2c2089c0af0186 0x5e6200861f074a)))) (q (q (q (w 0x17a0bdc3ed1755 0x5e43b1405f8032 0x6d408c405f80be 0xafc1e780308233) (w 0x2dc2714183857a 0x6d42bd40b7812a 0x43e00580a5021e 0x248c25f83371349)) (q (w 0x3cc04641878016 0xf340b2403b8076 0xad20b2c0ef0b76 0x62622f85ff04ee) (w 0x6ce00581b3101a 0x6d6005827708c5 0x2c0da85b90569 0xe940b28016837f))) (q (q (w 0x5e0c785bf037e 0x5c0d981650e55 0x1d4a00bc18f0b7e 0x63c2df8017004e) (w 0x62200bc1350e2e 0xf3401740278016 0x4d40c785bf004e 0x87200bc0170032)) (q (w 0x5c013c7530186 0x22da00bc1350e2e 0x46c516845f059a 0xbe00580af04ee) (w 0x69c54784190bfd 0x1172017c00b005e 0x5a042c00b010a 0x46c0424165805e)))))) (q (q (q (q (q (w 0x5a2042c165079a 0x1d4c39580c3045e 0x21609a8717010a 0x17f40718a83009d) (w 0x1c3405281371766 0x13e00b8085167e 0x2b9a042c7f901b9 0x30c04241378016)) (q (w 0x1c5c00b804f0ea6 0xf2c0df4017826a 0x30c25382b4809f 0x63c2df804f0ea6) (w 0x13e0c0800b002e 0x13c00b83cb005d 0x2a0c1ec84a4805f 0x1174005812501ba))) (q (q (w 0xbc3a980c3141e 0x13c00b818f0b7e 0x5e09a87170016 0x1d8a017c4910569) (w 0xdc0bc86f7053e 0x5c3aa87571912 0x4d438b80270e56 0xde0058942804f)) (q (w 0x14dc235819912f9 0x8bc01281e903fa 0x2f3a027c0ef0d0e 0x32412f81931712) (w 0x1a1c0c785bf046a 0x8bc07785bb1782 0x21414f8a8e810b 0x2fc05c870d009e)))) (q (q (q (w 0x1cac3b084790176 0x13e395822f02d2 0x1cac3ad8b1f0541 0x30c3a981d901c6) (w 0x9c02780af009a 0xeb406c404d8016 0xe9420e8030810b 0x29407b824711ae)) (q (w 0x38c54780850ea6 0x1d843ab800b034e 0x9c00b804f009a 0x2d9405a81fa8063) (w 0xc407785bb0e56 0x1b741e98216809b 0x2bc06180b50ea6 0x66c00f8046809f))) (q (q (w 0x28143ad80e3019a 0x504233810911ae 0x29405181190306 0x1cac58f870d026a) (w 0x9b40db401f8016 0x13c00f875301b2 0x5c018804d0eae 0x5e09a8717004e)) (q (w 0x46a00fc00b0229 0x1d62013c1b5079a 0x8bc12f8bc302ae 0x3bc2dd819b0302) (w 0x5c3ad818b0bd6 0x8601087928063 0x7cc0f780a704a1 0x3d401080fb02ae))))) (q (q (q (q (w 0x16ec3ad81350286 0x30c0c585eb01de 0x16fc507806b0c12 0x29a010c70d031e) (w 0x2a44026c1f303de 0x1bfc07d815704a2 0x3d40358021053e 0x30c3048a0f0506)) (q (w 0x28c3a9875b0302 0x63c2df870d0062 0x62c2f580ef0b76 0x8600b813508e6) (w 0x1d6c09a805104dd 0x1de2018c0210e1a 0x132027c7a102f2 0x55c10d8bc300d6))) (q (q (w 0x1f0407a83ab01f6 0x17ac07785bb0336 0x5c018826f0316 0x86010870d0eb6) (w 0x139c09f826d0f21 0x1a7c00b87930dca 0xd9c1a3403181a6 0x11a4028c5390a6e)) (q (w 0x2d451a86370062 0x3bc34380c3017e 0x2d9411780f301f2 0x2018c0ef0b76) (w 0xd9c1a386350572 0x11a429c8537126e 0x16ec11780310f1a 0x3e400b80ef0d0e)))) (q (q (q (w 0x4f2000c0f301ea 0x133417a83f907fa 0x63433480d30d3e 0x24da018c00b09ce) (w 0x3bc2dd803104f6 0x1d743ad876301c6 0x4d400080a30ea6 0x5c0c0875b08e6)) (q (w 0x1a7c5cc81168003 0x120c5b5403181a6 0x56c04a8011005e 0xcb40188a35017e) (w 0x43e083ab18be 0x63c2df875701f2 0x5c0c080ef0cb6 0x4d410880a28003))) (q (q (w 0x5e43c9402f8ea6 0xf426640318eea 0x19a4273808d007e 0x63c2df80c9031a) (w 0xd240bd8826814f 0x1e9c26583bb076a 0x1df4377820504da 0x73c3ad8211014e)) (q (w 0x16fc30486450eae 0x2d405f80bb031e 0xbc018804f034e 0x11cc00086090ea6) (w 0x63c2df80210eae 0x2122000c0170302 0x16a018c017053e 0x132418b851b126e))))))) (q (q (q (q (q (q (w 0x292c1fd82db05ea 0x14e429b833706ce 0x196c2dd822f08d2 0x63433480ef0d0e) (w 0x184242404f8016 0x16ec0ad82c704a2 0x283c01d80ef0cb6 0x13c05187530186)) (q (w 0x38c0c785bf026a 0xec14f8a908077 0x5c0e784730062 0xc414f807e8063) (w 0x22c40786dc8063 0x19142df81cf0eaa 0x2d4017875d031e 0x18240d380bb017e))) (q (q (w 0x63c2df80010062 0x1d6c00b84730302 0x114000c0210eae 0x25400884828043) (w 0x3bc32d80bf02b6 0x14443e846a8023 0x3cc51a86570c6e 0x2fc1f18687098a)) (q (w 0x8bc00080830186 0x8438680ef0b76 0xbe1088135002e 0x4d407c885b14e1) (w 0x5c07785bb0e1a 0xbe010802f0422 0xc613d804d0fb1 0x1ac04187590eba)))) (q (q (q (w 0x38c07a8113012a 0x62c2f580ef0b76 0xdc1e386dc8077 0x2941d2815d07fa) (w 0x2bc05a8753042e 0x16fc01d81a70c12 0x9ec1254037831e 0x3bc2dd811f0436)) (q (w 0x4d400b885b0f82 0x1ac018403b81f2 0x216c01d809504a2 0x3e407a87c10756) (w 0x17ac07785bb026a 0x1b72018c0170316 0x1d8201dc75500be 0x2db401d8481093e))) (q (q (w 0x3bc32d87590eba 0x2d403487530046 0x32430480bb017e 0xbc01b8031034e) (w 0x1c3400084c5026a 0x5c010818f0b7e 0x2ca4000c1810eae 0x8bc0f440218016)) (q (w 0x44c10d87748047 0x93a017c0e3023e 0x3bc2dd813516da 0x66c01180f9005e) (w 0x604386826f002e 0x4405875b0042 0xbba000c72b0016 0x5e06180bf0176))))) (q (q (q (q (w 0x254128806b0341 0x93a010c0ef0b76 0x16d4085402382ae 0x86c10180410372) (w 0xbe05d80bf023e 0x1d4a011c5fb0045 0x30c08d827705d6 0x4d438b800b0002)) (q (w 0x3a43fc86f68063 0xc411f8001034e 0x224c53f40018e56 0xfe2018c7590ec2) (w 0x2c46b40378016 0x10600589208077 0x2212022c00b1255 0x2c52b404d8016))) (q (q (w 0x146005830a809f 0x2f2a02dc00b01cd 0x2c00d405f8016 0x18600581aa8037) (w 0x75a02cc00b00b1 0x2c063407f8016 0x22e00582248107 0x72051c00b081d)) (q (w 0x2c090401d8016 0x2e6005816e814f 0x91a063c00b055d 0x144c386400b8016) (w 0x3660d7870c819b 0x1c3206ec1ad0e19 0x73c03c40e783be 0x1be037870c80f3)))) (q (q (q (w 0x1c32074c2090e19 0x6f4386402b8056 0x3d655b870c81e7 0x1c3207bcac70e19) (w 0x2d0c38640f9838a 0x426154870c81f7 0x1c32085c5e70e19 0x51438641118222)) (q (w 0xce019870c8227 0x17a000c00107b9 0x3043c6405f8262 0x1d540b984408183) (w 0x45e12a8756822b 0x208cc2790001 0x1c443c411f8526 0x1c600080f10222))) (q (q (w 0xf72090c2990001 0x11a41834125823e 0x4c63ac81970cda 0x4fe0c8813d8eb6) (w 0x67a0a0c2910001 0x32404a808f0086 0x7ac0dc807d00c6 0x24bc131814d002a)) (q (w 0x19e4234849f04fa 0x1f2c0c585d901a6 0x4c43ac8119032e 0x4fc3ad87610eba) (w 0x1d6200ac0d1024a 0x644098c763054a 0x3443ad811f0eba 0x3cc12180508287)))))) (q (q (q (q (q (w 0x2320a2c001051a 0xf400687170176 0x3240d3875d0262 0x50c08f814501c6) (w 0x62c2ec875b0eae 0x6a4000408d81a2 0x50e0d880008263 0x206cc0d90001)) (q (w 0x41c000410d821a 0x4160828000820f 0x2081c1030001 0xa34000415b8516) (w 0x196032800082bb 0x206ec0dd0001 0xa140004165851e 0x5ce14b800082df))) (q (q (w 0x20bdc2950001 0x13400041818512 0x1de03b8000809b 0x67a079c0f30001) (w 0x3dc00041838232 0x16e02d800081ef 0x25a20c4ca470001 0x164000418d8232)) (q (w 0x42e085800080b3 0x20c9c2a70001 0x94c00040cb8196 0x66e54980008333) (w 0x2056c0ad0001 0x44c00041118222 0x67e41580008227 0x2019c0330001)))) (q (q (q (w 0xe400040f181e2 0x626880008073 0x1d6a017c119005d 0x147c02a411981a2) (w 0x1d640c882750e7e 0x4663ae8119011a 0x1c5439181ff0d79 0x1cfc0ff806c8343)) (q (w 0x34234823d007e 0x2ec0c585d90192 0x1d640a280e3034e 0x6e426741a98e2e) (w 0x24c07085388357 0x60a048c0bb0122 0x1d6c0d4803d0356 0x62c2ec80c9001a))) (q (q (w 0x51407181a70122 0x61a01ec0ef0d0e 0x1d4c37483d30106 0x3040048609016a) (w 0x17640d3803d0e46 0x38c07786870316 0x4640a28105020e 0xf60688015011a)) (q (w 0x1ea041c2490e89 0x1ee0cf810d0256 0x2360bb815b0465 0x20c042c0850ec1) (w 0x1d4c0c587170186 0x1d5c06180848107 0x37404687530e2e 0x216068803d08e6))))) (q (q (q (q (w 0x1d62049c16f0385 0x308c3ad80b908fa 0xcdc03a875d0ec6 0x30c30480e300a2) (w 0x62c2ec80d30d3e 0x1d4c38b81970cda 0x11cc04980dd011a 0x1d601e80d1010a)) (q (w 0x29413380a70011 0x1d645dc8760810b 0x43c2a480d30d22 0x236239875d0392) (w 0x1741d2817304b9 0x63c115863d066e 0x2343a9811f0106 0x20e01e80d108e6))) (q (q (w 0x182046c06302c5 0x29404285670346 0x5ec5c740618392 0xec00180cf018e) (w 0xee052823303b2 0x4340e383a5022d 0x47401d8103020e 0x11cc133817700c2)) (q (w 0xee041803d01a2 0x30c507808d04a1 0x1c5c01ec5fb0bb2 0x1cfa030c22317ee) (w 0x2a2041c1eb0be6 0x88c0308083007a 0x9643a9406182ba 0x184042c0e30107)))) (q (q (q (w 0x62c069860b0ea6 0x27c2d480750076 0xfc05d806c8077 0xccc52480df034e) (w 0x17b437a80110b86 0x176438a87430e8e 0x2e6c0c786450316 0x1d7408f857d0242)) (q (w 0x463ab87610076 0x3e201fc16f0101 0x314030c16f0ace 0x52c13480ec80db) (w 0xec0a081651596 0x463ab83dd0022 0x1d6066887501ed 0x20604a80c30341))) (q (q (w 0x1d603a80f301ed 0x3ac046c1210ded 0x100c04640938eaa 0x23636e83d30162) (w 0x1d5404680b50e2d 0x62c2ec8093008e 0x1d4c0498056808f 0x440c585d9008e)) (q (w 0x197c0be40118076 0x17ba023cbab002e 0x34c34f81550226 0x15e3b187550802) (w 0x38c078806f00e1 0x1d8c3aa81791106 0xec00880570eba 0x1d4c014803880af)))))))) (q (q (q (q (q (q (q (w 0x3f2014c71700ae 0xa401cc0d30d3e 0x463ab803b0022 0x42014c15500e9) (w 0x2bdc0c44011813e 0x199202bc1750bee 0x524008407181ca 0x99400040758eae)) (q (w 0x34401d80390003 0x138a008c01100ea 0x4201cc753041e 0x142008c757013e) (w 0xee06c819f06aa 0x104c53280e91695 0x32c0a580730266 0x24e40c9810b06aa))) (q (q (w 0x5140cc80cd01e2 0x61201dc0f30076 0x11620b8229008a 0xe94022809f0279) (w 0xcdc1a8863d00ba 0x3640cf8051031e 0xec3a980f30322 0x51201dc01102aa)) (q (w 0x2d1201dc03b01a2 0x26a022c4170576 0x3ec09e4073829e 0x144045834b008a) (w 0x140cc819101b2 0xee00880f30076 0x11620981291765 0x59c239805b0221)))) (q (q (q (w 0x2c0998b250082 0x2e0088045014a 0x26aa020c0dd00f5 0x57c02c856302ea) (w 0x17202cc4170266 0x62c31e803d160a 0x52c1348753031e 0x2c0b28bf700b7)) (q (w 0x1040ae83370446 0x1d601d80d108e6 0x2c8c09686d902d1 0x2c03a81090e2e) (w 0x1dc00480590446 0x344239804102ba 0x16a03ac0110076 0x39c037808102ca))) (q (q (w 0x3140ba807500c6 0x88c0058753066e 0x1040ae80770012 0x35401d80d108e6) (w 0x57400480590ace 0x44022804100ee 0x10601d80d108e6 0x63c1d2863d00b9)) (q (w 0x14419b84170246 0x17ec49b871680a3 0x1b202cc7530316 0x1d4c008804500a2) (w 0x34402080030016 0x88c02c40038076 0x2c001815d0083 0x8ec31f40038076))))) (q (q (q (q (w 0x2e0c785bf0096 0x88201dc029027d 0x63c2df804b0016 0xec019829c8017) (w 0xc09280d30c16 0xee5fb80f48067 0x5040a582690015 0x2e01d806302ca)) (q (w 0x2e00580050331 0x1ca019c0030066 0x34c3058033024a 0xa604f80030052) (w 0x11cc014811f007d 0x1040fc403381b2 0xfe0d280608077 0x308c031814d17d1))) (q (q (w 0x1d4c01f8717141e 0x374086819f015a 0x5bc2b38066807f 0x16fc01f80a7024e) (w 0x11cc092818b031e 0xea020c02901b2 0x10400280d908e6 0x62c2398029007e)) (q (w 0xc092818f0b7e 0x1b443a8400381b2 0x1d7402a874f0e8e 0x7ac04c80d30cf2) (w 0x494069860b0006 0xe04f80d90066 0x88c38b802702d1 0xf43a983dd02ba)))) (q (q (q (w 0x57411187170316 0xa45fb83dc8053 0x604001c0030022 0x5604f80148053) (w 0x41c08188d902ed 0x540688473010a 0x30cc07a40338006 0x46c1e68bb1184a)) (q (w 0x3240318717004e 0x63c2df8011034e 0x64014800301c6 0x38c04180150066) (w 0x1944cc40038006 0x47c02b813c802b 0x51406880030322 0x54001401981a2))) (q (q (w 0xb52005c0190016 0x27c0b780670a92 0x56062802b01a2 0x18c38b8b9f00f9) (w 0x46c0c585fb012a 0x5741118bf70e2e 0x2c08f801f002a 0x20a005c0110006)) (q (w 0xc0718011050e 0xd40d340038016 0x38c00880030272 0xe2d483dd0016) (w 0x16fc064800d034d 0x3fc001400b831e 0x204c54180888007 0x2fcc076400d832e)))))) (q (q (q (q (q (w 0x1e409789108023 0x52c10c8005000e 0x1e0c8800d0262 0x244200ac0110425) (w 0x1fc46940198276 0x7405180370502 0x229400e4015802a 0x45200ec1371516)) (q (w 0x63c3a986d90c7a 0x4ec043801d0036 0x240a0802d002a 0x9a410c84d90286) (w 0xc0c8811f001a 0x2606281310296 0x1e400c80110ead 0x9a40048005000e))) (q (q (w 0x4c40a5800d0432 0x47c0c880030286 0x1e00180c50166 0x4f400381311331) (w 0x36a003c191023e 0xc74026876107fa 0x274027818f0c8a 0x6640ae80050486)) (q (w 0x16003811f0282 0x14003c1651331 0x25401780c8800b 0xe8c002873e8013) (w 0x92a002c75d0006 0x66c206400d844e 0x932008c00502aa 0x2fc43482270a9e)))) (q (q (q (w 0x7040b880210122 0x1d2413f81570946 0x1f2c3a3874f0e2a 0x560778687032e) (w 0x5200cc1710381 0x47c2be801102c2 0xc4c2cf40118006 0x77413a823d02b2)) (q (w 0x4200ac1971026 0x5ac00240118bae 0x63c2df80088037 0x16d40a981468013) (w 0x2fc0ce819508d2 0x25410d80090122 0x3434381970f96 0x7607785bb02ae))) (q (q (w 0x9d410081bb17a5 0x11a4118815310d2 0x74035875b0062 0x16ec0cb87cb001a) (w 0xc0ab80ef0d0e 0x6742db8bd6801b 0x86c04880bf02fe 0x3bc34380950406)) (q (w 0x65c3e581570902 0x1d640068760803b 0x36008801b0e2e 0x55c0508b830ea5) (w 0xc28580ef0b76 0x72008c0050eb2 0x93a004c00908d2 0x310c0e082e1008e))))) (q (q (q (q (w 0x24034875b08d2 0x1f2c2b4851902ae 0xc07785bb032e 0x1400680110eb2) (w 0x5fc2db8100800b 0x9c40ed801305c2 0x1438b40098382 0x361708016800b)) (q (w 0x1d843df83db0905 0x16dc3138007004a 0x2ec3ac81570eba 0x34c348800b0c12) (w 0x1a40d381970f96 0x5ac0c785bf0192 0x1c5c001800501c6 0x2c139873e8017))) (q (q (w 0xc0b580d30c16 0x5540c086628017 0x1d7408f80528023 0xc00880d30c16) (w 0x702005c00b000a 0x55c3ad8c43001a 0x69c0cb87cb0eb2 0x63c2df80c900d2)) (q (w 0xc00280e30016 0x130c00140058e2e 0x2e002800f023e 0x1cfa006c0ab0009) (w 0xc3ae83a3000e 0x1d8c63680968023 0x2c00880d30d3e 0x16002800f001a)))) (q (q (q (w 0x14001813509ad 0x5b4002400b8eba 0x46007800a801b 0xb22000c0010009) (w 0x297c5de82e10092 0x11a403581d50382 0x96c2a984ec802f 0x10c004814d02a2)) (q (w 0x25406480af011e 0x11a40f681f1002e 0x62c2f5818f0b7e 0x2607786870cb6) (w 0x13a417d86190cc1 0x75413a823d177a 0xe405b806903a6 0x1540f8800906fe))) (q (q (w 0x1d8c07784690cb6 0x5b43ac87570eb6 0x5e0b585690a32 0x2f45de80710561) (w 0x2dc18e806b03aa 0x7c400486f706fe 0x196c361805500be 0x7d423485bf0c8a)) (q (w 0x1d6c3b1818f01de 0x400b87590e7e 0xc2b4816b0022 0x2c28c8005026a) (w 0x160b5800a8003 0x88c00985210a6d 0x6440e8815d0382 0x10c0f681f1002a))))))) (q (q (q (w 0x32410f80e3011e 0x63c2df818b012a 0x2623480ef0d0e 0x1540e981d50031) (w 0x1d643b0875b0012 0xc0058519000a 0x1600680010022 0x3400280d70ec1)) (q (w 0x8c0c540018002 0x1c5c3ac80b5000b 0x1d62004c0030dba 0x2ac05a8003000a) (w 0xf7409a87170dba 0x1e00383dc800b 0x1a40c685570595 0x5a404a81a700d6))) (q (w 0x1d843ad87630eba 0xc00281250236 0x1c5c000800f000e 0x4d400483dd026a) (w 0x9a40c4400187ba 0x107ba 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h92 h94 h95 h103 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2568573 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1210,Z2332,Z3593⟩,⟨(R Z401 u104 104),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨Z653,Z1887,Z2795,Z3956⟩,⟨(R u82 Z997 82),Z2174,(R (R Z3199 u30 30) u61 61),Z4136⟩⟩,⟨⟨(R u65 Z128 65),Z1230,Z2367,Z3641⟩,⟨(R u65 Z449 65),(R u94 Z1546 94),Z2655,Z3874⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1948 98),(R u40 Z2876 40),Z4045⟩,⟨(R Z1048 u17 17),(R Z2221 u123 123),(R u63 Z3269 63),Z4164⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1283 u81 81) u90 90),(R u63 Z2394 63),Z3733⟩,⟨(R u15 Z530 15),(R u98 Z1739 98),(R Z2697 u114 114),Z3903⟩,⟨(R Z826 u79 79),Z2077,(R (R Z2960 u123 123) u125 125),Z4068⟩,⟨(R u82 Z1108 82),Z2243,Z3339,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1427 92),(R (R Z2485 u104 104) u128 128),Z3794⟩,⟨Z613,(R u34 Z1802 34),(R Z2751 u125 125),Z3930⟩,⟨Z949,(R Z2116 u97 97),Z2997,(R (R Z4112 u39 39) u103 103)⟩,⟨(R Z1176 u95 95),Z2275,Z3506,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1214,Z2342,Z3613⟩,⟨(R Z405 u104 104),(R u94 Z1481 94),Z2623,Z3841⟩,⟨(R Z665 u79 79),(R (R Z1900 u97 97) u103 103),(R Z2805 u114 114),Z3960⟩,⟨(R u82 Z1009 82),(R Z2195 u59 59),(R u94 Z3221 94),Z4140⟩⟩,⟨⟨Z146,Z1242,Z2371,Z3661⟩,⟨Z472,(R u94 (R Z1552 u90 90) 94),(R Z2673 u50 50),Z3879⟩,⟨(R (R u15 Z750 15) u31 31),(R u40 Z2026 40),(R (R Z2909 u104 104) u128 128),Z4050⟩,⟨Z1058,Z2226,(R u63 Z3273 63),Z1058⟩⟩,⟨⟨(R u65 Z231 65),Z1341,(R u127 Z2414 127),Z3756⟩,⟨Z548,(R (R Z1768 u33 33) u39 39),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨(R u82 Z906 82),(R Z2088 u33 33),Z2965,Z4074⟩,⟨(R u82 Z1115 82),Z2254,Z3437,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u92 Z1437 92),Z2499,Z3803⟩,⟨(R u15 Z621 15),(R u98 Z1827 98),Z2761,Z3936⟩,⟨Z953,(R u34 Z2131 34),Z3071,Z4119⟩,⟨(R Z1181 u95 95),(R Z2299 u61 61),Z3540,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,Z2349,Z3618⟩,⟨(R u1 Z420 1),(R u94 Z1529 94),Z2633,Z3858⟩,⟨(R Z670 u79 79),(R u40 (R u34 Z1906 34) 40),(R u127 Z2843 127),Z4032⟩,⟨Z1023,Z2200,(R u63 Z3235 63),Z4156⟩⟩,⟨⟨Z185,Z1251,Z2378,Z3691⟩,⟨(R u15 Z513 15),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2681,Z3883⟩,⟨Z818,(R u40 Z2030 40),Z2922,Z4056⟩,⟨Z1069,Z2231,Z3321,Z1069⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),(R u40 Z2446 40),Z3764⟩,⟨(R Z561 u79 79),Z1792,Z2729,Z3915⟩,⟨Z924,Z2097,Z2971,Z4078⟩,⟨Z1130,Z2258,Z3462,Z1130⟩⟩,⟨⟨Z332,(R u92 (R Z1441 u90 90) 92),Z2525,Z3810⟩,⟨Z628,(R u98 Z1841 98),Z2781,Z3944⟩,⟨Z963,(R u98 Z2145 98),(R (R Z3096 u28 28) u59 59),Z4123⟩,⟨Z1187,Z2309,Z3572,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1225,Z2359,Z3633⟩,⟨(R u65 Z440 65),(R u94 Z1536 94),(R Z2645 u123 123),Z3864⟩,⟨(R u94 Z711 94),(R u40 (R u34 Z1918 34) 40),Z2859,Z4039⟩,⟨Z1037,Z2214,(R u63 Z3265 63),Z4160⟩⟩,⟨⟨(R u1 Z195 1),Z1274,Z2382,Z3718⟩,⟨Z522,(R u92 Z1649 92),Z2692,Z3895⟩,⟨Z822,Z2065,(R (R Z2938 u59 59) u61 61),Z4062⟩,⟨(R u18 Z1077 18),Z2239,Z3328,(R u18 Z1077 18)⟩⟩,⟨⟨Z276,Z1381,Z2474,Z3784⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1798 u97 97) u103 103),Z2742,Z3923⟩,⟨Z936,Z2109,(R Z2989 u50 50),(R (R Z4108 u39 39) u103 103)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2266,Z3467,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1447,Z2594,Z3826⟩,⟨(R u15 Z634 15),Z1872,Z2788,Z3950⟩,⟨(R Z967 u81 81),(R u98 Z2157 98),(R u92 Z3117 92),Z4129⟩,⟨Z1192,(R Z2326 u125 125),Z3578,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,Z2333,Z3594⟩,⟨(R Z402 u104 104),(R (R Z1473 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨Z654,Z1888,Z2799,Z3957⟩,⟨(R u92 (R u82 Z998 82) 92),Z2185,(R (R Z3200 u30 30) u61 61),Z4137⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2368,Z3642⟩,⟨(R u65 Z450 65),(R u94 (R Z1547 u90 90) 94),Z2656,Z3875⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z1949 98),(R Z2881 u55 55),Z4046⟩,⟨Z1051,(R Z2222 u123 123),(R u63 Z3270 63),Z4165⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1285 u81 81) u90 90),(R u63 (R u15 Z2398 15) 63),Z3735⟩,⟨(R u15 Z531 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),(R (R Z3906 u39 39) u103 103)⟩,⟨(R Z827 u79 79),Z2080,(R (R Z2961 u123 123) u125 125),Z4069⟩,⟨(R u82 Z1109 82),Z2250,Z3341,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R u92 Z1428 92),(R (R Z2486 u104 104) u128 128),Z3799⟩,⟨Z618,(R u40 (R u34 Z1810 34) 40),(R Z2752 u125 125),Z3931⟩,⟨Z950,(R u34 Z2119 34),(R (R Z3015 u90 90) u114 114),(R (R Z4113 u39 39) u103 103)⟩,⟨(R Z1177 u95 95),Z2276,Z3524,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1215,Z2343,Z3614⟩,⟨(R u1 Z408 1),Z1490,Z2624,Z3847⟩,⟨(R Z666 u79 79),(R (R Z1901 u97 97) u103 103),(R u127 Z2834 127),Z4019⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2196 u59 59),(R u94 Z3222 94),Z4153⟩⟩,⟨⟨Z159,Z1245,Z2374,Z3663⟩,⟨(R (R Z509 u66 66) u90 90),Z1606,Z2678,Z3880⟩,⟨Z814,(R u40 Z2027 40),(R (R Z2910 u104 104) u128 128),(R (R Z4053 u39 39) u103 103)⟩,⟨Z1059,Z2228,(R u63 Z3274 63),Z1059⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u127 Z2420 127),Z3758⟩,⟨Z554,(R (R Z1769 u33 33) u39 39),(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),Z2091,Z2966,Z4075⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2255,Z3456,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u15 Z317 15),(R u92 Z1438 92),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3805⟩,⟨(R u15 Z622 15),(R u98 Z1828 98),Z2767,Z3937⟩,⟨Z960,(R u34 Z2134 34),(R Z3092 u59 59),Z4120⟩,⟨Z1182,(R Z2300 u61 61),Z3543,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1222,Z2356,Z3619⟩,⟨(R u1 Z421 1),(R u94 Z1530 94),(R Z2641 u123 123),Z3860⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1911 34),(R u127 Z2847 127),Z4034⟩,⟨Z1025,Z2201,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4157⟩⟩,⟨⟨Z186,(R Z1259 u17 17),Z2379,Z3697⟩,⟨(R u15 Z517 15),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2682,Z3884⟩,⟨Z819,(R u40 Z2031 40),Z2932,Z4059⟩,⟨(R Z1070 u81 81),Z2233,Z3323,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1369 92),(R Z2458 u16 16),Z3765⟩,⟨(R Z563 u79 79),(R (R Z1793 u97 97) u103 103),Z2733,Z3916⟩,⟨Z926,Z2102,Z2972,(R (R Z4103 u39 39) u103 103)⟩,⟨Z1132,Z2259,Z3463,Z1132⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u92 (R Z1442 u90 90) 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3813⟩,⟨(R u15 Z630 15),(R Z1850 u104 104),Z2782,Z3945⟩,⟨(R Z964 u81 81),(R u98 Z2148 98),Z3111,Z4124⟩,⟨Z1189,Z2313,Z3574,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1226,Z2361,Z3635⟩,⟨(R u65 Z443 65),(R u94 Z1540 94),(R Z2646 u123 123),Z3866⟩,⟨(R u94 Z713 94),(R u98 Z1936 98),(R u40 Z2871 40),Z4040⟩,⟨Z1038,(R Z2217 u123 123),(R u63 Z3266 63),Z4161⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R u63 Z2385 63),Z3719⟩,⟨(R u15 Z524 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z3900⟩,⟨Z823,Z2070,Z2946,Z4063⟩,⟨(R u18 Z1089 18),Z2240,Z3333,(R u18 Z1089 18)⟩⟩,⟨⟨Z289,(R (R Z1393 u95 95) u123 123),(R (R Z2482 u104 104) u128 128),Z3787⟩,⟨(R (R Z590 u16 16) u28 28),Z1799,(R Z2747 u125 125),Z3924⟩,⟨Z937,(R Z2112 u97 97),(R Z2990 u50 50),(R (R Z4109 u39 39) u103 103)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2267,Z3488,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1464,Z2598,Z3828⟩,⟨Z650,(R (R Z1874 u33 33) u39 39),Z2789,Z3951⟩,⟨Z970,(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128),Z4131⟩,⟨Z1200,(R Z2328 u125 125),Z3579,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,Z2339,Z3595⟩,⟨(R Z403 u104 104),(R u94 Z1478 94),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨Z663,Z1898,(R Z2802 u114 114),Z3958⟩,⟨(R u82 Z1000 82),(R Z2191 u59 59),(R (R Z3201 u30 30) u61 61),Z4138⟩⟩,⟨⟨(R u65 Z130 65),Z1236,Z2369,Z3644⟩,⟨(R u65 Z452 65),(R u94 (R Z1548 u90 90) 94),Z2664,Z3876⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1950 98),(R (R Z2906 u104 104) u128 128),Z4048⟩,⟨Z1052,Z2223,(R u63 Z3271 63),Z4166⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1286 u81 81) u90 90),(R u63 (R u15 Z2401 15) 63),Z3739⟩,⟨Z542,Z1746,Z2700,Z3907⟩,⟨(R Z828 u79 79),Z2083,(R Z2962 u123 123),Z4070⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2252,Z3385,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u15 Z302 15),(R u92 Z1429 92),(R (R Z2487 u104 104) u128 128),Z3800⟩,⟨(R u15 Z619 15),(R u40 (R u34 Z1811 34) 40),Z2753,Z3934⟩,⟨Z951,(R u34 Z2122 34),(R (R Z3016 u90 90) u114 114),Z4115⟩,⟨(R Z1179 u95 95),Z2283,Z3536,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1216,Z2344,Z3615⟩,⟨(R u1 Z411 1),(R (R Z1499 u95 95) u125 125),Z2630,Z3848⟩,⟨(R Z667 u79 79),(R (R Z1904 u97 97) u103 103),(R u127 Z2837 127),(R (R Z4022 u39 39) u103 103)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2197,(R u94 Z3223 94),Z4154⟩⟩,⟨⟨Z173,Z1247,Z2375,Z3670⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1628 u28 28) u30 30) u31 31),Z2679,Z3881⟩,⟨Z816,(R u40 Z2028 40),(R (R Z2911 u104 104) u128 128),Z4054⟩,⟨Z1063,Z2229,Z3317,Z1063⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2430 u79 79) u103 103),Z3762⟩,⟨Z558,Z1780,(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨Z917,Z2093,Z2968,Z4076⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2256,Z3458,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R Z323 u39 39),(R u92 Z1439 92),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3806⟩,⟨Z625,(R u98 Z1839 98),Z2768,Z3938⟩,⟨Z961,(R u34 Z2135 34),(R (R Z3093 u28 28) u59 59),Z4121⟩,⟨Z1184,(R Z2302 u61 61),Z3553,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1223,Z2357,Z3620⟩,⟨(R u1 Z423 1),(R u94 Z1534 94),(R Z2642 u123 123),Z3861⟩,⟨(R (R Z695 u16 16) u30 30),(R u40 (R u34 Z1916 34) 40),(R u127 Z2850 127),Z4035⟩,⟨Z1027,Z2207,(R u127 Z3260 127),Z4158⟩⟩,⟨⟨(R Z190 u66 66),(R Z1260 u17 17),Z2380,Z3703⟩,⟨(R u15 Z518 15),(R u94 (R u92 Z1643 92) 94),Z2690,Z3885⟩,⟨Z820,(R u40 (R Z2033 u39 39) 40),(R (R Z2933 u59 59) u61 61),Z4060⟩,⟨(R Z1074 u81 81),Z2235,Z3325,(R Z1074 u81 81)⟩⟩,⟨⟨Z244,(R u92 Z1370 92),Z2462,Z3773⟩,⟨Z565,(R (R Z1794 u97 97) u103 103),Z2736,Z3917⟩,⟨Z934,Z2103,Z2977,(R (R Z4104 u39 39) u103 103)⟩,⟨Z1135,Z2261,Z3464,Z1135⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u92 (R Z1443 u90 90) 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u15 Z632 15),Z1852,Z2783,Z3946⟩,⟨(R Z965 u81 81),(R u98 Z2151 98),(R u92 Z3112 92),Z4127⟩,⟨Z1190,(R Z2323 u125 125),Z3575,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1227,Z2362,Z3637⟩,⟨(R u65 Z446 65),(R u94 Z1541 94),Z2647,Z3868⟩,⟨Z719,(R u98 Z1937 98),Z2872,Z4041⟩,⟨Z1039,(R Z2219 u123 123),(R u63 Z3267 63),Z4162⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R u63 Z2388 63),Z3722⟩,⟨(R u15 Z525 15),(R u98 Z1735 98),(R Z2695 u114 114),Z3901⟩,⟨(R Z824 u79 79),Z2074,Z2948,Z4064⟩,⟨(R u82 Z1103 82),Z2241,Z3335,(R u82 Z1103 82)⟩⟩,⟨⟨Z293,(R u92 Z1425 92),(R Z2483 u104 104),Z3789⟩,⟨(R u92 Z597 92),(R u40 (R u34 Z1800 34) 40),(R Z2748 u125 125),(R (R Z3928 u39 39) u103 103)⟩,⟨(R Z941 u17 17),(R Z2114 u97 97),Z2992,(R (R Z4110 u39 39) u103 103)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2268,Z3495,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u40 Z363 40),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2610,Z3829⟩,⟨Z651,(R (R Z1875 u33 33) u39 39),Z2793,Z3952⟩,⟨(R u18 Z974 18),(R u98 Z2163 98),Z3177,Z4132⟩,⟨Z1201,Z2329,Z3589,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1213,Z2341,Z3596⟩,⟨(R Z404 u104 104),(R u94 Z1479 94),Z2621,Z3837⟩,⟨Z664,(R (R Z1899 u97 97) u103 103),(R Z2804 u114 114),Z3959⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2193 u59 59),Z3220,Z4139⟩⟩,⟨⟨Z139,Z1239,Z2370,Z3651⟩,⟨Z460,(R u94 (R Z1551 u90 90) 94),Z2665,Z3877⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R Z1955 u104 104),(R Z2907 u128 128),Z4049⟩,⟨Z1053,Z2224,(R u63 Z3272 63),Z4167⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R u127 Z2411 127),Z3741⟩,⟨Z547,Z1766,Z2710,Z3908⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2086 u33 33),(R (R Z2964 u123 123) u125 125),Z4073⟩,⟨(R u82 Z1114 82),Z2253,Z3434,(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u92 Z1430 92),Z2488,Z3801⟩,⟨(R u15 Z620 15),(R u40 (R u34 Z1812 34) 40),Z2755,Z3935⟩,⟨Z952,(R u34 Z2125 34),(R (R Z3017 u90 90) u114 114),Z4118⟩,⟨(R Z1180 u95 95),(R Z2297 u61 61),Z3538,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1217,Z2345,Z3616⟩,⟨(R u1 Z417 1),(R u94 Z1528 94),Z2632,Z3854⟩,⟨(R Z668 u79 79),Z1905,(R u127 Z2841 127),Z4030⟩,⟨(R u82 Z1012 82),Z2198,(R (R Z3224 u125 125) u128 128),Z4155⟩⟩,⟨⟨Z175,Z1248,Z2377,Z3689⟩,⟨Z512,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31),Z2680,Z3882⟩,⟨Z817,(R u40 Z2029 40),Z2912,Z4055⟩,⟨Z1064,Z2230,Z3318,Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2435,Z3763⟩,⟨(R Z559 u79 79),Z1781,(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨Z922,Z2096,Z2969,Z4077⟩,⟨Z1129,Z2257,Z3460,Z1129⟩⟩,⟨⟨Z329,(R u92 Z1440 92),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3809⟩,⟨Z627,(R u98 Z1840 98),(R Z2779 u50 50),Z3939⟩,⟨Z962,(R u34 Z2137 34),(R (R Z3094 u28 28) u59 59),Z4122⟩,⟨Z1186,Z2307,Z3560,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1224,Z2358,Z3632⟩,⟨(R u1 Z424 1),(R u94 Z1535 94),(R Z2644 u123 123),Z3862⟩,⟨(R u94 Z700 94),(R u40 (R u34 Z1917 34) 40),(R Z2855 u103 103),(R (R Z4038 u39 39) u103 103)⟩,⟨Z1032,Z2209,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4159⟩⟩,⟨⟨(R Z191 u66 66),Z1273,Z2381,Z3706⟩,⟨(R u15 Z519 15),(R u94 (R u92 Z1644 92) 94),Z2691,Z3886⟩,⟨Z821,Z2064,(R (R Z2934 u59 59) u61 61),Z4061⟩,⟨Z1076,Z2236,Z3327,Z1076⟩⟩,⟨⟨Z262,(R u92 Z1375 92),Z2465,Z3774⟩,⟨Z569,(R (R Z1795 u97 97) u103 103),Z2739,Z3918⟩,⟨Z935,Z2106,Z2978,(R (R Z4105 u39 39) u103 103)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2262,Z3465,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u92 (R Z1446 u90 90) 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3823⟩,⟨(R u15 Z633 15),Z1860,Z2787,(R (R Z3949 u39 39) u103 103)⟩,⟨(R Z966 u81 81),(R u98 Z2154 98),(R u92 Z3113 92),Z4128⟩,⟨Z1191,(R Z2325 u125 125),Z3577,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1228,Z2363,Z3639⟩,⟨(R u65 Z447 65),(R u94 Z1542 94),Z2652,Z3873⟩,⟨(R u15 Z735 15),(R u98 Z1938 98),(R u40 Z2875 40),Z4044⟩,⟨(R Z1044 u17 17),(R Z2220 u123 123),(R u63 Z3268 63),Z4163⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1282 u81 81) u90 90),(R u63 (R u15 Z2392 15) 63),Z3724⟩,⟨(R u15 Z529 15),(R u98 Z1736 98),(R Z2696 u114 114),Z3902⟩,⟨(R Z825 u79 79),Z2076,(R (R Z2959 u123 123) u125 125),(R (R Z4067 u39 39) u103 103)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2242,Z3337,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1426 92),(R Z2484 u128 128),Z3793⟩,⟨(R u92 Z599 92),(R u34 Z1801 34),(R Z2750 u125 125),Z3929⟩,⟨Z948,(R Z2115 u97 97),Z2994,(R (R Z4111 u39 39) u103 103)⟩,⟨Z1165,Z2273,Z3496,Z1165⟩⟩,⟨⟨Z382,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z652,Z1886,Z2794,Z3955⟩,⟨(R u18 Z983 18),Z2170,(R Z3198 u61 61),Z4135⟩,⟨Z1202,Z2331,Z3591,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
