import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2554648 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686285) (lf 133055135768722) (lf 3391803)) (node (lf 96216999387271) (lf 133603213598867) (lf 139103053766861) (lf 3449251)) (node (lf 50031738724379) (lf 4094124077) (lf 62129722712109) (lf 126456320278586)) (node (lf 30239724216359) (lf 58829979607051) (lf 14020102025498824900700) (lf 30239724216359))) (node (node (lf 13355835527) (lf 96218744414351) (lf 5973368855) (lf 3293511)) (node (lf 792721505079361672) (lf 16443187381) (lf 123709823844512) (lf 100065222246416)) (node (lf 981886983818403986) (lf 139100905971869) (lf 1135037413930401964) (lf 131956025983066)) (node (lf 3825541159) (lf 6241755211) (lf 8657969249) (lf 3825541159))) (node (node (lf 5033287691) (lf 7583703057) (lf 51133398278171) (lf 3440987)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 15638257863) (lf 123155503644696)) (node (lf 2214813719) (lf 1745101) (lf 63228563054643) (lf 138554169589866)) (node (lf 58827026571307) (lf 1504245711217672206) (lf 3244315) (lf 58827026571307))) (node (node (lf 774704907479523466) (lf 63225610018867) (lf 53332555817037) (lf 3391851)) (node (lf 450583) (lf 1414163272303001642) (lf 128108541313192) (lf 1277980)) (node (lf 794657) (lf 598087) (lf 68727329415221) (lf 794657)) (node (lf 837765199746654346) (lf 6510157841) (lf 3162411) (lf 837765199746654346)))) (node (node (node (lf 9799024774) (lf 15906218125) (lf 7852433491) (lf 3522875)) (node (lf 113811198697607) (lf 3825639475) (lf 123709890928797) (lf 3391869)) (node (lf 6107127819) (lf 68723570860077) (lf 13429734148749316948012) (lf 138550948364346)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 139104664527069) (lf 10847144912192706764806))) (node (node (lf 7305658333200028598407) (lf 96768768655502) (lf 188022394503190) (lf 3342667)) (node (lf 5570224147) (lf 1499191) (lf 1859683) (lf 123154966773776)) (node (lf 85837127663781805736280076) (lf 4094107697) (lf 62129722695729) (lf 126458870415456)) (node (lf 7046897705) (lf 630797) (lf 3187075) (lf 7046897705))) (node (node (lf 13624254603) (lf 97318524493969) (lf 1558296054712582170) (lf 3318163)) (node (lf 99516339658901) (lf 3825655833) (lf 127008828350631) (lf 133051108442136)) (node (lf 157232310435854) (lf 6912811079) (lf 1666395090623021106) (lf 1982578)) (node (lf 58827831861259) (lf 13893157006) (lf 3408159) (lf 58827831861259))) (node (node (lf 1140973579) (lf 63225878470707) (lf 68725718605901) (lf 3309933)) (node (lf 100065692762246) (lf 103916399648939) (lf 1630362445917470794) (lf 102266795671606)) (node (lf 123705863938193) (lf 860233) (lf 139104664576181) (lf 123705863938193)) (node (lf 3288703019) (lf 7718215763) (lf 3408175) (lf 3288703019)))) (node (node (node (lf 4764852231) (lf 26941189316623) (lf 14564368595) (lf 3440961)) (node (lf 79724190736521) (lf 7852204085) (lf 139103053717661) (lf 3408255)) (node (lf 120407060603027) (lf 4094009373) (lf 132507057873101) (lf 128656685744206)) (node (lf 100616656707719) (lf 120410416439435) (lf 139104597409980) (lf 100616656707719))) (node (node (lf 92919001325703) (lf 3288719401) (lf 6510288969) (lf 3342675)) (node (lf 12013707411) (lf 1396146674501828646) (lf 15705358563) (lf 133050571571216)) (node (lf 121506572181645) (lf 1441222253529727024) (lf 132506990739632) (lf 1835104)) (node (lf 15637749927) (lf 13758980237) (lf 3326211) (lf 15637749927))) (node (node (lf 11476885643) (lf 132503030800529) (lf 120410684874907) (lf 3162467)) (node (lf 1677910035) (lf 101717107974297) (lf 62129454243881) (lf 102265050841116)) (node (lf 2214830097) (lf 6912794631) (lf 134706483585203) (lf 2214830097)) (node (lf 102816082665643) (lf 6510207049) (lf 3522847) (lf 102816082665643))) (node (node (lf 3154239499) (lf 11289920813158069854226) (lf 68725987057693) (lf 3457393)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 130307900137643) (lf 126456051843126)) (node (lf 123156108116112) (lf 15638143177) (lf 134706416484532) (lf 123156108116112)) (node (lf 3288702989) (lf 6107586579) (lf 3162419) (lf 3288702989)))) (node (node (node (lf 11208302727) (lf 1360113478899384334) (lf 14832836821) (lf 3227973)) (node (lf 720655664502898824) (lf 12148170901) (lf 6510288929) (lf 3539327)) (node (lf 120409073868947) (lf 139100906021045) (lf 139104396091597) (lf 138552290541646)) (node (lf 1035923583082487942) (lf 1053955576194228362) (lf 3129472) (lf 1035923583082487942))) (node (node (lf 900812294652502150) (lf 3288702993) (lf 123709622493337) (lf 3490135)) (node (lf 14161207443) (lf 12416639155) (lf 56631493189671) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 630857) (lf 132506990739632) (lf 138553901154406)) (node (lf 15637881001) (lf 1695823) (lf 3514795) (lf 15637881001))) (node (node (lf 86321394720907) (lf 1080961229026295952) (lf 990912328639266970) (lf 3178857)) (node (lf 3691175955) (lf 1531963) (lf 132506789404841) (lf 126454307012636)) (node (lf 270361) (lf 127007486173319) (lf 133605898215603) (lf 270361)) (node (lf 102816082649227) (lf 7583948817) (lf 3260709) (lf 102816082649227))) (node (node (lf 5301985295) (lf 133603213615283) (lf 139103322218715) (lf 3277173)) (node (lf 1269787) (lf 846779546229620890) (lf 129207784521898) (lf 138550679928886)) (node (lf 1482921) (lf 50033081294923) (lf 1892535) (lf 1482921)) (node (lf 12684992683) (lf 133605361361107) (lf 3506487) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 133055538421906) (lf 3440955)) (node (lf 113809185431687) (lf 1089971177462849682) (lf 121510733389981) (lf 3187075)) (node (lf 3959644179) (lf 4094124061) (lf 68726792478765) (lf 128655343566906)) (node (lf 56628003282983) (lf 12175256455500821782538) (lf 14020102025498824900668) (lf 56628003282983))) (node (node (lf 11208417415) (lf 792729753094504590) (lf 5570617367) (lf 3342663)) (node (lf 1204243) (lf 12685058197) (lf 15101296800) (lf 102264245534736)) (node (lf 981886983818403978) (lf 139100905906333) (lf 1135039063399170220) (lf 133055537627226)) (node (lf 7046766631) (lf 7315497035) (lf 1056881) (lf 7046766631))) (node (node (lf 2885902347) (lf 91882494582086001678942224) (lf 50033349713947) (lf 3490139)) (node (lf 1220629) (lf 1515577) (lf 15638257831) (lf 126454038577176)) (node (lf 1812127759) (lf 14228750536) (lf 1666395641519816786) (lf 133057014022256)) (node (lf 58827831877675) (lf 13893189830) (lf 3490077) (lf 58827831877675))) (node (node (lf 918828891648401546) (lf 63225878454323) (lf 68725987057755) (lf 3457387)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 131957033337000) (lf 138548935098396)) (node (lf 6509830173) (lf 5973286983) (lf 1675403390463148084) (lf 6509830173)) (node (lf 1053937981860438154) (lf 7584096273) (lf 3244331) (lf 1053937981860438154)))) (node (node (node (lf 1105927) (lf 1433647) (lf 7852466261) (lf 3350935)) (node (lf 783705509597364358) (lf 7852171315) (lf 139103322218701) (lf 3416479)) (node (lf 6107389979) (lf 68723570860061) (lf 13429788191944845393964) (lf 119860592590926)) (node (lf 100617059377319) (lf 129206509478091) (lf 139104664395965) (lf 100617059377319))) (node (node (lf 84122371432583) (lf 96218677297294) (lf 188021991850006) (lf 3457359)) (node (lf 3422773267) (lf 31339772796967) (lf 63229100089443) (lf 126453501706256)) (node (lf 103914654638235) (lf 4094107681) (lf 13577380161132188991536) (lf 128657893703776)) (node (lf 11879653543) (lf 7315628109) (lf 3227907) (lf 11879653543))) (node (node (lf 10403045515) (lf 132503030849705) (lf 1558295504352788506) (lf 3375457)) (node (lf 954862087250813074) (lf 3825639449) (lf 1044962122311188646) (lf 1245208)) (node (lf 157231907782670) (lf 6912860231) (lf 16443662563) (lf 138554706460786)) (node (lf 10994520702001000833034) (lf 113813011087502) (lf 3440927) (lf 10994520702001000833034))) (node (node (lf 1140973575) (lf 63225610002451) (lf 68725718605853) (lf 3342701)) (node (lf 1253401) (lf 103916399648923) (lf 1630362445917470762) (lf 113261912113206)) (node (lf 123705863905425) (lf 14564270279) (lf 134706483601589) (lf 123705863905425)) (node (lf 4094009387) (lf 63228026200147) (lf 3457327) (lf 4094009387)))) (node (node (node (lf 2617434119) (lf 25841409253391) (lf 14832804051) (lf 3522881)) (node (lf 97317584773263) (lf 7852236853) (lf 139103053652125) (lf 3441023)) (node (lf 102814874558603) (lf 8389107757) (lf 132507057873069) (lf 131955220676686)) (node (lf 100617059360903) (lf 129206509461643) (lf 139104597278908) (lf 100617059360903))) (node (node (lf 110511187370119) (lf 3288719377) (lf 6510288921) (lf 3408215)) (node (lf 14161191059) (lf 1396146674501828630) (lf 16242229475) (lf 1179664)) (node (lf 121508719730837) (lf 1441222253529727008) (lf 132506990739632) (lf 138553498501216)) (node (lf 12416589993) (lf 15906611405) (lf 3350935) (lf 12416589993))) (node (node (lf 13624369291) (lf 797232803100295312) (lf 120960977617098) (lf 3342691)) (node (lf 1677910023) (lf 101717107875993) (lf 1621353597059530792) (lf 113260167282716)) (node (lf 270365) (lf 12027736546106405347334) (lf 16309313747) (lf 270365)) (node (lf 129204361732267) (lf 5302198289) (lf 3178789) (lf 129204361732267))) (node (node (lf 5301723147) (lf 11289920815357093109778) (lf 105180088500219139439820828) (lf 3482023)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 129758144512202) (lf 128655075131446)) (node (lf 368681) (lf 14564270217) (lf 138554908508340) (lf 368681)) (node (lf 7315267629) (lf 7718199315) (lf 3277107) (lf 7315267629)))) (node (node (node (lf 13355786375) (lf 1360112928808026126) (lf 16443449557) (lf 3293509)) (node (lf 792713258540826760) (lf 16443154611) (lf 12987084341976316444704) (lf 83572547584016)) (node (lf 120409073868939) (lf 103916399599773) (lf 139104396091565) (lf 123159932829786)) (node (lf 1035927981128999046) (lf 1053962173263995018) (lf 8658067569) (lf 1035927981128999046))) (node (node (lf 1138699) (lf 7583703085) (lf 123709622395033) (lf 3539287)) (node (lf 12013756563) (lf 12416639143) (lf 1612345848116297798) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 1990771) (lf 131957099724906)) (node (lf 8560118009301034123400) (lf 5302214671) (lf 3547567) (lf 8560118009301034123400))) (node (node (lf 112709673787531) (lf 1080961228892078224) (lf 120410617757850) (lf 3309929)) (node (lf 188435) (lf 33539064487979) (lf 132506789159081) (lf 128653330300956)) (node (lf 6509830169) (lf 126457663258823) (lf 1099011914909499570) (lf 6509830169)) (node (lf 129205167055019) (lf 7584096333) (lf 3309861) (lf 129205167055019))) (node (node (lf 81605370723237347941498886) (lf 102816619585683) (lf 123709890977949) (lf 3309941)) (node (lf 1946378259) (lf 102816283967642) (lf 1941613) (lf 113262180548666)) (node (lf 1482925) (lf 58829979639883) (lf 16242229430) (lf 1482925)) (node (lf 11611234445) (lf 120410819158163) (lf 3522871) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 5973385299) (lf 3473723)) (node (lf 113811198713999) (lf 1089973376486105234) (lf 139103053766813) (lf 3219847)) (node (lf 6107127827) (lf 8389107771) (lf 68727060930637) (lf 131953878499386)) (node (lf 56628540203047) (lf 12175328513094859710474) (lf 14020102025498824769596) (lf 56628540203047))) (node (node (lf 13355901063) (lf 96768768688294) (lf 188022394601542) (lf 3162443)) (node (lf 1812127763) (lf 16443220149) (lf 15101264032) (lf 113259361976336)) (node (lf 981886983751221386) (lf 851282596235411612) (lf 1974385) (lf 1785946)) (node (lf 3825606697) (lf 761933) (lf 1056865) (lf 3825606697))) (node (node (lf 5033385995) (lf 97318524526737) (lf 1558296054712647754) (lf 3539291)) (node (lf 86321931657363) (lf 3825655861) (lf 128108608413863) (lf 128653061865496)) (node (lf 157232310468630) (lf 1630279) (lf 1666395641519816754) (lf 1966192)) (node (lf 58827831894059) (lf 113813011087502) (lf 3522845) (lf 58827831894059))) (node (node (lf 918828892453707914) (lf 63225475784723) (lf 53332555816989) (lf 3178861)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 1925227) (lf 131953073193006)) (node (lf 88521223381137) (lf 7047028807) (lf 1675407238955171892) (lf 88521223381137)) (node (lf 1053944578930204810) (lf 12396716463577138528272) (lf 3309867) (lf 1053944578930204810)))) (node (node (node (lf 1543626759) (lf 26941189349415) (lf 5973385237) (lf 3375425)) (node (lf 927820697673220230) (lf 4094107701) (lf 123709890863261) (lf 3359103)) (node (lf 85232590957988797898440714) (lf 4094074909) (lf 13429788193594314162220) (lf 123159127523406)) (node (lf 96218610196615) (lf 129207314784459) (lf 139104127525053) (lf 96218610196615))) (node (node (lf 92918464454791) (lf 1450033) (lf 1777753) (lf 3490127)) (node (lf 5570256915) (lf 31339772796951) (lf 194620672491619) (lf 128652524994576)) (node (lf 103914386186389) (lf 3825606689) (lf 132507057856689) (lf 131956428636256)) (node (lf 12416524455) (lf 14832738507) (lf 3260675) (lf 12416524455))) (node (node (lf 11476787339) (lf 132503030849681) (lf 121510733439179) (lf 3490145)) (node (lf 954862087519248530) (lf 3825541145) (lf 1908841) (lf 138548666662936)) (node (lf 1318945) (lf 5302181895) (lf 16443662547) (lf 2064508)) (node (lf 10994736874783114616842) (lf 6510207053) (lf 3473695) (lf 10994736874783114616842))) (node (node (lf 3154255887) (lf 63225878437907) (lf 68725987057749) (lf 3285391)) (node (lf 31337759301653) (lf 103916399583387) (lf 1630362445917274154) (lf 119858981978166)) (node (lf 88521156264080) (lf 15638012103) (lf 139104664330421) (lf 88521156264080)) (node (lf 7315234859) (lf 63227623530515) (lf 3522863) (lf 7315234859)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 16443416787) (lf 3547567)) (node (lf 97317584773257) (lf 12416622771) (lf 6510321753) (lf 3473791)) (node (lf 120407060603019) (lf 8389107741) (lf 139104127639757) (lf 133054732320846)) (node (lf 127005875364007) (lf 129207314768011) (lf 139104060407996) (lf 127005875364007))) (node (node (lf 110511187435657) (lf 7583703087) (lf 53332287332377) (lf 3424599)) (node (lf 10403111059) (lf 1396146674501730326) (lf 16242262243) (lf 138548129792016)) (node (lf 121508719730829) (lf 1441222253529661472) (lf 16175169712) (lf 131956831289446)) (node (lf 11879653513) (lf 15906480269) (lf 3449251) (lf 11879653513))) (node (node (lf 13624500363) (lf 1080961229026328744) (lf 120960977617050) (lf 3424615)) (node (lf 204823) (lf 101717040857256) (lf 1621357445551554600) (lf 119857237147676)) (node (lf 6509830173) (lf 127007486189767) (lf 16309313715) (lf 6509830173)) (node (lf 102815948431499) (lf 7584096335) (lf 3195173) (lf 102815948431499))) (node (node (lf 3154239495) (lf 102816619602099) (lf 123709890978005) (lf 3391859)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 129758144512170) (lf 131953610063926)) (node (lf 160532187676712) (lf 15638012041) (lf 1990887) (lf 160532187676712)) (node (lf 7315365933) (lf 63228026183699) (lf 3309875) (lf 7315365933)))) (node (node (node (lf 10134610055) (lf 97318524510375) (lf 16443482325) (lf 3342661)) (node (lf 792721505079378060) (lf 12685090997) (lf 15101296856) (lf 85771570872336)) (node (lf 837755303000948874) (lf 139100906021037) (lf 1135039063399416012) (lf 126458467762266)) (node (lf 1384489) (lf 1053962173398212746) (lf 8658067553) (lf 1384489))) (node (node (lf 1812062219) (lf 3288670225) (lf 119311240331416) (lf 3359067)) (node (lf 14161240211) (lf 12282388647) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 8117414157133615939724) (lf 1679561) (lf 64329148555315) (lf 133056611369066)) (node (lf 1400875) (lf 5302181903) (lf 3383707) (lf 1400875))) (node (node (lf 95118293082253) (lf 1466419) (lf 1810525) (lf 3342697)) (node (lf 3691175943) (lf 33539064487963) (lf 131957033582792) (lf 131951865233436)) (node (lf 270353) (lf 113263121064070) (lf 2007157) (lf 270353)) (node (lf 129204361715851) (lf 6510190609) (lf 3326245) (lf 129204361715851))) (node (node (lf 96216999387275) (lf 133603213631667) (lf 139103053766869) (lf 3342709)) (node (lf 3959660571) (lf 1548349) (lf 68727060930667) (lf 119859250413626)) (node (lf 12081004712) (lf 50033081278475) (lf 2072701) (lf 12081004712)) (node (lf 15906218155) (lf 133605361344659) (lf 3211577) (lf 15906218155))))) (node (node (node (node (lf 1204363) (lf 15906349229) (lf 6241820755) (lf 3506491)) (node (lf 113811198697611) (lf 1482805) (lf 139103322218709) (lf 3375485)) (node (lf 3959644171) (lf 68723570860085) (lf 68727060930605) (lf 1523770)) (node (lf 56628003266567) (lf 12175328519691929477130) (lf 14020102025498287898684) (lf 56628003266567))) (node (node (lf 13356032135) (lf 96768768688270) (lf 188022394601494) (lf 3244363)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 123709823844512) (lf 119856431841296)) (node (lf 85837127663781805736280084) (lf 1135011022027194524) (lf 7584194665) (lf 138553095848026)) (node (lf 7046832169) (lf 893005) (lf 3162371) (lf 7046832169))) (node (node (lf 11476770955) (lf 132503030849709) (lf 1558296054712647706) (lf 3342685)) (node (lf 99516071190675) (lf 3825655849) (lf 15504007335) (lf 131951596797976)) (node (lf 157232310468622) (lf 5302198343) (lf 1666395641519685682) (lf 138554572243056)) (node (lf 58827026554891) (lf 13893189774) (lf 3359007) (lf 58827026554891))) (node (node (lf 1171471) (lf 32439284424723) (lf 68725718605909) (lf 3244397)) (node (lf 83573018345606) (lf 1414162721943142426) (lf 58830516477995) (lf 1425454)) (node (lf 123705863938201) (lf 729161) (lf 139104664576213) (lf 123705863938201)) (node (lf 1417261) (lf 1728595) (lf 3359023) (lf 1417261)))) (node (node (node (lf 2617368583) (lf 26941189349391) (lf 7852499029) (lf 3408193)) (node (lf 1187857) (lf 3825639445) (lf 139103322218653) (lf 3383707)) (node (lf 102814874558611) (lf 8389107765) (lf 139104396091627) (lf 126457662455886)) (node (lf 127005338443943) (lf 129207314800843) (lf 139104597410012) (lf 127005338443943))) (node (node (lf 110510650499207) (lf 3288719405) (lf 6510288981) (lf 3244369)) (node (lf 10403094675) (lf 31339772698647) (lf 133606435250403) (lf 131951059927056)) (node (lf 121508719763613) (lf 1441184869865881632) (lf 16175169768) (lf 133055940280416)) (node (lf 11342766217) (lf 15906480331) (lf 3293443) (lf 11342766217))) (node (node (lf 13624270987) (lf 132503030833297) (lf 121510733373595) (lf 3514795)) (node (lf 1237015) (lf 11511025036863824265240) (lf 62129454243913) (lf 100066027552796)) (node (lf 2214830105) (lf 56630151012359) (lf 16443662515) (lf 2214830105)) (node (lf 10994736881380184383498) (lf 5302231057) (lf 3490079) (lf 10994736881380184383498))) (node (node (lf 5301739535) (lf 11289668611578937106450) (lf 68725987057741) (lf 3375473)) (node (lf 48932092846103) (lf 102816351084699) (lf 1630361895557480490) (lf 123157516910646)) (node (lf 123156108116120) (lf 13490512009) (lf 138554908754100) (lf 123156108116120)) (node (lf 4094042157) (lf 7718264915) (lf 3211569) (lf 4094042157)))) (node (node (node (lf 9597689991) (lf 1360113478899417102) (lf 14295916693) (lf 3178821)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 53332555800609) (lf 3506559)) (node (lf 120409073885339) (lf 103916399665309) (lf 139104127639725) (lf 1687630)) (node (lf 127005338427527) (lf 981897982156300426) (lf 1139544861982818492) (lf 127005338427527))) (node (node (lf 900812294115631238) (lf 62125695688721) (lf 53332287234073) (lf 3473751)) (node (lf 12013723795) (lf 1396146124410372118) (lf 1892455) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 1441222253261226016) (lf 16175136944) (lf 1884262)) (node (lf 15637815465) (lf 1062970472097464460) (lf 3482023) (lf 15637815465))) (node (node (lf 7453250302387237781643) (lf 1080961229026328720) (lf 120960977551514) (lf 3457383)) (node (lf 3691192343) (lf 101716906541208) (lf 132506789404873) (lf 123155772080156)) (node (lf 2214797329) (lf 113812943986823) (lf 16309182643) (lf 2214797329)) (node (lf 129205167038635) (lf 6510206993) (lf 3227941) (lf 129205167038635))) (node (node (lf 5301723143) (lf 102816485367955) (lf 123709890977997) (lf 3424627)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 129758144315562) (lf 1490998)) (node (lf 1417385) (lf 1663051) (lf 1990839) (lf 1417385)) (node (lf 11879686315) (lf 12470512453668838203410) (lf 3424567) (lf 11879686315)))) (node (node (node (lf 11208351879) (lf 97318524510351) (lf 14832803989) (lf 3162439)) (node (lf 792721505079378056) (lf 12416622741) (lf 123709823844512) (lf 95667175669776)) (node (lf 981870491076804746) (lf 139100906021021) (lf 1080994218401956012) (lf 128657491050586)) (node (lf 3288670247) (lf 630859) (lf 1056893) (lf 3288670247))) (node (node (lf 2885804043) (lf 7583703081) (lf 1794139) (lf 3391835)) (node (lf 14161436819) (lf 12282290327) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 1745097) (lf 64329148424243) (lf 1917034)) (node (lf 32438747504683) (lf 43435743043599) (lf 3244303) (lf 32438747504683))) (node (node (lf 112710479126669) (lf 32439284441139) (lf 53332555817045) (lf 3359083)) (node (lf 188423) (lf 33539064422427) (lf 131957033582760) (lf 133051376877596)) (node (lf 6509830161) (lf 126457260597382) (lf 68727329415253) (lf 6509830161)) (node (lf 129205167022219) (lf 7584096329) (lf 3162407) (lf 129205167022219))) (node (node (lf 113809185431691) (lf 133602945163411) (lf 121510733455517) (lf 3252619)) (node (lf 6107144219) (lf 4094124085) (lf 62129722712141) (lf 123157785346106)) (node (lf 1368103) (lf 58829174300683) (lf 68727329366109) (lf 1368103)) (node (lf 12685025453) (lf 119860996235410) (lf 3359035) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a7e12082350d3d 0x1cc43a7c3d50e2d 0x1a3c2e347518e8a 0xf1a3a9c60d0b8f) (w 0x1a3c3064755809a 0x1d663a983348eaf 0x5843adc10b0289 0xf1a3aec7250e0e)) (q (w 0x16ec309475f810a 0x1d8608586fe8c27 0x16623b1c68f0bcd 0x1a323b2c5bd0d1a) (w 0x1d9e2cc864b0d1e 0x176a2ffc68f0bfd 0x1da60ba861b0c92 0x16dc32b476b8676))) (q (q (w 0x179a3b6c4bf0caf 0xe3c22945e78eae 0x1dc602583c68edf 0x17423b9c39108ae) (w 0x76c11545d18b76 0x1dde1f186b28eeb 0xbca3bcc01f0791 0x8d419b477b84fa)) (q (w 0x1dfe34b85988efb 0x17323c0c5cf0b72 0x1d6a2e6c5eb0ce6 0xd141e4478381c2) (w 0x42c0a3478580ce 0x85a3c4c1610f0f 0x574354478b838a 0xa04004478d82c2)))) (q (q (q (w 0x174c34185f08f1f 0xcc22f8c17504e2 0x143c2974331860a 0x1e4e28784f28f23) (w 0x1d4e19a87530291 0x3c23cac31f05e9 0x193c326479785a6 0x18ae339862a8c9b)) (q (w 0x17da316c64f0c59 0x1a2c30045b58b6a 0x43c08980088bef 0x1a4e34985988c03) (w 0x10e41a1848b0945 0xd0a3ccc4a50876 0x115a3cdc48b090e 0x128a3cec4810712))) (q (q (w 0x16dc2f5479f88f2 0x48c00381208f43 0x48e2dc85f88243 0x172c31ac6810c69) (w 0x16d42e547a38852 0x173c09182b68f4b 0x1e9e05a80e88247 0x16642f586730d29)) (q (w 0x17b23d4c2190bd7 0x18ec10c85ed8b76 0x1eb624083428f57 0x173a3d7c68b0d11) (w 0x1a142ea45b98b72 0xcea2fec1750bfa 0x16cc2ee47b18c2e 0xa3c3b445b382ea))))) (q (q (q (q (w 0x76c27b428f8676 0x1da6345863e8bbb 0x169439847b38c66 0x107c09980cc8f6b) (w 0xeb41a140cd8546 0x522099c4a30786 0x65411547b78f46 0xf1c1af80550f73)) (q (w 0x1b8a3ddc0870792 0x1a323dec3050606 0x1a362cc83350eae 0x17f41674757862a) (w 0x17f6255872a859f 0x21c3dfc1d9044d 0x8642e681488f83 0x1c0407e86d88b9b))) (q (q (w 0x1a5e32786968f87 0x1e040a445cf8b9e 0x1f1e1b885368f8b 0x1c6a2dbc5b70ce1) (w 0x19c636b873308d6 0xf2232fc68f0cbd 0x8cc19b435986b2 0x19de34086768d1f)) (q (w 0x6e429b46038c06 0x1f2e01283c88f93 0x1f3614a829d05e9 0x174c3e7c6830b4d) (w 0x71c3e8c1750002 0x1a2c33a47d38382 0x1f560e2821a8ceb 0xda3ebc12d01e1)))) (q (q (q (w 0xddc274403786e6 0x85c2f383348fb3 0x16a42d380008bcf 0x16a61c883c68b4f) (w 0x7923edc0270791 0x1a2c2f447dd83ee 0x1f7e3ed822a8bd3 0x1f7611587dd0451)) (q (w 0x1b9a164c2c90d95 0x18223f0c707038a 0x61425f45bb8b76 0x14402984f88c13) (w 0x13402784f88fc7 0x1f9e1f187128fcb 0x163a3f4c50f09e9 0x143c2c747eb8aba))) (q (q (w 0x15dc2bc84b28fdb 0x1eb623e87ac8fdf 0x1faa3f8c41b0ae1 0x11523f5c54309f6) (w 0x19cc33147f38232 0x163a302c6050cc7 0x89a339c595054a 0x89a3fac1fd0406)) (q (w 0x89a3fbc1f903fe 0x9a417147f98356 0x13b430282e48ff7 0x1ff634586608c0b) (w 0xb823ffc4150801 0x135c29748018b76 0x17a62f486609007 0x1892330c41d0b29)))))) (q (q (q (q (q (w 0xe0c30b86258d06 0xe3c22d48058676 0x1b9411986ae900f 0x202610582350dcb) (w 0x161a34fc69f0dc9 0x104c24e46e589fa 0x1a0432a480b8822 0x1a0623b83428cab)) (q (w 0xd0a406c47708a5 0x9c1e2480f8832 0x5ec12d4811803e 0x14d40db84e09027) (w 0x11d434048158a5e 0x9640bb82568d03 0x96633184ec84af 0x16f62de86870b0d))) (q (q (w 0xcec00087cf0c2d 0x97c13387d08c2f 0x162c152857284cf 0xd0421e84a48ae7) (w 0x9f417d458b867a 0x14e611685388f9f 0x163a40bc2fd0b29 0x104422948198836)) (q (w 0x20761c783c29037 0x115240fc4790b25 0x512410c45b075a 0x1324259482381aa) (w 0x209634585c88993 0x1a423b3c7670935 0x166422288278ed2 0x20ae2ce84631053)))) (q (q (q (w 0xdf61bc837d0c2d 0x115422980530731 0x167c18a8332905b 0x20c61d98520905f) (w 0x16f622285bd0c79 0x18fa31ec4fd09d1 0x11243ad863f904a 0xeec22448258216)) (q (w 0x10ec21c83428777 0xdec07f84489067 0x20de07e8144906b 0x1dc23fcc7f90455) (w 0x173c0a3477180a6 0x182c31445cf8b32 0x20e600083850b62 0xbda41dc7810289))) (q (q (w 0x1e94159483d85fa 0x20fe03787c48f4b 0x1d9a3d1c7a30289 0x1a5c31c484188ba) (w 0x210e21486978b32 0x1662422c7810eb5 0x118c3b348478d22 0x1a2434586909093)) (q (w 0x187630e833a8d13 0xf1a345c0e11085 0x193c31c469180fe 0x166434485868c73) (w 0x21360b584a49097 0xb9c427c5bb0d31 0x18542fd48518b32 0x166415986990bf7))))) (q (q (q (q (w 0xf1c01083c290a7 0x1664344858290ab 0x215e0a684a28d13 0x21661e1885506bd) (w 0xcea42dc0e10289 0x38421346198c32 0xd0c1c5885890bb 0x20361c6880c90bf)) (q (w 0x12ea430c10b0891 0x186c19d48638a4e 0x186e34a85988677 0x12ec25f81a309a9) (w 0x190e32786428347 0x166234ac11b08b5 0x384159484f909e 0x13cc02a839690cb))) (q (q (w 0x213c171486789ea 0x21a6243858e909f 0x209e2cc8827088d 0x21ae25184190949) (w 0x782436c4cd0a61 0x51a437c2e903f2 0x10742b9487180de 0x1d5e2cf87568ae7)) (q (w 0x22d7c5af0001 0x16ac00045b18b62 0x62d680008b57 0x5d22d6c5d302e9) (w 0x175c0ba45d38baa 0x175e2ec81748bab 0x16620bac5db02e9 0x193c2e145998d32)))) (q (q (q (w 0x171630a85c48b87 0x187a2ecc6830ca1 0x1a0c2ef45db8d06 0x178634185e08bbf) (w 0x16aa2e9c6850ba5 0x19fc2ea45ab8cfe 0x185633f86188bab 0x175a000c66d0001)) (q (w 0x192431045d78cda 0x16be32485ae8c33 0x16c219dc6490675 0x167c19845b18c16) (w 0x182e00187ba8663 0xf0230fc59d1091 0x18ac225842b0286 0x1a4c30d87690c6a))) (q (q (w 0x138429b4621908e 0x1926290820302ee 0xc0c199464f902a 0x19b63b488468ca3) (w 0x78a33fc37b1051 0x7e40f1405180a2 0x1832341c2fb05ea 0x16bc2fa46858eca)) (q (w 0x1eee1c488588d33 0x2052414c0ff10b5 0x13c1cd48498a32 0x1482439c3c90786) (w 0x21d629785370406 0x21a42c982070a3d 0x37c06d85b090d3 0x16ca43cc14910ef))))))) (q (q (q (q (q (q (w 0xddc1e3487b8626 0x21fe235883490fb 0x1234440c1690945 0x221602681e29107) (w 0x18c2443c685066d 0x19c0a348898b62 0x22360e1876a9117 0x165426c81ff04a5)) (q (w 0x223e28c852f0a6a 0x109c07c83e708a9 0x16e431c80d51046 0x1a1419948918efe) (w 0xc1af83c88d0b 0x22561cd8893809e 0x164a29fc53f0b09 0x7c0044897882a))) (q (q (w 0x226e17e86849133 0x109427486630c6d 0xfbc1bd834b0956 0x1dc442a8008913b) (w 0x14143b5445188a2 0x188c1a945058a0e 0x3e422a45078b62 0x1dae07c885a8c47)) (q (w 0x111a44fc34b0975 0x1652450c0ff08d6 0xa942b848a3854a 0x13ca152c58f0b2a) (w 0x124c1a148a5875a 0x124e2ca84918922 0x229e29a81ff0b29 0x2062454c5b30cd5)))) (q (q (q (w 0x22ae15288198832 0x1422456c10b0895 0xdb429745098cce 0x22c61898174915f) (w 0xe62459c4af09e5 0xab413748b5875e 0x22e61d88098916f 0x22ee1d583a109d1)) (q (w 0x22f62c9855105e9 0x219a45fc11705e9 0x12be25788b3075a 0xbdc459c2970505) (w 0xdc43c848c185f6 0x17ec12e82b29187 0x231e1b8852e918b 0x77c464c11305ed))) (q (q (w 0x115c05e84009197 0x11dc1c6880d119b 0x37c215480d8682 0x2346182868c919f) (w 0x1092469c0df06f9 0x135c43a48d58696 0x233422948d7867a 0xa9246cc3af119b)) (q (w 0xe6422b48db8a32 0x100400380bd11bb 0x135c25948df905a 0x2386287879110ce) (w 0xd0a471c5b30cf9 0x73223fc48308fe 0x10aa241c5d50bc6 0x13ca472c3f301b6))))) (q (q (q (q (w 0x188c42d48e78a22 0xc14199462387ce 0x23ae088845491d3 0x1652476c3050669) (w 0xa0a477c517063a 0x23c617982f70176 0x17862d685e10395 0x150e34986770a85)) (q (w 0x2352479c1f704a5 0x1a5e34b88f587de 0x164247bc2070b25 0x50422348f98a36) (w 0xf0c1b5885891f7 0x23fe1c488cc91fb 0x17ba480c1fd03c1 0x22121c2430ba6))) (q (q (w 0x18941c245d380fe 0xe441e143858f62 0x18961a088fe8bdf 0x109c212801506a5) (w 0x1d563aa84f89207 0xd541e149058726 0x239e1c588e6920f 0x1dbc22b80bd08a1)) (q (w 0x8fc2d94451871e 0x3840a4476f8476 0x17c614485f09213 0x158a485c3450975) (w 0xf22486c33b0cf6 0xeb4407490f80ce 0x102e205890c901f 0xe4c1e349118526)))) (q (q (q (w 0x161c48885809227 0xff408c845a8b03 0x24561d7852e9223 0x230c48bc8190685) (w 0xebc32449198a1e 0x245648a88748c93 0xbea324c6491029 0x143c29a491b8502)) (q (w 0x247e1758454923b 0x1522490c5f304dd 0xff4475492384ba 0x249617e833491d7) (w 0x216a46dc34111b5 0xd0428f49278f02 0x24ae1ab83c89253 0x112a496c3ef084d))) (q (q (w 0xf1c1bb892f87de 0x24ce1f784249263 0x10aa49ac78f05e9 0x21ca49bc4450f66) (w 0xbf4346493986d6 0xdac46188729277 0x16ec172493d867a 0x250605f8400927f)) (q (w 0x18a4a1c2030b21 0x40422343b18762 0x251e1f186a0928b 0xa3a4a4c1d905ed) (w 0x6940f883a9081a 0x1a82094c129024e 0x1bba0f8c6eb07b2 0xbea147c6f507aa)))))) (q (q (q (q (q (w 0x251c37a43a983b6 0xa442c2440d8dde 0x16b24a3c30f0666 0x16ba4a5c22f0462) (w 0xd0a4a6c1050212 0x1432244c48d0912 0xb2c199494f874e 0x8c40ba495185fe)) (q (w 0xa5c17d4953845e 0x45c17b495585ee 0x2566040822892af 0x89a4adc1db05ed) (w 0x21c1e5495d848e 0x258620883fe92bf 0x258e3fc819b0455 0x20e24b2c2970b25))) (q (q (w 0x9c11548398082 0x132629d84c892cf 0x2f622b80bd08a5 0x15ea3dbc0d50f6d) (w 0x10924b4c4b10ab6 0xe5a3d9c44b0f66 0xe5e27c84f5075e 0x45c18f88bd08a9)) (q (w 0xa0417a48bd890a 0x220e441883292d7 0x8a24b6c5a50efd 0x6c40cd496f810a) (w 0x25ce0c7822492e3 0x25d617b80bb05e5 0x4e409d820500c5 0x25de07f8146840b)))) (q (q (q (w 0x11524bcc3550685 0x804030497b8f5a 0x25f614d828280c3 0x14d24bfc5d50c4d) (w 0x17b410b4981848e 0x261631e87329307 0x224c3c297064d 0x140c2c14989816e)) (q (w 0x26361ec86a89317 0x23024c7c1eb0fa1 0x64c3ee499183b2 0x13e448084f29327) (w 0x17a62f484ec9203 0x26560c381830fa1 0x151a301c6030a8d 0x17b410a49978cea))) (q (q (w 0x266e10385229333 0x15a4cec23311d9 0x104c22b4057837a 0x10024cfc6950802) (w 0xdb41e449a18826 0x225c4bd49a390ea 0xb8223ec33f08fa 0xd7a183c25f060e)) (q (w 0xdac1af489786da 0x13d41d784f8934b 0x1e403686a4934f 0x17ae2f5821a9353) (w 0x1ea24d5c0790f89 0xa3c37547a9830a 0x26b628984f4851f 0xbda4d7c34b0781))))) (q (q (q (q (w 0x266e4d384f51336 0xc14400c8010b31 0x26ce2d785e49363 0x12c44c41cb8396) (w 0x25d444cc227044a 0x10742b849b585ee 0x26de2ca841d8b22 0xbca4dcc0bf08b5)) (q (w 0x1fbc15c84f5040e 0x1fbc1cb42b983ae 0x26f614e82f29377 0x6b60d981ad0449) (w 0xc7428b841d11dd 0x145e18e88f0883b 0x15c2477c41307fd 0x23dc2c746618cc2))) (q (q (w 0x8ac0e987dc91ef 0x270628d8980937f 0x270e0e887f705ed 0x15ba14ac2951379) (w 0xf5c3f3456f8cc2 0x118c23286e28cc3 0x14c628785308fcf 0xe624dec3d50d5d)) (q (w 0x1aca410c45b1042 0x11c439349c587ae 0x1d123f3c7e70daa 0xd2c37549c78eee) (w 0x272e25586f09393 0xbca4e6c3b30a3d 0x76c1cb49cf8632 0x27460ed84f8872f)))) (q (q (q (w 0x1cb24b4c57512d1 0x1a924c6c70d131a 0x19864c68661137a 0x164a338c7e70ce1) (w 0xa843f3c591139a 0x26f60c68958931b 0x9240c680810445 0x740118228939b)) (q (w 0x27560e989ac93a7 0x255a4ebc03501e5 0x29c45b4957863e 0x228c3f648b78512) (w 0x92c29b48a38a1e 0x276e1bd844893b3 0x138a4eec11708a9 0xf417244e386e2))) (q (q (w 0x7143b185ff042e 0x1d8e0e284ea8bff 0x1db6255876d0c35 0x1cc24efc2070a69) (w 0x8924f0c6cb0866 0x12924f1c229009a 0xcf44d149e59066 0xcf41cd83c69347)) (q (w 0x27a623d84a293cf 0x1baa4f5c48d13c9 0x1c42d849ed80f2 0x15b41a149ef8c3a) (w 0xec602483b093e3 0x1b92476c59f11d9 0x74c4ae46e58b36 0x10760bd841c92bb)))))))) (q (q (q (q (q (q (q (w 0x251a3ddc33d0f75 0x167c4ce49478b3e 0x26460038990933b 0x2342470c33d11c1) (w 0x167c4d848d18b3e 0x27ce181868c9363 0x1ea4fac1fd0a3d 0xe6a4fbc5ab0b7e)) (q (w 0x4724fcc053089e 0x14da08ec003000a 0xe3c3af49fb849a 0x27fe22e845493fb) (w 0xf1a500c4ab0979 0x13144b84a03871e 0xf5c35a44c5804e 0x7f40f24a058e32))) (q (q (w 0x1482503c4f100aa 0x5fc1144a09867a 0xd2c39c4a0b80ce 0x15e40cc4a0d8e32) (w 0x28242704a0f82f2 0x28464f3835e9413 0x1aca509c055078d 0xf5c38b4a1587b2)) (q (w 0x285e40784a287af 0x13d4279805503c1 0x286604487ca83c3 0x286e27a89a70a45) (w 0x215250ec37b09dd 0x146c29a4a1f871e 0x288e05a811e9443 0x26a512c3b500c9)))) (q (q (q (w 0x12c0464a27810a 0x28ae05a82f49453 0x1272028c05105e9 0x146c2ca4a2d8f8e) (w 0x28c626d8536945f 0x15be28d856f11f1 0x2247cc4790b29 0x76c27a4a3392ea)) (q (w 0x28de13a817c946b 0x47a2f0c1eb0bc1 0x28e64ba82f700a6 0xf1a51dc0d51259) (w 0x26e417a4a3d843e 0x177437949b98232 0x26d22eec4fb09fa 0x2243ef4a3f83b6))) (q (q (w 0x1a561ca86948fbf 0x28da520c24d044d 0x290e17d82f70636 0x291618b827505e1) (w 0xbc2523c0810455 0x1dbc30e4a49821e 0x26360bd898c9497 0x15c2526c43d0939)) (q (w 0x15c63f389b71252 0x8aa494c44f1471 0x44c5224a4f8326 0x294613d82f2948b) (w 0x26da529c7e50ee9 0x13d252ac5710406 0x14da52bca1b0406 0x27fa504c5351412))))) (q (q (q (q (w 0x13450949ff87ce 0x296626c8536809b 0x5f252dc1191131 0xbd252ec295035a) (w 0x18b41e04a5f8632 0x180c1734a618efe 0x115c22980f907ce 0x298e0e889748c07)) (q (w 0x1e1c532c0fd0da9 0x17a43c54a67828e 0x71430245e9838a 0x1e2e255871c8c0b) (w 0x29a6386837b0e35 0x2092532c10b14c9 0x3fc3684a6b86f6 0x29be06a86ba94db))) (q (q (w 0x29c607080d50d71 0x1cda4ccc9990b31 0x1272539c6f7030a 0x166c30d4a75891e) (w 0x29e603c83c094ef 0x38415a4a7b8696 0x85401f898e94fb 0x3840914a7f8432)) (q (w 0x142e285852a9503 0x148a541c2350669 0x168c3a243b5876a 0x2640da8254950b) (w 0x5643614a87813a 0x2a2e20d843c9513 0x8a2546c45d0279 0x1b40a34a8f831a)))) (q (q (q (w 0x21ee187887a9523 0x1872549c1db12ad 0x13e254ac46f08da 0x3c0c44a97872a) (w 0xbd20c4c215042e 0xf544024a9984ee 0xf7c231846f08da 0xcd430787af0dca)) (q (w 0x183e0338a0288db 0x6262d685df0311 0xd622efc3910d21 0x19c43e46918106) (w 0x2a6e0ee8226900b 0x13aa3dfc07d0f7d 0x21c1134a9d8cc6 0x2a861c780bc953f))) (q (q (w 0x224551c1930451 0x2a9e08385a6954b 0x1662284c5d50a11 0x59c25145d5927e) (w 0x2aa60b08684927f 0x2602555c38b09ed 0xe3427b45138a26 0x220c252438d8a22)) (q (w 0x220e033822889ef 0x23fe1a0847711fd 0xadc033817f0445 0x135e26b85368447) (w 0x14c2556c0dd0b4d 0x20cc250453189b2 0x2ac62c68534955f 0xd0a4b8c01f12e1)))))) (q (q (q (q (q (w 0x123c49f4ab39462 0x2ad62328944927f 0x89a204c4090ac9 0x9a4427456580ce) (w 0x2ae611a88d0956f 0x1d561c787551201 0x12f425f836509a9 0x1f1c1d983429577)) (q (w 0x40c5534abd8a6a 0x2ab255fc5ad154f 0x118c2c24aad81b2 0x20060e288009583) (w 0x10262a284090a91 0x1764256c67d095a 0x16ba2ecc5ad0b66 0x852561c07500e2))) (q (q (w 0x10422541bf837e 0x12b632984ac958b 0x7d4295836909a5 0x106455e41ef83de) (w 0x194e24784a289a7 0x16945544abd82d2 0x17fc23684ec9553 0x183432f81c509fa)) (q (w 0x16941828235066a 0x17fe0e282e088db 0x197e150829d0b21 0x13aa563c4ab0a91) (w 0x89216dc2db129e 0x62c4a7c9e303ca 0x2b2e0db87909593 0xf12454c8a90a19)))) (q (q (q (w 0x200c2494acd86ee 0x211c3fe84ee8927 0x2a9a568c4ab159f 0x86c0a387c50026) (w 0x1e843bf85b900f2 0x197455d4ad38c36 0x2b5e03c878695ab 0x1e6a56ccac312a5)) (q (w 0x1fc424e48e191c2 0x13b256ec81f15b7 0x5ac2514805900a 0x9ce34c827295bf) (w 0x1a663a684630e49 0xc9a464c1d91191 0x2b8617a82fb03f2 0x4362d585c10219))) (q (q (w 0x17061a5876d0e7d 0x8a2571c0530789 0x16e44b64ae58112 0x2ba611486e695cf) (w 0x8b4033817f0422 0x9ce055827295d7 0xcda4c1c9830b31 0x216a11ec2c7047a)) (q (w 0x1fe23d2c0e10f4a 0x1b43a94aed810e 0x2bbe16285ac8ea7 0x76c17b898705f5) (w 0x291e0ed8a46930f 0xf441e6842f0c2d 0x2bce044822a95e3 0x1aca3a9c2330ea5))))) (q (q (q (q (w 0xf8c3a24af587ae 0x2be6116868c95ef 0x1a3e3b2860d0d1d 0x89a57dc59b0e59) (w 0x1bda57ec1d1048a 0x75c4d64aff8592 0x2c0603c8148935b 0x2c0e124818b0451)) (q (w 0x2aaa582c2350d19 0x108422345158a2a 0xc640be44218c86 0x1d44f74aab863a) (w 0x25dc1fa8405073e 0xd9c2e884470892 0x211c2cc87670ed2 0x5f24f7c0ff08ca))) (q (q (w 0x1d22583c24f04a2 0x20ea4f7c6e113de 0x10863b3877f0842 0x20ec31c8441084d) (w 0x185a220c77f0ece 0xd2c3b643db87b6 0x1441794b09830a 0x2c2e4018a7280a3)) (q (w 0x22d602a84f11169 0x17063a485c10e6d 0x2c3636e83150e8d 0x1992587c04b023d) (w 0x25d408f4b118b4e 0x42c2104b1385ee 0x2c5e07e883a962b 0x28ba58cc8790c39)))) (q (q (q (w 0x83c3c34a2f8646 0x1dfc46885d50b72 0x260a58dc10b060a 0x260e573814705be) (w 0x185a573c0e10dd9 0x16e44bb4b1d820a 0x108408283da963f 0xd4a1edc42f0862)) (q (w 0xe7c224435386c6 0x112623088470ed2 0x47a590c05d0279 0x2c32591c003000a) (w 0x297a592c3330efa 0x5f2593c17d146e 0x140924b298536 0x42c37441258006))) (q (q (w 0x2cb602f81389657 0x3c2590c3231641 0x18bc1f240c98192 0x1f8439f43e58c2a) (w 0x5842d289828c5f 0x2cbe181869c9307 0x2b4a598c289059d 0x16e44a5814705be)) (q (w 0x5842d2896d1306 0x2a524c1c2ff00f2 0xda44864ad387a2 0x2cce1288a58921b) (w 0x2259ac2511461 0x167c58d4b37821e 0x2c162d18b049673 0x12fa59dc1630ead))))))) (q (q (q (q (q (q (w 0x13f43894b3d8696 0xb142d947138e22 0x2d060b189f2967f 0x2d025a1c4850b29) (w 0x7fc51045a58b4a 0xddc22e84589443 0xf6e1ed876688b3 0x20d25a0c3e90c2d)) (q (w 0x23ec4964b4588ca 0xe0422548fb87de 0x7dc0be43818212 0x1c5a5a4c1b7168f) (w 0x2d1436845c18b82 0x3f40a347038e06 0x5540af869c9697 0x16842ce874682bf))) (q (q (w 0x1d1e3c387088b43 0x1b5a5a6c155106d 0xe540044b4f82a2 0x10cc06a8440872b) (w 0x1c4e38987188883 0x4dc09e841f0195 0x4f61c78900826f 0x56c420815b1121)) (q (w 0x143c0f0441f8866 0xbd423e894083c3 0x10ce08b848513ba 0x1c9a23ec7470e4d) (w 0x1a8a3a3c7090216 0x51403686a70216 0x16404e48418292 0x24063a787449123)))) (q (q (q (w 0x1f9a4a0c1df09f1 0xa6c14249439286 0x1b4407f86fc96a3 0x2d56013819896a7) (w 0x1b525abc3d50e21 0x27e25acc8370eb6 0x82451249f9875a 0x82610483b4944b)) (q (w 0x28aa1dac29d1319 0x168c3be40b7816e 0x21a624388688efb 0x13da2b7c17b0add) (w 0x5743a944f782ca 0x5ce0b981ee8ea7 0xbda0f7c31f0865 0x167456044339252))) (q (q (w 0x159e2b388689253 0x2372434c04f133d 0x208420084130682 0x23760fe817c8827) (w 0x78a4c6c17f0581 0x13f43954a2b83ee 0x21a600388689583 0x10f256ec47915b9)) (q (w 0xb025adc4a510d6 0x25da507c297141e 0x1c8c36f806d02a2 0x11dc4f247238d62) (w 0x24e45ad447795be 0x286a49cc58b094a 0x28543a24a1b840e 0x2d7e13d800896bb))))) (q (q (q (q (w 0x1c5a490c0011241 0x3f44114b618792 0x1b8406a8b1696c7 0x14da58bc6cb0e0e) (w 0x2d3c3544b65912e 0x277c504415f82be 0x277e07e82e28d53 0x25ec532430b8616)) (q (w 0x7440be4b4f81f2 0x2da60c589e296cf 0x85254dc07d1535 0x28441e44b6b846a) (w 0x2db617e82f09423 0x2242489c07f1225 0xc74593489180fa 0x7545934b6f85ee))) (q (q (w 0x2d7c17a41d596de 0xd42488b20964f 0x16403f8099150e 0x77454b4a8782ca) (w 0x76c13d82fa952f 0x2dbe24284549643 0x3c25b8c31f164d 0x278a01bc0f5006e)) (q (w 0x1ea07ac68d045a 0x18742df83d107c2 0x3406d85b10b56 0x1fc1bb805680f7) (w 0x12ac38b863d09d6 0x1cfc02c84fd07aa 0xbf437088cb138e 0x211c5828b3b0ffa)))) (q (q (q (w 0x1cdc3a685770e92 0x238a02bc745046a 0x12ac27584090a02 0x6f40ef87490e7e) (w 0xbdc146825d04fa 0x19d417e877d05ea 0x211c582860d0ffa 0x15f40ea819d0eca)) (q (w 0x1d14373873700ae 0x2c1417e8b2680af 0x15e3a286e700ae 0x1c5c1f189130d65) (w 0x1d34236873f07aa 0xb344ca8a7e83bf 0x1c5c54386cb01a2 0x1d743c3807900ea))) (q (q (w 0xec3a286e7046a 0x1c9438382ff0602 0x1dfc2dc83e30d66 0x1b8458285990bda) (w 0x1df411a87070b4a 0x1b9c3a287650c1a 0x115c1c8874e87c3 0x169437083e1090a)) (q (w 0x1c1c3a286e7046a 0x1d14373873703be 0x142a0efc0570e0e 0x5d410a84d10fc2) (w 0x1c456189950cd2 0x28c08587870892 0x16e43b2866f1572 0xc042cc85ed0efe)))))) (q (q (q (q (q (w 0x8d43838b0505fe 0x18bc56843e18dce 0xf5438b838f0e7e 0x2f447583770e92) (w 0x1d341f08725090a 0x8d42d28ab90dc2 0x77c00487070dce 0x15e39b874500ae)) (q (w 0x8b40ea8b3b0e99 0x1c5c03e87c10ff2 0x1d141f183d50d66 0x5f20efc05703b2) (w 0x1acc03e87f915fa 0x1b8452281d907c6 0x15c0ec874503be 0x161c11f850483bf))) (q (q (w 0x1d342028b3b062a 0xddc1438a5f088a 0x2bf458183c702fa 0xf7c38b86b3010a) (w 0x11943b383d507c6 0x1dfc32187650d0e 0x1d241f7844487c3 0x2141e3857706ee)) (q (w 0xf8c1ea86b30e2e 0x1b845b8874d08c6 0x2413d874507c2 0x5f21f0c77f0c86) (w 0x38c14382c10316 0xb0c20f86cb059e 0x1a34199823b047e 0x2c9c17d82fd03a2)))) (q (q (q (w 0x1d9430683e10e4a 0x2413d87450552 0x292a0efc05703be 0x213c1ef84050512) (w 0x2ad419987670892 0xc0c23285a50202 0x1dfc32187650c1a 0x112422f807a87c3)) (q (w 0x1d740858787162a 0x1dfc2dc803b0416 0x77c02b87070e4a 0xf8e04385a880f7) (w 0x1d143a7807b00ae 0x11b624286e080f7 0xfbc060827f0e91 0xf1c1bb844b07ce))) (q (q (w 0x33c3658067018a 0x1d74220810b0f0e 0x190c2dc807b0012 0x1c941f086e10efe) (w 0x1d3c3a281df0e0e 0x15dc3a4427f8e8a 0xd140bf876d07c3 0x280c1e4873f0fba)) (q (w 0x1cdc57b86b3010a 0x9fc0ef807b00ae 0xf6a02bc7450e9e 0x1c94232883b01be) (w 0x1d14089811b0dc2 0x1ee02b803b01f2 0x37c06d845f0c2d 0x1c94224875d162a))))) (q (q (q (q (w 0x1dfc2dc803b01f2 0x2cc20efc70707be 0x2aa413fc23b047e 0x208c18185a5109e) (w 0x16e40ef81150dc2 0x1ec38380f90efe 0x1ee154874500ae 0x1b8439284650841)) (q (w 0x2407c810f0232 0x9c208ac05700f6 0x175442883ef05fe 0x16c4020803f0896) (w 0x117c19d861d0bea 0x1d74210878701be 0x11241ef85b90c86 0x1c1c05180f90efe))) (q (q (w 0x243a282a90e4a 0x77e08a805700f6 0x2aa442780eb04fd 0x1b841818b170b4a) (w 0x4540ef81110e0e 0x1d14154807b0012 0x1c5a02bc05701f2 0x1ee03380791406)) (q (w 0x290202bc16100ad 0x1f34507411580fa 0x9c61f78ac683bf 0xd0a13fcb210011) (w 0x92c5b4433b9092 0x1fa40fc856e87b7 0xebc40a41e183c2 0x141643983c3067a)))) (q (q (q (w 0x142e125818b0449 0x89a2d2c949164d 0xa6c4b245bf95f2 0x19a618182e48537) (w 0x2b123f0c8af0785 0x12ac50e48cb87de 0x2246126889091c7 0x86c475c2c31319)) (q (w 0xbec17e81bd0666 0x244e003827b164e 0x85c3a681e10c5d 0x1c1c3738233133a) (w 0x25961f98b409293 0xa340c181eb059d 0x1a3410c821701aa 0x1b4119868f0f8a))) (q (q (w 0x60e2cc85ed0552 0x10ac347c7850e2d 0x1dfc31c89ab0f8a 0x2641b788928f0b) (w 0x263603f83c70792 0xf441bc842f0f61 0x263438b8a7b0d2e 0x1e1406d80df0b4e)) (q (w 0xfbc22086cb02ca 0x1dfc31687490076 0x1acc39b89ef00b2 0x240b087250306) (w 0x1c5a0c1c6e70e6e 0x267c1bb839114f6 0x1b9c3bf862d0012 0x1b44a443798e6e))))))))) (q (q (q (q (q (q (q (q (w 0xfa42a349498dce 0xe7c30e829104c6 0x29ec1e88879059e 0x1a4c33b862d01aa) (w 0x1dfc2dc8b0100f2 0x1a341f4c1a5045e 0x177c38b89831552 0xde438389490d66)) (q (w 0x1d942cc860d0bda 0xec0b080570552 0x12cc39b86e70012 0x60e2bb81830e92) (w 0x91c3468a3716d9 0x7641ed87c1045a 0x76408a86b307ae 0x190c498437982c2))) (q (q (w 0x1d2400480870efe 0x1cfa1ebc7070216 0x45454d81bd11c6 0x1ff443886b3049a) (w 0x1c5c3bf88470b72 0xde4383810b07ae 0x240b087370e4a 0xde63a480570306)) (q (w 0x19742d3800f10f1 0xd2c0d188e50cb2 0x16e425585c107a2 0x1a4c32a877f0c72) (w 0x1c5c3a4873f0e6e 0x12cc1bc8a9707c6 0x2401d81610a4a 0x60e2bb80570306)))) (q (q (q (w 0x108406781431225 0x1d341f784630f0a 0x27bc0c1800716e2 0x17b43b2860d02c2) (w 0xde637387490b32 0x279c1e388490735 0x1d34033871703c2 0x1c1c58d878915ae)) (q (w 0x1c943bf85b906f2 0x60c003816100ae 0x244a1bcc4b30dce 0x78c36580e300f6) (w 0x2c9c17d81f9083e 0x60c003816104f6 0x17b43b2860d06f2 0x85a03dc6e70b32))) (q (q (w 0xf0c03388970a72 0x1d8c1bb84fb078e 0x1cfc31784ab15a2 0x1c1c3a487370dce) (w 0x17b42598007027a 0x4f642387fd0b32 0x2aa4346810707d1 0x1c5c03c8983028e)) (q (w 0x16e403d8707027a 0x58402b82a90efe 0x1d2439b86e70306 0x233a03dc57706f2) (w 0x9bc2f9800106a2 0x19dc1c085490516 0x1a4c2a186390c86 0x9fc39f84ab0efe))))) (q (q (q (q (w 0x61f782a905b2 0x190c3c480671261 0x1c1c4b6810b0b72 0x28c00387370002) (w 0x1c943a4807b0306 0x1884469842a8003 0x1a5c1e8834b085e 0x1c5c3bf863907de)) (q (w 0x28c39b87490002 0x62bb87250306 0xb0203dc1b304b5 0x1044200413d853a) (w 0x64c04487dc8307 0x9be0ac86bc83f3 0x8a411581b316cd 0xd4608b813e8517))) (q (q (w 0xde6003811b133d 0x94a1ebc34111b1 0xe441bc43e983b6 0x107e18a86e486f3) (w 0x1bd2210ca3909f1 0x80403241f183e2 0x13b2100c099013e 0x7dc1f4453989fa)) (q (w 0x14d427a852f036e 0x151e0ec896287d3 0x219a2e0c8b305f5 0x166c3a245f38a1e) (w 0x5740a9869c8ec7 0x1e1608584468d3b 0x1c323c4ca050e65 0x56436047dd82c2)))) (q (q (q (w 0x233e0a986d490f3 0x17aa469c1590d6d 0x276c35645eb830a 0x244e0b484a491b3) (w 0x1cb2469c15311a5 0xdec31e49319582 0x1a960ae86a49293 0x1b5a4c1c5890a5d)) (q (w 0x8a24c6c16102a6 0x2bfc19b499d849a 0x271e2cf874c933f 0x2d9a371c1530dc5) (w 0x232449a49e384f2 0xbdc4f182f4926b 0x25660cb895893c7 0x23264648b371269))) (q (q (w 0x22498c9310e65 0xbf44da493583b2 0x1cca4f7c333045a 0xcda2d0c5a115f6) (w 0x58439849ef93de 0x283e0b086ee940b 0x21fa522cb1f0efd 0x2252336c59f0cda)) (q (w 0x21fe29a8859075e 0x1e8a525c5d10289 0x18e421447a381aa 0x6143d5842894f7) (w 0xd2c21540d781ae 0x2a1e00f819a8f57 0x25c61128971044d 0x29b60a2875b14d9)))))) (q (q (q (q (q (w 0x108255ac06f0291 0x13dc36f442183b6 0x10d421b861c9583 0x128c26984a4886b) (w 0x2b16059813e886f 0x39a521c1171485 0x185a073c003000e 0x852203c407015a)) (q (w 0x6844c74ac78342 0x85c05280430026 0x17b40a481470432 0x622009c28d0ba2) (w 0x4c19a4189958e 0x52a009c613066e 0x27ac251498f8f02 0x2b1e0ae86b093d7))) (q (q (w 0x58439781531581 0x5343294ac1958e 0x2b040ac86c8958f 0xe61b980389583) (w 0x2a0a56bc1c510a1 0x64c3ba4af7862a 0xb5e3e682d695f3 0x2257dc16d0945)) (q (w 0x21fa580caf3010e 0x2e44104a319462 0x28dc17d4b178232 0x2c7e1f788269637) (w 0x164a590c6391265 0x18fc2254b27853a 0x2c46588850c8c7f 0x28924aec95d02f9)))) (q (q (q (w 0x2cc61e3809b0092 0x1642513c24d144d 0x1fa451084b30a96 0x23ce4e388f304a6) (w 0xc6406788250e0d 0x197c063859101ee 0x12cc0be80090a96 0x22410f816d0fd2)) (q (w 0x123c22e88f31382 0x14d439284a5029a 0xddc29784db06ea 0x14141e183c9009e) (w 0x1e6c4018479115e 0x271c54287b5093a 0x152e2ad8748818f 0x1b2a32fc3e707de))) (q (q (w 0x30c07680cf01ee 0xcbc093842b0586 0x190430985c50c6a 0xc0c08089450c8a) (w 0x534247845d0dc2 0xdbc1a28725094a 0x21cc1b68537045a 0x12743cd848b08f2)) (q (w 0x30e54287b5138e 0x1bdc30385b91051 0xc0c080857705c6 0x197c12e86e10e92) (w 0x53424780c307de 0xd542588725094a 0x1e6c245847910e6 0x30e3da89c7093a))))) (q (q (q (q (w 0x25d4076c771023d 0x30c383810185ee 0x143c2c68589091e 0x271c24e8479018e) (w 0x279a08fca850f6a 0x47c02681e3043e 0x143c439836d0a6e 0x122c3cd80c70a36)) (q (w 0x1ed4542849d08f2 0x28f40f140c7938e 0x1360fb804d0736 0x284a08fc9c70916) (w 0x2bea093c1e3110a 0x31c21d89c708f2 0x1c1c18f835083ef 0x5e400280cb0bd2))) (q (q (w 0x271c37382530116 0x1152065c067045a 0xc840048111158a 0x32c125808902fa) (w 0x11e421d81f70e7e 0x13ec19f83c90f8e 0xe441bb836b103a 0xdc4297851b0762)) (q (w 0x1ed40638a85138e 0xdac54283c3127a 0x5b2065c0c7138e 0x1ed425188330256) (w 0x25ec3d6841b0b26 0x31c1c483430822 0x1b9a088c9c70196 0x2f4004412b8456)))) (q (q (q (w 0x1ed423c88550ee6 0x1b2a05ec9c70222 0x223c41981118f6e 0x19c063842d010e) (w 0x271c3cd84a3029a 0x4420fbc7b50196 0x534033842d0872 0x59c03085348223)) (q (w 0xd0c21e8519076e 0x31c0fb81110f36 0xf1c1e1834510b2 0x32c4e3879b0946) (w 0x2252030ca850f6a 0x246454241119092 0x18406389c70716 0x271c542811103ef))) (q (q (w 0x44603080bd0196 0x1702129c32102d9 0xcbe4e385930af2 0x1c1c1f7810b0f65) (w 0x1d221a8c53b065e 0xd141a883558aea 0x15402780530792 0x7dc1cd8725000e)) (q (w 0x10b41a0841b0832 0x1841bb80bd018e 0x223c4e340558222 0x19cc0be40bd950a) (w 0x136405e824703ef 0x203c1d785350a5e 0x271c542843d1066 0x44403080cb018e))))))) (q (q (q (q (q (q (w 0x10f202ac0550f6a 0x245a030c33d0682 0x24c1e440bd9006 0xd0c26b836b018f) (w 0x181451386e68197 0x177c2298a2506ee 0x1e8c365411189f6 0x2d3c0888873068a)) (q (w 0x164c17e83190e0e 0x32c19f841b0822 0x1cfc05e851b02fa 0x2ccc01c80611232) (w 0x10b44e38691150a 0x5ac0b4814d093a 0xe2030c0550946 0xc9408e811102f2))) (q (q (w 0x1540b581690e0e 0xbf439f88190a36 0x25ec07c841b0b26 0x128c47e88930736) (w 0xcfc1a0891900c2 0x2a144e3849d0822 0xb41288b308073 0xc64004817d0106)) (q (w 0x146c1cd80390fe6 0x206444989190b26 0xcfc1a0841b0822 0x271c47e805502d2) (w 0x184251849d150a 0xdac06387c6805b 0x1274542802d087a 0xb602a84a302d6)))) (q (q (q (w 0x1ed201cc01b0791 0x22bc063402d805a 0x30c38340618a6a 0x1294030850f0b12) (w 0x11e402a879b127a 0x10cc4e3802d0f6a 0x14dc08f8093078e 0x143c2c6887306da)) (q (w 0x1e6c49e84a500c2 0x123c245847900aa 0x2a144e3802d0f6a 0x7240e18b10805b) (w 0x186016871680ab 0x24e2ad87ef12d1 0x17ec37b8aff0565 0xd2c53884290c76))) (q (q (w 0x9742ba85770e6e 0x104420d842d0126 0xd0448c80610872 0xd7205ec7b5138e) (w 0x6ac19784cb000a 0x1cdc0de84d90a6e 0xc6444e84ed02fa 0x22ac2c984fb0a36)) (q (w 0x112c07c810b0e0e 0x18dc31986630ed2 0xdec20d833f085a 0xfbc25a873f00c2) (w 0x20b439280bd0e92 0x10641a084111232 0x29c2061c9c7005a 0x1cdc21c892d0af2))))) (q (q (q (q (w 0x10b403080c311ea 0x20b439280bd0e92 0xb420c84111232 0x1861a087b5138e) (w 0x111205ec47911bd 0x13ec3b488ab08ba 0x23d444e83ef0c66 0x1cdc05e872506f6)) (q (w 0x1c5c3da842d138e 0x236a061c73f005a 0xad437b40c78916 0x29c4496863b0bf6) (w 0x1c942bc817f15fe 0xdc41b580bd0996 0x30c1a18833096a 0xb44e380c71232))) (q (q (w 0x1ed43a48061085a 0x271c25b833a817b 0x5f2061c37100c2 0x30c39b84d91442) (w 0x14bc4e385950ce6 0x32e1a580d68187 0x10b406585750e6d 0x2f437b802d0e2e)) (q (w 0x35e03c87168197 0x8b43e34111805a 0x1b2c03083430196 0x32e3da81111066) (w 0x146406585770179 0x32e37389c70186 0x5f42b482530b25 0x32c4fd87c70496)))) (q (q (q (w 0x1464419834306e2 0x271c03080c30a36 0x1863da84a3017a 0x197a061c5750179) (w 0x10a449b863b118a 0x15dc37b8aff14e2 0x1cdc1a589830e4a 0x1cfc1bd80c30962)) (q (w 0x10ec46183710e4a 0x18422e879b08f2 0xb44e380bd0e2e 0x18654287b5085a) (w 0x2f624781690941 0x30e28c850f1059 0x1b82065c47911c1 0x59c370411181fe))) (q (q (w 0x5244bb80d50d96 0x1cda08fc14d0f6a 0x12bc26684a9113e 0x143c06587910be6) (w 0x172c32a848b005a 0x127423c8725023e 0x18454287b5094a 0x20d437040cb938e)) (q (w 0x17243b480cb0e7e 0x11e42478725023e 0x1ed4252849d08ba 0x26d2065c9c700c2) (w 0x26c3838a25008e 0x163439f872514d6 0x11e43cd80d506ea 0x14dc29a891d08ba)))))) (q (q (q (q (q (w 0x5ac126849d0d96 0x1bc37386b3017a 0x534065806700f2 0x1844e387b5094a) (w 0xddc1e04047950a 0x2f61f7844680c3 0xb601680470e2d 0xfbc21540478f8a)) (q (w 0x11344fc80c08197 0x94e0338046823f 0xc965ac8a6d0df9 0x137a197c3490975) (w 0x564411433b836e 0xd7631c842a86a3 0x18e41b7c02d0efd 0xdd60a986d286e3))) (q (q (w 0x1c8a1c5c235110d 0x1dfc41385b907de 0x265c42343b7805a 0x112c1c08b1c8823) (w 0xd1c3b4846908ce 0x1884423867f069a 0x10aa1a3c3ef06f6 0x52e225814b077e)) (q (w 0x2cb212cc2590c35 0x3943cb434d891a 0x118c24d40318062 0x10662dc836e877f) (w 0x10e6067841b828a 0x1d9a21eca8f0dcd 0x5ec12a4447805a 0x166c344425582f2)))) (q (q (q (w 0x2a1c112444d89fa 0xe244bc4453844e 0xa0a234c3c70792 0x10ec426448b817e) (w 0x12be56f879b0953 0x1d921c5c5a30715 0x123c25044bb805a 0x13660cb8af289af)) (q (w 0x27aa2e0c1db0fd1 0xaac55d416782ce 0x9661bd82588557 0x171618d831702f9) (w 0x177e1f7837b0895 0x17a637686eb0de6 0xeb642c83ad1129 0x2a420280410c2d))) (q (q (w 0x190c224894510c2 0x1dfc2dc8147001a 0x1d9c1b380fd1076 0x18ce1cf83828c0b) (w 0xfc00681c30fa1 0x16e441d814705ca 0x18de42385f70efe 0x190621784310c39)) (q (w 0x12d62ba84b50995 0x212a265c34b1085 0xdac4074575860a 0x1a261e383c90cbf) (w 0xf24251865f0949 0x12ac2a1465f878e 0x1dce0a986dc8e47 0x221a3c8c2bd05f5))))) (q (q (q (q (w 0xed42b84797845a 0x1e8e0168846876b 0x12923d9c1530ead 0x1a2625180850d12) (w 0x285a345c02d0d15 0x166221dc4a50876 0x1b823dac02d0026 0x1b9c3da87b782a6)) (q (w 0x1a2403384f7045a 0x1c1221dc43b078e 0x7ba344c7210216 0x15cc22a41ef917a) (w 0x153e2a7854d05ea 0x15ce103858d1061 0x186a2c6c0e1056d 0x13bc3318705805a))) (q (q (w 0x206612386e68f8f 0x2142400c02d1001 0x166c3bf481d84d2 0x209612589728b37) (w 0xff42a783a90125 0x10141fb40938232 0x158a418c4290856 0xc142ba8583081e)) (q (w 0x51a2b1c7650d0e 0xb141638301157e 0x221c34685d101ba 0x210e01685990f8a) (w 0x2ab417182ff0b59 0x2a9c577484b8286 0x99c425883b10a6 0x99e01685990b76)))) (q (q (q (w 0x7761c981dd09f1 0xb1c039807704cd 0xcd419b88430602 0x210e01687650c1a) (w 0x275a019c03301ed 0x2b2c48e484b82ca 0x221618f8b42909b 0x76c11381ab0ee9)) (q (w 0x224e05d8b0e911f 0x173244ac22d0a61 0x91c0be45cd80da 0x9d42858225113b) (w 0x21e60b08878913f 0x109a2fec5fd0e51 0x1a4c31a876713fe 0x32e1a580ca915f))) (q (q (w 0x22f604d81fb03c5 0xdba461c1d9113d 0x2c3419a48c594f6 0x53404b878c91c3) (w 0x23ce20b8400812f 0x14da3c0c7810f0d 0x24ac42f44c5898a 0x23d6564817c90bf)) (q (w 0x1de247ec0f90271 0x164a0ccc19916aa 0x120431247799516 0x245e1768a5a8c4b) (w 0x145a49bc24b14b1 0x28b41a1451782f6 0x27d428b851e927b 0x26c015816e928b)))))))) (q (q (q (q (q (q (q (w 0x20c495416f813a 0x25e65b7898c92d3 0x22fa0c8c1910331 0xd042b34199863e) (w 0x22fe0a78b628acf 0x23a2240c48111b5 0x168c54148db8b3e 0xefe2ce83be91d3)) (q (w 0xf5a1a6c1690699 0x168c57b43b38766 0x16760038b1687af 0x147221dc16b0875) (w 0x56c220451d928a 0x110601688e082b7 0xcd22d1c1651121 0x171c3068891805a))) (q (q (w 0x76c11348e18292 0x15d62cf8574928b 0x21a2049c2810125 0x1d640a3459f8236) (w 0x148610385208eb3 0x2a3a2a7c54f0ab5 0x3843d5455b8112 0xf400782728f57)) (q (w 0x216c53e8865061a 0x17442fd83331212 0x8b444148698c26 0xc26184898a9107) (w 0x112c22280f91519 0x1861a5806092f7 0x5f24c1c7e5111d 0x260c1cb429b8536)))) (q (q (q (w 0x148e29188669307 0x144429a8b490a5d 0xc7c4644511934e 0x299c5a9814690cf) (w 0x14003808c9193 0x1cac4988258811b 0x16862d0871b0e1a 0x1812139c28904e5)) (q (w 0x14442f9460588ca 0x1b4418a87088a23 0x92c44e46d18f7a 0x1ef6580822a8e13) (w 0x227622b89a108b5 0x13e21c2c39f0709 0x207246ec4f311ba 0x384378481d805a))) (q (q (w 0x109c212885d1392 0x126e569849a884b 0xb8402181e90905 0xd9c09442e385c6) (w 0x120e18f88d28253 0x203a498ca250b29 0x1d7c2528adf0952 0x24cc077842a8ebf)) (q (w 0x12bc46940ef87de 0x2cba407c69d091e 0x224c179498b80de 0x29945a9489385ee) (w 0x268618186d2932f 0x16e437588710d41 0x269e41d877f01c2 0x1a824e3c1c50ba9))))) (q (q (q (q (w 0x57435349c982ba 0x27ae59586ec93af 0x4a298c24b0a61 0xb440486af02ba) (w 0x23a6474874493f3 0x2b6a4fdc0e10ded 0x40247bc8f702f6 0x123c23c81fd063a)) (q (w 0xc740bd89b711ee 0xc740bd89b68203 0x234c4bb86da82f7 0xedc4ed84af00f2) (w 0x1dfc2dc87a30ed2 0x1fd43738725005a 0xbdc02580f908ba 0x10740bd81fd1626))) (q (q (w 0xc7447b848f08f2 0x1c2c58f8714876f 0x7f417b80f9076e 0x117418e802d02f6) (w 0x15dc08088f708f2 0x5ee27184a48203 0x16b20fec2a1164d 0xb14163894b037e)) (q (w 0xe7c1d384e8837f 0x6a40d084bc874f 0x10764e586f2876f 0x1352271c02d0b31) (w 0x17940e744d58cba 0x1b6e3c783a88bcb 0x17ca38ac4a90d01 0x185a2f9c50f114a)))) (q (q (q (w 0xfac50e8043069e 0xf041d3836107ea 0xdec33f84ab13b6 0x190c30d86630c56) (w 0x574357434f8efe 0x5740b3869a8c2f 0x1a743c686af82b2 0x11840a18b188feb)) (q (w 0x10ac24b84310212 0xfbc499844b088a 0x149c3ec83c4888b 0x27a224bc17f1402) (w 0x5a4435452782d2 0x2296266890a8fb3 0x2be2456c3ef1159 0x11ec34e48f78112))) (q (q (w 0x45c34e88869217 0xb4161828b0f9a 0xb02145c229045a 0x272e0c982751432) (w 0xf2c17780250581 0x2bcc0448577113a 0x13f439c4a138326 0x295439f84ed15a2)) (q (w 0x6f401682c105d2 0x186c3318a190af2 0x272c0be824b0e8a 0x8a457981d1005a) (w 0x64c2bb88f70112 0xa2c50983770e92 0xa2e2bb80890326 0xe8c0fa897f0705)))))) (q (q (q (q (q (w 0x62418886d892ff 0x6844bf84eb0956 0x17b410b89990082 0xa3430d86630b32) (w 0x16c431486328343 0xbcc12e854907e6 0x6840de84e7038e 0xbf444388470cea)) (q (w 0x1b400941a18d1a 0x684273c6b10623 0x248a0d0c69d0b32 0x6f43e982f307e6) (w 0x195c2558ad1076e 0x18a642386750c36 0x16642738a910d56 0x1a3417e8887051a))) (q (q (w 0x3e408b869d0342 0x18a427341a1887e 0x6f40f181e70312 0x1a3414682fd05ee) (w 0x17b437382a9110e 0x8120c4c02d0b32 0x1a7423d845511e6 0xe240c4814d0f1a)) (q (w 0xaa40d0889d06ee 0xdbc2dc800b005a 0x15dc14586e70af2 0x21b425e41898772) (w 0x2b44274820d09f6 0x1aac255885506ee 0x8b440482330d62 0x186c33186570312)))) (q (q (q (w 0xb414586e70af2 0x8cc18841898aee 0x624356815d0343 0xa2c373802d0b32) (w 0x20c5014189943e 0x1cac2fe898483c7 0x60c22a42338e5a 0x8ca0c1c47b093e)) (q (w 0x6f43318a4304a2 0xac568809f0c36 0x60c43c872b0e52 0xb408b889d06ee) (w 0x5340f185790106 0x802119c5771582 0x263446988ff0056 0x20c0a681610466))) (q (q (w 0xe2119c1890aee 0x218c27440398106 0xd44361428b8956 0x198c32b828a893f) (w 0xd44362428b8c36 0x1ac61a886c88c67 0x3e424f86330516 0xb43bf85b905ee)) (q (w 0x28ac45e428b86ee 0xd1424b80288d8b 0x186c33186570516 0x18cc35884ab10aa) (w 0x16e417b80f9093e 0x15dc2bc802d0efe 0x522145cb0505fa 0x1b1c56880d5041e))))) (q (q (q (q (w 0x11043a187350e76 0x20c42a83770516 0x184c3bf85b90072 0xb42bb85790b32) (w 0x5ac37386c50f96 0xe604180390402 0x221c1618a370581 0x2bf450c8249045a)) (q (w 0xb401c81930452 0x192442a40398106 0x60a220c9690517 0x110401c811702d2) (w 0x15dc0f1857911fe 0x5f201cc2330312 0x9d451581838492 0xb0c17e82c105ee))) (q (q (w 0x8b402e88870d1a 0x6c012809f0132 0x20c1e4802d004e 0x1b1441e8b0480bb) (w 0x2bf40c140998dce 0x9d43a280990452 0x92416b41838106 0x60c34182c10452)) (q (w 0xf24013801b004a 0x176041805d02ca 0x227402e89690c91 0x15dc0f18579022e) (w 0xf1a02ec2330312 0x15e422042d78c92 0x1ce418a86d88883 0x127e314873e892f)))) (q (q (q (w 0x1cbc3a58471083d 0x125a238c73d0dbe 0x2c14238828d093e 0x2bcc34386e70e8a) (w 0x60c17782eb0eca 0x8cc01c805d0c9e 0x15dc0f1800b005a 0x6c1ab838906b2)) (q (w 0x140c4808310aa 0xb0c01382c10006 0x29545984039804a 0x149404c82eb136e) (w 0x20545838b308133 0x82c04c87448307 0x8a41748a548133 0x60c04c86e715e6))) (q (q (w 0xe40f78201029a 0x6c01282c104ea 0x78c2bb8357004e 0xb0c42a838906b2) (w 0xc00281890106 0x20c42a83770792 0x9e00180050312 0x2c9401ccaa30dcd)) (q (w 0x16644438613045a 0xb4119805d0882 0xc0f180270106 0xc3456c405d800a) (w 0x292c36e80db028e 0xbdc37380f90efa 0x5bc03281fb15e6 0x221c342822d05fa))))))) (q (q (q (q (q (q (w 0xc0138083131a 0x1dfc2dc805d0c4a 0x15dc01685990c26 0x255c4fa888480cb) (w 0x17431281e300ca 0x1e5c0b740658aee 0x20540f78a25131a 0x20c016806512d2)) (q (w 0x1740018579004e 0x25a444d877880cb 0x1e7c0b5849d029a 0x9c016806508f2) (w 0x10cc498406580ba 0xccc11682fd0136 0x804309814d066e 0x204436289570b32))) (q (q (w 0x189403281930032 0x20c0f1802700ba 0x6242bb8003005a 0xa52013c0050006) (w 0x26b41f4817d09e2 0xcf41ab83c30736 0x12cc01384e10006 0x137c2bc81b90aee)) (q (w 0x27e202ec5790372 0x6f427a84fb0a56 0x19c2f6866f042e 0xf2443985990eca) (w 0xcf41ab86e70d3e 0x137c26e833b0ab6 0x13342bb84b3005a 0x13840db887e80cb)))) (q (q (q (w 0xc2bc806513ce 0x842824099804e 0x9c2bc80650132 0x16640d086b28133) (w 0x2acc435814d0137 0x7c29682c1146e 0xb41e483e9003a 0x17403289ad11ce)) (q (w 0x15dc2bc84b3004e 0x17604c88f70dce 0x23dc373802d0135 0x17602e878d0132) (w 0x26c0a6886b012d 0x6c2708343036e 0x18c02e83570042 0x23dc47389ad0dce))) (q (q (w 0xc01680650132 0x15dc2bc84b3004e 0x18e3fa888680bb 0x196161802d1012) (w 0x2bcc11481d100f5 0x19437380890326 0x1c9407782ce80cb 0x1a343a6828d0626)) (q (w 0x18e415486b302ba 0x18c3a4802d0efe 0x67416082e914aa 0x96c1a2802502f2) (w 0x8a40e883c9045a 0x2240c98af311ee 0x1940138577005a 0x1aac13886ac804b))))) (q (q (q (q (w 0x1ee4eb815d00c7 0x1a9a031c31100c5 0xb403d80630342 0x19d42cc869f0dce) (w 0x15e40168025108e 0x2b042734063804e 0x166434f86e700c6 0x18e2bb802d004a)) (q (w 0x1f6a03dc01d0f95 0x97403d82c1003e 0xb02031c06500c6 0x1e6424140978322) (w 0x1a344cd814d0f1a 0xb417e886f05d6 0x24ba04cc69f0006 0x13e417b837701f2))) (q (q (w 0xddc1d8897a8137 0xf2c00d81ba82df 0x85c033816f11ba 0xfbc04d81bd03ae) (w 0x534560869d13ae 0x1a7c373806500ba 0x17b43bf864304ae 0xaf413a802d0b32)) (q (w 0x12cc01280630132 0x5be01385770af2 0x85c0c1c06d0d65 0x6262cc85ed037a) (w 0x624392809b09cd 0x166434f86e702de 0x264016877f0c86 0x15e4259802500c6)))) (q (q (q (w 0x25a031c0270aee 0x194012806300f6 0x2a4435940258af2 0x16e417e82f701f2) (w 0x1fd4016877f0d1a 0x8b41d7839b09e2 0x1b9c42a85370a5e 0x9402e80270006)) (q (w 0x24ac2bc828a80bb 0x9402e88f70112 0x18c424804c80c7 0x8a4579892b0af2) (w 0x23dc04480270326 0x1c92012c02500ba 0x1b2c013802d02b6 0x28ec365405d8e62))) (q (q (w 0x12e42a440638e4a 0xf40828a7f1242 0x4c14682cd01de 0x8d4582877d06a2) (w 0x1c94365874507de 0x2c15487370e92 0xdbc31c85b905b2 0x19d42cc85ed0c26)) (q (w 0x196013802d108e 0x19404bc1590d95 0x21e2032c5770dce 0x1ada04cc14d0cbe) (w 0x2d6c497816901fe 0x20c42a892b06ee 0x26e01386bf004a 0xd241d2845f07c9)))))) (q (q (q (q (q (w 0x278436089330ece 0x18e432180990136 0x1afc36186c906de 0x20c047802d0772) (w 0x2662928027004a 0x26b427882511635 0x5a41cd8b231662 0x20545ad801b075e)) (q (w 0xc42a892b0792 0x6e0128083004e 0x6c392815b0e61 0x9c01680650132) (w 0x111200dc5770966 0x18e43218933085e 0x1c94398896d0b72 0xd1442a83770e92))) (q (q (w 0x9c01280830792 0x22e410040658aee 0x1940b5885502ce 0x6c01580830006) (w 0x10ec04f401b804a 0x6e2bc801a80cb 0x1341d683411499 0x2bcc00189e700ba)) (q (w 0x64c52385790452 0x9c01280830036 0x28dc16882c0804f 0x2bf401380e5168e) (w 0x64c5798b030452 0x6e01280830036 0x961d8820909e5 0x1b1a013c1a10b31)))) (q (q (q (w 0x208a026c68906a2 0x32202ec6cd0e8e 0x15dc142409985a2 0xc0fc409b8582) (w 0xc04385468193 0x744123822481df 0x2694099415b8326 0x15e443584a9094a)) (q (w 0x2634469814d000a 0xac03241338d3a 0x16c4f240658106 0x2403f843b013a) (w 0x26340a6813300ca 0x204a02dc69d11a6 0x286c27a406582f2 0x4ce03389448107))) (q (q (w 0x14f40b7c67d0ac5 0xc1c27589b10ede 0x16ec53b866309fa 0x626182844d0b32) (w 0xaca0b7c76f02dd 0x97c46d884f0282 0x16642fd8613058a 0x42c2394191860a)) (q (w 0x9a43fd83df0616 0x1dbc0b786470c3a 0xe9418285990b76 0x14aa0b7c1910aea) (w 0x26c40c4853d121a 0x198c2db830709d6 0x103c2cc85bb14ee 0x15d41d28305089a))))) (q (q (q (q (w 0xda4446418989fa 0x14ac16383a50312 0x184c53b85b70662 0xc14226840f0b32) (w 0x1d8c0b784fd0aea 0xc14226840f0a4a 0x1c1c39f84fd0aea 0x1c1c29287630322)) (q (w 0x5140358aa682df 0x254455f406b8292 0x20c52b8a3e8313 0x198c402419183b6) (w 0x221a0d0c61b0f8a 0x10ec26941b9805a 0x6ee0b58adf094a 0x41441d80a90895))) (q (q (w 0x4e20ebc77f0c86 0x3cc425809108fe 0xd62048c165018a 0x743ba41e38112) (w 0x13141e440238046 0x4cc0a341ef8452 0x166434685d1045a 0x7e60bf894e8267)) (q (w 0x52e1f880db0295 0x21ec22682910d09 0x65c52341fb8ede 0x8264b985c48403) (w 0x185413283ed0a91 0x22a433286670b4e 0x7cc0d385290a1a 0x26641b280410022)))) (q (q (q (w 0x16642f68a010436 0x211c33a861b0cae 0x8ce2558acf0746 0x1e8a12bc02d0cfd) (w 0x574468425b8ed2 0x2bfc342425f8482 0x12ac4a44265805a 0x117c23087b0850b)) (q (w 0x1a8403786ea8517 0x1acc03787168567 0x10ac1f7872480df 0xc1e1a28acc85d7) (w 0x1412185c47908a9 0x12fa186c4e106da 0xebc1e14307860e 0x4ce17e81328623))) (q (q (w 0x2842198c02d12ea 0x1dfc2dc814700ce 0x1c00280f90662 0xcc601684b70232) (w 0x1b2c398875f0d65 0x5340a7815502a2 0x43c198814f8dc2 0x15e449386f68663)) (q (w 0x43c0a783310e6e 0x22198c02d01f2 0xbca19dc7710fbe 0x183415b825d124a) (w 0xb42e585c70b6a 0xd2603381488683 0xb417e82530b7d 0xd463f1895a84a7)))))))))) (q (q (q (w 0xedc2f08acd09dd 0x1cfc3b684ab068a 0x2944004803b06a2 0x186c14686570cc6) (w 0x1cdc25988870d1a 0x1ee4116817f0326 0x82c16c82270456 0xb4129877b0e92)) (q (w 0xcc413d82f086a3 0xd4404380890012 0x94c17b42f184a6 0x5fc1a0814484a7) (w 0x8b407c82f10dee 0x1ef412983311132 0x25d2129c2530662 0x8940ae822d1276))) (q (q (w 0x1acc57680890012 0xbc601687f9010a 0x5340ab80f10d95 0xadc2fc85b90692) (w 0x9744c480b101c2 0x21435981ad05f6 0x2419881af02fe 0x1bdc57687f90112)) (w 0x94a058c2f10316 0x1bdc18d814f01c2 0xbec4aa827b02fa 0x55e058833112ea))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69521278232500718107885665),(9,15975456854976208568334),(13,113812004331655),(17,1058448728514551943),(18,76171182131347187381174413),(19,70371898556433),(22,129),(24,6752269527285920596103),(25,65289410679054060817121415),(27,455612715245090992391564951686),(28,824255498362609710),(35,2147663886),(38,10552618593931683364976),(40,8633923006042299809964),(42,2515296122368783587787465577086982),(43,8855473083909187567713),(45,113811735674913),(46,86447494243346119155220512),(48,1504313882884825102),(49,1540350929529626712),(50,131953543487632),(53,14352854951277199802385),(55,13825605647),(61,13892771975),(65,9298240006267967348906),(70,113259563843727),(72,4442382540752707813305318328377487),(73,1094495118525063315),(75,1245217),(76,55315034689386229911437448),(77,56221839838157080735432850),(88,932347938948333737),(91,103366643605651),(94,1558308699163549722),(97,76473450488742895968469198),(99,1139543762806776013),(100,8634008573885799587975),(101,12618090917005437296662),(102,121508719665298),(107,13824811023),(115,10201784459),(118,981898528690495634),(119,8486434621845811880075),(122,6457108099761135124512),(128,1139534413333717165),(134,27202970889757340920266758),(136,10469728283),(138,1085463728873414795),(142,102265051635847),(143,579422739617679909790434885779),(144,119859250954395),(145,1292563332980850710),(146,119859250946183),(147,1053956123936522411),(148,5760432135305116262818064030212122),(149,93469629595694),(153,71031365613888672400408602),(155,465519862336850895076083253388),(158,6973693518111768363158),(165,104584702257691367454228499),(167,113811198804001),(171,932347938948333715),(173,8892172917275381571719),(175,123155772473377),(179,15100780697),(183,1053944575775612983),(185,111234457636801836506128429),(186,222104838832168),(189,1080992018774425760),(193,9664061455),(196,6490688003651870925969340447793158),(200,9298240006267967332527),(204,1139531114798792861),(208,62566634017987515883192342),(209,108816532138533191454097478),(214,101716571013289),(220,3758489632),(221,1085491219147202705),(223,117276946601783268303298598),(229,17531121683048928624328710),(234,9334894775043940892811),(235,576510785048805395),(238,1058470171138973835),(239,467997858884264306003884032134),(240,76473487400253688703828142),(241,127007485976711),(247,8892262988718240293006),(248,1080977172481572918),(251,1139540462862172328),(252,8633913992795529773095),(253,1012673642373863717013515730976),(254,139102986379445),(256,8671010148973494280327),(258,544755278406032920444406988938),(260,69822439794274596136763549),(273,767576023550124882096065527823),(281,21270163236108662985882585866734747686),(286,11806492698165737947153),(289,33851841631294956146851856),(298,131953543487662),(299,481935743771099215),(300,4722852930459380867114),(301,347),(303,68727060520977),(306,100065759166496),(307,146093548989188213653976989702),(311,113259898847265),(312,13651108587333000847410),(313,34456525938062699905761286),(319,71031291808897980798419078),(322,896306371617738378730550288463),(325,1747449987975569480),(327,1080987069697146934),(330,102816753819818),(333,1139531664017686696),(338,1139543762471190740),(341,7302553856236453104770742550421544),(345,927841588460568591),(348,1058448729185902765),(356,10201014327),(359,2103172047373022330904),(363,76171219020333936545431694),(365,60487216347533177735584826015986638892),(369,6368939076971017257972522568499240),(373,1540350927046230038),(387,108206498447123605403295782),(388,114852675792886373519155245),(389,1139534415481421978),(390,72846414757473075492151464),(392,130306021105862),(402,10552519497145680920598),(407,1612345848116297801),(413,932341341542899858),(419,4722929496052166516815),(422,8301958157414907936913),(423,316947410622438424082054242318),(425,12027736552154121953286),(426,1892466),(430,235850747658262),(439,428),(440,343),(442,113260167282721),(444,1089991520239968395),(446,27506161805062804009533446),(448,1558304301049856011),(450,3911088088881111302154),(453,62126165450784),(454,1085496717511073962),(458,1058466322579603590),(459,71032730812578761746538634),(467,199018786078797),(468,1058448728716075162),(473,133056813555917),(474,76473487395749536770498732),(475,1612345298024603689),(477,12765561280205808680975),(479,12987070831177367224352),(491,11806479219253095694365),(493,1085468127255666827),(496,1499250),(497,120410416210059),(515,28110587807869520008265734),(516,112443752373284640605503538),(517,4317051572538923614260),(518,1080987068086222902),(520,576524531696025650),(521,73148646149313139567640714),(524,287),(525,2147696662),(526,8634112154473641828406),(527,14020088508102268911645),(528,71032730812568866141888668),(530,12618608887593540714578),(537,8154375214670621786268),(538,1837521980254421017),(539,132506252083360),(540,10133700634),(541,1013423727491358865),(542,792726452680319022),(547,53332488683552),(548,576514084724908058),(550,563013732679901244),(552,129207382008015),(553,8486322025807343861928),(556,986403777450582091),(564,1040451924674601102),(566,139103053766684),(571,1013430323420274833),(574,86447494243346117275418638),(575,121510733349021),(576,1139543762806726861),(577,1139514622124163105),(580,123709890822301),(581,1089987120515678387),(584,139103053611165),(585,9335137998565105172637),(589,1010265462251925877840346210336),(598,1010270902270495160034423898162),(599,139103321661585),(602,1053969871657287846),(605,413),(612,124807925784691),(613,576517383058481174),(618,1837530227665338408),(619,1139534415279685789),(620,1040445325121503367),(625,432),(635,123705595469969),(642,8892384612299277197510),(643,30830486416546749686562822),(644,33853944816841031007174696),(645,1085468127255675049),(648,76473450479738995181469876),(649,132506923163821),(650,1139539912234213546),(651,9335142475223409205418),(654,73148867591322213893497014),(656,1135037413930401981),(657,623994324019996184319509495980),(659,123709756252305),(664,9335137998015349252265),(668,13356005721448724906026),(671,940873120095320660024565923891),(673,576524531696156754),(677,1099002567986659442),(679,73450582456313818746601626),(685,932341891634372743),(690,96768768688143),(691,9335147007963584798933),(695,1139543762806472877),(696,76473487395749536770457772),(697,130307833176253),(698,68726725247035),(704,7707632599820830025495640416026696),(709,123708816752792),(710,170427993702438),(716,3539072),(717,28723617905),(718,8634062628076712550547),(719,1089991518897430667),(720,623994323983093688972834766890),(721,8892118859784725340299),(722,6936818045462168944774),(723,213856219643910),(724,120410415939723),(725,218254266155014),(726,213308745809960),(727,222652312666118),(728,224851335921670),(729,224853617901608),(730,3449143),(732,3514655),(733,3547451),(734,316950432973831408656149200956),(736,9335137998015013806255),(737,3514653),(738,103916399558813),(739,3383583),(742,1771099121151471960081),(743,70370891874318),(744,3547423),(745,932325396946477190),(746,576493741612023834),(747,220455571390504),(748,7504798597241389314228625806295080),(749,3187015),(750,500184299868763656465291255862),(751,12765664871794136965146),(754,14905446625006609326090),(755,38687840053155602192662542),(756,856725237389638863760793190426),(757,4722830383870988599310),(758,3547439),(759,120410416398475),(760,34456489031063754745643026),(761,76473450479738995382894798),(763,3416379),(765,3547447),(766,8634112177563386011744),(767,11585037196439035723823),(768,102814874558598),(769,544759813427198308464242081834),(770,4722803382065238900765),(772,13208332681418425950255),(773,932355086310826123),(775,129207314800655),(777,3547457),(779,131951059927073),(780,3318087),(781,3473536),(782,224306009833544),(783,563003285842886688),(784,4722776355521014874182),(785,10552528522481978761248),(789,3481935),(790,3514703),(791,128655344123947),(794,3449175),(795,2596413366571885129873384928395282),(796,3514711),(798,13356005721448725102666),(799,1292583126337929242),(800,224306882355276),(801,3514715),(806,3514721),(808,11806492700365767835677),(809,139103321718941),(810,3449191),(811,3481959),(815,123708950970510),(816,131956429406352),(817,3481963),(820,1414162721406165018),(822,563008783400951837),(824,1135030266030686301),(825,139104060407989),(826,3416435),(827,3449203),(831,4722848418613416312911),(832,123709890977992),(833,8633918497494601515146),(834,70372771168288),(837,5906153527),(838,70372771102752),(839,5235073039),(840,127007485730951),(841,3440768),(842,1058466323049701515),(843,4722884453457749278799),(844,138553095626845),(846,10470162465),(850,113259361976353),(852,76171219020333935337275560),(855,123705595396129),(872,138550948626493),(877,73450914353572713774268550),(881,138548935098401),(882,14020088508102268911676),(897,856725236208822016331158773818),(898,424),(900,132503232192687),(905,9298240005716868702286),(906,1013431426891325585),(913,4722888963655520280658),(935,13825351777),(936,16107962574),(937,576493740806553617),(938,8670987648569691291822),(939,68722698223645),(940,4722636725237714206734),(941,1288079525166710806),(942,1288149352678432790),(944,1008908577555570715),(946,3383424),(947,576514084792107040),(948,3416411),(949,157240565096480),(950,4722884455657577693222),(952,13892804747),(953,131951865233441),(954,1058448728514674830),(955,9664602209),(958,1441214006924009504),(959,3506304),(960,576510784042172430),(961,1288079525166899232),(962,1558296054712647739),(963,1288079525166710798),(964,1135030265225281660),(965,8486484121854260568154),(966,15033565217),(967,1094477525801844870),(968,842273747042099354),(969,1139543212648317130),(970,1139513522008596634),(972,139103321718937),(973,139103322218696),(974,1139531116141191322),(975,139103322202272),(976,3481903),(977,416),(978,252231819058216986),(979,100065961238662),(980,4722830383871055749134),(981,1540287702913114167),(982,139103053766856),(983,3416445),(984,213310893555784),(985,8389001245),(986,26391433445390),(987,1277985),(989,126458535731405),(990,932341341542989970),(991,842269899086766219),(992,932347939015483531),(993,1035930179346415643),(994,70370891841550),(995,58830449360938),(996,132503567728809),(998,102816753819802),(999,1094477526070542490),(1000,1918659564040838266886),(1001,32340684347767820887670790),(1002,11142315338119445266446),(1003,467996951341241270804879163528),(1004,123709353599121),(1005,113810661818503),(1006,123159127375905),(1008,1085497266461556937),(1009,129207784136843),(1010,129207784038539),(1011,9335151511563211866284),(1012,1139543212648317098),(1013,111834973357709642949214290),(1014,1139544862318485724),(1015,1859767),(1016,134706416525492),(1017,990912328639144083),(1018,1179681),(1019,103915594293390),(1020,96218677321870),(1021,11585073225236054728730),(1022,3416427),(1023,134706416476306),(1024,481918149437308975),(1025,132506990731465),(1027,1058466323049865370),(1029,15101239507),(1030,1090000317541212365),(1031,1139534415615197217),(1034,132506990723272),(1035,139104060407869),(1036,132503030833198),(1037,990912329109119178),(1038,517946396431958042),(1039,1139544861244612796),(1040,8634062630277010899082),(1041,157232310468633),(1042,1085494515534741673),(1043,576511335945879578),(1044,1288079524898275357),(1045,563003285842837578),(1046,8634067138824709456076),(1047,1441220603993653277),(1048,103375628089504462335557650),(1049,123709622419609),(1050,12765628834750780792861),(1051,1288061931168702486),(1052,32039412254177976394047494),(1053,70370891874326),(1055,576504185160384529),(1056,86446239720610822038487062),(1057,355816809846669344),(1058,576510784042172438),(1062,139104396075177),(1063,576493741612089370),(1064,576493191252230170),(1065,576491542320398358),(1067,15101296673),(1068,126457730384072),(1069,157233854021658),(1070,188022394601527),(1071,8671005659119909716103),(1072,1558296054712582203),(1074,170428060852274),(1075,9335146978822566682758),(1076,1072094763853485874570414260253),(1080,1288072926284955665),(1082,1135039612953886924),(1083,27447713802),(1084,15033630753),(1086,13892698187),(1088,123709823361169),(1089,96218407903247),(1092,186368428949510),(1093,157239759601690),(1095,1058448728514699406),(1096,175925887369248),(1097,8043627195683057139855),(1098,9335137998015349202993),(1099,128108541304966),(1100,792729753094414482),(1102,1089991519904153746),(1103,72844680538322124993282214),(1104,1558314196654506013),(1105,1139543212648267957),(1106,1612416773058781282),(1107,1139543212715376813),(1109,1139543762471190745),(1110,1558308699096301627),(1111,66194370797589734380273686),(1112,1819522973028483112),(1113,1089975025887764626),(1114,130305953980587),(1115,1378133375638200343),(1117,1630361895557636173),(1119,157234122432537),(1120,8929066404872709161106),(1121,72844680538322124993249419),(1122,5906153494),(1123,132506990616777),(1124,10552519497145680920590),(1125,12765664862993681342475),(1126,1089992070801293514),(1127,119857237147681),(1128,68723436552224),(1129,10470228001),(1130,1540287703315791951),(1131,1135039612953878729),(1132,856725234659007280464064102416),(1133,1441220604195176480),(1135,73148646153823889913397452),(1136,270242368068960270),(1137,109412029908202684592807978),(1138,188024206442515),(1140,1441283826180808736),(1141,824256598410469415),(1142,1441220604195110944),(1143,121510666330258),(1144,8929070911221921120426),(1146,70729023460508926341406892),(1148,1139540463198101692),(1149,104584701487576381735501857),(1150,8117288054694178029595),(1151,1089994819580321997),(1152,16107815009),(1153,103375185313602399072010312),(1154,129207784562827),(1155,127007486197961),(1156,157233854021646),(1157,1013431426891251745),(1159,13893156879),(1160,1094495119531794579),(1161,123709554925713),(1162,1135039612953886923),(1163,8080525187430506422427),(1164,1139543212648243404),(1165,1094477525197996179),(1166,139104396075184),(1167,8117553796212002873523),(1172,14020088509750865256508),(1173,113812943519879),(1174,1540294300586934294),(1175,1558308699096301594),(1177,1540294300586934342),(1178,842269349062525062),(1179,132506654728361),(1180,8634089656272888791192),(1182,8892344074404670046384),(1183,139103321694361),(1184,1058470170803527819),(1185,9335151511563211866289),(1187,14020966716625668972576),(1189,213308745850927),(1190,222657211752454),(1192,11806492700365566509081),(1193,222104838873135),(1194,102816485294234),(1195,1139531114798727325),(1196,1040428282691068039),(1197,1058449279075868826),(1198,8892389088408227872910),(1199,932356186829086859),(1200,119861331779730),(1201,8486322025257252274310),(1202,4243124977508542398470),(1203,896312544523829383),(1205,1094478076094660755),(1206,3506273),(1207,932341891634348177),(1208,8597218666330316988586),(1209,1040428282691272873),(1210,103366643761299),(1211,1288079523354746894),(1212,9335061428024181473313),(1214,1103514961828012178),(1215,269898132273184108093777444874),(1216,132506990272685),(1217,71032730812578761746538665),(1219,76170997447705630625464474),(1221,5756032712778524876815),(1222,15033663521),(1223,70370489188366),(1224,8929066404873044705419),(1225,70729023460506175280332935),(1226,31131758528153741401669642),(1227,119859250954267),(1228,576487143736950822),(1229,76171182131347188388020378),(1230,1085463728604979342),(1231,11806735945877768503328),(1232,927827290380279867),(1233,9298244509316563935374),(1234,126458401448070),(1235,7600878292673944092698),(1236,113259361722383),(1237,576504186167099414),(1238,1085496717980688557),(1239,1504258905692782606),(1240,68723436568618),(1241,164378196393990),(1242,846779546095444138),(1243,1139543762470928564),(1244,986399381686542483),(1245,8670951612624236003466),(1246,792729753027223687),(1247,6862977020473640075402),(1248,139104395583661),(1249,842269349196808334),(1250,9664471119),(1251,4722848401019082498074),(1252,100065222246433),(1254,788223404620783751),(1255,1139513522210095274),(1256,1058470170803527855),(1257,96768768532615),(1258,1085496717980590253),(1259,119856431841313),(1260,132506721837225),(1261,12765628834750780792858),(1262,990912328639144093),(1263,1414163272303001629),(1264,15033630809),(1265,8965964399368870363290),(1267,8634058125027780444298),(1268,123709756276893),(1269,981886985562406939),(1270,927841582420713487),(1271,96720965439677303217389600),(1272,1139545409590984885),(1273,576493191117930525),(1274,1080994218401956011),(1275,23575750664013640577925126),(1277,1490967),(1278,1058466322848276625),(1279,120406858768467),(1280,13208386729564038815782),(1281,129207314800782),(1282,1835041),(1283,130305752514731),(1284,76171219020333934464827560),(1285,96768767614991),(1286,1135033563760001095),(1287,123157516566561),(1288,70730646931628240864886918),(1290,9664602191),(1294,13355924648408021327914),(1297,981870491076845706),(1300,927826745054322822),(1303,1139543211641249949),(1304,72846414743955678801821865),(1305,846779545692487814),(1306,1062978719843836079),(1307,842273747646120104),(1308,8043694750228364476572),(1311,1058449279075877039),(1312,1085463728873414798),(1313,8080516178031825715357),(1314,576510782230208526),(1316,6936818042713054355603),(1318,1013430876666134680),(1319,824254950485901447),(1321,8670987630975357599883),(1325,8080516174183870578843),(1326,842274846889312426),(1327,1139513522210095258),(1328,576504187979350030),(1329,846779546028318867),(1332,8265123242997524987979),(1335,102264782405655),(1336,12215058455),(1337,126456051392551),(1338,139103322177693),(1339,28455182449),(1340,1504245711217672239),(1342,170428060852262),(1344,157783609983014),(1348,126454038577185),(1353,9335110967618539217053),(1354,1837537373954220104),(1355,1058470171944280203),(1356,846779546430816403),(1357,1058442681200550027),(1358,1914089222441812010),(1359,932341891634380939),(1360,1058466873409659027),(1362,932345739992227975),(1363,213858971246598),(1364,6510051384),(1365,139100906021032),(1366,213858702778378),(1367,1013430876128936089),(1368,1139543211708489904),(1369,1085484072120484009),(1370,1288072926284922897),(1371,4722884429816101527578),(1372,563012079788089376),(1373,108816532138533191453835302),(1374,139103321694353),(1377,222654258888719),(1379,139103321694241),(1386,123323641973908741550309414),(1387,4722848400468722704410),(1388,234214121812410383),(1390,9335142496116613284020),(1391,123709823328401),(1392,9298001285247925452954),(1393,932353984919879819),(1394,932341891634348167),(1395,119858981978135),(1396,96768164479022),(1397,3288653839),(1398,932341341543014539),(1399,1747427995192492072),(1400,3579069214098406326278),(1401,932341341542989959),(1402,13825605729),(1407,12215058489),(1410,62126433886240),(1412,38689869460746877066993711),(1413,8892393603553196105767),(1416,307042983687456023622700843014),(1418,4722803382617142419488),(1422,27506161791550352840015878),(1423,576523980396781594),(1424,1932107468168167494),(1428,134702188298408),(1434,132504641413265),(1436,562999985160183840),(1438,1612345298024783910),(1439,1842003587367272488),(1442,12765628837499559862301),(1445,1288061931168702478),(1446,1288082823701569558),(1448,1103514962096447634),(1451,1053955570086527073),(1453,123708481208472),(1454,16107307087),(1455,842273747645841542),(1456,13288718414),(1458,1085493967389589638),(1461,1360149213027319846),(1463,1139531116342124698),(1464,76471457997153916479946886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554648,get4 s2554648 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554648 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc54f80890011 0x255417b817d03fe 0xcea058c1570162 0x2d72058c0b102ae) (w 0x55e4b988250492 0x89403e870916b9 0x255405887170456 0x1a1411c8aee84a7)) (q (w 0x67401d8aad0d1a 0x2ad2178c02d02ba 0x1c5c0ae82f10246 0xbdc17e82fb04ba) (w 0x1efc359817f0dee 0x1f3c001819b0356 0x1f12091c0b104a6 0xb42cc85fb0446))) (q (q (w 0xb4346822d01c2 0xbec12e86f705fa 0x5f20cdc7cf05ee 0x57418d86b3139a) (w 0xbdc4aa819b0f6e 0x48e17d81230f1e 0x1d1452780811429 0x1c5c4598193113e)) (q (w 0xbdc00281230162 0x15920d5ca330337 0x15fc3a2834f0e12 0x1a4c33b8545050a) (w 0x12ac1bd84e904ba 0x88e016861b0cc6 0x163c370845d1069 0x13ec111874d063e)))) (q (q (q (w 0x9dc38b837b09d2 0x190c0d5819b0012 0x157430d86630efe 0x1d2439b84ab0a8a) (w 0x2c434986770246 0x1c92129c02d04ba 0x2fc39f82531042 0x94e058819b0012)) (q (w 0x5f44478067135d 0x274451a8377040e 0x1c5c3bf862d04a6 0x48c25980b10e6e) (w 0x6ac0cd800904ee 0x25740c8419b805a 0x88c39f87e51306 0x1c9405887170e9a))) (q (q (w 0x1edc03b8a448357 0x13a40f683f50396 0x12ac1bd8a1d0a92 0x1b840c58a530e7e) (w 0x198c0d5831f03aa 0x1c94349861b0cee 0x12cc38b820b05b2 0x264417b89550076)) (q (w 0x1cdc058874904ba 0x6ae016819b0246 0x62c398816301e9 0x255c0ea830b0dc2) (w 0x3d601682f705fa 0x58e37284590c79 0x5405481a70fa1 0x1db450081e70d1a))))) (q (q (q (q (w 0x5fc0be815d107e 0x45446183db0d66 0x1d342b081630e8a 0x15242a283e701ea) (w 0x195433b86870cc6 0x12ac34987650c36 0xbf40d58a970e7e 0xec4aa82f71322)) (q (w 0x1cdc38b825d0336 0x48c25987490162 0x296a07ac2fb005a 0xc54392868d045a) (w 0x2c438b874d0cda 0x2ca44a14123805a 0xbcc4da82450492 0x1edc37084e50246))) (q (q (w 0x16c425641238a4a 0x20ec03b867501b2 0x46c3928a450f46 0x12dc10080090076) (w 0xa6c21984f90966 0x1bdc3a487b30e9a 0x5f451b828704f2 0x8b4122824904ba)) (q (w 0x1cfc51f82f312ea 0x1edc07c86e10246 0x4cc01680b10e2e 0xb43db80f903b6) (w 0x48e4268aaa8077 0xa1c2c381f30485 0x48c3a6832708d6 0x18344f78335034a)))) (q (q (q (w 0xbf42e485c70f5e 0x28fc0a387250a26 0x2904126806714b6 0x82c3db803b0e8a) (w 0x3e437081db011e 0x270c0be403b805a 0x23e0ed8955111e 0x1bdc3db8a811211)) (q (w 0xc6c112817f032a 0xbdc07a817d03fe 0x76c17d825d12aa 0x3d2091c08f00ce) (w 0x2c438b812302ae 0x5742e7412383b6 0x1acc09180f9005a 0x19c05d80090102))) (q (q (w 0x1d6205dc1230096 0x23444c822d02ba 0x48c07c80b100ce 0x76c05d82f305fa) (w 0xea05dc02d0d66 0x2ec0408009021e 0x1bda01dc1230096 0xccc48482c30582)) (q (w 0x20cc04840bb805a 0x1edc04b8a05069a 0x88430685b90176 0xbec3b2877f05fa) (w 0x167405f80b305ea 0x1c08c808d1042 0x246016803b00ce 0x1f6040807d0011)))))) (q (q (q (q (q (w 0x1e340a889e90dc1 0x104a05dc6b3029a 0x16e443880f90b3e 0x1acc01d87170efe) (w 0xb4048807d0176 0x3842bb86f68247 0x1acc05d8123107e 0xb438b809100fa)) (q (w 0x1cdc20787228123 0x1d241f585790cfe 0x1ec407086f70aee 0x21c400a81090b4e) (w 0xf3c31585b90782 0x1dfc41f81d707a6 0x1cfc392837b0c36 0x1c5c033815d005a))) (q (q (w 0x1d2205dc0910076 0x10dc50241239236 0x26d2099c14d049a 0x9640de80f50412) (w 0x43c257874d09fa 0x54601687b7012e 0x1edc13b83171491 0x87c122824902fa)) (q (w 0x544398415780fa 0x1cfc099874507aa 0xec04887250e2e 0x2ec359815700fa) (w 0x19fc20287668267 0x4242d3828b0f62 0x16e41e08147002a 0x1f141e883cd0c56)))) (q (q (q (w 0xdec033861b0efe 0xec39f80910e4a 0x1acc03e80a30e2e 0x54601681330176) (w 0x18ac1e084230cfd 0xb438b837b0c36 0x119c329874c82af 0x5a40ab83a50f62)) (q (w 0x5408486e10b4e 0xf040a3897706c2 0x1dfc3e2862b0b72 0x1cfc392837b0c36) (w 0x1cc405186b30e2e 0x1f40998151005a 0x19c04880bb0d66 0x5743e2403b8076))) (q (q (w 0xb4c168817c80fb 0x1bdc365827b0582 0x74406780e101aa 0x22400480b10442) (w 0x1acc03e803b010e 0xb4033803b010a 0x1a740a684768077 0x1a1c29f407d91a6)) (q (w 0xb43b2884f104e 0xb403c85ce810f 0x2ee0f985088123 0x4ce0ae81590d35) (w 0xb8a0a5c1050295 0x5460d28269058a 0x1d220abc2790e91 0x15a43a441638ad6))))) (q (q (q (q (w 0x66e3c78748832b 0x1d220d5c5590e91 0x15543a441cb8aa6 0x79e016833683ab) (w 0x1d220f6c53b0505 0x14ec200420987f2 0x91629d84028447 0x1d22129c3fd0e91)) (q (w 0x15443a442798aae 0xa16016852a8507 0x1612178c02d0b05 0x14ec2bd4315805a) (w 0xcd62a687488663 0x1d2213ec27d0e91 0xb419942818502 0xcde29d87fe8667))) (q (q (w 0x1fc219dc53b0965 0xb42de43418a76 0xd3601688528693 0xa921a7c5670e91) (w 0xb431042a58a76 0xd5e016869286a3 0x16021acc02d10a1 0x14ec46f4369805a)) (q (w 0xe2629d88cc86db 0x20321cdc9110e91 0xb434b43ad8a76 0xf0e29d88aa8763) (w 0x179a1e7c02d12a1 0x14ec4c843d3805a 0xf96016876c87b7 0x150a1f4c96b0e91)))) (q (q (q (w 0xb44f943eb805a 0xfc629d856e87db 0x15c21fac53b136d 0xb442743f98a76) (w 0x10060168a6087fb 0x23fa201c02d0d19 0xb40b9440f8a76 0x108e016899882e7)) (q (w 0x1ea2219c02d1629 0xb44d54441805a 0x11260168448888b 0x8f222cc02d0ba9) (w 0xb43a9423d805a 0x11860168b0888bf 0x2ada233c53b11e1 0x14ec56e4471805a))) (q (q (w 0x15e016805688e7 0x21120f0c53b03c1 0x14ec1d94477805a 0x120629d84808767) (w 0xde2000c02d0001 0xb42f543798a76 0x127e016899e892f 0x31a254c9e30e91)) (q (w 0xb400940c78a76 0x12b60168b1e8027 0x104a259c7cf0e91 0x14ec4be44138a76) (w 0x131601686368973 0x132a266c02d0ca1 0xb41a344cb805a 0x134e0168a44868f))))))) (q (q (q (q (q (q (w 0x962049c0930e91 0xb43024259805a 0x137e01688ae89bb 0x263a270c53b0a39) (w 0xb443444e7805a 0x143629d88c08a13 0x1d22208c02d0821 0xb418445138a9e)) (q (w 0x145e29d85168613 0x269a28ec53b1139 0x219c3a44529805a 0x14b601686848a57) (w 0x1e0229fc02d15ad 0xb424d4543805a 0x9e01680268937 0x1d222a3c02d138d))) (q (q (w 0xb40c4454d8db6 0x153e29d8b508313 0x682245c53b0915 0xb40eb41a1805a) (w 0x7ee01681fa83af 0xed2016c02d0465 0x1c5456f42338a76 0xfa449a82f6876b)) (q (w 0x14ee57f81b887d3 0x27c22a8c2690699 0x14662ca85930a32 0x2a722a9c2590dd5) (w 0x1c442aac7050956 0x1e2c27545578e1e 0x966382866304b2 0x10422a9c5530de5)))) (q (q (q (w 0x16ec13185ff0526 0x9a429f429389c6 0xe2640d83888a7f 0x106a2acc2fd0805) (w 0xdc4496456381f2 0x42446581468acb 0x111c1b0828b0b4e 0x16e42b280db01be)) (q (w 0x1b3a2b3c36f0c86 0x13dc507456982a6 0x4c425345698ad2 0xb5614e82d48263) (w 0xd4244805f155d 0x12262b489c8806b 0x17c419813101e5 0x12240ac86b880bf))) (q (q (w 0x19c538804681e7 0x38458585cc8263 0x91c0af86e70d66 0x146c154822d049e) (w 0x1c120afc479090a 0x57c29a424f8cae 0x146c45387ad0a36 0x1226036844082bf)) (q (w 0x102228dc0e10835 0x16cc33c865d0556 0xaae16282c70bae 0x5de0bb81d108a5) (w 0x114e0a980ff0121 0x15a6469848f10f1 0x25e22b5c80f1319 0xfbc481456f8616))))) (q (q (q (q (w 0x80610080088ae3 0xdba2bbc6990e61 0xdec392435d86ba 0x2f623580bc86f7) (w 0x15ee37287af0f45 0x277227ec4fd0aa9 0x9744d8457f88f6 0x8de11b84888b03)) (q (w 0x912244c5d30f19 0x18fa122c3e106f2 0x1a8c42083798216 0xde43ad45838d4e) (w 0x16164cb841a86f3 0x161e067890f008d 0x4cc489852712c1 0x166605c887911a6))) (q (q (w 0x161c2cc80e50011 0x12241e245878172 0xc1c8805b13d2 0x2b8c09c43c5829a) (w 0xc244878d00b2 0x4e22ccc7b7029a 0x16622cfc04900a6 0xffc20b814d094e)) (q (w 0xf161e2896111de 0x2e41ff833f0c15 0x71433445998b0e 0x112c38f86fd0daa) (w 0x265c2e485f70ed2 0x117c2c14325864a 0x167c09f816505fa 0x14c2cc86e7064a)))) (q (q (q (w 0x33c1bb83930092 0x23bc07383c507ce 0x161c12283ff082e 0x106442040498172) (w 0x4e2029c95f0dce 0x14c0b280590ac6 0x105c12280490b0a 0xf1406788ef07fe)) (q (w 0x17bc05c858701ce 0xf9c1ae40498b0e 0x124067834500a7 0x2e403d80e88093) (w 0x1f2450440498092 0x2b444483f680f7 0xd2c265835d080a 0x11c20d803d00ee))) (q (q (w 0x39e070835c8173 0xc1446d815111d9 0x4e60ae81b881d3 0x91623c827908a9) (w 0x201a192c30313bd 0x33c024814501f2 0x79c44181488727 0x221e2c6130ba2)) (q (w 0x64c54b827f0232 0xffe405822287ef 0x51a225c5890939 0x2a6222fc0730212) (w 0x90409c4563862e 0x4f609e82f28273 0x109a227c44f0b29 0xf41394407880e)))))) (q (q (q (q (q (w 0x216c48482b714fa 0x23a2213c5d10bf6 0x2ab22c1c4bb0c1a 0x141a2c3c0910086) (w 0x10c401e81050022 0x1594023841b06ba 0x17cc451459987de 0x117c556828a8b3f)) (q (w 0x111c2dbc5b907a2 0x167c28845bd86de 0x19c07c808e8a23 0x273a2dfc90910b6) (w 0x146a2e5c17d146e 0xef446245cd81f2 0x173e0708046877b 0x1e843ea8ad90845))) (q (q (w 0xd402f45d38e0a 0x17242fb832480bf 0x1dc57883bc8b93 0xef620d8047020e) (w 0x2722e4c5c91699 0xd621d809f006a 0x1c002810f16e1 0x175601386e6813f)) (q (w 0x137212dc25b1141 0xb0c0f3415582aa 0x224416f821689bb 0x16e430985ed028e) (w 0x147216fc36f09c6 0xf841c880070ee2 0x175e07e84588723 0x1aca2f0c6d10805)))) (q (q (q (w 0x1a822f3c4030482 0x1c24445d58baa 0x27a2244c5a90006 0x242c25145eb829a) (w 0x16a403f814d0912 0x11c07085d48913 0x16a4033848900fe 0x103203fc39107c6)) (q (w 0x9ac15b43919212 0x1fc550800887c7 0x106c08183bc881b 0x93e1278a00877b) (w 0x17c2244c2c30a59 0x25c0f345a983d2 0xe22eac4bb0c1a 0xe62ea822d046a))) (q (q (w 0xe5a2eac0811339 0x17be04480030fde 0xa6c247880f1191 0x23222f8c4e30ba2) (w 0xb442c98133091e 0x17c4160829d0542 0x4fa150c4e30ba2 0xa7c09988c9091a)) (q (w 0x1d1209fc29d05a2 0x11f44d886fb07b2 0xa7635984e30ba2 0x53409980990d39) (w 0xb0412e829d0133 0xa842918025027e 0x20400b806702fa 0x74c0de833b024a))))) (q (q (q (q (w 0x138c2e880031376 0x740c980890af2 0x35434d40258bde 0x1340dc8241008e) (w 0x26c16182d30266 0x138c2e8802502f2 0x740c9808100ce 0x32a012c5ef000a)) (q (w 0x1bf437d870114de 0x174431c805d11b6 0x12ec271836f0c1a 0xb0c1698133009b) (w 0xb02065c1790136 0x13416187070b02 0x1340b388c8809b 0x26427185d108fa))) (q (q (w 0x9428880cb02fa 0xcec4dd81bd03a6 0x19c0c980050006 0x15e40448081002e) (w 0x961f0801d0bde 0x1b0c35e80610a39 0x11c0a380d501f2 0xdbc31684e30ba2)) (q (w 0x18600281670266 0xf041a587c3028d 0x1bec5a586d28133 0x14741bb80998132) (w 0x18b4030869d023a 0x14271836f0ba2 0x2241f08579004a 0x5f2030c0670102)))) (q (q (q (w 0x56c285889f027a 0xae40be40cb8326 0x740658065035a 0x1840ed82250102) (w 0x247c23941258326 0xcec0c883ff08f2 0x19409285790582 0x76c1f082250196)) (q (w 0x74040802500c2 0x5f200ec193000a 0x96114809b0366 0xb0c16880390e89) (w 0xc4df80250073 0x2342030c193000a 0x207c3a68707012e 0xf842a78297076a))) (q (q (w 0x19411680610582 0x1dd400189bf004a 0x64c00e8229000a 0x254015858a80c3) (w 0x148c19e835b0052 0x1f6446985e08057 0x8b4015885f0876 0xc4df802500ca)) (q (w 0x1fbc2bc8229000a 0x1840c9801d0eea 0xfbc3c28a6e8057 0x190c1a2872505d6) (w 0xbc1b780290c72 0x12bc14d845d0f36 0x5e416083e10056 0xc4df802500ca)))))))) (q (q (q (q (q (q (q (w 0x1dd40308229000a 0x9401c8193003a 0x743ba8003137e 0xa2015c0050326) (w 0x12945ad837306d6 0x1342e8805c805f 0x53411581bd09c6 0x1dd41f08579005e)) (q (w 0x205201cc193003a 0x1361e3892b09e2 0xe40b3869d0bc1 0x8a402685d5045a) (w 0x8ac01587750af2 0x1342cf801d0326 0xc4df80250456 0xac1f085790676))) (q (q (w 0x64c00e8775000a 0x13c446388148073 0x15e4115849d0712 0xf840c9801d0072) (w 0xa64019404d8056 0x64c16888330582 0x1740b6802e80bb 0xeb4026868108f6)) (q (w 0xac2ea83e10072 0x1dd44df8005004a 0x960c9801d0006 0x1b340a282cd0311) (w 0x6e438388d10602 0x138c30685d10806 0x8a4116800b0976 0x1dd401280e5019e)))) (q (q (q (w 0x1afa015c193003a 0xc1422c810b13d2 0x5340ac86bb0d9a 0x8ac0de802b11a6) (w 0x743ba802501ca 0x15a4251402b8326 0xb74301402f829a 0x106c2ae8a070e4a)) (q (w 0x1c1c2c9859508ee 0x6f4247840305fa 0xcdc22a85848073 0x47400285590b26) (w 0x394015802f0072 0x8ac114822d019e 0x64c00e8775004a 0x13423c8584809b))) (q (q (w 0x394015802f0072 0x8a41168025019e 0x64c00e87750456 0x2ab42d6401d87c2) (w 0x1cb427b86c6804b 0x1dcc30b816102b2 0xff4156841a8057 0xe622e84ac805f)) (q (w 0xdf2016c02d0aa9 0x52c1a88431085e 0x16e41a583b107de 0x1361b786430c72) (w 0x4a202ec34b0801 0x111c55484030b86 0x1462030c0ff12da 0xa2a04ac3210922))))) (q (q (q (q (w 0x9243c6409b8b4e 0x3964e287308197 0x1d3208ec1610e51 0xcac2a8412582de) (w 0x214373412988e2 0x4fe19f8814827b 0x1b9a08ac1150dcd 0xf44205415b849a)) (q (w 0x187c4948087128e 0x1ebc224830508c6 0x5be25d860d0f46 0x1ed204ec2550139) (w 0x189c1c341b3846a 0xd8421441d38b56 0x8a62378a950c82 0x106a115c0f909bd))) (q (q (w 0xce41c14255820a 0x10c02287c6852f 0xa7e13482b6853b 0x1b9a0e8c1d10dcd) (w 0x223c37342a19386 0xae649b86e6855b 0x1c92166c0b90e39 0x16fc37342d1925a)) (q (w 0x23e04786e685a7 0xb7613784cb1511 0x1cfc3a683470e2d 0x159c590432b8e4a) (w 0xe94203433792da 0x18e41b08011007a 0x231420d8047088e 0x462b2871b06de)))) (q (q (q (w 0xd842b885db0515 0xdbc22386391266 0xd461c085a68673 0x1cc0a3804500b9) (w 0xe941e888d512ca 0x111c06f85d10c6a 0xd6e26584e306ae 0x1c6a1b9c9d10dcd)) (q (w 0x20e40a3437d8ec2 0x190c2dc8449125e 0xca40a8438186de 0xb4631a82d082a3) (w 0xa7a1c1c10f0ac5 0x21dc320429f81c2 0xce619c85990892 0xd420bbc24702ed))) (q (q (w 0x10cc14580db01be 0x1c943ae873f07de 0x1c7a123c4310e0e 0x16bc4a9428b866e) (w 0x12ec30680e8866f 0x1bb2074c7a30bee 0x3a21a8c6f3068e 0xe425343879572)) (q (w 0x24cc1ae842d0282 0xfbc1b78639029a 0xce446585428283 0x190c37786e913d6) (w 0x16641be433986de 0x16e419c80e110b6 0x216c2f4433986de 0xde0b880368713)))))) (q (q (q (q (q (w 0x1c5a1d2c22d0805 0x1b9a1d6c7370172 0x5543764227844e 0x1b820aac6e90d9e) (w 0x1cc439283bb08ca 0xdbc3b485b9028e 0xec64cb898d0f46 0x1ba0aac1550ddd)) (q (w 0x124a1ffc067133a 0x22540be44018a1e 0xbf419083231122 0x42c38343218802) (w 0xe451781f68647 0x16f20fbc50f0a62 0xe22200c6f7092a 0x1da41dc832303ee))) (q (q (w 0x15e41b785b90f46 0x16dc37c41f78762 0x51c20d83bb08c6 0xc8c398836f0b72) (w 0x15e43d1876903ee 0x1c1a0fbca050e4a 0x1e41b785b90f0e 0x1c9450281f70dce)) (q (w 0x10041dd41f786aa 0xdbc2dc81470836 0x11dc2bc89fa8647 0xc143fd43b18e0e) (w 0x23ea1ddc6f70e9a 0x1da431c845d085a 0x1e8c1b784a3094a 0x7dc1d88401829a)))) (q (q (q (w 0x5a421b41f786aa 0x5640b386be880f 0x7de0fb87248817 0x1e0a19cc4b70671) (w 0x1bdc1dd86070b72 0xec439244298216 0x1f740b383748763 0x59c49c426f84de)) (q (w 0x28140dd809686eb 0xec40fb826f0fea 0xfc11f802483ef 0x150c23b830105fe) (w 0x9a41fe83591086 0x1c1c08586f70e8a 0x1c9438b81f70af2 0x1acc55e86e0804b))) (q (q (w 0x7de0fb874486b3 0x15e401283b90671 0x59c29d40258e4a 0x1c1c12083ed0dc2) (w 0xec657f87a48673 0x9a419c86b3095e 0x1c1c37b84290216 0x1c942bc802503ee)) (q (w 0x1c1c0858128804b 0x15e4079872501c2 0x1aca012c355004a 0x126a094c09709ee) (w 0xf3416585b3086a 0xce613182cf03ef 0x1aa072c0e50e2d 0x26cc0e64429955a))))) (q (q (q (q (w 0x1b9c298817c839b 0x1c5c37b809102be 0x228c20a845501f2 0x200c3d683430fda) (w 0x3a20afc4810a1e 0x10c637b874d09ca 0xabc2f68587037d 0x1114271852d1362)) (q (w 0x1d3413483050862 0x1c1c0af87170dee 0x14b20afc0250af2 0x19d40a885d905fe) (w 0x8d411d823f0b76 0x9a442184e30f46 0x1d120a8c6f70e8a 0x6fe38b815f07aa))) (q (q (w 0x1bdc3a283870e99 0xd540df8730855f 0x1b8423f8450837f 0x1cc413480e10b92) (w 0x241c2bc87070dee 0x6fe0df8025071e 0xd521eac7ad08a1 0x143c15241bf837e)) (q (w 0x5442be82ae8863 0x57c25b87170e0e 0x5461aa84e50af2 0xe3c22889070d01) (w 0x54601281bf02a2 0x17ac03e415f940a 0x544012815f037f 0x1b84134832482a3)))) (q (q (q (w 0xb820afc7070dee 0xb1c13383010386 0x24244328107001e 0x16d42dd829f10b6) (w 0xd5c27182690b72 0x1cfc2bc86f706de 0x2814007c1510e0e 0x3740a4429f86aa)) (q (w 0x8ae115841a855f 0x1a02170c0790365 0x16a219c85711ae 0x131221ac14d13d2) (w 0xc9441b8289014e 0x100c37081a501fa 0xdbc2dc86d10a5a 0x11a2144c4e30b76))) (q (q (w 0x4943a2443b810a 0x3e0078354824b 0x5343cf812501e5 0x5343cf84330af2) (w 0x940a8829f001e 0x1bec38186fe801f 0x26842a340258dfa 0x29a449741518122)) (q (w 0xc4c9429f8e36 0x544373829f0002 0x19c4cb81210e7e 0x190c01285b91192) (w 0x960aa800f06de 0x1c92090c2590aad 0x5461b785b90eb6 0x3e439285df0e2d))))))) (q (q (q (q (q (q (w 0xd8404d41558002 0x18e42a1893300e2 0x1c2a04dc44706de 0x1b9c04d871d06b6) (w 0xa6c0fe82c084b3 0x9640c9850b02fa 0xa2c0aa800303ca 0x91c223845d145e)) (q (w 0x33c1b786430b72 0x14440a880db01be 0x1caa0a8c00f0676 0x5441be8155853e) (w 0xcec288836f0c86 0x27ac1914151801e 0x54437686ef0dd6 0xdbc32180250e0e))) (q (q (w 0x96007833b0a22 0x934201898b1341 0x18b404c8535045a 0xddc007836f0b72) (w 0xcec0f0850f09e6 0x4fc2184099801e 0x143c04c8485027f 0xc0c2eb4099801e)) (q (w 0x9404c870682a3 0x79607e86e08133 0xd6c25583a70c81 0x1cc2d8873f0e6e) (w 0x106c0a380df01b6 0x1c5c1b785b903ca 0x1ce00787a30ffa 0xfb45a58aeb097d)))) (q (q (q (w 0x1ca438686d70696 0xdbc2dc80730bfa 0x26438383570caa 0xa4c4a54073801e) (w 0x29e400a85a70e7e 0x40c16f845706ee 0x24403c80f9020e 0x7961b7862d088a)) (q (w 0x71425587eb0aa9 0x19dc0f287110e1e 0x71641683e706ae 0x164c47a82fd0749) (w 0xdb419f8415012a 0x256242882d145e 0x121404a81c50dcd 0x120404c870700e6))) (q (q (w 0x9637b800f004a 0x78448e824d01c9 0x57a039c00f0676 0x25627185bb0552) (w 0xdbc321810b0645 0x1c5c39882a90e4a 0x12ac39b40998e0e 0xf9c2a481c58e7e)) (q (w 0x7961ab8677105a 0x9a40f284850129 0x1cc04c84810e0e 0xb02012c00f004a) (w 0x974116821d09ba 0x16ec06782e70a6a 0xfbc32283790c26 0x1c940de810b115a))))) (q (q (q (q (w 0xddc28781e10fd2 0x1bdc19d8793071e 0x218422e813e80e7 0x42c17386070c86) (w 0x143c1bb87e9037a 0x1c94134833b0f26 0x1e4c1c7870700e6 0x1ce012800f0676)) (q (w 0x1f1c27481d700a9 0x15623b8543001a 0x112403387fd10fa 0x42c2a184ab0f46) (w 0x3c39287370e7e 0x1cc012857d0a4a 0xeac02a40958e0e 0x1ff443e84e910c2))) (q (q (w 0x150c3d1864300ce 0x17f438d872b06de 0x15f400780950a4a 0x1563838073004a) (w 0x8b424283ed0dc1 0x27040be85350ce6 0x6f431784fb0a16 0x25639f87c709d2)) (q (w 0x3e407e846d08ad 0xd1414b81a28133 0x16ac1e586590c4e 0x36c03380410b4e) (w 0x26420d814701be 0x10fc1dc852506ee 0xd5c32a836f0b72 0x121440b852c8083)))) (q (q (q (w 0x13ec37b815f0556 0x1f1c27480950386 0x19dc2dd87fd0082 0xd5c27187a30caa) (w 0x3c39b873f0956 0x1c1c02a85250afa 0x132012c02500e6 0x1c5c3ae8543001a)) (q (w 0xdbc2dc87250e6e 0x136398800f0083 0x150c00680db0701 0x16e4392875d0216) (w 0x20e202ac3b906de 0x12b445680db0742 0xdf42a18477001a 0x1341dc80550e36))) (q (q (w 0x1c1c272836f0c86 0x2643078146809b 0xdbc2dc8901071e 0x9402687070e62) (w 0x3c0208706809b 0x1c1c04d87248083 0x1b9c123801101b6 0x16e402b800b0192)) (q (w 0x94026836f0c86 0x99a02ac041001e 0x70c0e489f7047a 0x37406c853f103a) (w 0x1d7437b810b0a86 0x12ec30687250e7e 0x154383836f0b72 0x1cc402680410772)))))) (q (q (q (q (q (w 0x15601287508083 0x1c417f83b712fd 0x2c141c587c709d6 0x1d1431781b30956) (w 0xd5c32a87370e7e 0x15c06487070dce 0x10fc00787a30ffa 0x188c2a440738772)) (q (w 0x57c2558269090a 0x16e439b873f0dee 0x16ec1ab867706de 0x154039870709c6) (w 0x1040078025009a 0x42c0b740258e62 0x1c1c392874d0e2e 0x2cf2020c0250e62))) (q (q (w 0xef2026c2c102fe 0xb8a02ac717019e 0x13412e85450ac2 0x16ec1ab86770caa) (w 0x2ec178404d89c6 0x142a039c2e30a7a 0x98c0be89b1037a 0x1540268073050e)) (q (w 0x139419d820b13aa 0x138c2dd86870a4a 0xc1438b83cd0e6e 0x183446d81a50586) (w 0x1042026c8d10976 0x1584131894713fe 0x8bc07c81f7059e 0x69402686e70122)))) (q (q (q (w 0x1d3438b88db11a2 0x12ec343864b0c1a 0xddc02e404d8552 0x11142c3894a80ab) (w 0x9a407482c51362 0x1d3437b88db11a2 0x13438b84bb0c1a 0x139402080250e0e)) (q (w 0x21a020c731001e 0x1d3439286990216 0x2a9422e840c809b 0x3a427d86f70aea) (w 0x1d541c7820b09e6 0xc14468822d009a 0xcec27287070e9a 0x1040128731001e))) (q (q (w 0x240455280568083 0x234437386f7045a 0x1d343a28ab9070e 0x1394012800f0e0e) (w 0x1d32020c7310082 0xce42a2405d804a 0x140c27540738612 0x158416740878386)) (q (w 0x8a2039c07303ee 0x98c16785b301aa 0x2561548545062a 0x131455380d300d5) (w 0x158416785ad0486 0x2a9400480a3012a 0x8b41ab86770416 0x174a04ac2a9034a))))) (q (q (q (q (w 0x41c0818263132a 0x1b9c31785471002 0x1fc04a40998e7e 0x19dc15480730e2e) (w 0xc1429681a506ae 0x10a4121407391a2 0xeec16281070b5a 0x26410580730dee)) (q (w 0x16ec3fe81a5010e 0x16e431c864d0d0e 0x1e8c468804d0a5a 0xdbc25d84ab09c6) (w 0xc1429287370e7e 0x94020870700ba 0xf7c54a404d801e 0x1cfc3a286e503f6))) (q (q (w 0x236c0d284bb0d0e 0x18343a6830511a2 0x94383804d0976 0x1b82012c7310082) (w 0x6f448c815114ea 0x10619d87e9018e 0x19ac33e82db0811 0x19dc17f83010b66)) (q (w 0xc2c392404d86ae 0x98c26280f90216 0xfac2a283e704da 0x13aa02ec3570cee) (w 0x2aea039c1c303e6 0x26432e89c103f2 0x17414880730b66 0xedc0268403045a)))) (q (q (q (w 0x1cdc39f84ab0a4a 0x1d3402083570caa 0x67c127405d8e0e 0x14b40dc804d034e) (w 0x1e8c3fe805d0956 0x9429280410e7e 0x1d34383800f0e6e 0x1acc06a806a8083)) (q (w 0x24fc2d681690d96 0x13ec14284d10946 0xca4370848f0b2a 0xbf418182ff0602) (w 0x149c392404d8e0e 0x208c45f810b0dc2 0x90435984af0d96 0x19bc383804d0806))) (q (q (w 0x1361b785b90976 0x13409c84cd06b1 0x1d1425d860d0e0e 0x3c39b874d0082) (w 0x59c3614041804a 0x1a40a3404d8db2 0x34c06881890b5e 0x5d42d6824300d6)) (q (w 0x1a6216891280bb 0x732035c83301ed 0x7a401f800d04da 0x20dc5a58325041e) (w 0x16ec1b785b902a2 0x7a402e400d89c6 0x16e40858b3905ca 0xc1427185bb06de))))))))) (q (q (q (q (q (q (q (q (w 0xf3c46d88d1034a 0x172043c4bb0c1a 0x220435980270472 0xf3c043872508f6) (w 0x3437081670d96 0x1c1c46888db034a 0x16e425d860d0a4a 0x1394012804106de)) (q (w 0x694165805c810f 0x1b2c0b3828880bb 0x1cc04c820b00ba 0x14b42dc860d0ffa) (w 0xdbc25d84ab0f46 0x1c1c39f830511a2 0x15f4012800f0e6e 0x17604385250082))) (q (q (w 0x1c9403b89fd0e2d 0x3540858189008e 0x12ec30687071046 0x1ce373852d034a) (w 0x17c1fe845d11f9 0x38c0628263128e 0x2403986cb059e 0x1bdc0b4801d1536)) (q (w 0x139400680e90dc2 0x97c3598ab90dce 0x8b425d86870c1a 0x8ec182852d034a) (w 0x363a2870711a2 0x157c30e84cf065d 0x15ec22681fb1176 0x694006873f0956)))) (q (q (q (w 0x14b42dc86570cc6 0xc142cd8a7711a2 0x9439b87070e8a 0x36020800f00ba) (w 0x96383810b0e49 0x242405c868f06b9 0x10fc1f086f701c2 0xf9c1b785b90e6e)) (q (w 0x3e43a686e116de 0x134394404181fa 0x17600683e0809b 0x3401280410e0d) (w 0x146c37b4025801e 0x9400683e10083 0x17e42d828e804b 0x14b2039c4af15fd))) (q (q (w 0x16a2017c6f7005e 0xff429681a501b6 0xaa4468841b08b2 0x1c94182810b005e) (w 0xbe012800d0e0e 0x100a040c0810dcd 0x268c16b40878626 0xe7c02281d2812b)) (q (w 0x492022c0df0782 0x19c38b8a03012a 0x1bdc07089090172 0x16e421f857d0e6e) (w 0x3c012805d06de 0xf52006c00d005e 0x21340be400f8fc2 0xe3c287800e804b))))) (q (q (q (q (w 0xbe502800c801f 0x1c9438b834b0281 0x574094405d8e6e 0x3401780998f6e) (w 0xbe221842a801b 0x26e163823f03cd 0x258a05cc077055d 0x7ba05dc3cb12ce)) (q (w 0x282c15b4085810a 0x3261ab85b5008e 0x1d413582610fa5 0xd5c2da8047056e) (w 0xadc13982b481a3 0x34e01e818500ea 0x10c0f485af0bc9 0x3740a184970882))) (q (q (w 0x34c0a4404381b2 0x34e2e885fb028a 0xd0a06ac20908a9 0x3e425640db89b6) (w 0x38e0c586e681bf 0x1b9a074c1db0dcd 0x22437340f78326 0x3f60cb86e68113)) (q (w 0x22a081c18d0dcd 0x894373408b8416 0x42e12586e6820f 0x1b9a092c1d90dcd) (w 0x87c37341298442 0x4fe0c786e68273 0x1b9a0a0c2490dcd 0x1f043734145843a)))) (q (q (q (w 0x57e3fc86e682a3 0x1b9a0b3c9810dcd 0xf6c373416f92de 0x62e4b986e68313) (w 0x1b9a0c6c9c10dcd 0x2734373418f936a 0x65e44c86e68327 0x1b9a0cfc1ad0dcd)) (q (w 0x1dd437341a3872e 0x70e52086e6835b 0x1b9a0e4c5dd0dcd 0x2a4c37341cd93a6) (w 0x76653186e683a7 0x1b9a0edca5d0dcd 0x2bb437341e194b6 0x7a657986e683cb))) (q (q (w 0x1b9a0f7c50b0dcd 0x82c0ef41f38b4a 0x7de54b86e683bf 0x1b9a0fcc27f0dcd) (w 0x12a437341fb8b46 0x876105868283fb 0x1b9a10fc9590dcd 0x82c093422192e2)) (q (w 0x89621086e6824f 0x1b9a114c95b0dcd 0x82c02842398752 0x8fe2e086e680a3) (w 0x1b9a0eec1dd0dcd 0x209437340938126 0x91e26c86e68487 0x1b9a124c9170dcd)))))) (q (q (q (q (q (w 0x156c373424b913e 0x9663de86e6849b 0x1b9a12fc7090dcd 0x78c3734263937a) (w 0x99e2a686e683c7 0x1b9a077c0ef0dcd 0x261c37341918322 0x9b657286e684d3)) (q (w 0x1b9a011c0230dcd 0xec37340f581ea 0x2c605886e68077 0x1b9a139c52b0dcd) (w 0x5dc373427f926a 0x80610086e682ef 0x1b9a142c3e90dcd 0xfdc3734289878a))) (q (q (w 0xa464ec86e68517 0x1b9a0a7c14f0dcd 0x7437340cb8196 0x276105809c803b) (w 0x1b9a042c0850dcd 0xffc37340c98192 0x2ee05d86e68417 0x59a149c43b0dcd)) (q (w 0x15ac2504167840e 0xe12103c14d09ae 0xd22084c82b0212 0x13e427a837709f6) (w 0x2160ad8084852f 0x88a14dc2410805 0x2dbc09d8417018a 0x56c21b40c5890a)))) (q (q (q (w 0xf1c1bb87c68277 0xe2c4758b6a8447 0x2b1c3cc88d2853f 0xb2e1a0844a855f) (w 0xf4a157c14d055d 0x24541e342d785fa 0xb7e1da8a7085b7 0x1ce43a08a0d07c9)) (q (w 0xb6616c800c85c7 0xb9600680e90161 0xb9e3a287310e9e 0x2ec1cd80890011) (w 0x3407480ef071e 0xe3c1b9833b07c2 0x20433040bb801a 0xbfe25c87e685e3))) (q (q (w 0xc0639b84fd0e99 0xf1c033813d0721 0x9d613a800c8607 0x3213bc2770019) (w 0xc64006415782ae 0xc2618b800c860b 0x32074c0e90019 0x46c006419b8336)) (q (w 0x46608c800c8237 0x3208bc1170019 0x44c00642ef85de 0x43e087800c8227) (w 0x32179c2f30019 0xbe400642f785ee 0xbd617a800c85f3 0x32189c31f0019))))) (q (q (q (q (w 0xb640e742fb85f6 0x9f613e800c839f 0x320e8c1d10019 0xa040064125824a) (w 0x9ee13d800c8503 0x32174c2e90019 0xc6c0064315863a 0xbb6176800c862f)) (q (w 0x320a8c1510019 0x1fcc00643198f9a 0x48e091800c8637 0x3218ec9750019) (w 0x624006431f9336 0x63e0c7800c8313 0x22da0d1c1a30019 0x6b4006432385b2))) (q (q (w 0xa86150800c835b 0x3214ac2950019 0x1a540064325946e 0x7260e4800c8653) (w 0x3205bc0b70019 0x26e4006432f9472 0x74e0e9800c8673 0x3219fca5f0019)) (q (w 0x76c00641d983b2 0x7860f0800c83b7 0x32086c2d90219 0x180400643419556) (w 0x7ce0f9800c8693 0x320efc1df0019 0x7f400641f983f2 0xd66570800c83fb)))) (q (q (q (w 0x3210ec21d0019 0x12cc006435b9282 0xdce233800c86c3 0x32112c2250019) (w 0x8e400642298452 0xde62ce800c8473 0x321beca430019 0x14400643818b8a)) (q (w 0x8fe11f800c80a3 0x32049c0930019 0x1e4400642ad855a 0xe1e270800c870b) (w 0x320ccc1990019 0xb6428442498492 0x92e125800c8723 0x321cbc50d0019))) (q (q (w 0x144c006439b935a 0xe8628b800c873f 0x32080c1010019 0x120c00643a79126) (w 0x99e133800c8753 0x32077c0ef0019 0x9a400641918322 0x6e00d800c84d3)) (q (w 0x32011c0230019 0x255400640f581ea 0xee01d800c8757 0x32058c0b10019) (w 0x9fc006427384e6 0x5de0bb800c84ff 0x32100c2010019 0x15fc0064285850a))))))) (q (q (q (q (q (q (w 0xa2e145800c876b 0x321dbcb5f0019 0x23c00643838706 0xeee16c8426811f) (w 0x32169c2d30019 0x27c00643bd8b96 0x363ca800c813f 0x34a021c2d90085)) (q (w 0x57c0be40d385b2 0x1bd414d86a082bf 0x2a420e85488537 0x1bba053c0d9014e) (w 0xa840af40a990b6 0x165a16cc3ab0543 0x1e745b789f50506 0x45c1898199090a))) (q (q (w 0x26c59f83908333 0x38411586e10c82 0x1bdc25d860d09c6 0xddc27684ff0a02) (w 0x198c27185d10606 0x6640de873f0e0a 0xb9c19887310e8a 0x66c129839e8333)) (q (w 0x14e43a6422b84fe 0x1c1433182838e7e 0x2243a2887d0607 0xcc417380930012) (w 0x24e0cc8125037a 0x10fc14780e10759 0x98e0a082628333 0x24e19880930331)))) (q (q (q (w 0x1dac07a41998162 0x664271828f0ba2 0x1cc2049ca050126 0x104a0ccc01b00ae) (w 0x15c002828f824a 0x8ce11982c08723 0x3e417782ed0872 0x15c07b81d10722)) (q (w 0xe441808b568723 0x1cc41f081bd0e8a 0x66604982e70332 0x15c07b82f10255) (w 0x24c0cc80b10e62 0xfec06d4093940a 0x42c12640db8522 0x1cdc3d587168333))) (q (q (w 0x2ac422b424d8dee 0x12040be83990216 0xa4609280e9060a 0x22449587bb0685) (w 0xbc61b8824c85cf 0x94c104800905ce 0xcc4092839f07ce 0x152a129c0e90962)) (q (w 0xb9c0be820902c6 0x162406141638332 0x6540be810b0a6a 0x56c1318a088187) (w 0xf9c2a580c315ea 0x58c1b78639049a 0x49412981190012 0x24c0bb84b10662))))) (q (q (q (q (w 0x138c2e880a901d2 0xbc2054c25301f2 0x7f40cc882107ce 0xbbc17483310336) (w 0x24c07481250152 0xbf41d282488153 0x282061c2f305f6 0x6bc1938135025e)) (q (w 0x97c0be831b020e 0xe5c1d5808d017e 0x2242046c08f0452 0x56c07240a18c26) (w 0x39617982fb0492 0xe5419481cb06b5 0x41c0cb810304ce 0x55c140825f02fa))) (q (q (w 0x5dc05d833101ca 0x14ca072c0a90126 0x2402784570ae6 0x63c11382210206) (w 0x97c0be8107032e 0xcc406181570502 0x24c0bb80a901ca 0x8e404682668153)) (q (w 0x74c0fd81c30102 0x21e44c6878d022e 0x24c0bb80e90176 0x20841a58052811b) (w 0x7ec07080850fba 0x26343c6811d022e 0x2a4079808d10f2 0xcec14540538126)))) (q (q (q (w 0x3a411c83610496 0x8c07b82c0811b 0xd0419382950012 0x78440c832505e6) (w 0xdf4046811b0232 0x2ba2046c0e903de 0x38c08580a98076 0x7441db833f02fa)) (q (w 0x30e03f801b0162 0x30c05480e31411 0x24c04680b103a2 0x1e3420140c380a6) (w 0xbf4061822d02b6 0x24c029801b03e6 0xe6419c84128187 0x39624081250522))) (q (q (w 0x6340728385020d 0x38c1604103811a 0x9ec1bc8a0900f6 0x2340e881250826) (w 0xbd203dc0f50206 0x206408583250ab2 0x28141f0807b045a 0x1ee02980930186)) (q (w 0x2ba2046c01b0011 0x65c13f80f71116 0x174408b898d01f2 0x14c03d811909c6) (w 0xb0c21c82c08187 0x263407c81450372 0xc94116807b022e 0x24c061810b1032)))))) (q (q (q (q (q (w 0x42c40c83bd00a6 0x40e04980530186 0xbca097c7b30dad 0x2bd4097413585fa) (w 0x8b40ad81030f12 0x46404681170186 0x14c049807b0236 0x1ee13b83f880a7)) (q (w 0x23604487db04d9 0x24e37884fd0df1 0xc4c370846500c1 0x98c3bb406185fa) (w 0x1c94030828503fa 0x98c0fe40c38e8a 0x26343c682730626 0x14c06187308207))) (q (q (w 0xba061c3310206 0xf2442d80e1068a 0xec37b82830e4a 0x138c2e881bd0e8a) (w 0x1c14331836f0c72 0x281407480530186 0x2404482a0805f 0xbc061c1230756)) (q (w 0x1cfa017c33101de 0x40e141871706f6 0x1682017c02f1201 0x1cc2097c1bd01d2) (w 0x3e4020402f805e 0xbe502802f0083 0x22420b1c7e30345 0x38414d418d83d6)))) (q (q (q (w 0x19c09e8195808e 0x190c4978ae68337 0x68a0e9c36f0836 0xe220c4c1630312) (w 0x8c1a441fb81f2 0x1c4c2ab42099446 0x92620c82d28443 0x622125c2cd0e15)) (q (w 0x92437b41898676 0x2041a482668493 0x26343c681150386 0x3a417281890492) (w 0x7f208ac02f00a6 0x28440cc817d060a 0x11c20d806701f2 0x14c19886f701c2))) (q (q (w 0xbc08a817701de 0x1cfc0de822282ef 0x45401d80b1038a 0x20ac202861c8313) (w 0xf1c28183770b66 0xf7411e836706d2 0x1acc39f861f128e 0xec392874d0d32)) (q (w 0x138c25d86130d0e 0x4540bb802f010a 0x5de37b818900a6 0x6261e488a505b5) (w 0x2143c681770e61 0x18417a4085805e 0x216c06480f904ba 0x5de27185d101c2))))) (q (q (q (q (w 0x24240bb815b00dd 0x138c2e887250dee 0xbe042802f00a6 0x95c20283d11639) (w 0x2e422f83cd13b6 0x1a6438b873f0c3e 0x138c2e887250e9a 0xbc37b836f0c86)) (q (w 0x1cc408a808500a6 0x1a2c24c8730805f 0x3cc08e87dd0696 0x2017c085005e) (w 0x2c40d181630006 0x19c156408581d2 0xcec0c8834109a6 0x19c41f78296822b))) (q (q (w 0xbf408a823f0e66 0xd24179898d0dae 0x6c0ee81f9076e 0x1c6c19d80e9005e) (w 0x1f94047411580a6 0x21408a81a302c6 0xf8401780530676 0xec5084085805e)) (q (w 0x21400d80b1024a 0xd2208ac02f00a6 0x1b8409580f501ee 0x1cfc4718b45037a) (w 0xec39b87250e2e 0x1c14331836f0c86 0x454042802f00a6 0xbe01783e10e62)))) (q (q (q (w 0x762029c4ab0311 0xd0a042c17d062a 0x11d406a41159256 0x12c4173822a81ab) (w 0x35403f80bb0186 0x72c0fb40bb805e 0x6ac1da40d58652 0x7fc12f82690322)) (q (w 0x354133801f020e 0x8e411483ab048a 0x7e01780e9011e 0xbea06ac1250455) (w 0x7c25880d504f2 0x13c16c411d8662 0x2408e845b009f 0x7c25880d50246))) (q (q (w 0x18e4212411d8662 0x11e424e836f085a 0x992091c82107ce 0x109421681cd0066) (w 0xc641d2836f0c72 0x11ec34080cd06b2 0x18e4212842d093a 0x1417a82fd06de)) (q (w 0xc091882107ce 0x47401780bb003e 0xc41082790662 0xcc405d801f023a) (w 0xce48481f08007 0xfe2066c36f0b72 0x1cc199411d85d2 0x13f438f40738bce)))))))) (q (q (q (q (q (q (q (w 0x134a091c71d0e4e 0x29c4175417780ce 0x66609c8b648323 0x14dc50481b115d1) (w 0x48e09187208357 0x6c604487db03d1 0x1ce25d860d00e5 0xbda0e1c74505fa)) (q (w 0x4c450841cb85fa 0x4c609280e9011a 0x6520e4c1c90aa5 0x284425782fd00ce) (w 0xc0468131050a 0xcc401780e9024a 0x165417e80a0811b 0xf1c08a879b075e))) (q (q (w 0x8b409c89e71422 0x49400184e3011a 0xcc401780e9069e 0x2860e18284811b) (w 0xca08ac157067d 0x16e421e826300ce 0xbc050808d06de 0x744198811502fa)) (q (w 0x50403780cc8067 0x4540be808d0066 0x2842019c1d10662 0xcc414282fd0336) (w 0x23600180e9024a 0x18c441884430505 0xd7401e80ad0b62 0x16e4070885b1212)))) (q (q (q (w 0x1c14331836f0c72 0xd1437b803d8e8a 0x23400580890792 0x3a401981bd0662) (w 0xeec05c87168113 0x5fc574408d81c2 0x236484808d00ce 0x28637681c90df1)) (q (w 0x138c1b785b90119 0x6f419887450142 0xc044839d0066 0xa12050c12501d2) (w 0xb1445840ad8ab2 0x253404d88910372 0x216c01e824b141a 0x2b4005874501c2))) (q (q (w 0x224050822d0dee 0x12ec1b7860d0b72 0x6f419880030066 0x23437b403381d2) (w 0x42c1b784e30b72 0x4540be810b1462 0xcc0e880e90006 0x242437b40038662)) (q (w 0x19c01ec36f0b72 0x15640fe40898356 0xc044822d0216 0xcc407481d10066) (w 0xce07780c28007 0x1bd2001c00301e9 0x1f42044c6f30126 0x6bc083408d86fe))))) (q (q (q (q (w 0x1941934093836a 0xe02080028143 0x2b60a3885b0565 0x5e00b80190359) (w 0x6629482df0835 0x7c061c1170f6d 0x68a00fc0030662 0x8e401981d50fca)) (q (w 0xcc400f80e9011e 0x1edc0d88348803f 0x3360a081328067 0xb0c57f87d705e5) (w 0x5fc15b8a7d04ba 0x139c2fd8067035a 0x38407c80e909c6 0x5f407880cc81df))) (q (q (w 0xc24096831703b6 0x53407740cd829a 0xd2400b802301e6 0x7e001801f0f6e) (w 0xdd2077c6af0d39 0x2ec3db810b829a 0xcc40178003003e 0x1edc08b810a8177)) (q (w 0x7c001802f0176 0x53409d80ee803f 0x1f608b807c8177 0x244c27b842d05b9) (w 0x1edc07980e10fea 0x9fc131817c81df 0x7c077411583a2 0x1f92001c02f0006)))) (q (q (q (w 0x8e41b083b70676 0xc017801d011e 0x46c004401f81d2 0xbc00e808f8232) (w 0xf8200ec01f0006 0xc00e81630676 0xb0200ec01f05ca 0x38c024801f8912)) (q (w 0xbf40178381076a 0x6c03f83b703e6 0xfec15240498006 0x1272077c4790616) (w 0xf1c1e4811f06d6 0xb041fd81290686 0xbec13f87bb0182 0xc64017807f076e))) (q (q (w 0xc00d81f30546 0x5240338ae88183 0x30406782bf023f 0xd64201822d0006) (w 0x27d40f982fd01de 0xdbc2dc802f0f76 0x1fc1db82fb04fe 0x12400183e10036)) (q (w 0xc0178435003a 0x38c0b786b28093 0x100c116824102fa 0x1d1417e8309062e) (w 0x306001801b03e6 0x19c0a480cf003d 0x6c09282e91422 0x7e17e836f0b72)))))) (q (q (q (q (q (w 0x7c17d81e5076d 0x404182817d01c6 0x7cc024801d005e 0x284200fc0030036) (w 0xbec0de812302ee 0x100c1168151076e 0x7cc17e801f0dc2 0xf84024801d0036)) (q (w 0x16a00fc0c10006 0xbc024801f0216 0x21200fc003003a 0x126185830501b6) (w 0x25429081390a69 0xbec3dd827f0092 0x6c03f81f3076e 0x2842024c02f0006))) (q (q (w 0xc00d81250332 0xc9417d405b8a0a 0xc3429b8819010b 0xc024805b03de) (w 0xcd200fc01d003e 0x127445a858f0786 0x2084017847908ae 0x3ac1674049824a)) (q (w 0x2563408a4c80b7 0x1174171841f0e7d 0x16c04a833d06da 0xe040be86e1050e) (w 0x8ec160817f01c6 0x14b420182c3034a 0x1a1c3a282a9005e 0xde41db81d10976)))) (q (q (q (w 0x494410827f07f6 0x12400181f305fa 0xbc0df84b101aa 0xf82024c01d003e) (w 0x49402480050826 0x12600e801f0006 0x9ec28e804f0825 0x7c024836105f6)) (q (w 0x9f2024c003003a 0x47a027c275023a 0xb0c11682c1019e 0xdbc2dc852d0806) (w 0xea4257869c80b7 0xbf40be80e300b6 0x13c17a833f001a 0x74400e8003005e))) (q (q (w 0x134c03b85ae809f 0xe0414386e102ea 0x38c0d2823b02fa 0x117c02d852d0806) (w 0xdbc2dc81d10e8a 0xbf40de81230442 0xbd40a583e100ba 0x16e41108123005e)) (q (w 0x6f41b786430c72 0x124027800307c2 0x1aca024c01d003e 0x12419283b704c6) (w 0x13c1f0822107b2 0x7c0de81d1024a 0x3d40018745003a 0x1260808084803f))))) (q (q (q (q (w 0x5f417e80e300b5 0x13e0e8833f05ea 0x2acc24382cb0b25 0x97c17483250a6a) (w 0x2ec063804f04ea 0xc017801f07c2 0x514504404f83a2 0xbd203bc1d101c6)) (q (w 0x6aa02dc05b05fa 0x16c13a825f0076 0x2ec0e8804f00ee 0x74001802f003e) (w 0x100c11686a8809f 0x7bc02482f705fa 0x7c05d801d009e 0xf8200fc003005e))) (q (q (w 0xc47c851f0766 0x7c17681d1003a 0x4a41194049805e 0x6c13f80b51422) (w 0x4940e8801d0006 0x12400f82ed05de 0x13ec090873e809f 0x16c01c859480b7)) (q (w 0x6f407c804f0e4a 0x12400f82ed003a 0x79a01cc00307c2 0xb041618ae9045a) (w 0x106c03380cf0093 0xc0439f404f828e 0xe400e8745037a 0x24f201cc00307c2)))) (q (q (q (w 0x2bc153856d0b12 0xaec0be827f0a6a 0x12407180f7028a 0x51c20d8067019e) (w 0xdbc27185b90c26 0xbbc0e880f9018e 0xe41f080bb05da 0x126001801f005e)) (q (w 0x184c1b785b9009d 0x2ec17780f909c6 0xbc0248077003e 0x76001801d0072) (w 0x100c116888b044d 0x3e409a836f0b72 0x4ca01cc01d003e 0x5f400481930062))) (q (q (w 0xc0968309062e 0x7c089810f029a 0xe40a986e105e6 0x1dc41db4031803a) (w 0xc018801f0036 0x51c033812a8073 0xaf4024c36f0b72 0xc400f801d01f2)) (q (w 0x1f402e401d8006 0x7c0178039003a 0x5f2001c00307c2 0x8b4448401d860a) (w 0xa0a00fc13f15d2 0xddc00f817d067e 0x184c331819b078e 0x7440de84e30e0a))))))) (q (q (w 0xbd417e82390006 0x1bda00fc745140a 0xbe37087251052 0x1c9437b83ef01cd) (w 0xf1c1bb82828063 0xbf4382819b0cc6 0xe1c077823905ea 0xe63a28239081e)) (q (w 0x5ac01a81110e49 0x1bdc2f380e10836 0x66c1e483450322 0xbd41b7863905fa) (w 0x6f400f80390e8a 0x73 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486484159240810315873),(1,1884206),(6,139100167577754),(7,1139543212648259791),(8,8265123192968470331414),(9,1950085030084870158),(11,129201811284014),(12,8302021234749604102170),(13,13893034119),(14,139100905898152),(15,594278926340652750701310722094),(17,129202750808110),(18,1139543212647940268),(19,3154378769),(21,16107044897),(22,307043890308155370335036063782),(23,1288149352410480672),(24,119858982182982),(25,932338591756304417),(26,68009715026031669142495374),(27,4543715363933071692003986176606342),(28,39881038782999409891223348324086431776),(29,1171502),(30,12214075406),(32,12215083040),(33,3911173644627768205335),(34,6774587278111732264376281950470158),(35,2147663886),(36,765703199205359642),(38,1035883995830911000),(40,1053945678844493871),(41,7261726632733512483762764874866791),(42,111607343079438),(43,1080990366688133217),(47,86447051548520945018994714),(48,1139514616083865632),(49,1540350929529626712),(50,131953543487632),(52,123705595404377),(53,68009604453651418717520008),(55,13825605647),(57,9335065911276333400096),(61,626470204061502298493289652339),(63,14698537099),(64,79724190687278),(65,9298240006267967348906),(67,68722698330144),(68,623994323983120690773282439210),(69,648596970684858415),(70,264943047459254590183609352198),(71,14698111110),(72,43433863675930),(73,93469830881326),(75,1245217),(76,1843233),(77,1441214006856851488),(78,72542227618888097842954287),(79,139100503122067),(80,76171181924154666487349392),(83,111834272426507672301527059),(84,11812519982),(86,10552465451750323912730),(88,13892927534),(91,12617703571),(92,1288072927828508679),(93,132506251018273),(94,12765709912188456771610),(97,14698111009),(98,626463855503722754023441506419),(100,6493501639416145510422),(101,1008903634651824161),(102,3833813697249213044144644248944673),(104,2332742040212813377453618920423446),(105,130870426294833415283015702),(107,13824811023),(111,85219869425755),(114,42041724006834579208170210691854000174),(116,15771983918),(118,981898528690495634),(121,12214255649),(126,127004801294382),(128,139103321907373),(129,109417084888099263322398762),(131,96768433111086),(132,2535563673064596115035311561048091),(133,8634089656272888766497),(134,3320540048901900681222),(135,10537361555),(136,10469728283),(137,10537361547),(138,810741950969946158),(139,14698127515),(140,14698111123),(141,14698111115),(142,626470204061466269696270884979),(146,11476754478),(147,1053956123802296367),(149,93469629595694),(151,623994323614131779301460934702),(155,465519862336850895076083253388),(156,97318255845422),(158,113809185431598),(159,127004935774254),(162,97318256042030),(167,113809922834465),(170,856725237611053849034976133146),(173,132503030603822),(175,810742502336348206),(177,8670987648019868114990),(179,132503836139566),(183,932341891030196270),(185,13578424996245335941165),(186,222104838832168),(189,1080992018774425760),(193,9664061455),(196,886441239347352598115571785826),(197,1040428282355720238),(198,1441178272057876512),(199,103365905563694),(203,792727003308638254),(207,101716235460654),(208,7637438494102201303062),(214,129203757498414),(217,62125561348110),(220,3758489632),(221,1085491219147202705),(223,15101288481),(226,128658296430691),(229,11409768509),(231,1342130966025822218),(232,11611234350),(233,8043600134496430850074),(235,50032745381907),(239,57128497300358411217584175),(240,986385086827159598),(241,127007485648942),(246,819754100241612915),(253,7018421895296153359916524528099360),(256,8671010126431492587566),(258,544755278406032920444406988938),(259,139103322177569),(260,8670951584584541749294),(261,1085480771034398735),(270,1053940179675463727),(271,1040428280677720110),(274,8670987648018660163630),(283,508963386433069073),(284,129204562903086),(289,1085494515199189038),(291,1040445324785672238),(295,517972787999858726),(298,50029926727699),(300,932338592495321134),(301,68725584314397),(311,13825064993),(312,13651108587333000847410),(314,12282405043),(315,12148170899),(319,94018043166766),(321,13356577745122257092650),(324,15975627996160028049430),(327,579422134675010628176915095598),(328,42041723969692448393505756393937723438),(329,8523382166934332252206),(330,12416622762),(334,58830448975883),(335,747771098652333547634081218592),(341,61484056214734356912435675570136080428),(343,16980385825),(348,132506654679086),(356,10201014327),(360,1896135297608646678),(362,103916265455784),(363,6973085458485666381838),(364,93468824289326),(365,9298244509318241706126),(368,62127708954656),(372,12685041835),(374,12684976283),(377,12617924778),(378,12617924762),(379,12617859226),(380,103366039781530),(381,11946770586),(383,5132043911671826842771677682745459),(385,1135035756541722666),(386,16980091061),(387,108206498447123605403295782),(388,12685058205),(392,130306021105862),(393,16980091037),(398,12617859219),(399,9298240006267967193242),(400,96723400707168349325598752),(401,168229104672791),(402,100617327837352),(405,1135035763589234803),(407,981896331814846620),(411,1918682085887265816582),(412,120410080772243),(413,15436898419),(415,139100369076378),(419,563013182521303119),(420,10537361542),(422,30790016974870),(424,70730204047595803461148726),(425,12027736552154121953286),(426,1892466),(427,420),(430,5503500310),(439,428),(440,343),(441,846776797584769139),(444,1053962723153600659),(449,12147990675),(453,62126165450784),(454,1085496717511073962),(457,10552596076484711604256),(461,132506923581613),(464,1139510772894089331),(467,981888084269564047),(469,12148097178),(472,6715299420213562572826),(474,123709756686493),(475,100617327558790),(479,12987070831177367224352),(491,11806479219253095694365),(496,1499250),(497,11437499269896189689875),(498,517972787932479526),(504,1139543209493766259),(506,1139540460714754163),(508,76473413581726354863652979),(512,123702776389665),(513,4026925088),(515,1085491217066860689),(516,112443752373284640605503538),(517,1013429773462618145),(519,1013430326574817395),(521,70730241049186286936604787),(525,2147696662),(526,8634112154473641828406),(529,26391433527334),(544,463901001410535438),(546,43433863675926),(551,9335115471219240435867),(553,50033081049117),(559,1288079526508888075),(560,4243233078743476396079),(581,950359589014364275),(587,463901001343385614),(591,1441251946517626912),(598,63228093358106),(602,1053969871657287846),(605,413),(612,124807925784691),(618,1837530227665338408),(625,432),(635,123705595469969),(642,8892384612299277197510),(643,30830486416546749686562822),(648,9335137998015014060238),(650,1139539912234213546),(653,3691249690),(656,1135037413930401981),(660,927841588460388378),(662,4026990624),(669,100065759068192),(681,70729761325728686972256298),(682,517973337956999210),(693,139103053250593),(695,1139531116342100001),(697,130307833176253),(699,138553499271261),(705,131945422250016),(710,170427993702438),(723,213856219643910),(725,218254266155014),(727,222652312666118),(728,224851335921670),(730,3449143),(732,3514655),(739,3383583),(742,10402324512),(743,3691249678),(744,3547423),(758,3547439),(765,3547447),(772,13208332681418425950255),(777,3547457),(780,3318087),(790,3514703),(796,3514711),(798,13356005721448725102666),(801,3514715),(806,3514721),(810,3449191),(811,3481959),(815,123708950970510),(817,3481963),(827,3449203),(832,123709890977992),(840,127007485730951),(844,138553095626845),(846,10470162465),(850,113259361976353),(881,138548935098401),(898,424),(936,16107962574),(939,68722698223645),(958,1441214006924009504),(966,15033565217),(969,1139543212648317130),(975,139103322202272),(976,3481903),(977,416),(979,100065961238662),(987,1277985),(995,58830449360938),(1000,1918659564040838266886),(1001,32340684347767820887670790),(1012,1139543212648317098),(1022,3416427),(1036,132503030833198),(1040,8634062630277010899082),(1047,1441220603993653277),(1068,126457730384072),(1070,188022394601527),(1074,170428060852274),(1082,1135039612953886924),(1096,175925887369248),(1099,128108541304966),(1104,1558314196654506013),(1127,119857237147681),(1129,10470228001),(1131,1135039612953878729),(1132,856725234659007280464064102416),(1136,270242368068960270),(1138,188024206442515),(1154,129207784562827),(1159,13893156879),(1161,123709554925713),(1166,139104396075184),(1175,1558308699096301594),(1187,14020966716625668972576),(1189,213308745850927),(1193,222104838873135),(1222,15033663521),(1226,31131758528153741401669642),(1234,126458401448070),(1236,113259361722383),(1259,119856431841313),(1264,15033630809),(1268,123709756276893),(1270,927841582420713487),(1281,129207314800782),(1282,1835041),(1297,981870491076845706),(1300,927826745054322822),(1336,12215058455),(1337,126456051392551),(1342,170428060852262),(1373,108816532138533191453835302),(1377,222654258888719),(1386,123323641973908741550309414),(1388,234214121812410383),(1391,123709823328401),(1402,13825605729),(1407,12215058489),(1410,62126433886240),(1416,307042983687456023622700843014),(1428,134702188298408),(1434,132504641413265),(1456,13288718414),(1461,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554648 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x13e0a689e9029d 0xfec05982930409 0x1edc001847b076a 0x53a02dc14d081e) (w 0xe402d805d8216 0x7e11c8125003e 0x7c01cc1e304fd 0x7e00183550006)) (q (w 0xf4184811500dd 0x104c1b785b9005e 0x8e417a8125003e 0x3408a869c807b) (w 0xd1c356405b867e 0x45435289d70d6a 0x54c0ae86e10612 0xbd4209803d00b6))) (q (q (w 0xf611c801f024a 0x23202dc01f0ea1 0xb1411d82830172 0x14b420187170e7e) (w 0xbf403986f70136 0x184c1b785b9037a 0x7c382866309c6 0x16c3a280a30472)) (q (w 0x1a7201ec2f5007a 0x342b588d315be 0x6f40df8102801b 0x3411c87050cc6) (w 0x7c01e8a050e8a 0x3617d800306aa 0x47200fc0390005 0x3400f827701d2)))) (q (q (q (w 0xddc181403983a2 0xf2201ec3390e8a 0xf401883450076 0x7c01c80e9037a) (w 0xbfa01cc00d05d2 0x1ec07482e903a2 0xf607482e903a2 0x32457f84f700c9)) (q (w 0xbc37b80e110ca 0xdbc2dc81ed0826 0xe43a884e30bf6 0x3412e80e9024a) (w 0x1d144108102805f 0xf4017805b817e 0x6f401c87050cc6 0xbe074800d024a))) (q (q (w 0x5ba01cc03d0019 0x17201ec78d0196 0x5f409f803d009e 0x744001801f04ee) (w 0x40c015401f81d2 0x198c09281bd0826 0x198c02d80e90e0a 0xbc01c801f0e0a)) (q (w 0x3409280e9037a 0x2382006c00306aa 0x7e0b880f114e2 0xb62015c4c7020d) (w 0x2a2006c00d0076 0x1482017c5370986 0x14dc29a84c10622 0xf2426082da8073))))) (q (q (q (q (w 0xcfc17a80390272 0x3a400182b902fa 0x9fc13b81d1001a 0xc15c817d03c6) (w 0xa3a01cc1d1001a 0xa2431d403d81d2 0xdc57f89e110ba 0x384017814502b6)) (q (w 0xa8c18482d50dee 0xbe0e882b902fa 0x10b437b837110b9 0xbc46b8681093a) (w 0xf9c01e800506f2 0x3400188210522 0x3a401c812503a2 0xcfc15c817c805f))) (q (q (w 0xd44375403783a2 0xbc195404f8df2 0x3a401c803705ea 0x1bb2017c003001a) (w 0x82c2e740378aa6 0x9fc27d80fd006e 0x5f459482770b22 0x3400182b901ca)) (q (w 0xe407481d1037a 0xcaa01bc02f05d2 0xae40be8277007a 0xbc0e88003001a) (w 0xbe0748039006e 0xae413f838302f9 0x26343c6815b043e 0xc0e8802f0176)))) (q (q (q (w 0x59c0be402f801a 0x3412182f70756 0xc1aa802f0006 0x12b2017c041001b) (w 0x6402f403788d6 0x263200cc36f0b72 0xdc3714039855e 0x43c01c86e1119e)) (q (w 0xc0f1827f0232 0x1e7c4c6403781f2 0x55201cc14d022e 0x584168842d040e) (w 0xe607c803901c2 0x117435288d913ad 0x4bc37084a11226 0x5840ae8153085a))) (q (q (w 0xe406180e105a2 0xdc1b783570c86 0x3e4017814d01e6 0x13a01bc0e9001a) (w 0x87c13f403d8a36 0x26343c6810f02b6 0xc01b802f0176 0x19c014402f801a)) (q (w 0x106c2dc80cf028e 0xbc1aa402986de 0x2bc00f402f8006 0x67c0498009045a) (w 0x19c025813d0316 0xbf4182815f02fa 0x343d383a10692 0x7e0178003048e)))))) (q (q (q (q (q (w 0xcbc12c84c90795 0xde112831d074e 0x1294308842d05a1 0x1ac538816d093e) (w 0x288c11680af003e 0x62c0cf80930012 0x57c0be804b027a 0xdc1d08515060a)) (q (w 0xc123808f0692 0x28200fc02f001a 0x4ac083813d03fe 0xdc00f8083098e) (w 0xc123808f0692 0x2200fc02f001a 0x23c00640378232 0x4ac01080288083))) (q (q (w 0xc02080fd002e 0xa6017800d01f2 0x122020c4c70359 0xa40b180f9098e) (w 0xc006802f003e 0x641238008803f 0x3e400181190236 0x2c200cc02f001a)) (q (w 0x7ec0064029805e 0xdbc32185b90032 0x224200cc01f0052 0x171c306801f85fa) (w 0x1bdc03583b08093 0xbcc12e82990e62 0xa540568af50092 0x24011801702fa)))) (q (q (q (w 0x784116815b1032 0x3e408c811b071a 0xbc00c8243001a 0x58a011c0290006) (w 0xbc01480230056 0x102015c003001a 0x58c015815b1452 0xc00680290046)) (q (w 0xec09540238032 0xc017802301fa 0x7600e818e8047 0x784015c15b0a51) (w 0xbc00c800d01f2 0xac00e403b8052 0x90c00680f90742 0xa4001802f0032))) (q (q (w 0x3407c803c8033 0x6401d80290046 0xbc019800c8033 0x3341b9401d8032) (w 0x804104801700ca 0x43c0898349032e 0x343db8003022e 0x233a00bc019005e)) (q (w 0x1b8437180bd011e 0x190c01c80f90692 0x5ea011c35706de 0x20425a878d036e) (w 0x3f40cb812b0042 0x7400b8023000a 0x534017800d0006 0x1e32002c01901e6))))) (q (q (q (q (w 0x43c0cb40178176 0x2ec00b898d02b6 0xbc0068019000a 0xc2bc800306aa) (w 0x1619d831e8007 0x3639b82370d65 0x1c143d08a7316d5 0x1d1400181bd002f)) (q (w 0x5e00b87448033 0x760238043028d 0x6400181cb0b05 0x15bc24582fa8043) (w 0x10b410387308047 0xd5c070816105a2 0x6401080f30046 0x25c01a800c8047))) (q (q (w 0x534001844100ce 0xc39882350e6e 0x118438b400d82c2 0x1b8439f800d0e6e) (w 0x3cc3a28153000a 0xc00c80230042 0x98416282b0800b 0x660de82fa801b)) (q (w 0x1419d839b0049 0x8e53980028043 0x9639f802d07c9 0x29c06e82310fa5) (w 0x16e40238441003a 0x16d4006867706de 0x714155402986ae 0x83c0dc840303d6)))) (q (q (q (w 0x195c29280250052 0x1cdc1ab86770e0a 0x8e001857d0046 0x96109820d0025) (w 0x84011c0230ded 0xe8c5884021800a 0x86c2aa87c7030e 0x72014c7050f42)) (q (w 0x21a00ec36f0b72 0x75c56187d112a6 0x280c39283c706ee 0x5f438b800d033a) (w 0x19c03a807900e2 0xc0c2874d003a 0xcec1cd84e50042 0x1cdc1ab85b5000a))) (q (q (w 0x16c456a40218dee 0x29c06e81a7038e 0x19dc0238441092e 0x195c0c284bd06ae) (w 0x1e45b0402b8e0a 0x1824015834500ce 0x195c29281c50e7e 0x1bdc00187370e0a)) (q (w 0x1632010c0050042 0xc1ab85b5030a 0x2aec0d48a7c805f 0xaa019c185097a) (w 0x1352015c01d0956 0x541b281a70b62 0xe61f2824f0432 0xee033805313d9))))))) (q (q (q (q (q (q (w 0x9ba00cc019092d 0x15041ae83450792 0x1e4561865b0066 0x974135801900ce) (w 0xd5c32b85b5056e 0x149400181850e0a 0x1401080f301c2 0x54c0ac804c800b)) (q (w 0x84002801982c2 0xc1078016800b 0x860de83aa802f 0x61400280170846) (w 0x1cdc00184e5003a 0x38406840178dee 0x1df4163873f16d6 0x1e8425d860d0e8a))) (q (q (w 0x1bdc39b81850e0a 0x108a00bc003002e 0x1e8410b403d830a 0x7c17c40418e0a) (w 0xf40de802f04ba 0x7e00184bb0c1a 0xa1c017826b0fa1 0x8c40388075000a)) (q (w 0x7c272801d045e 0xf8a00ec0030e6e 0x8401e401f81b2 0x7600e86f68043) (w 0xcc255818d039d 0x16ac2d885e30cba 0x614292801f00ea 0x183401e8441007e)))) (q (q (q (w 0x16d438286570976 0x5c001873706ae 0x7c56c802a805f 0xd5c2da8525050e) (w 0x5c002802f030a 0x7e0018737003a 0x71c0e080a71329 0x1e840208219008e)) (q (w 0xae1ab86770e0a 0x1bcc38286570075 0xe41178994805f 0x29c14e8525050e) (w 0xbc02381470056 0x1e841b785b9050e 0x1bc41ab86770e0a 0xf92017c6f3083a))) (q (q (w 0xddc1a284ef004a 0x19c4f683c70792 0x198c27182870056 0x1bcc20e86f10e0a) (w 0x265400a84be804b 0x51c053829d0b5e 0x195c1b785b9008e 0x561ab86770e0a)) (q (w 0x844107802d097d 0x941178953002a 0x1074379802f0afa 0x1c1432b801f0de2) (w 0xa1c0018017003a 0x8400c4015800a 0x1400a80f30006 0x16d41968a7c800b))))) (q (q (q (q (w 0xc00c818506ae 0x16002801501e6 0xddc0e940158b9a 0x51c0338a03078e) (w 0x2441b786eb0b72 0x1407c8003002a 0x1e4c176844e802f 0x6628887e90a1e)) (q (w 0x2c14191828d0811 0x19dc25d860d0efa 0x8c37a401d86ae 0x19ec2fa841d003a) (w 0x19dc20d80a71586 0x1407c814706ae 0x5c00184e30ba2 0xc1a00ec57d002a))) (q (q (w 0x1bd4044863d0426 0x1e8c3fe83570caa 0x19c37986f1083a 0x19c00e81890df2) (w 0x1bc404881470dd6 0x174432a8015083a 0x5c07c84e306ae 0xd32002c003000a)) (q (w 0x1c43e88261058a 0xc0c0814300ea 0x196c0b98174802b 0x1f4c4a98214802f) (w 0x3615a800d058e 0x100c00a81f50341 0x2b0c00682110426 0x138c2fd85ed00ea)))) (q (q (q (w 0x1c9200ac1430006 0x1acc1898165018a 0x3ec1a686e10592 0x50c00a80ab020a) (w 0x146c001806d01f2 0x7610882b4802b 0xc06b80150e7d 0x173a00ac6f70b9e)) (q (w 0x217200fc00301ae 0x2b0c1f988e506a6 0x18e433780170c32 0xdbc25d82c7058a) (w 0x1d1403a838b160a 0x1425b80030b9e 0x7200bc01f0772 0xb24271853b0bf6))) (q (q (w 0x1c941908110803b 0x3c271841b0c26 0x5400f80e1002e 0x20ba007c6f7000a) (w 0x141a00ac94b058a 0xc4392836304aa 0x543ab40118022 0xfbc393810d0b4e)) (q (w 0x280c1a288e50856 0x18e43098143121e 0x7c1b784e30a36 0x1d40388067001e) (w 0x2200ac0030b9e 0x1d5a00bc6b30d22 0x16bc086800d0422 0x1fc21f80170146)))))) (q (q (q (q (q (w 0x146c2f685fb0e7e 0x1b403a807109c6 0x1d3400180e1008e 0x3841dc8010801b) (w 0x60a008c07500e2 0x4432f801d02d6 0x12dc0238067001a 0x7c00a80e1001e)) (q (w 0x1637b8003000a 0xb8438b400d8af2 0xfe2007c0030e8a 0xe2008c05104ea) (w 0x12ac14e8029041a 0x5627185ed014a 0x1d3439b80550f25 0x5e00180790676))) (q (q (w 0x760be8325067d 0x9441fa89a905ad 0x6f4116801d02f2 0x1fa400c850f123a) (w 0x141cd80170e32 0xc006833b001e 0x4c1178014802f 0x244222873f0e6e)) (q (w 0xc29284e300f2 0x3400780170e2e 0x2941a58044802b 0xc03c84e5087e) (w 0x251c0058336802f 0x15f439885770002 0x114c22f86e1080e 0x1acc11680170e4a)))) (q (q (q (w 0x18b42dc80270026 0x12ec343861306de 0x24439b80a501f2 0xc2718079088a) (w 0xc8c296400b8e2e 0x158418785f50a8a 0xe40c389950b5e 0x714009829d045e)) (q (w 0xd5c33b873f0e6e 0x29427185ed00f2 0x2c38b84450122 0x14001800d002a) (w 0x872005c00f0a4a 0x3e001807f076e 0x6f400480b7053d 0xc58282fd05e6))) (q (q (w 0x17b43a28013876e 0x6c19d890509c6 0x460808010802b 0x4600882fd0b05) (w 0x16401a809d026d 0x44c003800302d2 0xf5c37081830026 0x2c1403382fd0e9a)) (q (w 0x1cc400886130366 0x5427185ed00ae 0x2c00687450006 0x14005801b000a) (w 0x1c941df874c800f 0xd9c08440118e62 0x441f784ad085e 0x193439887250d32))))) (q (q (q (q (w 0x2cd40be401186de 0x46419c81df10b2 0xe4c1e380090116 0x6c1cd8003071e) (w 0x3fc4974013920a 0x2404f87250dc2 0x6c482879306ee 0x443a640098676)) (q (w 0x1b8403480628023 0xfbc35988a10376 0x18e43a68725004e 0x4c32180090022) (w 0x139419d836f0b72 0x1400583b9001a 0x3a004c0070006 0x142007c07f006e))) (q (q (w 0x9c4030825d07e2 0x1cfc39b87310e4a 0x2008c3570cee 0x1cc42bb872501be) (w 0xbda000c01b0022 0x123c093831d01da 0x127410188750ae6 0x269429b852f067a)) (q (w 0x4282889706be 0x34004801b001e 0x2c0028003000e 0x1b844f48a048003) (w 0x160008153029a 0x2003c0991409 0xfbc12d4009940a 0x1446786e30dc2)))) (q (w 0x102a005c001055e 0x4004800b0802 0x161f08001800a 0x138a004c00106a9) (w 0x1cdc000800301a6 0x1400486f701c2 0xe 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h15 h31 h32 h40 h43 h55 h59 h60 h61 h79 h95 h96 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2554648 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1114 82),(R (R Z2114 u97 97) u107 107),Z3591⟩,⟨Z332,Z1280,Z2363,Z3861⟩,⟨Z628,(R u32 Z1502 32),Z2757,Z4059⟩,⟨Z922,Z1872,(R Z3198 u61 61),Z922⟩⟩,⟨⟨(R u65 Z127 65),Z1167,(R u43 Z2174 43),Z3649⟩,⟨(R Z405 u104 104),(R u82 Z1329 82),(R (R Z2484 u111 111) u128 128),Z3901⟩,⟨(R Z667 u79 79),Z1545,(R Z2804 u114 114),Z4129⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R u63 Z3272 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1202 32),Z2283,Z3737⟩,⟨Z455,(R Z1388 u95 95),(R u123 Z2628 123),Z3931⟩,⟨(R u15 Z725 15),(R u98 Z1739 98),Z2932,Z4161⟩,⟨Z1027,(R (R Z1984 u47 47) u55 55),Z3445,Z1027⟩⟩,⟨⟨(R Z294 u66 66),Z1239,Z2331,Z3803⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1469 u31 31) u61 61),(R (R Z2697 u114 114) u124 124),(R (R Z3959 u60 60) u124 124)⟩,⟨(R u32 (R u15 Z787 15) 32),(R u40 (R u34 Z1800 34) 40),Z2972,(R u32 (R u15 Z787 15) 32)⟩,⟨(R Z1070 u81 81),(R u40 Z2029 40),Z3517,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1121 82),(R u34 Z2125 34),Z3596⟩,⟨Z345,(R u18 Z1290 18),Z2368,Z3874⟩,⟨(R u15 Z633 15),Z1509,(R Z2776 u50 50),Z4064⟩,⟨(R Z941 u17 17),Z1880,Z3220,(R Z941 u17 17)⟩⟩,⟨⟨Z139,(R (R Z1180 u95 95) u119 119),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3670⟩,⟨(R u1 Z421 1),Z1341,Z2488,Z3909⟩,⟨Z695,(R u32 Z1617 32),Z2872,Z4135⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1918 34) 40),Z3318,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1214,(R (R Z2300 u47 47) u61 61),Z3756⟩,⟨Z497,(R u32 Z1400 32),Z2636,Z3937⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u43 Z1754 43),(R (R Z2938 u59 59) u61 61),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1043,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3462,Z1043⟩⟩,⟨⟨(R u15 Z302 15),Z1248,Z2337,Z3816⟩,⟨(R (R Z564 u79 79) u107 107),Z1478,(R (R Z2721 u55 55) u61 61),Z4034⟩,⟨Z818,(R u40 (R u34 Z1811 34) 40),Z2998,Z818⟩,⟨(R u18 Z1077 18),(R u43 Z2067 43),Z3538,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1135,(R u98 Z2145 98),Z3616⟩,⟨Z380,(R u18 Z1303 18),Z2374,Z3882⟩,⟨Z651,(R u32 Z1514 32),Z2782,Z4109⟩,⟨Z951,Z1893,(R (R Z3225 u125 125) u128 128),Z951⟩⟩,⟨⟨Z175,(R u32 Z1187 32),(R u43 Z2228 43),Z3706⟩,⟨(R u65 Z440 65),(R (R Z1363 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3915⟩,⟨Z715,(R u32 (R Z1628 u31 31) 32),(R (R Z2907 u119 119) u128 128),(R (R Z4139 u60 60) u124 124)⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),Z3327,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1227,Z2320,Z3765⟩,⟨(R u15 Z513 15),Z1423,Z2654,Z3945⟩,⟨(R u15 Z779 15),(R u43 Z1766 43),Z2948,(R u15 Z779 15)⟩,⟨Z1051,(R u40 Z2016 40),Z3467,Z1051⟩⟩,⟨⟨(R u15 Z314 15),(R Z1259 u17 17),Z2345,Z3829⟩,⟨Z612,(R Z1494 u95 95),Z2736,Z4044⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1839 98),(R (R Z3015 u114 114) u124 124),(R (R Z827 u79 79) u96 96)⟩,⟨(R u18 Z1088 18),(R u43 Z2077 43),Z3553,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3635⟩,⟨(R Z401 u104 104),(R u82 Z1322 82),(R u40 Z2453 40),Z3886⟩,⟨Z663,Z1533,Z2793,Z4113⟩,⟨(R Z966 u81 81),(R Z1901 u97 97),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z966 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1196 32),Z2262,Z3722⟩,⟨(R u65 Z447 65),(R u123 Z1371 123),Z2610,Z3923⟩,⟨Z719,(R u34 Z1719 34),(R (R Z2911 u104 104) u128 128),Z4157⟩,⟨(R u82 Z1011 82),Z1958,Z3337,(R u82 Z1011 82)⟩⟩,⟨⟨Z275,(R Z1233 u96 96),(R Z2327 u125 125),Z3793⟩,⟨(R u15 Z524 15),Z1447,Z2680,Z3955⟩,⟨(R u32 (R u15 Z783 15) 32),Z1791,Z2958,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1063,(R u40 Z2021 40),Z3493,Z1063⟩⟩,⟨⟨(R u15 Z320 15),Z1268,Z2358,Z3847⟩,⟨Z618,(R Z1498 u125 125),(R (R Z2752 u119 119) u125 125),Z4049⟩,⟨(R u82 Z907 82),Z1854,(R u127 (R u123 Z3062 123) 127),(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),Z2096,Z3578,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),(R (R Z2116 u97 97) u107 107),Z3593⟩,⟨Z333,(R Z1285 u81 81),Z2364,Z3866⟩,⟨(R u15 Z630 15),(R u32 Z1503 32),Z2762,Z4060⟩,⟨Z924,(R Z1874 u33 33),(R Z3199 u61 61),Z924⟩⟩,⟨⟨(R u65 Z128 65),(R Z1176 u95 95),(R u43 Z2185 43),Z3651⟩,⟨Z406,(R u82 Z1331 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3902⟩,⟨(R Z668 u79 79),Z1546,(R Z2805 u114 114),Z4130⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),(R u63 (R u32 Z3273 32) 63),(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1205,Z2294,Z3739⟩,⟨Z459,Z1394,(R u123 Z2629 123),Z3934⟩,⟨(R u15 Z735 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2933 u59 59) u61 61),Z4162⟩,⟨Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3456,Z1032⟩⟩,⟨⟨(R Z296 u66 66),Z1242,Z2332,Z3806⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),(R (R Z2699 u114 114) u124 124),Z3960⟩,⟨(R u32 Z793 32),(R u34 Z1801 34),(R (R Z2989 u50 50) u60 60),(R u32 Z793 32)⟩,⟨(R Z1072 u81 81),(R u40 Z2031 40),Z3521,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R u34 Z2131 34),Z3613⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),Z2369,Z3875⟩,⟨(R u15 Z634 15),Z1510,(R Z2778 u50 50),Z4104⟩,⟨Z948,Z1881,Z3222,Z948⟩⟩,⟨⟨Z172,(R (R Z1181 u95 95) u119 119),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3684⟩,⟨(R u1 Z423 1),Z1343,Z2499,Z3912⟩,⟨Z700,(R u32 Z1618 32),(R Z2881 u55 55),Z4136⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z3321,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1215,(R (R Z2302 u47 47) u61 61),Z3758⟩,⟨(R Z509 u66 66),(R u32 Z1406 32),(R Z2643 u119 119),(R (R Z3938 u60 60) u124 124)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u43 Z1763 43),(R u123 Z2940 123),Z4166⟩,⟨(R Z1044 u17 17),(R (R Z2010 u111 111) u119 119),Z3463,(R Z1044 u17 17)⟩⟩,⟨⟨(R u15 Z305 15),Z1251,Z2339,Z3817⟩,⟨Z565,Z1479,(R (R Z2722 u55 55) u61 61),Z4038⟩,⟨Z821,(R u98 Z1827 98),Z3001,Z821⟩,⟨(R u18 Z1081 18),Z2070,Z3540,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1141,(R u98 Z2148 98),Z3619⟩,⟨Z387,(R u18 Z1306 18),Z2375,Z3883⟩,⟨Z652,(R u32 Z1515 32),Z2783,Z4110⟩,⟨Z960,Z1894,(R (R Z3226 u125 125) u128 128),Z960⟩⟩,⟨⟨Z176,(R u32 Z1190 32),(R u43 Z2230 43),Z3718⟩,⟨(R u65 Z441 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3916 u60 60) u124 124)⟩,⟨Z716,(R u32 (R Z1629 u31 31) 32),(R (R Z2908 u104 104) u119 119),Z4140⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z3328,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1229 u96 96),(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨(R u15 Z517 15),Z1428,(R (R Z2671 u50 50) u60 60),Z3949⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z1769 u33 33),(R u123 Z2952 123),(R u32 (R u15 Z780 15) 32)⟩,⟨Z1053,(R u40 Z2018 40),Z3488,Z1053⟩⟩,⟨⟨(R u15 Z315 15),(R Z1260 u17 17),Z2351,Z3830⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z4045⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),(R (R Z3017 u114 114) u124 124),(R u18 Z890 18)⟩,⟨(R u18 Z1089 18),(R u43 Z2080 43),Z3559,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3639⟩,⟨(R Z402 u104 104),(R u82 Z1323 82),(R Z2458 u47 47),Z3895⟩,⟨Z664,Z1534,Z2794,Z4124⟩,⟨(R Z967 u81 81),(R Z1903 u97 97),(R u63 Z3266 63),(R Z967 u81 81)⟩⟩,⟨⟨Z194,(R u32 Z1197 32),Z2267,Z3724⟩,⟨(R u65 Z449 65),(R u123 Z1376 123),(R (R Z2615 u55 55) u59 59),Z3924⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,Z4158⟩,⟨Z1021,(R u40 Z1962 40),Z3339,Z1021⟩⟩,⟨⟨Z277,(R Z1234 u96 96),(R (R Z2328 u111 111) u125 125),Z3799⟩,⟨(R u43 (R u15 Z525 15) 43),Z1452,Z2692,Z3956⟩,⟨(R u15 Z784 15),(R (R Z1793 u97 97) u107 107),(R Z2963 u125 125),(R u15 Z784 15)⟩,⟨Z1064,(R u40 Z2025 40),Z3495,Z1064⟩⟩,⟨⟨Z323,Z1273,Z2359,Z3848⟩,⟨(R u15 Z619 15),(R (R Z1499 u95 95) u125 125),Z2753,Z4053⟩,⟨(R u82 Z910 82),Z1866,(R (R u123 (R Z3068 u107 107) 123) u124 124),(R u82 Z910 82)⟩,⟨(R u82 Z1108 82),Z2097,Z3579,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R u34 Z2119 34),Z3594⟩,⟨Z336,(R Z1286 u81 81),Z2365,Z3868⟩,⟨(R u15 Z631 15),(R u32 Z1504 32),Z2767,Z4061⟩,⟨Z935,(R Z1875 u33 33),(R Z3200 u61 61),Z935⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1177 u95 95) u119 119),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3661⟩,⟨(R u1 Z417 1),(R u82 Z1332 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3906⟩,⟨(R Z670 u79 79),(R Z1547 u96 96),Z2859,(R (R Z4131 u60 60) u124 124)⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1916 34) 40),(R u63 (R u32 Z3274 32) 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1211,(R (R Z2297 u47 47) u61 61),Z3741⟩,⟨Z486,(R u32 Z1395 32),Z2630,Z3935⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1746,(R (R Z2934 u59 59) u61 61),(R (R Z4163 u60 60) u124 124)⟩,⟨Z1038,(R (R Z2006 u104 104) u111 111),Z3458,Z1038⟩⟩,⟨⟨(R Z298 u66 66),Z1245,Z2333,Z3810⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),Z2700,Z4030⟩,⟨Z814,(R u34 Z1802 34),(R (R Z2991 u50 50) u60 60),Z814⟩,⟨(R Z1074 u81 81),(R u40 Z2034 40),Z3524,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1130,(R u34 Z2132 34),Z3614⟩,⟨(R Z348 u79 79),(R u18 Z1299 18),Z2370,Z3880⟩,⟨Z643,(R u32 Z1512 32),(R Z2779 u50 50),Z4105⟩,⟨Z949,Z1886,Z3223,Z949⟩⟩,⟨⟨Z173,Z1182,Z2223,Z3686⟩,⟨(R u1 Z424 1),Z1344,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3913⟩,⟨Z703,(R u32 Z1623 32),Z2898,Z4137⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z3323,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1218,Z2307,Z3762⟩,⟨(R Z510 u66 66),(R u32 Z1411 32),Z2647,Z3939⟩,⟨Z777,(R u43 Z1764 43),(R u123 Z2941 123),(R (R Z4167 u60 60) u124 124)⟩,⟨(R Z1046 u17 17),(R u40 Z2013 40),Z3464,(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),Z1254,Z2341,Z3823⟩,⟨Z568,Z1481,(R (R Z2724 u55 55) u61 61),Z4040⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1828 98),Z3010,(R (R Z824 u79 79) u96 96)⟩,⟨(R u18 Z1083 18),Z2074,Z3543,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3620⟩,⟨Z396,(R u82 Z1316 82),(R u40 Z2446 40),Z3884⟩,⟨Z653,(R u32 Z1516 32),Z2787,Z4111⟩,⟨Z961,Z1898,(R (R Z3227 u125 125) u128 128),Z961⟩⟩,⟨⟨Z185,(R u32 Z1191 32),Z2236,Z3719⟩,⟨(R u65 Z443 65),(R (R Z1366 u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3917⟩,⟨Z717,(R u32 (R Z1630 u31 31) 32),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4154⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z3333,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1230 u96 96),(R (R Z2325 u111 111) u125 125),Z3787⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1442 u96 96) u124 124),(R (R Z2673 u50 50) u60 60),Z3951⟩,⟨(R u15 Z781 15),Z1778,(R u123 Z2953 123),(R u15 Z781 15)⟩,⟨Z1057,(R u40 Z2019 40),Z3489,Z1057⟩⟩,⟨⟨(R u15 Z317 15),Z1262,Z2356,Z3835⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z4046⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),(R u127 (R u123 Z3055 123) 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1094 18),Z2083,Z3560,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1156,(R u98 Z2160 98),Z3641⟩,⟨(R Z403 u104 104),(R u82 Z1325 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3896⟩,⟨(R Z665 u79 79),Z1535,(R Z2800 u114 114),Z4127⟩,⟨Z970,(R Z1904 u97 97),(R u63 Z3267 63),Z970⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1199 32),(R (R Z2273 u107 107) u124 124),Z3733⟩,⟨(R u65 Z450 65),(R u123 Z1382 123),(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨Z721,(R u98 Z1735 98),Z2921,Z4159⟩,⟨Z1023,(R u40 Z1965 40),Z3341,Z1023⟩⟩,⟨⟨Z287,Z1235,Z2329,Z3800⟩,⟨(R u15 Z529 15),Z1453,(R (R Z2694 u114 114) u124 124),Z3957⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R Z1794 u97 97) u107 107),Z2965,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1065,(R u40 Z2026 40),Z3496,Z1065⟩⟩,⟨⟨Z329,Z1274,Z2361,Z3849⟩,⟨(R u15 Z621 15),Z1500,Z2755,Z4055⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1867,Z3177,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1109 82),Z2109,Z3582,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u34 Z2122 34),Z3595⟩,⟨Z342,Z1288,Z2367,Z3873⟩,⟨(R u15 Z632 15),Z1507,Z2768,(R (R Z4063 u60 60) u124 124)⟩,⟨Z936,(R Z1877 u33 33),(R Z3201 u61 61),Z936⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1179 u95 95) u119 119),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3665⟩,⟨(R u1 Z420 1),Z1337,(R (R Z2487 u104 104) u128 128),Z3908⟩,⟨Z694,(R Z1552 u96 96),(R u40 Z2871 40),Z4132⟩,⟨(R u18 Z983 18),(R u40 (R u34 Z1917 34) 40),Z3317,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1212,(R (R Z2299 u47 47) u61 61),Z3749⟩,⟨Z488,(R u32 Z1399 32),(R u123 Z2635 123),Z3936⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u43 Z1751 43),(R (R Z2935 u59 59) u61 61),Z4164⟩,⟨Z1039,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3460,Z1039⟩⟩,⟨⟨Z300,Z1247,Z2335,Z3813⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1473 u31 31) u61 61),Z2719,(R (R Z4032 u60 60) u124 124)⟩,⟨Z816,(R u40 (R u34 Z1810 34) 40),Z2997,Z816⟩,⟨Z1076,Z2064,Z3536,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1132,(R u34 Z2134 34),Z3615⟩,⟨Z353,(R u18 Z1302 18),Z2371,Z3881⟩,⟨Z650,(R u32 Z1513 32),Z2781,Z4108⟩,⟨Z950,Z1892,(R (R Z3224 u125 125) u128 128),Z950⟩⟩,⟨⟨Z174,(R u32 Z1184 32),(R u43 Z2224 43),Z3691⟩,⟨(R u65 Z437 65),Z1349,Z2525,Z3914⟩,⟨Z713,(R u32 (R Z1627 u31 31) 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4138⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),Z3325,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1224,Z2311,Z3763⟩,⟨Z512,(R Z1418 u60 60),Z2653,Z3944⟩,⟨(R u15 Z778 15),Z1765,(R u123 Z2942 123),(R u15 Z778 15)⟩,⟨(R Z1048 u17 17),(R u40 Z2015 40),Z3465,(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1256 u17 17),Z2343,Z3826⟩,⟨Z575,Z1490,(R (R Z2726 u55 55) u61 61),Z4041⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1829 98),(R (R Z3013 u114 114) u124 124),(R (R Z826 u79 79) u96 96)⟩,⟨(R u18 Z1087 18),(R u43 Z2076 43),Z3546,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3632⟩,⟨Z400,(R u82 Z1319 82),Z2448,Z3885⟩,⟨Z654,Z1532,Z2788,(R (R Z4112 u60 60) u124 124)⟩,⟨Z962,(R Z1900 u97 97),(R Z3229 u128 128),Z962⟩⟩,⟨⟨(R Z190 u66 66),Z1192,Z2241,Z3721⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),Z2594,Z3918⟩,⟨Z718,(R u32 (R Z1631 u31 31) 32),(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z4156 u60 60) u124 124)⟩,⟨(R u82 Z1009 82),(R Z1955 u104 104),Z3335,(R u82 Z1009 82)⟩⟩,⟨⟨Z244,(R Z1232 u96 96),(R (R Z2326 u111 111) u125 125),Z3789⟩,⟨(R u43 Z522 43),(R (R Z1446 u96 96) u124 124),Z2679,Z3952⟩,⟨(R u15 Z782 15),Z1779,(R u123 Z2954 123),(R u15 Z782 15)⟩,⟨Z1058,(R u40 Z2020 40),Z3491,Z1058⟩⟩,⟨⟨(R u15 Z318 15),Z1267,Z2357,Z3837⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R (R Z4048 u60 60) u124 124)⟩,⟨(R u82 Z906 82),Z1852,(R u127 (R u123 Z3057 123) 127),(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),(R Z2089 u33 33),Z3575,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1158,(R u98 Z2161 98),Z3642⟩,⟨(R Z404 u104 104),(R u82 Z1328 82),(R (R Z2483 u104 104) u111 111),Z3900⟩,⟨(R Z666 u79 79),Z1536,(R Z2802 u114 114),Z4128⟩,⟨(R u18 Z971 18),(R u40 (R u34 Z1906 34) 40),(R u63 (R u32 Z3268 32) 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1200 32),Z2276,Z3735⟩,⟨(R u65 Z452 65),(R u123 Z1387 123),(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨Z722,(R u98 Z1736 98),Z2922,(R (R Z4160 u60 60) u124 124)⟩,⟨Z1025,Z1971,Z3385,Z1025⟩⟩,⟨⟨Z288,Z1236,Z2330,Z3801⟩,⟨(R u43 (R u15 Z530 15) 43),Z1455,(R (R Z2695 u114 114) u124 124),Z3958⟩,⟨(R u15 Z786 15),(R (R Z1796 u97 97) u107 107),Z2971,(R u15 Z786 15)⟩,⟨Z1069,(R u40 Z2028 40),Z3498,Z1069⟩⟩,⟨⟨Z330,Z1277,Z2362,Z3854⟩,⟨(R u15 Z622 15),(R u32 Z1501 32),Z2756,Z4056⟩,⟨Z917,Z1868,Z3194,Z917⟩,⟨(R u82 Z1113 82),(R (R Z2112 u97 97) u107 107),Z3589,(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
