import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123157785346106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 48934106488855) (lf 3375389)) (node (lf 7600842271574581174406) (lf 12416639127) (lf 123709890977997) (lf 3342675)) (node (lf 17044376608787) (lf 56630687883271) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 1400995) (lf 13893198023) (lf 1666395090623021106) (lf 10603749406))) (node (node (node (lf 11208302727) (lf 117661569302606) (lf 11208302727) (lf 11208302727)) (lf 132503030849709) (lf 53332287348809) (lf 3244331)) (node (lf 12013756563) (lf 8120639513) (lf 6376087631) (lf 3473761)) (node (lf 102814874558611) (lf 7047028807) (lf 59930565173323) (lf 117657408552976)) (node (lf 10847144904496058220550) (lf 15101141137) (lf 112434528969722038816768052) (lf 12483584058))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 133602945179827) (lf 51133398212635) (lf 3440955)) (node (lf 47832447000599) (lf 102816351084699) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 1941613) (lf 10201096216)) (node (lf 7046832169) (lf 133605092925651) (lf 16712106216) (lf 16241680498))) (node (node (node (lf 43432789794827) (lf 16241279077) (lf 43432789794827) (lf 43432789794827)) (lf 16443154611) (lf 53332555817045) (lf 3293509)) (node (lf 118209782210711) (lf 680003) (lf 128108608643239) (lf 3539315)) (node (lf 15100797081) (lf 7315497035) (lf 62129722695729) (lf 10469531676)) (node (lf 129205167038635) (lf 7852433491) (lf 3260675) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 12617996333166656897046) (lf 3440927)) (node (lf 1204243) (lf 100617327796375) (lf 123709890928797) (lf 3539287)) (node (lf 50029725442067) (lf 127007486189767) (lf 132506789404873) (lf 3441023)) (node (lf 10773348927599370633250) (lf 16174932173) (lf 134156727894226) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 797232803100295312) (lf 66526426882073) (lf 3162419)) (node (lf 15944596496403) (lf 136901614280857) (lf 6375989279) (lf 3162467)) (node (lf 120409073885339) (lf 13490512009) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 127005875364007) (lf 1080977173958426768) (lf 136905641074869) (lf 14362632278))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 12765570287955624935450) (lf 3350935)) (node (lf 47830836371463) (lf 1532079) (lf 133056612294818) (lf 3244397)) (node (lf 1288081172555055118) (lf 120410282221707) (lf 7315742765) (lf 123155503644696)) (node (lf 12416524455) (lf 133604958691475) (lf 16712007864) (lf 12483674170))) (node (node (node (lf 113809185431691) (lf 133056342933606) (lf 113809185431691) (lf 113809185431691)) (lf 31339772796967) (lf 6241869909) (lf 3162443)) (node (lf 7896026205551489900678) (lf 1679561) (lf 127558852821158) (lf 3375481)) (node (lf 15100780689) (lf 14832738507) (lf 202317723664432) (lf 123155772080156)) (node (lf 129205167022219) (lf 14832804051) (lf 3416479) (lf 119858981978166)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 792729753094504590) (lf 14430126278) (lf 3178789)) (node (lf 3422773267) (lf 3825655861) (lf 1008927827197264028) (lf 3440987)) (node (lf 32437673615371) (lf 118211393151111) (lf 136905372803273) (lf 83572547584016)) (node (lf 1417385) (lf 13893181585) (lf 133605831098546) (lf 131951999451166))) (node (node (node (lf 1812062219) (lf 136353267253326) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 66526963769417) (lf 3408183)) (node (lf 810733705035423890) (lf 172627285393450) (lf 193520556818524) (lf 3408231)) (node (lf 120409073868939) (lf 50033081294923) (lf 130307900334283) (lf 136349106503696)) (node (lf 8486285992611741450374) (lf 63227757764691) (lf 66528306077785) (lf 15033720928))) (node (node (node (lf 24740957921293) (lf 15033213024) (lf 24740957921293) (lf 24740957921293)) (lf 8929061901273685835922) (lf 121510733373595) (lf 3473729)) (node (lf 118207768879251) (lf 1433759) (lf 958565) (lf 3408241)) (node (lf 1302683) (lf 129206509461643) (lf 132507057873101) (lf 131951596797976)) (node (lf 15637881001) (lf 133605361344659) (lf 25502318700) (lf 14631157850))) (node (node (node (lf 113811198713999) (lf 136355146301546) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501828646) (lf 53332555767837) (lf 3342667)) (node (lf 10330573028832560988180) (lf 1630279) (lf 1908841) (lf 3473785)) (node (lf 123155906789520) (lf 15906611405) (lf 132506990739632) (lf 131951865233436)) (node (lf 1417261) (lf 16443416725) (lf 3547567) (lf 128655075131446)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 3288670225) (lf 14430027926) (lf 3309861)) (node (lf 14161191059) (lf 66524279136281) (lf 6510338135) (lf 3318163)) (node (lf 50031738707979) (lf 1035941177416278150) (lf 1080992019110232232) (lf 11678122000)) (node (lf 1368103) (lf 16175079629) (lf 7852679253) (lf 1425571))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 63225878437907) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 17044108140551) (lf 12685107379) (lf 1859683) (lf 3178857)) (node (lf 1279072873654468620) (lf 58829174300683) (lf 129758144512170) (lf 10939990040)) (node (lf 3288670247) (lf 102157552558725185994768402) (lf 1693419988130267192) (lf 15704809578))) (node (node (node (lf 17043571204107) (lf 133055940280416) (lf 17043571204107) (lf 17043571204107)) (lf 7852204085) (lf 120960977551514) (lf 3178821)) (node (lf 118209782161559) (lf 2621488) (lf 1612345848116297766) (lf 3539313)) (node (lf 10671595673) (lf 1053955576194228362) (lf 1080994218401956012) (lf 10469269532)) (node (lf 10994520700901422022666) (lf 1089990970954113170) (lf 3162371) (lf 15704899690))) (node (node (lf 113811198697607) (lf 12416639155) (lf 6241820701) (lf 3490127)) (node (lf 12416393367) (lf 56629748359175) (lf 66527500755017) (lf 3375485)) (node (lf 352291) (lf 12322848423038629232654) (lf 64329148424243) (lf 10940039198)) (node (lf 7315234829) (lf 48934106587207) (lf 3211543) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 52232641470535) (lf 3391773)) (node (lf 1187857) (lf 101717107859607) (lf 123709890977949) (lf 3359063)) (node (lf 17044376608779) (lf 98531217785703672605851654) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 1466531) (lf 13893197967) (lf 134706483716307) (lf 113260301500446))) (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 132503030849705) (lf 66526963769431) (lf 3309867)) (node (lf 14161240211) (lf 94300641405253634983526424) (lf 6376087583) (lf 3490145)) (node (lf 120407060603027) (lf 7047159881) (lf 59930565173291) (lf 119856431841296)) (node (lf 127005338443943) (lf 16174882961) (lf 136905641320661) (lf 13825064995))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (lf 133603213615283) (lf 50033349713947) (lf 3473723)) (node (lf 30238650327059) (lf 103916332548252) (lf 133606435250403) (lf 3391851)) (node (lf 52228882915351) (lf 120410416455883) (lf 7584194667) (lf 113259898847256)) (node (lf 7046897705) (lf 118211795902611) (lf 136905574121656) (lf 16643981347))) (node (node (node (lf 43432789794823) (lf 16643981413) (lf 43432789794823) (lf 43432789794823)) (lf 12416622741) (lf 53332555817037) (lf 3342661)) (node (lf 118209782145159) (lf 811075) (lf 128108608413863) (lf 3309941)) (node (lf 15100797073) (lf 7315628109) (lf 202317723697256) (lf 113260167282716)) (node (lf 129204227498123) (lf 6241853525) (lf 3293443) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 11879702699) (lf 12617996333166656798742) (lf 3473695)) (node (lf 1812127763) (lf 12282290327) (lf 123709890863261) (lf 3211609)) (node (lf 50031738724379) (lf 127008023060679) (lf 132506789404841) (lf 3473791)) (node (lf 1384611) (lf 13893214353) (lf 134156727894194) (lf 10604027934))) (node (node (node (lf 22541666230281) (lf 128656685744206) (lf 22541666230281) (lf 22541666230281)) (lf 1080961228892078224) (lf 66526963769429) (lf 3277107)) (node (lf 29139004497941) (lf 136901614182553) (lf 1843297) (lf 3309923)) (node (lf 120407194820755) (lf 1908937) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 127005338427527) (lf 1080987069563076752) (lf 134706416484532) (lf 14630469667))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 12765570287405265141786) (lf 3375425)) (node (lf 47832447049751) (lf 1532063) (lf 827491) (lf 3309933)) (node (lf 1288081172555022350) (lf 129206375243915) (lf 7584194637) (lf 10201374744)) (node (lf 15637749927) (lf 133605361377491) (lf 136905574121656) (lf 1425475))) (node (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 31339772796951) (lf 6241869901) (lf 3195211)) (node (lf 7896026205551422750854) (lf 1745097) (lf 1044962122311188646) (lf 3408249)) (node (lf 15100747921) (lf 15906480331) (lf 16175177961) (lf 10469810204)) (node (lf 6862972516324592599178) (lf 16443416787) (lf 3449251) (lf 123157516910646)))) (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 118211594469526) (lf 3195173)) (node (lf 5570256915) (lf 3825655849) (lf 995415378645057692) (lf 3490139)) (node (lf 50029859659787) (lf 127007486173319) (lf 136905372803241) (lf 85771570872336)) (node (lf 1482921) (lf 16175079631) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 2885804043) (lf 119861129461846) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 53332287234073) (lf 3424567)) (node (lf 1237015) (lf 172627285393434) (lf 193520556818520) (lf 3424615)) (node (lf 6862900449933387776138) (lf 58829174317131) (lf 130307900137643) (lf 85772107743256)) (node (lf 8486322021408760414342) (lf 63228026216531) (lf 66528305946681) (lf 15435874339))) (node (node (node (lf 95117487743115) (lf 126458870415456) (lf 95117487743115) (lf 95117487743115)) (lf 1482805) (lf 120960977617098) (lf 3506497)) (node (lf 118208171548823) (lf 102266796621982) (lf 1892455) (lf 3441009)) (node (lf 1302679) (lf 129207314768011) (lf 132507057873069) (lf 133051108442136)) (node (lf 1400875) (lf 981902380739747986) (lf 25502318684) (lf 15033811040))) (node (node (node (lf 113810124955787) (lf 133057014022256) (lf 113810124955787) (lf 113810124955787)) (lf 1396146674501828630) (lf 6510321741) (lf 3359055)) (node (lf 10330573028832560988168) (lf 47834058006599) (lf 66528037642343) (lf 3539321)) (node (lf 123155906756752) (lf 1695823) (lf 1990771) (lf 133051376877596)) (node (lf 3288703019) (lf 1098999269653364884) (lf 3383707) (lf 131953610063926)))) (node (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 7583703081) (lf 118211594469526) (lf 3326245)) (node (lf 10403111059) (lf 3825639449) (lf 6510338127) (lf 3375457)) (node (lf 85232590831888008332066826) (lf 1035945575462789254) (lf 1117020816129196200) (lf 100065222246416)) (node (lf 56628540153895) (lf 15101173905) (lf 7852679221) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 128657222615126) (lf 5033517067) (lf 5033517067)) (lf 92484965266054652776169490) (lf 103972048137830297449857048) (lf 3211577)) (node (lf 30238650343447) (lf 12550824107) (lf 63229100089443) (lf 3211625)) (node (lf 10537361557) (lf 58829979607051) (lf 1062978719843958954) (lf 11678187544)) (node (lf 3825541159) (lf 102158438002440724053245970) (lf 1693419988130136120) (lf 16107044899))) (node (node (node (lf 43431850270731) (lf 136354475212896) (lf 43431850270731) (lf 43431850270731)) (lf 12416622771) (lf 990912328639266970) (lf 3195205)) (node (lf 118208171532435) (lf 21475295280) (lf 1612345848116068390) (lf 3359091)) (node (lf 10671595665) (lf 1053962173263995018) (lf 130307833036972) (lf 11678220316)) (node (lf 10994736873683535806474) (lf 1744981) (lf 3187075) (lf 16107552880))) (node (node (lf 113811198828687) (lf 101717107957927) (lf 6241755165) (lf 3539279)) (node (lf 12416393365) (lf 56630687948871) (lf 66527500754985) (lf 3391869)) (node (lf 417827) (lf 1504253957890457614) (lf 1666395641519816786) (lf 11678236702)) (node (lf 11879686315) (lf 48934106587159) (lf 3424537) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 52232641470487) (lf 3359007)) (node (lf 1225005488064806920) (lf 12282388647) (lf 121510733455517) (lf 3424599)) (node (lf 32437673631771) (lf 98531217821732469624815622) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1859747) (lf 113813011087502) (lf 134706483585203) (lf 117658348077086))) (node (node (node (lf 11208417415) (lf 123159127523406) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 53332287348761) (lf 3326251)) (node (lf 14161436819) (lf 136901614297269) (lf 6376054863) (lf 3514795)) (node (lf 102814874558603) (lf 1646791) (lf 59930564976683) (lf 123154966773776)) (node (lf 127005875314855) (lf 16175079569) (lf 136905641320629) (lf 13825761358))) (node (node (node (lf 13624270987) (lf 14630559834) (lf 13624270987) (lf 13624270987)) (lf 133602810945683) (lf 12765570287955625001034) (lf 3506491)) (node (lf 47830836371475) (lf 103916332482716) (lf 128658297348258) (lf 3457387)) (node (lf 10551960965571011592206) (lf 129206509478091) (lf 62129722712109) (lf 117657945423896)) (node (lf 7046766601) (lf 133605361361107) (lf 16712106168) (lf 16644333688))) (node (node (node (lf 9961593089371192508422) (lf 128658296356966) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16443187381) (lf 6510321755) (lf 3211591)) (node (lf 6715326495144419672198) (lf 630857) (lf 127008828350631) (lf 3342709)) (node (lf 10537345169) (lf 7315496973) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 129205167055019) (lf 7852499029) (lf 3326211) (lf 113261912113206)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 12617996332616565440534) (lf 3490079)) (node (lf 3422740499) (lf 828762948696850582) (lf 1008927827197329612) (lf 3359067)) (node (lf 32437673615379) (lf 127007083520135) (lf 136904835915977) (lf 3506559)) (node (lf 1417379) (lf 15101190345) (lf 134156727763122) (lf 126454441230366))) (node (node (node (lf 40133852274697) (lf 131955220676686) (lf 40133852274697) (lf 40133852274697)) (lf 1466419) (lf 53332287332377) (lf 3309875)) (node (lf 86321931657363) (lf 833265998702641304) (lf 1585320401457348696) (lf 3342691)) (node (lf 120407194820747) (lf 15638012041) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 127005875298439) (lf 1728595) (lf 136355885252788) (lf 14631067738))) (node (node (node (lf 7453250302387237781643) (lf 133055537627226) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6863008549520194945170) (lf 121510733439179) (lf 3408193)) (node (lf 84023517546404981246148614) (lf 1499311) (lf 860261) (lf 3285391)) (node (lf 10551960965571011592206) (lf 129207314800843) (lf 7584194605) (lf 126454038577176)) (node (lf 12416589993) (lf 120410953375891) (lf 7852630109) (lf 13825851470))) (node (node (node (lf 113809185431687) (lf 131957099724906) (lf 113809185431687) (lf 113809185431687)) (lf 31339772698647) (lf 6241869853) (lf 3244363)) (node (lf 1253401) (lf 1745101) (lf 127558852591782) (lf 3424633)) (node (lf 86871888822416) (lf 1810637) (lf 16175177905) (lf 126454307012636)) (node (lf 8633913991695816810658) (lf 14295916693) (lf 3482023) (lf 12214640694)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 3288702993) (lf 14430126230) (lf 3227941)) (node (lf 5570453523) (lf 3825655833) (lf 1008927826794610844) (lf 3244381)) (node (lf 50031738740763) (lf 127008023044231) (lf 136904835670185) (lf 86871082516496)) (node (lf 1482925) (lf 15101190289) (lf 8121131123) (lf 136350046027806))) (node (node (node (lf 5033287691) (lf 123159664394326) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 66526963769369) (lf 3473719)) (node (lf 17044108140563) (lf 172627285327898) (lf 193520556802136) (lf 3457383)) (node (lf 1286173) (lf 58829979639883) (lf 129207851638955) (lf 86871619387416)) (node (lf 8486322024707295297670) (lf 50033618214931) (lf 66527500640313) (lf 15436374118))) (node (node (node (lf 918828892453732493) (lf 128657893703776) (lf 918828892453732493) (lf 918828892453732493)) (lf 3825639475) (lf 990912328639266970) (lf 3522881)) (node (lf 100615582834823) (lf 21475295280) (lf 57731273482279) (lf 3457393)) (node (lf 1302671) (lf 1053962173398221003) (lf 130307900154029) (lf 136349643374616)) (node (lf 58827831877675) (lf 1089988771796639890) (lf 25502253148) (lf 1425509))) (node (node (node (lf 113811198697611) (lf 136355548954736) (lf 113811198697611) (lf 113811198697611)) (lf 1396146674501730326) (lf 53332555702301) (lf 3408207)) (node (lf 10268893333) (lf 56630151028807) (lf 62129454243913) (lf 3187075)) (node (lf 1335331) (lf 43435743043599) (lf 64329148555347) (lf 136349911810076)) (node (lf 7315234859) (lf 1761367) (lf 3244303) (lf 133053121708086)))) (node (node (node (node (lf 4765048839) (lf 16241279043) (lf 4765048839) (lf 4765048839)) (lf 7583703057) (lf 53332287348821) (lf 3309863)) (node (lf 12013723795) (lf 8120639541) (lf 6510338079) (lf 3408225)) (node (lf 85232590957988797898440714) (lf 1646665) (lf 1117024664621220008) (lf 102264245534736)) (node (lf 56628540137479) (lf 16174915729) (lf 8121131093) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 131955757547606) (lf 10403029131) (lf 10403029131)) (lf 92487031301390908245950482) (lf 1794139) (lf 3359035)) (node (lf 47830836387863) (lf 12550824091) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 8117414155484147122316) (lf 99739700883462732043010058) (lf 129758144315562) (lf 100065759117336)) (node (lf 7046766631) (lf 102158438020455122562727954) (lf 1693419987324829752) (lf 16107462768))) (node (node (node (lf 17043571204103) (lf 15704342629) (lf 17043571204103) (lf 17043571204103)) (lf 12685058227) (lf 120410617757850) (lf 3227973)) (node (lf 118209782145171) (lf 581699) (lf 1612345298024710182) (lf 3391859)) (node (lf 15100797085) (lf 1679437) (lf 131957301805228) (lf 100066027552796)) (node (lf 96218878664843) (lf 5973385299) (lf 3195139) (lf 16241770610))) (node (node (lf 6420178585566483398790) (lf 101717107957911) (lf 105180088500219139439820828) (lf 3162451)) (node (lf 828746454143238280) (lf 47834057990151) (lf 66528037642313) (lf 3416479)) (node (lf 811043) (lf 1504253957890424846) (lf 1666395641519816754) (lf 100066161770526)) (node (lf 15906218155) (lf 52232775721031) (lf 3244315) (lf 117660227125306))))) (node (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 12617996333166656897094) (lf 3408159)) (node (lf 1225005488064790536) (lf 12282388631) (lf 121510733389981) (lf 3490135)) (node (lf 50029859676187) (lf 118211393167559) (lf 136905372803303) (lf 3408255)) (node (lf 368681) (lf 15101190349) (lf 133605898215603) (lf 119857371365406))) (node (node (node (lf 13355901063) (lf 13825253454) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 66526426882121) (lf 3211569)) (node (lf 7748434236364146507923) (lf 136901614297241) (lf 6376054815) (lf 3539297)) (node (lf 120407060603019) (lf 15638012103) (lf 58830516477995) (lf 9664503824)) (node (lf 127004935774343) (lf 1008919579920498832) (lf 134706483601589) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 12765570287955625000986) (lf 3522875)) (node (lf 30238650327047) (lf 1532087) (lf 133056343859362) (lf 3539307)) (node (lf 1288081172555055126) (lf 129207314784459) (lf 7315742797) (lf 119856968712216)) (node (lf 11879653543) (lf 120410819158163) (lf 136905574121656) (lf 12215238710))) (node (node (node (lf 96216999387275) (lf 131956831289446) (lf 96216999387275) (lf 96216999387275)) (lf 1499191) (lf 53332555816989) (lf 3342663)) (node (lf 7896026205551489900690) (lf 11953940565911115726914) (lf 127558852821190) (lf 3252619)) (node (lf 15100780697) (lf 1679563) (lf 202317723697200) (lf 119857237147676)) (node (lf 129204361715851) (lf 7852433429) (lf 3350935) (lf 117659958689846)))) (node (node (node (node (lf 89070240874630) (lf 13825065027) (lf 89070240874630) (lf 89070240874630)) (lf 11745452175) (lf 118211661586583) (lf 3522847)) (node (lf 5570224147) (lf 1515577) (lf 1008927827197329564) (lf 3391835)) (node (lf 50029859659795) (lf 127008023109831) (lf 136904835915945) (lf 3539327)) (node (lf 1482915) (lf 16174932169) (lf 1099011914909499570) (lf 128653464518686))) (node (node (node (lf 900812294115631238) (lf 133054732320846) (lf 900812294115631238) (lf 900812294115631238)) (lf 32439284441139) (lf 66526426865689) (lf 3359031)) (node (lf 117108525703317) (lf 32439015923739) (lf 1585320401457348696) (lf 3359079)) (node (lf 120409073868947) (lf 1663051) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 6715398561535624495238) (lf 50033618231379) (lf 2039929) (lf 15033172003))) (node (node (node (lf 15944059559947) (lf 136354072559706) (lf 15944059559947) (lf 15944059559947)) (lf 8929061901273753084066) (lf 121510733439131) (lf 3440961)) (node (lf 87421443301523) (lf 1499295) (lf 893029) (lf 3375473)) (node (lf 10671579287) (lf 120410416439435) (lf 110016382146554406048989228) (lf 128653061865496)) (node (lf 15637815465) (lf 133605092909203) (lf 208914994790492) (lf 14362722390))) (node (node (node (lf 113810124972175) (lf 133056611369066) (lf 113810124972175) (lf 113810124972175)) (lf 30239992635415) (lf 6510321749) (lf 3293515)) (node (lf 48929945346057) (lf 14228750536) (lf 127008761233574) (lf 3449251)) (node (lf 123155906789528) (lf 1941709) (lf 16175145137) (lf 128653330300956)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 3514795) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 7583703085) (lf 118211594469526) (lf 3260709)) (node (lf 12013707411) (lf 8120639543) (lf 6510338139) (lf 3342685)) (node (lf 50031738707987) (lf 963883583378350214) (lf 1117024664621465800) (lf 9663963152)) (node (lf 98967590600866) (lf 16174932113) (lf 66528306159669) (lf 1425443))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 66526426767385) (lf 3506487)) (node (lf 30238247673875) (lf 1414162721943142426) (lf 1843421) (lf 3539303)) (node (lf 1279072873654468628) (lf 50033081278475) (lf 129758144512202) (lf 10200834072)) (node (lf 1384489) (lf 63227757748243) (lf 1693419988130267224) (lf 15704342563))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 120960977617050) (lf 3547567)) (node (lf 118207768879239) (lf 2621496) (lf 1612345848116297798) (lf 3482023)) (node (lf 10671579287) (lf 981897982156300426) (lf 131957302051020) (lf 86871887822876)) (node (lf 58827831861259) (lf 1089990970819895442) (lf 3129438) (lf 15436464230))) (node (node (node (lf 113810124955783) (lf 136355683172466) (lf 113810124955783) (lf 113810124955783)) (lf 1396146124410372118) (lf 6510321693) (lf 3457359)) (node (lf 101715094462613) (lf 43435608825863) (lf 62129454243881) (lf 3219847)) (node (lf 319523) (lf 1504253957890457670) (lf 64329148555315) (lf 10603487262)) (node (lf 7315267629) (lf 52232775721043) (lf 3457297) (lf 136351656640566)))) (node (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 11216124826914660876304) (lf 66526426882133) (lf 3162411)) (node (lf 14161207443) (lf 8120639529) (lf 6376087639) (lf 3440993)) (node (lf 120407194837147) (lf 5973286983) (lf 1925227) (lf 113259361976336)) (node (lf 10846928731713944436742) (lf 16175079625) (lf 8121131061) (lf 12482723875))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 92487031319405306755432466) (lf 51133398278219) (lf 3391803)) (node (lf 30238247673863) (lf 12550758555) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 1302559) (lf 99740291179273090748661770) (lf 129207784521898) (lf 102264782405656)) (node (lf 3825606697) (lf 120410953392339) (lf 136905641238713) (lf 16241279011))) (node (node (node (lf 43432789811215) (lf 16107044965) (lf 43432789811215) (lf 43432789811215)) (lf 12148170901) (lf 1810525) (lf 3260741)) (node (lf 118208171532423) (lf 614467) (lf 128108608643271) (lf 3424627)) (node (lf 10671562897) (lf 6241755211) (lf 1974385) (lf 102265050841116)) (node (lf 129204361732267) (lf 6241820755) (lf 3227907) (lf 16644423800))) (node (node (lf 7600842271574581174410) (lf 12416639143) (lf 123709890978005) (lf 3277139)) (node (lf 1269787) (lf 56630151012359) (lf 66528037642281) (lf 3506557)) (node (lf 1368227) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 102265185058846)) (node (lf 11879686285) (lf 52232775720983) (lf 3293467) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6243cc3cb0821 0x126c1bb487b843a 0xb7417184d690fb 0x5dc0be84d890ff) (w 0x220e19283849103 0x1aba442c87b0ad1 0x1c1430248878e0a 0x51c444c64b0c0b)) (q (w 0x214c279885a9117 0x223e44482d8911b 0x125c448c115028d 0x224e4278795101a) (w 0xb6c44ac5f10ca9 0xb6c2f78652912f 0x1bbc37648998c1a 0x1b4a44ec64f1137))) (q (q (w 0xb6a44fc6ed0dde 0x45440048a1843a 0x229626184e69147 0x1bb434fc6ef0d3d) (w 0x127425948a78966 0x22ae27985b69153 0x22b642381151009 0x175a457c6050d35)) (q (w 0x18342f788b18e1a 0x175a45ac14b1167 0x1ba445bc5f30e06 0x22ee38286e89173) (w 0x1c0a45ec8af1151 0x22fe2eb869b0e0a 0x221c37448c18966 0x230e27988ab09ae)))) (q (q (q (w 0x1862462c7050c79 0xb9c0c486610d32 0x232645c85ba918f 0x1374465c5ed0d69) (w 0x22f645e8146919b 0x22aa467c249001d 0x22ec31748b99172 0x23461a684529177)) (q (w 0x114a469c1cb0a39 0x1c1436748d58796 0x23662b4870311af 0xbba46dc4f30bae) (w 0x12ca46ec38b0722 0x1a0c2f988df8d36 0x238e2f8860e91c3 0x1dfa472c2f10709))) (q (q (w 0x1062473c77b03ca 0x4540a448e981ae 0x106020845891d7 0x1e1a442c4f31109) (w 0x1e22476c497093a 0x23b647688430946 0x200440684231181 0x16d42b448ef8ffa)) (q (w 0x1b3c16d84b30b6b 0x3a478c64b0d36 0x18a2479c1830496 0x62411e86110dea) (w 0x18a613285ac847b 0x1aba47ac3250831 0xbba357c56311ae 0x96c12648f78712))))) (q (q (q (q (w 0x23ee462864a91f3 0x197247ec2d70562 0x11f417386950dce 0x23fe0d484e88d2b) (w 0x240616c88890295 0x12c437d86fd0d39 0x24160b387889207 0x1be2483c7a9001d)) (q (w 0x1a9435149098be6 0x19da486c6531217 0x1a9433c490f8dae 0x17ae2f586329223) (w 0x1932319c8af0961 0xb64489c6fb0dfa 0x245e24f8786922b 0x24660918127001d))) (q (q (w 0x1a6c48dc7050d19 0x247e2f78644923b 0x181c490c6fd0c7d 0x247e48f86929247) (w 0x24663d089190ffd 0x4943d6c7ad001d 0x48648c81290242 0x3a092c91b0df1)) (q (w 0x1e8400749198f62 0x12041c682ee8f43 0x249e38485d6924b 0x24a63e784990fa5) (w 0x2082495c38705dd 0x1e12496c783094e 0x24b649684a9094a 0x9d2497c7050c5d)))) (q (q (q (w 0x22742dd49319176 0x24d6497864a9267 0xb9c34586f70cb5 0x24e611682b2926f) (w 0x183413a85ef0c6d 0x24f637786849277 0x2506205893f8c12 0x1ba4341c7050d05)) (q (w 0x25162f586089287 0x19542b485f10db1 0x251e45b864a8cab 0x1e74007494985b2) (w 0x1f9c14b88408f3b 0x253626e878c9297 0x1fac3f384230fed 0x2546341869a929f))) (q (q (w 0x18324a9c6fd0df5 0x18f415945ef8bde 0x216a4aac64b0be6 0x184a4abc7eb052e) (w 0x25660c4863b0dee 0xb9a3d4c7a9032d 0x179c30d495b8cb2 0x27c22b45e78312)) (q (w 0x129c24c87888c37 0x257e45f84b092bb 0x258640084990ff9 0x14f24b1c3cd0829) (w 0x284007496583ca 0x25a6261853892cf 0x19ca4b5c4990961 0x25b634d86738e0a)))))) (q (q (q (q (q (w 0x182a4b7c6fd0d1d 0x20e2305c37d121e 0x52a4b8c83d0a0e 0x25ce3bd87cd0c16) (w 0x25d63bd84a70f9d 0x25de3e684a90ef5 0x20ca48bc9170f09 0x245e48b84a70946)) (q (w 0x13b24bcc34f08a5 0x128c427497b8352 0x13cc26d497d8f2a 0x1e54254883092ff) (w 0x1e5425388409303 0x226644c814a9307 0x256643189590545 0x3a4c2c799001d))) (q (q (w 0x12743c247a58f4a 0x1e324c3c95d106a 0x1e3a4c4c853093a 0x26363c9898b8976) (w 0x21644c7c4bb10a9 0x1de24c8c98d093a 0x14ea3d8c7b1093a 0x14ee1a281df0aaa)) (q (w 0x146a0d8c17f0361 0x1db228dc5710656 0x264e402878d020a 0x1834386c6a50e19) (w 0x26562f686d48c1b 0x22d42eb88d90f21 0x12429e84c891b3 0x1f3c21187de932f)))) (q (q (q (w 0x266e1b7855c9333 0x267617582ed0755 0x1b7a4cfc7050d81 0x268632086df8dde) (w 0x1b6a360c8d70d81 0x244c16b48d78e0a 0x174a4d2c5d31347 0x267c37c49139226)) (q (w 0x26a646b86ce934f 0x26ae36e86fd0c61 0x174c484c9090db5 0x1baa4d6c2350afa) (w 0x192c16b46eb92a6 0x25564aa82d6935f 0x18444d8c6f50bb1 0x1e524d9c1890002))) (q (q (w 0x1bf436e49b58b2a 0x15f44d58272936f 0x16ec1ff82729373 0x17cc2f486e90c62) (w 0x16ea1ffc6db0dba 0x10141fb82731176 0x1ac21ffc3ff0afe 0x21c2202c6dd0dfa)) (q (w 0x176400045e9852e 0xc9418d45d98bb6 0x12d621a84b48bb7 0x1742368c9530da1) (w 0x16542bf46db8b26 0x9d445d85bc8dbb 0x176e2ed83849177 0x9d431785f3135d))))) (q (q (q (q (w 0xa5414b87549377 0x26fe14b87c6937b 0x191a4e0c38f05dd 0x16542e945f18be2) (w 0x271623b85d29387 0x1be2263c185098d 0x272615989c7918a 0x272e02380490a7d)) (q (w 0x14fa4e6c34d0709 0xffa021c043008a 0xb6a022c2350b2a 0x17b432843ff852e) (w 0x126c24e87828bdb 0x20942548788939f 0x23b41a689cf939e 0x17b62f686d493a3))) (q (q (w 0x12743a449d385b6 0x12743be49d58e6a 0x8d42c049d78fd6 0x1ec63d8800e93b3) (w 0xb5c4edc93504e5 0x277e068841293bb 0x62433e86f50c21 0x1f4c24e877a93c3)) (q (w 0x215424e878e93c7 0x1b1636b86c493cb 0x1b0a4f3c2350565 0xfac1ea46c38dfa) (w 0x15662b6855893d3 0xac24f5c4bb0a5d 0x1bd433e49ed8be2 0x19a24f7c6590cfb)))) (q (q (q (w 0xcf432c86698dea 0x11fc49249f185ce 0x1dc03d8984924b 0x27d61a6845c93e7) (w 0x17524fbc87b0fb5 0x150c2b349f98a86 0x27f6183841893f7 0x11724ffc3810831)) (q (w 0x1bbc3594a018796 0x281618783849407 0xbba503c48108b1 0x12042294a098902) (w 0x24c649885b89417 0x115a506c5950b75 0x6541154a0f86d2 0x284e188841a9423))) (q (q (w 0x16aa50ac3e905dd 0x285e2e085c904ca 0x1052504c47f1411 0xc1c22c836d142a) (w 0x286e1c084109433 0xa3c50ec4f10b91 0x17140e88518943f 0x1b142964a218b82)) (q (w 0x28960d784e89447 0x266a495c38d1255 0x289e29b853f03fa 0x175239cc739001d) (w 0x159a514c5f30df2 0x19622f9c5f30d9e 0x196617380011362 0x26c611782331365))))))) (q (q (q (q (q (q (w 0xbba0c5c18b001d 0x129441d4a2b873e 0x129438f4a2d9056 0x12943e74a2f8e42) (w 0x12944164a318f9a 0x17c41594a33907a 0x1f3c24f87d0946b 0x1f1c14a873a946f)) (q (w 0x150c23685d49473 0x20f424f884a9477 0x1f3424d87d2947b 0x123c1768490947f) (w 0x12461e58414891f 0x115c520c3ef0b11 0x7442e24a43878a 0x24d416d4a458b82))) (q (q (w 0x7e4463493584e6 0xa7414f83e706ca 0x4dc09c85d30baa 0x192c30086f905ae) (w 0x283e507845c86cb 0x291e25380bd028d 0x131a524c2470b21 0x1bf430344e589ca)) (q (w 0xacc49181489497 0x23262ca88c8949b 0x1c1a45fc8bf095d 0x175c2228a4f92de) (w 0x294e24b846514a3 0x295619883370cb1 0x13b21b2c10706c9 0x162252bc32b064a)))) (q (q (q (w 0x248c15a4a598986 0x114c024835894b7 0x25140a5435988ae 0x24cc16b4a5d84e6) (w 0xbac0b483a89267 0xabc2c04a5f85da 0x28a43464a618a5e 0x150c2944a63888a)) (q (w 0x2386470840a94cb 0x1962525ca4b0d1d 0x67a1d7c3b5075e 0x299e26e84d709ee) (w 0x1b5c534c70b0bad 0x299c536c6b514d7 0x42f186990c3a 0xcdc17d84a90192))) (q (q (w 0x13d41d7840d018a 0x137426b837d002a 0x1b5c34286b30cee 0x12a4384870b0dde) (w 0xcc6198833705f6 0x1122515c3991455 0x12ca533c335020e 0x29be02f8149115e)) (q (w 0xd5a538c105028d 0x106a539c2ef077e 0x18340a4441b861e 0x21ec16d460d8bae) (w 0x29de27a856294eb 0x168c0cb85530a39 0x25b41bb4a798b4e 0x2bc3ad4a7b8966))))) (q (q (q (q (w 0x29fe459814694fb 0x65a540c94504e5 0x288412d8a838aa6 0x12ba542c5c5148a) (w 0x51a34fc6850d3e 0x142c27449419282 0x2a2623288be950f 0x29fa545c3a50e31)) (q (w 0x1c343434a8d822a 0x12ba386c40b0bae 0x173c37d86fd0d3a 0x1c1c2eb469d88ca) (w 0x1dec54687c8951f 0x1a762c9869c9523 0x175c37d86fd0e0d 0x119454ac5cf1527))) (q (q (w 0x198c1734a978b26 0x2a6607f81468cc7 0x1c1454dc6f90ba1 0x1f4c4cc869c953b) (w 0x15740d38a86953f 0xa42744a87832e 0x2a1c0c88a7909ce 0xbb426185890b4e)) (q (w 0x1dec2518a909543 0x105405980e1058e 0x29b653684d69523 0x2882551c7db09e6) (w 0x1712541ca451506 0x3e41564aa591f2 0x2a941218a82954f 0x163420a809d1507)))) (q (q (q (w 0x125c54b4aa98b46 0x1abc26b4a978a82 0x7f429f84b90d5f 0xe4c3ed855d09e6) (w 0x10441788a970fa6 0x2a5e3eb82ed0a82 0x12c2551caa30fad 0x18bc555c7050d36)) (q (w 0x11943e389bf04e6 0x8b424b84150166 0x2aa43ef8a970b1a 0x18be3e88a910f32) (w 0x1b5c31a89bf04e5 0x1f6c27984d70d6a 0x2cc1c987d70f8e 0x1f4c20a841105e2))) (q (q (w 0x163425c822d0c5e 0x2aa43ef8a970b12 0x18be3e887991522 0x288435ac56b0b81) (w 0x26645444a918b46 0x52a554ca91152f 0x29ac36a4aad8196 0x13cc558c563155f)) (q (w 0x1f4c1c98ab38fb6 0x28dc54887df1552 0x1f443eb85410c5e 0x2a4655587028c5f) (w 0x1702554c46512bd 0x1acc555c4d709e2 0x2ad62eb87090dde 0x163255bc5130b85)))))) (q (q (q (q (q (w 0x2a163cc85a3150a 0x1c32343c6a50d0d 0x28a4381470d8196 0x11942508a298bae) (w 0x7a44794ab98a82 0x574236875a9577 0x1c343bd8a29157b 0x1f3417d84a10a82)) (q (w 0x1c0a386c7d70f8e 0x164c54ec5d7153a 0x1f342508541157f 0x45451a4ac18fa2) (w 0xb3c2eb877b0e1e 0x91c561c7c9146b 0x2b1e2c6822d158b 0x1f4c250870d1582))) (q (q (w 0xc6420887cf1572 0x2b063e8862f0f9a 0x7f429f84b914d9 0xbb43ed855d09e6) (w 0x11b438283649593 0x175c3bd875b0e06 0x1e5c3e5816102ce 0xd963e684a10faa)) (q (w 0x117c2368a7d07e5 0x10a41b2873a94fb 0x1f4c3ef8ac1084e 0x10443e78a851572) (w 0x1f4431787cd0632 0x17c06589728c5f 0x5ac0b087190ef6 0x17c43874a858f9a)))) (q (q (q (w 0x1dea55cc5d7056e 0x271c2ea4ac182c2 0x4c43e489c78566 0x3fc11680a1001e) (w 0x117c1f7858d0f32 0x1504317845d08a6 0x2741a8800e8c5f 0x2b2e20884150632)) (q (w 0x2a3a34ec5410d39 0x28dc54e4acd8dfa 0x14c42c485930a82 0xd4c4b38456959f) (w 0x16441f78acb159e 0x18bc29887990b12 0x22ac44f85628c5f 0x227e3eb87db09e6))) (q (q (w 0x18e2567c89505ad 0x9cc38786398cae 0x30414c8ad18bae 0x1f60b5807c95a7) (w 0x2b5620880270829 0x164c2a08393113d 0xdf244fc5a30fbe 0x1c64352805f0cf2)) (q (w 0xb3c1d288b10ef6 0x227c3e682fb1592 0x168c3ef869d0fa6 0x1f3c51b8ac70fae) (w 0x19e631787d115aa 0x175c4fb85f30e05 0x15041c983950fb6 0x2a243e9870d0be7))))) (q (q (q (q (w 0x2b543e78a370cf2 0x2a0a33cc62f0fa2 0x171234ec5a30f32 0x1cec2c6869d054e) (w 0x144cc84250b46 0x1a763178ad50f9e 0x58402b89f711b1 0x13cc1788401070a)) (q (w 0xe4c1ca87db1592 0x168c3ef84290e76 0x10a4213873b06ca 0x1cea386c5a30fbe) (w 0x2a0c3ef8429150a 0x16342f987cd05f6 0x143cc87c70e1a 0x1f5c3178ad50f9e))) (q (q (w 0x16e22f9c69d0fa6 0x1b5c07e86f1051e 0x158c1c286d5003e 0x1f6c56484f305e2) (w 0xfc42c985410726 0x3541b285a30fbe 0x1f7c21484270e76 0x1f4c2f98ac70b46)) (q (w 0x1f3c51b86790d3a 0x1f4431787d715aa 0x3560118384803f 0x2b421b2ca130622) (w 0xb2c3bd89bf0196 0x8b43cc824d0f8e 0x1f7c3e78a37158a 0x169c2d1822d15aa)))) (q (q (q (w 0x7c29885890b22 0x7e31780050fa2 0x1f4c24c85411451 0x117c23f8ad50f9e) (w 0xfc600f862f08a6 0x164c56a8a311539 0xfc4298834d0b12 0x7e3178541003e)) (q (w 0x1f1a1f8c2c103d5 0xa240d745f384ee 0x18be2618a7909d2 0x13a414381990be5) (w 0x18bc0c8855d0a16 0x174437d86fd0c62 0xbb42a084150166 0x8b42c987991542))) (q (q (w 0x7c26185890b22 0x6bc1a888ce8be7 0x14fc27384e9062e 0x130c0c881fd14f2) (w 0xc5c1c98a9e8c5f 0x15740cb850b09ce 0x1f442f98a370c5e 0x1e6455082ed0a82)) (q (w 0x16242d185910b4e 0x259a2f9c01f0986 0x17cc52184530092 0x2a842c4859107de) (w 0x7e3cc801f0986 0x17ce56a83190821 0x1042317c5931529 0x5743bd463185e2)))))))) (q (q (q (q (q (q (q (w 0xdbc17746798eb6 0xfc200fc01f0d3b 0x18bc51043f1808e 0xa9c39d462f8a82) (w 0x1c3648185d48df7 0x18be24b84650c5d 0x227e17783eb1441 0x1b5436b86a10961)) (q (w 0x13cc24b85410ac6 0x18bc23287d70fbe 0x1752317c7db0fa6 0x12b435186a50dfe) (w 0x266423284970a82 0xf041f586b50d43 0x7c317855105de 0x32c0a3462f8fa6))) (q (q (w 0x1f441e2869c8dab 0x1a72317c01f0c5e 0xdbc44f48cf8782 0xfac35a48d9803e) (w 0x7c46c855105de 0x240e0b5873a91b3 0x14fc236832f14c5 0x150455949678eb6)) (q (w 0xbbc1e283c1146e 0x23643ef801f06de 0x2b0439d4a798fae 0x101c1be842900be) (w 0x1bbc36b86850cee 0x1c642eb87090e16 0xe4c3e683a505f6 0xf141e08a370f9e)))) (q (q (q (w 0x1f7c53c855105de 0x7c1d6862f11b2 0x13cc26b462f8fae 0xdfc0a0844a91b3) (w 0x103406480c514aa 0x1b5c34786850cee 0x1c2438586fd0dde 0x9e42e24a798e0e)) (q (w 0x13a40e485c89507 0x15540cb41c98a1e 0x2a161f585a505de 0x2a7e26181c90b8a) (w 0x162a550c1eb0a7d 0x6942744ab384f2 0x1bec3e34ac18a1e 0x14fc1f884588df7))) (q (q (w 0xbbc1b583710aaa 0xb9a1f8c4c3078a 0x4f44b3465d8cba 0xaf415d82b9040a) (w 0x9340cb83ed07d2 0x29413c825b07a6 0x2a7c51b8a850b16 0x150421e88cf0392)) (q (w 0x7c31784c3075a 0x69c00742b98f32 0x1164287804709d2 0xdac1b88a850a7e) (w 0xf441f882ef0b16 0x1e6415c87d1078a 0x69e31784c3003e 0xa40078351062d))))) (q (q (q (q (w 0x147429f84e709d2 0xc5a15cc19103fa 0x139c1f8c4e90052 0x2a1618984ee92cf) (w 0x234e27388d309dd 0xad431fcacd0c7d 0x233e467801e953f 0xbb41e482b90ab9)) (q (w 0x233c00f87990d3a 0x69e0d3862f0986 0x2a8215cc5070b81 0x6bc27748cf86ae) (w 0x90c4678003062e 0x259c28581970482 0x1a843e948cf8986 0x162c15c88cf0726))) (q (q (w 0xf141e083eb0fa2 0x69c2a9855105de 0x18bc261801f0f32 0x69e51c82d6803f) (w 0x2aa2317c4971511 0xdb422946a1892e 0x2a863e88347119f 0x17ca562c2ef0d42)) (q (w 0x2b1656287d31256 0x25aa20bc2f1082d 0x175c38187050d36 0x2a8423287cf0932) (w 0x164c2e9496b85de 0x10342218146958f 0x2af42e944438196 0x28842c984430ef6)))) (q (q (q (w 0x1c1437c82fb06ee 0x1c3c32b860f0e06 0x19dc38486ef0d0a 0x1f5c2eb870b0dae) (w 0x28c43e687c70f9e 0x2b144b587d31256 0x183e1a38a0a8887 0x1f4c2218a0b8fa2)) (q (w 0x110e56282ef12d6 0xcc24b5cac512d5 0x19dc2c883770972 0x1c2c51a86d7045a) (w 0xb1c2eb877b0f92 0x1f543cb87cb059e 0xbec518844304ce 0x25ac3e9892b0f9a))) (q (q (w 0x1f5c3ed8ac50f9e 0xbbc4b587d31416 0x110e25c84d68663 0x1bbc359863109ad) (w 0x14dc25c85d70e12 0x125c00f82ef068a 0x18c63e987df09e6 0x7ac2c681950b59)) (q (w 0x11c007812f0142 0x14f431887d1141e 0x7c3cc834506ca 0x1984173463185de) (w 0x1f5c31885f292d7 0x175a318c3310fb6 0x12e42c44a0b8946 0x164413085ac946b)))))) (q (q (q (q (q (w 0xe1c2f94abd8b12 0x2a5a318c2ef0c62 0x29b2562c7cf093e 0x24ac536c7cd05f6) (w 0x13cc24f8ac50fa6 0x12e43eb87db0fbe 0x18c43e78331157a 0xb5a198c2ef1542)) (q (w 0x26fc16b46318542 0x119425084ac958b 0x2b2638187050d36 0x135c26e81bd0a09) (w 0x1aac35e84c1159b 0x107417386610d32 0x1bbc3598ac90842 0x1f3c17d85d70e12))) (q (q (w 0x1f543cb87cb0be6 0x157c1ae851f0ae6 0x1f3425087d70b5e 0x198617783310712) (w 0xbbc33083990fa5 0x23dc19846618662 0x17cc4cc88be91ef 0x1f4c24b846511ee)) (q (w 0xcc417783990cc2 0x19861678ac48663 0x17c1bd896d0961 0x27be4f782e691ef) (w 0xcc617783311541 0x14f40f482871549 0x2b5404e8acb001e 0x2882550c799082a)))) (q (q (q (w 0xac43e44ac98b46 0x2b4611681d30576 0xa3c13c82730f8d 0x111454483fb0b8a) (w 0x1a34568853d065e 0x1a9438286370c8a 0x168c25886a30d36 0x10f451b87cf045a)) (q (w 0x1a4a346c465003e 0x1a343e946938d4a 0x13c41c98a6c8d1b 0x28dc34685c11442) (w 0x7c21e8aa10f9e 0x16342c484b90fae 0x1172346c3310b46 0x3c5528a6d8262))) (q (q (w 0x171404e82811596 0x2a92544c41515aa 0x117415d80a11506 0xb2c3bd4aa18a7a) (w 0x28c455a4aa58f92 0x2a841a687cd05f6 0x1f5c3cc8a890f9e 0xb0455c87c89513)) (q (w 0x14f422e81d301fe 0x29ac33b4aa1845a 0x1a3454487d094d7 0x162425c858d003e) (w 0x9ca346c3310b46 0x1bfc2e94a898196 0x119425886a30d4a 0xbec53d46a38b26))))) (q (q (q (q (w 0x1f342f987cf1332 0x1f44229832f069a 0xfbc3eb868d0d46 0x12e455146a38662) (w 0xbc41c083930a6e 0x2212352c4110be6 0x175c38187050d9e 0xe5455ac7db0fae)) (q (w 0x24ca56cc39315af 0x1cec2148adb8542 0xbb41d4816b15bb 0x17c330877a95bf) (w 0x192c33b837d0cc3 0x1c0c38587050dae 0x2b7c1d287190bae 0x1f3c56c87cd05f6))) (q (q (w 0x7c35187d30d4a 0x164c3eb868d0fbe 0x55c22b46a38662 0x114c25187d082af) (w 0x17cc0a983810ef6 0x28c2352c4150822 0x1a963528a3711a2 0x1a8e19883ef0d46)) (q (w 0x2b4c3e382c71585 0x41c0858aa49587 0x2be05783f2954b 0x1124552875b0912) (w 0x2b4429e832f14fa 0x195c37e86470d1e 0x175c39d870f0e0e 0xcc42c6822d1586)))) (q (q (q (w 0x7c34686a30fbe 0x1a3c54b87d28d1f 0xaca347c7cf0d1a 0xe5c114463f8c7e) (w 0x9340c98aa30a36 0x3c29e81e903c6 0x27414382f11596 0x10542088ad50be6)) (q (w 0x1f7c00f87990d1e 0x162425c858d0d1a 0xaf409941e98d46 0x25c1a9813b02a2) (w 0x11fc1f9845308ae 0x2a841978a7a8277 0x26643e787d705f6 0x93209dc13b0fa6))) (q (q (w 0x4cc0f582cf032a 0x117415d80470142 0x23441a684850a7a 0x1f342f9813a8453) (w 0x1e640f487d10452 0x16343468331003e 0x17cc518413b8d46 0x1d6c552895483d3)) (q (w 0x1a943e489bf0912 0x1f4c3bd82cb059e 0x8a43e884970946 0x1634116813b03d2) (w 0xcc400f87990d46 0xd5a09dc68d0fbe 0x7a629c85370096 0x8a63eb88d90fb5))))))) (q (q (q (q (q (q (w 0xcc62328a911415 0xdda346c45f12bd 0x293c223468f94d6 0x11fc46846a38bae) (w 0x1c1e17d83768d4b 0x259a505c2fb10f9 0x7ac56a81910a3a 0x115c05082c1001e)) (q (w 0x2892527c04b06ae 0x7ac12481910a3a 0x293c18988f3001e 0xbb41f785a311a6) (w 0x289602585910b12 0x1dec4bb805f1499 0xe940a887c90e32 0xd5c22b80ff0582))) (q (q (w 0xe4c116804b0f9a 0x1e6417683ef144a 0xbba512c5890b22 0x14dc5128a4f86ce) (w 0x7c09d89690986 0xb0415b87c8944b 0x8b40e98a4301fe 0x266427885b694d7)) (q (w 0x29aa53dc7df12ce 0x29ec37686ef0c82 0x290c050800f15aa 0x168c2c885930f32) (w 0xbb402583570b12 0x1be42e946ed8fa6 0x1194568863d0e0a 0x1e6618784108c7b)))) (q (q (q (w 0xd3431ec63d0fa1 0x16442c989690dda 0x7c26185370b12 0x1bb651287d30276) (w 0x1bb417783470c79 0x16242c98a250fa6 0x25a426185910a6e 0x52209dc01f0276)) (q (w 0xbc41be463d80be 0x2cc36b84190cee 0x19de2eb88b50e16 0x182c0a446ed80be) (w 0x17c38c460b80be 0x28961d2837d0e17 0x1c3c32b864715a1 0x7c2c385390bae))) (q (q (w 0x2b143ef46478276 0x195e3bd85c1059e 0x135c278832314f2 0x192c34286b3080e) (w 0x1c0c38487050dde 0x1e5c3e582fb0bae 0x2212342c7d70faa 0x2b643ef46b3872a)) (q (w 0x1a143e68393113e 0xf6c51b87cf075a 0x1f4425c82ef07d6 0xbbc1f586470b16) (w 0x1312323ca370276 0x5fc0d744c5830a 0x6d60bf81b4835f 0x7aa264c1850991))))) (q (q (q (q (w 0x6040f641eb8302 0x7be0c081ee83db 0x9420d9c17f0365 0x60c12742518306) (w 0x9360c1824c849f 0x27ca342c18311f1 0x5e40ed407380e6 0x1406266850083b7)) (q (w 0xd02182c2dd0609 0xb7c19f434185be 0xcf616f833c867f 0x1412281c4cd0a05) (w 0x13442d04505899a 0x8fe0bd823e8b43 0x67a11dc17b0475 0x133c2a7419f82ee))) (q (q (w 0xef617083bc8a9f 0xeea1dcc2e10771 0x5e40ec43bb85c2 0x6860bb81a083b3) (w 0x12fa181c2dd0605 0x5f425e44bf82fa 0x13060be84c0897b 0x8f2381c4a31121)) (q (w 0x1f0c4ac423d82f6 0x1c260c289968e0b 0x295224cc49911c1 0x12a4537488585be) (w 0xebe17083ae9123 0x182a45ec49d1179 0x1274198460b8952 0x238624e8a988663)))) (q (q (q (w 0x2a1a47cc97712e5 0x178c0004959800e 0x17962f280008bc7 0x22eec5dd0001) (w 0x178400045df8bbe 0x178630881888003 0x622308c6130311 0x185c0c446138c2a)) (q (w 0x62630c81888c2b 0xb9a30bc65b05cd 0x1c3c2eb42e78cbe 0x180e37e86028baf) (w 0x17da2fdc6ef0bf5 0x1bd435445f78dae 0x187e37a861e8c33 0x177232dc6f70cd5))) (q (q (w 0x1bdc30845dd8dee 0x185e37b86168c23 0x184a2efc6e70bbd 0x1b9c32e46138dce) (w 0x636680008cbb 0xb9a30ac6cd0c29 0x1a642ff42e78d9a 0x197e34c866e8bff)) (q (w 0x25aa2f1c6990bc5 0x1924312466b8d32 0x179632485e48c4b 0x3a0bfc17f001d) (w 0x614007418f831e 0x5d60ba800e830b 0x3a0c0c181001d 0x63400741838306)))))) (q (q (q (q (q (w 0x19263bc800e831b 0x3a337c7b5001d 0x1ef400746998f82 0x1b363e2800e8d53) (w 0x65a007c7b9001d 0x2c0cb4007800e 0x3600681968017 0x12f20cbc2e3097d)) (q (w 0xb8c26044bd85c6 0x65e2658196897f 0x12fa25ec4cb0979 0xdbc2ac44bf8996) (w 0x156625386d48983 0x23ba36ac0470e11 0xf1432346d792c2 0x191e09d82ef0782))) (q (q (w 0x17043ef83990451 0x249c50184d709e2 0x1f5c323858b0972 0x160c1b385368453) (w 0x191c00f82290b07 0x107c33542298276 0xbec114441f884e 0xf4c49580a50f9a)) (q (w 0x1f5c09d8a370f9e 0x195a114c64705da 0x145c37685d7112a 0xe6c1cc87191442) (w 0x195e1c387cc8a2f 0x160a28bc6470a2e 0x145c09d8647003e 0x160e25086568a2f)))) (q (q (q (w 0x1f4411486470a2e 0x10340a0837e8453 0x25bc49e890f0896 0xdfe547892714d2) (w 0x3fc15f8a9f0f91 0x14f4240845903a6 0xf2c4958a31068e 0xbb409d801f0452)) (q (w 0xaec34242298c8e 0x234c27785c5035a 0x6042c583930626 0xf141e483eb06ae) (w 0x93228bc04b05de 0xd9c28b4647835a 0x130c29b813b12d2 0xf4a114c229003e))) (q (q (w 0x145e0528183062a 0x195e3e683350e0d 0x13cc373c5430ac5 0x1f7c11487d90ddf) (w 0x19d237ac7db113e 0xe4c32b46f792de 0x1bf608582b28caf 0x162213ec27d0d09)) (q (w 0x2b7a384c229098a 0x29a4487865715ae 0x1f5c3e887cf146e 0x1dec07089be8e1f) (w 0x22dc44d84a30b72 0x150c2b186cf0da6 0x17cc1c987db09e6 0x168c3ef870f082a))))) (q (q (q (q (w 0xbbc3eb87090b26 0x1c2611487d90fa2 0x243c4ca86570de9 0x1f3c11487d914d2) (w 0x1f443eb82ef0782 0xbbc38483c1146e 0x2ad40a889748caf 0x60c56a8393072a)) (q (w 0xd642d1834f0fbe 0x16442c480a108a6 0x195c1e28a4308fe 0x195e11484c505de) (w 0x1bd600580070305 0x162a384c33514a1 0x174a387c3d3014a 0x2abc2b3477988be))) (q (q (w 0x1f342a184a110f6 0xe6c1cc83870fb6 0x8a43ec87d10cae 0x1ee62f1862c8f6b) (w 0x12043dec36708a5 0x16ec4a184088f83 0x227e08282b28f8b 0xbec0a8860b0ef5)) (q (w 0x1c6422c87cd01fe 0x1f5c1cd8367070e 0x1f041e587cf0902 0x9ca305c6570f6a) (w 0xfa452046578c72 0x162c1f585908f6b 0x23be0a4877a8f83 0x112c4a1c11703b1)))) (q (q (q (w 0x256c1d786230bb2 0x15242a380330cd6 0x14a429782fd05e6 0x1b14349837706f6) (w 0x1f5453488b1121e 0xcd425c87970f96 0x25860a980e4875f 0x105456a80f5050e)) (q (w 0xebc3e740f5812e 0x16341ed83f301ea 0xdec330871881eb 0x2b7c325890f074a) (w 0xebe1b988b714d2 0x299402f8a8b0fb5 0x54c361877b11f2 0xbc405983770cea))) (q (q (w 0xebc3e78411082a 0x3d42c985a30fbe 0xdcc1ac87d1066a 0x8a417784b70fb2) (w 0x8742b340f58972 0x22dc36786618a86 0xe543ed86758e32 0x25ae3ec88f98726)) (q (w 0x3d607a87cd0452 0x1f6c53286c514d1 0xbc434749738fb2 0xcd41d787cf0822) (w 0x164c3e683590fa2 0x162425b85a30fbe 0x8a43ec82ef01ea 0x3d611487d911f2))))))))) (q (q (q (q (q (q (q (q (w 0x256c31189430bb1 0xbcc0fa83630cd6 0x1114225803305fa 0xdec1bb85290a5e) (w 0x22c448786c50d26 0x1e5c3e587d514d2 0x43c33c43af866a 0xbf401885e30212)) (q (w 0xdec1bb844b0d56 0xebc4878693032e 0x1e5c3e58a691162 0x1f642b987cd066a) (w 0x25ac3e783db09a6 0xeb41e283c10fa2 0x8a430582ef01ea 0xf041ac87d081eb))) (q (q (w 0x4263e68a310942 0x25d40cbc15108ad 0x28da1d7c799146e 0x4241d783c50782) (w 0x182c11484b701ea 0x21ec2b340f585de 0x4942244109872a 0x182e236810b0baa)) (q (w 0x2ac233cc5a30571 0x1c2c1bd468f89e2 0x11b4533470b874a 0x250e1d68a3491f3) (w 0xb6a4b5c9950acd 0x21ec1508997928e 0x1b442e849bf8e76 0xb6c44e85bc8da3)))) (q (q (q (w 0x27ce2f28680913b 0x2c00680071309 0x29061d6858c946b 0x252252ac64b05b1) (w 0x150c5144a6793ee 0x8a433a87d89453 0x3d41cd83990fb6 0x19d61d684568453)) (q (w 0x1f42535c8b3148d 0xf2c51845838b06 0x12041b3838708a6 0x3d607a82290b06) (w 0x174a114c0b314fd 0x2b3c37945839526 0x3043e24a6f8b72 0x251e4a382d68f8b))) (q (q (w 0x1c0253cc2990b71 0x15e42234897912e 0x24844b785d30dfa 0x42c45b8a8f0df2) (w 0x29ee16387c88af3 0xdd44428427080d 0x29fc0a480c50192 0x112c45886870bde)) (q (w 0x26ba53eca8f12de 0x5ac39d88b70542 0x24542e94a878752 0x1f6c43d859508da) (w 0x59c4df4a8b872a 0x2a1c1ca8a8b0eb6 0x1f6c07a87dd0fbe 0x2a1e0fe855c937f))))) (q (q (q (q (w 0x2a4629b8a8b8a7e 0x1f1254bc0b30831 0xbcc44247c58532 0x2a8633586bc9533) (w 0x1dec3ad810714f9 0x1cec53ec16102ce 0x2a8e3cb87d50852 0x29f63cb87d514f9)) (q (w 0x1cec464c2a11191 0x1f341d98aa314fa 0x41c3064a7d8726 0x59c3bd875b00be) (w 0x19ac365460d82c2 0x18343e646cb8a9e 0x18361d287190726 0x244e16b846d1225))) (q (q (w 0x1bb43bd815d0eb6 0x183439d82a10b2a 0x29f43e783a50e32 0xe4c3e682ef07b6) (w 0x1f1a306c0f50fba 0x26fa53ec2c70176 0x299a306c7df0c1a 0x26fe214873b02d6)) (q (w 0x105456a809b1309 0x114c22b80491547 0xbbc557c3bf154b 0x2b3c3444ab5896e) (w 0x3fc22b83ad0812 0x1cec05e82a114d6 0xea40b1816b0ef6 0x12dc55a87cf137e)))) (q (q (q (w 0x26fc1ca8a66937f 0x299e2a18a9c937f 0x18343e889bf0fbd 0x1dec0b08adc937f) (w 0x3fc2ca88b30c7a 0x1cec21488c89167 0x22c4488870a9193 0x1f340b0877b0e17)) (q (w 0x22cc22c832f1192 0xe4c3e680f50fba 0x22ce25b83a50e32 0x26fc4598aaf0f9d) (w 0x1f443ef84b705de 0xa844e9460d8c1a 0x58c39d86b310f6 0x1f6c251877b02c2))) (q (q (w 0x22ce25087cd0726 0xc3c464c1530831 0x1f3451b88b30fae 0x1f44251877b0942) (w 0x26fe5578a309167 0x104c4ef80d71309 0x1f5a209c16112ea 0x19444ca86b3075e)) (q (w 0x104c39d82a11142 0xe541c087db0e32 0x115c02489bf0726 0x28321d7c8b308a6) (w 0x10a4450864f1136 0x1cec38c87db0542 0x28c40b081630726 0xebc1df87cf12ea)))))) (q (q (q (q (q (w 0x24ca1d7c7dd1166 0xebc30644138b2a 0x1f7c25b82ef01ea 0x15342a588c6875f) (w 0x4b409589848c1b 0x2214087814c8d67 0x289417e82f30802 0x22c438588e31222)) (q (w 0x17c3cb87d50bae 0x2a620a6c3a50e32 0x24f4203801b018a 0x249c385814d116a) (w 0x1c6402f87970faa 0x29f43e4401b874a 0x41c236857914fe 0x5ac3ad877b0e76))) (q (q (w 0x1f741d48a5f02c6 0x6a0a6c2ef01ea 0x1f741ed87cf0766 0x1f440a687cd01ea) (w 0x1dec02f867705de 0x5341d287190f9a 0x231437e401b8fa2 0x28e416b82350c96)) (q (w 0xb3c3ad87c90f8e 0x5360ae81610596 0x1f4407a87dd0036 0xb6c50f85688037) (w 0x22dc32586cf10f6 0x179433383028af3 0xe542bc87da8607 0x6e1d7801b0726)))) (q (q (q (w 0xb5c0828a7b1471 0x1dec39d8a6b0c96 0x58c0b5875b116e 0x15e617783a914be) (w 0x18f419780ff08b1 0x238c1d287190e16 0xb3c0d346678bae 0x192c333877b02c2)) (q (w 0x2abc3e78579116e 0x1f3417784b70036 0x291c2ac86fa834f 0x1dec16b864b0c0a) (w 0x171407f8151051e 0x1a941a683eb08b2 0x4222bccaaf0f9e 0x1f6445b86cf0a86))) (q (q (w 0x69c1c987db0af2 0xebc17784b70036 0xeb419784528037 0x69e1a68a908213) (w 0x17121d7c3ad0829 0x199e14785798b26 0xb6a141c2830829 0x2abc3e846778caa)) (q (w 0xbbc3e68a310942 0x1bf648a8a3a8df7 0x1f44251814d0ef5 0x195632a82d8829b) (w 0x30411a89db1141 0x1cec3e487c71472 0x25d40b082cb059e 0x3d43ee8aaf0f9e))))) (q (q (q (q (w 0xe5438c83930fb6 0x6c0a682ef0df6 0x6e07a87dd096e 0x536083846d088d) (w 0x1402182c0170609 0x34c20a46fb8386 0x22ce1138a348e17 0xdec1bb86650609)) (q (w 0x173a182c4310c2e 0xeb420846658a86 0x26fe222891585e2 0x1064208809f07ad) (w 0x153e364854e93a7 0x1b26185850909cd 0x10524edc90b0961 0xc2c27349df82a6))) (q (q (w 0x287e26186c8941b 0x23a2512c32b0ae1 0x130c55e4a31862a 0x28e62618536946b) (w 0xdda51dc0d90831 0x4c2f24a4786be 0x29ae1be8377006a 0x102c04783bd0d02)) (q (w 0x26642594a7b880e 0x4ea53ec8b11216 0x16ea548c2ef078a 0x26122ddc5b70df6) (w 0x12e427346fb8246 0x2541dc4a998af6 0x2a8a55ac57d0af6 0x2b0e229845706a6)))) (q (q (q (w 0x2b162a883470a6d 0x11641e681271309 0xd41a04acb88a6 0x2b2a1a0c37d06ee) (w 0x1f5c182832f1462 0x10ac1fa87cb0faa 0xc1622f84350e76 0x2b0c47483cd1309)) (q (w 0x35c5654a3186a6 0xd0417884191462 0x19b418284bb0fb2 0x10ac3e587d50cba) (w 0x117c21a873b0862 0x11dc3ad84730fa2 0x22c436f8911156a 0x16544ad867d124e))) (q (q (w 0xfd43e587d508e6 0x14a2182c42b0862 0x29f232ec36306be 0x1f7c4608aa9060a) (w 0x2a961e58aa4860b 0x29f455283050fb9 0xc1655487d108be 0x1afa02dc05b0bc9)) (q (w 0xd1c5484a7d8bce 0x1a7e34f84069587 0x4ee51a82eb0275 0x2ad2567c5950b05) (w 0xc144af49ef93de 0x19962ca8664860b 0x1162568c1271401 0x157256bc13106a6))))))) (q (q (q (q (q (q (w 0x14fc00f81fd05d2 0x13a200fc4c31472 0x7a256cc4ef064e 0x2b762618a3906d2) (w 0x51a56fc3150831 0x192c16d46338c66 0x116405183d495c3 0x12041a3860f15c7)) (q (w 0xbac5154ae585da 0xa8448189f695cf 0x24e2481c2d705b2 0x24e622b858d01fe) (w 0x2ba610d829f05a9 0x174c2cf859d0c1a 0x241e94aeb8baa 0x16cc2e94aed86ae))) (q (q (w 0x2bc643d894895df 0x158a579c21b05a9 0xe6400d4af58a96 0x240c57cc39f15ef) (w 0xc143e985d7112a 0x2cc1d743058fbe 0x240e1d6857e875f 0xb5a57dc32f08b1)) (q (w 0x2bfe2e28afd851e 0x2c06243848505dd 0x14dc29f8371150d 0x2c0e2c985c2950f) (w 0x18840ed4b05851e 0xa440f98b078c26 0xb5c16c8037037e 0x248444a82b10566)))) (q (q (q (w 0x1f1c11a8a8f0bae 0x1f5416582cf0f92 0x147c3bd87dd0f2e 0x2c2e06f8ade9613) (w 0x256a586c0df0831 0xd7c334c3410cd2 0xf8c505842105f6 0xd9c2ad85709417)) (q (w 0x6bc22c8191038e 0x13a416780290d66 0x140a359c50709ce 0xc8c23784731542) (w 0x159c25884b30382 0x22c44ca890b0ac6 0x1f6c2a18aa194d2 0x1f5426986b38d66))) (q (q (w 0x1f6418285af0f96 0x15ec2e68528961f 0x115c22c83ad065e 0x2c4623b875b023e) (w 0x1b7c361890b0962 0x12ec4938a8f1162 0x1dec3e88b0f0fae 0x11dc3864b0f8fb2)) (q (w 0x1f4c58787dc8e1b 0x6ba584cb090992 0x2c3e27484e70052 0x2bfa589c0f90b89) (w 0x164c2eb8b15912a 0x2c5e54789530ba6 0x2c2258cc30b0831 0x285a584c7d30d1a))))) (q (q (q (q (w 0x2c6e28382b907d6 0x7242e4827f161d 0x22cc1d3427f89d2 0x114c2988571039a) (w 0x2c6c17582ed0b52 0x9fc15c8a170b92 0x73618283730a0e 0x16040d682370f8d)) (q (w 0x12f404483b7130a 0xbcc4ad86190bb2 0xf6c55784ef0f9e 0xbbc178801700c2) (w 0xd1c1a9887d06f6 0x2bd42a08537065e 0x9fc278850d0ac6 0x147c3cb87cb0faa))) (q (q (w 0x31447041ad89a6 0x1841ed895b0bb2 0xdec17782f3002e 0xcbc1a387cf10fa) (w 0x1f5422984570822 0x12c2459c7970f96 0x22cc1d6857b0b9a 0x143426f856315ea)) (q (w 0x249c36f830509e2 0x17bc5348995121e 0x238625c88b11216 0xfe44598473117d) (w 0x114c197887d05e2 0x164c1f587cf0af6 0x285c2e082eb155e 0xc140d684b911c2)))) (q (q (q (w 0x243c49386df0fba 0x22c42f78a69132a 0x6b63e981cd0fb6 0x7361db80c50819) (w 0xd4c55187070f9d 0x1c1e2298457065e 0x98400281b10519 0xfac2d589e90a26)) (q (w 0x1f1c15385c50b92 0x109405980cb0e76 0x1f3c17d8407081a 0x14da0d8c3ad0fae) (w 0x144417742a78aa2 0x6c45578a171167 0x131c56287d70e0e 0x12cc50584b08363))) (q (q (w 0x242c534890f0a3e 0x8dc2ec47079162 0x17343e3895b0afe 0x12cc25880e3085a) (w 0x1cec1d683cd130a 0x18451884110832 0xdec17882ff05ea 0x14dc197835310fa)) (q (w 0x13c42b18af50a82 0x1f2c3ea8aaf142e 0x1c1c3e787dd0f2e 0x1f5c26381b10fb6) (w 0x243c4ca890b035a 0x29a4458893d0dbe 0xc143e587d5124e 0x6b63e88b090fa6)))))) (q (q (q (q (q (w 0x14fc2aa804703d5 0x143427341b18a6e 0x23862868a0c8e0f 0xae4506c3ef142d) (w 0x144450b4a318a0e 0x199c16b4aa385d6 0x1a343e94b1d8ba6 0x2b8c22941ad835a)) (q (w 0x2c3c1df828295c7 0x285c4b385c909d2 0xa0e2838aa30392 0x16bc3e587d51541) (w 0x48c22b4aa189a6 0xd244c283cd163f 0x150c5504b219596 0xc141b982830fb6))) (q (q (w 0xd62141c7d90992 0x285c2e082ed07d6 0x24403085d89647 0x16644ad88b514fe) (w 0x2cc2bd858106ba 0x2abc20c83ad05de 0xbfc17a87cf0822 0x13c426b82f105f6)) (q (w 0x1f2c3ea8aa31646 0x12ec18283730f2e 0x1f5c49386df1406 0x1f643ee87d30506) (w 0x166c118857c85ff 0x1f5431285e703b2 0x16642e746258f2e 0x13dc312866308de)))) (q (q (q (w 0x14ac2b1856703e6 0x150c19c833314ee 0x1f2c3ea87db12e6 0x22dc37c86cf0976) (w 0x2a3c36189270dbe 0xa0c3eb82ff0fb2 0x2c243e987d10fba 0x141c13f41ad835a)) (q (w 0xa0e116828c84ff 0x67e0cf85e30c39 0x6b63e9868d0359 0x285a146c16315e1) (w 0x1c6217fc2eb0656 0x6c572839b0dda 0x1f6c146877b05fe 0xc140d687d115f2))) (q (q (w 0xbb43478a16851b 0x150c18282ff0036 0x2be43ed828d0fb2 0x187c0ec41ad835a) (w 0x1b7c2bd428d8bc2 0x17c44c44f7924e 0x6b42328b168c3f 0x2bda312c7d3060a)) (q (w 0x1a3e18286251546 0x1bb617582ed0035 0xbcc206808d14d5 0x1c6635586ad0cd6) (w 0x641378337033d 0x136c1bb808d0372 0x1c6425e82fb081a 0x158c2e6857b0afe))))) (q (q (q (q (w 0x1f2c3ea84690ad2 0x67e57a83b30f2e 0x22dc36785410ac5 0x1034009837c84df) (w 0x178430685d905e6 0x15a42b1821b042e 0x16042cc859b0122 0x1f5429b84b90af6)) (q (w 0x111c01c87970f96 0x9bc1d98445065e 0x280c36f819f0d26 0x22c44888687124e) (w 0x285c27888b70d9e 0xc1434787db0dda 0x1f740d6851f0c4a 0x13c41378536833f))) (q (q (w 0x137c1b38af90fb6 0x274c50b83270036 0x67c3e786ed087a 0x9be0d68625060a) (w 0x288428c81930b55 0xc9c57c826f066f 0x67c3e78a1713a6 0x1bb418281ad087a)) (q (w 0x150c558419f8c4a 0x67c3ec87db04df 0xc1450b84f10a0e 0x25ca28cc6250dda) (w 0x14643eb84bb1456 0x67c3ec83350fba 0x67e31286ed035a 0x2c3a0d6c28f1349)))) (q (q (q (w 0x2b0c00f45198392 0xf442c8401f8a1a 0x9e415e824c8b9b 0xbba13cc25b0142) (w 0x11bc53d462586da 0x22c445f89110d0e 0x2aa43e9468f85f6 0x226623284b08e33)) (q (w 0x17242e085930359 0xbec2218ac494f7 0x141c28887d71522 0x2bfc182444389e2) (w 0x1a6c25887d29523 0x282c3474aa9916e 0x1b9c3ec801f0fae 0x1e5c3e587d50abe))) (q (q (w 0x22dc36787d30ae6 0x2a943e788b11222 0x1f441828aa908be 0x7e278819f0e32) (w 0x1be41bb85210ba1 0x2a442c984d70fb2 0x280c22184f105f6 0x1f3c28387d7124e)) (q (w 0x2444554845f154a 0x1f4445b864b1162 0x7c3ed819f0e32 0xa3c4a3401f860a) (w 0x7e182801f0b92 0x3d2221c70f0b11 0x148600f819f0656 0x22dc32583a114e9)))))))) (q (q (q (q (q (q (q (w 0x3d429085c9051e 0x1f6c182819f003e 0x2b8a00fc01f15f2 0x67e0d38a8705da) (w 0x27c2182c30f09cd 0x1cc47745218076 0x7f40f5407380ae 0x87c30886268d1f)) (q (w 0x189e0348384843f 0x2612387c3eb05dd 0x234238cc06d00d2 0x179a477c3ef07d6) (w 0x23bc35a49f18436 0x67e1a6819e9417 0x274a53acb0108b1 0xa9a548c2eb060e))) (q (q (w 0x1cc47242a7868a 0xeb407f80a3080e 0x1ce1a688d108b2 0x16e2472c21713e1) (w 0xbc454c49f184d2 0x95411e4a99880e 0x2ac61e482ee954b 0x1b8e33586e30b41)) (q (w 0x2b0e1e780dd0829 0xf04572c5a30b11 0x2bd61c489c095e3 0x176257bc3cf0829) (w 0x32c3814af98122 0x2c8e2c9858c9613 0x162a592c62b0475 0x29dc2904b27845a)))) (q (q (q (w 0x25cc36189950a56 0x1f5425d8a8f14d2 0x1f6c2a1801f0f96 0x141c18245218fb2) (w 0x2ca645385b692e7 0x2b7c26381b1034d 0x4a418883850046 0x6c61a684591596)) (q (w 0xcac0128b2105dd 0xc14557841909de 0x132429087d7061e 0x11cc237845f0362) (w 0x11943e884770eb6 0x7c3e687d31552 0xc4c1c241b18fba 0x26744c287191597))) (q (q (w 0x2b8c26380a3024e 0x23441a6819f08b2 0x1a6c25987d28e33 0x2a844cc4b21916e) (w 0x14842a187d71642 0x1f6c0d887190fb2 0x11bc22f801f0f9a 0x1d6c23287d108e6)) (q (w 0x1f743e98aa908ee 0x238c34180728a43 0x1f4c25986a70d36 0x7c3e68aa908be) (w 0x14fc2a981ea80e7 0x266415c84c70a6e 0xefc47787cf00e6 0x11641778129024e))))) (q (q (q (q (w 0x23441a68389071e 0x1f4423b875b08be 0x1f343e98aa908ca 0x2abc57a4073803e) (w 0x11943e8845f0f9e 0x7c3e687d31552 0x2a86264827e8e33 0xeb44bc86fb08ad)) (q (w 0x13c42738a990626 0x1d6c22f88a70b6e 0x1f3423287d108ee 0x237c46b8683003e) (w 0x1f7c3e98aa90b2a 0x1cc26487191542 0x2be237dc7dd0a42 0x160445a8a7f0062))) (q (q (w 0x2b341fc84010602 0x2a3c49389b71406 0x1af413f87d70976 0x2664210895b0cd6) (w 0x1c641fa8b210846 0x157c03987d90992 0x1e5c3e587d50a42 0x1f4c554847308de)) (q (w 0x8d44ee40738fba 0xc060eb852e84ff 0x115c0d883bf1381 0x1dec08f84590686) (w 0x117c23b875b00e6 0x11943e8801f0f9a 0x2c420d8c7d31552 0x12ec54786c3136e)))) (q (q (q (w 0x47c22c834d0fb2 0x1f4422f84770eb6 0x1f343e98aa908ca 0x1acc4cc43f9803e) (w 0xfe43eb86fb0846 0x1f6426481b10f9e 0x1dec08f8459069a 0x1f2c3ea87dd00e6)) (q (w 0x1f4423b875b08be 0x1f343e98aa908ca 0x8a45094073803e 0x47c091877b130a) (w 0xf2c4bc845701fe 0x1f3423b875b08be 0x11943e88073003e 0x2c7a0d8c7d31552))) (q (q (w 0xe4443d422987a2 0x22dc2a186cf0ace 0x1f644e082ef0fb6 0x115c1a68343078a) (w 0xfe600f87cd08b2 0x5242f280330569 0x29fc2f78921018a 0x1dec00888b1151e)) (q (w 0x49c08f87c9130a 0x198c1fc80ff0252 0x1f3c1148b210842 0x1f443ad80730362) (w 0x119423b846f08e6 0x1f4c3cb87cb0faa 0x1e62039caa908be 0x4a61878419013e)))))) (q (q (q (q (q (w 0x1c1a0d8c1c709d9 0xecc20441c78612 0xfe62b98aa28453 0x7c3e686ed1255) (w 0xc1c208401f80e6 0x2ec52e40738796 0x167c2ce860c8a43 0x1bb626188d28d67)) (q (w 0x1bee2d681950ab9 0x1c1e012809f02fd 0x1fda38cc3110831 0x34c39e475b8542) (w 0x12ac3fb894f086a 0x1f26261853e8f2f 0x13fe27e84ff0c19 0x27ea3eac54b0acd))) (q (q (w 0x10d445f45ed8bda 0x43408885e48faf 0x1f6e14e82d68fb3 0x229e16b82590ba5) (w 0x122e245848905dd 0x1e7246fc29b05ad 0x2616003800d0016 0x22a24ccc0750709)) (q (w 0x15cc2724a1392a2 0x1164051845289cb 0x2a660d184e894bb 0x2272550c36706b5) (w 0x72c0d9489d89e6 0x28e42618a8a9547 0x1e7447985cc9517 0x90c2d2858a9553)))) (q (q (q (w 0x250e4a18a64955f 0x195a566c09b0829 0x1e44f146578166 0x273c4c38311070a) (w 0x175411689c895f3 0x8424e4c5410b1a 0x26c3d84b118426 0x2c8622e88ec963f)) (q (w 0x261c06e80e30f61 0x2cb620889869657 0x1ec420a809b08b9 0x273c596831111da) (w 0x2bfc4da4b2f930e 0x22544a989c50b26 0x170257fc6b70d62 0x12d44ea4a0d941a))) (q (q (w 0x275c37f80d91216 0x1e544da89ad138a 0x2bfc26b84f1141a 0x2c043ab845f05e2) (w 0x23b44c389cf060e 0x1ed44c887930f12 0xdb420a877f05de 0x13144768b210262)) (q (w 0x273c596830709a6 0x2cbc4bc8b2f130e 0x2cb41c088ed139e 0x2b3422b44b5939e) (w 0x271611a857c935b 0x158a19bc337142d 0x13cc2bd89a99352 0x1ec2566c795136a))))) (q (q (q (q (w 0x15ea57fc07500f2 0x1d44f14405880a 0xefc57a89ce9643 0x2cbe4c388ed096a) (w 0xcda598c2ff05dd 0xf2c1df8b3105d2 0x2b34269898711da 0x2cbc3c889e50a86)) (q (w 0x23b41e587931322 0x12d625a83ad130e 0x14dc4c383070d39 0x266a566c9d1139e) (w 0x14fc0fe836f1382 0xf2c1df84c70a6e 0x274447689cf130e 0x1dfc4e484c69383))) (q (q (w 0x11c098853f0a7a 0x26c17787b111de 0x117c1b2841506da 0xc1c4e8845d01fe) (w 0x273c46889870822 0x134c25a89c111da 0x12d6309866c86cb 0xa3c2bd89ab04e9)) (q (w 0x19b62e085c90b26 0x270620887070831 0x1e3418784c909de 0xd3c4e8898706ca) (w 0x23b443c89cf11da 0x273c1b2878d061e 0xf343d849c9930e 0x273c187841115f2)))) (q (q (q (w 0x23b44e483650f1a 0x27241c28b21130e 0xd943c68987061e 0x66445d4365939e) (w 0x22ee27384ef09e2 0x27264e78799130d 0x273c467c343119d 0x15044e34af991da)) (q (w 0x11c098853d1002 0x3fc04d822d0f62 0x280422f84150b1a 0xc444e888d111de) (w 0xc1c57c82ef11da 0x12744c389cf165a 0x25e43d849c786ca 0x1f043da8415013a))) (q (q (w 0x2be417789c7098a 0xc1c18889c911da 0x271e4c389cf165a 0x117257cc2c913c5) (w 0x1ec420a809b0702 0x23b44e78b2d0622 0x88428d4b21930e 0xfbc4bc451b8322)) (q (w 0x1de44bc4b2f8b8e 0x254c47689cf1642 0x264427884d70d62 0x262459682f1138e) (w 0x2c8459785791392 0x6ca597c8ed139e 0x74c4f18211059a 0x115424287689663))))))) (q (q (q (q (q (w 0xad2599c0ff020a 0x2cc235bc6b70be2 0x1adc4f180750ade 0x13c40e884d71442) (w 0x7462c989cf1312 0x273c4e38a0d12f1 0x2c235bcb2111da 0xfcc093826301ee)) (q (w 0x1ac44a9877908aa 0x13c42df81d109ae 0xbc45978b330d6e 0x26244e389910622) (w 0x2c841a780091392 0x23b44e78b2d060e 0x261c20a8365093a 0x8c427d89e08163))) (q (q (w 0xacc26b8ab503aa 0x17c444388d7056a 0x25743bc87010df2 0x1ebc42888ed087a) (w 0x16541ed8365093a 0x2ccc058885b12f2 0x2c841a78a6d1002 0x262447689e51322)) (q (w 0x273c59682f11392 0xd9424e89c710b2 0x10540238b1e8163 0x2c44e8853f08ba) (w 0x261c596831111da 0x27244e384c7139e 0x2c446782ee8163 0x23b44e78b2d060e)))) (q (q (q (w 0x1043d840b1930e 0x10620c83850046 0x261c47680b1079a 0x285c44640f7939e) (w 0xefc2a186af09e2 0x261c47680b10796 0x26444c48365093a 0x26242638acd13ca)) (q (w 0x215c07b82f1061e 0xbbc1e589cf0712 0x23b44c380b1077e 0x10207bc365093a) (w 0xf344e780f7060e 0x10647689870162 0xa3c14c85c910b5 0x1604370863904e6))) (q (q (w 0xeb457c8801046a 0x1ec447489d510b2 0x2cac4eb80b3079a 0x26244c8832b0832) (w 0xbbc18389c114ae 0x273c1a783bf0686 0x2c41e58365093a 0x1044e8898711da)) (q (w 0x278c57f83848083 0x11341b682ef060e 0x2c41e683bf0082 0x1064c389cf11da) (w 0x2772058c367074d 0xa5449a40f7852a 0x98e04e818283a3 0x117422c83e90c49))))) (q (q (q (w 0x9321b2c325060f 0x16442c484fb84c2 0x18962a485d08b7f 0x1642358c2951375) (w 0x9842c846b78796 0x16423bcc3cb0b12 0x1de61e58779049a 0xb623d8c2d10081)) (q (w 0x223610e85ed8bda 0x6ba467c9bd1375 0x23b627384ef0396 0x14da49ac23501ed) (w 0x13ba347c53f0d1e 0xbc426e495d861e 0xd961b28384930f 0x23b24c4c30b05dd))) (q (q (w 0x12ec2bd4991861e 0x271e4d0857e9377 0x1024e4c1510081 0x1b442b249cf82a6) (w 0x17242e284f10b26 0x1b4650c83848acb 0xeaa4e8c5930b81 0x26dc2bf49d586da)) (q (w 0x1f4c24b87d08aff 0x275e11a82708fa7 0xa3c14c85c910d5 0x1f4e3d887d293c3) (w 0x26ca4f1c30f0831 0x4f2c2e30996 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(13,123708749971630),(15,1425502),(32,15033679967),(33,129207784038539),(34,36574249222369283047620663),(45,1012658830855501803807421095942),(57,1094495120404373705),(62,68008497531913405362946182),(87,9003002017000365203609),(88,1008919579853389968),(106,932356186828890247),(122,133605763907758),(123,30239925411862),(132,120960976576587),(144,707150362641645626),(146,3121499),(148,127008023109779),(157,9150679564477508763822),(166,12765570287405264789533),(171,990912328638914711),(186,80273610948643),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,99515601338502),(203,120960977617055),(207,73148867582310617599099087),(208,1324114368224616454),(211,8855495625552529318092),(214,12416090204),(215,819750800968704134),(216,1044962120431968425),(217,1035927981128999046),(218,1035927981531652230),(227,1121523315976560841),(228,136904701657257),(230,103367400751573946060759059),(232,247725470517501974),(236,1342104577746755594),(237,1342130966025822218),(244,8707921672962785788108),(245,837765199746654346),(246,1053944579064430763),(247,1053944578930204810),(271,277328793864097631546246447120),(276,103367400751576146292432918),(285,11289668611578937106450),(286,282280554095039643588122443794),(287,11289920815357093109778),(294,837769598330101906),(295,1089973376620331187),(296,1089973376620322962),(305,98416425255046),(311,62129588469854),(316,12416606363),(318,837771247530205330),(319,517946396499173398),(321,828762947891413043),(326,247605539200120032794440384522),(339,1085496717980852429),(348,136905574195431),(371,14794739153262386675778),(383,16712089801),(384,13355924648406880313355),(385,2068998919981883390543564107759622),(386,1044962122311327951),(387,120410080870554),(408,6510305311),(411,9187568551774012473544),(414,12175256455500821782538),(415,12175328513094859710474),(416,827043686533885362014251483206),(428,8634067138824709456076),(434,986402131404865678),(447,232760233658150531925342208031),(471,14429085719),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(504,70126220951341723301773511),(508,136905372541043),(511,175929981067312),(514,1616856045618741330),(521,66528171720760),(523,118211594076231),(525,1040449725517127830),(527,122408203798455938494070850),(545,9003105606939157643476),(581,123709890822301),(583,123160135155868),(584,133605361377430),(588,436897548205604886),(602,12212194965348715659298),(606,194620672491619),(607,194621209395299),(608,130307832815788),(610,15705358563),(611,16242229475),(612,16242262243),(626,124807925784691),(635,522480785271013458),(637,1103484175502434450),(639,2454451369437833468400015279292450),(640,13282160193960348811304),(641,13282196222757367775272),(642,13282196226605859799080),(651,69823509818040105039192202),(652,9187523510829667762350),(653,9150670557827942441133),(656,28411823044005510452027406),(669,8670987641972487217325),(679,14610325769466728251436),(684,1288077325875011610),(690,1121497469869195312),(700,16711614581),(703,1878064824006098994),(705,7785398364),(720,13724918087124272185396),(730,13577348635933521944624),(733,931039717331005828323848421448),(735,8966135548799832473746),(742,1094498968963268755),(747,3539038),(748,14351864145614343323654),(749,8486466158039661658246),(750,14499438098204019736582),(751,14647012050793696149510),(752,14315123789751604543522),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,1117021357562339383),(757,3449143),(758,7584178224),(759,3514655),(760,3547451),(761,1035946125889749192),(763,3481873),(765,3449113),(767,3318043),(769,3416349),(770,3383583),(773,3984920108318981578781),(774,2292182186367447838471540521107490),(775,1058469622188753101),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,14499591248083033849922),(780,3187043),(781,990912324880752787),(783,28412671598735401207119889),(786,208914994782253),(787,932356186828841099),(788,136355885252793),(791,6510305368),(792,21475827737),(793,3579091739244241305622),(796,3547447),(798,10551960991959626235921),(799,51681006338074),(803,69822329082286605218234503),(804,711649014735487006),(810,7584153648),(811,1950141655537868850),(812,2028448957264014187361744988487686),(813,3219787),(814,1630361895557636173),(815,3318091),(816,202317723688977),(817,15052993570294320398402),(818,14020070494803673833564),(819,16711065657),(820,454634856505791657618867495018493681123394),(821,14942313105852063088706),(822,616564261504849560192244039702),(823,1035908187906162790),(825,3383631),(826,120960977158227),(827,62129386750000),(828,1121529914053157077),(830,3187027),(833,3383639),(834,837771247731761298),(835,3514711),(838,14831853662),(839,8670987639222433071242),(841,3514715),(842,2028478672963555933725056765018140),(844,1089951383434608754),(846,15906537672),(847,29319919527920164951179334),(848,794715),(849,423388948615282714),(850,8670983144970466771151),(852,1080944184179867760),(855,4169450606599632339014),(856,30239120105494),(857,2454461274167221145002836253540386),(858,136905574195437),(859,1094498968963571890),(864,3023211),(865,3416427),(866,3481963),(868,1085494518957662409),(869,2271899778577775247328590166507564),(870,1116972981198831736),(872,66196621656208826298450062),(874,1090000867430719627),(875,1117015867253014586),(877,25503375468),(878,1666398390298755122),(879,3449203),(881,2434178864865468816033824912195636),(883,202317723689064),(885,3121529),(886,74962367014719950362837190),(887,1657391190910001255),(890,810746350761476242),(891,2842959),(893,9150688574425945243852),(894,508965587872251933),(897,1288079525166702614),(898,614054529363309102598229131288),(899,116009685147786),(900,3948026620722459328591),(901,118211594150041),(902,59380138229789),(903,134704336044232),(908,118211392749703),(924,684627416971264024),(941,1116992766971658265),(956,73450582456316567458594962),(971,74960116147105199498666038),(972,127008023134415),(974,819735405792378934),(976,837749804301860922),(978,927821796849270862),(980,963869287847886934),(982,981864992377716826),(984,15033819231),(986,133605831188693),(988,11326598117525976858630),(990,120960977617101),(992,133605831123122),(994,299616551824215101230518034457),(996,1094503917571096746),(1001,15034171487),(1002,202317723443248),(1003,544988887534764057),(1004,123615100291544634567647238),(1005,21475827765),(1084,133605361377478),(1085,95667176218673),(1086,1504255607157899334),(1087,196819561537603),(1088,196819561537571),(1089,113813011112078),(1090,2028466290842674116885172300431366),(1091,3383655),(1092,2629919),(1093,1445707159513022486),(1094,7584178193),(1095,2351152),(1096,3579064710499651502097),(1097,708176663915671796788658708502),(1098,3547457),(1099,25568935984),(1100,193520556818523),(1101,3449209),(1102,4464621029226359226416),(1103,1414162721943052317),(1104,175929444204561),(1105,8264979067335235330075),(1106,1094503917638443206),(1107,208928684867637),(1108,193520556769311),(1109,13872496542763753201752),(1110,8486484160886587252763),(1111,2892063),(1112,3506270),(1113,1121528814004502732),(1114,51679127060494),(1115,3383390),(1116,4464634545523806421080),(1117,571996609764109550677930729494),(1118,436897544447148054),(1119,53332622934104),(1120,6510329944),(1121,36574286196931022469922886),(1122,3383611),(1123,2028448957264014187371642338213922),(1124,14430027935),(1125,3481959),(1126,1914086473058533414),(1127,1116976274162892822),(1128,1058466873409683663),(1129,9150666051479267770566),(1130,1094495670428688586),(1131,3383667),(1132,13208413754460270772294),(1133,544997684231782448),(1134,14228775057),(1135,21475270681),(1136,1121523315976626377),(1137,3547423),(1138,15089945614031377539106),(1139,1058439931279917086),(1140,118210788794503),(1141,10551960998558575091726),(1142,8523413684433464967302),(1143,1103511116020621519),(1144,15200662114420499660848),(1145,1094477525801844870),(1146,14430052502),(1147,29319919527915216276021265),(1148,104576031423285595509874717),(1149,2629947),(1150,32439351525418),(1151,1044962122311065775),(1152,423364755332448270),(1153,1666447868389384242),(1154,711655063055761438),(1155,963850593868234838),(1156,3121523),(1157,3514721),(1158,2892097),(1159,3481935),(1160,3514703),(1161,63777781776413),(1162,14429085767),(1163,119861130018911),(1164,1008886590141939808),(1165,3383643),(1166,2892123),(1167,2842939),(1168,3416379),(1169,2580767),(1170,123709890977999),(1171,3440734),(1172,123159665033311),(1173,15101231311),(1174,117661569892447),(1175,3383607),(1176,36574286156372784414244886),(1177,66528238829624),(1178,517946396431818774),(1179,12728703817006916894786),(1180,94909679945352030904270907),(1181,1292563883072208918),(1182,3449175),(1183,2810143),(1184,28413003779752411055472662),(1185,109416789780668749611425866),(1186,2547999),(1187,770104),(1188,770096),(1189,1117010367546572857),(1190,108207347069405839422177310),(1191,9150593984536427307062),(1192,2892119),(1193,3416445),(1194,32439351525402),(1195,1117015865104793657),(1196,71637378225854510466957447),(1197,14315123807345938333762),(1198,1040455773166624934),(1199,6510329948),(1200,819738705199775878),(1201,120410952876179),(1202,1062978718233223343),(1203,8560329705974331457736),(1204,1094504467595583658),(1205,233653805088816),(1206,2892111),(1207,3416411),(1208,9187528005075795230806),(1209,9187564043226314367183),(1210,117659422408799),(1211,113261375897695),(1212,990912328639307915),(1213,1044962120432017583),(1214,1117012564959494239),(1215,13208413754460270542886),(1216,1117005967889727583),(1217,1117010365936238687),(1218,819754099772031030),(1219,1612398074918617126),(1220,1040449725651321031),(1221,8633787858466026315806),(1222,8929278060856559296542),(1223,8634085096041432768608),(1224,69823804979453883109982342),(1225,8486340030308973068315),(1226,3481969),(1227,6308692016),(1228,932356186829086859),(1229,16108069036),(1230,131956429463696),(1231,3383659),(1232,3039547),(1233,3121208),(1234,7785381944),(1235,3121515),(1236,203966991138920),(1237,3039543),(1238,990912328974876819),(1239,3375160),(1240,16616688732438838669006218255830958086),(1241,2028404384168011861222355525255174),(1242,1116979576859156510),(1243,3416435),(1244,35063091961344752762634262),(1245,13651113095330943262802),(1246,136349642858551),(1247,104580015920006067334496327),(1248,118210788909194),(1249,208915330392156),(1250,13651113095330338922551),(1251,1418697662014308402),(1252,15033655391),(1253,129207784136843),(1254,1058466322848465038),(1255,15033622623),(1256,16712007797),(1257,1089990971021230278),(1258,1080987070703927440),(1259,11437499272096421175334),(1260,13651108582383788974135),(1261,235851754487900),(1262,30790016974870),(1263,14430126239),(1264,8560325134194445836313),(1265,127008023109782),(1266,245127845437653925773738852358),(1267,1414193508872806426),(1268,1103514963975757970),(1269,13355960682153647882282),(1270,238048227246122),(1271,503637179181652529255754080857739783372866),(1272,113643491678315715204898855),(1273,12507189738243388162054),(1274,1058466323049865370),(1275,131953073455153),(1276,208914793455708),(1277,202317723689008),(1278,118211393167510),(1279,118211393183894),(1280,1094495120404332698),(1281,3449191),(1282,1040449725315760270),(1283,1013430326440575130),(1284,123709890977992),(1285,75264524669136513130995919),(1286,136905439903965),(1287,120410617782426),(1288,1080963428250878096),(1289,188572754444319),(1290,121510196510920),(1291,136905439903956),(1293,118211594543307),(1294,16711614569),(1295,8966203116541158547657),(1296,1121530463741853896),(1297,1914089222441615402),(1298,132506990485680),(1299,131957167767754),(1300,62129588387932),(1301,16175079636),(1302,1053959974374162527),(1303,963883579619401744),(1304,1121529364297343197),(1305,1080981572138434655),(1306,9150679564477508780242),(1307,119861130149983),(1308,1094504467595583690),(1309,118210789040281),(1310,1080983771698561119),(1311,123159128162399),(1312,134156727500883),(1313,1094498968963555482),(1314,16712106153),(1315,12322848430735546228806),(1316,1094498968359362743),(1317,2842911),(1318,3468253625725281845262),(1319,14228742344),(1320,423388948615282762),(1321,53332421525578),(1322,3375152),(1323,15503794342),(1324,1099011915513651410),(1325,157783878352922),(1326,120960977551507),(1327,1080987619922919581),(1328,7505387856700126030729720984199195),(1329,3984920108869878431818),(1330,1630365194696540234),(1331,63779258589278),(1332,3473502),(1333,8296332500252447499213750187253778),(1334,986403780672577675),(1335,66528238960696),(1336,10551960980964509982742),(1337,64987548258139110620332170),(1338,986399382491603098),(1339,1657386792527913033),(1340,13872496542763148828697),(1341,16712007772),(1342,13318999609771288756258),(1343,51679127093270),(1344,1292563883072307222),(1345,136905573720243),(1346,1040455772629418119),(1347,1080993118353596618),(1348,11437373169657520209951),(1349,8966198612941531087050),(1350,423388396711567382),(1351,3407966),(1352,1089990971021189321),(1353,3121246),(1354,63778922938460),(1355,14430027799),(1356,1044962122311000233),(1357,27649802348),(1358,7785513054),(1359,51681006272538),(1360,128657491845258),(1361,1049465169229701254),(1362,282280554205729115229634494482),(1363,833265998702641303),(1364,601707171482019217629267410998),(1365,13208990287230585815110),(1366,10551960996359283400718),(1367,1121529913046163637),(1368,1094490721619607699),(1369,1099011914909294775),(1370,916177787583101432530488442964),(1371,1121530463808585897),(1372,423370803921633306),(1373,8966176068551625236614),(1374,1117026313418997970),(1375,16442556510),(1376,1121523315976364201),(1377,133605092679827),(1378,1085496717980950733),(1379,25503375452),(1380,9187573055373639852232),(1381,1040445326933213319),(1383,66528171769948),(1384,8966104026352293486731),(1385,4464535452035131523097),(1386,14430126215),(1387,1058466873409495179),(1388,127008761258150),(1389,66528238829593),(1390,73450951463264434129682638),(1391,127008022642823),(1392,27649310768),(1393,8929215044004330766538),(1394,1121529913046376658),(1395,16175079625),(1396,175929981542441),(1397,7708107967586952862389626926022690),(1398,65894353330339971014951115),(1399,1711434385029013561),(1400,1121529913046393045),(1401,175929444204585),(1402,16174973135),(1403,133605092409491),(1405,120960977158219),(1406,2621625),(1408,121510733349021),(1409,136904768422005),(1410,136904767873081),(1411,262473513392650549699564290058),(1412,10551947485560669921311),(1413,127008022716551),(1414,118210788843655),(1415,8560329705972183711912),(1416,788223404419432497),(1417,136905573474455),(1418,29060178164),(1419,16710877276),(1420,127008023060630),(1421,1121529364297343187),(1422,208928686153820),(1425,133604757094517),(1426,14757656497436332810258),(1427,134156727894067),(1428,4464634540575601442904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10541df89fd05dd 0x28641a186d09433 0x1b464e487d3139e 0x28fa3e9c3270831) (w 0x1040aa86d10f62 0x1043d889288083 0xf541f484588083 0x1bac2e8415594da)) (q (w 0x1bae28384e88da3 0x22723d8c22f0561 0x28da44ec2a10852 0x26ca494c91705a2) (w 0x15f2027c04f00a2 0xdac29f40518976 0x25dc00f436b8a72 0x273e06584089393))) (q (q (w 0x1d8a503c347140d 0x28663fd8783020a 0x20243c881050ee1 0x28fe2a98538946f) (w 0x1fcc4b885590f21 0x2b344a28270959b 0x26542b149458fe6 0x294231ac2710c6a)) (q (w 0x18d43f4875d08da 0x6644a289170c6b 0xd440c1831309de 0x134c19784f1045a) (w 0xc18b88ec928b 0x41c3b84a5186ae 0x251431a884b0f22 0x245c19784f1045a)))) (q (q (q (w 0x60c18984ef0332 0xaf409e8a5106a2 0xf141f682cb0592 0x28841778af10f6a) (w 0xdac51f828f075a 0x81410185410a7e 0x1bd434281e10a72 0x170452285c504b6)) (q (w 0x18d62c58589014a 0x69c16582c91391 0x162405286850886 0x2a9c3e949458b16) (w 0xdac31a82eb128a 0x1bd434281e1147e 0x170452285c504b6 0x18d62c58589014a))) (q (q (w 0x188a4a2c9ed0bad 0x7660ec89c98bc6 0x113c4f6c3e907ad 0x1c0058648889f) (w 0x225c4fc4aa7801a 0x1b442dc489788da 0x15c41b7855a8da3 0x2b3626184ee8ab7)) (q (w 0xdda57cc4c309d1 0xf0c1774aff866a 0x2c862ca882e963f 0x1cba595c59510dd) (w 0x12ec3f74b2d8b2a 0x29062c98a40965f 0x2cc617482eb0925 0x392599c5430f1d))))) (q (q (q (q (w 0xbba59ac41515aa 0x2a9a1cdc39b0742 0x77c51f43a183fa 0xd4c0938458966f) (w 0x2cee166877a9673 0x192259ec2ed074d 0x139a034c06900da 0x141c2b8406d864a)) (q (w 0x2d0626f8410967f 0x16025a1c0490265 0x10445f4b458dbe 0x1b0c2954b478956) (w 0xcd42244b49951e 0xe8e1d182ee9697 0xc62202c40509ad 0x2d361eb89d3000a))) (q (q (w 0x14c431a8a830b15 0x130c5598634969f 0x2d4623287869567 0x68c12680090d1d) (w 0x2aec55381a5834a 0x130c2c485910b4a 0x2d560e48aa696a7 0x28e25abc4c30b4a)) (q (w 0x2a2c1a88b5986de 0xae4052864906a2 0xc4c2618b570b16 0x19241a28ab096af) (w 0x2d5c0fe81e31472 0x1922558c3090626 0xdac1a882ef0792 0xc4c2618ab10a7e)))) (q (q (q (w 0x143c2744ab18612 0x15545a98aa716af 0xbbc1b583451472 0x2ac42c485a30b4a) (w 0x155618483130986 0x1a7a558c34516b1 0xe4c3c484650846 0x245c32483511516)) (q (w 0xeb41e283c90f0e 0x694274469f8f0a 0x7f455d8aa70a16 0x130c51c853f1516) (w 0x80c09e8756834b 0x15042ae860b040a 0x169c1c081a48407 0xbbc3e0869f0b12))) (q (q (w 0xc242aa87951562 0xbc4261830f0626 0x1a7e20a83168aab 0x2a9c0f581a315b2) (w 0x2ac602585550986 0x77c58783270d3d 0x92404e8ab10322 0x130c00280a5048a)) (q (w 0x145c55e4ab18aaa 0x251228bc35705da 0x2ac43248315125a 0x12c0e985550efe) (w 0x290c1774ab1845a 0xc3428b84c3068e 0x130c55888f30582 0xf4a160c04b0aaa)))))) (q (q (q (q (q (w 0x192228bc317000a 0x145a479c315079e 0x1922558c2ef068e 0xba418681e907a2) (w 0x16443e088f31562 0x130c299804b0582 0xd4c32442c18aaa 0x2bb65768b5987a2)) (q (w 0xbac185830d157a 0x130c160836b0aaa 0x1404e869e96b7 0x64451f851c8d3f) (w 0x192418a895912ce 0xf142c485a70d3e 0x1f0429c855506a6 0xb041b58b5b05de))) (q (q (w 0x2afc2c4469f8986 0x128400183170782 0xbbc34f878706ae 0x14e41b5854116b6) (w 0x15543c184c30582 0x16242d381a48583 0x130c17687c10782 0x1a7e0f3877a834b)) (q (w 0x2afe26182c10a7e 0xc5447981a51579 0x2af20d2c2c10986 0x2a2a28bc4c30a2e) (w 0x145c1768a390ad6 0x130c55f81a512ce 0x256228bc2c10aaa 0xbb41e285890b4e)))) (q (q (q (w 0x7f42aa83170d3a 0x130c160853f1472 0x11c0d249598a2e 0x14fc28b89591402) (w 0x2af20d2c4c30582 0x10a43e2451787a2 0x6a4163868e92b3 0x1cd421487c50efa)) (q (w 0xeb4383809901fa 0x110c2c98abd0c52 0x24b455f86490a2e 0xc341948ad90f0a) (w 0xb040d282eb0616 0x2662aa84c30f2a 0x28e429f81fd16a9 0x130c174830d15da))) (q (q (w 0x2642d285a30aaa 0x28e428783a0834b 0xbbc558896706d6 0x155426188f3034a) (w 0x69604c85a50b46 0x143c274802916a5 0x130c51c81fd154e 0x92432442c18132)) (q (w 0xc362748b0f0052 0xbbc1b583670581 0x130c04c85a50b46 0x22dc2a08a9a8583) (w 0x64418681df0a72 0xc2c4968b550986 0x6942c882c10a1a 0x155426185930b4a))))) (q (q (q (q (w 0x90431a41a58132 0xc3626182c18b16 0x162c0528a830499 0x18d2194c4c30b12) (w 0x162c1868329048e 0x69604c84c3034a 0x78c29c8b4f0a7d 0xc362618099034a)) (q (w 0x143456c827b0b91 0xdac18685a305de 0x9045608aa703c6 0xc362618099034a) (w 0x1434194c2c90a31 0x93455d836b05de 0xc26185a30b4a 0xc3404c81a50012))) (q (q (w 0x264261830d0c6a 0xbbc1858aec8133 0xc2aa853f06d6 0x2643e08591034a) (w 0x2660d2869f0986 0x6962a8850905dd 0x69428e82e91515 0x162c3e085a5061b)) (q (w 0x28e44768aa70482 0xc02581e703c6 0x229426184ef0396 0x6ac32443a18132) (w 0x16242c581eb014a 0x7aa287c5a5155e 0x29412186490356 0xc3228bc5890b16)))) (q (q (q (w 0x2a9c28785170b4e 0x13bc0e581fd0a66 0xe8404c88a50986 0x6a416381ea861b) (w 0x119448287568a33 0x155622584450216 0x1a4444d82970b71 0x245c4ac87350aaa)) (q (w 0x2d641e787870f0a 0x1dec0d588e70c92 0x2af41d685190efa 0x145c3ca85930b4e) (w 0x130c27781950a1e 0xe8404c88a509e2 0x143e1868a39065e 0xf4c0028b3b11d9))) (q (q (w 0x143c55381df07d6 0x26427788a50396 0x191c32445178986 0x145a2aac0a50a33) (w 0x143417783471382 0x15542c587c10b5a 0x7841868a390742 0x13bc0e5850f154e)) (q (w 0xc3604c88a50986 0x1464002824911d9 0xc342c8451789de 0x2a9c0ef81e10a2e) (w 0x13bc0e583a10a1e 0x78604c88a50986 0x6540d482c90499 0x16b42c5877b061b))))))) (q (q (q (q (q (q (w 0x13bc0e5851d05d6 0x15740ca8099114a 0x130c0f0853906d6 0xbbc2d186348743) (w 0xdac04c88a50a1a 0x80a287c4c303c2 0x91c3bf85170092 0xfb449487870a1e)) (q (w 0x2bc42c4830d078a 0xbbc2d187b50f82 0x15740ca83a10a1a 0x14e404c84ef114a) (w 0x78429f832f06d6 0x30445d42038986 0x1e2439a84230532 0x94010839301fa))) (q (q (w 0x1df427788ed14a2 0x12409e40218f0a 0x840d58649007e 0x1e1c48b860b0eae) (w 0x16243bf83c1078a 0x90c12e825b04be 0x1ed43e085a70482 0x28fc0d28795154e)) (q (w 0x72c10185070a12 0xdac04c88a509de 0x14e42a0853f065e 0x1f02010c4c303c2) (w 0x28fc0d28aa7048a 0x26445284ef0396 0x8426181e10a72 0xbac2d186ec807f)))) (q (q (q (w 0x69628682ee827b 0x2942c4813d157a 0x7841b58099114a 0x8601f80210986) (w 0x1f04177850d0df5 0xdac01f80210b16 0x26445281e10a72 0xa2c20c40218986)) (q (w 0xb401588c6807f 0xb0c0ca82c48057 0x12ec4668a68805b 0x2034214873e8133) (w 0x786195851c827b 0x17ca101c9090ba1 0x2162120c411064e 0xcfa121c753084a))) (q (q (w 0xa1c27d4247896a 0xf0420a8589013a 0xc9c2e4425d8f82 0xfd4494425f8822) (w 0xb1610084c08587 0x1a2186c0a3089d 0x3437a406980de 0xcfe25389ce80df)) (q (w 0x532114c49f0451 0x12a431e414d8946 0xfb625088f88743 0x732227c4a311d5) (w 0x129c55641cd894e 0x130624e88b0893f 0x1b8a27dc17d13c9 0x5e40ec450f89a2))))) (q (q (q (q (w 0x145e267860c83b3 0x1aca27fc4cd09fd 0x12a41bf4519899e 0x155624d84b286ff) (w 0x1fe03f80030101 0x206073800501d1 0x1c22073c49b0961 0x87444b40e98942)) (q (w 0x177c2fa80648c17 0x1f042d6858a80cb 0xc00281328b5b 0x183622f84568beb) (w 0xfc645284c307e1 0xd92314c4bb09b1 0x138c551463d869a 0x7f40f744e38052))) (q (q (w 0x176a323c5330096 0x2b6428e46918096 0x29f4281469f89d2 0x1e403a86488d67) (w 0x14e41b5855c8dc7 0x2c00686cc8deb 0x8a441a4709800e 0x20fa3e2c8591086)) (q (w 0xcd429748978b2a 0x23362c9858e9177 0x392473c9bf06ed 0xecc2bd48eb8136) (w 0x2c006818491e7 0x340bf48f9800e 0x25662ca8872920b 0xcda4dfc5950fed)))) (q (q (q (w 0x13cc2dc49cf87de 0x294603c8aca93cb 0x4dc05480ab009d 0xf2c2c4404f8272) (w 0x4e61e58ad48153 0x40608181010bc9 0x1712081c35314d9 0xcac2e44a6d958e)) (q (w 0x2a0e4db857c94fb 0x174a306c3ad0c19 0x1a4c37c84471482 0x1e0a520c8b1116e) (w 0x843c74a9b85f6 0x8d41394aa38f26 0x8d4101857c954f 0x11c0258a008407))) (q (q (w 0x1bf610e86fc955b 0x102557c21d0ca9 0x271c15b4ab1896e 0x116422980ff075a) (w 0x340038180856f 0x4540828766938f 0x285650a8ad49577 0x1d1255fc235100d)) (q (w 0x1cfa560c0cb0176 0x1f5e02088010fae 0x2b2e08581150ead 0x2bb625084a30f05) (w 0x1f9a578c1070ebd 0x2cee560873d017a 0x21e25a7c32710f1 0xd3c1204b53864a)))))) (q (q (q (q (q (w 0x163426f809d0306 0xfbc3da813910f2 0x12445008b4f05de 0x2d3e1e58457141e) (w 0x10525aac0cb04e9 0xa5416b4b5984c6 0xacc01b81da96b7 0x9640c44b5d8562)) (q (w 0x6025afc4d10376 0x3925b0c0d101ae 0x2400182a9054a 0x2d8e11a8944854b) (w 0x265a5b2c0090499 0x11bc3354b67852e 0x245c0cf892c96d3 0x2db647286e496d7))) (q (q (w 0x11cc23782590a1d 0x150c4fc85d105ae 0x11cc237866296df 0x1be453b8b6e96e3) (w 0x150c45b864b0d9e 0x9645b685a096df 0x2dce1a9853e96db 0x2da25bac4310965)) (q (w 0x6ac5424b6988e6 0x2dde4a582d6950b 0x645ae81870341 0x24bc553823513ae) (w 0x640d04187918a 0x268e4d185d096f3 0x16f418f85190ac5 0x232c44d88d90b72)))) (q (q (q (w 0x86c5348927132a 0x1b1429545bd89e6 0x2df61a68a5c96f7 0x2dfe21584310a2d) (w 0x27ba5c0c1950b59 0xf741dd49ef91ae 0x2e1608885d89707 0x86c11982b50bc2)) (q (w 0x25244a285f1042e 0x1e9c41b88110bae 0x141c2e14b87893a 0x2e264a589468b87) (w 0x245c5c5c3c51255 0x120c22c4b8d925a 0x2e4624e8946971f 0x2e4414785c51295))) (q (q (w 0x9d400a814a9727 0x231415a87d9018e 0x192c5b88605125e 0x24cc16b89a50862) (w 0x20dc40888411296 0x2e5624e87e70f4e 0x130c0d1c1a316ad 0x119408a8a4096af)) (q (w 0x18c4d94b97893a 0xad40a581f70222 0x17c4119826b0ba2 0x25144a485ef0df2) (w 0x208426088b70bae 0x12743d388371022 0x2e1c41e4b998522 0x83c2ed8af50022))))) (q (q (q (q (w 0x2e5c4198b99069a 0x20ec0e98b910522 0x168c3d481b716ae 0x2e4c2c98b950b4a) (w 0x20ec0ef81d30fce 0x153e309854e970f 0x12745c38b63107d 0x1d925b1c1d30fce)) (q (w 0x4540828833171e 0x175c2f882b501fe 0x162c2c68535171a 0x2e1e41d81d30f0a) (w 0x1d1408281670ec9 0x192c2f88b5b056a 0x74c3f388b70bae 0x245c477892a971f))) (q (q (w 0x2e1c5c78b93925a 0x20ec3c28b63106a 0x2ddc15485c4970f 0x192c5228b76971f) (w 0x20fc11a82b1118a 0x2e3c3d44b978fce 0x192c5ad8745172e 0x20fc11a82b1118a)) (q (w 0x2e4c4a24b8f8fce 0x2e1c41f8235171e 0x1e143f38b63106a 0x2d8e41d81df03a6) (w 0x156a5c3c49d1711 0x25c42adcb3f03fa 0x2d225c4c4d3107a 0xae441e4b498a86)))) (q (q (q (w 0x74c24e8b871692 0xa3c2e1894a970f 0x2e345a48947107a 0x74c3c28b87106a) (w 0x163428f84c50972 0x170e3fe8b630b16 0x20f41498af51731 0x22dc3258b6f05ae)) (q (w 0x2e1e24e88111072 0x2e3e11182210f51 0x2e1c533883d1712 0x2e542d785a50b46) (w 0x147c0e987e7093a 0x2692533c5930ae6 0x11c1e9845908be 0x6540f780090096))) (q (q (w 0x2e4e3e085910b5a 0x150c29589a70ba1 0x251c4968393107a 0x74c4a58b930972) (w 0x299c41a85930a3e 0x1ff43c28b630b86 0x2e4e495892c934f 0x150c2e886f9116e)) (q (w 0x168c5caca2b107a 0x1e145338835134e 0x170c2c987fd16c6 0xeb449284528b87) (w 0x1044968917065e 0x12ec4a2852f0b02 0x190436f86430d8a 0x13a2320c1d30562)))))))) (q (q (q (q (q (q (q (w 0x20e44b88b890412 0x59c02381328413 0x245c197845914ba 0x2514296845f0082) (w 0x190c362854313f2 0x74c15888c50df2 0x190410444e98ffa 0x1d145bb84e90a3e)) (q (w 0xac4462864b16b6 0x170c41f84c9046a 0x1f9c0e98b630a3e 0x24b44a342098ffa) (w 0x2e4441a839309d3 0x2e0437a45c38f0a 0x16f62de89968c83 0x15043688b8d1645))) (q (q (w 0x24b448b834d0a7a 0x13cc5c888350b7a 0x190425c84c31072 0x21044a585c3107a) (w 0x16f63c287a71022 0x20d42c68b8d128d 0x28aa2e1c7851722 0x2e4441a85c30b46)) (q (w 0xd9c29e46418f0a 0x14443d482ef0aa6 0x17242d285a30a26 0x1906320828f0b8a) (w 0x170c2d1892b09d1 0x13a63c28b91106a 0x12fc2e1c31f09ad 0x23943568b711152)))) (q (q (q (w 0x1be446589490ba6 0x20d445b8a690d36 0x1e9c41b88110082 0x13641348b5c8c87) (w 0x14e430984b90c42 0x232c2e885410a9a 0x175c53486f90be2 0x2e4c1488293116e)) (q (w 0x164c2d184f10c86 0xa3c14885c50b92 0x20e4320883d09d2 0x20ec3c287a7106e) (w 0x24b445b44e98ae6 0xbbc2e881c70df2 0x18d41b587c10b26 0x13a44b484c30a82))) (q (q (w 0x13a641d87e70b7a 0x61a2dec63913ad 0xdc2f1861d0c46 0xac415980190186) (w 0x24bc4628271154e 0x1e9c40889af046a 0x15441a3853c8033 0x13542de8700830f)) (q (w 0x225c36885d10406 0x1f9c41f88411296 0x2a9c0a182b28407 0x24bc46288b70287) (w 0x16f64d7883f046a 0x1906496834d122d 0x164c2e886f9116e 0x80c2de828f0b8a))))) (q (q (q (q (w 0x131c29c853f0a82 0x80e3c287e71072 0x1f9c41f80190f09 0x184c3108b5c8033) (w 0x25142f8894903e6 0x1e9c41b80410bae 0x15f425c8b6a8c87 0x2d72368c8d7116e)) (q (w 0x12e4310857d1342 0x15042a685390c26 0x164c36886f90ba2 0x17242e2850712e2) (w 0xa3c4a582930522 0x20dc10184d30032 0x20fc11a883b0f4e 0x24aa00cc4e90fce))) (q (q (w 0x147c262892d0f82 0x1e145c88835128e 0x13c42e188c08407 0x148c41e8b710ae2) (w 0x84c5b785e70a82 0x25240ea85d10ba6 0x29a45c386f91196 0x20440208835116e)) (q (w 0x13a641c87a7106e 0x13a2291ca2b1079 0x162c3e08593172a 0x80c14b82930522) (w 0x15cc28f87e7098a 0x2e3c59f42038f0a 0x164c2d285d10a82 0x13c44e844e98572)))) (q (q (q (w 0x20f42a186e70ba2 0x2e4441a44e989d2 0x184e2c989a28b87 0x150c3098b8b0b19) (w 0x24b448b8393107a 0x22343904613928e 0x184c2e14621872a 0x1be427445c38f0a)) (q (w 0x13a602088b70d9e 0x159410e816b0e41 0x15962e489710a86 0x252c14a874509d2) (w 0x80c26985c3051e 0xee2101c0190fce 0x160430a85990cfe 0x75408681150afa))) (q (q (w 0x2a3c4a2863f136e 0xe4c310883c89d3 0xa442748041125a 0x20e425d85bd0526) (w 0x8d43c287a7106e 0x50a2dec7e7107e 0x26bc11a892f118a 0x1f9c41f8785128e)) (q (w 0x9dc00a88b48287 0x75408684fb018e 0x18fc274863903ae 0x20dc02085d7128a) (w 0x1594274c2350f4e 0xa4c14882950e8a 0x134c0a1828f1296 0x64101883f0b7a)))))) (q (q (q (q (q (w 0x1e143fe87e70412 0x80e10e85688033 0x8262c887c107a5 0x10200cc2d10031) (w 0x1494224456582c2 0x11dc25844498baa 0x16f65b481888a4b 0x1f9c3a28b3b01ed)) (q (w 0xa4410a89b28b87 0xb5c16c80c30526 0x1642f7864b028e 0x293432288c500ba) (w 0x31c2ec46138566 0x31c02e88b48c43 0x85414885e10bb2 0x4444a48b910432))) (q (q (w 0x20d43908613021a 0x20440b381650082 0x8b43f387a7106e 0x842309c7fd0032) (w 0x127429246d183a6 0x8742d185228a4b 0x20d40b587210b8a 0xb64147894b0a4a)) (q (w 0x2314485864b05ae 0x1d9408282b30c8a 0x6411685c30c26 0x190a291c7fd0f0a) (w 0x5ac01744e989d2 0x13a407e85cb065a 0x27404b819304c2 0x252c1498291000a)))) (q (q (q (w 0x94412785c3051e 0x1e14291883f0286 0x1ff400c822d0fce 0x276c322401985a2) (w 0x127408284770566 0x4542328632805f 0xaac55b4097893a 0x50e2c9890281fb)) (q (w 0x279a128c2350c7d 0x2752155c64b118a 0xc84282432d9106 0x1f3a274c4d909ba) (w 0x4345c240198032 0x1882291c5e10a0b 0x12fc26c40c38186 0x12b621884ac8a4b))) (q (q (w 0x62425e85970af9 0x2cec3c245978d56 0x10c02383648b87 0x1a2c21c40438a7e) (w 0x80429e45cb8c2e 0xe741d141fb83f6 0x6416687ce8403 0xe8e25d8580873b)) (q (w 0x12ec54786c30a5d 0x188635f84e88c27 0x190e26b831f0b6d 0x24b22e6c2490b99) (w 0x16543b946bf859e 0x1e1614b875c8e03 0x213a11fc7b9047d 0x17f408e47a788ca))))) (q (q (q (q (w 0xb84206411d8bbe 0x24411f45df85ba 0x86416d423f82f6 0x2a042ac45fd8526) (w 0xa442f047a98196 0x184031811c8f73 0x16142c38634906b 0xbcc21084988b0f)) (q (w 0x252e1d9814c9207 0x1c9221dc9370875 0x1d6c39e493782ca 0x30439a475b937a) (w 0x271a4b8c3f51676 0xfec22349978016 0x22fc4588a7f0d26 0x107423a88c687f7))) (q (q (w 0xa5c38d49a18842 0xa5c4a349a78e62 0x271e2328722935f 0x27463b881071095) (w 0x11c623a84710cc5 0xb8440980e91031 0x1df44d7879488eb 0xfee08a83fa93ab)) (q (w 0x18fa4edc63b0545 0x141c2e44a67845a 0x20cc06587e89503 0x2c8e0878658956f) (w 0x1ba5aec46312bd 0x4543f04b6384c2 0x3362fc80cc96d7 0x17e615485a50b89)))) (q (q (q (w 0x178a5b7c2fb09b9 0x150c4164b778066 0x1e143ba4b819056 0x1f9414b88308f0b) (w 0x261414b8708970b 0x217c40d88c68e13 0x119442448c78f76 0x162c0528684930b)) (q (w 0x4642f146858b12 0xeb422d4b87822e 0x44c19d844a88b7 0x1bc00682088677) (w 0x1be03782089713 0x2e3638e81050e25 0x1be00688f900dd 0x3400580070f59))) (q (q (w 0x1cfc21a880c801b 0x2f605e8a70971f 0x1a3a5c9cb810ba9 0xdb42464b95869a) (w 0x189e1a88626972f 0x274a5ccc1e10609 0x2e6e187879907d6 0x1e00580071209)) (q (w 0x2a52482c5431655 0x60429f4a958a86 0xd1c5438ae29657 0x109441e4ae385da) (w 0x27e442544258ea2 0x1f5e3eb880c973b 0x2d7a03dc07b0dc5 0x99c4b846e382ee))))))) (q (q (q (q (q (q (w 0x2bfe2508afe92e3 0xcea5afc49d14e1 0x126c5ba433b8946 0x125e24b889896eb) (w 0xa32359c4cd0d65 0x133c365428d82f2 0x153e267854e8d97 0x26c224ec49d0c65)) (q (w 0x126c256463382f6 0x12b62508b4a8937 0x2cf244ccac515c5 0x7f44cb49b185d6) (w 0x2b8e2a1885483fb 0x1d7a54dca9b0f19 0x204259ec7ff08da 0x108c4004b4b8bbe))) (q (q (w 0x45924b9f8ffa 0x1e4405e8770964b 0x2f641e88090ea2 0x270a54bc2f1152d) (w 0x145c2e84b3d967a 0x25740e58b989743 0x108c42b4305860a 0x20325ccc875107a)) (q (w 0x2aec3c34b9f973e 0x60437a4ba39596 0x2e9e06e8962974b 0x2ea61a7812d08b1) (w 0x1632318c6310ea1 0xb3400f4bab87de 0x2ebe3ed88e4975b 0x2ec63db88190a2d)))) (q (q (q (w 0x2dda5b9c1e716e5 0x2bfa5bbc1890026 0x5f42c046f78dee 0x5943a94bb382f6) (w 0xe8e1d983a2976b 0x16b25dbc32f14a5 0x60e0c2818f0306 0x7a11ec1f30479)) (q (w 0x28c2c84bb985a2 0x1ed424640a18142 0xb3416789748147 0x10451583369777) (w 0x1e3c253883a977b 0x2f061668974977f 0x2bb43c384a91045 0x13b4278865495db))) (q (q (w 0xfdc1fe84049787 0xe1c00d804087ef 0x2eec071804113fa 0x12a4414401b859a) (w 0xb344bb43fd8f1a 0x20b200dc01b080b 0x6a5e2c7910952 0x12a43a1401b859e)) (q (w 0x128c3c64bc78e6a 0xa1c2c84bc9908e 0x2f2e1e584150796 0x1e9632484a90f49) (w 0x14f42c6825f0df5 0x11fc17782870502 0x6141a98aad08a6 0x13143078ac3082a))))) (q (q (q (q (w 0x1045dd83cb1796 0x128c3d6425f8036 0x128c3c842818c92 0x128c3bd46fb9096) (w 0x128c39a477b8fa2 0xa8433b4ac38e8e 0xb343bd4bbb89e6 0x105212fc25f1797)) (q (w 0x2f3e4958bcd8782 0x2f4612483cf0b21 0x192212fc2cf04bd 0x1e32483c907094e) (w 0x1e425e9c839094e 0x26ea5eac83d094e 0x230c374840311ae 0x26344da83f71156))) (q (q (w 0x260c25384f30f26 0x24098815487ef 0xfde1fb8bbe82ab 0x100e4fe8b1f0829) (w 0x235c46c89151375 0x22ae25d86f9110e 0x1aa42a185950ba2 0x114a461c01b001e)) (q (w 0x24ac1df89159436 0xe3419b49fd8082 0x230c36689fd08fe 0x10434c866f0f4a) (w 0x2e9c5e0825f0036 0x128c3c748c39782 0x230c5e54a1b9092 0x1e941a68b2a9187)))) (q (q (q (w 0x97c263801b174e 0x1a3a58fc8c31782 0x100c1a282c7059a 0x2c7c576828101ba) (w 0x97c263801b1186 0x24ac02043459782 0x2f044bc83bf0807 0x22ac33248c3868a)) (q (w 0x230c23f84029157 0xd2422944038082 0x2c7e254882e9187 0x267c532898d0976) (w 0x267e2a185630d9e 0x2f5e3c784a91055 0x26ea58fcb1f0f25 0x1b3c22988d7075a))) (q (q (w 0x16544cf8563065e 0x2c7c5eb854309e6 0x2f661df85f2933f 0x267c4c082ff066e) (w 0x97c5e08bc507fa 0x1654455499f8806 0x173c48489ba9157 0x14c0ee804c8b9f)) (q (w 0x5b415280670016 0x25dc2e785930b8a 0xeb4186844d01b2 0x283412087d30a2a) (w 0x120417784830a86 0x2604020847f068a 0x2c7c4cf845f1156 0xff45e28bd704be)))))) (q (q (q (q (q (w 0x1162029c4031782 0x97c1a984c71396 0xd4c543834500a6 0xd1412f84c700a6) (w 0x87459640539796 0x13cc1508bbb0b72 0x2134251879280cf 0x14a4360856283bb)) (q (w 0x150c4d489ba84bf 0xc3644e8742854b 0x21041a2c4a51061 0x20a4186883087fb) (w 0xbfc1d4430d894a 0x14e16780528807 0x120602983930081 0x20c43a1859515b5))) (q (q (w 0x5841ce84a5105e 0xd1228ac92d0082 0xd1628a839d0852 0x28aa28ac4810d7d) (w 0x120457685cf97b2 0x104029839f0a2a 0x1afc07084188d7f 0x120428a839f0632)) (q (w 0x14e00d804100a6 0x4a44e0818512b9 0x12a43bf40e1861e 0x230c1ac43198ff6) (w 0x1f3425087d08903 0x1c7c25487148943 0xd641a984528a2b 0xefc5d387a50d7f)))) (q (q (q (w 0x24b457682ef08fe 0x1041c9839f0732 0xefc49546c18036 0x1ff4253877e8e3f) (w 0x24ac1df87988f9b 0x2f0a3e9c0530082 0x1064166828b10f6 0x1b0418787d30df6)) (q (w 0x104202839500a6 0x6142a086d48517 0x69c2b38a5d08b2 0x19445df89950c82) (w 0x129c38a82d9111a 0xb34163887b073a 0x6c145891717aa 0x10141c383950d82))) (q (q (w 0x24944f646d58082 0x10402981290f32 0x1f4c49289168fa7 0x1b5636a84050082) (w 0x1f4e49583c10f31 0x97c278897b12e9 0xe042a185cd0972 0x114c5df8907065e)) (q (w 0x24941e286a512f2 0xa2c48b8bd51256 0x10436084050daa 0x6e16780530036) (w 0x6c3be84a90fc9 0xc64164897680a7 0x10163de83588517 0x28ac5e2888d17ad))))) (q (q (q (q (w 0x10141df839b0a2a 0x13ba254c041125a 0x173656f8315004a 0x115c35f809b0f49) (w 0xefc56a84150d83 0x24b402083991456 0x105430786c08dab 0x183e496804115aa)) (q (w 0xdbc15b81d30a79 0xa5c02942b786ce 0x1b8432b88f48d83 0x8d415b86dd05de) (w 0x1b0414582b78b2a 0xeb40298b1f1302 0x24b4254860f077e 0x2f1c10e81d08517))) (q (q (w 0xc640b380b3046a 0x60415f813315be 0x281c19b853d008e 0x100c17f836706de) (w 0xefc1cd85150516 0x1b545e2860f079a 0x14c58f892d0082 0xa5c02240538952)) (q (w 0x11600d84a70efa 0x6c3be84a70fcd 0xafe25387928517 0x1f3425380450f25) (w 0x97a022c01b0032 0x14a12fc5430976 0x14c020871f122a 0x225c2ca82be8633)))) (q (q (q (w 0x114c1c088d2857f 0x1041c984c9071a 0x554483440380a6 0x234c0aac3130702) (w 0x24ac1c68403078e 0xc6402083930992 0x424152440380a6 0xfdc279883f04be)) (q (w 0x14c020839317aa 0xc645df8983057e 0x2f4c20180448213 0x42618c89830212) (w 0x6144e6807912e9 0x29740228ad702aa 0x131c02983190c82 0xe4c4c18109033e))) (q (q (w 0x11618c80530082 0x64253888d0e29 0xb244ba41098036 0xe4c5ea83950212) (w 0x129c38a41558082 0x87433b419f8e42 0x170414784f104bf 0x5545df42a58b8a)) (q (w 0xa920aac0530632 0x2f54022815511de 0xc640cf892b0726 0x1160298041072a) (w 0x6c3be84a30fd1 0x13644f8805080a7 0x1b4c44388d71136 0x13cc25d85630d9e))))))))) (q (q (q (q (q (q (q (q (w 0x1bec18285431792 0x10450d84c90726 0x16540298aed122e 0x55602281dd12fa) (w 0x1dfa152c8a10e39 0xffa15fc7ff0946 0x8c070807510f6 0x2bb4187841900a6)) (q (w 0x13c453c4319922e 0x270447484ed1586 0x4a418780530502 0x2812140c91715da) (w 0x1ba414083510632 0x15ec37088d7112a 0xc143cc84b9075a 0x2bb44be81dd122e))) (q (q (w 0x14a140c0450df6 0x2a9c1524319852e 0x14e40f289ff0166 0x158c2a0877b0a6e) (w 0x1bc444a8639132a 0x245c18c85b90de6 0x2f2427984c700a6 0x16540aa83950502)) (q (w 0xe4c37d897d03ba 0x5560228aed0082 0x79639184a30e29 0x171401280f901c9) (w 0x2e6c094895d0832 0x245c576801b061e 0x1dec16482be8503 0x172414789b9046a)))) (q (q (q (w 0x2cc17886af09e2 0x164c1f584150822 0xa045e48a210976 0x77450d84c90a86) (w 0x24ac37d82ff00a6 0x14e5768041122e 0x14d433b8b1113ed 0x13840728023140a)) (q (w 0x170414780f909e2 0x4a414084190b8a 0x245c00d830f1736 0x289a094caed0df6) (w 0x28841f584110702 0x24ac0298129098e 0x55417f8393072a 0x11457689170082))) (q (q (w 0xf2c48a8404808b 0xa2a094c04500a7 0x22544504155852e 0x67c5ea86c703bb) (w 0x42415e87c0833f 0x2f540cf8a650972 0xf1422b8453065e 0x1141ca892b02aa)) (q (w 0x10449683931306 0x1b62084c129177e 0x4a610e89fb03ba 0xab20aac9710b85) (w 0xfcc2c6825b01f6 0xf142d185c5148a 0x424029892d1256 0x3ee022801b0082))))) (q (q (q (q (w 0x1141e588d10c1d 0x2e2c468410981f6 0x10407d8109125a 0x8b446640fb808a) (w 0x25f2084c2730b72 0xf043cc8ac90632 0xe4c1c689171256 0x3ec020804515da)) (q (w 0x1041ca81e4833f 0x67c12f80fb15da 0x2f24564897d09e6 0x24ac37d83c10f32) (w 0x245c5768393071a 0x2ac4020804501f6 0x3ee4e78a20808b 0x11640a8c1510089))) (q (q (w 0x7764ac8932833f 0x1cf40f2c21d1775 0x1fcc3fb87ef0e36 0x10402281630036) (w 0xa2e16884a08503 0x25aa152c5431761 0xb5c5968651043a 0x24cc48282bf9266)) (q (w 0xc66020804502c6 0x2ad443741dd83ba 0x186433e8543097a 0x16c4279895b1346) (w 0x24142b143f3899a 0x20641f943f78b72 0x1c4c094876e87e7 0x80c59643ff8ee2)))) (q (q (q (w 0x58c15f89a30b62 0x1052101c041008a 0x2c9a0abc04502ae 0xf141ac42bf8986) (w 0x164c15f440385da 0x87449980f7061a 0x1d0c51780c10852 0x114020816102c6)) (q (w 0xb5a15fc297094a 0x1040b0830d8eb6 0x112250c0450036 0x182c42644a385a2) (w 0x1654596895910de 0x2bda253c9a50e02 0x129a254c04501b6 0x14563b8884b08da))) (q (q (w 0x112254c4a90305 0x2cb44d2457b93be 0x170e0c68ba48b63 0x2322307c15108ad) (w 0x112320c0450616 0x25642e9428b8516 0x16c62d887308caf 0x1d8a2e1c1850b85)) (q (w 0x20ba33bc765094a 0x742357c83f094a 0x262443c41d18182 0x3cc055802a8d83) (w 0x12943f2402b81e2 0x1d12055c01b0fce 0x112078c743094a 0xc4458640f38596)))))) (q (q (q (q (q (w 0x24d43fd46c7808a 0x6c00c84a50182 0x27e440446d38156 0x2c2c02246d5900e) (w 0x15962b280448db3 0x19e4370c3c10be5 0x16a415685c88de3 0x1bce15c81c90a0e)) (q (w 0x21d20f2c1e510c9 0xa2c1ca83930a2a 0x129c43845158082 0x1d6c28a85b10252) (w 0xa2c1ca83930036 0x102253c0ed0082 0x180c02745b18fa6 0x42c326819d0336))) (q (q (w 0x202425088cf08da 0x1dc4396884b10ce 0x1fcc3dd881b10be 0x1140ae80ed0036) (w 0x794438404f8082 0x6c076875b0252 0x1ca427981088337 0x226c0cd871b0e62)) (q (w 0xb5c325864f125e 0xe541c980f3009e 0x1d6c26280410516 0xf04059801b01da) (w 0x16c4020892b179e 0x13cc12f404f8516 0x1d3438887510eb6 0x6c5e780d30eaa)))) (q (q (q (w 0x1041ca8393008a 0x13e145804f0b62 0x66c391846d0e25 0x1140ae8515094e) (w 0x1d6c020828b072a 0x1324182801b01da 0x1041458393009e 0x1d444de860a809f)) (q (w 0x1d1c3a7873d0e22 0x6c0ae81610e66 0xa2c1ca8393008a 0x13e494804f0082) (w 0x16c426482d11321 0xa2c36380450036 0x28841f5857a8213 0x24ac1c9838d0212))) (q (q (w 0x13e145804f0082 0x426020815d0089 0x20ca0cdc35b0709 0xe4c51e883b0dfa) (w 0x1d9402083950e42 0x13c161828b0212 0x28ac1df8404809f 0x10402784b703cb)) (q (w 0xf2c24084a884bf 0x129e0278041096e 0x21405b80bf00b5 0x6f410c81c5119e) (w 0x19ac33186bd0a02 0x10dc21785b908f6 0x17dc0ee89590cae 0x193c32889531136))))) (q (q (q (q (w 0x1dc43a884a10c9a 0x21d43dd881b10be 0x57412f882d0fe6 0x6c02281610eb6) (w 0x10436c84a709a6 0x16c0f2872c80b7 0x11402784b702c6 0x4e4253405b8082)) (q (w 0xe7c2e74085809e 0x11ec4f740b78082 0x10dc21789a50c96 0x7744ac84a10976) (w 0x1dc43a8887310ce 0x2dc43a881b10be 0xfd4027843d00b6 0x1140b0875b02ba))) (q (q (w 0x16e042801b0082 0x12dc02d81e510d9 0x101202dc041009e 0x1045a983cb1412) (w 0xc942084085809e 0x1cbc446886e816f 0x150c23c83f2817f 0x80c4e184fd0a96)) (q (w 0x13c21e83f70632 0x1140b1815d07fe 0x1cc20e2c55f0082 0x2fc0e28871111a) (w 0x19344a9864b11ae 0x19444ca864f1136 0x58400d875b0942 0xfd4020804502c6)))) (q (q (q (w 0x87438e405b80b6 0x16e042805a838b 0x2164fe89250081 0xbfa02dc05b009e) (w 0x7760208a0916a6 0xd9c1d486f305dd 0x17cc20a814f08aa 0x58c2b280850036)) (q (w 0x216020804503ba 0x53e38889350e39 0xefc1778367033d 0x14c26482ff010a) (w 0x14e02d804f03ba 0x1c4202dc2d113ed 0x30449a4085911a 0x1fcc3a8880910e6))) (q (q (w 0x2143a7419f8036 0x223455f81d083bb 0x774060814f043a 0x53e00d80530032) (w 0x7463f8888d0e35 0x67c00d80bf029e 0x2fe00d80530032 0x28ac0a7ca090805)) (q (w 0x67e0278041073e 0x28bc1cd847f0805 0x1040cf8a330252 0x2ac14a8a2d009e) (w 0x9fc357412980a6 0x1fec06082950252 0x6425280ab01e2 0x183a029c01b00a6))))))) (q (q (q (q (q (q (w 0x13c25b892b078a 0xe4c05f404f8082 0x14c0278041072a 0x1040b080450596) (w 0x1b4c357404f808a 0xd4c09c84a880a7 0x28ca05fc04f11aa 0x24e415f83c51456)) (q (w 0xff4055804f0082 0x2b6c3258593118a 0x10a4055829905ae 0x6425287fb07fa) (w 0x6c558828b017e 0xa2c55880bf01e2 0x1fcc15b8872817f 0x13c0208a2b0036))) (q (q (w 0x54450382ee8253 0xefc02780410c82 0x19c15b886882a3 0x226c02281630252) (w 0xefc1d682d70c9e 0x13c020815702a2 0x275c26a85808253 0x21dc43a8aaf046a)) (q (w 0xa04094886b0e62 0xeb41df8a2b02a2 0xd14558828b02ae 0x1040228163017e) (w 0xb5c32588d7125e 0x21a094c01b0eb6 0x9d410a81f901de 0x12f403384d50d96)))) (q (q (q (w 0x16e430c867d156a 0x226c2fb836312b6 0x10bc21b892f11ae 0x193c32889a51346) (w 0xb5c2ca84130c96 0x200c3fc871d1016 0x147c094880d0fc2 0xfd4145843d009e)) (q (w 0x6c3ad80bf068a 0x19e020804502c6 0x235c07f86750db9 0x1d6c16b864b12aa) (w 0x6c39e82350eaa 0x2fc033873f0ea6 0x55a033cab10516 0xc8c01540878796))) (q (q (w 0x29ec2f384790cc6 0x1f5427881bd0a9a 0x17ec10e8aaf0ace 0xb5c32889950c9e) (w 0x28ac1e281968057 0x58c517802b1466 0xa5408486770082 0x8bc02280870156)) (q (w 0x2ac06080f70d62 0x12943d1880f104e 0x12943fd80f1010e 0x2ac400d80870032) (w 0x2ef2015c0670516 0xbfc0ab8151077e 0x21c0788053010f 0x2ac414580670056))))) (q (q (q (q (w 0x2f3a015c0450596 0xac022804102a6 0x24ac1e286a480a7 0x6c02980190586) (w 0x14e020802b009e 0x14fc29b81e31335 0xc3c1c084c70d1e 0x11425181530832)) (q (w 0xac0208393009e 0x6c161801900a6 0x19e32a87f28037 0x170c03b83131399) (w 0x131c5048ba914ba 0x14c00d834d034e 0xe4c1c3804f008a 0x3cc020802b071a))) (q (q (w 0x6e022804102c2 0x12b2015c36f0a6d 0x1ffc3fd88070dee 0x1161b483548083) (w 0x2752027cb9d1091 0x41c02040538036 0x1063bf87ff0ebe 0x87405d82950c3d)) (q (w 0x59c0b4873f0e3a 0x122451540778036 0x2ae4d88b96810f 0x28a205fc01b1161) (w 0x56c0e240ef8036 0x1b5409283ec81e3 0x2902079c8070ebe 0x124a07bc01b14ce)))) (q (q (q (w 0x2b7426183710f6a 0x49608580f68213 0x2ee2094c9af0fd1 0x2b2c07b41518036) (w 0x213a0abc15108be 0x28aa094c01b0252 0x7c16681290de2 0x55e00d8b3102ae)) (q (w 0x6c5ad80bb1115 0x67e08a80f6832f 0x25220abc08702ad 0xbac24641bd8036) (w 0x56c05541c585d2 0x2bba055c157091e 0x2a3c45f8b9112a6 0xdc4051415b8036))) (q (q (w 0x257a051cadd0986 0x117c3c481dd8036 0x55c055845f033e 0x254c1478a6c83c7) (w 0x213c00d8a8f1722 0x78c421878702b6 0x2ae0ab80ab08be 0x25220abc679172d)) (q (w 0x2ac0b1801b00b6 0x1e44077878e80b7 0x67c055845f00b6 0xc74575405b88be) (w 0x2a4c027419f8916 0x2ac22f805b009f 0x126c575405b8036 0x21543db886d10e2)))))) (q (q (q (q (q (w 0x18c20f1c5d5099e 0xeb43c888750e16 0x17540f180e90a86 0x242c08a8b9308ea) (w 0x22c407b889512a6 0x117c00d85d7151e 0x2ac22f805b009e 0x67c3b1404f8036)) (q (w 0x2a3c092889512a6 0x203c413845f0bae 0x20b4418801b0f46 0x1b2c1b088e680b7) (w 0x1fcc14b82d503ee 0x4542ce8791059e 0x3dc2ea85d3063a 0x147c40d87710916))) (q (q (w 0x117c092804f00b6 0x254c4b785d7112a 0x2ac4588911151e 0x67427d419f8036) (w 0xb3c26b84db0eba 0x2b2c2a6859f05ea 0x2bac2798119022e 0x1db407b85d50ba6)) (q (w 0x1dac3ac876115d2 0x494027805b0212 0x254c2eb889508be 0x2ac4938a03151e) (w 0x145a08bc01b033e 0x205c3d9848b063a 0x1ab425f88d883c7 0x21fc57585e705ea)))) (q (q (q (w 0x2ba40f184f31102 0x78e2a684cf08be 0x78a0f2c15d022d 0x4542cf859d0042) (w 0x117c07b85d50ba6 0x175c44a851f0ae6 0x249c5018a8f12a6 0x67c08b81e50036)) (q (w 0x86055804f00b6 0x3dc08a815d0f29 0x117c09280210eea 0x1e440ac86308043) (w 0x45e3d1824680b7 0x1ecc0cfc49b0a31 0x6744bf41e390a6 0x126c17a8b870fd6))) (q (q (w 0x13cc44085190312 0x111416f811703c6 0x46416785f3075a 0x152c2a6859f099e) (w 0x1ddc0cf41178036 0x45c3c187890f02 0x45402d8ae9022a 0x225407b85d50ba6)) (q (w 0x2a3c4a9896f0bae 0x249c50188b11216 0x1a8442d405b8036 0x123c0e280a300b6) (w 0x147c055845f0042 0xbd41a04021809e 0x2b740c488470cbe 0xb942a0854d0b3e))))) (q (q (q (q (w 0x2ba457585d50ba6 0x22c444a89531222 0x147c22f85d7151e 0x208c3d588451026) (w 0x13c427884b0036 0x2c5a010c0210156 0x86010845f0036 0x1622027c09d04f9)) (q (w 0x1e4202dc5c109be 0x6c34640ab9666 0x45e571885681ef 0x22da08cc26909b9) (w 0x2742c8419f8036 0x51a0f1c4150b7e 0x17820f2c01b1276 0x2b2c15941f9853a))) (q (q (w 0x8be00d84ae8407 0x124a123c2130379 0x7fc2b8425f86da 0x1fc0268055040a) (w 0x10416482bd0576 0xa1c1d289610e16 0x98c04e82f109be 0x163420a84110be6)) (q (w 0xfa41f787b5142a 0x8422f825f05da 0x10624780451662 0x251a022c01b128d) (w 0x3d2026c01b0eb6 0x164c4a140558592 0x2a3c54a80e90d86 0xfa42f9407f866a)))) (q (q (q (w 0x1fe00d807e83ff 0xb443fd80f30efd 0x8422f80f50592 0x10624780411662) (w 0x8402080550ffd 0x2a3a020c48f1662 0x3ce4b780558036 0x10408481ff04bd)) (q (w 0x6c2c140419662 0x42600d801e81eb 0x1c74400833511ed 0xb243fd88070efe) (w 0x1f5a102c01b08be 0x117c10281650592 0x5440208021010e 0x97e16487fe840b))) (q (q (w 0x21c0ab8021040a 0xfa45d541578082 0x6c0ab801e840b 0x9f61d6841682af) (w 0x1ed40208087172d 0x422043c157098a 0xb2400f41578592 0xc540d584ee8503)) (q (w 0x201c22f807e850f 0x8414088090ff6 0x97c03fc01b010e 0x1fe03f87d10042) (w 0x21e1b8836912c9 0x1dfc57380771011 0x1f843fd801f05a2 0x10424580210036)))))))) (q (q (q (q (q (q (q (w 0x6c5d6801b0502 0x1fec22f80e6803f 0x8445b869b1002 0x422010c01b003e) (w 0x7fc2468021010e 0x1fc00f81c50146 0x8600d8bac803f 0x1c6a020c01b124d)) (q (w 0x6c5b3407782c6 0x21e16487c680ff 0x2d32051c01b0d45 0x71600f85f303fe) (w 0x84212fcb211061 0x9d410980570332 0x238c31c82db0296 0x51a13ac01b112a))) (q (q (w 0x6c0a541478036 0xa0600d84068297 0x522145c01b0965 0x6c0a241498036) (w 0xa6600d8446828b 0x12c215bc01b0889 0x6c20542bf8036 0xb2e00d840c8587)) (q (w 0x112a16dc01b0811 0x6c47842f58036 0xc5600d837a8627 0xde218cc01b06f9) (w 0x6c1bb43458036 0xd8600d890086ab 0x298a1b4c01b1169 0x6c52643718036)))) (q (q (q (w 0xde600d8a7086ef 0x2a721bdc01b15a5 0x6c2eb437d8036 0xfce00d8a688753) (w 0x29aa1a0c01b0681 0x6c55c43f78036 0xffe00d8a7e87fb 0x1c32201c01b148d)) (q (w 0x6c33444058036 0x102600d88c0880f 0x9ba205c01b1289 0x6c04c426f8036) (w 0x103600d84f68133 0x22e220bc01b1651 0x6c56744298036 0x10de00d863e885f))) (q (q (w 0x1122222c01b1691 0x6c30944478036 0xfee00d83fa8893 0x2a7a225c01b16b9) (w 0x6c2ef44558036 0x11e600d852088eb 0x2f2128c01b04a1 0x6c5a540bd8036)) (q (w 0x122600d88da88ff 0x2a32245c01b1281 0x28240e2401b8036 0x123624f8792838b) (w 0x1df2247c6870585 0x2e220aacb3b02aa 0xb2a221c4430b4a 0x15ac0f44493927e))))) (q (q (q (q (w 0x1c0c578449b8732 0x17c0a544a1828e 0x13244e0895c8947 0xc3e1a7830f069a) (w 0xafa252ca970631 0xebc17a44a7915e 0x10b421986628953 0x10ce13282ac885b)) (q (w 0x10b2257c2f10631 0x222416b44b18fb2 0x52225bc44f0967 0x135608282d91112) (w 0x1c3a26ec34f0d31 0x13de2e485c50a22 0x52227dc463057d 0x24c32c4515820a))) (q (q (w 0xf3420d451787be 0x14664b682be8837 0x1aca290c553167d 0x17bc0a345538386) (w 0x15ae47183a88acb 0xea22bdc95300a9 0x1a5c23e4583912a 0x1676550838488fb)) (q (w 0xbd22cfc1a909dd 0x292c17a45b18766 0x19ec47181488b9f 0xc03a86908baf) (w 0x1d420f6c1ed03de 0x8d440441ef82c2 0x17de0fa82b48bbf 0x1fca2fdc2cd0fe5)))) (q (q (q (w 0x8d413b4603859e 0x183e12085c08c17 0x175c18a46138572 0x186628389668baf) (w 0xa6230fc19f15c1 0xecc16546318766 0x66e001819a8c7f 0x190629b836703d1)) (q (w 0x259a328c45f057d 0x26541f9406d80da 0x187c4ca85b48caf 0x11b409245b587e6) (w 0x15962b28636824b 0x15231bc6870595 0xcec591457f8afe 0x25bc235846905ea))) (q (q (w 0x15407482fd05e6 0x1032179c33506fe 0x14ba17ec4d10996 0xbca19dc17902fa) (w 0xecc1bf82fd05ba 0xcd402a86c30676 0x5141ba82ca85e7 0x243c1f942fd85ea)) (q (w 0x11a651183f286ff 0x170232cc465045d 0x10cc2e4465f89be 0x1b141f944338b82) (w 0x19ae2a1837c8cd3 0x11233ac59300a1 0xcd42344677852e 0x161415e845688d3)))))) (q (q (q (q (q (w 0x6416487ce857b 0x161619a82f48033 0x1fa43f287f10766 0x15ee2bd85d48cf7) (w 0xcc00981d51365 0x17bc1ff8149056a 0x1a3602a8921017e 0x1a3e20e84210cc5)) (q (w 0x6f2348c47703b9 0x123c05f4697843a 0xe7c504448f85f6 0x85410c81f88d33) (w 0x115a0fcc2d905ae 0xd12351c4531686 0x181433984a3152e 0x37407186a88d4b))) (q (q (w 0x38e334852e81bb 0x1fd2334c2971019 0x454404448d891a 0xd8c2a746af9096) (w 0xff611a83fc8d63 0x2e42363c923113d 0x19dc3fa46cb852e 0xbd2369c877059a)) (q (w 0x181c3cc896f075a 0x2cc4268703022a 0x28144f1832f061e 0x1e4c164880b00e2) (w 0x2454426430f85a2 0x288407d83eb0662 0xe441ca88dd10b2 0x1c0c08a84a88663)))) (q (q (q (w 0x1b4c18783308723 0xc3e16887930abe 0xc3c198c39710e5 0x17441f285a0861f) (w 0x12a60cf86f90af6 0x1dcc45481650485 0x32c1ca837910b2 0x5443c9830f107e)) (q (w 0x2a22121c2cd0fea 0x141431985e10522 0x12342ac806100c6 0x1e4c3df8861103a) (w 0x2ed2187c7f502a2 0x4143b982d7052a 0x67c32581510f26 0x18431982b2891b))) (q (q (w 0x238c1ff8149018e 0x12342d0c3a90be2 0x1a6c4718243105e 0x218440e819f0752) (w 0xb343fa81510f26 0x87410b87dd0e5e 0x90e40581bd0436 0xcc2246c56b089d)) (q (w 0x148c0a443318486 0xd941e684dc8ad7 0x213407f84150e32 0x32c2278149107e) (w 0xea41b488e30166 0xaca26ec1510f26 0x14143dc46d38282 0x18cc36983ff13ba))))) (q (q (q (q (w 0x6f2369c3a90be2 0x192c2fe86d3042a 0x137402c805d033e 0x1e4c3df8861103a) (w 0x8542b544dd82a2 0xda40de88e3018e 0x218440e82910752 0xb5c0a887930f7e)) (q (w 0x160c16687f50bfa 0xb343fa84dd00ae 0xcc4397880b0212 0xd440f3853e8663) (w 0x2c241c8883e89bb 0x15ae0fb86b08723 0x17142c985d10ba6 0x6fc148829710ee))) (q (q (w 0x1be416c82d7051e 0x1fd40cf87bf0c96 0x160e084851f059a 0x45442683bf06b1) (w 0x207418785a1107e 0x20bc0a8879310c2 0x1fd41d4863911c6 0x2bec426430f85da)) (q (w 0xad4234852d01fe 0xea42f881f303ee 0xb5a234c0550d86 0x11a4187852d837e) (w 0x67c325886f105e 0x21342428772861f 0x20fa36ac115020a 0x51c2ac80b3082a)))) (q (q (q (w 0x238c18783e90daa 0x1e4c3fa81bd0752 0x14b42d0430f82a2 0x1e4c0de819f0c96) (w 0xfa640e886102a2 0x454426836708b1 0xdb423483e901fe 0xfa60a88793037a)) (q (w 0x5443c983350721 0xa5c27b88768723 0x192c1ac82d7051e 0xfa41c8884d033e) (w 0x1f7416687f510e6 0xea447180bf0d26 0x20bc121858310de 0x15ea1acc80b0662))) (q (q (w 0x15041ac839188be 0xfa418782ef144a 0xb343fa81bd0426 0x20bc2c1886f0fba) (w 0x202c12188730662 0x10e1a680428487 0x1062187c09b0c35 0x2ec00d4331895e)) (q (w 0xfa61a6888286b3 0x1c8a234c29508f1 0x223c1d0447982d6 0xe8c41044af843a) (w 0x208c417882b1052 0x16864c788528b07 0x186e3c786e70f21 0x24f45a3860d05b5))))))) (q (q (q (q (q (w 0xbec31f460d8082 0x14602888488c7f 0xf5a212c42510ad 0x2a0c02a43d787d6) (w 0x1b563c9878d131a 0x8021fdc46507f5 0xc842b146798cf2 0xd9e1b383848db3)) (q (w 0x8ba378c6c706f1 0x108c14546f38846 0x12064bc84808def 0x2b2235fc9790d7d) (w 0xbac0ff46fb85d6 0x1bf60bc8b0683ff 0x145a380c0a50829 0x17c352451785c2))) (q (q (w 0x1c0604e87008d4b 0x1c7224dc3930935 0xa5c3be470b82be 0x1c3e48686f28e1b) (w 0x1012390c78905ae 0x4843af44058a86 0x10f422f847708b2 0x242c14587c48e5f)) (q (w 0x16323a2c0bf0d0e 0x168c02d4753809e 0x1d962858a9880b7 0x190214cc3ad0531) (w 0x2ec3f445518aa2 0xa8440647738e8e 0x4543fd477b8e7e 0x16123c9c7831046)))) (q (q (q (w 0xd644004585822a 0x1e2442187eb0e92 0x1e965b281ea86b3 0x1ee61e7824b0b21) (w 0x1e523dec21d0b69 0x19a43f0470d8e1a 0x1fcc14b88748cd3 0x119e23381dc8f7f)) (q (w 0x23923e2cacb08a9 0xa5c16b47cd8522 0x1c523e8c84f0f9f 0x29a38ac791043a) (w 0x7f429f47d381a2 0xd4c56841fd8a6e 0x130c0e481fc8fab 0xb062d282c08faf))) (q (q (w 0x98c04d81850b21 0x2b541a9841508ae 0x7f22d2c8d50796 0x7dc2f041fd8582) (w 0xb5c0df85d5114e 0x7cc37e47e785b2 0xacc15880370feb 0x1a561b186948ffb)) (q (w 0x111a405c7150379 0x1543e286f912de 0x3d2223cacb033e 0x2c541d4481d8b26) (w 0x20be14780449043 0x1ffc0838acb0ebd 0x5a438e41079576 0x20ee5b587e89067))))) (w 0x212c43683a310cd 0x11c241fc83d10e6 0x210615f88a90842 0x426c2a10e65)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600871),(5,98967590600843),(6,981883686357368922),(7,1053922586415644778),(12,14362787926),(13,50031738740758),(15,1094496220117393614),(16,183),(21,129207784546506),(22,12685099164),(23,436881602803654685),(31,118210789040295),(32,420),(33,1058470171944542347),(34,56),(38,16644489368),(39,102266997989527),(40,916146359274931756155043266610),(41,136351656951838),(42,416),(45,9187573050424696651975),(50,193138594659002634868287946758),(51,1080963973106810928),(52,932325396946477086),(54,1044962122311319758),(55,8966099522201434030248),(57,1094495120404373705),(59,1013409982387240976),(61,932341339932188702),(62,68008497531913405362946182),(63,8120623152),(64,963870386419859607),(66,684626315781693464),(67,12550848566),(75,436899195593678870),(76,517972787932479526),(80,133605830647955),(81,50583642456090),(84,1099011914909573335),(85,1080992564033462302),(87,9003002017000365203609),(88,1008919579853389968),(91,14430126281),(94,708174245916458614943049252976),(95,428),(97,117570471175457090184601610),(102,118477903405421912725274630),(106,932356186828890247),(110,8855405529915917942896),(112,1040449725315235974),(113,58830449360938),(115,193520556802127),(116,481935743771099215),(119,7584178268),(120,6862904954079951667249),(121,347),(122,950364),(123,1810529),(125,9187568551774012547272),(126,1121530463808463001),(128,123615100178952994481725446),(129,1058466323049701515),(131,8043618172539943247899),(132,174),(139,1080992568462647392),(140,108202661326179745518772275),(142,1825580289944514897476308764278790),(144,707150362641645626),(146,133596770164765),(148,136354073067610),(156,133605361377415),(157,9150679564477508763822),(158,9150422813659485626426),(161,1666466566462398514),(162,1288046537603203086),(163,157232243359766),(164,157232243359758),(165,157232243326990),(166,1558295504352436253),(167,73450877631245545411035336),(168,159),(170,963870386419859479),(171,187),(173,66526963793951),(186,80273610948643),(191,91819019944070),(192,94018043199622),(193,1117026308049682566),(194,124804368777350),(195,1085496717511073962),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,99515601338502),(203,30238650351641),(205,70730204160229230425260167),(207,413),(208,1324114368224616454),(209,1121523315976298665),(210,1121524415823773900),(211,8855495625552529318092),(214,12416090204),(215,819750800968704134),(216,1044962120431968425),(217,1035927981128999046),(218,1035927981531652230),(222,48),(226,8486515705333017067720),(227,1121523315976560841),(228,136904701657257),(230,12618090908207934595091),(232,1053942378027425846),(236,19949416044135956002979846),(237,1342130966025822218),(238,794716),(240,136355549880488),(241,8966135551550222188726),(242,2066283055127776673814),(244,8707921672962785788108),(245,837765199746654346),(246,70730646913613845308473515),(247,1080987616298270744),(252,14316114619606535258129),(253,129206173704365),(254,9187573052624592257192),(255,1035949424760234190),(256,16174973073),(257,11585266932798737309746),(258,133605495578802),(260,8966135553199758000274),(271,277328793864097631546246447120),(276,12618090910408166268950),(279,193520556802136),(285,11289668611578937106450),(286,2312442299146564760276648040136722),(287,282270278373146871828672757766),(288,1049465171444646094),(289,16241868914),(291,177),(294,837769598330101906),(295,1089973376620331187),(296,63225878470682),(302,1094498968695120058),(303,1117025762320228430),(305,98416425255046),(311,7584178280),(314,130872677099352133174812694),(316,12416606363),(318,118207566995527),(319,517946396499173398),(320,1540279456911474758),(321,828762947891413043),(323,1040455773166362759),(325,23623114840),(326,30225285546889652440727562),(332,1558361475721682970),(338,70726329902555008782991400),(339,1085496717980852429),(341,1445718706264399898),(347,1558296054712647754),(348,136905574195431),(350,9039999091788108751027),(351,23623114844),(352,1121529913650462901),(353,1540279456911376406),(354,15906717873),(357,1540278906820018198),(365,1540279456911474710),(371,14794739153262386675778),(377,4243233072146943696927),(378,1558295504352788506),(382,57496048109911269118111202800784588822),(383,16712089801),(384,13355924648406880313355),(385,2068998919981883390543564107759622),(386,9150666051479267893455),(387,120410080870554),(390,175938504933528),(391,120960977133715),(393,1855549574514221104),(394,183623744045070),(396,183623744012302),(404,9187523510829667803318),(406,72543814313632103021019278),(408,1504320483108708366),(411,9187568551774012473544),(413,199018785882147),(414,12175256455500821782538),(415,12617969311018801094687),(416,100957481266341228218777670),(418,1504245711217672206),(426,183623744045126),(428,67707889516604968001536096),(432,26390359621646),(434,986402131404865678),(435,113813212414094),(436,2080555022),(437,129207784546474),(440,486439343398469706),(443,265739867886141454),(444,1288061931101593622),(445,544983387359035417),(446,950380),(447,335),(456,1810540),(461,15101231249),(462,14362820694),(464,1288072926217846801),(465,111829881547431942942285874),(468,432),(471,14429085719),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(491,1103514964244193426),(500,1058466322848489614),(502,12765628834200219279389),(504,73450914556265487358607560),(505,424),(507,1012735900356279738309762277394),(508,136905372541043),(509,436899197472956447),(510,517946396431958042),(511,2080587798),(513,1504253408134668358),(514,62129588412445),(515,55497419007053436558225097851637645378),(516,794712),(517,3959832618),(518,63779392733266),(521,66528171720760),(523,544999333566357592),(525,8523382168583599734931),(527,122408203798455938494070850),(530,8855446079355061403737),(532,544999334170386520),(534,123314123386405014953541657),(535,8121114716),(537,1121523862779265176),(539,3959832602),(541,2434136769463561096469025445658648),(545,616567590146571189319584022696),(546,62129588420650),(547,5829873747664134955067),(548,517972787932512298),(549,6510305357),(551,1288079525166702606),(554,3959767066),(557,990912328102002771),(563,6510305309),(564,247725469376651278),(568,123314123386407213708361757),(570,188022327369750),(572,1013429773194182672),(574,123313975794438577060413468),(575,188030850195478),(576,1053963273782313099),(580,66528037625904),(581,3247018808625449877526),(582,50031738740750),(583,463919145969901590),(584,133605361377430),(585,1292580927314640918),(587,23623114843),(588,436897548205604886),(589,8892389117548709028058),(590,436899743470403606),(591,1288077325875011598),(592,10552375365460568563734),(593,1288072926217814033),(594,1504320478343520270),(595,19261038684),(596,1675405039730786356),(598,12765628834750780792858),(599,508950190682750993),(600,136129065463146919050731739747913897811974),(601,2351160),(602,12212194965348715659298),(603,409860005442084878),(606,194620672491619),(607,194621209395299),(608,28723388447),(610,15705358563),(611,16242229475),(612,16242262243),(618,265738768374538254),(622,1058470171138973835),(625,128106460790951),(626,124807925784691),(628,891425031574052344718489354278),(635,1121528812528042168),(637,193520556793933),(639,299615645683329272013247643682),(640,13282160193960348811304),(641,13282196222757367775272),(642,117570471193471488694116358),(647,297140974714950986839901093940),(650,1288061931101593614),(651,2028471242300489109506482273075206),(652,22482264156),(653,9150670557827942441133),(656,9187564045425672847533),(657,16616688732437931716369072554770653190),(658,108211921663782136115421222),(662,21475237929),(669,8670987641972487217325),(679,277331515939561726010775109666),(680,8892389113699881304269),(681,297137347494716231541116469282),(682,193520556769359),(684,1288077325875011610),(685,75264524655624065786445995),(690,170976138706966),(693,277331515939638287204775952418),(700,16711614581),(701,884828),(703,63779392602162),(705,7505090787060779112545627602010162),(706,104576031409769848825667615),(707,9187573052623585460403),(715,549957784193497929607120731413282958934050),(718,8634058125027579117706),(719,1040455772025577647),(720,8634112177563386011744),(722,1094503916833038551),(726,1117026313418735794),(728,12765664862997775466522),(730,66528037511216),(733,931039717331005828323848421448),(734,2028481148842970340620963707944994),(735,8966135548799832473746),(737,1080993112984207494),(741,2434136767347830231678982132613144),(742,127008761372807),(743,1292583126337929242),(747,355825054573084686),(748,14351864145614343323654),(749,8486466158039661658246),(750,14499438098204019736582),(751,8855274888140710928435),(752,14315123789751604543522),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,1117021357562339383),(757,3449143),(758,7584178224),(759,3514655),(760,3547451),(761,1035946125889749192),(762,837756402579759239),(763,1414190210337841178),(764,136905506594969),(765,131953140301878),(766,175925551767569),(767,3318043),(769,131952066560054),(770,3383583),(773,11437499272096353927190),(774,8080367511959618904086),(775,9187577553474702426318),(776,14499591230488700059682),(777,9187577559522016379086),(778,14794739135668052885538),(779,14499591248083033849922),(780,75264524642109967228846280),(781,13577884630814263410718),(783,458800),(784,1010267275345448851108805279782),(786,208914994782253),(787,1058459725174284427),(788,13208386729564038815782),(791,6510305368),(792,12765664863547799822362),(793,2028404386284037923462673126735878),(794,9187577560622870315190),(795,1932092074401251350),(796,3547447),(798,1058466322848104590),(799,103367400792108542871592982),(800,1062978719844090062),(801,931039112868096016611281748041),(803,130305752514731),(804,711649014735487006),(808,23624130657),(810,7584153648),(811,369),(812,193520556793944),(813,3219787),(814,1630361895557636173),(815,1121530463137849543),(816,202317723688977),(817,15052993570294320398402),(818,14020070494803673833564),(819,16711065657),(820,1116994974383554617),(821,7785554027),(822,616564261504849560192244039702),(823,1035908187906162790),(825,3383631),(826,13651694059682874056754),(827,991287),(828,1121529914053157009),(829,7018293144695921571928420030791706),(830,3187027),(833,3383639),(834,9003105606937009922230),(835,3514711),(838,17780452848009533727281872568055971858),(839,123314123386405015691821122),(840,794653),(841,3514715),(842,2211030263823540322784191168659484),(843,925713),(844,132506252452059),(846,15906537672),(847,9150666051479267508390),(848,794715),(849,66499000698567076326113426),(850,15237978922239649898513),(852,1080944184179867760),(855,8855419042361449373723),(856,277331515939638287204440408098),(857,297137347494716228791800496162),(858,136905574195437),(859,1094498968963571890),(863,990912328639283339),(864,8966158071747718054092),(865,3416427),(866,3481963),(867,1292565532004048925),(868,1085494518957662409),(869,66526963490847),(870,1116972981198831736),(872,792729752825872427),(873,136123914096138964260731154650329780404230),(874,73148646198826344638726174),(875,1117015867253014586),(876,1657386792527667271),(877,25503375468),(878,1666398390298755122),(879,3449203),(880,8966153565948933161160),(881,1819518574713471015),(883,202317723689064),(885,1121528813870399654),(886,74962367014719950362837190),(887,1657391190910001255),(888,265739867886166038),(889,1585333595798208599),(890,1080993118353195178),(891,193522167455831),(893,1121529913986040021),(894,32040223802813787805122570),(896,14429872275),(897,1288079525166702614),(898,614054529363309102598229131288),(899,116009685147786),(900,9150404814659709632569),(901,837756952133451792),(902,1116992773749678110),(903,1445722007349723223),(906,1080950781651591198),(908,118211392749703),(911,1013430327111737551),(912,67705675614532664287494174),(919,66196141946249930454310970),(924,684627416971264024),(930,8929233057853083418646),(937,9003105598140916899991),(941,136351656902713),(946,1085494518957334697),(953,8043600154838469697559),(956,73450582456316567458594962),(957,1116994972370288697),(962,1116992773615460380),(969,8043708259925788049435),(971,74960116147105199498666038),(972,127008023134415),(974,819735405792378934),(976,837749804301860922),(978,56221766037669437796352171),(979,1117012562409168989),(980,3209985700644520189978),(982,981864992377716826),(984,1414162722278776874),(986,133605831188693),(988,1094498968694907027),(990,66528037511185),(991,1117024661197946937),(992,133605831123122),(994,711654509138894890),(996,1094503917571096746),(998,123616834470147793982201890),(999,21475827767),(1000,1441288234830872631),(1001,64987511238522682488291475),(1002,8966176086146227085451),(1003,9187573052624927801524),(1004,123615100291544634567647238),(1005,21475827765),(1011,14316384944985584926754),(1018,32040223802816536584192010),(1022,777458384895053156020363075624),(1029,131951999713310),(1038,2007132),(1040,2040052),(1047,185),(1049,1013412181276311568),(1050,14955417426364607916704153666395979791),(1053,8043618185727237677083),(1055,7505090788874315469965556129333298),(1056,1010265461218782103424010018845),(1062,702645112874147868),(1084,133605361377478),(1086,1504255607157899334),(1088,196819561537571),(1089,113813011112078),(1090,2028466290842674116885172300431366),(1092,2629919),(1094,7584178193),(1096,3579064710499651502097),(1097,708176663915671796788658708502),(1098,3547457),(1100,8929282601847367581901),(1101,3449209),(1103,1414162721943052317),(1105,8264979067335235330075),(1106,1094503917638443206),(1110,8486484160886587252763),(1111,2892063),(1113,1121528814004502732),(1117,13355924648408021327914),(1118,436897544447148054),(1123,594245071879327059109264850984),(1125,3481959),(1128,1058466873409683663),(1130,1094495670428688586),(1131,3383667),(1134,14228775057),(1135,21475270681),(1136,1121523315976626377),(1137,3547423),(1138,15089945614031377539106),(1141,6715326496793754263686),(1142,8523413684433464967302),(1145,13651113095330339184727),(1148,124806650757288),(1149,2629947),(1150,32439351525418),(1151,1044962122311065775),(1153,436896997912944662),(1157,3514721),(1159,3481935),(1160,3514703),(1161,63777781776413),(1164,1008886590141939808),(1165,3383643),(1166,2892123),(1167,2842939),(1168,3416379),(1169,2580767),(1170,123709890977999),(1173,15101231311),(1175,3383607),(1176,36574286156372784414244886),(1178,517946396431818774),(1179,1008892638462214160),(1182,3449175),(1189,12765664862997775114269),(1190,108207347069405839422177310),(1191,9150593984536427307062),(1192,2892119),(1193,3416445),(1195,1117015865104793657),(1197,14315123807345938333762),(1198,1040455773166624934),(1201,120410952876179),(1204,1094504467595583658),(1207,3416411),(1209,9187564043226314367183),(1215,13208413754460270542886),(1218,1053962166686457949),(1219,1612398074918617126),(1221,8633787858466026315806),(1224,69823804979453883109982342),(1225,8486340030308973068315),(1226,3481969),(1227,98967590625448),(1228,932356186829086859),(1229,16108069036),(1230,131956429463696),(1232,136129065544308750253478729796626371854365),(1234,7785381944),(1235,1116992772810154000),(1237,3039543),(1238,990912328974876819),(1240,123159598186640),(1242,1116979576859156510),(1243,3416435),(1246,136349642858551),(1247,1116992770998689846),(1248,118210788909194),(1249,208915330392156),(1250,13651113095330338922551),(1251,981863890114289680),(1252,11031450212346624032774),(1253,129207784136843),(1254,1058466322848465038),(1256,8855419025868774957083),(1257,1089990971021230278),(1260,13651108582383788974135),(1261,118479157797546218477649944),(1262,30790016974870),(1264,8560325134194445836313),(1265,127008023109782),(1266,13872496542763753201720),(1267,1414193508872806426),(1268,1103514963975757970),(1269,13355960682153647882282),(1273,12507189738243388162054),(1274,1058466323049865370),(1276,208914793455708),(1280,1094495120404332698),(1281,3449191),(1282,1040449725315760270),(1284,123709890977992),(1285,75264524669136513130995919),(1286,136905439903965),(1287,120410617782426),(1288,1080963428250878096),(1289,188572754444319),(1291,136905439903956),(1292,7600896314770914394139),(1294,16711614569),(1295,8966203116541158547657),(1296,1121530463741853896),(1301,16175079636),(1304,1121529364297343197),(1306,9150679564477508780242),(1307,8855274911783164182555),(1308,1094504467595583690),(1309,118210789040281),(1311,1085496717980573866),(1313,1094498968963555482),(1314,16712106153),(1316,1094498968359362743),(1319,14228742344),(1320,1040445326933483655),(1321,53332421525578),(1322,3375152),(1323,15503794342),(1324,1099011915513651410),(1325,157783878352922),(1326,120960977551507),(1327,1080987619922919581),(1328,7505387856700126030729720984199195),(1330,1630365194696540234),(1334,208923920891996),(1335,66528238960696),(1337,64987548258139110620332170),(1338,986399382491603098),(1339,1657386792527913033),(1342,16711753912),(1344,136905372786872),(1346,1040455772629491847),(1347,1080993118353596618),(1348,11437373169657520209951),(1349,8966198612941531087050),(1352,1089990971021189321),(1356,1044962122311000233),(1357,8486430102296889712670),(1361,1040418382992457758),(1362,282280554205729115229634494482),(1363,11437499272096421175318),(1364,601707171482019217629267410998),(1365,13208990287230585815110),(1366,1094495120404078731),(1369,9187577560622870356153),(1370,916177787583101432530488442964),(1371,8043744286519219970071),(1373,981870484633411611),(1374,1117026313418997970),(1376,963853886832238615),(1378,1085496717980950733),(1379,25503375452),(1382,1094503917571063974),(1386,14430126215),(1388,127008761258150),(1391,127008022642823),(1394,1121529913046376658),(1395,16175079625),(1396,175929981542441),(1397,7708107967586952862389626926022690),(1401,175929444204585),(1402,16174973135),(1403,133605092409491),(1404,1094503917638443174),(1406,2621625),(1407,1504261105521385542),(1408,121510733349021),(1409,136904768422005),(1410,136904767873081),(1412,10551947485560669921311),(1415,8560329705972183711912),(1417,136905573474455),(1420,127008023060630),(1421,1121529364297343187),(1422,208928686153820),(1425,136128068440738034159215693611858126782470),(1426,1338782651207984607975840436797446),(1429,8670987639219748421766),(1431,8486321992267675230262),(1434,7933045807683017572498),(1435,1085496717980590253),(1436,1058466873409249419),(1438,114855996481561209680584762),(1439,1121528814205984944),(1440,1049465722005807314),(1442,1896078671618916402),(1443,6510313560),(1447,1094502817254269082),(1448,981871586695684126),(1450,11437373169657520111647),(1451,9187573052624927580329),(1452,968389380619190406),(1455,10551974491763392094230),(1456,968367938397724810),(1457,134702188298408),(1460,14942313113000029519938),(1462,2434178864865948503441732438204450),(1463,13208332681419566997542),(1464,15052993577442286829634),(1465,1058470171944280203),(1466,1585333595798102089),(1467,16616688715104353277841031299877453839),(1468,1324114368224616471),(1469,1914089222441812010),(1470,1058466873409659027),(1471,2454451369437538270945343481118754),(1472,1080992567254687822),(1473,12470512453119216607250),(1474,1117005969499996217),(1478,6862891436128740794384),(1479,9150422813660022513722),(1480,6510018591),(1482,71032730817082911062605962),(1484,9150666047630171045977),(1487,9150593984536695742522),(1488,7707602885632002750736850020007970),(1489,981871590654828571),(1491,120410953146515),(1495,123624471516800691256827938),(1497,203417369329699),(1499,111606940524626),(1510,133605092925590),(1511,1094498418939256982),(1512,1094498968694874259),(1516,8486488680436583743688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13660e181bb09b1 0x171242cc36f167d 0x168c1e2858d04f2 0xd341c78af5060e) (w 0x28626180a084f3 0xc1e1e08b590f81 0x1542434c9bd05ad 0x1a142e24551958a)) (q (w 0x201c25d88048d0b 0x21ce59787f090df 0x102243bc3511331 0x2c04468487b8846) (w 0xbac31e83c50bea 0x21fe08a82f48beb 0x215c42a85a114c9 0x21844798836910f))) (q (q (w 0x20de26884cb108a 0x1db63a681670ed9 0x1e343c383a30f1d 0x21ac37b885290c3) (w 0x222438146f79072 0x26c4fa483985ae 0x1e140224889813e 0x223e0c98a109117)) (q (w 0x225e14e829f1741 0x153427f82550b2d 0x13f45b485d10a86 0x1dac21485b70386) (w 0x11bc2ca87610eb2 0x1b7c0cf86f90dd2 0x10c444b41c38082 0x1d640cf86f90386)))) (q (q (q (w 0x70e23785950ec2 0x12f227ec4130ee9 0x10436f8ab50cd6 0x19f40cf86e913ca) (w 0x10c45b4895b0d56 0x11cc0e184fd0846 0x1d843b5846508de 0x70e3b487750b2a)) (q (w 0x70e0e1842f0ee9 0x70c0b586970e25 0x70c42680448387 0x1f8c34641c38eea) (w 0x23413584fd8fda 0xffc10c825502f2 0x6f40228455086e 0x1c47c86ea89ff))) (q (q (w 0x26440128718800f 0x13c2c745b792ba 0xf042d184150b8a 0x163e17586e0809f) (w 0x61205bc0b70be5 0x283c06f80db025a 0xada06dc3cb0922 0x197c20840df923a)) (q (w 0x171e3a985c68cbf 0x13e1e08b41009d 0xf2c3bc80db0d45 0xbbc02d841081b7) (w 0x104426f81e28dc3 0x78c26f87b883c7 0x22ec3db41e38822 0x12a2389c17902fa))))) (q (q (q (q (w 0x23942bb84a98dca 0x150c3d8852b0816 0xea42f883f30d8a 0x239425445778cd6) (w 0x1b9614882d68953 0xa0441883050739 0x2444293857506aa 0x4c16142818d0e)) (q (w 0xcf41dc85e30632 0x1604532843f0126 0xc8c27a886b0502 0x207c3e186630642) (w 0x2fc343891110c6 0x1544db83f30d8a 0x15ec33583e50abe 0x19c440681d70a86))) (q (q (w 0x12ec35942818d02 0x1b1414082e50cba 0x12a4472857b07e6 0x1f0c10b81890a86) (w 0x1e52140c8630436 0xa0413742e585a2 0x15cc11a89e70992 0x1f0c2f685770952)) (q (w 0x150c1d485f110c6 0x2254372880d10e2 0xb943ef42818752 0x51c02e850485cb) (w 0x2dfc20b405d8296 0x237c29143058ac2 0x90e16482428633 0xbd2190c0431729)))) (q (q (q (w 0x1a4c08783ff011e 0x146418a408f817e 0x117422b832f08be 0x1a6c3288452882f) (w 0x5242eb8605065e 0x1f7220bc41701fe 0x248c28a42438486 0x2344e4443f913e)) (q (w 0xad415985f703b6 0xed406282fc8a33 0x1b6283806c85fb 0xed61c2804b0b39) (w 0x239433582590089 0x148e283855a84b3 0xd3418880790709 0x12de02f84b68a4f))) (q (q (w 0x1320d8c1cf0361 0x156e08481cf859a 0x1d6a2bac5950cd5 0x163c5154577859a) (w 0x153c2e845d78726 0x11ac37c829d0976 0x11410a8219081a 0x16540cf842f037a)) (q (w 0x90c38883ad0e8e 0x175c1d280b7077e 0x1cdc3aa83931456 0xc522fbc74d0abe) (w 0x1cd402f83a10882 0x1946236873302ba 0x3a419785370e9d 0x243c4b78651056e)))))) (q (q (q (q (q (w 0xea41f9805511c6 0x1c441d687470d6a 0x2dc1df83eb098e 0x17dc51585d7074a) (w 0x10ba05bc3930e86 0x3a6121875508da 0xb2439f8577096d 0x1ccc0ae87350212)) (q (w 0x1c441c9874301d2 0xdfc57f40e9874a 0x12dc0ab873e8aef 0x244c399815d0e6a) (w 0xe9438883930e86 0x2a0415c828f0b26 0x1ce2074c0b701d2 0x105456a86bf061e))) (q (q (w 0x3a43a38a09077e 0x3a61cc839f1456 0x1d3c0a785770e8d 0x1ee459a45778e86) (w 0x130c12e8a4902a6 0x105420882f10aee 0x28ac1cf80e90782 0x1c4205bc0b70726)) (q (w 0x1d440b180e98d2e 0x8439e439f816e 0x5a4399810504a2 0x2dc3a886970e22) (w 0x1cfc121839f0e6a 0x3fc50087468aef 0x1a9425784b7065e 0xb5c3a187110c96)))) (q (q (q (w 0x168c147892b0736 0xe7c39a85c10b92 0x1cfc05b87510aee 0xe6c10e8710896f) (w 0x12dc278804f0caa 0x73c05b87510aee 0x1bec495404f8e76 0x13c2bb80b70ab6)) (q (w 0x1bec1cd8084839f 0x13c2bb80b70ea2 0x2143778754810b 0x13c3a680b70ea2) (w 0xad2042c19f0d9e 0x248410b80610dfa 0x6f424687db15d2 0x1d443a5875500aa))) (q (q (w 0x73c3a1864b016e 0x16943a38115033e 0x1cd42bb80850e9e 0x1c4225bc73f073e) (w 0x12dc37d839b095e 0x1d3c2d28747022a 0x1cd405b8751010a 0x13c2bb873f073e)) (q (w 0x2db2042c1cf0e86 0x41409b8aeb07ce 0x1ccc16c82d70ba6 0x71400f831d0906) (w 0x1be40e7808508be 0x13c0cf864b0c02 0x1cdc39f85770ae6 0x2dc3a8874b0e82))))) (q (q (q (q (w 0x7e0ab839f0e6a 0x13e02f84a50945 0xbc4042cacd0485 0x1184231895a816f) (w 0x121c24286c0826f 0x73e35b8242838b 0xe6e38d805f0fc9 0xe7e398805f1061)) (q (w 0xf9e3a880c10fe5 0x13a2230c0bb003d 0x164412144638d72 0x53e0a78242890f) (w 0xaca252c6330561 0x32c00c44af8462 0x11862308ac0896f 0x1dd22adc6850485))) (q (q (w 0x59c230457782ce 0x17de57b82428b23 0x180638687150c3d 0xaa615485a90b89) (w 0xfc2319c1f70a9d 0xaca328c4c30936 0x43c17e4655822a 0x28d42d38a5885fb)) (q (w 0x8d414887fc8b4f 0x129c2514681837e 0x1a964b482428d0b 0x90a1e5c3cb0485) (w 0x162c1214245848a 0x16262c482428b17 0x90a2c6c58d0485 0x15cc2d544c38986)))) (q (q (q (w 0x13262b984c88b57 0x90a1e0c3c10485 0xf2412143c5878a 0xf562b983d48793) (w 0x90a1ecc57307b1 0xf3c12143d187a2 0x93e2b9824e879f 0x90a2d1c5a30485)) (q (w 0x924121424b8496 0x1ace50082428493 0x131a35ac57313d1 0x15cc50b44c78ae6) (w 0x1b9652182428d6f 0x90a377cabd0485 0x15cc4e946fb946a 0x1cce50f82428e23))) (q (q (w 0x90a39cc8a50485 0x1ed4121413b8276 0x1cf63e082428e77 0x90a3a1c5731461) (w 0x21e412147539472 0xbfe2b982fe8f63 0x90a3dac5731521 0x1cc12146ed8dda)) (q (w 0x1de63bc824280e7 0x90a31ac6350485 0x15cc19b47c19516 0x1f765548242866f) (w 0x90a3efc5731419 0x16b4121484d9566 0xfc61f882428b5b 0x90a09cc1390485))))))) (q (q (q (q (q (q (w 0x97412140a98152 0x16fe2df824284bb 0x90a43ccaad0485 0x1244121489d969e) (w 0x82610482428923 0x90a3e4c7c90485 0x296412148a196ae 0x22662b98898914b)) (q (w 0x90a453cbd10485 0x2f3c12141838306 0x22ae46a82429153 0x90a360c6c10485) (w 0x15cc07d4125824a 0x161e2c3824281f7 0x2c6a12fc57304bd 0x1bc12148b18ae6))) (q (q (w 0x110e221824280df 0x90a45acaf90485 0x19e412142bd857a 0x160e2b985828cf3) (w 0xf5a36ac5730da9 0x16c12143d78ae6 0x22de572824280b7 0x90a41fc573107d)) (q (w 0x1f5c12145a58b4a 0xb0616082428faf 0x90a3eac7d50485 0x1ee4121427984f2) (w 0x7f60fe82428f73 0x90a06dc0db0485 0x1b8412140a18142 0x20de2b988368dc3)))) (q (q (q (w 0x90a2e3c5c70485 0x2f341214307860e 0x163e2c782429173 0x1d122fac5f50485) (w 0x78c12145738ae6 0x175e2eb824283c7 0x90a102c2050485 0x17e412141c5838a)) (q (w 0x194632882428bf3 0x187a121c5a70485 0xa5402245a7843a 0xfcc25d8b7a8e8b) (w 0x201c04c88049177 0x23062048800917f 0x230e3a889350fe5 0x16544e186950ba1))) (q (q (w 0x8a449e80408d2b 0xd601a85b08453 0x1df2462c05706d1 0x1c6a3e3c7c705a2) (w 0x1fcc0b488c98d2e 0x233e488804e919b 0xda405f81550bde 0x1df41c987e50736)) (q (w 0x5a40ae81670e36 0x19cc02748cd919a 0x59c026404f8c0a 0x23561648b0e91a7) (w 0x94246cc423168d 0x164c2dc48db81fe 0x23a614b8a6e91cf 0x23be329890b057d))))) (q (q (q (q (w 0x9c61398b7904e1 0x1e410886470709 0x73c04e849080f3 0x6b42e446478ef2) (w 0x1b9422b845f0dde 0x2a42c983cb113a 0xaf405441ad898a 0x6b215ec647039e)) (q (w 0x4e4360879d0206 0x73c12583cb141e 0x4e43ee41ad8c8e 0x6b20e7c6470262) (w 0x6b615e81cf0e76 0x4e43ce809b0921 0xf2c45584570092 0x4b424e877c8093))) (q (q (w 0x27d444480ff0f3a 0x1e6450484c50fd6 0x117c0d683cb00e6 0x124405981390092) (w 0x181c4a985d4839f 0x1d7429e83790a82 0x1f5443c87e10efa 0x26c3ce8103025a)) (q (w 0x4e4024845f08a2 0x40e1e584910166 0x164c024845f01e9 0x1acc1a982630b1a) (w 0xf2c09c84910206 0x1bfc48580e681eb 0x73c3f2845f0ba6 0x13141858a090fd6)))) (q (q (q (w 0x40e02487b1035a 0xbc3be8797168d 0x164c2c685c7045a 0x117c1e587e10206) (w 0x2c043ae84df0922 0x13141858a090fd6 0x3d402487b1035a 0x100c203402f810e)) (q (w 0x108405f81dd1222 0x1f8c3f68409083a 0x147c0178019087a 0xb5c552889e8093) (w 0x85410c89210c96 0xe8426a86070c0a 0x1fb40b5871b0736 0x31409f815506e6))) (q (q (w 0x1d74082802f0032 0x1243f587e1119a 0x18428c85628093 0x23343ae81050a2a) (w 0x265449087eb11c6 0xfcc02a84090752 0x1fcc3f087e30f36 0x13c420080c90a3e)) (q (w 0x6417d87ef0e72 0x21e02482f1005e 0x2d8c0028b3711d9 0xf1439e88a50b7e) (w 0x21c562850905de 0x130c04287390396 0x12417882fb0fde 0x16ea024c02f0032)))))) (q (q (q (q (q (w 0xf9420640878d7a 0x26fc04340f58762 0x1fdc3f187ed16d2 0x40e1128858810f) (w 0x48e09181270f39 0x22120aac4090fd5 0x1b7c02041ad8842 0x92e4a8828a839f)) (q (w 0x2a0415c8265000d 0x2fa003c2230442 0xfe430c42218c6e 0x99638787ce8447) (w 0xafa15cc5431175 0x23141c240df81be 0x1c0c08a85ce857b 0xec608383fe86a7))) (q (q (w 0x132452b83c505dd 0x8c27789cd06ce 0x210c1a98800880f 0x13be4cc810888a3) (w 0x84c1bc86690c3d 0x17bc16482111116 0xae44034519817e 0x264c51b837903a6)) (q (w 0x424164888b0a32 0x17bc1c98167028e 0x2cc49583c5017e 0x9c4e680250102) (w 0x8404f80eb0046 0x1e4438a84888a33 0x1e543c683950726 0x9c01284070a32)))) (q (q (q (w 0x1226010809f01d6 0x122449583eb1625 0x202244c0210102 0x8404f86b51626) (w 0x20407c8a7c8a33 0xd9c28c83c505de 0x27c0758023004e 0x223403245198042)) (q (w 0xcec018810d1732 0xffc1b482db08fe 0x1b5c30086870d86 0xb2400c80bf00aa) (w 0x441d680b30212 0xf1457a809f01d6 0x9c1c2832f06e6 0x8404f80eb0046))) (q (q (w 0x84219dc4890a32 0x146c0f685bb848e 0x7b4162807883db 0x8c01380250592) (w 0xcec1ea899d0212 0x3ac0118027139a 0x122428c8021013e 0x108c12582da80f3)) (q (w 0x92e438885503db 0x641d680b300f2 0x12240118027139a 0x1464010809f01d6) (w 0x1bdc25d8a6480f3 0x1b0c16d8b990496 0x2fc02a869b0d0e 0xe5c46e83c5033e))))) (q (q (q (q (w 0xeb4059851900f2 0xcbc24489cd0032 0x3ac0118027070a 0x942038021013e) (w 0x8404f80eb004e 0x92e51b83fe80f3 0xd8c27984f50875 0x159c2b482db056e)) (q (w 0x2fc36786870d26 0x1e443c38715033e 0xeb43c587810f1a 0x55c25042c58956) (w 0xcee47180b302ce 0x213c39187bd1095 0x940428a210676 0x1a1c16d83a9004e))) (q (q (w 0x21416283ad017e 0xcbc176835b004a 0x9c0118003070a 0xbac1ed83eb01d6) (w 0x1e404f83d907a6 0x8400c808101da 0xbb417583ab0166 0xb1604f807907a6)) (q (w 0xb6c15f84230f4d 0x1824302893d0d36 0xcec0f688928677 0x15bc29a821083db) (w 0x11440f685c10ab6 0x2cc1648385065e 0x4240118027004a 0xb141c98019075a)))) (q (q (q (w 0x1e41ec83d307d6 0x7b6010809f01d6 0x66e01180270335 0x37a19dcbb70709) (w 0x8c0138385065e 0x1e2419d878681bf 0xb141c9819b03da 0x3ac0118027075a)) (q (w 0x1e41e982ed0042 0x294c3c3419b813e 0x284c16d41ed8f12 0xb1642788430846) (w 0x109c23581131645 0x1a4c16d82b705ea 0x205442880bf0d0e 0xb6e421885b0f5e))) (q (q (w 0x640598a530589 0xb1600c80b305b6 0xb1216dc46501bd 0xd6c04281ed1442) (w 0xc1d68385065e 0x8c01380250022 0xf6c17682eb07b2 0x5ac1cb83d307d6)) (q (w 0x3ac04080790336 0x422013c021013e 0x1744ad407980ea 0x204c3d588450ffe) (w 0x271c2f7846508e6 0x77405f840907c6 0x1e1c5a880de8103 0x25c3d040df8f12)))))))) (q (q (q (q (q (q (q (w 0x55c08488771232 0x1eb41a882bc81d7 0x1a843c340eb81d6 0x3ae075819b8f12) (w 0x1ee02b836900f5 0x2cc0b980d701d5 0x3ae013840f013e 0x14fc2a0832f06e1)) (q (w 0x1eb423281738a72 0x35c5b081851232 0x7b6013809f075a 0x21143a384b10ffd) (w 0xb6c23988130f56 0x2cc1ff81dd0812 0x55c05984510022 0x103c0118385065e))) (q (q (w 0x840f680e501be 0x189c1d68027013e 0x37e013840f01d6 0x14fa075c8770211) (w 0x8c0758181030a 0x27c06f89cd069a 0x192206fc027081e 0x2cc02b80230296)) (q (w 0x17bc1c280eb813e 0x13bc013840f017e 0x2c920f6c027081e 0x298401882570122) (w 0xda41ff840d0b02 0x1e743f888730022 0x10436f879b0fc6 0x1fe215ec0550d86)))) (q (q (q (w 0x14a40fa81d90592 0x11c415f41d98a5e 0x206442a811d0bca 0x5ec11b823503b2) (w 0x1a6c206858109a2 0x1b0c02086df033e 0x20bc2e441d980aa 0x7d63a7843510e2)) (q (w 0xb2443789e1154d 0xa2c0fa84bb0e9a 0xffc01881d90b42 0x2cc00880d706d2) (w 0xea431c819f0d36 0x8420ecc4c912ba 0x6040c5818d0456 0x42419582bd03b2))) (q (q (w 0x2cc05f85ef01d6 0xcbc21e809f075a 0xefc1a182ef063a 0x7b41a7870712ba) (w 0xf2c01080df0992 0x9c1df8af5004e 0x3ae01383bf11ba 0x1b0c1c780ab0a51)) (q (w 0x1e3c3c680551316 0xbbc383895d01d6 0x7b41978343069e 0x9c1e583bf0992) (w 0x8c2ce40eb81be 0x3ac207809f0c92 0xe120ecc0df004e 0xeb45a882b7065e))))) (q (q (q (q (w 0x1a4c3c38789081e 0x1e401380eb017e 0xa5c13f407983b2 0x24c20ecc353109e) (w 0x76440686690b2a 0x1fa41a987e083b3 0xb2419781d903db 0x26444b984f11332)) (q (w 0x213a0ecc4c909ce 0xea20fac3530cee 0x7b40fa866904ea 0xed407e832f03db) (w 0x6cc16480751332 0x27040cc81d9036a 0xb244c881b481fb 0x26740b283b1004a))) (q (q (w 0x2cc01280e501fa 0xf5c03c8021075a 0x1c4406f84c9013e 0x960758027081e) (w 0x7b42e0856f1441 0x26641da8211065e 0xeb4059810900ea 0x27c1eb87b500f2)) (q (w 0x944ae80eb081e 0x8406f84c9004e 0x10411a8b4481fb 0x3c33787a10976) (w 0x3f41ad80d50f3a 0x1c44176809f075a 0x944ae80eb081e 0x8406f84c9004e)))) (q (q (q (w 0xc74040402582ae 0xd9c19782ef08a2 0xda402b81091332 0x55c1e088dd075a) (w 0x9403c80eb0166 0x1672012c027081e 0x103c059836900ae 0x9403c80df01d6)) (q (w 0x2cc03d4025804e 0x1c7c2ce4079813e 0x9c207807900f7 0x1f40724079804a) (w 0x27c03c807b0046 0x94013840f0042 0x6141c1853e80f3 0x1e404f80230302))) (q (q (w 0x42438482748047 0x3843ce8a210752 0x6040c5818d031e 0x8404f80b30c92) (w 0x24ac1f5838d0726 0x13203dc027004a 0xfac1c683931442 0x17140f0404d9256)) (q (w 0x84444781b1055a 0x134276895d0a6a 0xfac1c98395070a 0x1ec06b81091256) (w 0x8438380790046 0x8e0128027081e 0x171430082c903d9 0x24ac1c983eb01f2)))))) (q (q (q (q (q (w 0x1c7c197804b072a 0xc07281091332 0x9c20780250046 0x27c1d680b30042) (w 0x144c2e4402382a6 0x9e1538550804b 0xf7404989f30779 0x18c17d848f0442)) (q (w 0x12e1b483ff0062 0x1140de83e516d9 0xb62026c66b01de 0x32c23f40798e2a) (w 0x8c4f1407b9022 0x24441aa407d8f32 0x203c16f82dd017e 0x35616887808103))) (q (q (w 0xa3c14b8a81103d 0x11d4344889505ae 0x37e0a887810196 0x20406f807d1021) (w 0x386065822081bf 0x39616b868105b1 0x3ae17082e313b1 0x3e617082df10fd)) (q (w 0x1692075c1cf01d5 0x2b1405482ef07de 0xd12054c4c30e66 0x3ac3fc40fd86fe) (w 0x54e27888e681d7 0x1045018a1d09ad 0xb8c16e8297103e 0x11414780df102e)))) (q (q (q (w 0x3040b0874081bf 0x1d8434888148183 0x1cc2d28b011412 0x204c07980f880e7) (w 0xb243fc807301e7 0xb243e540738f96 0x1fe432380f28317 0x99c03984c50316)) (q (w 0x1f2a039c7cb01aa 0x3843c040f385a2 0xb74039881101e6 0x62c075407385c2) (w 0x1ce040807301d7 0x1a1c3e5807b01a9 0x206039807d017e 0x1e04085815d0ec1))) (q (q (w 0xb8416f80f905ea 0x11fc060878081ab 0x204c323881100f6 0x2fc349868701aa) (w 0x3ac16487f90986 0x205413387cb00e6 0xb74040880f10fa 0x1ce05f891105be)) (q (w 0x20641f986c514c9 0x206c17182df00e6 0xb343f1407381be 0x115a039c7cb00e6) (w 0x1bb203dc34714e6 0xbac39e85870936 0x422040c7390986 0xbba060c0850356))))) (q (q (q (q (w 0x83412e836b0656 0x23b439c80850592 0x22da06ac0c10986 0x126c0f080df8792) (w 0x72c0bf83571256 0x16fc04083d281d7 0x1f241b580eb0012 0x1ce404282c9041a)) (q (w 0x35406084c311da 0x130c14284868103 0xa1439e40d5810a 0x3ae04080850986) (w 0x354075803f07a5 0xfe0048081010a 0x7ac12481950b59 0x30426182c702fe))) (q (q (w 0xfc04280810352 0x143452781fc81ab 0x21406a81cb0986 0x9240bf40d58e72) (w 0x24ac1ab40eb8e7a 0x3ac06a87c906d6 0x2140608081007e 0x172437d403f8986)) (q (w 0xdac1778ad904f6 0xca437d40818986 0x8241e980810b7e 0xc9c18583570012) (w 0xdac3e482ef0612 0x1712040c03f0986 0x21604085a3109a 0xa40bf835107e1)))) (q (q (q (w 0x15740c8869f0a3a 0xc18b40c18986 0xf04060839306ae 0xdac3e486a50792) (w 0x130c04082eb007e 0x2a6409d40d5810a 0x1cf451f8b630a16 0x35426185890102)) (q (w 0x23542df40eb810a 0x105434f851d0512 0x3ac2ae80c10322 0xfc1b587c90d4a) (w 0x130c040873d05d6 0xd5a040c0d5010a 0x1f2404080090702 0x206261803f06d6))) (q (q (w 0x216261892b0c81 0x214176838103d1 0xfe01f84c30ea6 0xe4c32882bb04b9) (w 0xbac176873d0f82 0x20401f85330986 0x21434e803e810b 0xba451587c08183)) (q (w 0x214040803f0a66 0x44c0a4403f8182 0x22bc32c408180c2 0x3062598146810b) (w 0x35626b827d0b01 0xae0d3834d0055 0x51a075c3bf05dd 0x54c2c540f394b6))))))) (q (q (q (q (q (q (w 0x42e58c82ee81f3 0x241e783070df5 0x1f3c43a413b8986 0x22e408541538fe6) (w 0x6040f381088217 0x42c1b58adf0276 0xb043eb413b8986 0x4ec261810b0696)) (q (w 0x6bc0c887a48277 0x121c45a8245041a 0xf3c3dc88a703c6 0xdac56f813b0302) (w 0x1d6a085c4c30216 0x5c181413b82d6 0x8842108031021e 0xecc114836907fe))) (q (q (w 0x10f4388415d80e6 0x6e416a418b85d6 0x6362a48547118e 0x141404881010239) (w 0xccc0a2895b0cc6 0x22ec294803b06ea 0x1eec42f8599031a 0x1cc12b801d0976)) (q (w 0x8c2068581105a 0x104420c83ad0166 0xa3c31484d70316 0x171418e84f1064e) (w 0x21b425d8a210b82 0x1544db86c310ce 0x238c44a80411406 0x190a00ec7910752)))) (q (q (q (w 0x58c38e410189f2 0x5f45b787b2823b 0x1594139414582ee 0x6fc5bb85148317) (w 0x6f42f7823103e6 0xffc21b8455008a 0x1e4442f87bb017e 0x63603987711012)) (q (w 0x20f40c7c0cb07fd 0x11413584368323 0x1fcc40481a787fe 0x4bc07f8109059a) (w 0x1632095c12b0f22 0x124404e812f903a 0xf44095845708be 0x115c07b8856813b))) (q (q (w 0x16320d4c3d10256 0x181c1168953158e 0x6ae06583790de2 0x291412281610559) (w 0x1e4440e858d0b8a 0x6a424187710356 0xf44095845708be 0x1fcc04e883d1012)) (q (w 0x1e44065860c813b 0x99c3df80448353 0xf44124812e8357 0x1fcc04e81aa825f) (w 0x115c22f812e813b 0x55c1e8809d0256 0x215c2128408813b 0x202451b8436825f))))) (q (q (q (q (w 0x1e4402f843e8357 0x20b4404877105a2 0x8642de41af8e5a 0xd844818685042a) (w 0x1e4442b80cb00be 0x1cb40d7815902ce 0x1fcc416885f0f76 0x1bc43b841af80e6)) (q (w 0x1e4411681650363 0x6bc0af87910196 0x94c3f98809045a 0x84084809d049e) (w 0x171443a41af907a 0x1fcc3a8822d06f6 0x93c12d883d035e 0x109411741b5813a))) (q (q (w 0xb3c05e41b990ae 0x115c22f81b90906 0x67c05f869b0bde 0x6d40d780a50256) (w 0x140048263082a 0x6742f14005814a 0x32c54482770dc6 0x1e442fd80bd80e6)) (q (w 0x17ac084857d05a2 0x1040eb81d5136e 0x219c22484bb00aa 0x202411687bb0112) (w 0x20f404e89f510da 0x4ac052845d065e 0x215c5cc81a8836b 0x20f45808483038e)))) (q (q (q (w 0x6c60d887908353 0x32c22b88090352 0x20f401087f30f22 0x8b40da810905a2) (w 0x4ac00289f50992 0x16380809d014a 0x219a052ca370319 0x11341b241a989d6)) (q (w 0x66419581a8836b 0xbc42c082770976 0x10411089b70bd6 0x20f41d680cb00aa) (w 0x21b41688791079a 0x274095863d0992 0xf1c1a182ef0bf6 0x8d416488088353))) (q (q (w 0x15c0d482cd0fe6 0x15c0da8459013a 0x1fcc06583690256 0x20f41688791059a) (w 0x1520d4c109079a 0x541b441b59242 0x141402085eb04ee 0x1eec14982910bc2)) (q (w 0x1cc404879110be 0x21b40ea823504fe 0xacc158880913ea 0x27411a80b3036a) (w 0x202409581a902a2 0x6e605d827e836b 0x2740028261049d 0x6e614a81b88397)))))) (q (q (q (q (q (w 0x6d405380ad0ea2 0x5443c88809013a 0x4ac0d482670396 0x2740448151014a) (w 0x6a601087f2814f 0x29e08482c9014e 0x4bc0d58a5f0b55 0x9840e58ba7035e)) (q (w 0x55c053822d000a 0x12ec4364005813a 0x20240b381b0825f 0x17c23441ab82ae) (w 0x8d441681690e5a 0x6ac3a8824b0fe6 0x843f982350196 0x2740ab8809014e))) (q (q (w 0x7720d5c83d0f22 0x1a3c0d082fb0806 0x10242f185e50c3a 0xffc1b4811100c6) (w 0x6ec03980bf1222 0x1044ee85eb04ee 0x20b442f87bb0112 0x8d405381ab10ae)) (q (w 0x32c04e81571012 0x2d7a0d5c791107a 0x6ac0d441af8d8e 0x2406e84148353) (w 0x230a06ec1a9079a 0x1fcc3c887510176 0x1f4c05680a48357 0x4ac04480dd0356)))) (q (q (q (w 0x1404e81571012 0xafa002c1a9079a 0x6f410a84091342 0x1cb442f87bb10ae) (w 0x57c3b8816100e6 0x296148829302b2 0x294056c9631079 0x33c0cf869b008a)) (q (w 0x2960028603000a 0x2b2002c2cf0009 0x1446180b307ce 0x2740ab8809014a) (w 0x119447782d6800b 0x29606885f6813b 0x1abc0cb40ad907a 0x1d4401087f302ae))) (q (q (w 0x5443c8800502ce 0x1abc11a818a819f 0xb240c640dd9012 0x33c4e880890212) (w 0x2260a88791000a 0x424166818f0fe5 0x1e4406789d1015a 0x2b6044800502a2)) (q (w 0xffa095c0cb0181 0x2b401087f308c2 0x33c002879113a2 0x1efc09540ad82a2) (w 0x6443f940cf8fe6 0x4ae0a887910042 0x1052042c085028d 0x119424e414781a2))))) (q (q (q (q (w 0x1e4442584150166 0xf3c056885702a2 0x107a056c0050256 0x1cc000412b80e6) (w 0x57e03985e28003 0xb9a0c5c0730bc9 0x1cc4ad418d80e6 0x6460398662831f)) (q (w 0x17620cbc0730c2d 0x1cc2ee41a980e6 0x6c603983f68357 0x1f620dac0730a1d) (w 0x1cc5b441cb80e6 0x75e0398b70839f 0x1412061c0730185 0x1cc11f41d980e6))) (q (q (w 0x78e039883483c3 0x1a320f3c0730859 0x1cc36941e980e6 0x7b603985ca83d7) (w 0x1920fac0730d1d 0x1cc420406580e6 0x8a603988968413 0xc12115c0730631)) (q (w 0x1cc02e422f80e6 0x8fe03984a480bb 0x1a5209bc073026d 0x1cc025424580e6) (w 0x1ce09f81068097 0x1fc2083c10508a9 0x8c411c877d09fa 0x6dc21b825102f6)))) (q (q (q (w 0xc0cc81b3117e 0x131c02185bb05e2 0x11c16480ff1332 0x1d41a78a050042) (w 0x15b410841b7825a 0x64c0ca81b30aba 0x125429e8205049a 0x191c504836d098a)) (q (w 0x11c09381b71156 0xb2444180090006 0x8403a834f140a 0xb5c10e89a68327) (w 0xea444a8195837a 0xd3c0c983648367 0x6cc067419380ea 0x2c1238206836f))) (q (q (w 0x202c0db81a30552 0x1324016855702da 0x24ac1c38453078a 0x220c1c983951412) (w 0x64c2ed80210032 0x3fc1a7800300ea 0x4b401e8131008e 0x138c2dd400b824e)) (q (w 0xf635a85c1005b 0xf4240802d0fbd 0x16a016c0470012 0xb6016803d878a) (w 0x156202dc1d10fe5 0x202c02d80cb0926 0x23741b68453075a 0xbc4441802d05de))))))))) (q (q (q (q (q (q (q (q (w 0x176c01080191332 0xd3c00180750326 0x114a016c12d01fe 0xf402dc7431162) (w 0x176c4cc802d15ea 0xd3c00180750326 0xf62458788805b 0x2c096839702e1)) (q (w 0x126401e4131824e 0x17a4060878e807b 0xf44a78b9901de 0x1c843ca403d8032) (w 0x3bc3f8416d8e1a 0xf40b680cf0196 0x10143f5403d8032 0x3840b6c7f10eba))) (q (q (w 0x114c1d68053019e 0xb4098803d08be 0xd3c4cc82f10016 0x3fc01081930032) (w 0x1572005c127025a 0xdbc108856d03f6 0x10c29e87c909ca 0x1d42ed89990016)) (q (w 0x64c0018047069e 0xe1a7807506ca 0x2e3f887cf10e1 0x127a001c0030211) (w 0x2df4595402d894e 0x297400181850006 0x10e1e58456807b 0x78a023c40303e9)))) (q (q (q (w 0x1d631f82fb039a 0xaca067c3390601 0xffa070c2b1006e 0xb62096c43704d6) (w 0x278c1ce41318556 0x8d406e87a90166 0x1bf206ec6af1012 0x6a42f041718066)) (q (w 0x68e26185be8327 0x6de15a891f0c61 0x1fca07ec2fb01f9 0xc8c2a941d18bbe) (w 0x279c47d87ce83f7 0xc541af81dc840b 0x422103c0bf1222 0x6a409b4211844a))) (q (q (w 0xd5418a8017063e 0x896040810f0882 0x18c066c1ab0199 0x6ae040844f0e06) (w 0x29d20e1c1c30ee1 0x73c0c442478692 0x92e5d182508493 0x1042044c0890d51)) (q (w 0x1c4084424d8046 0x93e2f3819080e3 0x28e1ff83af0145 0xa2a129c0cb0035) (w 0x96e239825783ea 0x183212ec18b03e9 0x18c0e5426181fe 0x9ee17586c084e7))))) (q (q (q (q (w 0x262042c1150109 0x38a04cc015002e 0x6c201bc0370072 0x211a0d8c0c50802) (w 0x2da13ec7ab0096 0xdc0a440b78332 0x123c2048824806f 0xa142048852850b)) (q (w 0x63e33e818e850b 0x6860d0815f0c39 0x7e2144c8a31085 0x238c0a580c90352) (w 0x43408886a7112a 0xe6c38d88910516 0x7e63f2879b0fda 0xafa153c0cb0c15))) (q (q (w 0x62a09bc1a9026e 0x112c0fa80c50192 0x116a154c40902ba 0x11c07342ab88be) (w 0x74441f40478362 0x1ae20e8c055136e 0x1a5c39142ad8352 0x67c32580e48567)) (q (w 0x1fa2072c0551242 0x1d7215ac7f105e6 0xade46687e91296 0x123215dc8cd0eb9) (w 0x1f8441d82a9006a 0x2ecc05f86930fd6 0xd61d98055136e 0x32c2ac815d0511)))) (q (q (q (w 0x26dc41b8bb3006a 0xecc05f80550bde 0x156433d40358032 0xa26026885482bb) (w 0xaa63d7885110ae 0x1fda15ec04d1091 0xe743f0894f03f2 0x127c43d839e83f3)) (q (w 0xe7405f85ef03f2 0x20341bb87948583 0xb061608052858b 0x1e6c3f8804d0fe5) (w 0x1243f242c78fda 0x1bcc41840498196 0xe6c1b442c981ce 0x6c60d881f4859f))) (q (q (w 0x130410384091222 0x32c3cd87ed0736 0x12fc0c586ac840f 0x1d7423387e885a3) (w 0x1f3c3f542d58fd6 0xb34350885b05b7 0xb7608483a9112a 0x22543e780210fd1)) (q (w 0xb7416fc84f0752 0xb860b5871c85bb 0x2cf2171c77b0089 0x1544a982e302ce) (w 0x1fda173c2dd101a 0x1fb43fa42eb93ce 0x11411881bf05e7 0x80c0de824b0f8a)))))) (q (q (q (q (q (w 0x233217ac0551242 0xa8406643018b22 0x5ec11c851f056a 0x80c17a824b008a) (w 0x18c030801b0602 0x4fc02a8921091a 0x248408482cd05d6 0xb74173811500aa)) (q (w 0x277403181e08407 0x1f84230836907fe 0x1d7c0b3877b059a 0x1544b783ed0fb6) (w 0x17bc04083a9112a 0x424403880d017e 0xad616e8203007e 0xb9e1cd816b0619))) (q (q (w 0xeec06583ed0575 0x23c1ef80010cfe 0x2c19a8585095a 0x12340318109059a) (w 0x20415a81150036 0x1b0c2f788950e26 0x15405f83a912de 0x80e16e8203007e)) (q (w 0xb7a15ac1670e8d 0x42c1ce42038406 0xe7215dc0b30196 0x1f3c3f242dd80fa) (w 0x19a420942f59062 0x59c09e4301901a 0x53419f8b090ebe 0xe7401a83b3056e)))) (q (q (q (w 0x1a1c44a82f500fa 0x2fc1d4896f0bde 0x80c269802100aa 0x845c28044827b) (w 0x80e03e814d8406 0xe74400846504c9 0x5343f08393101a 0x1d9403742658042)) (q (w 0x60c57a83c90486 0x130c59b84dd150a 0x60e1fd885a80df 0x20e2121c3fb0fd5) (w 0x60c12182970196 0x1d7423684468307 0x4fc12987f1119a 0x994010839d0306))) (q (q (w 0x4f40a6820300de 0xb7c010813f05a6 0x4f6350880080df 0x1fda0c1c0c30bc1) (w 0x216a101c11504a2 0x45435087eb040a 0x840948021027a 0x11840b484a084a7)) (q (w 0x169c2f7871d02d6 0x1f843348809017e 0x45410287f284cb 0x1bc129802104ca) (w 0x5ac23082e6856f 0x123400d88950366 0x99410182b70752 0x80e03782530042))))) (q (q (q (q (w 0x2a9c2d384790ee5 0x18e401087e9052e 0x1ffc427884b0752 0x80e03782530406) (w 0x2e7a129c21d0625 0x1efc06e426580fa 0x84101806f0fe6 0x134c03e803481bb)) (q (w 0xade010820306e6 0xb72132c2651181 0x213c42182df90f6 0x6ca15bc203056e) (w 0x8410180dd072a 0x32c16e40dd856e 0x255c02242038036 0xb763e787e0856f))) (q (q (w 0xb9e1d48895101a 0x37401f82650299 0x2140858b9884cb 0x1fcc2df82bb0046) (w 0x53403780ad10ae 0x374261803f0042 0x6a037c265022a 0x37401087f70576)) (q (w 0x5944d3408584ca 0xa5c0cf82d504a6 0x8401f89570eb6 0x1be06e808500de) (w 0x2b63f5894f0811 0x8b445a889b01f1 0x2c243d481990c12 0x130c05682bb03ca)))) (q (q (q (w 0x1f4037839d022a 0x37401f8265010a 0xb9a037c021029a 0x80c3fb40858042) (w 0x6c06281e8815b 0xa7c3f6879b0fe2 0x11408a8297053a 0x214056807d073a)) (q (w 0x1be010814d00de 0x4a2056c87b0739 0xafa037c02100de 0x79c14540dd88e6) (w 0x3e606e829b0bce 0x4a63af8477085d 0x1f6c21786b10ba1 0x79625e8ab4829b))) (q (q (w 0x18144a9864b0299 0x19a45c8414d8c0e 0x14040e786bc8407 0x84101880084cb) (w 0x30e061805c8407 0xa4432285e10bde 0xa2e10c82150d02 0x76e0ed815f0c45)) (q (w 0xa2c13f88fd018e 0x8541628111021a 0x1fdc398839f046a 0xa2e09f88630f86) (w 0xea405f88e3119d 0x165c4d58270858b 0xb1416042718c3a 0x2ce43ce42c1827e))))))) (q (q (q (q (q (q (w 0x105418583cd1602 0x1d740fc841915be 0x53425185150166 0x1e6c38d82150432) (w 0x842af851f00de 0x9c20fcc5950406 0xc8c0bc81f3039e 0x104c4d284cd0382)) (q (w 0x8d414b88e911fa 0xa2c269859503f2 0x147c0108203037a 0x8140a0827e83f3) (w 0xa2c0fc839b052e 0x147c0108203037a 0x9c607287e483f3 0x8428f81f9104e))) (q (q (w 0x254c12241f98406 0x91632683e30646 0x10fc20989a511d2 0x17c2ca82350f9e) (w 0x209439287eb12ae 0x80c0fc885110b6 0x7e6010806f087a 0x23a421881c104c9)) (q (w 0x7062ca8413134a 0x73c03182f70689 0x160425e86ab02be 0x115c22c83ad065e) (w 0x242c15f851f08be 0x444086867311ae 0x4c4325865301fe 0x392098c23505b2)))) (q (q (q (w 0x9963fb88630a3e 0x108c355867f03c9 0x11bc04381cf031a 0x242c4e180dd16ea) (w 0x194c46b89531136 0x1fb4325864d0c9e 0x7dc1be40878b2a 0xb6416b81bf043e)) (q (w 0x1e6c2ca80870fb6 0x147c21e84d30fda 0x2ce403d8a74810f 0x13340c581d680f7) (w 0x4340bc80c70862 0x104c47489a50222 0x165410288fd04fe 0x9940438235052e))) (q (q (w 0x840fc8083010a 0x145a043c06f0abe 0x31c36e843108e6 0x235c20989a50222) (w 0x192c11a820504fe 0xbd43f28b8504be 0x99404388270f46 0x912043c021010a)) (q (w 0x104c47489a5020a 0x255c2ca82050f9e 0x21c428885b0fd6 0x1bc21e8021010a) (w 0x192c5d781d6810f 0x67c0ee84310b6a 0x203440488010812 0x63604388030f3e))))) (q (q (q (q (w 0x79643180e50fed 0x1fcc3df81c10261 0x147c0f287bb10be 0x16cc3cd82288263) (w 0x192c37c82d7052e 0x10240cf84310856 0x840f281310383 0x21c037851f09a6)) (q (w 0xb341384087831a 0x147c04388270212 0x8416d4087831a 0x4c642d819f0c96) (w 0x3740fa4087810e 0xffc031869b0396 0x6361b48409033e 0x12443d88630f86))) (q (q (w 0x1bc054839d0042 0x7aa054c203010e 0x85c10d806100c6 0x21d40fcc1bd06d2) (w 0x91643187c30fee 0x191c1ce804910f6 0x130c03780a90042 0x2a60988203010e)) (q (w 0x209401086470159 0x21c26180a91062 0x32c13f408780de 0xb2098c39d0153) (w 0x1dd458083e900ae 0x1f41ce80cb035e 0x424528803d08be 0x20343fb885b046a)))) (q (q (q (w 0x23641ce4203869a 0x42212fc45f00fa 0x9c601e826594a2 0x4c212fc34d04be) (w 0x20043f5895700fa 0x21c010820304be 0x2844fa413180de 0xc84542818107a2)) (q (w 0xc09884c30f92 0x21e0378087069a 0xc3c47581670265 0x115c56a84150d7e) (w 0x1a6451582ed077e 0x1bc42bb87548263 0x1fdc06582350372 0x2a2099c39d101a))) (q (q (w 0x5320dcc75d0f0a 0x52426a82150432 0x16541d2839b0e36 0x6e408282050f36) (w 0x4cc04288d30abe 0x21c28f8131073a 0x4c6010813f00de 0x112099c1e51019)) (q (w 0x4ee3f981b30276 0x4ea0a6c23703c5 0x8409881330cee 0x68a098c0870a3e) (w 0x130c37283c50142 0xffa099ca2b0143 0x91433b875d020a 0x4ec33b88cc8277)))))) (q (q (q (q (q (w 0x12409982e7048a 0x842618647073a 0x4ce043806f0262 0x1a0c5aa80b70595) (w 0x2e1417a864b125e 0x1bec1d681330fca 0x191c1ce80490142 0x1bc09884c30042)) (q (w 0xd344928270816f 0x21e0378087016e 0x2de40681291001 0x1e14082842f05d5) (w 0x2dc1d480450be2 0x42205bc02108be 0x4a6264850911fe 0x632098cb9f0601))) (q (q (w 0x1fdc42d81338196 0xb6a09dc8630f86 0x1a6c17a813b0de6 0xe74098819f0c96) (w 0x21c26486c90252 0xc2c2cf81088253 0x216c33288568263 0x4c41ce82c910aa)) (q (w 0x13240cf869b0df2 0x39c332885a8263 0x1be417a81530016 0x4c40cf864b0d36) (w 0x1bc05b8b010252 0x3aa05bc45f010e 0x3ae0938457048e 0x1fdc3ba8235113d)))) (q (q (q (w 0x20c1604127901a 0x6fc14881d5043e 0x8d40de82d70816 0x1f0c40687f710b6) (w 0x2c17a855f10c6 0x84043819f0c96 0x1e6c14f821e8107 0xb5c3ed86250fda)) (q (w 0x192c16285950f9e 0x20c0de819f0df2 0x192c2af82f50016 0x4a60438021033e) (w 0xe74041887b05b5 0x840cf864b0252 0xc2c07586cc8107 0xa1c20a8419079a))) (q (q (w 0x7e405980cb073a 0x1fdc43a8109024e 0x218c3e18831101a 0x49e1d485f10992) (w 0x4a60cf864b05b9 0x67c32587cf0fe5 0x133426785628263 0xb6c0e081308347)) (q (w 0x840cf864b024e 0x2dc043806f0106 0x2a64ab80a88107 0x2a14059841b0d99) (w 0x25740cc85b704ee 0xac205bc7f70006 0x5414981eb03aa 0x156424f8a890222))))) (q (q (q (q (w 0x17c405b839d054e 0xea411a85ef0bd6 0x843fb80bf0082 0x218c3e1880d10e2) (w 0x2de04384c900de 0x1faa093c17b0815 0x1f41ce82df0152 0xea444a802105ba)) (q (w 0x105a041c083016e 0xb5a054c831073e 0x67c3258105025a 0x2a40b28868816f) (w 0x1dd40cf864b0796 0x4ec1ce40a9816e 0x2034041806f0152 0x20c401087f710b6))) (q (q (w 0x6d431285e68153 0x774239825b0263 0xa443068421083a 0x1a6c37c80ff0526) (w 0x32c0cf83ff008a 0x218c03e839d0277 0x1fdc04388710f86 0x216c01080a900de)) (q (w 0x1b2c01740a98106 0x6d6063814a8367 0x1bc0d980ad0151 0x20e01080a90106) (w 0xada054c4910739 0xffa041c0210106 0x9cc1ff40ad84c2 0x2dc1cd41b386d2)))) (q (q (q (w 0x1d6c3c2851502d6 0x2fc02285ef0cd2 0x1fea0dcc0210106 0xda41ff879f029a) (w 0x118409a827f13ba 0x6e446681670eb6 0x84041806f087a 0x2b9c0a78a2a826b)) (q (w 0x1bc09a8083010e 0x95404681e880df 0xde43f6879b026b 0x6fc08280b7113e) (w 0x17bc02281bd0f0a 0x5361d485f1017e 0x53446686770501 0x192c0a9800b010a))) (q (q (w 0x20c043806f033e 0x10c1ce406f8042 0x1bc1c980828087 0x23340a687f080df) (w 0x8404380830fc2 0x1efc14b82808107 0x20c0dcc045029f 0x1be043802100de)) (q (w 0x1fda041c6d10211 0x21142f041c18042 0x522101c11503b2 0x1f3c3f7420580c2) (w 0x174210cc19f0c96 0xa7c31942458c66 0xb5c3ed85d10f36 0x6f42ca87cf01ba)))))))) (q (q (q (q (q (q (w 0x157c042802103ca 0x67c37c869b0c96 0xa7c2b541e58a3e 0x6f43ed85d30ba2) (w 0x1ebc42d859505ae 0x67c32586f903ca 0x17820f2c55f0a3e 0x8a42dc424783b2)) (q (w 0x1ba437c842b0862 0x13cc2ca819f0852 0x1e7c4068809100a 0x218c07281c084bf) (w 0x211407287e88383 0x1e6c218822884c3 0x11bc3df82970852 0x56c02282190df2))) (q (q (w 0x7040108595033e 0x79428f806f04be 0x23a416687ea8383 0x215c2ca84f30212) (w 0x7940e0885b10a6 0x73c0ee41c180de 0x1f3c11d41cf8c5a 0x4042be8095039e)) (q (w 0x1ba450186df0fb6 0x10340cf8041112a 0x201443783a90b2a 0x14aa0e7c803101a) (w 0x87a0f2c1d50a92 0xa4408885e10186 0x42416687f705d6 0x17c436181bf03ca)))) (q (q (q (w 0x1540de80450bde 0x21c405f84bb0752 0x157c43187c310d6 0x73e03781c1039e) (w 0x11cc14e829f0489 0x6f40ad80450df2 0x93a114c7b7033e 0x1fbc3f6879b0202)) (q (w 0xa7414f862510e6 0x280c239846f052e 0x11411486e90df2 0x16540cf804102b6) (w 0x7042af81cf0042 0x29dc0eb41cf80de 0x8a612c854303af 0x21ac438887513f2))) (q (q (w 0x1be436788630f86 0x1edc1174245833e 0x12ec080422f90da 0x8bc2ba8867118e) (w 0x1744239846f03ee 0x9142ca87db02b6 0x280c0de82d7037e 0x10432586e90df2)) (q (w 0x70403781cf033e 0x19741ef824e82b7 0x1f6c0808625037e 0x280c3618045085e) (w 0x103432586e90df2 0x67c0208055037a 0x214442d88530b2a 0x56c2d088550f5e))))) (q (q (q (q (w 0x14aa0adc06f0382 0x5220e0c1d503ee 0x2d4115815f00b2 0x178410f805d0172) (w 0x874170405d8312 0x41c0b88514816b 0x76a05cc0bf0bde 0x7cc01980130472)) (q (w 0xde428a889f02f2 0x17c405f85ef020e 0x85402e415f8752 0x1d5446f81690e62) (w 0x6fc0af877502ce 0x1f0c40681bd05ae 0x67c325855f10c6 0x18ca0b8c0bf0bde))) (q (q (w 0x10bc2e8829f08f6 0x59c3af8045037a 0x1be42af879f05c6 0x147c0b887db0b2a) (w 0x73e0cf864b02b6 0x15c42a784f11101 0x15040fb83630eda 0x84c0df815f0542)) (q (w 0x6f416b842f0ba2 0x5c42ca87db039e 0x10432586f91406 0x56c2af806f033e) (w 0xa6c02e41718a3e 0x12bc382405d837e 0x5343ba8267020a 0x70402e875502ce)))) (q (q (q (w 0x17bc32585f10d86 0xea402a8045037e 0x6f405f819f0976 0x1f0c435880d10e2) (w 0x157c0ad806f10c6 0x152430a405d82e2 0xa7c11d862b0ba2 0x1143cf8803052e)) (q (w 0x1b7c3ed857d012a 0x104206864b0df2 0x1654403886f033e 0x40407a8190812b) (w 0x7c25d85e7073a 0x1ba43a787370e9a 0x3d60208a03033e 0x5320e7c7b70a9d))) (q (q (w 0x3d40e781670042 0x1744267836303ee 0x1be40df829d0542 0x67c0de8045085e) (w 0x17404a85950abe 0x176037815b02e2 0x147c0af81690385 0x20340de86970e62)) (q (w 0x1b6426b409590ea 0x19742cc819109ea 0x12ec077866b04b2 0x1b1404a88710a86) (w 0xfcc0de89951196 0x218c3e1886b10ea 0x1b740cc8282812b 0x105417883ad12fe)))))) (q (q (q (q (w 0x4ac1ce80d91476 0xa7c2a5854d0312 0x1f6c14786690ef6 0x280c36f85b906fa) (w 0x104279864b0dd2 0x20144048429033e 0x3662ca88030f3e 0x57c0e180211199)) (q (w 0x6f404a8045052e 0x4041ef88c681df 0x150c43384bb081a 0x17441b181f701de) (w 0x1be450181bf053a 0x6f4022842f0dd2 0x3642ca819f0082 0x1bc02e815b012a))) (q (q (w 0x23411881e880bb 0x20a04ac3ff086e 0x89407340838426 0x3f40a0804a81b3) (w 0x2cc06580a881df 0x86c10b81ea8153 0x169207ac1bd00c2 0x1fda07ec0e708be)) (q (w 0x4540108101834e 0x20ea095c80d109e 0x5060cf864b0f9e 0x1f3c22a829f05e5) (w 0x18409481bd05ae 0x67c32587db0a3e 0x17bc09581410292 0x4f2094c021017e)))) (q (q (q (w 0x4f605987ff1152 0x1e6c04680330199 0x1f3c21b84550542 0x4a417a813d05ae) (w 0x5041ff81490026 0x67c05f864b0bde 0x4ac02e83f50042 0x44c0ce81e0819b)) (q (w 0x19a42ac8b551512 0x1bc40287ff0fc2 0x31411e411380ba 0x1fb41ff843708aa) (w 0xb5c3e7829f1076 0x1f6c0108113037a 0x10432585ef0bd6 0x3341ce819f017e))) (q (q (w 0x28a066c05d0256 0x4543e840a388ca 0x6ac3f441299076 0x234019801300ca) (w 0x11540a4812d02f6 0x4a427f83ff086e 0x21416b875b01da 0x2c05f85ef07ea)) (w 0x84066819f0c96 0x67 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,131956093378672),(3,1121528813869998255),(5,1441288235905368170),(6,981883686357368922),(7,1053922586415644778),(12,14362787926),(13,50031738740758),(14,5050924178592620490187385294708848),(15,123709487775768),(16,183),(17,14161666199),(18,136905372401833),(19,132506923581645),(21,1080993118353580239),(22,3579082729297818148878),(23,986406528108871734),(25,1117012568785240095),(26,37222805977165799085346668970703962143),(27,10552019549200142417931),(30,8670960626971927199878),(31,1058472921126355058),(32,420),(33,8117553783015513931862),(34,56),(35,479173069921986524428723163093932255207447),(36,4766908536861892264854642502131735),(37,282281462117727569246540783638),(38,4427732050177401061410),(39,1860104848905854993),(40,916146359274931756155043266610),(41,136351656951838),(42,416),(45,9187564043225844498547),(46,136351925035039),(50,23575307942155871548686342),(51,1080963973106810928),(52,932325396946477086),(54,9187564043226314358990),(55,136354945515551),(56,13892722831),(57,981886983817388059),(58,3813583975953095399874167421898407295639011343),(59,1013409982387240976),(60,1441283832758272030),(61,581898317464849825274986209434),(62,15503909071),(63,8120623152),(64,1288079526508879883),(65,91268994965547),(66,16644522042),(67,1117021915707818015),(68,8855450541172038983792),(71,50032745373715),(74,284758551490926703669661655066),(75,436899195593678870),(76,517972787932028935),(78,6510305336),(80,71032915284526946693070962),(81,968327252305764378),(82,118207768846450),(83,1080984320984899696),(84,8080511636491328544791),(85,1080992564033462302),(86,8080110801832988893206),(87,9003002017000365203609),(88,1008919579853389968),(90,8301872586820212441137),(91,32439284260893),(92,262473513650940996078272765981),(94,421969577030705656456758333513648002187274),(95,428),(96,30788406165526),(97,963203790937091817228520792074),(102,1117021914835402783),(103,13355924648407215857675),(106,7505377983404543734616880419979314),(108,479173073694522140766168832452562491007003),(109,4462672395527901296954936875171954),(110,23623114829),(111,1121520566324584562),(112,172627285393419),(113,58830449360938),(114,517972237975248951),(115,193520556802127),(116,83572548313112),(117,8117553798961519894667),(119,2312449737668424247289652533518363),(120,6862904954079951667249),(121,265735469839630358),(122,2292159897098957734867316431249414),(123,1810529),(124,871540014381323158928704684057),(125,9187559539076595515507),(126,106394143082208534408732751),(128,9150404781666776375322),(129,9187564043224904753297),(131,32438411845661),(132,174),(133,1058472920454709362),(137,51513386219896287258489884524501434399),(139,1080992568462647392),(140,108202661326179745518772275),(142,1013412181410529296),(144,707150362641645626),(145,8080493645739030790198),(146,62678270173213),(147,3959767075),(148,792356586587077668671844507675),(150,265743717787492378),(151,8855491060922825105507),(152,4561019642237964655326467752102384205079838754),(153,247617327518290995372620005407),(154,17780452830677768677483253257461776407),(155,7139655797813053822638450978930694),(156,120410952753266),(157,36390050556047181633719697690964803615),(161,1666466566462398514),(162,1612415116274950179),(163,118211594100883),(164,157232243359758),(165,157232243326990),(166,9150404801461207130143),(167,74962256307206969016918071),(168,159),(169,1441288236308021360),(170,123157516845110),(171,187),(174,57494912166266088324436146942078345242),(182,8634085132878629183542),(185,8670987621623938113618),(186,80273610948643),(191,91819019944070),(192,94018043199622),(193,2028377149487147582856308617043978),(194,124804368777350),(195,1085496717511073962),(196,14905419600110310195234),(197,1841990940500246534),(198,247617327518290995371210694678),(199,1526775254897754184),(200,1837523629186318408),(201,247603725516224686323537100806),(202,1441288232415395953),(203,1769969634775760968),(205,123159933337630),(207,413),(208,30829084315358019092299782),(209,24696987749),(210,1121524415823773900),(212,1751918947952836614),(214,136129065503743931046839593349617379590150),(215,3578934090167539179542),(216,55497297305167872291715833301148360727),(217,15089792469102850465814),(218,1288059732078215175),(219,34760011924705550136590362),(220,9150666053125850710071),(222,48),(224,13355924648405873598509),(226,8523391177982414659698),(227,1121523315976560841),(228,136904701657257),(229,15089702383366206349318),(230,12618090908207934595091),(232,4868357730336064831845895062315120),(235,1010270297401725456251433525341),(236,14351832620417824284678),(238,794716),(241,1825612476385536330874805383479311),(242,1630361895557357613),(243,15052993577442018426905),(245,16616546745664767841152857628687286278),(246,297135835857889432578000748568),(247,1080987616298270744),(250,15052993577442018517068),(252,279804674938837614119545462806),(253,297137347494792792734781767714),(254,9187537018878160076914),(255,1035949424760234190),(256,16174973073),(257,4421711386238358975924283461820422),(258,1288072926217846795),(259,510086307623468329112151777303),(260,123323420558933362234089501),(264,16174686353),(268,126456051998822),(271,277328793864097631546246447120),(272,47834259308566),(273,75264524642109967228846195),(276,7464206540935259366338525558874146),(286,2312442299146564760276648040136722),(287,6368924221388166768519781139169286),(288,1049465171444646094),(289,67706560923137462866722847),(291,2028387053007461865898507810070534),(292,247617327739620395210714185762),(293,8043492070648114012215),(294,118211393142935),(296,63225878470682),(297,1855549574514221073),(299,15054128486197920194636),(300,15089945617882889461794),(301,15054128486197920243799),(302,2028481147634597968354644743766022),(304,8043600134498578808891),(305,98416425255046),(306,127007486197895),(311,7584178280),(314,130872677099352133174812694),(316,9187564045424867795058),(317,8523382168583398826098),(318,569518308734706944349917405206),(322,8486511193478528688150),(323,1040455773166362759),(324,579423642659188438063504949282),(326,30225285546889652440727562),(332,1558361475721682970),(338,70726329902555008782991400),(339,93695994163116321102151711),(340,8855491120846745780320),(341,986399379404070995),(342,1625818158386462726),(345,119856432029786),(346,1013429773462618136),(347,136354475720800),(348,517976086736068650),(349,71032915135853724371771415),(350,579421829270459016119742840866),(351,23623114844),(353,1540279456911376406),(354,118202801840145),(355,8855491097757001596982),(359,7600878292668978028566),(360,34458297014635613919461382),(370,16643981342),(382,856757880895007686586643243027),(383,16711753843),(391,120960977133715),(406,72543814313632103021019278),(408,1504320483108708366),(411,9187559539075991535731),(414,12175256455500821782538),(416,100957481266341228218777670),(428,67707889516604968001536096),(434,986402131404865678),(436,2080555022),(437,129207784546474),(456,1810540),(462,14362820694),(464,1288072926217846801),(465,111829881547431942942285874),(468,432),(476,12470404365078758055954),(482,120410819158130),(485,120410953375858),(500,1058466322848489614),(508,136905372541043),(509,436899197472956447),(510,517946396431958042),(511,2080587798),(516,794712),(517,3959832618),(523,8080619713538147213326),(537,1121523862779265176),(539,3959832602),(545,616562451916671906465533198450),(546,62129588420650),(554,3959767066),(561,960749673774033640112840310822),(574,123313975794438577060413468),(579,124258908258418),(582,50031738740750),(584,120410952876146),(587,23623114843),(590,436899743470403606),(591,1288077325875011598),(593,1288072926217814033),(596,297140067983800887304455069730),(602,12212194965348715659298),(603,963870379506655255),(609,129208120270962),(610,15705358563),(611,15436898419),(612,15705333875),(620,1612345298024603689),(622,1058470171138973835),(628,891425031574052344718489354278),(635,1121528812528042168),(637,193520556793933),(639,6715096760428079038481),(641,13282196222757367775272),(656,9187564045425672847533),(657,9187564044875917033643),(658,108211921663782136115421222),(659,8670956121173276352647),(662,21475237929),(669,8670987641972487217325),(682,193520556769359),(684,1288077325875011610),(697,8265123247396108304406),(700,16711614581),(701,884828),(703,63779392602162),(705,7505070978810781986970028349177906),(711,1035946126091075698),(720,8634112177563386011744),(721,136905641074802),(728,12765664862997775466522),(737,1080993112984207494),(739,75264635327069211141005426),(742,127008761372807),(747,1085493969134739570),(749,8486466158039661658246),(752,14315123789751604543522),(757,3449143),(758,7584178224),(759,3514655),(760,3547451),(761,1035946125889749192),(762,4766908538978287230469930816168050),(764,136901345615986),(766,175925551767569),(767,3318043),(775,9187577553474702426318),(776,14499591230488700059682),(777,9187577559522016379086),(781,13577884630814263410718),(784,1010267275345448851108805279782),(791,6510305368),(794,9187577556224219463794),(796,3547447),(798,1058466322848104590),(803,8338914727845095194738),(810,1414180314733232159),(811,369),(813,3219787),(814,1630361895557636173),(815,9187577554025263587538),(816,202317723688977),(819,16711065657),(821,7785554027),(822,616564261504849560192244039702),(823,1035908187906162790),(826,13651694059682874056754),(828,1121528813869736050),(835,3514711),(840,794653),(841,3514715),(843,925713),(848,794715),(849,66499000698567076326113426),(852,1080944184179867760),(855,8855419042361449373723),(859,136904768651379),(863,990912328639283339),(864,8523382168583935721586),(865,3416427),(870,1116972981198831736),(872,792729752825872427),(874,70730646661362233630933022),(877,25503375468),(879,3449203),(880,75264155635162102235725938),(882,1017933926604423282),(883,202317723689064),(885,1121528813870399654),(890,1080993118353195178),(894,32040223802813787805122570),(901,837756952133451792),(902,1116992773749678110),(908,118211392749703),(919,66196141946249930454310970),(924,1058473471284658290),(929,1121528813870358643),(930,450585),(941,136351656902713),(950,1035951616198672408),(962,1116992773615460380),(969,8043708259925788049435),(974,819735405792378934),(976,837749804301860922),(984,120410953269362),(986,981902930159935603),(995,12214255646),(998,123616834470147793982201890),(999,21475827767),(1002,8670956121169920614514),(1005,21475827765),(1011,14316384944985584926754),(1022,777458384895053156020363075624),(1040,2040052),(1047,185),(1049,1013412181276311568),(1051,1666451723256750181),(1053,8043618185727237677083),(1068,1121528813870227632),(1072,7505070978810781734718419558088734),(1079,8634112156672665083962),(1081,8634112154473641828406),(1084,986406527370879090),(1085,8120967255),(1089,113813011112078),(1091,896341132625904374340834295882),(1092,1058466322848080019),(1093,136351656935452),(1100,8670987648570161209459),(1104,9187537021625127215218),(1109,990912328974811250),(1110,8486484160886587252763),(1112,1121528813870276723),(1113,1121528814004502732),(1117,517973337956999210),(1118,436897544447148054),(1120,123157785280570),(1124,100065222729782),(1126,123707273224246),(1128,1058466873409683663),(1133,85219869155383),(1134,14228775057),(1136,1121523315976626377),(1137,3547423),(1138,15089945614031377539106),(1157,3514721),(1160,3514703),(1164,1008886590141939808),(1165,3383643),(1179,1008892638462214160),(1190,108207347069405839422177310),(1218,1053962166686457949),(1219,1612398074918617126),(1221,8633787858466026315806),(1227,98967590625448),(1229,16108069036),(1238,990912328974876819),(1240,123159598186640),(1242,1116979576859156510),(1250,13651113095330338922551),(1253,129207784136843),(1254,1058466322848465038),(1261,118479157797546218477649944),(1262,30790016974870),(1269,13355960682153647882282),(1276,208914793455708),(1281,3449191),(1285,75264524669136513130995919),(1287,120410617782426),(1292,7600896314770914394139),(1296,1121530463741853896),(1301,16175079636),(1319,14228742344),(1321,53332421525578),(1322,3375152),(1326,120960977551507),(1330,1630365194696540234),(1334,208923920891996),(1338,986399382491603098),(1339,1657386792527913033),(1344,136905372786872),(1346,1040455772629491847),(1347,1080993118353596618),(1357,8486430102296889712670),(1361,1040418382992457758),(1363,11437499272096421175318),(1365,13208990287230585815110),(1371,8043744286519219970071),(1373,981870484633411611),(1378,1085496717980950733),(1386,14430126215),(1388,127008761258150),(1391,127008022642823),(1401,175929444204585),(1402,16174973135),(1406,2621625),(1408,121510733349021),(1409,136904768422005),(1410,136904767873081),(1412,10551947485560669921311),(1420,127008023060630),(1422,208928686153820),(1439,1121528814205984944),(1465,1058470171944280203),(1470,1058466873409659027),(1472,1080992567254687822),(1473,12470512453119216607250),(1478,6862891436128740794384),(1479,9150422813660022513722),(1480,6510018591),(1497,203417369329699),(1516,8486488680436583743688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b640687db0225 0x15643f488cd0485 0xe74076814d0252 0x17bc2f5800b0066) (w 0x67c05f80410c96 0x1f9a005c0cd0042 0x32422c81a908be 0x12c19780390116)) (q (w 0x1be4325843d01de 0x1742019c0ff033e 0x78a01cc4d1099e 0x22e4ee83690122) (w 0x124406b80d10d99 0x1f3c26287850faa 0x1140178647016e 0xada048c19f0c96))) (q (q (w 0x21c40a7813b0726 0x12c02b88310c7a 0x21ac3fb80cb093e 0x2fc2f7843d0f86) (w 0xe740cf86f90072 0x214022875b0122 0x174005806f0042 0x233443d82b6819b)) (q (w 0x41444580cd0f9e 0xe740cf864b01fe 0x214022875b0122 0x1bc02e800b0042) (w 0xa74046823c8017 0x4b421b845507fe 0x1be401c800b0202 0x6f40cf8045037e)))) (q (q (q (w 0x2e02e8021010a 0x1a8c0c381ff0929 0xf2c00488790faa 0x3fc02b863c8013) (w 0x2162ac849f00bb 0x10f402580210091 0x2364d886b68093 0x2c048c82f1501)) (q (w 0x123400980f4819b 0x3d206bc7eb03f2 0x35c42b40ed80c6 0x1ebc42888251086) (w 0x195c0d140d79002 0x202412887f281df 0x1a843ff41018d5e 0x105448d82988227))) (q (q (w 0xe7415f80b30d36 0x4541fd8465012e 0x31c14882028253 0x7e4022821b042e) (w 0x1eac3f48251037a 0x4ae08980ef0252 0x44c09581291045 0x33401080d70202)) (q (w 0xc8c373834081af 0x4a632d8197063e 0x6d2095c29315e5 0x1eac0fc413d80c6) (w 0x5063ff884b108a 0x16bc0a082bb0579 0x1fa442287ab0016 0x35c35088231096))))) (q (q (q (q (w 0xa220a0c021019a 0x215c3f5801b0576 0x20043d788511086 0x33406b80210282) (w 0x2c1206bc00b0b5e 0x9bc33582d709e2 0x53608a80a28283 0x3145d981ad0fc9)) (q (w 0x32c2d88409083a 0x4c1ce88370766 0x6c2468115029a 0x1a4c36f811304c2) (w 0x147c01080bf0082 0xb14100871c8027 0x53e3fd858f018b 0x32c17e825d0509))) (q (q (w 0x20409e814f073a 0x17bc343869309f6 0x1f840cf80bf0d36 0x200c3cf87ff0ff6) (w 0x1a84162872282b7 0x9f20afc58f0402 0x57c1ce83fb156e 0x5c6051839c82bf)) (q (w 0x1e4c3f2801b0196 0x4fc0ad815f1046 0x4e009802101ae 0xcc200dc3fb0739) (w 0x24440598ab701ea 0x212c05f81f9018e 0x1eac42288230fd2 0x8400981130d42)))) (q (q (q (w 0x4540ae81708027 0x31e05f86930bde 0xeb4309415b8226 0xe741db80bc82bb) (w 0x1442c0859302ba 0x8d425d80cf0382 0x208c3f48849037a 0x44c0ad88470f56)) (q (w 0x1b0c02086df0bd6 0x352067c00b00aa 0x2adc06581ed09ea 0x12ec1f1865d0166) (w 0x77411a81f90176 0x1fa442582610812 0x211c3d588451046 0x1b0c0678113018e))) (q (q (w 0x10402a8a030dbe 0x8406b800b0b5e 0x2e0c52940bb8026 0xb0a063c3f50c5e) (w 0xe7417d80cb03ea 0x40c5867f018e 0x23c27d8081027a 0xcd434d85ef0d0e)) (q (w 0x1f84403819f017e 0x200c3cf88050ff6 0x400d814d0003 0x80c0f8800c8103) (w 0xa4c14885f9004a 0xb5c3a3828f025a 0x67c32587ab0e8a 0x208c05f85ef027a)))))) (q (q (q (q (q (w 0x3604087ff0fd2 0x44c00d814d0225 0x211415e884a8037 0x2ec006801b0f56) (w 0x35c00585af0026 0x24dc3b440138042 0xd6424680b700be 0x200441288430fd6)) (q (w 0x4e09f80210026 0x6e3a188b108ad 0x95a012ca8708b1 0x63406e80c90396) (w 0x9ea02fc7bb10be 0x11c204408185d2 0x200c40282fb0096 0x2fc488819f0d36))) (q (q (w 0x11e0208a03028a 0x822045c08b07fd 0x73403080750316 0x32c24f8559027a) (w 0x20143fd87e105f6 0x67c34d88030f3e 0x18605f86870bde 0x1d65ec80c50ff5)) (q (w 0x87a047c2010e35 0x12ec0f281bf0522 0x1c5c39581bd05ae 0x67c32587290e4e) (w 0x31642e80e48177 0x2b1404782010175 0xb14263855f05de 0x23e1fc8bd900ea)))) (q (q (q (w 0x8d416b86670af9 0x20ac41487e50976 0x1d41778ac5011e 0x67c32583f917b2) (w 0x1d626380410dbe 0x1be406580390319 0x8140c5408f833e 0x7d40e680c90396)) (q (w 0x102417d80dd031a 0x51404787ef0fda 0x1a1c2f7819f0d36 0x2ee0208a03017e) (w 0x102c02b81990105 0x8d424f82a7037a 0xe7403080bb0fca 0x17bc2f586c300ea))) (q (q (w 0x33405f804100aa 0x1d601080130016 0x2cc0cc83ad0cd9 0xc2c58c84ed0822) (w 0x13c52a40838a1a 0x79c4ed404f843a 0x22f411888e50c22 0x86c08281af0182)) (q (w 0x3d40e581488183 0x31e05f85ef027a 0x219c00e867510d9 0xc3c35f8184803b) (w 0x197c20a8ad507de 0x69435b40c9877e 0x1b4407940c98192 0x29d40c280ff00d6))))) (q (q (q (q (w 0x3043ae8b0101d6 0x84c10b80b3013e 0x137c03384190822 0xd1c35b84f109c2) (w 0x32417482ed06ba 0x1fcc3cd87ed0b5e 0x13c38d84c90fc2 0x5ba027c7e50fe6)) (q (w 0x26c06884571602 0x2dcc2e183cd082a 0xf343ce4067827e 0x2c0409180eb08ae) (w 0x2384143806702da 0x4c3f98109009e 0x13e005802100ea 0x4841ff80b315bd))) (q (q (w 0x117c041807b01fe 0x10f434880e70ebe 0x132425c819f0d36 0x164c1d6865e80d7) (w 0x1b7c11a857d0b02 0x1fea041c4b90082 0x140a035c08300d6 0x19c403826f0646)) (q (w 0xa1c09488e10d76 0x4ac073810908de 0x200c460880901ba 0x192c269843d0b5e) (w 0x24440cf86cf0d36 0x4c03a806b017e 0x1ea033c04f0016 0x20e3b88b0111b6)))) (q (q (q (w 0x238404180ef01c9 0x64a041c0b70a3e 0xa4c14881f3021a 0xb5c205825101c2) (w 0x192c3dd885f037a 0x4f41d485f1033e 0x27e11a80bf0bde 0x67c32581410189)) (q (w 0x5f422287b68183 0x30404f40cd82f2 0x13c03580670106 0x19e005801300ea) (w 0x20b4035c14101c9 0x192c03388270ff6 0x2c03a804f033e 0x63406e81b0809f))) (q (q (w 0x1fb43f0879b02aa 0x24440cf869b0fca 0x1f340fa4067817e 0x1a4406e81bd0116) (w 0x1a6c401879f1012 0x23a041c0cb033e 0x17ac04182a702ee 0x192045c4090082)) (q (w 0xa9c0868697002a 0x22c3fd87a3105a 0x19c24f85590062 0x2fc02085ef0bd6) (w 0x4c21e804f073a 0x1ea027c0750042 0x8c418e843701fe 0x3e43f882a30872))))))) (q (q (q (q (q (q (w 0x117c10b863b0d16 0x4a40df81410eba 0x7740de80dd08de 0x55402287f30d22) (w 0x1f943f687e10f36 0x1a6c325843d0b5e 0x2fc488819f0d9e 0x1d140f6407b87ea)) (q (w 0x2f6419b408f87c6 0x374073808f063a 0x1a6c2d788031182 0x30603d83f5033e) (w 0x1ae0cf864b00d5 0x1ec060809f01de 0x33e12c81d68183 0x3460ee82290379))) (q (q (w 0x1fec3d1882d01ca 0x1ec0608829104e 0x19203dc19f0d9e 0x54018810d0d2e) (w 0x127c2ac87a3105a 0x18403380bb054e 0x17bc2f5807b073a 0x1d402780bf0082)) (q (w 0x13e01080130016 0xb4c45581030161 0x2041e586e106da 0x127422f80da80c3) (w 0x283c07f81210136 0x137c2e385a30d82 0x124409c87b10166 0x26e32383cb087a)))) (q (q (q (w 0x3ac058c1390309 0x2040028771038a 0x3340d180f4800b 0x17bc09e8005082e) (w 0x67c05f80b70d9e 0x20aa002c4c30796 0x209c3d1882d009a 0x130c030809b000a)) (q (w 0x16bc09f802f0c8e 0x2c02780210026 0x1f9410382ce800b 0xa3c291827480c3) (w 0x32c1d48a81000e 0x19e403680610986 0x13c010813f05a6 0x1e002839d0016))) (q (q (w 0x49a030c0670739 0x17c0d180f502f2 0xffc1b480630106 0x67c367869b0196) (w 0x7743e6825a80bf 0x1e8c4168045037a 0x67c34d805f104e 0x1c03080cb015a)) (q (w 0x4c21e8005073a 0x6c420440058042 0xe743cd87ed01ba 0x24440cf869b005e) (w 0xbc1ce804b017e 0x10f43f787e50f36 0x6ec0bb81a0800f 0x8d4553810d04ee))))) (q (q (q (q (w 0x1862d185c480bf 0x8e0118263090d 0x18e3a188b111a1 0xcbc2c082ab13f1) (w 0x21cc15c8a65055e 0x63a033c0ff0fde 0x2f44fc83b908e6 0x1442c081e507c2)) (q (w 0x17ac37c82350976 0x15436180410dbe 0x21143d5810d0222 0x1b3c2a18a77022a) (w 0x28c4234051833e 0x2060be82d080db 0x273417785f50635 0x117c016408387d2))) (q (q (w 0x1ffc0238042805b 0x102407380d908be 0x1a6c3cf88030ff6 0x2fc48885ef033e) (w 0x43ff404381fe 0x1f84065839d0c8e 0x128c5c64001898a 0x17bc09f83ff1432)) (q (w 0x3dc5be4047817e 0x1ffa034c9cd00d2 0xf340a3409b892e 0x2b61e689ac8147) (w 0x29b205dc6910ebd 0x2f60cf86f908ee 0x352060c6470739 0x262c11a8aa70166)))) (q (q (q (w 0x1b7c50183a90c72 0x26d44e240d58082 0x35e3bf878d1316 0x1d5c3c3824b0249) (w 0x36e0ef810881b3 0x422073c20d0211 0x82c08440eb841e 0x3ce29d810881df)) (q (w 0x42207ac8a10211 0x137408440f984ea 0x48629381088207 0x14a084ca850211) (w 0x48e005805384ce 0x496129870b171d 0x472093c1510245 0x50c120411d843a))) (q (q (w 0x4da094c5c90b8a 0x43c1d98221002e 0x18f42b987ff0842 0x32c07f803100ae) (w 0x1dfc4008559093e 0x67c34d879f1006 0x99c00c83a911c6 0x1344265857c821f)) (q (w 0xa540b0873e826f 0x4fe0a8877e8273 0x156400a8177048d 0x1cd20a0c49f054e) (w 0x18f4089414382ce 0xda41ff805701fe 0x2c0a0a4c26d028f 0xeb426d857f09e2)))))) (q (q (q (q (q (w 0x2cc20c841505e2 0x280c1d4863904ee 0x9ac0a3414d8082 0x2e441478149029a) (w 0x20043bf804f021e 0x1d7a087c805024e 0x56405d40f181e2 0x43c02282950e7e)) (q (w 0x4dc07240bb9002 0x43e02086df01cb 0x2ec0a3c2350a3e 0x6f405a873e8177) (w 0x2ec05ac8090e8a 0x43e11a810e8293 0x7a0a4c1470291 0x7720a6c1610e8a))) (q (q (w 0x5561a681210e5e 0x99c0aa80850031 0x242c04d80bf0bde 0x3f400c4085817e) (w 0x1fec02181130ab2 0x2fc2f7890b010a 0x52413388010efe 0x4b402e83688087)) (q (w 0x1e44c3806880bb 0x9ac02e878d0f12 0x6fc14887fd04d2 0x12e40de82d70072) (w 0x1be4325851f0056 0x280c1d485f1033e 0x5c26d40698082 0x12a40328561002f)))) (q (q (q (w 0xc435788ad0d2e 0x1045018369025a 0xa4437c8039037a 0x66c0cf864b05ae) (w 0x5ec134826b0466 0xe40df82910ffa 0xdcc03481bd05ae 0x10c0a485af0a3e)) (q (w 0x17c40cf86f90c96 0x20a2034c1270752 0x7e40328561002e 0x10450186970952) (w 0xa4437c8039037a 0xb5c096811106d2 0x188200bc19f0c96 0x20b409e81b30102))) (q (q (w 0x4b4088801710ce 0x5ec0208a0311c6 0x1ff4119826b04d2 0x6fc1d485f10522) (w 0xe432582d7037a 0x6200bc19f0df2 0x23940ee80fd04b6 0x5c3c887890f06)) (q (w 0x6fc14887fd02f6 0x99c0de82d70072 0x1be434d864b0a3e 0x1961d485f1033e) (w 0x194042c0130335 0x52409385af00d2 0x15c01640438086 0xb61a6863d08b2))))) (q (q (q (q (w 0x1ff2032c0b50085 0x6fc148805d04d6 0x147c0de82d70072 0x17c40cf86f90c96) (w 0x147c00b80650752 0x1940a481270b5e 0x1e40b58734802f 0x10c00b874500bb)) (q (w 0x2aea00bc19f0c96 0xb5c0968115056a 0x10c0cf864b0e8a 0x1cd2021c01700ca) (w 0x3643a2807902ca 0x192c03280170086 0xb200bc151033e 0x1752016c55901fe))) (q (q (w 0xb400c81210e5e 0x99c1a685370a82 0xea4471819f0df2 0x131c400877f0226) (w 0x2c72021c151028e 0x67c37c864b08ca 0xa3c0308af480cb 0x67c32582d700d3)) (q (w 0x10c09380170137 0xfe450582ee8087 0x3f6263834d0a6e 0x14fc0c088890829) (w 0xc1a68121077e 0x5260e981728243 0x55603088b30b91 0x2760aa828f0139)))) (q (q (q (w 0x10e00b83930085 0x1d640080750efd 0x1dfc0a780490031 0x5443cf88050ff6) (w 0xba41a38a748093 0xa3c3b180ff02aa 0x2a416b80b707fe 0x67c32580430f06)) (q (w 0x2c2054c127002e 0x263238009014a 0x2965628afd02a9 0x1ff43c68a9b0231) (w 0xe414982910266 0x29425c81bd05ae 0x147c0048019028a 0x17c40cf86f90c96))) (q (q (w 0x2a40208a030752 0x54413380430092 0x29605d8127002e 0x764040826908c5) (w 0x4f43fe8111021a 0x1cd41498291025a 0xb5c3a687370e96 0x147c05281bd0e8a)) (q (w 0x67c325855f0b5e 0x280c1d485f111c6 0x10c02480a90082 0x49c00b815104ce) (w 0x9ac02540818176 0xa4400487fd0032 0x1d1416b87490526 0x21444298789037a)))))))) (q (q (q (q (q (q (q (w 0x12405480810f5e 0x99c021851f087a 0x192c00b80bb02a2 0x261d485f1033e) (w 0x4c3c480650f0d 0x49c0a880430012 0xe6457e84f68013 0x1cfa024c3f90be6)) (q (w 0x1c740b580818e8a 0xea447180cb0946 0x2060b08080814b 0x12400c80a50efe) (w 0x10c00b82670ff6 0x49c0cf864b0012 0x29611a80e48093 0x147c02086df0092))) (q (q (w 0xcc41980728093 0x6406585590946 0x99c0a8877f0bae 0x1fec40288030f3e) (w 0x12402183a911c6 0x121a039c0170012 0x1db2058cac509ee 0x280c0a280b70096)) (q (w 0x2a6c4a6404b8082 0x9ac05884b90096 0xa443fe822d04d2 0xb5c01c81bf051e) (w 0x10f40548745037a 0x67c37c864b0a3e 0x10450183a90be2 0x99c03985d70032)))) (q (q (q (w 0x10c004804902a2 0x208a054c127002e 0xea44718b090096 0x12c0a180d88097) (w 0x6fc14887fd04d6 0x1d140de82d70072 0x17c42eb80190152 0x67c1d4864b0df2)) (q (w 0x2413380430a3e 0x12400b815100e6 0x1e5443d87888013 0x240438052802f) (w 0x47403f404382a2 0x12e08f8a748093 0x1dfc400808b0ff5 0x10436f851f014a))) (q (q (w 0x16a4410804280a7 0x39c4cb8ad905de 0x2402186f50392 0x2b44e5817e80e7) (w 0x88c01487430036 0x141c375806309ce 0x6e004804300e6 0x29744e585cd0301)) (q (w 0xdac44c8025150e 0x2400d8ac5068e 0x3fc1d6845c8037 0x1b7c11a83fd0b02) (w 0x13c3bf40258082 0xb43bf40299002 0x74c01281511002 0xea4471834d0a7a))))) (q (q (q (q (w 0x74c29a8024805b 0x54402940258972 0x157425c843d005a 0x2400d80c90032) (w 0xe9a016c04304ce 0x14e59f82ff0422 0x18c029853100b5 0x6c0048043005a)) (q (w 0xf4075832c805b 0xd1c29e838b04ca 0x1d7a029c009005a 0x200401486910096) (w 0x6c29e8053004a 0x266c016834705d2 0x61c07788588037 0x24021802d0036))) (q (q (w 0x9608988008037 0xf200dc01b028e 0x14f413285410722 0x6c06d8009069a) (w 0x1f401a877e805b 0x134c13387ff02a2 0x51c01683730012 0xa407881bc805b)) (q (w 0x12e40488010d22 0x19c40c8831f0681 0xb40a3804a80a7 0x1484113808c8097) (w 0x10c016804b0a0e 0x43c05a801b0012 0x2402180910a3e 0x110c07982ee8037)))) (q (q (q (w 0x170c011810b01be 0xac07a81090206 0x10c011c4c3038e 0x2002016c0090036) (w 0x3b4412404b800a 0xda43d7885110ae 0xb402582bb000a 0x2400d851f1546)) (q (w 0xaec023402d82a2 0x5440b58aa302ce 0xd1c177850d0866 0x28401581c903fa) (w 0x130c28f802d007e 0x6c13380090086 0x168c19282ee805b 0x141c31a8739004e))) (q (q (w 0x10c00d84c3005a 0x352004c2670012 0x5c3c8801909e6 0x1e543c6877f0e1a) (w 0x5e00482670016 0x6e38c83110499 0x1c444180fb0159 0x2994330832f0e3a)) (q (w 0x21bc40388090f42 0x154361819f0d9e 0x9e00d80030012 0x1aa40ba80d1001d) (w 0x67c36789190cde 0x1d340678748801f 0x150c3a281bd0af6 0x4dc0cf86cf018a)))))) (q (q (q (q (q (w 0x33402086df046a 0x4dc00780a70146 0x1b7c00d8027046a 0xc00b80090082) (w 0x3e4148828c8037 0x38c29481d30a8a 0x3fc0188365065e 0x32c24f855900ae)) (q (w 0x201c404877f0256 0x67c325880310de 0x15436183a911c6 0x99c00d80190012) (w 0xcbc0ea89ea804f 0x542ed81eb00be 0x156415380570222 0x18e447180cb093e))) (q (q (w 0x6402a86c30752 0x1b7c11a813704ce 0x29dc124402d8082 0x2ac0ee859b03ca) (w 0x1e343c4898b0daa 0x314095802d0063 0x192c00780a7019a 0x154361819f0d9e)) (q (w 0x1b7c11a81370006 0x12ec0f2400f8082 0x1564088805f03d6 0x18e447180cb093e) (w 0x4dc02a86c30752 0xfe02086df046a 0x192c066812b0062 0x154361819f0d9e)))) (q (q (q (w 0x10436f8235026e 0x14b401f4031818a 0xc43dd8791037a 0x10e0cf864b018a) (w 0x9c0218011001d 0x24133801b0032 0xccc1ef847c801f 0x221c2bd80c70b02)) (q (w 0x45c42b88250b42 0x99c03d80b70f5e 0x4dc21e80550d86 0x2402086df046a) (w 0x37427a808e8037 0x1e4430d81dd0812 0xfd400d878d0f12 0x16bc0cf86cf0d36))) (q (q (w 0x1b7c11a8137002e 0x6e00480290082 0x1ebc42b81f91049 0x8d409b804f0196) (w 0x1e42013c0410dbe 0x6c00c802700d6 0xa411a8137018a 0x10436f8267001e)) (q (w 0x94007c0170012 0x240288250802f 0x6c456806c8037 0x9632a88428037) (w 0x6401680110061 0x33409580250036 0x192c13380c50202 0x241d485f1033e))))) (q (q (q (q (w 0x66c00b8235001e 0x5440078085001e 0x5e10c886a801f 0xa3200dc21703f5) (w 0x1140de8291042e 0x4ac15c8a650076 0x201443788071012 0x1b0c0cf864b1006)) (q (w 0x219a012c00900aa 0x2dc3b64027825e 0xa6022878d052a 0x1cd400f81410031) (w 0x99c3a281e50b36 0x1b0c1d4863911c6 0x1b7c2be813700aa 0x171200fc2350082))) (q (q (w 0x5ac0228195051e 0xb60cf864b04ce 0x7a018c00b1369 0x67c325812b005a) (w 0x1b7c25d857d0b26 0x942016c2350082 0x166c0df8011048e 0x6f404482d703ca)) (q (w 0x15f401687bb0f22 0x67c32580290976 0x4dc00780550d86 0xc02086df046a) (w 0x5440128009018a 0x7e409484b68007 0x1e344148017051e 0x5f401384bb008a)))) (q (q (q (w 0x1b7c11a813704ce 0x5401f40118082 0x6403c849f054e 0x4ac00f816b0c1e) (w 0x67c3258267019a 0xeb41d4863911c6 0x442be85930b02 0x8d402086df018a)) (q (w 0x1e4404f882c802f 0x442be8031002e 0x2402086df018a 0xc0128235001e) (w 0x5e34b87288007 0x7e00482670371 0x58c0b0874501d1 0x7ba013c003001e))) (q (q (w 0x3c00180270e8a 0x643da8a208007 0x9e2be83a30b26 0xacc05b81690ecd) (w 0xc401387871096 0x1b7c01484bb0afa 0xc11a80c50082 0x940048267001e)) (q (w 0x5140fc402782a2 0x642c188610196 0x8d409b8a0304ce 0xb92014c0410dbe) (w 0xb60cf864b0f9e 0x642c182fb1555 0x15f41d685930c1e 0x280c13384bb0b02))))))) (q (q (q (q (q (q (w 0xee11a80410dbe 0xeb42c9860f0061 0x4401485810afa 0x31411a80410dbe) (w 0x940048003004e 0xec0b180168023 0x3140078011003e 0x940048003004e)) (q (w 0x54c0a6801c8023 0x9411a801103a2 0x67c32582670006 0x3c00480410dbe) (w 0x3e00580d68007 0x46088801500bd 0xa9c065849f0ab2 0x5e037802c802b))) (q (q (w 0xa3c00ec6db0b89 0x150c0cf86f9008a 0x20240058807004b 0x60a013c77f0012) (w 0x17b40fc821701c2 0x143d78857104a 0x4dc1d485f10006 0xa602086df046a)) (q (w 0x6f430d801b0aa9 0x1e243bb87910f06 0x1a6c00184d30052 0xa5c004819f0d9e) (w 0x7200dc2930522 0x6400a87910a86 0x1be4133801b00fa 0xea431c88e3033e)))) (q (q (q (w 0x1141478009018a 0xc013801709a6 0xda400883fe8037 0xea431c823504ee) (w 0x4433587908023 0x15fc1d684150166 0xa3c11a85c50b26 0x5402e4011808a)) (q (w 0xa5400d80110032 0x9c02280c5002e 0x192c00184d304ce 0xea431c88e3033e) (w 0x1dfa001c1510012 0x2c40688c1024a 0x1dfa008c19f1002 0x56005880d0092))) (q (q (w 0x4400bc5af0099 0x201c00a88030f3e 0x1e7c00b40118012 0x201c40480111006) (w 0x1e42008c0030012 0xf14057401582a2 0x5e46e85a3090a 0x21940ce82f909b5)) (q (w 0x1bf411f82a50ac2 0x85c254804d08de 0xea42f880cd03ba 0xe40de80411406) (w 0xb5c14982910df2 0x30200dc19f0c96 0x1eec43686af0276 0xe409681110036))))) (q (q (q (q (w 0x44001826705ae 0x192c262801f0b5e 0x76004819f0df2 0x1ab443282690a49) (w 0x239402680e10ac2 0x17c4066801b0952 0x6f40208a030752 0xb5c14886f90072)) (q (w 0x1dc200dc19f0c96 0x1d143a881590d22 0x7c2d7801b0f22 0x7400480030022) (w 0x108420e81308037 0x7600c840903ea 0x102400b80531701 0x26143b7874f0e56))) (q (q (w 0x11dc237846508e6 0x1a5c25488e5009a 0x6f42d780cd03ba 0x1be401c80bf1222) (w 0x4ec3574017833e 0x7c2d78003025a 0x67c37c8039008a 0x2443687bb0022)) (q (w 0x99c03e8019002a 0x6c0228291002e 0x243a28003003e 0x1244350884a802b) (w 0x3743c8801d01a6 0x21b43a88015000a 0xa4c01c80170f76 0x11434d86f90522)))) (q (q (q (w 0xc133819f0e8a 0x6c00f85af0012 0x16bc00480030552 0x1d640264015803e) (w 0x59c3b787710ed6 0x540088003016e 0x46004801f0b5e 0x1e3c3bb878b0099)) (q (w 0x1cdc02640178f22 0x1d1401c874f0ea2 0x67c37c80110037 0xc00f85af002e) (w 0x1be400d40118012 0x2400a8161033e 0x44001801f0b5e 0x46049811a8007))) (q (q (w 0x1b7c005815101ad 0xda00ac0090082 0x5e1d488e300b2 0x1b7c00dc5790af9) (w 0x264156401f8082 0x9ac134814b09d2 0x114147801f046e 0xe5c38e85fd002e)) (q (w 0x192c2af877f00ea 0x280c1d488e3033e 0xc00a85af0082 0x2443788070f3e) (w 0x1602013c151100a 0x262c03280bd0022 0x17fc06187890f1a 0x7cc0c485e1043e)))))) (q (q (q (q (q (w 0x102c12880e102f2 0xa3c1488293037a 0x17c4471855f008a 0x1b7c11a81370752) (w 0xc01381510082 0xe4c008c0150012 0x9ac00f40158006 0x59c00a816b008e)) (q (w 0x11414782950e7e 0x21bc008877f0016 0x4600880810012 0x1b52007c009001d) (w 0x178410f80c30af2 0x6f4070817903e6 0xa3c14882930816 0x238c2af800f008a))) (q (q (w 0x4dc00183a90be2 0x10436f8011046a 0x26c007c1510012 0x62008c00b0006) (w 0x1fec1ff86470066 0x2c0088001001a 0x24262800304ce 0x2014401879f001e)) (q (w 0x28aa000c13f1002 0x114006c28f00c2 0x46001800f0016 0x443bf813905ad) (w 0x60cf864b0002 0x117c2888a4f08b1 0x4c3728b1d0b92 0xc37c84c500d2)))) (q (q (q (w 0x4b407f828f001e 0x240cf864b05ae 0x72000c1230002 0x1e1c0aa864706ba) (w 0x19414782910526 0x1e243c5878f05ae 0x48c2d780010eee 0x192c00784c504ce)) (q (w 0xc004819f0df2 0x48c00682d68003 0x67c325800f0002 0xa000c1510006) (w 0x600081270122 0xe00080210ef9 0x360a880098016 0x43f586a10fd1))) (q (q (w 0x84263802b001f 0x19c26c80948023 0x1e6c3be800f008a 0x21cc3f887f30fda) (w 0x1f843f7819f0df2 0x10436f8a030002 0x54400880550d86 0xe2c04140118042)) (q (w 0x3c34b802f0e36 0xb1c00087f30022 0x4008800d0b5e 0x3c03888c8801f) (w 0x54401080010fe6 0xd3407b803c801f 0x463f5834d04ca 0x1fcc00880250fe1))))) (q (q (q (q (w 0x4401a87e88023 0xdcc000877d00fa 0x8400784d3001a 0x16bc163401182a2) (w 0x3400780110046 0x2e2006c0210002 0x1140f9821b04aa 0x41408381bd086e)) (q (w 0x1fb43f0851f001f 0x34466875d0fe6 0x4600087c70002 0x1f840de821b0129) (w 0xb1c00087ed0f36 0x1df400581050b5e 0x34466875d0fe6 0x400887f10fc2))) (q (q (w 0x3f2006c02102a2 0xf0c3ce40118712 0x25c0598719082a 0x6da00ac1210fd2) (w 0x20ec1d984650292 0x541ce80110fd2 0xbbc26381030fc2 0x2c1c4800107f2)) (q (w 0x43f5877d001a 0x9e404e87e88023 0x2c1c487eb0022 0xe4c000800d0efa) (w 0x32008c151001a 0x1f1a008c0110122 0x400880158016 0xcf411884b48023)))) (q (q (q (w 0x22ec29782b10a8e 0xabc00d401983ca 0xa3c0df81150032 0x1b7c36182d909fe) (w 0x5c32580450be2 0x67c1d4804100aa 0x1fb43cd87e110e6 0x2c00087ef0fe2)) (q (w 0x20ec3728af48017 0x1c6c00584ff01fe 0x1f840068373072e 0x4400084c50fe2) (w 0x52005c0010f8e 0x2c000800d0122 0x13c3f5400b8042 0x8400580010efa))) (q (q (w 0x4c0028006801b 0x2c000877d0fd6 0x160a8800d0042 0x360de821d00ed) (w 0x10dc022821b0269 0x3c08281bd07fe 0x1fcc466877d0eba 0x43f0879b0fda)) (q (w 0x1fca007c021000a 0x3c0028001001a 0x13c00340058042 0x401080130fd6) (w 0xe8410f40078016 0x238c0f981bf04aa 0x41c02281bd086e 0x1f943ae81050752))))))))) (q (w 0x43f0879b0fda 0x2334002855f0016 0xc01080070002 0x2404880048003) (w 0xab81510002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h30 h32 h55 h59 h61 h62 h80 h95 h97 h104 h108 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4056,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),Z2179,Z3451⟩,⟨Z351,(R u95 Z1373 95),Z2357,Z3706⟩,⟨Z619,Z1766,Z2670,Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 Z1985 104),(R (R Z2938 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1212,Z2228,Z3521⟩,⟨(R u65 Z449 65),(R u32 Z1413 32),(R u63 Z2396 63),Z3761⟩,⟨Z650,(R u34 Z1802 34),Z2706,Z3907⟩,⟨(R Z940 u23 23),(R u104 Z2055 104),Z2989,Z3986⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1265,Z2285,Z3593⟩,⟨Z522,Z1490,Z2513,Z3801⟩,⟨Z735,Z1877,Z2753,Z3926⟩,⟨(R u18 Z983 18),Z2093,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨Z315,Z4147,Z315,Z315⟩,(R u82 Z1323 82),Z2330,Z3639⟩,⟨Z557,(R u34 (R u1 Z1668 1) 34),Z2624,Z3841⟩,⟨(R u80 Z810 80),(R u34 Z1911 34),Z2872,Z3947⟩,⟨Z1058,(R u34 Z2125 34),Z3323,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,(R Z2193 u59 59),Z3463⟩,⟨Z406,Z1381,Z2368,Z3724⟩,⟨Z625,Z1778,Z2679,Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 Z2040 104),(R (R Z2959 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1229 u96 96),Z2233,Z3553⟩,⟨Z460,Z1436,(R u63 Z2402 63),Z3765⟩,⟨Z654,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨Z961,(R u104 Z2060 104),Z3007,Z3996⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,(R Z2300 u61 61),Z3613⟩,⟨Z530,(R u127 (R u95 Z1594 95) 127),(R (R Z2539 u97 97) u114 114),Z3813⟩,⟨(R (R Z748 u16 16) u31 31),Z1887,(R u62 Z2762 62),Z3931⟩,⟨(R u82 Z998 82),Z2100,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z330,Z4155,Z330,Z330⟩,Z1343,(R u62 Z2335 62),Z3661⟩,⟨Z563,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R u80 Z818 80),(R u98 Z1936 98),(R (R (R Z2884 u40 40) u55 55) u64 64),Z3952⟩,⟨Z1069,(R u98 Z2148 98),Z3331,Z4040⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R Z1178 u119 119),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3488⟩,⟨(R u1 Z423 1),(R u32 Z1395 32),(R Z2379 u126 126),Z3737⟩,⟨Z632,Z1790,Z2690,Z3895⟩,⟨(R u82 Z906 82),(R u104 Z2044 104),(R (R Z2964 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4112,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,Z2240,Z3574⟩,⟨(R Z506 u66 66),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z2459 u16 16) u40 40) u64 64),Z3786⟩,⟨Z664,Z1854,Z2732,Z3916⟩,⟨Z966,Z2067,Z3085,Z4000⟩⟩,⟨⟨⟨Z261,Z4133,Z261,Z261⟩,Z1287,Z2311,Z3617⟩,⟨Z542,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u95 (R u80 Z753 80) 95),Z1894,Z2782,Z3936⟩,⟨(R u82 Z1011 82),Z2109,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z336,Z4160,Z336,Z336⟩,(R (R Z1363 u31 31) u59 59),Z2342,Z3670⟩,⟨(R Z588 u16 16),Z1746,Z2647,Z3862⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z3957⟩,⟨Z1076,(R u98 Z2163 98),Z3339,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1199 32),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3495⟩,⟨(R u65 Z441 65),Z1404,(R u63 Z2388 63),Z3756⟩,⟨Z638,(R Z1795 u97 97),(R Z2696 u114 114),(R Z3900 u23 23)⟩,⟨Z917,(R u104 Z2051 104),(R u62 Z2971 62),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1254,Z2247,Z3579⟩,⟨Z517,(R u95 Z1474 95),Z2488,Z3793⟩,⟨(R (R Z695 u16 16) u30 30),Z1868,(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨(R u18 Z971 18),Z2086,(R (R Z3093 u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨Z302,Z4138,Z302,Z302⟩,(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z548,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨(R u80 Z804 80),(R Z1901 u97 97),(R Z2802 u114 114),Z3941⟩,⟨(R Z1044 u23 23),(R Z2116 u97 97),Z3317,(R Z4029 u23 23)⟩⟩,⟨⟨Z345,(R u95 Z1368 95),(R u62 Z2348 62),Z3686⟩,⟨(R u80 Z597 80),Z1756,Z2655,Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1980 u40 40),Z2922,Z3962⟩,⟨(R u18 Z1095 18),Z2172,Z3424,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),Z2181,Z3452⟩,⟨Z353,Z1375,Z2359,Z3716⟩,⟨Z620,Z1769,Z2671,Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 Z1988 104),Z2946,Z3969⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1215,Z2229,Z3524⟩,⟨(R u65 Z450 65),Z1418,(R u63 Z2398 63),Z3762⟩,⟨Z651,(R u34 Z1813 34),Z2707,Z3908⟩,⟨Z950,(R u104 Z2056 104),Z2994,Z3993⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1268,Z2294,Z3594⟩,⟨Z524,(R (R Z1549 u96 96) u126 126),Z2525,Z3803⟩,⟨Z737,Z1880,(R u62 Z2755 62),Z3928⟩,⟨(R u18 Z985 18),Z2094,(R (R Z3119 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨Z318,Z4149,Z318,Z318⟩,(R u82 Z1328 82),Z2331,Z3641⟩,⟨Z558,(R u34 (R u1 Z1669 1) 34),Z2630,Z3848⟩,⟨(R u80 Z812 80),(R u34 Z1922 34),(R (R (R Z2880 u40 40) u55 55) u64 64),Z3949⟩,⟨Z1059,(R u34 Z2128 34),Z3325,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1157 95),(R Z2195 u59 59),Z3464⟩,⟨(R u1 Z417 1),(R u95 Z1384 95),Z2370,Z3726⟩,⟨Z628,Z1780,Z2680,Z3884⟩,⟨(R u82 Z901 82),(R u104 Z2041 104),(R (R Z2960 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z158,Z4109,Z158,Z158⟩,(R Z1234 u96 96),Z2235,Z3559⟩,⟨Z471,Z1440,Z2435,Z3773⟩,⟨Z657,(R u104 (R u98 Z1837 98) 104),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z962,(R u104 Z2063 104),(R (R Z3016 u114 114) u126 126),Z3997⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,(R Z2302 u61 61),Z3614⟩,⟨Z531,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R (R Z749 u16 16) u31 31),Z1888,(R u62 Z2767 62),Z3932⟩,⟨(R u82 Z1000 82),Z2102,(R (R Z3123 u108 108) u128 128),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z332,Z4156,Z332,Z332⟩,Z1344,(R u62 Z2337 62),Z3663⟩,⟨Z564,(R u98 Z1736 98),(R Z2643 u119 119),Z3859⟩,⟨(R u80 Z821 80),(R u98 Z1937 98),(R u104 Z2897 104),Z3953⟩,⟨Z1070,(R u98 Z2151 98),Z3333,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R (R Z2218 u108 108) u111 111),Z3489⟩,⟨(R u1 Z424 1),(R u32 Z1399 32),(R Z2380 u126 126),Z3739⟩,⟨Z633,Z1791,Z2691,Z3896⟩,⟨(R u82 Z907 82),(R u104 Z2045 104),Z2965,Z3978⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4114,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,Z2241,Z3575⟩,⟨Z512,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z2460 u16 16) u40 40) u64 64),Z3787⟩,⟨Z665,Z1855,Z2736,Z3918⟩,⟨Z967,Z2076,Z3087,Z4005⟩⟩,⟨⟨⟨Z276,Z4135,Z276,Z276⟩,Z1288,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z545,(R (R u95 Z1600 95) u96 96),Z2594,Z3828⟩,⟨(R u95 (R u80 Z756 80) 95),Z1898,Z2783,Z3937⟩,⟨Z1023,(R Z2112 u97 97),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z341,Z4162,Z341,Z341⟩,(R (R Z1364 u31 31) u59 59),(R u62 Z2343 62),Z3680⟩,⟨(R Z590 u16 16),Z1751,Z2652,Z3864⟩,⟨(R (R u80 Z828 80) u96 96),Z1958,Z2912,Z3958⟩,⟨(R u18 Z1077 18),(R Z2166 u108 108),Z3341,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1200 32),(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨(R u65 Z443 65),(R u32 Z1406 32),(R u63 Z2390 63),Z3758⟩,⟨Z640,(R Z1796 u97 97),(R Z2697 u114 114),Z3901⟩,⟨Z926,(R u104 Z2052 104),(R u62 Z2972 62),Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4119,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1256,Z2249,Z3582⟩,⟨Z518,(R u95 Z1484 95),Z2499,Z3794⟩,⟨(R u80 Z698 80),Z1872,(R Z2749 u119 119),(R Z3922 u23 23)⟩,⟨(R u18 Z972 18),Z2088,(R (R Z3094 u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨Z304,Z4139,Z304,Z304⟩,(R u82 Z1316 82),(R Z2327 u125 125),Z3633⟩,⟨Z551,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u80 Z805 80),(R Z1903 u97 97),(R (R Z2804 u114 114) u126 126),(R Z3943 u23 23)⟩,⟨(R Z1046 u23 23),Z2117,Z3318,(R Z4030 u23 23)⟩⟩,⟨⟨Z346,Z1369,(R u62 Z2349 62),Z3688⟩,⟨(R u80 Z603 80),Z1763,Z2656,Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1982 u40 40) u55 55),(R (R Z2933 u59 59) u61 61),(R Z3963 u23 23)⟩,⟨(R u82 Z1103 82),Z2174,Z3434,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),Z2183,Z3460⟩,⟨(R (R Z378 u16 16) u40 40),(R u95 Z1378 95),Z2362,Z3719⟩,⟨Z621,Z1770,Z2673,Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2010 u111 111) u119 119),Z2948,Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,Z2230,Z3525⟩,⟨(R u65 Z452 65),Z1424,(R u63 Z2399 63),Z3763⟩,⟨Z652,(R u104 (R u98 Z1826 98) 104),Z2710,Z3909⟩,⟨Z952,(R u104 Z2057 104),Z2995,Z3994⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4125,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1271,(R Z2297 u61 61),Z3595⟩,⟨Z525,(R (R Z1550 u96 96) u126 126),(R (R Z2537 u97 97) u114 114),Z3806⟩,⟨(R Z746 u16 16),Z1881,Z2757,Z3929⟩,⟨(R u18 Z986 18),Z2096,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4153,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1329 82),(R u62 Z2332 62),Z3644⟩,⟨Z559,(R u34 Z1719 34),Z2636,Z3849⟩,⟨(R u80 Z814 80),(R u34 Z1924 34),(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨Z1064,(R u34 Z2134 34),Z3327,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 Z1166 95),(R Z2196 u59 59),Z3465⟩,⟨(R u1 Z420 1),(R Z1391 u123 123),(R Z2376 u126 126),Z3733⟩,⟨Z630,Z1782,Z2681,Z3885⟩,⟨(R u82 Z902 82),(R u104 Z2042 104),(R (R Z2961 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨Z159,Z4110,Z159,Z159⟩,Z1235,Z2236,Z3560⟩,⟨Z486,(R Z1441 u96 96),(R (R Z2456 u40 40) u64 64),Z3774⟩,⟨Z659,(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨Z963,Z2064,(R (R Z3017 u114 114) u126 126),Z3998⟩⟩,⟨⟨⟨Z244,Z4130,Z244,Z244⟩,Z1282,Z2307,Z3615⟩,⟨Z536,(R u127 (R u95 Z1597 95) 127),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R Z750 u31 31),Z1892,(R u62 Z2768 62),Z3934⟩,⟨(R u82 Z1007 82),Z2103,(R u62 Z3194 62),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z333,Z4158,Z333,Z333⟩,Z1349,(R u62 Z2339 62),Z3665⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨(R (R u80 Z824 80) u96 96),(R u104 (R u98 Z1942 98) 104),(R u104 Z2901 104),Z3955⟩,⟨Z1071,(R u98 Z2152 98),Z3335,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1196 32),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3491⟩,⟨(R u1 Z426 1),(R u32 Z1400 32),(R Z2381 u126 126),Z3745⟩,⟨Z634,Z1792,Z2693,Z3897⟩,⟨(R u82 Z910 82),(R u104 Z2046 104),(R u62 Z2966 62),Z3979⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4115,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,Z2242,Z3577⟩,⟨Z513,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z2461 u16 16) u40 40) u64 64),Z3789⟩,⟨Z671,Z1866,Z2745,Z3919⟩,⟨Z969,Z2077,Z3091,Z4006⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4136,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1290 18),(R Z2324 u111 111),Z3619⟩,⟨Z546,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2598,Z3829⟩,⟨(R u95 (R u80 Z758 80) 95),(R Z1899 u97 97),Z2789,Z3938⟩,⟨Z1032,(R Z2114 u97 97),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z342,Z4163,Z342,Z342⟩,(R (R Z1366 u31 31) u59 59),Z2344,Z3682⟩,⟨(R u80 Z592 80),Z1752,Z2653,Z3866⟩,⟨Z830,Z1971,Z2920,Z3959⟩,⟨(R u18 Z1083 18),Z2170,Z3385,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1202 32),Z2224,Z3505⟩,⟨(R u65 Z446 65),(R u32 Z1407 32),(R u63 Z2392 63),Z3759⟩,⟨Z643,Z1799,(R Z2699 u114 114),Z3902⟩,⟨Z937,(R u104 Z2053 104),(R u62 Z2977 62),Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1259,Z2276,Z3589⟩,⟨Z519,(R u95 Z1485 95),Z2511,Z3799⟩,⟨Z722,Z1874,(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u18 Z974 18),Z2089,(R (R Z3096 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨Z305,Z4143,Z305,Z305⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z554,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u80 Z807 80),Z1905,(R (R Z2805 u114 114) u126 126),Z3944⟩,⟨Z1052,(R u34 Z2119 34),Z3319,(R Z4031 u23 23)⟩⟩,⟨⟨Z347,Z1370,Z2351,Z3697⟩,⟨(R Z615 u108 108),Z1764,Z2664,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1983 u40 40) u55 55),(R (R Z2934 u59 59) u61 61),Z3964⟩,⟨(R u82 Z1109 82),Z2175,Z3445,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,(R Z2191 u59 59),Z3462⟩,⟨(R (R Z379 u16 16) u40 40),(R u95 Z1379 95),Z2364,Z3722⟩,⟨Z622,Z1777,Z2678,Z3882⟩,⟨(R u18 Z890 18),(R u104 Z2039 104),Z2958,Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1224,Z2231,Z3546⟩,⟨Z455,Z1430,(R u63 Z2401 63),Z3764⟩,⟨Z653,(R u98 Z1828 98),Z2719,Z3910⟩,⟨Z953,(R u104 Z2059 104),Z3001,Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,(R Z2299 u61 61),Z3596⟩,⟨Z529,(R u127 (R u95 Z1592 95) 127),(R (R Z2538 u97 97) u114 114),Z3809⟩,⟨(R (R Z747 u16 16) u31 31),Z1886,(R u62 Z2761 62),Z3930⟩,⟨(R u82 Z997 82),Z2097,(R (R Z3121 u108 108) u123 123),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z329,Z4154,Z329,Z329⟩,Z1341,Z2333,Z3651⟩,⟨Z561,(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u80 Z816 80),(R u104 (R u98 Z1932 98) 104),(R (R (R Z2883 u40 40) u55 55) u64 64),Z3951⟩,⟨Z1065,(R u34 Z2137 34),Z3328,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4079,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u95 Z1169 95),Z2211,Z3467⟩,⟨(R u1 Z421 1),Z1394,(R Z2378 u126 126),Z3735⟩,⟨Z631,Z1789,Z2682,Z3886⟩,⟨(R u82 Z903 82),(R u104 Z2043 104),(R Z2962 u123 123),Z3976⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4111,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1236,Z2239,Z3572⟩,⟨Z498,Z1464,(R (R Z2458 u16 16) u64 64),Z3784⟩,⟨Z663,Z1852,(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨Z964,Z2065,Z3071,Z3999⟩⟩,⟨⟨⟨Z249,Z4131,Z249,Z249⟩,Z1283,Z2309,Z3616⟩,⟨Z539,(R u127 (R u95 Z1598 95) 127),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u80 Z751 80),Z1893,Z2776,Z3935⟩,⟨(R u82 Z1009 82),Z2106,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z335,Z4159,Z335,Z335⟩,Z1355,(R u62 Z2341 62),Z3668⟩,⟨Z574,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨(R (R u80 Z826 80) u96 96),(R u104 (R u98 Z1943 98) 104),(R u104 Z2904 104),Z3956⟩,⟨Z1074,(R u98 Z2160 98),Z3337,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1197 32),(R (R Z2220 u108 108) u123 123),Z3493⟩,⟨(R u65 Z440 65),(R u32 Z1401 32),(R u63 Z2385 63),Z3749⟩,⟨Z637,(R Z1794 u97 97),(R Z2694 u114 114),Z3898⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u104 Z2047 104),Z2969,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,Z2243,Z3578⟩,⟨Z515,(R (R Z1473 u31 31) u61 61),(R u104 (R u80 Z2476 80) 104),Z3792⟩,⟨(R (R Z694 u16 16) u30 30),Z1867,(R (R Z2747 u119 119) u125 125),Z3920⟩,⟨Z970,Z2080,(R (R Z3092 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z547,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u95 Z762 95),(R Z1900 u97 97),(R (R Z2800 u114 114) u126 126),Z3940⟩,⟨Z1043,(R Z2115 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z344,Z4165,Z344,Z344⟩,(R (R Z1367 u31 31) u59 59),(R u62 Z2345 62),Z3684⟩,⟨Z594,Z1753,Z2654,Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1979 u40 40) u55 55),Z2921,Z3961⟩,⟨(R u18 Z1089 18),Z2171,Z3395,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1205 u23 23),Z2226,Z3517⟩,⟨(R u65 Z447 65),(R u32 Z1412 32),(R u63 Z2394 63),Z3760⟩,⟨Z648,(R u34 Z1801 34),Z2700,Z3906⟩,⟨(R Z938 u23 23),(R u104 Z2054 104),(R u62 Z2978 62),Z3985⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1260,Z2281,Z3591⟩,⟨Z520,(R u95 Z1487 95),Z2512,Z3800⟩,⟨Z724,Z1875,(R (R Z2752 u119 119) u125 125),Z3924⟩,⟨(R u18 Z981 18),Z2091,Z3112,Z4011⟩⟩,⟨⟨⟨Z309,Z4145,Z309,Z309⟩,(R u82 Z1322 82),Z2329,Z3637⟩,⟨Z556,(R u34 (R u1 Z1666 1) 34),Z2623,Z3837⟩,⟨(R u80 Z808 80),(R u34 Z1910 34),Z2859,Z3945⟩,⟨Z1053,(R u34 Z2122 34),Z3321,(R Z4032 u23 23)⟩⟩,⟨⟨Z350,(R u95 Z1372 95),Z2356,Z3703⟩,⟨Z618,Z1765,Z2665,Z3878⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),Z3965⟩,⟨(R u82 Z1114 82),Z2177,Z3447,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
