import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2457317 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11953940565911115726914) (lf 1080992019110232232) (lf 3359079)) (node (lf 119859250954378) (lf 1843345) (lf 1990771) (lf 131951059927056)) (node (lf 8633913990596238000266) (lf 119311441764505) (lf 1121531563521933496) (lf 16241770610)) (node (lf 9002857885867424759956) (lf 6376087639) (lf 3490077) (lf 131957099724906))) (node (node (lf 900812294115631238) (lf 1035945575462789254) (lf 129207851638955) (lf 3408241)) (node (lf 1400995) (lf 120410953392339) (lf 9224480056519836713138) (lf 136349643374616)) (node (lf 97318524510375) (lf 9150562459341049888920) (lf 68727329366109) (lf 117660227125306)) (node (lf 16711622825) (lf 106994141370980030466244642) (lf 3522871) (lf 16711622825))) (node (node (lf 96766755176584) (lf 58829979607051) (lf 68727060930605) (lf 3424633)) (node (lf 127005338427527) (lf 16443449557) (lf 136905641320661) (lf 136349911810076)) (node (lf 11879686289) (lf 53332555817037) (lf 1056863) (lf 16241279043)) (node (lf 68723570860085) (lf 13208364209916567371846) (lf 3162439) (lf 68723570860085))) (node (node (lf 1761415) (lf 14832738507) (lf 7584211051) (lf 3441023)) (node (lf 12416524425) (lf 16577650899) (lf 1117028513516142806) (lf 16107462768)) (node (lf 133053390676130) (lf 139103053766861) (lf 3326211) (lf 136354072559706)) (node (lf 139100905971869) (lf 66528037642343) (lf 3391835) (lf 139100905971869)))) (node (node (node (lf 10872766598) (lf 14228750536) (lf 61030211084363) (lf 3178857)) (node (lf 12684861581) (lf 16175079625) (lf 1666395641519685682) (lf 10939990040)) (node (lf 7315234859) (lf 136903762043081) (lf 16980599027) (lf 548918)) (node (lf 1396149973103861798) (lf 12987084341976450695256) (lf 3227941) (lf 133057014022256))) (node (node (lf 5033517067) (lf 7047159881) (lf 1062978719843958954) (lf 3506545)) (node (lf 1384611) (lf 119861130461395) (lf 2007157) (lf 11678220316)) (node (lf 11812593830) (lf 52232909905995) (lf 14020102025498824769596) (lf 126456320278586)) (node (lf 1531963) (lf 133056612294818) (lf 3473723) (lf 1531963))) (node (node (lf 46731190542357) (lf 129207314784459) (lf 139104396091627) (lf 3539321)) (node (lf 3288670247) (lf 9003002018649834406036) (lf 134706483601589) (lf 442403)) (node (lf 16174686353) (lf 68725718605901) (lf 778303) (lf 123159664394326)) (node (lf 12685107381) (lf 135805324288167) (lf 3162443) (lf 12685107381))) (node (node (lf 10330573028833030774792) (lf 1679501) (lf 1974385) (lf 83572547584016)) (node (lf 58827831861259) (lf 53332287348821) (lf 13872528070710125199448) (lf 16912449571)) (node (lf 7852171315) (lf 139103322218701) (lf 3482023) (lf 131956428636256)) (node (lf 12685090993) (lf 66527500754985) (lf 3539291) (lf 12685090993)))) (node (node (node (lf 1630343) (lf 56630687883271) (lf 13355938164705535475754) (lf 3178861)) (node (lf 18143888220177) (lf 1728595) (lf 138005152948451) (lf 10201096216)) (node (lf 11879686315) (lf 123709622493337) (lf 16846315755) (lf 827446)) (node (lf 31339772715033) (lf 12987084341976450662432) (lf 3375401) (lf 138554706460786))) (node (node (lf 13624500363) (lf 15638012103) (lf 1941613) (lf 3424627)) (node (lf 1482921) (lf 1744981) (lf 68727329415253) (lf 117658213859356)) (node (lf 11879702701) (lf 1558297154224275530) (lf 139104664395965) (lf 136351925076026)) (node (lf 103916399648939) (lf 958565) (lf 3350935) (lf 103916399648939))) (node (node (lf 117108525703317) (lf 129207314768011) (lf 139104127639725) (lf 3391869)) (node (lf 7046897705) (lf 12617996333166656897094) (lf 1117027414004367540) (lf 1335363)) (node (lf 63225610018867) (lf 68725987057693) (lf 8658067577) (lf 133055269191766)) (node (lf 139100906021045) (lf 127008828350631) (lf 3162451) (lf 139100906021045))) (node (node (lf 1286283) (lf 1654982) (lf 13577380161132323242088) (lf 9664118800)) (node (lf 129204361732267) (lf 66526426882121) (lf 136905775554777) (lf 1425475)) (node (lf 12416622771) (lf 139103053652125) (lf 3178773) (lf 15704342629)) (node (lf 1540272) (lf 108807456308923179341512744) (lf 3440993) (lf 1540272)))) (node (node (node (lf 22541666230281) (lf 127008023060679) (lf 138004616011947) (lf 3162479)) (node (lf 352291) (lf 63228026216531) (lf 135805995344051) (lf 126454038577176)) (node (lf 11879686285) (lf 136904298930329) (lf 16846250171) (lf 16241279030)) (node (lf 66524279021593) (lf 1859683) (lf 3408183) (lf 66524279021593))) (node (node (lf 95118293082253) (lf 15638143177) (lf 68726792478797) (lf 3342709)) (node (lf 30239321546759) (lf 14564368595) (lf 112434528969722038816768052) (lf 126454307012636)) (node (lf 97318524493969) (lf 16846119115) (lf 1139548161054572732) (lf 15033172035)) (node (lf 12550824107) (lf 61029942616135) (lf 3227973) (lf 12550824107))) (node (node (lf 116560313417877) (lf 7315497035) (lf 1135039063399416012) (lf 3506557)) (node (lf 15637749927) (lf 14564384979) (lf 16712130775) (lf 15033720928)) (node (lf 92487031301390908245950482) (lf 123709890977997) (lf 8658034785) (lf 126458467762266)) (node (lf 16980091061) (lf 1044962122311188646) (lf 3473751) (lf 16980091061))) (node (node (lf 1532043) (lf 1843401) (lf 16175177961) (lf 119856431841296)) (node (lf 129204361715851) (lf 66526963769369) (lf 136905775325369) (lf 1425509)) (node (lf 12416622741) (lf 9298167940976811278492) (lf 3375385) (lf 131956831289446)) (node (lf 680003) (lf 136904835915945) (lf 3539297) (lf 680003))))) (node (node (node (node (lf 1138823) (lf 1679561) (lf 1117020816129196200) (lf 3424615)) (node (lf 1286173) (lf 1974417) (lf 64329148424243) (lf 133050571571216)) (node (lf 1417261) (lf 123709622509769) (lf 1121531563521802424) (lf 16644423800)) (node (lf 34638441930791) (lf 1843297) (lf 3522845) (lf 133056611369066))) (node (node (lf 900812294652502150) (lf 1646665) (lf 138004481532075) (lf 3441009)) (node (lf 1466531) (lf 133605092925651) (lf 9076897096180008894642) (lf 138548666662936)) (node (lf 96768768688294) (lf 9150593986187843141784) (lf 68726792364093) (lf 119859250413626)) (node (lf 16711622809) (lf 133606435250403) (lf 3359035) (lf 16711622809))) (node (node (lf 5570207763) (lf 12175328511995280900106) (lf 68726792233005) (lf 3449251)) (node (lf 783718705347707014) (lf 14564368533) (lf 136905641320629) (lf 138548935098396)) (node (lf 16174686381) (lf 68725987057755) (lf 1056831) (lf 16643981379)) (node (lf 68723570860077) (lf 13208364209916567371814) (lf 3211591) (lf 68723570860077))) (node (node (lf 14362542214) (lf 15906480331) (lf 7584211047) (lf 3473791)) (node (lf 15637881001) (lf 16577650887) (lf 2039929) (lf 16241279011)) (node (lf 1482805) (lf 139103053766813) (lf 3350935) (lf 138553095848026)) (node (lf 139100905906333) (lf 62129454243913) (lf 3440987) (lf 139100905906333)))) (node (node (node (lf 4765048839) (lf 1630279) (lf 59930565173323) (lf 3359083)) (node (lf 14832345229) (lf 15101141137) (lf 1666395090623021106) (lf 11678187544)) (node (lf 4094042157) (lf 119311441666201) (lf 16980599019) (lf 14362001462)) (node (lf 1396149973036711974) (lf 12986944728738600517664) (lf 3260709) (lf 136355548954736))) (node (node (lf 1155211) (lf 12101532535098123534344) (lf 1126029664986939562) (lf 3539313)) (node (lf 1417379) (lf 133055269994707) (lf 68727597867123) (lf 10469425180)) (node (lf 11745444006) (lf 12765570287955625001034) (lf 14020102025498287898684) (lf 128655343566906)) (node (lf 1414164371881812018) (lf 827491) (lf 3506491) (lf 1414164371881812018))) (node (node (lf 10182981059645284720658) (lf 15772377291) (lf 132507057873101) (lf 3187075)) (node (lf 7046766631) (lf 1761367) (lf 139104933028053) (lf 1335350)) (node (lf 8855234388183685070992) (lf 68725718605853) (lf 1720445433782452286) (lf 126458199326806)) (node (lf 12685107373) (lf 128108608413863) (lf 3244363) (lf 12685107373))) (node (node (lf 14564139161) (lf 15906611405) (lf 62129856946281) (lf 85771570872336)) (node (lf 10994736873683535806474) (lf 53332287348809) (lf 13872528070710125199416) (lf 16912769148)) (node (lf 4094107701) (lf 123709890863261) (lf 3514795) (lf 133055940280416)) (node (lf 12617973936) (lf 66528037642313) (lf 3318163) (lf 12617973936)))) (node (node (node (lf 13356032135) (lf 12027664485213765386246) (lf 13355938164155175485482) (lf 3244397)) (node (lf 53328528777241) (lf 50033618231379) (lf 134706483716307) (lf 117657945423896)) (node (lf 12684992683) (lf 136903762026649) (lf 16846315739) (lf 15435874358)) (node (lf 66524279136297) (lf 12987084341976316444704) (lf 3326251) (lf 138555109113976))) (node (node (lf 15944059559947) (lf 1777865) (lf 68727060930667) (lf 3506547)) (node (lf 1482925) (lf 7852433491) (lf 68727329415221) (lf 119857237147676)) (node (lf 97318524526737) (lf 14832853203) (lf 139104127525053) (lf 138550948364346)) (node (lf 12685107371) (lf 1892455) (lf 3547567) (lf 12685107371))) (node (node (lf 117110136348821) (lf 1053962173263995018) (lf 139104396091597) (lf 3416479)) (node (lf 89464347826477860678582280) (lf 1540282755513507922) (lf 1135041812513849524) (lf 14362001443)) (node (lf 32439284424723) (lf 68725718556701) (lf 8658067569) (lf 136353804124246)) (node (lf 139100906021037) (lf 135805189808295) (lf 3359063) (lf 139100906021037))) (node (node (lf 1532061) (lf 1843405) (lf 111225898279995991999184944) (lf 102264245534736)) (node (lf 129205167038635) (lf 66526426882073) (lf 136905775554745) (lf 14362722390)) (node (lf 12685058227) (lf 9298167940976811344076) (lf 3227925) (lf 16241279077)) (node (lf 1507504) (lf 136905372803303) (lf 3473761) (lf 1507504)))) (node (node (node (lf 40133852274697) (lf 15503909063) (lf 130307900137643) (lf 3211631)) (node (lf 417827) (lf 50033618214931) (lf 138005018599635) (lf 128653061865496)) (node (lf 15906250925) (lf 136903761928345) (lf 16846119099) (lf 16643981366)) (node (lf 12416622745) (lf 63229100089443) (lf 3424567) (lf 12416622745))) (node (node (lf 918828891648401546) (lf 15638012041) (lf 68726792478765) (lf 3252619)) (node (lf 56628540153895) (lf 14832804051) (lf 112434676543674628493180980) (lf 128653330300956)) (node (lf 132503030849705) (lf 1126020867820241098) (lf 1139548160517701820) (lf 15435874371)) (node (lf 16845856939) (lf 61029942616103) (lf 3260741) (lf 16845856939))) (node (node (lf 1253511) (lf 7315628109) (lf 1080994218401956012) (lf 3359103)) (node (lf 12416589993) (lf 135804250415303) (lf 16577880295) (lf 15436374118)) (node (lf 133603213615283) (lf 139103322218715) (lf 8657969249) (lf 128657491050586)) (node (lf 12684992669) (lf 1108013067185733798) (lf 3490135) (lf 12684992669))) (node (node (lf 1794187) (lf 1974473) (lf 16175177905) (lf 123154966773776)) (node (lf 129205167022219) (lf 66526426767385) (lf 136905641107641) (lf 15436464230)) (node (lf 16443187381) (lf 9298154428528259072156) (lf 3522841) (lf 133056342933606)) (node (lf 811075) (lf 136905372803273) (lf 3195235) (lf 811075))))) (node (node (node (node (lf 1335431) (lf 1745097) (lf 1117024664621220008) (lf 3457383)) (node (lf 10478164998020239958036) (lf 16175079629) (lf 1666395641519816786) (lf 138548129792016)) (node (lf 4094009387) (lf 136904298930391) (lf 1121531562716496056) (lf 16912859260)) (node (lf 11437260579666835947558) (lf 53332555800609) (lf 3178789) (lf 136355146301546))) (node (node (lf 1138699) (lf 5973286983) (lf 1126029664987136202) (lf 3457393)) (node (lf 1859747) (lf 133605361361107) (lf 9224471048769685307570) (lf 10469269532)) (node (lf 96768768688294) (lf 1794139) (lf 14020102025498824900700) (lf 123157785346106)) (node (lf 136901614182553) (lf 128658297348258) (lf 3391803) (lf 136901614182553))) (node (node (lf 5570453523) (lf 14698520779) (lf 110016382146554406048989228) (lf 3473785)) (node (lf 1035920284480454790) (lf 16443482325) (lf 139104664576213) (lf 1425443)) (node (lf 11879653521) (lf 53332555816989) (lf 909407) (lf 16912449603)) (node (lf 68723570860061) (lf 13208364209366475784230) (lf 3342663) (lf 68723570860061))) (node (node (lf 1253401) (lf 1810637) (lf 7449960551) (lf 3506559)) (node (lf 1400875) (lf 1108004270019068102) (lf 66528306077785) (lf 16241680498)) (node (lf 3825639475) (lf 139103322218709) (lf 3416479) (lf 126458870415456)) (node (lf 9298010295745849426076) (lf 62129454243881) (lf 3473755) (lf 9298010295745849426076)))) (node (node (node (lf 1122439) (lf 56630687899719) (lf 59930564976683) (lf 3391851)) (node (lf 121508719730837) (lf 16175079569) (lf 135806129692899) (lf 10200989720)) (node (lf 7315267629) (lf 136903762043033) (lf 16980599003) (lf 14630469686)) (node (lf 1515577) (lf 106390194929471084095537184) (lf 3309861) (lf 138554572243056))) (node (node (lf 1400971) (lf 1646791) (lf 9224435015574619766954) (lf 3359091)) (node (lf 1482915) (lf 133055538430163) (lf 66528306159701) (lf 102265050841116)) (node (lf 1450033) (lf 1558297154291458130) (lf 139105067180253) (lf 131953878499386)) (node (lf 1414164371881812010) (lf 860261) (lf 3522875) (lf 1414164371881812010))) (node (node (lf 10182981059645553156114) (lf 14698504331) (lf 132507057873069) (lf 3219847)) (node (lf 3825606697) (lf 52232775721043) (lf 139104933028021) (lf 12482723875)) (node (lf 1466419) (lf 68725987057749) (lf 2056439) (lf 128657222615126)) (node (lf 12685107357) (lf 135805190037703) (lf 3342667) (lf 12685107357))) (node (node (lf 119309428007061) (lf 15906480269) (lf 62129856946225) (lf 10939924496)) (node (lf 102816082665643) (lf 66526963769431) (lf 13872528070710125068344) (lf 1425462)) (node (lf 7852204085) (lf 139103322218653) (lf 3547567) (lf 136354475212896)) (node (lf 12617973936) (lf 66528037642281) (lf 3375457) (lf 12617973936)))) (node (node (node (lf 13745036271623) (lf 12027736542807803314182) (lf 130307900334283) (lf 3309933)) (node (lf 53328528777233) (lf 63227757764691) (lf 134706483716275) (lf 119856968712216)) (node (lf 15906218155) (lf 136904298930377) (lf 16846315707) (lf 15704342582)) (node (lf 66524279136281) (lf 15101305049) (lf 3162419) (lf 66524279136281))) (node (node (lf 42333143965709) (lf 1908937) (lf 62129722712141) (lf 3539315)) (node (lf 98967590600866) (lf 6241853525) (lf 68727597867093) (lf 123155772080156)) (node (lf 132503030849709) (lf 14832853195) (lf 1139548161054703836) (lf 14362001475)) (node (lf 138001394393259) (lf 61029942616163) (lf 3178821) (lf 138001394393259))) (node (node (lf 116558702772373) (lf 1679437) (lf 139104396091565) (lf 3441021)) (node (lf 11879653543) (lf 1540282755513507910) (lf 16712130803) (lf 14362632278)) (node (lf 63225878470707) (lf 68725718491165) (lf 8658067553) (lf 138552827412566)) (node (lf 139100906021021) (lf 1108013067185963206) (lf 3408215) (lf 139100906021021))) (node (node (lf 1794205) (lf 1974477) (lf 13577380161132323242032) (lf 9664225296)) (node (lf 102816082649227) (lf 66526963769429) (lf 136905775456473) (lf 14631157850)) (node (lf 16443154611) (lf 8265136760400524181660) (lf 3277077) (lf 16912449637)) (node (lf 581699) (lf 132506789404873) (lf 3490145) (lf 581699)))) (node (node (node (lf 84122371432583) (lf 14430036103) (lf 138004481728715) (lf 3285391)) (node (lf 811043) (lf 63228026183699) (lf 9224480056519836844242) (lf 131951596797976)) (node (lf 12684992653) (lf 9150593986187843240136) (lf 9298289549712696230074) (lf 16912449590)) (node (lf 16711622837) (lf 106993846205060452603936802) (lf 3473719) (lf 16711622837))) (node (node (lf 918828892453707914) (lf 1663051) (lf 59930564993069) (lf 3375481)) (node (lf 56628540137479) (lf 16443416787) (lf 112434676557187076642734132) (lf 131951865233436)) (node (lf 11879702673) (lf 1810525) (lf 1139544861982818492) (lf 15704342595)) (node (lf 1126003273486450858) (lf 57731273252903) (lf 3293509) (lf 1126003273486450858))) (node (node (lf 1761433) (lf 12249124504285601153036) (lf 1135037413930401964) (lf 3383707)) (node (lf 11879653513) (lf 135804116164807) (lf 16577880279) (lf 15704342563)) (node (lf 102266662445218) (lf 139103053766869) (lf 3162371) (lf 131956025983066)) (node (lf 16980091053) (lf 1108012517094375590) (lf 3539287) (lf 16980091053))) (node (node (lf 1794235) (lf 1646737) (lf 16175145137) (lf 126453501706256)) (node (lf 6862972516324592599178) (lf 123709622509781) (lf 136904835801273) (lf 15704899690)) (node (lf 12685058197) (lf 6510338139) (lf 3391773) (lf 136354877866086)) (node (lf 630857) (lf 136905372803241) (lf 3309923) (lf 630857))))) (node (node (node (node (lf 1335435) (lf 1745101) (lf 1925227) (lf 3506535)) (node (lf 10478164998020239958028) (lf 15101173905) (lf 1666395641519816754) (lf 85772107743256)) (node (lf 3020251149) (lf 123709622509721) (lf 1121530463204868280) (lf 12482723894)) (node (lf 1396149973103861810) (lf 70925010313249) (lf 3195173) (lf 138554169589866))) (node (node (lf 2885787659) (lf 7047028807) (lf 1126029664987136170) (lf 3482023)) (node (lf 10773348927599370633250) (lf 133605361377491) (lf 9224480055968940048562) (lf 10940022812)) (node (lf 11812593834) (lf 51133398278219) (lf 14020102025498824900668) (lf 12483076154)) (node (lf 1116994424494424216) (lf 133056343859362) (lf 3440955) (lf 1116994424494424216))) (node (node (lf 15944596496403) (lf 15772262603) (lf 110016824868412175078228012) (lf 3506553)) (node (lf 1384489) (lf 14832803989) (lf 139104664576181) (lf 1425571)) (node (lf 16174686377) (lf 68725718605909) (lf 909375) (lf 119861129461846)) (node (lf 11658617006051033448476) (lf 135805324288227) (lf 3424585) (lf 11658617006051033448476))) (node (node (lf 10330573028833030774804) (lf 1941709) (lf 1648379043718709350) (lf 3539327)) (node (lf 58827831877675) (lf 1777753) (lf 66528306077753) (lf 16644333688)) (node (lf 4094074931) (lf 123709890928797) (lf 3449251) (lf 128657893703776)) (node (lf 4228341815) (lf 66527500755017) (lf 3490139) (lf 4228341815)))) (node (node (node (lf 1368199) (lf 47833655336967) (lf 13355938164705535475786) (lf 3457387)) (node (lf 990895282651824268) (lf 1080987069563076752) (lf 135806129692883) (lf 102264782405656)) (node (lf 7315365933) (lf 136904298930389) (lf 16980598971) (lf 15033172022)) (node (lf 66524279136309) (lf 12987084341976450695200) (lf 3326245) (lf 136355683172466))) (node (node (lf 1663115) (lf 14564270279) (lf 1126029114627145898) (lf 3391859)) (node (lf 1417385) (lf 133055538446547) (lf 66528306159669) (lf 10469531676)) (node (lf 62125695672337) (lf 1558297154291458122) (lf 139105067180221) (lf 133053390143546)) (node (lf 1414164371814629418) (lf 893029) (lf 3326269) (lf 1414164371814629418))) (node (node (lf 99516339658901) (lf 15772246155) (lf 139104127639757) (lf 3375485)) (node (lf 7046832169) (lf 48934106587207) (lf 1135043461982863540) (lf 12483584058)) (node (lf 32439284441139) (lf 68725987057741) (lf 2048246) (lf 131955757547606)) (node (lf 16980091067) (lf 135805190037671) (lf 3457357) (lf 16980091067))) (node (node (lf 972878684850651272) (lf 1663175) (lf 62129722695729) (lf 11678122000)) (node (lf 96218878664843) (lf 53332287348761) (lf 13872528070709319761976) (lf 12483674170)) (node (lf 7852171285) (lf 139103053717661) (lf 3383707) (lf 138553498501216)) (node (lf 1540280) (lf 62129453998121) (lf 3408225) (lf 1540280)))) (node (node (node (lf 40133315338247) (lf 14430052551) (lf 130307900334251) (lf 3342701)) (node (lf 53328528744465) (lf 63228026200147) (lf 135805995344083) (lf 123155503644696)) (node (lf 12685025453) (lf 123709622395033) (lf 16846250203) (lf 16107044918)) (node (lf 66524279119897) (lf 15101296856) (lf 3359031) (lf 66524279119897))) (node (node (lf 42334217707533) (lf 1646729) (lf 62129722712109) (lf 3309941)) (node (lf 1368103) (lf 7852466261) (lf 68727597867061) (lf 10469810204)) (node (lf 11879702697) (lf 14698569931) (lf 1139548161054703804) (lf 14630469699)) (node (lf 16845873339) (lf 57731273482311) (lf 3195205) (lf 16845873339))) (node (node (lf 116560313385109) (lf 6241755211) (lf 139104127393965) (lf 3473789)) (node (lf 12416524455) (lf 1540282755446358086) (lf 16712130791) (lf 14631067738)) (node (lf 63225610002451) (lf 123709890978005) (lf 8658034801) (lf 123159932829786)) (node (lf 12685058205) (lf 1108013067185963174) (lf 3424599) (lf 12685058205))) (node (node (lf 14698127499) (lf 1679505) (lf 13577380161132323209264) (lf 117657408552976)) (node (lf 129205167055019) (lf 66526963769417) (lf 136905775456441) (lf 15033811040)) (node (lf 12685090997) (lf 9298167940976811344028) (lf 3293461) (lf 128658296356966)) (node (lf 614467) (lf 132506789404841) (lf 3514795) (lf 614467)))) (node (node (node (lf 110512261243017) (lf 15503777927) (lf 138004481728683) (lf 3375473)) (node (lf 1368227) (lf 102157552558725185994768402) (lf 9224480056519836844210) (lf 133051108442136)) (node (lf 15906349229) (lf 8265118743802991411352) (lf 2072701) (lf 12482797626)) (node (lf 12416524441) (lf 106994141352965631956762658) (lf 3506487) (lf 12416524441))) (node (node (lf 11879456909) (lf 58829979623499) (lf 68727060930637) (lf 3408249)) (node (lf 127005338443943) (lf 14832836821) (lf 139104933028083) (lf 133051376877596)) (node (lf 16174686383) (lf 53332555817045) (lf 1056879) (lf 16107044931)) (node (lf 1548349) (lf 61029808365639) (lf 3342661) (lf 1548349))) (node (node (lf 14429659271) (lf 1679563) (lf 1135039063399170220) (lf 3408255)) (node (lf 15637815465) (lf 14430134471) (lf 16577781975) (lf 15704809578)) (node (lf 133052988022946) (lf 121510733455517) (lf 3187075) (lf 133055537627226)) (node (lf 16980091037) (lf 1908841) (lf 3359067) (lf 16980091037))) (node (node (lf 14698373259) (lf 1974497) (lf 132506990739632) (lf 128652524994576)) (node (lf 8633859947400709554314) (lf 136903762043093) (lf 1121531563521933528) (lf 16107552880)) (node (lf 16443220149) (lf 6510338135) (lf 3440925) (lf 138553901154406)) (node (lf 696397) (lf 1117024664621465768) (lf 3342691) (lf 696397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8223cac3af088d 0x8b413847978466 0x1bec23186fe8f33 0x1e7632e86008f37) (w 0x1e7e3b283e10ed9 0x188a3d0c6430c81 0x8223d1c6410c86 0x190c2f8430b8616)) (q (w 0x13b43d2c3910c82 0x1ea61f084e88f4f 0x1eae2b7865b0a95 0x17b23d6c65d0c79) (w 0x197432d47af8cba 0x1ece2a585ed0f63 0x1e7431e47b58722 0x1ede32e85a28f3b))) (q (q (w 0x17ac2c647b98bda 0x1eee10080a70b7a 0x152c3d8c7b10c79 0x1efe3d484630f7b) (w 0xcea3d6c7ad0b2d 0x36420247c18496 0x1f1612f87968f87 0x196c3e3c65d0c3d)) (q (w 0x9dc13e82088f93 0x16e431d86128f97 0x4aa223c201088e 0x19942a545b981ee) (w 0x152c2b686668c27 0x1f3e10582708f9b 0x1de23e8c0970721 0x1d1a3bcc46108ca)))) (q (q (q (w 0x1d5a3e9c37d06fe 0x1f4e3e987490702 0x223eac7c504e1 0x192c2ca47d78146) (w 0x8c41e584028b2b 0x12dc0e085268fb3 0x1f1c30047db8aa2 0x1e8c239460188e2)) (q (w 0x154421983e109de 0x5c40ae47dd88ca 0x44c08a85368fbf 0x1acc12586ba8fc3) (w 0x1f961f9847e8fc7 0x12822b9c63b0ae5 0x66c05a47e7897e 0x1fae09f81f28fd3))) (q (q (w 0x1fb632886530bdd 0x153a3f7c1a303d9 0x1b5400447f189be 0x1fd62b7864e8fe7) (w 0x166a3fbc5f70be9 0x19742ef459b8ace 0x16923fdc5ed0ff3 0x1b5c00445a58ca6)) (q (w 0x1ffe3fc864e8ffb 0x20063b183810ea9 0x22401c6eb0011 0x1b3c00448058db2) (w 0x792404c071100f 0x202e0f781f3022e 0xd94406c2790411 0x20461cb880f86d2))))) (q (q (q (q (w 0x152a409c3591019 0x9cc10448158cc2 0x206618b8311102f 0x1f342d0481b9022) (w 0xda41b282088f9b 0x207e08d81f0903b 0x1fa2410c1dd0a76 0xc0418547e9833e)) (q (w 0x1c2c1c0870c8603 0x208e03d80088617 0x20963b7837d0ec5 0x622413c65d0b2d) (w 0x1db438784ed0f5a 0x15ae2b5859e9053 0x14341ad87c50675 0x20b632185d69057))) (q (q (w 0x18f4417c65d0ba5 0x20ce36580089063 0x49a41ac6270cc5 0x4c40f8483781de) (w 0x82241dc1dd1073 0xbb438d436186c2 0x17b241ec70f0e16 0x194c328483f905e)) (q (w 0x72409b80b49083 0x45c39086d50de6 0x1c1409880b49087 0x4c437748458dd6) (w 0x1c12423c6cf0fd2 0x2d2422c845026e 0x16d410048498daa 0x213637580b49097)))) (q (q (q (w 0x163a427c0790fad 0x153a2b1c0a70ac6 0x4440de458f8a1e 0x1c941bf872090a3) (w 0x1f403c87fc90a7 0x215e03c800890ab 0x216628c80f70855 0x7b242dc50d0a9d)) (q (w 0x16942cc485d827e 0x207242fc18b0356 0x194c2f048618512 0xcb4432c5d510c7) (w 0x1e32433c29905ae 0x4fc3c6486984fe 0x156c3b6486b8e0a 0x50c0f8486d8aae))) (q (q (w 0x162438c1dd10df 0x2360be82c7011a 0x22439c24d0675 0x8d420148758d8e) (w 0x118c3c0487788fe 0x15643c5487988ca 0x1892436c86d0ed2 0x118437e46258ad2)) (q (w 0xbb4381487b8dfe 0xd2c3ab487d8de6 0x10aa43fc6b50ede 0x117a440c113023e) (w 0x81c147488384ce 0x36c0f84885840a 0x13ce0bd84f3034e 0x1dac32084ab09d9)))))) (q (q (q (q (q (w 0x1d9431184db0ace 0x15142a087dd08ea 0x1e7c23848878866 0x15bc3b5861f09b6) (w 0x62441485970956 0x4b409480b70e1e 0x15142a082f3110e 0x10cc3b6818d0a92)) (q (w 0x1974305459786fe 0x11c43d184ee9053 0x222602d8822910f 0x1a5a445c6d90fa6) (w 0xdfc165888b0b2e 0x4ac09a81008b2f 0x1f4031800f0252 0x165c3b4888900f6))) (q (q (w 0x1dbc36c82cb0fa6 0x69a2cbc37f0ece 0x1bda445c0af0166 0x18c22cbc37f0b2e) (w 0x45422e488d8c86 0x1bdc23f812504ce 0xf7c3cf80b70ed2 0x18f42cc84eb030a)) (q (w 0x18b4317856f0aca 0xe6c2a48541090e 0x1dbc25587670eca 0x97c129488f8eda) (w 0x4fc37b489184e2 0x18f4275879f0ed2 0x121c447862d0ade 0x1d9c3b2839b0a82)))) (q (q (q (w 0x223e3b6876f0956 0x104423987c70c15 0x4fc3b484330f3e 0x6f4072802d01fe) (w 0x15042a6812d03d2 0x1f1e3b386d90a8a 0x10c4219847f0ed1 0x2256132845c9127)) (q (w 0x1da419d889788fe 0xca4148879f0eae 0x103c24284eb047a 0x1594305862d0c7e) (w 0x149c32786510ade 0x5dc0d380e31126 0x222c3e381f1037e 0xe6c2a285410a9a))) (q (q (w 0x1dbc25587670eca 0x554392814d0eda 0x1dac0c684df111e 0x165c3a4870f09ba) (w 0x72c42881f08653 0x55439283290fd2 0x6342a6888f029a 0x1dac38784df0db2)) (q (w 0xca62cb874909ba 0x1662305c65d0c59 0x1fd4316479f8ca6 0x71424385290f8f) (w 0x9c23f4c54102aa 0xd443f447f5843a 0x21460bb81e48fd3 0x1952447c7b70c79))))) (q (q (q (q (w 0x226632085290ace 0x1dea44dc0610011 0x1d4244ec4df09ba 0x227644e874b09b6) (w 0x150421983e1110d 0x4ac37948878a8a 0x404030800f113f 0x1f403d888b0012)) (q (w 0x2b40d348a18b2e 0x18441148a38152 0x228645188a0914b 0x2284444805d0da9) (w 0x18442a48898b2e 0x18b424381550e46 0xbe4276863d0ade 0x12ac02e86950c5b))) (q (q (w 0x1c343ac875f0736 0x1f4c3ad84df09ba 0xdf40c685411112 0x1bac45248558652) (w 0x165c42a88250eaa 0x1d4c45287608dd7 0xca41be86eb0dce 0x4fc23f43298b2e)) (q (w 0x10cc3a786f30b2f 0x15bc327852b0862 0x5541a881ab0b46 0x1d442986b1038a) (w 0x1f4c2a4854100fa 0x1d543a6870b0e92 0x136427b84d50ea2 0x4a437b46eb8652)))) (q (q (q (w 0x8f43e74853816e 0x181420783c510ab 0x16742b285690c1a 0x224c42981890b32) (w 0x1bda429c5490a8a 0x2d41cd88530262 0x1d9c38787650ed6 0x1bac1bf86d90ede)) (q (w 0x135c0c6819d0342 0xca619484f709aa 0x2122375c07d0e41 0x192c2ae485381b6) (w 0x29c00085851113 0x12b625684ec8b0b 0x18ba449c2f909d9 0x182c31e48a18ca6))) (q (q (w 0x15942cc81869147 0x13b22b2c5490c5e 0x122416681870f5a 0xb362a485410aca) (w 0x15963be84df0ea5 0x159426b84d90e95 0x135426c87508acb 0x1e3c26e87528c5f)) (q (w 0x137438c477d8c5e 0x157400048a78e16 0x8b4110455d8abe 0xe4e17c83928abf) (w 0x7cc08b8101113d 0x1f436a800f03de 0x1882454c07b0fe6 0x22b629588ab9082))))))) (q (q (q (q (q (q (w 0x22a63e983291151 0x402457c1bf03dd 0x7bc0f9812b022e 0x1ec402807d001e) (w 0xca41bf86d90fa6 0x12ac24448b19152 0x6243d684ee9167 0xdfc45886f68f5b)) (q (w 0x1f43e948a99152 0x157e2af82709163 0x4a445ac1110201 0x3c37988b78256) (w 0x28409548b98012 0x22de45b88bb813e 0x1b3c1cd84ab0fd1 0x1b2c36d86e50d4e))) (q (q (w 0x201400486e70dbe 0x1445246cf9006 0x1d403d807d0d9e 0x22a426e84df09b2) (w 0x1a540ca862c8d9f 0x12ac386854100ba 0xdf43af84d90ec2 0x1d643af839b09ba)) (q (w 0x137426f837d0eb6 0x169c45781aa8c5b 0x55424386310ace 0x87444845678a92) (w 0x159c392885700f2 0x1d943b5839b0956 0x1b643b3870f0eda 0xca436788250c5a)))) (q (q (q (w 0x22a426e84df09b2 0x159e13d82088653 0x18b62a48155035d 0x14aa2b6c56d0b59) (w 0xd440e284250862 0x87c3aa86b1074e 0x15042a68271043a 0x12ac29445ad86fe)) (q (w 0x1d42d680088c63 0x1ff22d6c4810652 0x16b43e98271043a 0x1843fe45ad86fa) (w 0x92c1be87d30d9f 0x284194802d0b5a 0x15be2d1856f0c9e 0x18b22d1c1951125))) (q (q (w 0x1f4a2b7c0e50ade 0x1fd22d6c37f0dd6 0x18b601680090496 0x2842b785ad0652) (w 0x1c8c07b86f48b5b 0xdf4194856f0b5a 0x1c2c050862c8adf 0xdf42b7870d06fe)) (q (w 0x44138456f8652 0xb4375c7f30b5b 0x18b41bf83290496 0x1d7a316c0a10652) (w 0x18b43f4c7d309ba 0x10ba2b7c37d0ade 0x1534372824b074e 0x9c4009889e8c5b))))) (q (q (q (q (w 0x1374125807b0fe6 0x22741d987e90c5a 0x15bc1bf837d0652 0xf361e682708c5b) (w 0x1b54125842f074e 0x15bc1bf83290a9a 0xe9a3f4c62d0902 0x1edc32747f5814a)) (q (w 0x1fd4125842e904b 0xca42a687e909be 0x1fa631684810ade 0xe9c217824f1135) (w 0x1fa43e986d709be 0xdf42b7862d0902 0x1672194c3290a9a 0x93c13845698ad2))) (q (q (w 0xb4017842e8adf 0x6b2316c54d0b3b 0x92c13847e981ca 0x55425582cc9127) (w 0x229612587d2913f 0x109a454c3e109dd 0x3dc09348bd8892 0x230636c889a917f)) (q (w 0x1b5a461c8a5005e 0x230c1be889b0496 0x14d236bc8a5005e 0x8ec28348c38892) (w 0x231626c870a8477 0xe9a463c1550915 0x226a464c4d709aa 0x1fd421780a1005a)))) (q (q (q (w 0x15343e984df09ba 0x85c14748cb8dae 0xd741b0421784e2 0x1fcc1bf880486c3) (w 0x1ec13882e30022 0x1b5e46586d7119b 0x14e2465c2c109a1 0x189c30748cf8952)) (q (w 0x14d2468c5a90c1f 0x49a469c53b02fe 0x45c09348d58236 0x35409348d78226) (w 0x35400780c491b3 0x4aa46dc1270256 0x181246ec8b7005a 0x5fc26845698ad2))) (q (q (w 0x1b1a46fc53b0a6a 0x6aa470c0091176 0x18447048e382aa 0x49c38048e5805e) (w 0x23a6372889a91cf 0x226a475c1270dd9 0x194c30646cb8d96 0xb8c47282708c1b)) (q (w 0xd74152833a91cb 0x23343e948ed8a9a 0x5cc0ae48cd91ca 0x1bda477c539094a) (w 0x1b5c3e9824d116e 0x23c6472837f119a 0x23c2477c54d11dd 0x1f4c1268009001e)))))) (q (q (q (q (q (w 0xdfc46686d911ca 0x1b6647287d300fa 0x102478c2bd0555 0x11ec22d48f3828a) (w 0x23de02d800891eb 0x22e2458c8e51161 0x1b5c3e988cd049a 0x239445886d90daa)) (q (w 0x1b5e162853a8dab 0x17222e8c64b0ba1 0xd5c40945c98c96 0x14e2409c3970db3) (w 0x150445448b1839e 0x22e605b81889153 0x11d2466c4330a55 0x190c30148e58866))) (q (q (w 0x23e610d82708c07 0x82240bc279102d 0xbf41cb48fb86b2 0x23fe016812691fb) (w 0x822480c2bb072d 0xb041cb49038582 0xbf41818208920b 0x242618a8208920f)) (q (w 0x8222f0c79f0bc1 0x5ec269479f8576 0x23ea485c4ff0a0a 0xbcc27648fb86ae) (w 0x243e25484fe921b 0x13fc28180e30801 0x244e06f85049223 0x207a48ac0f90255)))) (q (q (q (w 0x2240fc883023e 0x5dc0f846898d12 0x11d248cc1f3122f 0x22242da491b8c3e) (w 0x542dac2010002 0x1a402480470036 0x7ba00ac09100ce 0x6e3ef815d02e6)) (q (w 0x11e0a781530b09 0x1260e781cd06f5 0x69a054c0a90011 0x16160f881ef01b6) (w 0xe5a444c2890411 0x81c190891d84ca 0x45c0f7491f8406 0x223c454492183e6))) (q (q (w 0x248e1198396911f 0x1c8a492c2c10a69 0x1d62493c7210702 0x1bd2494c74b0702) (w 0x1a52495c6f30702 0x14aa496c6930702 0x24be2a084330696 0x24c63a783810eb9)) (q (w 0xdde1bb820706f1 0x153a1bcc5f70c51 0xb1424e462989ba 0x24d61ad85389267) (w 0x24de27f80e30a05 0x6b249cc5390e09 0xf443fa493b838a 0x152c3d884ec927b))))) (q (q (q (q (w 0xe3249fc4ab0f63 0x218c32f49418f66 0xd0c2a5832b1287 0x1a24a2c37d0aaa) (w 0xe9a00cc0190332 0x61a034c4dd09be 0xa640aa832d0bc2 0x8b41ed43a783ce)) (q (w 0x51c23f45e1846a 0x1184219840e928f 0xb5441f83909293 0xa6c14985b49297) (w 0x253626b85008b6b 0x253e18b83110411 0x2222484c30f1211 0x1e942774889850a))) (q (q (w 0x153a3d2c3e105f2 0x142429a49518a2a 0x5460a887ba92a7 0x4aa4aac343065d) (w 0x1fec1c648d991b2 0x17dc31947fb865a 0x17324abc5e7090a 0x412185610b62)) (q (w 0x113e227842492b3 0xde42fa495b848e 0x25761f1847086f3 0x176a3e6c7cd030d) (w 0x257e0c3856b8ad6 0x1aa2331c6630a95 0x1124382496180a2 0x5c422680b492c7)))) (q (q (q (w 0x259628189371222 0x155c2a889630dfd 0x24c03886a892c7 0x25a60ef81ee92cf) (w 0x25024b5c65f0a95 0x754354496d86a2 0x7561a183450e0a 0x25be19e83431272)) (q (w 0x194632886530cbd 0x25c6292865f8a96 0xb522dfc5bf0401 0x25ce2f6865d0ba6) (w 0x153a4bac399085d 0x25e626e89778a22 0xf042a588350c09 0x20d637f879b07c2))) (q (q (w 0x25d21ddc3bb0311 0x1e742774975822a 0x1bfc3cd83e10782 0x18041e0479d8df6) (w 0x25ee26a89768c03 0x14924bec47909fd 0x1c141a183890fda 0x9c24bfc4a9098a)) (q (w 0xe224c0c9790442 0x260e32d87af8f5e 0x259637b830f12c9 0x14aa2edc5f70bb5) (w 0xb22328c54b0ca2 0xb2619e834b12c2 0x258616082c5072d 0x14e40b981b102b9)))))))) (q (q (q (q (q (q (q (w 0x10bc08a845f103a 0x207a4c2c511094a 0xc440f783970a66 0x1e740c681950d16) (w 0x81c36389850732 0x15b4333479d8dda 0x25fe218897e930b 0xf843d487a308e1)) (q (w 0x1e8e37d86ff0f36 0x10c44bf86f704fe 0x24ac37a84d50e06 0x1bda4bfc4a909ba) (w 0x25fc43e8987872e 0x135426e82c1058a 0x2626316887492ff 0x262e0f381cf0ddd))) (q (q (w 0x196c4c6c6ed0a96 0x26244bb498f8cba 0x16824c0c981082a 0x6543e645a18b66) (w 0x208e36388229313 0x25ca4c8c01105c9 0x18024b9c3890f9e 0x1bfc1f082710416)) (q (w 0x264e0e281aa8c03 0x176616a86270bb1 0x144416287c112fd 0x26561bc838892ff) (w 0x3f44b7899788e2 0xf841cc842f022a 0x1b1c37f879b0c02 0x1bdc00186fb0862)))) (q (q (q (w 0x10bc0dc80fc9333 0x26760a381f09337 0x7c24cdc4991335 0x1964295899f837e) (w 0x11ec1c485f50bee 0x266422487050686 0x25fc38184310a22 0x21f449586f51302)) (q (w 0x25dc26e84d50dee 0x25bc47787049333 0x23be363833d0686 0x1bfc3cd83e1132d) (w 0x7ca4d0c6fb0862 0x177c4aa49a3831a 0x7ca4d2c5ed0cba 0x16c34549a781c6))) (q (q (w 0x26964d283889353 0x135443e892b0dea 0x2684224870509ba 0x266411e841511de) (w 0x1c0c28886f710fa 0x24ac37a897f09aa 0x1e72477c97709ba 0x25fc26a87030f9e)) (q (w 0x23bc13f88ef12ee 0x266617989a88f3b 0x135438186f30f3a 0x1e764bb84dd1302) (w 0x18f4277818d03d9 0xd2c19785df0cba 0x46c08f80730d52 0x26a637a851f08be))))) (q (q (q (q (w 0x26a4382881d1161 0x207429c49a98a22 0x574059817308be 0x1b1c37f83e11352) (w 0x178a4d4c6fb0a22 0x13bc19786410c86 0x81c13f89a89357 0x137449584d50e06)) (q (w 0x8f420a84a51332 0x1bcc28888ef0f3a 0x25fc26a870309ba 0x117a3cec98112ee) (w 0x10c43cd860112ea 0x14444cd46018df6 0x7140de86ee91df 0x19642954975837e))) (q (q (w 0xe244ccc5f50bee 0x105c4ba833b067a 0x180422688ef094a 0x1aa437b86d510fa) (w 0x23b41af83570e0a 0x10c428886c70676 0x1c0c26e8003040e 0x26044bb897f09aa)) (q (w 0xb9c1cb46018f3a 0x1e74125860091db 0x1e7626d854e8c03 0x1bda300c5110c02) (w 0x1bfc488855b1212 0x1c142aa896491df 0x12841d188ef0892 0x1c0c26a84c1093a)))) (q (q (q (w 0x1b1c103860112c6 0xc1448846018a22 0x1804133820891df 0x1bfc2ad89a08c03) (w 0x1f4377496586fa 0x1f263e4854a92eb 0xf842ad861f08e1 0x26061f083c092ff)) (q (w 0xfe41eb80d70a09 0x11c445585249337 0x26a610f83dc9343 0x1f0e1ea87c307b9) (w 0x25924d6c3f309fd 0x259622887050686 0x117c29c898f12fd 0x258c218887d12ca))) (q (q (w 0x1bec38186ff0f36 0xaec37a892b130e 0x99c10482a50572 0x136c300848f0a22) (w 0x25964bb84d509ba 0x25fe110856f0011 0x174a4c7c5ed0711 0x26c616989af8f5e)) (q (w 0x258c43e83430de6 0x1bd449589870e06 0x82415282b90576 0x2594224844b0e0a) (w 0xa444bb84dd09aa 0x12fc4a946018c02 0x226e363889a92c7 0x258a4b2c1e712e9)))))) (q (q (q (q (q (w 0x156c38286f7103a 0xd6419d49638aa6 0x12a429443598492 0x261e4d782d492eb) (w 0x111a2dec5bd0401 0x260c2a54447821a 0x179e2fb85e69307 0x1bea4c2c9850a95)) (q (w 0x1e6c4c14835906a 0x1bba4d9c343135f 0x26de37689b583ce 0x25524dcc35d12a5) (w 0x26140d549bb8bc6 0x1bfc3cd8980930b 0xd5c37b49818df6 0x1bcc495837f0f82))) (q (q (w 0x26fe1b28952937b 0x156438286f7098a 0x14d438249c18aa2 0x271619e83431387) (w 0x251c23f81430169 0x1ece3d9838e938f 0x25fa4e4c12d08ed 0x1b1c179868b00b6)) (q (w 0x137426a87030de6 0x1764302497f92ee 0x6e425245d99302 0x17641cc81b9884e) (w 0x1bb428881e70dde 0x135438184dd0de6 0x190c2eb82d48c0b 0x25fc302854b0cc2)))) (q (q (q (w 0x25dc26e879b0de6 0x250c19645d78c02 0x1bbc0f386058a96 0x1a2c164805b10ae) (w 0x1b1c17382f3059e 0x65411e89aa8593 0x215c02d868b04e2 0x21a330c33d0d8e)) (q (w 0xd2c04880338066 0x16d40df81cd0d52 0xb4c096843f03e2 0x15fc2e9847708e2) (w 0x18f4321865d0c46 0x1a2c0ca84ef0c82 0x19bc33083970622 0x1be436286f10502))) (q (q (w 0x1bcc37681e70dde 0x15fe26a870309ba 0x13bc0c689c903e5 0x19742dac61f0c7a) (w 0xb242bf854b0cb6 0x175c105820d0422 0x1c1426e86f30dda 0xf843cd8601137e)) (q (w 0x25dc26a87030dfe 0xd5c3e0420d8df6 0x1bd413f820c8593 0x6e2106c5110592) (w 0x1ebc2ef41b98a22 0x9c411e89a48aff 0x6e41cc85d90416 0x21f437681e70dde))))) (q (q (q (q (w 0x137437984d50e06 0x1bdc1a1860112ee 0x1bdc43e89b3041a 0x25dc26e84d5041a) (w 0x175e4c586ec8373 0x6c407e45d9906a 0x109425280310fc2 0x196e2888537084e)) (q (w 0x8f44c68943065d 0xe642ec820b04e2 0x14dc4a9833d0cb6 0x1b1c3cd81b90e0a) (w 0x135438186010a22 0x60c1e141b992ee 0x151c303864709de 0x6f421089728307))) (q (q (w 0x251c0a180b50392 0x12640c183df08fe 0x1bcc28886c70732 0x137426a887d0e06) (w 0x176637681e70dde 0x251c0a380e303d9 0x3cc0d8815b016a 0x1bbc2ec8427094a)) (q (w 0x1bb428886c703ce 0x9401a89588363 0x25447b808712aa 0x6fc05a81d70d52) (w 0x7cc0f78143028e 0x13bc0c681950d16 0xb4c10883b90536 0x1b1c36286f105aa)))) (q (q (q (w 0x16cc2c186ed080e 0x19742ef85d30bf2 0x6c4332854b0bda 0xe242fa85f70c8e) (w 0x1bcc141866f0686 0x137443e81b90df6 0x1354381820d0dee 0x269a0d8c60112ee)) (q (w 0x76405a8947028e 0x6c4382853703ba 0x180428886c70372 0x1f449d86ee8363) (w 0x3942fa85f70b56 0xd7c21583890d52 0x1c143e0824b067a 0x6c437a89651372))) (q (q (w 0x144410686f710fa 0x137437684d50c02 0x20744a941b192ee 0x8360d888168373) (w 0x1c142fb81831365 0xe641c485350bea 0x2714123842504ca 0x60e37d86ff07c2)) (q (w 0x1bd412482650675 0x1bdc43e82750306 0x14440d88209041a 0x1c0c26e86ed0c02) (w 0x205a0c1c97709aa 0x205a0d8c6d5137a 0x13740d8818312c2 0x1c12106c9770a22))))))) (q (q (q (q (q (q (w 0x82437a84c51376 0x190432182470496 0xd7e11e84a90f52 0x190427483df138d) (w 0x92c37a89bb0c86 0x82426484c50e0a 0x21f41af86ff04be 0x109411e820d0dee)) (q (w 0x1b1c0c184a9091a 0x135438186fb0c02 0x14444bb84dd0362 0x1bfc44486f68307) (w 0x60c2ab85591382 0x18044bb84d50e06 0x83610d82e48307 0x60a1afc8250a51))) (q (q (w 0x1bb20c1c5110f3a 0x155c38145d392ca 0xe0c19445d992c6 0xe9605283a48653) (w 0xea2061c09f0185 0x28c0af43a9814a 0x3f605080fc82bf 0x3fa080c0a10201)) (q (w 0x27c06240ff8142 0x5860518160818b 0x1f7a0aec0a302b9 0x29446445df8146) (w 0x181e05088b48beb 0x26b2034c0a500d1 0x264075464189ae 0x3ae2ab87a88133)))) (q (q (q (w 0x12ea1f8c3ad07e1 0x7dc12144bb8762 0x12f61d884bc8487 0x56225cc3b10971) (w 0xebc22241598136 0xa7e0fc829e888b 0x84a10ac1f50429 0x2741cf421383ea)) (q (w 0xe7604e839c873f 0x168a04ec09d0741 0x143449a43a18ab2 0x196e1be89548b47) (w 0x236a32ec55b0fa1 0x28c00d46619176 0x28e2ad83908037 0x2562332c4d71335))) (q (q (w 0x79c42f46c783ee 0x1ea61bf894a8dab 0x265a3d7c37f130d 0xdf43fd47d18ab6) (w 0x1e962ac87a48fbf 0x29a000c5610001 0x162405345618b0e 0x16262c580a68b0f)) (q (w 0x34a053c58d014d 0x16dc10040d38b22 0x8062dd82008b17 0x972115c5c70455) (w 0x186c233425d8b9e 0x119e30c84668b1b 0x15f22a5c6670a95 0x190c115457d8ca6))))) (q (q (q (q (w 0x976313825c8457 0x15ea2c0c5f70b01 0x16cc2c1457b8b66 0x164632585c08b07) (w 0x17ea233c64b08cd 0x19342b045b38c9a 0x162e326858a8ac3 0x16222c3c63b0b0d)) (q (w 0x187410045898c3a 0x15de2f585768403 0x164a2dbc5eb0b79 0x16c42d745938b62) (w 0x62d880008b5f 0x2204fc09f0011 0x29400440ad815a 0x2860508008814b))) (q (q (w 0x22055c0ab0011 0x1b6c00445b18da2 0x16f637280088b77 0x222e0c6e10011) (w 0x1b9c00445c78d4e 0x17ae36f80088b9f 0x2d2004c66d0011 0x1c05a4005800a)) (q (w 0x2d60fd839e800f 0x2721cec1fb0739 0xeac05a409d83f6 0xe761d5839c816b) (w 0x1f6204ec3ab0139 0x99c47a439f81b2 0x17de28b87c08757 0xe5a1d3c381074d)))) (q (q (q (w 0x8242fdc2bb0572 0x81c40b46198306 0x1e7230cc6190c37 0x6e4382461d8a22) (w 0xf8423884310866 0x6e630c86fd08ca 0x1bf40dc84331159 0x9fc37f46278c32)) (q (w 0x1aa40e286270c77 0x1bb2313c33d06ce 0x6e431d464383ce 0x26dc33186250c97) (w 0x186437e84650e06 0x2442326c6fb1256 0x1934187865384fe 0x24bc31d464d8412))) (q (q (w 0x16943db896b0c9e 0xd9c35481c50356 0x1bf41cb86fb08ca 0x140a333c14d0c32) (w 0x190c33345df8bbe 0x1bd4104864d05fa 0x1bbc28487050946 0x18641d2849d0a2a)) (q (w 0x1c0c18785de8c9b 0x1454382864d0aa2 0xe9424e84a30a12 0x8244b086190412) (w 0x1936284854e8bbf 0x177a333c5510e0a 0x153a2efc2090bf6 0x177e2ef866d8a26)))))) (q (q (q (q (q (w 0x1f5a353c515136d 0x177a368c007000a 0x1f2423a45df84e6 0x1b7e4af82d28db7) (w 0x1b86276883105a5 0x99c14285d90dfd 0x1b9612985ac850b 0x1b9e30c8079109e)) (q (w 0x192e26a864b0e05 0x189c373c6e70ddd 0xaec1628705094a 0x153437d83a506ca) (w 0x177c10484d50e06 0x79c37346278c32 0xae416084a50dda 0x153430c83a5072e))) (q (q (w 0x1b9e31382090bbe 0x1eac30f89050c95 0x1bec23286270dce 0x177c26e892b0412) (w 0x18ea313c6190dfa 0x1c0c313864b8aae 0x61a313c5df09aa 0x6540a6862b0b42)) (q (w 0xb0434584a50372 0x9fc37f88130622 0x153430c83a50df6 0xa9426a87030dda) (w 0x1bb4313820912ca 0x73c0ae41b98bbe 0x131429c84a503b2 0xd5c0dc85510e0a)))) (q (q (q (w 0xe941048627054a 0x1354381854d0c32 0x24ca0dcc2730bbe 0xaf425345df8576) (w 0x15443814627893e 0x1b9e26284c10e0a 0x198a3e0c79d0371 0x1bfc43d89490c1e)) (q (w 0x47c22d47d78dfa 0x26fc3fdc5390fb3 0xa94151892a909f 0x217e260864090af) (w 0x25aa456c1db03e1 0x10cc29588410c86 0x1bf40e286ff10f6 0x1aa4382833d04fe))) (q (q (w 0x14aa321c39706ce 0x7c42df81bf0692 0xfac096812f0ac6 0x11c423a866f07da) (w 0x1b1437886f90502 0x210430f87db116b 0x10cc353896b0f56 0x186437e86ff10f6)) (q (w 0x145437785090e0a 0x9fc38185130dea 0xac430c86431212 0x145437785090412) (w 0xbf410646438f82 0x144c32188571256 0x8240dc84db0f82 0x1a9e3e484708c87))))) (q (q (q (q (w 0x1f0610583990f85 0x21d23e4c8ab0a4d 0x50c42bc007000a 0x7bc0f8819f0336) (w 0xf7c05b83da9177 0x194246dc20b1193 0x1bf437f887b0866 0x190e13986428ca3)) (q (w 0x1aa236dc4330db5 0x144c3ce48f580ea 0x1bfc42f870291ef 0xd9438285530aa2) (w 0x11642ec492f857e 0x1b9c30c86ff109e 0x6e43218209125e 0x1766187885e88b3))) (q (q (w 0x11642ec86670e05 0x6e4321820909b6 0x1bfc2ec870288b3 0x11622ecc5530aa2) (w 0x8242ec87050a12 0x190c14281b90c86 0xa16096899e8373 0x189432784770a52)) (q (w 0xcba22cc5e50ff2 0x176637a8425047a 0x17640d880610141 0x11642128427049e) (w 0x1bf43fa82bb103e 0xd5c3cd89a10866 0x1c1437f833d0372 0xf842a7820906ca)))) (q (q (q (w 0x1c1438084ab0dfe 0x6e437d820906ca 0x14920d8c70304fe 0x1ffc19644598862) (w 0xcb443282d28bb3 0x190e0af81bc8c33 0x52c05986678222 0x7c437780db0502)) (q (w 0x14a40df81c503de 0x1c1425586a9067a 0x8241b283670e06 0xcb2373c1b90e02) (w 0x176437347ff8ff2 0x137c3798299067a 0xd5c37a81b10a9e 0x1b9e0dc87010412))) (q (q (w 0x832432c2990659 0x24ce495892f89be 0x6c4499827f0dcd 0x8241ab82bb057e) (w 0x7c40d0814a8363 0x109c07981b303de 0x674333814a8dcf 0x6fc0f781f10342)) (q (w 0x1b9c37e84330a56 0x1bb437f81e70dde 0x1c1440f82810c0a 0x1bd426c86f30532) (w 0xa6419e85d90e02 0x1c0437a84d90de6 0xafc3fa89110f36 0x8241ab8365058a))))))))) (q (q (q (q (q (q (q (q (w 0x153a373c1b10372 0x6c4373893589ae 0x23be26c88ee8dcf 0xafc373892b1266) (w 0x82416282bb06ae 0x68442b41b18362 0x9fc0d846e7833a 0x24ee26c854e8363)) (q (w 0x13ac4a1c12d1345 0x195431287a108ee 0x1bbc0e285290cae 0x268421986fd0a32) (w 0x12ac37d879b07c2 0x1764294494b8dfe 0x1fe44324953838a 0x1bf421985250c9e))) (q (q (w 0xa644a986ef0a32 0x219637f87030956 0x252c432820d0de5 0x1c04381854d067a) (w 0x146437748658372 0x14940e284330dfa 0x654275494b8a52 0x1741f0868b0dda)) (q (w 0x219449589330df6 0x1bfc4a586550f42 0x1aa415d82bf067a 0x6c41ab86f506ce) (w 0x6e438087030956 0x9fc10483650e0a 0x1214205852490cb 0x1bb24aac8410656)))) (q (q (q (w 0x15b44db899302aa 0xa64377832d0bd2 0x11c43ff861e8bd3 0x1bf443d8433067a) (w 0xcf437f85e90a32 0x9fc14c86a90e0a 0x1bd41b383650de6 0xf7c0dc870106ae)) (q (w 0x1534162886509fe 0x17a610482bf0362 0x14a44c984830659 0x1534106891092b3) (w 0x219415d85e904fe 0x82415f81b1058a 0x17a449986528bd3 0xb140d8854d10ca))) (q (q (w 0x82415f83570576 0x17a603986ee8363 0x10bc329c11508bd 0xe5a499c42510cb) (w 0x10cc3d1495f8362 0x176c16947a38956 0x65437049618c26 0x258e41782d28dc3)) (q (w 0x12ac4b9c6e10dd9 0x1c142eb853892ff 0x1b7a2ebc29912fe 0x1bbc376819502aa) (w 0x25cc2558705039e 0x12ac38285390532 0x1c0c0d885d712e6 0xc4434582c105ce))))) (q (q (q (q (w 0x257c17e86f30532 0x175e0dc87010412 0x121236fc89909d9 0x1bfa1dfc2d1077e) (w 0x174c37a47a38f46 0x21d24b9c5d71133 0xbc43a497f9322 0xa844c8833b1303)) (q (w 0x1bb40aa8988930f 0x17dc43d807d0dde 0xae4188868b04fe 0x175c37a897312be) (w 0x1c0438181b10412 0x260413845d78372 0x260602f887492e7 0x10144c4c0df134d))) (q (q (w 0x3c27083d91317 0x6e413f826f0a9e 0x26f443983a910ea 0xbf415c892b0676) (w 0x8240dc85d7072e 0xd2c4a945d78362 0x26360df852892a7 0x265e220843f0f75)) (q (w 0x65c0cc83eb116a 0x18f432784ed09d2 0x1b1437886f90c3e 0x12ac4b1827f0dfe) (w 0x1a2c17387030562 0xbf437982990622 0x6e4380820912be 0x45c0a548b58a8e)))) (q (q (q (w 0x26da4b1c1f303de 0x175c45a87050a1e 0x6344578526916b 0x193c27484ed08d6) (w 0x1f04242499b8c7a 0x266c417860b05a2 0x1e6c28587050956 0x1c04381896110f6)) (q (w 0x9fc45a86ff0a9a 0xb9c0dc87010532 0x8244af82fd0de6 0x87c41147c18bae) (w 0x9fc3d187c3116b 0x143437e83a90e0a 0x1f0437a87a38a2e 0x15340dc87010e06))) (q (q (w 0x1f064af82e70bae 0xb9c17e87a31255 0x8240dc8701072e 0x175c2a687030362) (w 0x72c0f841b18f82 0x11f40f945d78286 0x1f0621984708f47 0x8240d8830f12bd)) (q (w 0x11440bb88568363 0x24dc28185350a72 0x1fec29a495f8996 0x14d24cfc4cb0ff7) (w 0x92c49949a18996 0x25661a589589267 0x269625484ab1385 0x23a4abc9570655)))))) (q (q (q (q (q (w 0xa44172405780ae 0xcf40ea853a9357 0xf7c05b83d683ab 0xfc606883f0935b) (w 0x8224d9c05d0d15 0x215a1b8c36f06e2 0x7740ec81f3033e 0x26e623b812d03e2)) (q (w 0x237c492c2bf1249 0x26f642085249377 0xfb423b80cd09d5 0x27062198524937f) (w 0x864156c2ad05c9 0x14a408784449387 0xfd41ea44458a4a 0x153a4e2c21909be))) (q (q (w 0x3c06149c78a32 0x272e0a481f09393 0x24c33786a903be 0x66c42b49cd812e) (w 0x11fa4e8c19f139f 0xe8c21249d3846a 0x13bc0b684ba93ab 0x131c24f44bb89d2)) (q (w 0x824152818293af 0x13a41f884ec93b3 0x7640a2885687e3 0x20840f781f313b7) (w 0xa7a4eec0950cde 0x1162438485008a 0xa7e22582490849 0x261a4efc5170a9d)))) (q (q (q (w 0x112446188df0582 0x75c00348df8a2e 0x5260a481f2930f 0x24c4ee89d10d15) (w 0x11dc12d844693bb 0x27861f0844788e2 0x95e12d8257081d 0x7f622281fd07e1)) (q (w 0xb921f8c4dd0cd9 0x1fb41c649e38432 0x185422247ed8a52 0x35406146158b6e) (w 0xfd44e9805f07b6 0x137c46f83610432 0x9444c040d58892 0x112406a87f5084a))) (q (q (w 0x12ac4e040d58a1a 0x9460e7853a8433 0x8c61ee823107ad 0x18e43ca81ff0975) (w 0x3340b685630c2e 0x11dc07584ef021a 0x17cc2f886250f42 0x3ae1f083890fa2)) (q (w 0x1bb40b6c195030d 0x18dc3d084ba83ff 0xcfc4f085b70c46 0x3ae1f080eb0682) (w 0xfd610382ab06b1 0x1ba25dc94f072d 0x2222046c1ef011a 0x8b4156461791fa))))) (q (q (q (q (w 0x137c4e14639840a 0x1640374795840a 0x1f4626e864c80b3 0x52246fc5171269) (w 0x24c337868b0346 0x9ac32948fd812a 0xe3a329c425085e 0x26661a881c51332)) (q (w 0xf5c1ea80130185 0x270e42d86f49383 0x216a4eec82113b9 0x68c34549e589ae) (w 0x10924f4c50513cf 0x145c14f49eb8896 0xc2417f8208853f 0xd3417483888613))) (q (q (w 0x27be0aa86ee93db 0xc6e18d83130411 0x1a2c4f8c1a303e5 0xafc132879693e7) (w 0xaae155833a8f2f 0x220622888810a75 0x113a4fac1a30a09 0x223424242498492)) (q (w 0x145c1fa49f7902a 0x1f163e282aa87eb 0x25fa4fcc17f09a5 0x14ea4bfc32d0522) (w 0x27ee285845103c6 0x215a4fec50b1269 0x81c0d849ff899a 0x143c0ea4a01840a)))) (q (q (q (w 0x7840f1885683ab 0x3a414e80009407 0x7542df86ef0662 0x1bc437c8341067e) (w 0x103c21884130d8a 0xa76285854e81d3 0xcf41a289fb0d51 0x281e501853c940b)) (q (w 0x2702504c7f90655 0x13542a74a0b8cca 0x14e450186a8941b 0xe92501c33d068a) (w 0x283e26a849d0f3a 0x1492508c343131d 0x115429b490f921e 0x285626a864c9427))) (q (q (w 0x256250bc2e71305 0xfe44b14959838a 0xc2413a82770f36 0x26c24b1ca1709fa) (w 0x286637989b18532 0x258e38082e712c6 0x24cc32982070555 0x28764ef86f49437)) (q (w 0xa644b0496392c6 0x21ec1f986fa92c3 0x23d250fc6fd08ca 0x287c4c14a218126) (w 0x1bdc4b182e70dee 0x9d447c879a92c7 0x288e50b8309048e 0x2862225c44b0411))))))) (q (q (q (q (q (q (w 0x287438082e71446 0x289610d83d49447 0x28424b3c9671135 0x1c1414c82d1105e) (w 0x289c45a86f4944f 0xf54512820b0de6 0xea450b84650df6 0x1bdc4b18a230dfa)) (q (w 0x26c245ac2e70e02 0x17da4b1c6f305ce 0x1e5c1048a238572 0x1bf414f8a278466) (w 0x1bd450b84650f36 0x13642fa86fb12c6 0x1c0437b88b509ae 0x9d414e887a853f))) (q (q (w 0xc3434589671282 0xa7c17386f70612 0xb9c38086f71432 0x22d612282aa861b) (w 0x270a4b1c4650df5 0x230a186c29f061a 0x11943cd86fd0f2e 0x135c2788a170df6)) (q (w 0x1bdc14f830d0a9a 0xc360df8974853f 0x1bb2278c36f12bd 0x289437d40bd817a) (w 0x1bf41d48a1f08ca 0x25d64b389b292bf 0x1eac4e1c5ed071e 0x9bc2274a178dee)))) (q (q (q (w 0x142c31c82ad0412 0xfe44e483dc889f 0x27d231cc21b144a 0x93c44d4a1987be) (w 0x28ae10d82711453 0xcac516c23d04e1 0x21d2517c2e50522 0x8741378429005a)) (q (w 0xe3c2f687f9145e 0x28c44b389f29463 0x26f2519c47d08f2 0xe3c51885ef0862) (w 0x26f44b389e8937b 0x1e6c51984ff0952 0xa7c37b8a2b0fea 0xa7438249e9942e))) (q (q (w 0x285c4af89e91457 0x212c2e4824293d3 0xfcc3e086fe8b93 0x12f23e0ca0b07be) (w 0x5a6242848b02d2 0x181225ec4cb0411 0x17b250bc7010532 0x140a3ffc2990ffe)) (q (w 0x1214518c4a90346 0x10fc51885249467 0x243a51ac3f30dfe 0x16dc51a858d087e) (w 0x28cc1ce85fd0b66 0x178c3fc888d0c9e 0x27b41d986f10df2 0xe24177868b05d6))))) (q (q (q (q (w 0x1bdc38287ff065a 0x13c2487c7010532 0xa7448744f18a16 0xa7c4f486f3142e) (w 0x68c3d1490f880e 0x1e8e04b868b13ea 0x19bc3d187ff071d 0x1c04487879b0506)) (q (w 0xa7c4f486f3142e 0x282c37d47ff8dee 0x1bf41d48a1f08ca 0x27a43798a170ffe) (w 0xaf42fb47ff853e 0xbbc169490f858a 0x27b63ff8a1c93d3 0x1fba50bca1f1415))) (q (q (w 0x10cc23981bf025a 0xf7c1f986ff0ca2 0x1fbe3d5861f0dfa 0x1bf43d5861f0f81) (w 0x267e4cf82088f83 0x1f0245ac2071169 0xea442d8705142e 0x1ffc37a829f13da)) (q (w 0x940ab80008f83 0x226c2e2848b0dda 0x2c17282130522 0xf041e1820b044a) (w 0x286437986c50de2 0xe3c1c48a210d16 0x20542f68603111a 0x1bf44af839b0f56)))) (q (q (q (w 0x1c0437a86f313be 0xd844d082088003 0x28641e045c58a1a 0x28843458a33059e) (w 0x180c446838f0712 0xe6c3d588150bda 0x44ef86fd08ca 0x1ffc37a87c10df6)) (q (w 0x614f87010dee 0x1812167c24b1435 0x141a3e0c2990f36 0x4411047ff8952) (w 0x268602d887492bf 0x11240df852b0e09 0x8f421288bb0862 0x21044f4832b0d16))) (q (q (w 0x17b42f7882f0ff2 0x37401049ed871e 0x16c0d1806f03e6 0x25c354868b00a2) (w 0x17d42a689ed11fa 0x82433784d90de6 0x1f04141827504f6 0x1364379829909ae)) (q (w 0x157410882d680a3 0x55c11f82411096 0xbac174848b0656 0x2584416888d10c6) (w 0x11941cd881512d6 0x1be414c80510dfa 0x135c37d86c50de2 0x14626c86f30dda)))))) (q (q (q (q (q (w 0xe2409682ef13e5 0x1eac31285ed08ea 0x1bfc26c86f30cc6 0x11d20abc4d70f36) (w 0x10c40ab421186f2 0x15342fa824b084a 0x243c37385068483 0x90413d84790412)) (q (w 0x1094217811504ce 0x1bd42fa854d0496 0x1c0414f800100a2 0x25433742418dee) (w 0xd841b1827d0d52 0x18dc0b482910676 0x10cc21a87050b6e 0x138c37886f902ae))) (q (q (w 0x2054446839b0a9a 0xe2417482eb071e 0x1bec23287ab0bda 0x1bfc26c86f309ae) (w 0x19bc04a88f482af 0x1c1421885c504fa 0x8f412287d7081e 0x25ac306839b02ae)) (q (w 0x11943d585ed071e 0x55e37e84d70df6 0xe3c0ab88fd11e9 0x1bf423287ab0bda) (w 0x1bec02886f50482 0x1bdc14f800109ae 0x11ac29240018e02 0xb4a028c4ab09d2)))) (q (q (q (w 0x14451541578532 0x17c43d588410f42 0xb9c1c485ed0bde 0x90637f87010e06) (w 0x107420a89a512ad 0xaec1cc8271047a 0x1e5414882ad0f86 0x1c04381820d0436)) (q (w 0x21f44d8427d8dea 0x1bdc120827d0de6 0x90638086f50002 0x1c14255898d03e1) (w 0x28a4212427d8a16 0x11c4096843104fa 0x18944b5884108ee 0x258213ec7010cc6))) (q (q (w 0xf8413e86f310fa 0x90437d87f50f36 0x438186f70dfe 0x7f2120c6f50e02) (w 0x142c46141fd8956 0x182430881fd0e0a 0x1eac42087a108ce 0x17b42f785f10582)) (q (w 0x1e5c13a83890412 0x11a420382e70466 0x96422241fd8766 0x255c44686550a4a) (w 0x18442d9839d090a 0x181413ec4670b1a 0x101c28587050956 0x184c2f38a2e853f))))) (q (q (q (q (w 0x230c38284ab04fa 0xa4415d82bd053e 0x86c0fe820d055a 0x1c0437a84070766) (w 0x1eac50841fd88d2 0x5340c0885684fb 0x11fc24389470286 0x6fc1ef83b5031a)) (q (w 0x14a427484ed0862 0x182c42087a10a4a 0x17bc2f882c10586 0x9d41c482090bda) (w 0x1c14255827d0466 0x153c17387010a16 0x26ca13ec6fb0e06 0x25d44de42e985f2))) (q (q (w 0x1c0428587050956 0x153c13e87f50e06 0x7f637a870303fa 0x2844417860b077d) (w 0xa7c38282990956 0x153c14c84690a16 0x7f4379887d12c2 0x1c0c37b86f50482)) (q (w 0x288a0fec7010002 0x1e840284241857e 0x17bc2f887ab1082 0xb42028c3890bda) (w 0x9f62fb82910f9e 0x1a2a0fec9df03f9 0x27aa14fc2f91302 0x92c13e4363848e)))) (q (q (q (w 0xefe00180c284fb 0xf7406c827104a6 0x410d87c304ea 0x7f41d48a25046a) (w 0xefe1df829e888b 0x834382850d1249 0x82427482a10956 0x17c423c82750f42)) (q (w 0x111411a83890f86 0xf741ef80d9077e 0x1c0c37b821b144a 0x7f41d487010002) (w 0xefe4d886f48543 0xf54222c20b0f5d 0x1c1425584e907be 0x17c43d0854f0a1a))) (q (q (w 0x1bcc43e83bf0712 0x438186f70542 0xa8638081fd0752 0x1eac2f682e90711) (w 0xefe38186fb08ca 0xe22233c20b05a9 0x1eac2f683bf10fa 0xa8437e86fb08ca)) (q (w 0x7f600086f703fa 0x276a150c1d910ad 0xefe0f981ef0282 0xcba150c1dd0541) (w 0x966292861504b2 0x73c12882c50a6d 0x1bbc12c87050892 0xed41f3848702aa)))))))) (q (q (q (q (q (q (q (w 0x1bb437886f909d2 0x9461588469080e 0x1f8412781cf01f9 0x112421384250a6e) (w 0x96625484ab0e0a 0x35421284590e09 0x1a2c12886f50496 0x21043d082590742)) (q (w 0x17bc2f887f90c16 0x9ec1c482090bda 0xd8c37d86ed1306 0x438184df135e) (w 0x153403486f70e02 0x438182e903fa 0x26e438240698dee 0x187c37f83e10432))) (q (q (w 0xbe434587ab0c9e 0x137c37d84651306 0xfa405d83c281ab 0x10ec21c815084a3) (w 0x5462558525090e 0x55437781cf1175 0x35417c868b090e 0x180c12881510e0a)) (q (w 0x22344c182f705ea 0x11943d5864f102a 0x1bb426f86fb0736 0x35637c86f10d8a) (w 0x158421e8a2d081d 0x2c10985c30b16 0x13941e083c30416 0xbd412880d5095e)))) (q (q (q (w 0x180c306898305ee 0x11941cd881512d6 0x1bb437d80690dfa 0x1bc437c82cb09be) (w 0x438186f70d8a 0x61a034c1fd0e02 0x16840ca89e90906 0x3562f6882f0bf2)) (q (w 0xefa0a8c82f02ad 0x27441df41fd831a 0x96643d898284a3 0x1bd41dac05b1045) (w 0xefe34582d30532 0x17c43d0882f0742 0xefa1f3c5ed0dda 0x20bc37683e701aa))) (q (q (w 0x1c0c38083890bda 0x4034887d0de6 0x5ec26840018dee 0x3564bb800080d3) (w 0xefe2db86370971 0x9621f4c1a303dd 0xf6a06ac6f701aa 0x2324277425987be)) (q (w 0x83424d86388873 0x13fc2488a0a8877 0x1bcc177868b0fde 0xb9c288887b0876) (w 0x10ee38187050a9e 0xcbc15b823f077d 0x193c2f3895d0a4a 0x1eac30981c10c3e))))) (q (q (q (q (w 0x1bd437e84330ca2 0x145428985110dde 0x1bfc24086f10df2 0x10ec3cd86fb0e0a) (w 0x1bdc00080d50a9e 0x21f215bc0010c9a 0xadc27183bf85d2 0x84a06ac6f701aa)) (q (w 0x1bf215bc3c30016 0x10ee28887ab08ca 0xf6a21ec2750611 0x2534105818d1172) (w 0x1bcc18f84c105aa 0x140418688ba88b3 0x20bc42084590346 0x17b42f786ed0b42))) (q (q (w 0xfcc37b838d0bf2 0x25c141866e861b 0x82222cc6f70d16 0xc3422c831304ea) (w 0x4382843d0466 0x10ec4c7430d81aa 0xae418f43138df6 0xc4e189854e863f)) (q (w 0xc4a21ec2750acd 0xc3600086f7061a 0x17b442f89630f55 0x1bf413a83890ace) (w 0x437b830d12ee 0x10ec2a7430d81aa 0x217c1c786fb0bda 0x9ec33782090f46)))) (q (q (q (w 0xc34173828304ea 0x35438180010dee 0x8cc4928208861b 0x193418643138892) (w 0x10ec37d430d8002 0x81411787d488b3 0x65421c8188845f 0x116421cc21b0dda)) (q (w 0x12840a681fe88b3 0xb042d087a108b2 0x17b42f8868b0546 0xe2418082090bf2) (w 0x437b827504f6 0x7fe173830d01aa 0xc7610182070639 0x25ca22cc02f04e1))) (q (q (w 0xc8c173844500b6 0x7fc37986f70466 0x10f20ffc30d09c6 0x270a222c20d0546) (w 0x153c22286fb0876 0xb4442a832a8877 0x17b437a882f0ff2 0xa4413a838913b2)) (q (w 0x138c43e86f30306 0x12460eb81ee888b 0x7ba0b9c17302b9 0xbc129449b82fe) (w 0x9d42aec2710973 0x1bcc23384450a26 0x21f41c485ed105e 0xfdc4a3444589c6)))))) (q (q (q (q (q (w 0x9ec222854e87ef 0x437b81ff0876 0x1bd206ac30d01aa 0x10944ec823d0656) (w 0x1804148849706c6 0x21f42bf854d0306 0x260a0ffc4d509ba 0x1bec0ff86fd08ca)) (q (w 0x137426a887d135e 0x136c4d7827b09b6 0x135437b84dd10fa 0x1e7a000c00101aa) (w 0x125c29a842504c2 0x15340c18601091e 0x7fe3de84ee81ab 0x77c45d430d83fa))) (q (q (w 0x273434580950d52 0x5460a885ec86c7 0x289221dc141139d 0x87c138444587e6) (w 0x17b4417827c88cf 0x419e86f70722 0xd0c03a86f484fb 0x1c14247c3510d52)) (q (w 0xf6a24bc6f70002 0x137c21c43db843e 0x17c43d085f90b42 0xc0434544398e06) (w 0x86c13882470872 0x97c129820d0612 0x8f401783310522 0xe442f687f904e2)))) (q (q (q (w 0x1bdc37a84df0436 0xbfc27844398de6 0x1e6c3da42ff89b2 0x93c07e44f18dee) (w 0x7542b3c425084e 0x7562858449140a 0x1bf42bfc4650f69 0x1fd427881d50b1b)) (q (w 0x1bdc37a84390df6 0xa7a21cc001092e 0xbfc1388703049e 0x1bdc26f821b055a) (w 0xbdc4f0429f85ce 0x136417f844e89e3 0x1eac30f84f10e06 0x1fd40ea86ff0f36))) (q (q (w 0x1be4203829f0df6 0x1aa419f851f0de2 0x437b86f5068a 0x3644e4429f85ce) (w 0x86c1ee83d505ff 0x2f4074444f89be 0x13fc2548485064e 0x1c0c1ef822909b2)) (q (w 0x1bdc41a83c1078a 0xe6c17384970002 0x228430686130bce 0x119440a860312d6) (w 0x13644d540bd8df6 0xf0c1f0870302d2 0x164431b82130016 0x82c112884b0b6e))))) (q (q (q (q (w 0x1bc437c86ff017a 0xcfc1a084970a3e 0xb9c37986f70002 0x180c4b588a10736) (w 0x2f637d8465102a 0x132c49b897d140d 0xba438140e989b2 0x9d413d820901d2)) (q (w 0x1bd41a286a9067a 0xea422780bd05ce 0x1bcc21c829f0dfa 0x437a8701092e) (w 0x8e43e140bd8dee 0x218c19840e987aa 0x84e14c82d30baa 0x2f2112c17b10ad))) (q (q (w 0xe4438086f502a2 0x69428241518dee 0x280a0d2c4d707f2 0xa7e2858a0513fe) (w 0x11c40b4840b0661 0x25ac30f85e71142 0x1bfc43d87ab0c26 0x1bdc000833f0a3e)) (q (w 0x282c1f983df0dfa 0x135c0d2829f0752 0x69637b80010e02 0x111c0b483b705ad) (w 0x25ac30f85db1142 0x1bfc3cd87ab0c26 0xa6428f840703aa 0x1be42db8637092e)))) (q (q (q (w 0x1bdc1a0833f0de2 0x5a214fc6fb0002 0x11941cd896b1142 0x1bec3fa829f0dfa) (w 0x16dc3458637034a 0xbb443e82eb05de 0xb2c14c815105ce 0x1bd41a0833f017a)) (q (w 0x437b86f10df2 0x2f638084970a3e 0xf720a8c21b1125 0x5441d48a2505fe) (w 0x54605e84df0436 0x5a605e885b092d 0x6ac0df88cf07cd 0x5541c885f90ada))) (q (q (w 0x1c0c376807d0dde 0x1bcc37b816909ae 0x419e870102a2 0x69624b80bd0a1a) (w 0x5440d289e510f9 0x54605e84970dee 0xcf437b85f70b19 0x54437d80bd0002)) (q (w 0x1bcc16e8270834b 0x69405e824b04fa 0x1bec37b858d02d2 0x1f2c10b41a582a2) (w 0x6cc29c890f11e2 0x1094316844901fa 0x924440885b085e 0x143419e85f70496))))))) (q (q (q (q (q (w 0x5443fa8497017a 0xadc1e040fd8002 0x16442e8804509ca 0x136438182f71096) (w 0x85e37886f90de6 0x85c17783b50d15 0x2284301825702d2 0xe6c4b588150c1a)) (q (w 0x1bdc07e86fd08ca 0x54437d80bd064a 0x40d282b50e02 0x14d413387d8817b) (w 0x193405e40fd8a72 0x9ec0c14151892e 0xcf40ea88c30926 0x88c07541698a12))) (q (q (w 0x35437d879b0e06 0x1bfc0a884db09aa 0x1bc437c840702d2 0x2f4240851f0d8a) (w 0x1bdc00086f5092e 0x136c2bf86fa81ab 0x2f406a86fd02a2 0x135443e40d58dee)) (q (w 0x1bdc06a815109ba 0x21cc44d40d5817a 0x1424000833d054e 0x3ae06a8497017a) (w 0x125a0a8c4db0c99 0x2f40b4c4db0c9a 0x11943da86f68307 0x3ac379827d0dfa)))) (q (q (q (w 0x3560c186fb01aa 0x140a0c1c37908ed 0xbbc26a84bf13ce 0x35437982e710fa) (w 0x1bdc24b80bd01d6 0x3560ab86f2817b 0x52a075c43b0d15 0x77c0f781f1033e)) (q (w 0x19bc04b868b1042 0x7561298466834b 0x9dc285807110ea 0x215c08d853c842f) (w 0x68c0cd819f09a2 0x1a2c0ef81ef03e2 0x85c3378885012e 0x1bd41a286a9067a))) (q (q (w 0x1bdc05e84970002 0x153c26f80d4842f 0x61c4b789ee8447 0x18f40fe84ed0952) (w 0x20bc38186ed0b42 0xe1411189350bba 0x1bdc05e84970002 0x7f637a82170e02)) (q (w 0x14e40f784d700d1 0x7f444281df0a9e 0xd14354833d042e 0x1bdc24b80010dea) (w 0x1c4372887480d3 0xd14354850b04ee 0x424b86f70dea 0x1a2c410825083fb))))) (q (q (w 0xb4206ac0d512ce 0xcf406a42178532 0x2f424b8001070a 0x1e6c30985db0dee) (w 0x1a437a870103fa 0x1c0c1f0847681ab 0x7bc0f881a3025a 0x19bc04b868b03be)) (w 0x1e6c3d5861f01aa 0x125c05e80690df6 0x437a83450d52 0x34c6ff0dee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8264925041732094754878),(2,98967590600839),(3,98967590600843),(4,79174099320848),(10,381132868086438622484051445136945460682762),(12,84629271881429189285584913),(13,1523891),(25,85837127663781805736206347),(34,916177787583101432530488442964),(35,16616688732438838669006218255830958086),(36,8154442781860312883387),(40,21270183533375360719040914990691975230),(43,66498742345067553988214924),(44,65289816507438526236926088),(52,599235522828424156208406708286),(70,995414277253963912),(76,1342130966025822218),(78,194621209395299),(79,11208310918),(80,11476746374),(81,12987016787982040104992),(82,15234842758),(83,14905419600110310195234),(84,11342528646),(85,11610964102),(86,12147835014),(90,194621209362531),(94,8264925041732094509088),(97,95668787273862),(98,126455112851590),(105,124523196595302106745061384),(116,74962477695182193261486278),(117,6826092540075365769240),(126,9335178535360402374876),(127,1053937981860438154),(128,1053944578930204810),(164,16174743697),(168,16980533479),(171,12618090912057635045463),(172,11289920813158069854226),(174,12483723443),(175,16241819827),(176,16241868979),(180,73450766946252758809559102),(182,11437526295343385690137),(185,12685099187),(193,13023977838921036660784),(210,5132068672287181835378943312273441),(216,1013422079767593088),(220,133605763907758),(234,8634116677870451507335),(255,316949224121852815167011143736),(256,14794739153262386675778),(262,1108012516423426258),(264,13023977838921036693552),(265,4243174525351855054922),(266,1468229558448218118),(267,103367400751576146292432966),(268,940873120095347694268727517276),(274,1103483625209692328),(277,15532626932808100134920),(279,1777865),(280,1108012517094400166),(285,9187577545777181294729),(288,129207314882773),(289,1486246156249423882),(300,1108012515215065193),(302,15680218901995577753612),(322,499761),(334,16980558059),(336,139100905914536),(341,75566792940958327749902538),(342,74357867112334850120122566),(356,9224430506476964585682),(358,299616552599009877521965965362),(359,623997346592862697666354307286),(384,119311441690777),(388,136903762043084),(389,119861129502774),(390,42040364865010301354832131935062130750),(393,9335178533710799249612),(397,136903761952921),(398,1117015867454570701),(399,8265118743802924302488),(404,138555041783903),(428,9224430506476964561101),(431,11622025295916583059516),(432,139103053766856),(433,9335137964471250853905),(440,139103053611165),(443,1135030266232520860),(457,106390195037559124419411993),(462,194620672491619),(463,136355079839911),(464,13872496542762679066649),(466,15705358563),(467,34760011924705550136705079),(468,16242262243),(469,130307832815788),(477,93695846670252714444128311),(479,1116988373220466777),(486,135805190037706),(493,1108013067185471623),(500,16711647385),(504,16309248215),(506,8929282601297611768013),(507,132506990731433),(542,1974484),(546,9187586566722344992983),(549,1085497818096500936),(556,1622155),(563,15503802503),(583,95665901019229),(584,12349513885),(587,9298167915132247326782),(589,16443179189),(598,113643749955256794804297784),(604,128657491853515),(605,123709823746201),(606,1139547611365736648),(633,1112523810752897176),(677,1945625415150977086),(686,128657491853510),(687,126458200146054),(688,14499591230488700059682),(689,15089887040847405711394),(690,135797739929686),(691,75566571647587284057178284),(692,2941239),(693,2810167),(694,3547451),(695,15772205195),(697,3252501),(699,3318037),(701,3547417),(702,3416349),(704,3514653),(705,3547421),(706,136352059785368),(707,14647165183078376472610),(708,14794739135668052885538),(709,14499591248083033849922),(711,16980558011),(713,3350827),(714,3186995),(715,132506990739631),(717,3449143),(718,137454725906571),(720,3547447),(721,1139544861244612796),(722,3416379),(726,1654919),(727,3350845),(728,9262121027),(730,124524082331787359341576280),(731,14942313105852063088706),(732,129205167055014),(733,126453099315302),(734,133050169081970),(735,15052993570294320398402),(736,131950657454192),(738,9335174027361318961352),(739,85771169087516),(740,262473514573386303199385239562),(743,136348703965304),(744,3187027),(745,14698266687),(747,16174768301),(748,1715923141249425490),(749,3514711),(751,9224480055968940138709),(752,135255434010790),(755,3514715),(756,11678228538),(757,128652122570858),(763,129207382008018),(765,15101239507),(769,3449191),(770,38689684934753298307235902),(771,1053944579265749130),(773,3383667),(775,3481963),(777,1927611016641495102),(779,132506252443863),(780,3468402267056799146066),(781,1843405),(782,16309379303),(786,3481969),(787,9224480055968940073138),(788,16779206871),(790,135805458464907),(791,136905774481494),(792,114852675792889122835365948),(797,15100919920),(800,1121530463808970968),(801,9224462011331243311274),(805,123706736124025),(809,76171551088751611135893706),(813,1558314197057232970),(814,106389641527148872540037137),(815,1715941834155081790),(816,15436472490),(817,1909596618132013118),(818,1121523315976634537),(819,75566792796825545206014125),(822,16510771419),(836,83572145831960),(851,38689795687284131568009278),(867,32039338462675541940060166),(869,14429536310),(871,119861196963930),(872,98968060395688),(874,270248416926646310),(875,9335178535909889581244),(876,15101305051),(877,316950433158379922983435616304),(879,316950433453554841513812787256),(880,2596448045819238029366478682644505),(883,136901614223532),(885,117661301293142),(956,131956831281259),(958,135797740027990),(970,8929264583050610270409),(971,1810649),(972,1654985),(973,131956831797359),(974,16779206887),(976,3449209),(978,299615645461932319828600946713),(979,316949224343182218854134120480),(980,4722803380417850818592),(981,1860057022230937662),(982,316949223900419811094125010982),(983,4722803382616941322310),(984,316949224343240765649289986104),(985,38689684948265196767920160),(986,38689684948265196499484704),(987,3383611),(988,2892091),(989,2028448957264014187371642338213922),(991,316949224343254281396377288766),(994,75566792940958327951245524),(995,3121523),(996,13614273655877214765116),(998,38689684934736803283787826),(999,1654855),(1000,16980533463),(1001,123159933796447),(1002,14564360390),(1005,14020088512500382261301),(1006,309521583996834513706558095408),(1007,38689205310399632647012384),(1009,914316493377454108),(1010,1121528814205984944),(1011,76473782584193713530618034),(1012,1414224295399751739),(1013,16174743727),(1014,2596457949339663019897467078934560),(1016,16779108567),(1017,117657006293078),(1018,16242229475),(1019,3514721),(1020,3383643),(1021,76473782561672416254984396),(1022,119856029548634),(1023,1121523865061097589),(1024,1135026967227105375),(1025,138547727220860),(1026,123154564431968),(1027,102263843504186),(1028,102265118572602),(1029,1135009373028253852),(1030,15101231308),(1031,16980386013),(1032,16980386008),(1033,15101288664),(1034,1891582219622531134),(1035,1843412),(1036,15101272217),(1037,16980385945),(1038,139103322218696),(1039,16913400045),(1040,139104999932077),(1042,3121467),(1043,3383607),(1044,3383659),(1045,9335065931624279081170),(1046,3449175),(1047,3383639),(1048,3088727),(1049,9262121014),(1051,96768768712843),(1052,12617900205),(1053,16979976365),(1054,1117015867252219958),(1055,2892119),(1056,3416445),(1057,963874235985084474),(1058,138550546145404),(1059,837771247396003898),(1060,963869287847886934),(1061,14315123807345938333762),(1062,1135006073687965820),(1063,42041906573287067668487169370536714444),(1064,9298010295746184970396),(1065,7896039728446677811286),(1066,614471),(1067,98967724851368),(1068,1062978718233223343),(1069,16980558043),(1070,132503769120943),(1071,9187573055923462799573),(1072,139104395993309),(1073,3416411),(1074,623997346519062210572633866442),(1075,4243174525901812195398),(1076,138553565610096),(1077,138550344384624),(1078,136355549806721),(1079,16174776493),(1080,16980517037),(1082,11678072966),(1083,9150670557827942449320),(1084,131957099716711),(1085,131957100232815),(1087,9298167939323382202461),(1089,138554573168812),(1090,131956429463696),(1091,309521583996834513707028119608),(1092,16175079636),(1093,136351858401432),(1094,3449203),(1095,95207372915681274337361976),(1096,128657491804298),(1097,15772377286),(1098,1135037413930541228),(1099,76171219020335036996386988),(1100,11677679679),(1101,14429831306),(1102,135797337276502),(1103,309521584070567438007828676663),(1104,3416435),(1105,3088755),(1106,1058469072097337439),(1107,135797337145398),(1108,113643491664804369251631160),(1109,3121521),(1110,11812577437),(1111,1507389),(1112,1139548161054572731),(1113,13651153631026661179442),(1114,9224462028925577117901),(1115,1053944579131490442),(1116,1396207697866981431),(1118,9335178533710799323306),(1119,129205167063215),(1120,123159731847264),(1122,136905774252086),(1123,13651108582383788974135),(1125,1117027414004408500),(1126,114852675792884724251983932),(1128,2974011),(1129,1139548160517701813),(1130,130303873360042),(1131,12685009069),(1132,11745444009),(1133,1108012508973162535),(1134,128655344132262),(1135,136904970133723),(1136,1130630),(1137,11585073226335633498167),(1138,111225898334040836929314864),(1139,133052719513714),(1140,133055336497266),(1141,11812552758),(1142,15101296729),(1143,75264635363109005894017224),(1145,92918464479368),(1146,14698266652),(1147,16309346523),(1148,15503909066),(1149,123709890977992),(1151,11812593803),(1152,123709555384531),(1153,134704738697416),(1154,134705275699413),(1155,123709622509772),(1156,136904298930380),(1157,76171514222288910174322900),(1158,113643749955257344492765209),(1160,75264709168105197135397064),(1161,9187586552975295127721),(1162,129204361674891),(1163,12416622768),(1164,1482928),(1165,15200693639618763784240),(1166,15101264077),(1167,1117016417008984216),(1168,1507501),(1169,15101296841),(1170,1139548160517677269),(1171,981902378993967162),(1172,1035947775424774239),(1173,119861130149983),(1174,981902376712265752),(1175,127008090284242),(1176,1080983771698561119),(1177,76171551088751611135877324),(1178,16779256039),(1179,1121531563521802409),(1180,9224471036122751156348),(1181,16779256023),(1182,133056142303399),(1183,2596457950851484449261100640747576),(1184,316945899096188491924547026976),(1185,466993),(1186,37782990583552574948458558),(1187,132506990739625),(1188,13356005721448725102666),(1189,7707937147880352104730926273757213),(1190,1121530463204991160),(1191,123709622419609),(1192,16510771387),(1193,316950433268988321034756644893),(1194,4650209049288385189583074884517069763633700946),(1196,517286693199637728055689100903967705489437),(1197,1139548160450642125),(1199,126458200129735),(1202,120408200699959),(1204,16980050077),(1205,1873567821113049150),(1206,2596457947526274290473322548559901),(1208,316950433269060387975448985662),(1211,16510771435),(1212,16309379287),(1213,16712098027),(1215,7018322854652733516624877629177947),(1218,38689684934736803552256050),(1219,851274898848587915),(1220,1908905),(1221,136355549880520),(1224,1108004270019068039),(1225,11585118262331840020509),(1226,13614273640482575450200),(1227,20771479616325677961960456857401491490),(1228,316950432973853928302009647133),(1229,1020101282609612032412027314264),(1230,16174776489),(1231,626473226929687874697927688392),(1232,11678195850),(1233,1441849),(1235,15637807273),(1236,1108012517094113415),(1238,1108012517093613607),(1242,102266258841655),(1243,12483674175),(1245,76473782579687914410311897),(1247,931042135440921994812030042153),(1248,9076843046387410387112),(1250,1085494518957662409),(1251,16510705851),(1253,16174776465),(1257,132506990485680),(1258,9224466541322371391690),(1259,76473782570681264239976626),(1262,76473782453549732118929437),(1263,16510705883),(1264,33615965075103633936972198230471675359636769800258),(1265,9076838534540707905737),(1268,12618009847264073891865),(1272,16711549081),(1274,1121531562716496025),(1275,316947713149072761414828572734),(1276,1135041812513849533),(1277,1139539913106366621),(1278,139104932946151),(1280,123709353738368),(1284,15237433993832704917578),(1286,16779256051),(1287,9224493567318719021266),(1289,9335178535360469106861),(1290,16980582643),(1298,1108013067185963223),(1299,129207314882764),(1304,1121531561642238069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457317,get4 s2457317 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457317 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135438183e10619 0x125c28483850a9e 0x1e6c37b8001017a 0x69437f81690df6) (w 0x2f419e80690a12 0x1bd41a286a9092e 0xa0c034c6f70002 0x2f403483630cde)) (q (w 0x23d2034c4970dee 0x1bdc034850d13ba 0x125c05e8001067a 0x12ac14c86e08003) (w 0x2f628b82ce80d3 0x60008a01102d 0x7ba06ac2a103dd 0x5a622a852f0dce))) (q (q (w 0x12f20d2c4cd0a05 0xa8429d853908a6 0x7b20fec3fb07fa 0x11f427e83fd0542) (w 0x215c266853c8447 0x11fc4a381430542 0x88e0b487970446 0x14dc124c2c50411)) (q (w 0xff40fe82a104ca 0x14da128c23508f2 0x50c1508857099a 0x14da12bc47f128e) (w 0x15b40d6427d898e 0xa6441789e8853f 0x13541c587010bda 0x1b9c3548501068a)))) (q (q (q (w 0x249429c845503be 0xd8c379868b0996 0xc2418d820904a2 0x9ec3cb82230cde) (w 0x1bd4173828304ea 0x155438285590e06 0x14f2111c55b0dfe 0x15340b489370542)) (q (w 0x141c0d082a082d3 0x5a60b482510a72 0x82c0c385690781 0xe9c37942a185ca) (w 0xe6c37681550542 0x1bf437783df031a 0x143c27f85030e02 0xcf42a685090a16))) (q (q (w 0x141c22a86e68543 0xaec150825104ae 0x132c32086fb02d2 0x88c13a827b0412) (w 0x155438186ff0e0a 0x429f85590ab6 0x154c31d42238dea 0x88c37b80010e0a)) (q (w 0x95e139890884a3 0x1c0a150c2230dee 0x1bdc00082a10c96 0x1bdc12888110446) (w 0x23440d542238446 0x1bb41cd8155081e 0x283c37d86ef0e02 0x25340df81cf047a))))) (q (q (q (q (w 0xae437385390676 0x10c422a86fd0582 0x7f42e283130412 0x1bfc38282750a1a) (w 0x95c37b855b0aaa 0x429f82330f2e 0x18ec37b41fd8446 0x94638185590aae)) (q (w 0x242a0fec00103fa 0x1412150c54d0a26 0x132c0b442a78342 0x9d413d83610412) (w 0x156c2aa86ff0e0a 0x5a440986f682d3 0x411181fd04a2 0x5a60bd81ee8003))) (q (q (w 0x27e20fec11b0a6d 0x88e28181ef058a 0x215c128c1c9136d 0x7bc06f8117056f) (w 0xb3e00084fd03e6 0x262a16ec99508ed 0x252a167c2cf0472 0x150c4a689350952)) (q (w 0xbfe16084d285d3 0x1aa2051c2110145 0xf8c4cb430d812a 0xba425984b10df6) (w 0x189442084770a52 0xe3405185f30bde 0x7343548351012a 0x31c0a289b70cde)))) (q (q (q (w 0x7cc096811710ae 0x1b1437886f90e02 0x1c1437f85470a86 0x412881bf05ce) (w 0xd4404a87ec818f 0xc9e0e689b685d3 0x51433782e90d52 0x12a40f9811710ae)) (q (w 0x94406384d50a02 0x42a181ef037e 0xb3c17386f70e0a 0x26dc27c89c6818f) (w 0x25c05184330dfa 0x7c409681410cde 0x1b9c0d181cb0d16 0x151c2a180c7136e))) (q (q (w 0x1bdc38286ff0002 0x51415b40c785ce 0xc9c35482e90cde 0x150c38082518956) (w 0x25dc08b81bf0002 0x942167c1f305ce 0x45c0df80010a86 0x1aa41a882dc84a3)) (q (w 0xf840f386ef039a 0x1c0426d86fb0dda 0x42a3854304a2 0xc9c0004251825a) (w 0x195c312847485bb 0xb7435483510a56 0x94416786fd0866 0x151c2a181f3025a)))))) (q (q (q (q (q (w 0x7bc0df82e70002 0x94637f87030dee 0x437681e70bd1 0x1aa41a88388859f) (w 0x13b432387f7059e 0x63417385430956 0x150c10842dd8002 0x1a2a108c4330a8e)) (q (w 0x1fdc1c6809300d6 0x150c277864700d7 0xcfe0c682e70002 0x25404980eb0cdd) (w 0x187437e8211071a 0xd4419f83e10df6 0xb7438082cf0d52 0x150c0f8812d01b6))) (q (q (w 0x1b7a075c2e70002 0xcfa167c5430956 0x1ac32c42dd86a2 0x187437e84330a56) (w 0x1c0416e83e10df6 0xc9c3548351059e 0x42a180eb037e 0x13ba035c18d05ce)) (q (w 0x942075c52b08de 0x1bfc063870300d6 0x1012035c6f70e0a 0x265a063c23901be) (w 0x11da128c4b7096a 0x13bc06685470a86 0x13ba066c54307da 0x6662a183ed0332)))) (q (q (q (w 0x45c28380df056d 0x11da15bc1ef03e6 0xb3e2a3854307d6 0x1c0c16780cd04a1) (w 0x14a429584a9056e 0x17c431288410f42 0x1bc437c85f30bde 0x7cc09685430d8a)) (q (w 0xe2400081ef037e 0x1c0a066c0010a86 0x12a415b82dd877e 0x150c2f788410a52) (w 0xc9e0f7848f037e 0x26dc1c781cd0619 0x5fc42b81450cde 0x7cc08b8543056e))) (q (q (w 0xc9c16e800103de 0x1bfc000848f019a 0x33603586f70e0a 0x8f427f84950859) (w 0x1bd40af832f09aa 0x14641ef81bd0ba6 0x1fe431286fd08ee 0x28c2f685f30866)) (q (w 0x1a2c33780970cba 0x68c08d81410222 0x150c4db86e7033a 0xade09680010a8e) (w 0x1c0430e82110df9 0x13b41f084ab0df6 0x150c2f887a109de 0x1c0c1c482118002))))) (q (q (q (q (w 0x150c0f8812d056e 0x1b9a15bc18d0002 0x3aa186c9b70396 0x17c410888410f42) (w 0xe2400085430bde 0xadc0df830d0e06 0x123c0c680010a86 0x25fc37a40eb8dfe)) (q (w 0x17b43fc85d300f2 0x25c379838f09b2 0x504345866f05de 0x150c4db86e70346) (w 0xd0c44c42118002 0xb7418681f10422 0x1c14066800101d6 0x27a035c06b0dee))) (q (q (w 0x3e421540cd801e 0x84602e868c81d7 0x28215bc0950d55 0x1d438642dd805a) (w 0x282193c6ab061b 0x84219fc02d001e 0xe0c38d883d05f2 0xd8e1d1842e8683)) (q (w 0x14aa1bcc13d0251 0xd0c193438b838a 0xfb44cb432786a2 0x1184472439b87d6) (w 0xede0388832876b 0xefe1b583670411 0x20ca1e2c5150f39 0x12ac24243e3800e)))) (q (q (q (w 0xfee09f812487cf 0xf8a205c3450fbd 0xae424e4425800a 0x2364212442d8582) (w 0x14e44fd841b03c2 0xd1438e86ab124a 0x1c3416082bf0686 0x245c0d341e18482)) (q (w 0xf2406c84028873 0x106c2a7847f09ea 0x4fc09481270846 0x10ee376822f04e2) (w 0x1c2c2f682991411 0x153c0f084df0712 0x8f42a2853f05ce 0x187438c82410e1a))) (q (q (w 0x111e09e812683c3 0xe0c14781e10846 0x9c42318713045e 0x1c5c3ea82070dda) (w 0x84c38541e18876 0x1c640f0870f120e 0x90411e861d0e1a 0x1c4c3ea8271040e)) (q (w 0xb9c21d871708c6 0xe8c21641e18a8a 0x10b623e81288427 0x157221dc135024d) (w 0x118438b8275064a 0x20ca227c1e10e2a 0x144c1d4445380b6 0xfcc26b83d50a9e))))))) (q (q (q (q (q (q (w 0x93436584530646 0x9fc232871304e2 0x1c3411784610e2e 0x7860f08715089e) (w 0x49a191c3c90859 0x113e016842d827e 0x4aa247c2b90551 0x220a24ac1e107a2)) (q (w 0x10bc214850b11aa 0x1c4c38a80f9092a 0x125638b846308c2 0x125e46c80c50255) (w 0x113c24a44b181f2 0x136c109444f805e 0x113e22786ec8427 0x151429f83430711))) (q (q (w 0x1c6c255899a892b 0x1c3c13f82570e2e 0x17b429f82e7092a 0x82c1738217105e) (w 0x20ca259c54503c2 0x78425ec713043e 0x9fc38b44cb889e 0x165a278c4cb08c6)) (q (w 0x10643d084e907be 0x12ac24a84970be2 0x1c2c184821d0e36 0x78429f82e70966) (w 0x1c5c1d985110e32 0x1c3c26586ed08c6 0x1c7428b870d09e2 0x118c38b82750a16)))) (q (q (q (w 0x9d438b44198996 0x1aaa13ac71308c6 0x24d418e44958696 0x81c13a821b102e) (w 0x153a13ac41903c2 0x1c7216dc1e105b6 0x118c38b83130966 0x824120870d0e26)) (q (w 0x1c2c38c822f04ea 0x6b2265c41905b6 0x12cc38e8539037e 0x4ac07280f70e0e) (w 0xafc2a3854f07a6 0x85c2ee856d0582 0x1c3420c82db0e16 0x8bc13a82090482))) (q (q (w 0x784105871905ce 0x12ce37684cb0a8a 0x12cc10982db12bd 0x78411782750412) (w 0x119425e42138832 0x113c0f082130e2a 0xe9425284e083c3 0x3dc44842138a9a)) (q (w 0x8be00780110256 0x20ca13ac15b0379 0x3c41942db80f2 0x1bb4386807d116e) (w 0x113e0cf81f28833 0x75c1f144b3828a 0x66c0f743e383b6 0x22b2265c1d7097b))))) (q (q (q (q (w 0x4f437644f18282 0x135c26f883c89eb 0xbbc462871a89f3 0x75c212455d85f2) (w 0xf4c062456983b6 0x4417180628aff 0x1066125841885c7 0x8f4017832f0e1a)) (q (w 0x17b43fc82e304e2 0xca42aa8327071a 0x36406243278a3e 0x27541d188648653) (w 0x164605f81248b1b 0x1bb4093812d0769 0x71446686570c4a 0x142443387188b67))) (q (q (w 0x9c410583d30a9e 0x1bb41a2837d0256 0x1c1c35585b30e3a 0xb6c1db802f005a) (w 0xbbc346805b1066 0x71446645b38ab6 0x142428a871d0e0e 0x87c1db86ab0f3a)) (q (w 0xcbc38c823d04e2 0x20bc3fc884102ae 0x16cc1c485ed0bde 0x28c44a945b38ab6) (w 0x1c1c38e83b70d56 0x1a3428c850b00b6 0x13e41a082ef0a9e 0x178c416815705ce)))) (q (q (q (w 0x187438c8299065a 0xe0c2ad85b30e2a 0x66c0cf84248b67 0x174e05b812a8b8b) (w 0xf741ef80b70f59 0x4d443b45e387aa 0x228c24245e9815e 0x1e446087d28beb)) (q (w 0x2012300c72500fa 0x229445b460980f6 0x184008800f04e2 0x2bc080460d8006) (w 0x184645b8497018a 0x18040d4860d0c11 0x12740ba815c8c13 0xb43084175894e))) (q (q (w 0x86c24b449d892e 0xbc01684a784e2 0x1f4c30688050c23 0x180630081a90c12) (w 0x4aa097c12f014d 0x1834304c0a1013e 0x1ff2306c07d00f6 0x18343a380610c22)) (q (w 0x1806300837f06fa 0xf541ee80d90185 0x1d7414186788187 0x185630086f48c1b) (w 0x180430a837d0ded 0x18de30086f68c2b 0x1bca31cc21b07b9 0x18de31b837f0c02)))))) (q (q (q (q (q (w 0xce603d83390dd5 0x226a061c21b0185 0x180430a863700f6 0x12260aa84888c03) (w 0x27e230ac265051d 0x17d427446378a62 0x18ee00180628beb 0x205a325c3f307ad)) (q (w 0x16c3fe464d86ce 0x195612b88108ca3 0x271c3af8155124d 0x8cc225465792ee) (w 0x180412b83968467 0x195c251851c8897 0x71436a854f029a 0xaec05b83d307a2))) (q (q (w 0x4ac3598927058a 0x1e418583970442 0x1d8c22c802d00e2 0x206c328805b129e) (w 0xe0440b82731256 0x6b2328c60104f2 0x6540df8929111e 0x31c3b0808f07b2)) (q (w 0xe5c22582e70586 0x249c040803b06ce 0x39407b80f10842 0x4ac09482711122) (w 0x1ff4185800f0022 0x1524328892d0c76 0x205c13982811256 0x180413f89310702)))) (q (q (q (w 0x109c131842e8ca3 0x19662a984708caf 0x16f2337c13d0d05 0x12362c007000a) (w 0x1b1236fc1370262 0x492372c1370262 0x27c00380050142 0x201a375c007000a)) (q (w 0x201a37cc007000a 0x1c3237dc83303ce 0x1bea37ec72303ce 0x26da37fc05b00f6) (w 0x7c40e58113024e 0x1e7c37588568f3f 0x1f7a3cfc19f0336 0x72c42b47a38532))) (q (q (w 0x1f0608981268f7b 0x4c437647c383e2 0x1f4e0f385c50f97 0x16c3eac0790c11) (w 0x1f5e3cf87d3108e 0x211c3eb80791341 0x49a3cfc79f0fa6 0x99c22e47d381da)) (q (w 0x6d409247d788fe 0x1f7e1d183dc8fb3 0x4923f0c1770379 0x190a3f6c0db01ae) (w 0xaec15447ef83a6 0x1b5e36b84d09047 0x20b609580f1116d 0x109a2f4c4550bd1))))) (q (q (q (q (w 0x5c43f0445188a2 0x133e36b84ce8fc3 0x1b5e1a183450d85 0x20d639280791009) (w 0x211e35480930d15 0x1a1a205c5430815 0x1092432c6c105f2 0x1bea37cc6f903ce)) (q (w 0x4c409180ef00c2 0x48e0ce81a10df2 0x219e39283450d59 0x1be437d8131106d) (w 0x6740d08123001e 0x23e40624123936e 0xb401787ed0256 0x79c37680610df6))) (q (q (w 0x21f6224847e90e7 0x26d409480d70871 0x1e7c43981230e0e 0x10dc25687ba8873) (w 0x1424395872f086a 0x66412887330a16 0x1e842a782cf0742 0x17cc2f884df0c4a)) (q (w 0x1e9432e80a30e52 0x4fc0d3872d02c6 0x150c21c812d01b6 0x1c7c0c685490a8e) (w 0x1c1c4da86cd0e4e 0x1a3c091873105f2 0xcba167c79f10e6 0x144437e872b047e)))) (q (q (q (w 0x152426e854f0a26 0x9544838397067a 0x1ca41f0872c8743 0xe5c40e87950512) (w 0xed42db812e8873 0x4be2a1819907d6 0x12b609f88970c2d 0x4141cb833d1199)) (q (w 0x2d41398411120e 0x17f405388291082 0x4bc2db861f0c42 0x1c9c38f85470a86) (w 0xfac1f081990d9a 0x158c2ff80b4820b 0x183c01b8949016b 0xd2411f85e504ba))) (q (q (w 0x1b3439381050742 0x144439585130dfa 0x66439784dd0a9e 0x6641f5825107c2) (w 0x153c28884ad0e5a 0x12ac25a872f09ba 0x1c7c445851f096e 0x1e7c34786cd0e4e)) (q (w 0xf7c2768707136a 0x21cc398818d09de 0x14f201bc5430246 0x35c0d3826702ee) (w 0xc0c48383d7103a 0x142428584390752 0x1cc426f854f10b6 0x218430b410587be)))))))) (q (q (q (q (q (q (q (w 0x41439483e10e5a 0x13b425480370e66 0x1e7c0c6854309de 0xde43981230e62) (w 0x142428583a91449 0x1982082c4df0a9e 0x4be03086fb005a 0x41638389b5020a)) (q (w 0xffc20280c70f29 0x5dc0f885a3027e 0x41407181a702f6 0x26d4091879f0fa2) (w 0x1e52082c8730e0e 0x137c104854f0a2e 0xe6c394861d0562 0xed423a83e10e56))) (q (q (w 0x5dc0f8812d08ee 0x1c7c2a3854302c6 0x4a20ccc6cd0e4e 0x97609b823f81ae) (w 0x24740cc8303834e 0x26d409187310f3e 0x66643987330e0e 0x26d43cf81230605)) (q (w 0x1ab2091c8730e0e 0x201c0128071002a 0x664483825500c2 0x1b34393871f031a) (w 0x19242bd879f0d1e 0xdc08286450c4a 0x5643982cf0e4a 0x7c400a813f0e59)))) (q (q (q (w 0x1c1c4da812302ee 0xaec497401590e6 0x1c4095837b018a 0x184403802d00f6) (w 0x26d409180b1006f 0xb9c48e83970e0e 0x21cc1678725002a 0x1c9400a82e71022)) (q (w 0x1c9200ac873059e 0x1a3c00a8097020a 0x23a082c8730f3e 0xe5a0ccc36b04d2) (w 0x5dc0cc8907006e 0x41409180b102f2 0x25c04887250d5a 0x26d43cf868f002a))) (q (q (w 0x40200ac8730e0e 0x23fc4034037805a 0x54339813d00c2 0x564398707136a) (w 0x4160ce81a10009 0x1f52091c3430e39 0xd2600a82cf80c2 0x1d8a1b5c5150c51)) (q (w 0xe8636b86b306a2 0xffe1cb891d06f5 0xd24030807910e9 0x150c0344349802a) (w 0x1862034c2f30a92 0x129438044398a92 0x9c2256c2910532 0x1bd437984ad0842))))) (q (q (q (q (w 0xcf41a58938895b 0x1c0c17984ad0872 0x1bd4379868b0d52 0x1cc31d81bb01fe) (w 0x3fe031801100fa 0xbcc1a582990871 0x1aac38d871d0e32 0x1a438041bb8d1a)) (q (w 0x6ec34587030e0a 0x3fc0de850f0a2a 0x67403e80730dea 0x1bcc059817102f6) (w 0x10e2034c3490f3e 0x1aa41ff834b05ce 0x2804382832500e6 0x175c03580ff8a86))) (q (q (w 0x1c0406d829910ae 0x1524287851503e2 0xbbc07f86f68377 0x1aa4382834b0872) (w 0xc541ff44ad80e6 0x175c0358a010372 0x7c406d81a710ae 0xc943cf85490a86)) (q (w 0x215c25f81fc87ff 0xffc0f880db034e 0x44442b41fd8f3e 0x57c0de81f101b6) (w 0x1bcc0dd807303fa 0x1bd2034c0690692 0x14da034c06900fa 0x674333415f897e)))) (q (q (q (w 0x215419741bb820a 0x17b441787f905aa 0x150c1778847071a 0x1bcc3cf868b0a92) (w 0x259437a80730692 0x12403441fd8dda 0x25940dc82031246 0x12637685431402)) (q (w 0xbcc0f881bb0e05 0xa6407f8439039e 0x1e7c34580490e02 0x1e443a83490de6) (w 0x1bdc37689650dea 0xa64256406983fa 0x1a428a850f0e02 0xd24379879f0d16))) (q (q (w 0x1a637689650dea 0x124373817b1195 0x73c4108539072e 0xd1438286f70a1e) (w 0x1aa4034833d0696 0x1bb44b280730dea 0x1a60e487bc8093 0x12b40dc82990e01)) (q (w 0x1bd42a4806b0d16 0xdec49140ff80fa 0x1ac07f8a010406 0x1f403985490a86) (w 0x51c030805b0de6 0x1e443a804903e6 0x1240f78069039e 0xc03e822e8093)))))) (q (q (q (q (q (w 0x9ac22d40698092 0x14e429b80f700d7 0x6ee0bd87e101ff 0x1220fec1d10379) (w 0x2242024c0690faa 0x3c2dc40698022 0xffe07b842e845f 0xdea21cc4db0425)) (q (w 0x21fa1bdc203040a 0xdec49144ad8742 0x15ee0d081f2897f 0x197425a839b0305) (w 0x60e04882e90146 0x1ae29b806b0a71 0x6ec0f744b582f6 0x208a0ddc1c90a1e))) (q (q (w 0x129426e86198666 0x3040944667893e 0xa1c14582088d9b 0x1bd600781288dcf) (w 0x99440e836106e9 0x1fd21b0c2c506e2 0xdd621584290a22 0x14ea382c1cf03d9)) (q (w 0x1c121b0c53706c2 0x112429b47278342 0x15340bb85008f2b 0x1e9626685350a7a) (w 0x1a9e2a984330d4d 0x14f2370c2f30dc1 0x1a3a0f1c37103c6 0x23723ddc73105e6)))) (q (q (q (w 0x137c09747bd922a 0x1a32411c70b025f 0x208c414c71b05e6 0x208e0f386ed0352) (w 0x76404083350ca5 0x1b7c09f81ef0ad2 0x23740948105026e 0x18ec304800f105a)) (q (w 0x135c3fa84d90a9a 0x1574387839709aa 0xb9c37688230d1a 0x10922aec1e70352) (w 0x6840ce85691072 0xd9c10482350a0a 0xdec150854e8ca7 0x109409881f10a62))) (q (q (w 0x141427f81a1033a 0xe5c3298205046a 0x4c43e142a1923a 0x140c0ce84250a63) (w 0xa8410482c5126e 0x1092150c91d072e 0x7cc0bf80df022e 0x54281850503de)) (q (w 0xa8438782ef0e16 0xc066465385ce 0x6a432986ec8f87 0x8d4202465383ce) (w 0xdec19982e49047 0xb7424b4333845a 0x82415d8061041a 0x15a421281d90666))))) (q (q (q (q (w 0x7bc0f98137022e 0x1c3c00a891d072e 0x1c6c41482f90e16 0xb9c376868d0ca6) (w 0x562ae81e70352 0x83617682f30d2d 0x83435082ef0ed9 0x1d2417c8692841b)) (q (w 0xe5c11a824885bb 0x9262818505123a 0x1d4a199c07b013d 0x149a106c20d05ba) (w 0xbbc34d42dd8f8e 0xbbc3b5455d8ece 0x7740f646538d3e 0x116c29e47c78262))) (q (q (w 0x82423c20706ca 0x5fc03783410476 0xb9c387842502fa 0x4c409e805b0f3e) (w 0x1bb40f781f3026e 0x8ee00a879f03ce 0x4f41a0c2370041 0xe5c0f9808d026e)) (q (w 0x1bb442ac79f00b6 0x540f382e70476 0x8ee07c8126802b 0x1f5c28082c10465) (w 0x36409442338a0a 0x1e6243ac0df10e7 0x1f5a43fc20304a6 0x1c2f543fd87fa)))) (q (q (q (w 0x22060d0819d020a 0x17320afc50902bd 0x50c21245938b26 0x51421245cd828e) (w 0xbf440b488f8282 0x225e40c863a85fb 0x16b644b85ad1065 0xbc04083250831)) (q (w 0x10660d480830b5a 0x1b7c01d81d7011d 0x6a43768129105a 0x194616586508b5b) (w 0x123a1d5c11b0755 0xb1431b448f85b2 0x20b628889d48c6f 0x15fa44bc4df1449))) (q (q (w 0x145c1ac457f8026 0x111626b844486b3 0x18c21dac5530769 0x154c46646318aa2) (w 0x55e1c081569133 0xe4a164c5170591 0x145c49943938ab2 0xc4e28583129137)) (q (w 0x16322e4c1f70b91 0x2cc0dd458d8a22 0xff605783fc8377 0x24fa3dfc5570f7d) (w 0x155c4df48a38aa2 0x22ee1d78996914b 0xe6a051c55b0145 0x1554174439b875a))))))) (q (q (q (q (q (q (w 0x9461d7825085d3 0x213a1d6c4610d4d 0x151402843af8a12 0x16d62ab85b480a3) (w 0x18e2353c46313c1 0xdfc4f4463989be 0x85e1c0821686ff 0x30a10cc5570431)) (q (w 0x15544cc40c389be 0x14629f80508703 0x116a29fc5570d4d 0xcd412946a7822a) (w 0xf842da484f805e 0x18c41a988ba9187 0xd4e0ec86ab0e3a 0x1252150c3050541))) (q (q (w 0x97438e889907c6 0x1444284870d0e2a 0xf8e0df854f0a26 0xda24ac4fd08fd) (w 0x7c4093851111ae 0xf8a01bc13f0a9e 0x7cc0f88129001e 0x1c5438e83b5025a)) (q (w 0x1c5c2a785110a12 0x187c0f386ed006e 0x1c5a01bc1a90c9e 0x3c094813f1186) (w 0x198438d802d0df6 0xdc26d84d50e26 0x79c37680150a8e 0x75c1a940378352)))) (q (q (q (w 0x58c3648709037e 0x14dc255871c86a7 0x7bc0c6817b09da 0x150c1f583ed06a6) (w 0xf8e21881e7002a 0x20428383f51211 0x1244016860702fe 0x135c0ce866103de)) (q (w 0x1be41ef83e30e36 0x4c409b847708ea 0x187c2a38543025a 0xdc38c864f0c7a) (w 0x79c376812f0a9a 0x3c03143e38352 0x13f60f981290f3e 0x13f409f83e30e2d))) (q (q (w 0x6a40f386ed025e 0x7cc1a484fc825f 0xd4a27ec13f07c7 0x140438d83eb07da) (w 0xd4e1ef81ef02fe 0xd2403180c107b5 0x67438d83e10e26 0x1be41ef83530f3e)) (q (w 0x4c409b847708ea 0x13f438b83e3025a 0x150c01b8719025e 0x187c0f386ed0a8e) (w 0x48a01bc1a90c9e 0x1d40f8870d03be 0x24c33886ab027a 0x15a415b4123812e))))) (q (q (q (q (w 0x7bc09e81370ce2 0x48c346879f03e6 0xdc38783890722 0x542a485430bda) (w 0x162201bc1e70dda 0x12c2ba820107de 0x102c04280430566 0x1c443648709002a)) (q (w 0x1be40b1813f0e2e 0x19c404a8131026e 0x79c37681a9027a 0x10c37f86fc8087) (w 0x17cc2c1862508ee 0x110421f83910bf2 0xba404a838106a2 0x15a40ec86ab0e3a))) (q (q (w 0x1943cf81ef037e 0x542a485470a86 0x1c5c09e8671025a 0x4c409b86f9027e) (w 0x10e0d481e70dda 0x60c38d83270a01 0x5fc0ec86ab0e3a 0x150c0df81e90ad2)) (q (w 0x58c38886c90e12 0x25c09881370df2 0x152400a812d0d1a 0x1c5c09e86710a8e) (w 0x79c0d486ed027e 0xcf42d9870c8247 0x1c7429b853d0a1a 0xfb4276871304a2)))) (q (q (q (w 0x1c2c38d83e107d6 0x6341a4817b033a 0x11dc1ef812303de 0x17c421886250f42) (w 0x25c32e80a30be6 0x1c5c37c80430d1a 0x4fc09881370ce2 0x151c2a1812d027a)) (q (w 0x1c2437680150a92 0x10e0f381a90d92 0x5dc11f88d70df1 0x1bb402181f303e2) (w 0x79c38781e70352 0x1c2c46282a08087 0x20420c88128147 0xb2c0eb863b0d56))) (q (q (w 0x1be40ce80a303de 0x79c3768131026e 0xd9c2d640a38352 0x92c40b808100a6) (w 0x82c0078271116e 0xb54031863b123e 0x4f400a85490596 0x1bb409881370df2)) (q (w 0x14e05181a903ce 0x1c2c03086110df5 0x20bc0f386ed00a6 0x14e0d48043006e) (w 0x114c16a820b08b1 0x14c42a83070e16 0x79c37680150a92 0xf8c0218037105e)))))) (q (q (q (q (q (w 0x20200ac1e70dda 0x222c0f640378006 0x4c1e583288087 0xc408a810080a7) (w 0x80c22e40a38836 0x4be07881268247 0x882091c1230805 0x157a0c1c89110fe)) (q (w 0x107c1d441e78062 0xf5c11884048403 0x1dfc1f087928463 0xade0c688ae8543) (w 0x1402174c24b116d 0x714318432782fe 0x109c32b845e8693 0x1dec1f0878e86a7))) (q (q (w 0x1b7c00386088703 0x173a1e5c131026e 0x157a1edc005000e 0x14021f1c003005e) (w 0x14244eb43ef8936 0x72c0e486ea8807 0x11542678a12880b 0x146407b84268817)) (q (w 0x1400380a48833 0x1b041a587608837 0x1afc1a5875e883f 0x1176255871a88ab) (w 0x20a4385445f8e32 0x133e1f084ea8937 0x226427ec8ab0769 0x15d628785368abf)))) (q (q (q (w 0x12d62a680b30969 0x18c22c1c8d70379 0xa642a4834b0bb2 0x48e09187d68b13) (w 0x16b62a8865f0c61 0x14122d9c1370b21 0x135c1fc894d05fe 0x37404645d98342)) (q (w 0x16ca06ec1f3072e 0xbcc3d645b381ee 0x5540c345f1832a 0x1f843f6841a8be7) (w 0x134c15e89908c23 0x24bc49642ff85fe 0x205c36c87970576 0x25e434f44d38c02))) (q (q (w 0x195e2af86310d36 0x13ac255836b0d3d 0x7140f7868f031a 0x21043d08657037e) (w 0x150423b86210c46 0xcfc094436b8a8a 0xdac096868b024e 0x23bc34386a107c2)) (q (w 0xb141b3892d0d46 0x205c36c881d0d3a 0x134c34c827904fe 0x153a19fc601067a) (w 0x184344436b85c2 0x1c00285ea89a7 0x195e00280a08c47 0x180432fc9b70001))))) (q (q (q (q (w 0x1be628588bc8d43 0x215a37dc50f0379 0x1404f80a107f6 0x7640ee83fb800e) (w 0x51c2bd46fd83de 0x1bea37ec6fd0dff 0x73c2ba46fb839e 0x6840ce83fa8aeb)) (q (w 0x8921fdc8710dfa 0x11fc29e813f0286 0x15643d94225928e 0x1c00288048dfb) (w 0x171c04a80088f5b 0x20a600380050fc3 0x19a604a80930cd1 0xae047802b0075))) (q (q (w 0x7c242ac5590f69 0x89628582250756 0x7a4297c52f08fd 0xbe42ac838890af) (w 0x1a861c186a090ff 0x4fc35088610ded 0x215c112852d08fe 0x14bc0f642258a1e)) (q (w 0x89406a452d844a 0x356296813f028e 0x89600a85530cc5 0x100a296c0151309) (w 0x3cc228440382b6 0x114600a81aa81e7 0x12221fcc3f9054d 0xc6412444898532)))) (q (q (q (w 0x4f40f842498a9a 0x1a860a081f08a5f 0x1bca37bc34d0b6d 0xd342df4857827a) (w 0xd3c37b4861869e 0x22ae06089a88def 0x22be0c9818f0ac5 0x149a2c1c0f50b05)) (q (w 0x1bf245dc47309ce 0xd0c1c748bd868a 0x1b6e23086da9187 0x1f5a462c3190a05) (w 0x152a464c7e5022a 0x4c448429f853e 0x232e09584970006 0x1fa600a87e90cc1))) (q (q (w 0x49c37a802d0fe5 0x233e45c812a919b 0x1036295840d065d 0x2122468c0f9085d) (w 0x67c42448d583b6 0x132c0f881f303b6 0x23c60bc802a91cb 0x94247ac94f1025)) (q (w 0x62423982fb0176 0x166431088a909d6 0x2ee1f085410c7e 0x132c09b81311091) (w 0x75c46a425191ca 0x1d3430e874a85f7 0x1eca46ac46108c6 0x2396300874906a2))))))))) (q (q (q (q (q (q (q (q (w 0x544b585a50fd1 0x1ef43f948fd8aa6 0x4dc3ce805b018a 0x242e1a5855e8f7b) (w 0x144c28887470e9a 0x132c35881c50f7a 0x4fc3a7812d0e42 0x243e09b81311092)) (q (w 0x18043a9820d10a9 0x8e418f49178e92 0x67428185010942 0x8e648b84d50986) (w 0x20205dc5a50175 0x2ec3f4431f8c76 0x153c3be819511fa 0x4b438586d30e6a))) (q (q (w 0x23543ce874b0902 0x1a4c00a813f0e9e 0xaa05dc721121e 0x5e448f86d38c9a) (w 0x7bc35887e9833a 0x8e405d81bf038a 0x212409e8721002a 0x1d3c46a81370262)) (q (w 0x140a05dc90f027e 0x22da11cc4c3033a 0x249603188fd801e 0x144418f892780e2) (w 0x2ee48780bb0a26 0x1fcc487c0b71229 0x16c35881c50daa 0x10841ec49298996)))) (q (q (q (w 0x3c233812b1046 0x24d4494806305c6 0x11843a6870b0a9e 0x24ce3a784630e96) (w 0x714040890f0da9 0x243e39084cb0d62 0x4aa461c5531185 0x4400783dd0402)) (q (w 0x153428b890f00c6 0x118c3a6874b1266 0x212409f874f08c2 0x1d440aa81370262) (w 0x243e390870b0176 0x1b52472c55311c9 0x71449488dd016e 0x24a639084cb0d62))) (q (q (w 0x245c499c19d0921 0x124248bc8e50d62 0x21243f4c2fb0fd2 0x3c44988dc926f) (w 0x153c18f806305c6 0x544948917126e 0x4dc0988849027a 0x1d440aa813f0e9e)) (q (w 0x243c390870b0176 0xce41a587469253 0x1edc3a9864f0c62 0x71447281ab0492) (w 0x54265819b0d62 0x145c31d89248357 0x6ac48b8937063e 0x1d440aa890f1252))))) (q (q (q (q (w 0x4c43a788490176 0x5409f8137027a 0x2ee46687210e16 0x7c40f9823f05f5) (w 0x1ac43f487488357 0x1ef43498091012e 0x212409e86770176 0x174a17dc1370262)) (q (w 0x16c3f986d5005a 0xce626586b1038a 0x25c35889370e91 0xce433b86930122) (w 0xbec19cc75102aa 0x4dc09e81311092 0xbee05d87210e16 0x6ac0f2c8d703c9))) (q (q (w 0x24640f8851f0357 0x71448542fb85f6 0x212409684cb0d62 0x4fc3a781370262) (w 0x1ac236ac74d0e8e 0x1b543498091124e 0x2ec39085130a22 0xce409e867705f6)) (q (w 0x4dc09e81311092 0x2ee05d87210e16 0x2ec0f889190355 0x5c442440bb8a3e) (w 0x7c40f781370262 0x2ee05d817302e3 0xe720b9c3450659 0x1d420d5c46108c6)))) (q (q (q (w 0xb0c04742fb8be6 0x1b5600a88e28673 0x1ef61cb83110dcd 0x1d343a384611179) (w 0x18523f4c50b0a1a 0x9b404746158f32 0x5ec0bc853d0056 0x14e245ec1d912d2)) (q (w 0x1ac404a87e902d2 0x18040ec8753117a 0xbea3f4c6770e92 0x1bf42fc88d50b42) (w 0x63434980970726 0x19dc00a896904a2 0x8f430a4251867a 0x17b43fc8747065e))) (q (q (w 0xcf43588095071e 0x1d3c33b85570c02 0x92c30a42fb8e92 0x1bf43a784610e9a) (w 0x944358809505f6 0x18043a487e9067a 0x4c409b8849002a 0x4fc3a7813d0cee)) (q (w 0x142c1d542518ea6 0x203c17dc5390a7a 0x76412881ef02f6 0x1c8409b81311092) (w 0x94605d87550e16 0x23321c9c25d03e5 0x6740f7425184a2 0x4c442481d90dfb)))))) (q (q (q (q (q (w 0xd143d947e9826e 0x15ec42448bd802a 0x1fa40f881d903ba 0x2ee05d875504a2) (w 0x196a128c51106c5 0x193422543638ff2 0x2ee05d86f28cb7 0x29c1ce84af090d)) (q (w 0x131429c44af8bfa 0x23160d188c48fd3 0xe5a0d6c0150359 0x11fa466c2871212) (w 0x21e43bb42338466 0x3b43eb47798ef2 0x7d40fc82d690f3 0x47c08b87e491ab))) (q (q (w 0x2396230875c91c7 0x49a485c5530ed1 0x1c32b41338266 0x243e0aa852c8caf) (w 0x245e00380050b8d 0x249600380050b81 0x1f5a493c0710bd5 0x1d6a494c47f023e)) (q (w 0x140249bc7870686 0x47c23f44c38986 0x24e608886568a03 0x106a49fc1dd0815) (w 0x51c4a3c1dd03b2 0x156c2aa878c9297 0x12f60ec84bc929b 0x1a824a9c0490cbd)))) (q (q (q (w 0x143fe49578396 0x195c37d47fd800e 0x1a1c04b866a92bb 0x77435046698cd2) (w 0x1a8c17787548cd7 0x25860a2857a92bf 0x24fa4b1c14103d5 0x11242b3493f8166)) (q (w 0x258e0ed89628acf 0x1e224b2c1db130d 0x225a4b3c78d1146 0x259c3c5496f9046) (w 0x3ee07d842e92cf 0x25ce0038005013d 0x1c8a4bac3e103fd 0x76c311486790ce))) (q (q (w 0x46c0a5497d8996 0x25964b281ea8297 0x25c24bfc12d03d5 0x37c1eb49818866) (w 0x2616050842e9307 0x7c22aec55d0e99 0x8a280c1430a02 0x21ba011c041046e)) (q (w 0x984427486f83b6 0xfe626b83f884c3 0x6ba269c05d09a5 0x544c941af802a) (w 0x12d60bb84b4909f 0x24fa0b9c37d02e5 0x2c42ec493f87f6 0x3760cf80dc8bb3))))) (q (q (q (q (w 0x159a1bec37d1185 0xd941d745678a16 0x102e059840a875f 0x1e9a028c54700a1) (w 0x26c02347a78ab2 0x26e00a829e808f 0x205a14fc01512b1 0x15244a948c3840a)) (q (w 0x256600a85f292a7 0x1b6a1d7c4c5075d 0x85c39a44c58aa6 0x257236dc1f50e82) (w 0x25c347495d8da2 0x52c0f849878ce6 0x218c45089548297 0x2016038880492ab))) (q (q (w 0x1c8210cc4fd0431 0xd2c35644fd8f76 0x228c150498b8e46 0xce41cb42a183fe) (w 0x75c3d6433986ce 0xe5c188888886cf 0x263646a87348623 0x263e3a682f30d35)) (q (w 0x1c8639082ed0e49 0xa860ff82a10701 0x7c2091c12310ed 0x1ba0f2c91903ca) (w 0xa844b343418682 0x21de48c86ea8543 0x20e24b3c46312e9 0x219435a483983b6)))) (q (q (q (w 0x25d607281ac90cb 0x25ba097c131025d 0x225e44b863901b2 0xd224b7c9e30411) (w 0x118c39443498696 0x1c8439849918e5a 0x264e09b81f28e43 0x220a4cac0a106a5)) (q (w 0x93c09383750236 0x4240d6437581f2 0x265e03985c68213 0xcbc19682b30b91) (w 0x10be285842e8567 0x17aa2e7c0710b9d 0x102a2ddc5bb08ca 0x142c2b386f90226))) (q (q (w 0x1be408985668817 0x1ee63dc81ac9333 0x24224cdc8130c01 0xea41ee49a1848a) (w 0x18041518816934b 0xf2c41b80068547 0x81c13182aa906f 0x334052863884c7)) (q (w 0x241c13389ba8c73 0xe5c30049a9860a 0x26be24e8a009357 0xa724d8c1c50da9) (w 0xebc40b49b389be 0x26521d7c27f04e6 0x1f40ba40ab8156 0x2940554175854a))))))) (q (q (q (q (q (q (w 0x265606b81f28157 0x22dc08080af0afd 0x26d626b89c68aff 0x18041ca82a3125d) (w 0x177c28a89ae8547 0x18040308541102e 0x69a151c2a3074a 0x1e40f780ad0152)) (q (w 0xa8c2a7851d036e 0xcfa054c06100ca 0xe5440880a900ba 0x241c4d540a98c02) (w 0x2a4056c60104e6 0x6de48383968153 0x2042151c3af0c01 0x49a19fc7fb0582))) (q (q (w 0x4b40f8892b036a 0x1ac20dac6510176 0x86610c834b00e6 0x25444008751036a) (w 0x1d34498854f0b1e 0x2a43a987470176 0x2a6300827f0ca2 0x241c0dac8110c01)) (q (w 0x1e405045df84e6 0x184500849d092e 0x137c3008541102e 0x241c40849518152) (w 0x24ac11f8404935f 0x2ec09681f303e2 0x227410c89b78ca2 0x2ec3a387530152)))) (q (q (q (w 0x180413f89310e9a 0x8664a888010ca2 0x12940df81711255 0xcf415d82c51132) (w 0x654496492b8ca2 0xe5c173894f0fba 0x188442089b71256 0xf8427083a508e2)) (q (w 0x200421982190766 0x153413985450a82 0x1d3418587530152 0x180440b827f1262) (w 0xcfa10cc65112a2 0x153440b8219103a 0x9e413f82730152 0x24bc47740a98c02))) (q (q (w 0xe5c18282bb058a 0xc1413f8279102e 0x125a10cc6010152 0x196c300430b81ea) (w 0x18c00181d4867f 0xb1413c82731222 0xfa440b82571356 0xd2c4db855f037e)) (q (w 0x24c4054833f0d62 0x1d1c3a6860104fe 0x190a0eac6510432 0x4440ea854d09aa) (w 0x7c40ce81a11092 0x26dc2af81bf03de 0x24c43a687470696 0x1ac405d860104fe))))) (q (q (q (q (w 0x86432880a9067e 0x2074287899e83ab 0x86405d81d50eaa 0x9cc13f82790152) (w 0xed2054c6010ca2 0x21043128527050a 0x10cc2a0863f0c8a 0x6fc3e483b483ab)) (q (w 0x6340f981ef025a 0x150421981d509da 0x7c4445885083ab 0x1b64300421983e6) (w 0x2032056c0a9015a 0x99430080a906ae 0xb1621c84a084cb 0x253c44f81950d39))) (q (q (w 0x146c4cd87890e5a 0x9fc38b82730a26 0x3c095433f8c02 0x9e407281b906af) (w 0x5340b641b98c02 0x16c16082130d3a 0xe640ba881309b6 0x169c307859b0826)) (q (w 0x7140dc81ad0b52 0x1f403a872d0d7a 0x1524152833b047a 0x17043c087170a8a) (w 0x1e2c434833f00f6 0x9e410480ad0e9e 0x9fc054826504e6 0x23d434e416d8c02)))) (q (q (q (w 0x9fc38b8273032a 0x1f439641758c02 0x1e240ba889f0373 0x1d3c054886902da) (w 0x9fc38b878b015a 0x5540dc416d8c02 0x5d43c484a9059a 0x5b428682a30ff6)) (q (w 0x2a43a7878b0e2e 0x9fc1398265015a 0x20641cb416d8c02 0x6e6132860102eb) (w 0x1dec2f1821f00c5 0x15242a08783110e 0xa8e1d4816d015a 0x12ac44f81d50e55))) (q (q (w 0x2b405d816d0546 0x1a7c25581d48547 0x5b415181950d36 0x144c2a68273129e) (w 0xe5c17380a90a36 0x752151c2650c02 0x5b4151871508be 0xe5c17380a90a26)) (q (w 0x1c0a0eac2650c02 0x4b448c81f30606 0x7bc0df86d48547 0x16842b68187031a) (w 0x55415183b50c56 0x1e143c78731129e 0x9cc2a481d50e36 0x2a428d851302da)))))) (q (q (q (q (q (w 0x7561328601072e 0x3a41eb821f0665 0x22a4277877f07be 0x6544ac88270c7a) (w 0x1e44399894f0d46 0xb9c0ea87930e3a 0x144c28d83a9072e 0x99405485410a9a)) (q (w 0x5b4300827f04e6 0xb0400d821282db 0x26ac3ce83210572 0x180413c80ad0a9e) (w 0x23d20eac16d04ca 0x2a40ea860104e6 0x18c00783d883ab 0x1d41378219018e))) (q (q (w 0x138419082b90676 0x2b4054854f1356 0x180413c827f04ca 0x6e40ea83a902da) (w 0x205a056c0a900fa 0x2b428687fb120a 0x1804132827304fe 0x1b6422540ad8152)) (q (w 0x2a630080ad0152 0xa9416440ad92f2 0x2b405d8651102e 0x6c2056c6010152) (w 0xaec497808106ea 0x2a42a08817077e 0x2ec13c827f04e6 0x6dc30083950ca2)))) (q (q (q (w 0x194405d860104e6 0x2ac10f8892818f 0x145c44d87f500f6 0x9cc05480ad018e) (w 0x6c2056c60104fe 0x2aa063c00f0b72 0x180413f851900c2 0x2ae05680790152)) (q (w 0x2b40b6c0790fe5 0x150406386510156 0x1804056827904e6 0x2ae056807d0152) (w 0x2aa056c6010bbe 0xb0445840c7836a 0x2ec40b881d018e 0x2ac2858651015a))) (q (q (w 0x2b630082790152 0xd6c40b8241072d 0x180405480ab015a 0x155c2a8878c8153) (w 0x2b60ca869a8157 0x31e2a885530f15 0x11d40d8c2851131 0x6d6219861f0c9e)) (q (w 0x178a0d8c1b10769 0x8141b941b7832a 0x272c33841b98406 0x244c2bd41d58ad2) (w 0x2ac3c942138342 0x99605487b28483 0x197a142c1370af5 0x264a151c0a90352))))) (q (q (q (q (w 0x11244e942cd833e 0x31e06382408607 0x2120c0a90cbd 0x242c3b740018152) (w 0x2a43d54321929a 0xe560548604867f 0x49c0ad81370da1 0x213a21cc0f70df6)) (q (w 0xb421a4c349104a 0x2a41c842d18152 0xe36054838c8723 0xcba225c0a90cb9) (w 0x2a4196432f8152 0xcae054832a865b 0xe221c7c0a9071d 0x2a416a43898152))) (q (q (w 0xb5e05482d685ab 0xcc2169c0a905a5 0x2a44a043318152 0x150605488a288bf) (w 0x1ec22a2c0a90f99 0x2a42a545498152 0x157e05488148a97 0x184a2d3c0a912d5)) (q (w 0x2a433145a98152 0x178e05486e08bbf 0x1ed214fc0a9053d 0x2a41d646018152) (w 0x181605489f6875b 0x1efa309c0a90f4d 0x2a44b846218152 0x16b605485ac8c57)))) (q (q (q (w 0x21fa296c0a90a59 0x2a442a46458152 0x89605482248ca3 0x1312206c0a90819) (w 0x2a445e44c58152 0x26e054809a8cb7 0x243a32ec0a911a9 0x2a4150465f8152)) (q (w 0x198e05489668543 0x7fa351c0a91301 0x2a44b641ff8152 0x1b86054898c8da3) (w 0xaca37dc0a912a9 0xfec3c840a98152 0xace2ad85550f12 0x1b12381c13f0e01))) (q (q (w 0x49c00047479266 0x1e2e38181f08eff 0x23d3c5db05a9 0x135411c47ab827e) (w 0x6840ce86ea8473 0x24942a9884c8f63 0x1ed60d0819d0f67 0x143c0e7819d0c85)) (q (w 0x3b442447bf8e0a 0x1c1439387bf033a 0x143c3f747058eaa 0x1efe28787f08e4f) (w 0x1d7a3e4c07111d1 0xd441a186bf00ea 0xe3c12d84748f9b 0x1f9212dc5ed0c3e)))))))) (q (q (q (q (q (q (q (w 0x1c42de444d889a 0x1fbe35f87dd80b6 0x20062d487f70711 0x1dea406c05b0b79) (w 0x198c2a6850b134a 0x1e3c0bd87890a72 0x63408285851396 0x1e444b4866b03be)) (q (w 0x1a0c19e83870f9a 0x1d44329869f012e 0x23a1c3c3830f92 0x7c42c28179007e) (w 0xfe4b4866b020a 0x191411e83630bd9 0x1a843a3410584e2 0x1e44082878f12c2))) (q (q (w 0x1d43af869f007e 0x22447986c4807f 0x1c02082c1db03ae 0x22c0208363827a) (w 0x541c38105007e 0x3400880730e5e 0x25c34185bd001e 0xfe038880d0d3e)) (q (w 0x2034016836311cd 0x24c04a869f0d06 0x1b1201fc03f0d7e 0xe1e0cf83638336) (w 0x34082852f0e01 0xf2a082c0710b7a 0x18c01586f503ae 0x1e5c13988170586)))) (q (q (q (w 0xfc3b587c91072 0x2462082c701020a 0xe5a322c6c50e06 0x1dac08286a18c9a) (w 0xa043b54105807e 0x1afc0488683007e 0xd02082c69f020a 0x20dc000470380b6)) (q (w 0x1e7c40680af0166 0xd023a3c921020a 0x1dac380813d1032 0x41402d8387007e) (w 0x1c440580b102fa 0xe1c0f781f300f2 0xfe082880d0e8e 0xfc0ec86e50e01))) (q (q (w 0x1d1c1c381ef03e6 0x21042d3403f820a 0x1b9619f891a820b 0xace2ac82b30f1d) (w 0x24323a3c10b0ac5 0xa641ca479f8956 0x1f260bb8538872b 0x182207dc51901f5)) (q (w 0x1dfa3e6c007000a 0x44c32b48158a86 0x40400181e6904b 0x426087810883cf) (w 0xcb2087c36d072d 0x11241b048278532 0x4d609a87d286c3 0x26612185930131))))) (q (q (q (q (w 0xb5a099c0f10265 0x41429345938bb6 0x1f4e03980ba820b 0x10242ac8571231) (w 0x1d2448f8079007a 0x38435886930126 0x7c40f981cd033e 0x215442481450af6)) (q (w 0x1ac201ec0bb12ae 0x16c34980910fa6 0x57a01ec03d0cee 0x212449c86430236) (w 0x1d4c3aa819d0a1e 0x36c05d85570aa6 0x2ec01e816c81c3 0x57e0bb8326807b))) (q (q (w 0xc9e0768131024d 0x2122261c19d0985 0x177a0e5c1c90396 0xf1405d46438c1e) (w 0x10cc2a981048cef 0x1a4e08d88be820b 0x164605f89830b21 0xcba3a4c461067d)) (q (w 0x30409547d3868a 0x166c0c4870a90ab 0x1c2e3a684610abe 0x2ec0d4884303dd) (w 0x1c2e385818d03e6 0x73c38280e103dd 0x154c2ab87550ea6 0x2ea070c0bb0de6)))) (q (q (q (w 0x12438547058092 0x38605d848101c2 0x7c441d81bb10a5 0xf841d6470b83de) (w 0x72c3aa857b0ea6 0x1d340d48843039e 0x2ec3a886770e96 0x1d52070c0e10e0a)) (q (w 0x7c4385812d098a 0x11a43a6870501c2 0x7ca070c0bb0de6 0x126430881bd1086) (w 0x6a421c854f06a6 0x146419380f708d2 0x10e605d86f301c2 0x72c1a985b30fe9))) (q (q (w 0x146419380f7039e 0xc9c0b881bc864f 0x38428c80f70872 0x38605d86f308d2) (w 0x2dc05d85b90de5 0x1f4034417181c2 0x5c403c87f3064f 0x133403541718176)) (q (w 0x73c0f8406b8166 0x5c43a7813f0873 0x4c0b644998176 0xecc2b283d707aa) (w 0x1d3c05d875307e6 0x11ec45f401382e2 0x2ec28c80f7084e 0x1d3a0b6c1710e9e)))))) (q (q (q (q (q (w 0x49c1eac171027e 0x4a41e4854e87af 0x22441cf81288793 0x3d427183c90a36) (w 0x3b40b8874f0fae 0x5b41eb83d50176 0x153a009c4990026 0x38c06c81ed0fb2)) (q (w 0x3dc07681230fae 0x2ec216813f09c6 0x138c27081710e9e 0x7b2009c0130932) (w 0x3b41fe87b10396 0x4fc093813f01ee 0x1d3c05d80130ea6 0xf5a009c49902e2))) (q (q (w 0x2ec00983a901ee 0x73c4ce40138de6 0x5c43a780bb1092 0x2ec09a86f281b3) (w 0xb1207ac1710e9e 0x15d445884490c32 0x3d406c815b098e 0x14540b8874f07f6)) (q (w 0x72a06cc0bb0026 0x2ec0d48843134e 0x14ac204832e81eb 0x5b60d9812682b7) (w 0x1ec407b879d0245 0x217409a812701c6 0x5c43a786f3027e 0x36405d80130a2a)))) (q (q (q (w 0xf54379401381ea 0x48e1a1826481eb 0x4c45f8879024d 0x3d40b8874f01b2) (w 0x1bb2009c0bb0de6 0x155c38b81f1027e 0xe4c12040d98e36 0x17340ee8425039e)) (q (w 0x1c5c38e80d903b2 0x36638d85570aa2 0x3d600a80490e0d 0x7c40f780db1271) (w 0x11f443a8822826b 0x5c62a6893507b2 0x198a0d9c07d05d1 0x63438d80d90936))) (q (q (w 0x1c5c24889330e26 0x4fc36f808102e2 0x6cc44880f70842 0x1bd407a812b04e2) (w 0x18402d800f0022 0xd4413240d98006 0xf4c09541b38aaa 0xb42bf41cb892e)) (q (w 0xb1606c82db0396 0x36416284591065 0x9c41278832858b 0xb6e16280d90396) (w 0xb1416d80f91065 0x1e9c2d440d981b2 0xb6e255862a858b 0xba63c3834b0d75))))) (q (q (q (q (w 0x21cfc6430825 0x14cc44a43c992a6 0x93c468411f823e 0xf5613f878887a7) (w 0x1d243c143d78aa6 0x1b12204c72f002a 0x7c40f780db02f6 0x12663be829c8827)) (q (w 0x4f40f9453385f2 0x5402487228acb 0x1ec00888068aeb 0x15ee138801500fa) (w 0x123c2c484a30e5d 0x764398806f0e66 0x6fc0af817f02fa 0x66c00a801b03de))) (q (q (w 0xf4447c80e100c6 0x1cb401080b700a6 0xf2c09584970396 0x1ab409f8137027a) (w 0x182403888ff005a 0x15d413887990022 0xb52070c0150af6 0x1ec40f6415f85de)) (q (w 0x1016093840501da 0x201a070c04901c1 0x541278575801e 0x5401785748af7) (w 0x12440eb88f08aff 0x181c12582470102 0x4c42bf812b0062 0x1cc2123c13d0796)))) (q (q (q (w 0xf6439483e11266 0x1894008847707be 0xcbc09585e50842 0x1c8c04088070af6) (w 0xcf419a802f04c2 0x4fc1e5872d048e 0x8f42a38543025a 0x542ba4247802a)) (q (w 0x91c09380310252 0x1bba070c0e10092 0x38600a80e10092 0x9c2123c13d11fd) (w 0xb0c02a426184be 0x13340ec81a50302 0x24942ab83da80ab 0xf6c2a8884c8303))) (q (q (w 0xcd61eb87908587 0x1f121ebc0b30e4d 0x15d61cb82c11352 0x7aa2bdc2ed0f09) (w 0x17aa0a2c145033e 0x1e44cb457f80f6 0x16ce28788b08b13 0xffa2e6c50b0f29)) (q (w 0x3bc21d43ff8a32 0x10ee2ad838e81df 0x98a079c51901e5 0x15443cf426384d6) (w 0x96e2ad825a84d7 0x1a8a20cc6930831 0x155436845e58aa6 0x6d62a981b48c23))))))) (q (q (q (q (w 0x2a202ac19d00a9 0x2ac15040a98762 0xa863da80c68157 0x198a1d8c4d50985) (w 0x154416d44c38aae 0x416230810485b7 0xd822a8c4610bc9 0x11840da43618a16)) (q (w 0x2ae27180aa836b 0x160cf819b0009 0x1f9a2f2c3f30465 0x74420d461989aa) (w 0x124c17241d183a6 0xb9620f879283a7 0x1a5220fc8e30bc9 0xe3c177895f0686))) (q (q (w 0x1522249c2cb0722 0x1ee41c745e5832a 0x62c2b582d68c57 0x49c051847e8ad7) (w 0x4840b840a3917e 0xf3c21346438842 0x28c23d86430256 0x28e19182710a9a)) (q (w 0x162191c4550f21 0xc6c4fa401f803e 0xaee15d881680b3 0x5541a4431b925e) (w 0x109e14c85e28693 0x67c4a7801f1039 0xda41b2836d0162 0x8d423e8400803f)))) (q (q (q (w 0x1cb4230872a846b 0x1156219865886cb 0x1ae2321c1df0b09 0x196635e86c10c42) (w 0x198e45981550d55 0x1f2233bc1950d55 0x19dc343469382f6 0x1a8e13387e48cef)) (q (w 0x1fa2368c2070879 0x6b21b7c50906de 0x136c3ef435f86be 0x9d60e482748ddf) (w 0x15ba379c3e90d19 0x1c2e31c87058436 0xb4a244c4ab0911 0x93c07547278bb6))) (q (q (w 0xc2e001830a81d7 0x8cc00183290251 0x4fc09381130202 0x3dc42a423390ba) (w 0x1ca623080010d76 0x133a185c30b0001 0x1c2c35c4749915e 0x1d2e23084630d76)) (q (w 0x149c23a816b0e8d 0xe6c0b284ae8e8f 0x1bdc3a384330882 0x13a406883eb10c2) (w 0x1abc35286b70c42 0x18f430f834d0956 0x157c446833f0c9e 0x1658aae))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425470),(2,101716369547399),(3,98967590600843),(4,79174099320848),(9,1753174),(10,516155),(12,84629271881429189285584913),(13,1523891),(15,1139534415615303833),(17,6494010602255776055430),(21,66498447197157976588845200),(25,85837127663781805736206347),(27,119859250954375),(30,14362001441),(31,16241279009),(33,1116996073493471384),(34,916177787583101432530488442964),(35,2028404386284037923462673126735878),(36,1531967),(40,309521584070648515997811310680),(41,15637995687),(42,76473745677159028738982040),(43,66498742345067553988214924),(44,1121531562716397721),(52,128657491312775),(53,76473782584190414391574709),(70,995414277253963912),(76,3911052058432744284170),(77,576521229469966378),(78,194621209395299),(79,11208310918),(80,11476746374),(81,9113777069130834821295),(82,15234842758),(83,14905419600110310195234),(84,856689872176831002958577074186),(85,5111766455643270295035449333760056),(86,8633760840166997958711),(90,282281160255261575416230772770),(93,14362820694),(94,76171255940846431783051478),(97,1040455773166354566),(98,126455112851590),(99,138555110064257),(102,1368202),(105,124523196595302106745061384),(106,139105067213032),(108,16577323062),(110,123709555024025),(112,63),(116,74962477695182193261486278),(117,1126029664986718347),(119,132502896615563),(121,1139539913509134509),(122,516150),(125,1058470170803527819),(126,9335178535360402374876),(127,5132068673496845587823410407637163),(128,1053944578930204810),(130,4612208498113751007292),(132,172630640910381),(135,139103322177693),(143,130307833176253),(145,38690238409135852410617888),(151,15772016813),(153,129204361732241),(154,12617941163),(162,103365435662481),(164,16174743697),(165,8855504611858042912912),(168,16980533479),(171,1540294300586934359),(172,11289920813158069854226),(173,7708172342585058657895135346122812),(174,12483723443),(175,1540284404713701401),(176,16241868979),(178,1739628286775755267430488149961701679388106780),(180,16443211957),(182,103916399624367),(184,74659692774887784667537574),(185,1558298803491717149),(186,15101296793),(192,9150666023438097121409),(193,8634112174271495225478),(204,1013422628717961364),(210,9335174032858675609781),(213,194621142327395),(214,172627352576042),(215,172627285393450),(216,14021182889409192484956),(217,4612181467716873617437),(218,1855551773537558620),(219,40878446666613350935634274124449636377),(220,1135030266232520905),(221,1139542659670909103),(229,1112498521112920198),(232,1139535512979595432),(233,74357977905395330442780870),(234,1085459879709556752),(240,14563532854),(241,9335151509361906786461),(242,1135009372491341980),(243,8634112172070593200299),(254,9335178504020361101482),(255,38690090835187110823575608),(256,138004951490731),(262,1117015867252736089),(264,14428848152),(265,136905708208297),(266,1468229558448218118),(267,12618090910408166268998),(268,9298276008123595718808),(273,76171514222288909436125368),(274,1909594969066029115),(277,15532626932808100134920),(279,129205167054983),(280,74962477695182193261084838),(281,5111783788617615357123598461894831),(282,128108541124776),(284,136905506881717),(285,129204428857483),(287,101716638163113),(288,1523886),(289,1486246156249423882),(291,11745239179),(292,1130540410768654489),(296,1094503917571096746),(299,16711950553),(300,1108012515215065193),(301,124523528879916753845878816),(302,12416573609),(304,1679558),(305,9224462038271425953997),(306,4722861932161144438816),(309,113643639274792352479641625),(314,1126033510056239274),(318,9335178534810377748661),(322,16711540905),(334,16980558059),(335,7708172398800220013494626989596701),(336,1135039059909247105),(337,1425467),(339,1121531562716496041),(341,75566792940958327749902538),(342,74357867112334850120122566),(345,133049564938337),(347,499769),(349,15101305043),(353,9298276004824792498305),(354,4722861927213006635070),(356,1058469622188777682),(358,11745435801),(359,14429937839),(360,1540279456911474758),(361,188022394642514),(362,188022394642502),(363,188022327492678),(365,37783396492997436956704830),(366,13688060632172052971580),(369,16577519768),(370,9298276025714439290973),(372,9298212941231439978587),(381,1139544860908814513),(382,15101272279),(383,76171403537320867148497031),(384,119311441690777),(385,1139543212648112304),(388,136903762043084),(389,126456387690558),(390,10536828982),(392,132506252443801),(393,1139543212648243404),(397,1040455223813538007),(398,1117015867454570701),(399,981902378994466968),(400,138554573062273),(401,9298249004116675018845),(403,128655410937991),(404,128108541042822),(405,1558296054712647754),(406,190221686366290),(407,190221686366282),(408,190221619183690),(409,14698209414),(410,1135040162104877170),(412,1013427026764472460),(415,227057741971518),(416,65288783417697960520188038),(420,37783396492986988307603485),(425,76171551088751611135492266),(427,11745443975),(428,1058469622188753101),(431,38690238436154699315372074),(432,1139543212648104124),(433,8929057392175762055282),(434,1080992565912526906),(435,8264992619920727711840),(437,16778977491),(439,1139544310683238557),(440,139103053611165),(442,9298240006268235669643),(443,1135030266232520860),(444,11745411217),(445,1135028616763613340),(446,12987070839973862924320),(447,1540284404713799705),(448,9150675058121249792105),(451,1089972826193207410),(452,1585337444088905816),(453,114852675792881974466011165),(454,12987084341976316444704),(455,1585337444088905760),(456,1585337444088872992),(457,11812593833),(458,38689869474251629440720958),(461,2535600816102142132265419658395682),(462,194620672491619),(463,38689684993303390856921130),(464,1135026963334570077),(466,15705358563),(467,34760011924705550136705079),(468,16242262243),(469,15906717873),(470,563012083009781822),(471,139104530284769),(472,136905507012789),(474,1657393389933256752),(475,10537189430),(477,93695846670252714444128311),(479,123709890822301),(482,16309346491),(484,174),(485,12081045679),(486,135805190037706),(489,1126029114626924683),(490,133056007389296),(491,1139543759182471338),(493,1116991675178483832),(497,15436791947),(499,13651153631026661310546),(500,16711647385),(503,1121531562716233909),(504,16309248215),(506,8929282601297611768013),(507,132506990731433),(508,136904701575337),(509,16980582641),(510,9298280541963685331113),(511,1058470170803527855),(513,9335160520411197169845),(514,1121499123365044392),(516,124830520153286713688342641),(517,626472622208528154501192302766),(518,7708172342585058639872490432069675),(521,1103514962230607986),(524,1058470169796796589),(525,124806650757288),(527,623997044508986247996857843888),(530,98967590600758),(531,316949224343263281998092230681),(534,16174669994),(535,1139539913509257386),(540,16980074672),(541,1585329197751697440),(542,1974484),(546,1121528813870399703),(547,11745443985),(549,12987016787981636935697),(550,9187564045425672847533),(551,11812544665),(552,172627352576050),(553,10268786742),(554,13577366650333441122408),(556,1622155),(558,1116961434917298230),(559,38689684948264096987856928),(563,15503802503),(580,916113412467674390415538610231),(583,14631510227),(584,12349513885),(585,871585958027008468822969212960),(586,9187564045974489211056),(587,126455582638214),(588,1139539906394996822),(589,1117010365533331510),(590,1053968769125572742),(595,968384982304505990),(598,1135030266030686301),(599,549957784193497929607120731413282958934050),(600,1058472368014450822),(601,11342651537),(602,9335165022362093953205),(604,128657491853515),(605,123709823746201),(606,16980025497),(607,1135030815786868892),(609,4464621029226359275576),(610,563012083009437744),(613,12147990681),(615,113643749955257346237980728),(617,14429536280),(632,11611119761),(633,1112523810752897176),(634,11879456822),(636,1112516116586635318),(638,9150548933144977547322),(640,16175136941),(662,576521229469966386),(663,12617900177),(664,1433773),(665,76473228573803628597002265),(671,500916249596007452945182747866694723108930),(672,37783396492997435614281784),(674,4722861912917274976306),(676,38690090862212007122681912),(677,237503102435390),(680,4612208498113751253054),(686,8634085150470546735193),(687,230906032668734),(688,14499591230488700059682),(689,15089887040847405711394),(690,12349464721),(691,76473450479738993033724076),(692,103915124400182),(693,26297162157932335384117286),(694,3547451),(695,15772205195),(697,3252501),(698,76473782566177114790002907),(699,3318037),(701,9150638961153368858711),(702,3416349),(703,128657558388842),(704,3514653),(705,9224214307853374431371),(706,136352059785368),(707,14647165183078376472610),(708,12550455324),(709,14499591248083033849922),(710,76171292834334579537576138),(711,16980558011),(712,9076838540035581362345),(713,235851083300934),(714,3186995),(715,132506990739631),(717,3449143),(718,137454725906571),(720,3547447),(721,1139544861244612796),(722,3416379),(723,228707009413182),(724,235304079179838),(726,37783396492997435882717244),(727,3350845),(728,9262121027),(729,139104597278907),(730,15200662114421372158040),(731,14942313105852063088706),(732,129205167055014),(733,1053968765904011375),(734,133050169081970),(735,15052993570294320398402),(736,131950657454192),(738,101716369547318),(739,85771169087516),(740,32040223946946570214768650),(742,1139544862318485692),(743,136349979033720),(744,3187027),(745,11745443879),(747,16174768301),(748,1135044011537260713),(749,3514711),(751,233105055924286),(752,135255434010790),(753,38690090862199362336251929),(754,316949224343240762349010214937),(755,3514715),(756,9335169526511208620205),(757,128652122570858),(760,316949223900415307494430392345),(761,11437499273745889951799),(762,316949224343263289145656279122),(763,129207382008018),(765,15101239507),(768,4722861932160876003360),(769,3449191),(770,38689906390267671071047742),(771,1053944579265749130),(772,11745181830),(773,3383667),(774,119854284357648),(775,3481963),(776,37782990583550924338495517),(777,4464634536726706454560),(778,1080987070703943824),(779,132506252443863),(780,9335178538109382574258),(781,1843405),(782,16309379303),(784,4464634545523806371902),(785,1053941280395296874),(786,3481969),(787,9224480055968940073138),(788,16779206871),(789,38689205310382588270297120),(790,135805458464907),(791,136905774481494),(792,14020088512500852293692),(795,134706416558269),(796,127008022544518),(797,14362542219),(800,1121530463808970968),(801,1139547057247461528),(802,1090003612518908018),(805,9187586566722344992934),(806,15101304989),(808,4464607515128942280736),(809,8929233021562488823895),(810,16980582625),(811,98967590625448),(812,614090803520930393326292025372),(813,38689684948263545285640221),(814,22951944259),(815,4722884457303959363639),(816,15436472490),(817,916122781790377391172887207964),(818,1121523315976634537),(819,9224471048769685397682),(820,702645114417979425),(821,16979959953),(822,16510771419),(823,1089968428347703312),(827,702645112874147868),(836,83572145831960),(841,1139548159443673269),(848,15101264029),(849,1121528813870227632),(851,1080994218401956011),(866,1089970077414260850),(867,32039338462675541940060166),(869,14429536310),(870,127005405601927),(871,119861196963930),(872,1974477),(873,68009604471676263057227920),(874,1414193508939948087),(875,1134992874514653275),(876,15101305051),(877,12618662935181008764995),(879,98967926202503),(880,22952984643),(882,4722875450107925872688),(883,15101231249),(885,810744701695393960),(887,1094503917571063974),(889,136901814566936),(890,11812593799),(891,122408351372412926619615298),(892,1139543212648317098),(893,8458081755156015649691427482067026),(894,16711647413),(895,16712081577),(897,7969822194543208071312),(898,129208120172683),(901,129208120172678),(912,9150593984536695742522),(915,235851150450770),(916,571984821187904869994244587548),(931,37363873246775840956120998896621856401580661997602),(932,556764428594905263092046409892625039851554),(933,7932802586911840264220),(956,131957100691567),(958,135797740027990),(959,11812552766),(965,133057081737330),(971,1810649),(972,1654985),(973,131956831797359),(974,16779206887),(976,3449209),(977,316947410253454002462005059616),(978,9335174027362191507637),(980,4722803380417850818592),(981,16174686270),(982,1008905284121591904),(983,4722803382616941322310),(984,1121498023853416620),(985,9298239976027773534337),(987,3383611),(989,9150422813659485626426),(990,123709823328401),(991,139103724822715),(992,103915661418669),(993,1368199),(995,139100570378413),(997,11879686198),(998,98967791960232),(999,1654855),(1000,16980533463),(1001,1558298803491651613),(1002,12550791302),(1003,9298244509318241452204),(1005,14020088512500382261301),(1006,133051444306034),(1008,5756032745219017154593),(1009,914316493377454108),(1013,16174743727),(1014,101716571013289),(1015,133051175551004),(1016,16779108567),(1018,16242229475),(1019,3514721),(1020,3383643),(1021,76473782561672416254984396),(1022,981883686357368922),(1023,1121523865061097589),(1024,4722861932161144651838),(1025,138547727220860),(1026,123155839500384),(1027,102263843504186),(1028,102265118572602),(1029,1135009373028253852),(1030,133051175747698),(1031,16980386013),(1032,16980386008),(1033,15101288664),(1034,11812552833),(1035,1843412),(1036,15101272217),(1037,16980385945),(1038,139103322218696),(1039,16913400045),(1040,139104999932077),(1041,136355549880488),(1042,103915929821352),(1043,1558308699163549783),(1044,54408008319310177917214753),(1045,9335065931624279081170),(1046,1094504467595583690),(1047,3383639),(1048,3088727),(1049,9262121014),(1050,123154295685178),(1051,98967791927435),(1052,11745468573),(1053,16979976365),(1054,1117015867252219958),(1055,2892119),(1056,3416445),(1058,138550546145404),(1059,626471413208890032881357258924),(1061,14315123807345938333762),(1062,1135006073687965820),(1063,1414199006430904349),(1064,9298010295746184970396),(1066,127005338452103),(1068,1062978718233223343),(1069,16980558043),(1070,132503769120943),(1071,9187573055923462799573),(1072,123315045737123898500644930),(1073,3416411),(1074,9150593952648576835612),(1075,8265123232005697019962),(1077,138550344384624),(1078,136355549806721),(1079,16174653597),(1080,16980517037),(1081,128104917229737),(1083,96768768704680),(1085,131957100232815),(1086,1139543212648366256),(1088,1121524962492252266),(1089,138554573168812),(1090,131956429463696),(1092,16175079636),(1093,136351858401432),(1094,3449203),(1095,98967925956662),(1096,128657491804298),(1097,15772377286),(1099,1117024664487215319),(1100,14020088508102268911676),(1102,135797337276502),(1104,3416435),(1106,113652604392412726822813737),(1107,135797337145398),(1109,1108012517094187143),(1110,11812577437),(1111,123617129618052973334986786),(1114,9224462028925577117901),(1115,1053944579131490442),(1116,1396207697866981431),(1117,517290344804090521445893640713561082110000),(1119,129205167063215),(1120,123159731847264),(1121,1843401),(1122,1121531563521876121),(1123,13651108582383788974135),(1124,623997044324487282614945054891),(1125,1053968771273056426),(1126,136904298954897),(1127,11437769549097361408055),(1129,1139548160517701813),(1131,12685009069),(1132,11745444009),(1133,1108012508973162535),(1134,128655344132262),(1135,136904970133723),(1136,1130630),(1138,1080983764786307162),(1139,133052719513714),(1141,11812552758),(1142,15101296729),(1147,16309346523),(1148,15503909066),(1149,123709890977992),(1150,1053944579131261063),(1151,11812593803),(1152,123709555384531),(1153,134704738697416),(1155,123709622509772),(1156,136904298930380),(1162,129204361674891),(1163,810742502202245148),(1164,1482928),(1166,15101264077),(1167,1117016417008984216),(1168,1507501),(1169,15101296841),(1170,1080962878159519856),(1171,128653397639274),(1172,9298244509318241558704),(1175,127008090284242),(1177,16711590045),(1178,16779256039),(1179,9298212975316300472413),(1180,98967926169768),(1181,16779256023),(1182,133056142303399),(1183,1139548160920527021),(1185,466993),(1186,37782990583552574948458558),(1187,139103456174248),(1188,13356005721448725102666),(1189,1139543212111143089),(1191,123709622419609),(1196,1396179110363332663),(1197,1139548160450642125),(1198,1139513522142937256),(1200,16711491729),(1201,101166680875153),(1202,828759099734990987),(1204,16980050077),(1207,74357461274957479298089164),(1209,98967590600871),(1210,172634801668155),(1211,16510771435),(1213,16712098027),(1214,8633927499195157258346),(1215,12617973809),(1218,9224430507025578934406),(1219,6862873421734660751393),(1220,1908905),(1221,8043618171438351753274),(1223,8634040080387332194393),(1224,1080990366889271354),(1226,11812544679),(1228,76473450479738993235148974),(1232,1121520016971997387),(1233,1441849),(1234,9076888084033287274662),(1238,1108012517093613607),(1239,139103322169548),(1240,11585118291468898197533),(1241,139103993389271),(1242,136904970133691),(1245,76473782579687914410311897),(1248,9076843046387410387112),(1250,1085494518957662409),(1251,16510705851),(1253,16174776465),(1263,16510705883),(1272,16711549081),(1274,1121531562716496025),(1278,139104932946151),(1286,16779256051),(1290,16980582643),(1299,129207314882764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457317 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11043a7c8af0d55 0xbdc43088a50e8e 0x187c31e864f02ca 0x1abc35286b7067e) (w 0x1ab20b2c4ab0aae 0x148c42c842b12ea 0x70c3a7442b8862 0x1d1e35286b70d5a)) (q (w 0x1fc07b88550b8d 0xbdc1f585f48e9f 0x155c2ff8861073a 0x10ac29345f58956) (w 0x192431f856d1082 0x11ac16e86628857 0x1ac216ec4ab0aae 0x118c35c82ed0fe2))) (q (q (w 0x10ac16e84e88c7f 0x1ab42fa863f0e8e 0x17dc28b82910e9e 0x1aa43f186b90d76) (w 0x1adc0b2846308c2 0xcf425585570d5e 0x2f20b2c51f0dae 0xa442428399112e)) (q (w 0x18f435d860b0bee 0x19642a084ed08c2 0x120428f855708d2 0x11216ec6c10956) (w 0x6ae305833f0356 0x10ae23089df0d75 0x158c0b381870d55 0xe7408284c50216)))) (q (q (q (w 0x157c2d0888d008a 0x1ae426f842b0a96 0x18f427584cf07da 0x212c2fe85d10356) (w 0xbdc35888610dee 0xd3c0b282dd05da 0xcf425686d7069a 0x155c35786a50d6e)) (q (w 0x1ad436084ab0a3e 0xe6c0b384ae808b 0x155c27584cf07da 0x71a0b2c4410956) (w 0x5940b587470352 0x10fc2df85b70b5e 0x16b416d888d0882 0x1abc35286b70abe))) (q (q (w 0x59625585510aae 0x5920b3c05f0e95 0x1ac40b3833f0c7a 0x219417682f505ee) (w 0x11435a86c10aae 0x6ac02888008357 0x1b042ab86b5008a 0xc0426f896e808b)) (q (w 0xa5435986b106b2 0xe743028291052e 0xe6c2b182b10bfe 0x16b416d816b0882) (w 0x155c35786a50d6e 0x19dc25585510d76 0xb2440b405181a2 0x2f41cc84850522))))) (q (q (q (q (w 0x55c35940bd8902 0x59c0b5c6b1017a 0x1494327882f0c16 0x13a433b805108d6) (w 0x147c2ab846909da 0x12ac31085510d76 0x5ae0b586ba80a3 0x121414882fd125d)) (q (w 0x182c0b588970732 0x1964028863d105e 0x1544022851f08d2 0x1d2a028c6c10956) (w 0x240440b416b80c2 0x1ab40c683a68357 0x162407c88d90682 0xe5c2e386ab058e))) (q (q (w 0x6ac16486b300b6 0x1aa435d8281102e 0x5ac35882f30d0e 0x114255855105ce) (w 0x25fa028c0510d82 0xfac2758477031a 0x205a0b5c1bf0aae 0x18f40b581650562)) (q (w 0x14419f85ad0c3e 0x11436084ab0aae 0xd1c1fa86b280a3 0x1a94219839b0d76) (w 0x6fc4bf41658d5e 0x63c0b2852708ea 0xc1c2a084e9031a 0x12041cb82e7129e)))) (q (q (q (w 0x193c31e861f067a 0x1aac2558557067e 0x5963608051008a 0x59433b88ed0a81) (w 0x14419e80450d82 0x18d42d0895882cb 0x271c3568155090e 0x225c33b83990d56)) (q (w 0x11a4360816709be 0x118435d84630d72 0x19dc135868682cf 0x122405e86b282d7) (w 0x2f635884ab0a3e 0x18f41cb881902d5 0x1aac35880bd0c16 0x118435d84690d5a))) (q (q (w 0x2f43948588817b 0x59423186b902ce 0x12ac0228051067a 0x10641a940458d82) (w 0x25c004405181ee 0x2712004c06109a6 0x1904104822d03a6 0x2f6351830910be)) (q (w 0x5964b9841b0c95 0x2020b3c0710c11 0x5ae1d185110b3a 0x1baa0c7c5d70fad) (w 0x7cc48c85d701c6 0x48a0c7c18f01c7 0x1f0409a41238aaa 0x7cc3d8819d024e)))))) (q (q (q (q (q (w 0x139c4a184728357 0x11842ef86250866 0x1420e3c1050aae 0x1e405240518a32) (w 0x1fd40e9c0f710aa 0x237c3bd422d80a2 0x4d637e813484d7 0x1e3c3b586550f21)) (q (w 0xa5e2ab82b30aa6 0xc42163c31901b9 0x1e3a144c28911f6 0xd8a16dc89d05da) (w 0x1c0416681ef1076 0x245449e845885bb 0x1c0402d85bd07a6 0x1c0411785bc85eb))) (q (q (w 0x4ac20b81708603 0xb8c030800f09c2 0x14dc0ce87010b7a 0x20ec06d84f30d8a) (w 0x1c0414e81ef03e2 0xa7217ac2f5037e 0x24542ce87f5079e 0x18ea17ac70105ea)) (q (w 0x3e400184970fe2 0x1d4402f870a860f 0x10840b8405f85da 0x30442a854f04e2) (w 0xa720b8c6cd043e 0x24ec3a84309913a 0x16f418083268623 0x4ec094430180f2)))) (q (q (q (w 0x259435f413b817e 0x6240c681c7038a 0x4a405f80b70e32 0xed422a812d0702) (w 0x18943c7870101c2 0x2d20e3c783044a 0x39408084110206 0x4b41f683e1024e)) (q (w 0x1f6c1da8455038e 0x1dcc37187830866 0x183c312878f0e02 0xcfc3278791044a) (w 0xc04397854b0b42 0x268c0c440b581c2 0x4b409480b70e32 0x71e38080e108ea))) (q (q (w 0x1c64193c1950311 0x3e405b880d0d3e 0x1c0407081270252 0x1dac1a68264868f) (w 0x11dc1cd82b1102e 0x1e3c3a086e3038e 0x71e070854b0b42 0x71a1a6c24f0b79)) (q (w 0xd1c09683cb02c6 0x894312878f007e 0x1cbc2a585a10f22 0x1c0405a80e10602) (w 0x130c0b8877a816b 0x1c0407082710846 0x4434f878f032a 0x1a7c3c7875105e6))))) (q (q (q (q (w 0x1c0409580610e32 0x71c48a85bc838f 0x1c1424b41c78e02 0x3c2de806301f2) (w 0x1daa0e3c701038e 0x262112c2b3066a 0xcbc0838027006a 0x16944318087035a)) (q (w 0xbcc16a40278afa 0x1de03b85bc806b 0x1e2423081c70f05 0x5d41cb827f04ae) (w 0x64405c80d2810f 0x5c2b985870096 0x5bc05485cb0d8e 0x1d4401982430536))) (q (q (w 0x24bc197832d010a 0x1d7c34182b10d7e 0x205c3cb83bf0576 0x1b8c13c86d90502) (w 0x11ac3bd833d0ee6 0x1184220846d087e 0xd7c13f878908c6 0x1c64043833d0a56)) (q (w 0x160428f82250136 0x1edc32785ab0bce 0x6643694033835a 0x4c409b86c502f2) (w 0x7c40f7852f0d7e 0x1c0401981bf038a 0x24cc3ee81c68067 0xd44315404b8f12)))) (q (q (q (w 0x1e0c02586bf038a 0x4dc3c486c5098a 0x3840968131027e 0x1dac28f82250e02) (w 0x794380404b8066 0x75c4ca86c4810b 0x214456812903e2 0x12c380851f0352)) (q (w 0x7641c986c48097 0x2a613f876a8133 0x1a7a05cc30306c1 0x34e3c782f90fba) (w 0x1e4449f80990f15 0x266380813f0096 0x354439883b0c89 0x12c3c8813f0132))) (q (q (w 0x76417d40998e02 0x1c0409b81310d8a 0x104a06ac04b0f22 0x1b14025879103b2) (w 0x41e38081370262 0x179c197823d0f31 0x6743c785570b52 0x1d7c19e881d03de)) (q (w 0x38408385a301aa 0x4dc09886c503b2 0x118402587910e02 0x35604c87890f06) (w 0x16dc3c783ed014d 0x8a421881090f4a 0xad423b847507be 0x187c12d856d067a))))))) (q (q (q (q (q (q (w 0x10242a5860104ca 0x118406a876b0566 0x1dcc3a086e30f06 0x12c3c881a901c2) (w 0x58c09680990f12 0x1c0409b81310d8a 0x4b407086e481ab 0x10c404c87890566)) (q (w 0x1b1406a850b11a6 0x1e4438081370262 0x17c34f41078096 0xb7434f405f85f2) (w 0x1dec02f8613032a 0x13343c7810708c6 0x76438c85390952 0x142c09b81310d8a))) (q (q (w 0x1e24025879101aa 0x11da02fc7010132 0x41e3bd838108c6 0x35428582f50359) (w 0x17e42b6804b0f22 0x1dac02f833d0876 0x21a02fc0990f12 0x1e3c2ab809b101e)) (q (w 0x2643c4893505ea 0x1e4402f80d50a16 0xbd404d405f8096 0x1e243bd84630a16) (w 0x155c37e878e82df 0x76404c878902de 0x4dc09886c501aa 0x17c02587910e02)))) (q (q (q (w 0x26a06ac1f100bf 0x1dec23180d5037e 0x1e2414b80990f12 0xcc39740d58132) (w 0xce38080e501ee 0x5be13880311121 0xe0c34f86530a65 0x1e4430087dd0323)) (q (w 0x9941a286bf0686 0x796159803f01c2 0x3940b7821b01a9 0x1df42c7872f11ce) (w 0x1a7c32982f90ea2 0x1e4435f81e50fba 0xe0c1928343068a 0xacc070860104ca))) (q (q (w 0x216c3af40d5807e 0x12a43a441e581aa 0x10dc21a85350b7e 0xbdc23888a70862) (w 0x1b8c3c7838105da 0x157c3d087730e82 0xad419e833f0c3e 0xacc070860104ca)) (q (w 0x49a121c77b007e 0x5b40f342978d4e 0xa5c29d88e70226 0x1c0412184d9116a) (w 0xfc0708265067a 0x14343c184690566 0x5b60f280d50ebe 0x79e1d984d705b5))))) (q (q (q (q (w 0x38430081e502da 0x194a0b6c2b3007e 0x7961c1862f0fba 0x6cc35f82b30c02) (w 0x1da121c03f01c2 0x194c0bd875105fe 0x90c4fa84ff0a0a 0x3543af82e70706)) (q (w 0x18041ef81b30d7e 0x1e0c0b68791075a 0x34c070803f0566 0x5b43c881b30d7e) (w 0xacc01f80e10c02 0x29c0e0872e80ef 0x11bc293810b117e 0x1c043b986e3019e))) (q (q (w 0x1e3c49a877a819f 0x53c2b1839b07ca 0x8b438c872f08a2 0x1b8c23a85230882) (w 0x187c38087730e82 0x3842d385a5067e 0x153a085c79108d2 0x33c272878f0486)) (q (w 0xad419f864f0216 0x1d7c03b85170c02 0x1d0437b886101aa 0xacc01f80e104ca) (w 0x1142067c7910ee6 0x8b438c872f029e 0x3842d385a50e02 0x1e3c1e1826a82db)))) (q (q (q (w 0x5b42b188a50192 0x11dc291810d0a42 0x17f404e80cf08e2 0x1d0437186f710c2) (w 0x157c30187a10ee6 0x384132833f0c3e 0x1d7c23482b3007e 0x1e4403b840701aa)) (q (w 0xbac188878e813b 0x384300809d05ee 0x1dc28b82b3007e 0xa7204ec0d50ebe) (w 0xbac24c40c98c5e 0x14fc18440cf85ee 0x1dcc3a080c90f1e 0x101c070833f0c3e))) (q (q (w 0x27c43c740c98a3e 0x64406780c905da 0x99415a8077013a 0xfc15980e10c02) (w 0x1e243f5870080ef 0x79c2f4838700ee 0x1a7c03b87890e02 0x384300878f05f2)) (q (w 0x1fba04ec03f0566 0x27442d875f068a 0x18043c782f90d3e 0xacc01f80e104ca) (w 0x27603b878907f6 0x262064c3f31191 0x153c28d872f01ca 0x18040d986bf03ca)))))) (q (q (q (q (q (w 0xd0c3af80770f12 0x384132809d0f22 0x1c0409382b3007e 0x1e440d986bf01a6) (w 0xfc0708601013a 0x58c1cd40778566 0x1e24362847708ea 0x1b8c09f8131026e)) (q (w 0x187c09687010e82 0x1dc13282b5067e 0xfc15980e10c02 0x1d7c32d872e813b) (w 0x79c42d87bf0d7e 0x1e2436281070996 0x1e4409f8131026e 0xbe43a8869f013a))) (q (q (w 0x187c380878f05da 0xacc0708601067e 0x27603b812d007e 0x1e4408583b50f05) (w 0x16fc28287a50a9a 0x6741ef82290862 0x1b1423b847504b6 0x4fc09881370f12)) (q (w 0x187c38087730e82 0xad419e82e7067e 0xacc070860104ca 0x27403b812d007e) (w 0x46c23d888280ef 0x9c449e842f0852 0x1fe42f6838e813b 0x92c3af87d3068a)))) (q (q (q (w 0x1c04095809d047a 0x1e22067c2b3007e 0x34e3c18461027e 0x33e03b8701019e) (w 0x34e03b80d30e01 0xf2c49981c70f11 0x1f740698701027e 0x17c07280cf0d7e)) (q (w 0x17e180872f007e 0x6b42d587f70721 0x1e44285819105ea 0xfc07b872f0096) (w 0x1c0409380e50566 0xfc04c404b80be 0x1cbc380812701ca 0x1e0c23087890602))) (q (q (w 0x12e02f80770096 0x1c0402f88ff1019 0xc6c1cb404b8096 0x12c3b58273120e) (w 0x186c3b5405f8ea2 0x14c436240778096 0xfe41cb8223033a 0x1dac26b89fd1212)) (q (w 0x26603b87010096 0x1c042988387038d 0x233a067c0990f12 0xd042cc869f032a) (w 0x1afc0198855004e 0x6fc36281d702fa 0x15943378131026e 0xcf406781f303de))))) (q (q (q (q (w 0x1c0401f80e1072e 0x2643c7872f080e 0x1c64025876b0f22 0x9c04385a6819f) (w 0x12fc043c209057e 0x1b140eb86bf0646 0x19bc0988137037e 0x1c0407081f303de)) (q (w 0x1e243c78557007e 0x34e025876b064a 0xc8c25f81c5010d 0x1e4401f80e10d7e) (w 0x21e192804b0ed6 0x4f404387970055 0x24640bb81790cde 0xfc01987ed0d8a))) (q (q (w 0x1e443c785570e02 0x101c39780d31116 0x1dc067894f0132 0xce025876b0f12) (w 0x1d7c4098a270ebd 0x1dc025876b0066 0x206c16580628067 0x5c4025876b00be)) (q (w 0xce019850b0e02 0x1c0414e83cd07fd 0xcc28c8171069a 0x74c028403f8e02) (w 0xce0198701007e 0xcc01fc04b0151 0x1c0447f85bc8067 0x1c0409487010182)))) (q (q (q (w 0x764262879080ef 0xcc3c180e103de 0x1b1409f8789025a 0x1c0403b81370262) (w 0xf6204cc18d010f 0x152c10585a11172 0x208c1798557058a 0xe1c0ce869f0f1e)) (q (w 0x1b142308099010e 0x4dc09887190f12 0x17c38080e1027e 0x1dc01987830752) (w 0x2074209853c8067 0x1b14262879103b2 0x4fc09b81310f12 0x1c04070812d0756))) (q (q (w 0x17e3c1804b0ed6 0x246441d825d0d89 0x24a203bc70103e6 0x21e0ff80ab07be) (w 0xb9c04382570f1d 0x6340f8803301c2 0x894025876b03e6 0x11fc0718084810f)) (q (w 0xefc08f88990f12 0x193c0438397067a 0x1dc3c88225067e 0x1c0407081f1037e) (w 0x17c3c1804b0ed6 0x12c13c876a80bf 0x21202fc05f00ef 0xefc23b8051025a)))))))) (q (q (q (q (q (q (q (w 0xcc3fa8397103a 0x12c3b584690e02 0xb9c30f807700be 0x155c1f084c3067e) (w 0x216019877b01c2 0xfe042803f0f11 0x1e240ec85570169 0x7bc09f81310d8a)) (q (w 0x65434f81f3059a 0xfc2718701031a 0x5fc12b8506807f 0x1004362819d03de) (w 0x1c0409f81370262 0xfc3c780770066 0x1ec203bc04b0ed6 0x1c040f9812701e2))) (q (q (w 0xfc3c7805f00ee 0xfc23183d4807f 0xcc3bd804b0ed6 0x7142d640338e32) (w 0x12e2558104807f 0x4fc49480430fad 0x17e4bb80328087 0xbc01684a70d15)) (q (w 0xca03bc4d30006 0x1c426940858dde 0x26628b89a4810f 0x1a2401684470d15) (w 0x131c07f40a980c2 0x4dc098895d04ea 0x73c2878439027e 0x4dc0dd895c8157)))) (q (q (q (w 0x2d60e781f1027e 0x2ac05a80ed07ad 0x15641c840ab8792 0x18dc11a8506816b) (w 0x2132067c1ef03e6 0xca069c7ad0aaa 0x142413e40d5878a 0x3b60a8803281c7)) (q (w 0x3c6492855b0f59 0x3fe0ee81d90301 0x2482067c4d7019d 0x113a082c2c3034e) (w 0x18640194107828e 0x6840ce80d28217 0x21b409f81f081a7 0x602086c5430002))) (q (q (w 0x4fc09881370376 0x46e2a1800103e2 0x4dc0c084b503dd 0x153c0f8813f0262) (w 0x60208fc5430002 0x4fc098813702d2 0x51e2a1800103e2 0x14e41b683070101)) (q (w 0x12f408f81470b46 0x43409881370302 0x40f8813f0236 0x211c40b411b8a86) (w 0x4dc0c081ef02f6 0x46c285810d0262 0x150c00081f1027e 0x1ac2a681a4821b))))) (q (q (q (q (w 0x1ec2035c3fb033a 0x4086819d0796 0x441d81ef0a86 0x1234019410d8a86) (w 0x47e1c986ea8237 0x7642a1800103ba 0x19540784147821a 0x51c09f813701fe)) (q (w 0x7640ee85430002 0x1fac06340f1821a 0x8fc07885430002 0x31c2a18001027e) (w 0x246408240ff81e2 0x407880c7027e 0x492082c0ff0a86 0xb0c08980ef013e))) (q (q (w 0x7c448c810500b6 0x4063813f01fe 0x27c404fc0f10a86 0xfa40be8702818f) (w 0x4f419087b30632 0x31c09f81370262 0x3c42a180010346 0x33c1cb40c7813e)) (q (w 0x5fc04f82390a06 0x25ec01940cf83de 0xc141ab806281df 0xc843d982a1019e) (w 0x409f81370262 0x31c04f80f10a86 0x33c49c40c7902a 0x44c15081f3026e)))) (q (q (q (w 0xc8406385430002 0x31c04f813501e2 0x7c408987b0819f 0x4fc063809f03e6) (w 0x33c07fc5430002 0x45424a885c819f 0x27c2a180010226 0xa82082c0cf018e)) (q (w 0x3fc0f881f30226 0xc7a07fc0c701e2 0xc8418c81d70392 0x436078809f019e) (w 0xec420088f7026a 0x4c41908657062a 0x150c000813f026e 0x33c063809f01e2))) (q (q (w 0x34c119414781fe 0x4fc08280bd0a2a 0xc14190854f12ee 0x150c00084d5028e) (w 0x2f6067809f01e2 0x4341fa807b0c0d 0x4dc32b80bd03de 0x242409882a1018e)) (q (w 0x27c0678321060a 0x150c00080ff027e 0x72409a40bd81e2 0x4dc0988657017a) (w 0x404f80c701fe 0x2834019409f8a86 0x218c420815a817b 0x4f44f840c7813e)))))) (q (q (q (q (q (w 0x34e04f85a8819f 0x15e08c811700ad 0x5dc04782690055 0xea44e0402b82f2) (w 0xca078c54d0a16 0x137401940ff8a26 0x43626a8032820b 0xca08cc4c90065)) (q (w 0x12840194131893e 0x51e2528032826b 0xca0a8c4a30065 0xe8c019415b8a22) (w 0x5b624084d082d3 0xe420c0c4810751 0x27c1c64191813e 0x69628480328343))) (q (q (w 0x13ba0d3c09f09d9 0x27c27441b3813e 0x71e15280328377 0x14aa0e4c481055d) (w 0x27c29341d3813e 0x79604f838e83bb 0x14a20f3c09f0711 0x120428e4223813e)) (q (w 0x8a626d8032844b 0x582116c48109c1 0x130401941618902 0x8e624087f4846b) (w 0x117a11fc09f0f51 0x27c2a24243813e 0x9a604f87ae84b7 0xca135c4810559)))) (q (q (q (w 0x27c19f427590be 0x9f604f854884f3 0x157a14bc09f0a95 0x27c2d342a1813e) (w 0xab604f85de854b 0xca157c09f0bc5 0x27c14f42b38c4e 0xad64168032853f)) (q (w 0xaaa15dc79d0065 0x12041fa42ab8902 0xb0e24089ba857f 0x1e8a165c61d0065) (w 0x27c30042db813e 0xbae2c6803285bb 0xca179c6670065 0x19b401942f58fa2))) (q (q (w 0x99604f826485ef 0x17c2100c4810401 0x12042ec42ff813e 0xc0e31480328603) (w 0xca183c09f0a59 0x100c019430987e2 0xc6e04f840c8623 0x196a190ca150065)) (q (w 0x9440194323813e 0x26e04f809a84a3 0xca192c09f0cbd 0x120436d433591ee) (w 0x7fe04f81fe867f 0x1bea1a3c09f0715 0x1204205434d813e 0x98e2408262869f))))) (q (q (q (q (w 0xe520dbc09f036d 0x27c1cf4351813e 0xb1604f82c486a7 0x15d21abc09f0925) (w 0x12041eb43598902 0xd8e04f85e486bf 0xca1c0c09f084d 0x5ac019436f86de)) (q (w 0xe1e1d7803282d7 0x22ea04ec4810139 0x120404c409f813e 0xce07180328133) (w 0x2172071c48101e1 0x3c61fd813f083e 0x193a0c7c13f031d 0xc6c0d6438984f2))) (q (q (w 0x12c218dc34b038a 0xc4093438b8006 0x322018c8f90c12 0x4862a6864b0242) (w 0x1d6a1c6c5470001 0x5cc360438f91ca 0x118438b43918eda 0x16842f943958e2a)) (q (w 0x3840694399852e 0x34c2ed8156873b 0x1aac22b81e2873f 0x18440241e3884a) (w 0x1c9443382428747 0xb42238000874f 0x54286850f0102 0x19a405480930d5a)))) (q (q (q (w 0x21ea1d4c05d0a1e 0x17141a885650292 0x19c41d4866b0176 0x24c04a83450d1a) (w 0x1c3428581a50d56 0x143c38380150a1a 0x171441c82408293 0x38a1d7c50f0753)) (q (w 0x130c0ff871307be 0x19c438b83950a5e 0xebc346809703aa 0x5428581a5107a) (w 0xe0c38d850f0e0e 0x7bc0f880db031a 0x1c436540e383be 0x143c1d4868c83ab))) (q (q (w 0x223c0ce80e28753 0xea404b81d50ce2 0x5240ef81ef03e2 0x526038845281c7) (w 0xda418e43a98d56 0xda60498610863b 0xa1e04882870ce1 0xebe07082cf0001)) (q (w 0x3840f082e705b9 0xbf438780930763 0x9dc33843b38d56 0x8461d9821084ef) (w 0x1a3402d807b1065 0xec41dac0930767 0xec635583450e1a 0x78417383b50485))))))) (q (q (q (q (q (q (w 0x90e1d880e10d56 0xec412183510e19 0x84400980e103c2 0xb9c1cf870c8487) (w 0x84400980e103c2 0xcec15c82aa8763 0x20ac16487fa8557 0xb4c148835904fe)) (q (w 0xb0c13180d30bb6 0x4c07081e105ce 0x1c3c1d8835b0a1a 0xaac4d082110486) (w 0x1c3c1d8835b0a1a 0x1f3a131c2110486 0x176c0ab870d1342 0x38417382c501a6))) (q (q (w 0xaae0f082110026 0xaac38783690765 0x1aac17381570e1a 0x98c38e80d30bb6) (w 0x78407082110026 0x1c5402587168557 0xd2c38682bf0512 0x1f4383404b8c62)) (q (w 0x12c4a742b9838a 0x1c3415c82790c9e 0x4c06985db02ae 0x90c38786ab0422) (w 0x384131871d0e36 0x12e15582e703c2 0x1a340cb81090ac5 0x1f42df87070096)))) (q (q (q (w 0xae431881dd06aa 0x1aac38486c90e22 0x34414b856d0c9e 0x89c0ab870d0a82) (w 0x18f438d81bb058a 0xa54155845d04f2 0x1c7406985db05a6 0xb9c0f080e104c6)) (q (w 0x1bb2025c2110026 0x15a40f980d1826e 0xefc0ba410983de 0xe7c0094157862e) (w 0x1d438683b700c2 0xb9c0f0804b01ea 0x25842b481f0832f 0x2fc09c81288377))) (q (q (w 0x7762f681908273 0x207435580930e1d 0x14bc376421186e2 0x24c33886ab03be) (w 0xa2c3384243812e 0x1c3c1b686ab0122 0x84634682110486 0x7cc0f781d9111d)) (q (w 0x1bb2121c66b0b8a 0x7c25e84251076 0x90c33880950e1e 0x7e10883a90422) (w 0x1aac04982810e1d 0x116a108c2430d1a 0x14f4047850b04da 0x223c0bd81790a72))))) (q (q (q (q (w 0x19ac4b481f11396 0x5e6108801f03be 0x13ec0bd806d0c85 0x77c1cb82fb0332) (w 0x20840b681a480db 0x1bcc26585c503c6 0x36c0ef80830d1a 0x1c3a0b6c2070406)) (q (w 0x7c0b6809700da 0x7c44b481790ce2 0x240c17d406d83be 0x5b60ef8923072e) (w 0x1a342e280e31041 0x1b40b6870f012e 0x7c0ef896903e2 0x1c4a036c1790ce2))) (q (q (w 0x1bb2071c3e10576 0x6944108425059a 0x1c3c1cb8263097a 0x1aac04880950d1a) (w 0x7c0bc867100da 0x3d407183ac803f 0x1c32036c01f0e3a 0x1b40d880ff0696)) (q (w 0xf8438982b50e2a 0x9e430f864f0b6a 0x97c38b83190e36 0x7840cb868d04ce) (w 0x2474143888905ce 0x81c00f871d01ea 0x13d40f9406d8d56 0x1a3404a86710b8a)))) (q (q (q (w 0x9da071c70f0126 0x1aac036870f012a 0x38e0a080e280db 0x7c42e281130efd) (w 0x1aac07a80e303e6 0xe6c0e940e38f7a 0x9e40ff84b70c9e 0x6fc386834b04fa)) (q (w 0x8640f8818d00fa 0x3d438486c903e6 0x1c5c158801f0e3a 0x1c6c0f082e7051a) (w 0x1c3c46683970dce 0x1aac071868d0126 0x12ec38740e389ea 0x19c404880950d1a))) (q (q (w 0x1b603686ab01c6 0x7c38783b506ed 0xa04071c6ab00da 0x8dc02d802082db) (w 0xb1c18c81a3011a 0x17143e588ea82f3 0x1e5c06e8021011a 0x1ec1bd802d00b6)) (q (w 0x19c4048868d08a6 0x1b400f80e302da 0x860a4801f8d56 0x1bb2036c1390dd9) (w 0x15b40d680e5024a 0x35c0f080f5052e 0x15a40f981cd0e0e 0x23600f81f1037e)))))) (q (q (q (q (q (w 0x7c2c280d10ad1 0x109206ec021011a 0xc3c1df805701a2 0x7c04680dd062a) (w 0x1a8400f40578042 0x1c4a02bc057011b 0x83407a84c300da 0x7cc0c6871b03aa)) (q (w 0x223c0dd85850ad2 0x15c38780970ce2 0x1b600f80210d1a 0x19c403682830e2d) (w 0x1a3402b870f012e 0x23202bc9190042 0x13d4338406d832e 0x15c036870f012e))) (q (q (w 0x23f2010c0210d1a 0x153c419807302b6 0x7c01080d900e2 0x564183401f8dda) (w 0x12dc02685710b2a 0x15e400f827d00ce 0x634084402184f2 0x19a010c0830042)) (q (w 0x29c0c68577009a 0x6fc0e081c303de 0xb4c149829b0042 0x1b24388839f0032) (w 0x9e42bc8083003e 0x1a3438d80d30bb6 0x66070849b0026 0x65c40b81df06dd)))) (q (q (q (w 0x1c1c00c871d021e 0xc34140867100e6 0x193417e83968033 0x7841cb40198032) (w 0x1a840ab80190c9a 0x1a8200cc6a104ae 0x5a4028402184ae 0x15e1c88760809b)) (q (w 0x74a033c13f0171 0x162c2b081c30886 0x89c00582150b86 0x252c2b3400b8196) (w 0x1ba036c87d0b9a 0x1a002c005003a 0x182200ec19b033e 0x261c392406f82e2))) (q (q (w 0x1ab404a86728107 0x32e41d83c8811b 0xaba068c1d90f59 0x223415040d98956) (w 0x38e07b818081bb 0xdfa07ac83f0169 0x37c41141098532 0x30410f83d908fa)) (q (w 0x135c0c086090d9a 0x28c028410f80f2 0x16e442a81cb079e 0x22aa028c10f01ee) (w 0x1443ea885501c6 0x272028c3c90156 0x28e48a80f9005e 0x16c40380e391fe))))) (q (q (q (q (w 0x6fc36a8196821f 0x15340d181ef0a06 0x1e4c4d886c08293 0xb920a4c1490e36) (w 0x6820acc4ad118a 0x19e43ab82e7012a 0x66c06788c50a06 0x209c3fe87610d66)) (q (w 0x16ac2f387f702b2 0x33e166854d0292 0x5260f7817f1015 0x5240cd81a307b5) (w 0x1ff2067c2cd019e 0x171442689170692 0x28c04041498336 0x33c0a481f30147))) (q (q (w 0x904166850b0a2e 0x904087805b02ce 0x2262067c0510176 0x6ca087c4610712) (w 0x8220a4c2d31062 0x9840c085e1038e 0x34a0acc3dd1126 0x38418541678b26)) (q (w 0x5ee2fd881682db 0x772000c6090001 0x4c10682d3105e 0xaa20ccc17b0522) (w 0xeea0ddc207048a 0x17742ed80d30b42 0x1db416981950292 0x83438786970eca)))) (q (q (q (w 0x56c2a7810d0332 0x38412581c9010a 0x3c009817b0522 0xbda042c0630022) (w 0xcdc1294149821a 0x21631d81bb010a 0x1164460419986d6 0x25120e0c2df02f6)) (q (w 0x18e436788030b76 0x1164030829101c2 0x8f40cc81a50382 0xb8416c82df04d6) (w 0x12e20ccc085066e 0x66619b8199040e 0x6640e0c24f0001 0x216070808500c2))) (q (q (w 0x21402d80e10381 0x15ac0a681308333 0x4c605b820b07a2 0x21402e81bb0971) (w 0x93400041998332 0x384042805b0332 0x2161c681668003 0x82c16f82d70025)) (q (w 0x413841998522 0x4c30480848377 0x6ec10582df0022 0x21614880e100f6) (w 0x1d9c0f280ed126d 0x1da41a181e48377 0x3b4320878d071e 0xcb407684ac8383))))))))) (q (q (q (q (q (q (q (q (w 0xbb411f41c38eae 0x70403880570386 0xe3430481bb08c2 0x5ec14880e102ce) (w 0x724009820b091e 0xaa41028221057a 0x218c00882df010a 0x66441785ed0baa)) (q (w 0x11e407682ea8377 0x3ec0ae80b11382 0xad405080f90566 0x81c128815b02d2) (w 0x8840dd80b18452 0x440e482a9040a 0x9c4042800105be 0xcdc0e440018002))) (q (q (w 0x5a412940858452 0x2140ac83dd0392 0x9841388061019a 0x832042c8e10022) (w 0x16c030817b01de 0x25c231860c819b 0xcc43ab86950eb2 0x17542ed886301a6)) (q (w 0xa4407080cd05a6 0x4009805b02f6 0x8f412980610392 0x9c41308085066e) (w 0x1162042c8e10022 0x336042863b05be 0xcb409881a50959 0x59c43d838f0256)))) (q (q (q (w 0x3841418071005a 0x79a077c2290416 0x70c256805705da 0x221413a80ed00e2) (w 0x2c443185ed01de 0x88413785d5105e 0x81415e84590332 0xa4424781c90552)) (q (w 0x4c042800302f6 0x400f80cd00ba 0x542000c08500f6 0x11fa02bc15b074a) (w 0x50c23f408589ee 0x2c61fb83c70836 0x33639280150f55 0x21bc077c919023d))) (q (q (w 0x7c446b87ac81f3 0xa8c12e82a31232 0x31207dc0cd0e4a 0x3261fd83fd0192) (w 0x33606680fb03e5 0x3ee09385310201 0xa842cd88b911b9 0x33400a876908c2)) (q (w 0x47e38787670e4a 0x1e403e80691069 0x342034c11f0352 0x1f1c0f981ef026e) (w 0x27a068c069031a 0x7cc0f7812d037e 0x63c066409f831a 0x12439240cd81a2))))) (q (q (q (q (w 0x4b4262411f802a 0x3343b4811f03e6 0x1a40c680d10ede 0x4dc1b340698ece) (w 0x33641c81f303de 0x4fc0f881cf031d 0x15e02b813481a3 0x47e0fc81fb07cd)) (q (w 0x34620380d10de1 0x25417680f505a1 0x9fc3a186750e72 0x1abc09480c90506) (w 0x7e40fa80f9024e 0x449740f5827e 0x3d4018873481f3 0x344120813f0d9a))) (q (q (w 0x176c32e4031880e 0x7ec0aa848b0c66 0x11343d840d183f2 0x231a078c13f01e2) (w 0x1cf207ac1f903f6 0x344096c0310596 0x3443f8873481a3 0xe5c173833e81a3)) (q (w 0xcf41a187390c2e 0x145c3a287370656 0x176c2f380d10a16 0x7e40fb80f50c66) (w 0x34609680310e7a 0x1124189831d0585 0x1754450811f0e8a 0x7e40fa82e705a2)))) (q (q (q (w 0x1c7a098c7350e86 0x1cda055c0d10156 0xe5c19e82890656 0x179c16882ed0e72) (w 0x36431986910bb6 0x4c40558745023e 0x26d43f887430e6a 0x7d4068871f0a32)) (q (w 0xc439e81f903ee 0x4fc37a4031825a 0xc41c585b10157 0x10c42cb40d18de2) (w 0x183c1e0840f07be 0x38415082ad0c06 0x11940fd81f703ea 0xc439d80d10e7a))) (q (q (w 0x37407a40318de2 0x36618280f881a3 0xd4c39e838b0b61 0x7dc030849701ca) (w 0x1cec23186f103f6 0x37607080310e7e 0x3840fc81f502cd 0x1cec23180dd0e6a)) (q (w 0x34206ec0310e7e 0x25cc11840d1802a 0xc8418880f30b22 0x5a4114804d01ee) (w 0x54024871e809b 0x1cf416580dc802b 0x3d4018873f08c2 0x12600a80d30c66)))))) (q (q (q (q (q (w 0xf4c46c81d11105 0x6f42d8858301d6 0x146442a848b029a 0x12438f80f7009a) (w 0x18cc06984610e7a 0xc439f81f903f6 0x12637880dd002a 0x16c4198807f0e6d)) (q (w 0x7dc026c0f710aa 0x7f4003407f83f2 0x1d1446c850f06be 0x183c42a89490b62) (w 0x11841a982ad01ca 0x7ec0fb807f0e7a 0x37400a80310e7e 0x1fe37880490bce))) (q (q (w 0xa94230804d0e79 0x1fc0a6848b1142 0x1cfc0fc81fb03ee 0x37400a86f10062) (w 0x1bc2026c0490bce 0x184370407f81c6 0x34c03f85b081a7 0x1c7c06884610e7a)) (q (w 0x176c018873f009a 0x22ac2d840498092 0x56c11486f107a6 0x13606e804902d2) (w 0x183c4a480ed0e89 0x13439e8461055a 0x7ec0fb80dd0092 0x1c2400a80310e7e)))) (q (q (q (w 0xc603085ce802b 0xa5a024c2850791 0xbbc0c8404d81c2 0x34610d80e880ff) (w 0x1a82069c4f3028d 0x8d440b40dd82ae 0x42a071c10d118a 0x3840c340e9834a)) (q (w 0x3d6070818881e7 0x62a07bc0e10309 0x3842a0410b81c2 0x4b6070825a823f) (w 0x9f2098c0e104f1 0x384150413581c2 0x51e07082a48287 0xe6a0abc0150b6d))) (q (q (w 0x38416e4159802a 0x59e070826482bb 0x1bda0b4c0e105fd 0x384328417b802a) (w 0x11e00a8046830b 0x7fa0c3c0e10985 0x3840db418981c2 0x63e07083508317)) (q (w 0x15aa0ccc0e106c5 0x38402241b781c2 0xfe070803e808b 0xe7a0ddc0e10731) (w 0x3841d341bd81c2 0x48e07081228383 0x2a087c0e1021d 0x384193400b802a))))) (q (q (q (q (w 0x38626b8164802b 0x262035c1d900d5 0x135c07840998a9a 0xae059802a81e3) (w 0x312059c50d06b1 0x118435d40af815e 0x1ec28b898482cb 0xf220e1c07b014a)) (q (w 0x120c39341c7827a 0x6540cc812d073a 0xb42e980f48333 0x7260a1859b0e3a) (w 0x245447f809d02d5 0x1ec017802d0716 0x23fa0b5c07100f2 0x5ac3c3846110d6))) (q (q (w 0xa4c1078156839b 0xb4c12a8047014e 0xb9c4a7819305aa 0x9241a087550f26) (w 0x634374877500ba 0x11c47c8062808f 0x26c07384970576 0x6fc0be8325060e)) (q (w 0xc0e4818d03de 0x1ccc017802d004a 0x5ac3c3871d0ec6 0x21140b1813d026e) (w 0x1e403d839d0bb6 0x2541914025839a 0x1e439980250ede 0x1c4361807b0ec6)))) (q (q (q (w 0x23fc09e8685039a 0x11e09583c8804b 0x26e33e80970d31 0x39e17984150c29) (w 0x18220abc1b9051d 0x19a40388163801e 0x91c0b1416b80ca 0x108c0b8416b82d6)) (q (w 0x4423182710136 0x182403988dd0d02 0x4a40958071027e 0x5ac1bc8669012e) (w 0x1a62032c3c900ca 0x1a74211846302e2 0x4445b813f04e2 0x16c00786f50256))) (q (q (w 0x1c41e4860900e6 0x14c41c6409b80ca 0x19a4083819b1052 0x82c134412b8136) (w 0x4ac3f583c882d7 0x23fc04e82508257 0x1f84017802d122a 0x19f433f809d80b6)) (q (w 0x1a0423184610792 0x5f6095809b0cd2 0xf2435c809d0d75 0x25435e846308c2) (w 0x26c334812b02fa 0x27602d86088137 0x1ba095c3c900e2 0x2bc45b406f8a16))))))) (q (q (q (q (q (q (w 0x26b40d940af8202 0x20bc2d0863d002a 0x62c10582d50bba 0x5f60ca89df0302) (w 0x5f4009821b0315 0x2dc07b417d8302 0x3940f68125031a 0x16ac36a81af037e)) (q (w 0xf22072c1550b3e 0x1842e380f7848e 0x15a092c0930cd2 0x30c08284a9029a) (w 0x6540dd8135025a 0x1824052800105f2 0x1cc0308031100e 0x49400f806500e2))) (q (q (w 0x15e2b283c88063 0x55419282b70259 0x4740448850814b 0x71c0f981f10046) (w 0x6c4b080a501d2 0x8e0d480610002 0x2633480710011 0x8c2c488090d59)) (q (w 0x19400f800900c2 0x7aa004c0310126 0x2a43344023838e 0x69434986428063) (w 0x21c018408992d2 0xc61d180098012 0xf2409e823b00d1 0xc435a80910cf6)))) (q (q (q (w 0x24460800900ee 0x12741ba86088013 0x9fc4d780f900c2 0xf241678009123a) (w 0x1af2004c00905fa 0xf22018c6c3008a 0x2dc085404580d2 0x1de0bd80a680d3)) (q (w 0x188a004c05d0011 0x21e0ed81d70966 0xe4311819b0045 0x249a011c087028a) (w 0x23c3cb8963000a 0x5144b18623009e 0x188a002c023010e 0x514002819b09e2))) (q (q (w 0xcc49b4005810e 0x7a41d5862303ce 0x3402080db0282 0xe743fb80710bd6) (w 0xf403a875b037a 0x1941c180090aba 0x79a006c0050d36 0x34011c969126e)) (q (w 0x1fdc1c1855d00ea 0x1434d8065073a 0x1574011400d8012 0x1941ce87f70706) (w 0x1434d80750012 0x53c1de800a8047 0x1cac0c48787126e 0x22c03987850112))))) (q (q (q (q (w 0x634440812d01ea 0x1d6c0de82930046 0x15743b886dd00ea 0x16840a388410706) (w 0x176c1bf815f009a 0x2401e8065073a 0xe4002869b0e2a 0x1d449b4005801a)) (q (w 0x26c1ce87f703ce 0x88a005c00512d2 0x25f40df80df0ffe 0xe143c289f103de) (w 0x1e1c00582e705da 0x25c34d803d12d2 0x2404d81471082 0x1da005c0050cfe))) (q (q (w 0x52c29e400d896e 0xcf400687871076 0x1e041f583ed03ce 0x40c0ed886f0952) (w 0x188c17681a70312 0x68c0cf819b0f0a 0x1fdc31e800b031a 0x25c1ce81310d36)) (q (w 0x1b74002867f0136 0x16004803d0ee2 0x1aec04a80f70cfd 0x1a6c02d85eb000a) (w 0x1600286bb0126 0x7bc0ec893702d5 0x188c199802f04e2 0x23742f5874d003a)))) (q (q (q (w 0xb3402d805d0a62 0x140ae400b8352 0x66c41b85ea801b 0xf2408387eb00b6) (w 0x34005887a803b 0x5fc311400b803a 0x760f785030426 0x8e1e4805b0939)) (q (w 0x137c26b857b0e99 0x7bc08b801c8073 0xbb43c281a313e2 0xb9c01c805d0e9a) (w 0x2e0d4800b0046 0x1cac02d80790bd5 0x24ec2ae400b8016 0x1a6c17c87850706))) (q (q (w 0xc47e401d8016 0x7428d857f0047 0x167c3fb807e803b 0x8cc01cc18d01e6) (w 0x48409340418ef2 0xe40f6404f827e 0x1409381010226 0x2c34d874d00f6)) (q (w 0x153c28d872b02aa 0x1a404c40398e2a 0x8fc2fc820b0b42 0xe409e867f0896) (w 0x34020804f0f02 0x216c28d872b02aa 0x1d3400e80050a9e 0x60438a800b0d36)))))) (q (q (q (q (q (w 0x1de40ae40398292 0x32020c005027e 0x21442e404f803a 0x49c0808113022a) (w 0x1de41fd83fd080a 0xe426b8041009e 0x17aa01cc07b003a 0x1ec00687791156)) (q (w 0x24ec07f818109b2 0x2ba027c01d0072 0x146c22281270046 0x13c07f813f0302) (w 0x8e01c807b1276 0x12a42d980e50e55 0x2d4309835d0fee 0x1e041848043087a))) (q (q (w 0x6540208777030e 0x1e1438a800b0d36 0xe6002801d0046 0x6cc32387f70321) (w 0x654002803907be 0x1c54005869b0f0a 0x5f201cc01d0046 0x74184803909be)) (q (w 0x2c34d80230f0a 0x1f446e40398e2a 0x13e03d85eb0182 0x2dc11f83b902d1) (w 0x1ddc020815d0252 0x1401c874d009e 0x1a6c0118785003a 0x6aa00ec7150016)))) (q (q (q (w 0x2242011c785027e 0x1411f820b0c76 0xe6005874d003a 0x10c06b81df10b9) (w 0x86c02980c9018a 0x4a4093816f043a 0xbc448404f827e 0x13c3bc821b11f2)) (q (w 0x3401c801d0016 0x39417a8042809f 0x125c09480c90652 0x8f447c80410ef2) (w 0x184167872b0fa6 0x6842f687f70ff2 0x3402786bb068a 0x1d6c0058715000a))) (q (q (w 0x312006c039003a 0x13643e18329054e 0x1ac1be87868073 0x17b401c81290796) (w 0x1e0407c87790262 0x157417c87850046 0x141c1800d05ce 0x743ad800b0d36)) (q (w 0x2fc1e440058792 0x1600287668017 0x1c4a006c12f0791 0x1af200ec71708c6) (w 0x740c2402382ca 0x3e439040398e36 0x34407c404185ce 0x92c23381c28087))))) (q (q (q (q (w 0x9fc05980fc809f 0x256a029c50d06b6 0x4a41e4405d8a16 0x1c8c091873280cb) (w 0x159c08880b880d3 0x7ba035c9990df2 0x622039c1a30ad2 0xf2203ac0b704b2)) (q (w 0x2b43c240778a62 0x1fe07883c880f3 0x21639180410379 0x2415f8a271025) (w 0x22e12b8812810f 0x193c219809f023d 0xb9c09887330c3e 0x21c409872b00a6))) (q (q (w 0x1a3a043c7310e5a 0x20f401c408f8332 0x19e0ef80668073 0x3ea048c1950365) (w 0x35c3e64093827a 0x4a409980571232 0x25e1e48095827a 0x26cc4fe80850175)) (q (w 0x5dc41b40858596 0x15c049852f04ba 0xb8a02bc0970792 0x277c1e48271013a) (w 0x2372049c07b0496 0x2661e4809782c6 0x8b204ec07b0126 0x1bd436f8969033a)))) (q (q (q (w 0x28404fc08100c2 0xa7404286610716 0x12f402a8040810b 0x9c424e81c10396) (w 0xb401788d9106e 0x21404b800300e2 0x584052872500d2 0x1560aa810a8083)) (q (w 0x10604e80410791 0x13cc04480e70065 0x1b7c4b481df00ce 0x1824040805b0dea) (w 0xb2c0ad838b0036 0xf24019c05f021a 0x19e020809d00ae 0xe2c304805b06ad))) (q (q (w 0x1a61ce87f70792 0x4fc015826102ad 0x1bd436f8011019a 0xf241c586090102) (w 0x41405d806700d2 0x27402b805f0596 0xc0c1f140578082 0x69407683c9012e)) (q (w 0x25a020c0570082 0xf2402fc8cb005a 0x1c41d0816680cf 0x116431c4069812e) (w 0xf22042c21b00c2 0x10404e805700d2 0x262020c057008a 0xe2c304405780f6)))))))) (q (q (q (q (q (q (w 0x1b44c4894680d3 0xcc035811b0b9a 0x1b604b838c80d7 0x226020807b0126) (w 0xfec1a7813f01dd 0xf4c04f8068812f 0x27e28582390f36 0x5c401681cb0add)) (q (w 0xb61e4850b00de 0xca04fc29d013e 0x27c114879b012a 0xce14e80890082) (w 0x2c40ec827b06c1 0x25e22480970472 0xcc438828300d6 0x18a019c089053a))) (q (q (w 0x17c1e588f9097a 0xe3400188ff005e 0x224020803300da 0xdcc0158490805f) (w 0x1bd444282610796 0xe2c03480810022 0x23e2015c79b012a 0x137c3f88043083a)) (q (w 0x182440f80ea8067 0x804455404382e2 0x1534067806310aa 0xce29880330086) (w 0x1f3448c89330145 0xf2429880330602 0xac165802b0067 0xf2405580688057)))) (q (q (q (w 0x21da02fc02b0087 0x18e09f85310276 0xac02f806b8792 0x17e01780890082) (w 0x8c2f781c5018d 0x4fc0f2838f06ca 0x1c40e688ff095a 0x114002806d071a)) (q (w 0x224020802f00be 0x2ec084868c8047 0x18b4419806100b6 0xbe14e870d0472) (w 0xbc18180bd0071 0x1c72017c70f0a16 0x1c3c01780398246 0x741ce85db0e1a))) (q (q (w 0x1cc355401d80ce 0x5cc14e83010d1a 0x179c27c883d05de 0xa64387839d037a) (w 0x27c015402f8596 0x65c07c80bb005e 0xae00e870d0596 0x1aac33280730d19)) (q (w 0x6f40b9883d05de 0x60407c80bb0532 0xe742f3870f032e 0xbc0768038805f) (w 0x1c3c00e802b072a 0x19c021801d8e1a 0xa72015c023013a 0x1a3201cc871012e))))) (q (q (q (q (w 0xbbc1f986d100b2 0xd0c16d84f9107a 0x1c3438780390e3a 0x3e405d809d003a) (w 0xe60158023032e 0x1c3401c838d005d 0x27400e802b00c6 0x59c387402f8046)) (q (w 0x3b438e8343071a 0x740158063005e 0x8c387809d0e1a 0x3840ce83ee803b) (w 0x135c37f83f30a02 0x246441281f08047 0xf22015c13f085a 0x6544ac402f826e))) (q (q (w 0x1cc201cc7610d2a 0x9a020c68f0122 0x8b414e4027838a 0x8e402e89ae8087) (w 0xdc03440438086 0xe1a02cc3c9006f 0xd434d405d80a6 0x5e41cb405f8f0a)) (q (w 0x75c19c40618632 0x1bd436f803b0412 0xe2c13980371186 0xf2404a8069025e) (w 0xee049801d006f 0x1cc43c9829f0ec1 0x19e02b806680c7 0x170418d80710d79)))) (q (q (q (w 0x1b6396875d0f1a 0x1aea01dc03b00cd 0xaa039c787109e 0xae1e4813f0726) (w 0xa72040c08f0e61 0xfc3b1402d805a 0xcf40188063031e 0xca018c17501ba)) (q (w 0xb2c0498063805a 0x2ec27e80808113 0x23e46e83c88103 0xf22048c9150791) (w 0x1bd41e440958796 0x27e3e683c8812f 0xf22050c22f0791 0x941e440a38272))) (q (q (w 0x1be03783c8804b 0xf22052c3790791 0x2401e406980d2 0x124411680d2807b) (w 0x75c004854f0036 0x9c402c84230842 0x4402380951126 0x1a402d800f012e)) (q (w 0x27a007c01d0002 0x3402480591266 0x1a006c00f0126 0x1e004863b097a) (w 0x25ca006c00d00cd 0x71c052891900ee 0x16c404400f8146 0x11e3928083011a)))))) (q (q (q (q (w 0x1ac049806f0065 0x15405b80910596 0x11c165804d0b42 0x12600e800d001e) (w 0x1a5a016c02d0019 0xd241c086b50256 0x1dbc25580930eae 0x12404d876d005a)) (q (w 0x3c02382cb007a 0xca016c01d001a 0xb446f807f13fa 0x262016c00d0596) (w 0x2dc032802f000e 0x168407680cb00aa 0x1e007809b009a 0x9403684ad0369))) (q (q (w 0x264035800300e2 0x1342b681310c9e 0x15c04d814710c6 0x1140078047000e) (w 0x3400e802d000a 0xc00f801c8007 0x1ec02780988007 0x18c16540058076)) (q (w 0xec035803b000a 0x1fec2a683dc800f 0x85c16080b70416 0xe440b880f00aa) (w 0xb9c009891f0102 0x195413f8811112e 0x176c0c080051036 0x3b402685a1073a)))) (w 0x36001803b000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,211),(1,1835194),(2,14698364960),(3,15772106784),(4,1761313),(5,15503532199),(6,1139512967688544288),(9,1753174),(10,1396182408629633049),(12,15100780598),(13,1523891),(16,16711950493),(17,16712081639),(18,16912572540),(19,8458074321772496742411968085991441),(21,241),(24,284381367033567794547415419706245823722438869767610427),(25,76171182131349939247595635),(26,1540297598853234713),(27,1058472371370541242),(29,15436562464),(30,704545),(31,37783396492997435882692637),(32,931005869806295473476797415479),(33,9335169523212674146419),(37,119307481538614),(38,3539054),(40,15503679603),(41,1139539363686473843),(42,1396179110363324454),(46,139103926231259),(47,103372308216037237177638982),(48,136904298406032),(51,15705358522),(52,15772467334),(53,1974503),(54,63145348291008883294171097749844263019),(57,94909975052689621654134834),(58,609136322099945489308148236327),(59,173),(60,9150638986442740015159),(64,614082943879771404803426959415),(66,1892567),(67,5030631860934629112630805751349281),(68,131957167808698),(69,16711950555),(71,15704998054),(73,1925339),(76,15704998026),(78,1794234),(80,15772115079),(106,15503679602),(108,136904701649111),(110,15100780697),(113,136904298406002),(118,16980435058),(135,563012083009683516),(140,134704470073458),(152,3383406),(161,3440750),(163,3407982),(168,9076897086833086054514),(172,309521583996843522005055995938),(182,15436570763),(186,15101296793),(192,15705333875),(193,8634112174271495225478),(214,172627352576042),(216,14021182889409192484956),(218,1855551773537558620),(219,3210102802481504731174),(274,9298289545313575714931),(276,16577781874),(277,15532626932808100134920),(357,15772475506),(372,9298212941231439978587),(399,981902378994466968),(406,190221686366290),(407,190221686366282),(410,15503941746),(419,14020088505352482938909),(422,1032479775976032704315389599826),(434,1080992565912526906),(455,1080992568060010586),(458,131957099716662),(462,3506286),(471,1761467),(556,1622155),(694,3547451),(720,3547447),(740,32040223946946570214768650),(749,3514711),(755,3514715),(810,16980582625),(867,32039338462675541940060166),(956,131957100691567),(989,9150422813659485626426),(1032,16980386008),(1035,1843412),(1037,16980385945),(1096,128657491804298),(1099,1117024664487215319),(1133,1108012508973162535),(1135,136904970133723),(1209,98967590600871),(1221,8043618171438351753274),(1223,8634040080387332194393),(1224,1080990366889271354),(1239,139103322169548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457317 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x374255898b0699 0x4c04087310532 0x51c2a784df09ae 0x1ccc001803b044a) (w 0x1c8c003872b001a 0x262c0d8400f800a 0x7e00180dd003b 0x10401a88db0029)) (q (w 0xb6398868f0f76 0xb400f827f0e59 0xb639580030e66 0x8c010801d0e59) (w 0x193c2ed85a1005a 0xe74026861f0c7a 0x8a404280130262 0x14399872b001e))) (q (q (w 0x34001803b000e 0x15405b808e801f 0x76003804d0b42 0x51c35d82e9004d) (w 0x8633f87870eb6 0x263c00a820b00e9 0x37434d807900be 0xa043c28021002b)) (q (w 0xe742ed8229001a 0x214009804d0b42 0x1c002800f003a 0x262007c0030076) (w 0x1c006801d804a 0x193c0da806c8043 0xc0ba833d00b6 0x4c40068021004b)))) (q (q (q (w 0x1342b6839d0bce 0xc7a006c00f000a 0x8604c800f80e2 0xec0038085001a) (w 0x3601d806b000a 0x34013c0610041 0xa040038005010a 0xda002c0030076)) (q (w 0x3600180078126 0xbe006806b0111 0x2402e881b0041 0xd60028003005e) (w 0xde00180870669 0xb400f80810451 0x1ccc395872d006e 0x193c31e861f0012))) (q (q (w 0x16841ce85db0262 0xd4033803d009a 0x8200fc005005e 0x4c432780090062) (w 0x1342b6839d0bce 0x1401e8003005e 0xb600f809d006a 0x5c178820f0455)) (q (w 0x56401485c90d8e 0xcbc0d68293087e 0x54c0a7832d068e 0x1aec03982e9038a) (w 0x1b743b887870eb6 0x19fc3c28781002a 0x176c098864f0286 0x15b42d0839d0bce))))) (q (q (q (q (w 0x9400e4015809a 0x15b41ce85e70262 0xb41148015009a 0x19c140801f013a) (w 0x2401e802f006a 0x2740108003000a 0x1ac002802f0012 0x9a00ac02f00ce)) (q (w 0x2414080150116 0x160028003005e 0x144c8808906c9 0xc04480428013) (w 0x26bc40d800e802b 0x5402982730132 0x1c3bc400f8006 0x195400740078006))) (q (q (w 0x14003800301da 0x140448006801f 0x82c14c81b6802b 0x116400980b7071e) (w 0x26444b808f00f6 0x240aa80150302 0x542004c005000e 0x25cc1e888170232)) (q (w 0x1dc00d84590016 0x8a40008099011e 0x600380030596 0x1c00088df0065) (w 0x2c04582248017 0x400484d70a9e 0x140018007001e 0x204438e40018056)))) (q (q (q (w 0x12c1cb833d007e 0x19a002c0190d56 0x140768007801a 0x1c1c38d802f072a) (w 0x43a004c0030002 0x1c19a870d0696 0xe5400287170e2a 0x1c740e2871b005e)) (q (w 0x6435587070012 0x1c03580010006 0x1c740e2810e800b 0x12c1cb833d1022) (w 0x8c38b80190d56 0x36401040098e2a 0x1c1c00480e30116 0xc0178005000e))) (q (q (w 0xe03e80018002 0x2002c0d50001 0x284000400782da 0x2e1d780008013) (w 0x60a000c0510001 0x2c00388910022 0x1c0048068800f 0x1400080038006)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h61 h71 h79 h80 h91 h95 h96 h97 h103 h104 h111 h114 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2457317 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R Z1729 u2 2) 34),(R Z2696 u114 114),Z3784⟩,⟨(R u77 (R Z669 u73 73) 77),(R u104 (R u103 Z2046 103) 104),Z2912,Z3914⟩,⟨Z1074,Z2253,(R Z3119 u128 128),(R Z4031 u23 23)⟩,⟨Z1337,(R u63 Z2394 63),Z3456,Z4158⟩⟩,⟨⟨(R Z190 u66 66),(R Z1796 u97 97),Z2745,Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,Z2961,Z3938⟩,⟨Z1156,Z2273,Z3194,Z4054⟩,⟨(R u96 Z1438 96),Z2513,Z3579,(R u96 Z1438 96)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1872,Z2768,Z3860⟩,⟨Z962,(R u98 Z2157 98),Z2994,Z3959⟩,⟨(R u96 Z1222 96),Z2331,(R u63 Z3235 63),Z4097⟩,⟨Z1507,(R Z2615 u59 59),Z3642,Z1507⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R u98 Z1936 98),(R u63 Z2808 63),Z3883⟩,⟨(R u82 Z1010 82),(R u75 Z2212 75),(R Z3068 u91 91),Z4010⟩,⟨(R (R Z1287 u73 73) u91 91),Z2363,Z3327,Z4131⟩,⟨Z1545,Z2652,Z3735,Z1545⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2703,Z3793⟩,⟨(R u77 Z705 77),(R u104 Z2054 104),(R (R Z2935 u59 59) u61 61),Z3921⟩,⟨(R u18 Z1083 18),Z2257,(R u127 Z3151 127),(R Z4036 u91 91)⟩,⟨(R (R Z1366 u11 11) u59 59),(R Z2456 u40 40),Z3491,Z4162⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1813 34),(R Z2749 u119 119),Z3831⟩,⟨(R u82 Z901 82),(R (R Z2112 u73 73) u97 97),Z2965,(R Z3943 u23 23)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2287,(R Z3200 u61 61),Z4059⟩,⟨Z1447,(R (R Z2539 u97 97) u114 114),Z3594,Z1447⟩⟩,⟨⟨Z472,Z1886,Z2781,Z3864⟩,⟨(R u18 Z971 18),Z2166,Z3001,(R Z3983 u91 91)⟩,⟨(R u96 Z1228 96),Z2337,(R u63 Z3246 63),Z4115⟩,⟨(R u96 Z1527 96),Z2629,Z3661,(R u96 Z1527 96)⟩⟩,⟨⟨(R Z590 u11 11),(R u104 (R u98 Z1944 98) 104),Z2859,Z3895⟩,⟨Z1043,Z2224,(R Z3092 u59 59),Z4015⟩,⟨(R u18 Z1297 18),Z2369,Z3335,Z4137⟩,⟨(R u96 Z1643 96),Z2656,Z3741,(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1766,(R Z2722 u61 61),Z3810⟩,⟨Z788,Z2064,Z2943,Z3926⟩,⟨(R u82 Z1103 82),Z2262,(R u127 Z3161 127),(R Z4042 u91 91)⟩,⟨Z1402,(R Z2460 u40 40),Z3508,Z4166⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),Z2753,Z3837⟩,⟨(R u82 Z907 82),Z2117,Z2971,Z3950⟩,⟨(R u96 Z1210 96),(R (R Z2302 u13 13) u61 61),Z3222,Z4063⟩,⟨Z1478,(R u34 (R u18 Z2561 18) 34),Z3613,Z1478⟩⟩,⟨⟨Z498,Z1898,Z2788,Z3874⟩,⟨(R u18 Z985 18),(R Z2191 u59 59),(R Z3015 u114 114),Z3991⟩,⟨Z1239,Z2345,(R u63 Z3265 63),Z4121⟩,⟨Z1533,Z2636,Z3697,Z1533⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R Z2880 u40 40),(R Z3901 u91 91)⟩,⟨Z1053,Z2231,Z3100,(R Z4020 u23 23)⟩,⟨(R u82 Z1316 82),Z2375,Z3412,Z4143⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2670,Z3760,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z1780,Z2735,Z3818⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,Z2953,Z3934⟩,⟨(R u82 Z1114 82),Z2268,(R u127 Z3165 127),(R Z4047 u91 91)⟩,⟨Z1414,Z2488,Z3574,Z1414⟩⟩,⟨⟨Z287,(R u98 Z1839 98),Z2761,Z3849⟩,⟨Z925,(R u98 Z2145 98),Z2989,Z3955⟩,⟨Z1214,(R u77 Z2322 77),(R Z3226 u128 128),Z4085⟩,⟨(R u77 Z1490 77),Z2600,Z3635,(R u77 Z1490 77)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 Z1911 34),(R Z2800 u114 114),Z3878⟩,⟨(R u82 Z1000 82),(R u75 Z2200 75),(R u127 Z3050 127),Z4000⟩,⟨Z1259,Z2357,(R u63 Z3270 63),Z4127⟩,⟨(R u96 Z1539 96),(R Z2643 u119 119),Z3721,(R u96 Z1539 96)⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),(R u104 (R u103 Z2042 103) 104),(R u104 Z2897 104),Z3908⟩,⟨Z1065,Z2242,Z3107,(R Z4026 u23 23)⟩,⟨(R u82 Z1328 82),Z2379,Z3432,Z4154⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2682,Z3764,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1735 98),(R Z2697 u114 114),Z3787⟩,⟨Z671,(R u104 (R u103 Z2047 103) 104),Z2922,Z3915⟩,⟨Z1076,Z2254,(R Z3120 u128 128),(R Z4032 u23 23)⟩,⟨Z1346,Z2435,Z3458,Z4159⟩⟩,⟨⟨(R Z191 u66 66),Z1799,Z2746,Z3828⟩,⟨(R u82 (R u65 Z864 65) 82),Z2093,Z2962,Z3939⟩,⟨(R (R Z1176 u71 71) u95 95),Z2274,Z3197,Z4055⟩,⟨(R u96 Z1439 96),Z2525,Z3589,(R u96 Z1439 96)⟩⟩,⟨⟨(R u1 Z415 1),(R Z1875 u39 39),Z2773,Z3861⟩,⟨(R Z964 u91 91),(R u98 Z2158 98),Z2995,Z3960⟩,⟨(R u96 Z1223 96),Z2332,(R u63 Z3236 63),Z4099⟩,⟨Z1509,(R Z2616 u59 59),Z3644,Z1509⟩⟩,⟨⟨(R (R u75 (R Z562 u73 73) 75) u91 91),(R u98 Z1937 98),(R u63 Z2811 63),Z3884⟩,⟨(R u82 Z1011 82),(R u75 Z2216 75),Z3071,Z4011⟩,⟨Z1288,Z2365,Z3328,Z4132⟩,⟨Z1546,Z2653,Z3737,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1746,Z2706,Z3801⟩,⟨(R u77 Z706 77),(R u104 Z2055 104),(R (R Z2938 u59 59) u61 61),(R Z3922 u23 23)⟩,⟨(R u18 Z1087 18),Z2258,(R u127 Z3152 127),(R Z4039 u91 91)⟩,⟨(R (R Z1367 u11 11) u59 59),(R Z2457 u40 40),Z3493,Z4163⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R Z1824 u40 40),(R Z2750 u119 119),Z3832⟩,⟨(R u82 Z902 82),(R (R Z2114 u73 73) u97 97),Z2966,(R Z3944 u91 91)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2297 u61 61),(R Z3201 u61 61),Z4060⟩,⟨(R (R Z1470 u13 13) u61 61),(R u34 (R u18 Z2551 18) 34),Z3595,(R (R Z1470 u13 13) u61 61)⟩⟩,⟨⟨(R Z483 u2 2),(R u103 Z1892 103),Z2782,Z3866⟩,⟨(R u18 Z974 18),Z2170,Z3003,(R Z3984 u91 91)⟩,⟨Z1231,Z2339,(R u63 (R (R Z3247 u59 59) u61 61) 63),Z4118⟩,⟨(R u96 Z1528 96),Z2630,Z3665,(R u96 Z1528 96)⟩⟩,⟨⟨(R u75 Z601 75),(R u98 Z1948 98),Z2860,Z3896⟩,⟨(R Z1046 u23 23),Z2228,(R Z3093 u59 59),Z4016⟩,⟨(R u18 Z1299 18),Z2370,Z3337,Z4138⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2664,Z3756,(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1768 u39 39),(R Z2726 u61 61),Z3813⟩,⟨Z790,Z2065,Z2946,Z3929⟩,⟨(R u82 Z1107 82),Z2265,(R u127 Z3162 127),(R Z4044 u91 91)⟩,⟨Z1403,(R Z2461 u40 40),Z3525,Z4167⟩⟩,⟨⟨Z249,(R u104 (R u98 Z1836 98) 104),Z2755,Z3840⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z2972,Z3951⟩,⟨Z1211,(R u77 Z2309 77),Z3223,Z4064⟩,⟨(R u77 Z1481 77),Z2594,Z3620,(R u77 Z1481 77)⟩⟩,⟨⟨Z504,(R Z1903 u97 97),Z2793,Z3875⟩,⟨Z995,(R (R Z2193 u11 11) u59 59),(R Z3016 u114 114),Z3995⟩,⟨Z1247,Z2348,(R u63 Z3266 63),Z4122⟩,⟨Z1535,Z2640,Z3716,Z1535⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u104 (R u103 Z2039 103) 104),Z2881,Z3902⟩,⟨Z1058,Z2233,Z3101,(R Z4023 u23 23)⟩,⟨(R u82 Z1319 82),Z2376,Z3415,Z4147⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2678,Z3761,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z159,(R u103 Z1789 103),Z2736,Z3820⟩,⟨(R u18 (R u1 Z838 1) 18),Z2077,Z2955,Z3935⟩,⟨(R u82 Z1115 82),Z2269,(R u127 Z3166 127),(R Z4048 u91 91)⟩,⟨(R u96 Z1432 96),Z2499,Z3575,(R u96 Z1432 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1841 98),Z2762,Z3854⟩,⟨Z926,(R u98 Z2148 98),Z2990,Z3956⟩,⟨Z1215,(R Z2323 u111 111),(R Z3227 u128 128),Z4091⟩,⟨(R u77 Z1493 77),Z2601,Z3637,(R u77 Z1493 77)⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R u34 Z1922 34),(R Z2802 u114 114),Z3880⟩,⟨(R u82 Z1007 82),Z2204,(R u127 Z3055 127),Z4006⟩,⟨Z1268,Z2358,(R u63 Z3272 63),Z4128⟩,⟨(R u96 Z1540 96),(R Z2645 u119 119),Z3722,(R u96 Z1540 96)⟩⟩,⟨⟨(R u79 (R u77 Z659 77) 79),(R u104 (R u103 Z2043 103) 104),(R u104 Z2901 104),Z3909⟩,⟨Z1069,Z2243,Z3113,(R Z4028 u23 23)⟩,⟨(R u82 Z1329 82),Z2380,Z3439,Z4155⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2690,Z3767,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1736 98),(R Z2699 u114 114),Z3789⟩,⟨(R Z694 u13 13),(R u104 Z2051 104),(R (R Z2933 u59 59) u61 61),Z3917⟩,⟨(R u18 Z1081 18),Z2255,(R Z3122 u128 128),(R Z4033 u23 23)⟩,⟨(R Z1363 u59 59),Z2448,Z3488,Z4160⟩⟩,⟨⟨Z194,(R u34 Z1801 34),(R Z2747 u119 119),Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z2096,Z2963,Z3941⟩,⟨(R (R Z1177 u95 95) u119 119),Z2276,(R Z3198 u61 61),Z4056⟩,⟨Z1440,(R (R Z2537 u97 97) u114 114),Z3591,Z1440⟩⟩,⟨⟨(R u1 Z426 1),(R u103 Z1880 103),Z2776,Z3862⟩,⟨(R Z967 u91 91),(R u98 Z2160 98),Z2997,(R Z3981 u23 23)⟩,⟨(R u96 Z1225 96),Z2333,(R u63 Z3244 63),Z4101⟩,⟨Z1510,(R Z2620 u59 59),Z3651,Z1510⟩⟩,⟨⟨Z565,(R u104 (R u98 Z1942 98) 104),(R u63 Z2817 63),Z3885⟩,⟨Z1023,(R Z2217 u111 111),Z3085,Z4012⟩,⟨(R u18 Z1290 18),Z2367,Z3331,Z4135⟩,⟨Z1551,Z2654,Z3738,Z1551⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1754,Z2710,Z3803⟩,⟨Z716,(R u104 Z2057 104),Z2940,(R Z3923 u91 91)⟩,⟨(R u18 Z1089 18),Z2259,(R u127 Z3153 127),(R Z4040 u91 91)⟩,⟨Z1394,Z2458,Z3495,Z4164⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u104 (R u98 Z1826 98) 104),Z2751,Z3833⟩,⟨(R u82 Z903 82),(R (R Z2115 u73 73) u97 97),Z2968,Z3945⟩,⟨Z1182,(R (R Z2299 u13 13) u61 61),Z3211,Z4061⟩,⟨(R (R Z1471 u13 13) u61 61),(R u34 (R u18 Z2557 18) 34),Z3596,(R (R Z1471 u13 13) u61 61)⟩⟩,⟨⟨(R Z484 u2 2),(R u103 Z1893 103),Z2783,Z3868⟩,⟨(R u18 Z981 18),Z2171,Z3004,Z3985⟩,⟨Z1235,Z2341,(R u127 Z3253 127),Z4119⟩,⟨(R u96 Z1529 96),Z2634,Z3670,(R u96 Z1529 96)⟩⟩,⟨⟨Z607,(R u98 Z1950 98),Z2863,Z3899⟩,⟨Z1051,Z2229,(R Z3094 u59 59),(R (R Z4017 u23 23) u91 91)⟩,⟨(R u18 Z1303 18),Z2371,Z3339,Z4139⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2665,Z3758,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z146,(R Z1769 u39 39),Z2732,Z3816⟩,⟨Z792,Z2067,Z2947,Z3930⟩,⟨(R u82 Z1109 82),Z2266,(R u127 Z3163 127),(R Z4045 u91 91)⟩,⟨Z1404,(R u104 Z2472 104),Z3553,Z1404⟩⟩,⟨⟨Z262,(R u104 (R u98 Z1837 98) 104),Z2756,Z3841⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2128 34),Z2977,Z3952⟩,⟨Z1212,(R u77 Z2311 77),(R Z3224 u128 128),Z4081⟩,⟨Z1482,Z2595,Z3632,Z1482⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z1905,Z2794,Z3876⟩,⟨(R u82 Z997 82),(R (R Z2195 u11 11) u59 59),(R u127 Z3045 127),Z3996⟩,⟨Z1248,Z2349,(R u63 Z3267 63),Z4123⟩,⟨Z1536,(R Z2641 u119 119),Z3718,Z1536⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),(R u104 (R u103 Z2040 103) 104),(R Z2883 u40 40),Z3904⟩,⟨Z1063,Z2235,Z3105,(R Z4024 u23 23)⟩,⟨(R u82 Z1323 82),Z2377,Z3417,Z4151⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2679,Z3762,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨Z172,(R u103 Z1790 103),Z2743,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z2083,Z2959,Z3936⟩,⟨(R u82 Z1119 82),Z2270,Z3175,(R Z4049 u91 91)⟩,⟨(R u96 Z1433 96),Z2511,Z3577,(R u96 Z1433 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1852,Z2763,Z3858⟩,⟨Z937,(R u98 Z2151 98),Z2991,Z3957⟩,⟨(R u96 Z1216 96),Z2329,(R Z3229 u128 128),Z4093⟩,⟨(R Z1495 u95 95),Z2604,Z3639,(R Z1495 u95 95)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R Z1929 u40 40),(R Z2804 u114 114),Z3881⟩,⟨(R u82 Z1008 82),Z2210,(R u127 Z3056 127),Z4007⟩,⟨(R (R Z1282 u73 73) u91 91),Z2361,Z3317,Z4129⟩,⟨(R u96 Z1541 96),(R Z2646 u119 119),Z3724,(R u96 Z1541 96)⟩⟩,⟨⟨(R u79 (R u77 Z660 77) 79),(R u104 (R u103 Z2044 103) 104),(R u104 Z2904 104),Z3912⟩,⟨Z1070,Z2250,Z3117,(R Z4029 u23 23)⟩,⟨(R u82 Z1331 82),(R u63 Z2385 63),Z3452,Z4156⟩,⟨(R u34 Z1719 34),Z2691,Z3773,(R u34 Z1719 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u98 Z1739 98),Z2700,Z3791⟩,⟨(R Z695 u13 13),(R u104 Z2052 104),(R (R Z2934 u59 59) u61 61),Z3918⟩,⟨(R u18 Z1082 18),Z2256,(R Z3123 u128 128),(R Z4034 u91 91)⟩,⟨(R (R Z1364 u11 11) u59 59),Z2451,Z3489,Z4161⟩⟩,⟨⟨(R u1 Z200 1),(R u34 Z1802 34),(R Z2748 u119 119),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),Z2102,Z2964,Z3942⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2281,(R Z3199 u61 61),Z4057⟩,⟨(R Z1444 u91 91),(R (R Z2538 u97 97) u114 114),Z3593,(R Z1444 u91 91)⟩⟩,⟨⟨Z460,(R u103 Z1881 103),Z2778,Z3863⟩,⟨Z970,(R u98 Z2161 98),Z2998,(R Z3982 u23 23)⟩,⟨(R u96 Z1226 96),Z2335,(R u63 Z3245 63),Z4114⟩,⟨(R Z1521 u32 32),Z2622,Z3654,(R Z1521 u32 32)⟩⟩,⟨⟨(R Z588 u11 11),(R u104 (R u98 Z1943 98) 104),(R (R Z2829 u23 23) u39 39),Z3886⟩,⟨Z1032,Z2223,Z3086,Z4014⟩,⟨(R u18 Z1293 18),Z2368,Z3333,Z4136⟩,⟨(R u63 Z1566 63),Z2655,Z3739,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1755,(R Z2721 u61 61),Z3806⟩,⟨(R Z723 u80 80),(R u104 Z2063 104),Z2941,Z3924⟩,⟨(R u18 Z1094 18),Z2261,(R u127 Z3154 127),(R Z4041 u91 91)⟩,⟨Z1398,(R Z2459 u40 40),Z3496,Z4165⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u98 Z1827 98),(R Z2752 u119 119),Z3835⟩,⟨(R u82 Z906 82),(R (R Z2116 u73 73) u97 97),Z2969,Z3947⟩,⟨Z1198,(R (R Z2300 u13 13) u61 61),Z3212,Z4062⟩,⟨(R (R Z1473 u13 13) u61 61),(R u34 (R u18 Z2560 18) 34),Z3604,(R (R Z1473 u13 13) u61 61)⟩⟩,⟨⟨Z497,(R u103 Z1894 103),Z2787,Z3873⟩,⟨(R u18 Z983 18),Z2172,(R Z3013 u114 114),Z3986⟩,⟨Z1236,Z2343,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z4120⟩,⟨(R u96 Z1530 96),Z2635,Z3675,(R u96 Z1530 96)⟩⟩,⟨⟨(R Z617 u80 80),(R u104 (R u103 Z1985 103) 104),Z2872,(R Z3900 u23 23)⟩,⟨Z1052,Z2230,(R Z3096 u59 59),(R Z4018 u23 23)⟩,⟨(R u18 Z1308 18),Z2374,Z3341,Z4140⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2666,Z3759,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z148,(R u103 Z1777 103),Z2733,Z3817⟩,⟨Z795,Z2070,Z2952,Z3931⟩,⟨(R u82 Z1113 82),Z2267,(R u127 Z3164 127),(R Z4046 u91 91)⟩,⟨Z1410,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3572,Z1410⟩⟩,⟨⟨Z263,(R u104 (R u98 Z1838 98) 104),Z2757,Z3848⟩,⟨Z917,(R u34 Z2131 34),Z2978,Z3953⟩,⟨(R u96 Z1213 96),(R u77 Z2320 77),(R Z3225 u128 128),Z4083⟩,⟨(R u77 Z1483 77),Z2597,Z3633,(R u77 Z1483 77)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u34 Z1910 34),Z2799,Z3877⟩,⟨(R u82 Z998 82),(R (R Z2196 u11 11) u59 59),(R u127 Z3049 127),Z3998⟩,⟨Z1251,Z2356,(R u63 Z3269 63),Z4124⟩,⟨(R u96 Z1538 96),(R Z2642 u119 119),Z3719,(R u96 Z1538 96)⟩⟩,⟨⟨(R u77 Z653 77),(R u104 (R u103 Z2041 103) 104),(R Z2884 u40 40),Z3907⟩,⟨Z1064,Z2240,Z3106,(R Z4025 u23 23)⟩,⟨(R u82 Z1325 82),Z2378,Z3418,Z4153⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2680,Z3763,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨Z187,(R u103 Z1791 103),Z2744,Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),Z2086,Z2960,Z3937⟩,⟨(R u82 Z1120 82),Z2271,Z3177,Z4051⟩,⟨(R u96 Z1437 96),Z2512,Z3578,(R u96 Z1437 96)⟩⟩,⟨⟨(R u104 Z395 104),Z1860,Z2767,Z3859⟩,⟨Z950,(R u98 Z2154 98),Z2992,Z3958⟩,⟨(R u96 Z1217 96),Z2330,(R u63 Z3234 63),Z4095⟩,⟨Z1500,Z2606,Z3641,Z1500⟩⟩,⟨⟨(R u75 Z547 75),(R u104 (R u98 Z1932 98) 104),(R Z2805 u114 114),Z3882⟩,⟨(R u82 Z1009 82),(R u75 Z2211 75),(R u127 Z3061 127),Z4008⟩,⟨(R (R Z1285 u73 73) u91 91),Z2362,Z3318,Z4130⟩,⟨(R u96 Z1542 96),Z2647,Z3733,(R u96 Z1542 96)⟩⟩,⟨⟨(R u77 Z664 77),(R u104 (R u103 Z2045 103) 104),(R (R Z2907 u119 119) u128 128),Z3913⟩,⟨Z1072,Z2252,(R Z3118 u128 128),(R Z4030 u23 23)⟩,⟨(R u82 Z1332 82),(R u63 Z2388 63),Z3454,Z4157⟩,⟨(R u34 Z1723 34),(R Z2695 u114 114),Z3774,(R u34 Z1723 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
