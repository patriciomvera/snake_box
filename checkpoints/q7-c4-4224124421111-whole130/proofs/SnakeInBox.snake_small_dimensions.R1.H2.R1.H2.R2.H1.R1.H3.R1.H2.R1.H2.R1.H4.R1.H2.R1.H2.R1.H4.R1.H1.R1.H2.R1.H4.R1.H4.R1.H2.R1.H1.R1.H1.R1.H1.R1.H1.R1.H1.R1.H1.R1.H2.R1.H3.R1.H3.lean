import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2569185 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136352327729216) (lf 141838208024582) (lf 141838208024582)) (lf 132504104607913) (lf 14832803989) (lf 1693423836756607064)) (node (lf 10403094675) (lf 1116992775226982552) (lf 999919527894007962) (lf 3326245)) (node (lf 51131384602653) (lf 14228750536) (lf 66528037642343) (lf 3473761)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 16040911023) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 102816619602099) (lf 118211661586583) (lf 139104664527037)) (node (lf 1237015) (lf 103366643761306) (lf 121510733389981) (lf 3359031)) (node (lf 8117414157133615890572) (lf 5973286983) (lf 136905372803241) (lf 3506539)) (node (lf 58827831861259) (lf 7583965201) (lf 8892402629997261095088) (lf 105563585773596))) (node (node (lf 13624254603) (lf 1482931) (lf 8120901717) (lf 8658034801)) (node (lf 963870385950048390) (lf 68723839311917) (lf 1585337443753328672) (lf 3522881)) (node (lf 105563922038928) (lf 7181279307) (lf 130307900137643) (lf 3342709)) (node (lf 7315365933) (lf 63228026183699) (lf 134156727894226) (lf 1966192))) (node (node (lf 5436088337) (lf 12953510069) (lf 51133398212635) (lf 3482023)) (node (lf 10404368996933625331722) (lf 1135012671898681500) (lf 1612345848116297798) (lf 3293523)) (node (lf 96218610196615) (lf 6241755211) (lf 13429734148749316948012) (lf 3473791)) (node (lf 35737416622121) (lf 1089990970819895442) (lf 136905641320661) (lf 138550679928886)))) (node (node (node (node (lf 9799024774) (lf 128657222615126) (lf 9799024774) (lf 9799024774)) (lf 1080969475564880040) (lf 48934106587159) (lf 16712016089)) (node (lf 14161207443) (lf 33539064487979) (lf 8389369947) (lf 3162411)) (node (lf 121506840682651) (lf 6912925767) (lf 66528037642313) (lf 3162467)) (node (lf 1450153) (lf 614471) (lf 62129722695729) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 131957099724906) (lf 110511187370119) (lf 110511187370119)) (lf 133602810945683) (lf 999917878962176150) (lf 139104597409980)) (node (lf 10256632912558071889926) (lf 35738222026805) (lf 1135028616763703500) (lf 3359035)) (node (lf 2214830097) (lf 7047159881) (lf 1117020816129196200) (lf 3342701)) (node (lf 102816082649227) (lf 114912656949392) (lf 1990771) (lf 128653330300956))) (node (node (lf 909820593553113227) (lf 1548469) (lf 8120901657) (lf 8657969217)) (node (lf 119307280507017) (lf 106115557187765) (lf 1859683) (lf 3293509)) (node (lf 1474728) (lf 58829979607051) (lf 1071986469458690218) (lf 3449251)) (node (lf 3288719399) (lf 120410953392339) (lf 133605831098546) (lf 100067235512366))) (node (node (lf 936836693155217544) (lf 12282306713) (lf 1558295504352788506) (lf 3162391)) (node (lf 120407060603019) (lf 1441222253865304096) (lf 128108608643271) (lf 3473751)) (node (lf 127004935774343) (lf 5436448781) (lf 132507057873101) (lf 85771570872336)) (node (lf 62125695688721) (lf 6241820755) (lf 134706483601589) (lf 126456320278586)))) (node (node (node (node (lf 581639) (lf 138552827412566) (lf 581639) (lf 581639)) (lf 63225878454323) (lf 1540279456911376406) (lf 68727329366077)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 6241820701) (lf 3359023)) (node (lf 121508719763613) (lf 127008023060679) (lf 13282196226605859799080) (lf 3424615)) (node (lf 1908905) (lf 7583965261) (lf 13577380161132188991536) (lf 128653061865496))) (node (node (node (lf 110512261177481) (lf 133057014022256) (lf 110512261177481) (lf 110512261177481)) (lf 133603213598867) (lf 1777753) (lf 1139544861982818492)) (node (lf 100615582834823) (lf 33539064504349) (lf 1135028616360984732) (lf 3522875)) (node (lf 4362346513) (lf 13490512009) (lf 1630362445917470794) (lf 3441009)) (node (lf 102266259726474) (lf 50033618231379) (lf 1666395641519816786) (lf 1425454))) (node (node (lf 112160656171146) (lf 1499191) (lf 119311441666201) (lf 3195139)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 194621209395299) (lf 3162443)) (node (lf 56628540153895) (lf 129206375243915) (lf 1941613) (lf 3391869)) (node (lf 1071953480082866342) (lf 120410819158163) (lf 66528306159669) (lf 131953073193006))) (node (node (lf 7674638256168252833928) (lf 16711688373) (lf 121510733439131) (lf 3391773)) (node (lf 837755303000948874) (lf 106115489988768) (lf 127008828350631) (lf 3391835)) (node (lf 127005875298439) (lf 15906480331) (lf 131957302051020) (lf 102264245534736)) (node (lf 91882494582086001678942224) (lf 7852499029) (lf 1135043461982863540) (lf 136351925076026)))) (node (node (node (node (lf 11208302727) (lf 133055537627226) (lf 11208302727) (lf 11208302727)) (lf 63225610002451) (lf 122610110881991) (lf 14020102025498824900668)) (node (lf 117108257235091) (lf 103916399583387) (lf 105181121517887267174711324) (lf 3162419)) (node (lf 8117288054694580748428) (lf 117661167575174) (lf 136904835915977) (lf 3342697)) (node (lf 58827026571307) (lf 663569) (lf 132507057856721) (lf 138548666662936))) (node (node (node (lf 614411) (lf 138554706460786) (lf 614411) (lf 614411)) (lf 1482805) (lf 8120901719) (lf 8658067577)) (node (lf 118209782145159) (lf 68723570860061) (lf 6241853473) (lf 3408193)) (node (lf 106113677893777) (lf 14564270217) (lf 131407546245347) (lf 3391859)) (node (lf 4094009387) (lf 63227623530515) (lf 134706483716307) (lf 1753174))) (node (node (lf 385041) (lf 170427993604118) (lf 977398781112287384) (lf 3293443)) (node (lf 50031738724379) (lf 139101174472861) (lf 16242262243) (lf 3359055)) (node (lf 56628540137479) (lf 128656552321162) (lf 68726792478797) (lf 3359103)) (node (lf 130853629149350) (lf 133605361344659) (lf 13724918087124272185396) (lf 126456051843126))) (node (node (lf 5570224147) (lf 16711688345) (lf 999920078253867210) (lf 3195173)) (node (lf 981886983751221386) (lf 178126521466952) (lf 1044962122311188646) (lf 3318163)) (node (lf 1035927981128999046) (lf 14027432077) (lf 16175194343) (lf 128652524994576)) (node (lf 106114751783057) (lf 14295916693) (lf 2039929) (lf 126456722931776))))) (node (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 132503030800529) (lf 16443416725) (lf 1693423836756508760)) (node (lf 12013707411) (lf 1116998272919339160) (lf 1810525) (lf 3162407)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 62129454243913) (lf 3490145)) (node (lf 11879653543) (lf 5436432455) (lf 1080995317913796782) (lf 1245208))) (node (node (node (lf 891803995751907463) (lf 133056342933606) (lf 891803995751907463) (lf 891803995751907463)) (lf 133602945179827) (lf 122609976533143) (lf 139104664395965)) (node (lf 47832447000599) (lf 846779546229620890) (lf 139103053766813) (lf 3424567)) (node (lf 1318945) (lf 7047028807) (lf 132506789159081) (lf 3178861)) (node (lf 10994520702001000833034) (lf 132505178579089) (lf 1085498367919390896) (lf 117658213859356))) (node (node (lf 11476885643) (lf 12685058227) (lf 5973385241) (lf 1056889)) (node (lf 1253401) (lf 68723839311901) (lf 1585337443753263136) (lf 3547567)) (node (lf 434217) (lf 7181393995) (lf 131407411962059) (lf 3252619)) (node (lf 1433647) (lf 12470404365078758055954) (lf 134156727894194) (lf 1982578))) (node (node (lf 5436219409) (lf 12282405017) (lf 1558296054712647754) (lf 3514795)) (node (lf 102814874558611) (lf 1581121) (lf 1612345848116297766) (lf 3342675)) (node (lf 127005338443943) (lf 7315497035) (lf 13429788191944845393964) (lf 3506559)) (node (lf 62125695688745) (lf 1089990970954113170) (lf 136905641320629) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 48934106488855) (lf 136905574121688)) (node (lf 12013756563) (lf 33539064422427) (lf 6241869853) (lf 3244331)) (node (lf 103914386186381) (lf 5839052807) (lf 66528037642281) (lf 3309923)) (node (lf 11879653513) (lf 183623811153990) (lf 62129722499121) (lf 117657945423896))) (node (node (node (lf 110512261111943) (lf 133056611369066) (lf 110512261111943) (lf 110512261111943)) (lf 102816619585683) (lf 972895731106496662) (lf 139104597278908)) (node (lf 10256777027746147745798) (lf 35738222026797) (lf 995415378645057692) (lf 3391803)) (node (lf 4362346525) (lf 14027399367) (lf 1117024664621220008) (lf 3285391)) (node (lf 129205167055019) (lf 131955422757008) (lf 64329148555347) (lf 131951865233436))) (node (node (lf 86321394720907) (lf 1482901) (lf 136903762043093) (lf 1056833)) (node (lf 10268876937) (lf 106115557187741) (lf 63229100089443) (lf 3342661)) (node (lf 1368103) (lf 12175328519691929477130) (lf 1071986469458493610) (lf 3187075)) (node (lf 1360113478899417126) (lf 133605092925651) (lf 2007157) (lf 105564793733166))) (node (node (lf 936845489248239752) (lf 16711606441) (lf 122610379350227) (lf 3277079)) (node (lf 120409073885339) (lf 11806492703664571285536) (lf 128108608643239) (lf 3490135)) (node (lf 100617059360903) (lf 7315628109) (lf 139104127639757) (lf 1179664)) (node (lf 62126769446957) (lf 7852433491) (lf 139104933028053) (lf 128655343566906)))) (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 63225475784723) (lf 1540278906820018198) (lf 68727329235005)) (node (lf 15944596496403) (lf 1414162721943142426) (lf 8389369933) (lf 3457327)) (node (lf 121508719730837) (lf 118210990497927) (lf 136905372803303) (lf 3457383)) (node (lf 15637749897) (lf 663625) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 136355548954736) (lf 1138699) (lf 1138699)) (lf 837769598330101906) (lf 5973401685) (lf 3129472)) (node (lf 118207768879239) (lf 68723570860085) (lf 14967070935) (lf 3277117)) (node (lf 10625612834976674545680) (lf 14564335817) (lf 1630362445917470762) (lf 3457393)) (node (lf 128654538793098) (lf 63227757764691) (lf 1666395641519816754) (lf 1490998))) (node (node (lf 139275) (lf 30239992635415) (lf 136903762043033) (lf 3227907)) (node (lf 1269787) (lf 139100906021021) (lf 133606435250403) (lf 3244363)) (node (lf 30239724199943) (lf 129207314768011) (lf 68727060930667) (lf 3416479)) (node (lf 1071953480082866342) (lf 133605361377491) (lf 68727329415221) (lf 136351119769646))) (node (node (lf 1204243) (lf 16711590041) (lf 121510733373595) (lf 3244321)) (node (lf 981870491076804746) (lf 630857) (lf 1071984270166999238) (lf 3473755)) (node (lf 819750800968704134) (lf 13758980237) (lf 138554371817676) (lf 105562780467216)) (node (lf 106114751783081) (lf 14564368595) (lf 1117027414004367540) (lf 138550948364346)))) (node (node (node (node (lf 13355786375) (lf 136354072559706) (lf 13355786375) (lf 13355786375)) (lf 11289668611578937106450) (lf 122610110881943) (lf 14020102025498824769596)) (node (lf 99516339658901) (lf 102816351084699) (lf 139103053766869) (lf 3277107)) (node (lf 8117414157133615939732) (lf 126457260597382) (lf 136904835915945) (lf 3359083)) (node (lf 58827831877675) (lf 7583965201) (lf 132507057856689) (lf 1277980))) (node (node (node (lf 2885902347) (lf 138555109113976) (lf 2885902347) (lf 2885902347)) (lf 4094074931) (lf 5973401625) (lf 8658067569)) (node (lf 819738705199775878) (lf 35738221977629) (lf 6241787937) (lf 3440961)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 131407546245323) (lf 3424627)) (node (lf 7315234859) (lf 63228026216531) (lf 134706483716275) (lf 1785946))) (node (node (lf 385035) (lf 1396146124410372118) (lf 1117012018828214424) (lf 3326211)) (node (lf 50031738707987) (lf 139100905971869) (lf 1892455) (lf 3457359)) (node (lf 10847144907794660253702) (lf 128657491845258) (lf 68726792478765) (lf 3383707)) (node (lf 1450033) (lf 1089990970954121427) (lf 13724936101522781667380) (lf 128655075131446))) (node (node (lf 3422773267) (lf 16711491737) (lf 999920078253867162) (lf 3227941)) (node (lf 1286173) (lf 1679561) (lf 1071984270166769830) (lf 3375457)) (node (lf 1384489) (lf 15906611405) (lf 16175194287) (lf 131951059927056)) (node (lf 132504104607919) (lf 14832836821) (lf 66528306077785) (lf 128655746220096))))) (node (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (lf 132504104607889) (lf 9003002018649834406036) (lf 136905641238745)) (node (lf 10403111059) (lf 1116998272785121432) (lf 6241869909) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 5839069255) (lf 66527500755017) (lf 3514795)) (node (lf 1384615) (lf 663627) (lf 1974385) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 102816485367955) (lf 999917878962176198) (lf 139104127525053)) (node (lf 47832446984211) (lf 102816283967642) (lf 139103053717661) (lf 3506487)) (node (lf 35736342732825) (lf 5973352521) (lf 136904835670185) (lf 3244397)) (node (lf 10994736874783114616842) (lf 132505178546321) (lf 1085498367650955440) (lf 119857237147676))) (node (node (lf 13624369291) (lf 12148170901) (lf 8120901705) (lf 8658034753)) (node (lf 84122774184073) (lf 68723570810909) (lf 1585337443484827680) (lf 3178821)) (node (lf 160532187676712) (lf 6107521035) (lf 131407411962027) (lf 3375481)) (node (lf 26941189349415) (lf 12470512451469814947858) (lf 134156727763122) (lf 2031736))) (node (node (lf 114910844559501) (lf 16711606453) (lf 1558296054712647706) (lf 3547567)) (node (lf 120407060603027) (lf 35738221944865) (lf 1612345848116068390) (lf 3359063)) (node (lf 100616656707719) (lf 6241787981) (lf 13429788193594314162220) (lf 3539327)) (node (lf 35737416622097) (lf 1744981) (lf 139104664576213) (lf 117660227125306)))) (node (node (node (node (lf 188423) (lf 133055269191766) (lf 188423) (lf 188423)) (lf 32439284441139) (lf 1540279456911474758) (lf 2072701)) (node (lf 14161240211) (lf 1414163272303001642) (lf 68725718605853) (lf 3309867)) (node (lf 121506572230797) (lf 6912794631) (lf 13282160193960348811304) (lf 3342691)) (node (lf 15637815465) (lf 1712209) (lf 62129454063665) (lf 119856968712216))) (node (node (node (lf 92919001391241) (lf 136355146301546) (lf 92919001391241) (lf 92919001391241)) (lf 133603213631667) (lf 999917878962077846) (lf 139104060407996)) (node (lf 100615582834835) (lf 35738222026781) (lf 1135028616763703452) (lf 3473723)) (node (lf 2214797329) (lf 14564270279) (lf 1925227) (lf 3375473)) (node (lf 129204361715851) (lf 131955422724240) (lf 64329148424243) (lf 136349911810076))) (node (node (lf 112710479126669) (lf 2007221) (lf 119311441764505) (lf 3162371)) (node (lf 119307280490633) (lf 139101174472891) (lf 194620672491619) (lf 3162439)) (node (lf 30239724216359) (lf 129207314784459) (lf 1062978719843958954) (lf 3219847)) (node (lf 97318524510375) (lf 118211795902611) (lf 68727597867123) (lf 119858445107246))) (node (node (lf 936845490254913676) (lf 16711606425) (lf 122610379350171) (lf 3244315)) (node (lf 120409073868947) (lf 1441222253865205792) (lf 128108608413863) (lf 3539287)) (node (lf 127005875364007) (lf 14027432139) (lf 139104396091597) (lf 95667175669776)) (node (lf 62126769446953) (lf 6241853525) (lf 139104933028021) (lf 131953878499386)))) (node (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 122610110882003) (lf 68726792364093)) (node (lf 46731190542357) (lf 103916399648939) (lf 6241755165) (lf 3522863)) (node (lf 121508719730829) (lf 127007083520135) (lf 132506789404873) (lf 3211625)) (node (lf 1400875) (lf 7583965257) (lf 13577380161131920359472) (lf 133051108442136))) (node (node (node (lf 221195) (lf 138554572243056) (lf 221195) (lf 221195)) (lf 1089971177462849682) (lf 66526426882133) (lf 1958111)) (node (lf 118209782161559) (lf 33539064438813) (lf 14967062742) (lf 3350935)) (node (lf 88521223381137) (lf 15638077641) (lf 1630362445917274154) (lf 3482023)) (node (lf 128655344099466) (lf 47834460741651) (lf 1666395641519685682) (lf 1523770))) (node (node (lf 3154255879) (lf 170427993702438) (lf 136903762026649) (lf 3260675)) (node (lf 32437539397651) (lf 106115557138589) (lf 15705358563) (lf 3293515)) (node (lf 56628540203047) (lf 128657491853515) (lf 62129722712141) (lf 3473789)) (node (lf 130853696299178) (lf 120410953375891) (lf 68727597867093) (lf 105565330604086))) (node (node (lf 1812127763) (lf 12953395353) (lf 122610245066955) (lf 3293473)) (node (lf 981886983818403986) (lf 696393) (lf 1071984270166999206) (lf 3490139)) (node (lf 1035927981531660455) (lf 14832771277) (lf 138554573168844) (lf 119856431841296)) (node (lf 97318524493969) (lf 14832804051) (lf 1135041812513849524) (lf 117660629778496)))) (node (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 11289920813158069854226) (lf 122609976631495) (lf 14020102025498287898684)) (node (lf 117108525703317) (lf 103366643826858) (lf 121510733455517) (lf 3309875)) (node (lf 8117414157133615939724) (lf 1646665) (lf 128108608430249) (lf 3391851)) (node (lf 58827831894059) (lf 7583965261) (lf 1085498367919587536) (lf 100066027552796))) (node (node (lf 10403029131) (lf 7852171315) (lf 66526426882121) (lf 1056893)) (node (lf 963853893275631750) (lf 68723839311925) (lf 5973352481) (lf 3473729)) (node (lf 88521156264080) (lf 1663051) (lf 131407546245291) (lf 3277173)) (node (lf 4094042157) (lf 50033618214931) (lf 134706483585203) (lf 1884262))) (node (node (lf 385031) (lf 12282388631) (lf 1794139) (lf 3350935)) (node (lf 50031738707979) (lf 864795044787683484) (lf 57731273482311) (lf 3490127)) (node (lf 10847144912192706764806) (lf 1679437) (lf 68727060930637) (lf 3408255)) (node (lf 35737416622125) (lf 981902380739747986) (lf 13724936103172250435636) (lf 131953610063926))) (node (node (lf 5570256915) (lf 864791196094234776) (lf 999920078253801626) (lf 3260709)) (node (lf 33537319477275) (lf 1745097) (lf 1071983720075411622) (lf 3408225)) (node (lf 3288670247) (lf 14832738445) (lf 16040943847) (lf 136349106503696)) (node (lf 132503030849681) (lf 16443449557) (lf 13872528070710125199448) (lf 131954281152576))))) (node (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 864788446912512144) (lf 1761367) (lf 16712114393)) (node (lf 12013723795) (lf 1531963) (lf 6241869901) (lf 3309863)) (node (lf 103914654638235) (lf 6912811079) (lf 66527500754985) (lf 3539297)) (node (lf 15637749927) (lf 663623) (lf 62129722695761) (lf 102264782405656))) (node (node (node (lf 92919001325703) (lf 138553901154406) (lf 92919001325703) (lf 92919001325703)) (lf 133603213615283) (lf 8191327264458147414166) (lf 139104597410012)) (node (lf 47832446984199) (lf 1548349) (lf 139103053652125) (lf 3522871)) (node (lf 2214830105) (lf 7047094345) (lf 1080992019110232232) (lf 3309933)) (node (lf 10994736881380184383498) (lf 131955422757064) (lf 1085497268139327664) (lf 126454307012636))) (node (node (lf 13624500363) (lf 16443154611) (lf 5973286937) (lf 1056881)) (node (lf 119307280507029) (lf 95509714816837451367415836) (lf 12987084339227268874272) (lf 3227973)) (node (lf 1482921) (lf 7181262859) (lf 1071986469458690250) (lf 3424633)) (node (lf 3288719403) (lf 12470512453668838203410) (lf 1099011914909499570) (lf 2064508))) (node (node (lf 792721505079361672) (lf 12953510057) (lf 1558296054712582170) (lf 3383707)) (node (lf 102814874558603) (lf 1441222253865304112) (lf 1612345298024710182) (lf 3424599)) (node (lf 127005875314855) (lf 7315529805) (lf 139104396091627) (lf 83572547584016)) (node (lf 62126769446959) (lf 5973385299) (lf 139104664576181) (lf 119859250413626)))) (node (node (node (node (lf 319495) (lf 136353804124246) (lf 319495) (lf 319495)) (lf 63225610018867) (lf 1540279456911474710) (lf 68727329366109)) (node (lf 14161436819) (lf 1414163272303001626) (lf 8389369941) (lf 3326251)) (node (lf 121508719730843) (lf 12027736550504451858438) (lf 13282196222757367775272) (lf 3359079)) (node (lf 1384585) (lf 663629) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 138554169589866) (lf 110511187435657) (lf 110511187435657)) (lf 133602945163411) (lf 999917328870719638) (lf 1139544861982818492)) (node (lf 118207768879251) (lf 68723839311931) (lf 1135028616763637916) (lf 3506491)) (node (lf 4362346521) (lf 15638012103) (lf 59930565173323) (lf 3408241)) (node (lf 129205167022219) (lf 1728595) (lf 63228563054643) (lf 138548935098396))) (node (node (lf 112159850864778) (lf 16443220149) (lf 136903762043081) (lf 3187075)) (node (lf 14563942553) (lf 103916399665309) (lf 194621209362531) (lf 3342663)) (node (lf 56628003282983) (lf 120410282221707) (lf 1071985919098699946) (lf 3375485)) (node (lf 96768768688294) (lf 133605361361107) (lf 66528306159701) (lf 126455514972206))) (node (node (lf 936845490254913672) (lf 12953493657) (lf 121510733439179) (lf 3277083)) (node (lf 120409073868939) (lf 12953460897) (lf 131407143526599) (lf 3359067)) (node (lf 127005338427527) (lf 14832738507) (lf 138554573168874) (lf 100065222246416)) (node (lf 62126769446929) (lf 7852466261) (lf 139104664330421) (lf 133053390143546)))) (node (node (node (node (lf 10134560903) (lf 131956025983066) (lf 10134560903) (lf 10134560903)) (lf 63225878470707) (lf 119311441748119) (lf 14020102025498824900700)) (node (lf 86321931657363) (lf 103916399648923) (lf 8389369885) (lf 3211569)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 132506789404841) (lf 3309929)) (node (lf 32438747504683) (lf 925777) (lf 132507192107217) (lf 136349643374616))) (node (node (node (lf 352267) (lf 136355683172466) (lf 352267) (lf 352267)) (lf 1089973376486105234) (lf 5973401673) (lf 1949918)) (node (lf 118209782145171) (lf 68723570860077) (lf 6241853521) (lf 3375425)) (node (lf 106113677893785) (lf 15638143177) (lf 1630361895557480490) (lf 3506545)) (node (lf 3288703019) (lf 63228026200147) (lf 1666395090623021106) (lf 1572928))) (node (node (lf 139271) (lf 170427993702422) (lf 136903761928345) (lf 3285391)) (node (lf 50029725442067) (lf 139101174472885) (lf 16242229475) (lf 3342667)) (node (lf 56628003266567) (lf 119860459298954) (lf 62129722712109) (lf 3506557)) (node (lf 130853696299174) (lf 133605092909203) (lf 68727597867061) (lf 119858981978166))) (node (node (lf 3422740499) (lf 16711688361) (lf 122610245066907) (lf 3178789)) (node (lf 981886983818403978) (lf 696397) (lf 8781695141208057757862) (lf 3244381)) (node (lf 1035923583082487942) (lf 15906513101) (lf 16175194347) (lf 126453501706256)) (node (lf 132503030849705) (lf 16443416787) (lf 1135043461982617780) (lf 119859653066816)))) (node (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 11289920815357093109778) (lf 122609976631447) (lf 139104664527069)) (node (lf 954862087250813074) (lf 103366643826842) (lf 139103053766861) (lf 3326259)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 136905372803273) (lf 3457387)) (node (lf 58827026554891) (lf 7583965257) (lf 1085498367919587504) (lf 102265050841116))) (node (node (lf 11476770955) (lf 7852236853) (lf 66526426882073) (lf 8658067521)) (node (lf 963870386017198226) (lf 35738221912093) (lf 1585337443753328720) (lf 3506497)) (node (lf 105563922071704) (lf 6107537483) (lf 130307900334251) (lf 3309941)) (node (lf 7315267629) (lf 63227757748243) (lf 133605898215603) (lf 1917034))) (node (node (lf 1187857) (lf 100617260679318) (lf 51133398278171) (lf 3449251)) (node (lf 10404224881745549475850) (lf 1135012671898730676) (lf 57731273482279) (lf 3162451)) (node (lf 100617059377319) (lf 5436448843) (lf 68727060930605) (lf 3441023)) (node (lf 62125695688749) (lf 1089988771796639890) (lf 139104933028083) (lf 136351656640566))) (node (node (lf 5570453523) (lf 1116998272919437464) (lf 990912328639266970) (lf 3309861)) (node (lf 51129505521691) (lf 1745101) (lf 1908841) (lf 3440993)) (node (lf 7046766631) (lf 15906480269) (lf 16040943791) (lf 138548129792016)) (node (lf 106114751733905) (lf 16443482325) (lf 1693423836756607080) (lf 133053792796736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2a41ec3d30849 0x1dca3e5c1e903de 0x1db63e5876d03ce 0xc023e5c3970715) (w 0x1d6c387483f8666 0x2106224878e8e1f 0x1d6c35b48438a02 0x20cc2248792908b)) (q (w 0x1b0633286c0908f 0x2104412484985da 0x212e069829e9083 0x1aec426c7490e8d) (w 0x1d1c3a48730909f 0x214e26984f290a3 0x1a4242ac4510601 0x1d2437f46918eb6))) (q (q (w 0x18043a3c4c50e8e 0x216628085fc90af 0x216e33387590c65 0x1bec42ec75b0eb1) (w 0x1314430c63310bf 0x1aa63ad86a890c7 0x219641083a10eed 0x219e3e083a10ed5)) (q (w 0x51436486f90cfd 0x1984389486985f2 0x1d12435c4e70e27 0x21b6319885d90ba) (w 0x61c295486f90b2 0x21ce1b6883e90e3 0x16543ac875b0e59 0x1d0c39248758c66)))) (q (q (q (w 0x158e17c85630d8e 0x72a43bc1ab03b1 0x79c176487982aa 0x21f63b1863290f7) (w 0x21fe31986650ec9 0x1ed2440c2ad0f55 0x10b2441c7b10356 0x10e443148858166)) (q (w 0x222635b82ec910f 0x1a62445c2310011 0x87433b86998e96 0xabc173488d828a) (w 0x224612685f6911f 0x18e42eb82b30c31 0x78c28585909127 0xcac199842c912b))) (q (q (w 0x2266195831a912f 0x8ca425c2a71095 0x159c2ce489b8482 0x227e2ef85c4913b) (w 0x522450c5670a8d 0x1d4c37e48a384de 0xb643e348a58ea2 0x1c1438148a78f6e)) (q (w 0x130c455c6bf1153 0x1b6e39a86da915b 0x1b72457c64b0f6d 0x197c35146dd8e0a) (w 0x1d443a986b88cbf 0x22c607480088d47 0x1d6c37748b381ca 0x1aba45bc6fb116b))))) (q (q (q (q (w 0x1d4c35546af8cc6 0x1abe35786f48d57 0x22e607180e70011 0x18ca45dc8b50e9d) (w 0x21fc353475f8ebe 0x228e13a88a290ff 0x1a4a42ac44d10a9 0xb7431446938cc2)) (q (w 0x3dc00380f4917b 0x3de3ad86a081eb 0xa3a350c84f0c01 0x198c35248bf8416) (w 0x1b9e3a486e68cc7 0x1a52372c75b0dc9 0x5b412f46958cca 0x230e24f83009183))) (q (q (w 0x1bea462c4390f89 0x1d4c3a848c78dca 0x232e0f981489193 0x19f410f86570d35) (w 0x1a6e36282f88caf 0x1a02466c2750291 0x76232ec1450cba 0xb3414f46818352)) (q (w 0xa7c021829c919f 0x234e45582ea91a3 0x152a46ac3d50851 0x177c2e148d78356) (w 0x236e269854891b3 0x1b6246ec16d03ad 0x1d4c37846d98eb6 0x18fc31c88008de3)))) (q (q (q (w 0x23862ef860a91bf 0x238e32086491001 0x168a472c6430f89 0x190c40048e78ada) (w 0x5b40ec48e98c96 0x208c1dd881291d7 0xabc15687ae91db 0xbac422875891df)) (q (w 0x211616187598c66 0x1a02478c50109c9 0x132c3df46818c6a 0x169247ac7c311e7) (w 0xf3421448999132 0xcd429448f7889a 0x1d8a47cc5a30b3e 0x190c41947638e0a))) (q (q (w 0xcdc2d248fb8c8e 0x198439948fd8666 0x24061bb857491ff 0x9fa38dc75b0e35) (w 0xbb213fc283028e 0x76c0eb428383ca 0x1cee3a4873a8eb7 0x15ca481c03f00cd)) (q (w 0x16942cf890586ee 0x81a484c191120f 0x6140ba490b8312 0x654105829c82eb) (w 0x243e0c8833a921b 0x24461208249053d 0x1932489c1890291 0x433b89158e96)))))) (q (q (q (q (q (w 0x6640cf8917828a 0x246e22486009233 0x1ce248ec5cd0f89 0x1adc17547398ea6) (w 0x247648e87c6923f 0x1936327864d0001 0x16d2327c8c90e5d 0x6743e9472f8b9a)) (q (w 0x55412c47d38fe2 0x199633286b09243 0x186a358c5510c39 0x55427349238b9a) (w 0x249e24b8616924b 0x24a602180450a9d 0x1af2495c5670a91 0x172c31346618cc2))) (q (q (w 0x24be0ca81d8925b 0x18aa330c6610e65 0x1652498c5cb054e 0x159c31349338742) (w 0x230e24d88c2926b 0x24b249bc3fd0be5 0xa82496c5b10aa2 0x172c315493988e2)) (q (w 0x1c7a49ec4831277 0x1ab6356893f8e6a 0x17ca4a0c18303a9 0x250e3168627049e) (w 0x14d24a2c2d70c55 0x1ab41484947833a 0x1c72356c19d0a6a 0x7d40eb471d8ea6)))) (q (q (q (w 0x252e26585369293 0xa324a6c5510c59 0x14542ce494f8cca 0x254e0aa825492a3) (w 0x1b7a4aac3ff0c59 0x255e36286df8e96 0x18aa368c74b0da1 0x7943bd4959859a)) (q (w 0x1f460e181e70fa2 0x12024adc5530c39 0x154c2c9495d87a6 0x1c463a4871092bf) (w 0x10ba3a4c2b90f41 0xc024b0c01d0042 0x10c0ea496387f6 0x259e010842c92cb))) (q (q (w 0x16742d1818d0a51 0xff419c830092d3 0x25b6105825e92d7 0x17d24b7c3f50601) (w 0x1fea2fac60b049a 0x14c24b8c7f90996 0x90413e492d925a 0x182c0c8852692e7)) (q (w 0x25d60d681d88a4f 0x5da4bbc93f0a69 0x25e612f8177830a 0x18724bdc24905e1) (w 0x1b12333c6670e9e 0x1b1617c8001122a 0x24562c0857f09a9 0x25f61068215122d))))) (q (q (q (q (w 0x188c4bfc24f0bed 0xbc40c482809303 0x260e26485c28503 0xa924c2c22d04bd) (w 0xff43134987845a 0xc601883009313 0x262e31e864b1005 0x12ba469c8d30981)) (q (w 0x1cda256c4ad05fe 0xf4c21444af8e0a 0x263642a88848e6f 0x182a4c7c3ff0b81) (w 0x182a292c525089e 0x195c0a249918322 0xdd41be806a8caf 0x236e2be88da9327))) (q (q (w 0x265605b80b90011 0x265e240836f08f5 0x18024ccc22d0b91 0x173442ec63310ba) (w 0x267643084c09337 0x118c4cfc6f10eb9 0x18f424489a18c66 0xcfc1a286c49347)) (q (w 0x269626985c0867f 0x11ec23c804506b1 0x26a61248148934f 0x26ae31f82c305d1) (w 0x26b612385bd0be5 0x1a8632286a105d1 0x1bba4d7c37b0ae5 0x17f2333c4630cce)))) (q (q (q (w 0x167a377c4ff0b96 0x154c29849b18402 0x26d628985a49367 0x231c26249b78c6a) (w 0x1d8431949b98822 0x16924ddc7350ec3 0x180c0ed89bd89fe 0x26bc2ce49bf85da)) (q (w 0x1c7c39a86f29383 0x1c7e1a1853708c6 0x1cd6123824f0539 0x140422487470c05) (w 0x270e24484668e8f 0x1c0a4a0c94103b1 0x7b42c844af895e 0x271611685c28e07))) (q (q (w 0x163a4e3c2e50c39 0x1c0a4e4c503073e 0x91c0a447038a16 0x273643f82569397) (w 0x95c331c6630dd5 0x93412085c4939f 0x274e120814893a3 0x9dc0a449d59322)) (q (w 0x27661cb858e93af 0x13d24edc1af130d 0xe4c26249dd8a2e 0x278622484c093bf) (w 0x26724f1c45d0969 0x1d7431949e58906 0x27a63a8875313cf 0x1d8c37549eb8c32))))))) (q (q (q (q (q (q (w 0x27b620887638c66 0x125c4ce49ef8612 0x27ce18d842a93e3 0x26724fac9e90c2d) (w 0x1d4c3ae49f78912 0x1b2c17c47518ea2 0x15d40b489dc8d97 0x17a42f2875d8292)) (q (w 0x26440a449dd8b82 0x1a8e351861c93f3 0x27ee157812f05d2 0x1872375c7050dd5) (w 0x222a3a8c6330ea2 0x19943b249fd835e 0xa4e319829313ff 0x2732353c6c30d4d))) (q (q (w 0x7c21446c38146 0x4bc4ce4a01884a 0x163c25784be9407 0x280418d8424940b) (w 0x164a504c431140f 0x26ec3994a0b872e 0x18da4ddc58f0e67 0x21b43014a0d8aee)) (q (w 0x283e28084e090db 0x18da508c27113f1 0x61427a4a138afa 0x153a50bc51b142b) (w 0x59c27a4a198362 0xbe250ec51b1437 0x274c2e146c78d8e 0x287e139814893a7)))) (q (q (q (w 0x13cc27a80210631 0x13cc43884fc9443 0x288e127829e90e3 0x12fa512c5130c15) (w 0x177c3134a2790c2 0x104446384be9453 0x1b2636482f8918f 0x17da515c4c90b81)) (q (w 0x28b62e085c9048e 0xbe2517c1bf0ac5 0x112c50342f992ae 0x1bd638286f492af) (w 0x18ca382c0ef0901 0x15dc4b449ff93fe 0x101604e84049463 0xd5a24dc49b0c4d))) (q (q (w 0x28ce2a48547008e 0x130a51ac9ff051d 0x122442fc63310be 0x18cc4cf8464946f) (w 0x28e6165829e933f 0x1f2a51dc3090715 0x145c0a44a3d8612 0x290628d8148947f)) (q (w 0x2572521c5130b39 0xffc4c0495d8966 0x216632088589303 0x246a47bc0af11ed) (w 0x190444a491b8c86 0x234e32588d2912b 0x2112502c6471409 0x190c3a348458c7e))))) (q (q (q (q (w 0x222632288888e8f 0x232cc6590001 0x1944000465b8cb6 0x194e32980008ca3) (w 0x512000c6550001 0x19e40a246558cee 0x19e633d81448cef 0x51233dc67d0289)) (q (w 0x1d9431941458cfe 0x19c63a986708c67 0x1b3233ec74b0e11 0x1d2c334467f8e96) (w 0x1a0e3a586828cd3 0x1942344c74b0d11 0x1d3433b46518e9a 0x194e3a186528cef))) (q (q (w 0x1b1a33cc7430cf1 0x1cac00046c78e86 0x19ee395867a8003 0x1b5233ac6f90ce9) (w 0x1be437046cd8df2 0x196637c86588dab 0x1a3a364c6f90d91 0x1ad434f468f8d6a)) (q (w 0x196e35a865a8d3f 0x25d235ac3f71359 0x18fc44746e18afe 0x1c2631e89f68df3) (w 0xf72395c63d146d 0x1d0e0478009062e 0x25a23a5c3431475 0x97444d474d8ae6)))) (q (q (q (w 0x216c3a285fe84bb 0x1d9615682e88ea7 0x2682447c6f113cd 0xdec2d149758686) (w 0xf7404785c29343 0x14142838868935b 0x28de02181b293ef 0x28ee002808912f1)) (q (w 0xa7c522c04301e5 0x29260d982a4948f 0x1ada525c007011a 0x212c2324a4d90b6) (w 0x279c3a786f10c36 0x1ccc2c9484b90b6 0x293e32c869c8e67 0x263a528c56d12d1))) (q (q (w 0xfdc2e4498f87ea 0x15e431b4a538b86 0x1094277863694ab 0x29662b9859c94af) (w 0x119a52dc2c10cb9 0x123406c861d1176 0x178451248bb8572 0x28ae1d78a2a94bb)) (q (w 0xf72351c6a305d5 0x13242e44a5f8112 0x298e52682ec94c3 0x13fc176884f0c05) (w 0x213e2d1859d03b6 0x82c532c3af0b89 0xa7c51b829c94cf 0x26140b3828494d3)))))) (q (q (q (q (q (w 0x82c1d78a6094d7 0x260e105898294c3 0x1a8a536c5131381 0x16742d2855103b6) (w 0xb3431646a38a26 0x1cce2a9873294df 0x261a538c3af08f5 0xf5c2174a738366)) (q (w 0x29de1e0833e94eb 0x199a53cc9e90c35 0x275a333c5530686 0x29341744a7b84e2) (w 0x16c4297861694fb 0xbc253fc8c908c6 0x196165811d00ca 0x18aa540c3bb133d))) (q (q (w 0x28c2074a8385a6 0x2a1e2e585b0950b 0x1c9a38bc6c90e2d 0x7042b0c5610d92) (w 0x19dc38a850c8383 0x14c449f86e88e4f 0xd0c18484cb081a 0x2140044a898776)) (q (w 0xb5616a81489517 0x2a362af855d10d1 0x163a547c1db0b29 0x15c43134a918aa6) (w 0x2a5615787589527 0x198617686610b29 0x18b251dc08f1475 0xdbc2a34a97849e)))) (q (q (q (w 0x2a6e09588d29533 0xc3a54ec2f90789 0x22a425f430f8022 0x2a861cb8a26953f) (w 0x2a8e25284a70601 0xebc4ba4aa58c5a 0x2aa626485b6954f 0x2aae2f283cb0809)) (q (w 0x2622394c65d0e51 0x80c0a4498987f6 0x2abe09782e8955b 0x17fa558c5cd13e9) (w 0x10744384ab38a16 0x2ad62a9861690e3 0xc0c55bc3af0849 0xf8255cc7cb08c6))) (q (q (w 0x2aee21684250112 0xbc255ec3af08c9 0x2b0616c8abf840a 0x1672561c2fb1465) (w 0x167a562c32f0656 0x1c2a563c5a3066a 0x2b2626783c50daa 0x2212187c30f0715)) (q (w 0x15f44294885862e 0x2b2e10285a490a7 0x1042566c4d31459 0x151a185c30b001a) (w 0x2b462be8acf89a6 0x1702569c1db0eb1 0x10b256ac5e50796 0x179c2e14ad7816a))))) (q (q (q (q (w 0xd941b0838a95b3 0xe4006865a95b7 0x1e41e34add8716 0x1b8a56fc40d0822) (w 0x104403c83c715ba 0xdc41ac43c7881a 0x2b8e0c1814895c3 0xbc217cc2f915bd)) (q (w 0x7fc0a44ae58272 0x2ba616d814895cf 0x126636386f70931 0x16cc2d8807f0785) (w 0x15a41a685468def 0x2bb6259863695d7 0x11e423e83d51161 0xe41a548b18966))) (q (q (w 0x15dc44e4aef8716 0x2bc61ea8008913b 0x163c2ca836b145d 0xd842984af38a02) (w 0x197438c4af586d6 0x2be6188842495ef 0x229630d88a50981 0x2bee17488ab0981)) (q (w 0x2ad257ec98f1459 0xcbc27a4aff8b9a 0xb341504b0189fa 0x2c16075829e9607) (w 0x28ca54dc2ad1535 0x2c1e2698acf06de 0x8d2584c3170859 0x2c2e15282a10486)))) (q (q (q (w 0x2272586cac50849 0x95a587c333066e 0x2c3c5864b118416 0x18a2586c5770ace) (w 0x39c1504b138b72 0x2258bc1af162b 0x28ca58cc0b3015e 0x2341ef4b139626)) (q (w 0x34c45f4b1b88fa 0x1be245fc47b0b8a 0x1c1ee4b1d83da 0x15442d34b1f86ae) (w 0x2c8e184840c9643 0xa7a525c08f1495 0x7b41734b25946e 0x186c2eb85d5151a))) (q (q (w 0x15d42a34b278c3a 0xe442ae858e9653 0xbf41888aba8723 0x15e428a8a589657) (w 0xebc2da4a5985f6 0xd6423e4b2d8416 0xf7c003808d165f 0x172c42e4b31934e)) (q (w 0x28cc28a84d69667 0x2cd62b38577113a 0x24c642e893105d1 0xc0259bc4970985) (w 0x15d259cc4a1093a 0xba259dc54706f6 0x130c59ec7070d82 0x692351c6a3071a)))))))) (q (q (q (q (q (q (q (w 0x217a0d2c6790d16 0x1b4434d4b3f872e 0xd861b086d195de 0x5ca38bc7170a1d) (w 0x15b43134b418042 0xebc19e892c9687 0x13ca496c47b08fa 0x8da5a0c4f51682)) (q (w 0x29b211bc25f0482 0x112c1804a6d8af2 0x10cc25f4b45889e 0xcb45104b47891e) (w 0x11541804b4989e6 0xffc2fa445588ae 0x2d362898a251697 0x20fe1fd8375107d))) (q (q (w 0x17d617e851f0be9 0x52258dcb1b08f1 0x15ac1804b4f84f6 0x2d4e15782e896a3) (w 0xbaa5aac0e508f5 0xb643164b57855e 0x18aa5adc55116b3 0x1aa5aec5ed05a2)) (q (w 0x22c11a405180a2 0x1425afc29d0542 0x196c36b405192d6 0x1d7c39d85b08daf) (w 0x13ca5b0c4cb12d7 0x8ac12f4b6389fe 0x10aa5b3c0b716cb 0x285c0a44b69875e)))) (q (q (q (w 0x2db6135814896d7 0x15dc29081890b3d 0xedc53b4b6f8ace 0x29de0918068876f) (w 0x2c8a50eca1d0291 0x1d8e3b18b718776 0x168a5b9c73b0ebd 0xabc3514b75871a)) (q (w 0x1b6445a8ab88d47 0xdec1b884789573 0x2de624f8a2896ef 0x2d125bdc8a90e41) (w 0x2df61e984b316ee 0x28325bfc22d053d 0xe5c5484b81882a 0x178c11385c49523))) (q (q (w 0x2d145be8b789707 0x2df6105825496f3 0xbdc1da86d70695 0xf1c2068039001a) (w 0x1bec36c86e50f96 0xbde1cb84bf118e 0x28a431482d30955 0x15b4514434b8bbe)) (q (w 0x26b42e043b58602 0x231e00180ba8daf 0x21a24d6c2c1122d 0x19dc34b4b8582fa) (w 0x10ec54241f183e2 0x2a1659c847c8d2f 0x2425c3c6b50c5d 0xb5c0a440998132))))) (q (q (q (q (w 0x2e2e17e84aa9713 0x2e360f581ed0cb9 0x546283815109c5 0x1382283c5ad04ad) (w 0x1cfc2ec4b8f8606 0xdbc4b14b918d92 0x2e561c684be9727 0x2e5e11f83ef1721)) (q (w 0x2e661eb80b70851 0xf2c5cdc5e10b81 0x18745cb8616973b 0x2c3c4c48300972f) (w 0x21243834b9f8ace 0x2e8628b89b09093 0x25ba5d1c2310549 0xc9c270496f86de))) (q (q (w 0x6860d08536974b 0xf825aac3d916a9 0x1d142fe4ba787e6 0xbfc2b689429753) (w 0x2eb617f85709757 0x1314301858d05d9 0x216c454884d0d6e 0x17fa2c6c87d0ebe)) (q (w 0x12bc2ca4baf847e 0x2ece1dd840e9763 0xa7a5dac3bb0819 0x1abc1484bb79116) (w 0x2ee605182588d5f 0x1a7e10d869f0d95 0x20fc3054bbb847a 0x2efe2f3862a977b)))) (q (q (q (w 0x16725e0c6a704b1 0x2a325e1c30106f6 0x11925e2c5d70baa 0x2240044bc781b2) (w 0x6a41504bc9803a 0x2cf61568b3c9797 0x234e161849711a5 0x2d5a5e6c4490e11)) (q (w 0x1be2456c489115a 0xae430e4bcf949a 0x2f4e0ca81d497a3 0x11243ef4bd58522) (w 0x14242858a8c97af 0x2f6e03d888c97b3 0xba257dc44915f5 0x78432a4bdd857a))) (q (q (w 0x122c54d4bdf83ba 0x2f8615482e89537 0x512473c3a311cd 0xa925f1c1dd03c2) (w 0x247a5f2c2a10486 0xa8248fc85b055a 0x14fc0ea4be781d6 0x2d8e2648b6297d3)) (q (w 0x2fae1fe83f30b81 0x7525f4cbe90b3d 0x134c5f54bed83fa 0x2fc6121862a97df) (w 0x75a5f9c1b503b1 0x58c27a4bf583fa 0x2dd62a88b7497ef 0x297a5fcc4830981)))))) (q (q (q (q (q (w 0x22dc2314a5f87e6 0x89c14e4bfb8982 0x15241b8835697fb 0x8c414f4bff8a9e) (w 0xb4c071811a9803 0x47404081209807 0x2b3e2ba8ace8103 0x301611385e30b85)) (q (w 0x26ca603c5fb0c2d 0x58c0e84a2b9456 0xa84045829c9813 0x3036094879a9817) (w 0x182a607c8c308f5 0x91c11a4b4b9696 0x304e2a885929823 0x2f262128bc90859))) (q (q (w 0x305618083fb08f5 0x17242e082470465 0x30662ad8618982f 0x10bc214832d0635) (w 0x30761e985c89837 0xf4c2e082470b91 0x307c11985c8983f 0x6a45854c2187a6)) (q (w 0x30564cb8c149617 0x5ca611c57b03a9 0x309627984fd030e 0x8da613c20300dd) (w 0x12bc2634c2982ee 0xdec25544c792be 0x16c2615c62b0c52 0x85c2da4c2d8996)))) (q (q (q (w 0x30c63448654985f 0x952619c6950395 0xcbc2164c35842e 0x7141464c37866e) (w 0x28662bb8a189873 0x1cba61dc5cd0bfd 0xc4460a4c3d8416 0x11f260ac42f0852)) (q (w 0x1c1638283df07ea 0xf7a61fc94d0a69 0xe344de4c4187ea 0x834159828c937b) (w 0x25b60a5896c9887 0x40a622c4cb1031 0x16ca049c0d70126 0xa5411940d78996))) (q (q (w 0x18a41b782430a9a 0x1532623c56b0c4e 0x189c314846f052a 0x1536312893888df) (w 0x24e62a7863508f9 0x14ee29d84750c6d 0x153431582971271 0x18dc235862a8a9b)) (q (w 0x14ec2a6853d052a 0x2d1436b889b08de 0x170c2e0808f188e 0x170c4ea8beb0bbe) (w 0xdc42a7446f8bbe 0x1643b543718a92 0x14ea2a6c06b0a77 0x2d3c22c493980e2))))) (q (q (q (q (w 0xc0422cc24105f6 0x2fe05f8022988f 0x1e3c05189cf0d2d 0x2fa4e7c8070fb2) (w 0x18dc004857f02ea 0x2fe047847506a6 0x1b420bac9530f61 0xe5c17b8b470926)) (q (w 0x5d43ee87e10c8e 0x1b9435386db0df6 0xc2420686ed0dd2 0x15fc4e787b90862) (w 0x115c19c80bf1652 0x1164623831d065a 0x16a4296845d07a6 0x2fac1d7820b08de))) (q (q (w 0x1f1a05fc5c30b82 0x12fc17bc7bb0912 0x1d7a22cc647072e 0x22a422c88350c7a) (w 0x10c40ba86a50cbe 0x1ba612089d688eb 0x1f860f3812f05d9 0x1c1c36086e90faa)) (q (w 0x1f243c2864708b2 0x1f843fc47c98fba 0x116438386c10dd2 0x1f3c410878f0c8e) (w 0x18dc2bf87c908ea 0x2fc36b8453082a 0x170c2e0820b08de 0x130205fcbeb0862)))) (q (q (q (w 0x18245a44459892e 0x1704509857d082a 0x62447e40bf817e 0x30140a4830108eb) (w 0x105436b8aeb1136 0x2fac05f8a0d0aee 0x2fe2e185c1011e 0xd5c00183191849)) (q (w 0x1ba632488348c13 0x2fe2e180bf13a9 0x27623e4c53b0f61 0x15d42a447cf8c8e) (w 0x253c31947e186e2 0x1a324e7c2af129f 0x27560d1868d8cb2 0x17ca4ecc635134d))) (q (q (w 0x2d26316862907fe 0x311e0b580b104bd 0x31262e18a531121 0x742625c57f03a9) (w 0x2c0418c4c4d8af6 0x1fe418487f4989f 0x314e26984f498a3 0xf7262ac2490539)) (q (w 0x25542f94c5787ea 0xdec2bd857092ab 0x316631586290366 0x62462dc18503ad) (w 0x31561208c5498bb 0x317e0c48185039d 0x1eba2f8c9550be1 0x170a4aac4890916))))))) (q (q (q (q (q (q (w 0x11243c04c61922a 0x11243c64c638f5a 0x15e447e4c659036 0x31a62b3859e98cf) (w 0x31ae32e870d099d 0x306a636c3430715 0x265c1ac4c6f87ae 0x5ac12f43598902)) (q (w 0x31ce2bf8bfe98e3 0x25543d284971039 0x31de02c877498eb 0x17342e889f7104d) (w 0x20ae2e6882a98f3 0x31ee2bb857909a9 0x15c263ec5df0c51 0x18a40d58c7f86f6))) (q (q (w 0x93462a8c818c56 0x3216168829c9907 0x524643c16103ad 0x31ce0d58c729913) (w 0x153a43bc57f10ed 0x172c5324c8b8356 0x32360d5894094cb 0x18aa647c5530f7d)) (q (w 0x93463fc62918fe 0x15ec0d589069923 0xb246414c4d989a 0x324e24b879a9907) (w 0x32562148a010175 0x2264bc16f03ad 0x32660ea81a91912 0x326e0fa8161039d)))) (q (q (q (w 0x52264ec01d03ad 0x230c2554c9f83ee 0x32861ff8aa306ea 0xeae1d582fb0759) (w 0x76c1d6c63518b5 0x5243b581e50f62 0x192c5314ca3849a 0x329e17f83a8994b)) (q (w 0x130a651cca31949 0x14042c84ca9872e 0x32b601780d09957 0x1692657c2d317cd) (w 0x2a5c49a4ae395c6 0x15e44a84a978ace 0x18a4650862c92a3 0x144c2bc859e9943))) (q (q (w 0x3c602280f09963 0x168c2d385790a51 0x17b416886288a53 0x6f41af8b849967) (w 0xba426184e30a62 0x1bec389893f05da 0x216c3b084470d82 0x4ac325899d0c66)) (q (w 0x9c413987b70f06 0x1efc11c8c0511ea 0x1ef426a860b09fe 0x12ac1f283fb144a) (w 0x2e1607d848308ba 0x15ec62a8a371221 0x2e143cd4cb58b4a 0x147c4618aa30f76))))) (q (q (q (q (w 0x2d741bd85ed196a 0x2e1665985670aa2 0x280a2ccc5991779 0x21242604a038c96) (w 0x1e0c3db864b025e 0x182c218845504e2 0x76c2cd84830bda 0x32cc1bd8599170a)) (q (w 0x169a2ccc5ed16ba 0xe3442f48498312 0x169c325812f16bb 0x9ec0c487b70f06) (w 0x14844c8861f04ee 0x1a9c5dc4b858906 0x1ef438387b902aa 0x15e42608b450f62))) (q (q (w 0x192c097856d0af6 0x1e0c3d985a70b4a 0x9ec13581890f6e 0x10c4241852104ee) (w 0x192c4314bb9907e 0x2e165dc8b84977b 0x122c2d289d90f75 0x131426083af071a)) (q (w 0x1afc37288a90d2e 0x192c09782e90d6e 0x1e0c3d9879b0f72 0xa9c1698b450f6e) (w 0x9dc13d826b0312 0x189c49a862b0ada 0x1eea4ecc4310a42 0x18d43de8b311512)))) (q (q (q (w 0x1f0c21888fd18ce 0x2a263dc83010f7e 0x2762598cb730b65 0x1ee24eccb850c0e) (w 0xc245dcc3af084a 0x55427385b10606 0x1ef4389873911ea 0x15e43b089e70f62)) (q (w 0x319e3e186350af6 0x10ec4b58ca31771 0x218c47a832b074a 0x15b41c687bd0602) (w 0x319c2cf85a509ea 0x1e0c3d9864b025e 0x6243e184d90f6e 0x61413b827b04d6))) (q (q (w 0x26442e585df0bd6 0x14844ec8bb996de 0x2ee22ccc5990292 0x17b430549d98a42) (w 0xc9421d8a9c9773 0x130410b8369012a 0x24c08281030986 0x19c4454828f178e)) (q (w 0x1ae435f86a9116a 0xab406c82e90d6e 0x230c55187bb0f36 0x192c097862b0906) (w 0x9943db87830f66 0x17b4124827104e6 0x159c31440938a3e 0x5240498bb8812b)))))) (q (q (q (q (q (w 0x24e2cc87b513b2 0x40e325812b1339 0x494082c64b14f9 0xb6c16b879b0f6e) (w 0x11543c1862b054e 0xda630286270ada 0x18a416b81030f6d 0xfec3cd83010ada)) (q (w 0x5241b484831546 0x10c4290851f0c0a 0x10c450141038126 0x1e0c13887b70906) (w 0x2e140a4436984e6 0x29f21b4c09306d2 0x9dc3db864b025e 0xa9c2b684550f06))) (q (q (w 0x2a22338c62b0c4e 0x169c2a8856d168a 0x2ab429d46b9913a 0x15ec3d886b913b3) (w 0x17ae33885df0bd6 0x6744f3871d0a65 0x1ec43db88f50c96 0x154464f82010f7a)) (q (w 0x16742d28ae309ea 0x19c42ef84d90bd6 0x17ae3da889d0f7e 0x1dac3db81311779) (w 0xe342188aad0402 0x4bc43146718bd6 0x1e0c13b87b70c96 0x19c42cf856d08aa)))) (q (q (q (w 0x19c62f5838d0862 0x1ec418083a30a75 0x19c42bd85971312 0x16640a485eb0666) (w 0x24e1b481030126 0x17b4081c2490c55 0x24e1b480930b2f 0x1f0a1b4c3430f75)) (q (w 0xd0c23345998b8e 0x17ae1d283008b8f 0xc6a338c0eb08f5 0x1ae61f08abb000a) (w 0x262631d85531375 0x1efa4ddc2db0c55 0x50c10e4a899312 0x1964343869d02ba))) (q (q (w 0xa34148800f00f6 0x1adc34886a90396 0xa420a1c19d05ce 0x50c35b86a9006a) (w 0x14ca0a1c19d05ce 0xcb4429421d833a 0x146c27a4687866e 0x1e6c153811e8d23)) (q (w 0x8cc0038a188d3b 0x145c27a816702c6 0x153c56789fd0292 0x75a571c4d30afa) (w 0x2e160b184f5031a 0x6c25dcc4b31829 0x134c2be8149170a 0x14aa5c2c229008e))))) (q (q (q (q (w 0x179c51f8bbd8322 0xbfc3a18a2d0dae 0xc5418b8a2106ae 0x134c0238b850012) (w 0x6440a447438afa 0xc041e785c10bd2 0xc545108743069a 0x15f45c28009062e)) (q (w 0x28823a1c04709a6 0xc5c18a81490322 0x15f43a182271116 0xf723a1c04709a6) (w 0x2251fc319000a 0x28fa5c2c31707ae 0x2260ac301069a 0xbec18a8a3307b2))) (q (q (w 0x17245298b85182a 0x15f42a080470e86 0xd4c004474389a6 0x2c7e58f83d9182b) (w 0x91c633c1850291 0x2c0458f85c10b92 0xdc417e8311062a 0x2c7e269857d0e86)) (q (w 0x22c0438bb90631 0x1d740044bb9800a 0x17042f485e51772 0x294c2a48353079e) (w 0x1d0c1b88b1f0602 0x1a725dcc4d30afa 0x1d3c30b8619091a 0x172c201863910b6)))) (q (q (q (w 0xf2c56a85c10f8e 0xc02080450632 0x263c5dc87bb06ae 0xdc42a88b1f0602) (w 0x134c2be87430a92 0x17a4571448d8f8a 0x294c1e58ad50b82 0x312234ec4d305fe)) (q (w 0x51c2958b410446 0x6340c9854c8e87 0x170c119816709ea 0x15ac3a185f70292) (w 0x1a74180856906ee 0x6bc01f83190f62 0x2b440018007035a 0x134c2be848d0a9e))) (q (q (w 0x1a745a88a2c8e87 0x2b442698317170a 0x15ac516469d891a 0x28fe2698301147e) (w 0x166c11381d70361 0x153c5688acf0eba 0x134c52982ff0afa 0x1d742b38bbc8ebb)) (q (w 0x288418c84ed147e 0x134c2be87430d3a 0x2772276c48d15a2 0x1b1a3a1c2ff079e) (w 0x10343698435087a 0x1cb436c86e515de 0x1ac3b5839b0b1e 0x28b4320818d075e))))))))) (q (q (q (q (q (q (q (q (w 0xddc2b587c10a56 0xc041ae8aeb06fe 0xc6427f801b0e86 0xc0c29687b91442) (w 0x123456885510f8a 0x13b422e84d30afa 0x2574021869c8737 0x12342a784ed0736)) (q (w 0x1aa1cdc4d30afa 0x10d60e5853b03b6 0x179c3e386390ec1 0x5245a082230b86) (w 0x10d4349854d0306 0x1f140d6803f0f62 0xcac246854f032a 0x2c040a58331065e))) (q (q (w 0x10d6269857d0736 0x28b4045861f08fd 0x13b61ec85c10b92 0x1b5c44885e718cd) (w 0x2c0421a800909da 0xe6c17e8311062a 0x134c2be848d15a2 0x134c2be8b6a862b)) (q (w 0x2daa1cdc3150bc6 0x88c50e44358bc6 0x1236269857d062a 0x134c246839b017d) (w 0x10d42e1439b862a 0x134c2be83150736 0x15a428a8300862b 0x14ac17d8ace8737)))) (q (q (q (w 0x294c2f185e70736 0x30940a482230b86 0xc02381ad15a2 0x134c2be84fd030e) (w 0x6c221ac31510a6 0x23c113800902de 0x10d412685c10b86 0x134c2be831509fa)) (q (w 0x1236241862c886b 0x13f40c384350291 0xc5442984d30afa 0x13b612085c2886b) (w 0x13f40c381490bce 0x15f4269831510a6 0x15f421a87e08d3b 0x47a369c69d09a6))) (q (q (w 0x5bc0048041008a 0x1eec45d879b0c12 0x17043da83cb079e 0x88c1138243048a) (w 0x263c52985e90c72 0x14541cd87c50292 0x1a743e386d30a26 0xc5442984fd030e)) (q (w 0x15442a7833d06e2 0x15f426984350a92 0x5241148a528c13 0x214c27e81870736) (w 0x134c21a8549062a 0x52234ec6090afa 0x214c27e81870452 0x1824269857d062a))))) (q (q (q (q (w 0x5242f385748c13 0xdc434e86090b86 0x13f40c384350a92 0x15f4269831510a6) (w 0xdc602280f8862b 0x20ea21ac18d0291 0x3292304c63d0c86 0x21ac3b0469d825e)) (q (w 0x10ec3cb46d38996 0x11243c547438872 0x1e2e22487828ebb 0x203a435c3af0b91) (w 0x23aa3aec7430eba 0x1cb42c748918b02 0x23ae2c086369177 0x2776212832f140d))) (q (q (w 0x1ee250ec57f0c6d 0xe8459b4a3f8872 0x4ec09b876b0f36 0x2d43dc4acf8246) (w 0x2c7e0d681d495c7 0x18b401e837f009d 0x52259bc11b0242 0xc543e14b6b8402)) (q (w 0x75a5dcc7bd170b 0x241a5dec18d030e 0xc1438b4ca38a42 0x1c5e098876a860b) (w 0x20f220bc41714bd 0x15dc575483d8966 0x235e2bf88d694bf 0x1eda521c5791485)))) (q (q (q (w 0x15e45d04aeb8e2e 0x126e2f2849a9743 0x257a5abc63f16ad 0x18e4491495f8c76) (w 0x256e31d895a9247 0x31a2604c5811811 0x2e46384c698aee 0x2aae2268aaa98e3)) (q (w 0x32a2659c63917b9 0x15fc58f4ca98c8e 0x2abe3258aae996b 0x2a424fdc63d13f5) (w 0x4ac4694a918c8e 0xc16184830491a7 0x266a437c64110dd 0x191c550499b8c72))) (q (q (w 0x2ace3208ab29543 0x2f7257dc64315f5 0x18ec2634bdd8c7e 0x31e62e78c78898f) (w 0x1d4a567c647159d 0x191442747538c72 0x26fe32289be909f 0x2aaa4e4c6471391)) (q (w 0x18f45a34aab894a 0xe4631d8390968f 0x2c2a57fc64115fd 0x192443d4b0b800e) (w 0x19609c8064996f 0x2cd2583c57d160d 0x192c4564b3585f6 0x2bee0978afa915b)))))) (q (q (q (q (q (w 0x273a54ac63f1529 0x190457949cf8c7e 0x1a8e32586a295e7 0x32e652985f70b85) (w 0x138a65dc16b046d 0x9840a44cbd8996 0x32fe1cc877e84c3 0x982660c3990ed1)) (q (w 0x15ec31b426184ce 0x33160af81489987 0x6d40ea4cc783ae 0x332e18488269993) (w 0x256a666c31b0859 0x1722667c6fd1192 0x2c042954cd1811a 0x140441d4cd389ea))) (q (q (w 0x11c0d84cd5904e 0x143a66bc5490a8e 0x140441b450f95ee 0x140441648379046) (w 0xb743154af7903e 0x313e62784fc99b3 0x204266dc34308d1 0x14da66ec80d0b9a)) (q (w 0x2140794cdf8686 0x338e04280ba99c3 0xa7a672c2c90291 0x2b8c3c14ce7810a) (w 0x33ae29f859e99d3 0x1e6a676c22d1891 0x8840a44cef8272 0x20d42e6883099e3)))) (q (q (q (w 0x1ace33d86b299e7 0x302c150804501e5 0x33de28085fe99eb 0x312a67cc8cb03a9) (w 0x5bc26b4c4b8356 0x33f61e985c099f7 0x32a267fc3d31401 0x3ac23e4ccf999e)) (q (w 0x340e01681489a03 0x193c4af4d0580de 0x15ec5f6464f92b6 0x341e116829c97db) (w 0x258a684cb8d0d95 0x258e214842f065a 0x31fc5a48bad0be5 0x245418b84fa975b))) (q (q (w 0x9345d64d0b89aa 0x343e2bf854e9a1b 0x16ca688c0b50f05 0x7a43b54d138e72) (w 0x34560af81d683d3 0x248a68bc33d0901 0x186a4f4c63913d2 0x1bd43a7846514ca)) (q (w 0x1e0a532c87d10b6 0xb2c3cd812704ea 0xf1a68cc2c90292 0x18f45ae43c78612) (w 0x1e6c16687c7092e 0x1d425aecd190596 0x2d7468dc5a30aa2 0x1f1c24b863d054e))))) (q (q (q (q (w 0x804165879b059a 0x5125aec2c90292 0x264436487c50bae 0x186c2ad85cb07de) (w 0xc941c784310c3a 0x216c42f899d0e9e 0x34645ae85770f7e 0xb240a4817b054e)) (q (w 0xb343e384970c7a 0x2cfa5aec2cb0f36 0x1f1c24b8d190c7a 0x1f04165879b059a) (w 0xc543df4b5d96ba 0x17f268ec7c31a33 0x18e45468bd9087a 0x348610b82569a3f))) (q (q (w 0x348e62a89410291 0xa7a692c26516d9 0x288c4e24d2785a2 0xc6625983189447) (w 0x319a694c635192d 0x2d02695c25f0492 0x1643b84d2d8a26 0x34c626588129a5f)) (q (w 0x2d02699c3a30601 0xb3414e4b418af2 0x24ae2bb892a9a6b 0x2d0269bc2cd0c51) (w 0x6540e84d398a26 0x4e429d41d18296 0x34f6321885e9a77 0x34fe32184491339)))) (q (q (q (w 0x34fc3ca4d418f0e 0x4a409387669a87 0x46c01e804e9a8b 0x190c4314d478242) (w 0x33260018cc89a93 0x12fa6a5c0d90f35 0x14d26a6c4490c86 0x18ca6a7c551067a)) (q (w 0x15e427a4c339866 0x265c4b1847a9aa3 0x20f24cbc4b307a6 0x20f26a9c32f066e) (w 0x1d82199c32b0666 0x60c0ec483d8c76 0x138c2e589829aab 0x197c38885ff04aa))) (q (q (w 0x89c56c4983909a 0x35660ca81ca9aaf 0x96a6adc1e705d5 0xeec6174d5d842a) (w 0x1f443b687fc985f 0x1f4631f8bce8edb 0x20ca5e7c1890411 0x8726afc6490c8a)) (q (w 0x62c1044d618aa6 0xbc20c5c06d00d2 0x8b42e2420983f2 0x359604384289ac7) (w 0x334a357c6af08cd 0x120c08e4d678296 0x35ae24786c89ad3 0x2a7252dc2bd14b5))))))) (q (q (q (q (q (q (w 0xdc0d34d6d8baa 0x176c5c687409adf 0x180c2ff8441047e 0x35bc0e54d7185d2) (w 0x35ce0fa81489adf 0x35d6249848f0d95 0x277a6bbc3530a9d 0x124c6b549df888a)) (q (w 0x17342eb8c6a9ad7 0x35ee28486ca9af3 0x5760e5800f02b9 0x21da0adc01302b5) (w 0x334a6bec2550296 0x12fa6bfc4f5177a 0xadc32e4c07980e 0x24be49785329b03))) (q (q (w 0x2a726c1c0e30011 0x1a0c0ae4d8580fa 0x554271415d8caa 0x158e1b585629b0f) (w 0x130a6c4c93f0a65 0x27fc1484d8b8912 0xabc31f8a7c9b1b 0x36461cb88629b1f)) (q (w 0x20f2348c1630d21 0x273a6c9c5531b12 0x1d042ec4d95832a 0x172452983dc9b2f) (w 0x366e1cc885e9b33 0x2f526cec16303ad 0x52c0e749ff93fe 0x367e24b885e97ab)))) (q (q (q (w 0xe8631d83a11b15 0xc026c5c32b0b49 0xe8c1d2845514ba 0x7e457249b7936e) (w 0x368628b8c6895cb 0x164c26185510919 0x1af435f88ff1152 0x2af655e85c4891b)) (q (w 0x298a6d1c39d1a11 0x2b1c4614da58c8a 0x36a61cb8d3c9b4f 0x36ae09a802f00dd) (w 0x17726d6c64b0eb1 0x15fc0e945dd87d6 0x36be2ef862a83a7 0x1f3a6d8c2171469))) (q (q (w 0x15ec62e4db38aa2 0x36de1cb87469b6b 0x217a6dcc64119ed 0x340554dbb8916) (w 0x83410a8bdf0cd2 0x36f60aa825504b2 0x138c27383230a21 0x23f41bd83008a23)) (q (w 0x53412a4dbf8b46 0x370e22284be9b83 0x16da4a7c19d129d 0x1d0426685b30bba) (w 0x177632a865d0cfa 0x51426685d10b65 0x23c1194dc58e16 0x37262f2862a9b8f))))) (q (q (q (q (w 0x372e2b385770b45 0x2f8a6dfc3fb1b7d 0xe8c2f54dcd9ad6 0x373e0ce828c8bd7) (w 0x18a26c9c4cb1b25 0x16da6e8c24d0492 0x2b1c6504dd38996 0x35c41764dd58b46)) (q (w 0x375e3ae8d909ae3 0x31fa6ecc0ad0011 0x286a2f6c5ed0486 0x293443d4a1b8322) (w 0x88e1118ad8949b 0x176a4a8c3a512a1 0x2b662ff860307de 0x1692394c7290ac9))) (q (q (w 0x36b26edc515074a 0x140443a4ddd83ce 0x25464a88aa49bbf 0x2a964f3871d0a6d) (w 0x76c4ff4de18996 0xd0c4a349ff85d6 0x216c35b89fe928f 0x378e04d82de93ff)) (q (w 0x206a6f2ca4f043d 0x13126f3c83b0912 0x1c243dd4de98732 0x2c560d48b149bd7) (w 0x522695cd2b053d 0x37be1318ded84d2 0x226f8c2630291 0x75c3d84df38352)))) (q (q (q (w 0x76c0a581c91beb 0x37e61398b4e9bef 0x412163c6b3058d 0xc2449246b38586) (w 0x37f60fa8c869bf7 0x324c3b5863d1b35 0x13446c34c938f8e 0x1ac635889b09b0f)) (q (w 0xa7a4d8c51b09f5 0xa0a6ffc1110212 0x27f2700c85b0d6e 0x122453c4e038046) (w 0x1ae1d3806a94f3 0x16d21d3c0a30f05 0x1643b945b596e6 0x38162ef86d696e7))) (q (q (w 0x27e2703c40908c9 0x15b43164e098bbe 0x383655183011c17 0x22a4300893d0981) (w 0x383e35d86bf109a 0x3846168824d0c51 0x384e0aa83090da5 0xbac35e88ff1415)) (q (w 0x80c2cf46bd83ce 0x6ca70ac6350a42 0x1ad423f80470a82 0x3ac315829f0c5a) (w 0x385e65784a305a6 0x267270cc2a714f9 0x169249ec85d127a 0x15045704e1b8a46)))))) (q (q (q (q (q (w 0x79c5054541808e 0x2b8670a81489417 0x1c1c36082eb16e5 0x282c2578ca885d7) (w 0xe5c5d88ca8895f 0x1dfc244877496e7 0x32a4455887a9763 0x125424886ca90f7)) (q (w 0x1b2c15d865c8923 0x1104222838f05d2 0x34f40ee81e10d82 0x122c5318633127a) (w 0x12cc3e287bb0f36 0x22ae47487b70f62 0x22ac1538a7d0f6d 0x24c3e048ab91d2))) (q (q (w 0x1d6470ec1e71c2b 0x38861058a349c3f 0x2b7a711c18d040d 0x6746c64e25863e) (w 0x186c1b381c09c4f 0x89c5344e298c2e 0x38b602680689c57 0x217c378835f08cd)) (q (w 0xb1a717c48713ce 0x140794baf975e 0x33c46934e318006 0x296c6ba4e338292) (w 0x38de16881489c6b 0x46271cc02f00d1 0x2041b84e3b809a 0x388c2ce43718702)))) (q (q (q (w 0x462711c6350b46 0x46a24ec49d013a 0xbb271ec09b05b6 0x20b2707c64b1c1e) (w 0x18d447347d38fa6 0x38fe0ed806691cf 0x2852720c04b00d1 0x47250ac6350322)) (q (w 0x4ac422437186e2 0x2944d682e6908b 0x21744e686c10bae 0x89c0a4817b0c66) (w 0x1e6c075829f0416 0x10e44cd88d30f86 0x1ed43d987c70f8a 0x1746fc84b50f72))) (q (q (w 0x234e3d8864b00b6 0x37e329866d01bd 0x1bd44e1865380fa 0x192c43e884512ea) (w 0x1ea2422c3430912 0x67c42249ad8686 0x1e6c0958e0e9c87 0x37e43e28e170872)) (q (w 0x165270bc7b90f76 0x18d45ff4e45872e 0x278e4f18e1697ff 0x115470bc27313f1) (w 0x391e2ef8c7d0ad6 0x234e46989e30f69 0x37624f1c22d14d1 0x17472140b18162))))) (q (q (q (q (w 0x234a6ecc64b1866 0xd44e148d39bde 0x21f40a986f5108a 0x1f1c1a1864b1bb2) (w 0x21163d984b30f76 0x12e4599cb330c55 0x17406f4dd98906 0x25d4233807d00b6)) (q (w 0x1f14531812b1bb2 0x192c43e86f51bf2 0x12cc3dd87bf0686 0x30ca422c7bf108a) (w 0x18cc3538255121a 0x12f41db830e921b 0x17344cd85b1088a 0x1c3436787c3099a))) (q (q (w 0x5343de8a5b062a 0xb9c486815302aa 0x1cec6fc87c514c6 0x18cc3af86dd0d82) (w 0x1ecc203864b10fa 0x12cc3dd87c70a5a 0x370e1c98dc28d9f 0xede23383b708c9)) (q (w 0x16c4e6807501bd 0xedc069829f0416 0x1ef418a87c31b86 0x4ac6ec815302aa) (w 0x298c48686f51152 0x1f143da864b10fa 0x1ecc42286cf1bf2 0x37bc25987bb0f6a)))) (q (q (q (w 0x5221dbc7b111a6 0x1b3e4db84d5180a 0x13647098d2d0f79 0x18d465186cf0f86) (w 0x1dac0f387c103b6 0x1ecc32587bf03ca 0x211627f89068d9f 0x1b3c3e284390c06)) (q (w 0x192c31a885b0e8a 0x1ee40f387c103b6 0x180c4de84be8d9f 0x24f445487451bb2) (w 0x234e31a887d10b6 0x38743e2890d8872 0x1f040ed864b0d9e 0x2e524dbc7b903ce))) (q (q (w 0x13fc28285a51aea 0xc54301865d0f7a 0x1f0c45487450bae 0x266c43e885b10ba) (w 0x7740ed864b0c6a 0x1f1c0f387c103c2 0x37e45cac7c50872 0x34b63d889b70f72)) (q (w 0x372c2b383a51941 0x1f043b589b71a5a 0x7940f381db0f6a 0x217a4dbc7b1076e) (w 0x167c1c68551138e 0x1d3c0ed86350b4a 0x180a4e3c64b10b6 0x2432696c64b0872)))))))) (q (q (q (q (q (q (q (w 0x89c14f490d8c96 0x271e24489c69bb3 0x372c2b383351941 0x37bc4db433598d2) (w 0x82c6fb8254936f 0x1a9c4e180d3053e 0x18d443e86330dea 0x1eec3df83430c96)) (q (w 0x270e25987c70f66 0x1ef2721c521143d 0x2f7c18a867d1b0e 0x17fc48e85d70f86) (w 0x1d143898e430f8a 0x271c42d876109fe 0x192c3e389c30a5a 0x12cc3dd81e70f82))) (q (q (w 0x72412a49c38f66 0x29a410586330d4e 0x192c3d989c3066a 0x37bc0f387c103b6) (w 0x1ec41db89b70f6a 0x18cc36082e6876f 0x270e15389b78c96 0x1e6c6c3c12b0209)) (q (w 0x392e16781489c93 0x2e54153827b1c92 0x1ee43da89c30d9e 0x3922367c3b70f62) (w 0xedc3da82a705a6 0x264472546cf8d9e 0x29e42e584531c92 0xa9c25987bb0f8e)))) (q (q (q (w 0x6442cf4e498c96 0x76c3e08e4b1c9b 0x4ac1738b270f36 0x39243e28a7d1b86) (w 0x1b043a7861d0aa2 0x21f4319885b1152 0x192c31a87c705ee 0x387a724c4b3054e)) (q (w 0x22ac3cd812b0c96 0x3924169879b0256 0x1b3c3da87b1054e 0x1f021dbcdef076e) (w 0x79c5ca8d2d108a 0x216c3e8874503b6 0x192c31a8df90f8a 0x247a367c7c70f72))) (q (q (w 0x214450548458256 0x18b42e585510c02 0x192c25a84a30c56 0x2d043de48518872) (w 0x87461984c909be 0x15442b387bf033a 0x80c696862909fe 0x234c3a2893f0b96)) (q (w 0x192c42d876110ba 0x1c5c42887c10872 0x1f02428c4391c1e 0x21440ed81e7121a) (w 0x18aa428c7c50f72 0x1afc2e588a917f2 0x4ac15682e90d42 0x1f1421c88510f36))))) (q (q (q (q (w 0x1ec432586cf1bf2 0x218a156c3b70f72 0x16da350c4370726 0x2112428c2170776) (w 0x9b415648458c96 0x24363e887c69157 0x6744a78bdb1b19 0x21744cd87bf0bae)) (q (w 0x24340ee81e1172a 0x1f1c3e282af0872 0x1ec445582510c96 0x22ae15683b70f72) (w 0x10e425a84a31665 0x1e6c325826d0f8a 0x234c3e0490d908a 0x192c48681db03ce))) (q (q (w 0x1ec413687c50872 0x22ac15683b70f72 0xedc36787b0855b 0x20bc24488148d9f) (w 0xab470e89c29157 0x1f0a469c7b10d9e 0x82c10b890d94a6 0x8744a783010992)) (q (w 0x16942a887bf074a 0x1f042cf88e718d2 0x34b40ed81e709fe 0x1d1449f871705ce) (w 0x216c3b08a7d0d82 0x1ecc32586350c66 0x12c004491f8f8a 0x37b2599c0671387)))) (q (q (q (w 0x361c3cd8b4185b6 0x1ec446982a7123e 0x1b3c15683b70f72 0x85c61c8c34855b) (w 0x170c047889a8d9f 0x371c2e148d38b82 0x85c3e1491f8b82 0x2d0418087b31556)) (q (w 0x36342a88d4b158e 0x24fc0ce894f128e 0xa9c25987bb0ec2 0x2ee2555c8e70c6a) (w 0x26a2367cdbd0d9e 0x1efc36787b304d2 0x7943e0876b1556 0x101c06181db03ce))) (q (q (w 0xa9c31986650d4e 0x18cc36082a705ce 0x2a8c2554aab8c96 0x18a43168ac707fe) (w 0x251c3df4b418c6a 0x2d042a88567172b 0x7943e0876b11ce 0x7963dd81db03ce)) (q (w 0xf143e284410bf9 0x132c26f86e318fa 0x1f43de865b11ea 0x2a8c4ba84671602) (w 0x18b426485cb0906 0x154429b814b0c52 0xd0c619805b00ba 0x18d43df819d128e)))))) (q (q (q (q (q (w 0x216c3a2887d0dea 0x28ca1e2c761127e 0x172c25385b30992 0x282c2a886290c5a) (w 0x1f0c10b80930f82 0x18d413687b31c8e 0x2cd2371c4b30c96 0x2b1c1d28aad0bce)) (q (w 0x18a431687c91546 0x17c2473c6350ace 0x18a43de8315049a 0x282c2ca85510a02) (w 0x1f1447387c1072e 0x21143cd83c50dc6 0x1cb42038aab03ca 0x1cec3b0893f10b6))) (q (q (w 0x192c25987bb0ebe 0x82c264859883cb 0x253c29b83af0b56 0x24fc0ce834312ea) (w 0x23e21e2c5cb0ec2 0x1f0c3d9831504d2 0x271c721891d0d9e 0x18d40ed81e70f82)) (q (w 0x199435384070186 0x1d3c30e85510c66 0x29e41e287bf10b6 0x1eec17b87c7055e) (w 0x1f1c3e8864b0966 0xedc3d882ad03ca 0x36c06e865883cb 0x7960f287b6855b)))) (q (q (q (w 0x1e821dbc3b30d89 0xd2423443c58916 0x16660ff853a8693 0x207a2d5c1551979) (w 0x30d43da45f196e2 0x10e442e465982aa 0x20a467b882c8d9f 0xb5c63f46e3903e)) (q (w 0x7a60f487c091cf 0x170a4e3c2050f91 0x2cd61218aab849e 0x2d06323863d1069) (w 0x1daa2ccc5990291 0xe5c3e04bb9981a 0x79645181e497b7 0x3ca5fcc5e718fd))) (q (q (w 0x1ff2606c29f11a2 0x1e0a61cc793025e 0x18d450b4d87825e 0x1e0c093879a9b7b) (w 0x383e1848820824f 0x1d9a70ec4490fe1 0x130c1cc877d0892 0x9843db47678982)) (q (w 0x1e0409687689c3f 0x112441d47699a8a 0x31d44ce47818f32 0x387670e87869a8b) (w 0x390e3ae84b318c9 0x32fa723c4970f59 0x392626284c10912 0x393e41a84970f55))))) (q (q (q (q (w 0x39463b384890f01 0x3922723ce471075 0x2f343e24e499ca2 0x130c1cb88469ca3) (w 0x39564308e538982 0x1dac72bc12d0f05 0x203c66e861a9cb3 0x100404f4e5b9022)) (q (w 0x1f02200c117023a 0x4e455f4e5d9542 0x26642a28a729cbf 0x1c51d80851746) (w 0x21343014a73817a 0x335a5d1c75f0a02 0x28b266bc5770ace 0x12244ba4e6197d6))) (q (q (w 0x2ec46328de89cc7 0x1b26f4c7671c92 0xdd42544e498272 0x399e17f845a9ccb) (w 0x20c2727c3971c9d 0x1312734c8351336 0x6744174e6b872e 0x846144e6d8fe6)) (q (w 0x20ca737ca3b046e 0x88c0a44e699cd2 0x34d2738c63718f6 0x116a592c2cd164a) (w 0x10bc19684ef15aa 0xcb422d4e738852 0xb52196c429085e 0x22ea73acabf04ce)))) (q (q (q (w 0x21bc550885b0c1e 0x1f02307c3970a02 0x145c48348bb967e 0xa3a73cc2011cef) (w 0x154c6554e7b9a96 0x39f63bf87790ef6 0x20c44148cf301ad 0x20ae2a9882a81af)) (q (w 0x389a73fc9e90f89 0x132c49642b98572 0x3a062a989f4925b 0x257a741c49715fd) (w 0x21843b3486590ca 0x32fc24b8cc08ecf 0x21ba742c99d10c6 0x35043f8486f8b9a))) (q (q (w 0x33fe2598cfe9a83 0x376a3b6c1c30ed9 0x21c6734ddb8af2 0x288e1108a2299cf) (w 0x249a691c9151a45 0x160446e49278c7a 0x32ae3208caa91bb 0x370a743c63503ad)) (q (w 0x190c42b4dc38c86 0x29e631e8a7890af 0x301a43dc64b10f5 0x191c2464c078c86) (w 0x2c9e3248b26891b 0x2dca4efc64313bd 0x19245054b738c8e 0xa0e32282829417))))))) (q (q (q (q (q (q (w 0x12ba399c63b0e65 0x15e435144af8c92 0x329e17e8ca68d47 0x35e41980d71041) (w 0xf7c1fa82ff165d 0x173c4344b2f86b2 0x3a2629c84d48b9f 0x29fe378873914fd)) (q (w 0x3c2745c3090f79 0x172423d8479045e 0x21b44cd8cd49d1b 0x3a461d786709d1f) (w 0x31aa5f3c2cb17cd 0x154c6b088951126 0x31ae0e18582912b 0x3a4e31b85810f61))) (q (q (w 0x3a560b6858119a5 0x20da3f2c4390fc9 0x1ec2747c86d1d1e 0x6ac3f04e97943a) (w 0x391c6544e998afe 0x3a3c7344e479066 0x1fcc4f8879e9d1f 0x3a7621c88109d37)) (q (w 0xc0274fc3d308f1 0x2bf47464af995f2 0x10e44054e8d87a6 0x1f943f8480b9066) (w 0xc0c0a588f08fcb 0x16dc4b684e69d43 0x10a421683af0606 0x32a445b85c689cf)))) (q (q (q (w 0x39f245bc0d90916 0x207a499c5011266 0x2196499882710ca 0x30ea499c4cb09cd) (w 0x1d143ca896d8a02 0x11244208781108e 0xcb261dce8f10b6 0x8bc05b85c507fa)) (q (w 0x23521fec3d71732 0x361c3db48d5816e 0x3a3e3ae8e8e9cfb 0x3a8e3f1812f0f0d) (w 0x32e2752c91519d9 0x8b44ed84d51446 0x3a9e0bb89849447 0x3a3c31b8ea514e6))) (q (q (w 0x1e4c1578aae94e7 0x3a3e3fe88350fda 0x29cc42d86b71bae 0x29ce1308e7d04c2) (w 0x375e11580b712f1 0x288c0778deb0f8d 0x39f41fe878b0012 0x29ce53982611876)) (q (w 0x3a3a61dc3ff0b89 0x39f442d86b71b22 0x2e326f5ca7304c2 0x1b2c25c8a951966) (w 0x1adc3a78391164e 0x20f4157885b11fe 0x1e0442388430f12 0x112422084451c3a))))) (q (q (q (q (w 0x210e1308a731bd6 0x5de056817716c9 0x1ef43e1886f0f8d 0x2f8c3ac486f8f82) (w 0x26746ba8d6b14b6 0x10a4596897894e7 0x1fd42e68b2d816a 0x22225b2c8030ffe)) (q (w 0x10e42188b6503ce 0x279c39c885b0f62 0x27a452d86ca9113 0x20dc66a850b0aba) (w 0x33560f385950b26 0x2d9621c843116c9 0x222425c84bd19a9 0x1cb43d884450882))) (q (q (w 0x279c39c8b6510b6 0x2cb4405488984c2 0x1ce44448cf31062 0x21bc218884313ce) (w 0x200c4b687fe9113 0x3424655496d8ff2 0x173441583911046 0x20ae22284410bf6)) (q (w 0x2bfa3a9c8370ea5 0xbb43718b8d1aea 0x1114659882b0ea6 0x1d3c3a2872d0d6e) (w 0x2d4499475390b6 0x20e474e882f106f 0x28744b68753104e 0x216c3a2843104c2)))) (q (q (q (w 0x1d7c38889e70e72 0x20ae2eb882a8ea7 0x1cb44158e810dc5 0x25b43e3885b0e8a) (w 0x287442d87450972 0x2d82371c2610ea6 0x2d42148829075e 0x33cc418880b143a)) (q (w 0x10c444486e31042 0x288a371c84310de 0x4ac004879b01ce 0x3bc6a247538f6e) (w 0x10e40048a2301ce 0x3a9c0bb875315c6 0x98437186371d4a 0xabc3f741779086))) (q (q (w 0x8da3a9c5cd05d2 0x1ef212fc25f011e 0x20ae3e0880b9746 0x1a6c0ab80db0c99) (w 0x1bd41c888f108ca 0x122443e88ff0e26 0x1fdc280883d0066 0x1fe440187e30012)) (q (w 0x20c66ef87bc82af 0x55c52681e7097a 0x2e6422284410f62 0xf4c2168303075e) (w 0x10e43dc80b50852 0x5dc371882b0862 0x1fea0abc2611086 0x21be40187f71cc6)))))) (q (q (q (q (q (w 0xe443658b8d05d9 0x256a444ccb30a02 0x204c40f82af0912 0x12f454449338fd2) (w 0x1d3c49985011112 0x110442d86b70e5a 0xe5c6364889888a 0x20bc40e887d0dba)) (q (w 0x55c50e886f1112 0xf4c2168303075e 0x10e43dc80b50852 0x5dc371882b0862) (w 0x21a20abc2611086 0x1be40df8363029e 0x17ec2eb861d09ca 0x29e435b874f0e22))) (q (q (w 0x1ec44d1885b0ebe 0xabc41084450882 0x13820a7c4890fda 0x1c442fd861d0a5e) (w 0x216c3af8a790e9e 0x53c50e88291346 0x1fb440b82af0912 0x55c3fe88351042)) (q (w 0x10b41d783d30606 0x10e43dc80b50852 0x5dc371882b0862 0x11f20a7c2611086) (w 0x11c4e28d990c46 0x276c14f82a509aa 0x5de693814882af 0xb44371cc5f0291)))) (q (q (q (w 0x55a415c1a91a0e 0x220abc007045a 0x38ca421c29f0456 0xe5c418486f84d2) (w 0x9843d887b703ce 0x2a8c574811a9063 0x222604b802d005e 0x12dc2c7852f15e5)) (q (w 0x1104280846908ca 0x10a43dc452f888a 0x25b621884391267 0x24042808d1b22) (w 0x20c641887c093b7 0x1ce43fb8a710b6d 0x34f44f384830916 0x21dc3fd83970996))) (q (q (w 0x1e840a487ff02be 0xa94116820b0ff2 0x122c6544a898352 0x2a223d1c8050f46) (w 0xa9c16982d114fa 0x2a2613081a90542 0x52c11b85a91ae1 0x1ef411bc50111e2)) (q (w 0x1ee4688842d0606 0x364421884390892 0x216c3a286b7000e 0x1edc306875f0e22) (w 0x35da544ca8904c2 0x53a571c57f035a 0x8da544c8311512 0x1d7c35b87450e22))))) (q (q (q (q (w 0x122c6d4423790b6 0x26146228814965b 0x283c0a5852f10ee 0x10b41d7830311e2) (w 0x112467487a30852 0x1c445d184310872 0x1d7c37d872d0dea 0x204a297c85b10fa)) (q (w 0x3bc29787a7165a 0x14be069860d01ce 0x33a42168303046d 0x10c421c84490f72) (w 0x1c3db87bd1746 0x53c306852f04c2 0x171211bca891062 0x2d9c3fa452f8796))) (q (q (w 0x5dc0af8d910872 0xba20bbc0090456 0x5dc42187a3854e 0x5de130885b0d6e) (w 0x25b42168ea104bd 0x10e43dc80b71732 0x1c440048d910862 0x57c6f84a898ebe)) (q (w 0x2d45cc896d04be 0x10c421c88410f72 0x5dc54480091b22 0x57e11b8831029e) (w 0x5de0d5822b0549 0x26741e2c3c50fed 0x8dc4ed815e9513 0x8de095879a82bf)))) (q (q (q (w 0x128c23d49db8f6e 0x1ee421c8ba2965b 0x1b444b831a96cf 0x12f4216859503b6) (w 0x2d9c05a8ba30862 0x39f4280885b0e5a 0x48c57589db0096 0x210a622c0090f7a)) (q (w 0x2e6412f4c5f85a6 0x2e8c662843112da 0x39f40568b6704c6 0x276c62f87bd04c2) (w 0x53c1308c45000e 0x13920a7c15f1062 0x165418181db17aa 0x2e8c21884bd085a))) (q (q (w 0x1cb43888b67016a 0x39f4280885b0ebe 0x276a12fc0430f7a 0x25b44054b679b06) (w 0x97c0048085011a 0x57c4188261029e 0x21b415589f6829f 0x216c35b8aaf17c2)) (q (w 0x1adc03182ec82bf 0x4d471c406390b6 0x1f140a787c084bf 0x202e2448ca8829f) (w 0x47a0abc1571445 0x17ce2f9803f0806 0x1ee43e184390ec5 0x55e0ab87bd0f76)))))))))) (q (q (q (q (q (w 0xf8417e83f31999 0x139c50688f487e7 0x10c42248783016a 0x1d7c4ce87110e76) (w 0x20c63e187bd029e 0xa8431581470be5 0xbdc3cd82d31c66 0x1eec41884830916)) (q (w 0x2abc3c145f382ae 0x216c75386b7016a 0xa9414f81a9054e 0x55c3db85f3045a) (w 0xd9c34f415784c2 0x29fc4fa85b30782 0x396c74e8cdd057a 0x1d3c3af873b13ce))) (q (q (w 0x7522f9c80d10b6 0x20dc3c4469f83ee 0x20de3fc87ff0ff6 0x29fe2248b650f11) (w 0x201c40484cb0be5 0x217c21c8441088a 0x29222f9cc75133a 0x22115c0090456)) (q (w 0xeec6e94b659bae 0x28340ab822a9733 0x55e0a78cc3029e 0x200a0bbc1770011) (w 0xba2115c7ff1336 0x20e463c82ed037a 0x21b442e86b7090e 0x8ac42d899d0e12)))) (q (q (q (w 0x311617e89688457 0x1bac3e18b710f79 0x31e63dc843910fa 0x1edc3c1815f0f69) (w 0x121c24280b51957 0x34446144cc5933a 0xfce1f98c1a999b 0x1f0a66aca0d029d)) (q (w 0x32ac3de4b7196e2 0x26742438485016a 0x31e40038cab87e6 0x112468883f29a13) (w 0x55c63c80071a12 0x18c3bf4c7984c2 0x18e3848d491006 0xaac15489f70c05))) (q (q (w 0x12143af884d129e 0x1efc21c899d090e 0x366410587b50f6e 0x1ec43dc84d5000e) (w 0xc2c06d86c48c07 0x366410582930d42 0x180c3f4881f033a 0x1bac26a8033000e)) (q (w 0x2674243848510fa 0x180e3d887b90872 0xa4c1538461187d 0x1186241819d129e) (w 0x18aa301c2610c05 0x25e460d86b51c32 0x1c243f187f3198a 0x1a86130899d0906))))) (q (q (q (q (w 0x82c230c4610f7d 0x1a843e38cc512f2 0x279c38e8709133a 0x1a8613081570f62) (w 0x30fe4ba84b718d9 0x331643e86dd0fd6 0x6743db89cf0f8d 0x1efa684c7bf04c2)) (q (w 0x34242308d7192ea 0xebc1058303198a 0x34444b68979085a 0x31e430184310892) (w 0x55c3d889e70e3a 0x118435087bc88c3 0x11860ab8c790c06 0x30fa301ca510601))) (q (q (w 0x10b4181887d0dba 0x330c23046a18862 0x1bbc44e4461829e 0x2134241838d126a) (w 0x1bbe3af899d1a92 0x3452230ccd508c1 0xc7c5dd4a5183ee 0xeec5da85b712d6)) (q (w 0x1d7c39d887d0dd6 0x2dc51d8c1a9777 0x121c5dd87b9187f 0x94426084c5090a) (w 0x132c039885b0df6 0x139a5ddc7e90fd6 0x10c422487e51a22 0x1d7c39d87111776)))) (q (q (q (w 0x1fa43f584cb0012 0x2dc43dc47e58fde 0xd225b8c87d0dd6 0xc7c34d864d01ba) (w 0x1cc5d98bb5002a 0x2441188ed103e 0x1bd437587b916e2 0x131423087e510fa)) (q (w 0x1bec2608487090a 0x2200ac15710b6 0x562308015187e 0x34442168e6f12d9) (w 0x10c421c84490f72 0x172200ac157002a 0x55e004822f1476 0x3354230801509aa))) (q (w 0x54661814e802b 0x154470c862c802b 0x120c0ce84cb0a66 0x279c4ce88150e3a) (w 0x204c4cd881d0dde 0xd2621c88190fce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,337598327793684501268851303038157146775584),(24,954875282531164297),(40,606656211150314794087949148298),(49,623979813552411981256759902240),(50,66498631687124958158471313),(53,72543076349276516208705672),(64,8117414157133615882380),(73,16980582641),(74,1139544862318485692),(76,64383048328715367900954771),(88,100615582834826),(95,9187577560622870315190),(107,7505115550093248009750285254524978),(111,2139948428184489377798),(120,914332989407846546),(122,119859250954395),(123,3383607),(129,139104597278901),(130,4362567712),(147,10470228001),(161,21269960392203468670707772822600941615),(162,222104838832168),(167,74962256289212361784475776),(168,13208413748962376736809),(171,73450730061776761534890118),(173,10847144907794660253719),(174,6125540256393235927987932551790632),(175,21270102359162943378797382745926664217),(186,1396211548909133874),(187,71031291808897980798419078),(197,72543223887199210361200780),(208,13355924648406880313355),(210,32038452888361113923944458),(224,33853944816845430664527933),(232,1071953480081825831),(233,1058442681200754854),(242,14966702233),(244,131951059410991),(248,33851841631294956146851856),(260,869298093920878737),(270,13355929156955920621615),(273,1139544311555612853),(277,5111766452619553824980519378157600),(283,10469515297),(302,102266595106962),(303,7674750844510206566540),(304,1581239),(319,136352328237208),(320,74960522106096258303393944),(321,11806461178466307145745),(329,576493191252230170),(342,1824007880823758854),(348,38690238395604159854518298),(355,37478951172067865624117276),(362,106115557032093),(373,874043701488058763248392331296),(379,16913219677),(380,6936866361981906311838118422577222),(386,36271648796553706417479720),(389,188022394642439),(391,100957333674372041076719688),(394,16309379303),(396,1004423126850265222),(406,74961592138866218084008086),(409,1094495120404390089),(410,1139543212648005808),(415,3357685765020355543046),(420,2698718239443644089466912719155457483977646112),(421,626472924476854018960980017339),(428,8634076146023963771018),(432,6774587279018832520536410773061702),(436,14630608971),(440,39216688545572550453213186462837874828),(456,1657393389933232205),(461,8892398125847945208020),(464,12987070839973459787793),(467,83568722632727),(469,16107839632),(470,122607359090857),(474,76473745663681218024734920),(475,284752506234715910802440798214),(482,981890282352779328),(483,6937411062853300212682059015684176),(505,599232500440088165882096926854),(510,74962366933644158732271763),(512,465519862336850895076083253388),(514,73752592536779443454320793),(523,119861331779735),(538,15637840049),(554,136903761952921),(556,12987084357369210339357),(567,9335174031210683580598),(570,1085498366644265129),(582,97025631923314146025013280),(584,224306613780509),(588,37480131907821365445066780),(589,1139544312226996437),(590,66196547657538609962229900),(598,138553297944732),(599,4169450600000012017696),(611,309519165923766793322409361440),(627,61484056457401133789705074582578061410),(630,134156727894197),(643,11437508310083813433366),(647,36271648864101102147436584),(648,891425031574052344718489354278),(658,1121530462063894697),(659,9187577558973267247304),(660,74962293209714411527602344),(663,1099011914171326642),(669,1179695),(672,15906463915),(678,936845488912662575),(688,33853944816845430664527916),(689,37480722275694266527842348),(710,4722911480552870125600),(715,139104932823221),(716,106114953125935),(725,108203104088588605979025455),(730,576524531696025650),(739,1558304301117038618),(743,299616854830379204539733868584),(750,61479310120983581885907971940762877992),(757,132505379938449),(758,9335174029561348661427),(760,846821717517667809981486530647),(761,12656157515223363279817062204715662715770536308769706316578848),(762,9298280542513911234761),(769,626472622171621152805172674760),(772,16913465473),(775,4722929499351104151640),(793,3539072),(806,213856219643910),(807,37783101309053563100954672),(808,216055242899462),(809,3062420740409147867142),(810,213308745809960),(811,34456525915544702910005266),(812,11437819058459444174895),(813,224851335921670),(814,224853617901608),(815,3449143),(816,38689795660247138023374880),(817,2810167),(818,3547451),(819,316950433158366403938015133756),(820,3186967),(824,8191345281055680061597),(826,3318049),(827,216057524879400),(828,218256548134952),(829,220455571390504),(830,3187043),(831,3187015),(832,1004405532986228875),(833,3186983),(835,1094503917571219657),(836,3186987),(838,164378196393990),(839,3350827),(840,9187550532427431927977),(841,3481903),(842,3547439),(843,1540278906819895321),(844,3186995),(845,213310893555784),(846,4362469401),(847,1085498363825438889),(848,549710362740112870068500242514),(849,616566985867709920896671506464),(851,3547447),(852,3383611),(853,3416379),(854,32644945066126123295170586),(855,27808651491857247890653210),(856,63143218449827567534086057161038463036),(857,68723839074333),(858,136355885244595),(860,4908912643605202259445476209877192),(862,38689795678253289860096032),(864,3547457),(865,576508584750628889),(866,3099395317538511470598),(867,218258695880776),(868,222656742391880),(869,224306009833544),(870,3318091),(871,70376865300567),(872,826975986097646090927729082438),(873,4722884455657577693222),(874,3318099),(875,9003105606939157643476),(876,3383631),(877,3481935),(878,3514703),(879,3187027),(880,129204361674891),(881,12081029290),(882,3383639),(883,3449175),(884,1135039056150757441),(885,3514711),(887,76473450479685112601182240),(888,3416411),(890,3514715),(891,916177787583101432530488442964),(892,1441220604597854256),(897,111225898316026438285271081),(898,4908892835657731691631724427624587),(900,68725584363552),(903,3383655),(904,3449191),(905,3481959),(907,9664208929),(909,3383659),(910,3416427),(911,3948044635120968810538),(915,33853797224871843798024232),(916,37480832969660159670714408),(917,68725584298016),(919,13651153631026661179442),(921,563012083009585200),(922,134702725243050),(923,8966117539351138853014),(924,3416435),(925,3449203),(929,136349643120727),(931,4464621029225822158873),(932,7084252354570109820987),(933,12322906983029065572432),(934,5111781311226268831380321414512840),(936,576529479028670524),(937,6490970292367322201295779583762464),(940,576496490458251296),(941,130853629116465),(942,136353804386393),(943,3440768),(944,3473536),(945,4722884453457749278807),(946,11806492703664504045597),(947,9150269686876725805088),(948,85772108693537),(950,1080969473349263407),(960,1135043455740772441),(965,10201538649),(977,1441255793197850656),(996,1425552),(997,183626025746502),(999,202317723697256),(1000,68723839295536),(1001,9150639005139001606187),(1008,9298240007917839073450),(1029,1585335795895197728),(1045,9335146978823103701131),(1048,337600321797947368664664773255833322225696),(1051,4126125186291489590924268503322514101568536600),(1054,28455182449),(1055,14832836817),(1056,1117019161626460249),(1057,6936818045460759527558),(1058,35738087718941),(1059,1117024659184681049),(1060,1085497268139327657),(1061,463043376614634570411462582354),(1062,3449209),(1063,596759038729620380977033912352),(1064,111829881506892948957519927),(1065,1094503917638443206),(1066,119311441690777),(1067,544999332492476448),(1068,13872496542763753201752),(1069,3383424),(1070,70376865300568),(1071,70374918848544),(1072,2891904),(1073,70374650413088),(1074,61149599567608199878102809868120236080),(1075,16107307089),(1076,3099395317540793450536),(1077,133605830836307),(1078,70376865202264),(1079,1139513522344116377),(1080,5030631864864080928439485368787144),(1081,119311240405195),(1082,576522881690370096),(1083,129205167055014),(1084,11142297321521979711530),(1085,508957339790204960),(1086,3506304),(1087,2547840),(1088,8855139778499468304443),(1089,129204092354606),(1090,8523395679932774555783),(1091,576527278596030496),(1092,626446022704158281875865084041),(1093,1094477525801844870),(1094,34456378341592113233592338),(1095,2842752),(1096,127005875364010),(1097,14020088512500382261301),(1098,4237642543515028428393852329292736487647207468),(1099,999917328803635350),(1100,72846562326922064265871494),(1101,102266796662930),(1102,1139543212648366288),(1103,1139547611231568050),(1104,9335137999664885547210),(1105,1581209),(1106,38690238436154701194428448),(1107,103914385932352),(1108,3514721),(1109,1135035763588415581),(1110,37782289530702285125320736),(1111,1572993),(1112,8117553798961654112390),(1113,120407060603014),(1114,3383643),(1115,4169446095850226057245),(1116,102814874558598),(1117,131949986021408),(1118,76473561164688343220781212),(1119,6369280803736230665563365718851643),(1120,1040432131183337622),(1121,139103053766856),(1122,16643727447),(1123,819738705199775883),(1124,3416445),(1125,106114953126063),(1126,12953485465),(1127,1139516821147631770),(1128,103366643826827),(1129,1099011914909302966),(1130,8191340775807120760979),(1131,1062978718233223343),(1132,1139547611231699122),(1133,1094504467595583658),(1134,127005875372207),(1135,136352327803005),(1136,1139547611231748312),(1137,136352327802993),(1138,2031745),(1139,9335151511563211907253),(1140,16644571265),(1141,15503966383),(1143,1134992872366907451),(1144,13208413754460270542886),(1145,128650578813027),(1146,133056611278947),(1147,999917329071677587),(1148,74962293218737005958398120),(1149,16644964481),(1150,1085498366644265136),(1151,3481969),(1152,138554573168849),(1153,6494024117452704669832),(1154,138554371817681),(1155,9298244511517399384240),(1156,9298244511517398925481),(1157,105564995960976),(1158,124259109585010),(1159,7969930299079226892424),(1160,12550840474),(1161,1474737),(1162,16040878255),(1163,1918659564040838266886),(1164,32340684347767820887670790),(1165,206716307144729),(1166,138555109056627),(1167,9003105606937009897652),(1168,1396172513025056790),(1169,14020088512500852293692),(1170,13208332681418425950255),(1171,1711436585663037469),(1172,1071985919098314891),(1173,1139543212648317098),(1174,61484137663793644405439341881795108967),(1175,109416568113524227561054306),(1176,792358097817877920941605396512),(1177,999917878626140246),(1178,1139544862318485724),(1179,1117027414004408500),(1180,7674638256167917256751),(1181,139102986403957),(1182,9334899248403843842080),(1183,3481963),(1184,130853629149353),(1185,9335169527061367455956),(1186,1139544860908855477),(1187,13355929156955450859567),(1188,1071952929924366481),(1189,13355960682153647882282),(1190,139102986403949),(1191,4722848401019082522671),(1192,76473450484245341574242449),(1193,1396172513025081391),(1194,138548934844507),(1195,75264118773201901591347400),(1196,1139544860908855483),(1197,14020088508102268911676),(1198,1094495120404332698),(1199,13577366650333239574576),(1200,999917328870465671),(1201,8191349782456284315798),(1202,1071953480082743435),(1203,8191327264455261339783),(1204,74962293218737005958660296),(1205,576524531696156754),(1206,999914576064487513),(1207,121510196502728),(1208,8634112159971199967296),(1209,864791196027125912),(1210,576519582350270546),(1211,1914089222441615402),(1212,8486326530506415587462),(1213,106115020226720),(1214,17833685210871661313736710),(1215,1135043461982617789),(1216,136355885326525),(1217,1042418960044743255793500348454),(1218,1094477526070509718),(1219,1094477526070542490),(1220,563012083009781840),(1221,16913006721),(1222,8191322754810400415879),(1223,133605831188693),(1224,136905573990569),(1225,995408229403074696),(1226,118209782145162),(1227,1094495120403939478),(1228,1094498968359362743),(1229,68727597850712),(1230,70374918914080),(1231,576511335945879578),(1232,8892402621749313249456),(1233,68725584314442),(1234,1099011915513651410),(1235,8634076146574324023500),(1236,1548456),(1237,1441220604597633053),(1238,1053928080819183644),(1239,138554371817693),(1240,9187550532425552830630),(1241,13356005721448725102666),(1242,9187564047074940551344),(1243,4362567728),(1244,38688873246482259215908886),(1245,1139544860908757149),(1246,1085498363892015185),(1247,7626978365444732941555844298317856),(1248,76171219038350535756062928),(1249,707145415577936006),(1250,1099011914909311159),(1251,132504104607918),(1252,1657386792527913033),(1253,16443138216),(1254,70372435574806),(1255,562985691509047338),(1256,16309174453),(1257,134156727894184),(1258,17531121683048928624328710),(1259,16711688372),(1260,132503232192559),(1261,12886179873),(1262,8597218688323234226386),(1263,193522167259168),(1264,12987084355170455519257),(1265,8966171565502290649262),(1266,121504625524768),(1267,3408000),(1268,563016481593065532),(1269,576529479565672508),(1270,576509136654090262),(1271,576517383058546710),(1272,576529477686001693),(1273,69521204589670402100478086),(1274,576529479565672540),(1275,36573880323514957748928556),(1276,136905573990580),(1277,4612172457769041354777),(1278,8966176068551625236614),(1279,589312353927108400713109340186),(1280,999917878962176135),(1281,50583440990233),(1282,4169450606598894059600),(1283,8486502191785355919560),(1284,8486502191235264479321),(1285,1657386792527601711),(1286,16175161566),(1287,13208413754460270772294),(1288,136905573990593),(1289,15772475614),(1290,127008761438377),(1291,1121527164602957993),(1292,72846451619420630209118346),(1293,1071983720075288745),(1294,15772401839),(1295,16711483545),(1296,8781695141208057888968),(1297,623996742166801316111747072139),(1298,1121530463808970968),(1299,70374918914128),(1300,1139547611231781084),(1301,896342341883292443312474710090),(1302,9298276039463033012434),(1303,37480722275689318188646449),(1304,74962293209729256948105416),(1305,8781713157805590659276),(1306,576493741612089370),(1307,128654538793115),(1308,869297544366366874),(1309,1035943925054292115),(1310,1504264404861640778),(1311,14362288217),(1312,136904835915956),(1313,1121528814205984976),(1314,981878737481195666),(1315,65893393987040003142942866),(1316,8633918497494601515146),(1317,1053958323832209555),(1318,576522879072854048),(1319,168776242905094),(1320,1085498364362350761),(1321,133605831123122),(1322,16175128798),(1323,8523418201229513908434),(1324,9298244509318174605513),(1325,1842040971433844776),(1326,9187573055923462799573),(1327,1085496717980950733),(1328,133597307232307),(1329,70373106647072),(1330,601692661014597148005957599258),(1331,134156726722611),(1332,1053945679448522926),(1333,5030639290387257434695406313472150),(1334,76171514199766513923891408),(1335,1139540462862344379),(1336,999920078253408339),(1337,2596457940876259814764995200483360),(1338,8966117537150907105427),(1339,936828446482432033),(1340,68727262109756),(1341,2040001),(1342,70373106745376),(1343,4125980906567833963561236635924284786095104064),(1344,4722884447410435317786),(1345,1139544860908806301),(1346,8191340768109532520602),(1347,1666466560019808338),(1348,65893541421353511009386528),(1349,85222285721734),(1350,37783101318056363772248104),(1351,13577600845760602898512),(1352,1657393389933256808),(1353,9335151511563212128460),(1354,562985691509030944),(1355,1139543212648267957),(1356,8781713157805590683853),(1357,3357703773920434716701),(1358,34457559077345613054541842),(1359,1932114615060856912),(1360,7584055384),(1361,139103053611165),(1362,576519582752784426),(1363,950329897300754523),(1364,1666456664415027250),(1365,1094498966950027442),(1366,132503232192657),(1367,175926223011865),(1368,4722929499351238410332),(1369,1693419988130340905),(1370,114852675792886373922201692),(1371,999917878962077779),(1372,1022605575802674494876865486922),(1373,73148203422957272563351750),(1374,104581086502245966033936410),(1375,1085473625686147217),(1376,9335137974920840192145),(1377,8781713157805590659273),(1378,1085498367919333575),(1379,1085498367919333552),(1380,34458149440711615975153682),(1381,8892402627796627103889),(1382,76171477315286115515269330),(1383,12987377111140561559665),(1384,1094504467595583690),(1385,797207507151323168),(1386,1139544311555875029),(1387,8191327264457341984921),(1388,931043344366755122988932988980),(1389,183624683593798),(1390,15090940898555117887506),(1391,846853145309220565352855535686),(1392,9187564045974891823249),(1393,1058470171944280203),(1394,869298093920854161),(1395,106114953126033),(1396,139100905865373),(1397,12886081569),(1398,15973703895),(1399,100957481266341228285886534),(1400,986406530055225478),(1401,61147003124512628533347499552801423432),(1402,1630361895557636173),(1403,9150639029324163661929),(1404,69823657410009293121011916),(1405,544986136809275417),(1406,9298276039463033086162),(1407,114852565094406983399596124),(1408,1071983720075436198),(1409,1139516821147566234),(1410,986391685037965469),(1411,8966180598543021744346),(1412,8523395679932774531207),(1413,8929066404873044705419),(1414,76473450479736795956920521),(1415,1139543212648243401),(1416,170436315242518),(1417,5132051340522759500811255714250940),(1418,846779546028187787),(1419,1058449279075721355),(1420,118207768879242),(1421,73148203431966121018425546),(1422,11806479219254303875113),(1423,1071985915743035531),(1424,1085495067505197165),(1425,1540287703315832914),(1426,9335106449725260710062),(1427,7708107968796173888456230609363004),(1428,76171182144862937689981130),(1429,73148535482366097423524041),(1430,9335052420824926757018),(1431,599233709365912283561411625098),(1432,576524531696156722),(1433,53198639728292686321483910),(1434,133605830926517),(1435,76472675504782428916056208),(1436,121510733349021),(1437,76171182144862937690120394),(1438,13023977812529334452253),(1439,70376328232992),(1440,16913399937),(1441,1139544862318362829),(1442,136903762043084),(1443,1585335794150318160),(1444,9335169527061367193780),(1445,9298280542513307295960),(1446,76171514204273961841959128),(1447,16711581849),(1448,1139541013624946888),(1449,11806492736650255753248),(1450,8966117539901095518355),(1451,11806479192865622065184),(1452,1139540462862344349),(1453,1139531664957087853),(1454,12953559227),(1455,8929070911221921120426),(1456,4722888963655520280658),(1457,1071983718195601507),(1458,69521167570066619963097222),(1459,7084391982656199376929),(1460,972895730300797011),(1461,132504104632497),(1462,16711606452),(1463,1139547611097555113),(1465,508963938671919136),(1466,1085498363892047953),(1467,1067475172176052429),(1468,9335174031209609765079),(1469,2974049),(1470,170436315242534),(1471,1094478076094898330),(1472,1085496717376938195),(1473,1121529911972421813),(1474,15772475506),(1475,76473708738656327737770163),(1476,139101174472872),(1477,995415378108162204),(1478,1842034374364004401),(1479,1612398074985767010),(1480,36272091640008665385730100),(1481,121510599155912),(1482,13356496611058255355951),(1483,63140926257734053179022696360545189960),(1484,111829881547431942942285874),(1485,1121529913046376658),(1486,1121529913046393045),(1487,1139543212648243404),(1488,1085497268072095913),(1489,576527280341049432),(1490,13208332681419164295238),(1491,1089990971155439762),(1492,15200693644017212915800),(1493,9335169527061703000269),(1494,76473708765688922161774772),(1495,62476312257366017026308366586505134108),(1496,1135026962529230864),(1497,12618090910408166268950),(1498,12618090910408166268998),(1499,8965964399367460831366),(1500,10470162465),(1502,130857521504425),(1503,1139544311153000629),(1504,238047958712342),(1505,72846562326917117336223944),(1506,37783396502006285545832488),(1507,12765561280206010277917),(1508,8191327264457341853834),(1509,846779546028163211),(1510,563016479981961241),(1511,131954281685166),(1512,114852675792881974466011165),(1513,130853696299051),(1514,96768768688167),(1515,1116992769119141913),(1516,37783396483989687744757812),(1517,1966161),(1518,1441220604597805088),(1519,1747432393037717551),(1520,11806492703664504217632),(1521,1819489987075645487),(1522,102816485294234),(1523,986394433816969373),(1524,72846562340433964538658991),(1525,133605831155925),(1526,132502896590993),(1527,1094503917571219669),(1528,1139544860908757171),(1529,8781704123664878059658),(1530,1085498363825406097),(1531,8781695141208057569449),(1532,9335147007963584495797),(1533,38689020838453646253965344),(1534,1094478076094881962),(1535,8670987650769452613770),(1536,1094478076094660755),(1537,76472675500278829288685715),(1538,1121529913046163637),(1539,940940819941246109653683372112),(1540,1040428282691272873),(1541,103366643761299),(1542,8043627195683594010770),(1543,9335052420824927109274),(1544,1103514961828012178),(1545,13577871061738244931632),(1546,1058466322579603590),(1547,8966135548799832473746),(1548,114852675792886373519163437),(1549,8486502191235264069766),(1550,1094498968963571890),(1551,1094498968963571893),(1552,73450582456316567458594962),(1553,132502963740842),(1554,71939609680754869359984774),(1555,8892267485169968095368),(1556,599232499111764944048062873734),(1557,9335151499467107565724),(1558,13651113095330943262802),(1559,111829918476942290041921591),(1560,164380478373928),(1561,576487143736950822),(1562,1396179110363324454),(1563,1049460773398061206),(1564,1080969473886650401),(1565,1094496219781808306),(1566,13651396827605965365330),(1568,1089992620221554834),(1569,11585118260682304167978),(1570,74962293218737005958701264),(1571,824256600088977543),(1572,1135043461848514738),(1573,129205167063215),(1574,76171219011303095710113958),(1575,8781690634858845749382),(1576,1035945574924869696),(1577,8966189605742343676070),(1578,12550840490),(1579,995415378779332754),(1580,76473561178222231981219978),(1581,130853696299177),(1582,15973343401),(1583,76471457997153916479946886),(1584,1099011915781652655),(1585,1116978479696125980),(1586,1117012564556595289),(1587,1474727),(1588,1139543212648366256),(1589,1080995317913796655),(1590,1504261105521393734),(1591,73450730043779953600913542),(1592,968374537145409671),(1593,8670987648018593210506),(1594,138553096110173),(1595,119856431841327),(1597,16175194339),(1598,1139547611231781052),(1599,1139544862251368636),(1600,76473561182700542774075563),(1601,9335133471323024957615),(1602,1139513522210095274),(1603,1071953480082858119),(1604,1071955679173271687),(1605,8781708649256550097071),(1606,1071985916481233065),(1607,128651249983597),(1608,1139542662825083061),(1609,138548935262240),(1610,67103352950441142543122578),(1611,1071983716719779975),(1612,8781492451183923945618),(1613,788223404620783751),(1614,1071953480082710663),(1615,132503232192687),(1616,1139540462124204220),(1617,76171514199768713148104873),(1618,4362469408),(1619,14295900304),(1620,193521630543904),(1621,1483627810271758793886186213093187430239201390587313586208),(1622,65289410570967669760229521),(1623,1139531114798727325),(1624,1121528814205984944),(1625,11806479223652350337056),(1626,129204428857483),(1627,1441214007527989280),(1628,9298276039463032750258),(1629,73146875099735434166681735),(1630,13208386729564038815782),(1631,138548129792081),(1632,85771571306524),(1633,16175055023),(1635,1071957328709157039),(1636,8781704123664945242247),(1637,1135033558256771143),(1638,4908912641488401334857825621426200),(1639,4612194984015327363104),(1640,1094498966211616915),(1641,74962256325246109491724454),(1642,74962071821771624688959616),(1643,9335137998015013798062),(1644,76473561092630749182853276),(1645,1558304301049856026),(1646,9298249001915302977622),(1647,1630361895557619754),(1648,981870491076845706),(1649,819740354534367366),(1650,106115557187752),(1651,103366643605651),(1652,100615448084504),(1653,72846562340433964538658987),(1654,9298276039463032807607),(1655,106113677795356),(1656,102816619585704),(1657,9298249016208954138736),(1658,8043694750228364476572),(1659,13872528070710125273191),(1660,1071962826267287722),(1661,1089995916138832007),(1662,1099011914909573335),(1663,1094495120471548039),(1664,8191345281055143190685),(1665,98966315344009),(1666,7674656279363862077585),(1667,1094478076094898346),(1669,70730720759141332610760839),(1670,76473708779200820958544060),(1671,1058470170803429546),(1672,118209782145048),(1673,1878064824006230066),(1675,999919527893614667),(1676,16309346410),(1677,596759037696458601511997112380),(1678,15503081578),(1679,62476251402708055010567876863376916520),(1680,1396179110363324438),(1681,124807120543914),(1682,2039991),(1683,1139513522210095258),(1684,1040454121281675399),(1685,842273747578863766),(1686,1693419987324821569),(1687,102264245534767),(1688,8486484121854260568154),(1689,1085484072456224913),(1690,1139516821147631786),(1691,1139544861982597307),(1692,75264524642109965081100456),(1693,106113677893679),(1694,66526628151328),(1695,66526627758105),(1696,9150422813659686715424),(1697,8928908745346887942176),(1698,9298140883638878404640),(1699,66498447197151379519078544),(1700,66526359715872),(1701,85768014356507),(1702,1585333595462565913),(1703,1630433370859986986),(1704,1085495069049110694),(1705,1094502817254269129),(1706,1071954029838680233),(1707,1139544311555645621),(1708,1360181098931675174),(1709,96718788444595699669393440),(1710,11437247068317056942099),(1711,136355549028417),(1712,109412398870107956040917039),(1713,1099011913835569335),(1714,8191327264458147258515),(1715,74962256325246109491724327),(1716,6936696433977169379421),(1717,222659493994568),(1718,2535600817311252333751843924017170),(1719,747805852612901954708832616486),(1720,1053912687723634770),(1721,98967926202513),(1722,224308761436232),(1724,37783396502000237560561704),(1725,15053088161831360036940),(1726,11438039774428435767346),(1727,74962256325246109491781798),(1728,15089999635786899030056),(1729,842259452384067718),(1730,34457559077345613054541851),(1731,10201079841),(1732,1914089222441812010),(1733,8892402627796157391024),(1734,576493741612023834),(1735,68723839295520),(1736,70376328200224),(1737,4612203994514123972650),(1738,770184260119650354),(1739,15053083660431359901748),(1740,8966135553199758000274),(1741,70374918455313),(1742,1071983716719780009),(1743,576529477149130781),(1744,9335137998015349260457),(1745,34155253821948813988233265),(1746,66524815949856),(1747,76473450493255291823153328),(1749,7674750854955835531409),(1750,35738154827808),(1751,1139547611231649980),(1752,4722884429816101527578),(1753,202326045237352),(1754,16174669993),(1755,544997684231274521),(1756,1693419988130340967),(1757,576510785451458589),(1758,1121523315976691881),(1759,8892402621749917253808),(1760,1396146124410445865),(1761,193522167414857),(1762,8195009592078595304595239553302568),(1763,950361788171845811),(1764,1139544311153205436),(1765,1139543212648169648),(1766,37782363281649782474809391),(1767,11585037196439035723823),(1768,16980476085),(1770,9335137999664952344752),(1772,1094478076094881946),(1773,1085494517279621265),(1774,508942496047685664),(1775,4722911480553876881456),(1776,4722884455657577725994),(1777,76169411036728537166061717),(1778,34456525915544701164929030),(1779,1135043460169924701),(1780,871585959134110364018242748448),(1782,12282396825),(1783,1499289),(1784,12282298521),(1785,842269349062525062),(1786,130853696225326),(1787,15972311079),(1788,2039961),(1789,13208332681419566800943),(1790,1071952929924194439),(1791,995398333932773533),(1792,576496489585704977),(1793,4929207425354548001194448855941256),(1794,76473745663672971553325268),(1795,104575478007451486366416919),(1796,1139547611231617204),(1797,1139543211641512124),(1798,9335137985368885264541),(1799,1080990361923018823),(1800,139104060137653),(1801,38689869460746877603864623),(1802,16980582512),(1803,136905573990553),(1804,103912439291936),(1805,8892402614602017669289),(1806,1116994972370542650),(1807,1499200),(1808,806214706070511642),(1809,72846488499401277683646608),(1810,6937420966373134871370592548429897),(1811,4722848401019082498074),(1812,63140926257732844179407098236942032968),(1813,8966171565502290632878),(1814,7674768860558251925640),(1815,576510785250131994),(1816,119857237680263),(1818,4612104892779514535976),(1819,139100906021032),(1821,66498483964537087903039633),(1822,76472675473257231524511897),(1823,720655664368648241),(1824,7674566196924947456136),(1825,1117015313335664729),(1826,1657395039200673840),(1827,106394770402125176441339936),(1828,7674714826158816501900),(1829,103916399558813),(1830,1085498367919128745),(1831,1135039057962442833),(1832,1116961433171787801),(1833,106394622792095409355063328),(1834,9150666008041980919840),(1835,10200817681),(1836,10201727009),(1838,16106881112),(1839,1085473625686122641),(1840,9298276039463033053394),(1842,1135028616763703505),(1843,1117012018358452376),(1844,9298276038914215903320),(1845,1585337445162614816),(1846,9298212957725321977899),(1848,9335147008512534962344),(1849,42041866005990771028660504276531085462),(1850,8892199938872139030673),(1851,76171219038350535688585385),(1852,76171219038350535688724649),(1853,11585257889863274291250),(1854,12886147105),(1855,1116961434782892092),(1856,4722929496602325114972),(1857,114852565094406983399596061),(1858,9297861653864911667232),(1859,122607359090854),(1860,131407546204387),(1861,15435751495),(1862,41875712506513727203578876721913847964),(1864,8191345281054136311891),(1865,15503966254),(1866,74962256293718160435437736),(1867,15772401710),(1868,9298240006267967332527),(1869,76169189527148974479720480),(1870,1135024762164027481),(1871,8966117539901095993546),(1873,864793393237540897),(1874,76171477315288311585497263),(1875,73450729886136376067539078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569185,get4 s2569185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc3a2838d137d 0x9843fb885b10c6 0xd243d8857b0872 0x53c13087f70f72) (w 0x27a42228dcc8693 0xabc4cd8a951966 0x3892230c85b0d6e 0x7845f18a730daa)) (q (w 0x267454a848f1966 0x216c35b843910c6 0x1b3a3f2c87d0dd6 0x29f4153862b0b96) (w 0x267424187e5103a 0x1b3e21c85a90fce 0x1b3c411ccc30f61 0x24c2367c7f70f72))) (q (q (w 0x2d4a476c85b0d6e 0x1eea498c85b0d6e 0x28343fd4015802a 0x11c003870494e7) (w 0x29f65e588428e0b 0x25ac3d084831d21 0x132c5b8c9f1133a 0x9843ff87f90ff6)) (q (w 0xebc26e840c9777 0x1d1437586710bfa 0x21f45b887a10906 0x1fd44f8899d10b6) (w 0x15dc57687ff0b9a 0x1fe400a814f1776 0x19c613087ff0b9a 0x28343fc8b610ff5)))) (q (q (q (w 0x1e2405a8429075e 0x10c421c84490fea 0x1ffc40185cd0ce2 0x2042338c14f04c2) (w 0x2d86207880d1336 0x2dc60238e190541 0xa82569cad303a9 0x3864382c8430e0a)) (q (w 0x2eee33880151087 0x26742418b7108f9 0x2eec338801516ca 0x2b4e0d48ad296e3) (w 0x120c23d83d50012 0x15ec53e82a7133a 0x19c400a814f16e2 0x37343ac4b719776))) (q (q (w 0x337465982a70c36 0x111421c8e9d0e0a 0x1c1642d874f0d6e 0x11c23e84831061) (w 0x19c45b887050542 0x1c145b28e19002a 0x2dc433880150f62 0x120c538896a8e0b)) (q (w 0x337440489e90996 0x201e74e8807101a 0x139a404c57b15a5 0x139e26587110e76) (w 0x201c46a88090011 0x53c3828a7d054e 0x10e42188671002a 0xd4c687467196e2))))) (q (q (q (q (w 0x19c438281770356 0x1fea0bbc01509ae 0x120c39d871d125a 0x26743af89e70dde) (w 0x23b2338c7f90ffe 0x19c4377c99d0906 0x53c00a81770ce3 0x139c3af470584c2)) (q (w 0x1fd43c48a73016a 0x139e21887f90ffe 0x16dc26582690f21 0x1e8c14f820b19e2) (w 0x1d7c39d885b0d6e 0x120c4378d42900f 0x201c43788409013 0x120423e83af1012))) (q (q (w 0xa82403ca0d0892 0x1adc40380470f46 0x139c4218b6510b6 0x98438284390892) (w 0x5de0a78177002a 0x5da273c6251b4d 0x1ee20bbc14f1986 0x1fec206835315e2)) (q (w 0xebc4b584cb09ba 0x17f4241847b08fa 0x216c3a285cd133a 0x200c53f887d0dd6) (w 0x1fe43af873b0ffe 0x2d840508c2889bb 0x17f61d7887d0dd6 0x2abc42e86130f8d)))) (q (q (q (w 0x1c1642d86b7133a 0x1e1c3cc84610f29 0x17f461480b50e0a 0x1ec400a84dd000e) (w 0x20ba2fec26102ee 0x1c164cd8e6d1bc2 0x209c5ab8cb31b99 0x1f9441c47878fd2)) (q (w 0xc7c3c387050fde 0x218c4ce87b9081a 0x216c43e86eb0d6e 0xebc19e85fd15e2) (w 0x2674241847b08fa 0x5dc26e87b108ba 0x1e1a2fec01504c2 0xebc206831f0612))) (q (q (w 0x1adc375848308f6 0x216c43e899d10c6 0x3052382c7b10f72 0x279423d847d07aa) (w 0x5dc26e85fd0e0a 0x1faa2fec261002a 0xabc3f487ef185a 0x2e3a382c7530c36)) (q (w 0x2d44b5842d0bf6 0x20e441787990996 0xebc2418705104e 0x1adc218848108fa) (w 0x1cec388885b0e9e 0x11843f547958ebe 0x1fba230c5b10996 0x11843c345b19262)))))) (q (q (q (q (q (w 0x11143a987050b62 0x1cec42d874f0d6e 0x252c41744618ebe 0x1c1641388391cda) (w 0x2d44f482af1c39 0xebc23d896d0906 0xcf438285b108c2 0x11244f3871d0f2a)) (q (w 0x12022d8c4390f72 0x10e43dc88d5182a 0x1d4c30b47058862 0x32fa3a9c74f0d6e) (w 0xe343a9879904be 0x120c258830110be 0x151c23e803f0aa2 0x15dc2248a190a9e))) (q (q (w 0x241a9885b14be 0x23542d887050792 0x17f421884390f72 0x5dc26e87b109ae) (w 0x330c130814f002a 0x2a543da425f829e 0x15ec02381d503b6 0x137651d8c288963)) (q (w 0x522d8c24717e1 0x9840a7825f0ce2 0x10c446a8ccc84bf 0x1124688896c8bfb) (w 0x1ee2338c4390f72 0x97c21c84490bfa 0x53c661801502ee 0x97e511800882ef)))) (q (q (q (w 0x1ee4184878718a1 0x1adc375840d063e 0x216c43e899d10c6 0xc7e3d887b90872) (w 0x1ee466584b118a1 0x21f4375840d0012 0x9840a7825f0f72 0x97c3dc8439063e)) (q (w 0x11f41d783d907a6 0x540bb826108f6 0xf4c688842884bf 0x10c421c84490f72) (w 0x540bb831f933a 0x314212fc25f0906 0x1bac3dc840d11da 0xebc13083d310fa))) (q (q (w 0xf4c3dc843908f6 0x540bb825f08f6 0x97c241831e84bf 0xcea00ac01502ee) (w 0x2672018c5230062 0x5de0738c750ce2 0x97e00480e31a89 0x1fd440285f31019)) (q (w 0x2d9412f84391172 0xa1c00a826104a2 0x31d441883e284bf 0x97c00380e702ee) (w 0x266c40e4177802a 0x1372115c22b1032 0x112433887b91a22 0x9840bb822b0872))))) (q (q (q (q (w 0x200a0bbc14f1986 0x3bc004422b8e12 0x1e8218fc0ed04bf 0x1ea21f1c803092e) (w 0x36340ce8e6d13e2 0x3a6c4ce83e311de 0x1ec45f68e848963 0x34c02180e90962)) (q (w 0xf8c47789fe89bb 0x1ec42bd8e9b133a 0x137400480e50962 0x1e821f1c31f01a6) (w 0x1f8c40187fb0572 0x39b44778d8c8573 0xae615c84610fe6 0x11860ea81db05d9))) (q (q (w 0xae43d8857b106e 0x1c4439d896d075e 0x216c3af8ce90d6e 0x1ee4224843101a6) (w 0x3a413080430872 0x10e43dc88d50012 0x5dc18f83e30862 0x335400a814f04c2)) (q (w 0x1eec245879a82ef 0x33a41f942b9933a 0x2407382b887c7 0x1bbc54442b9802a) (w 0x5415c80e304c2 0xf8c3dc42b982ee 0xae41f1c4490872 0x21404689328be7)))) (q (q (q (w 0x10e421880150be6 0xae600a831f0572 0x1f0c1dd8cdb0be1 0x34c3dc8349063f) (w 0x21f437a86eb002a 0x98465543498572 0xf8c1a487bb0572 0xf8e2bd89788693)) (q (w 0x21f437a86eb063d 0x2344b680d30f76 0x1ee400a8349010a 0xc7c0428c1a863f) (w 0x21600a8349011a 0x135c0428a1d19ad 0x21615c814f02ee 0x98418fc8ed0f6d))) (q (q (w 0x17c612482dc8693 0x5dc4ce84830691 0x330c6748c2882ef 0x10e422487b911aa) (w 0xae40a781770862 0x242c2d34085810a 0xe0418085230062 0x1e44245897482ef)) (q (w 0x218c2248c6518c6 0x105c2108177071a 0x18841f18149016a 0x260465c86371056) (w 0x10c0738d070e6a 0xf740048045007a 0x271452983af011a 0x53c130822d1332))))))) (q (q (q (q (q (q (w 0x5de26a8085002a 0x120c384831f0f8d 0x1ee421c86cf133a 0x5dc042814f04c2) (w 0x1a406581208573 0x18c3cc82a7026a 0x120c242815f0522 0xf43f988271cda)) (q (w 0x12c41158665071a 0x38bc0048709133a 0x1ec4069863310c6 0x2674241831e80c7) (w 0x540bb87bb00c6 0x1a843df406384c2 0xae43388d11075e 0x18e03184490f76))) (q (q (w 0x214031800702ad 0x18e0a78cc309aa 0x52065c08b19a1 0x220abc06304be) (w 0x33620afc43909ba 0x103c05083e30d6a 0x1140748479075e 0x267437384830012)) (q (w 0x57c11184390ebe 0x9840a7801500c6 0x1ee431b84d5010a 0x21143c4415782ae) (w 0x26742248e1d18c6 0xccc2d380b503b6 0x230c30f89631aa6 0x11e47468483093e)))) (q (q (q (w 0x2664004804501d2 0x9840ab83d319fa 0x135403180cb029e 0x5666a8015010a) (w 0xbdc031c5c70f7d 0x37bc73e40858f76 0x2d9a00ac01504c2 0x2a120abc9db01ce)) (q (w 0x132c66f415f869e 0x88e4c784a882ef 0x1274036802f1a65 0x7f45f6804b1206) (w 0x97e1df83b68457 0x75a148c20b10d5 0x179429742b99226 0xcce1eb85c8863f))) (q (q (w 0xd3c23c422f845e 0xede4d785a28693 0x29d2197c32f0635 0xf8e26c8009132a) (w 0x3a4a1a4c349134d 0xe9c3dc44178a76 0x28b44b78b3a874f 0xdec2a34421931e)) (q (w 0xf3c4d344b186de 0xb0c4ad44dd85fe 0x26444b985c28a5f 0x35440c18ca28be7) (w 0x28ca2fecd390a26 0x18e441a46a18ace 0xdbc1aa46b58c82 0x18e431d883286ab))))) (q (q (q (q (w 0x13c627881d68d9f 0x1e22377cd710f75 0x3992382c801179a 0x24c43db4753994e) (w 0x1e5659f88168f0f 0x256a3d1c8b50b8d 0x1d3c29a85c70516 0x21f442d893f0dea)) (q (w 0xd0c2a9863b107a 0x1fec09787908517 0x256c54f8756825f 0x1edc15787c1072e) (w 0x14c06f47578f7e 0x3884532405380ae 0xbec17e84a88fcb 0x14dc53084628fdf))) (q (q (w 0x1aa41a1819d1b9e 0x208a354c71b116a 0x2bac3c348078a76 0x9940a448099316) (w 0x1e1e4c58786901b 0x281c40cc3af0ddd 0x20c631a85791047 0x2a7241bc4831a35)) (q (w 0x14c441ccdc30ab2 0x1bbc38e88a901b6 0x1f144f3887d0fca 0xf944c78a5d0992) (w 0x120c41b83750952 0x7f43df83430b52 0x79431b4837880e 0x262c73e88371087)))) (q (q (q (w 0x20de15787871012 0xdec2d181fd1085 0x13544c784a906ea 0x1e1c40488371cfa) (w 0x262c3f784831062 0x88a418c7bb0f6e 0x88e58384d306f6 0xe3c1c98bdd1721)) (q (w 0x1c2442f86c107de 0x245a1f7c63314f2 0x138c18681bf02fa 0x17ec26484e105ce) (w 0xe341ba84bf1466 0x175c30e85511462 0x22a438880dd01b6 0x1f9453c86c11192))) (q (q (w 0x18cc4f3887d0ebe 0xabc2bb84830f8a 0x172c70b48378f7a 0x1fbc73e883714f2) (w 0xabc41882231316 0x26823c3c7b70f0e 0x1e1c3dd483186ea 0x175441c861c8f0f)) (q (w 0x29e446488a901b6 0x279c43e86ef0fca 0x1be241bc7bf0b52 0x18746e18561037e) (w 0x1b0446488a90baa 0x18cc4f3887d14f2 0x2a722b0c2af0f8a 0x11141c7808501b6)))))) (q (q (q (q (q (w 0x1c2442f86f107ce 0x16a424189e70dde 0x132457e48398f8a 0x21ae1378e589087) (w 0x39e416a8abf0292 0x21be09184ad0af2 0x1bbc4c783af1459 0x120c41c886f09aa)) (q (w 0x29b452e8e649073 0x23561388b6a90df 0x235441886351045 0x21bc26a898f0952) (w 0x1fbc24184071072 0xa9c55f48398f0e 0x20e631e88389217 0x18743d981511b01))) (q (q (w 0x4dc2a88e7509a2 0x28c43b5867d0bae 0x1b2c34d8e290f06 0x11241c6838f0732) (w 0x1614384885f0882 0x279c46487bd0a5a 0x22a46e1875f0e22 0x28c2496c7c510fa)) (q (w 0x2daa498c37506f6 0x2afc1788e5904de 0x154472649338246 0xa9c16a861d0402) (w 0x279c464892d1266 0x1fbc25685a90906 0x20e411185770f0e 0x12a41ff8a10925b)))) (q (q (q (w 0x1e1c49688d51062 0x25ea3c3c8390aee 0x18f43c34839840a 0x1404389f28f0f) (w 0xdd41028e48925b 0x1e1c3dd493386fa 0xa2c3df47878f8e 0xa2e3c384830f82)) (q (w 0x31b24a5c3af15f1 0x1d3c21286d90606 0xe5c333895b075e 0x3a042fd898892db) (w 0x20544b7c3971542 0xa2c4b9c8171036 0x25e63c386cf0906 0x23c24d0cdc31789))) (q (q (w 0x2c743db49a782b2 0x187430d87c11342 0x279c46486330d82 0x2aca4d0c87d1152) (w 0x1f3c2208a8d0c22 0x1fe42808aa11b86 0x268415782b30ffa 0x216c454872d0e8a)) (q (w 0x88c3e286cf10fa 0x26864bc87870906 0x110419f830d134d 0x1ef43d9860f1b86) (w 0x119423180db0f82 0x120c1308a07075e 0x279c37887ef1342 0x1d7c388887d1152))))) (q (q (q (q (w 0x1e1c36789790446 0x4e409b8de8934f 0x26be43e88a90246 0xbc40c489d10291) (w 0x119415383af135e 0x1bc425684830fca 0x196a3f2c6cf13ce 0x13243658a0f061a)) (q (w 0x140421084410722 0x36c3de860f1b86 0x21f4454848301ba 0x1d7c388885b0e5a) (w 0xe2450740dd8d9e 0x1f0406e87e48843 0x1fbc4d089a70c6a 0x3763c389790446))) (q (q (w 0x1f123f2c30d067d 0xc1c57740dd81ba 0x2c1c0a288130d9a 0xe542a8855f0bae) (w 0x2c9c30e861b05e6 0x1b0446486dd163a 0x120c31989e710fa 0x205c36782af0a5a)) (q (w 0x2f142ff43959036 0x19f426884e302fa 0x370c2ca84410d36 0xe441cb860f0f9e) (w 0x22a439687450e22 0x120c43e885b0ebe 0x204c280852d0b52 0x205c36789790446)))) (q (q (q (w 0x37606e881b0f0e 0x1eda145c2230515 0x172c30d8391855e 0x279c46487ef0a4e) (w 0x3743c384830516 0x2a441818b628d9b 0x1c6c47f8c6d0a62 0xe5c3a787550db2)) (q (w 0x1d561a1895b0aa6 0x1ff24bcc08704b9 0x1b344d0c63b0c7e 0x13a42e046cd8f0e) (w 0x323c3e049a78c16 0x149c2f189d6935f 0x1e1c14587ef0bc7 0x109206ec0dd0d9a))) (q (q (w 0x3743dd428b934e 0x1ad441d40dd8f8e 0x1f1415788368d6b 0x29543ab46cd8f6e) (w 0x88c4c584310906 0x262c366478781ba 0x1eda366c4070f76 0x14b42c2898b0ac2)) (q (w 0x1ef430787c08ac3 0x15864c587c50ac2 0x1eec1ae84310906 0xfec25484830d9a) (w 0x36fa366c78701ba 0x39f44ce47878aee 0x262c3668453106f 0x1b3606e84310906)))))))) (q (q (q (q (q (q (q (w 0x201a4e8c553128d 0x120c2188e5d1266 0x3741fd84ad0952 0x7f440446cd8d9a) (w 0x10c424187571b7e 0x794304883f0c6a 0xfec36687ef08b6 0xe543fb475781ba)) (q (w 0x1d5c11189310ac2 0x10c4241845b1146 0xfec254835d0fde 0x18142e0439581ba) (w 0x1586536859d09aa 0x39723abc3431365 0xfec254837b0ac2 0x10c431a8415107e))) (q (q (w 0x37436683950906 0x1b045ab87b68ac3 0x76c73e84c10e0e 0x20fc21884830f0e) (w 0x10c4241898b1cba 0x3742b0839508a6 0x1e1c0fd87c8872b 0x15841ca8e5d1266)) (q (w 0x120c25684a9107e 0x37606e83fb0862 0x1f1a1cacaa71459 0x2f1c3d440dd81ba) (w 0x15864f386f112ea 0x1bc4366cd4b00c5 0x357c3fe478793ce 0xc4c4c6480991c6)))) (q (q (q (w 0x2636632899c91c7 0x36418187cb0f55 0x1b741d785c7084a 0x279c43e85610de2) (w 0x23a43c345618686 0x12ac17d882293ff 0x120c52a84d515aa 0x1e5250cc8e901ba)) (q (w 0x120c50c89db13fe 0x21c2e4479591d2 0x1f124ffc429182e 0x1bbc1d789ff0ce2) (w 0x120c4ce8a5509aa 0x27fa338c8e9050e 0x28661d78429016a 0x39f452a84d50dde))) (q (q (w 0x19c447482870906 0x2d426a89fe8ce3 0x1bbc1d7842915f2 0xa1c43e88a91ca6) (w 0x37425284a70906 0x2be41d78d709447 0x129425388e90906 0x1bbc50c8e7c9477)) (q (w 0x288c51d84d5050e 0x1e5447480dd0906 0x130a338c7bb0ce2 0x1bc44548467070a) (w 0x1e566a589e710fa 0x288e4748a198906 0x28ee3db8da50f89 0x14542d28a5d83b6))))) (q (q (q (q (w 0xe341cb87c11546 0x288c31a80dd10be 0x2986241867111d2 0x1672532c1fd1bb5) (w 0x179c5638435886a 0xebc2e08aa30c3e 0xe341cb86ef0f82 0x120c53084d510be)) (q (w 0x288c474863501ba 0xb6c5fc4a238ce2 0x12c03381f50292 0x10ac05780b30012) (w 0xc4453286ef075e 0xbc0f289db0246 0x298657588e91cfa 0x29c631a81fd158d))) (q (q (w 0x29ce04b80af01a1 0x179c5398ded182d 0x135437783af0b82 0x39f4551802f14c2) (w 0x23a414380dd0906 0x288c4ed8aeb0246 0x2ab40eb46718ce2 0x19c633887ba9447)) (q (w 0x29862b38577158d 0x134c1bd8ad50955 0xbec5c54a75960e 0x23a450c87ba94fb) (w 0x22ec52e8a609433 0x179c0a44a5d91d2 0xc042418a5c94ff 0x19c450c84a7094a)))) (q (q (q (w 0xfd42554a1981ba 0x2c1c53e8a071262 0x28bc2ca4a5d8ace 0x2a8428084410f9e) (w 0x1eac3d38dc3072e 0x1cb437a8bc70f5a 0x28be42d887d0df6 0xfd4255835d0f76)) (q (w 0x29d453e8a07075e 0x14b4306848314ba 0x297606e867111d2 0x2c4c542c2db1225) (w 0x15dc1808b0d14c2 0x2a2625284a70ace 0x19a546c1e705cd 0x17fc2e58629022a))) (q (q (w 0x1f3c2ca855103b6 0x216c280872d0e8a 0x2bac3e287c117b6 0x39f401781230f7a) (w 0x2a8c50988e915d6 0x19c450c8a5d1512 0x159c5384a5d81ba 0x2a260a5802294e3)) (q (w 0x242718b190626 0x28cc2a584c9035a 0x187c46944e3805e 0x2a7e58384d31bde) (w 0x76c2718b1f06ad 0x1c443e785950aa2 0x216c3af85010e5a 0x1ef43e287c117b6)))))) (q (q (q (q (q (w 0xbc5398a71153e 0x12941808e7d03ca 0x23a457589db094e 0x28640918a5d0c6a) (w 0x138e06e82870ce2 0xfd42f8c5f11855 0x138c2ef828b0ce3 0xb72145c28701ba)) (q (w 0x2b542e18c2b0482 0x138c2ef828b09aa 0x972145c28701ba 0x13544ee85c307ae) (w 0xa2c5518519186e 0x138c2ef860b050e 0xa1c2f8425d81ba 0x1ff2145c3f50bbe))) (q (q (w 0x3a5a2f8c6470c96 0x28663db87c110f6 0x147c50c8a1f1cf9 0x284c4ee828b1546) (w 0x182c4c8848304ba 0x97606e84e30bbe 0xa2e20f8979113d 0x234c27486710855)) (q (w 0x234e4d3842a8ce3 0x234c1fa82dd1855 0x177c305867104ca 0x274a132c2870516) (w 0x2644132828b89aa 0x146414542658bbe 0x182c4c882651546 0x97406e84e30bbe)))) (q (q (q (w 0x159c6e8814884bb 0x264453e8a750a4e 0x17c445d42658bbe 0x147c70482731cfa) (w 0x182c12e82651546 0x37424184e30bbe 0x9963ca87ba84bb 0x30ac16b82610465)) (q (w 0x17041eb85c315aa 0x9741438a5509aa 0x2bc119428b81ba 0x2e2216ec4290b8a) (w 0xb741fa8c2b04ea 0xa1c2418265024e 0xa2c47388fb04c2 0x1352132c0dd04ba))) (q (q (w 0xbec2e0828b95f2 0xa9c63f42dd85fa 0x19c647286ee89c7 0x2a8c16e83af0906) (w 0x169a132c26501ba 0x167216ec5290322 0x281c4ff84e909de 0xebc33844e9884a)) (q (w 0x120c65084e90a53 0x37413289810c3e 0x39c2274ca7d050e 0x13a406e825d04ce) (w 0x23ec2b087be84cf 0x99e13384830f76 0x1f4a145c28b13fd 0xa2a274c2870c86))))) (q (q (q (q (w 0x179414384830a52 0x99406e8267094e 0x3092132c25d04c2 0xc44580842d003a) (w 0x28ba133c57d09a6 0x12ac1ae87bb11f6 0x29d450383af07ea 0x18342418a0d14fa)) (q (w 0xa2e06e82650a5a 0x15dc5898b0d0601 0x283c3de45298ace 0x1d7c38887c50f82) (w 0x10944ff83030992 0x99c29488fb050e 0x129c25282d90602 0x37412e8a1d0516))) (q (q (w 0x1f94272456184ca 0x2a8428081550882 0x1f043de87b301b6 0x1c4423184650f8a) (w 0x23ec43e875f0dea 0x99c2b083af0f76 0xb642948301063a 0x120c14584a7094a)) (q (w 0x9741328a1d0f62 0x99612e826101ba 0x8cc04384f10855 0x12ac4c7831f0482) (w 0xa2e31a81fb1062 0x1eec272c1270f29 0x120c14581e511ca 0x24b42e4428b850e)))) (q (q (q (w 0xa1c14584d5182e 0x23943b3428b94fa 0x8140fd8bb903ca 0xa2c1fa84ab1062) (w 0x37431a825d0906 0x24b4119428b84ca 0x32841fa831f05ae 0x159c4988a310956)) (q (w 0x974143828b14ea 0x1392119ca7d01ba 0x120c3dd88fb1146 0x1712119c25d0466) (w 0x5242f382411032 0xa2e06e84831b6a 0x21c5d0861f0b89 0x13ec00e80bb02e6))) (q (q (w 0x18d428a83110856 0x2b14215417383ca 0x305c2e4861f010e 0x2a8c0b984d50b82) (w 0x120c14588190c6a 0x8cc132825d01ba 0x39620b9c8e5050e 0x394c145c1230412)) (q (w 0x1bec46684e591f6 0x13c647d82d910b6 0x7942b0cd3b0501 0xb645fc84f10f62) (w 0x8cc132848302e6 0x29fa0b9c0dd04ba 0x298431484f18402 0x218427246718ace))))))) (q (q (q (q (q (q (w 0x19c445188fb0906 0x139606e82d91546 0xa040ed8c131ba1 0x48c25e884705e2) (w 0x1bec3968e531cba 0x13940f288fb10b6 0xb6455186710906 0x974119817301ba)) (q (w 0x5ce12e826104ca 0x8ce16c86711545 0x9740b985df1421 0x276c4ce417381ba) (w 0x120c0b988e90862 0x29f453a893084bb 0x120c42a883684cb 0x37447484a70862))) (q (q (w 0x1eaa12ec25d02e6 0x267455087fd0256 0x20a40f38a9a897b 0x1ff2272c7fb0f52) (w 0x2a8461c46719102 0x1e56218899d10aa 0xebc55f86230b81 0x267409186ef1772)) (q (w 0x295426a84310906 0x1f4e06e817304ba 0xa9c61584f105b9 0x20b406c83430d5e) (w 0x1f4c32184e90f5a 0x37412e84831986 0x12ac1bd837514fa 0x36fa274c17307f6)))) (q (q (q (w 0x13a431a81e503f6 0xdd453e845b04ba 0x13a60b983fb0956 0x120c27488fb0f0d) (w 0x13c655f8e5889d3 0x10c4241899d0246 0x13a40b988e505b2 0x129c42a825d01ba)) (q (w 0x39740b984e901ba 0x9760b984310906 0x21f44548bdb097d 0x120c255826511f6) (w 0x5cc1fd843101ba 0x2e7c72e44e984ba 0x120c12e84e9094e 0x1eec0b9843101ba))) (q (q (w 0x236412188bc84bb 0x30ac1438a4309aa 0xdec1ba80dd0bbe 0x5cc12e83fb0956) (w 0x1aa635486fa89d3 0x130425f83971871 0x1aa427246af8be2 0x39ec533846489cb)) (q (w 0x22d438386651a96 0x26b423146a98df6 0x13542e083af178e 0x22d427287b111d6) (w 0x10c427486af0df6 0xfec61582a708a6 0x3740b9825d0bbe 0x290c35744e58906))))) (q (q (q (q (w 0x10542e086a909aa 0xdd4229843109ca 0x30ac15384ab06f6 0x5cc12e85df07f6) (w 0x97453d848301ba 0x113c06e8aa30f76 0x1712272c17304ba 0x14840a482431702)) (q (w 0x1aba274c5df113a 0x177c21884e90d52 0x1eec53d82a708a6 0xfec61584ab06ea) (w 0x120c06e84e50bbe 0x113c551817304ba 0x37606e817304ba 0x237c41d86451005))) (q (q (w 0x1e0c092879a82e7 0x172c51541258f6e 0x279c74089750e3a 0x259c753425d8686) (w 0x62c29d444f930a 0x13a636786b489cb 0x1abe3df825d0f81 0x1fbc1fd8a6d08b5)) (q (w 0x1b3e11381488d6b 0x145c3da87879bfe 0x1f4e2bc87531382 0x39da3f2cd651929) (w 0x1e1c6a048198af2 0x1f4c09a81fd1032 0x2eda3e9c1230906 0x3743e94837962a)))) (q (q (q (w 0xeda3e9c86f095a 0x1d4c4e08517040e 0x76c53142078af2 0xfd461d43b78246) (w 0xede1db88310602 0x89c55688190291 0x48c2bc8705076e 0x81c3da81351316)) (q (w 0x12b443787ef01ba 0x38043ba42078fa6 0x81c3fb898d026a 0x120c43787d30f62) (w 0x81e256898b0246 0x10c44c5812313c9 0x194a103c7c7040e 0x118c2e3803500ae))) (q (q (w 0xe6426186fb116a 0x3743da40578686 0x1efc02b876a876f 0x1f4e367829e8e0b) (w 0x262c07d84830e09 0x3612423c0dd095a 0x1f1437780850882 0xb3c6ce8148810b)) (q (w 0x7f464b88b9106e 0xedc2bc884710c3 0x21845754847895a 0x12b42bc83b7108e) (w 0x262c38248478f76 0x21864458a488e0b 0x26744f386f10109 0x21642f838f0726)))))) (q (q (q (q (q (w 0x120c4c585a9080e 0x22f605c89849103 0x10c6c148df82e2 0x1ad24b3cd0716fe) (w 0xfec22984a906ea 0x21be44086b590de 0x964019800f01bd 0x280405080af0012)) (q (w 0x35b2440ce7d0852 0x10c442a885d06ba 0x171c6e1807d1102 0x1bc437d865f075e) (w 0x279c42d875f12ea 0x1f1c3df87c50f66 0x794440ce7d080e 0x3ec2d484831cfa))) (q (q (w 0x211c43780dd1316 0x63c4814979895a 0xa940a4818915d6 0x259c08782cf1492) (w 0x1ed44bc822d11be 0x12b4423886f040e 0x81e35a87bb01ba 0x1bba423c1f7190d)) (q (w 0x135451683af02e6 0x81c26a898f0906 0x1dc4098805690df 0x18fc254883103fa) (w 0x120c3f587f30fc6 0x263c25680fb01ba 0x15e2bd820709aa 0x30142548c9f1061)))) (q (q (q (w 0x13544c7857b00ae 0x70202bc86f040e 0x1e445cb83ef0886 0x25d44648325105e) (w 0x4c64f3899d10be 0x170430289d90b4d 0x135437783af140e 0x10020e0c7b11316)) (q (w 0x34c4968aad0282 0xebc15385c70b92 0x4c43ac86f10862 0x16142d489e7133a) (w 0x1efc0ed898b09aa 0x18d40f285a30f6e 0x30142fc84830382 0xdec1ba835d0fde))) (q (q (w 0x21bc1db84a906fa 0x81c26a898f095a 0x114c411413180ae 0x79473e41c19cfa) (w 0x15c24181310382 0x81c437898b0fde 0x39e40a440578f76 0x263c2e284d50482)) (q (w 0x20c425483f507fe 0x14c2098c1fb0af6 0x263c54e84c90ab2 0x81441884a907ca) (w 0x171c6e18d2f00fa 0x216c378871d0df6 0x101c2bc89a313ce 0x4c43d885a90906))))) (q (q (q (q (w 0x18e43f5834300ae 0xe520e0c0dd0fe6 0x18e40e084d5131e 0x120c3f587f30fe2) (w 0x1b3c53441c181ba 0xb2c2bc8e79040f 0xdec4e382dc87df 0x263c3f784a906ea)) (q (w 0x4c40e083ef09aa 0x1f220e0c4ad00ae 0x13544c784a91266 0x12b40e081310d6a) (w 0x1e1c178413180ae 0x39e41f781fb0383 0x12a21f7c2cb0af2 0x15660fd857b1062))) (q (q (w 0xdec16e820518ed 0x1f343f784a906ea 0xfbc26a898f0ab2 0x15c06e81310fce) (w 0x395c6cd43ef895a 0x12a431e89330eea 0x9e435a84d5131e 0x15c098881d07de)) (q (w 0x35e202bc4ad0906 0x1d3c3ab86170e06 0x1bcc45a88ff127e 0xd0c33384630582) (w 0x301c54841318aa6 0x1c6c454872d0e9e 0xfbe1cb85530e42 0xebc1f788430ead)))) (q (q (q (w 0x1f8c3f687f10262 0x136c24187eb0fe6 0x240c29d413182e6 0x181614a80488ab3) (w 0x237c4e2898112cd 0x14ae5de852a8d6b 0x1b3e2c0816f1a16 0x1bce58a8d83106d)) (q (w 0x2bac38246cf8d9e 0x1c0c0fa8d9c8e07 0x120c36782cf0292 0x1b3e098858101f6) (w 0x1b3c4c788711459 0x212367c58111d6 0x16a424184071102 0x374256817301f6))) (q (q (w 0x63c48187c88e07 0xf8c4c38149179e 0x13bc08782cf0222 0x1c0c46f863712ce) (w 0x15c09887ef0d9e 0x212381c0dd095a 0x7940b985a91cfa 0x107c4c24085880e)) (q (w 0x1c0a0b3cd6302ce 0x1fbc3678483010a 0x1c0e06e84ad00ae 0x217c4ba83971051) (w 0x3ec0b985a91102 0x28b41d786b5010a 0x1fbc3678703131e 0x12b406e84830262))))))))) (q (q (q (q (q (q (q (q (w 0xb944af408580ae 0x1c6c454872d1952 0x1cb2098c3970e42 0x68c4af803b0f46) (w 0x133c386868f171a 0xaf409889b30a6a 0x1d542a983970582 0x1fcc3f187ed0686)) (q (w 0x16040e184db0fd6 0x5bc52084fa8d6b 0x22367c581062e 0x250421181a90122) (w 0x146c4c884fb0b76 0x43c089814902c6 0x16045c186cf0de6 0x20a40978ca88227))) (q (q (w 0x22d413986fb0e3e 0x34c0ca84650292 0x392c264829f053a 0xebc2df85b91322) (w 0x26c2089c4830226 0x524097c58102c6 0x44c20a84191706 0x120c2d486b511d6)) (q (w 0xc5c0b784fc8227 0x160434844238b02 0x1ad40898c050292 0x15c06e85a90906) (w 0x193a089c4ad010a 0x1d5c0f383970262 0x1fcc3f187ed0f62 0x32dc41441318fd6)))) (q (q (q (w 0x1c6c327ccdf0ff6 0x130438386fb0d82 0xa8420081950246 0x13244c5800901ce) (w 0x38c60046918862 0x26bc25746b58d22 0x120c35a87b08d9f 0x2d141be84531706)) (q (w 0x424034853a8d6b 0x1efc3ab87c08e07 0x130437d871b0f8e 0x1ec438184010246) (w 0x1418b842f002e 0x2d1441f837d0d6a 0x2e0c52b843108a6 0x44c26481311316))) (q (q (w 0x37402b84ad010a 0x22e414f44018906 0x5c381829e8d6b 0x1302382c7b11612) (w 0x119445a86fb1cfa 0x114c14f898b01a6 0xdf435a87050862 0xfd42df84a906ea)) (q (w 0x13240988401075e 0x15c25680850226 0x234a200c48301ba 0x16fc2dd803f0d22) (w 0xa8400480bb044e 0x259c45c8c01053e 0x13ec28d827c807f 0x18d45c1842b003a))))) (q (q (q (q (w 0x132409888df062e 0x7624181e501ba 0x4c400e85bf14d1 0x7624180dd0992) (w 0x34c15081950c9d 0x1b0445a871b00c6 0x39f426087070df6 0x1ec401f801d0862)) (q (w 0x4c44c5840103ca 0x12b404281130992 0x7624180dd00ae 0x63c52485590549) (w 0x1ec44c885bb179e 0x120c06e84c90262 0x337c452882e807f 0xa942e281950b96))) (q (q (w 0x100626086fb0e36 0xa9c20086051115 0x1fec6ad88288803 0x10041d78bfb0686) (w 0x39f426087070d82 0x10c422982a70992 0x43c4c58355007e 0x5243d88111022a)) (q (w 0x1324098801d059e 0x120c06e8057095a 0x139201fc113010a 0x29242df8a01107e) (w 0xc5c0b484fb0c6a 0x146c3d8803f0006 0xb3c08a81110292 0x1324098801d021e)))) (q (q (q (w 0x21402b80dd0906 0x2ae200ec113095a 0x1cb475181e508a6 0xe5c2a9895f095e) (w 0x1fb43d8834303ce 0xfe3f587f30fc6 0x17ca08ac8df12cd 0x9ec64a81318b7a)) (q (w 0x22e4600829f0292 0x79c5b94169980a 0x120c0b4803e86ab 0x1c0c098829e82d3) (w 0x280458480b3002e 0xdf41ba87b102d2 0xfc08a8483007e 0xbac26140178906))) (q (q (w 0x1de44b6877e822b 0x262c02c818b0ef6 0x5c08882a70f62 0x5e241837d06ea) (w 0x301400b8dbd0291 0x397200bc483007e 0x5c241803f8862 0x44c00e898f0952)) (q (w 0x15c25680dd010a 0x9743f640178f76 0x7627487eb0fe6 0x22e4042c9110291) (w 0x44616582f10312 0x1a3c00480330345 0x28b4211870d07ae 0x132426781b9131e)))))) (q (q (q (q (q (w 0x1d541f789b30a6a 0x1fb43f883430aa6 0x16a424187eb0fe6 0x44e2c081c309b6) (w 0xc5c0b7852b09f5 0x160408982cb0de6 0x1ec469d81108227 0x15c3f78113003a)) (q (w 0x12b400b848301ba 0x4c60d982a08223 0x5a61788189040d 0xc0b481090261) (w 0x44c00e82cb0222 0x12b406e84830fde 0x207200ec01700ae 0x120c274801d12e6))) (q (q (w 0x9c42cc401d80ae 0x1ec41658d3b05e2 0x5c53d801c8223 0x13a424186ee802f) (w 0x263c02b8a2d075e 0x97200ec01709aa 0x1fb431d87eb0906 0x1ba440141138fe6)) (q (w 0x16f429341319342 0x1abc3e34169940e 0x4c624180570262 0xb2c13b88cb0381) (w 0x44c60281310222 0x135402b84ad01ba 0x2e5a088c01d002e 0x2a844c488c90a06)))) (q (q (q (w 0xe5c2a9863b13ce 0x16a424184a906ba 0x205440e85f9131e 0x4444098057102e) (w 0x5e00b84d5003a 0x761bd836f11ad 0x15e2bf869f0291 0x1ef42808a8f1931)) (q (w 0x5cc42d872d072e 0x15c67c87c10f8a 0xffc2e282270462 0x88c00e84a907ea) (w 0xedc00b81ab0afe 0xfd41fd8a0680af 0x44449884a88223 0x44e00b82230fde))) (q (q (w 0x954098c1550f79 0x7063af81738cbe 0x7043c28bd71405 0x1fe44a987d4840f) (w 0x81e3af865f040e 0xfd41ff85c50416 0x44c0f289310952 0x1fbc02b84830f62)) (q (w 0x44e00b82230c12 0xa843a9853f1461 0x89c14081090272 0xfd41ff898f0b8a) (w 0x283449881e50952 0xedc25681130596 0x5c11187ef00ae 0xb3c2a28cb88227))))) (q (q (q (q (w 0x28b212ec29f054a 0x119414e83af0a8a 0x120c12e80d3021e 0x197c0ba87bc84bb) (w 0x18dc12e820b0ebe 0x18243d989e70de2 0x1fbc1db84ad0222 0x97602b80170446)) (q (w 0x2c03f83451bc9 0x34c45c846508ce 0x16a415382bd053e 0x39f417442eb8416) (w 0x1adc3e387b705d6 0x279c42d82070de2 0x1ec412e81e50c12 0xedc25680dd0906))) (q (q (w 0xbae00b822300ae 0xd1614081231ca5 0xa04069824d1579 0xb2c2418dff053e) (w 0xfbc113834487df 0x279c43e86f11152 0x9740f282cb0906 0xedc256811305d6)) (q (w 0x358a089c60900ae 0x139212ec3f507fe 0x12b46ff87b11262 0x12a41be83750fde) (w 0x8b400b822304ba 0xedc02b811304c2 0x152c0ed8d5880af 0xdbc1bd85771062)))) (q (q (q (w 0x172c42587c68227 0x281c2938169075e 0x5543ee41699316 0xfc0b442eb9042) (w 0xedc02b8a0d0906 0x5a600b87ef0446 0x283401f8a0d0bc5 0x1fbc02b848302d2)) (q (w 0x27e201fc0170446 0xfd41ff81699706 0x742548b45068b 0x55434e878e87df) (w 0x44e418811303b6 0xffc5c1899104f9 0x44c3d9427d87ea 0x12a43db86330d2a))) (q (q (w 0x388a089c98b04fa 0x10541bd8b8315c2 0x1ec40898b45107e 0x18d43da83ef03ca) (w 0x5c02b8223007e 0xffc293411381ba 0xfbe3f784a9168a 0x1edc3e08d8710f5)) (q (w 0xfbc00e81e50f62 0x37424187b50226 0xfc00b822300ae 0xfbe46a88308227) (w 0xd161f783450951 0x10546df8b8316d5 0xd1631a8345107e 0xd1472e84310bc5))))))) (q (q (q (q (q (q (w 0x120c01f8113076e 0x5c11187ef00ae 0x5e3dd80571a4a 0x79c2ca89830e61) (w 0x1a1c133403f8a02 0x1a9c0508b1080af 0xebc31989630b92 0x3692089c48312ea)) (q (w 0x2752111c83103b6 0xafc0e48013006a 0xba412a8cdf0b8e 0x1a9c49f86f100f2) (w 0x279c6d289cd0d82 0x1efc4ba86330ec2 0x263c18f84c90416 0x120c2bc82230956))) (q (q (w 0x3743db87c50f36 0x88e00b89db11d2 0x8e41cc8aad0ee9 0x21344548ad90986) (w 0x1b2435d86bf0e7e 0x13fc222844105da 0x20c42ce884f03b6 0x120c1ae837506f6)) (q (w 0x1dd451181e484cf 0x2841cc8c650852 0x95c26184c10296 0x1afc07b88a904aa) (w 0x89c10585790d6e 0x21342868ad8868b 0x130c42b86ff088a 0x1c643a0838d0bb6)))) (q (q (q (w 0x5ec28b865d0b4a 0x76c15f82bb0292 0x89c1a282ed05d2 0xf941fa831f07f6) (w 0x206c3fb82670956 0x15e44ed82230f4a 0x18342d484830b0a 0x136c47483b7002e)) (q (w 0x23a44ed88ba8447 0x1ecc241822304cf 0x26741d78a088447 0x1104362434592ea) (w 0x130402e805b00ee 0x22a412a82590a0a 0x1aec35f80f71306 0xfbe0aa82ed0d6e))) (q (q (w 0x276c3dd83450f7d 0x29f447486030c6a 0x2b5425583750906 0x88e00b822309aa) (w 0x99a1a2c44110d1 0x5a111c4830446 0xaec1a2426794ea 0x1bfc17484c11b86)) (q (w 0x6c4c943458d76 0x12f200dc42d0636 0x964050801b0862 0x7840ee83450cbe) (w 0x5541f781db0eda 0x120c41987ab1042 0x120c43d88e906ba 0x14041aa401b94fa))))) (q (q (q (q (w 0x6c3ef87d90fba 0x287425587b104ca 0x99c00b84830222 0x2c7a00dca7d0446) (w 0x235c653835703fa 0x19a1a2c5671462 0x4fc0c983570082 0xa540f28c690a96)) (q (w 0xc7c1a28aad0292 0x32842558ca705a2 0x29f42b382651462 0x35f20c9c0170c6a) (w 0x6ac23086b701ee 0x74255831f0416 0x1f02132c635002e 0x9943d8834590f6))) (q (q (w 0x64c3d988e90906 0x88c13383b70036 0x2ada00dc7b713b6 0x205c41489750f2a) (w 0x129c2418a5510f6 0x6c551831111d2 0x64e47587b1002e 0x44e3df81130f75)) (q (w 0x135400b88e9094e 0x20ca0c9c1930036 0x64c3d94223967e 0x1ec424183448327) (w 0x129c0c98529143a 0x6c1db82d3094a 0x11444a54193802e 0x129c2418e7d0dde)))) (q (q (q (w 0x64c55188e9094a 0x44a0c9c0170036 0x23a4253819309aa 0x44e00b801b0f66) (w 0x2f6c3e08155007d 0x28743d880570f7a 0x1f143d981130a52 0xb4c25284a71546)) (q (w 0x5c00d88e9076e 0x2fe40a4403f8f6e 0x108c68585150a3a 0x15e16986f302de) (w 0x298c0ed8ddb0a75 0x23a402b87b1068a 0x18d442381488227 0x260a0c9c4d51aae))) (q (q (w 0x32a428086ff1512 0xebc4ba8829103e 0x114405980290856 0xba2014c3131caa) (w 0x7b4360884d175e 0x2dcc38386ff03d6 0x204c40b85011952 0x18340c982230052)) (q (w 0x44c37988e901f6 0xb4c01f8aa301ba 0x120c1db801b002e 0x10ac05987848053) (w 0x26741d784310892 0x1f5c3ef87db12ea 0x23a437983130052 0xedc00d82d31546)))))) (q (q (q (q (q (w 0x81a014c483002e 0x1eec47489750522 0x1ec40f284d50f7e 0x2a8c24181130052) (w 0x5c00d83b7007e 0x355c6fe81488053 0x18d4379805709aa 0x7946c340dd85a6)) (q (w 0x2a8c0148aeb01ba 0x5c00d83b7007e 0x89c6aa81488053 0xb4c0d581d5053a) (w 0x44e101853a81bb 0x298431485e713b1 0x7946c383450ace 0x120c01480dd0f62))) (q (q (w 0xb4c01f8aa30c6a 0x1edc00b801b076e 0x6a471880088037 0xf5c2de8d35053e) (w 0x33c1784029859a 0xa4503845b1196 0x24540888d571856 0x6c166863711d6)) (q (w 0x31fa014c017076e 0x23ec72a403f859a 0xdec5b582dc819f 0x160c6ab84ab06ea) (w 0x5c31b84d50222 0xa0409180ce81bb 0xb3401f85e70327 0xa406e8a551146)))) (q (q (q (w 0x5c1db801b0906 0xb345238d348053 0xa653e802881bb 0x14e469a85bb1a6d) (w 0x16f406e42078a8a 0x228c22d422387ae 0x29f46158223140e 0xa4133820715aa)) (q (w 0x6c1db8637059a 0x258427c4029802e 0x39cc3f280bb066e 0x300414f85bb0b7a) (w 0xfc2f382810212 0x29541888637059a 0x201a111caa31146 0x13546ab82810272))) (q (q (w 0xedc0148223059a 0x48c06780170036 0x355c16684830502 0x6c014822309aa) (w 0x1582111c3b7002e 0x287410387b11aae 0x18dc01488a30446 0x5c1db801b059a)) (q (w 0x81e1b487be8053 0x239426142238716 0xc0c11186d90df6 0x61456584fb071a) (w 0xc7c11381490a2e 0x4f417788310956 0x38aa111c4830246 0x88c178828103f6))))) (q (q (q (q (w 0x64a111c635059a 0xb34241822317f2 0xa400b83b70036 0x48c30180ce8327) (w 0x355c255828106ea 0x120c0c984d515aa 0x5c1db801b059a 0x228c0148a7d0c6a)) (q (w 0x355c64441938036 0x1bcc02b81fb09aa 0x64c55180290c6a 0x5c1db801b059a) (w 0x34ec715828080af 0xb340c980570f62 0x15e00b83b70036 0xa0409181390ecd))) (q (q (w 0x120c02b8bf911f6 0xedc00d82cd0326 0x15e00d88a3002e 0x64e2b38ca11461) (w 0x34d40ea82271195 0x99631a82238356 0x38c41eb8ce713e5 0xc7c14f80dd08b6)) (q (w 0xdec03540dd859a 0x33d4079803d0a96 0x1ae53e82cd1606 0xa462dd853f1a6d) (w 0xb7656a84b10955 0x524573818f00d5 0x8c41408291027a 0x29f416680dd044e)))) (q (q (q (w 0x9940f2863505ba 0xb3453e82670326 0xa400b83b70036 0x14fc6e8406b80ae) (w 0x37fc14080dd9aae 0x8a132c2cd1a6a 0x105420f833b030e 0xa44519861f0b82)) (q (w 0x42409c8b030756 0x52414083130056 0x129c13282271116 0xb3458b82331546) (w 0xa431a805700d6 0x79400b83b70036 0xa431a80570446 0x6e00d83b7002e))) (q (q (w 0x301461582950dc5 0x18dc26a8c6115aa 0x6c2ef83b711d6 0xfec13e4029802e) (w 0x1da443381148057 0x212202bc76d0be2 0x15a035c1490a42 0x2f3c0c7805780e2)) (q (w 0x38dc08ac13f0f62 0xb441ba837d00d6 0x30ac25582a70c4a 0x177c1db84830056) (w 0xa601480170036 0xa4111c4531c2d 0xa600b801b0bbe 0x170426a812f0229)))))))) (q (q (q (q (q (w 0x1ac4c884150832 0xb441ba837d0292 0x30ac25582a70c4a 0x88c2ef84830056) (w 0x6c2ef83b70052 0x63c49c4029802e 0x2644229813f0312 0xb441ba837d0292)) (q (w 0x29f40888c2b0956 0x177c1db8a1d0f62 0x5c00d802904ce 0x264420a889e8057) (w 0xdbc2a58149052a 0x30ac255862505a2 0x5a2035c6350bbe 0xac03583f507f6))) (q (q (w 0x6c2ef83b70052 0x2d145084029802e 0xedc0148d3706f6 0xa600b801b0bbe) (w 0xae31a81d503c9 0x2d14305851f18fd 0x522035c5df05a6 0x1ac237853f18aa)) (q (w 0x2a8c2ef84a70a4a 0xa425384a50696 0x6e00b83b70036 0x26045bf8a451a0d) (w 0x31ec014c22f138a 0x10c683406b8c6e 0x4fc02b411196fe 0x5240c4818f04d2)))) (q (q (q (w 0x1ec408882a705a2 0x120c47588df0012 0x12ac1be8375002e 0x6c1db806b04ba) (w 0x2604088800880af 0x13542c189c518e2 0x1ac31b822d00ae 0x306a02bc01b076e)) (q (w 0x2b411783e309de 0x1400383fd07ae 0x15e00d863700ae 0x5b441589951309) (w 0x524311816680d7 0x3ca056c22d11a2 0x2b44308a6b016e 0x237c6f7806b1c22))) (q (q (w 0x1ae12e84ab06f6 0x15c03584d50051 0xa600d83b7002e 0x341c0888c710365) (w 0x8b401482d312ce 0xa600d8017076e 0x116c22780b9029d 0x12ac00e8def1012)) (q (w 0x283412e8a7d14ea 0x6c1db8029002e 0x64033853a80af 0x2e43d88985179e) (w 0x2dfc4b38109021a 0x283402b82d3143a 0x5c00d8029076e 0x26140b28ea68033))))) (w 0x38440d78149132a 0xdec1b7801d0a96 0x6c12e8a750956 0xec635002e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(10,74961887318280646809354361),(11,1135040711592984791),(12,74962366933647459616481472),(13,1094496220117393590),(14,601709891712840445318294626460),(20,74962366987690655144927424),(21,122607359049881),(24,4888595568657767060404891605606545),(31,9335151511563211907259),(40,606656211150314794087949148298),(41,261224173362364433),(49,1558374120105402394),(50,66498631687124958158471313),(64,8117414157133615882380),(66,12550733978),(73,16980582641),(74,1139544862318485692),(76,64383048328715367900954771),(88,100615582834826),(95,9187577560622870315190),(101,133605830647955),(103,1117024659184517152),(107,7505115550093248009750285254524978),(110,9335147005211651252395),(111,2139948428184489377798),(120,914332989407846546),(122,119859250954395),(123,3383607),(129,139104597278901),(130,4362567712),(136,1094478076094898315),(137,132503030800431),(146,105563586494497),(147,10470228001),(152,126447528566823),(161,21269960392203468670707772822600941615),(162,222104838832168),(167,74962256289212361784475776),(168,13208413748962376736809),(171,864793943195303969),(173,10847144907794660253719),(174,6125540256393235927987932551790632),(175,67103463585864089290883211),(185,1896141890651570223),(186,1396211548909133874),(187,13355960682153648021546),(197,72543223887199210361200780),(201,76473708761182573486997692),(208,13355924648406880313355),(210,32038452888361113923944458),(224,1035898286730788911),(232,1071953480081825831),(233,1058442681200754854),(242,14966702233),(244,131951059410991),(248,33851841631294956146851856),(259,15705260107),(260,869298093920878737),(270,13355929156955920621615),(277,4888602985113667842125120987603083),(283,10469515297),(303,34759827421229969580310534),(304,1581239),(319,136352328237208),(320,74960522106096258303393944),(321,11806461178466307145745),(325,869298093920813089),(329,576493191252230170),(342,1824007880823758854),(348,130853964734630),(355,37478951172067865624117276),(362,106115557032093),(373,8855473083357954695207),(379,16913219677),(380,6936866361981906311838118422577222),(386,36271648796553706417479720),(389,188022394642439),(391,100957333674372041076719688),(394,16309379303),(396,1004423126850265222),(406,74961592138866218084008086),(407,128108541304966),(409,1094498968694833299),(410,1139543212648005808),(415,3357685765020355543046),(420,8634076146574324023435),(428,8634076146023963771018),(432,6774587279018832520536410773061702),(440,39216688545572550453213186462837874828),(456,105561505374267),(458,5111781311830288920194593298546779),(461,8892398125847945208020),(464,12987070839973459787793),(467,117657945169943),(469,16107839632),(470,122607359090857),(474,76473745663681218024734920),(475,1094496220117393594),(482,981890282352779328),(483,6937411062853300212682059015684176),(505,599232500440088165882096926854),(514,73752592536779443454320793),(523,15503966352),(528,13208413754460270772299),(529,1040455773166362759),(538,8892402629995650252977),(554,136903761952921),(556,12987084357369210339357),(567,9335174031210683580598),(570,1085498366644265129),(582,97025631923314146025013280),(584,224306613780509),(588,37480131907821365445066780),(589,1139544312226996437),(590,66196547657538609962229900),(599,4169450600000012017696),(611,309519165923766793322409361440),(622,8966171584196203208917),(625,1139544862251368509),(627,76473450493247045351481520),(630,134156727894197),(632,8892199941620918059041),(643,11437508310083813433366),(647,36271648864101102147436584),(648,891425031574052344718489354278),(658,1121530462063894697),(659,9187577558973267247304),(663,114852565058373786924490781),(669,1179695),(672,15906463915),(678,936845488912662575),(689,37480722275694266527842348),(710,4722911480552870125600),(715,139104932823221),(725,108203104088588605979025455),(728,139102986346675),(730,576524531696025650),(743,299616854830379204539733868584),(750,61479310120983581885907971940762877992),(757,132505379938449),(758,9335174029561348661427),(762,9298280542513911234761),(766,5111783787106347402141422176354478),(772,16913465473),(775,4722929499351104151640),(793,3539072),(806,213856219643910),(808,216055242899462),(809,3062420740409147867142),(810,213308745809960),(811,34456525915544702910005266),(812,11437819058459444174895),(813,224851335921670),(814,224853617901608),(815,3449143),(816,38689795660247138023374880),(817,2810167),(818,3547451),(819,316950433158366403938015133756),(820,3186967),(824,8855301932278463569979),(826,3318049),(827,216057524879400),(828,218256548134952),(829,220455571390504),(830,3187043),(831,3187015),(832,1004405532986228875),(833,3186983),(836,3186987),(838,164378196393990),(841,3481903),(842,3547439),(843,1540278906819895321),(844,3186995),(845,213310893555784),(846,4362469401),(848,76473450493254742402875596),(849,616566985867709920896671506464),(851,3547447),(852,874059421176295198406792937531),(853,3416379),(854,32644945066126123295170586),(856,63143218449827567534086057161038463036),(857,68723839074333),(860,4908912643605202259445476209877192),(862,38689795678253289860096032),(864,3547457),(865,576508584750628889),(867,218258695880776),(868,222656742391880),(869,224306009833544),(870,12766200827087896141883),(871,594281945629624963525478047776),(872,826975986097646090927729082438),(873,4722884455657577693222),(874,3318099),(875,9003105606939157643476),(877,3481935),(878,3514703),(879,3187027),(880,129204361674891),(882,3383639),(883,3449175),(885,3514711),(887,1053962168162811986),(888,3416411),(889,8965964399368870273158),(890,3514715),(891,916177787583101432530488442964),(892,1441220604597854256),(900,68725584363552),(903,3383655),(904,3449191),(905,3481959),(907,9664208929),(909,3383659),(910,3416427),(915,33853797224871843798024232),(916,37480832969660159670714408),(917,68725584298016),(919,13651153631026661179442),(921,563012083009585200),(922,134702725243050),(923,8966117539351138853014),(924,3416435),(925,3449203),(929,136349643120727),(931,4464621029225822158873),(932,7084252354570109820987),(933,12322906983029065572432),(934,5111781311226268831380321414512840),(936,576529479028670524),(938,589329278778118739702150029372),(939,13356005721448725102683),(940,576496490458251296),(941,130853629116465),(942,136353804386393),(943,3440768),(944,3473536),(945,4722884453457749278807),(946,11806492703664504045597),(960,1135043455740772441),(965,10201538649),(996,1425552),(997,183626025746502),(999,202317723697256),(1000,68723839295536),(1001,1094478076094775450),(1008,9298240007917839073450),(1010,67103352950441142543343768),(1029,1585335795895197728),(1030,16711606440),(1036,9298244509318174343337),(1045,9335146978823103701131),(1048,1085498366912733360),(1052,1085473625216385169),(1054,28455182449),(1055,14832836817),(1056,1117019161626460249),(1058,35738087718941),(1062,3449209),(1064,111829881506892948957519927),(1065,1094503917638443206),(1066,119311441690777),(1067,544999332492476448),(1068,13872496542763753201752),(1069,3383424),(1070,70376865300568),(1071,70374918848544),(1073,70374650413088),(1074,61149599567608199878102809868120236080),(1075,16107307089),(1076,3099395317540793450536),(1077,106115019964449),(1078,70376865202264),(1081,119311240405195),(1082,576522881690370096),(1083,129205167055014),(1084,11142297321521979711530),(1086,3506304),(1087,2547840),(1089,129204092354606),(1090,8523395679932774555783),(1091,576527278596030496),(1092,626446022704158281875865084041),(1093,1094477525801844870),(1094,34456378341592113233592338),(1095,2842752),(1096,127005875364010),(1097,14020088512500382261301),(1098,4237642543515028428393852329292736487647207468),(1099,999917328803635350),(1100,72846562326922064265871494),(1101,102266796662930),(1102,1139543212648366288),(1103,1139547611231568050),(1104,9335137999664885547210),(1105,1581209),(1107,103914385932352),(1108,3514721),(1109,1135035763588415581),(1110,37782289530702285125320736),(1111,1572993),(1112,8117553798961654112390),(1113,120407060603014),(1115,4169446095850226057245),(1116,102814874558598),(1118,8966085996559346221191),(1119,6369280803736230665563365718851643),(1120,1040432131183337622),(1121,139103053766856),(1122,16643727447),(1123,819738705199775883),(1124,3416445),(1125,106114953126063),(1126,12953485465),(1127,1139516821147631770),(1128,103366643826827),(1132,1139547611231699122),(1133,1094504467595583658),(1134,127005875372207),(1136,1139547611231748312),(1137,8191322754810601742471),(1138,2031745),(1139,9335151511563211907253),(1141,15503966383),(1142,76472675234545006165893152),(1143,1134992872366907451),(1144,13208413754460270542886),(1145,128650578813027),(1146,133056611278947),(1147,999917329071677587),(1148,74962293218737005958398120),(1149,16644964481),(1150,1085498366644265136),(1151,3481969),(1152,138554573168849),(1154,138554371817681),(1155,9298244511517399384240),(1156,9298244511517398925481),(1157,1085473623806976061),(1158,124259109585010),(1159,7969930299079226892424),(1160,12550840474),(1161,1474737),(1162,16040878255),(1163,1918659564040838266886),(1164,32340684347767820887670790),(1165,206716307144729),(1166,138555109056627),(1167,9003105606937009897652),(1168,1396172513025056790),(1169,14020088512500852293692),(1170,13208332681418425950255),(1171,1711436585663037469),(1172,1071985919098314891),(1173,1139543212648317098),(1174,69521204589670402100715667),(1175,109416568113524227561054306),(1178,1139544862318485724),(1179,1117027414004408500),(1181,139102986403957),(1182,9334899248403843842080),(1183,3481963),(1184,130853629149353),(1185,9335169527061367455956),(1186,1139544860908855477),(1187,13355929156955450859567),(1188,1071952929924366481),(1190,139102986403949),(1191,4722848401019082522671),(1192,76473450484245341574242449),(1194,138548934844507),(1195,75264118773201901591347400),(1196,1139544860908855483),(1197,14020088508102268911676),(1198,1094495120404332698),(1199,13577366650333239574576),(1200,999917328870465671),(1202,1071953480082743435),(1203,8965964399369407144070),(1204,74962293218737005958660296),(1205,576524531696156754),(1207,4722929499351104184412),(1208,8634112159971199967296),(1210,576519582350270546),(1211,1914089222441615402),(1213,106115020226720),(1214,17833685210871661313736710),(1215,1135043461982617789),(1217,1042418960044743255793500348454),(1218,1094477526070509718),(1219,1094477526070542490),(1220,563012083009781840),(1223,133605831188693),(1224,136905573990569),(1227,1094495120403939478),(1228,1094498968359362743),(1229,68727597850712),(1230,70374918914080),(1231,576511335945879578),(1234,1099011915513651410),(1236,1548456),(1237,1441220604597633053),(1239,131957099831405),(1241,13356005721448725102666),(1242,9187564047074940551344),(1243,4362567728),(1244,38688873246482259215908886),(1245,1139544860908757149),(1246,1085498363892015185),(1247,7626978365444732941555844298317856),(1249,707145415577936006),(1250,1099011914909311159),(1252,1657386792527913033),(1253,16443138216),(1254,70372435574806),(1255,562985691509047338),(1256,109412398870107955571154991),(1258,17531121683048928624328710),(1259,16711688372),(1260,132503232192559),(1261,12886179873),(1262,8597218688323234226386),(1263,193522167259168),(1264,12987084355170455519257),(1265,8966171565502290649262),(1267,3408000),(1268,563016481593065532),(1269,576529479565672508),(1270,576509136654090262),(1271,576517383058546710),(1272,576529477686001693),(1274,576529479565672540),(1275,36573880323514957748928556),(1277,4612172457769041354777),(1278,8966176068551625236614),(1280,999917878962176135),(1281,50583440990233),(1282,4169450606598894059600),(1283,8486502191785355919560),(1285,1657386792527601711),(1286,16175161566),(1287,13208413754460270772294),(1288,136905573990593),(1289,15772475614),(1290,127008761438377),(1291,1121527164602957993),(1293,1071983720075288745),(1294,15772401839),(1296,8781695141208057888968),(1298,1121530463808970968),(1299,70374918914128),(1300,1139547611231781084),(1302,9298276039463033012434),(1305,8781713157805590659276),(1306,576493741612089370),(1307,128654538793115),(1308,869297544366366874),(1309,136352327139360),(1310,1504264404861640778),(1311,14362288217),(1317,1053958323832209555),(1318,576522879072854048),(1319,168776242905094),(1320,1085498364362350761),(1321,133605831123122),(1322,16175128798),(1324,9298244509318174605513),(1325,1842040971433844776),(1327,1085496717980950733),(1328,1139543212648112304),(1329,70373106647072),(1330,1085494517279613073),(1332,1053945679448522926),(1335,1139540462862344379),(1337,65289927079803932852248712),(1339,936828446482432033),(1340,68727262109756),(1341,2040001),(1344,4722884447410435317786),(1345,1139544860908806301),(1346,139100905939101),(1347,1666466560019808338),(1349,85222285721734),(1350,11806492730053185994799),(1352,1657393389933256808),(1353,9335151511563212128460),(1354,562985691509030944),(1355,1139543212648267957),(1356,8781713157805590683853),(1358,34457559077345613054541842),(1360,7584055384),(1361,139103053611165),(1362,576519582752784426),(1364,1666456664415027250),(1365,1094498966950027442),(1366,132503232192657),(1367,175926223011865),(1368,4722929499351238410332),(1370,114852675792886373922201692),(1373,73148203422957272563351750),(1375,1085473625686147217),(1376,9335137974920840192145),(1377,8781713157805590659273),(1380,34458149440711615975153682),(1381,8892402627796627103889),(1382,76171477315286115515269330),(1383,12987377111140561559665),(1384,1094504467595583690),(1386,1139544311555875029),(1387,8191327264457341984921),(1388,931043344366755122988932988980),(1389,183624683593798),(1390,15090940898555117887506),(1391,846853145309220565352855535686),(1393,1058470171944280203),(1394,869298093920854161),(1396,139100905865373),(1397,12886081569),(1398,15973703895),(1401,61147003124512628533347499552801423432),(1402,1630361895557636173),(1403,9150639029324163661929),(1405,544986136809275417),(1407,114852565094406983399596124),(1409,1139516821147566234),(1410,986391685037965469),(1413,8929066404873044705419),(1415,1139543212648243401),(1418,846779546028187787),(1419,1058449279075721355),(1420,118207768879242),(1421,73148203431966121018425546),(1424,1085495067505197165),(1425,1540287703315832914),(1426,9335106449725260710062),(1428,76171182144862937689981130),(1429,73148535482366097423524041),(1430,9335052420824926757018),(1431,599233709365912283561411625098),(1432,576524531696156722),(1433,53198639728292686321483910),(1434,133605830926517),(1435,76472675504782428916056208),(1436,121510733349021),(1438,13023977812529334452253),(1440,16913399937),(1441,1139544862318362829),(1442,136903762043084),(1443,1585335794150318160),(1444,9335169527061367193780),(1445,9298280542513307295960),(1446,76171514204273961841959128),(1447,16711581849),(1448,1139541013624946888),(1449,11806492736650255753248),(1450,8966117539901095518355),(1452,1139540462862344349),(1453,1139531664957087853),(1454,12953559227),(1455,8929070911221921120426),(1460,972895730300797011),(1461,132504104632497),(1462,16711606452),(1463,1139547611097555113),(1466,1085498363892047953),(1467,1067475172176052429),(1468,9335174031209609765079),(1469,2974049),(1470,170436315242534),(1473,1121529911972421813),(1474,15772475506),(1475,76473708738656327737770163),(1476,139101174472872),(1478,1842034374364004401),(1481,121510599155912),(1482,13356496611058255355951),(1484,111829881547431942942285874),(1485,1121529913046376658),(1486,1121529913046393045),(1489,576527280341049432),(1490,13208332681419164295238),(1491,1089990971155439762),(1492,15200693644017212915800),(1493,9335169527061703000269),(1494,76473708765688922161774772),(1496,1135026962529230864),(1497,12618090910408166268950),(1498,12618090910408166268998),(1500,10470162465),(1502,130857521504425),(1503,1139544311153000629),(1504,238047958712342),(1505,72846562326917117336223944),(1508,8191327264457341853834),(1512,114852675792881974466011165),(1513,130853696299051),(1514,96768768688167),(1516,37783396483989687744757812),(1517,1966161),(1519,1747432393037717551),(1520,11806492703664504217632),(1521,1819489987075645487),(1522,102816485294234),(1523,986394433816969373),(1524,72846562340433964538658991),(1525,133605831155925),(1527,1094503917571219669),(1529,8781704123664878059658),(1530,1085498363825406097),(1531,8781695141208057569449),(1532,9335147007963584495797),(1534,1094478076094881962),(1535,8670987650769452613770),(1536,1094478076094660755),(1537,76472675500278829288685715),(1538,1121529913046163637),(1540,1040428282691272873),(1541,103366643761299),(1542,8043627195683594010770),(1543,9335052420824927109274),(1544,1103514961828012178),(1547,8966135548799832473746),(1548,114852675792886373519163437),(1549,8486502191235264069766),(1550,1094498968963571890),(1551,1094498968963571893),(1552,73450582456316567458594962),(1553,132502963740842),(1555,8892267485169968095368),(1559,111829918476942290041921591),(1560,164380478373928),(1561,576487143736950822),(1562,1396179110363324454),(1566,13651396827605965365330),(1568,1089992620221554834),(1569,11585118260682304167978),(1570,74962293218737005958701264),(1571,824256600088977543),(1572,1135043461848514738),(1573,129205167063215),(1574,76171219011303095710113958),(1575,8781690634858845749382),(1576,1035945574924869696),(1577,8966189605742343676070),(1578,12550840490),(1579,995415378779332754),(1580,76473561178222231981219978),(1581,130853696299177),(1582,15973343401),(1583,76471457997153916479946886),(1587,1474727),(1588,1139543212648366256),(1589,1080995317913796655),(1590,1504261105521393734),(1591,73450730043779953600913542),(1592,968374537145409671),(1593,8670987648018593210506),(1594,138553096110173),(1597,16175194339),(1598,1139547611231781052),(1599,1139544862251368636),(1600,76473561182700542774075563),(1601,9335133471323024957615),(1602,1139513522210095274),(1603,1071953480082858119),(1605,8781708649256550097071),(1606,1071985916481233065),(1608,1139542662825083061),(1609,138548935262240),(1610,67103352950441142543122578),(1611,1071983716719779975),(1612,8781492451183923945618),(1613,788223404620783751),(1614,1071953480082710663),(1616,1139540462124204220),(1617,76171514199768713148104873),(1618,4362469408),(1620,193521630543904),(1622,65289410570967669760229521),(1623,1139531114798727325),(1624,1121528814205984944),(1625,11806479223652350337056),(1626,129204428857483),(1627,1441214007527989280),(1628,9298276039463032750258),(1629,73146875099735434166681735),(1630,13208386729564038815782),(1632,85771571306524),(1633,16175055023),(1635,1071957328709157039),(1636,8781704123664945242247),(1639,4612194984015327363104),(1641,74962256325246109491724454),(1643,9335137998015013798062),(1648,981870491076845706),(1649,819740354534367366),(1650,106115557187752),(1651,103366643605651),(1653,72846562340433964538658987),(1654,9298276039463032807607),(1655,106113677795356),(1656,102816619585704),(1657,9298249016208954138736),(1659,13872528070710125273191),(1661,1089995916138832007),(1662,1099011914909573335),(1663,1094495120471548039),(1664,8191345281055143190685),(1665,98966315344009),(1666,7674656279363862077585),(1667,1094478076094898346),(1670,76473708779200820958544060),(1672,118209782145048),(1673,1878064824006230066),(1675,999919527893614667),(1676,16309346410),(1678,15503081578),(1679,62476251402708055010567876863376916520),(1680,1396179110363324438),(1681,124807120543914),(1682,2039991),(1683,1139513522210095258),(1684,1040454121281675399),(1685,842273747578863766),(1686,1693419987324821569),(1688,8486484121854260568154),(1690,1139516821147631786),(1691,1139544861982597307),(1693,106113677893679),(1694,66526628151328),(1695,66526627758105),(1699,66498447197151379519078544),(1700,66526359715872),(1702,1585333595462565913),(1703,1630433370859986986),(1704,1085495069049110694),(1709,96718788444595699669393440),(1710,11437247068317056942099),(1712,109412398870107956040917039),(1715,74962256325246109491724327),(1716,6936696433977169379421),(1717,222659493994568),(1719,747805852612901954708832616486),(1721,98967926202513),(1722,224308761436232),(1724,37783396502000237560561704),(1725,15053088161831360036940),(1727,74962256325246109491781798),(1731,10201079841),(1732,1914089222441812010),(1733,8892402627796157391024),(1735,68723839295520),(1736,70376328200224),(1737,4612203994514123972650),(1738,770184260119650354),(1739,15053083660431359901748),(1740,8966135553199758000274),(1742,1071983716719780009),(1743,576529477149130781),(1744,9335137998015349260457),(1745,34155253821948813988233265),(1746,66524815949856),(1749,7674750854955835531409),(1750,35738154827808),(1751,1139547611231649980),(1752,4722884429816101527578),(1753,202326045237352),(1754,16174669993),(1755,544997684231274521),(1756,1693419988130340967),(1757,576510785451458589),(1759,8892402621749917253808),(1760,1396146124410445865),(1762,8195009592078595304595239553302568),(1763,950361788171845811),(1764,1139544311153205436),(1765,1139543212648169648),(1767,11585037196439035723823),(1768,16980476085),(1770,9335137999664952344752),(1772,1094478076094881946),(1773,1085494517279621265),(1774,508942496047685664),(1775,4722911480553876881456),(1776,4722884455657577725994),(1777,76169411036728537166061717),(1779,1135043460169924701),(1780,871585959134110364018242748448),(1783,1499289),(1784,12282298521),(1785,842269349062525062),(1786,130853696225326),(1787,15972311079),(1788,2039961),(1789,13208332681419566800943),(1792,576496489585704977),(1793,4929207425354548001194448855941256),(1794,76473745663672971553325268),(1795,104575478007451486366416919),(1796,1139547611231617204),(1797,1139543211641512124),(1798,9335137985368885264541),(1799,1080990361923018823),(1801,38689869460746877603864623),(1802,16980582512),(1805,8892402614602017669289),(1807,1499200),(1811,4722848401019082498074),(1814,7674768860558251925640),(1816,119857237680263),(1818,4612104892779514535976),(1821,66498483964537087903039633),(1822,76472675473257231524511897),(1823,720655664368648241),(1824,7674566196924947456136),(1825,1117015313335664729),(1826,1657395039200673840),(1827,106394770402125176441339936),(1829,103916399558813),(1831,1135039057962442833),(1832,1116961433171787801),(1833,106394622792095409355063328),(1836,10201727009),(1838,16106881112),(1839,1085473625686122641),(1840,9298276039463033053394),(1843,1117012018358452376),(1844,9298276038914215903320),(1845,1585337445162614816),(1852,76171219038350535688724649),(1854,12886147105),(1855,1116961434782892092),(1856,4722929496602325114972),(1857,114852565094406983399596061),(1859,122607359090854),(1860,131407546204387),(1861,15435751495),(1865,15503966254),(1866,74962256293718160435437736),(1868,9298240006267967332527),(1870,1135024762164027481),(1871,8966117539901095993546),(1874,76171477315288311585497263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569185 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37bc0b280dd0509 0x259c68380b9130a 0xedc00c801d05a6 0x98400d80170052) (w 0x5e00d8d250036 0x1eca00cc6eb0821 0x17844c8401b874e 0xa60258118803b)) (q (w 0x15e22184470d95 0x164a035c8dd0f61 0x1bec39684c306d6 0x121c26140ad873a) (w 0x120c4ad40dd871e 0x43624682ec8213 0x2f600180070179 0x289a08ac5791369))) (q (q (w 0x1c2097c6430872 0x1a209fc0d1107e 0x1c20b3c121019a 0x5a60268119019a) (w 0xa4a111c57f1919 0x1914476422f833a 0x3b404483588467 0x9962c084fc84bb)) (q (w 0x200a084c2a70211 0x198c20842678b9a 0x13ec105830304ae 0xa161dd846884fb) (w 0xa460fb82030f91 0x1ec216ec0930f89 0xdbc1ab42ef83ee 0xd1662a8b5e863f)))) (q (q (q (w 0x28941a5c9dd0c15 0xd5e35c83da86ab 0x16921aecc5b0291 0x2dbc26c43698a3e) (w 0x14844708579142e 0xdee2b38ca086df 0xdb62a3836d1465 0xdf6510832b09e5)) (q (w 0x104a1d3c6351afd 0x22bc43e43b78dd6 0x93c12185c487b7 0xf8e1658ae4849f) (w 0xfbe43b822719f5 0x1d821fec02500dd 0x9453b440192ee 0x145c2bc85a4889f))) (q (q (w 0x1341d1807088c3 0x119604b811880e3 0x1f043dd88b70f7d 0x27aa246c79b0f6a) (w 0x1cca255c5530c76 0x23c11a44ad872e 0x12f63248a4c8963 0x13960aa887f04a9)) (q (w 0x195a274c0770cad 0x122c23344ef8476 0xb4439a862889fb 0x14166e88b4885a3) (w 0x367228ac1810e4d 0x1b7443e451b8af6 0x24442b38a368a3b 0x100228fcdd118aa))))) (q (q (q (q (w 0x2341ee44018686 0x29a21eec3f508e2 0x89c2bb8c7b1556 0x11c650787f887eb) (w 0x14a621984370d95 0x26fa295c51d0e95 0xbc22a2c6b70e8a 0x18f46cf454b9226)) (q (w 0x36606c84fc8ab3 0x1d420bcc94102f1 0x22bc4f344fd855e 0x22bc53187b68ac3) (w 0x16562e685b28b07 0x72a149c2170525 0x14f462c459983ce 0x18641f885d88b3b))) (q (q (w 0x216c3a782af09fa 0x3b452583588b7f 0x4d465645c7800e 0x372c0c6889c8bb3) (w 0x178e07181168bc3 0x322a2f8c83f1b7d 0x132c59845f38afe 0x18161a18aa48c07)) (q (w 0xdb2236c46d0969 0x1f1a305c6351202 0x18663df87c11522 0x1b3a311c1e712bd) (w 0x1f043db87c705ee 0x48c0338aea8c4b 0x23d468985608c53 0x5a327c7c30f7a)))) (q (q (q (w 0x1b5a331c63515da 0x1a1e4c785c108d6 0x18d41c685a317b5 0x1cec43280d68d1f) (w 0x1a463b0875f11fe 0x1a7e09188391cb1 0x1042042c1850109 0x1ad621d86af8146)) (q (w 0x1ffa35cc22d1a55 0x22bc3fd87f90c06 0x146e0fb851a8c07 0x1692362c5eb0a75) (w 0x10e426046cf8af6 0xbf41e48c0e8db3 0x1b3e29086ce8dc7 0x2c12374cb2d13b5))) (q (q (w 0x98445746ff85a6 0x1c162598e9e8e07 0x314a38fc5df0b81 0x15ec1fa47218afa) (w 0x1a1e331868687eb 0x39e222cc63d08b1 0x127c5d547278af2 0x1cc631f8b52893f)) (q (w 0x325a39ac6491ab5 0x191c735474b8b02 0x1d4e2c08bf68ea3 0x238a00ac6430029) (w 0x191c056476785f6 0x976003825c815b 0x24b2333c63b0ccd 0x192c35e4769811e)))))) (q (q (q (q (q (w 0x18ee31d8e808d7b 0x19823b6c63d13e1 0x19046ef46498c92 0xc617e80308cc3) (w 0x183a0b4c13502d1 0x192c2c6460f8c8e 0x8ae09a822a8b1b 0x260a3bcc64312dd)) (q (w 0x192c08646458c8a 0x190e3218690821b 0x1b8a00ac5f90029 0x19045d1464b8966) (w 0x1a862bb86a08d23 0x13f231cc6391561 0x191c6c844fd8c7e 0xc61d280308c7f))) (q (q (w 0x8aa1d2c5790bf9 0x12243aa422b81d2 0x190e2fc86428bfb 0x191e65889050229) (w 0xa7c4ac83dd0b89 0x9c01143dd859a 0x1b8e0ee8514804f 0x1d56026885501a1)) (q (w 0x2efa3bdc2b71831 0x34c6b4477f85ae 0xc7a3c3c46908c6 0xbdc42f431f88e6) (w 0x23944f087c488e7 0x1e566548e150f23 0x1ed44ac8aaf0f6d 0x177c6d782a70d52)))) (q (q (q (w 0x1c1c360879b0916 0x1aa4472885a8d53 0x1e6c24587950df6 0x29ec3db46a98f76) (w 0x1f1c72886b30f2b 0x1e6c09386630d52 0x1aa63c184b30f76 0x1f84359c5b10291)) (q (w 0x58c0d688db0736 0x108c42982650012 0xf5c20e83cb0b86 0x18d433189a509a6) (w 0x18d40fb8d9c835b 0xe6e2ba8a3284cb 0x15a41b684350b45 0x28cc56a857486db))) (q (q (w 0x108e31a82ff0966 0x1f1c17b89fb0f69 0x70c70f81e50f06 0x29443d844358966) (w 0x154456a822d086a 0x28cc211814914a6 0x10d6259863505fe 0x15d6091811b0249)) (q (w 0x1e0c3dd8e510f8d 0x15d614d85750f47 0x18d45ff89290541 0xbc409187a28f4b) (w 0x7943d285750402 0x10aa2bac1490446 0x2ffc001831b0176 0x88c0f28575052a))))) (q (q (q (q (w 0x108c0a48435182e 0x198c25983150ed2 0x294c56a8beb05fa 0xf2c2e08403173a) (w 0x20ec48d8798862b 0x1e3448d881a8807 0x8415c44238912 0x1a0221ac0b30856)) (q (w 0x5e60d4863502f2 0x18d40f284350012 0x108c30d44358ed2 0x15d62018609054e) (w 0x216c3a284230805 0xe343a644038c12 0x39f2211c4c31ca6 0x100c21181230502))) (q (q (w 0x1d143a784350aea 0x18d460b885b0df6 0x172c5ce860905fe 0x12cc18a83cb0b82) (w 0xbf4529876915aa 0x390c42e440397d6 0x12243c0885c886b 0x1bec2118de7086a)) (q (w 0x182431a8e7d10b6 0x840018bf28847 0x79405a842b0636 0x100c130822d0846) (w 0x2fac17f82fd0c6a 0x17042e58a53173a 0x2b5425983150796 0x3d401e812085fb)))) (q (q (q (w 0xb7c08d403d81f2 0xc5650a814881eb 0x112442e42fd85fa 0x1f1c45687b68807) (w 0x39f2211c7bb0f6a 0x2ef40a4443584ee 0xdfc1b985468aeb 0x244c1ae43738c6a)) (q (w 0x244c2a646098c6a 0xe6c1b9860b031e 0x18243d886350966 0xc429d43738292) (w 0xc045a283130063 0xdb40a482fd0f62 0xe6e25983730c6a 0x8c61eb82310b91))) (q (q (w 0x28b418984150061 0x8c4004839b0602 0x52417e8bff0362 0x1ec4259863506da) (w 0x107401841b186e6 0x9ac5168031882a 0x52417e83010f62 0x18d41b984b306da)) (q (w 0xc0401887b08737 0x12cc1b6814905fa 0x2262304c63506e6 0x28b45a2842b0312) (w 0x148c1cd80bb0c12 0x6c400180070602 0x52418a82fd03ca 0x12cc1b9863506da))))))) (q (q (q (q (q (q (w 0x6c40fb8c5a8363 0x6c631a83730292 0xdce31a81891211 0x331c3d88e7d0c49) (w 0x624130863504d2 0x5240d884b306e6 0xe6e0eb81e486e7 0x27e04f80830665)) (q (w 0x1eec17b888f00c5 0x182631a82b88667 0x4a4029460b83ca 0xccc3b5897500fa) (w 0x1efc3dd82f708e6 0x1b3c1ca40538c7a 0x5245d8877503ee 0x18f4029838d0732))) (q (q (w 0x2522029c7bf0f8e 0x3ec329407d8c6a 0xccc02e805b0dde 0x18f425982f70d52) (w 0x25243d881298f8e 0x6c43058149050e 0x219c23943958c6a 0x4a43d880531682)) (q (w 0x6c417e83951cb2 0x319c30582870966 0x18d41cd843480a7 0x204a094cc670312) (w 0xadc15988691392 0x124c2a984ab0fce 0x32a44558489091e 0x21f442d88a90e5a)))) (q (q (q (w 0x4a43e0817b0f8e 0x4a65a084b30292 0x52431a82911945 0x247c2e585f70252) (w 0xbf40d8837300a6 0x31740f24053862a 0x18d416e891b0f06 0x524472875f109a)) (q (w 0x4a6029891f0bbe 0x18d42d186c50f61 0xc0401881488363 0x15b43d886210b82) (w 0xbf431a8cc70362 0x17ac70d403180a6 0x52429d86350602 0x331c3d881b10ada))) (q (q (w 0x4a402982fd0c6a 0x4a414881488253 0x5240c480308253 0x4a42e5891f0c56) (w 0x3772018c0530cc6 0x2abc3c941299cfa 0x387c31986c10252 0x1eda094c2610e06)) (q (w 0x7d40ed8e590eb2 0x18d409487b1198e 0x1ed2094c2610e06 0x1c743dd87bf128e) (w 0x1aa20d8c2610ac2 0x331c0fa8141166e 0x18b42a881b10f62 0x198c31a8129054e))))) (q (q (q (q (w 0x98401884b300a6 0x27e17e8269013e 0x4a6091811d13b5 0x1f1204fc09f0291) (w 0x1f040a0c7bd19ee 0xc543af884d0b96 0x247c2ef88fb0363 0xc60188053013e)) (q (w 0x27e3af884d0281 0x247a148c5010f79 0x1a820d8c8fb0362 0x210431f436d86da) (w 0x1d1c3c143739042 0x39f41b987c117b6 0x52413487c504c2 0x6c431a84b306da))) (q (q (w 0x14c018836d062a 0x11ba0d8c6350966 0x14c01881b116da 0x52420a89908063) (w 0x6c602985df0e3e 0x1aa41cac94103c9 0x170c31582d3052a 0xc402986630c6a)) (q (w 0x9e0b080268737 0x18d44a081a90012 0x107420f80310462 0x36dc3fe443583ca) (w 0x182e3fc88010f12 0x240c2818f0045 0x10d435482d311a2 0x107c018823100a6)))) (q (q (q (w 0xe6e1cd85bd083a 0x15b42f5832b0751 0x9fa1d4c59f0b4a 0xae41bb81e514de) (w 0x107631a832b0602 0x29bc14a839504fd 0x1e921cac6350c5a 0xc6c17d8571035e)) (q (w 0x10742a644358006 0x26640d882fd0cc6 0x14c31a82b90f62 0xc4c180837f0062) (w 0x18d41d484351116 0x1724259831505fa 0x170402986210062 0x107669d8ce08753))) (q (q (w 0xcec1d580650d51 0xa840d9856b0602 0x14c17e8663083a 0xa043d880310966) (w 0x1692032c1b104fe 0x1ec4032827f8d8a 0xbf431a80b3193a 0x14c31080311332)) (q (w 0x241d4842b0b82 0x2ea032c0310462 0x194001868103ca 0x63c1ca83a90856) (w 0x198c0c481850322 0x17240d8823100a6 0x196018839b1332 0xe6e2e4888b0061)))))) (q (q (q (q (q (w 0xea63c784e50f09 0xea40e084030fbd 0x18841ca41c1915e 0x10542e489990b82) (w 0x14c01881b100ca 0x38c40bc43958cc6 0x10541cd40f381e6 0xe6e31f883282f3)) (q (w 0x106c013c02702f1 0x3cc15081a90832 0x8c403284151332 0xc41ca84b3062a) (w 0x3cc58a802681e7 0xe5403284190836 0x7dc47e40278062 0x9c22d82fb0ae2))) (q (q (w 0xc417e86350446 0xe5431680650362 0x8a013c66300a6 0x15c43d289fd030a) (w 0x106c259863511fa 0xe5431680310832 0x10542e4866300a6 0x79422d833905f6)) (q (w 0x1940d882fd004e 0x15c470187a481e7 0x8040e041798306 0xbec19c80f302f2) (w 0x9c0f287b108b6 0x82c2e583950c5a 0x10642e485c11332 0x198c03284150836)))) (q (q (q (w 0x12cc029831505fa 0x9e0a481b10062 0xc6431872b1c85 0x108a029cb7b1951) (w 0x2f6c239406597b6 0x1f14224823281e7 0x5e673e87b70f06 0x76c0d8c5510d1d)) (q (w 0x70654a84fd10be 0x1f1c17b87b50f6e 0x1f0435187c48447 0x346415785fd15f6) (w 0xbdc3da87b70f06 0xbf673e87bb0f8e 0xc563e081ef0ed5 0x18d464343398f6e))) (q (q (w 0x1f40a4439583ea 0x18fa1d4c149030a 0x215453943ab8862 0x7220ac02d0807) (w 0x1404324401d8896 0x2d4220dc7b70f8a 0x177c514801d0a4a 0x7bc239841b083b)) (q (w 0x1ef43b58bdb0f82 0x52433184b30f6e 0x2bac01384d3115e 0x524331841c83df) (w 0x7be1d481ee883b 0x18d4743818717d1 0x9c0a481ef03ee 0x218c0188780830f))))) (q (q (q (q (w 0x79473e88af0063 0x19121d4cc6903df 0x1dbc3be877702aa 0x1edc17480590d76) (w 0x1782211ce7d115e 0xa9c2f284230bd6 0x148c0f78193126a 0x52433183a909fe)) (q (w 0x1ec40f2802709a6 0x59445e41ef830e 0xb7c29f89871172 0x644634859f05c2) (w 0x5960a480270c6a 0x39f44578c690061 0x148c0c9803085c3 0x5240f7816505c2))) (q (q (w 0x39f401384d3115e 0x524089818703ca 0x9fa018c1870f62 0x61c3d8863513b2) (w 0xc40a4801d0a42 0x12cc73e87a28063 0x17840c381e50a42 0x5960a48031071a)) (q (w 0xe340b281130b49 0x1ec40a486350062 0x12cc0794031830e 0x106a089ce7d115e) (w 0x1ef45ed87c103ce 0x44c20e8e7d0c16 0x7943d8802709a6 0x2a92018c031030e)))) (q (q (q (w 0x34643da8343033a 0x22bc26481138f76 0x12cc018802709aa 0x59462e87b082cb) (w 0x1f20b2c1490c6a 0x181468c407d82c6 0x58c30441878f76 0x9c01884d50292)) (q (w 0x1894169810c8327 0x12cc0f383970d52 0x1ec43e087b71cfa 0xc40b2819303ca) (w 0x2a0c2f285ea821b 0x80c35488190b4a 0x145c33186350a76 0x43413287b103ca))) (q (q (w 0x524018802709aa 0x64e2dd8a6882cb 0x741b784750769 0x794331863502f2) (w 0x13540a4810d04ca 0x59417e8031004e 0x9940f284b30c6a 0xc401384d5021a)) (q (w 0xb340c9401d8292 0x2394089403192b2 0x206413287b10062 0x132433184b309aa) (w 0x9c0a482770402 0xb641bd4027803a 0xc610085e114c2 0xa9c0c8874f0d61)))))))) (q (q (q (q (q (q (q (w 0xbdc09182f110b6 0x1aa401887a30f8e 0x9c10084b311ca 0x7431a814904ee) (w 0x9e00e814904ea 0x1aa2018c8cd0039 0x112431f410d85b2 0x44e3e087830f8a)) (q (w 0x9846d782810246 0x9c00e8663021a 0x11243e2410d8062 0x1e0c17b82771542) (w 0xc401384b30f82 0x760a4810d003a 0x1bcc09080250ea9 0x26c0f28663059e))) (q (q (w 0x1f1a013c135003a 0xc600e8663128a 0x7401885e70f8d 0x436126801c8063) (w 0x1e0c34f84491cb9 0x18343e282f70f46 0x74259803104e2 0xc4137801c8063)) (q (w 0x12cc30680648063 0x7f40ed803113b6 0x198c081416583ca 0x2cf46544179803a) (w 0x31d43d788350fe6 0x12cc0b281791006 0x7f401889db115e 0x179c032416583ca)))) (q (q (q (w 0x276c00e84b302ca 0x7940fe81db0062 0xf5c1248c0c80cb 0x194113810d0b8a) (w 0x1dc2032c01d0966 0xe646608773108a 0xc44ed88af10be 0x3032086c4b318ea)) (q (w 0x5e42e2810d07ae 0x19412682490482 0x19600e84b303b6 0x61a048c0af0121) (w 0x22bc26a81d5032a 0x14fc47c80f2821b 0x51c31a81ad03aa 0xc44ed88af003a))) (q (q (w 0x12cc0bc806503ca 0xc42598635021a 0x74276806503ca 0x19426484ec80cb) (w 0x19600e8273003a 0x3ce3e381c10f69 0x19600e824d00c9 0x23bc3cf82c30fe5)) (q (w 0x19603286a8821b 0x46a0b2c5e71375 0xbdc079403d807a 0xf4091822281e7) (w 0x89c12282430452 0x59401888af0966 0x5e6331801d00ca 0x61e5c183af133d))))) (q (q (q (q (w 0x15840d586f100c5 0x34c0c387a303ca 0x3cc167829f053a 0x22bc3dd87b705ee) (w 0x194331816502f2 0x3ce259801d0062 0x740bc824d0b89 0x9c124803c82f3)) (q (w 0x26c0bc841f07ae 0x3cc0918aeb1cfa 0x198c259803100ca 0x3104240401d803a) (w 0xc0c00c402788fa 0x218a018c6a50033 0x20fc5e14065825a 0x15fc3d840f387f6))) (q (q (w 0x5e61cb87fc825b 0x11ea0c3c27515d5 0x28041a984291516 0x64e00e870507a6) (w 0x10320d6c3610715 0xe4c6ba41c19d16 0x1ee20f7c4c1098a 0x88e218843919fe)) (q (w 0x4920c3c1871cb1 0x39f2092c2cd05a6 0x49609181250412 0x300c068883f00dd) (w 0x9fe169809719ce 0x31fc2e5827b013d 0x32642bd85810f82 0x276c1698c4b04fe)))) (q (q (q (w 0x4940168d73115e 0x27e09288a30246 0x12e45c68d7b10d9 0x1adc4ad82e70926) (w 0x216c2eb85d51192 0x22bc3df84ab0ac2 0x74a092c7c10f6e 0x1f1462681251106)) (q (w 0x70c13d81850322 0x316a092c7c7050e 0xb9439941d39ae6 0x1f043db87c7024a) (w 0x1bc1c681d30af6 0xb404f8c4b0f7e 0x27e0918d7304ea 0x49609182f11cf9))) (q (q (w 0x74e73e82cb024d 0x27ba170cd790a65 0xbf63dc801b087e 0x39f2092c1d30249) (w 0xbc2092c12503f2 0x74e0fc827519ca 0x27e0928147013d 0x48c09281d313b5)) (q (w 0x241f787e083f3 0x302c0fe8d73053a 0x220c2bf8c4b162e 0xcca1b0c2870386) (w 0x74c45780d301d6 0xd8409281231222 0x52404f81f91c96 0x392c64841d3813e)))))) (q (q (q (q (q (w 0x70c4418c548667 0xcce0fe8333050e 0x3021b0cc4b1921 0x98c1fe827f1632) (w 0x17c42f5802f0bb2 0x15ec04d84a51546 0x242f583fc84ff 0x9fc5418c030bde)) (q (w 0x2c5404d833306c2 0x7e40e981491c96 0x27e0918125013e 0x1d62092c2fd0f05) (w 0x3cc5a641d3862a 0xbc2079c5130af2 0x132c50741f996d6 0x92c068427f8612))) (q (q (w 0xbf62ef89908497 0x1182199c43f0a89 0xb6414042018402 0x19c3e4436184c2) (w 0x22bc0e987b686df 0x201413f881283a7 0x40a1bdc81b102a 0x257400b4103849a)) (q (w 0x1400e8c6e8753 0xf5e2d485f4876b 0x103a1f7c0a51ab9 0x106e37280f70a0e) (w 0xd7e1af83670a61 0xd9e65883770229 0xbf66d782fd1351 0x372220ec4d30195)))) (q (q (q (w 0x1c9c0a4441f894a 0x10d631e89f48847 0x15dc2b38a990d41 0x116e1648dd88897) (w 0x4ba164c2c917f9 0xe6403244618912 0x11d624b852e80cb 0x18e20a0c91d0281)) (q (w 0x19843de44c18912 0x13963e087c503ce 0x32ea276c6eb081d 0x22435c4513800a) (w 0x8b44cc8d99011a 0x123c2208aa08113 0x148e7308a008a43 0x334a292c16f1afd))) (q (q (w 0x185a27ac4f50322 0x1b2c2ea885d07da 0x1d3c35b82e714b6 0x1cb42c8850910b6) (w 0x161c31c452f90b6 0x12fe42d86fb097e 0xf0a2a2c99b0f59 0x1e74397825700f2)) (q (w 0x1e8432e82610476 0x12ac3998a5b037a 0x1a9c39d86f7099a 0x33dc28586330ebe) (w 0x1b7c42d87450bfe 0x35d46b5869b0e16 0x151421c8445096e 0x19044aa848f0926))))) (q (q (q (q (w 0xf0e3d685cd0c1a 0x142c5ec823b1b89 0x173432085ff19ee 0x1cec2ae86c90abe) (w 0x19043af89e90c72 0x216c3a285cd0c76 0x1eb43208441088a 0x12fc5d445458786)) (q (w 0x19041e1854510b6 0x1f021e1c7ad0b9a 0x18da25fc7c71312 0xb2426b4545803a) (w 0x312c0fd88cb0fc2 0x16fa2a6c1ab0afe 0x341a2afcb8d0e82 0xb2c72f459185a6))) (q (q (w 0x16fe0758a388b3f 0x1b2a2f0c4a31a01 0x267443184850726 0x21f445480dd00ae) (w 0x17be0f08a6281bb 0x15622fac57b17e9 0x10fc35745fd872e 0x139e27389348c0b)) (q (w 0x1692304cca10b45 0x904460437d86fa 0x185e0958dba8c17 0x186e0b5816d0029) (w 0x18da21fc43f0465 0x18442d946219d4a 0x6600c887c8c4b 0x65423e81090541)))) (q (q (q (w 0x154c4d98533067a 0x84c1dc85b68213 0x1c8c392864d0d8e 0x6042c485650e52) (w 0xc8c01c8011037e 0x1d843898cbd1866 0x2a941b189e70e72 0xf4c45f42138996)) (q (w 0x173425543b98f86 0x15962bd87b08957 0x1d5a28ec51d18d9 0x12e4703463b8996) (w 0xe2c25d84668c7b 0x118c02e833e8717 0xcfe21b84330972 0x118e24284870d35))) (q (q (w 0xcfc20980750c79 0x1f0a19fc3091646 0x154427e446f88de 0x190660e87c28c7b) (w 0x31fa322c4311541 0x179c1ee46499a1a 0x2140c2829b0292 0x2160ea854503ae)) (q (w 0x1f143de88fb0249 0x31fc2ef88a304c2 0x16042bd8c4b059a 0x179c6404085810a) (w 0x7ec0f981490592 0x1f12042c2cd010a 0x7ec64142c99a92 0x40a0f9c1f30292))))))) (q (q (q (q (q (q (w 0x330c1ae891108da 0xd140d586490af6 0xb3413081f314f6 0x89c1ee4085810a) (w 0x98400d41038bce 0x10445e086ec83e7 0x1ec43de81550612 0x2143dc8a7b0eba)) (q (w 0x7ce13087b303e6 0x29a2113c2610f65 0x9f62bc8da104fa 0x16ec12b803109f1) (w 0x29a463f86490416 0x14fc00c84f68063 0x15f439083450a0a 0x64413e88fb0062))) (q (q (w 0x98416681ff030a 0x131420d86fa8033 0x23ec3e28bdb10ae 0x640a481030f86) (w 0x89c091875d0036 0x1ee40428a7b03e6 0x640a4851f04c2 0x2143dc875d0036)) (q (w 0x89c0f9826114f6 0x6604287b10a76 0xbc40ed8c330f61 0x6240f988fb1ace) (w 0x6cc29f851f032a 0x10c2ce82f1010a 0x9346e88c551222 0x6453d82610502)))) (q (q (q (w 0x182200cc8a3059a 0x2392018c2fb0ada 0x1f0a042c8af14f6 0x17243e141039892) (w 0x7ce36687ba830b 0xebc26485af0309 0x9f62f388e6844f 0x1f0a1aec3af09d9)) (q (w 0x21431943dd913e 0x1b1c5d2851c8823 0x68c4ea868b061a 0x1d7c3888343154a) (w 0xed43e1430d810a 0x1fec25587fc876b 0xc542c1441b9006 0x142443643158f6e))) (q (q (w 0x361c3c4446d810a 0x13e604f8aea89ef 0x522282cd73198d 0x1ed20c3c86b030e) (w 0x147e3db87c70df2 0x21d22a2c0851519 0xf0c3d54583810a 0x167657b88288787)) (q (w 0x2692238c4710ff9 0x24f22d7cacd0bd2 0x1f122ddc0850892 0xf4c3e145c98f16) (w 0x8a611487c287a7 0x1f0a2f3c5e70f85 0x17043e145c38b86 0x17162e287c28b83))))) (q (q (q (q (w 0x1f0a269c4d30f85 0x16a426c45e99116 0x16e62dc87c289b3 0xb9a176c08505d9) (w 0x16a411a42e7810a 0xf862d483e0846b 0x1f0a262c0850989 0x17943e145df8bbe)) (q (w 0x180604286008bcb 0x1f0a2ffc0850bfd 0xf3c3e143cb8796 0xf7e2d483de879f) (w 0x1f0a1ecc3d90f85 0x2142c945bd8b7a 0x163e042858e8b27 0x130a304c0850c39))) (q (q (w 0x8b43e144c3810a 0xba604282e8845b 0x24da26bc5a909ad 0x2144dc461d8b52) (w 0x194e042899c8c67 0x1f0a330c0851399 0x26143e146639452 0x1a2e04286c28d03)) (q (w 0x2aea34fc5a91285 0x2b543e146a38b52 0x1aa6042885a8d4b 0x1d7a357c08510b9) (w 0x2144f346b1810a 0x1aee042887c8d73 0x1f0a361c0850ec1 0x126c3e146c5931e)))) (q (q (q (w 0x1b1e56887c28937 0x1f0a366c5a91655 0x16a458d46cf96f2 0x1b5e36b87c28dbf) (w 0x2eaa372c0850ec5 0x2fbc3e146ed8b52 0x1bde0428be08de7 0x1f0a381cb550f85)) (q (w 0x307c3e147219842 0x2fe05f87c28e47 0x1f0a392c08510c5 0x16a45854747980a) (w 0x1d562d48b4a8e9b 0x1f0a369c0850da5 0x2144b547579802 0x1d7e46c87c28eb3))) (q (q (w 0x1f0a0a1c0850285 0x32e43e1476199da 0x1da667f87c28ec7 0x217a3b7ccfd0f85) (w 0x16a46794771810a 0x1dde4e287c28eeb 0x1f0a3becd070f85 0x16a45a4478598fa)) (q (w 0x1e2e2d48bac8f13 0x1f0a3c6c0851469 0x2144a7478f932e 0x1e766d787c28f33) (w 0x36ea3cfc08515b1 0x2146f047a1810a 0x1f360428c328f4b 0x2d7a3ebc0851c25)))))) (q (q (q (q (q (w 0x2cd43e147d98b52 0x1f9e0428db08fb7 0x39a23f5cbf90f85 0x26943e147ef8b52) (w 0x1fce0428de88fe3 0x21b206bc5a901ad 0x2145e847ff810a 0x201e0428e00900b)) (q (w 0x127a0a7c085029d 0x16a41f9449f8b52 0x202641587c287e7 0x1f0a065c0cb0f85) (w 0x13743e14017802e 0x1c1638287c289bb 0x1f0a088c1110f85 0x2144cf47d38fa6))) (q (q (w 0x1bbe04286ee902b 0x1f0a40cc0851501 0x16a4597481d930e 0xd162d483449047) (w 0x1f0a1abc5a906ad 0x1c7c3e1482b9c0a 0x20de47087c28e3f 0xa4a41cc5a91821)) (q (w 0x2143b24293810a 0x210604289ee8ecb 0x1002421c0851549 0xfd43e14401810a) (w 0x93e12787c287eb 0x1b62295c0850a55 0x2144f646d9810a 0x1a1e34387c2908b)))) (q (q (q (w 0x2e9a301c5a90c05 0x16a432748478b52 0x16d604285b48c9f 0x1f0a3bdc0850ef5) (w 0x16a432148499736 0x9e2d480268c87 0x1f0a17ec2fd0f85 0x64c3e1484b9c12)) (q (w 0xea61d487c28327 0x1f0a3bfc77f0f85 0x278c3e1416582ca 0x4960428124909f) (w 0x2ad2117c085045d 0x743e14853810a 0x7be04281ee803b 0x11ca111c2230f85))) (q (q (w 0x8c43e14473810a 0x216e0428e448463 0x17ba20fc41f0f85 0x16443e145ef810a) (w 0x3ce2d480f28b23 0x389a22dc45b0f85 0x10743e1485d810a 0x37604280dc883b)) (q (w 0x502289c5a90a25 0x1cdc3e14141810a 0x14be042852e8e6f 0x1f0a258c5a90961) (w 0x21403245238a46 0x157e042855e80cb 0x185a044c0890f85 0x18843e14617810a))))) (q (q (q (q (w 0x217e04288868c43 0x1472109c0850425 0x16a43244085810a 0x9f613e87c28a3b) (w 0x1fb22d4c5af0f85 0x5dc3fb45af8ce2 0x37cc15046498ff2 0x1aa43a746718eae)) (q (w 0x1f0e1e983588eaf 0x10ac18d832f1b15 0x10ae2e685fe865f 0x3622430c2170cc1) (w 0x14ca431c6c30996 0x1b0c49f84011a62 0x21b635486b690cb 0x1ef43df88f30439))) (q (q (w 0x20407c811c90df 0x3e62808cbc8103 0x180a438c39f1b45 0x8ba3eac7d5042e) (w 0x172c357422f842e 0xbec73348758b8a 0x21ee00d884090ef 0x2e3243ec6a90df5)) (q (w 0x1b9c35846f78dee 0x15c2440cbb310ff 0x82c2e2437f86fe 0x220e26986868ae3) (w 0x24ba1b4c1fd06d1 0x5be292816f0992 0x4ba443c7130d85 0x133c421488b871a)))) (q (q (q (w 0x22661dd85b4911f 0x56e12b815b04a9 0x171212bc86b15d5 0x1bbc1d783bb0452) (w 0x120c6e885670c3e 0x100c3dc84a30f76 0x48c5758aa3005e 0x522114c4a71cfa)) (q (w 0x17ac0178229184e 0x48c5758e7d1546 0x2b040c34229894a 0x49a0c3c1230452) (w 0x61c114c9db1146 0x8a416c84f0830f 0xc4409844f18246 0x7c35380c104b2))) (q (q (w 0x2842cd833b0822 0x176c357401f9ba2 0xeec1d886c90e7e 0x8e409786ef071e) (w 0xc743dd860d155a 0x1ee4587843115d6 0x1b5a060ce7d08a2 0x13543de861f0dca)) (q (w 0x1ee40608ddb0b4e 0x10c45878451066e 0xb7425187bb0906 0x17ac25383011cfa) (w 0x3061148aeb094a 0x98c125801f0f65 0x1bc0fe8aad0f62 0x39f42f5802f0182))))))))) (q (q (q (q (q (q (q (q (w 0xc040c3812315d6 0x7e11484a5094e 0x7e00f88a309e1 0x3060c4824d0291) (w 0xb6409182f118fe 0x23341454131803e 0x8a621c8690830f 0x8a419bca7b0f89)) (q (w 0x1ef425180170f72 0x61a19dc7c1170a 0x48c3d8820904ae 0x55461a418785b2) (w 0x13c620886a70763 0xc4618886450d45 0x2f6c3c18d4d0f89 0x1ef418881e514f6))) (q (q (w 0x70c180848309e2 0xc463e086a90df6 0x19d415680550265 0xcfc29684cd0e16) (w 0x20641dd88510d2e 0x120c3da83110f72 0x1bac3dd80fb05c6 0x1ac439d86bb0dea)) (q (w 0x14fc29e84f480ab 0x21e46e8814b0f7a 0x6542a58a7b0396 0x15417881db068a) (w 0xcec0c384110d2a 0x1ecc00f81230262 0x129c25184a504c2 0x49c73e805585b2)))) (q (q (q (w 0x4c413789da8263 0x4c44ed82750292 0x1fe409587a6830f 0x32c043878e8397) (w 0x15c2065c7210c82 0xfc43ac42ad8b96 0x270c03643118766 0x20c11a433b87fa)) (q (w 0x20e14f811b048a 0x85c61a81d10519 0x9160b68e8683a3 0x1aea19fc3870e49) (w 0x106c40043b3876e 0x4343a48802876f 0x13c63ab895a894b 0x144a27ac4390b19))) (q (q (w 0x21c43b845138172 0x166e2418ca88ae3 0x1f1421c887f081d 0x11408c461f8f72) (w 0x4d401440418082 0x11674e883a8053 0x1f8a33ac85f1001 0xa32086c4a5021a)) (q (w 0x1044ed44a58c22 0x31472040418246 0x1f0425e87b68d2f 0x1b5e08287b68d47) (w 0x1b7a390c3e1002d 0x382a1a6c2ff069a 0x40a36fc2d9094e 0x40e31b8c7b0482))))) (q (q (q (q (w 0x40a39fc09b022d 0x1702081c2710dbe 0xebc1ee46df8b96 0x1984375820b081e) (w 0xba21eec0a30d76 0x78435b86cb14b6 0xf64127811a8e93 0x120c17e424f81ca)) (q (w 0x15643e347578862 0x18642c0829090d7 0x1ef2148c57b0f82 0x13fc28084c90ea6) (w 0x1f044d786190a66 0x1aa439687bf0f8e 0x65448486b90e3a 0x1cb40a4829103aa))) (q (q (w 0x1f4a148cc4b0d52 0x392c07581bd0956 0xbdc6b5879b028a 0x1de4284850b092e) (w 0x1efc3e389890e66 0x1f041488239028e 0x27c38b414797b6 0x108e13884228523)) (q (w 0x145c6048ceb0ea5 0xa9c19a45178af2 0x1c5e17682e903b6 0x1d820c3c4a3030d) (w 0x2d0c5a247539a46 0xbb23b0c5df05fa 0x2ca23adc6c10eb6 0x134c2be86c706ee)))) (q (q (q (w 0x14b44b888428d8f 0x1d8600b876090e3 0x12d244fc5eb0b45 0x63c1b748a5803a) (w 0x2db40a487530312 0x1644083810b059e 0xc0c5b441078efa 0x130a085c4e10b6e)) (q (w 0x17c4197418f871e 0x2661e68098865f 0x246a1b7c7910f05 0x194c3a28131123a) (w 0x1f143c185c90d52 0xfec19645918906 0x1d6c3d843fb8852 0x15c617285708ea7))) (q (q (w 0x6fc0f381e10e51 0x7600e8a12837f 0x1d6e02e805b0c99 0x37606e85ef0cb9) (w 0x1df64bd8db50291 0x24aa225c44b152d 0x179c3f84791835e 0x1cc43da45a98b52)) (q (w 0x6123f8c7b70f8e 0x241ec85c11396 0x18d4269852515c6 0x7940c48244830b) (w 0x22ae42f87c4848b 0x22b65dc84b30f72 0x37e445683990ed5 0xe6421d8724915b)))))) (q (q (q (q (q (w 0x2ee425987b90f06 0x10ec26248af915a 0x22be457876a916b 0x12dc23183210109) (w 0xdb6225836c8643 0x112e0a48cf11909 0x211225bc7190a19 0x94c209433f867e)) (q (w 0x132c41442538da6 0xd341e883008a1b 0x317a1a6cb3908f6 0xf46003800501c6) (w 0x207238cc0af0851 0xb044fb4107820e 0x1abc1568660903b 0x1cde2598736855b))) (q (q (w 0x315a422c2611135 0x98414047218e42 0x226e6b98c988503 0x1f0a292c5810a49) (w 0xcc403447c38966 0x21ae435879a8663 0x32a23dc3d308f5 0x221c65e48b78462)) (q (w 0x2b7456d8528910f 0x13b2205c0a50816 0x1abc33086bb0b5a 0x141c30044ed8146) (w 0x6861a381a08a0f 0xee146803b051d 0x1822294c399025d 0xcea2d6c38d1642)))) (q (q (q (w 0x2bac4ed8e7d0246 0x1bac4cd83c68677 0x10e423086bb0dba 0x6460c88c68878f) (w 0xf94037838d078d 0x6443e3827b0f8a 0x48c73e8aeb005a 0x1ee428d87bd03ee)) (q (w 0x3440598b328323 0x2740c8844d0806 0x276c73e802d00e2 0x1c60918aeb03ee) (w 0xb403885eb00dd 0x48c0fb8aeb1cfa 0x6462a8840080e3 0x1f3a1f2c21310c5))) (q (q (w 0x12e440c451b8a02 0x1e4c70786048973 0x1e4e4cd87c68c0b 0x2066241862d05ed) (w 0x1e0a45ccbdb0ee1 0x8140f287b70d3a 0xe645ed876b03fa 0x21f60ed887d0986)) (q (w 0x120c54280c10c55 0x1eec245879b05ee 0x2532060c4b310fa 0x1cb43cd8593114e) (w 0x1dc435484830916 0x21f630687c117b6 0x1c9445dc8a30b91 0x4ec2dd8782917b))))) (q (q (q (q (w 0x8040a4897b05ae 0x81c29884cb0f7a 0x372c3b585510f7e 0x22f41c683990d1e) (w 0xb7445286c3127e 0x1edc43e82d78126 0x30425987bb194a 0x22fe53d85c8917b)) (q (w 0x1e6c45382f1026e 0x2f6c31f87710916 0x1eec3db82d70f82 0x137c2d942d78c1a) (w 0x137e107825502b6 0x16d21e8c3d11135 0xaa4108828f08be 0x137c3d983d10f6a))) (q (q (w 0x1b2c3418b8d0472 0x172c2c7832908c6 0x199439d862b0aa2 0x121c40c872d0d4e) (w 0x1ac43cd8483090a 0x185c3b886a90822 0x1ec40f687bb0c7e 0x23743de428f83ce)) (q (w 0x117e153810487a3 0x1f045ed8339051e 0xb5c17188a50c6a 0xa3e25980c1117a) (w 0x1e0c2008bd303c9 0x37542dd87bf0aa2 0x41436082a70e2e 0xb7416b87bb0822)))) (q (q (q (w 0x12cc060828f0c6a 0x13f463987b4851f 0x1cac3478551196a 0x1eec45288dd09ae) (w 0xa3c3e384b305ee 0xb5e06082610f6e 0xf4419ccdf7110d 0xb5c3df890709fe)) (q (w 0xa3c06088a50c6a 0x8e406e42d78966 0x9ac13087b70292 0x7743c18d3f0f8a) (w 0x1eec16b87b103ca 0x1edc14784b305ee 0x12cc17b88b904c2 0x17cc3da40dd851e))) (q (q (w 0x150461a87bf0473 0x135c611817d0672 0x6f408a81f10f7a 0x10d430487c50ba6) (w 0x16942a884ff0c72 0x2f6c347874f0d4e 0x10441c683970732 0x1ecc31a872b0d52)) (q (w 0x2d14512417d8f62 0x5f445242d786ce 0x12cc17b80c10f76 0x37606e828f0f8e) (w 0x10d43db85cb1421 0x10c422185510e92 0x1e8c1c9838f0d1e 0x1cac32986a90f06))))))) (q (q (q (q (q (q (w 0x1eec06e81c303ca 0x1f1c25982f70182 0x32943ca40dd851e 0x6c469e40dd81ba) (w 0x3743e2417d8c72 0xa3c17b87c702fa 0x30625988a50182 0x3761c6811517b5)) (q (w 0xa7a0bec4830465 0x14137822502ae 0x178c026840282af 0x276c575802d012e) (w 0x48c0ab854b0292 0xe540a441578182 0x6c60f28aeb0012 0x18a2119c1230a96))) (q (q (w 0x2154011804d039a 0x98c12583450832 0x276c00480b3004a 0x2294119825704de) (w 0x79406081230966 0x228c4ed402382ae 0x7940608023162a 0x2cc012824a8047)) (q (w 0x15446e8851e82af 0x1aa435b872d0b26 0xe5c6b981db0046 0x228c57581fd0f82) (w 0xc020e6c0c103ca 0x21542ec824d080a 0xb5c73f4233811a 0xf341ff80af065e)))) (q (q (q (w 0x55c25482af0012 0x7c2f888310f8e 0x2bac09188a50c6a 0x1edc0e680230f6a) (w 0x12cc24180c11146 0x744172851e8497 0x2405785d91546 0x1adc353866502ae)) (q (w 0x2a8435484110862 0x18d4241824b0f82 0x8c3da8aeb0246 0x1edc4ed809b039a) (w 0x98c06087b31146 0x92e25988a503ca 0x46c02680af0465 0x26c1258081007a))) (q (q (w 0x276c01181230966 0x8ce06088a315d6 0x48c02684150291 0x8cc0d88aeb13b6) (w 0x4fa125c0c11146 0x25c0e680af1a06 0x8c125808115d6 0x8cc0d884b30246)) (q (w 0x8e06088a313b6 0xdd4017809d0601 0xcec31481170252 0x8c003804b12ca) (w 0x228c4ed8aeb039a 0x79406081230c6a 0xb404d81488047 0x48c4b286290232))))) (q (q (q (q (w 0x4a64ed8aeb0096 0x2bac0f282491ae5 0x6c606080231146 0x5240e882690f65) (w 0x79431a82d30f6a 0x229445189db054e 0x9240d880c10966 0x6c633286a70046)) (q (w 0x6c43e384891245 0xa9c20886a90e9e 0x12cc45280230f76 0x6c45a787c48363) (w 0x18aa011c0230492 0x16442e5891d114e 0x1f142e486af1336 0x39f40938a7b1b0e))) (q (q (w 0x12cc45280c10046 0x30649d86ae8047 0x266c3e388a70262 0xd82098c12705c6) (w 0x49c091805502ca 0x6c63e285c90262 0xfec3de86f309b9 0x1f940508175065a)) (q (w 0xf4c2e282ad0416 0x104435387b30046 0x353455f8bda82eb 0x1bec2e5817505ee) (w 0xa2c0d886a90d5e 0x17240988e590246 0x1ed20d8c2610f8a 0xee40ba81db028e)))) (q (q (q (w 0x184c17b8593170a 0x175c5ec87bd0906 0x148439686650b96 0x1abc3ff860f1542) (w 0x172401186a90822 0x1f1c5ed87c10f8a 0x8c6618174828f 0x16b46a6417584c2)) (q (w 0x172c27f817505ee 0x1ffc0a386fb0e9e 0xb540ff86a90d5e 0x6c415382d9114e) (w 0x49c3e285c90262 0x29ec13082e31cb2 0xf0c3d741318f06 0x9bc4668130828f))) (q (q (w 0xde403341318262 0xc4c487406f80de 0x5d602683010292 0x39f4098844f15d5) (w 0x4c473e41b18262 0x34404e8174839b 0x2cc575802502ae 0x4c409181b1039a)) (q (w 0x38b20bac13113b6 0x21544ed8aeb004a 0x39f40ba81310246 0x4c457541758262) (w 0x6c40128e7c8363 0x55c48940258262 0x2743b3830100de 0x39f401280b301a2)))))) (q (q (q (q (q (w 0x4c4575802313b6 0x13943db40d18246 0x1bc124891282af 0x34442a80250246) (w 0x960988aeb1cfa 0xd0c35d86f50f0d 0xebc1f086c70f7e 0x183c3de8317085e)) (q (w 0x18b468087c70f76 0x1f1421880b3000a 0x1f041bb887308a6 0x2bac22680230bd6) (w 0xde4091883f004a 0x3444ed817510aa 0x1e4a037c1311cfa 0x204382861d0c62))) (q (q (w 0x94090809b00de 0x1f14439837906ee 0x20fc229844d10aa 0x39f44ed80d10862) (w 0x4c4091800302ea 0x4c44ed88b1004b 0x1edc6ca804880df 0x4c457589db0096)) (q (w 0x9400487b5042e 0x2d444b80688093 0x48c01180490f66 0x39f459c802f0096) (w 0x3a403783a915d6 0x4c44ed80250012 0x2ce442a85d88093 0x128402480af012e)))) (q (q (q (w 0x2bac4ed8e7d00de 0x1ba43e340498262 0x276c01183d501ca 0x128c23e406f8262) (w 0x1bc00480e90f8e 0x276c01280230092 0x62403340498262 0x2741808149005e)) (q (w 0x12c020834f0136 0x1bc3e380090946 0x276c73e80250246 0x1be024813115d6) (w 0x12c0148de30239 0x76c39987c08103 0x1a4033838d0bd6 0x12743df8301005e))) (q (q (w 0x48c0258353069e 0x4c457589db1cfa 0x2ce40178402813b 0x90c07a40b38942) (w 0xf5404880b30236 0x48c04e8009012e 0x2bac4ed8e7d004a 0x1bc459860d0262)) (q (w 0x9409889db0092 0x1ed442e87be8093 0xde423283e080df 0x2222048c2ff06ea) (w 0xf8204eca73011a 0x284a048c091011a 0xc0c04287bf0046 0x9418d87bb071a))))) (q (q (q (q (w 0x10ba042c0490656 0xbdc33340b38046 0xebc3dd801d0f7e 0x1f0430787bd0f8e) (w 0x1f1421887c7055e 0x3460988e7d08a6 0x2ba44db802d1c7d 0x1abc2e58631054e)) (q (w 0x2bac4ed8e7d0246 0x48c059809101a2 0x114c3e2843113b6 0x113457585eb107e) (w 0x39f442a837706f2 0x76c31440918262 0x31c01e82a7136e 0x48c04880c9015e))) (q (q (w 0x2143da89db0092 0x39f442a8379107e 0xf2c21240918262 0x8c56b40c78046) (w 0x10b4050886081a3 0x1ec2063c0c70046 0x31c2f540e58bea 0x2bac73e80d10f66)) (q (w 0x73c3d840f58262 0x26dc2a281db02eb 0xf408c82a70086 0x25f20d8c6a90d6e) (w 0x1ec40bf82ab02a6 0x76c6b9858305ce 0x26c06280670066 0x39f409187c10362)))) (q (q (q (w 0x2bac4ed804b0f6a 0x52c33086a90d6e 0x1a9c3d980a104b2 0x39f4068838d0822) (w 0x1ed4012800901ea 0x2442128721085a 0x12404280230262 0x3443d987b5018e)) (q (w 0x4c473e80850122 0x19c057842c80cf 0x39f401180850122 0x19e09887b70262) (w 0x1ef435487451b71 0x25a2042c7c50b9a 0x2143e085771586 0x13042a884d700ce))) (q (q (w 0x1243dd87c50f8e 0x16cc1448a78810b 0x1c743df84cb02ee 0x1f142e685610e72) (w 0x1ef43e380850262 0x2163da80490f76 0x5442d985d10b9d 0xc1c06887b3042e)) (q (w 0x15542ab8a0f0606 0x24635887110996 0x2c6418d809d084d 0x28cc1a882fb0012) (w 0x9409180230a8e 0x2760988aeb13b6 0x132c1a180910a61 0x1ec41cb81568123)))))))) (q (q (q (q (q (q (q (w 0x272062c1310afe 0x2443df80c51b66 0x1f143dd84d70a02 0x1ce438e86a90e5a) (w 0x1ed404287bd0ac2 0x1f0402481cd0262 0x1a7c2bd8c448123 0x14c40ce85510f62)) (q (w 0x1efc265834302ee 0x135c00f86ed0d42 0x1ef42b0871d0f76 0xb6c6b9806c813b) (w 0x6742a887b106e2 0x132c1a181770a62 0x1eec3da81230f7e 0x3164ed8aeb009a))) (q (q (w 0x2a8c062856b0d3d 0x244226845110aa 0x158438e8085013a 0x4c44ed87b50f7a) (w 0x2160e680670092 0x1f02048c0af0769 0x15ac2b487c70c1e 0x2763e283510702)) (q (w 0x34c0b481db136d 0x1e1c23487b7054e 0x215404e87bf0686 0x1aec37a81230862) (w 0x4c4575804b0f7a 0x10b4198831a813b 0x8c60d83af013a 0x1eec00b80670246)))) (q (q (q (w 0x244004804b0092 0x2144ed8025039a 0x205204ec13115d6 0x1f1c3dd83af0912) (w 0x3140648a06818b 0x1a4016802f15d2 0x1a5c08c812101a6 0x2bac004804b013a)) (q (w 0x19c01281230046 0x12400b813113b6 0xbe0e680850122 0x28405a88610f65) (w 0x216012802307e6 0x23dc60d85d906ad 0x8c04280af012e 0x114c57589db004a))) (q (q (w 0x38ea042c1311cfa 0x23dc2148301011a 0x27601180af012e 0x12401780850f69) (w 0x246818e40810b 0x2bac4ed8e7d0246 0x9404282730122 0xbc09880671cfa)) (q (w 0x45c12482de805f 0x48c0118429011a 0x2160988097015e 0x19143e081fd0be1) (w 0x27a2048c4830b02 0x114c3e280b58722 0x1f1c0268017010a 0x4c455183010f6a))))) (q (q (q (q (w 0x120c01188f70092 0x31622885d8810b 0x11a429883e91591 0x158437a871d08ce) (w 0xd0c1c085510d76 0x136c20e87bf06b6 0x1eec0698073000e 0x1f1c2b6818a818f)) (q (w 0x1f9c3d988c10982 0x4c415381230aa2 0x1b7437a838a8193 0x3241c0833d0d76) (w 0x1f142178303018e 0x23404587b50f76 0x464090845301a6 0xc04042804d013a))) (q (q (w 0x4c40918407018a 0x23dc05780670092 0x2bac04b8023005e 0x21609889db0262) (w 0x174c0f381ed0349 0x13c42c189cf0376 0x1ecc10b84fd14f2 0x120c3aa84ff04da)) (q (w 0x3cc3e08bdb055e 0x1ed415789e90f8a 0x21400480330f76 0x2a8c3e38483004a) (w 0x8c02480170d9a 0x1edc09889db005e 0x7f43d840338262 0x15442b786ad011b)))) (q (q (q (w 0x1a401689a8813b 0x1240338123007a 0x9404280090096 0xcc0988aeb13b6) (w 0x26c68180688067 0x2bac004804b0066 0x94098812313b6 0x59a019c08500ce)) (q (w 0xf657589db0246 0x2a8c3e384830169 0x114c3e289db08a2 0x19c01e80170262) (w 0x2402580490f6a 0x2bac4ed8025010a 0x1f1a01ec1310066 0x276c2418aa31246))) (q (q (w 0x15442b58b94816b 0x232405a83810102 0x1ed409185610e3a 0x20657589db0096) (w 0x34c1c083430139 0x7401480410f7e 0x276c02587bb002e 0x130200ec13115d6)) (q (w 0x1041c040298aa2 0x10657589db0096 0x43c04880810f61 0x7401480411726) (w 0xb40668ae90f8e 0xf4153806900da 0x2418087c50096 0x276c57587b50f76)))))) (q (q (q (q (q (w 0xcc226845108a6 0x940988123010a 0x39f401780670092 0xb3c08b401d8262) (w 0x62431440298136 0x5245758e7d005a 0x39f44ed80e70052 0xbe0988123003a)) (q (w 0x5240168189027d 0x2bc04b80290232 0x48c017800901c6 0x276c73e801d004a) (w 0x262014c13115d6 0xb41808149044a 0x38c05780970bb2 0x13400488550806))) (q (q (w 0x276c57580290096 0x9409881231cfa 0x1d6c32a401d803a 0xa62b58662804b) (w 0x13ea016c4390ffd 0x1ffa017c183031a 0x158a019c725137a 0xa9c174403d832e)) (q (w 0x172c360862b0083 0x12626288570e0e 0x3e00780110da5 0x1ee2033c0230969) (w 0x10ec3dc40698046 0x230a040c7830046 0x21617e88370a32 0x89a048c0d300c5)))) (q (q (q (w 0x5546fd825b0416 0x2760be86528133 0x203c3fa899b1022 0x2f6a057c2610046) (w 0x1f143db838d0666 0x2d635486350592 0x2d2062c09d0f8d 0x2be04080af04c2)) (q (w 0x2bc3dc801b067d 0x1f12057c0230102 0x39f413087b309da 0x8c04080af0f72) (w 0x1abc3098104815f 0x20405ac0c50ca6 0x39f413087c50f6e 0x15343d840c584c2))) (q (q (w 0x1aec1ae82ac818f 0x28c05780810f8a 0x8c06287b90f66 0x1b9c283840e8147) (w 0x1e0a057c84d0cbe 0x31640680a38146 0x1eea064c3cf1091 0x3363dc87bd0dca)) (q (w 0x316051826b0189 0x1a7439281db01b9 0x37605180810f6e 0x2b6c247839305f1) (w 0x194c39286e70db6 0x1ef2071c6b10d86 0x8c3dc808110f6 0x20673e80c501ba))))) (q (q (q (q (w 0x28a062c3891365 0x2063c1808114f6 0x1a2051c60b0571 0x7f40194069918a) (w 0xb241cc8bdb0ed6 0x2040f286350f8a 0x5b4051406980d2 0x3766fc80808147)) (q (w 0x1ed2073c26d0101 0x32940ed8d211896 0x20420886a703ca 0x313c0a5825881e7) (w 0x136465281db0e96 0x1a9c3db863501e6 0x8c07387b30822 0x3ce04081e500d2))) (q (q (w 0xe6408a81fd0ed5 0x3ca07ac38d17b6 0x3d426287710816 0x2040f280e70f66) (w 0x1aa437d87b900d2 0x1a601186bb0dba 0x39e04082451be1 0x18ac32882a70075)) (q (w 0x24740ad84a30d0a 0x5fc05280a70b96 0x2bc10b8c350d5e 0x1ed407387b31a5a) (w 0x1f143db82910872 0x136c04081e50386 0x1aa43a286b113b6 0x104435386b90d56)))) (q (q (q (w 0x8c25a80690f72 0x286c74a406981ba 0x39e0fb8516815f 0xca079cdef0101) (w 0x1f1421c8da503b6 0x8c3dc86350f6e 0x1b740d640f581ba 0x1aec3b88433086e)) (q (w 0x1f047458bdb0c7e 0x8c3dc806708ba 0x3d603480f50a5a 0x1edc3e2858d0f81) (w 0x45631f8820821f 0x3a2c6528df70da5 0x18d43db87bd0f7e 0x4661cf8724822f))) (q (q (w 0x1ee407a8069022d 0x18d45fa40f58046 0x10e42b38792822f 0x1c406e87c511f2) (w 0x2040f2863503fa 0x1a401187b915d6 0xb943db412181ea 0x164c11c8217051a)) (q (w 0x151c2a78551032a 0x1f0451e8397067a 0x2040f286350242 0x3cc3d987b909ae) (w 0x1aec36e86a90e5a 0x1ef401186b90d56 0x16da090c0f500d2 0xd041a3825f04a6))))))) (q (q (q (q (w 0x45c3e08a3d0a06 0x1b4c270814b02b2 0x1ee404081e50612 0x1bac36e80f30f66) (w 0x1c4435c87390d76 0x132c57580230d62 0x4843df80690f7a 0x2f7c652406981ea)) (q (w 0x3d6451808081e7 0x1a604088a300d1 0xb6c2f388830fd5 0x18aa08bc06902ca) (w 0x1a43ed85e70d0e 0x179c16d80948243 0x4c61cb852a812b 0x206c4198825105a))) (q (q (w 0x55e4338724827f 0x18d40adc1fd113d 0x14940fe8d2882cf 0x16a457183d90012) (w 0x2040f2806909a6 0xf3c2e2416980ce 0x230c2f385eb0d66 0x1a431a89070b4a)) (q (w 0x1edc4ed810482fb 0x484086c10d0307 0x7f40eb817d09d6 0x5a40f2863514ca) (w 0x4860338081115a 0x4320bec2a70305 0x5a4090817d0fd6 0x20403388ad00d2)))) (q (q (q (w 0x59a086c08104e6 0x13d43e241218936 0x1edc4ed81830b5e 0x21aa0b3c0230f72) (w 0x4340a4417d97b6 0x20403e81e4821b 0x204456810d00fb 0x297c027410d80ce)) (q (w 0x11dc2358185023e 0x16a40b487db15c6 0x19c0f2806909a6 0x592027c0810136) (w 0x5a6034811f8946 0x2bac3da8d8f0f6d 0x19c08681690f8e 0x616127800882d3))) (w 0x29940fe8b391992 0x18d40b481350456 0x794086809b00ce 0xb4c0690102))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(7,63229100089351),(10,1035949972367917177),(11,121510666362994),(12,139102583791803),(13,117659959230487),(14,1761313),(15,139104395960353),(17,1827031),(18,234213022099636242),(19,67103463626397585247453299),(20,9335174026811630264434),(21,122607359049881),(22,8121024599),(23,1071983718196191401),(24,9335137999662871969968),(25,8892402597004462194720),(29,1414163272303001611),(30,2515288693821337037996725352390699),(31,9335151511563211907259),(32,175934544551968),(34,1135043459901522009),(36,76472675203001666295570464),(39,74962071826275773938204829),(40,606656211150314794087949148298),(41,199568944496672),(42,1139532214712901665),(43,224306345377817),(49,1558374120105402394),(50,5905784849),(51,1827034),(52,1826931),(53,127005875372078),(55,1053944571412996122),(56,8892389095005297647649),(62,127008559669393),(64,1826968),(65,544750443698991235197847158899),(66,9335174024612539990130),(68,8338910223695779127410),(70,132503030603822),(72,1558374124333269083),(73,16980582641),(74,9335137998011993661554),(76,886458763679773548573985464342),(78,1139477232084328480),(79,102816082436129),(81,1071983717189542038),(86,1855545174051389472),(87,74962256325246109491847343),(88,100615582834826),(89,118211594469526),(90,66526359592992),(94,117657945956491),(95,9187577556224219463794),(96,1139531664621248600),(98,13356005721448725102663),(99,9298217485518836817966),(100,1121520566727778418),(101,8338914727845095194738),(102,1035947775424880728),(103,1117024659184517152),(104,972895730301067417),(107,7505115550093174195750185911320626),(108,1558295503815794717),(110,2040031),(111,2139948428184489377798),(113,37783138125978318301347872),(114,132502292406318),(115,1085496718316134569),(120,914332989407846546),(121,1747432393037701152),(122,1827009),(123,3383607),(124,108203325485551235583762470),(129,72845971909494173447987314),(130,4362567712),(131,842273747042017394),(132,63145672581771598898732953907856498786),(133,61484056442545548688442607980019204146),(134,1040454122355507356),(135,1117024661868838944),(136,846779546564911218),(137,136355549216800),(138,1080990361251938336),(139,9335133492216161804445),(140,62128313147424),(143,1139531114395967602),(144,626470506366901826422813368434),(146,963870386016952423),(147,10470228001),(148,589325956704262269513013223457),(150,16040943662),(151,66526628208720),(152,508965588677910615),(159,74962256307231160689164375),(160,13873086586890558005361),(161,2312459644814704246859858115428399),(162,222104838832168),(163,9298276037809067155484),(167,9150666050929243381894),(168,13208413748962376736809),(171,131951059730464),(173,8892402629995918647441),(174,6125540256393235927987932551790632),(175,67103463585864089290883211),(178,1139531664151781490),(179,9150666047078939443356),(180,72846414748462026201710773),(183,7342846367325721109569821410689131),(185,1896141890651570223),(186,96768433111086),(187,13355960682153648021546),(188,131954280898624),(190,138554572505120),(193,12886179900),(194,4462672385250371492640872931049586),(195,139103053766689),(199,193520221134880),(200,130299309285418),(201,8670960626972531286130),(208,1630361895557357579),(214,826975986208353579167042306118),(223,37480722140570882396266543),(224,1540357522304196690),(229,1035933477881298977),(233,1080969473349353504),(242,14966702233),(244,131951059410991),(247,1837662170402979872),(248,33851841631294956146851856),(249,12766200861177051578427),(252,1085473625686311072),(256,1085494517749522601),(259,15705260107),(260,869298093920878737),(265,2515303550009019421672902249234470),(270,13355929156955920621615),(273,986362543550120025),(276,66528037625943),(278,102816619585650),(279,4243233054552609906714),(280,1017931725836279922),(282,819754100241612915),(283,10469515297),(302,8634076146022420242579),(303,34759827421229969580310534),(304,1581239),(306,1085494518756008105),(307,9298023770806375309376),(318,9335133493863415980146),(319,108203325485551235583762519),(320,9150454358654194024600),(321,11806461178466307145745),(322,12765664862997775466522),(328,102816081780769),(329,517946396431958042),(355,37478951172067865624117276),(356,136345348079648),(360,1139540460647653546),(362,106115557032093),(366,16980516984),(368,60150102410084754279964678472482504744),(371,175926223011888),(372,175926223011872),(373,8855473083357954695207),(374,175926222913568),(375,132503030800430),(379,16913219677),(382,1139547609688113266),(386,36271648796553706417479720),(389,188022394642439),(390,145657968840508864789447987494046799118346),(391,100957333674372041076719688),(392,517967839459205205),(394,131954281414688),(396,1004423126850265222),(399,121509659238538),(400,1747455485533708377),(406,74961592138866218084008086),(410,1139543212648005808),(411,1581176),(420,8634076146574324023435),(421,75264635318068610969821394),(422,4766915968432169989640401739473011),(426,75264635367608206870896850),(428,8634076146023963771018),(431,1630361895557537869),(436,75264524673625268143120529),(438,9335137999664885547226),(439,1585403418477559840),(441,9150666050924545097760),(445,7261716727097430492021553269448794),(446,72846562326922615833936048),(447,131957302050957),(461,1117024657037000736),(464,12987070839973459787793),(466,623997044324487282064853745838),(467,74962256293718163119792294),(468,995413728706117746),(469,14563549216),(470,122607359090857),(472,11437499296285878313007),(473,47834259308566),(474,1035946121862733938),(475,623996742056138868812214173756),(476,6369280797389296321104462620360763),(482,981890282352779328),(483,4612231010612987723856),(487,120410819158130),(489,120410953375858),(491,9298280541962477576307),(492,120410684416114),(493,3506368),(494,76473745082632744527650841),(495,963886882650996851),(497,869297544165040273),(498,307043890308155370335036063782),(503,11437373171306787553299),(506,1085498914386649202),(510,7674638256168789745799),(512,59380809293866),(520,432),(523,15503966352),(525,623994323982949520452337795132),(527,1139527816330846322),(528,13208413754460270772299),(529,9298280541963685781697),(533,1693422187489157224),(543,76472675203001115532853273),(549,1139513522344247464),(554,136903761952921),(556,1585335794216992797),(557,869297544567668850),(559,12684107808),(560,563016479982411856),(561,213311497658440),(566,66528037503049),(567,9335174026812032729202),(568,886437612163876186140134916160),(569,138553095487520),(570,14020088508102268690461),(573,8191345281056015335538),(582,8855491117552640426016),(584,224306613780509),(588,37480131907821365445066780),(591,9335169526510470668403),(594,94905289052747901348233258),(597,4612231017211802509372),(598,68727060914224),(599,4169450600000012017696),(600,950359589014364275),(603,15053047625036465766440),(604,4243161013453393764378),(606,62126769430560),(607,1135039054674198608),(609,193520221159456),(611,309519165923766793322409361440),(617,129208120270962),(619,15436898419),(620,15705333875),(625,1139544862251368509),(626,9150666050919712956463),(627,626471413245801540925246644400),(628,34456525915544702910005271),(630,4464630028179209642009),(631,34456636623030742931537938),(632,563012083009683516),(635,105563317084184),(636,105565667057697),(638,563009333223759931),(642,1071957328709148817),(646,8855491060922825105507),(647,36271648864101102147436584),(648,891425031574052344718489354278),(649,7932937721842857205875),(650,33853797224871843798065196),(653,1657391190910009447),(654,9335169525961721348211),(657,623996741539576004203577925746),(659,9187577558973267247304),(660,66526628208657),(661,481941791085092944),(663,309521583996839002461234921512),(669,1179695),(672,15906463915),(674,1441214007528095791),(677,106115490021536),(684,68724845707293),(687,2535598340524442603861469882122289),(688,3408064),(690,16175194158),(696,34155548983360943664037937),(698,130857521545391),(705,62129386946608),(711,1657386792527921232),(713,1657386792527724592),(714,13651153631026661310514),(715,139104932823221),(716,11142342363015744405542),(717,193528878473248),(718,9150666053128802877545),(719,1085473625619013777),(725,108203104088588605979025455),(728,139102986346675),(732,134705409843314),(733,1139514067938181145),(734,134704335839346),(735,986394433817034909),(736,134155586912370),(737,134155586650226),(739,8634076146022420430995),(740,16644243545),(750,61479310120983581885907971940762877992),(751,139104933027954),(752,9335052420824390131869),(754,139104664330354),(756,842271545871089778),(757,132505379938449),(758,9335174029561348661427),(759,35737282355232),(766,68727060299805),(767,206716307144808),(768,206716307144792),(769,70730646814484620961644594),(770,846823530906563873359207784503),(775,563016481458937944),(780,1657463217445486696),(781,999899734335611001),(783,136353803812886),(784,76171477220684131839893618),(785,111225787599529898595065903),(786,111830250518345513156714546),(793,3247018814125625311254),(796,563016481593196636),(797,109412398879118454434881627),(798,1067421837338091579),(799,7584022560),(800,1017933926738837618),(801,5111761502069724527681246530519088),(803,9298280541963685781680),(804,896338109720888330699430953002),(805,1139531116678127770),(806,213856219643910),(807,8634112159971267207218),(809,6174736416),(810,213308745809960),(811,34456525915544702910005266),(812,11437819058459444174895),(813,224851335921670),(814,224853617901608),(815,3449143),(816,3691397142),(817,1139547610761887858),(818,3547451),(820,3186967),(824,6936818041062712983666),(826,9150449799522517778464),(827,216057524879400),(828,218256548134952),(829,220455571390504),(830,3187043),(831,3187015),(832,842273746773524594),(836,3186987),(837,47832447205401),(838,164378196393990),(840,66528037625944),(841,3481903),(842,3547439),(844,3186995),(845,213310893555784),(847,9335169523761758765171),(849,131954280620064),(850,1139534964968824946),(851,3547447),(852,413),(855,8121122904),(856,420),(858,1540278906014588953),(860,416),(861,428),(862,4169450585156269498400),(864,3547457),(865,424),(866,124259646742642),(868,222656742391880),(869,224306009833544),(871,9335174018015335997554),(872,826975986097646090927729082438),(873,517972787932479526),(874,3318099),(875,12885393440),(876,1585333595462623264),(878,3514703),(879,124258907758706),(880,129204361674891),(881,277330306866150151540777033775),(883,3449175),(885,3514711),(887,128657490935890),(888,3416411),(890,3514715),(891,123624471480745503207333920),(892,1441220604597854256),(895,1139531114798792861),(897,8191345281052122964082),(898,990912328974811250),(900,68725584363552),(903,3383655),(904,3449191),(905,3481959),(907,11807055750386760032288),(908,8191327264458147045523),(909,3383659),(910,3416427),(911,1139547610090717298),(913,1017933926738862194),(914,5906235424),(915,9298244509318174482601),(916,37480832969660159670714408),(917,68725584298016),(919,13651153631026661179442),(920,1441220604597854240),(921,563012083009585200),(922,11806425149670160719904),(923,986407080079573106),(924,3416435),(925,3449203),(927,56826191963904516446953612),(929,136349643120727),(931,1121520564580032626),(934,6899902034917157068915),(936,193521630511136),(937,15975952315807613435936),(939,1139547602573566041),(940,63779392733266),(941,26105733138),(942,136353804386393),(943,1139547610090455154),(944,9335174030110031011954),(945,9298276030114096889970),(946,1441187618846146589),(948,986407080079450226),(950,68725382578205),(951,1099002568590942322),(952,6174670880),(954,9298239943588489093232),(955,1099002566443196530),(956,563016481458970716),(957,14020088509751536082989),(958,1085473624880963744),(959,1139531664957284466),(960,1135043455740772441),(962,1139547610761625714),(964,9335169523759611019379),(965,76473708756678421285077107),(966,32989308665882),(967,986406526230118514),(968,9335137998015013806219),(969,138546586214488),(970,2039872),(972,481918149437308975),(974,1139547609687883890),(975,113652751979878864227467316),(976,50033148035101),(977,1135043460170186784),(978,517972787932512298),(993,8634062633022300176498),(996,1425552),(997,183626025746502),(998,26391433527334),(999,202317723697256),(1000,68723839295536),(1001,846779545558401138),(1002,579425458704555253046377447483),(1003,4243233078744013266991),(1004,6936818044912748806259),(1008,9298240007917839073450),(1010,67103352950441142543343768),(1015,9298276037806315667544),(1016,1441290432110084128),(1017,106394770402113081545195552),(1023,8121024600),(1026,14020088505352482938909),(1027,35737282281489),(1028,9334894775044410531954),(1029,1585335795895197728),(1036,129757003350109),(1038,2535600813684069037527286506037300),(1041,579423041849184339849221587059),(1045,76473745587107379573063794),(1051,1139547610493419634),(1052,1103481976277581939),(1054,28455182449),(1056,56630755123222),(1057,58830449360938),(1058,106115355795602),(1059,981904029939548275),(1061,1139547609419382898),(1063,8633923006042635354226),(1064,111829881506892948957519927),(1065,14020088509751939129436),(1068,13872496542763753201752),(1069,202317723664432),(1070,481918149437284378),(1071,66526292607008),(1072,63225878470678),(1073,517973337956999210),(1074,8486484121854327742506),(1075,16107307089),(1076,3099395317540793450536),(1077,138548934737952),(1078,321),(1079,109416420787241579843117103),(1080,69520318695538267999698986),(1082,945853786403782744),(1083,136354006147224),(1084,11142297321521979711530),(1086,9335133415239676461088),(1087,343),(1088,517963990832963606),(1090,8523395679932774555783),(1093,114907086028887),(1094,34456378341592113233592338),(1095,13060808273374600577066),(1096,127005875364010),(1097,14020088512500382261301),(1098,4237642543515028428393852329292736487647207468),(1100,522480784801194034),(1102,1139543212648366288),(1103,8892402629995918655633),(1104,9335137999664885547210),(1105,1581209),(1107,103914385932352),(1108,3514721),(1109,136345280970784),(1111,122610244616336),(1114,1585314902959194137),(1115,8338914727844826472562),(1117,16644579417),(1119,12953256025),(1123,819738705199775883),(1124,3416445),(1127,1139516821147631770),(1139,9335151511563211907253),(1141,15503966383),(1144,13208413754460270542886),(1145,128650578813027),(1148,74962293218737005958398120),(1151,3481969),(1157,1085473623806976061),(1158,124259109585010),(1160,12550840474),(1162,16040878255),(1163,1918659564040838266886),(1164,32340684347767820887670790),(1165,206716307144729),(1166,138555109056627),(1168,1396172513025056790),(1170,13208332681418425950255),(1171,1711436585663037469),(1172,1071985919098314891),(1173,1139543212648317098),(1178,1139544862318485724),(1183,3481963),(1187,13355929156955450859567),(1192,76473450484245341574242449),(1195,75264118773201901591347400),(1196,1139544860908855483),(1197,14020088508102268911676),(1199,13577366650333239574576),(1200,999917328870465671),(1208,8634112159971199967296),(1215,1135043461982617789),(1229,68727597850712),(1237,1441220604597633053),(1239,131957099831405),(1243,4362567728),(1255,562985691509047338),(1256,109412398870107955571154991),(1259,16711688372),(1261,12886179873),(1263,193522167259168),(1275,36573880323514957748928556),(1280,999917878962176135),(1281,50583440990233),(1282,4169450606598894059600),(1283,8486502191785355919560),(1285,1657386792527601711),(1286,16175161566),(1289,15772475614),(1294,15772401839),(1309,136352327139360),(1311,14362288217),(1319,168776242905094),(1322,16175128798),(1324,9298244509318174605513),(1325,1842040971433844776),(1328,1139543212648112304),(1332,1053945679448522926),(1335,1139540462862344379),(1341,2040001),(1345,1139544860908806301),(1347,1666466560019808338),(1353,9335151511563212128460),(1358,34457559077345613054541842),(1360,7584055384),(1361,139103053611165),(1364,1666456664415027250),(1366,132503232192657),(1381,8892402627796627103889),(1383,12987377111140561559665),(1391,846853145309220565352855535686),(1396,139100905865373),(1397,12886081569),(1401,61147003124512628533347499552801423432),(1402,1630361895557636173),(1407,114852565094406983399596124),(1409,1139516821147566234),(1425,1540287703315832914),(1426,9335106449725260710062),(1430,9335052420824926757018),(1436,121510733349021),(1442,136903762043084),(1443,1585335794150318160),(1447,16711581849),(1452,1139540462862344349),(1453,1139531664957087853),(1454,12953559227),(1461,132504104632497),(1466,1085498363892047953),(1467,1067475172176052429),(1470,170436315242534),(1474,15772475506),(1475,76473708738656327737770163),(1476,139101174472872),(1478,1842034374364004401),(1484,111829881547431942942285874),(1498,12618090910408166268998),(1500,10470162465),(1508,8191327264457341853834),(1514,96768768688167),(1517,1966161),(1519,1747432393037717551),(1521,1819489987075645487),(1522,102816485294234),(1523,986394433816969373),(1529,8781704123664878059658),(1541,103366643761299),(1543,9335052420824927109274),(1549,8486502191235264069766),(1559,111829918476942290041921591),(1560,164380478373928),(1562,1396179110363324454),(1566,13651396827605965365330),(1569,11585118260682304167978),(1571,824256600088977543),(1575,8781690634858845749382),(1576,1035945574924869696),(1580,76473561178222231981219978),(1587,1474727),(1588,1139543212648366256),(1589,1080995317913796655),(1590,1504261105521393734),(1592,968374537145409671),(1593,8670987648018593210506),(1599,1139544862251368636),(1609,138548935262240),(1610,67103352950441142543122578),(1613,788223404620783751),(1618,4362469408),(1620,193521630543904),(1623,1139531114798727325),(1625,11806479223652350337056),(1627,1441214007527989280),(1633,16175055023),(1636,8781704123664945242247),(1639,4612194984015327363104),(1643,9335137998015013798062),(1649,819740354534367366),(1655,106113677795356),(1656,102816619585704),(1664,8191345281055143190685),(1666,7674656279363862077585),(1672,118209782145048),(1675,999919527893614667),(1678,15503081578),(1679,62476251402708055010567876863376916520),(1680,1396179110363324438),(1682,2039991),(1683,1139513522210095258),(1686,1693419987324821569),(1690,1139516821147631786),(1691,1139544861982597307),(1694,66526628151328),(1699,66498447197151379519078544),(1703,1630433370859986986),(1704,1085495069049110694),(1712,109412398870107956040917039),(1717,222659493994568),(1719,747805852612901954708832616486),(1721,98967926202513),(1731,10201079841),(1735,68723839295520),(1737,4612203994514123972650),(1739,15053083660431359901748),(1746,66524815949856),(1749,7674750854955835531409),(1750,35738154827808),(1755,544997684231274521),(1760,1396146124410445865),(1763,950361788171845811),(1767,11585037196439035723823),(1773,1085494517279621265),(1774,508942496047685664),(1783,1499289),(1786,130853696225326),(1788,2039961),(1789,13208332681419566800943),(1798,9335137985368885264541),(1799,1080990361923018823),(1818,4612104892779514535976),(1822,76472675473257231524511897),(1827,106394770402125176441339936),(1829,103916399558813),(1831,1135039057962442833),(1836,10201727009),(1854,12886147105),(1857,114852565094406983399596061),(1860,131407546204387),(1861,15435751495),(1865,15503966254),(1868,9298240006267967332527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569185 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc20c4caeb0629 0x6120c5c4110d82 0x76c241816f0252 0x1f0425687790aa6) (w 0x4d40c587c50f7e 0x1f1c35c871d0312 0x18d40278169022e 0x26c0f2806700d2)) (q (w 0x204139810d0102 0x45e1c68a58809f 0x19d2094cd8f0f69 0x1ee409487730732) (w 0x4d60bc86748253 0xe9a027c04f0291 0x58c03484d301ce 0x2a4a073c08103ca))) (q (q (w 0xc6423f82fb0b72 0x76400180e9008e 0x43403484a317e6 0xbc0338265074e) (w 0x7940b180e703ae 0xbe02786350102 0x8c01781290f8d 0x9ec027807d15d6)) (q (w 0x31a2017c081009e 0x79431a81f70aea 0x128c0b281490102 0x13e0338069115e) (w 0x1edc3e284390091 0x128c57580230f72 0x19c0278867115e 0x1a42b381208093)))) (q (q (q (w 0x59c033808103ca 0x1a40a4811f0092 0x7d41d6404f80ce 0x13c024808103ca) (w 0x1f1c01181288093 0x38a027c04915d6 0x1a43e28e8b0872 0xbc01187b908ba)) (q (w 0x19e03380490f8e 0xac47c853f0b81 0x7f403883af0b96 0x1d143e081c10c02) (w 0x1aec354860f0dd6 0x19c3e287bd0872 0x7940348635009e 0xbc01187b90102))) (q (q (w 0xae06e80490f8e 0x7041d786df0d5d 0x10e435d86eb00d2 0x135401187b90f8a) (w 0xae06e802f0056 0x1ee43e284390169 0x8e06e87b70046 0x2040f284f90055)) (q (w 0x1f1a011c0f50046 0x196c386402b9b1e 0x8c52a402f89a2 0x13e0118a1c8093) (w 0x19e3d880231985 0x284a034c0231419 0x160405140718046 0x23aa040c7b100fb))))) (q (q (q (q (w 0x92439f40a38046 0x35cc021804b017a 0x75c5f9889100fa 0x130a021c16d0b02) (w 0x7ba025c38f0926 0xfdc607405780ae 0xcd4530830109ce 0x1ec203ec023093e)) (q (w 0x8c31b40b5809e 0xc441088d1e817b 0x1aa43a285cd0b66 0x2ba06ec6b10e76) (w 0xaec5c640af8b02 0x11040f740e78922 0x3d602589df0d96 0x1c0c086c3490011))) (q (q (w 0x47e01183d30946 0x170a051c0a30f61 0x156c2e585330992 0xdb2090c19b0ef6) (w 0x144c00a41298aee 0x1b24248818e82c7 0x59615d81450cba 0x59e0ed8bd50f61)) (q (w 0x2bca0b1c02302c5 0x5a63968441088a 0x32a44ef844115e5 0x1ec20b7c3970c7e) (w 0x156c299416382c6 0x2e400a41858336 0x1d043cf40b98046 0x8c08641898cba)))) (q (q (q (w 0x53e011814e821b 0x64a0adc15b0f61 0x1d4465484310906 0x63e2f28934831b) (w 0x1aa431f81691a79 0xbcc1b28af282d3 0x1ee421e846c832f 0x7b4176419b803a)) (q (w 0x2de05b83b4834b 0xa60148b4505f9 0x57a0d8c6cf0109 0x255a074c02301d2) (w 0x14120afc0230792 0x1da408641bb8afe 0x32a40c684310906 0xd52086c3d30c7e))) (q (q (w 0x8c1e985df0d9e 0x177c367834a839b 0x2a1a0e7c02307a6 0x8c5038527075e) (w 0x2a4c5bb862683a3 0x16cc2db85cb075e 0x796485853a83b3 0x11f20f7c4a316b1)) (q (w 0x8c25181ef1a9e 0xe740cb877083df 0x4662228118832f 0x7d600e82290f71) (w 0x7de10882b30f31 0x65e354872d032d 0x7f63e38423135d 0x18920ffc5511031)))))) (q (q (q (q (q (w 0x8463de886f0996 0x164c3cd848316b5 0x1f040f487a10ee2 0x896354872d10ce) (w 0x132c0aa82131249 0x1ac438887bd10de 0x84e0ce86b90e3a 0x1d7c38f808f1089)) (q (w 0x1f041d087c6811f 0x1df2113c7bb0ed6 0xec43d8422b83f6 0x104435387b5009e) (w 0xc240d642338f7a 0x10dc21983971952 0x8ce0388232835b 0x11ca11ccbdb1155))) (q (q (w 0xf5438c424397b6 0x8c44242458046 0xebc55489288493 0x241a9847908fa) (w 0x1972125c023048a 0x1f3c36585d10aae 0x54457a85b307da 0x18fc65485010232)) (q (w 0x1f043e2821711e6 0x1aec45487b50f7a 0x1cec38886a90e5a 0x1efc35c871d0d62) (w 0x8c1a5424d8466 0x10dc007825e849f 0x172c1d7824f0f72 0x68457a85b30b6e)))) (q (q (q (w 0x18fc65488f30862 0x1ed43de87c1042e 0x1ac439d86bb1152 0x93612686b90e3a) (w 0xc3a127c2330f7e 0x1eec10383210cfe 0x18fa129c6bb0dba 0x95e53d87c11176)) (q (w 0x8ac3d881e51b9d 0x1ed410b84110cca 0x79612b82330f7e 0x85c3cc82110425) (w 0x1ae438e86b10e76 0xad406a80248423 0x85c3cc822f0562 0x15444a8876a804b))) (q (q (w 0x7bc3dd894700b2 0x1ae438e80d3033a 0x3d202cc799054e 0x7dc15b80d58cba) (w 0x943cd80590f8e 0x85c3cc822f1b82 0x104435386bb1152 0x6343dd40258422)) (q (w 0x217c45484890f72 0x1ef435d877102d2 0x2f6c3e0852d1a3a 0x6340d687b880b3) (w 0xbf43e382430e56 0x1b7445484310906 0x1f1435d863f0ee2 0x1ef43e08bdb00b2))))) (q (q (q (q (w 0x79402cc52d1a3a 0x2e2207ac023141a 0x23c744878504ee 0x29c04c83b2811f) (w 0x37ec02d83ef005e 0x1a9c29681550612 0x6b635887110822 0x1c1408f824501e1)) (q (w 0x88c24187b908f6 0x1dc442f84310b92 0x3c601187c50c7e 0x10c43dc83dd0f05) (w 0x23c04281b104f2 0x1f045ed80f10c6e 0x23e0f280f50046 0xb6417881db10f9))) (q (q (w 0x23c17187bb091a 0x1dec0a2408f81ea 0x142c2fd8d6b1126 0x18fc4ef8ca90aa6) (w 0x1f043e287c70c32 0x1cb435d88a90f6a 0x23c3df86a90e9e 0x492047ca7b01ea)) (q (w 0x9843e287bd1146 0x984065811f94f6 0x88e0118a5509aa 0x1e6c3bf82d903f1) (w 0x81c08f80d9002e 0x8c52a87b50f76 0x36611186bb0dea 0x10e43c182790f89)))) (q (q (q (w 0x1ee474580e30d6a 0x117452a84d50196 0x8c35d86eb04c2 0x29ec36c87c483f3) (w 0xc941f380db153a 0x1cac38486ef00c6 0x12c0fc87bb05ee 0x1f1c35d86f51152)) (q (w 0x3d404780d90f6a 0x1d5c3b8408f83ca 0x36e07880d98c7e 0x78c0ef8c4310d1) (w 0x199424983ed0652 0x18fc3b884bf095a 0x1f1c3e0819d0822 0x36e3e087b501b6))) (q (q (w 0x1eec3b881ff0801 0x14c4e840f585b2 0x123407a87c705ee 0x1f045ed80db0f76) (w 0x14e3da87bf033a 0xe0c184870b111d 0x10e436c80e31ad6 0x1aec45489df10be)) (q (w 0x98404787b281b7 0x154c24b8804811f 0x15f4124824a81c7 0x8e40b487b90f7a) (w 0x1f0431f84310f8a 0x1dc424186b10e76 0x9e4306852d17b6 0x4dc3cd87a10f76))))))) (q (q (q (q (q (q (w 0x7a405640f597b6 0x1f0407d81390932 0x10b40508d20815b 0x1e6c24a86d10606) (w 0x1b7421886a9015a 0xfb420886a70d76 0x8c3e0863f0ee2 0x1e846778224815b)) (q (w 0x1ee450e87b1015a 0x3d43c1843b088e 0x1ed410b8bdb0c1a 0x8c29687c10c7e) (w 0x4e402787c8815b 0x2f6c04780ad10d6 0x23c09d8416809f 0x8c02787bf049a))) (q (q (w 0x13e3e0863f117e 0x162056c02303b1 0x15643c04059809e 0x4dc24640f58e4a) (w 0x1a443dc85c90196 0x13c04782610452 0x1f1402c87c109aa 0x16402941698f7a)) (q (w 0x13c0b488eb0f62 0x371c38f41698046 0x14c3d841d98ebe 0x9f40ec84d511d6) (w 0x13c0b4805904c2 0x32c3dc40538046 0x89c0efc8b502d3 0x1e6c3c1813910ce)))) (q (q (q (w 0x1f043e380e3159e 0x1d3c071c2610f6a 0x135435d86a91152 0x13246b08e9283cb) (w 0x22a43a7871d01c6 0x1ed435d86a90d72 0x38e01187c70f82 0x7920f4c2f51b2d)) (q (w 0x13c047805301c6 0x2834027c0590f7e 0x52c61a40538046 0x84c3d881fb03ae) (w 0x183420886a70f6a 0x654252886280b3 0x1ec42d981fb03aa 0x1ef410888f3042e))) (q (q (w 0x1ac439d84110cca 0x345c42140e38f8e 0x1ac439d85b7075e 0x159402c41d58046) (w 0x1ee43dd80cb004a 0x1e6c1cc88ab0f42 0x98409d81370ed6 0x1ed426a87bf011e)) (q (w 0x13c16e8a7b00a6 0x1eec01283b880b3 0x16ec24587b1054e 0x4e4565879b0af6) (w 0x172c1c6876b09fe 0xb2403284830ffe 0x17241b781251236 0x29ec16e80590f06))))) (q (q (q (q (w 0x1efc027808f04c2 0x1aec45487bd0f6a 0x1aa43a284110cca 0x324a012c02300a6) (w 0x159202cc13b026e 0x11ca032c0e30422 0x7ca065c26103be 0x1db424b843b02d2)) (q (w 0xe643b581390f36 0x1643c180650196 0x1bd445480250f8e 0x23c13087b50d76) (w 0x14c26a87bf009e 0x14e011847c804b 0x258202cc0230901 0x8c50040658046))) (q (q (w 0x32e0118b76811f 0x3252071c0231791 0x8c60d413b8046 0x75e011835882d3) (w 0x520efc0230659 0x8c59640158046 0x7e6011834883cb 0x34020fdc0230fc9)) (q (w 0x8c41141ff8046 0x88e011825c8423 0x9a112c0230b8d 0x8c29140278046) (w 0x4260118108844f 0x186a115c0230c41 0x8c08142338046 0x91601185e08207)))) (q (q (q (w 0x92011c0230699 0x2492012c04f0092 0x23c4302404f9c1e 0x6ae0d587b08493) (w 0x1ec20b5c16b0f61 0x70c0d9416182c2 0x6a60d487b08367 0x1ec20b6c16d0f61)) (q (w 0x1b843d8424b922a 0x95e3a687b0849b 0x1ec212ecc9b0f61 0x311c3d8426598e6) (w 0x9be63887b084d7 0x335a13cccc90f61 0x70c1d2427d8386 0x82610487b08513))) (q (q (w 0x29a2145c3e30f61 0x70c112428d8386 0x27e04f87b0844b 0x1ec2147c1c3109d) (w 0x3a643d842ad9ae6 0x70e0e18b248563 0x1ec2115c22b0f61 0x8cc3d842b39012)) (q (w 0xad61b487b08467 0x1ec215cc6710f61 0x6ec3d842918522 0x2be05787b08377) (w 0x1ee2021c0430f61 0x8a43e042cf803a 0xb5e16787c50f7a 0x1ef216cc91d185d)))))) (q (q (q (q (q (w 0x7408f42db8cb2 0x9243cb411f804a 0x1b9c38883090d6a 0x47a124c2cf0d62) (w 0x28c08f42df80e2 0x19b401a80e085e7 0x1dec3978679077e 0x7bc3e3891d03ee)) (q (w 0x1aa43a7819d08ba 0x1ae438e86b10e76 0x7be3cd80d30f8a 0x18c41788b6b06fd) (w 0x1542e58e3d023a 0x7bc3dd82d91132 0x1e0c15380fd0f36 0x13b43cc8dc101a6))) (q (q (w 0x1efc0918217045e 0x1ac439d84110d4e 0x3f616787c50872 0xb8c45380550181) (w 0x9416787c50872 0x3fc03740c18c1a 0x1dfc0a4406f8202 0xe345ed8201003e)) (q (w 0x3043cd806f025e 0x3f43e2811f059e 0x9417987b505be 0x484105879880df) (w 0x185429440c1856e 0x19f409984cf043a 0x370433c86550ce6 0x1c7435387990d16)))) (q (q (q (w 0x10443328c430d72 0x2b2a07fc19d059e 0x21d427f83cf0bd6 0x13243b141018ffe) (w 0x46c19e809b1086 0x1844357411d80a6 0x1c743b184c9043a 0x4863e387c50d72)) (q (w 0x48404d81031a8d 0x67408e80d310ba 0x2ce408b812e8137 0x40472c809b0906) (w 0x3ec16a80ff0416 0x15e421c812305c6 0x30444a87c10e4e 0x136c07e874f0f8e))) (q (q (w 0x1aa439687bf0f8a 0x26e16786b90e3a 0x20141028b75025d 0x26c3cd8bb9092e) (w 0x30444a87c10af2 0x1efc26d806f0f8e 0x1c74354874f0e5a 0x3f43e282cf0d72)) (q (w 0x9417987b505be 0x644316406f823e 0x67417188a700aa 0x122c0f940558c1a) (w 0x1eec35c86f10f36 0x225415b895a8137 0x2b2c27f87fe8183 0x3fc030876a81ff))))) (q (q (q (q (w 0xe3406087c10af2 0x1543e382f708c2 0x3f403787bb0136 0x47c26d87c50872) (w 0x1d3c39687bf0f6a 0xbcc35c871d0d52 0x29ec01282cf05be 0x133410b8594804b)) (q (w 0x133a02ac4db1a3a 0x5140c2877b123a 0x1c2c02a85531126 0x142c3a7873b1ad6) (w 0x1aa4358893f0a12 0x136c550883d005a 0x1f1421c87c70f82 0x943d9402d859e))) (q (q (w 0x8fc0a2402584c2 0xba40cb86c903d6 0x111417681a50bfe 0x1adc3a282cf0882) (w 0x1edc35482290d22 0x18343e08501004a 0x15629687c50f7a 0x1c5c03e808d15d5)) (q (w 0x1aa414986b701a6 0x9f42a481950252 0x943db87b509ae 0x18602a85670aee) (w 0x2bac04a8aad113d 0x159c2bb87b7046e 0x1adc38b801f031e 0x1edc02a80610d52)))) (q (q (q (w 0x7d40824055804a 0x1edc3da87c7055e 0x18f42d04061804a 0xfac1e3838d0976) (w 0x10e459184ff0d5e 0x1bac16781db1a5a 0x1aec08289b70e8a 0x1843e085770d52)) (q (w 0x1edc02a87c7055e 0x943da87c50f7a 0x1860ed8df480ab 0x7b40f582a90311) (w 0x1aa46d281050e8a 0xc0c05080b280df 0x2274241888a812b 0x1ffc2e584ff126a))) (q (q (w 0x249204dc4390d5e 0x3dc3878259012a 0x9cc425409582aa 0xa40e780168167) (w 0x30606980528053 0x943f183b10ff1 0x3de25e84110d4e 0x3f63f682eb1869)) (q (w 0x1044353825101ee 0x1f8c0d687f881ef 0x13c41040ff804a 0x1ee407f84bd009f) (w 0x3dc23784c90052 0x2d4358871104a2 0x1dc34640f780aa 0xdc00681b9034e)))))))) (q (q (q (q (q (q (q (w 0x21e461a825504b2 0x5342ee410182aa 0x85c1558c350552 0x79c2a281010fd2) (w 0x11541ee84f68207 0x45e16788370862 0x151208ec0250f6d 0x40a080c1e70202)) (q (w 0x183402a85f90a5a 0x1adc128811d01fa 0x104435386950d52 0x3f605a86b10e76) (w 0xb3c35887111bf5 0x198c22b8aa28207 0x282c6c385510166 0x1cb401281030396))) (q (q (w 0x132416780ff0d52 0x13c02a825108de 0xb3c07e846f0992 0x2d4358871101ee) (w 0x472027c05504a2 0x1563da804f0056 0x1edc4e781950fc1 0x1ed410b87c7025a)) (q (w 0x13e26b804f004a 0x13c20886a705b5 0x1ef40d687b4809f 0x2d402a82cf009e) (w 0x15603b8258809f 0xc02027c069009d 0x2ce5a283d702be 0x29c07080010cdd)))) (q (q (q (w 0x19843c6803b014a 0x43a01dc4110cca 0x13a070c7c50872 0x26c3c9404f80e2) (w 0x54c12d409b8872 0xabc01d40f7814e 0x132c42887b701fb 0xb3c10b86b10e76)) (q (w 0x1f1c0c380ac81ff 0x3ec42887bb01fe 0x1ed44ed84cb042e 0x93c16787bf0f7a) (w 0x13c358873b004a 0x20b40b7881e815b 0x1aa439686fb1052 0x40e286882081ff))) (q (q (w 0xfac1e080370619 0x1ac439d85b70b66 0x14c42aa855702ee 0x47e35c871d0686) (w 0x1ff43fb863b0ff5 0x245a090c7f91006 0x13841df817f02b2 0x6842db85d30da6)) (q (w 0x25c43ea8c51030a 0x9443fc88030ff6 0x85c35c871d0e22 0x2b2099c6b10e76) (w 0x9435140ad8146 0xf7a0a9c0ad028b 0x79408d83f9012e 0x53448b40978946))))) (q (q (q (q (w 0x166415482ab014a 0x8bc3cc803510c2 0x3dc34a87bf033a 0x13c20886a7042e) (w 0x4743da87c1059e 0x762056c153015a 0x13c128875f0bda 0x92c05e40f7815a)) (q (w 0x166c331411b81ee 0x1af435f85511152 0x154425741538e6a 0xa9c3ce87850906) (w 0xe74297415382a6 0x129c28c811682b3 0x9ec574879d1546 0x1f14280806e822f))) (q (q (w 0x18343da87b70f7a 0x1be3e08025015a 0x1f120afc3f113ed 0x1bc16787bd0452) (w 0x3c4129406f8f82 0xaa46528bdb0ae2 0x4143e281190882 0x1edc07087bf021e)) (q (w 0x136c01287b5009e 0x1ba078c0ad00de 0x3c43e0410f8146 0xfc42c3812e81e3) (w 0x1cf426785db043a 0xaac32a867b0cfa 0x151428586af0552 0x1edc3e28d2d0872)))) (q (q (q (w 0x1aa43a286b7059e 0x1ed408786b90e3a 0x1bc26d80250c1a 0x13c07887bf015a) (w 0x3c608d806f8f82 0x43e3db81530f81 0xd0c21880850fed 0xb9a042c7fd1542)) (q (w 0x373c1068085037e 0x198c3c28483054e 0x1c7410e855106c6 0x1ae442186b70cca) (w 0x1efc0ce86a90822 0x3dc26484d501e2 0x13c012860d00de 0x62c037c7b5015a))) (q (q (w 0xb416b8085804a 0xb6042806f0f6a 0x1ccc2af820d0075 0x154c27884bb0912) (w 0x1f0416782af0256 0xb42fc87bf0f8e 0x13c05687b500de 0x2aa016c085023a)) (q (w 0x195401986690872 0x4146d282ab03b6 0x104435382550026 0x4e01682170cc2) (w 0x4a01dc0670059 0x1d42bc80330892 0x183411782131a42 0xaa420886a70f8a)))))) (q (q (q (q (q (w 0x7840ed87b5020a 0x13c01687bf194a 0x1722009c11d0076 0x27470685eb1b56) (w 0xa9c0ed8013083e 0x414652876b0f36 0x1f1408e82830eca 0xec35486b70f6a)) (q (w 0x3041034013805a 0xa9c29a885d067a 0x172c313862b0aa2 0xb3c00f84390d5e) (w 0x1ed40ce87c50026 0xec3df85610e3a 0x4e0278025005a 0x1d6a01dc4390139))) (q (q (w 0x21e2037cbdf042a 0x1d82042c19903ba 0x24c01640ab839a 0x99c30140138026) (w 0x4c0c540ad9002 0x3f409940c1804a 0x1ef44ed8b9901f6 0xb3c00e80250f8e)) (q (w 0x1ac439d80c10f7e 0x1ed410b804f0026 0xaf40f084e881e3 0xba4652825504b2) (w 0x104435386a90d6e 0x156c25d84fc81ef 0x175c2ea81f1078e 0x10e437c81810d5e)))) (q (q (q (w 0x1ef43e2805f1a5a 0x1adc2c28aeb0f8e 0x1efc16786a90e8a 0x3040278013005a) (w 0x17e3da8025023a 0x96400680350c99 0x55442e821517be 0xabc3e889cf1886)) (q (w 0x199435387c70f7a 0x1ed402f819d0822 0x47402787bf0026 0x3a41ec8008801b) (w 0xad41fe85730196 0x48c06485eb02b6 0x23473e89db0aca 0x1342b9403595d6))) (q (q (w 0x14ac1c685a300da 0x1ef404680350f76 0x48c26a89db15d6 0x942b287bf059e) (w 0x13c00980f1005a 0x1ba006c00d0182 0x1f1c3e889cf1886 0x340ce84110cca)) (q (w 0x4c3df811d0f6a 0x6043e6400d809e 0x2b7a009c14d0ffe 0x2f8c28a86d50646) (w 0x296c25b403583ba 0x34024802c809b 0xb62ad8868801b 0x1eca027c14b0f99))))) (q (q (q (q (w 0x51405a405f801a 0x2bc0b187b880db 0x1b2a037c7c50472 0x2bd40e8831d0dee) (w 0x1efc3e087bd11e6 0xfb421886a90d6e 0x1c7439c81db00d6 0x158431f8771194a)) (q (w 0x1bc3e08397004a 0x17c08e87b509b2 0x9b43c1406b80da 0x1ac3dc863f0876) (w 0x1b426c806f0f82 0x4743e084bd00be 0xc0c63687ba80d7 0x172468880d10e6e))) (q (q (w 0x18fc36e84310892 0x1ee43e283970d76 0x1ac02f87c510be 0x1f041cb806d0f7e) (w 0xe5c06c802a80bf 0x1ed43db805f0f82 0x5d2015c06b004a 0xab411981bb036a)) (q (w 0x343d982630006 0x2bac5ed814f09ca 0xac00687b31cfa 0x17e01287c50f6e) (w 0x343d980b10101 0x343d9816d049a 0x1ae01580251cfa 0x1f3418880dd0079)))) (q (q (q (w 0x13ec279814b0992 0x17412f840d0606 0xdac27f850b00b6 0x1ac0f38a0b0b06) (w 0x66c097872d0dd6 0x15f45c286a90d76 0x943db87b50a5a 0xac167843917b6)) (q (w 0x1ecc0918042807b 0x10e015801d001a 0x142c0ae82a9136d 0x282c0ce85830aae) (w 0x23fc349804303ce 0x2f6c01e87bf0d86 0xac3e2800d13b6 0x136c01287b70f6a))) (q (q (w 0x14ec051403d80be 0xf63e0805f007a 0x94021c26d1cf9 0xf4006802b0f66) (w 0x3402187b28057 0x17e11980e4807b 0x1ae0068def0f65 0x774154838f02bd)) (q (w 0xb2432986af0ffe 0x17c3e28ca5020a 0x1f1401587bd0b92 0x1ac3da800d0f66) (w 0xca036c0250f6e 0x1f1465281db0b92 0xac035806d0af2 0x52019c0250f6e))))))) (q (q (q (q (q (q (w 0xa9c3e3833504f2 0x3294082873103b6 0xac2b286a90d6e 0x1ed400687b30f8a) (w 0xcc29d80250f6e 0x1edc03082ec80d7 0x5b40158579004a 0x1ac436800d0f66)) (q (w 0x2baa019c0330a76 0x1ecc3e2802b00be 0x17e019800d004a 0x2a4335805b0001) (w 0x21043758b2300f2 0xb3c006802507b6 0x1f1400a84390016 0xcc167800d0f66))) (q (q (w 0x39f406187bd00be 0xdf2000c0250066 0xb9c27f84d903b6 0x15e43db87ff0136) (w 0x10e435486b70056 0x313a005c0250f8a 0x1efc26c819d009e 0x13e0158579003a)) (q (w 0x2e00e800b059d 0x136402781711aa1 0xb943ff809b09fe 0x1edc3da802b0016) (w 0xb3c21c800d0f66 0x2232005c0250f8a 0x8f403d81dd03c2 0x13e3cc885d0286)))) (q (q (q (w 0xb940ae817f0f99 0x1ffc02782ab0552 0x67420886950d5e 0x3421c800b1a3a) (w 0xb3c3db87b50f8a 0x17c019802509b6 0x24c01540018002 0x1aa435b87310f8e)) (q (w 0x401287b70f6a 0x60008025007a 0xb3428e400b850e 0x20e463f400d8002) (w 0x128c2d8878a804b 0xae00082d30dfe 0x210c1b182bb0e51 0x54443182e9057e))) (q (q (w 0x20cc3d588290206 0x1aa435b87dd1042 0x11c2019c6c30e26 0x20044b888710712) (w 0x1a7a01ec6c30e26 0x1bec43185510b36 0x39c654404f8d52 0x369417489df00bf)) (q (w 0x192c02788250f4e 0x13e35486fb0d6e 0xcc02782990a39 0x430681950056) (w 0xce07087b88057 0x3fc0ca803d0056 0x15045c3402b8c1a 0x91437f84a303ca))))) (q (q (q (q (w 0xf600080eb05a6 0xaa027c05f1b49 0x276a015c0b5001a 0x2d4006802b007a) (w 0xb4422f87d88057 0x14043e780010aa2 0xba202fc6a90e5a 0x46402f87a7009e)) (q (w 0x1aa437d86b70f8a 0x592027c001195e 0x277c04e82bf0882 0x1eac08182e902a2) (w 0x13c3ee88211066 0x1c4c35486fb0d6e 0x32bc4ed87b70d86 0x2d4006802b0002))) (q (q (w 0x120c19e81fe8057 0x209c2a986390a6a 0x35c0ea84cb104a 0x24fc07585bf0416) (w 0x4358873b0d86 0x20946c9883a809f 0x20bc2ce842a80bf 0x1863548745105a)) (q (w 0x1c4c26584211085 0x17f4413406b8d86 0x210a035c06b00db 0x20d40818559070a) (w 0x17c419406b80d6 0x1e604f8bb880df 0x13c0a3806f00d6 0x13e00081950f7e)))) (q (q (q (w 0x12ac3fc81a51c69 0x4643e38d9315fe 0x1ee354874f0d6e 0x1ec08187750eb1) (w 0x51c07581d7075e 0x4030806f00d6 0x1ef413f87c080f7 0x184037807b059e)) (q (w 0x1c4c0ca81a9009e 0x2027c0010d86 0x59c42d407b97ce 0x1aa4396850101f2) (w 0x1b603686c30e26 0xb203cc0790001 0x54410789270882 0x1dd402589df08b2))) (q (q (w 0x208441a810301ae 0x1d3c37d806d0fba 0x1cec36187130d52 0x1e4723802d8d62) (w 0x1bec3df807b028e 0x2d4015804f0d52 0x206174841a80db 0x51c3db82c30f8d)) (q (w 0x20415382a101d6 0x402786a90d6e 0xb3c13f87bc809f 0x1843618713009e) (w 0xac03687c10f8a 0x12c40eb402b816a 0x45f282a504ae 0x1b653d802a809f)))))) (q (q (q (q (q (w 0x1f043de8d930f8d 0x23611080008103 0x204dc1af0001 0x17a400040a98356) (w 0x3060778000815f 0x2061c0ed0001 0xa6c00040cb81d6 0x37614b800081a3)) (q (w 0x2070c2cb0001 0xa8400040e5853a 0x3a6151800081cf 0x2075c29f0001) (w 0xa9400040ed85a6 0x3c6005821e81df 0x68a07cc00b0435 0x8b400040fd8016))) (q (q (w 0x4760d480008237 0x2095c2cd0001 0xa640004133852a 0x51634080008287) (w 0x20a5cc0b0001 0x1d1c000415394de 0x57612b800082b7 0x20afcb030001)) (q (w 0x32bc000416384ca 0x59e488800082cb 0x20b6ccf10001 0x2c6b7416f8eee) (w 0x5fe69b800082e3 0x20c0cb5d0001 0x34d400041859a4e 0x62600582c6830f)))) (q (q (q (w 0x206fc00b01bd 0xfc000418b9c96 0x4460888000807f 0x20c7c7d30001) (w 0x256400041918fb2 0x6661118000832f 0x20cec28b0001 0x89400041a1851a)) (q (w 0x69e1fa80008347 0x195a0d4c6ff0001 0x27c00041ab8016 0x6b61478000813f) (w 0x20d7c2310001 0x167c00041b59506 0x6fe22d80008377 0x20e5c8cf0001))) (q (q (w 0x31c00041cd8562 0x2260448000818f 0x200cc0190001 0x42400041c38386) (w 0x73e11580008213 0x20e8c2b30001 0xae400040838106 0x766148800083ab)) (q (w 0x2083c1070001 0x1e4400041e5848a 0x6225800083d7 0x47a0f6c00b09dd) (w 0x2c07b411f8016 0x3de05a87be8017 0xcf4316814300a5 0x218c24188430aa2))))) (q (q (q (q (w 0x1bec3de8ca90996 0x1f0407b81950d52 0x14e0ca80f70102 0x364c19e81e50f8d) (w 0x1efc4ed87bd0f4a 0x2d40ca80530f82 0x36b40bc405380da 0x155c0db81b90b26)) (q (w 0x74a040c6a90e5a 0x6440a482a704ba 0x2465484830b2e 0x13c06080c30f82) (w 0x1aa437d816513b6 0x20bc2fe87a88187 0x5e6065817c81ef 0x1b402980c3009e))) (q (q (w 0x422027c0b50056 0x1ef43e380cb0996 0x13c3e087bf13b6 0xac03680530186) (w 0x1aa4361874f127e 0x3443e1402b816a 0x64019404f8c82 0x1354015811d009e)) (q (w 0x36c3df4053816a 0x65422e87c50f8e 0x135408e804f0f72 0x14e05a802b00a6) (w 0x177c3af813318fd 0x13540ad89d680db 0x32a42818e348187 0x1f1c30c87b7020a)))) (q (q (q (w 0x1cb437d87c10f7a 0x5240bd80c30d52 0x14c26a806d02b6 0x22029c02b016a) (w 0x1b61e988b7044e 0x22dc35486fb0219 0x212a061c4d50f82 0x1bac1d781c10862)) (q (w 0xcc35d815b0e3e 0x135406187b90032 0x1d42019c02b016a 0x1b140fc40c38df6) (w 0x1dbc1e9806d0bee 0x2d3c05d406d8e46 0x2ee3e1878f0006 0x30405783ab0ed1))) (q (q (w 0x1904391806d0176 0x2d426a87c1116e 0x4d2057c0330056 0x39c15382e90302) (w 0x1ee40bc86a90d6e 0xa9c53d86d68177 0x2bc05d817901ce 0x1d0a019c0530066)) (q (w 0xebc0a481c104ea 0x14e08e81d7037e 0x50c06582091771 0x14e167812300a6) (w 0x14a03cc0fb00f1 0xac01980b510fe 0x27e04f8aea80a7 0x1e9a029c03300a6))))))))) (q (q (q (q (q (q (q (q (w 0x1e43e087ad03ea 0xcc029809f00f6 0x1e66fc8e7c80a7 0x14c0ad814904ee) (w 0x2d426a802b0066 0x9a426583728057 0xebc105816d0b6e 0x47410881d704de)) (q (w 0x1ac439d814f000a 0xcc0a1851c8067 0x20b2029c60d01fe 0x9bc1d780ff187a) (w 0x47410881d70066 0x1ac439d814f000a 0x114741805e8067 0x9bc0a3863f01ee))) (q (q (w 0x14c01980d10196 0x6543e086a90e9e 0x1d743924033829e 0x13c029c39704d6) (w 0x13540a780330236 0xac05a811d0f82 0x9743ae81568067 0x13e0a7826f04d2)) (q (w 0x18fc07b84750089 0x13c00083b7028e 0x3bc13782a70196 0x1d3c3e0826101ca) (w 0x25c2000c14f0d52 0xa9c1d785b7020a 0x1cec13080e703ae 0xbb405640458d62)))) (q (q (q (w 0x1adc0ba878b03b6 0x23402280dd0d52 0xc0b580010416 0x53a000c261029e) (w 0x46c32087c100a6 0xac26a80330002 0x60158d25016a 0x1f1c15384ab039d)) (q (w 0x32c3e081a901d6 0xce13087c513b6 0x1f14019827f0235 0x1b0c38987bf0f82) (w 0xac00087bd059e 0x473e826d016a 0x6033802b04c2 0x84071884700c9))) (q (q (w 0x1eea010c0051bea 0xae3df87bd02ee 0x58c361893f032a 0xce000815d09ae) (w 0x39c15380ed0305 0x5740b1800d0066 0x2072019c4d70002 0x83c2ff844106be)) (q (w 0x1fbc08188350e56 0x205c3ee877501ae 0x24fc35487451042 0xba4358873b0d86) (w 0x11620886c100c2 0x154c24c8177104d 0x464432844106d6 0x1bec06b863f1952))))) (q (q (q (q (w 0x1cec361893f0d52 0x1fca027c06f0d62 0x1fca029c1370272 0x1ac0a388a3033a) (w 0x135c0e686a90df6 0x10e4066405f80de 0x17c032c01d059e 0x135c0e687bf00de)) (q (w 0x155c0d2818880bf 0x114027823b0aa6 0x1044360806b05d2 0x1bc361893f0242) (w 0xb5c022c06110ca 0xcc0e6819500be 0x190a027c00109ae 0xbc4104820b03b6))) (q (q (w 0x51c070805301d2 0x73435486fb005a 0x1efc03287c509ae 0xb63e284d7039a) (w 0x1b0417482a701cd 0x1b0c49f81210822 0xb416b84d7039a 0xb60008033009e)) (q (w 0x16f40618431011d 0x31fc00e87c10d52 0x4ac0e5801903aa 0xba41e240338152) (w 0x1b0415380ed1952 0x13e35486fb0822 0x14e0b087530821 0x10c421c808f0f71)))) (q (q (q (w 0x14c62c85bd0186 0x7540c780eb0f6e 0xcc054811d009e 0xb400087c10d52) (w 0x4c43e0402d8f8a 0xb3c3df87bd0f76 0xb60548001005a 0x13c36082e90ff9)) (q (w 0x276c019c2a70822 0x39c00080ed02be 0x4121802d805a 0x1f0430787bc809f) (w 0x13c16784390f8e 0x90a016c02d0f8a 0x2a4000800d801a 0x172c241862e809f))) (q (q (w 0x16242c585ff1a7a 0x14e2a886a90e8a 0x17e4108177102d 0x206a029c0531b49) (w 0x17c029882502ee 0x183407f88650c92 0x2a40a1804f008a 0x1b0c49f802d032a)) (q (w 0x24a40b140458002 0x135c006804f825a 0x1eda006c001005a 0x94072405f9b4a) (w 0x13c02280330296 0x34000802d09ae 0x1ef2006c0010486 0x1aa439687c10a36)))))) (q (q (q (q (q (w 0x6400b81530aa2 0x363e2800d0002 0x2f6c02985010b1d 0x1cb401987b70f7a) (w 0x343e287c10d52 0x3600082430002 0x7404f8019018d 0x1f040fa87bc804b)) (q (w 0x341678025027e 0x20407e400d8002 0x24fc0bb8689006e 0x1dc436180d90642) (w 0x2f6c3df87bb0e4a 0x2d453d87c10f7a 0x41218001001a 0x940ec8794804b))) (q (q (w 0x42a006c067001a 0x2e413784310416 0xdec31f84cb0a02 0x1b0c389881b1026) (w 0x53c3e086b10e76 0x1ee4105826e804b 0x1f14479827f023e 0x183407f80250f7a)) (q (w 0x1f040a786c30e26 0x9fc3e240258486 0x9416787bf0f7a 0x9636187130f82) (w 0x9bc01082ef02d9 0x332001c0030aca 0x1f1400a8003147e 0x2d40068001004a)))) (q (q (q (w 0x4440e8897e8007 0x243413780b70012 0xc08d808902de 0x3400080b509aa) (w 0x1e6a000c00d1a4a 0x65407340039356 0x3648e864e8013 0x5a2000c0a30001)) (q (w 0x8d42588087000a 0x152a002c1cb0032 0x393c07a40158272 0x38400a4021819e) (w 0x49c01040158a76 0x52413a8015028e 0x164eb80050002 0x1ef200ac1730d61))) (q (q (w 0x3a2010c1e710f2 0x30c40b840258416 0x1b0c3498020805b 0x1edc6ee82a70012) (w 0x83c12a40098f66 0x400487c08043 0x4043db4009800a 0x1f043d9852d0f7a)) (q (w 0x1b0c34986a90d6e 0xce00086b10cbe 0x1efc0aa8e8b0da5 0xb3c00080330f7a) (w 0x1600280090f66 0x276c73e80ed012d 0x6ca004c01d0246 0x2dac11a8335000e))))) (q (q (q (q (w 0x1e0af81cb0256 0x1e22019c0690009 0x1adc43185510082 0x65401240418d52) (w 0x10412a82a7004b 0x1ecc3df86d702aa 0x1ac432f87b70f7a 0x400280070066)) (q (w 0x132003c0050126 0xba42ff86010652 0x245a020c6b70e8a 0x210c007855b0072) (w 0x4448c400f90c6 0x16cc0108219001e 0x23cc0aa8151124a 0x24743e287bf0f8e))) (q (q (w 0x197c36187130f7a 0x1ecc00086b10e76 0x11ca007c0070066 0x15442d383a30166) (w 0xe241c387b90a62 0x13fc29d8e8b155a 0x1efc47985ab124a 0x1b0c389893f0f7a)) (q (w 0x3c00380010066 0x1efa003c7b3000a 0x1ecc3de80690fae 0x140008007059e) (w 0x91c473400582ce 0x2df407440078386 0x1f041388140801f 0x4603486a90e8a)))) (q (q (q (w 0x1f040a482770281 0x1a400886a90e8a 0xce2e680408023 0xb201cc0990825) (w 0x1cd40f381a50582 0x1edc3e081550042 0x4429687bd0f8e 0x1b0c34986a90d6e)) (q (w 0x403486b10cbe 0xc7c31640118f66 0x159c0f588a10286 0xcda010c5771256) (w 0x4ac45187830b76 0x1c5c3e0402d8022 0x1edc35486b7196e 0x460088001005a))) (q (q (w 0xe1c0dd85590f35 0x40aa86d30a76 0xb406287c0805b 0x1f1c47986c3127e) (w 0x55400887bf0da6 0x3292016c0010f7a 0xe2429b8045838e 0x1b4c36188f3127e)) (q (w 0x1edc3de81550f7e 0xb60008011005a 0x70c04582410469 0x14e1f286d2809f) (w 0x1eda022c155008a 0x1ef43df8045009e 0x4002802d0c1a 0x124008c7b30022))))))) (q (q (q (q (q (q (w 0x1163518000805b 0x4ac00389d70f15 0x1c40168001008a 0x78401940078022) (w 0x1f1435487b71476 0xce0388010805b 0x38409c80cb0105 0x32a4121886b0906)) (q (w 0x12f43db87c117b6 0x1c35d88a90f82 0x1562027c0010a76 0x1aa43a7892716ea) (w 0x247410281bb0f36 0x16142bc8289005a 0x13643e3853b009e 0x4426d80010066))) (q (q (w 0xf40b24007800e 0xb652d80568023 0x400382610d45 0x41201ec0490067) (w 0x1aec454804b005a 0x12e0b68184805b 0x13e0e381c900a5 0x75c02c804701dd)) (q (w 0x11c0658002808f 0x412001c2610f6e 0x14440e288630c22 0x17e42e986770e2a) (w 0x7840ee86b10e22 0xc0154047994a 0x1d6410583af038e 0x1f1c65280470c9e)))) (q (q (q (w 0x1ae4360871d0126 0x1a43df88f30822 0x9843db80330b0a 0xf43de8001000e) (w 0x80c0258aac8007 0x84094807d0a76 0x15dc0018001000e 0x86019803d09ae)) (q (w 0x1edc0ee81e101a9 0x1f1c6598ca504c2 0x104445486c10042 0x1c13087b70d76) (w 0x8600187c50002 0x9843db804f1949 0x401087bf000e 0x3ca015c03d0f7a))) (q (q (w 0x1d6403f80f90d32 0x18342e68cb3001a 0x104447986c10056 0x1ef400187c50042) (w 0x94400087b7007a 0x276a001c00704c2 0x1e00180090196 0x8c3ad831d0d35)) (q (w 0x522004c0cb00e6 0x9cc3e5830502f6 0x17e40048027067a 0x400182cf003a) (w 0x10e44cd40098196 0x282c2ae80090f8a 0x1b74454872d168e 0x1aec35485830f7e))))) (q (q (q (q (w 0xb3c00387c7095a 0x79c0018e7d13b6 0xa004c0010f6e 0x1d6c231400d80f2) (w 0x187c0cd812f014a 0x1eec1dd800d0f8a 0xb3c00e87b30012 0x2f6c00087c10006)) (q (w 0x12b403887be8013 0xa12006c7c10f8e 0x2ed43ad838900ea 0x4bc37586f508c6) (w 0x1eec35d88810336 0x1f1421c800d000e 0xc16780090086 0x43db87c103ce))) (q (q (w 0x12e4066400797b6 0x7406980cb0f76 0x9b40024009859e 0x1edc5ed800909ca) (w 0x40018e7d13b6 0x7c0da4007800e 0x18043e385cb001b 0x124003401f9336)) (q (w 0x1f1421c801e8043 0x276c004800504da 0x1aa43a280071cfa 0x1600182cf0042) (w 0x10e400e80190f25 0x141678a7b0f8a 0x10ec31940038006 0x1e1848038800b)))) (q (q (q (w 0x3294004c1dd0015 0x7e03487c08017 0x231a010c0030361 0x8e3c787c30332) (w 0xc00080ab021d 0x1f142e4809c804f 0x9e73e87b7004e 0x2f6c241843f05b9)) (q (w 0x1ee421d88b51406 0x1edc3c188a9004e 0x1f1a013ce7d0d76 0x1edc2f78027005a) (w 0x9e73e80010f06 0x23fc29a81c712bd 0x202c37d87010e36 0xb602689b68057))) (q (q (w 0xc000800900bd 0x14e43b740098f66 0xce00c80bd02fe 0x5540ef80a104b1) (w 0x1ecc01987bd0bca 0x1044353800107a6 0x9842be80190052 0xce0138003017a)) (q (w 0x10c408a88590735 0x172c0c385bd03f6 0x5c0a981970a7a 0xa435487450066) (w 0x984034857d0f82 0x9c00180bd0032 0x1e7401080168053 0x246c3c140218006)))))) (q (q (q (q (q (w 0x172c35487450f8a 0x4ac2bc8021007e 0xa40138019017a 0x17ac43b80508043) (w 0x30409e813b155a 0x8c00883d30ede 0x6435281af04c2 0x69c0958a7b0502)) (q (w 0x460018027017a 0x10c400a86010fbd 0x70c10585bd03f6 0x1aa40cb87450b96) (w 0x135453d8011002e 0x984000802118d6 0x9c00180bd0032 0x150c0d740118052))) (q (q (w 0x64c09d8ce30752 0x9c13087370ed2 0x2fa00cc00307a6 0x1bec30380950992) (w 0x1f043de8261031a 0x64000807100d2 0xc1e98027017a 0x1ecc00880690486)) (q (w 0x1f1200cc02704c2 0x1c43c187bd1b6e 0x6600c80690f82 0x1e0c7458bdb0009) (w 0x6400d87b900d2 0x16038802704c2 0x214a003c0070001 0x2324287865d03d2)))) (q (q (q (w 0x1bf40de82c503c6 0x1d445028ccf098e 0x4ec3cd8431092e 0x68c01183d30196) (w 0x17e4000802704c2 0x443e387bf0006 0xaa00cc397000a 0x400c87bb040e)) (q (w 0x1400887c70f7e 0x10ec31f4019872e 0x1f043c180190f72 0x136c002801103fa) (w 0x6601380bd0af2 0x3ac3dd82f70121 0x964105801b0c82 0x13540018181002a))) (q (q (w 0x1bc4358865f02aa 0x9843d987bd0d72 0x4400c8001004e 0x1240894015800a) (w 0x1b43d14019802a 0x13543de87c5024a 0x4400280150032 0x1601382610006)) (q (w 0x1c43de81550491 0x6ec13087b30002 0x140938e5914f6 0x82c3304011804e) (w 0x1ecc00080110342 0x384130801d0036 0x160138005024e 0x1a402240119bde))))) (q (q (q (q (w 0x5540f68254802b 0x174052802e8033 0xc00080071bf6 0x5541678599006e) (w 0x1c44349801f0002 0x1ac4361865f0dce 0x1edc00a87b30a5a 0x6e0018b850f7a)) (q (w 0x319a00fc0b10009 0x26c00f814504c6 0x6c0028003020e 0x191a00ac01513b6) (w 0x6e0028273155a 0x7e07684a30f39 0x1f1a010c0490089 0x55402280930016))) (q (q (w 0x1edc3d980210f7a 0x2005c0030002 0x6632f80030032 0x1cdc3de80a11241) (w 0x2743dc84310092 0x1a8c358865f0076 0x1ecc3db80030002 0x184417040218f8a)) (q (w 0x7140ee871d0082 0x1aa425e814d02aa 0x2402f86d70ac2 0x1ecc3db80010f8e) (w 0x2600a87bf0f8a 0xc431585e50601 0xc2bc8ddb002e 0x6402a8254802f)))) (q (q (q (w 0x1ee400b87bd02aa 0xa9c32f876b0076 0x201c0ed81dd03c2 0x1a8c02f86d70d62) (w 0x1ecc3e280090042 0x44000800b0f6e 0x45c26a882a8013 0x1400f80ed083e)) (q (w 0x2400189db003a 0x2f6c311400b802a 0x1edc575801b0f82 0x2c3e386a90e5a) (w 0x243d980150f7e 0xa9c00740118002 0x166425d819509e2 0x4354872d0c46))) (q (q (w 0x17ac5568d04801f 0x3240aa800f0f82 0x4426a87bd02b6 0x276c09180050196) (w 0x1edc57587bf0006 0x1a4c358865f0f8e 0x243d9800b0d86 0x37a007c0150002)) (q (w 0xef4204830b00b6 0x3ec3778063000e 0x197c2b086f113b6 0xb3c35887110dce) (w 0x243dd80150002 0x443de800b05ee 0x1512003c7b3001e 0x1adc3db87c109c6)))))))) (q (q (q (q (w 0x435785cb0d52 0x1c3e28439002a 0x172c0068009059e 0x1f1421c89db0d5e) (w 0x2e00482cf000e 0x79c311850b02b1 0x1ffc3db87c1135e 0x1aa439682cf0872)) (q (w 0x94009400d8f7e 0x4bc193804d1b82 0xd44db82a70c26 0xc000845d0196) (w 0x1ac4373865f0ffe 0x10e435785d70baa 0x67c0538a4e801f 0x4c12c807701e2))) (q (q (w 0xc000814d1b82 0xb2008c6b10cbe 0x1eec23083270dc6 0x1ffc3db89db001e) (w 0x175c008800d0b0a 0x10e400587c70d5e 0x43d980070f8a 0x2416780150f7e)) (q (w 0x96403b81aa801b 0x340aa808504aa 0x197c34985d70022 0x1f1c35886c30d5e) (w 0x1f143db84390016 0xb3c00187b3000e 0x5400080090f7e 0xc0d68000800f)))) (q (w 0x1c13480048003 0xc0c580008007 0x5400489db000e 0x51146) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h48 h55 h59 h61 h79 h86 h92 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569185 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4077,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1226,(R u98 Z2161 98),(R (R Z3094 u28 28) u59 59)⟩,⟨(R u65 Z437 65),(R u92 Z1444 92),(R Z2328 u125 125),Z3496⟩,⟨Z687,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2652,Z3761⟩,⟨(R u18 Z983 18),Z1955,(R u127 Z2850 127),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1262,Z2211,Z3221⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),Z2364,Z3572⟩,⟨Z723,(R u34 Z1801 34),Z2691,Z3808⟩,⟨Z1043,(R u48 Z2031 48),Z2908,Z3946⟩⟩,⟨⟨(R u65 Z227 65),(R u92 (R u82 Z1316 82) 92),(R u48 Z2235 48),(R u63 Z3269 63)⟩,⟨(R Z564 u79 79),Z1515,(R u48 (R Z2458 u47 47) 48),Z3619⟩,⟨(R (R Z828 u79 79) u112 112),(R u39 Z1855 39),Z2736,Z3849⟩,⟨(R u18 Z1094 18),Z2083,(R (R Z2959 u123 123) u125 125),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z362 7),(R u92 Z1421 92),Z2285,Z3335⟩,⟨(R Z640 u15 15),(R Z1552 u86 86),(R (R Z2615 u55 55) u59 59),Z3704⟩,⟨Z949,(R u34 Z1910 34),(R Z2776 u50 50),Z3884⟩,⟨Z1187,(R Z2115 u97 97),Z2994,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4119,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1230 u86 86),Z2174,(R u92 Z3117 92)⟩,⟨(R u65 Z447 65),Z1452,(R u48 Z2332 48),Z3517⟩,⟨Z701,(R u39 Z1763 39),Z2664,Z3765⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u39 (R u7 Z1971 7) 39),Z2872,Z3925⟩⟩,⟨⟨⟨Z176,Z4158,Z176,Z176⟩,Z1271,(R Z2219 u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z533 u15 15),Z1501,(R Z2376 u112 112),Z3589⟩,⟨(R u48 Z792 48),(R u34 Z1813 34),(R Z2697 u114 114),Z3817⟩,⟨Z1063,(R (R Z2059 u103 103) u112 112),Z2912,Z3956⟩⟩,⟨⟨(R Z244 u71 71),(R u92 (R u82 Z1325 82) 92),(R u48 Z2242 48),(R u63 Z3273 63)⟩,⟨Z600,Z1527,Z2488,Z3639⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),Z1872,(R Z2748 u125 125),Z3861⟩,⟨(R u7 Z1135 7),Z2091,(R (R Z2964 u123 123) u125 125),Z4017⟩⟩,⟨⟨(R Z401 u71 71),(R u92 Z1428 92),(R (R Z2302 u47 47) u61 61),Z3422⟩,⟨Z653,(R (R Z1629 u28 28) u31 31),Z2623,Z3721⟩,⟨Z953,(R u34 Z1918 34),Z2782,Z3896⟩,⟨Z1192,(R u34 Z2122 34),Z3001,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1242,(R (R Z2195 u47 47) u59 59),Z3195⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),(R u48 Z2342 48),Z3536⟩,⟨Z713,Z1780,(R Z2673 u50 50),Z3787⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u39 Z2014 39),(R Z2881 u55 55),Z3935⟩⟩,⟨⟨⟨Z186,Z4162,Z186,Z186⟩,Z1280,Z2223,(R Z3229 u128 128)⟩,⟨Z546,Z1506,(R Z2381 u112 112),Z3596⟩,⟨(R u48 Z797 48),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3828⟩,⟨(R (R Z1070 u81 81) u86 86),Z2065,(R (R Z2933 u59 59) u61 61),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1341,Z2258,Z3319⟩,⟨Z613,Z1533,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3661⟩,⟨Z926,Z1888,Z2753,Z3874⟩,⟨(R Z1177 u95 95),Z2097,Z2969,Z4030⟩⟩,⟨⟨Z405,(R u92 Z1433 92),Z2309,Z3452⟩,⟨(R Z665 u79 79),(R (R Z1656 u95 95) u128 128),Z2636,Z3735⟩,⟨Z963,(R u98 Z1937 98),(R (R Z2802 u86 86) u114 114),Z3902⟩,⟨Z1205,(R u34 Z2134 34),(R Z3013 u114 114),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1251,Z2201,(R Z3199 u61 61)⟩,⟨Z489,Z1481,Z2354,Z3553⟩,⟨Z719,(R (R Z1794 u97 97) u103 103),Z2681,Z3800⟩,⟨Z1027,(R u48 (R u39 Z2020 39) 48),Z2897,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4166,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1288,(R u48 Z2229 48),(R u63 Z3265 63)⟩,⟨Z558,Z1510,(R u48 Z2448 48),Z3615⟩,⟨Z817,(R u98 Z1840 98),Z2727,Z3835⟩,⟨(R u18 Z1081 18),Z2074,Z2946,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2271 u112 112),Z3325⟩,⟨Z628,Z1542,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3680⟩,⟨Z937,(R (R Z1901 u97 97) u103 103),Z2761,Z3880⟩,⟨(R (R Z1181 u71 71) u95 95),Z2109,(R Z2989 u50 50),Z4044⟩⟩,⟨⟨(R u1 Z421 1),(R u92 Z1439 92),(R Z2323 u125 125),Z3489⟩,⟨(R Z670 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2644 u123 123),Z3756⟩,⟨(R Z967 u81 81),(R u98 Z1944 98),(R u127 Z2837 127),Z3913⟩,⟨Z1216,(R u98 Z2152 98),Z3071,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1227,(R u98 Z2163 98),(R (R Z3096 u28 28) u59 59)⟩,⟨(R u65 Z440 65),(R u92 Z1445 92),Z2329,Z3498⟩,⟨Z694,Z1746,Z2653,Z3762⟩,⟨(R u82 Z997 82),(R u39 Z1959 39),(R Z2855 u103 103),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4155,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1265,Z2214,Z3222⟩,⟨Z522,(R Z1498 u125 125),Z2365,Z3575⟩,⟨Z777,(R u34 Z1802 34),Z2692,Z3810⟩,⟨(R Z1044 u17 17),Z2053,(R Z2909 u128 128),Z3950⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R u48 Z2236 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z565,Z1516,(R u48 (R Z2459 u47 47) 48),Z3620⟩,⟨(R u18 Z891 18),(R u39 Z1866 39),Z2738,Z3854⟩,⟨Z1129,(R Z2086 u33 33),(R (R Z2960 u123 123) u125 125),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z363 7),(R u92 Z1423 92),(R (R Z2297 u47 47) u61 61),Z3337⟩,⟨Z650,Z1606,(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨Z950,(R u34 Z1911 34),(R Z2778 u50 50),Z3885⟩,⟨Z1189,(R Z2116 u97 97),Z2995,Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,Z1235,Z2179,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1455,(R u48 Z2333 48),Z3521⟩,⟨Z705,(R u39 Z1764 39),Z2665,Z3773⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2875,Z3929⟩⟩,⟨⟨⟨Z177,Z4159,Z177,Z177⟩,Z1273,(R Z2220 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z534 u15 15),Z1502,(R Z2377 u112 112),Z3591⟩,⟨(R u48 Z793 48),(R u98 Z1826 98),(R Z2699 u114 114),Z3823⟩,⟨Z1064,(R (R Z2061 u103 103) u112 112),Z2920,Z3957⟩⟩,⟨⟨Z275,(R u92 (R u82 Z1328 82) 92),Z2252,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u92 Z605 92),Z1529,Z2499,Z3641⟩,⟨Z917,(R Z1877 u33 33),(R Z2750 u125 125),Z3866⟩,⟨(R (R Z1151 u31 31) u55 55),Z2093,Z2965,Z4019⟩⟩,⟨⟨(R Z402 u71 71),(R u92 Z1429 92),Z2303,Z3427⟩,⟨Z654,(R Z1630 u31 31),Z2624,Z3722⟩,⟨Z960,(R u34 Z1922 34),Z2787,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1197,(R u34 Z2125 34),Z3003,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1245,(R (R Z2196 u47 47) u59 59),Z3196⟩,⟨Z460,(R (R Z1473 u31 31) u61 61),(R u48 Z2343 48),Z3540⟩,⟨Z716,Z1781,Z2678,Z3789⟩,⟨(R u82 Z1012 82),(R u48 (R u39 Z2016 39) 48),(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨Z194,Z4163,Z194,Z194⟩,(R Z1282 u81 81),(R u48 Z2224 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z547,Z1507,(R u127 Z2420 127),Z3602⟩,⟨(R Z798 u15 15),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3829⟩,⟨(R (R Z1072 u81 81) u86 86),Z2067,(R (R Z2934 u59 59) u61 61),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z304 7) 39),Z1355,Z2259,Z3321⟩,⟨Z618,Z1536,Z2525,Z3665⟩,⟨Z934,Z1898,Z2755,Z3875⟩,⟨(R Z1178 u71 71),Z2102,Z2972,Z4032⟩⟩,⟨⟨Z406,(R u92 Z1436 92),Z2311,Z3471⟩,⟨(R Z666 u79 79),(R u34 Z1719 34),(R Z2641 u123 123),Z3738⟩,⟨(R Z964 u81 81),(R u98 Z1938 98),(R (R Z2804 u86 86) u114 114),Z3903⟩,⟨Z1213,(R u98 Z2145 98),(R Z3015 u114 114),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1256 u17 17),Z2203,(R Z3200 u61 61)⟩,⟨Z497,Z1490,Z2361,Z3559⟩,⟨Z720,(R (R Z1795 u97 97) u103 103),Z2682,Z3801⟩,⟨Z1032,(R u39 Z2021 39),Z2898,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4167,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1293 18),(R u48 Z2230 48),(R u63 Z3266 63)⟩,⟨(R Z559 u79 79),Z1512,(R u48 Z2450 48),Z3616⟩,⟨Z820,Z1850,Z2729,Z3837⟩,⟨(R u18 Z1083 18),Z2076,Z2947,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),(R (R Z1367 u31 31) u59 59),(R Z2275 u112 112),Z3327⟩,⟨Z637,Z1545,Z2594,Z3684⟩,⟨(R Z940 u17 17),(R (R Z1904 u97 97) u103 103),Z2762,Z3881⟩,⟨Z1182,(R Z2111 u97 97),(R Z2990 u50 50),Z4045⟩⟩,⟨⟨(R u1 Z423 1),(R u92 Z1440 92),(R Z2325 u125 125),Z3491⟩,⟨Z671,(R u98 Z1735 98),(R Z2645 u123 123),Z3758⟩,⟨Z970,(R u98 Z1948 98),(R u127 Z2841 127),Z3914⟩,⟨Z1217,(R u98 Z2154 98),Z3085,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1228,Z2166,Z3111⟩,⟨(R u65 Z443 65),(R u92 Z1446 92),(R u48 Z2330 48),Z3500⟩,⟨Z695,(R u39 Z1751 39),Z2655,Z3763⟩,⟨(R u92 (R u82 Z998 82) 92),(R u39 (R u7 Z1962 7) 39),Z2859,Z3923⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,Z1267,(R Z2217 u123 123),Z3223⟩,⟨Z528,(R (R Z1499 u95 95) u125 125),Z2374,Z3578⟩,⟨Z789,(R u34 Z1810 34),Z2693,Z3813⟩,⟨(R Z1046 u17 17),Z2056,(R Z2910 u128 128),Z3951⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1322 82),(R u48 Z2240 48),(R u63 Z3271 63)⟩,⟨Z593,Z1519,(R u48 (R Z2460 u47 47) 48),Z3632⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1867 39),Z2739,Z3858⟩,⟨Z1130,(R Z2088 u33 33),(R (R Z2961 u123 123) u125 125),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z395,(R u92 Z1424 92),(R (R Z2299 u47 47) u61 61),Z3339⟩,⟨Z651,Z1620,(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨Z951,(R u34 Z1916 34),(R Z2779 u50 50),Z3886⟩,⟨Z1190,Z2117,Z2997,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4121,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1236,(R (R Z2191 u47 47) u59 59),Z3177⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2339,Z3524⟩,⟨Z706,(R u39 Z1765 39),(R Z2670 u50 50),Z3774⟩,⟨(R u82 Z1009 82),Z2011,Z2878,Z3930⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,Z1274,(R Z2221 u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z541,Z1503,(R Z2378 u112 112),Z3594⟩,⟨(R u48 Z795 48),(R u98 Z1827 98),Z2700,Z3826⟩,⟨Z1065,(R (R Z2062 u103 103) u112 112),Z2922,Z3959⟩⟩,⟨⟨Z288,(R u92 (R u82 Z1329 82) 92),Z2253,Z3317⟩,⟨Z606,Z1530,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3642⟩,⟨Z922,Z1886,(R Z2751 u125 125),Z3868⟩,⟨Z1156,Z2094,Z2966,Z4024⟩⟩,⟨⟨(R Z403 u71 71),(R u92 Z1430 92),Z2306,Z3445⟩,⟨Z663,(R (R Z1631 u28 28) u31 31),Z2630,Z3724⟩,⟨Z961,(R u98 Z1932 98),Z2793,Z3900⟩,⟨Z1200,(R u34 Z2128 34),Z3004,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,Z2197,Z3197⟩,⟨Z472,Z1478,(R u48 Z2344 48),Z3543⟩,⟨Z717,Z1782,Z2679,Z3794⟩,⟨Z1023,(R u39 Z2017 39),(R Z2884 u55 55),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4164,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1285 u81 81),Z2226,(R u127 Z3260 127)⟩,⟨Z548,Z1508,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3613⟩,⟨Z814,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3830⟩,⟨(R (R Z1074 u81 81) u86 86),Z2068,(R (R Z2935 u59 59) u61 61),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2265,Z3323⟩,⟨Z624,Z1538,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3668⟩,⟨Z935,(R (R Z1899 u97 97) u103 103),Z2756,Z3877⟩,⟨(R (R Z1179 u71 71) u95 95),Z2103,Z2977,Z4035⟩⟩,⟨⟨(R u1 Z417 1),(R u92 Z1437 92),Z2313,Z3473⟩,⟨(R Z667 u79 79),(R u34 Z1720 34),(R Z2642 u123 123),Z3739⟩,⟨(R Z965 u81 81),(R u98 Z1942 98),(R (R Z2805 u86 86) u114 114),Z3908⟩,⟨Z1214,(R u98 Z2148 98),(R Z3016 u114 114),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1259 u17 17),Z2207,(R Z3201 u61 61)⟩,⟨Z498,(R (R Z1495 u95 95) u125 125),Z2362,Z3560⟩,⟨Z721,Z1799,Z2683,Z3803⟩,⟨Z1038,(R u48 Z2025 48),(R Z2906 u128 128),Z3944⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),Z2231,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z560 u79 79),Z1513,(R u48 Z2453 48),Z3617⟩,⟨(R (R Z825 u79 79) u112 112),Z1852,Z2730,Z3847⟩,⟨(R u18 Z1087 18),Z2077,Z2948,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),(R u92 Z1370 92),Z2276,Z3328⟩,⟨Z638,(R Z1547 u86 86),Z2597,Z3686⟩,⟨(R Z941 u17 17),Z1905,Z2767,Z3882⟩,⟨Z1184,(R Z2112 u97 97),(R Z2991 u50 50),Z4046⟩⟩,⟨⟨(R u1 Z424 1),(R u92 Z1441 92),(R Z2326 u125 125),Z3493⟩,⟨Z674,(R u98 Z1736 98),(R Z2646 u123 123),Z3759⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),(R u127 Z2843 127),Z3916⟩,⟨Z1218,(R u98 Z2157 98),(R Z3092 u59 59),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1229 u86 86),Z2170,(R u92 Z3113 92)⟩,⟨(R u65 Z446 65),Z1447,(R u48 Z2331 48),Z3505⟩,⟨Z700,(R u39 Z1752 39),Z2656,Z3764⟩,⟨(R u82 Z1000 82),(R u39 (R u7 Z1965 7) 39),Z2871,Z3924⟩⟩,⟨⟨⟨Z175,Z4157,Z175,Z175⟩,Z1268,Z2218,(R (R Z3224 u125 125) u128 128)⟩,⟨Z532,Z1500,Z2375,Z3579⟩,⟨(R u48 Z790 48),(R u34 Z1811 34),(R Z2696 u114 114),Z3816⟩,⟨(R Z1048 u17 17),(R (R Z2058 u103 103) u112 112),(R Z2911 u128 128),Z3955⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),(R u48 Z2241 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z595,Z1525,(R u48 Z2461 48),Z3635⟩,⟨(R u82 Z907 82),(R u39 Z1868 39),(R Z2747 u125 125),Z3860⟩,⟨(R u7 Z1132 7),(R Z2089 u33 33),(R Z2963 u125 125),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R Z400 u71 71),(R u92 Z1425 92),(R (R Z2300 u47 47) u61 61),Z3341⟩,⟨Z652,(R (R Z1628 u28 28) u31 31),(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨Z952,(R u34 Z1917 34),Z2781,Z3895⟩,⟨Z1191,(R u34 Z2119 34),Z2998,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1239,(R (R Z2193 u47 47) u59 59),Z3194⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R u48 Z2341 48),Z3525⟩,⟨Z707,(R Z1770 u33 33),(R Z2671 u50 50),Z3784⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u48 (R u39 Z2013 39) 48),(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,Z1277,(R Z2222 u123 123),(R Z3228 u125 125)⟩,⟨Z542,Z1504,(R Z2379 u112 112),Z3595⟩,⟨(R u48 Z796 48),(R u98 Z1828 98),Z2706,Z3827⟩,⟨Z1069,Z2064,Z2932,Z3960⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u82 Z1332 82),Z2257,Z3318⟩,⟨(R u92 Z610 92),Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3651⟩,⟨Z924,Z1887,(R Z2752 u125 125),Z3873⟩,⟨(R (R Z1176 u71 71) u95 95),Z2096,Z2968,Z4028⟩⟩,⟨⟨(R Z404 u71 71),(R u92 Z1432 92),Z2307,Z3446⟩,⟨Z664,(R u92 Z1649 92),Z2632,Z3733⟩,⟨Z962,(R u98 Z1936 98),(R (R Z2801 u86 86) u114 114),Z3901⟩,⟨Z1202,(R u34 Z2131 34),Z3010,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4129,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1248,Z2200,(R Z3198 u61 61)⟩,⟨Z486,Z1479,(R u48 Z2345 48),Z3546⟩,⟨Z718,Z1792,Z2680,Z3799⟩,⟨Z1025,(R u48 (R u39 Z2019 39) 48),Z2888,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4165,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1286 u81 81),(R u48 Z2228 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z554,Z1509,(R u48 Z2446 48),Z3614⟩,⟨Z815,(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3831⟩,⟨(R u18 Z1077 18),Z2070,(R (R Z2938 u59 59) u61 61),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u39 (R u7 Z307 7) 39),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2269,Z3324⟩,⟨Z625,Z1539,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3670⟩,⟨Z936,(R (R Z1900 u97 97) u103 103),Z2757,Z3878⟩,⟨(R (R Z1180 u71 71) u95 95),Z2106,Z2978,Z4040⟩⟩,⟨⟨(R u1 Z420 1),(R u92 Z1438 92),Z2315,Z3488⟩,⟨(R Z668 u79 79),(R u34 Z1723 34),Z2643,Z3745⟩,⟨(R Z966 u81 81),(R u98 Z1943 98),(R u127 Z2834 127),Z3912⟩,⟨Z1215,(R u98 Z2151 98),(R Z3017 u114 114),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1260 u17 17),Z2209,Z3220⟩,⟨(R Z509 u66 66),(R (R Z1496 u95 95) u125 125),Z2363,Z3561⟩,⟨Z722,(R u34 Z1800 34),Z2690,Z3806⟩,⟨Z1039,(R u48 Z2028 48),(R Z2907 u128 128),Z3945⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),Z2233,(R u63 Z3268 63)⟩,⟨(R Z561 u79 79),Z1514,(R u48 (R Z2456 u47 47) 48),Z3618⟩,⟨(R (R Z826 u79 79) u112 112),(R u39 Z1854 39),Z2733,Z3848⟩,⟨(R u18 Z1089 18),Z2080,Z2958,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z353,(R (R Z1393 u95 95) u123 123),Z2283,Z3333⟩,⟨(R Z639 u15 15),(R Z1548 u86 86),Z2598,Z3697⟩,⟨Z948,(R u34 Z1906 34),Z2768,Z3883⟩,⟨Z1186,(R Z2114 u97 97),Z2992,Z4048⟩⟩,⟨⟨(R u1 Z426 1),(R u92 Z1443 92),(R Z2327 u125 125),Z3495⟩,⟨Z675,(R u98 Z1739 98),Z2647,Z3760⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),(R u127 Z2847 127),Z3917⟩,⟨Z1225,(R u98 Z2160 98),(R (R Z3093 u28 28) u59 59),Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
