import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2573735 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1396146674501828630) (lf 1071986469458690250) (lf 136349643374616)) (node (lf 14161240211) (lf 105565801365660) (lf 13724918087124272185396) (lf 14161240211)) (node (lf 2214830097) (lf 15906611405) (lf 3162383) (lf 2214830097)) (node (lf 7315365933) (lf 8389369885) (lf 3162467) (lf 7315365933))) (node (node (lf 9731907719) (lf 35737953542169) (lf 139104396091627) (lf 136351119769646)) (node (lf 3691175943) (lf 106115489988768) (lf 13872528070710125068344) (lf 3691175943)) (node (lf 864779649611399312) (lf 63227623530515) (lf 3211559) (lf 864779649611399312)) (node (lf 35737416622125) (lf 14564335777) (lf 3375473) (lf 35737416622125))) (node (node (lf 13624500363) (lf 33539064487979) (lf 62129722499121) (lf 1572928)) (node (lf 1269787) (lf 5436416071) (lf 14020102025498287898684) (lf 1269787)) (node (lf 127005338427527) (lf 16443482325) (lf 3359035) (lf 127005338427527)) (node (lf 16174817457) (lf 1612345848116297798) (lf 3391869) (lf 16174817457))) (node (node (lf 936845489248239752) (lf 35738222026797) (lf 1666395641519816754) (lf 136354877866086)) (node (lf 85837127663781805736280076) (lf 129206375243915) (lf 8658034801) (lf 85837127663781805736280076)) (node (lf 58827831877675) (lf 136903762026649) (lf 3211591) (lf 58827831877675)) (node (lf 133603213631667) (lf 136905372803303) (lf 1179664) (lf 133603213631667)))) (node (node (node (lf 9799024774) (lf 101717107957911) (lf 1071985919098699946) (lf 102265050841116)) (node (lf 117108525703317) (lf 35738222010417) (lf 136905641320661) (lf 117108525703317)) (node (lf 4362346513) (lf 62127843385361) (lf 3359007) (lf 4362346513)) (node (lf 3288719399) (lf 14832738461) (lf 3424615) (lf 3288719399))) (node (node (lf 13490069641) (lf 11511308769138242387992) (lf 131957302051020) (lf 126456051843126)) (node (lf 100615582834823) (lf 1679561) (lf 136905574121688) (lf 100615582834823)) (node (lf 56628540203047) (lf 1744981) (lf 3522863) (lf 56628540203047)) (node (lf 62125695688721) (lf 122060287901856) (lf 3424627) (lf 62125695688721))) (node (node (lf 112159850864778) (lf 1414162721943142426) (lf 13577380161131920359472) (lf 133053792796736)) (node (lf 3959644179) (lf 7047094345) (lf 139104127525053) (lf 3959644179)) (node (lf 1368201) (lf 188022394601542) (lf 3350935) (lf 1368201)) (node (lf 32439284441139) (lf 128108608413863) (lf 3383707) (lf 32439284441139))) (node (node (lf 5570224147) (lf 68723570860085) (lf 133605898215603) (lf 136355146301546)) (node (lf 121506572230797) (lf 6241755211) (lf 3187075) (lf 121506572230797)) (node (lf 10994736874783114616842) (lf 136903761928345) (lf 3178833) (lf 10994736874783114616842)) (node (lf 133053390700723) (lf 16712081641) (lf 133050571571216) (lf 133053390700723)))) (node (node (node (lf 581639) (lf 101167352037526) (lf 62129722712109) (lf 128653330300956)) (node (lf 1677910035) (lf 11806492703664571351072) (lf 138554908754132) (lf 1677910035)) (node (lf 10805813401) (lf 132505178579089) (lf 3522847) (lf 10805813401)) (node (lf 131403384971431) (lf 14967087313) (lf 3342697) (lf 131403384971431))) (node (node (lf 221195) (lf 12416639129) (lf 16175194343) (lf 138550679928886)) (node (lf 1253401) (lf 1630279) (lf 1121530463204868280) (lf 1253401)) (node (lf 1324114369164140550) (lf 6241853525) (lf 3309875) (lf 1324114369164140550)) (node (lf 11216124826914795126800) (lf 194620672491619) (lf 3342709) (lf 11216124826914795126800))) (node (node (lf 385041) (lf 102816351084699) (lf 1085498367919587536) (lf 1917034)) (node (lf 483355) (lf 14564335817) (lf 139104060407996) (lf 483355)) (node (lf 1908913) (lf 188021991850006) (lf 3522881) (lf 1908913)) (node (lf 32439284424723) (lf 1071984270166769830) (lf 3506559) (lf 32439284424723))) (node (node (lf 10134659219) (lf 35738221912093) (lf 1099011914909499570) (lf 138554572243056)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 3326211) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 6241738779) (lf 3408215) (lf 129204361715851)) (node (lf 4094074931) (lf 59930564976683) (lf 100065759117336) (lf 4094074931)))) (node (node (node (lf 11208417415) (lf 66524279136309) (lf 68727060930605) (lf 138548935098396)) (node (lf 3691192343) (lf 106115557171361) (lf 66528306077753) (lf 3691192343)) (node (lf 106113677861009) (lf 1080978823225868432) (lf 3260709) (lf 106113677861009)) (node (lf 130853696299178) (lf 14966988961) (lf 3178861) (lf 130853696299178))) (node (node (lf 10403029131) (lf 16711688377) (lf 16040911023) (lf 128655343566906)) (node (lf 6789122479188201341064) (lf 15436677319) (lf 68726792364093) (lf 6789122479188201341064)) (node (lf 12282290311) (lf 14832804051) (lf 3506487) (lf 12282290311)) (node (lf 106114751783057) (lf 15705358563) (lf 3449251) (lf 106114751783057))) (node (node (lf 1187857) (lf 846779546229620890) (lf 1085497268139327664) (lf 2064508)) (node (lf 102265051635858) (lf 8560262142083443769480) (lf 1949918) (lf 102265051635858)) (node (lf 1044936280432230536) (lf 8120901657) (lf 3260741) (lf 1044936280432230536)) (node (lf 11289668611578937106450) (lf 66527500755017) (lf 95667175669776) (lf 11289668611578937106450))) (node (node (lf 10403111059) (lf 106115557187741) (lf 66528306159701) (lf 10403111059)) (node (lf 221207) (lf 15906480331) (lf 3514795) (lf 221207)) (node (lf 3288703019) (lf 190221015138330) (lf 3391835) (lf 3288703019)) (node (lf 1499191) (lf 1630361895557480490) (lf 126454038577176) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146674501730326) (lf 1071986469458690218) (lf 138548666662936)) (node (lf 14161436819) (lf 138551150198940) (lf 13724936101522781667380) (lf 14161436819)) (node (lf 4362346525) (lf 15906480269) (lf 3244303) (lf 4362346525)) (node (lf 1433647) (lf 16980353237) (lf 3309923) (lf 1433647))) (node (node (lf 10268778631) (lf 66524816023605) (lf 132507057873101) (lf 102266795671606)) (node (lf 188423) (lf 106115221553312) (lf 13872528070709319761976) (lf 188423)) (node (lf 19596214316) (lf 942163) (lf 3244331) (lf 19596214316)) (node (lf 62125695688749) (lf 122060556402896) (lf 3457393) (lf 62125695688749))) (node (node (lf 9887797121270329483274) (lf 1414163272303001642) (lf 13577380161132188991568) (lf 126456722931776)) (node (lf 3959660571) (lf 5973286983) (lf 139104664527069) (lf 3959660571)) (node (lf 127005875298439) (lf 14832803989) (lf 3391803) (lf 127005875298439)) (node (lf 16174686353) (lf 1612345848116297766) (lf 3416479) (lf 16174686353))) (node (node (lf 936845490254913676) (lf 35738222026781) (lf 1666395641519685682) (lf 138553901154406)) (node (lf 103914654638235) (lf 13691871370) (lf 8658034753) (lf 103914654638235)) (node (lf 32438747488267) (lf 16711885001) (lf 3342663) (lf 32438747488267)) (node (lf 133602945163411) (lf 16175145191) (lf 126453501706256) (lf 133602945163411)))) (node (node (node (lf 1105927) (lf 100617327796375) (lf 1941613) (lf 105563585773596)) (node (lf 116558434312338) (lf 35738221944865) (lf 139104664576213) (lf 116558434312338)) (node (lf 35736342732825) (lf 1513254010118275088) (lf 3408159) (lf 35736342732825)) (node (lf 3154468903) (lf 16980353181) (lf 3457383) (lf 3154468903))) (node (node (lf 13490135177) (lf 12953526455) (lf 138554371817676) (lf 128655075131446)) (node (lf 83573018345606) (lf 1745097) (lf 136905574121656) (lf 83573018345606)) (node (lf 56628003266567) (lf 5973385299) (lf 3211569) (lf 56628003266567)) (node (lf 35737416605713) (lf 120960776274080) (lf 3506547) (lf 35737416605713))) (node (node (lf 112160656171146) (lf 103916399648939) (lf 132507192107217) (lf 136352327729216)) (node (lf 221203) (lf 14027399367) (lf 139104597410012) (lf 221203)) (node (lf 1908903) (lf 1540279456575832086) (lf 3375425) (lf 1908903)) (node (lf 63225610018867) (lf 1071984270166999238) (lf 3408255) (lf 63225610018867))) (node (node (lf 3422773267) (lf 68723570860077) (lf 134156727894226) (lf 138554169589866)) (node (lf 121508719730837) (lf 7315497035) (lf 3195139) (lf 121508719730837)) (node (lf 10994736881380184383498) (lf 1117012018828214424) (lf 3244369) (lf 10994736881380184383498)) (node (lf 133053122240658) (lf 16175145161) (lf 136349106503696) (lf 133053122240658)))) (node (node (node (lf 4764917767) (lf 100617260679318) (lf 68726792478797) (lf 131951865233436)) (node (lf 1677910023) (lf 11806492703664571285536) (lf 138555110105300) (lf 1677910023)) (node (lf 106113677893777) (lf 16174948553) (lf 3178789) (lf 106113677893777)) (node (lf 96768768688294) (lf 14967087265) (lf 3391851) (lf 96768768688294))) (node (node (lf 352267) (lf 16711622839) (lf 16175194287) (lf 105565599039546)) (node (lf 31338296188951) (lf 6912811079) (lf 2072701) (lf 31338296188951)) (node (lf 12282355879) (lf 7852466261) (lf 3359031) (lf 12282355879)) (node (lf 12953460911) (lf 194621209362531) (lf 3252619) (lf 12953460911))) (node (node (lf 385035) (lf 103366643826858) (lf 1085498367919587504) (lf 1966192)) (node (lf 102814874558611) (lf 15638077641) (lf 1139544861982818492) (lf 102814874558611)) (node (lf 1515657) (lf 1777753) (lf 3547567) (lf 1515657)) (node (lf 63225878470707) (lf 1071983720075411622) (lf 3539327) (lf 63225878470707))) (node (node (lf 10403094675) (lf 68723839311917) (lf 133605831098546) (lf 136355683172466)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 3350935) (lf 8117414157133615890572)) (node (lf 129205167022219) (lf 5570650139) (lf 3424599) (lf 129205167022219)) (node (lf 7852171315) (lf 1630362445917470794) (lf 102264782405656) (lf 7852171315)))) (node (node (node (lf 13355901063) (lf 35737953558553) (lf 13429734148749316948012) (lf 105564793733166)) (node (lf 3691175955) (lf 869298094524989600) (lf 66527500640313) (lf 3691175955)) (node (lf 10805780625) (lf 1728595) (lf 3309861) (lf 10805780625)) (node (lf 130853696299174) (lf 14832836817) (lf 3244397) (lf 130853696299174))) (node (node (lf 11476770955) (lf 136902151184537) (lf 1080995317913796782) (lf 131953878499386)) (node (lf 7969714099905612644488) (lf 13423403142) (lf 14020102025498824900700) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 16443416787) (lf 3522871) (lf 15503646887)) (node (lf 132504104607919) (lf 16242229475) (lf 3187075) (lf 132504104607919))) (node (node (lf 3288473613) (lf 102816283967642) (lf 1990771) (lf 128658296356966)) (node (lf 102265051635850) (lf 1663051) (lf 8658067577) (lf 102265051635850)) (node (lf 1400875) (lf 66526426767385) (lf 3293509) (lf 1400875)) (node (lf 11289920813158069854226) (lf 66528037642313) (lf 100065222246416) (lf 11289920813158069854226))) (node (node (lf 12013723795) (lf 139101174472891) (lf 66528306159669) (lf 12013723795)) (node (lf 157232310468630) (lf 13758980237) (lf 3547567) (lf 157232310468630)) (node (lf 4094009387) (lf 1810525) (lf 3490139) (lf 4094009387)) (node (lf 31339772796967) (lf 130307900334251) (lf 128653061865496) (lf 31339772796967))))) (node (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 1071986469458493610) (lf 95667980976156)) (node (lf 10182981059645284720658) (lf 138551351550108) (lf 13724936103172250435636) (lf 10182981059645284720658)) (node (lf 2214797329) (lf 1712209) (lf 3227925) (lf 2214797329)) (node (lf 26941189349415) (lf 14832803997) (lf 3342691) (lf 26941189349415))) (node (node (lf 10268844169) (lf 66524816023577) (lf 139104127639757) (lf 105565330604086)) (node (lf 450583) (lf 869298094524989600) (lf 136905641238745) (lf 450583)) (node (lf 1368103) (lf 679955) (lf 3309867) (lf 1368103)) (node (lf 35737416622097) (lf 122060556402848) (lf 3482023) (lf 35737416622097))) (node (node (lf 86321394720907) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 128655746220096)) (node (lf 237595) (lf 7047028807) (lf 139104664527037) (lf 237595)) (node (lf 1450151) (lf 16443416725) (lf 3522875) (lf 1450151)) (node (lf 132504104607889) (lf 1612345848116068390) (lf 3539325) (lf 132504104607889))) (node (node (lf 936845490254913672) (lf 68723839311931) (lf 1666395090623021106) (lf 131957099724906)) (node (lf 103914386186389) (lf 1679437) (lf 8657969217) (lf 103914386186389)) (node (lf 58827831894059) (lf 14564270233) (lf 3162443) (lf 58827831894059)) (node (lf 133603213598867) (lf 16712016103) (lf 128652524994576) (lf 133603213598867)))) (node (node (node (lf 188423) (lf 101167352135846) (lf 68727060930667) (lf 1277980)) (node (lf 116558702747794) (lf 11806208974138999439392) (lf 139104933028053) (lf 116558702747794)) (node (lf 88521223381137) (lf 16174948557) (lf 3440927) (lf 88521223381137)) (node (lf 1360113478899417126) (lf 1135028616360984732) (lf 3178857) (lf 1360113478899417126))) (node (node (lf 900803498022609030) (lf 106115288719513) (lf 138554573168844) (lf 131953610063926)) (node (lf 100065759912082) (lf 1745101) (lf 136905573990584) (lf 100065759912082)) (node (lf 56628540137479) (lf 6241820755) (lf 3162419) (lf 56628540137479)) (node (lf 62126769446957) (lf 1859683) (lf 3539315) (lf 62126769446957))) (node (node (lf 139275) (lf 103916399648923) (lf 132507057856721) (lf 138551351017536)) (node (lf 3959644171) (lf 14564270279) (lf 139104597409980) (lf 3959644171)) (node (lf 1515697) (lf 188022394601494) (lf 3440961) (lf 1515697)) (node (lf 63225878454323) (lf 1071984270166999206) (lf 3441023) (lf 63225878454323))) (node (node (lf 5570256915) (lf 68723570860061) (lf 134156727894194) (lf 133057014022256)) (node (lf 8117414157133615939732) (lf 5167996941) (lf 3227907) (lf 8117414157133615939732)) (node (lf 102816082649227) (lf 6241804363) (lf 3342673) (lf 102816082649227)) (node (lf 133053390676114) (lf 16712016073) (lf 138548129792016) (lf 133053390676114)))) (node (node (node (lf 4765048839) (lf 1515577) (lf 68726792478765) (lf 133051376877596)) (node (lf 3691192343) (lf 11806492703664302850080) (lf 2039929) (lf 3691192343)) (node (lf 10805813393) (lf 14027399313) (lf 3195173) (lf 10805813393)) (node (lf 1071953480082866342) (lf 14967054545) (lf 3457387) (lf 1071953480082866342))) (node (node (lf 614411) (lf 136901614297241) (lf 16040943847) (lf 1523770)) (node (lf 119307280507029) (lf 6912794631) (lf 68727329366077) (lf 119307280507029)) (node (lf 11745419399) (lf 7852499029) (lf 3408183) (lf 11745419399)) (node (lf 11879702673) (lf 194621209395299) (lf 3375481) (lf 11879702673))) (node (node (lf 385031) (lf 103366643826842) (lf 1085498367919390896) (lf 1982578)) (node (lf 102814874558603) (lf 15638143177) (lf 3129472) (lf 102814874558603)) (node (lf 1908921) (lf 8120901717) (lf 3178821) (lf 1908921)) (node (lf 63225610002451) (lf 1908841) (lf 83572547584016) (lf 63225610002451))) (node (node (lf 12013707411) (lf 68723839311901) (lf 2007157) (lf 138555109113976)) (node (lf 270363) (lf 14027432139) (lf 3449251) (lf 270363)) (node (lf 102266259726474) (lf 190221686292506) (lf 3490135) (lf 102266259726474)) (node (lf 4094107701) (lf 1630362445917470762) (lf 105563317338136) (lf 4094107701)))) (node (node (node (lf 13356032135) (lf 66524816023607) (lf 13429788191944845393964) (lf 1425454)) (node (lf 188435) (lf 106115490054320) (lf 13872528070710125199448) (lf 188435)) (node (lf 12953329817) (lf 696403) (lf 3326245) (lf 12953329817)) (node (lf 130853629149350) (lf 14832836769) (lf 3342701) (lf 130853629149350))) (node (node (lf 11476885643) (lf 16711622809) (lf 1974385) (lf 136351925076026)) (node (lf 7969822190145161576584) (lf 15436669062) (lf 14020102025498824900668) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 14832836821) (lf 3211577) (lf 100617059360903)) (node (lf 132503030849681) (lf 16242262243) (lf 3219847) (lf 132503030849681))) (node (node (lf 792721505079361672) (lf 1548349) (lf 64329148424243) (lf 131956831289446)) (node (lf 102264984453258) (lf 7181279307) (lf 8658067569) (lf 102264984453258)) (node (lf 32438747504683) (lf 16711885013) (lf 3342661) (lf 32438747504683)) (node (lf 11289920815357093109778) (lf 1621361843598311496) (lf 102264245534736) (lf 11289920815357093109778))) (node (node (lf 14161207443) (lf 139100906021021) (lf 68727597867093) (lf 14161207443)) (node (lf 1318945) (lf 14832771277) (lf 3383707) (lf 1318945)) (node (lf 4094042157) (lf 8389369941) (lf 3318163) (lf 4094042157)) (node (lf 31339772698647) (lf 130307900137643) (lf 131951596797976) (lf 31339772698647))))) (node (node (node (node (lf 1204363) (lf 101717107957927) (lf 1062978719843958954) (lf 100066027552796)) (node (lf 86321931657363) (lf 1581121) (lf 139104933028083) (lf 86321931657363)) (node (lf 4362346521) (lf 62127843418129) (lf 3375389) (lf 4362346521)) (node (lf 3288719403) (lf 16980353229) (lf 3359079) (lf 3288719403))) (node (node (lf 110511187435657) (lf 11511308765289750364184) (lf 139104396091597) (lf 1490998)) (node (lf 100615582834835) (lf 178126521466952) (lf 136905641107641) (lf 100615582834835)) (node (lf 30239724199943) (lf 14228807826) (lf 3457327) (lf 30239724199943)) (node (lf 62126769446959) (lf 122060556337312) (lf 3391859) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 1414163272302936090) (lf 13577380161132188794928) (lf 131954281152576)) (node (lf 3959660571) (lf 5973352521) (lf 139104664395965) (lf 3959660571)) (node (lf 1515687) (lf 5570617367) (lf 3326269) (lf 1515687)) (node (lf 1466419) (lf 1612345298024710182) (lf 3359103) (lf 1466419))) (node (node (lf 3422740499) (lf 33539064504349) (lf 134706483716275) (lf 133056611369066)) (node (lf 103914386186381) (lf 5436448843) (lf 3162371) (lf 103914386186381)) (node (lf 58827026554891) (lf 16711884953) (lf 3342667) (lf 58827026554891)) (node (lf 102266796662930) (lf 136905372803273) (lf 131951059927056) (lf 102266796662930)))) (node (node (node (lf 319495) (lf 101167352135830) (lf 62129722712141) (lf 126454307012636)) (node (lf 1237015) (lf 11806492703664571351088) (lf 136355885498580) (lf 1237015)) (node (lf 106113677893785) (lf 14027432081) (lf 3490079) (lf 106113677893785)) (node (lf 131403519221931) (lf 14967087321) (lf 3309929) (lf 131403519221931))) (node (node (lf 106507) (lf 136902151184567) (lf 16175194347) (lf 136351656640566)) (node (lf 100065759912070) (lf 14228750536) (lf 136904768684216) (lf 100065759912070)) (node (lf 1324087980348203014) (lf 7852433491) (lf 3277107) (lf 1324087980348203014)) (node (lf 62126769446929) (lf 63229100089443) (lf 3277173) (lf 62126769446929))) (node (node (lf 139271) (lf 103916399583387) (lf 132507057660081) (lf 1884262)) (node (lf 221195) (lf 15638012103) (lf 139104597278908) (lf 221195)) (node (lf 1450121) (lf 188022394503190) (lf 3473729) (lf 1450121)) (node (lf 63225475784723) (lf 1044962122311188646) (lf 3473791) (lf 63225475784723))) (node (node (lf 5570453523) (lf 68723839311925) (lf 134156727763122) (lf 136355548954736)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 3293443) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 6241804315) (lf 3359063) (lf 129205167055019)) (node (lf 3825639475) (lf 1925227) (lf 85772107743256) (lf 3825639475)))) (node (node (node (lf 10134560903) (lf 35737953558581) (lf 68727060930637) (lf 136349911810076)) (node (lf 204823) (lf 106115557171377) (lf 66528306077785) (lf 204823)) (node (lf 12953329821) (lf 16174948497) (lf 3227941) (lf 12953329821)) (node (lf 1071953480082866342) (lf 14967054497) (lf 3539307) (lf 1071953480082866342))) (node (node (lf 5033517067) (lf 12953526425) (lf 16040943791) (lf 126456320278586)) (node (lf 119307280507017) (lf 1468229558448218118) (lf 68727329235005) (lf 119307280507017)) (node (lf 15503581351) (lf 14564368595) (lf 3424567) (lf 15503581351)) (node (lf 16174686383) (lf 133606435250403) (lf 3424633) (lf 16174686383))) (node (node (lf 1215997189231296518) (lf 103366643761306) (lf 1085498367650955440) (lf 2031736)) (node (lf 85772310036618) (lf 14564270217) (lf 1958111) (lf 85772310036618)) (node (lf 1908873) (lf 8120901705) (lf 3227973) (lf 1908873)) (node (lf 63225878437907) (lf 66528037642343) (lf 85771570872336) (lf 63225878437907))) (node (node (lf 14161191059) (lf 95507501207548606221221916) (lf 68727597867123) (lf 14161191059)) (node (lf 270359) (lf 14832738507) (lf 3482023) (lf 270359)) (node (lf 128654538793098) (lf 190221686226970) (lf 3539287) (lf 128654538793098)) (node (lf 7852204085) (lf 1630362445917274154) (lf 1245208) (lf 7852204085)))) (node (node (node (lf 891803995751907463) (lf 66524279136281) (lf 13429788193594314162220) (lf 131953073193006)) (node (lf 3691175955) (lf 106115490054304) (lf 13872528070710125199416) (lf 3691175955)) (node (lf 12953329809) (lf 7718215763) (lf 3162407) (lf 12953329809)) (node (lf 1450033) (lf 14832771233) (lf 3285391) (lf 1450033))) (node (node (lf 13624369291) (lf 1531963) (lf 62129722695729) (lf 138550948364346)) (node (lf 7969822190145161560200) (lf 1646665) (lf 14020102025498824769596) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 16443449557) (lf 3309881) (lf 127005875364007)) (node (lf 12953460881) (lf 1892455) (lf 3375485) (lf 12953460881))) (node (node (lf 936836693155217544) (lf 35738222026805) (lf 1666395641519816786) (lf 133056342933606)) (node (lf 85837127663781805736280084) (lf 1486246156249423882) (lf 8658067521) (lf 85837127663781805736280084)) (node (lf 58827026571307) (lf 14564368537) (lf 3162439) (lf 58827026571307)) (node (lf 102816619585683) (lf 1621361844068098120) (lf 105562780467216) (lf 102816619585683))) (node (node (lf 12013756563) (lf 139101174472861) (lf 68727597867061) (lf 12013756563)) (node (lf 2214830105) (lf 15906513101) (lf 3244301) (lf 2214830105)) (node (lf 7315267629) (lf 8389369933) (lf 3514795) (lf 7315267629)) (node (lf 1396146674501828646) (lf 131407411962027) (lf 133051108442136) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19de0d481af0c35 0x19dc2ec81a70bbd 0x19de16882ae8bb3 0x14222c3c5c90b0d) (w 0x19e62a585098b92 0x3ea33dc5c90a95 0x13ec2a8467d81a2 0x19fe06082548aa3)) (q (w 0x15342dbc5b90b6d 0x1a061db83ca8a9b 0x1352341c3d70939 0x16d227ec4fd0b8e) (w 0x17242e346858b92 0x15062e485408d0f 0x48c2ad857d0a35 0x13dc2c54689854e))) (q (q (w 0x83a345c3c70b17 0x1a3e109868d828e 0x1354343c6870b69 0x14ca349c6830d23) (w 0xbd433b46858d0a 0x171c2e485a08d2b 0x144234bc4d50892 0x16cc2cd469989f6)) (q (w 0x1076091841d0a2e 0x63234dc16f0339 0x30412b469d8252 0x1a860d382948d3f) (w 0x174a351c5d109a9 0x1444352c4d509f6 0x1a9e13186128a23 0x22354c49b0891)))) (q (q (q (w 0x16ec29646ab83ca 0x76e09181db0a26 0xa3a296c21d03fd 0x97433f46ad84ca) (w 0x15062a0854a8cff 0x1412357c42108a1 0x155a27fc4ff0b66 0x4fc1e645058b66)) (q (w 0x193413c863e8d63 0x9fc13e86328d67 0x9f412a46b38d66 0x2e611880b88d6b) (w 0xea235bc1c10545 0x13d429b46b98626 0x34c06a800889eb 0x150e2e185428a6f))) (q (q (w 0x173426a46bb8a16 0x1a96352853a8b9b 0x1af61c38383055d 0x80a293c4f70a4d) (w 0x1c06c46bf842a 0x172429940d981b6 0x14ce2a684a081b7 0x14e2360c0db0a95)) (q (w 0x1b0e287820309f2 0x15ba2b9c5b90ae5 0x13d4286456f8b92 0x14a627d85288b93) (w 0x143a362c5c30b81 0x16f428a44f989f2 0xa9a287c1230a7a 0x13cc28e453d8aaa))))) (q (q (q (q (w 0x121c25644f38246 0x1b1e0a584ae8a3b 0x94a364c27b04a9 0x652365c255007a) (w 0x5bc20246cd82de 0x1b460dd829c8d9f 0x81412285430a69 0x1b56243846c8da7)) (q (w 0x66a36bc3b70805 0x170c2bc46d9827e 0xe8a36dc5710af3 0xf9c35e82af061a) (w 0x1b7625684af091a 0x12a236fc3130d79 0x54425746e1890e 0x47415183670dc7))) (q (q (w 0x3ac04646e5845a 0xf42075c0710686 0x6721a1c13f0872 0x98c30c46e7827e) (w 0x19ec2e346e984ca 0x183a2e3c4d50526 0xf1233dc63704c6 0x143c11343c587ae)) (q (w 0x4cc0d9819a844f 0x17462bf85d08a1f 0x1bae05381df041d 0x1bb616882d508ad) (w 0x10b2377c4f70b45 0x67c0cd46f185fe 0x16a62dc85a88de7 0x115c22982ff0855)))) (q (q (q (w 0x1bde1eb84428deb 0x1be62d385c30a69 0x150614885410489 0x144c37dc5bb09cd) (w 0x59c37ec1230002 0x97412a46ff82be 0x169e2e185a68e03 0x1c0e334821d0c89)) (q (w 0x139e27484e70001 0x128a274c47708c5 0x1802342c2030d0a 0x1882382c21b043a) (w 0x1512310c63d02ca 0x11dc25f44fb89f6 0x1c1e09483c68a8b 0xfe01e803f0811))) (q (q (w 0x100a384c21d0529 0x13dc2a7470b8842 0x153e0b7819889ef 0x133a27bc4f70b45) (w 0x132a386c47504ba 0xcfc247470f8842 0x16562d285948e23 0x912389c1450331)) (q (w 0x170c2c9471583a6 0x1c5e115829c8b27 0x66a227c44f0851 0x13ec1214719836a) (w 0x15962dd85648e37 0x128a38ec4770cb1 0x9ec267471f87aa 0x187c0d285e68e43)))))) (q (q (q (q (q (w 0x130230fc183034e 0x87c3254723881a 0x1c9e20684468e4b 0x182a2c4c5b90b11) (w 0x54422a45b984da 0xcfc157472988a2 0xcfc16b82ae8e57 0x1cbe1b182ae8e5b)) (q (w 0x12a2398c339055d 0xd6425047338922 0x190c1d786448e6b 0x12a40aa84ac8e6f) (w 0x437d85548e73 0x10dc1dc4555854e 0x74437e46fb8872 0x9e41c6473b8392))) (q (q (w 0x53414f473d84f6 0xaba3a0c2a10e7f 0x78410947438626 0xea417e83a48e8b) (w 0x1d2621484ca8e8f 0xe923a5c2150419 0x96a34ac3a70d2a 0xb441d2474d83c2)) (q (w 0x974268474f874e 0x1d4e19f84ca8ea3 0x112e186844b055e 0xaba3aac4fb0489) (w 0xb3415d40298052 0x1d661a0846a8eaf 0x3ea36bc4350dad 0x784239475b812e)))) (q (q (q (w 0x47c18783a68ebb 0x135434384a08ebf 0x172a3b0c4770d0f 0xb2c1e847638af2) (w 0x1aec123476585a6 0xa4235dc0c30eb6 0xc62299c4e30a66 0xaac1d183a5022a)) (q (w 0xc042154767855a 0x1dae20683f28ed3 0xa7a3b6c3e108ad 0x14142b5476f821e) (w 0x1a52282c30b054e 0xc742aa456b89ae 0x173c26a4325864a 0xaba2d2c5a50aab))) (q (q (w 0x115a2e7c36506be 0xa54251819f07aa 0xd743974695844a 0x1d0e18687428e5f) (w 0x3ea3b8c14d095d 0x4042f747738186 0x1c4c0ce47758baa 0x13c42a485668e27)) (q (w 0x11b22b3c00105be 0x52c1e9477783c2 0x1a9410047798796 0x1dee28880fa8d4b) (w 0x8022e4c5c90401 0x5cc3a6477d842a 0x4ec1f183cc8eff 0x122439787388f03))))) (q (q (q (q (w 0x172c26a4783855a 0x17062e085c30b97 0x170e26a85d10ae9 0x144433e45d1869e) (w 0x1e1e2e084ba8f0b 0x1e2609c82310421 0xa9a3c5c2790edd 0x9fc3b7455d8aba)) (q (w 0x174605285d08f1b 0x12a23c4c0a90f11 0x15fc2ba444d889a 0x1e3e08d83a88aeb) (w 0x9243c8c4fb0ba5 0x154c29d479389aa 0x26410f86a48a77 0x1e560aa82a28aa7))) (q (q (w 0xa723cbc11d053d 0x14ec10247998382 0x1e7611984ae8f37 0x110c2d1c5a50b45) (w 0x1e7e21784d88b4b 0xe8a3d0c0a501f5 0x128a3d1c30105fe 0xf5c1e047a58d22)) (q (w 0x1ea6115820c8f4f 0x13623d5c07d041d 0x51c25747ad886a 0xf323d7c3e5079a) (w 0x155c15347b18276 0xf3400e82ba8aaf 0x132a3d9c3cb003b 0x3441bb47b5890e)))) (q (q (q (w 0x156e2ad82a68f6f 0xa7a3dcc49308d5 0xd8425647bb872e 0x15ee2bf857a8f7b) (w 0x8022bfc79109a9 0x1041714791814a 0x9123dfc4030802 0xe0c265457f8afe)) (q (w 0xa723e1c48b0f83 0x1d8c1ba47c584ba 0xcf41d4476389aa 0xf8422847c7874e) (w 0x1f2e09283c28f93 0x1f3610780190419 0x1a0a03ac0750119 0xe143b3468389c2))) (q (q (w 0xe6e1cd844a8ecf 0x2225c4ef0001 0x13ac00044ef89e2 0x6276800089d7) (w 0x48a276c5130245 0x145c09144f18a2a 0x145628c81228a27 0xa9a091c51b0245)) (q (w 0x174c26a42a78ab2 0x145e2dd858089ab 0x140228cc5bb0abd 0x16ec28f45018b76) (w 0x13ae2de84ea8a37 0x2278c5bd09e1 0x16cc28940018b66 0x147e2d985568a27))))))) (q (q (q (q (q (q (w 0xa9a28ac59f0a29 0x15f422542a78b3e 0x155e2be855a8897 0x13ba2a3c5490a8d) (w 0xbfc22744ef8a92 0x152626f86ac889f 0x1aea189c3130735 0xd542ab439b81fe)) (q (w 0x20c193455986ae 0x157e2a182448ab7 0x12f42bec289093d 0x1bbc36285b5088a) (w 0x16062aa85cb09fa 0x1a222adc55b08d9 0xf64344459f858e 0x16ee01e81768b67))) (q (q (w 0x96a2dec07d0d1d 0x1c04085d382ee 0x1aee27e854a8d5b 0x19fe25f867f06e9) (w 0x14c23e7c5a3088d 0x157c28545318896 0x1f4606287a08abf 0x1d623e9c4270e51)) (q (w 0xcec23947598672 0x10c426c433b88da 0x10ae21584508fab 0x112a3e0c4290f81) (w 0x13ca3ebc0310196 0xf6c34447d984e6 0x50e0a182108fb7 0xe9a277c4ef0b09)))) (q (q (q (w 0xe2418787dd822a 0x1f8635d82948fbf 0x128a3f1c19f0525 0x1f9614a854d8a9a) (w 0x11ba3f3c237053d 0x4941e847e98636 0x1fb6249846e8fd7 0x1d6a3f7c3e50955)) (q (w 0x9ec26847f1818a 0x1f1610a87c48fe7 0x8323e7c40d0f9d 0x14443ad47f5828a) (w 0x1fe610a829e8fef 0x110a3fdc1c708c5 0x117a3fec4cb0816 0x4143ad47ff8b4e))) (q (q (w 0x106420b86889003 0xa8c0cf84489007 0x16d425182150932 0x20162da849d0b42) (w 0x132a403c48d0e71 0x9942e34809891a 0xa5427b84489017 0x203611784ae89ef)) (q (w 0x203e062838106e9 0x9522dec0830b79 0x1dba408c0c1038e 0x22a3b7c279045a) (w 0x1ce07980ef00e6 0x1672409c48f0995 0xcf43a9481589e6 0x12ea40bc8130ea7))))) (q (q (q (q (w 0x166c20d4819881a 0x115416984528837 0x207613981229037 0x1ee2340c4350d01) (w 0xedc200481f876e 0x1abe21786ae9043 0x208e17982e907e5 0x562412c4f30b21)) (q (w 0xb3c1e64827804a 0x9ec12b482987a6 0x11bc26382549057 0x208417b87be905b) (w 0x7ac12d482f876e 0xb4416a86ae9063 0x20d606a82569067 0x1d0c1d3483782e6))) (q (q (w 0x1fb60f087ec9073 0x952356c0830d59 0x200a2ddc2530b76 0x12fc41dc47f08fa) (w 0x3ac05f483d8982 0x832075c29f017a 0x1c4046483f83c2 0x20b2038c0bd017e)) (q (w 0x35c19380bb00ea 0xaf400180050036 0x236155802705b2 0x2f6343870d0521) (w 0xaf620083010859 0xb66289852302d1 0x1eca386c4270995 0xaba166c3cb059a)))) (q (q (q (w 0x19da1b0c36906c2 0x1cca1b4c33d05fa 0x114233bc2ab07ce 0x8ec257482d8846) (w 0x210613282908477 0x94c12b807f03d5 0x211621a83ba9087 0x1cce15582d30e65)) (q (w 0x211e2e685a908bd 0x1e72424c1df0425 0x1dc4229484b87ca 0x2136210842f07d2) (w 0x20b2427c7430d5d 0x25407d482d8e86 0x50e054814290a3 0x115a429c1e104a9))) (q (q (w 0x156c2354855829a 0x6c4278852a8ab7 0x14f42b282de8363 0xd2400982b685bf) (w 0x10944094013869a 0x6b4279452b855e 0x215e117829e8acb 0x1f9a42cc4750ab5)) (q (w 0x12942ad47e784f6 0x20cc3a982ae90b7 0x29433e47538842 0xa9612e82a49067) (w 0x1c02398c2f70e61 0x109c409470183c2 0x8f42574813855a 0x217e02684e690bb)))))) (q (q (q (q (q (w 0xd32430c2ad0851 0x11d43fe48638646 0x219619183488ffb 0x14aa433c6ab04a9) (w 0x130c254452b8d7a 0x21ae261855a90d3 0xea41d383630d79 0x21be21284ca90db)) (q (w 0x91a3ffc7ff0ae1 0x8e4257487189f6 0x114425284ca90e7 0x74c3aa4875884e) (w 0x1d0c42a45ad8b5a 0x1d5625484af091a 0x12ac43bc33f0921 0x21ee063837490f3))) (q (q (w 0x102243ec2250c5d 0x56c0cc487f876e 0x220e1ed88029103 0x2216111826f0521) (w 0x9bc14881f7097d 0x22260d084ec910f 0x222e1c48385055d 0x884148488d8746)) (q (w 0x684091488f84be 0x224e08182929123 0x225619f833708d5 0x225244bc3ad0795) (w 0xcdc1934895876e 0xd74416872e866f 0x100c17c82e2905b 0x8dc15148998812)))) (q (q (q (w 0x95244ec1bf1137 0x34c076489f83ca 0xf5c3f248a184fa 0x10b441047e5834e) (w 0xb3416a82ae9043 0x22561db8435112a 0x65a451c1370329 0x124439c4197833e)) (q (w 0x117c37c8202914b 0x12a42578475042a 0x6160c283f48df3 0x11ca453c07b0011) (w 0x5ec37e48a983ce 0x20c60b688309157 0x192456c13f0421 0x4ac37e48af8386))) (q (q (w 0x22c60e984628257 0x632459c5a708c5 0x74c0ff48b58a52 0x22e62638490916f) (w 0x90a45dc3e10799 0x1182134c1c904d2 0x121c2ad48bd875e 0x100c17c8408917f)) (q (w 0x102602885e085f3 0x1832460c0a50699 0x184a461c6350186 0x1872462c63b0186) (w 0x69c32048c78812 0xbe421684029193 0x1c6e38d84d49197 0x13442668341091d))))) (q (q (q (q (w 0x11b419d8492919b 0x234621b8198919f 0xf4a469c8290575 0xedc1e648d5876e) (w 0x5340a3819491af 0x236e0a3819a91b3 0x23760a681470325 0x115a46fc6fb08d9)) (q (w 0x108422948e18e86 0x13cc2c283b288a7 0x226621b889891c7 0x1952472c43507a1) (w 0x10c41dc48e78e3a 0x121c26648e9885e 0x23b61d7862891d7 0x66a477c3010851))) (q (q (w 0x5bc44c48f1826a 0x1a6e21b869a9133 0xe323f4c4750fd1 0x1d3c1c6c2a90556) (w 0x23d611c82a291e7 0x23be26688ef099d 0x66a47bc3530749 0x4d40c941418282)) (q (w 0xc541574135836a 0x640cd41b5861e 0x23ee0a584aa91f3 0x23ec248833f0d8d) (w 0x7d4177859e91f7 0x12f425d844302fa 0x225a2cfc4dd088a 0xf5c22248978562)))) (q (q (q (w 0xa7247fc1a711fb 0x1af4268490184f6 0x24161f386bc9207 0xe8a483c2391201) (w 0x135c47049098e86 0x109c397490b9212 0x21d643a872e921b 0x1692487c2390955)) (q (w 0xfd2488c4dd081a 0x14193491382ca 0xc15d49158576 0x8bc106491785c6) (w 0xebc34585549233 0x18f41ac85f28d17 0x247611582a29237 0xab418c491f8366))) (q (q (w 0x10e437349218556 0x248e21c84d88dcf 0x844106807b03d9 0xe0c21484d283db) (w 0x10dc26c4925855a 0xe41818048924f 0x24a607680f309a2 0x24ae15485cf0d71)) (q (w 0x66a496c3170811 0x1bd2497c1510296 0x3fc428493187d2 0x24ce09b83b890a3) (w 0x95412b816d114d 0x1d7e3af8408914f 0x1b3a45cc3411171 0x10c43e446cf886e)))))))) (q (q (q (q (q (q (q (w 0x227608c889c8f93 0x1512393c4dd0e4d 0x1374391454589b6 0x228e21c88a28e47) (w 0x1fc2229c42f08a5 0x136c44247f181fe 0x23fe27088fe910b 0x1a4a416c42f1059)) (q (w 0x136c3b0469389c2 0x221e26f88868ec3 0x1602402c4e11009 0x138c34a458189b6) (w 0x236046838c8d2b 0x2b60568005015d 0x20c2057c4351041 0x10d44174821800e))) (q (q (w 0x202e26f880a905f 0x15a3f2c4e50fc9 0x72281c0010a06 0xf0a00ec681076e) (w 0x10cc26c4831875e 0x24de099819a926b 0x136249cc1250335 0x204239493b872e)) (q (w 0x198c1eb8674927b 0x10040208174927f 0x148409741758806 0x209641283dc8807) (w 0x19ca4a0c3e10955 0x19a232fc65f07ae 0xf4a32dc65b07ae 0xc0c215467391a6)))) (q (q (q (w 0x10cc2a7442b88a2 0x1e412a44518376 0x234e21087f28a9f 0x233a38bc1c10e2d) (w 0xe8422c494383c2 0x233c09d83b88743 0xa724a2c1e1107e 0x22924a3c2390366)) (q (w 0xf5c24f49498682 0x23460b788d09297 0x10162028845080d 0x96a203c1e104a5) (w 0x64107484580f2 0x66a00cc1e1107e 0x974129413d827a 0x253e1ac8862929b))) (q (q (w 0x23bc4668861091d 0xb4c16884ae90c3 0x254e1b380aa92a3 0x100a4aac1e10921) (w 0x4fc106495789e2 0x256e09d821092b3 0x19ca4aec24b0539 0x17042a2495f8276)) (q (w 0x1fa425f454589b6 0x13f42bd85bf06ea 0x21e440644bf8d46 0x12ba406c3e90fd3) (w 0x3aa4b0c4ab10ee 0x47415183a5029e 0x220c1ab849c81d7 0xa8a0a7c4db1006))))) (q (q (q (q (w 0x1a124b1c237023a 0x1a1610f83590132 0x11ba4b2c1d30401 0x135c0a046ad8d5a) (w 0x259e09982108283 0x4a431349698462 0x121c255496b8c9e 0x12bc26283a092db)) (q (w 0x7041f488f50956 0x1c2a1d0c2390f32 0x56c0ca470b885e 0x25be06286088f33) (w 0x25c605280970be1 0x198245ac8b509a9 0x17aa4b9c62f0252 0x294101497580a2))) (q (q (w 0x63401988aa92ef 0x25e606188509157 0xa4a389c16f0e25 0x41c148497b834e) (w 0x744102497d8436 0x22c619188b092ff 0x260630f85d90c8d 0x1f824c1c40d1225)) (q (w 0x6e41504985843a 0x26260f0846e930f 0xffe37d83ff02ed 0x1f624c5c37b01dd) (w 0x15942d847d984de 0xeca240c1f70902 0x11fc47143b38b06 0x3c09848e388ee)))) (q (q (q (w 0x8642794131831a 0x13b428d8130931b 0x146e09f869a8263 0x139a4c7c59507e9) (w 0xd9c2564991819a 0x106e289841a9327 0x12f2289c87109a9 0xfa425745c18b82)) (q (w 0x26560cf819890e3 0x265e1a9837b0755 0xea41d283850369 0x266e3ef85cf1333) (w 0x2676239833b064d 0x226a4cac15b1329 0x4dc0cd489b821e 0x226e0d9889a933f))) (q (q (w 0xea24d0c1250325 0x28427349a3836a 0x114e1f18452934b 0x261235dc6bb0521) (w 0x24cc0cd49a789c6 0xcbe19784849267 0xeaa242c3e711c1 0x26a61b3848d036a)) (q (w 0x6d24d5c4d71265 0x26b61d283a706be 0x15fa4d7c487099d 0x217c29e49b183a6) (w 0x26ce270894a90bf 0xf7a4dac1a71015 0xf1e1e183c7058a 0x11543768301055d)))))) (q (q (q (q (q (w 0xf7e07c82048603 0x13b4376c0c91321 0x9a41ef826b024e 0x13ec29d87930486) (w 0x26c4d2412789aa 0x9a60b2871a8487 0xe9c1d483890e5d 0x1184197846487bf)) (q (w 0x145c2d883b1065f 0x118228bc4ed09e6 0x160c09183b108f6 0x16c61f2890e8b07) (w 0x1c6e02a80530895 0xf724c8c08303cd 0x60422384450592 0xc5c3ee417d82fa))) (q (q (w 0xc0619e830087bb 0xe9219ec71b0245 0xef41e747dd8d7a 0xebc23248e591ca) (w 0x26de09981ec934b 0x107a3d8c1550f61 0x69c2e34815902a 0xbac2ce841e9373)) (q (w 0x167648983f909e6 0x22424ddc3d70d2d 0xfac15749bd8e36 0xf5c2be88fc87d7) (w 0x1cbc1d2457d89c6 0x26b608d89ac937f 0x7724e0c21d0c0d 0x5b441a41dd8a62)))) (q (q (q (w 0x1f8e3f180608a63 0x62441ac19b0c39 0x7724e1c19f024a 0x17243d041dd80d6) (w 0xec07845c9814a 0x9d430649c584ae 0x272602885ec938f 0x25524e5c0550fad)) (q (w 0x22e425649cd8682 0x1c1443e85f0939f 0x1c1439285f48be3 0x15862b082b68e0b) (w 0x83a138c27109e5 0x8742ed47258462 0xa440d285eb8bd6 0xd1403a487d8526))) (q (q (w 0x2746062861280eb 0x15fa4e9c215095d 0x4ec0f649d5838e 0x202c0c3851293af) (w 0x8424ecc0d104ca 0xf8425749db842a 0x277e09d883e93bb 0x1aaa360c6c112ed)) (q (w 0x2fa4f0c255106e 0x1406e407580ea 0x34431149e38006 0x279e24684ac93cb) (w 0x12bc28e814b03d9 0x1886310866893d3 0x2612392c1e10e49 0x27624c2c4e3034e))))) (q (q (q (q (w 0x13944dc49d989be 0x135c1db895e9373 0x5540a383cc92bf 0x8f443849eb89ae) (w 0x1944206865293db 0x27064e0861693df 0x27c6313821d0cad 0x119205fc089017d)) (q (w 0x11b24f9c1d30646 0x257a4fac46b1322 0x1acc30547898f12 0x1f2621387c88d67) (w 0x10224fbc1bf0811 0x252c31e49f9838a 0x17824fdc6370c76 0xa820d4c6530352))) (q (q (w 0x22087c279021e 0x1f3610787cd014e 0x35e12a86cb01ad 0x27f62fb88c30eb5) (w 0x44e0df81130545 0x5140a8883f0fd1 0x8ac35b47e98456 0x28064f7865893ff)) (q (w 0x280e32c89ef0981 0x5d6217842102e9 0x19b2502c0d10c7d 0x19aa336c6710ec2) (w 0x19ba503c63f02ca 0x8ac406466d8cda 0x28261eb87a4901b 0xa6a505c3d70c9d)))) (q (q (q (w 0x23ec0f64a0d833e 0x28462068786941f 0xf324c5c0451315 0x2602509c13b02a2) (w 0x10c43c049818306 0x21fe21a887e8f03 0x4f2358c4390d61 0x10d400e413d89ae)) (q (w 0x1ee03d854e803b 0x1a82075c23701d5 0x1bec46c454f89ca 0x1b6621c86d88d43) (w 0x66a47ec4e111f9 0xe844064a1589ae 0x1ab60f286ac901b 0x266a242c2ab0909))) (q (q (w 0x8cc4f4410d821a 0x20f6272883c9337 0x1cca3e0c48b0f81 0x13743e742d185a2) (w 0x1f3e0df891c8e67 0xdaa4f4c11f0811 0x24fa1b5c3a90f8e 0x253a3e3c7a50ec2)) (q (w 0x4142eb4a17812e 0x27a43e784089433 0x287607f86129437 0x286250fc5cf0751) (w 0x20e23bac77501fe 0x23f241cc3a506be 0xd642fd4a19881a 0x288e0c1843a9443))))))) (q (q (q (q (q (q (w 0x64a512c1b30c39 0x1874099820d0496 0x289414e81170506 0x1b32513c22b1436) (w 0x22366c133086e 0x1f1c32f4a2983be 0xd642fc465f8f4a 0x286e50d861c8f8f)) (q (w 0x2476513891d0366 0x19b2513c0ff0c1d 0x6cc151465f8cbe 0x287650e85fc8cdb) (w 0x167a2c3c5870f95 0x27a430e459f9006 0x28ae06182448f97 0x2182516c1330419))) (q (q (w 0x6cc3664a2f84f6 0x1b3648e8a1b145e 0x78420381910f51 0x286c38b86cd09b2) (w 0x27f20c8c91d04f6 0x45c07e86a309f2 0x286c48f8191023a 0x1b363e589fe8323)) (q (w 0xe9c150844f09a1 0x6323d4c38b04fe 0x1a343a2491d9192 0x1a3442449ff83c2) (w 0x21260a980648d1b 0x64a517c7850c69 0x77c3464a318416 0x269619189a48d1b)))) (q (q (q (w 0xaba519c8630ca9 0x6dc49b47d38fa6 0x78c2de8472946b 0x16f62198a3483c7) (w 0x2f627e854b0179 0x1eaa51ac79f0c89 0x5e40ed47ab8106 0x1fe03f893c83b7)) (q (w 0x17da3d4c1170f51 0x5340cd493d820e 0xb461688318946f 0x275a51cc7ad0779) (w 0x67c3cc47b18f62 0x56c4a684bc8f33 0x1ee439882bc929b 0x252439c42bd8eb2))) (q (q (w 0x1ee624387388e63 0xce619c834108e1 0x1892238c4210f7d 0x136c33849498e0a) (w 0x13743374a3b89c2 0x40c2eb4a3d89b6 0x1bdc3274a3f8212 0x28f44f786530cae)) (q (w 0x290606883748def 0x17d2521c1bb118d 0x17ba522c60b01fe 0x275425f4a47820e) (w 0x29260e088f4897f 0x12fa3cec3e90f39 0xea2136c26d018e 0x1b8c47a4a4b862a))))) (q (q (q (q (w 0x28ec33a46e38472 0x291e0818a468ceb 0x19b2526c1b311e9 0xc543c7466d846e) (w 0x190408485e08f1f 0x19042718656949f 0x294e4ca824694a3 0x206a361c6c301f5)) (q (w 0x1f4a40dc421085e 0x88c27647d3885e 0x295e0d3828e94ab 0x195c52cc4e10ca5) (w 0x292e08f8a4a94b7 0x297633084e10cb9 0x191a525ca4b0811 0x16c41dc46a78d4e))) (q (q (w 0x297e0df88f48b63 0x1962522ca471489 0x40c32649c7938e 0x3f44dc4a478c32) (w 0x19d651e867494c3 0x3fe30680ff0bed 0x193c313821f1411 0x214251ec6570bee)) (q (w 0x180430b862f018a 0x196426f864090a3 0x2996407860c94c7 0x27bc32984dd0975) (w 0x178c09485da94cf 0x219e298886694d3 0x3a403148f191e2 0x29ae069800881d3)))) (q (q (q (w 0x29aa2e9c6ab0ba5 0x29b62038853007a 0x196432889ef07e9 0x14c4535886694df) (w 0x219e0a383d08a63 0x19fa535c16d0011 0x18b233fc5790d8a 0x101a538c65d0252)) (q (w 0x195a01ec853007a 0x71c2a048e791ce 0x4fc4568213042a 0x12141f387708427) (w 0x150649c861c890b 0x21ca49cca370c39 0x8e443c887387d2 0x8ea43cc3a107d2))) (q (q (w 0x243422c423b86ce 0xaba486c7431216 0x290a539c7b5084e 0x1154521ca63038a) (w 0x1d0c47483b90846 0x243c5314a758e5e 0xd8c5398a7507c2 0x290c470490f8ab6)) (q (w 0x29d64f483a69487 0x10cc30e84d70ebd 0x29cc521872f14c6 0x1d7e48784a506c6) (w 0x242a487c92d0c39 0x1e0c3af83e90ee2 0x1dc608285de8ebf 0x11623afc75f0ca9)))))) (q (q (q (q (q (w 0x12123c1c14d0ed2 0x156c47486bd0e5e 0x12162438383070e 0x298a482c9050951) (w 0x19543af848510e6 0x12145248a6290e7 0x1d7c439839d0caa 0x1d7e1d08930873b)) (q (w 0xa0a439c3970959 0x1b44151890b822e 0x6643af816f0742 0xc8c53246d18472) (w 0x273c1d1475f8cb2 0x21e622d8878939f 0x25be07d867d12dd 0x1b4243cc8790739))) (q (q (w 0x27a430e81bb0866 0x290e028861c8da3 0x1964539c4dd0ca5 0x1f2618687c894ef) (w 0x25ec0cf86d90c39 0x276c27b4a798526 0xf3a1e4c3d50792 0xf3e1f2884b0eae)) (q (w 0x26da3abc3010751 0x1c05549db829a 0x10c43b64a7b8006 0xf8c11888268edb) (w 0xac41a748278276 0x1c4e21b871294fb 0xeaa05ec4e30179 0x25ea53fc11b0b9e)))) (q (q (q (w 0x135c49b4a8184ea 0x1e5e11687969507 0x2112542c31b1311 0x4142fa484583be) (w 0x2a1623a8a84950f 0x1cd21e7c13b079d 0xc8c3b14a8988ee 0x278629b89e09517)) (q (w 0x2a360e980c30b91 0x21d23aac3e90ea9 0x135c3aa838f072a 0xab418687d28eab) (w 0xfac42747d38552 0x34406286b290eb 0x2a3e2b9834c8d67 0x194c27187550cad))) (q (q (w 0x22c2271c64109ca 0x139432945ad8b5a 0xebc3344a918c82 0x2a560db861c9527) (w 0x190426f84e30cb1 0xbde17b82e289c7 0xc3454bc72f14a1 0x2a661568a96861b)) (q (w 0xa322f8c5f11291 0x17e4314828d8436 0xa3431549498c86 0x25241d78a350bf6) (w 0x117c23181c70fea 0x15dc2b885510b4e 0x189a146c19f09c6 0x17dc0a280990422))))) (q (q (q (q (w 0xc8c1468a33011e 0x11d425380fd04ba 0x24341a986550f92 0x109c268870d094a) (w 0xe1c18684e310da 0x29441b38a63152e 0x1af4387428d9532 0x298c14686af094a)) (q (w 0xa365288363061a 0xa3422d839d14a1 0xc36493861c851b 0xe92146c28d1521) (w 0x1f721cec38b022a 0x21a422c46af8d72 0x1ebc42683bc8d73 0x1f261f486e10862))) (q (q (w 0x298c27188091211 0x11345488a51051a 0x29441d18909091a 0x138c531828d1522) (w 0x1ae40a686dc889b 0x113435e83e7073e 0x138c14686af14a2 0x211a146ca631522)) (q (w 0x1084481439f8646 0x100417a87be87cf 0x11842d485cc889b 0xf041a386a489c7) (w 0x12a425683d5042a 0x119423a85cd0b12 0x16a432781d308c2 0x1f243ce86270b9a)))) (q (q (q (w 0x42c2fb4347851a 0x12c410a823d0522 0x97413e860d07d2 0x11d41cf410b899e) (w 0x42a258c655051a 0xd1c31a84b1120a 0x190427e854b0caa 0x1ee432a83af051a)) (q (w 0x1c3a085c7c90c9e 0x1084200804105ee 0x42c328870b085e 0x12341f4884e8083) (w 0x10608586510082 0x1041dd84850f69 0x1f2408586510842 0x102c3df89ee8083))) (q (q (w 0x201c22383bb0cb2 0x195c37784a90912 0x194c32789bb0aaa 0x11d41cf86548217) (w 0x239a1a3c4a90912 0xc8c42384750996 0x1f04500439f8caa 0x111c205839f003a)) (q (w 0xeb41a385550dde 0xc1426b810b0f66 0xc5432983950722 0x1a5a1a3c1b5061e) (w 0x194c182834707aa 0x69c3718640868f 0xc142aa86ef0892 0xf5432983950732))))))))) (q (q (q (q (q (q (q (q (w 0x74505849e8803 0x195c2e6839f0b6e 0x110c1ab8802890b 0x11fc32783d71412) (w 0xeb41cf8485003a 0xca41558305089a 0x12162aa86ef0cae 0x14f41a8809d09cd)) (q (w 0x2c01b82dd064a 0xaec1ed83f50ed6 0xf4448883ad0562 0x1bdc32889ef0f66) (w 0x15d42c986ef090a 0x1bc435185cb0aaa 0xaac32983050cb2 0xc9652d86570652))) (q (q (w 0xef41d789eb0c9d 0x19443e08655073e 0xca652d82ad0852 0x211a242c7fd093d) (w 0x19544328323092e 0xf4400e83ad0562 0x12141eb864f0f66 0x15542ba85b70dde)) (q (w 0xca426b86a30b9a 0x8540aa8147064a 0x194c1c8830509ae 0xc9652d86570556) (w 0xf4430e87e50c9d 0xaec0cd810706b2 0x190401280210bee 0xd1a010c2a302b2)))) (q (q (q (w 0x135c0108329833e 0x248415586530732 0x861928a5b0cae 0x17dc05fc0bf0c19) (w 0x2fa242c1070206 0x1a1436185f7018a 0x18740998627014a 0x193c1eb84f7034e)) (q (w 0x2fe0a48485024a 0x187431386c10a9d 0x121405f81370276 0x5240a282a30c82) (w 0xe641828021024a 0x296c32b8653072a 0x296c1944021864a 0x52611285f6817f))) (q (q (w 0xa8c0ac8641004a 0x2fe32b8399017e 0x4cc30e81a70215 0xa8c32089f10276) (w 0x135c01080bf028a 0x194c1ca8399060a 0xc9452d8921055a 0x18740d383468043)) (q (w 0x296c4908653142a 0x54415186410296 0x861cc83250042 0x2fe3d982cb0795) (w 0x189c223813f032d 0xe7c4f9840b07f6 0x16a41d683b70caa 0x42e2aa86ef0b9a))))) (q (q (q (q (w 0xfd412e840b1205 0x6740ad851314de 0x172c2c986350eca 0x42c09b865114b6) (w 0x3441d683050ca6 0x144a085ca5b0c6a 0x59432c840b0ea2 0x1f6a0cbc9831226)) (q (w 0x11e40f982e90346 0xde423284470886 0xc8c545840b108e 0x19441db8655073e) (w 0x1bbc085861d032e 0x3442bd85a90b26 0x1a8c2e685cb0aaa 0x296c32b86530c6a))) (q (q (w 0x2322085c3ad060a 0x11d447384470e42 0xe7c42386ef0816 0x65e32a83230aaa) (w 0x6d20cec2ff0851 0x6a60d481f38042 0x1bbc1828653088e 0x25ea192ca5b0aaa)) (q (w 0x19040da825d149e 0x19643f987c309a2 0x152c0ce832513de 0x194c0cb83b709fa) (w 0x42c1d6830514b6 0xa4a0cbc4d70722 0x9742f08a4f035e 0x1f0c2688641036a)))) (q (q (q (w 0x102c4f786590fe6 0xfd20cec3910ca6 0x152c0ce8447132a 0x155427e85930dde) (w 0x194c32883bd0b96 0x42c1d6830514b6 0x65c30e84d70722 0x111c0cf88a2833b)) (q (w 0x15541cf86ef0816 0x18740ce83b702de 0x135c1d6810b032e 0xe441828a5b0ca6) (w 0xf244f884f68217 0x6c2ec8a4f0c82 0xaec0da82a30282 0x1de4010815113d6))) (q (q (w 0x42c05f83d505a6 0xc1452d865309ae 0x296c34b40218732 0x8432783d7060a) (w 0x6a405fc6570ca6 0x19541d7839e8217 0x196422187c10816 0x19442aa89110dde)) (q (w 0xf5c1c8830514b6 0x195c32980210c9e 0x16920a0c1b5061e 0x135c0a0844d0816) (w 0x193c1eb830514b6 0x50632b86530042 0x19040cbc8db0545 0x18740a085e1035e)))))) (q (q (q (q (q (w 0x135c05f819f0216 0x28ba05fc6530732 0x17dc4b8816f020a 0x135c48f896311b2) (w 0xee41cc8a5b0546 0x42e2f08021017e 0x11242d085871429 0x296c0858641035e)) (q (w 0x8432783d7060a 0x2fc1d686570ca6 0x67c34b40bf8bc2 0xf5c1828a5b017e) (w 0x8432b86530c9e 0x1902010c1f3118e 0x85411281150546 0xd643f887a50c1a))) (q (q (w 0xf0205fc6a309f2 0x20ec23b83b50566 0x159432c85851222 0x11d40fb86410996) (w 0xd4c3d28683100a 0x16242db84fd0756 0x1bbc221840b0b9a 0x15a085c3d70aaa)) (q (w 0xad43eb8377006a 0x48c0928501078a 0x195c1118a1509da 0xa4202bc61d033e) (w 0x1334306825d0206 0xd5c41d86590716 0x15c24f84a308ea 0x1a8c2bd865707ae)))) (q (q (q (w 0x152c2e685890b6e 0xdec0bf840b09fa 0x15c44e864080af 0xf5c05f85f700b2) (w 0x25da02bc657033e 0x854116862712d6 0x15c0d386410546 0x2fc2fb811b0216)) (q (w 0x155427a86ef0886 0xf5c1df819f0b9a 0x27c44bb40578cae 0x66c092813f0c4e) (w 0x67c26b81a70c3a 0x29f205fc5cd09ea 0x17dc4b883d106b2 0x22743e78155028e))) (q (q (w 0x47c151865709ae 0x1a8c2ba80bf0c82 0x15e0cf80570c9e 0x2122085c11f1091) (w 0x14243f841418042 0xa542fb860d0a96 0x67607e811b022a 0x85408586410282)) (q (w 0x296c329802100ae 0x50608f82a28217 0x155c28c831d0025 0x104420784ed0246) (w 0xd34047895a8353 0x257c32a41f38c9e 0x6a432881f30646 0x27c411185f70286))))) (q (q (q (q (w 0xf6c327849b044a 0x133432c41f38cae 0x9742058475096a 0x1964137888283ef) (w 0xd4c1aa83ab0716 0x40c30681f70942 0x111c0f987e1051e 0x16dc377854b0892)) (q (w 0x17342aa84fd0aea 0x21aa0f9c6570d46 0xace1db882f0706 0x8452d81f30ca5) (w 0x5260a4819c83e7 0x50432081f30236 0x8402b86570216 0x1902085c65314b6))) (q (q (w 0x52608f811b0292 0xeac1c5882f1401 0x102c0fb84a106a6 0x40c223828f0c1a) (w 0x1f842db86ef0a96 0x194c2e6855509fa 0x6760108a5b0cae 0xeac401838b0cb1)) (q (w 0x118c1a9835503e2 0x18340fb83db0942 0x40c1478449088e 0x15442db85a90dde) (w 0x13542e685550fc2 0x194c0ce86550646 0x6760108a5b0cae 0x126c423889710c9)))) (q (q (q (w 0x1bbc22483d50932 0xc8c35185550aea 0xaa43df41f389ae 0x6a432883b7003a) (w 0xf541ed849b0816 0x15d43778449088e 0x7cc32a86a30aaa 0x194c26b819d0446)) (q (w 0x6763278a5b0cae 0x5240ce81bf0c81 0x296c329802100ae 0x1c2085c10b0cae) (w 0x17da0a4c6bd004e 0x1af4306808d0fe2 0x1832046c38f0716 0x9ec13e86411126))) (q (q (w 0x26ec085419d84ba 0x296c32b865300ae 0x55403840578042 0x1fc404685f702ae) (w 0xe0c1c9838f0042 0x1954288838b0c1a 0xe2c30680c51516 0x2361df837b14b6)) (q (w 0x271c30e80e911e1 0x239c1508641034e 0x1104260878704ba 0x1b1432c837b033e) (w 0xc9c3f640e98b96 0x278430e800512d6 0xeb41dd86cf0786 0xe1441b87bf05ee))))))) (q (q (q (q (q (q (w 0x42e1df84d70712 0x1874160805305bd 0xb6c1d686cf0782 0x195418e8377057a) (w 0x1d7c532838d018a 0x15ec1eb837b0c1a 0x102c2e685890d46 0x23f44f7840d05e2)) (q (w 0x194c52d85550dde 0x19020d4c6590cae 0xafc12e873d107a 0xe241c2888b0216) (w 0x23f420589ef0352 0x162436286ef01d2 0x19642e685cb0aaa 0x194c26b83d7011a))) (q (q (w 0x15c0108a5b0cae 0x20ba046c39306f6 0x280c26086550816 0xdec52d86570a8a) (w 0x1fec33f410b8cb2 0x196432a88e70646 0x30442986268353 0x189a0f9c3751182)) (q (w 0x11bc4c481c70f22 0x125c24c81f30636 0x27bc533844508ea 0x7ce52d86570ca6) (w 0x102c3ac88590f0d 0x6a40f9882f076e 0x1b14377810b04ba 0x15d42bd84f50b52)))) (q (q (q (w 0x17342e5855501d2 0x296c32986590d46 0xb7428240e986f6 0x1d8c2bd831d06ee) (w 0x195415986510d46 0x183415f80c51516 0x193c074838b0d7a 0x8452d84d7011a)) (q (w 0xe4c1bd805700b2 0x18341368658811b 0x141415f888b0d7a 0xddc32a831d05ce) (w 0x3442bd8a8b0ec6 0xdec04686350d46 0x23602b805914b6 0xa7c22280bf0c81))) (q (q (w 0xf1412e81f70c9e 0x49408d86350afe 0x8442fb8989038e 0x23c04b8475041e) (w 0x854313834f093a 0x15d42db85890dde 0x17342aa87a50ba2 0xc6c32b83730d46)) (q (w 0x196205fc3230caa 0x15fc25b825d099e 0x71c31a80d10f6e 0x23c23a820f1312) (w 0x854313834f093a 0x17442ba857b0b6e 0xc6c35185cd0f4a 0x189a074c3230caa))))) (q (q (q (q (w 0x25c05285f70e4a 0x27c4320410b811e 0xb0405f80e883e7 0x2fe32b82c70592) (w 0x11bc31381c70aa5 0x4541d5833f1312 0x1fc43db860d0c6a 0xc6c35184f90af6)) (q (w 0x25da074c3230caa 0x189c51e821f0fd6 0x7de32b85f706b2 0x2624429827d0925) (w 0x4541d582d503ee 0x183415880c10c6a 0x1fc41a783770f6e 0x13e42ba857b09ea))) (q (q (w 0xd6426b86a30b9a 0xabc2fb80970cae 0xbbc53f85f701d2 0x2fc28282e505ce) (w 0xc6c191831d0caa 0xd3205fc0590cae 0x1d8a074c359012e 0x4c0678693066a)) (q (w 0xc2c2b4851909ce 0x27405182c10a0a 0xb941a9834d0692 0x17dc08d8a7f0756) (w 0x2fc351857501d2 0x194c02c8057011a 0x15e0108a5b0cae 0xc1c3b1833510bd)))) (q (q (q (w 0x28c04e85e10612 0x42c32a4059869a 0x18d4273853d08f2 0x195c02c80d1019e) (w 0x2742f08309060e 0x231a02cc34d0146 0x1a1c3278215115a 0x189c32b80590d26)) (q (w 0x1661a6808f1182 0x9ec0ce81af0c81 0x19040d78446811b 0x13443cb840b017f) (w 0xfc411680be833b 0x71c1748567041e 0x91c2bf8379006e 0x23431a80d11482))) (q (q (w 0x1a8c2bd819d04ba 0x155437785cb0a86 0x244201bc4fd0a96 0x139c2b3853d058a) (w 0x29041bc837d009a 0x1a8c2bd85e101a2 0x1f642b18012811b 0x11242e383db07ae)) (q (w 0x1dbc3208a4f035e 0x173c172808d0c6a 0x196453281110756 0x15542bd86ef006e) (w 0x23c04e80a30d46 0xd341a480590c4e 0x178432b85c31182 0x1f8437786a88027)))))) (q (q (q (q (q (w 0xde0d786570aaa 0x1f842e381f504e1 0xd5401b83070aba 0x183407e865706ae) (w 0x47432081af0222 0x178400983530756 0xde06087008027 0x1d8c2e385a90352)) (q (w 0x1d8a02cc5cd0b96 0x2361c5860d018a 0x189a02cc37b00b2 0x1d8a05fc657134e) (w 0x2fa0cec63501a2 0xdec0ce81af00b2 0x18740d9810e80b3 0x1a8c2bd840914ca))) (q (q (w 0x164320808d0cb2 0x1661bd819d0bc2 0x1834046c2370f15 0x67402c8a4f0202) (w 0x4e2f0801306f6 0x293c204889b0c39 0xe041364059945e 0x189c4b4861c821f)) (q (w 0x28bc4198409011e 0x13e431a85e10202 0x25a4463419d8d46 0x16404780a50c4e) (w 0x15c2fb819d0c1a 0x6bc4d3405994b6 0x6762f08641149e 0x171c3bd80370c4d)))) (q (q (q (w 0x1904527819d035e 0x195c2f0810b011a 0xde00983230caa 0x1784080810b0ef5) (w 0x16401b860d018a 0x17dc00983230caa 0x15c0108a5b0ca6 0xedc341864e8027)) (q (w 0x864c4875d08ea 0x280a01bc0c50fed 0x214c010825d04fa 0x8652d86570ca6) (w 0x189c0fb821f0e3d 0xdbc32a82b10042 0x3a44a7834f0636 0x16dc27a86c50182))) (q (q (w 0x17342e5877b0aea 0x28bc01b860d0d46 0x2c40828359012e 0x135c02b85e10026) (w 0x4e52d86570ca6 0x218c52080fd132d 0x13e42ba857b01f6 0xb7a010c32301a2)) (q (w 0xcc416182e9075e 0xde412489f30066 0x169c46083511482 0x14d42ba857b0a86) (w 0x2940e982050a72 0x1dea01bc32301a2 0x16604b8057820e 0x23614686410bee))))) (q (q (q (q (w 0xa32085c22f046a 0x842e58399053e 0x22c412e85ab0b4e 0x8631a80d10b5a) (w 0x8423a892f0955 0x189c052801309ae 0xa320cec655136e 0x74c35281a98472)) (q (w 0x8540858627014a 0x344009819d03ef 0xda0cec6550c6a 0xde327862712d6) (w 0xe5c1b382a30119 0x7b450781451336 0x34400980370216 0x67430e86550c6a))) (q (q (w 0x1fba046c9d7006f 0x189c052802108ea 0xdc32a8013011a 0x344009865503ee) (w 0x6a400940218c6a 0x9744d78658806f 0x17da046c2911082 0x1e843ad8627046a)) (q (w 0x19641c5860c8217 0xa44420808d04c6 0x85408585090a96 0x8e4320408d820e) (w 0xdc11e85f7011a 0x8431a80d10026 0xa8c2048a24811b 0x502085c1170226)))) (q (q (q (w 0x25b41414113837e 0x102430e8947125e 0x4c08984d70216 0x162085c08d0042) (w 0x1904146863501a2 0x100430e40598216 0x56c08883ab032a 0x12fc289860d06f6)) (q (w 0x19640a88265021e 0xd9c24384af0d8e 0x135c02c85f71326 0x8431a80d10026) (w 0x42c320828d011a 0x1663ad85f68043 0x2172046c1070eb5 0x5062fb810b86ce))) (q (q (w 0x189c0cf8a830c39 0x41c4be85c71372 0x13542a8810b0bee 0x9e411c829e832b) (w 0x4c3f8860d022e 0x8ec2fb419d8042 0x1e420d4c013033a 0x95431381c70436)) (q (w 0x17dc04680c110a6 0x19040ca825d0216 0x135434c853b0352 0x42e32980210026) (w 0x137401b896d0cb1 0x42e00986530216 0x9ec11c87bb095d 0x65614684dd0cb2)))))))) (q (q (q (q (q (q (q (w 0x32c15a81af0a05 0xd442a78295019e 0x50404b8107011a 0x135434c8551042a) (w 0x50632786a30aea 0x218c0fbc0970bed 0x12ba116c35306ce 0x6a4320822d0282)) (q (w 0x135435186990aea 0x42c32a8323032a 0x42e01080130ca6 0x23941d681250df1) (w 0xf320a0c4d70796 0x25dc22f8125075a 0x15dc2b8853b0b4e 0x2940a082b106a2))) (q (q (w 0x8d4254862708ea 0xc8c10a84d706ce 0x170c1a841418caa 0x8ee26b83cb0562) (w 0x11d411d83ad108d 0x170c116423b8caa 0x25c11d84a90493 0x65419181410bee)) (q (w 0x8400986530caa 0x1ab419b41418216 0x189c15889890686 0x6561a988c10696) (w 0x26240e386a50c4d 0x170c0ca831b08de 0x129c2fb801d012e 0x42c010836706c6)))) (q (q (q (w 0x50401b8013042a 0x19041b8808c832b 0x1a642c981a90ed6 0x194c26a85cb1422) (w 0x19642548475006e 0xeb400981950dc2 0x50408583b70ca2 0x8ee4a68a6e8353)) (q (w 0x19644f785970b8a 0x9c62ba835084db 0xf443b582b106da 0x1a8c50881250b26) (w 0x189c05289770b96 0x14ec0d485f7046a 0xedc233865104da 0x8432984d7075a))) (q (q (w 0x11d401b82150216 0x65437086590952 0x42c4f580130282 0x2ac03c85d2806f) (w 0x644ac820f14f6 0x8b20a0c01d08ce 0x23020cac3230ffe 0x164c2ba876b06da)) (q (w 0x137450885cb0d46 0x50432c86510c4e 0x65432a896d003a 0xd8c1668475075a) (w 0x12bc255835306ce 0x194c26b810b006e 0x190201bc0210026 0x135410d8699033a))))) (q (q (q (q (w 0xda085c0970d4a 0xa320a0c01307ca 0x189c08581510546 0x842378989038e) (w 0x17dc01b84a5072e 0x1a8a085c01306ce 0x1834450827914c6 0x15dc2ba86990fe2)) (q (w 0x2041a6807704aa 0x42c18d833708d2 0xe3c1cb83530042 0x4c1b385f7012e) (w 0x164c362823a80ef 0x196426e89ef0b96 0x1a6c30e40818ca6 0xf0c092883f12d6))) (q (q (w 0xedc32785cd0b12 0x119c32c84dd0102 0x1dc256851d08ea 0xeb41ea80130ca6) (w 0x216a03bc021006e 0x44c204408186ba 0x13544b58529123a 0x1b1c30e83e5107e)) (q (w 0x196426e815b02de 0x135c46580810a3a 0x20428e80210ca6 0x42e009803700ee) (w 0xc141bd80fd0755 0x2944888a110ef6 0x1fc4ce81e10c4e 0x1702089c4dd0182)))) (q (q (q (w 0x1dea0cac25704ba 0xfdc1d5837101fa 0x28442c9830506f6 0x137405285cb1222) (w 0x1d743d58326833b 0x6540ad819d0c4e 0x42c32889ef0226 0x11d4244865909ba)) (q (w 0x1dc04084ad0a3a 0xf5401080130ca6 0x30402c4077806e 0xeac12a80fd0222) (w 0x12f41bd81c704ba 0x12b423a8a1108c6 0x13e42ba875f045a 0xc142bc85a70d8a))) (q (q (w 0x27bc48885cb0d46 0x4c329865909ba 0xc8c01b83d50042 0x16632880770caa) (w 0x211c14681511201 0x11d40a0864f075e 0x195419180370042 0x20602c865100ee)) (q (w 0x15d4085c28d0d45 0x12b41c7822d0e42 0x8400980590102 0x1cba02cc0770caa) (w 0x206256838f10de 0x9741d58a610c39 0x1904268844d02de 0xabc480842505f2)))))) (q (q (q (q (q (w 0x12341f681510d7a 0x20626b8081094a 0x1efc089c2ad0921 0x1dc02c808109ae) (w 0x4c01b86530042 0x16404081128283 0xdc329802100ee 0x2040a0842d0026)) (q (w 0x4c010803700b2 0x92425641138ca6 0x20432c84dd0226 0xdc01080130ca6) (w 0x8602c80770caa 0x1dc01083e50775 0x1832009c0370026 0x55400940218206))) (q (q (w 0x69c3f04013806e 0x1de45985ca80b3 0x135c28740818646 0x9c4458a7e8227) (w 0x115403180650606 0x222c41c4027862e 0x2a405c40639256 0x10c422b40238046)) (q (w 0x16542aa40b987c6 0x103426e85c08283 0x67624388ee832b 0x1e3a0d4c1890405) (w 0x8b64d686bd06ca 0x26a202cc4e500b1 0x46c256848d0292 0x11d4205857c8293)))) (q (q (q (w 0x926219899e8477 0xf1a031c11100c5 0x87c343426d83f6 0x250443b89dc8567) (w 0x11cc03f8326857b 0x24bc30e42bf84aa 0x340b086fc859b 0x150c3bd82470066)) (q (w 0x16d434a42d38b96 0x11dc3c342db8a96 0xa440d58a5485bf 0x212415141ab8526) (w 0xbde081861285df 0xa3432381030ef5 0xa342e543078c26 0x5060a083f88613))) (q (q (w 0xc3e30881030c89 0xc9631e821d0c65 0xdda194c7b70c11 0x172c2bc8329018a) (w 0x192c08186168653 0xd0e068863a866f 0x1e4a1a3c79b09a9 0x69c0c6434983a6)) (q (w 0x8bc3f482a2831b 0x1063a980408697 0x5d21b6c25f0245 0x2543c243718776) (w 0xdd6088874e86e7 0xe161c58111074d 0xe261af83650a55 0x2aa180c3690601))))) (q (q (q (q (w 0xebc27143699326 0x5440db8036871b 0x4a01bca29027a 0x1bc4226413d8eaa) (w 0xab4025439f89ae 0x184439811512aa 0xeec204839f00ca 0x25840a883e507d2)) (q (w 0x4f400b861d03c2 0x12e01b8a290412 0x193a030c7cb0695 0x19541cfc651134a) (w 0xf1618485a7075b 0x12c1de83d300c2 0x82c0f081c7027a 0xdc26b8a290036))) (q (q (w 0x12e0d38726806f 0x1860d9895d0325 0xf262e685731465 0x18741e48a731391) (w 0x273a1e4c11f06a6 0x47c1e488a51242 0x23c480829d0546 0xdc1048061101a)) (q (w 0x231a1e4c1e10416 0x8240df820b00c2 0x4544df40618792 0x112a1e4c88b0fbe) (w 0xc4091846300da 0x1dec13784b50b4e 0x17ec08385c70612 0x103420c86670c8a)))) (q (q (q (w 0xa342d1426f851a 0xa3413784448797 0xf4e21c83ac84df 0x169c1e988c90c39) (w 0x19641e5826f0612 0x2c04781c70ca6 0xf5451480610152 0x136410481e112c2)) (q (w 0x218c324426f806e 0xf4e1f288e48797 0x5643bd818f0d3d 0x1e8c43684a501fa) (w 0xe1c47784d105fe 0x1dec2e386b2831f 0x9f40c98a45033e 0xa340c7825d0496))) (q (q (w 0xfb4157418f8966 0xfc639784af100e 0x13641e9843b031e 0x82c04781e104de) (w 0xdc00d80170152 0x6e51480610412 0xbec32087e30241 0x101452282f50ad6)) (q (w 0x974125827d0aa2 0xe1c21284d109aa 0x63e14683f1055a 0x194a137c9c70b8d) (w 0x2914320826f034e 0x187414684090792 0x13640c7896107da 0x18400d820b0d36))))))) (q (q (q (q (q (q (w 0x28a40548017006e 0xf1200bc20903c2 0x8240f081c7057a 0xdc00b879f00c2) (w 0x11640e181208037 0x21b426884a504fa 0xc4c35e84270e1a 0x1b7426c83630e5e)) (q (w 0xdc03080170036 0x5e1048a290152 0x17942f4838d0bc5 0xe8414681c300a2) (w 0x109c18884588037 0xb5c05b872d005a 0x6c30e402d82b2 0x12ac23a802d036e))) (q (q (w 0x7840e383e90f3a 0x82400b80030416 0x6c21888ba8037 0x6e10581e1077a) (w 0xeec170875313b9 0x5cc3858421080a 0x82400b81e10036 0xb61b080aa8037)) (q (w 0x258201bc87706d1 0x8240f0801b07d2 0x185445e86108037 0x3143074061818a) (w 0xc243bd85a700c2 0xc0554061851a 0x1b9405bc1df002e 0x12bc0a88a308243)))) (q (q (q (w 0x2dc30e816d06ce 0x1c205bc209002e 0xd9c24684af02ae 0x56607e8a451326) (w 0x134407783030851 0x56441b838b01aa 0x3f414f801b002e 0xb441d541598412)) (q (w 0x3bc0238045005a 0xb600180d51116 0x29144c9836700e9 0x3f41f68157005a) (w 0x77c0f0815912c2 0x3f414f801b002e 0x314306402d8412 0x1902023c0fb008b))) (q (q (w 0x194c30686591502 0x23c02385090a96 0x1d64648652808f 0x2da0acc6e50155) (w 0xa34016801b008e 0x3544e241218242 0x25544e68121068a 0x77c0f08037095a)) (q (w 0x48600b80030412 0x3c407781110115 0xee06a82570076 0x2ac1e786e500c1) (w 0x7840e38173077a 0x11d40168003011e 0x484267848d0076 0xc1a016c1df002e))))) (q (q (q (q (w 0xf5427e85a1088a 0x1b942578981051a 0x2ac04783670292 0xec01682570182) (w 0x133c268848d0816 0x82400b800303be 0xb6090801b016e 0x1af41b183ed095d)) (q (w 0xb61048121005a 0xee00188b906d1 0xe92030c2e10809 0xb401d80fd0026) (w 0x5c00180370036 0xee10481e103be 0x1d9a023c28d008d 0xc01b80470026))) (q (q (w 0xdc25689550076 0x5c00d80b70006 0x5640f081df0412 0xde0ef80170006) (w 0x136201dc35d13cd 0xabc030843b0026 0x254c257884b07da 0xdc01d8369098a)) (q (w 0x2dc0c1802d0496 0xc10481df03c2 0x1902001c01b002e 0x8cc10840178b8e) (w 0x81c47d401b8006 0x83a00dc1e10036 0x2092016c08f13aa 0x6e415140378592)))) (q (q (q (w 0xcfc3a1403b823e 0x11e4a089dd0eda 0x18642b827b0695 0x22e0c8822f12cd) (w 0x11ac18d8a8f0b99 0x242c28e848706a6 0xa740f689270772 0x4cc0d982a30db2)) (q (w 0x22c0478191045e 0x47c3e7408b918e 0x231a045c08b016f 0x2dc10880f18266) (w 0x2dc07841218456 0x230c2af8772816f 0x97413f86350c1a 0x544151829d01fa))) (q (q (w 0x24640f681c712da 0x8ac090808f016e 0x22c52d808b14ee 0x272426d89748117) (w 0x3c6366808a816f 0x644090c4db0cad 0xb6016877a8293 0x22e045893501e1)) (q (w 0x22c078c1131435 0x259c0018a2c8117 0x296c0c84113845e 0x4c045811302b3) (w 0x63e52c89748227 0x8420acc01302b1 0x8bc48c80038006 0x47c08988c68323)))))) (q (q (q (q (q (w 0x44e045815900c2 0x4e447481e312a5 0x1b1c1d0801b041e 0x8bc04581130322) (w 0x18411786c71276 0x44c406808b0322 0x18613d87168037 0x18432c801b0291)) (q (w 0x6e07881130116 0x55446784c508b1 0x186236814d0466 0x1da44a289531211) (w 0x1fd40a58459098a 0x18400c883f041e 0x24d40f1879f0b76 0x23a419d874308da))) (q (q (w 0x14ca030c4d903c2 0x1ec004408b86b2 0x1f41ff875c81e3 0x44e4ff8007108a) (w 0x8b42f041498012 0x267437d861d00a2 0x2ac0a480d5050a 0x13644ff81130036)) (q (w 0x5b421d40ab83c2 0x2ac3a680090efe 0x2ae26c80610226 0x4ec41f823114f5) (w 0x27fc08980ab0012 0x2a1407440ab89b2 0x152c1ac856f0a66 0x8cc083828f0cae)))) (q (q (q (w 0x194c32085f7034e 0x187410a801b051a 0x22c32b40e98032 0x17dc23a8233020e) (w 0x85407488df0c82 0x97405580190152 0x136403081e10036 0x15c2fb406193fe)) (q (w 0x23c00d828d0c82 0x3c405488530182 0x15e4ff8061007a 0x1914321838d0c91) (w 0x6dc1244061851a 0x2a61f588e08117 0x2ae11e892f095d 0x8cc001c0030419))) (q (q (w 0x8dc14d40e98272 0x4042ef40f1837e 0x11aa080ca3f0c16 0x1b441464113890e) (w 0x52621a88d68273 0x1f02078c11901e1 0x137c4204159855a 0x77e0e188268323)) (q (w 0x1e0a0f1c4db1511 0xe8402041ed82aa 0x81e1b383888083 0x29e2104c4dd1421) (w 0xce415f420b89ca 0x8ae51d865e841b 0xa4a117c28d0651 0x2822124c287051a))))) (q (q (q (q (w 0x10bc238426f89c2 0xaf626d82de850b 0x8aa15fc1bb0c39 0xf941dc422b892a) (w 0xb464e189768593 0x184a16bc86712d9 0x18f216fc61709c2 0x1872170c63b09c2)) (q (w 0x113439441338266 0xe407942f58846 0x18f201cc0dd01b2 0x14c206cc5f3044a) (w 0x34431a40dd84fa 0x18d44ec865885f7 0xc461b985f6860f 0x188a189c1ef03b9))) (q (q (w 0x8743374325864a 0xa12194c62d0c8e 0xc4431a433985ea 0xcfe10e81908623) (w 0x2a0a188c3110c4d 0x135c3944345836e 0xd860aa84568697 0x18fa1b4c1b31355)) (q (w 0xdce374860904ea 0x187201cc03901d9 0x23043134389886e 0x221c0bf84ec871b) (w 0xb621e2c2930982 0x5dc20343cf82f2 0x64536403d807a 0x9f452243d384fa)))) (q (q (q (w 0xc541e443eb84f6 0x1d3c395431587be 0x264a1e4c38b073a 0x1c2433443f1846a) (w 0x35a1fcc6450c56 0x534032407b80f6 0xe2c03883930722 0xfee1c783930706)) (q (w 0xfec00984091529 0x1c446d88c687ff 0xe4c1c184d707fe 0x1c61c583fb071e) (w 0xae038802b0d79 0xa60df802900c9 0x1d04264834b0025 0x1dea032c3930722))) (q (q (w 0xe2c0158a45008a 0xac0fb8065051a 0x1ec34680d68057 0x18341318640808b) (w 0x98c529829280cb 0x135427d85510206 0x18740b2865080e3 0x1940388421048e)) (w 0x18d430680130c82 0xa3426b84d509f6 0xa0401584d11186 0xe3)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(1,1121499123901980838),(9,1966303),(11,864761501226237984),(12,1094477526137757831),(13,1581239),(14,1094503917638443208),(16,10469515297),(17,824246703007891591),(19,72846562074681999407390865),(20,7822356348138482303121),(21,16980369629),(22,55617339787097661344317466),(27,4427691511731695550508),(28,66497856892333821558685842),(29,106115221545105),(30,8966171565502290649262),(31,1071985919098314891),(32,1139547611097555148),(34,846779546565230748),(35,1121528813870055600),(37,111225787599529898595065903),(43,133605562474679),(44,508942495779250208),(48,73148646198845036336513074),(49,132506050601113),(50,105563585749051),(56,1139533314157658268),(57,66498742345056558871937164),(58,131954280636463),(59,576524531696025650),(63,133605830647955),(64,70376529748018),(69,16175128751),(70,157234525061145),(84,1085498366308745392),(85,1121527163595907225),(86,12215058583),(87,76171292834334579537576138),(91,1135043455203942447),(92,132506654998704),(94,76472675203001665288863776),(95,1116992767508480032),(108,9150422813657874776121),(109,3383607),(110,9335146978822566682758),(116,136901748514951),(117,122060287778969),(120,106115489800337),(127,10470228001),(128,105563586428961),(133,3506368),(134,122056328028305),(135,1094445086584299549),(137,1139547611231699154),(144,16644055165),(145,27112407084),(147,38690238179429178918953002),(149,31131758528153741401669642),(152,747746613329252432615714422826),(153,12282290222),(154,96218677125255),(156,136905372213377),(158,16980582623),(160,576519582752784426),(161,1040432681274515591),(164,1094503917638443174),(167,930968692939103469410059976756),(172,1139544312495554773),(186,9335137998015013798062),(190,911232676960712175905661231149),(194,109411771653782901061181479),(198,11142342363015744405542),(199,1117024658647949359),(200,11806479192865622130720),(202,563013732679901244),(203,1071962825998852256),(206,9335174031211019190460),(212,11437233557518913232918),(213,960738189273935717818408632337),(216,4132304886632685076496),(218,14228791441),(237,34456378341592113569161234),(238,34456525915544701768908806),(239,1085494516071473297),(241,13872514559911175585817),(246,9298244509317503516857),(249,136352328237113),(259,1139543762404057241),(260,563013732679901276),(261,96722588789153246367678496),(262,8966135554847280685234),(265,38385170492571267276562905856058064922),(275,4427475312559356477464),(277,76171255940843675956478008),(278,139103120334993),(279,864793393506254922),(285,7627097208897392872371151748735037),(289,213858702778378),(292,1441187618913386528),(308,4722848401019082522671),(310,7302553858654636807933865931235379),(311,544997684231733304),(312,235850747658262),(322,1139543212648317132),(326,1572993),(338,869295894964731965),(339,220457719136328),(345,4722911482202137485337),(350,563016481593196636),(351,132504104607790),(356,136904903041251),(358,15973818414),(360,1396246730127106097),(361,316944991036607071517210263570),(363,76473745663679569562755270),(364,3910943956098768789514),(365,8356949515742184425547805761994777),(367,1117024659453255708),(368,1117024661466521658),(375,936854837177614481),(378,1085498367852429517),(379,1080949679992610849),(380,1071985919098724522),(381,1523739),(384,1085498366912831664),(387,1135009365041209376),(388,3408064),(390,15772401710),(391,1053947876390813729),(392,837769596450635808),(393,34456525938062699905761286),(394,1121518363744641169),(402,9150449853955188408377),(404,9150666030035837517881),(407,921139219441970303187357696050),(411,1116998271174115361),(412,1139543212849717474),(413,133605831123122),(414,28590456799250),(415,96718677800160054364004384),(417,131953878499355),(418,132506117922991),(419,576490992228941846),(420,4722884429266077171738),(421,132506990665936),(432,1085498366040154288),(436,1053967122341306543),(437,9150584974039846224024),(438,1819489987679707180),(440,76473487400253688972263598),(441,1135009371148263485),(442,999920077045473433),(450,1139532765475348633),(452,16040943662),(454,188028702883922),(461,270248416054059033),(462,1139532766012219537),(463,1666460520423514162),(464,139104932995265),(470,1666464918739402802),(473,222109000056931),(482,7870515857365493512154195773849632),(483,108816532174566936611143718),(484,76473597995132691181445265),(485,12618662923086179336214),(487,3910943957748170448906),(489,9335146978823170875549),(494,1085489570752209041),(495,1121518366965891229),(499,1139543212648104124),(501,1139514622124163105),(504,136905573720217),(508,6490985162157264901185089604812832),(513,1765440743830511622),(515,1094478076094898346),(516,1179695),(525,4132561623149539917868),(526,4575283480918569156652),(533,76171219038350535755956365),(549,222652312666118),(551,130307833077937),(552,1085496715766096047),(553,1139543212648358064),(576,297140974715081595626671513649),(618,3539072),(627,213856219643910),(628,13651153631026661179442),(629,216055242899462),(630,26038665260),(631,195164521971718),(632,26374209580),(633,27447951404),(634,3449143),(636,3514655),(637,3547451),(638,3383424),(639,2269453),(641,207175479537516550),(648,2351232),(649,576493741612023834),(650,26911080492),(651,7504798598752878648182125481050156),(652,3187015),(653,1058472918575931567),(655,218258695880776),(659,3481903),(660,3547439),(662,11437526296992653131814),(667,102814874558598),(669,3547447),(670,213310893555784),(672,130853695242279),(673,3416379),(674,563016481593065532),(675,3350845),(676,11806479192865622130736),(678,11843386222601269084216),(679,11806425149669892284448),(680,3547457),(681,576527276448301081),(682,3473536),(683,222656742391880),(684,222659225526348),(685,134156727894228),(686,224306009833544),(688,1765467133854670854),(690,1842034374364004401),(697,3449175),(698,3514711),(700,3416411),(701,3514715),(702,7627097171416228316220263823319101),(703,576493741612089370),(704,37783396497502685851615297),(705,1000367381845531653392973578284),(708,3449191),(709,3481959),(713,3416427),(714,3481963),(718,60150082105389207237457291260216049706),(719,517290344743221007296047717385400513667124),(723,3416435),(724,3449203),(728,1121530463339176129),(729,36573880323514957748928556),(731,3449209),(732,7084252354570109820987),(733,1053945679448522926),(734,16174735535),(739,576496490458251296),(740,252231819058216986),(741,3408000),(742,3440768),(757,9150404794861318774800),(760,1116998272919207993),(783,1080943079768596527),(784,9150639005139001606187),(813,9150639029324163661929),(822,106114617442457),(825,1071983720075149446),(826,138555110064257),(827,9298280542513911234761),(828,2629919),(829,8486340029205837258813),(830,157234122457110),(832,1094503917638443206),(833,13872496542763753201752),(835,576527280542253112),(836,378344154973241388),(837,4722884455657577693222),(839,12282380438),(840,3088512),(841,544999334170386520),(844,3547423),(846,11142297321521979711530),(848,124806986326186),(849,3506304),(850,576491542320398358),(851,8855301932278463569979),(853,1094477525801844870),(856,1044962122311065775),(858,1139513522008596634),(859,132504104665248),(861,576496490458316832),(862,16980353224),(863,1396217593001721878),(866,3416445),(868,1139516821147631770),(869,103366643826827),(873,18136064257745605194104854),(874,1139547611231699122),(875,1094504467595583658),(876,127005875372207),(877,2842967),(878,9335174030110299455672),(879,139104395960529),(881,136903694753952),(883,127005875364010),(885,842274297670213779),(886,213858971246598),(887,3481969),(889,130853629116465),(890,9298244511517399384240),(893,16040878255),(894,234211371087118342),(895,3947837444795876392966),(897,9150639008432972570679),(898,1116998270905163831),(899,13208332681418425950255),(902,1139544862318362829),(904,136355885498585),(905,15772115119),(906,11585073225236054728730),(908,130853629116561),(909,27179474962),(910,138546586230899),(913,14020088508102268911676),(914,1094477526070403222),(915,13577366650333239574576),(919,16711885004),(920,1135044011537178840),(921,563012083009585200),(922,13872528070710124806169),(923,8634112159971199967296),(924,16712106200),(925,2176963526717731848198),(927,106115489996960),(928,12953551008),(929,16174973137),(930,1094477526070509718),(931,122060287877280),(932,9335151511563212128460),(933,100617260679225),(934,1094477526070542490),(935,122060556279968),(939,72846562281881120793821344),(940,133605831188693),(941,157232310468633),(942,1094498968359362743),(943,190232424317043),(944,563016481593032760),(952,864770297587572761),(953,1288061931168702486),(954,85772108693537),(955,1099011914909311159),(957,70370891874326),(958,1396217593001820182),(960,132506655146167),(962,70372703862806),(963,576529479565672540),(964,8966176092743833936025),(966,1139516820946133145),(968,170428060852274),(970,128106058088608),(972,1071952929722081323),(974,136905372663991),(975,16175161566),(976,157233854021658),(979,13208413754460270772294),(980,1139539363484934301),(982,15772475614),(983,1121527164602958040),(984,8929296115395498295479),(988,139104933011672),(990,1121530461929537689),(991,1071986469458690252),(993,139104530301141),(994,106114683740217),(995,1035911485299933273),(998,828762948696744074),(1000,157233854021661),(1001,139104396075213),(1002,16175128798),(1003,27179311110),(1004,224858517020733),(1007,122059549286545),(1008,576496490189815840),(1011,1139516821147484313),(1016,19193372697),(1017,1139540462862344379),(1020,106115489857593),(1024,157231907807249),(1029,562985691509030944),(1031,190223900885021),(1032,103366642786331),(1033,9335169527061703000269),(1034,4575296993366718709804),(1035,9335169527061367455961),(1036,114852675792886373922201692),(1037,1139543212648112304),(1038,1819522973296992308),(1039,76171477315286115515269330),(1040,8929066404873044705419),(1041,1630361895557636173),(1044,1071983720075436198),(1045,1139516821147566234),(1046,1121528814138884313),(1048,13208386729564038815782),(1050,130853696225326),(1057,1089974476467519658),(1059,576524531696156754),(1064,10552654602935479763064),(1066,1085498367650955449),(1072,9335169527061636006076),(1073,188024206589974),(1080,136905372663992),(1082,1139543212648202444),(1084,136905372475521),(1085,1558296054108479517),(1086,6490985146439458115534816635379744),(1087,1094503917571096746),(1088,130853696299051),(1089,37783396483989687744757812),(1090,11806479223652350337056),(1091,114859759342597481028821024),(1092,1747432393037717551),(1093,14832697501),(1094,999917878492332189),(1095,96718788228419618550841369),(1096,1819489987075645487),(1098,1094503917571219660),(1100,1058470169796796554),(1102,12953264273),(1103,1094478076094660755),(1107,6936818041062713122950),(1108,8966135548799832473746),(1109,747734221765796391422965989382),(1110,1040432681274695830),(1111,1085481870144184456),(1112,1666395641519497271),(1114,576487143736950822),(1115,11437499272096421175334),(1119,1139547611231699156),(1121,12483526683),(1122,1080966175620202523),(1123,1425552),(1126,1139547061408858300),(1127,1135043461848514738),(1128,129205167063215),(1129,9335137998014611202235),(1130,8966189605742276296870),(1133,130854300287151),(1134,12416573610),(1135,1099011915781652655),(1136,1085498367650988208),(1137,4612231018310575874092),(1139,138555110080629),(1140,16175194339),(1141,1139547611231781052),(1142,8486321992267675230262),(1143,1139544862251368636),(1145,1135029165378240668),(1146,136902151110816),(1147,122060555944025),(1148,1071953480082710663),(1150,13577348635934797389872),(1151,111225640025577860217970735),(1155,1139547607875936432),(1159,16174948526),(1162,116562394153159),(1163,112163810771143),(1165,1116994972370542650),(1168,131955691233424),(1169,15503966383),(1170,9335151511563212071100),(1171,15772401839),(1172,76472675504782428916056208),(1174,16174948399),(1176,9298280541963954241712),(1177,1071985369409781935),(1178,16175055023),(1179,130854166069423),(1180,130854300205102),(1182,10201079841),(1183,9298276032309361516649),(1185,9298276039463032807607),(1186,76171477315285562806436023),(1187,136902151209135),(1189,113643749955257346237980728),(1191,1540297600731914262),(1192,136903225057464),(1195,1992482572432975388678),(1196,1040432681274720431),(1201,12953452697),(1202,11437499272096421175318),(1204,100617059246230),(1205,126456051392551),(1206,1139547611231748280),(1207,1288131758478589974),(1208,12215058455),(1209,9150620988537844391975),(1211,170428060852262),(1212,1288061932712206361),(1215,11437247068317056942099),(1217,109412398870107956040917039),(1218,4464621008333423632416),(1219,869298093920878737),(1221,56825417187140971892138077),(1222,1842038771873669164),(1223,1914089222441812010),(1224,116010960470195),(1228,999917875270754449),(1230,133605830836370),(1232,96768768688167),(1233,999917878760439953),(1235,544971292731113504),(1238,122060555886737),(1240,4722884429816101527578),(1241,13872496542763753201720),(1242,4612194960923368480800),(1243,1089973376754573487),(1244,508942496047685664),(1246,292762566370123794),(1248,9150404801458388541468),(1251,138548934615101),(1253,27179474971),(1256,131951865233435),(1257,136904768684089),(1260,562985691509022752),(1261,1089973376687415471),(1262,1121528813870317752),(1263,1094501715594903735),(1265,12483518599),(1266,102266795638811),(1268,12953329711),(1270,136905372663961),(1271,131957099831405),(1272,136351656190009),(1274,1099011914909302966),(1275,12953460783),(1276,132504104607791),(1277,7626800101776549144912080545464376),(1278,1288131758479573024),(1279,133603213631638),(1280,138554573144173),(1282,138550948364315),(1283,9298212957725321977899),(1286,869298094524858417),(1289,1071983720075288753),(1291,188024609464345),(1292,111225787635561995961163824),(1294,1080949682677350433),(1295,999913480177057945),(1296,1053925883809448025),(1297,1080995317913796655),(1298,12953460782),(1299,1035913683047555097),(1301,1414163272303001629),(1303,102263171579926),(1307,130854300278950),(1308,133056410968286),(1311,85771571175457),(1313,1425425),(1314,105563586494497),(1315,1135012669683630113),(1316,136905372475552),(1317,999917878022512687),(1318,136902151102624),(1319,12886081569),(1323,96718788444595699669467183),(1325,16644964481),(1326,1117024664419311718),(1327,136902150979729),(1332,8486322008206566809616),(1333,842269349062525062),(1334,8965964399369407144070),(1336,8855473083357954695207),(1338,999920077515530287),(1339,16913399937),(1343,990906280922259601),(1347,864774695634083857),(1349,70376462450714),(1350,4243016880121228558365),(1353,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573735,get4 s2573735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fa03dc36713b9 0xc5c53f40d7836a 0x1dec052862683ef 0xa4e1ac82da8503) (w 0x1a4a16dc1650a25 0x1d0c1a5438388ea 0x55422b80128697 0x135c150829d0732)) (q (w 0x704009439180e2 0xe4603883910727 0xe44262834b0025 0xe6c2fb43918916) (w 0x19444b1861d02ca 0x18d421081c106d2 0x27d412e860d0026 0xac1c884cb099e))) (q (q (w 0x195a1b4c0710036 0x17dc1d08a8d043e 0x18d432a862701fe 0x1c400d860d0026) (w 0x1f1438a436986d2 0x13d4285854312ca 0x258c1b443918a1a 0x1c6038839300e2)) (q (w 0xda613f81170e81 0x6fc2ed4393851a 0x190400d827f0542 0x2343ad880101fa) (w 0x13e42fb807105f6 0x1c41b4828d0d46 0x17dc39a865684ff 0xa3438285cd0b6e)))) (q (q (q (w 0x1d2417282a68737 0xf4424183e30b5e 0xd3415882c30666 0x11bc1dc831b06a2) (w 0x4941cd847513ea 0x1a9410181c70392 0x7e426b84b30e0a 0x15d426a853b08b6)) (q (w 0xa9e052828d0d46 0xd3c1f282b105ad 0x1ce44fa83530772 0x1a8c2ba82a7090e) (w 0xa3405281f909ae 0xb5e3e98012854f 0xb9621087c310e9 0xda415382d70026))) (q (q (w 0xa9e13f80710056 0xa3435281d30ca9 0x9fc052870505af 0xd460388369054e) (w 0xb5a1cdc44f0755 0x17fa1f2c0a5042a 0x22c432083fb8436 0x29418482d70b4e)) (q (w 0x1c41b482a704fe 0x218c1fd43ff88ea 0x1a8c16b85750796 0xffc1f284ad06a6) (w 0xa9c1a88369051a 0x18d4038827f014a 0x9fc11b878c84ff 0x9405d42a780e2))))) (q (q (q (q (w 0x3cc00380790092 0xab4044803901da 0x231a01cc48f0e22 0x278c077404980ba) (w 0x10a41b282bb0606 0x5440db83ab07a2 0x187409b819b089e 0x9fc08884d70812)) (q (w 0x17601584d100e2 0x1741db87891151 0x4444948087064e 0x133c245807104fe) (w 0x2d41cd405d8056 0x231c26b8969126e 0x21c19383b91152 0xe402e848b1252))) (q (q (w 0x9fc08884d1099e 0x4a02ec02b00e2 0x134402e80798842 0xc0c02f405d8056) (w 0x17401280d705fe 0x134426780390916 0x1c413f81110056 0xa04118802c8073)) (q (w 0xa3431a82fb149e 0xa9c01c825d04fe 0x9418b88ae8073 0x1c413f81110072) (w 0x2943478626804b 0x940094039811e 0xd9c4f68012804b 0x9613f802500bb)))) (q (q (q (w 0x1dea02fc2ff055d 0xe641b040398072 0x135c0e08741053a 0x6dc46d40718026) (w 0x293c3d0408789ae 0x21c0fb87cd0c4e 0x9542dd86cb0182 0x13e40158813004a)) (q (w 0x4c038828d0d46 0x20432a4087827a 0x133c23a8087038e 0x21e038828d0056) (w 0x195432b8a170bed 0xa343518575010e 0xeb2038c13d00e2 0xe431381c70f02))) (q (q (w 0x183406281030fa2 0xe614683bd0c82 0x21e52281f70201 0xa3435184f90071) (w 0x9ec13e83090b4e 0xe6009802500e2 0x21c229819f002d 0x13441dd825d04fa)) (q (w 0x234c2108285051a 0xac00988130072 0x27c200bc13d004a 0xa44054848b0eee) (w 0x13542e38551033e 0x135c043828d04ba 0x9ec13e813d002e 0x9ec320802b004a)))))) (q (q (q (q (q (w 0x277c43e4039804a 0x85418b89330c3a 0x15440cf82910172 0x19041dc84d50b8e) (w 0x135c17280870072 0x9f412e8017027a 0x9413d828d0056 0xab4213834a8073)) (q (w 0x2a201cc0130072 0x135c00984270382 0xe4267848b09a2 0x112038c02b002e) (w 0x1e4268404583c2 0x2fa03cc02b0072 0x2a40cf81c3149e 0x122c2688013084e))) (q (q (w 0xac01c84cf0c82 0x4f400b807109ae 0x29b40a688f88057 0x1a3c01e804507a6) (w 0xe403c802b03c2 0x5e01284d7002e 0xc8c545881100ed 0x181c00d860a804b)) (q (w 0x1902015c21f044a 0x1b6c43d4039927a 0x17ba01ec32310c6 0x116c33b402b8056) (w 0x1c604f897e808b 0x1e617382f107e5 0x22d42a581fb0a91 0x9940b284fd04d2)))) (q (q (q (w 0x18e41d78636810f 0x27e476862a8113 0x179a054c43511a9 0x2a1a05ac6470212) (w 0x175205dc5df00c6 0x41c08480bf80c6 0x10cc49b40bb8176 0x3b60aa821081af)) (q (w 0x28e2077c1070c01 0x15d41a640f380ae 0x64433c867c826f 0xd642a6854e827b) (w 0x1f44ff41b7844a 0x1f60f0875d133a 0xf320fbc0170459 0xcc425d41fb82aa))) (q (q (w 0x1f642ae847d0d0e 0x13f42df854b051e 0x13f42d0844507b6 0x88c24d859e8423) (w 0x6c4c68606845b 0x18241b9826b0c16 0x7c42c1426b8966 0x138424f894b1106)) (q (w 0x9da13fc41908ee 0x8b40fa826b047e 0x15742ab854704fe 0x16fc2d48419082e) (w 0x17342a282bd0b42 0x11dc10484e109fa 0xec418f884684d7 0x106444184f30b0a))))) (q (q (q (q (w 0x13842a282bd03ea 0x128424e84770412 0x1a4423b869309c2 0xa6a0fac61709c2) (w 0x67c144860b023a 0x17bc24f8449042a 0x13841ad83db058e 0xd54135427784ba)) (q (w 0x15142d085b504ee 0x11dc27081f509fa 0x3cc35841f58c2e 0x15f41ea860f0026) (w 0x182425c86070b02 0x181440585c7134e 0x175c3058051035e 0x10f407e811b023a))) (q (q (w 0x138427e85b50b42 0xdf41bf855c81e7 0x12e42c083db0fb2 0x9de21e801284d7) (w 0x88c13fc37d1105 0xe941a98761093a 0xdec13584bd04ee 0x138427e85bf0b6a)) (q (w 0x185c23b81f501e6 0x111c12e8a0c84d7 0x85410c827f097a 0xd4c1828761093a) (w 0x16841bd83a5074e 0x138427e85bf0b6a 0x6c303847701e6 0x10f4135860b0026)))) (q (q (q (w 0x1d82079c61703ea 0x3cc01585ef06b2 0x1c6c1d940f38c2e 0xcf20fac1650d3a) (w 0x260c0fa82198346 0x17940d7864483eb 0xfa442a84ae84d7 0x9fe0d988d084ef)) (q (w 0xa1607d804f0dd9 0x249214dc27d080d 0xe9c3ef81b50792 0x3aa153c38b002e) (w 0x9743fc40eb86ce 0xb1e02a873a8577 0x107216bc757074d 0x87c10142e785e2))) (q (q (w 0xc0e40d83e685e3 0xdd218fc017124d 0x47450f433d8716 0x8941ac80bc8697) (w 0xd6e00d864086a3 0x6c30d851b13b5 0xd8600d861b0db2 0x4fc0a481510db1)) (q (w 0x52600d861b06c2 0x5241de84390f61 0x23e21b0c01b0c36 0x94407688a71426) (w 0x10e409f83610496 0x186c0a483bd0d62 0x10e40fd40ed8036 0x5241de80ed12b2))))))) (q (q (q (q (q (q (w 0x1b9c00d861b027e 0x1192076c01b0c36 0x139c28f81cf0642 0x107c40a85990b36) (w 0xd4008817f087e 0x162c41888b5058a 0xbac2e585a70aaa 0x6520a4c3af0282)) (q (w 0x10cc30e41cf88ee 0xb160e3895883f7 0x1952190c38b0749 0x59409340a98152) (w 0x7240e881f4824f 0x49c294859503a6 0xa72093c4d50aaa 0x7d613d81d191b6))) (q (q (w 0x7c21482a90571 0x1fc10680090fe6 0x1f1a03fc27b04a2 0x195c32984e11296) (w 0x36c2ba85b5069e 0x25c431387910a72 0x1aac00f82b10036 0x2b403f86c9038e)) (q (w 0x11d411b801b042a 0x54c0a388ef090e 0x64c0b6827b053a 0x9ec468829d028e) (w 0x7d421c86fb0866 0x5c49a407f8366 0x241c421816f10c2 0x1fc13d801b0366)))) (q (q (q (w 0x47c3a0407f918e 0x2da03fc27b00fe 0x1bd426b83a7062e 0xa3433a81c102aa) (w 0x486090865881b7 0x6c31684e10c5d 0x27e41464155851a 0x4e609c80b683eb)) (q (w 0x7a2106c1f514ed 0x676146801b033a 0xa34128c11f031d 0x7d4146819d0e7e) (w 0x834146807f041a 0xa344f482a0833b 0xe1c014419d833a 0xa614681b5074e))) (q (q (w 0x44e4b682c90225 0x47c14c81f5831e 0x9ec0f3808303d2 0x836146801b033a) (w 0x83447a8029031d 0x29dc13d81e902b2 0xa60ce828d0036 0x7a404181bf03e9)) (q (w 0xa5c00d827b03ce 0x29dc0ce8029051a 0x21e414640298026 0x836090802903eb) (w 0x29d214bc1c10519 0x24b400b828d098e 0x24b405c83b908d6 0x79c0f48083052e))))) (q (q (q (q (w 0x6c014820d04f6 0x1952014c19d051a 0x4e447a4083919e 0x36a05cc0b7051a) (w 0x47c1518a4903da 0x70405c8317051a 0x11cc32a40b9851a 0xa3452586bc81b7)) (q (w 0x130c2364139802e 0x27e4180845911d2 0x26431a803d0caa 0x4e41a982d500fe) (w 0xd2c313860d0bee 0xa4146801b0d7a 0xe2c1c3837b002e 0xa32014c0b90dbe))) (q (q (w 0xa400b892d14ea 0xe4407d40298172 0xa60148a5a807b 0xa8a05cc9f70519) (w 0xa3411c80b913d2 0xf32014c0290173 0x121c2d84139828a 0x734122419d8daa)) (q (w 0x5c09041e784ce 0x13842fe41e98172 0x99e18d8136841b 0xa5e0e2831705ad) (w 0xa6601481e90f59 0xa3418b811f05ad 0x10bc14681c1016e 0x2e40f480290cea)))) (q (q (q (w 0x7a61068600816f 0x91c0b1815d058d 0x1b4c4bc850b0a86 0xa6452e81550252) (w 0x9ec17080c704ba 0xe4c16f828d0e82 0x55404a80b70172 0x2e414682510172)) (q (w 0xb9413d8370818f 0x5560e087d30606 0xa640aa80c703d1 0x60c14680b9016e) (w 0x7dc0c740298052 0x1eb205bc0290cea 0x7044b140b9802e 0xa3401480b7018f))) (q (q (w 0x2dc1b386e2816f 0xa61468029023a 0xa430e843314b5 0xa40e8861c816f) (w 0x18740d980b7051a 0x187205bc28d0052 0xa34014811d928e 0xc7c30e40b7816e)) (q (w 0xa451241558052 0xf4146415d851a 0x195406880fd02ba 0x6c0ae88f512e2) (w 0xf6146801701d6 0xf408989910339 0x2dc13d801b0472 0x296a01ec155051a)))))) (q (q (q (q (q (w 0x187400b803d126a 0xa3400d86270052 0xa3405b827b0c6a 0xf63ca86f48053) (w 0x29da05bc0290241 0xa605b81f50052 0x135205bc7a10a22 0x44e29d80eb8052)) (q (w 0x193432281cf0c8d 0x1a9c17b85c68243 0x556014863b0c8e 0x17d2010c0210c81) (w 0x29404b86250e4a 0x43c3bd8633011e 0x5c3268029018a 0x10a087c0210c16))) (q (q (w 0xbc02d808509fe 0x1304443831d02fe 0x203c2e380e101be 0x141c2a582750702) (w 0x172c2bc84fd0b7e 0x27435184f90fe2 0xbe01480c50ef6 0x15e407082ed06ed)) (q (w 0x13f42e5802f0a0e 0xa41c080c504ea 0x43c01086590c1a 0xc5c009402f802e) (w 0x16e0148a568087 0x135c0a384091271 0x4c1ca88710086 0x37e3a18012810b)))) (q (q (q (w 0x38608481070ba9 0x190407d86790321 0x6aa087ca4f03e6 0x13c026809d09ce) (w 0x13f451782650a96 0x195c2f08a4f0c82 0x5c042801b0cb2 0x17da027c6350052)) (q (w 0x294400810f018e 0x1964313863505f6 0x1a8c27c80df1242 0xa400b8085009e) (w 0x6ec01e404f8bc2 0x1f8201ec4d708a2 0x293c0f9864105a2 0x173427a862709ae))) (q (q (w 0xf448740df8052 0x214027839901be 0x290a01ec0170026 0x4c01e85e1068a) (w 0x13e0798612807b 0x912042c65b0cc9 0x1e1a06fc0d104ca 0x3ce014837f082e)) (q (w 0x43e31d87a70c6d 0xd1a01ec0430079 0xa41a481d30316 0x57636b86548087) (w 0x19520b1c46d0ca9 0x11bc32a418f88d6 0x6761db86548323 0xef20e8c6ab0ca9))))) (q (q (q (q (w 0xa414a41e988b6 0x836014828e83eb 0x128a0f5c45b03d5 0xa424e42458052) (w 0x9d6014849e84a3 0x110a146c029088d 0xa4222428f8052 0xa6601484bc852b)) (q (w 0x19520f0c1e10ca9 0x79432a42b18912 0xa46014829083cb 0xeea163c0290891) (w 0xa435242c988b6 0xb563a2865485a3 0x195216fc0290aa5 0x207c32a415982b2))) (q (q (w 0xb96340865485c3 0x1a1a176c02909f9 0xa42e643018052 0xc7e01485ca863b) (w 0x15521a2c0290d45 0x1d6432a43478052 0xcee19d86548693 0x19521a5c0290ef5)) (q (w 0x116c40b434f8ab6 0xd96014888e86c3 0x2082057c0af0ca9 0x225432a436988b6) (w 0xdd6014868a86e3 0x211a1bbc89f0ca9 0x237c32a437d8052 0xe064a1865486ff)))) (q (q (q (w 0x195200ec01d0ca9 0x101c32a40198032 0xe464a28654870f 0x23321c9c8eb0ca9) (w 0x116c430439588b6 0xe6e01487348733 0x9a21d6c0290afd 0xa42e342698052)) (q (w 0xece4ce86548763 0x19520bec02902f9 0xa445a43b790fe 0xef601485128777) (w 0x26c21e4c02913f5 0x116c11543cb8052 0xf4622d89b68457 0x84a1e9c0290f09))) (q (q (w 0xa451742138052 0xf9622d873087b7 0x2a2a1f3c45b11cd 0x1d3432a43f38052) (w 0xffe01487e087f7 0xb4a200c8bf0ca9 0xa40d542d38052 0x50601481408357)) (q (w 0xb202bc0570ca9 0x116c030402d8052 0x81e22d820680c3 0xa0203bc02900ed) (w 0x37432a42818052 0x101601486ba81bb 0xaca203c0291031 0xa418842b38052)))))))) (q (q (q (q (q (q (q (w 0xf1601483c48623 0xfe2012c0290049 0xa40db43f98052 0xa6e14d8654836f) (w 0x20216dc02905b5 0x1ee432a40818052 0x8460148210883b 0x1952043c029010d)) (q (w 0x116c076407d80fa 0x526014814881db 0x1952014c029024d 0x17ac2ef402f805e) (w 0x107e353863a824f 0xdde1bb8a6b04ad 0x9d2210c2ed0b7d 0x86c202442388ee))) (q (q (w 0xd1c1d7898e884b 0x10a63278651084f 0x20c2216c2ed0a95 0xdc14a443787ae) (w 0xd9c4b84037851a 0xd142ba8862851b 0xa361468353052b 0x83221dc9710529)) (q (w 0x71c0c8420d885a 0x64618d8190885b 0x1342220c1151331 0x5c13e838505fe) (w 0x110e13c874085ff 0x16bc2c8826d065d 0x9b610b851509e6 0x10b2197c19f0761)))) (q (q (q (w 0x5c40f4442d88ea 0xa420b8c0090ce6 0x9c41a24445843a 0x111e090864a84e3) (w 0x11261b985b90c99 0x109a210c4210e45 0x144185444d881a 0x113e182828e8617)) (q (w 0x942016c2150059 0x9e4150445186a6 0x18ec02c86328543 0x11241b9863288a7) (w 0x112635f82a286e7 0xbd211bc2370d6d 0x26417842f5885e 0xec419a848085e3))) (q (q (w 0xcd60ca8421080a 0x28aa22ac6a10701 0x1bcc0fa445784c6 0x18c18c445b8aa2) (w 0x1d3c0fb82ff074e 0xb9217fc38b002e 0xe8a054c0a90296 0xb820a5c0170986)) (q (w 0x1c193814b0f5e 0xabc16582e3069e 0xbe41b883b702ba 0x52e054819d086a) (w 0x10d417c8917076d 0x6740a582ab0152 0xb84252801c8297 0x2a40ce8915031e))))) (q (q (q (q (w 0x10d43d7415d8172 0xb820aec15d033a 0xaa40aec15d122a 0x2a40ce84350f7e) (w 0xab43df418f8172 0x63e0ce8435031e 0x2bc15583e30039 0x63c1fe80b9055a)) (q (w 0x574054401d8296 0x23820aec01d0172 0x20a416780af028a 0x2a40ce84350552) (w 0x52c0c783fd0172 0x12200ec15d003a 0x3a422a814d02a6 0x38c07385370032))) (q (q (w 0x17da00cc3870536 0x4241ff4049811a 0xc4189408d835e 0x14ec3d0820512ee) (w 0x20b413b40a98d32 0x2be1f484d7007a 0x12bc1d583ed1115 0x2e611e802f06ce)) (q (w 0xa8c0df8a4d118d 0x17d2071c0fd0472 0xe2070c0e10ee2 0xf405c40e381c6) (w 0xd9c07180fd0dc6 0x9dc00940b981c6 0x5c498801281c7 0xec432040e789ae)))) (q (q (q (w 0x10ac017807304ba 0xe3c1ae80131492 0x5340a884af072e 0x2e426b80e7033e) (w 0x17601e801700ba 0x17602e80af0025 0x1ce0bf81a71029 0xa1c32981f300b1)) (q (w 0x1540c480a8815f 0x2a605280eb07fe 0x94205cc9cb01f5 0x39e1ec83c10586) (w 0x1012074c3d70489 0x61c1de402d805a 0x51620f863b02aa 0xbc20a5c9bd0775))) (q (q (w 0x23c1a5414d8252 0x2d20aac20f02a7 0x2d608385fd021a 0xb4200cc01907f5) (w 0xe720aec301085a 0x5c1c2418f802e 0x83e00b833c833b 0x1b7211cc0170f51)) (q (w 0x2ec080423d802e 0x91606183bc8177 0x19aa0dcc1b9032d 0x117409b427785a6) (w 0x26415982d1068a 0x9cc2764137843e 0xbb42a588850762 0x51646281448537)))))) (q (q (q (q (q (w 0x2d632380b505ed 0x17da154c03305b1 0x109a155c657043e 0xd428141498292) (w 0xace0688632855b 0x74c1e582bb05a1 0x13e02786188577 0x1792021c0430c69)) (q (w 0x64c30e42cb8212 0x3be077864a8327 0x4020dec1bd0c39 0x146415b42cf83ee) (w 0x441ba42b78a7a 0xd6432b400f801e 0x135c07142d98bee 0x38e16c8353007a))) (q (q (w 0x1872098c2610261 0x99c0ae427f84fe 0xa520aec21f068a 0x4a04bc09701c6) (w 0xf426b82ed0526 0x195c313801b0c82 0x25c0ae8656843f 0x87e071821f0132)) (q (w 0x38c077801b0875 0xa4e083864c84cf 0xa4c14a80b30ec1 0x99c00b80e30036) (w 0xe2059c0e30876 0x189a133c21f0036 0x195c133897102ba 0x17dc071821f0166)))) (q (q (q (w 0x80a04bc09700ba 0x17da059c45b024a 0x28dc4564097812e 0x22b4053817081c7) (w 0x116c10a86e70286 0x29e09f809709ae 0x218a071c13f01c5 0x8c41e8415d8ae6)) (q (w 0x71c0404171812e 0x135c055408188ea 0x29c07640ab812e 0x77c46380eb0306) (w 0x1c4c0b840a7812e 0x9e0e1802681db 0x1d7c02881110bc2 0x25c26b80ed0c3a))) (q (q (w 0x4c1a2857b002e 0x11d41f883e681db 0x194419183af08be 0xc7c2d38017012e) (w 0x4c07680a70c9e 0xb0c2758560814f 0x32c14a82710022 0x2943d08323019e)) (q (w 0xd1427c83bf0c4e 0xf9c01240ed814e 0x222c1e2804504ba 0xad41d584e706f6) (w 0xa541ed827106a6 0x44419180cf0196 0x1d7c32c80a50f42 0x25c320864f0c4e))))) (q (q (q (q (w 0x16fc2a58017007a 0xd142bd84f905da 0x9600980ed014e 0x135c52780270ebd) (w 0x941a2857b01fa 0x31c0098097002e 0x25a012c013012e 0x116009803d818e)) (q (w 0x29e26b853b0165 0x9aa059c2650669 0x6bc09340c7832a 0x4a065c2490522) (w 0xf4c19240ed8b7a 0x3ac1a582b3014e 0x29e0768627014a 0x29c30e8017060d))) (q (q (w 0x29e012805d0c82 0x18d413280d10059 0x49e27783b481db 0x189c0b8c0a507b5) (w 0x77e336861c8387 0x29c0e1c01b0385 0x22e0458012814f 0x25c02e82310721)) (q (w 0x87e012801d002e 0x4c10a807b03e5 0x87c31386410152 0x8fc04b808b0c3a) (w 0x1f3203dc025014e 0x641dc81730462 0x9404b807d03c2 0x71c0f982d08117)))) (q (q (q (w 0x29438983b90106 0x29c017808b0c4e 0x5e012801700f6 0x25c00b83670155) (w 0x19040f980a8802f 0x1ec0458627047e 0x18740538025005e 0x114012805d002e)) (q (w 0x25c26b8026802f 0x4c527801701fa 0xf4012802f002e 0x23c07140138026) (w 0x9600987d4802f 0x249a00bc0170695 0x4c49a40278026 0xf60478212805f))) (q (q (w 0x11618b811505ad 0xb12017c02f0c39 0x150c09e80df042a 0x99401e867d0a16) (w 0x4c3cf403d81a2 0x1ee00987ac80bb 0x1962045c1f70bb9 0x18d432b8627067e)) (q (w 0x9841b6408f8c82 0x25e273844b0356 0xf64ec803d0c39 0x4c01c80630041) (w 0x5e21c8016814f 0x2ae08a87ad054d 0x187420481f70091 0x3441a284f9002e))))))) (q (q (q (q (q (q (w 0x37e31a803d0cb2 0x7dc2f980a5129d 0x7cc0e985c881c7 0x37c31a80d10c4e) (w 0x2ae00980aa81bf 0x4c19b810d01dd 0x441aa82b681df 0xba413882950586)) (q (w 0xc8c1a2857b06f2 0x3bc07b801187e6 0x37c31a80d1149e 0x194a06fc641077e) (w 0x4c49140ef804a 0x18740558408827b 0x5c12e80650cb2 0x18d417d820b007a))) (q (q (w 0x9407780eb0aa2 0xf60fb85e0802f 0x7cc188808f011a 0x3bc00b80eb0aa2) (w 0x4342f940178c82 0x41c08480210bba 0x2d2047c013002e 0x10e438c40ab8026)) (q (w 0x2d600b8a4f027e 0x293c13281f70cb1 0x187432882db0072 0x23c068807b016a) (w 0x37c00e40b5802e 0xb2c08685fa81df 0x4fe00981070042 0x5641c581b5074d)))) (q (q (q (w 0x1e641de41738026 0x10e432c82650a92 0x6ae06880eb0aa2 0x18740d380870cb1) (w 0x8744bb81250356 0x4fc52781730cae 0x8407e808f0156 0x3ac29d862701be)) (q (w 0x9400b80b501de 0x269c31840178c82 0x112c29240879016 0x187205ac169011f) (w 0x4c26c40df804e 0x4f609e861c81df 0x4fe49680d70c39 0x5a632989b50cb1))) (q (q (w 0x1dcc0f7806705a5 0x10144e080c308ae 0x13ec1a284f906e6 0x10bc19c417381d6) (w 0x74e13182448357 0x4c164892702e9 0x268430e4175802e 0x734095814a8417)) (q (w 0xb6c13480cd0192 0x326334861d0c42 0x3360b0817f07e9 0x4c30780630bf1) (w 0x244026844a8257 0x13b40d882850126 0xd4c220414b8246 0x1142f641618bda))))) (q (q (q (q (w 0xffc0cf814b00a2 0x9840318603044a 0x18fc21e837304be 0x116009834509f2) (w 0x74c0c38033079d 0x89430180630c32 0x11420283b10446 0x25920d8c0130c7e)) (q (w 0x5d40d841cd814a 0x5d632b83ef085e 0x4c2fb80630c19 0x84e0fb85d68363) (w 0x6c613182250361 0x13d40e689370c4d 0x10cc1ff819f063a 0xebc0b2859c843f))) (q (q (w 0x916308860f0463 0x178a133c01307b9 0xe2c13385e50462 0x87c30e81a5048a) (w 0x97c13081b107fe 0x5d421e865704c6 0x18d400b83090b26 0x87e0eb82d28363)) (q (w 0x10cc306888103a5 0x61c0e94231833e 0x8c430e81a1048a 0x101411183b1087a) (w 0x189c0cf80d68463 0x18740d280be81af 0x8c41c5826701ae 0x10141d88445044a)))) (q (q (q (w 0x152c2c986350362 0x195c00b82ed0612 0x167205fc01302ea 0x114219861d140e) (w 0x18fc21e825f04c2 0x11618485930cd6 0x30c22b81d704ed 0x89430180630c32)) (q (w 0x13ec02284050446 0x198c33583af01d6 0x5c0ba80bf0c7e 0xb9a022c0130cae) (w 0xa2447e82c70302 0x8ba05fc3d70446 0x17cc0498091055a 0x7dc0c7896f06f6))) (q (q (w 0x11d41a985dd099e 0x114c1e4826f011a 0x16d42d0825d017e 0x18ec1a284f905da) (w 0x5c31b8657008a 0x6bc045409187de 0x22e20283b101b2 0x1774208805112ad)) (q (w 0x88c14481f711fa 0xbb42d080d9043a 0x38c09740938116 0x11ec2ee84f10a42) (w 0xffc1e4808d035a 0x43c00a809308a6 0x24431c8089086e 0x195c31b863b0116)))))) (q (q (q (q (q (w 0x15d417685b5008a 0x5c18e8589068a 0x17f405f85f88123 0x4441904093844a) (w 0x4c30780d7840e 0x35c05f841e81c7 0x4c1f7809301c6 0x17e41c583508127)) (q (w 0x153c18640e38c1e 0x52a087c013083e 0x63c2fe81758c3e 0x2f423a83531366) (w 0x38c087838b099e 0x13e417685b50a96 0x97c131825d068a 0x84a071c3ff04c2))) (q (q (w 0x2f2087c41f011a 0x43c1c5811111ee 0x1684131809301c6 0x74a049c01305da) (w 0x102c22740e38552 0x4541b083a70303 0x38c015838b031e 0x6bc0d381ad0baa)) (q (w 0x16842fe85f907ae 0x4c112822305da 0x184c0d7821281c7 0x340eb80b4831f) (w 0x115c0c381790066 0xd1427c81d30ee6 0x63a05ac0eb09f6 0xec407180b501ae)))) (q (q (q (w 0x195c1f78093080a 0x4c0488017008a 0x134c2ac83828127 0x48c1c5840b081e) (w 0x17f42fc802b11fa 0x144097402b8bf6 0x1e9c00a85d70a42 0xebc21b81f709e2)) (q (w 0x162420f867b0c22 0xa24015821d063a 0xbb42d0825d044a 0x194c1eb82c681af) (w 0x35c0ce83050c9e 0x168411282890056 0x97c131825d05da 0x54201402b84c2))) (q (q (w 0xebc27883c101af 0x18441eb854f086e 0xa9a071c41f0cf6 0x17f40ba81a5822a) (w 0x6960d285e282eb 0x11d41d1818109a5 0xf5c13789b306a6 0xe2c0ba808d034a)) (q (w 0x16842a581cd01c6 0xd1427c82ed0b6a 0x97418e858909ea 0xffc130825f04c6) (w 0x194a071c0130056 0xe94327835304de 0x38c087838b0222 0xae00982630056))))) (q (q (q (q (w 0x69c27880d70f4d 0x17e41d78437019a 0x2d206bc5fb0bfa 0x63c0618457043e) (w 0x101411180eb09f6 0x17c1b040e38762 0x83c0ce83a506be 0x35c071838b0222)) (q (w 0xec42228223044a 0x244049802b080a 0xbb42a580450cae 0xc242c9831d0b12) (w 0x582015c013002e 0xdcc05f822b011a 0x19c433182ed0b42 0x13a02fc01307de))) (q (q (w 0x2d430185ed021a 0x10141d88225035e 0x5c32b83ef00be 0x11401586710c7e) (w 0xc2c097405f8026 0x15b4290840f0582 0x13cc27888fd058e 0xbb42d0821d0512)) (q (w 0x97c00a866b0ce2 0xa3a046c63f04c2 0x157203cc079081e 0x26cc2b283330586) (w 0x97c04683ff0456 0x10dc31f82ed0b6a 0x198c33583af0f4e 0x236338831d0b12)))) (q (q (q (w 0x26e411181ad12ad 0x23420283b1088a 0x10dc3d3801500f2 0x24fc02f866b075e) (w 0x164c01586630ce2 0xc242a585a10b12 0x195c00b82ed063a 0x5e40a54015808a)) (q (w 0x13e406889d9048e 0x99407584fb068a 0xbb42a583651016 0x2d430b80630c02) (w 0x4c21e863d1016 0x5fc179841a8057 0x99440585450532 0xac23b88850c6a))) (q (q (w 0x54176854b0b7e 0x52a015c3ef087a 0x79c11340458442 0x5cc30b81f90186) (w 0x60c022860100c6 0x13ec2c980cd0192 0x3ac184840509f2 0x9944058345075e)) (q (w 0x5c330863d0cd2 0xac21e80150966 0x105428a40458026 0x7641b9852f0532) (w 0x12cc06c821d00c6 0x208c15e405f8026 0x9cc19585b30826 0x17c202876104ea))))))))) (q (q (q (q (q (q (q (q (w 0x164c442846100de 0x152c2da85bf0b52 0xbb418e830906fa 0x11dc31b86390112) (w 0xe8c1ea845080bf 0x189a037c01308b2 0xa64205806f027e 0x16fc0cf821d06f6)) (q (w 0x202c20285450b6a 0x17c132847705da 0x5400b802b008a 0x10642ac81228057) (w 0x16044428045882e 0x1a4c17683d70a96 0x17e23b86370c76 0x10fc091855904a1))) (q (q (w 0x53a037c17f0cba 0x1bc20d86830662 0xbcc20282230b6a 0x16fc14c817f0a8a) (w 0x195c23b826505da 0xcb4344406f9016 0x19741d7837d01ce 0xbcc0bf806f081a)) (q (w 0x16fc2c482230532 0x202c20285450b6a 0x99423b82ed063a 0x5c015865700be) (w 0x2f200ac641002a 0x18f403180d91236 0x133a015c0130716 0x22c12e84d10476)))) (q (q (q (w 0x16d41c5802b0686 0x18f431b82ed0b42 0x34450288c3002e 0xf402680968057) (w 0x13e4051809d0092 0xbb41a2834b0a96 0xae01586350cae 0x196201ec1f70be1)) (q (w 0x136076802b8056 0x1e44067812d03b9 0x188c19287a112ee 0x5e00a80170c6e) (w 0xeb41de809d03b5 0x21c19f89e50696 0x2214026801704ca 0xc742a584f909ea))) (q (q (w 0x5432b82ed068a 0xa6a00ac02b0966 0x14c38d84e71122 0x5e176854b110a) (w 0x8b200ac0150c81 0x1a4c4d9835706aa 0x13607a80148057 0x84527810d0091)) (q (w 0x54026834509f2 0xf4200ac6410026 0xac43de40498466 0x17e08b8196809b) (w 0x29407e80f50575 0x1be00d81c30c4e 0x189c05280f50085 0x17ca021c1c30036))))) (q (q (q (q (w 0x1e607e81050cda 0x11041bd88c307e5 0x177414a8353074a 0x10c30e806f00f2) (w 0x6c31380a501fa 0x1962021c0130386 0xa92014c6530052 0xa4328406f842a)) (q (w 0x21e0fb88c68053 0xa4043823901fd 0x6c0e186270c3a 0x70c07e866c810f) (w 0x10e40d9805e8113 0x17c0dc877480bf 0x3f404384390112 0x1f54021801d0386))) (q (q (w 0x8a200ec6350026 0x49c29f83c307ae 0x80c03881c90e36 0x194c327896b040a) (w 0x162427a801b050e 0x2940298055063a 0xef4037820280bf 0x6640cd815b024a)) (q (w 0x1bfa037c31d09ea 0x81402a81d50396 0x80a038c31d09ea 0x4a402a82050626) (w 0x13d422440318062 0xc407d4087863a 0x3a2018c6990a76 0x193c32b82ab05b2)))) (q (q (q (w 0x4c14b40898ca6 0x1e603c85dc8117 0x23617685b50111 0xbb42da810d0111) (w 0x17c31a40918026 0x189c1f780ff0162 0x7400d81c30086 0x4c18a80908087)) (q (w 0x189c07e80430812 0x37c00e801b0386 0x22c01388c68087 0x70c07e8043085e) (w 0x43418a8088804f 0x7417685b5022e 0x10e009801b0c4e 0x231c3368a4d0119))) (q (q (w 0x6c31381170086 0x230c05b401d803a 0x10e00d8627003a 0x18d202fc283130d) (w 0x3f402f861d0052 0xa6013801b0c4e 0x7401481f701fd 0x19b446340298086)) (q (w 0x10c07e80290eea 0xe2c0f6401d803a 0xc5c0e282670546 0x1bc03c4029822e) (w 0x102430e84330376 0xa418880f50087 0x189c08b8063014a 0x4c00e801b004e)))))) (q (q (q (q (q (w 0xc5c0e282ee804f 0x70c31380a50086 0x9c461801d0036 0x7407e8280803b) (w 0x7600d80271186 0xe8a013c0130751 0x4c1d240298026 0x17e00987468087)) (q (w 0x2232037c0130fbd 0x4c47940798026 0x22e00989ac8113 0x432046c01307bd) (w 0x4c1b540918026 0x18e00980628127 0x268a02bc01300ad 0x4c18a40978026))) (q (q (w 0x2c600982d68147 0xc8205ac0130175 0xd6409b40138026 0x2f60b7861c8177) (w 0x187205fc18302ed 0x1bec30e40c382da 0x3361b4861c8193 0x1872067c8dd0c39)) (q (w 0x226430e40d1826a 0x3661bf861c81af 0x1872071c1830b75 0x37430e403b8076) (w 0x39e535861c81bb 0x1872074c3770c39 0x293430e40498092 0x3fe0fb840881db)))) (q (q (q (w 0x71c23a81910699 0x288416f839b0132 0xd142ba82ed0b6a 0x4c01040998bf6) (w 0x7400a401381fa 0x41600e8640802b 0x5ec0b58067011d 0x7fc1018033001a)) (q (w 0x16c094869d116e 0x1bc522400d834e 0x4c1b3872f01c2 0x16e05282048067) (w 0x293a037c1150145 0x74010808f8146 0x43600a817101fa 0xc3c08480a30bc9))) (q (q (w 0x28c2f6410f81fa 0x45607e8a470212 0x85c13985a1006d 0x69c02c89b905da) (w 0x13404b4127930a 0x68434e404d86ce 0x51c023412d82be 0xf8421883cd0272)) (q (w 0xc5c0de80b0808f 0x9ac40540b183f6 0xb741fb412f8cd6 0x14a412f8130826b) (w 0x4c60d380eb1372 0xf9c32c89ef0b01 0xb64431413787ae 0x4fe08686268273))))) (q (q (q (q (w 0xb2024c0150092 0x7417d806f00ca 0x52e0ac8400805b 0x4fc082802d0c69) (w 0x2cc32c402d802a 0x52c0168635025e 0xee424a801d020a 0x194c024801501be)) (q (w 0x1260378408805b 0x26e2059c4090059 0x2cc037814500ca 0x540828635003a) (w 0x19609e802d805a 0x102c28b839302d1 0x9840b28241006e 0x202c098825d04be))) (q (q (w 0x4140d386351372 0x125401683bf021a 0xc742d483470dde 0xb63298065002a) (w 0xfc40458341012d 0xde0518a4506ce 0x24844a8805f055d 0x3840468367046a)) (q (w 0x5407e801d0202 0xdc086802d0c4e 0x189c00a80fd003a 0xbc016c10d005a) (w 0x8d411e8306806f 0xdc1b38105027e 0x27f202fc02d002a 0x7408584f90092)))) (q (q (q (w 0x29c02f8037002a 0x1ca00ac02d003a 0x8fc00a401d8446 0x2143818422805b) (w 0x16d431586690cd6 0x1114318403785da 0x52024c1cf0242 0x2f400a405f80fe)) (q (w 0x1ce0e8801480cb 0x5203fc24d0029 0x9e400a408581aa 0x25e06980148117) (w 0x52051c2530029 0x96400a40b384ae 0x34e12a8014817b 0x5206ac27d0029))) (q (q (w 0xb40b5410184b6 0x42e0f08014820b 0x52061c0c30029 0x79400a410d84f6) (w 0x4be12580148243 0x52098c24f0029 0xb5400a413f8dd6 0x3360668014828b)) (q (w 0x520a7c82b0029 0xb40ee40d781ae 0x57e1c0801482b3 0x520b0c5370029) (w 0x38c00a416587f6 0x15e02b801481c7 0x52001c0030029 0x1b2400a416987d6))))))) (q (q (q (q (q (q (w 0x5b613f801482d7 0x5203ec07d0029 0x39c00a40dd81ba 0x5be221801481cf) (w 0x52074c0e90029 0xa8400a41718fce 0x5d617f801482e7 0x2a200cc0190029)) (q (w 0x1ad400a40a9805a 0xb60168030802b 0x19c034809f08c9 0x82c10240318136) (w 0xa04fc53b014a 0x1bd20bbc2330266 0x2a4c3304179859a 0x60612e80a282ff))) (q (q (w 0x18b20c1c12f0731 0x18c2024c049088a 0x2f20c8c629089a 0x2ca05ec1c704ba) (w 0x124c06c419784ba 0xfc06b40d9825e 0x33406b403f8712 0x2804214403f807e)) (q (w 0xfe164803e819b 0x35e0fd82bf02f1 0x24c20bcc1fb02f1 0x111a0ccc1fb057e) (w 0xf414840498092 0x974320803d8196 0xbb42a580d302d6 0x37c01786530306)))) (q (q (q (w 0x66e0ad80cc8197 0x7d20cec0df0196 0x19040bc819f13e2 0x152c065819d01ae) (w 0x66a065c0df05da 0x16c31340d781be 0x64c0928101038e 0x289402dc0eb0a76)) (q (w 0xf20c9c0cb02f3 0x190401ec2ed0a96 0x32c059865304ba 0x65c024419b8326) (w 0x152c0c9819b006e 0x32c32b80df05da 0x2941684037805e 0x4bc14e82150c4e))) (q (q (w 0x289402f8083038e 0x12603283b9006e 0xf431287d10c15 0x3a406e825d0ca6) (w 0x1e4201ec34509f2 0x3ac29d862703e6 0x14041c3b3038e 0x1941dc8049007a)) (q (w 0x7cc4bb403d806e 0xcec06c40cb8a76 0x189c2a080ca81b3 0x30c074807301b2) (w 0x1941dc808280e7 0xee401b8073000a 0x19401e80eb0092 0x190c50c864c800b))))) (q (q (q (q (w 0x97432983b10c96 0x1ce17685a101d2 0x9241ff82171039 0x1e8432086590fae) (w 0xfe431380730016 0x152c27c8005033e 0x12401e82ed068a 0x160178065006e)) (q (w 0xbb42a584450c81 0x189c04f80ea8017 0x16c512800a806f 0x195c059825d0c4e) (w 0x6443164005800a 0x304140400b8c56 0xfca002c005007b 0xd4c021837b01ea))) (q (q (w 0x189c07e80a5052a 0x2c405a4049800a 0xb3c0b4405b81fa 0x36441a406581aa) (w 0x51c16881c70202 0x289405282a3042a 0xee407e874100be 0x293c048803880e7)) (q (w 0x189c03980838042 0x12602480df000a 0x1ce07e81310e81 0x5ca01dc0cf0075) (w 0x77c3ba4091944a 0x3f4039803b0122 0x140418049000a 0x183c2268610800b)))) (q (q (q (w 0xd2c4e880c50c32 0x45c0cc800b014a 0x140ad80ed00be 0xa62005c16d02f2) (w 0xbb42df86591402 0x974097816308ea 0x32406f802f023a 0x2c02f817901de)) (q (w 0xe840cc400b800a 0x2e01e800a8077 0x23ba024c3530719 0x63a039c0d30102) (w 0x10941d885f70fa2 0x1904039825d01aa 0xfc1a284f90c4e 0xcbc04f40738016))) (q (q (w 0x40405981c704ba 0x189c066815b01d6 0x2c01f80730c82 0x1ce2039c02f007a) (w 0xec2040c1b50562 0x194c3208659018e 0x39a048c0d304ba 0x5440568037003e)) (q (w 0x25440ab81110572 0x49410a84af0c1a 0x71c09082050402 0x24841a784750122) (w 0x14ec02180290102 0xd1427c87d101d6 0x107414080f90c4e 0xbc07780c90712)))))) (q (q (q (q (q (w 0x7e002800b00e6 0xc640e3877d12a1 0x14ec04082fd0122 0xd241a7847501d6) (w 0x186420386108053 0x274c100403793a2 0x1e404881c707da 0x11d4014803700de)) (q (w 0x7c1bd8349069e 0x13e429d86270fa2 0xd1407580f90d8a 0xbc00582810612) (w 0x107407783890192 0x2ca00fc00500e6 0x86c2fd402982b6 0x71c1b782010412))) (q (q (w 0x196406d82810c4e 0x14ec024831b0ca6 0x3ac23a86410aea 0x52c1a78971068a) (w 0x7a01bc35d06ce 0xe240648037007a 0x2c039802f01de 0x17c1f2400b800a)) (q (w 0x1ccc1458420803f 0x2ac320810f022a 0x9c182801f0066 0x7e07e804306f6) (w 0xfc00f803b00b5 0x1414680050016 0x2040768a4e803f 0xa8a013c0fd004e)))) (q (q (q (w 0x1bc0704037944a 0xd3c2538037148a 0x324013835d06ce 0x2c07e801f01de) (w 0xc8c1be4005800a 0x2e3278651075e 0x101200fc1830215 0x7dc51f40278e96)) (q (w 0x4cc320802702d2 0x7c069801504ba 0x5606f80050036 0x56c00a80cd00f9) (w 0x5600280df0772 0x40400fc1c7073d 0x540b2831d0b52 0x140bb800501be))) (q (q (w 0x37c1cc4015805e 0x1403e80150262 0x35c01bc0df0772 0xee4002803702be) (w 0xe6201bc02f01be 0x9c320403b80fe 0x97409980650036 0x5400d803b0146)) (q (w 0x9e00280df006e 0x8409981530289 0x30400d80270032 0x660028037002a) (w 0x1544148821502a9 0x54060818101d6 0x1400d8641006e 0x34401180e0804f))))) (q (q (q (q (w 0x1400d80e50012 0x54042809701fa 0x9c081804f0146 0x6401b801b0c82) (w 0xc742d4801f000a 0x1400c815f01be 0x5dc01780df0772 0x297a002c13d000a)) (q (w 0x662048015823e 0x25c41a285750271 0x640028409113a 0x2bc320401f800a) (w 0xca44bb4023800a 0x1024002402794e2 0xde4b5818c805f 0x19041a385270ca6))) (q (q (w 0xee0ad801f000a 0x4a011c01f0045 0xc74052815d06a6 0x8e00f80230c4e) (w 0xb42006c1f30019 0x198410e820d017a 0xbb42a580a5001a 0xc7427a83470a4e)) (q (w 0x361f781a70c4e 0x3432781370cad 0x13d431380270c82 0x1401d8023063a) (w 0x149c01b400d803e 0x26e412e8029068e 0x85c0ff40238c82 0x8c32940278396)))) (q (q (q (w 0xeea011c01f000a 0x402014c1290432 0x72c014803782b6 0x4a410281c703aa) (w 0x29418e84f50c86 0x29a4037860e8053 0xda01dc0050252 0xec102818d038e)) (q (w 0x29401481030212 0x13d41a385270c4e 0x8c0558005063a 0x2fa006c00d003e) (w 0x7040f58303000e 0x1e0a7816b021a 0x182011c05d0019 0x28437f81cb08f6))) (q (q (w 0xdd40a480710062 0x192c31286450252 0xa618e85a90c86 0x25cc018c189134d) (w 0x75438d4037800a 0xee33488910a5a 0xec01ec14906e9 0x9c1a385270d3a)) (q (w 0x9b201dc31d09ea 0xec44d3817b02fe 0x10f401d818707fe 0xc742d483470b16) (w 0x269c0ea89bc8077 0x9c01d86610a5a 0xc7427a84b3006e 0x741484037800a)))))))) (q (q (q (q (q (q (w 0xbac1ca825d0762 0x12cc21381410816 0x189a00ec2ed0a96 0x12cc0118029006e) (w 0xa6002800d000e 0x163201bc2f50081 0x1c40b383c70486 0x1cdc09487070292)) (q (w 0x10f432186250c8a 0xee1a3858b0966 0xfe094803d0ca1 0xffc1d7812d04d9) (w 0x10f401f81870ca2 0xd1c2c58527092a 0x12cc327831d0b52 0x125401b803b0c4e))) (q (q (w 0xb2400280070052 0x90c1014007801a 0x7cc01389a71112 0x14c18e84f50c82) (w 0x105401a86fc804f 0x1bfc2138141001e 0x80c102806b03de 0x19641d780a50696)) (q (w 0x13d409480550ca2 0x8c3278005063a 0x4aa003c627000e 0x3e3218103020e) (w 0x80c10a86b7014d 0x189c05280fd0252 0x8e002831d09ea 0x17e4330821503c5)))) (q (q (q (w 0x70411b8a490546 0x8c007805f0cc6 0x3f400682ed0b6a 0x30405b4007800e) (w 0x22aa003c627000e 0x5c2006c21703fa 0x344dc400f8232 0x190432980750a9e)) (q (w 0x152c02a834b0136 0x36075852905da 0x2e42c7817d0245 0x153c4c289b9042e) (w 0x16842a586410ca6 0x3e4075869905da 0x1400383bf001a 0x195c0188026801b))) (q (q (w 0x3402380238c82 0x360f48007000a 0x3ec0e380c102d5 0x17dc10a80950402) (w 0x14ec4fb800f053a 0x43407584090d32 0x1ec3138005001a 0x1ec003400d800e)) (q (w 0x49c00a8640801f 0x102432986591402 0x140068007077e 0x3c42fb4015801e) (w 0x195c14c825d0176 0x8c32c8a0107ce 0x16fc00680150812 0x94007800505da))))) (q (q (q (q (w 0xa003c627000e 0x1a006c2330276 0x2741a5400f86b6 0x2cc29180c10002) (w 0xeec0ad817b020a 0xc092805300aa 0x26e40d3821504ba 0x190432983ef00b2)) (q (w 0x600380050036 0xf5c0db80ff0bed 0x14007864f0cae 0xe329800100f6) (w 0x23fc44280450d05 0x1964329865707ce 0x16842da86410c9e 0xc07582ed0aa2))) (q (q (w 0x14003801b0002 0x34003400180f6 0xc51180ee8007 0x262a001c001000a) (w 0x271c004820902c2 0x46c0a1871d0cb2 0x9742fb81f7027e 0x26e42f08215044a)) (q (w 0x195c328805100b2 0x40028007001e 0x7dc2fb40098006 0x23fc11285e11402) (w 0x164327865700a2 0x2417685a106b6 0x400280070006 0xe01280018ca6)))) (q (q (q (w 0x1af438684750015 0x1743ce83630e5e 0x1e0018001000e 0x15ec2f0806f0ebd) (w 0x14003834500a2 0x1b403584e8800f 0x16a41a58055002e 0x1a403b4009863a)) (q (w 0x15400b400b80ce 0x1962004c0090016 0xc16480010356 0x61c0c4803c8003) (w 0x12640c588308017 0x38c0e38461003a 0x2c1d883ff04ba 0x195c32c8651075e))) (q (q (w 0xc742c485a90c9e 0x1c00180050002 0xf9c0044001801e 0x3c00084b30cae) (w 0x195a000c005000e 0x15ec3af40038022 0x71c0714007868a 0x22c14f821505a2)) (q (w 0x3f4320805f000e 0x140008627014a 0xc14046400980f6 0xcc00381150096) (w 0x168407e80ab021e 0x4143800505da 0x28040798210800f 0x87423b80750ca6)))))) (q (q (q (q (q (w 0xd4c00986570cb2 0x24143800702ba 0x294002807b063a 0x29a003c0010c4e) (w 0x40038009050e 0x25dc03789f0800f 0x14ec204896b0042 0x4313864101d6)) (q (w 0x1e00f8007000a 0x234010400986b6 0x454087804b060a 0x3f4055803300f6) (w 0x2417685a10036 0x260028001000e 0x2407b80f50005 0x405383bf0002))) (q (q (w 0x1962001c0070036 0x5d41f386570056 0x194c01c864f00de 0x16fc52786410042) (w 0x3f417685a10b6a 0xc003801b0002 0x4003801b014e 0x189a001c0570003)) (q (w 0x3aa003c5f70436 0x189c3278095005a 0x2600280010bee 0x1c054400b80f6) (w 0x190400280010c4e 0x612003c0030072 0x44c0a6400d91c6 0x4602f8006801f)))) (q (q (q (w 0x4075802d0c9d 0x640024013800a 0x6c0054015800e 0x7c40ca400b800e) (w 0x154029815908fe 0x196432982d10696 0x25c432b82ab0ca2 0x1400580110036)) (q (w 0x40038025002a 0x24003801b0c4e 0x17e2004c0070036 0x6fc043400b944e) (w 0x143ba800b0252 0x244b8862701fa 0x5bc003807b0036 0x46003800901fa))) (q (q (w 0x1c9c0ca81a30019 0x85404c8203081a 0x1d0412e81bf0546 0x16841df865912e2) (w 0x164c18e84f505da 0x13e44288a1d063e 0x140008025068a 0x1dd400d86270022)) (q (w 0x17c0448093060a 0x5400480fd000e 0x1c00480fd02de 0x2c00785f6801b) (w 0x189c1a284f910a2 0x54006816f0036 0x1c00480fd000a 0x1ec0528012800f))))) (q (q (q (w 0x23a004c0030c4e 0x22005c02101fa 0x6a44d340098106 0xc7427a865703e6) (w 0x2a4313400d8c82 0x1408d804d042a 0x190401780070002 0x14052800c8003)) (q (w 0x2c000c6270002 0x8440c581348017 0x1964500865112ee 0x194c32b81f300ea) (w 0xc7427a83090b26 0x3f40ba800b0c82 0x401080630c4e 0xc0028009000e))) (w 0x178007113a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h39 h55 h59 h61 h79 h84 h95 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u43 := (R (R (R Z4103 u39 39) u103 103) u107 107)
  have u45 := (R (R (R Z4104 u39 39) u103 103) u109 109)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2573735 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1364 u31 31) u59 59),(R Z2747 u125 125),Z3938⟩,⟨(R u65 Z450 65),(R (R Z1547 u86 86) u90 90),(R Z2989 u50 50),(R u65 Z450 65)⟩,⟨(R u15 Z779 15),(R u98 Z1948 98),Z3382,(R u15 Z779 15)⟩,⟨(R u18 Z1094 18),(R u45 Z2339 45),Z3765,(R u18 Z1094 18)⟩⟩,⟨⟨(R u84 Z173 84),Z1406,Z2781,Z4032⟩,⟨(R u15 Z529 15),(R (R Z1656 u95 95) u128 128),(R Z3094 u59 59),(R u15 Z529 15)⟩,⟨(R Z824 u79 79),Z2074,Z3500,(R Z824 u79 79)⟩,⟨Z1184,(R u112 Z2479 112),Z3826,Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1452,Z2875,(R (R Z4067 u39 39) u103 103)⟩,⟨Z618,(R u34 Z1800 34),(R Z3201 u61 61),Z618⟩,⟨Z962,(R u98 Z2160 98),Z3589,Z962⟩,⟨(R u84 Z1226 84),(R (R Z2615 u55 55) u59 59),Z3874,(R u84 Z1226 84)⟩⟩,⟨⟨(R Z402 u71 71),Z1502,(R (R Z2934 u59 59) u61 61),Z4156⟩,⟨Z695,Z1888,(R u63 Z3269 63),Z695⟩,⟨Z1032,Z2265,Z3644,Z1032⟩,⟨Z1274,Z2678,(R (R Z3906 u39 39) u103 103),Z1274⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1370,(R Z2752 u125 125),Z3945⟩,⟨Z498,Z1617,Z2994,Z498⟩,⟨(R u15 Z785 15),Z2030,Z3460,(R u15 Z785 15)⟩,⟨(R u7 Z1135 7),(R u112 Z2370 112),Z3787,(R u7 Z1135 7)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1420 u20 20),(R (R Z2802 u86 86) u114 114),Z4044⟩,⟨Z546,(R u98 Z1735 98),(R (R Z3118 u123 123) u128 128),Z546⟩,⟨Z935,Z2117,Z3543,Z935⟩,⟨Z1192,(R (R u112 Z2486 112) u128 128),Z3837,Z1192⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1473 u31 31) u61 61),(R Z2884 u55 55),Z4076⟩,⟨(R u15 Z630 15),(R u34 Z1811 34),Z3223,(R u15 Z630 15)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3613,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1236,Z2630,Z3881,Z1236⟩⟩,⟨⟨(R u1 Z421 1),Z1507,Z2958,Z4160⟩,⟨Z706,(R u34 Z1910 34),Z3318,Z706⟩,⟨(R Z1046 u17 17),Z2269,Z3689,(R Z1046 u17 17)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u84 Z2691 84),Z3915,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1392 u95 95) u123 123),Z2757,Z3956⟩,⟨(R u15 Z513 15),(R Z1629 u31 31),(R (R Z3016 u90 90) u114 114),(R u15 Z513 15)⟩,⟨(R u112 Z816 112),Z2053,Z3467,(R u112 Z816 112)⟩,⟨Z1168,(R u112 Z2463 112),Z3800,Z1168⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u84 Z1428 84),(R u127 Z2837 127),Z4049⟩,⟨Z565,Z1746,(R Z3123 u128 128),Z565⟩,⟨(R (R Z941 u17 17) u20 20),(R u34 Z2128 34),Z3560,(R (R Z941 u17 17) u20 20)⟩,⟨(R Z1205 u20 20),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3849,(R Z1205 u20 20)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1490,(R Z2906 u128 128),(R (R Z4109 u39 39) u103 103)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3619,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1247,(R Z2645 u123 123),Z3885,Z1247⟩⟩,⟨⟨(R u65 Z434 65),Z1514,(R Z2962 u123 123),Z4164⟩,⟨Z722,(R u34 Z1917 34),Z3327,Z722⟩,⟨Z1065,(R u45 Z2285 45),Z3718,Z1065⟩,⟨(R u18 Z1293 18),Z2710,Z3923,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1398,Z2768,Z3960⟩,⟨(R u43 Z522 43),Z1644,Z3086,(R u43 Z522 43)⟩,⟨Z820,(R Z2060 u103 103),Z3493,Z820⟩,⟨(R (R Z1179 u71 71) u95 95),(R u112 Z2470 112),Z3810,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1438 84),(R u127 Z2850 127),Z4060⟩,⟨Z612,(R (R (R Z1793 u97 97) u103 103) u107 107),Z3197,Z612⟩,⟨(R u84 Z951 84),(R u98 Z2148 98),Z3578,(R u84 Z951 84)⟩,⟨Z1216,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3861,Z1216⟩⟩,⟨⟨Z353,(R Z1498 u125 125),(R Z2911 u128 128),(R (R Z4113 u39 39) u103 103)⟩,⟨(R (R Z667 u79 79) u109 109),Z1850,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z667 u79 79) u109 109)⟩,⟨(R u84 Z1021 84),(R u43 Z2233 43),Z3637,(R u84 Z1021 84)⟩,⟨(R Z1256 u17 17),Z2655,Z3900,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z443 65),Z1529,Z2968,(R u65 Z443 65)⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1937 98),Z3337,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u18 Z1077 18),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3735,(R u18 Z1077 18)⟩,⟨Z1341,(R (R Z2726 u55 55) u61 61),Z3934,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u59 59),(R Z2748 u125 125),Z3939⟩,⟨(R u65 Z452 65),(R (R Z1551 u86 86) u90 90),(R Z2990 u50 50),(R u65 Z452 65)⟩,⟨(R u15 Z780 15),(R u98 Z1950 98),Z3385,(R u15 Z780 15)⟩,⟨Z1129,(R u112 Z2367 112),Z3773,Z1129⟩⟩,⟨⟨(R u84 Z175 84),Z1407,Z2782,Z4034⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1657 u95 95) u128 128),(R Z3096 u59 59),(R u43 (R u15 Z530 15) 43)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R u45 (R u43 Z2076 43) 45),Z3521,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1186,(R (R u112 Z2482 112) u128 128),Z3829,Z1186⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1469 u31 31) u61 61),(R Z2880 u55 55),Z4073⟩,⟨(R u15 Z621 15),(R u34 Z1801 34),Z3220,(R u15 Z621 15)⟩,⟨Z963,(R u98 Z2161 98),Z3591,Z963⟩,⟨(R u84 Z1227 84),(R (R Z2616 u55 55) u59 59),Z3875,(R u84 Z1227 84)⟩⟩,⟨⟨(R Z403 u71 71),Z1503,(R (R Z2935 u59 59) u61 61),Z4157⟩,⟨Z700,(R (R (R Z1900 u97 97) u103 103) u109 109),(R u63 Z3271 63),Z700⟩,⟨Z1037,(R u112 Z2266 112),Z3651,Z1037⟩,⟨Z1277,(R u84 Z2680 84),Z3912,Z1277⟩⟩⟩,⟨⟨⟨Z88,Z1381,Z2753,Z3946⟩,⟨(R (R Z509 u66 66) u90 90),Z1620,Z2997,(R (R Z509 u66 66) u90 90)⟩,⟨Z789,(R (R Z2033 u39 39) u48 48),Z3462,Z789⟩,⟨(R u7 Z1141 7),(R u112 Z2371 112),Z3789,(R u7 Z1141 7)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1425 84),(R (R Z2804 u86 86) u114 114),Z4045⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨Z936,(R u34 Z2119 34),Z3546,Z936⟩,⟨Z1196,(R (R u112 Z2487 112) u128 128),Z3840,Z1196⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1478,Z2888,Z4077⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R u43 Z2192 43) u47 47),Z3614,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1239,(R Z2641 u123 123),Z3882,Z1239⟩⟩,⟨⟨(R u1 Z423 1),Z1509,(R (R Z2959 u123 123) u125 125),Z4161⟩,⟨Z716,(R u34 Z1911 34),Z3319,Z716⟩,⟨(R Z1048 u17 17),(R Z2273 u107 107),Z3691,(R Z1048 u17 17)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u84 Z2692 84),Z3916,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),Z2761,Z3957⟩,⟨(R u15 Z517 15),(R Z1630 u31 31),(R (R Z3017 u90 90) u114 114),(R u15 Z517 15)⟩,⟨Z817,(R u112 Z2054 112),Z3488,Z817⟩,⟨(R (R Z1176 u71 71) u95 95),(R u112 Z2465 112),Z3803,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u84 Z1429 84),(R u127 Z2841 127),Z4050⟩,⟨Z571,(R u43 Z1754 43),Z3177,Z571⟩,⟨(R u84 Z948 84),(R u34 Z2131 34),Z3572,(R u84 Z948 84)⟩,⟨(R u84 Z1213 84),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3854,(R u84 Z1213 84)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R (R Z1495 u95 95) u125 125),(R Z2907 u128 128),(R (R Z4110 u39 39) u103 103)⟩,⟨Z650,(R u98 Z1837 98),(R Z3229 u128 128),Z650⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2223,Z3620,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1248,(R Z2646 u123 123),Z3886,Z1248⟩⟩,⟨⟨(R u65 Z437 65),Z1515,(R (R Z2964 u123 123) u125 125),Z4165⟩,⟨Z723,(R u34 Z1922 34),Z3328,Z723⟩,⟨Z1069,(R u45 Z2294 45),Z3719,Z1069⟩,⟨(R u18 Z1297 18),(R (R Z2721 u55 55) u61 61),Z3924,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1400,(R Z2776 u50 50),Z4019⟩,⟨(R u15 Z524 15),(R Z1653 u95 95),Z3091,(R u15 Z524 15)⟩,⟨(R u112 Z821 112),Z2064,Z3495,(R u112 Z821 112)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u112 Z2472 112),Z3813,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z226 65),Z1439,(R Z2855 u103 103),Z4061⟩,⟨Z613,(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z3198 u61 61),Z613⟩,⟨(R u84 Z952 84),(R u98 Z2151 98),Z3579,(R u84 Z952 84)⟩,⟨Z1217,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3866,Z1217⟩⟩,⟨⟨(R u7 Z356 7),(R (R Z1499 u95 95) u125 125),Z2912,Z4153⟩,⟨(R (R Z668 u79 79) u109 109),Z1852,(R u63 Z3265 63),(R (R Z668 u79 79) u109 109)⟩,⟨Z1023,Z2243,Z3639,Z1023⟩,⟨(R Z1259 u17 17),Z2664,Z3901,(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z446 65),Z1530,Z2969,(R u65 Z446 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1938 98),Z3339,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2329,Z3739,(R u18 Z1081 18)⟩,⟨Z1343,Z2733,Z3935,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u31 31) u59 59),(R Z2750 u125 125),Z3943⟩,⟨(R Z483 u2 2),(R (R Z1552 u86 86) u90 90),(R Z2991 u50 50),(R Z483 u2 2)⟩,⟨(R u15 Z782 15),Z2011,Z3415,(R u15 Z782 15)⟩,⟨Z1130,(R u112 Z2368 112),Z3774,Z1130⟩⟩,⟨⟨(R u84 Z184 84),Z1413,Z2787,Z4035⟩,⟨(R u43 (R u15 Z531 15) 43),(R Z1658 u128 128),Z3111,(R u43 (R u15 Z531 15) 43)⟩,⟨Z917,(R u45 (R u43 Z2077 43) 45),Z3524,Z917⟩,⟨Z1190,(R (R u112 Z2484 112) u128 128),Z3830,Z1190⟩⟩,⟨⟨Z275,(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),Z4074⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1802 34),Z3221,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2163 98),Z3596,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1228,(R (R Z2619 u55 55) u59 59),Z3879,Z1228⟩⟩,⟨⟨(R Z404 u71 71),Z1504,(R (R Z2938 u59 59) u61 61),Z4158⟩,⟨Z703,Z1905,(R u63 Z3273 63),Z703⟩,⟨Z1038,(R u112 Z2267 112),Z3661,Z1038⟩,⟨Z1280,(R u84 Z2682 84),Z3913,Z1280⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1389 u95 95) u123 123),Z2755,(R (R Z3949 u39 39) u103 103)⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1627 u31 31),Z3003,(R (R Z510 u66 66) u90 90)⟩,⟨Z814,(R u112 Z2051 112),Z3463,Z814⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2380 u109 109),Z3793,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z189 u66 66),Z1426,(R (R Z2805 u86 86) u114 114),Z4046⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1739 98),(R (R Z3120 u123 123) u128 128),(R (R Z561 u79 79) u107 107)⟩,⟨Z937,(R u34 Z2122 34),Z3553,Z937⟩,⟨Z1197,Z2488,Z3841,Z1197⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1479,Z2897,Z4078⟩,⟨(R u15 Z632 15),(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),(R u15 Z632 15)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3616,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1242,(R Z2642 u123 123),Z3883,Z1242⟩⟩,⟨⟨(R u1 Z424 1),Z1510,(R (R Z2960 u123 123) u125 125),Z4162⟩,⟨Z720,(R u34 Z1912 34),Z3321,Z720⟩,⟨Z1063,(R u45 Z2281 45),Z3696,Z1063⟩,⟨(R (R Z1286 u81 81) u90 90),(R u84 Z2693 84),Z3917,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1394,Z2762,Z3958⟩,⟨(R u15 Z518 15),(R Z1631 u31 31),Z3071,(R u15 Z518 15)⟩,⟨(R u112 Z818 112),(R u112 Z2055 112),Z3489,(R u112 Z818 112)⟩,⟨(R Z1177 u95 95),(R u112 Z2466 112),Z3806,(R Z1177 u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1430,(R u127 Z2843 127),(R (R Z4053 u39 39) u103 103)⟩,⟨Z595,(R u43 Z1766 43),Z3195,Z595⟩,⟨(R u84 Z949 84),(R u34 Z2134 34),Z3574,(R u84 Z949 84)⟩,⟨(R u84 Z1214 84),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3858,(R u84 Z1214 84)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R (R Z1496 u95 95) u125 125),(R Z2909 u128 128),(R (R Z4111 u39 39) u103 103)⟩,⟨Z652,(R u98 Z1839 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z652⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u43 Z2226 43),Z3632,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1251,Z2647,Z3895,Z1251⟩⟩,⟨⟨(R u65 Z440 65),Z1516,Z2965,Z4167⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1932 98),Z3333,(R u15 (R u7 Z726 7) 15)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3722,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u18 Z1299 18),(R (R Z2722 u55 55) u61 61),Z3925,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1401,(R Z2778 u50 50),(R (R Z4022 u39 39) u103 103)⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1654 u95 95) u128 128),(R Z3092 u59 59),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u112 Z822 112),(R u45 (R u43 Z2065 43) 45),Z3496,(R u112 Z822 112)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u112 Z2474 112),Z3817,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1440 84),Z2859,Z4063⟩,⟨Z616,(R (R (R Z1798 u97 97) u103 103) u107 107),(R Z3199 u61 61),Z616⟩,⟨Z960,(R u98 Z2154 98),Z3582,Z960⟩,⟨Z1218,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3868,Z1218⟩⟩,⟨⟨(R Z400 u71 71),Z1500,Z2922,Z4154⟩,⟨(R (R Z670 u79 79) u109 109),(R u45 Z1860 45),(R u63 Z3266 63),(R (R Z670 u79 79) u109 109)⟩,⟨Z1025,(R u112 Z2261 112),Z3641,Z1025⟩,⟨(R Z1260 u17 17),(R (R Z2671 u20 20) u50 50),Z3902,(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z447 65),Z1536,Z2977,(R u65 Z447 65)⟩,⟨Z777,(R u98 Z1942 98),Z3341,Z777⟩,⟨(R u18 Z1087 18),(R u45 Z2335 45),Z3756,(R u18 Z1087 18)⟩,⟨Z1349,Z2736,Z3936,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1369,(R Z2751 u125 125),Z3944⟩,⟨Z486,Z1606,Z2992,Z486⟩,⟨(R u15 Z783 15),Z2027,Z3451,(R u15 Z783 15)⟩,⟨(R u7 Z1132 7),(R u112 Z2369 112),Z3784,(R u7 Z1132 7)⟩⟩,⟨⟨Z185,(R Z1418 u20 20),Z2793,(R (R Z4038 u39 39) u103 103)⟩,⟨Z541,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3113,Z541⟩,⟨Z934,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3540,Z934⟩,⟨Z1191,(R (R u112 Z2485 112) u128 128),Z3835,Z1191⟩⟩,⟨⟨Z282,(R (R Z1471 u31 31) u61 61),(R Z2883 u55 55),Z4075⟩,⟨(R u45 Z628 45),(R u34 Z1810 34),Z3222,(R u45 Z628 45)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u43 Z2185 43),Z3604,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1235,(R (R Z2620 u55 55) u59 59),Z3880,Z1235⟩⟩,⟨⟨(R u1 Z420 1),Z1506,Z2947,Z4159⟩,⟨Z705,(R u34 Z1906 34),Z3317,Z705⟩,⟨Z1039,(R u112 Z2268 112),Z3670,Z1039⟩,⟨(R (R Z1282 u81 81) u90 90),Z2690,Z3914,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1390 u95 95) u123 123),Z2756,Z3955⟩,⟨Z512,(R Z1628 u31 31),(R (R Z3015 u90 90) u114 114),Z512⟩,⟨Z815,(R u112 Z2052 112),Z3465,Z815⟩,⟨Z1159,(R u112 Z2462 112),Z3799,Z1159⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1427,(R u127 Z2834 127),Z4048⟩,⟨(R (R Z563 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3122 u123 123) u128 128),(R (R Z563 u79 79) u107 107)⟩,⟨(R (R Z938 u17 17) u20 20),(R u34 Z2125 34),Z3559,(R (R Z938 u17 17) u20 20)⟩,⟨Z1202,Z2499,Z3847,Z1202⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1481,Z2901,(R (R Z4108 u39 39) u103 103)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3617,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1245,(R Z2644 u123 123),Z3884,Z1245⟩⟩,⟨⟨(R u1 Z426 1),Z1513,(R (R Z2961 u123 123) u125 125),Z4163⟩,⟨Z721,(R u34 Z1916 34),Z3325,Z721⟩,⟨Z1064,(R u45 Z2283 45),Z3716,Z1064⟩,⟨(R u18 Z1290 18),Z2700,Z3918,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1395,Z2767,Z3959⟩,⟨(R u43 (R u15 Z519 15) 43),Z1643,Z3085,(R u43 (R u15 Z519 15) 43)⟩,⟨(R u112 Z819 112),(R u112 Z2057 112),Z3491,(R u112 Z819 112)⟩,⟨(R Z1178 u71 71),(R u112 Z2468 112),Z3809,(R Z1178 u71 71)⟩⟩,⟨⟨(R u1 Z213 1),(R u84 Z1437 84),(R u127 Z2847 127),Z4059⟩,⟨Z600,(R (R Z1769 u33 33) u39 39),Z3196,Z600⟩,⟨(R u84 Z950 84),(R u98 Z2145 98),Z3575,(R u84 Z950 84)⟩,⟨(R u84 Z1215 84),Z2525,Z3860,(R u84 Z1215 84)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R (R Z1497 u95 95) u125 125),(R Z2910 u128 128),(R (R Z4112 u39 39) u103 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1840 98),(R u127 Z3260 127),(R (R Z666 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u43 Z2231 43),Z3635,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1254,Z2652,Z3896,Z1254⟩⟩,⟨⟨(R u65 Z441 65),Z1521,Z2966,(R u65 Z441 65)⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1936 98),Z3335,(R u15 (R u7 Z729 7) 15)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3724,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u18 Z1303 18),(R (R Z2724 u55 55) u61 61),(R (R Z3928 u39 39) u103 103),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1404,(R Z2779 u50 50),Z4030⟩,⟨(R u43 Z528 43),(R (R Z1655 u95 95) u128 128),(R Z3093 u59 59),(R u43 Z528 43)⟩,⟨(R u112 Z823 112),(R u43 Z2067 43),Z3498,(R u112 Z823 112)⟩,⟨Z1182,(R u112 Z2476 112),Z3823,Z1182⟩⟩,⟨⟨(R u65 Z238 65),Z1447,Z2872,Z4064⟩,⟨Z617,Z1799,(R Z3200 u61 61),Z617⟩,⟨Z961,(R u98 Z2157 98),Z3586,Z961⟩,⟨(R u84 Z1225 84),Z2594,Z3873,(R u84 Z1225 84)⟩⟩,⟨⟨(R Z401 u71 71),Z1501,(R (R Z2933 u59 59) u61 61),Z4155⟩,⟨Z694,(R (R Z1875 u33 33) u39 39),(R u63 Z3268 63),Z694⟩,⟨Z1027,(R u112 Z2262 112),Z3642,Z1027⟩,⟨Z1273,(R (R Z2673 u20 20) u50 50),Z3903,Z1273⟩⟩,⟨⟨(R u65 Z449 65),Z1542,Z2978,(R u65 Z449 65)⟩,⟨(R u15 Z778 15),(R u98 Z1943 98),Z3375,(R u15 Z778 15)⟩,⟨(R u18 Z1089 18),(R u45 Z2337 45),Z3763,(R u18 Z1089 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2739,Z3937,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
