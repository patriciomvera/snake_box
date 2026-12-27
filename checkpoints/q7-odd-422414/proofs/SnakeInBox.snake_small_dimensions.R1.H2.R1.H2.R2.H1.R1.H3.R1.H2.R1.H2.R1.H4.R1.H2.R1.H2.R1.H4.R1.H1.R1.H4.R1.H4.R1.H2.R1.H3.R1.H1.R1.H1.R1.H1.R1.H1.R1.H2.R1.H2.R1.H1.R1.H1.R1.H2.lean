import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2563692 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664503824) (lf 90119) (lf 90119)) (lf 56628540137479) (lf 7047159881) (lf 13429720636300764741676)) (node (node (lf 17043571204103) (lf 15033720928) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 936862535504150670) (lf 16443482301)) (node (node (lf 10256632912558071889926) (lf 136354072559706) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3825639445) (lf 51133398278171) (lf 3424567)) (node (lf 8117414157133615890572) (lf 103916399583387) (lf 63229100089443) (lf 3162467))) (node (node (node (lf 4765048839) (lf 10201374744) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 99739700883462732043010058) (lf 202317388120144)) (node (node (lf 113811198697611) (lf 11677769774) (lf 113811198697611) (lf 113811198697611)) (lf 1450033) (lf 114912858284177) (lf 3326211)) (node (node (lf 101715094462601) (lf 133056342933606) (lf 101715094462601) (lf 101715094462601)) (lf 31339772698647) (lf 1810525) (lf 3408193)) (node (lf 53328528793625) (lf 103916399665309) (lf 1892455) (lf 3506539))) (node (node (node (lf 92919001391241) (lf 15369207836) (lf 92919001391241) (lf 92919001391241)) (lf 58827026571307) (lf 5436448843) (lf 133605831098546)) (node (node (lf 5570224147) (lf 136351656640566) (lf 5570224147) (lf 5570224147)) (lf 97318457409680) (lf 133605361344659) (lf 3490077)) (node (lf 32437673615379) (lf 3825655849) (lf 15101305045) (lf 3162443)) (node (lf 123705863905425) (lf 581699) (lf 15503777959) (lf 3506547))) (node (node (node (lf 11476787339) (lf 15435874334) (lf 11476787339) (lf 11476787339)) (lf 8633859947400709554314) (lf 15906480269) (lf 2039929)) (node (node (lf 1220629) (lf 16241279043) (lf 1220629) (lf 1220629)) (lf 100617462112403) (lf 14161600663) (lf 3162411)) (node (lf 981886983818403986) (lf 136901614182553) (lf 53332555800657) (lf 3211609)) (node (lf 1417379) (lf 12027628456416746422278) (lf 59930565173291) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 15638077641) (lf 1067481769849749676)) (node (node (lf 43433863553039) (lf 15704342563) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 53331750412361) (lf 15839494332)) (node (node (lf 10268893319) (lf 128657893703776) (lf 10268893319) (lf 10268893319)) (lf 12416622771) (lf 104575551798932480008470554) (lf 3211577)) (node (lf 10551681742394114621454) (lf 103366643826842) (lf 133606435250403) (lf 3408231))) (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 7046766601) (lf 113813212455051) (lf 1990771)) (node (node (lf 927837190414786694) (lf 133052584837166) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719401) (lf 941365585509941392) (lf 3514795)) (node (node (lf 828746454143238280) (lf 136355683172466) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396146674501730326) (lf 53332555767837) (lf 3522881)) (node (lf 18143888220177) (lf 12685107357) (lf 56631493189671) (lf 3342701))) (node (node (node (lf 1138699) (lf 136349911810076) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 7315529805) (lf 66528305913909)) (node (node (lf 82814444134824463330082835) (lf 123157785346106) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225610018867) (lf 6241820755) (lf 3473695)) (node (lf 50031738740763) (lf 3825639449) (lf 15101304989) (lf 3342667)) (node (lf 319523) (lf 696393) (lf 7047274569) (lf 3309941))) (node (node (node (lf 13624500363) (lf 11677319203) (lf 13624500363) (lf 13624500363)) (lf 4094009387) (lf 44535523139599) (lf 1693419988130267192)) (node (node (lf 86321931657363) (lf 13825253454) (lf 86321931657363) (lf 86321931657363)) (lf 102816619585683) (lf 1622166) (lf 3359023)) (node (lf 33537319477275) (lf 1531963) (lf 12986944728738600517712) (lf 3473755)) (node (lf 1876137) (lf 15503794375) (lf 1630362445917470762) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 1663051) (lf 1892559)) (node (node (lf 43432789794823) (lf 16643981347) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 5436465169) (lf 3162371)) (node (node (lf 819738705199775878) (lf 15436914790) (lf 819738705199775878) (lf 819738705199775878)) (lf 12685090997) (lf 121510733439179) (lf 3473723)) (node (lf 10551960965571011592206) (lf 1548349) (lf 827491) (lf 3539303))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 120410416439435) (lf 1666395641519685682)) (node (node (lf 7674566190327676371080) (lf 113261912113206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 401453) (lf 12470404363979179180050) (lf 3244303)) (node (lf 17044376608787) (lf 100617327796375) (lf 123709890977997) (lf 3227973)) (node (lf 6509830173) (lf 4094107697) (lf 1612345298024710182) (lf 3441009))) (node (node (node (lf 5033287691) (lf 12214255646) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 14832738507) (lf 136905641320661)) (node (node (lf 14161191059) (lf 128655343566906) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 5973385237) (lf 3195173)) (node (lf 120407060603027) (lf 8120639513) (lf 53332690034767) (lf 3457359)) (node (lf 1368227) (lf 1876169) (lf 8121032745) (lf 3424633))) (node (node (node (lf 112709673787531) (lf 12482723875) (lf 112709673787531) (lf 112709673787531)) (lf 7315267629) (lf 12322848423588720623630) (lf 16712106216)) (node (node (lf 954862087250813074) (lf 133054732320846) (lf 954862087250813074) (lf 954862087250813074)) (lf 6863008549520194945170) (lf 66526426865689) (lf 3506479)) (node (lf 121506840682651) (lf 32439015923739) (lf 12986944727638820388896) (lf 3342685)) (node (lf 1026919682631073954) (lf 15503777927) (lf 130307900334251) (lf 10939924496)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 58829979639883) (lf 7315726417)) (node (node (lf 113809185431691) (lf 11677491246) (lf 113809185431691) (lf 113809185431691)) (lf 11879702699) (lf 101553310987325458780586000) (lf 3227907)) (node (node (lf 88520954929301) (lf 16242221170) (lf 88520954929301) (lf 88520954929301)) (lf 16443154581) (lf 120960977617098) (lf 3309885)) (node (lf 2214846493) (lf 33539064504349) (lf 1876195) (lf 3359083))) (node (node (node (lf 92918464454791) (lf 113260167282716) (lf 92918464454791) (lf 92918464454791)) (lf 12416524425) (lf 981897982156300426) (lf 133605898215603)) (node (node (lf 7674638256168252833928) (lf 15369420854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401425) (lf 14295916691) (lf 3211543)) (node (lf 32437539397651) (lf 100617260679318) (lf 121510733455517) (lf 3162439)) (node (lf 6509830161) (lf 175925887434800) (lf 15638257831) (lf 3539313))) (node (node (node (lf 10403029131) (lf 14630469662) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 15906513101) (lf 16712114389)) (node (node (lf 12013756563) (lf 14630469699) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 14295916693) (lf 3326245)) (node (lf 120409073868947) (lf 101717107875993) (lf 6376087631) (lf 3162451)) (node (lf 434211) (lf 125358554317000) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 13825761358) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 14027448523) (lf 16712007864)) (node (node (lf 17044108140551) (lf 15369715802) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 12691792317210304249880) (lf 3309875)) (node (lf 8117288054694580748428) (lf 1414163272302936090) (lf 123709823778976) (lf 3473761)) (node (lf 56628540153895) (lf 5973286983) (lf 1062978719843958954) (lf 9664225296))))) (node (node (node (node (node (lf 286727) (lf 126453501706256) (lf 286727) (lf 286727)) (lf 88858040197222780681601030) (lf 14027399367) (lf 15906726093)) (node (node (lf 25839664226311) (lf 1876131) (lf 25839664226311) (lf 25839664226311)) (lf 15906349229) (lf 1712209) (lf 16376496348)) (node (node (lf 100615582834835) (lf 15033213024) (lf 100615582834835) (lf 100615582834835)) (lf 7852204085) (lf 51133398212635) (lf 3473719)) (node (lf 18144022454287) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3309923))) (node (node (node (lf 9597689991) (lf 15369175064) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 99740291179273090748661770) (lf 202317388120112)) (node (node (lf 113811198697607) (lf 15369355310) (lf 113811198697607) (lf 113811198697607)) (lf 3288719405) (lf 123709085573265) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 136354877866086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 53332555817045) (lf 3440961)) (node (lf 2214846481) (lf 12685107381) (lf 57731273482311) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 6241755211) (lf 2007157)) (node (node (lf 3422773267) (lf 12482797626) (lf 3422773267) (lf 3422773267)) (lf 97318457376912) (lf 1089990970819895442) (lf 3359007)) (node (lf 50029859659795) (lf 3825655833) (lf 123709890928797) (lf 3195211)) (node (lf 88521156264080) (lf 614467) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 13624270987) (lf 15704342558) (lf 13624270987) (lf 13624270987)) (lf 8633913990596238000266) (lf 8707854109071898132620) (lf 66528306077785)) (node (node (lf 46731190509587) (lf 16643981379) (lf 46731190509587) (lf 46731190509587)) (lf 133602945179827) (lf 1720518) (lf 3195179)) (node (lf 981886983818403978) (lf 833265998702641304) (lf 53332555800609) (lf 3342681)) (node (lf 1482915) (lf 12027736542807803314182) (lf 59930564976683) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 14027399305) (lf 1925351)) (node (node (lf 25840603750411) (lf 15704809578) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 5436465225) (lf 134156258083004)) (node (node (lf 12282175639) (lf 133055940280416) (lf 12282175639) (lf 12282175639)) (lf 12685058227) (lf 12765570287955625000986) (lf 3359035)) (node (lf 10551960966121102983190) (lf 103366643761306) (lf 1053968771944571042) (lf 3424615))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 129207314784459) (lf 64329148424243)) (node (node (lf 1187857) (lf 136351119769646) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 1728595) (lf 3547567)) (node (lf 828750302635278472) (lf 1396146124410372118) (lf 53332555702301) (lf 3547567)) (node (lf 2214830105) (lf 12685058205) (lf 1612345848116297798) (lf 3285391))) (node (node (node (lf 5033271307) (lf 286750) (lf 5033271307) (lf 5033271307)) (lf 58827831861259) (lf 5436448781) (lf 13724904574675183108148)) (node (node (lf 10134659219) (lf 12483076154) (lf 10134659219) (lf 10134659219)) (lf 32439150206995) (lf 7852433491) (lf 3490079)) (node (lf 50031738707987) (lf 8120639541) (lf 14832803997) (lf 3359055)) (node (lf 352291) (lf 11953940565911115726914) (lf 7047274537) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 44535523106831) (lf 1693419988130136120)) (node (node (lf 117108257235091) (lf 15369617486) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 14094483606) (lf 3408175)) (node (lf 85837127537679366701088780) (lf 33539064487979) (lf 12986944728738600517664) (lf 3490139)) (node (lf 1482925) (lf 13490512007) (lf 1630362445917274154) (lf 85771570872336)))) (node (node (node (node (lf 89070240874630) (lf 95667712540696) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 50033081294923) (lf 1892527)) (node (node (lf 43433863667727) (lf 16644333688) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417102) (lf 6510223437) (lf 3187075)) (node (node (lf 1253401) (lf 15704342629) (lf 1253401) (lf 1253401)) (lf 12416622741) (lf 121510733439131) (lf 3506491)) (node (lf 1318945) (lf 4094124085) (lf 860261) (lf 3211625))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 129206509461643) (lf 1666395090623021106)) (node (node (lf 7674638247921714299016) (lf 119858981978166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702993) (lf 12470512450370236071954) (lf 3326223)) (node (lf 17044376608779) (lf 101167352135846) (lf 15101305051) (lf 3260741)) (node (lf 2214797329) (lf 4094107681) (lf 15638257891) (lf 3457393))) (node (node (node (lf 2885902347) (lf 12482723870) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 15906480331) (lf 136905641320629)) (node (node (lf 10403111059) (lf 133053390143546) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 7852499029) (lf 3227941)) (node (lf 102814874558603) (lf 94300641405253634983526424) (lf 6510338139) (lf 3490127)) (node (lf 1400995) (lf 1745101) (lf 108807751456828358694338600) (lf 3449251))) (node (node (node (lf 95118293049483) (lf 12483584058) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 12322848423588720590862) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 136353267253326) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3522863)) (node (lf 121506572181645) (lf 11584825526706189451290) (lf 123709890896033) (lf 3318163)) (node (lf 1368103) (lf 1035941177416278150) (lf 130307900137643) (lf 95667175669776)))) (node (node (node (node (lf 4764852231) (lf 113259898847256) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 50033081278475) (lf 7315726385)) (node (node (lf 96216999387271) (lf 113261375242286) (lf 96216999387271) (lf 96216999387271)) (lf 11745452199) (lf 123709085573325) (lf 3260675)) (node (node (lf 84122774184073) (lf 16643981413) (lf 84122774184073) (lf 84122774184073)) (lf 1499191) (lf 120960977617050) (lf 3326269)) (node (lf 53328528793629) (lf 4094074909) (lf 1908965) (lf 3391851))) (node (node (node (lf 110510650499207) (lf 119857237147676) (lf 110510650499207) (lf 110510650499207)) (lf 15637881001) (lf 1053955576194228362) (lf 134156727894226)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 97318524526737) (lf 16309248211) (lf 3277079)) (node (lf 50029725442067) (lf 1515577) (lf 14832853197) (lf 3211591)) (node (lf 88521223381137) (lf 175925887434784) (lf 128108608413863) (lf 3359091))) (node (node (node (lf 11476770955) (lf 15033171998) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 14027432077) (lf 16712114357)) (node (node (lf 14161240211) (lf 15033172035) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3162407)) (node (lf 120409073868939) (lf 136901614297257) (lf 6376087583) (lf 3277139)) (node (lf 368681) (lf 1630279) (lf 1049465172316979368) (lf 3359103))) (node (node (node (lf 918828892453707914) (lf 14630469667) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 14027448519) (lf 136905574121656)) (node (node (lf 30238650343447) (lf 126458467762266) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 12691900403601361141784) (lf 3391797)) (node (lf 8117414157133615939732) (lf 1414162721943142426) (lf 15101198496) (lf 3490145)) (node (lf 30239724199943) (lf 7047028807) (lf 1941613) (lf 113259361976336))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128652524994576) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811084653856798556166) (lf 15638012103) (lf 15906726061)) (node (node (lf 25840603766799) (lf 15435874339) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 53331750412365) (lf 16376496316)) (node (node (lf 10268893331) (lf 15369764960) (lf 10268893331) (lf 10268893331)) (lf 7852236853) (lf 50033349713947) (lf 3506487)) (node (lf 18144022421519) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3342691))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 99740291233316286277107722) (lf 202317387923504)) (node (node (lf 783705509597364358) (lf 126455514972206) (lf 783705509597364358) (lf 783705509597364358)) (lf 3288719405) (lf 123709085556881) (lf 3449251)) (node (node (lf 720660063086346376) (lf 133056611369066) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396146674501828646) (lf 53332555817037) (lf 3473729)) (node (lf 53328528793617) (lf 103916399599773) (lf 57731273482279) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 128653330300956) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 7315497035) (lf 66528306159701)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 1744981) (lf 3408159)) (node (lf 32437673615371) (lf 8120639543) (lf 15101305037) (lf 3244363)) (node (lf 123156108116120) (lf 680003) (lf 1908841) (lf 3178869))) (node (node (node (lf 11476885643) (lf 16241279006) (lf 11476885643) (lf 11476885643)) (lf 1417261) (lf 1695823) (lf 66527500640313)) (node (node (lf 46732801122323) (lf 119860592590926) (lf 46732801122323) (lf 46732801122323)) (lf 102816485367955) (lf 14094483606) (lf 3244331)) (node (lf 981886983751221386) (lf 1116994424628740264) (lf 53332555735073) (lf 3359067)) (node (lf 1417385) (lf 13893181639) (lf 58830516477995) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 10200793112) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 15638012041) (lf 1925327)) (node (node (lf 43432789794827) (lf 16241279011) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349391) (lf 6510223439) (lf 134156258083004)) (node (node (lf 12282159251) (lf 136354475212896) (lf 12282159251) (lf 12282159251)) (lf 12148170901) (lf 12765570287955624935450) (lf 3391803)) (node (lf 10551960966121102983182) (lf 846779546229620890) (lf 1089997568963535010) (lf 3457383))) (node (node (node (lf 13355835527) (lf 10469228572) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 120410282221707) (lf 1666395641519816786)) (node (node (lf 82209907429036952849072136) (lf 102266795671606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 401455) (lf 63228026200147) (lf 3383707)) (node (lf 828750302635262088) (lf 101717107957911) (lf 12839352759550854397980) (lf 3178821)) (node (lf 2214830097) (lf 12684992669) (lf 1612345848116297766) (lf 3375473))) (node (node (node (lf 1812062219) (lf 1335326) (lf 1812062219) (lf 1812062219)) (lf 90067113590792198824411146) (lf 7315628109) (lf 13724918087123332661300)) (node (node (lf 10403094675) (lf 15369453626) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 6241853525) (lf 3522847)) (node (lf 50031738707979) (lf 3825541145) (lf 14832738461) (lf 3408207)) (node (lf 417827) (lf 1679561) (lf 66527500754985) (lf 3252619))) (node (node (node (lf 86321394720907) (lf 12214255651) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 43435743043599) (lf 1693419987324829752)) (node (node (lf 99516339658901) (lf 126457662455886) (lf 99516339658901) (lf 99516339658901)) (lf 133602945163411) (lf 66526963769429) (lf 3440943)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 12986944728738600452128) (lf 3539291)) (node (lf 1876141) (lf 15503843527) (lf 1630361895557480490) (lf 9663922192)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 58829174317131) (lf 1695919)) (node (node (lf 81605370723237347941498886) (lf 100067235512366) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899384334) (lf 6510223433) (lf 3195139)) (node (node (lf 48932092846103) (lf 15705350250) (lf 48932092846103) (lf 48932092846103)) (lf 16443187381) (lf 121510733373595) (lf 3522875)) (node (lf 18144022470681) (lf 4094124077) (lf 893029) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 102265050841116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 129207314768011) (lf 134706483716307)) (node (node (lf 7674638256168252850316) (lf 123157516910646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288670225) (lf 14698586323) (lf 3490065)) (node (lf 32437673631771) (lf 101167352135830) (lf 123709890977949) (lf 3293509)) (node (lf 53328528744465) (lf 4094042145) (lf 128108608643271) (lf 3482023))) (node (node (node (lf 5033385995) (lf 548894) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 13758980237) (lf 16443662549)) (node (node (lf 12013723795) (lf 136351925076026) (lf 12013723795) (lf 12013723795)) (lf 63225610002451) (lf 14832804051) (lf 3260709)) (node (lf 120407060603019) (lf 101717107974297) (lf 6510338127) (lf 3539279)) (node (lf 1466531) (lf 1876173) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 112710479093899) (lf 1335363) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 12322848423038629232654) (lf 16712106168)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3162419)) (node (lf 121508719730829) (lf 1414163272303001642) (lf 15101296848) (lf 3375457)) (node (lf 30239724216359) (lf 1646665) (lf 15772442827) (lf 100065222246416)))) (node (node (node (node (lf 2617434119) (lf 119856968712216) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 58829174300683) (lf 7315529777)) (node (node (lf 113809185431687) (lf 119858445107246) (lf 113809185431687) (lf 113809185431687)) (lf 11745452175) (lf 114912858316945) (lf 3285391)) (node (node (lf 101715094462613) (lf 16644874360) (lf 101715094462613) (lf 101715094462613)) (lf 31339772796967) (lf 120960977551514) (lf 3350935)) (node (lf 18144022437905) (lf 4094009373) (lf 1941733) (lf 3441003))) (node (node (node (lf 92919001325703) (lf 123155772080156) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 1053962173263995018) (lf 134156727894194)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 14698569875) (lf 3424537)) (node (lf 50029725442059) (lf 3825655861) (lf 121510733389981) (lf 3293511)) (node (lf 123705863938201) (lf 175925887369248) (lf 15504007367) (lf 3391859))) (node (node (node (lf 13624254603) (lf 827422) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 15906611405) (lf 16443416757)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 16443416725) (lf 3211559)) (node (lf 837755303000948874) (lf 136901614297241) (lf 6375989279) (lf 3293523)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 1925227) (lf 3383707))) (node (node (node (lf 1171471) (lf 14631067738) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 13893198023) (lf 16443613405)) (node (node (lf 30238650327059) (lf 128657491050586) (lf 30238650327059) (lf 30238650327059)) (lf 7852171315) (lf 1794139) (lf 3359031)) (node (lf 8117414157133615939724) (lf 103916399648939) (lf 123709823778976) (lf 3514795)) (node (lf 56628540203047) (lf 5973352521) (lf 7315742797) (lf 119856431841296))))) (node (node (node (node (node (lf 1138823) (lf 133050571571216) (lf 1138823) (lf 1138823)) (lf 88859811120682653817520134) (lf 13490512009) (lf 15906480301)) (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 5436465229) (lf 16376365244)) (node (node (lf 100615582834823) (lf 126458870415456) (lf 100615582834823) (lf 100615582834823)) (lf 93091568025198314593337364) (lf 12765570287955625001034) (lf 3522871)) (node (lf 17044242358287) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3359079))) (node (node (node (lf 13355786375) (lf 128653061865496) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 120410416455883) (lf 202317119488048)) (node (node (lf 927837190414786698) (lf 128654538260526) (lf 927837190414786698) (lf 927837190414786698)) (lf 3288719401) (lf 123709085524113) (lf 3482023)) (node (node (lf 828750302635278484) (lf 136355146301546) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396146674501828630) (lf 53332555816989) (lf 3506497)) (node (lf 6509830175) (lf 12685107373) (lf 57731273252903) (lf 3309933))) (node (node (node (lf 900812294652502150) (lf 133051376877596) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 6241787981) (lf 66528306159669)) (node (node (lf 5570453523) (lf 119859250413626) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 5973385299) (lf 3440927)) (node (lf 50029859659787) (lf 66524279136281) (lf 123709890863261) (lf 3293515)) (node (lf 123156108116112) (lf 811075) (lf 8121032807) (lf 3277173))) (node (node (node (lf 13624369291) (lf 16643981342) (lf 13624369291) (lf 13624369291)) (lf 3288703019) (lf 44535523139655) (lf 1693419988130267224)) (node (node (lf 46732801187861) (lf 123159127523406) (lf 46732801187861) (lf 46732801187861)) (lf 133603213615283) (lf 1720470) (lf 3309867)) (node (lf 1286173) (lf 1116994424494424216) (lf 53332287299617) (lf 3391835)) (node (lf 1482921) (lf 113812943986823) (lf 1630362445917470794) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 10200834072) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 1044949476249747592) (lf 1925295)) (node (node (lf 25840603750407) (lf 16241680498) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 53331750412305) (lf 3129438)) (node (node (lf 12282159239) (lf 15435874405) (lf 12282159239) (lf 12282159239)) (lf 16443154611) (lf 12765570287405265141786) (lf 3440955)) (node (lf 10551960966121102950414) (lf 102816283967642) (lf 1089999767986790562) (lf 3506535))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 129207314800843) (lf 1666395641519816754)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 63228026183699) (lf 3162383)) (node (lf 1269787) (lf 101717107859607) (lf 123709890978005) (lf 3195205)) (node (lf 53328528777233) (lf 851282596235411612) (lf 1612345848116068390) (lf 3408241))) (node (node (node (lf 2885804043) (lf 11677319198) (lf 2885804043) (lf 2885804043)) (lf 90068884478223274941366282) (lf 14027432139) (lf 16712114419)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (lf 63225475784723) (lf 7852466261) (lf 3178789)) (node (lf 102814874558611) (lf 8120639529) (lf 8265136760400524181660) (lf 3440975)) (node (lf 811043) (lf 1745097) (lf 8121032777) (lf 3375481))) (node (node (node (lf 95117487743115) (lf 12215148598) (lf 95117487743115) (lf 95117487743115)) (lf 3288702989) (lf 12322848423588720623686) (lf 136905641238713)) (node (node (lf 117108525703317) (lf 128656685744206) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 53332287332377) (lf 3457327)) (node (lf 85837127663781805736280076) (lf 33539064422427) (lf 12986944728738332016672) (lf 3244381)) (node (lf 1876149) (lf 13893165191) (lf 15906726059) (lf 9663963152)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 58829979623499) (lf 128658297176238)) (node (node (lf 96216999387275) (lf 102266258800686) (lf 96216999387275) (lf 96216999387275)) (lf 1360112928808026126) (lf 6510223377) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 16241279077) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443220149) (lf 120410684874907) (lf 3277117)) (node (lf 18144022470673) (lf 4094124061) (lf 958565) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 10469531676) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 1053962173398221003) (lf 134706483585203)) (node (node (lf 7674638256168252850312) (lf 12214640694) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 401449) (lf 16309199059) (lf 3490067)) (node (lf 50029859676187) (lf 101167352037526) (lf 14832853205) (lf 3342661)) (node (lf 6509830169) (lf 3825606689) (lf 15638257863) (lf 3506545))) (node (node (node (lf 9597722763) (lf 13825064990) (lf 9597722763) (lf 9597722763)) (lf 129205167038635) (lf 14832771277) (lf 16443662517)) (node (node (lf 14161207443) (lf 13825065027) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 16443416787) (lf 3309861)) (node (lf 120409073885339) (lf 136901614297269) (lf 6510338079) (lf 3244369)) (node (lf 1859747) (lf 1876181) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 13825064995) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 114912858300615) (lf 136905574121656)) (node (node (lf 17044108140563) (lf 14630559834) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 66526963769369) (lf 3277107)) (node (lf 6936696433977169445004) (lf 1414163272303001626) (lf 15101296800) (lf 3440993)) (node (lf 56628003282983) (lf 5436416071) (lf 15772442795) (lf 102264245534736)))) (node (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 58829979607051) (lf 7047094321)) (node (node (lf 113811198713999) (lf 123156980039726) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 123709085573321) (lf 3293443)) (node (node (lf 101715631349911) (lf 128658296356966) (lf 101715631349911) (lf 101715631349911)) (lf 31339772796951) (lf 120410617757850) (lf 3375425)) (node (lf 2214846489) (lf 11658617006051033448476) (lf 2007269) (lf 3457387))) (node (node (node (lf 110511187370119) (lf 10469810204) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 1679437) (lf 134156727763122)) (node (node (lf 3422740499) (lf 133053121708086) (lf 3422740499) (lf 3422740499)) (lf 97318457409704) (lf 16309182611) (lf 3391773)) (node (lf 50031738724379) (lf 31339772813337) (lf 14832853149) (lf 3342663)) (node (lf 123705863938193) (lf 175925618933792) (lf 15504007335) (lf 3424627))) (node (node (node (lf 10403045515) (lf 1875998) (lf 10403045515) (lf 10403045515)) (lf 6862972516324592599178) (lf 14832738445) (lf 9150688575524852891828)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619602099) (lf 1098999269653364884) (lf 3309863)) (node (lf 981870491076804746) (lf 136901614280857) (lf 1843297) (lf 3342675)) (node (lf 1384611) (lf 56630151012359) (lf 59930565173323) (lf 3408255))) (node (node (node (lf 17043571204107) (lf 15033172003) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 13893165199) (lf 16443613373)) (node (node (lf 30238650327047) (lf 133055537627226) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 51133398278219) (lf 3408183)) (node (lf 8117414155484147122316) (lf 103916399648923) (lf 1859683) (lf 3539297)) (node (lf 56628003266567) (lf 7047094345) (lf 7315742765) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x227a495c4bb09c5 0x1802496c7ff055e 0xab43f9492f8b2a 0x123423749318572) (w 0x243448088f30aa2 0x189c13886008aa3 0x155423749338c42 0x16544994935891a)) (q (w 0xf041e385aa9267 0x7240e785ac926f 0x24ee15c88089273 0x1e1a49ec9310c4d) (w 0x1f74361493f8fba 0x62c4a0c71f0d87 0x241c2e3890c9287 0x251e27b8824928b))) (q (q (w 0x1f7438f49498b8e 0x25360a4818a9297 0x219c46a8553034e 0x1aac394494f9202) (w 0x241a4a8c3bf0e53 0x1c9a4a3c923128e 0x254e36583bf0d52 0x1c8c4aac7d30fa1)) (q (w 0x256615c83be92af 0x1ba24adc1491191 0x1f4c3bb495d8fba 0x15ba3e8c56f0fa2) (w 0x199a4afc1a70aae 0x52446749618b8e 0x1b0c3ba496391f6 0x1a3a4b3c18f12cb)))) (q (q (q (w 0x1dd24b4c6ad0fb6 0x1f743ed496b8fba 0x25be347877512db 0x1f7438549718ade) (w 0x25ce24b88028e17 0x1b5a4bac4970fd9 0x25de0ee87350ee6 0x1a9c3c649798796)) (q (w 0xcd24bec5b112f7 0x25b43e7497f845a 0x1ba24c0c68f12db 0x10bc28c46e99296) (w 0x261619d83349307 0x1eb24c3c4bb0a31 0x262e3ed89898fba 0x263624e84a107b1))) (q (q (w 0x1b324c7c0d90c81 0x1f343d246cd8d56 0x264e30086d31323 0xf2c30089910e61) (w 0x1ad63be86b48c03 0x1eb24c8c1fd0521 0xab41df499592ba 0x1f963f2868e932f)) (q (w 0x1b224ccc6cb0d52 0x20ea4cdc6ef0f6a 0x13a24cec3bb072e 0x5240c6499f8212) (w 0xa1a4d1c1a71343 0x28404c80570586 0x269600781f100c2 0x21624d3c5c71279))))) (q (q (q (q (w 0x216a4d4c5530aae 0x26a64d488f50ab6 0x214c4d5c2470525 0x68c3ff49ad909e) (w 0x199431349af834e 0x1eb41df856f0ccb 0x4a4d8c71f0eea 0x1bd24d9c1d505de)) (q (w 0x77416d86cf0faa 0x26d61a283248deb 0x1e1a4dbc40309d1 0x266c0c647879312) (w 0x26e618482f09313 0x26ee13b827b0d09 0xa524dec70b0e3d 0x1f3439849bf8dda))) (q (q (w 0xef44a0818e9383 0x1a5c3b084fa9387 0x27161d483888d2f 0x1c9c4e3c77d0ef5) (w 0x1d424e5c56d1393 0x273e3f189cd8f6a 0x1bc43a9c77d0ea5 0x274e352870093a3)) (q (w 0x1d924eac9650ad9 0x27663ba89d78fba 0x1c324edc6a90e25 0x276c3b549dd8fb2) (w 0x277e1d488c893b7 0xef243ec87d0025 0x220400949cb9396 0x21ce439801293c3)))) (q (q (q (w 0x1b641e586a30e6d 0x150424f83d893c7 0x15dc2bd89e58a8a 0x1f863f0868e93cf) (w 0x15041ec49e98d4a 0x14724f6c54513d7 0x1bba4f7c53b084e 0x1c9414a89f18d4e)) (q (w 0x167c1d7868493e7 0x27d60f681ef0b3a 0x5824fbc33b0651 0xf620b0c163001a) (w 0x220c00941638936 0x1f7437e488387b2 0x27ee194871f13f3 0x1b2c19486a90e09))) (q (q (w 0x16742cf86828e0b 0x27fe4e986c693fb 0x1f8a437c86f0025 0x1a3c3778a018f6a) (w 0x1bca501c2950ddf 0x14ec1ec46f38d56 0x281e35486ca940b 0x282645a83451219)) (q (w 0x77438487d70da1 0xa5435486f08e13 0x1a7437b46a98d96 0xf2a34ec6d505ba) (w 0x167c34246cb8e5a 0x1a8c36c4a0b8b3a 0xc044bb46a383ba 0x193c33a43018796)))))) (q (q (q (q (q (w 0x25de2cf863c8db3 0x283614a895d0ee9 0x139a507c9c90779 0x75419c4a11897a) (w 0x264c0ee4a1383a2 0x2856327863c9327 0x1d2a4f9c9f30779 0x285e3ba874b8fba)) (q (w 0x19c250cc7d90ecd 0x27343644a1b8c9e 0x6263548188943b 0x1a5e1e586970e5d) (w 0x287e44d855d109d 0x1f6a510c4310a31 0x288e34783bd1296 0x289646783971085))) (q (q (w 0x289e423839711a5 0x28a6433855b1201 0x23ca515c5c70b5d 0x63a516c8670aba) (w 0x1e1c3134a2f92a6 0x246c38483529463 0x1c26435801286a7 0x4a509ca130025)) (q (w 0x155c430487990f2 0x16044314a33920e 0x242251bc865146b 0x155c4858a398b02) (w 0xc340794a3b946e 0x217c2ab8904861b 0x22042ab884c947b 0x20f409b88f49103)))) (q (q (q (w 0x16642cf863a947f 0xa544cd818e9483 0x291625c84e69487 0x210a10cc1d10431) (w 0x291e4678861026a 0x19ca524c999031d 0xcd2525c59b0b3e 0x1eca526c10305d2)) (q (w 0x1f743cc4a4f8d4e 0x294615583be8f33 0x1efa4cac9950c45 0x1c3e3878a538fa6) (w 0x295602d8061015d 0xd23ddc7dd0f75 0x7f447d47dd87de 0x1f6437f4a579166))) (q (q (w 0x8ec2074a598f7a 0x29763e7866c94b7 0x297e18483110711 0x1a42530c71f0775) (w 0x143678a638faa 0x9041248a6583ba 0x29a6322866a94cf 0xa5a3dec7d90f79)) (q (w 0x1c7c1de4a6b848e 0x29be1a2892694db 0x29c614986e90779 0x1a4634986910009) (w 0x1baa349c27504c5 0x1c363868a738fb2 0x29d61a183451055 0x22aa53bc9bd06f1))))) (q (q (q (q (w 0x225253cc8d5048e 0xf6c2724a7b868a 0x29fe0fe829694fb 0x1632355c6ab0e29) (w 0x23222c6c1d70b32 0x16941924715871e 0x2a0e52c86309503 0x189a542c345077d)) (q (w 0x1c92543c497055e 0x155c42b4a898d4e 0x157442d4a8b8aaa 0x10bc545ca8b11ce) (w 0x190c341442f9352 0x1ece54487b2951b 0x155c40f4a89877e 0x155c4284a8f901a))) (q (q (w 0x14dc5024a91916a 0xa4a549c519140b 0x265644f892d132a 0x2a560ac84bd0a3d) (w 0x2a32440c8810025 0x213a54bc62d0bf6 0x1ffa54cc89f0aae 0x1a1a54dc85b010a)) (q (w 0x2a7e2908a9d8c86 0x2812550c1590a35 0x155c4314aa387ca 0x1ed43cf4aa59212) (w 0x197a553c7110f3f 0x2aa63448683062e 0x1e6a555c2d306ed 0x2a9c2f44aad8fb2)))) (q (q (q (w 0x17ec3444aa786f2 0x1efc3e9879c955f 0xdd23dfc62d0bda 0x29cc3cd4ab18d56) (w 0x1a223cdc5ed0526 0x1f543ac4a7389b6 0x1d02559c72d0eb3 0xf9427447418faa)) (q (w 0x2ade25d851e956b 0x8623c5c7d30f15 0x14c41ec497f92fe 0x2aee01984e89573) (w 0xa442d685e10c45 0x2afe1f784ea957b 0xd9a560c2c50671 0x13541ec4ac383ca))) (q (q (w 0x2ae62978ab8958b 0xb0616181e50581 0x138a161c2c5071d 0x2a5c2f3447788ee) (w 0x17143218670952f 0x2b262e28678958f 0x1e3455e4acb8676 0x1a9435387ad0dda)) (q (w 0x1bf438087030d5a 0x7f41a385c70652 0x1a9e18483628d4b 0x19c433a823b0bb5) (w 0x1a9615786a48d5b 0x1bf60ab81090385 0x58a55ec79f0bd5 0x25fc19c4163893e))))))) (q (q (q (q (q (q (w 0x20464088012959b 0x1cb2567c7ad0c49 0x1cb61e5800514c6 0x298e309860f0b15) (w 0xb1e16382d114c9 0x171c0fe8a310b59 0x139c26a857685a3 0x77e0ef80129463)) (q (w 0x2b4640d85591039 0xce2569c57f0c79 0x115c2bb4ad585d6 0xcec1994ad78af6) (w 0x2b6e175838e95b3 0x19c256ec3910d11 0x16642c54adf8bb2 0x283e507856a8b17))) (q (q (w 0x1eda570c4970add 0x12ec27347b78efa 0x14ec215851c95c7 0x2b9e26d863a95cb) (w 0x19d2574c5330d0d 0x1fd211dc6710476 0x772575c895010a 0x117c059469d8d3a)) (q (w 0x25942b54aed88ae 0x114428d4aef8316 0xdfc0ae4af18a3e 0xbac3204af381b2) (w 0x2bde3ec86c495eb 0x19ae347896d0cd5 0x1f7a4b6c96f0ad5 0x1a3c2838af99432)))) (q (q (q (w 0x104c20d872c95f7 0x2bfe141868295fb 0x146c28c80670875 0xc3c31b865e9603) (w 0x15dc0df84a89607 0x2c161e983cf0aea 0x2c1e2f683710c65 0x12342388a170ad1)) (q (w 0x9c20380469613 0x1d9a586c2391617 0x27043ab476795ee 0x4dc28647578796) (w 0xc5c1c349c18832 0x25942b74af7861e 0x2c3e09a818a92cb 0x171c27b87d10cd9))) (q (q (w 0x1fa40cb880a8fa3 0x2d401180469623 0xfb427540238172 0x2c5649883be9627) (w 0x108c350871d0e91 0x1edc3bd4b17800a 0x1ede175863c8ef7 0x2c662e484950c41)) (q (w 0x278e0ee84cf13c5 0x1c0619389e90e01 0xe2a4f4c9990315 0x25940c54b1b8722) (w 0x2c76246862092cb 0x15ba58fc25d15b5 0x8ac10c4b218912 0x2c960d088129647))))) (q (q (q (q (w 0x20c23efc7df0d1d 0x2ca62938b278752 0xd6419b4b2b8d0e 0x14845954b2d841a) (w 0x1cde39b83ca9657 0x1e32597c1271025 0x171c2d5868f1402 0x280608588128f1b)) (q (w 0x15a2598c4830ae9 0x11ba3edc7db12d6 0x1aac3f3496b8906 0x2cd6347837b1667) (w 0x183459bc3f309c5 0x1c1e39587069673 0xc6271803109cd 0x2ce2395c1b712d9))) (q (q (w 0xcaa59cc60b0062 0xc459b4b3b8e0e 0x2cf61ad8678966f 0x258259fc48d0c49) (w 0xbc10c4b419302 0xf625a1c333066a 0x2ce44518603096e 0x117422c8574968b)) (q (w 0x2d2626b86ac968f 0x262c3474b4b87b2 0x2d362e385aa9317 0xf2a5a7c0d70669) (w 0x193c34147318e62 0x2c96592884e96a3 0x21ae4358013020a 0x2c25a9c14906f5)))) (q (q (q (w 0x14c428c4b55806e 0x8c42ed4b578856 0x2d662bf85aa8463 0xf2a5adc1490a19) (w 0x148434147358e6a 0x2d7e138860096bb 0x13dc27381051025 0x1f6e3ed868e96c3)) (q (w 0x225a5b1c1a7109d 0x2c9e0a48137164e 0x1daa559cab30795 0x56c28f476b8efa) (w 0x2cce599868e96cb 0x16aa3b2c94b0ec9 0x1e34452494b8b8a 0x2d9e5a088a48f1b))) (q (q (w 0xdda26fc0ef09bd 0xd445004b339666 0x15043414a0194f6 0x2da64b7856c94f7) (w 0x142a5b5c4830c4d 0x4fc57cc68f15f2 0x2dbe1f684e296db 0x1a3a5b8c0871491)) (q (w 0x2dce23789cf939e 0x11445bac44f0ae9 0x12dc2a283d896ef 0x6325bcc8a31672) (w 0xf6c2394b7b810e 0x3d43da84e90ea2 0x1d463478a490fc6 0x1d423dac343077d)))))) (q (q (q (q (q (w 0x64c5bec84f010e 0x15dc24184a50fe6 0x22742ac8b7f8aea 0xf645bc860d1136) (w 0x12ec59c88a3096e 0x33c1864b799672 0xc360eb858a819f 0x85a17ac1d505e9)) (q (w 0x167c32f421783a2 0x163e0eb858e8b17 0x97a179c1d505e5 0x74c131425f83a6) (w 0x9860e9826084c7 0x1822178c1d505e1 0x166c2ed46098b3a 0x197e0ea89b88bb7))) (q (q (w 0x298a349c1d30d25 0x167c58149b983ae 0x93e0e5824e94c7 0xf8a325c5970c95) (w 0xf0c21243e38782 0x108e1e18422884b 0x942210c3c30841 0x164c2e942518396)) (q (w 0x19362cb864c8ba7 0xb6a16ec1cd05b9 0x73416c42db839a 0x80e0e4820285b3) (w 0x12ca258c3c50961 0x72c12644b3878a 0x81e0e48206849b 0xf82102c1c90409)))) (q (q (q (w 0x73c2c243e18782 0x160e0e785828b0b 0x29122c3c1cf0b0d 0x156c4a64a45820a) (w 0x2c0e0838b2c929b 0x1bd24d1c5571345 0x22441a946f5839a 0x2c162a18b0486a7)) (q (w 0x299a58bc3c3162d 0xf0c57e4a678396 0x25962ab896495fb 0x1234fc69f0009) (w 0x1a5400246a18d42 0x1a6634c80048d2b 0x322002c69b0009 0x1b3c0ee40c98d6e))) (q (q (w 0x1ade36881dc8d37 0x772367c6d303b9 0x1b5c0ee46d18daa 0xc1e37d830683bb) (w 0xf2a369c72f0795 0x1f9c34743cb8e66 0x1a3e3f1868e8dab 0xc1a35fc7d90d7d)) (q (w 0x1f4c35e43078fb2 0x1b063be86c08d7b 0x1e02064c77d0191 0x1f5439c46d78faa) (w 0x1abe3ea86ae8df7 0x1b8236dc7d50db5 0x1f5c37146e18faa 0x1cbe3eb87428dc7))))) (q (q (q (q (w 0x1ada34ac7d70d29 0x1f5c36946b78fae 0x1a663e686988da7 0x1cc2367c7cd0d9d) (w 0x1eac00247318f9a 0x1b463d586d0800b 0x1cf21e5c7ab0795 0x1dcc3a347338ee6)) (q (w 0x1cf63b9875c8e73 0x1cd234fc7730d3d 0x1c7435947358ee6 0x1c6e38e871a8d67) (w 0x4a350c71d0d41 0x78c00941d183a2 0x75e0eb801283c7 0x4a0e9c1d30025))) (q (q (w 0x78400941d583aa 0x1c7643a801283c3 0x4a3a1c84d0025 0x223c0094747910e) (w 0x1dce44980128ebb 0x4a3bec88b0025 0x2c0f840138fe2 0x3e00781f08017)) (q (w 0x1612008c01103e1 0xf1c2c141f1878e 0x16161e385868b07 0x160a0f8c59103e1) (w 0x16442c245838b22 0x161e2cc858e8b0b 0x298a2c7c5991371 0x1554584478189ae)))) (q (q (q (w 0x1f3622885748f57 0x197a3a6ca190e99 0x35427347d3865a 0x2de4186863a8fab) (w 0x1f5e45183d90caa 0x1f5a3ecc3b10cd1 0x1f5e45183d9096e 0x1f8e007800b03a9)) (q (w 0xd443f3c3970775 0x213650c87de8fe3 0x15d243ac41915f5 0x126c30b488793da) (w 0x223e03282609117 0x224e00480d71599 0x1f5c44588a3110d 0x228c4f647d796f2))) (q (q (w 0xe2413b82609117 0x3406d89b9871e 0x2bee4b4871e94c7 0x1892584c7290779) (w 0x1a7c37c4b2d9316 0x2e0e0f983369703 0x12ec2988b750a31 0x2b9e26a8ae696eb)) (q (w 0x2e1631e84d70c81 0x213a5c3ca1d0319 0x2e263f2876b1382 0x138a5c5c18d109d) (w 0x2e3626a8ae70b7a 0x2dca5c7c2b90c49 0x227420c84e307b6 0x15d4241889b1602)))))))) (q (q (q (q (q (q (q (w 0x228c1ec87d7171a 0x1f5c5b78b79114e 0x2e46141860896e7 0x29ee53d8b938d0e) (w 0x228c1ec84b716e5 0x12dc580889c96e7 0x2dba5cac89b0ab2 0x2e345b98b95096e)) (q (w 0x228c1ec87d716f2 0x273e4e7847096e7 0x226a5bccafb077d 0x255c3364b8d8c22) (w 0x1a843af4957877e 0x440058708972b 0x2e1c2384b97801e 0x64c4988a22970f))) (q (q (w 0x1164344839115ae 0x2e665b98545094a 0x2e1e0438491170d 0x2dcc2a28b990ae9) (w 0x2b4e1628ad29733 0x14624c2c2c51309 0x15645c64b9b889e 0xfc42754b9d913a)) (q (w 0x14642138a1e973f 0x2e645ce85310976 0x2bf23ebc7d716e6 0x1ca41dd4b73895e) (w 0x2e7650083ba9733 0xeea5d0cafb0775 0x228c4f54ba39282 0xe4426b868693d7)))) (q (q (q (w 0x3d41dd8ba589ce 0x25a41a889e90e3e 0x7044278813026e 0xf6458284a91062) (w 0x15dc0c985751146 0x62c42744a993d6 0x2ea61d48686974f 0xcec5008351165d)) (q (w 0x2eae07a84e8965f 0x128c4d386111149 0x27ac2ba84830952 0x12a645589690f5a) (w 0x1e525d6c6430c59 0x34c3844baf8e6a 0x19c5d8c4e70062 0x12d45d9c5190a36))) (q (q (w 0x27ac45183d9176b 0x2e82254c4a9113a 0x156c4274bb7872e 0x12a45da8bb9913a) (w 0x12a64f588a307b2 0x2cda5ddc5fb0d19 0x12a4451860b1696 0x2ef65c986829697)) (q (w 0x12a44f58bbf8cb2 0x2d2e5a588a307b2 0x27ac5a5860d177d 0x12a645183d90952) (w 0x14624f5c12f0a39 0x12ac2734b4b8822 0xefc3d986269783 0x224e06e88929787))))) (q (q (q (q (w 0x228c2ba84591551 0x222c25483d30fae 0x1a2418b858a9117 0x2d145c84bc58d06) (w 0x19542908b5d0d0e 0x22a43ed88a307b2 0x1cec1f14bc7891a 0x11c42e7801b0da6)) (q (w 0x25543a98667126a 0x148c24687e10fca 0x168421f88991142 0x227420c88ab16ce) (w 0xf8c1e484b29793 0x314350873f0ebe 0x141c286801b009a 0x1dd43a589d7126a))) (q (q (w 0x10645e485690f56 0x2f1c24688691132 0x22ac5b385a1113a 0x1d7e30588a68793) (w 0x226c4558b670792 0x2d403e84708793 0x229c15089310832 0x118430184590c4a)) (q (w 0x1eb42b48b5d0bf6 0x1f944b48753138e 0x12ac27147ab891a 0x2f2e28383db1793) (w 0x2f1c1e486430f55 0x2e5a1e4c89d1136 0x6c450747ab9146 0x12ce55984b2972f)))) (q (q (q (w 0x1a22559c4190a0d 0xf8a594c5211652 0x11c449a8bc78036 0x99c1bc4bcd891a) (w 0x1a1c0ee88970722 0x228432186471656 0x18b25e7c52110d2 0x140c2c18bcf09fe)) (q (w 0x1cec3c18bcd0832 0x17442e786d30e6a 0x228431086250b8e 0x123429185251132) (w 0x1f8452986d50d56 0x25a43d687e50ea6 0x1374597866a979f 0x17ec5ae8bc5151a))) (q (q (w 0x14844558629179e 0x1f6a5e8c89b113e 0x227c5e887db891a 0x227444f83c91136) (w 0xe4459783ba8793 0x2d745e2868909ba 0x2f3a597c5211156 0x1ca45978bcf8bf6)) (q (w 0x158c45586290daa 0x6c350873e965f 0x2f34257805317a3 0x17ac286893508e2) (w 0x2ab450c841910ea 0x12343f287530fbe 0x12bc0268bd097a7 0x143449a8471179a)))))) (q (q (q (q (q (w 0x6425e8c48d0a0e 0x213c0488473003e 0x18b4257850515fa 0x104c39a87830b06) (w 0x198c2e38bd317a2 0x21a444c88a10c42 0x1b5436684ed09e6 0x1f7c50c87e114a6)) (q (w 0x25a43d687e50ea6 0x15341ec401f891a 0x2f563448bd38a96 0x12345ebcb630ad9) (w 0x226c5ecc7e5138e 0x2c9c5ea883097b7 0x2f6a5eac8a3026e 0x2cbe44e889b165e))) (q (q (w 0x11c42b68183109d 0x28643a989c70a1a 0x60e20c87df0fca 0x2f763f289c717ad) (w 0x2f3449a85a30c41 0x2ab43a987ad0bce 0x2f363ef87e512d2 0x17ec5a288a70832)) (q (w 0x1ca45ce4b4589e6 0x1e341ed86d509d2 0xe442ee85850c16 0x7725cec5210d12) (w 0x1ca42ff83bb0696 0x229c20c86d5179a 0xeb43d5821b173a 0x2d7434486570722)))) (q (q (q (w 0x14844548869168a 0x149c41885610ac6 0x1cd43c186d30e76 0x13b444c88a10a4a) (w 0xf245978bdb09e6 0x227444d88ab113e 0x1d7e20c875e8793 0x2f1a597cb070a1d)) (q (w 0x1b4c238846f0e76 0xeea5a2c4f30ac2 0x11941e44b5d964a 0x26c25cec4fd0abe) (w 0x20c440981bb1262 0x15b42b7852709ee 0x2f243164bcd8326 0x198c452858307d2))) (q (q (w 0x24bc13886270b8e 0x1cc439a87a50f06 0x2f6e1fa88991142 0x104c5e5cbcb1269) (w 0x22ac276848d17b6 0x294c3b587530306 0x25a45e68b9d0fc2 0x7c24687e5138e)) (q (w 0x22ac3478a4f0fb6 0x18a45e78bc4803f 0x271c5e68b9d079e 0x148424689690fca) (w 0x77200fc8ab003e 0x35c2614183843a 0xfa45cec4e909c6 0x2f6e2028b9c979f))))) (q (q (q (q (w 0x11ba5efc2a1077d 0x25b25e3c471178e 0x28041df4be196c6 0x22943af8b449403) (w 0x1d4c52786210b8e 0x22842b087e50d1e 0x17ec29185251132 0xdd40a582da97c7)) (q (w 0xd140ee826706f2 0x1aac1dd83bd0696 0x1eac10d86d50e52 0xe441d683ab112e) (w 0x21a45f186891652 0x158c29388310a42 0xf2c37b8735003e 0x226445088ab09e6))) (q (q (w 0x2f8e5ec85230a4a 0x1234452875f178d 0x226445086d30e76 0x19b4181864a8ebf) (w 0x1d7c2e3896117cb 0xf241fa83cb0f8e 0x25543a989c7179a 0x12343f087e512d2)) (q (w 0x22ac23288991142 0x148c29284fd0abe 0x7e5f1801f17b2 0xf2632a84b70c75) (w 0x13a21e5cbe50ccd 0x195c31e475f8216 0x111c221846e8caf 0x14400b86a092c3)))) (q (q (q (w 0x7725e6c47308de 0x114c21d4be3869e 0x2f9e18f82d897cb 0x14b25f4c3ab0f55) (w 0x18ea3b7c7310ede 0x31c2584beb8956 0x2ec25f6c62f0c5a 0x2fbe28c851b086a)) (q (w 0x147425e81550e11 0x1442124bf18a32 0x2c25f9c47308de 0xedc3124bf588aa) (w 0x6c43b7844d17ef 0x228433586670b9e 0x293c3f089551132 0x1f944e3856f0d1e))) (q (q (w 0x171c3998bc68cd7 0x1dbc22182b103ba 0x18942e885cf0362 0x191c54685fb0c42) (w 0x21a444c88a10cd6 0x1a3c52787530a42 0x1f944e3848d0ade 0x2f142fd8bf68b9f)) (q (w 0x15bc2e784c514d2 0x14844558629091a 0x1f944e387e112aa 0x173e00f868f149e) (w 0x19ae25d85211765 0x2c92534c89d1152 0x29a2435c86b0212 0x2e7a2e7c01f0b9e))))))) (q (q (q (q (q (q (w 0xfa44cf4a69821e 0x10ac21a83d90e12 0x12f43844b259146 0x2e7e21a8bef133e) (w 0x10945f9800107c5 0x1cc45a2873b0e8a 0x158427684f30da6 0xf6c4cf8bf08003)) (q (w 0x429589611062 0x17745f784bd164a 0x13dc40988991142 0x148444e88a5176a) (w 0x109607a8ba68003 0xb5c31985e51669 0x213c44b89e9179a 0xf6c1f8870902b6))) (q (q (w 0x12f4097842509d2 0x104428c851d0956 0x22644508737168a 0x13b4279852110d2) (w 0x1b5436685610ac6 0x1f943a987e114a6 0xb3412645e5914a 0x99c31886e303ba)) (q (w 0x174439d8733009e 0x2f1c2f584ab0cc6 0x2c04310862508e2 0x179421f844d0886) (w 0x21a44508001114e 0x294c2b084f308ca 0x1d4c3ef8aad0fc2 0x173c3478a4f0fca)))) (q (q (q (w 0x7c44e85211156 0x189c2268b5e8003 0x1b8e2e385e58c42 0x22ac44c88a10bba) (w 0x2c961ed84e88e67 0x2d1622684430bcd 0x188431385ff0305 0x2fb432386630b5a)) (q (w 0x2d1439a86cb0eb2 0x439988a70b02 0x1e2c5298aad149e 0x22843f087df0d1e) (w 0x13cc00f88691132 0x22ac2e7856109da 0x60e25d8bb28003 0x14840c180011151))) (q (q (w 0x1e5a000c01f113a 0x6c4418401f8d46 0x1cce1f484e28b9f 0x18bc5f680c71729) (w 0x12433182010c5a 0x1c2444a85ab0b62 0x138c018810b07b6 0x21a444c8b6109ce)) (q (w 0x1d6627b881309da 0x2d2a000c00117b1 0xf6c1f48935140a 0x55455b479789c6) (w 0x56c21a851c9697 0x33e067812896c3 0x2e5634386370711 0x2e5a5d3c1570711))))) (q (q (q (q (w 0xfc42744b97872e 0x2f3618582f29767 0x1cb25ecc38f0716 0x158c0c6808d0a56) (w 0x2fbe1f584e88ac7 0x62a5fbc3eb07b1 0xb141934bf993aa 0x2ff6033838e97f7)) (q (w 0x9745ffc1530715 0x300e38f83be9803 0x301608481050e11 0x2e72531c0dd14c5) (w 0x2f3a603c3cf0806 0x301c2bd4bcf879e 0x302e07a8bc09813 0x1472606c4ab0c61))) (q (q (w 0xf4c5e24c0f8822 0x14cc6044c1188b2 0x227c451857713da 0x222c44f4c098002) (w 0x24c4596488b8002 0x120c1e78bc50bf6 0x227c4458575094e 0x3e457e488b8002)) (q (w 0x14340c584ad095e 0x213c40981370a16 0x64c43488a10382 0x304e15c8626965b) (w 0x2cb43f98c158922 0x293c5e788a50b8e 0x1f943478a070ed6 0x14cc1fa8831113a)))) (q (q (q (w 0x222c29089ed0a92 0x444f88a31812 0x2292445c8ab1152 0x2e24453860b134e) (w 0x22ac2bd8483094e 0x22742a488310a42 0x222c3eb85770a66 0x1a3c5278001113e)) (q (w 0x302617583329713 0x4ac09680cb01e5 0x26dc4988a008197 0x1b543948575094e) (w 0x227c44587d71156 0x222e5c481930002 0x4dc4f48c0b0a15 0x64c3ef8a19109e))) (q (q (w 0x22742a488310a42 0x227c5c4888b0a66 0x1a8c3e540018002 0x3e40468a649117) (w 0x9b41cd82b701ee 0xeec1df818b031a 0xeea500c7290d9a 0x14e41ec4b898676)) (q (w 0x1b941274c178a7a 0x12345b44c198d9e 0x307616b86309837 0x174a60fc1b10ad9) (w 0x104454b4baf975e 0x2a5e28d851d0956 0xce419b830905e9 0x1f944e38c1e9843)))))) (q (q (q (q (q (w 0x12342b64c1f891a 0x1f944e385211847 0x97e032825e984b 0xde2613c10f1765) (w 0xc443d54c29826a 0x168c5d686709857 0x15b427785e50b8a 0x204c255886b0ade)) (q (w 0xf745cf84e309d2 0x104421a846f07b6 0x12342ee88991142 0x10044998b18973f) (w 0x1d143a087310f46 0x13a41ed896117e6 0x62c2b680f5099a 0x4bc0d3848d0ade))) (q (q (w 0x22644508b9f0a3a 0x27343f08a530bba 0x271c503868f149e 0x2294000889d0fca) (w 0x213c44f88a90c16 0x20c40cd8c249267 0x22744998b9f8a7e 0x2eba499c84f113e)) (q (w 0x16ec19b4baf844a 0x30b6085867909d2 0x54428d4c2f86ba 0x10b438484bd1863) (w 0x2b1c2d54bf197e2 0x13a425583db0c5a 0x4bc4f480f509ce 0x294c3c58001152e)))) (q (q (q (w 0x16043ef8aad0fc2 0x225a563c8a5034e 0xeb41d388311852 0xe4431687ab0bc2) (w 0x1a0c34486430cb6 0x17142eb86210bf6 0x8b419782168bc3 0x85e27485c3005e)) (q (w 0xb5409784010ac5 0x225428e86211062 0xce420885df17e2 0x1704270893507b2) (w 0x85c1ed83f107d2 0x190c3168631058a 0x12ac2f086790ce2 0x2ed43a887970122))) (q (q (w 0x228c2b7856d099a 0x1dd443488991142 0x1d4c50389690f5a 0x27743f08a530fca) (w 0x229c2c3848d0fbe 0x22a444e884f1266 0x213c0d38001113e 0x227c4548ac7113e)) (q (w 0x227449988a7109e 0x196c1ab8672865f 0xfa410b867887e3 0x22745cf832e8ac7) (w 0x1a22197c84f113e 0x1a1a2f0c605074e 0x17e23a8c65b0746 0x2b9430186890702))))) (q (q (q (q (w 0x36417947978856 0x1632499c3870716 0x2e7e3cb8ac78c16 0x2dfa5becb7d0fe5) (w 0x2dfe197889d0a66 0x2dfc25484a716f9 0x15d424185770326 0xcbe197889d0a66)) (q (w 0x2df63f08a530c59 0x4345bfc2e90671 0x2fc61ab8674976b 0x30a630283ad0d11) (w 0x2fa6343823b17d1 0x19e41f8835b0f55 0x17ec30286210b8a 0x30d62eb8b3c9867))) (q (q (w 0x77417d8a810c5d 0x204c0db82b10776 0x171433c833b06c2 0x189431088950e6a) (w 0x22842fd8c331632 0x2a0610d88691132 0x140c370824f06f1 0x24bc49a87a30836)) (q (w 0x17142f2862107ba 0xef419d82b10cf2 0x149444c88a10776 0x4aa20dc48d0a46) (w 0x2d8c20d45e58082 0x2ca434488970722 0x196c3d5848d1502 0x20c46148be90c86)))) (q (q (q (w 0x148429285230a4e 0x1c7c000889f0bba 0x1f943a989690f5a 0x27743f08a5313a6) (w 0x2294454832f0fbe 0x1dd45eb441b8c16 0x227c4b4841b091a 0xf3c1e984a88837)) (q (w 0x2a064ed850a8f47 0x1fcc4b487ad1825 0x27b42ba8483094a 0x228c2e284050952) (w 0x1e8c19784fd173a 0xe441dd4be98836 0x180c56b86890326 0xcec45184a913da))) (q (q (w 0x20c45968b1495af 0x15ec29085490326 0x2b5c1fa8c070aea 0x1f9438f8a070ed6) (w 0x22a419784fd12d2 0x2fa400086790676 0xeb43d5441b8836 0x19645ce47ab8756)) (q (w 0x149c41887ab0d1a 0x2b5e1ed84fd0a42 0x2b5c3ed83f917a1 0x123449a86210bf6) (w 0x21a444c85a10bae 0x171444f84190002 0x1dac3a989690f5a 0xcbc20d88a70fca))))))))) (q (q (q (q (q (q (q (q (w 0x12bc3504b159152 0x1cdc44b8b2f0496 0x228429285231652 0x17ec2f688691132) (w 0x2f2443a4b2d8bce 0xf6c1ef83dd165a 0x2c5445285810b56 0x1dac3c58a53155a)) (q (w 0x22a43f287e10fbe 0xcbc20d88a70832 0x2eba58ac5c5113e 0x24d4312862107f6) (w 0x226445085fb091a 0x170a597c5a10cc2 0x24d41ed8ad7045a 0x148c2928679165e))) (q (q (w 0x22541ae8b5c95af 0xcec317836b05a6 0x225c33886790c86 0x179c2f685fb1652) (w 0x2ab456b88a50b02 0x1c7c3d6875314a6 0x25a43f287e10fbe 0x229c20c85871152)) (q (w 0x444f832f0836 0x1dac5e54ad7962a 0x229c20c87e50ea6 0x2b5c44f832f0836) (w 0x2c561ed8b9c95af 0x11bc3a587ad1279 0x2e7424184a507b6 0x175425489ed0aea)))) (q (q (q (w 0x106427e88a30b8a 0x1e8c197841b114e 0x15d249ec00115ae 0x85c4f683db12d6) (w 0x228c3f28753179e 0x229c20c858709fa 0x24f433c832f0836 0x179a49ec00115ae)) (q (w 0x2ab423785ab0c32 0x1f843ef87530f16 0x22942c08b150fca 0x106456b87a3127a) (w 0xcbc27e841b114e 0x12b45b9432f9152 0x2ce420284e28837 0x25ae3298bf0927b))) (q (q (w 0x2f2a56bc4c10c81 0x1a1258ac74b13ae 0x1eac2e74b298bf6 0x2cbe07d818a8b9f) (w 0x2ce622e84530a31 0xe225aec45707b1 0xb9c31f4b7385d6 0x173c59442e78ca6)) (q (w 0x1dd43d6856d0c42 0x1a141d4854e8b9f 0x173a329c64f16a2 0x8ec44f848d12d2) (w 0xcbc32786710b8a 0xa0c6154b298002 0x2ca42908b510d0e 0xcbc327823b0cea))))) (q (q (q (q (w 0x262c3134b298002 0x142c500876c9317 0x2264450884f026e 0x20c40c9833b10d2) (w 0x15d4299889d0a92 0x1014274811f1026 0x19d433884090af6 0xcbc59487d70c9e)) (q (w 0x19c449e84ab0002 0x185c000832f0c9e 0x193c33885d508ca 0x41978b290fae) (w 0x19c420485750a42 0xcbc59487d70c9e 0x52442740018002 0x24f60d0884e865f))) (q (q (w 0x1ab2500c07d1715 0xefa594c3cf0cb2 0x24f42b68b8b8c3e 0x1b4c3b08be109f6) (w 0x19e4316833b095a 0x17142e4843f0c86 0xf942d583d90d5a 0x16045948b9d07b6)) (q (w 0x183430888a7114a 0x1c7c3ba878b14a6 0x228445189690fc2 0x1984000889b1132) (w 0x13ee44f88a909fa 0x1c2604e80990e11 0x1d0636587410845 0x18b431982fd0c99)))) (q (q (q (w 0x6ec03b81768ec3 0x2e360008b8c927b 0x1a825d7cbbf07b1 0x18cc44a804905aa) (w 0x12ac085886b0e7e 0x8427184e907c2 0x16ac2d683db07f2 0x25b25dfc8691132)) (q (w 0x1204267843110d6 0x1cec31687090da6 0x13a41f084ab097a 0x16b41ed802109c6) (w 0x226c44c88a10b56 0x1f84529878b0002 0x138c551851890d7 0x190c208862d0956))) (q (q (w 0x171430c86710bce 0x125424b87f310d6 0x2ab45eb84830926 0x1f843ef877514a6) (w 0x1834453858112d2 0x2274000889b1146 0x13ec5c688a51152 0x180c5e244fb913e)) (q (w 0x183444d486b87b2 0xf945ce4bcb8002 0x1e043454bd1879e 0x2c4e0868b1297af) (w 0xf82075c0eb01bd 0x16b436980210e76 0x171c24a84930c8a 0x2264450878d16ce)))))) (q (q (q (q (q (w 0x1f843c588a50002 0x25a43ba85810ad2 0x1a1a5f4c8ab114a 0x135426b884f164e) (w 0x2e7427484e3084a 0x1e342e383db177e 0x1f9450385810002 0x22943f08a530f16)) (q (w 0x13dc409889d1152 0x2fc645488ab17d2 0xf8439d84930da5 0x16b45df80210ada) (w 0x12ac31686630b56 0x13b427b87591026 0x2fc427e8be909e6 0x160400088991142))) (q (q (w 0x294c3c589690eea 0x22a445588a50fc2 0x188c13385e88eb3 0x1cd410f81dd0bfe) (w 0x1914323866d0b5a 0x2d9c2e384950926 0x160443488991142 0x1e2c4b487cf0f5a)) (q (w 0x22943ef8aad0fc2 0x1d663ac88a6977f 0x1d625f4c6d30e75 0x13ec44f8bcb171a) (w 0x1d661e7854e89f7 0x2fc615882b70d45 0x17362e681f90b59 0x2d425f0cbe1113d)))) (q (q (q (w 0x193c21385111726 0x2f065e0850a9727 0x304e25f810d09cd 0x30ae175897f15a9) (w 0x10445c985071139 0x125c3f987090902 0x25a43f285cf0ed6 0x12ac32780011136)) (q (w 0x102431d863d01ba 0x2e34356830d080a 0x19c411d85c51796 0x227c45188ab0c9e) (w 0x841f045cf89f6 0x80404a4b938b5a 0x225402485af031e 0x42c60283db109e))) (q (q (w 0x301627384e301ea 0x2c9c5ea845d1729 0xf64197884f112e 0x4bc208848107ca) (w 0x12fc28585070e12 0x1cdc3598c050956 0x159c24b84930fe6 0x22844518bdd0906)) (q (w 0xc341e485c71132 0x13cc27688a51796 0x1e2c3f2876b140e 0x226c27b88130fc2) (w 0x60a359cb8d0002 0x60e451892b1546 0x173c0c186b31139 0x227c000889b17c2))))) (q (q (q (q (w 0x12fc273418389f6 0x173e4a8877e89f7 0x2b12359c2ef071d 0x1bdc16c470988a2) (w 0x1fce2ea867085b3 0x1f224a8c2c50c65 0xffc2d54aa38e6a 0x2c9e12585ec958b)) (q (w 0x16aa260c4c11861 0x2cb430c85ad0042 0x2efc3b084ff0bce 0x1f943b588a50b02) (w 0x1e2c3ef87bd155a 0x125439a87c90fc2 0x149429188991142 0x229a27fc183113e))) (q (q (w 0x1dd42b784ff0c1a 0x444d889f12d2 0x13fe44e88a9171a 0x2cb62b084f30dc5) (w 0x12ac280842509cd 0x171433886430c5a 0x60c3c685ab1156 0x1ef43f28a070b02)) (q (w 0x22943f0878b0fbe 0x171c5e48760884b 0x1f241f080210b5a 0xfe436587350df6) (w 0x2264450842507b6 0x227c0c185230a4a 0x1f7c3de85810002 0x184445287e10f16)))) (q (q (q (w 0x226c27f8bcb114e 0x109644e88a90002 0x1f943b5832f0a1d 0x13fe3218630865f) (w 0x2ec2280c12f1401 0x1ab44554a019442 0x190c1ed83e50f1a 0x12ac28b862d0902)) (q (w 0x444d88a31402 0x1a0c22c8b908f1b 0x12ac31686430d0e 0x2a5c2808a010f1a) (w 0x1f7c5038aad0f7a 0x183445385810fca 0x22a42128b8d114a 0x60c29080011136))) (q (q (w 0x193c5b388aa884b 0x2e4c2d545018c86 0x2cb42c287ad127e 0x1a8a2c2c5c709e6) (w 0x86c334878d8696 0x1a2434187ab0c86 0x1eb431085fb0bfe 0x16143f0896912aa)) (q (w 0x148400088690b8e 0x149c41884250c52 0x1b5c45287370ac2 0x226427986cb0df6) (w 0x227c29285231142 0x140c1bb45858306 0xb143ef832f13ba 0x18f41c888970956))))))) (q (q (q (q (q (q (w 0x14843438b2b0c76 0xc3444f8183084a 0x14042c288aa865f 0x1822280c4250c9e) (w 0x1404197458587a6 0x444d860d0c22 0x2e2c336432f913a 0x271c4aa871f0ade)) (q (w 0x14063f287e112d2 0xcbc212866b0305 0xcbe3bd86268307 0x60a212c49715c2) (w 0x138a0c1c89f16c6 0xe22335c3e5097e 0x41409247ab9366 0x225e4ed837890d3))) (q (q (w 0x12ec44fc3e509c5 0x21ae4f6886a9143 0x58c2ba8bd113d9 0x444d88a30f46) (w 0x4dc42748a58306 0xf9427184ab0a16 0x152441887e50ed6 0x1e8c0b185750a42)) (q (w 0x227445180011136 0x1f5e0c188a50fae 0x1f5c418c5330ae9 0x226c0c187a302c6) (w 0x19d2000c8a30002 0x1aac1bc41838cb6 0x1f5e197856e8f47 0x19a2427c13f0a15)))) (q (q (q (w 0xfbc27448a39412 0x1a6c3708250914b 0x149c1d48832914f 0x280612c838a93b7) (w 0x9bc22584d10601 0x5b60b7816d0446 0x74a0b7c3511181 0x1064459426f80ca)) (q (w 0x112e37482928603 0x13460a081450d41 0x2cae0a181470d3d 0x151e2a3854307b1) (w 0xeea596c527172d 0x7725b1c3930692 0xe3a5b3c2a3054e 0x21ba5c5c38b0616))) (q (q (w 0x2e3645c8011001e 0x2e325c8c1570715 0x14458b4b8d8016 0xf2e55183ca962f) (w 0xe22551c8b91719 0x8d45854b8d85de 0x255a585c0b1016a 0x6024abc2ad0b8e)) (q (w 0x8a5c9c17d019a 0x8e05c823d081a 0x2e5e43789b315ad 0x2ec61c580d9070d) (w 0x2efe09b855b0319 0x21825e4c05f1101 0xe441de4bcb8c22 0x1f0c546862c97ab))))) (q (q (q (q (w 0x2f8619c8a9097bb 0xde2602c8a51515 0x2f7434486ab0722 0xf6425a8a9297bb) (w 0x2a2c23b8a3d1352 0x26a451e83d9096a 0x30c6545849d0942 0x1202619c0d31101)) (q (w 0x30de1f78abf0052 0x30e64d48a3d1525 0x120404c8c330a3d 0x30dc61c83e509d6) (w 0x30ce61889a91516 0x1e743438a531759 0x91c55385e90722 0x118c429879d8bf6))) (q (q (w 0x12ac097851302b6 0x28ec03889ef154f 0x18341ec8a99154a 0x26424083e50c2a) (w 0x2a2c3088a33147a 0x12ec43284b51862 0x1202038c9a91866 0x30ca61bc3ef013a)) (q (w 0x2202619c9a9097a 0x2a2c61b8c3300e2 0x281428d40719862 0x43408788809867) (w 0x30ee44f8a8a9873 0x30f655687bd152d 0x2a4261fc5c5081d 0x7cc0fe87dd1872)))) (q (q (q (w 0x30f43c48c3f0b5a 0x18545198a991476 0x219404e803b0c22 0x145c25d85111102) (w 0x30c41f28c3b097a 0x2a9454589a90862 0x139a618c071085e 0x138c1f7888101a6)) (q (w 0x281425a8c3b8a36 0x109c51e8c3107b2 0x2a2c4d480710862 0x30c63c585ac80e3) (w 0x2a2a61fc6430ced 0xc3c1794c418c1a 0xbf411489e29887 0x15c454385fd0bfe))) (q (q (w 0x17a43168633015a 0x1ef435a89c70f5a 0x1bac378895d155a 0x217442a884b135a) (w 0x214c12382af092e 0x4e416b80c8815b 0x1d1434c873101c6 0x18b43df87c10842)) (q (w 0x17f443386710c86 0x212c54386250b8e 0xabc24b885d10aa 0x1b3c3a240c9848e) (w 0x17fc21082fd01c7 0x18b431981f70bfa 0x1eec14885e90bda 0x1ee43d686f30f32)))))) (q (q (q (q (q (w 0x32407a89b68273 0x20c24081390812 0x214c12380ad00fa 0xabc42e884b08ca) (w 0xbca041c1af07ea 0x1a0432d8389065a 0x219c338867909d2 0x18ca056c5c50b8e)) (q (w 0x4e43dd823f0586 0x212c0568a870f5a 0x2b6157886510ba 0x3262fd81390c49) (w 0x14fc41680ad0105 0x11942908513140a 0x219425e84ab09fa 0x3245ee40838976))) (q (q (w 0x4bc0ad8853048e 0x119402480830a3a 0x12ac42e884b09fa 0xabc24b84bb10ca) (w 0x18b452c83288107 0x19c433c86430676 0x2a1c3c385ac815b 0x1a9443380ad0b8a)) (q (w 0x3d45478a9103fa 0x22046028109021e 0x28f430a8a990106 0x1c43f6885b1516) (w 0x219425e84ab154a 0x31044d484bb1476 0x2a9c22c8bdc8107 0x91c02c812f0956)))) (q (q (q (w 0x2a9428e815b10a6 0x310425d8a3b10ca 0x281425e83ef1102 0x2a2c04183e507b2) (w 0x20e51e89a9096a 0x2a2c04186151531 0x32630a8a8a8107 0x18942fd8bd50d11)) (q (w 0x1c843d78497055e 0x6d40648a99187a 0x22041f2899f151e 0x10c428b851107b2) (w 0x219451d8083084e 0x28f425e84bb096a 0x1c43f6885b1516 0x1c66208aa51352))) (q (q (w 0x26a45458a211875 0x227c502408380e2 0x2a2c51e80830193 0x2a2c5e580711352) (w 0x20e394895880e3 0x13ac1f2847d1525 0x4e654589a9147a 0x26a428f847d09c5)) (q (w 0x26444041af9516 0x26a451e80c88453 0xc444040c99516 0x6bc06980c91442) (w 0x3264d48a8b0272 0x28cc0f981fd17c1 0x2a2c30a8a990c22 0x17ec32186848273))))) (q (q (q (q (w 0xde42f4862d0722 0x1bac4ee8aad0f7a 0x242c25582470526 0x155c4d480c90976) (w 0x2b448641af80e2 0x30e454881fd05a2 0x2140d788c902b6 0x102425087ff125a)) (q (w 0x12ec48584ab0906 0x1c42ab89a90192 0x13a407a812f1532 0x2f22168ca8b07ca) (w 0xb4423ec4810052 0x12f454583e509d2 0x11f2168c9a90192 0x32425e8a8b09c2))) (q (q (w 0x1e74464447d9352 0x220402c815b08c6 0x12ac23e84e907de 0x4bc54c890b097a) (w 0x12ec51d82d107b2 0x1844519860d154a 0x12d454586150a3a 0x155c51e89a90192)) (q (w 0x7f40c4447d80e2 0x30e441e8a91032e 0x6bc464815b02ae 0x1ffc49680f5010a) (w 0x11f423d849d09d2 0x4bc51d82d107b2 0x14745198a99154a 0x28f430886150c1a)))) (q (q (q (w 0x12ec03885571516 0x6264d480c9096a 0x6be0c484791515 0x7f42d68c3d0f11) (w 0x17145198a991476 0x6bc20786110c2a 0x13a461c80251522 0x2a941ec888107ca)) (q (w 0x10bc21384310a2e 0x12f45458a3d0312 0x32425d890b096a 0x62603885571352) (w 0x2a641238bd91191 0x1c42ab8a8b0c2a 0x62428984bb097a 0x6be11f89a90192))) (q (q (w 0x190c2e286711289 0x1ef43c5862d0b5a 0x1f453f86eb0dda 0x28f450283e50902) (w 0x155c25d890b0956 0x185454c81fd00e2 0x144454586111466 0x6bc4d480c90312)) (q (w 0x183448441af8636 0x1c42ab8a8b035e 0x19f434089a4835f 0x13a4338835b1872) (w 0x17144a283f10cf2 0x28f44d48a0507ca 0x1c42ab8a8b0312 0x91c162871485a3)))))))) (q (q (q (q (q (q (q (w 0xa5c217c633047e 0x1e443c486f30f7a 0x144c48584ab0b5a 0x310451d8aa50312) (w 0x32425d80710aae 0x232223eca331352 0x2641c7892d1356 0xb1409c8c3900c2)) (q (w 0x1e2437987bd0c66 0x144c48584ab0f22 0x310451d8aa50312 0x28cc4d480c90976) (w 0x2a64038855700fa 0x2c2209cca8b0c2a 0xe4431987c30332 0x1a8c34a838b059e))) (q (q (w 0x904124828b1192 0x240c46d823f048e 0x144c48584ab10fe 0x12ec6208a3b154a) (w 0x26a429f883d0192 0x7dc03885570312 0x8a2145ca3303fe 0x32425e8a8b013a)) (q (w 0x39c0b5409d9352 0x1a8c35f80550096 0x17fc37584210da6 0x65c149879b088a) (w 0x2743ff892d132a 0x1cec39f872f0516 0x7fc09c85ab07c2 0x2a64168847d03ee)))) (q (q (q (w 0x20f4240861500fa 0x281429f83f507ca 0x236c27e8465147a 0x2a94290887f1206) (w 0x310451d81af1522 0x28cc25d80710aae 0x6242888a8b0c22 0x1f0a025c9a90192)) (q (w 0x18b40cb80838106 0x14fc19d8643107a 0x189c4a286790ce2 0x1024241890b0956) (w 0x28ec25087ff125a 0x184451984bb0c1a 0x624025845707b2 0x28f44d480c9096a))) (q (q (w 0x27654580710aae 0x1bcc3dd842f0525 0x28ec04e87b90f5a 0x18443068a33154a) (w 0x12ac54c892d010a 0x1ffc28984bb1216 0x62422b83d90942 0x28f44d480c9096a)) (q (w 0x1c42ab8a8b0096 0xef2025ca8b0c2a 0xcc41c7407194ee 0x3264fd83be813b) (w 0xbc2073c0d503a9 0x4e6320863b061e 0x19020b5c4bf131d 0xc3c32041898976))))) (q (q (q (q (w 0x29920d7c4bb0c76 0xbc4320422984d2 0x2f620d7c4bb035e 0x84c19b428b84b2) (w 0x3261a180c8859f 0xef2168c70d06f1 0xdd2217c397035a 0xcd223ec2930e1a)) (q (w 0x8640f3822d05ea 0xab414845719842 0x7fc0fb8a648d4b 0x1a1422e854e83ff) (w 0x160431646b58d0e 0x1bb638786308d7f 0xa44195823f0585 0x1bc620884808587))) (q (q (w 0xf82386c6e10d35 0x18c2387c3c117d2 0x1bcc14847158f7a 0x1cbe16983248e43) (w 0xa423a2c2ad0f69 0x164453246e98dd2 0x10142744787878e 0xc2c18786868f13)) (q (w 0x8ec18883628f23 0x2c942d747998cea 0xe2a3cec5c70f37 0x37427347af8d02) (w 0x1eee29f851c8f6b 0x58a3dfc1fd120d 0x1a223e0c57b0a86 0x7cc56048818c0e)))) (q (q (q (w 0x1a5436e820692b3 0x26562c088fe931f 0x1eda4d4c5810c5d 0xe9c34249e38c9e) (w 0xc242cd87e30c0a 0x19d411d86710cbe 0x193c31e863b01ba 0x22404987ec93f7)) (q (w 0x215c04287fa9467 0x287c0004a339466 0x28f624886269477 0x2922377c6ef052d) (w 0x7f45014a598126 0x1efe3df88b49407 0x147253bc2ad145d 0x12ec31d4a7f8a62))) (q (q (w 0x215c09a88389517 0x12342384a8f918a 0x2a6655886d49523 0x2a96126869f0dcd) (w 0x2464007800b0eb9 0x3c0058872954f 0x1d342384ab1919a 0x2c2606d84e69583)) (q (w 0x130a558c0111561 0x1d0a592c51309aa 0x4442f800b001e 0xc441c34bc990be) (w 0x2f561d389329797 0x492539ca730b15 0x11743044bdd807e 0x26ec5f0c6870d0a)))))) (q (q (q (q (q (w 0x301625e851a97d3 0xa7a5e5c3091795 0x1a1261cc233045a 0x190c3464a7394e6) (w 0x163c31e4c3b8a42 0x212427b880a987b 0x240427b881c9883 0x6d424b87d0988b)) (q (w 0x311e20c846e8fa3 0x2bc628f8af10875 0x139a624c2110671 0x1a12625c3d30986) (w 0x160445d4c4d8c9e 0x2dc22d807a989f 0xe8c1c34c51815e 0x139c018811098a7))) (q (q (w 0x315e04d829e98ab 0xf62105c2bd0416 0x2d7262cc4a5094e 0x171c3114b5d89b6) (w 0x49262ec2ad18b7 0xea45c84c5f8086 0xbe405f8be69723 0x318637d869a97cf)) (q (w 0x2d763428b5d0d11 0x273e2ac8419139d 0x1a120aec06702b9 0x1caa631c65b0746) (w 0x2162395c55f0096 0x28dc4304c658832 0x31a620c850c98cf 0x130c5ce800907e5)))) (q (q (q (w 0x31b612385e898d7 0x192a637c4bf0c81 0x19c0b24c718f96 0x31d633c886698e7) (w 0x31de5e983ad0d19 0x2de263cc6110bb5 0x1a3a63dc1b70686 0x20324bec58112fa)) (q (w 0x37417a4c7d89ee 0x3206187863718ff 0x2cda187c30f0665 0xbd2641c4e3080a) (w 0x321619b833301aa 0x321e11f807d053d 0x19e2597c195165d 0x39a644c4e3080a))) (q (q (w 0x322e1c4838b04b2 0x26bc3f681b910b5 0x323624688b0935f 0x1a82647c0931161) (w 0x2c92648c7370116 0x166c1184b2581b6 0x2d6e2ad8b5a8463 0x31223f1c0110fc5)) (q (w 0x15644e04c49821e 0x2dee2ae8b7a9383 0x1f924d0c55b1341 0x73c3c34c938aae) (w 0x12ce1e284b28f0f 0x1d02594c3d71651 0x72c55247418786 0x31de0f68c76954b))))) (q (q (q (q (w 0x2e1a64ac02909cd 0x7240ff4b878aba 0x29c00380a883ff 0x2a62aa8a90814f) (w 0x1e5a548c5551845 0x154c59647978a76 0xa2e006828a965b 0x21d23edc5550fb5)) (q (w 0x14ec5cf48758ab2 0x2e7e1cb8a228a77 0x252611c27b0c11 0x10f264bc6990d62) (w 0x2ac264cc0670a2a 0x8446104ab1919a 0x2c260698b089937 0x16b264ec27312f1))) (q (q (w 0x2410c4c9f8b02 0xfcc2744ca185ea 0x329608681d29947 0x174a653c6dd0405) (w 0x16fc31e401f803e 0x1ffc24888e69953 0x32b6085880c9957 0x32be49085c71251)) (q (w 0x2c00780110ee5 0x10642f64cb1923a 0x32d626b84e69967 0x1ea65bc40d008d) (w 0x34c1c44cb988c2 0x32f608583349977 0x2c007801103ad 0xb7c3f14cbf8b32)))) (q (q (q (w 0x330e00881d09983 0x1b4438b4cc5801e 0x331e309830c8e2f 0x2ec41c5806702bd) (w 0x332e2e386689993 0x1a82666c4bb0061 0x1a82667c1330262 0x55c28e4cd181f2)) (q (w 0x335621a8b6499a7 0xe3c1c583a51981 0x2b1e56385f899af 0xe1a66cc10f066d) (w 0x43419a4cdb85d6 0x3024017833499bb 0x330419a4cdf85d6 0x1cda017c02f041a))) (q (q (w 0x17c3a14ce197e2 0x139a671c02901a6 0x16142c54ce5964a 0xc542c2cbe114e6) (w 0x145628a8cc899cf 0x18ba664c6590ce9 0x102433c4c6798ce 0x33ae1748cdc99d3)) (q (w 0xba41c280d30669 0x33b615787ec870b 0x139a677c6b7194d 0x1d0a678c29f0662) (w 0x104428f4cf381a6 0xcdc1078cc099eb 0x26a44314cf7866a 0x33ee305886299f3))))))) (q (q (q (q (q (q (w 0x32fa67ec2d3064d 0xe2267fc35706b6 0x1d4c23a4d018746 0x1a455b4d038fca) (w 0xb441494d0580ca 0x341e2bd804a85a3 0x2044684c0990385 0x35c28884810052)) (q (w 0xf946838ab509c6 0x14d4297853107b2 0x19d2297c04b1046 0x156c406453186c6) (w 0x27942978d07903a 0x2b42297c04b1046 0x14be025852f0a66 0x208c00780111021))) (q (q (w 0x1a1a4f2c8230016 0x1bb41bd4ad195fe 0x147428c812f0956 0x3c005877c8ddb) (w 0x2ec257fc9150022 0x2c0e94d0b84a6 0x2c43c4d0d8022 0x343e4758011001e)) (q (w 0x344647681fd1161 0x2684689c1351075 0x160447d4d15831a 0x239c20c88f49a2f) (w 0x344e0a48d129a33 0x346e45682471179 0x3c008800b13c1 0x4fc0a4882c9a3b)))) (q (q (q (w 0x15642ad88569a3f 0x348e09b88349a43 0x1ffa692ca191381 0x2682693c19d0342) (w 0x3472694c2931336 0x2c3a34d1d920a 0x34ae488800f0022 0x11c2553c011154d)) (q (w 0x2efa4e8c29313a2 0x21469446a98d52 0x1c8639086d49a5b 0x34be46081fd1245) (w 0x259a698c4031255 0x8a24b3ca910126 0x34ce14a8291009e 0x317269ac92f0c45))) (q (q (w 0x2b4a544c2ad1512 0x19a44da85ad0c86 0x2b4e4aa89d30f16 0xd269bc25719b5) (w 0xab41de4d3987b6 0xd0c0cf83ba9a77 0x41408481d29a7b 0xd7c1ab81109a7f)) (q (w 0x239a6a0c00d000e 0x66453b4d438126 0xaac0428a2e94ef 0x167c2cd86709a8b) (w 0x22f40fe891e9a8f 0xafa6a4c2951356 0x8d415f4d4b8466 0x2de211ac0b50162))))) (q (q (q (q (w 0x183c12f4b79868a 0x18fa12fc5f90f2e 0x17dc1304d4d85d6 0x7ac5614d4f8b1e) (w 0x225e44b850c9587 0x1f2a696c2471a59 0x13c1284d5197e2 0x2c826a9c291052a)) (q (w 0x41c19b4b2189e6 0x18a46424d55842a 0xa4c00c82069aaf 0x7410242078522) (w 0x1a6c36d82069ab3 0x1a6c36d82049ab7 0x18062268600840b 0x1a426aec79f0bd1))) (q (q (w 0x1e8c36a4d5f828a 0x155c0d38ba08f47 0x358e251857a9ac3 0x15ec2bb854318b1) (w 0x35960f9829e8a87 0x1a426b3c32b00fa 0x2443484d6981fe 0x142a6b5c141028a)) (q (w 0x124c6704d6d8966 0x35c60b185749adf 0x19326b9c527109d 0x1b6c34d4d758996) (w 0x30363218c0c8db7 0x2dea6bbc64f0d0d 0x149c5b449999332 0x357e0a08d5e9af3)))) (q (q (q (w 0x3f46b44d7b8d36 0x15a627985689ad3 0x15ea54cc2471531 0x1b5c2c14d7d82c6) (w 0x35d43194d7f8d36 0x1f2c2c18d758c5e 0x1b5e34d86a30dae 0x1a7a6c0c58913f5)) (q (w 0x174a6c1c08f0116 0x9cc312862307fe 0x133c6384d8584da 0x161c2e14c718d46) (w 0x266c1494d878c16 0xc5418886849337 0x195e17186569b13 0x19a433684cf0c95))) (q (q (w 0xb5c3e58d748c97 0xc2c18883329b17 0x363e04989a09b1b 0x316a5b3cd8316cd) (w 0x32123ecc5c70fb2 0x196c6424d918412 0x36562908c0e9b27 0x15da54ec5491539)) (q (w 0x91c1684d978382 0x36661a2883285a3 0x2ffa16ecb8105b9 0x30c16e4b8184b2) (w 0xad41df42dd839a 0xe7a5ffc341056b 0x366e17d87178e2e 0x1a6a6cec0410251)))))) (q (q (q (q (q (w 0x18e44fd4d9f867a 0xf642ec86788c73 0x368e04287ea9b43 0x369624b848d0ff5) (w 0x2caa577c13715dd 0x1a0433a4da7811e 0x323e64788509b53 0x5be53a816f1029)) (q (w 0x288a6d5c093031d 0x3c6864dad855a 0x196c1af86749a1b 0x1041b081289b5f) (w 0x44007815e9b63 0xe9c1d18d1c9b67 0x11040478c909b6b 0x14345df84af098e))) (q (q (w 0x28641fe86cd0a16 0x1f7c5b486d512da 0x1ae2648c1370a4e 0x2bba6dbc1010d2a) (w 0x24645534aef8a4e 0x20241a287f4954f 0x1a42f98be49b73 0x2cfe1568b3e8be7)) (q (w 0x2a425f2c1d10665 0x2c726ddcb3f0ef6 0x3ca3bdca910ef6 0x2a42066c0cd09ba) (w 0x5fa26ec48d065e 0x2bec5284dbd8a42 0x2a444e4899694a3 0x370647b876e9b7f)))) (q (q (q (w 0x14a629585290e6d 0x237a6e1c39b0775 0x37161e288d910ea 0x214443383451741) (w 0x371e3668bbe9743 0x27a26e4c33b0cf1 0x4fc41c4dcb8292 0x164c3334dcd91ca)) (q (w 0xcec19b46678b2e 0xa541df81f31b9f 0xef414683789ba3 0x142a6e9c7270e26) (w 0x50c3964dd58ac2 0x37665038bbe9baf 0x2da450c84410a19 0x265a6edc5250fbe))) (q (q (w 0x1dc0be4afb95f6 0x1c004815e9bbb 0x3c6608d009bbf 0x1c00481649bc3) (w 0x37960a488ac9bc7 0x37726f3c07902f1 0x2e4c6394ddd875a 0x3bc0bc446388c6)) (q (w 0x31ce1558d2c9727 0x34b60aa815110f1 0xcda5f2c1d517c9 0x14944bc4de9845e) (w 0x37b653c89269bd7 0x17926f7c3a71a6d 0x1ae408045e586b2 0x18141d68c4c8d73))))) (q (q (q (q (w 0xd541718cbc9be3 0x37ce1568b7885c7 0x1c5a6fac71f17bd 0x1b40584df784e6) (w 0x118e231817c9bf3 0x141a6fdc2d31665 0x12242b447658eca 0x143420d850a8ad3)) (q (w 0x36666cc88488837 0x37f6458834511e5 0x37fe55183451961 0x38061b085d70ce5) (w 0x20e2701c53f0d11 0x6c45cf4e058362 0x21ec46c89789c0f 0x148c39b4e0991ee))) (q (q (w 0x5360a6869e9c17 0x5326f4cde90255 0x17641ec414b8296 0x36865948da0829b) (w 0x2d4a706c3a70fc5 0x149c4e04b53848e 0x51c20f850e9c1f 0x384e13a8d0c9c23)) (q (w 0x38564688e0f1069 0x1db270bc1fd193d 0x371e707819b1b8e 0x386620c8137170d) (w 0x386e4678ccb11a9 0x387646a8247124d 0x275629389d5177d 0x33e08580cf1979)))) (q (q (q (w 0x387e462809310a5 0x2c3a710c48d13a9 0x6dc4064e238336 0x2c43e4e25834e) (w 0x23ca713c011001e 0x3882714c81b09ee 0x12344b84e218126 0x17440e4898e9c57)) (q (w 0x17461578627052a 0x23524c7c8f91c4d 0xd5c0c14e2789ee 0x38b604287f68307) (w 0x2efa713ce27102d 0x12347144e2f8126 0x25bc718c56b0ada 0x6940da880c92df))) (q (q (w 0x1fb40d087e8836b 0x1f8c50a41b5836a 0x296454789e89c67 0xf2e26983ca9c6b) (w 0x13aa71bc02915a9 0x16dc2714e398b82 0x38ee228806a8b6f 0x31067138e231881)) (q (w 0x13a2711c07302fd 0x5243fb4b0d961a 0x63c0c580850ffa 0x308401985709c7b) (w 0xfb42744e3f9126 0x3c0058cc287db 0x29764b48a5c9987 0x24c70f814911c9)))))))))) (q (w 0x23ea720c18f0316 0x2122721c84315de 0x388647989011c42 0x2c02722c5c714b9) (w 0x1a242c5860709ae 0xe478d0e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,2434149150677748454006948261855266),(17,70427603630808318149271692),(23,68915671629080378624761991),(24,1720455),(37,1835103),(56,2213875027614258954266),(65,203963165310993),(78,6899906535768877908119),(83,113261375783055),(84,1504255607157899278),(86,616564261504849560192244039702),(100,2029358041783033077782),(101,64079857652130375701569672),(102,1103480875222524053),(103,7822248250200070234248),(113,12212194965348715659298),(115,98416425255046),(117,64383048328715367900954771),(156,8966135548799832473746),(165,122407096840672632358789126),(166,9187528012779088347305),(174,914332989407846546),(176,119859250954395),(177,1026944424327389391),(181,133605830647955),(182,212523165492200682788326650029407069528578917757329434),(183,136351656902713),(193,16711606453),(196,133605831172274),(215,8966135553747634798738),(218,83572548182049),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(248,194621209362531),(255,2089335797133173826439968242941962),(257,10846928735012546469894),(258,2069053383298060412922936460328966),(259,747804643539490373091471999016),(261,788223404620783751),(267,8560329705973257543854),(268,1035923583082487942),(276,16616688737389691836617105506075492358),(280,128108541313191),(282,62870562861605474578579596),(285,16712106153),(294,10994520702001000833034),(295,10994736874783114616842),(296,10994736881380184383498),(303,584378731273516571565011337371),(304,1053937981860438154),(305,1053944578930204810),(311,94018647244934),(325,8929066404873044705419),(346,1441182669835862033),(352,11879694480),(353,6288294749438710112992674367979542),(355,16616688732438838669006218255830958086),(359,1040432681274695830),(360,32340979549718945017839630),(364,14757656497436332810258),(365,11289920813158069854226),(366,282270278373146871828672757766),(369,133602945179801),(371,1121529911972421813),(376,837769598330101906),(377,1089971177462849682),(378,1089973376486105234),(384,8043600130098720235574),(387,126034796609696959604080660),(390,15705358563),(391,1103483076057931942),(407,194070782279728),(425,614054529363309102598229131288),(450,6936818046012461760659),(484,16309305557),(485,511804786795851901293456663641920941654082),(496,1468216364308684806),(497,1468229558448218118),(502,15503843478),(504,136904768413877),(525,470969905499491962500187657180306317983750),(528,12175256455500821782538),(529,12175328513094859710474),(530,31435650401717404901310481),(535,1441184319573041169),(549,1445681871819456526),(561,39216688545572550453213186462837874828),(571,115462748365003),(574,18136064235226508149735438),(596,1013422079767593006),(600,1522266157712302098),(601,34458075586179676921987090),(608,1094495670428213395),(616,123615100291544634567647238),(622,3837359667078278545440),(623,9003002017000365203609),(637,16308682899),(639,1666466560019677234),(640,4464548966684518973472),(650,66800641758581733673107611),(660,123314123386407213708361757),(663,121506236194840),(664,9187577527084074205336),(669,1090000317138444475),(673,1026944420837302417),(675,1026944424931295389),(680,827018907908573373639843987526),(689,9187523510829667917998),(692,106389936675054052161740873),(696,599232499111764944048062873734),(705,194620672491619),(706,9150675060325239652524),(707,16242262243),(709,1117027414004367540),(710,16242229475),(711,1859759),(731,15638257874),(742,13208413748962376736809),(743,194067560792096),(744,33617905235849360112215789739138456818297665044486),(745,13282196222757367775272),(749,128108541313192),(752,129207381745837),(754,6752269527285920612497),(761,130305953980587),(768,269902968788200383292715319340),(772,130307833036972),(796,9187573052623585460403),(805,113652751966364216383176756),(806,1675405039931916340),(809,616567590515533094590562795707),(811,133605830877365),(815,837771247731761298),(818,13577348622738778431536),(819,206716307021912),(821,133604555956371),(839,3473502),(840,14351864145614343323654),(841,1053944579265749130),(842,14499438098204019736582),(843,297135835857880420980431011864),(844,14647012050793696149510),(845,14315123789751604543522),(846,2312442300355490579888528234397714),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,166029410254886),(851,833265998635532440),(852,225319595993939682890541670414),(853,3547451),(854,1121530463070748872),(855,3186959),(857,1094477525197996179),(858,9003020034147788226716),(859,14499591230488700059682),(860,14462490561363849658374),(862,3449113),(863,13651113095330943262802),(864,3514653),(865,3383583),(869,14315123807345938333762),(870,3547423),(871,14647165183078376472610),(872,14794739135668052885538),(873,14499591248083033849922),(874,3539038),(875,503637843795665278203456558679590902759458),(876,16712097976),(877,10884029392041627942946),(880,3186987),(881,61146942240142593863819813062277922882),(884,1445681871819456550),(886,544759813427198308464242081834),(887,423364206314962958),(888,936862535235256395),(889,3547439),(890,282280554095039643588122443794),(893,3187015),(894,66195588431349276979888263),(896,423369154989801494),(898,1292563883072208918),(899,3547447),(900,1026942225236975816),(901,3383611),(902,11031603344631304355874),(903,30226244894692669781499910),(906,1878064824006098994),(907,247606446115881701997610811420),(909,3350845),(910,80273610948675),(912,423364756406353958),(916,3547457),(917,53332488683545),(918,2028448957264014187361744988487686),(919,11437499272096421175334),(920,14647165200672710262850),(921,15503868105),(922,14942313105852063088706),(923,15052993570294320398402),(924,3318091),(926,3318099),(928,262473514573395310948597170186),(929,80273610948638),(930,1441182120482701337),(931,1035908187906162790),(933,3383631),(934,2842959),(936,136903963140277),(937,3514703),(939,12433555911827564068930),(940,8265136760399987286172),(942,1089951383434608754),(943,13289054361),(944,112443752355270242096283730),(946,11843233084270147420234),(947,2842911),(949,3514715),(951,247616118703174372530829410332),(953,1116972981198831736),(957,3984965147614998290464),(958,1053922586415644778),(960,136355885244595),(963,29922832695026112912244742),(964,15638012054),(965,3449191),(966,123617129618052972596756514),(968,14765433011),(971,1058470171944526011),(972,1121530460318908568),(973,1612371136950886438),(974,1612371138091737126),(975,3481963),(977,423371354281426970),(981,8965964399367460831366),(983,1103503417291391130),(985,3023169),(986,12013715603),(987,1099011914909311159),(989,120410080518298),(990,3416435),(991,8486511180284925698087),(992,8412728729037641613469),(998,123709018448075),(1000,36573806509522561362239505),(1001,837771247530205330),(1002,14094327955),(1003,31435650401717407048925216),(1004,113652604392412726487212093),(1005,53332488683599),(1006,7637699726526800527495),(1007,3407966),(1008,3440734),(1009,1026919683100868776),(1010,3506270),(1011,1441184320109936669),(1016,11806461175166765604889),(1017,136905574113481),(1032,684627416971264024),(1048,15101288656),(1062,2842718),(1063,104575551798932480008347677),(1076,720660062952120456),(1077,74962330098709956113629384),(1079,819735405792378934),(1081,837749804301860922),(1082,481935743771099215),(1084,927821796849270862),(1086,981864992377716826),(1088,120960037912749),(1089,7822338331537795268742),(1091,125359426765000),(1093,13761721467540317995042),(1095,1053937981860438171),(1097,1035943925054292115),(1099,232760536037143348928926007322),(1103,14094557385),(1104,133605361311945),(1105,931005871208383140415272714336),(1106,13892763783),(1107,2150183023526277184971203076702218),(1173,16309248198),(1174,1008901983707070513),(1175,1639370194860736556),(1176,11678122033),(1177,8929070911221921120426),(1178,1504255607157899334),(1179,196819561537603),(1180,196819561537571),(1181,136349106503729),(1182,56825896802486888877424785),(1183,3383655),(1184,2629919),(1185,11843233051280771596310),(1186,1117019166458323040),(1187,9150621011629736509529),(1188,8486186887577254764633),(1189,1612416766616289350),(1190,10551947470165694996502),(1191,86447346669393527331102742),(1192,1666430276136091730),(1193,157783677075488),(1194,3449209),(1195,4464575984981600755744),(1196,100615380688935),(1197,8264979067335235330075),(1198,3383599),(1199,1585320401054597151),(1200,12322848430735546228806),(1201,8486484160886587252763),(1202,29319698112917294823981078),(1203,240188780772681436889826451478),(1204,3383390),(1205,136905506611381),(1206,436900847076180000),(1207,74961001559265853150298144),(1208,436900846807679008),(1209,1035907085978312785),(1210,79171347423262),(1211,133606032556210),(1212,2028448957264014187371642338213922),(1213,3481959),(1214,4243233078744483151910),(1215,69519986937908557633470598),(1216,3088478),(1217,1058466873409683663),(1218,100615380738099),(1219,133605428519114),(1220,11179150264627227738126),(1221,57180913532976),(1222,1026937277300465809),(1223,981883686357368922),(1224,11142297321521979711530),(1225,269902968788123804504984715298),(1226,8929205975224974860378),(1227,175925618925600),(1228,3468343687822224605201),(1229,1292559484488859662),(1230,96722109052197495193927712),(1231,13288808583),(1232,10551947470165694996494),(1233,10551974509357457203214),(1234,584376614952216345828366868619),(1235,13577587343758350671952),(1236,13651113095330943262770),(1237,11142315338119512449038),(1238,91280762353385084899541006),(1239,15033565217),(1240,124523823969273488976773152),(1241,1094477525801844870),(1242,1396182408629731366),(1243,14027399318),(1244,8633918497494601515146),(1245,16375980203),(1246,2629947),(1247,1891538234929102862),(1248,104576031414278396255133725),(1249,28411970586423007132172302),(1250,102816283861146),(1251,3514721),(1252,2892097),(1253,29319919527915765092450336),(1254,3481935),(1255,481935193277063182),(1256,232756908816962640674497576974),(1257,3449143),(1258,240188780735792444095630385166),(1259,3383643),(1260,2892123),(1261,57128644878783260614418486),(1262,3416379),(1263,1008910230916694074),(1264,1008886590141939808),(1265,1121529913046163639),(1266,810742502202212376),(1267,125359426756768),(1268,423355959239458838),(1269,120960977551387),(1270,125359426871496),(1271,120410416455834),(1272,3481903),(1273,2213825487468333629454),(1274,15369453724),(1275,1396217593001721878),(1276,3383607),(1277,1121529913650462902),(1278,1876188),(1279,2547999),(1280,846779546028163211),(1281,3800452647788931833870),(1282,125359158419656),(1283,3514655),(1284,1117015865104793657),(1285,1876156),(1286,1589797059895279630),(1287,29319919527920163138961440),(1288,14698070163),(1289,824241204979908742),(1290,136905506963634),(1291,2892111),(1292,3416411),(1293,16712098024),(1294,2744607),(1295,113261375381550),(1296,990912328639307915),(1297,51681073430560),(1298,1035930179346415677),(1299,1089973374874959933),(1300,136354072559711),(1301,1612355193964904486),(1302,136353267253343),(1303,28411823012470417455759374),(1304,123709353623702),(1305,113259361722383),(1306,1053905541636317214),(1307,1089999759597133854),(1308,8634085096041432768608),(1309,13825851438),(1310,1657381842778980369),(1311,8265123215508995563547),(1312,16309330130),(1313,232747236229651964539936358414),(1314,14295441555),(1315,1035930179346415643),(1316,423355959239426062),(1317,16711983288),(1318,842274297670213779),(1319,3481969),(1320,423369154452783121),(1321,3449203),(1322,6494024117452704669832),(1323,8486484158686758821927),(1324,3468343696068628963350),(1325,7674750867052342616200),(1326,544992735825428536),(1327,102816753819802),(1328,226503422312480),(1329,1053958323832209555),(1330,2028404384168011861222355525255174),(1331,2170465435547780508135207559380998),(1332,127007687368839),(1333,11142315338119445266446),(1334,226503422246944),(1335,1117021357562339383),(1336,2213825487468602064910),(1337,1117025764334076084),(1338,136349642858551),(1339,28411823007966267938357262),(1340,9150422825756194070571),(1341,9003065073992889704652),(1342,14094090311),(1343,1013430326440575130),(1344,11621872155385632800794),(1345,1400683263504826418),(1346,1441218404903419936),(1347,1657381843986931729),(1348,4464598511226074816544),(1349,134156727894235),(1350,15839494261),(1351,927843788289327131),(1352,1585320401323024416),(1353,1026941125658230984),(1354,120410080764051),(1355,916185044975410292786373419106),(1356,3948026603128125538351),(1357,1008885487811026959),(1358,123707675877493),(1359,12617424989),(1360,990912328639144083),(1361,819754099772031030),(1362,163425616307353245215308726278),(1363,1089970077414260850),(1364,9150675061427435962580),(1365,11585073225236054728730),(1366,3416427),(1367,14765490285),(1368,837768498281513018),(1369,104576031423286146071412815),(1370,13893181590),(1371,133605361270938),(1372,1026944424931451080),(1373,11208409223),(1374,1914089222441615402),(1375,115462613680263),(1376,12802463769505168965646),(1377,136351858401432),(1378,13208332681419164295238),(1379,1090000867967975594),(1380,16711614569),(1381,16710967353),(1382,8486326530506415587462),(1383,226506643734576),(1384,16376365229),(1385,1042418959786412277014991396902),(1386,1094477526070509718),(1387,1094498968963268755),(1388,100617260679225),(1389,1094477526070542490),(1390,15839494205),(1391,136905573867689),(1392,12986944728738331623441),(1393,16309248150),(1394,129207314784410),(1395,133605831188693),(1396,134155519877308),(1397,6715398548333900587023),(1398,8154384215269987958920),(1399,240188780735828472892649349142),(1400,8634062630277010899082),(1401,851278746333962378),(1402,1094498968359362743),(1403,134702725243050),(1404,423388948615282714),(1405,51680804986912),(1406,2028466290842674116885172300431366),(1407,1053941280395296874),(1408,8634067138824709456076),(1409,100616656593031),(1410,123709354000541),(1411,7505387856700126030729720984199195),(1412,1269907),(1413,62871485144761566481203340),(1414,101715027345545),(1415,86441664356061815668711446),(1416,5756068777307792465944),(1417,1040446976536535187),(1418,124825169966949710556684362),(1419,262466865186225991416331493382),(1420,1657384043413250121),(1421,102815746965565),(1422,1657384043480358991),(1423,8966176068551893532811),(1424,106389936675054051289276448),(1425,1035925232752582790),(1426,133055739748507),(1427,13355924648406880313355),(1428,16711991509),(1429,122407096840658888262115334),(1430,3579078226248215167005),(1431,86441664338046867269173273),(1432,15101296721),(1433,423371354281492506),(1434,423370803921633306),(1435,126457931743432),(1436,130306826453197),(1437,1950088878576943126),(1438,136904768413865),(1439,1657384043010449455),(1440,544999333499224152),(1441,8486331036855090659496),(1442,1630361895557636173),(1443,15906644173),(1444,9187514501980273402056),(1445,1094495119531548811),(1446,1612355193965133894),(1447,950360688727310483),(1448,136905507045596),(1449,94904624852840169098043423),(1450,62870046267194771252543623),(1451,1058469622188753101),(1452,1612413468148555846),(1453,12765561280205473407007),(1454,1062974870412394684),(1455,269902968788159846498022473777),(1456,1058466873409495179),(1457,1441184319908610073),(1458,986403780672577675),(1459,2028404384168196360188290884845583),(1460,436900847076114464),(1461,202324166115376),(1462,3468402267056396263453),(1463,15503868111),(1464,3468343687822224572433),(1465,1094478076094898330),(1466,133605764063437),(1467,15101173963),(1468,544987235649716256),(1469,10551893412126692425745),(1470,522480785271013458),(1471,842273746773524627),(1472,846779546028187787),(1473,101167351906343),(1474,133605831123122),(1475,2914918847612801204241),(1476,175934276075552),(1477,102816485294234),(1478,1094478076094660755),(1479,202317387923473),(1480,120409073991837),(1481,66498779112442267255906444),(1482,8966108527751958323354),(1483,601707171482019217629267410998),(1484,238048294404128),(1485,990912328639324365),(1486,133055538430150),(1487,423370803787333661),(1488,9150404767373192331294),(1489,157783945576480),(1490,120960574472253),(1491,986391685037965469),(1492,134155184070813),(1493,1622039),(1494,1666466560019808338),(1495,9187532516379252588744),(1496,103366643761299),(1497,15503376519),(1498,102816619479187),(1499,423370804324204573),(1500,119858445148206),(1501,134155184078957),(1502,134156123865292),(1503,10551947455322220896270),(1504,12765822490634336559130),(1505,468418345470132256),(1506,1117025764334338260),(1507,827042477460491789297842208840),(1508,98967590600734),(1509,102816753819818),(1510,1089975025887764626),(1511,133056410894537),(1512,133055538389193),(1513,125359158263965),(1514,8929066404873380405418),(1515,9150648031032437604531),(1516,8929066404872709161106),(1517,1089999217559765193),(1518,7416311777694326096007),(1519,175933739171872),(1520,134156123603116),(1521,122105972343534686665277474),(1522,828762946549137542),(1523,1378133375638200343),(1524,134156123603115),(1525,134156727894099),(1526,111838108835827811588194388),(1527,13490110599),(1528,1842027226665984034),(1529,6775141880085588885621298107613254),(1530,62871706699349633019265160),(1531,1026937276964855943),(1532,240188780772685932243049463830),(1533,1396214294534086678),(1534,914333540640178315),(1535,1441182120080048145),(1536,1058449279075721355),(1537,226503153811488),(1538,120960977158291),(1539,133055538405577),(1540,1094477526137757862),(1541,679959),(1542,1666466566462398514),(1543,120960977158219),(1544,1117025763260506317),(1545,16308953235),(1546,202317119479825),(1547,1026942225773822109),(1548,2150183021712667094620374800023562),(1549,436900847076106272),(1550,13651113095329265180691),(1551,436900847076106269),(1552,8929061901822569136274),(1553,130307833036971),(1554,995348850271707168),(1555,15503646855),(1556,129207381631133),(1557,73450729886136376067539078),(1558,1121523313157791897),(1559,136904701304985),(1560,1896072624640639014),(1561,1026941125658214554),(1562,136904701305001),(1563,936862535503716487),(1564,833262149740863630),(1565,129754989502557),(1566,134156727500975),(1567,136904768422005),(1568,47524931347453296399949773378207080470),(1569,1103514961828012178),(1570,9150566928848098377817),(1571,100949253964441708053258310),(1572,100617260753031),(1573,1089990970349633682),(1574,136905507045564),(1575,8486321992267675230262),(1576,435806883542358030672054009992),(1577,102816485359786),(1578,115460935975058),(1579,6494042137350181625991),(1580,1026944424327389329),(1581,1657391190574424112),(1582,1657391190574424111),(1583,7416311777694326096017),(1584,12064621012759039246370),(1585,136905036882101),(1586,981843547941068830),(1587,916148777717380206680179359774),(1588,104576031423286146071388186),(1589,73148498570860252624437448),(1590,13355929156955920621615),(1591,133605830836371),(1592,289712427268387664956875931682),(1593,32342123247850964247633937),(1594,127555697836062),(1595,1099008064873668765),(1596,128106997809320),(1597,436900844592824345),(1598,684613670324084766),(1599,1089987120784113843),(1600,134704335896755),(1601,128108541395150),(1602,8929061902373466046630),(1603,792729752825061391),(1604,136903292166328),(1605,6936818041062713122950),(1606,927841585306673206),(1607,927841582420713487),(1608,156546506101205496428658877759851008876573),(1609,28723388447),(1610,14094033031),(1611,1582191371073917348503010435743750),(1612,1053963822531436699),(1613,73146875099735434166681735),(1614,18112759891526742782501747786997104674),(1615,13208386729564038815782),(1616,599232499111751435999570624679),(1617,1035941177415876742),(1618,824252750187544710),(1619,14462490573459618586630),(1620,1099011915244781735),(1621,1008919575893114961),(1622,100615447625752),(1623,1117025763930816617),(1624,1116991675178483832),(1625,13355924648408021327914),(1626,16443416726),(1627,1049431082355728518),(1628,1067447680156934282),(1629,846779546229465235),(1630,101167352135833),(1631,124806650757288),(1632,8412557571359201657000),(1633,1026919682631073959),(1634,8412526040113757872262),(1635,15705333935),(1636,16711852216),(1637,1693419988130259000),(1638,16309248135),(1639,123615100178952994481725446),(1640,1012654900665982928595003260938),(1641,990912328102273181),(1642,1058466323049701515),(1643,68915671624569631903293594),(1644,101167352037511),(1645,1094478076094898346),(1646,101167352135827),(1647,1094477526137757831),(1648,247613398103517356856889974818),(1649,85222285762590),(1650,133055739289750),(1651,74962440810702891814166700),(1652,136903225057464),(1653,102816686727315),(1654,79168125919262),(1655,2028374673607142817089751238328326),(1656,63475357844340111435972750),(1657,698140964632444958),(1658,120410617364555),(1659,69823878640316744065187990),(1660,111834271913060480336674846),(1661,15503015966),(1662,11437499272096421175318),(1663,1121521114201645228),(1664,102816485359770),(1665,423381800648753166),(1666,133605361016971),(1667,119856968753176),(1668,7637677211827869704331),(1669,846779546028318867),(1670,1026919682631098536),(1671,927840490828922958),(1672,8486430115490425069607),(1673,981870484633411611),(1674,708167594684214036332414230542),(1675,8486484121854260568154),(1676,8265123242997524987979),(1677,8633913996085943459883),(1678,1008905284121591904),(1679,85768014356507),(1680,13825204315),(1681,6862891406993494630427),(1682,126034464712438064106168349),(1683,1008885483583037465),(1684,225322920576877649162462814222),(1685,1035926881885814886),(1686,8080601732130087682126),(1687,9150620988537844391975),(1688,133605361328329),(1689,3367548648892260790728930442054176270729756678),(1690,111234605111670284833128492),(1691,8966176069101918019757),(1692,6124994650490130194503),(1693,175925887361056),(1694,1441184869798633497),(1695,94018513068170),(1696,1121498024188764299),(1697,8265069139324829949967),(1698,28411823007966817828388881),(1699,2040037),(1700,747786514375139103323181146126),(1701,101716705263788),(1702,1099011913835569335),(1703,124806113878154),(1704,1679897640080646178),(1705,747805852612901954708832616486),(1706,1040432681274515591),(1707,6863017558368784269427),(1708,10847144907794660253719),(1709,411078048925814595148352666896638757109794),(1710,1914089222441812010),(1711,117570471193471488694116358),(1712,53330340937759),(1713,123708950970513),(1714,792729753094307879),(1715,767576023550124882096065527823),(1716,117570471175457090184601610),(1717,963141229284199191599173033999),(1718,470969739345992489385703566724623493185554),(1719,2028481146123219314910669719347234),(1720,1026944424864284879),(1721,104575662488404121520398365),(1722,112443752355270242096021554),(1723,136905506914492),(1724,3579091738697773875229),(1725,16616688732437931716369072554770653190),(1726,1026944424327372960),(1727,262474119626695491017844785186),(1728,1121529913650503862),(1729,122406174417886809864421391),(1730,111234457600766989421617192),(1731,1089998668676251814),(1732,15839207605),(1733,1010270902122921203043815292947),(1734,103916131229862),(1735,86441553765684210439553055),(1736,73146875104243433854066857),(1737,75264672265580160560324774),(1738,120406858768459),(1739,123709823328401),(1740,1116992773615460380),(1741,247606446115877198397983440924),(1742,6789163011584847675537),(1743,117269494108169190139822114),(1744,9187514501979669201065),(1745,5756032695184325312527),(1746,113259362132049),(1747,1002758937318736161087940681743),(1748,136904030265528),(1749,86441664446142054620454934),(1750,51681073422368),(1751,16711590041),(1752,9187239741167089385617),(1753,68916815309192502525001883),(1754,1008910232930549856),(1755,163424406938721689829441093638),(1756,1116992772810154000),(1757,3984933619667954950176),(1758,6936682921528617173085),(1759,3579082724899838877728),(1760,539769967974524117407022727196),(1761,1441182670641168413),(1762,1053962165746786371),(1763,32342344752912628957028366),(1764,16712007737),(1765,3468397745861227175958),(1766,8043708243427744768027),(1767,100616455241785),(1768,792372905794208177751364730894),(1769,129357276573792385525563407),(1770,856683827105006567344938033178),(1771,136128068440738034159215693611858126782470),(1772,15827716260403152658446),(1773,3579091738697572548634),(1774,8117346603139205382289),(1775,119857237680263),(1776,68915671624570731414896779),(1777,119859250946183),(1778,6863008500583537827867),(1779,66498483964537087903039633),(1780,6789226070776395014294),(1781,136129065544313701107162930590431700123682),(1782,9150639005139001606187),(1783,1094503914618151085),(1784,1121529913650028701),(1785,544987235649708064),(1786,226511274049568),(1787,269901153960467280018316476444),(1788,62870046285209169762017416),(1789,4243174508307478405146),(1790,1117005969499996217),(1791,9150404814659709632569),(1792,1121530463137374361),(1793,129757070459037),(1794,927827291655487521),(1795,436900844861259805),(1796,539769061058762446553242501160),(1797,1010189298781447905144931418178),(1798,8412566580757546819752),(1799,104576031436796394391986205),(1800,104576031423285595711201291),(1801,1026919682966642856),(1802,7018293135022669957784852675117087),(1803,108203104088588605979025455),(1804,32342123337914710390710289),(1805,113648177664765879021682744),(1806,9150639005135377129515),(1807,927843781712404495),(1808,41210489944704436844367561700071964703),(1809,66497856833785376934101131),(1810,10201341985),(1811,9150422813660022513722),(1812,9150512885652569923662),(1813,436900846807670816),(1814,6862837345655286128655),(1815,86441553765677612363145245),(1816,871584748658466979382133751840),(1817,75264598415575460902961320),(1818,510087516991996268718086938646),(1819,8965959893569615552647),(1820,127007687237782),(1821,66800715464475091397607563),(1822,5801308944721869864786460504481814),(1823,599232500034174211926862971030),(1824,5801308950768048489361797980348438),(1825,38219726830378050854667429341607223318),(1826,544992186069614648),(1827,5030636815414906390441789127819437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563692,get4 s2563692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a65accb50b15 0x2d043e78493092a 0x171c4b4897112da 0x392609b88c68797) (w 0x742e84e4b906a 0x179608585e48ba3 0x2d2a543c5c7150d 0x171c4c54b4b886a)) (q (w 0x2d0c6508c849317 0x5140a085d0990b 0x125c524818d052a 0x281c0d28085055e) (w 0x1eb43798a870fca 0x10922e8c9690daa 0x253441d4425855e 0x160454b4ca1961e))) (q (q (w 0x26264c48292952f 0x3252726c43117c9 0x102c0234e4f8976 0x3262023c0af016a) (w 0x8f465b4c9988a2 0x32e61428cb8996f 0x311a066c3190199 0x154c6b94c478ab2)) (q (w 0x38462ad8e109ae7 0x2c8265dc0d51975 0x150453d4b218aaa 0x7e2c9801e94f7) (w 0x150a300c5950c01 0x23646e04e518376 0x35160d18d449b83 0x2fe20cbc1971c31)))) (q (q (q (w 0x15544b345578aae 0x76e0ed8d8492cf 0x2bba163c1cd058d 0x157452c4aef8aa6) (w 0x27562a989d494b3 0x340a28ac5150715 0x15744cc4bf98ab2 0x154e2a98c909333)) (q (w 0x31a22aac5550ad1 0x195453d45698ab2 0x2bbe0cd8aee94f7 0x97a4eac19b13a9) (w 0x156420d425f8c06 0x66e0cd85528837 0x9822a9ce4d0a39 0x31fc273427584ea))) (q (q (w 0x182c4834559866a 0x1464176815c98d3 0x10e263fc6410a36 0x1faa648cac70c1a) (w 0x2c44406419d833a 0x2c440ca819c9623 0x340e17481d4833b 0xa7a16cc00505b1)) (q (w 0xf6c5d54d85812e 0x1cfe39f83e09c33 0x394e2e585c912f1 0x1fa272ac1f712f1) (w 0x364272bc4f7092e 0x4d41bb4d9183ce 0x28c65188c589cb3 0x2c4a399c73307b1))))) (q (q (q (q (w 0x2d044304b13897e 0x26b44314e5b90ce 0x31fe2998c7e935b 0x31fa72ec2c516a5) (w 0x6a43f64c7f8976 0x6760ce8b11105a 0x6a61ed81f31455 0xf6c31989590b61)) (q (w 0x256627384e90956 0x149c54889d90ad1 0x344c42c49d9827e 0x16044ac4b119a3e) (w 0x39860868a109cbf 0x2044731c35112ad 0x8bc10c4e658e8e 0x399e0db8816845f))) (q (q (w 0x39a6174810d1599 0x3082735c10b1425 0x2182736c33901ba 0x159c0d38e6f9316) (w 0x177c2d54e71855a 0xba44bf8b7e9ce7 0xe2c1d38de092ff 0x82461c8c0896ff)) (q (w 0xe9c0ad805f1b66 0x96466d838f0746 0x12842404e7585d6 0x147c28e84e1140a) (w 0x375a73bc0990862 0x19142928495011e 0x25b44b88a4913d2 0xd646ce4dd79682)))) (q (q (q (w 0x2dfc12a8de09b3b 0x300412a858496ff 0xba416f82eb03aa 0x37861d4838b0712) (w 0x255c21283510fd1 0x10c447644258b8e 0x21841a88d449cf3 0x109621288251006)) (q (w 0x26c473dc6c3031d 0x39f6156848d0126 0x203c4108dd71051 0x202a6ebc81d1032) (w 0x375c57782eb138a 0x39f440d8e77103a 0x255c1a88823101a 0x36f273fc0f50092))) (q (q (w 0x15ac1d4806d01c2 0x1af44e38e43022e 0x23b439187271cee 0x21841a88e7d132e) (w 0x109473f8911104a 0x2eec62e40e181ea 0xe2c11f8720822f 0xcdc0f98dad0722)) (q (w 0x1af615689570676 0x1af4412835115f5 0x3992070c00101c2 0x407086bd9cd2) (w 0x202c577881c81c3 0x390c4304aef901a 0x2bbe577835112ae 0x202c40e819b1051)))))) (q (q (q (q (q (w 0x20844078819101a 0x23ec0cd89209777 0x237448788611086 0xd444ab8dbd910a) (w 0x2bbc07a8c2b1776 0x1af4000815302b6 0x16aa070c00101c2 0x23c2c084930e1e)) (q (w 0x292441389b10f16 0xea460089690fc2 0x20841568bbb1052 0x36b235ec80d1cfa) (w 0xbac1c4870f8722 0x13cc27684f70d7a 0x21473d46bd81ea 0xab472b87e91362))) (q (q (w 0x39dc35e4aef89ee 0x2bbc73e8e291046 0x1af607a84f7101a 0x336c361839114d9) (w 0x56c032818b1776 0x203435e812f02a6 0x1af627b82ad01ea 0x13541c58c230d15)) (q (w 0x2eec26183a91802 0x27bc1ec4a6d9896 0x1d2c4d84c4b87ca 0x38a4246809308e6) (w 0x203453684b51896 0x139c27b8823055a 0x2eea536c4e907b6 0x1e04536815302b6)))) (q (q (q (w 0x1af461584e7159a 0x251c4a48e691022 0x42af80e109ee 0x2e0c39040e19c4a) (w 0x74a35ec38b047e 0x25261c5838905d2 0x1eb43218521022d 0xe444b48b4112da)) (q (w 0x1af419d8afa822f 0x4085870f055a 0x373c4cb46bd81c2 0x36740e3470f83e6) (w 0x284a0e3c3591bd2 0x2a22536c10b1cd2 0x71c2fd82191b9e 0x2c943c084d90d16))) (q (q (w 0x2b34273837f0986 0x56c0858c2b1b7a 0x42af800d02a6 0x38607086bd14da) (w 0x69c0d88de11059 0x54c41641c781c2 0x20b40a787428d7b 0x6c40d381c70d7a)) (q (w 0x1ba41de40e181c2 0x208440c83ca838f 0x203235ec95706a2 0x1af41a886291bae) (w 0x372c47d46e992ae 0x2032536c8cf10c2 0x13dc7138c451b96 0x206a374ca6d0dd2))))) (q (q (q (q (w 0x208c4068e771cfa 0x3d4212895706a2 0x39f473b8e2895f7 0x13dc411880d15de) (w 0x39f44764aef81ea 0x2bec48888611cee 0x43748aef084a 0x109607a804901c2)) (q (w 0x239208bc1171b59 0x1092577c8c51b96 0x25a44d844258216 0x1a8424a8e0a95f7) (w 0x13dc07b856f0ad6 0x1b46ee82349707 0x18a42b84bbb8376 0x1af600086bd1b3b))) (q (q (w 0x12ac4d8876b1ba9 0x139c0a489690fca 0x13dc7138c45101a 0x1af600082ad0d7a) (w 0x271c4af84931705 0xd4407c89970e4e 0x251c412886111f6 0x1af444288dd121e)) (q (w 0x34000855f0dd2 0x165464e46bd8092 0x24dc49c834f0696 0x1e2c4cb8c5d0926) (w 0x36b438f87ad1362 0x171c15689690fc2 0x45e08b84ed09e6 0x120c47680991775)))) (q (q (q (w 0x25c471588030a42 0x237400085d112da 0x10c5e98ddc8ba3 0x1b4374c0b1046a) (w 0x120c4b980990376 0x17444214bbb9222 0x174600082ad165a 0x247c3b58dd305a1)) (q (w 0x2eec306850b144a 0x2bea168c8cf0ac2 0xb444764afb855a 0x139c2558afb091a) (w 0x218447d81490ba2 0xab435e8117119e 0x38421280010636 0x13a425d8e3e85a3))) (q (q (w 0x289450745d189ce 0x2bea35ec5210a7e 0x17441684a0f891a 0xf62168c0e1084a) (w 0x128424e8bd31726 0x109603680990dd2 0x109442b848d1cdd 0x38944d7882d10be)) (q (w 0x64c15681b1034e 0xb46000855f05a2 0x23c0458b831b6d 0x376c3ba8a071342) (w 0x5246e589690fca 0x1ba60858a108ba3 0x48e07481bb0245 0x2182508c1170001))))))) (q (q (q (q (q (q (w 0x2374442831b0ba2 0x23ec05d88cf121e 0x2cb65128dac8ba3 0x5ec1a881bb1049) (w 0xe445128973132e 0x25a46d689710e3e 0xab435e851b01a2 0x1af437489468d7b)) (q (w 0x28443a3855f0ba2 0x174600082d101c2 0x37740bd83ab0021 0x3a4020804317a6) (w 0x217c41681030246 0xcec3a18e25135e 0x171c0c9855f14ba 0x69c430898b0ace))) (q (q (w 0xb4415685d10362 0x177c37141238002 0x143c28585610c42 0xb4627984ed0b8e) (w 0x9f40218bd30d15 0x17ec05a80b1046a 0x1eb44c58c5b0906 0x2f8c4cb45d192d2)) (q (w 0xe4c29184950e6a 0x25c46ed871f072a 0x23ec4b48dad12da 0x243c46e8885025e) (w 0x40918117119e 0x55459645df81c2 0x38409181170bbe 0x2a0447d45df8002)))) (q (q (q (w 0xb143c08a8b06f6 0x247c5668571048e 0x23b4255860d061a 0x42c246856109ce) (w 0x233c2ef894715f6 0x4bc000855f022e 0xdee00680e10246 0x8be591822f0165)) (q (w 0x1d1c06c80d31599 0xdec0008123022e 0x34c085881081b3 0x396c32185d0822f) (w 0x26bc0b0886110be 0x4156855f1c4a 0x38406c81a70326 0xdee091805f00b2))) (q (q (w 0x20b22e8ce710001 0x69c0d8837b02aa 0xdee09180d90ba2 0x143428584cb0e81) (w 0x20b40a888588bbf 0x91412385df0e86 0x124c24a876b0f46 0x1f941d98565091a)) (q (w 0x217472d8e451316 0x17441bd886110a6 0x6c400082ad025e 0x38409180d9034e) (w 0x3860dd842481b3 0x1f404b8a490fd9 0x48e07a8331053e 0x7cc1048a2b1a55))))) (q (q (q (q (w 0xcec274833707b6 0x1c7c3c581230776 0x25a43f082a10572 0xe8c1d382591446) (w 0x9641c5838f0722 0x148c35786ca8247 0x25b45708095092a 0x25a43ba8e2b12e2)) (q (w 0x288c1398c5a848b 0x134c39b8bf10d46 0x39145a0834f0696 0x1eb42e389371272) (w 0x1f3c33387e10f16 0x5c536437b92d2 0x218447d89a1048a 0x12541bd88dd119e))) (q (q (w 0x25c44b686670926 0x1f9450389690f9e 0x42c620880c848b 0x2534622442581ea) (w 0x3d4085880d1c4e 0xc146a8864a8acb 0xcec33483bb077e 0x164461083370c52)) (q (w 0x24e45158b4d03e6 0xe4c1bb45d18b8e 0x1a444d880bf17e2 0x142c36587370ac2) (w 0x26840a480171bb6 0x233c43088fb14da 0x174444288dd121e 0x139c27484ab07b6)))) (q (q (q (w 0x13dc27684f30aca 0x1c7c024800d048a 0x1dac50389690f9e 0x1e2c36a86ab0fca) (w 0x39e428e42458fc2 0x124c24a852106f6 0x1596715897112da 0x209c4148581160d)) (q (w 0x104421a84ab0976 0x14fc4f4851d0a36 0x42c212880d1c4e 0x2ab43f28a0701ea) (w 0x1742212c7df0f7a 0x3421284e907b6 0x1e2c4b487cf0e3e 0x24d2212c4f70fc2))) (q (q (w 0x312c4768a911b2a 0x139c27484b507b6 0x109448889470216 0x1dd43a982450aca) (w 0xa242af89690fca 0x1742091c0d90246 0x1f8438f87cf0f16 0x12541bd442592d2)) (q (w 0xdee4b8896d0926 0x159607a89e91959 0x183c56a899511f9 0x2d340f9859105a2) (w 0x13a425583db1456 0xdec27b856509ce 0x1eb43b5878b126e 0x171c4b487e50fc2)))))) (q (q (q (q (q (w 0x174630a88ec85a3 0x149c5b485df891a 0x56c168884311f6 0x1092168c12f02a6) (w 0x13dc2b284e907b6 0x1e346b0442586f6 0xac44218a250a52 0x2da44d88155056e)) (q (w 0x23744428969048a 0x4bc2128861121e 0x177c4b884f3001a 0x36414482d1084a) (w 0x48e091812f001a 0x2f92122c4b70c7d 0xe441dd833b19d6 0xb464b4871f1292))) (q (q (w 0x139c27481a91cd9 0x20420d4c10d1826 0x13dc0d484259cd6 0x6a63f0878b06f6) (w 0x200a2e8ce2b0ba1 0x210c15c8391127a 0x35cc1df83bb1a56 0x1c7c3b5833b06aa)) (q (w 0x1f941048cdd11f6 0x34406e84bd12d2 0x304c2738e6d0956 0x233c2e889470216) (w 0x157c16881a90e8e 0xd9a0d4c12301b2 0x2f940ef81e30226 0x45c50942d1884a)))) (q (q (q (w 0x2c243a3837b09ee 0x20b208bc1a90246 0x215a091c1b1034e 0x14fc28d41a9834e) (w 0x42c0f9879a86ab 0x26dc1f9437b9c4a 0x189c15080b50c2a 0xcec722856709d2)) (q (w 0x1e2c085837b066e 0x171c4b487e10f5a 0x48c03680971c4a 0x10962af8193135e) (w 0x10942e8c1a710c1 0x177e0d38742884b 0xea44a44425884a 0x139c6098e6c8c7f))) (q (q (w 0x171c3f0878b06f6 0x18fc2e88e250206 0x364212800d0246 0x54c0914103822e) (w 0xecc599885286f7 0xcec65e82c5034e 0x35942d744259c4a 0x13a431383db0542)) (q (w 0x42c2128e450ace 0x25a43f087ad0f16 0xdec2e88e250b8e 0xdee097805f00ca) (w 0x40c1bd8b090bbd 0x1a4206cc11701b2 0x10c0584103817e 0x33ac1c88b88822f))))) (q (q (q (q (w 0x35d42ff888a86f7 0x24a449385810bd2 0xb14175823f04ba 0x265c1c4838b05fe) (w 0x1c7c55687bd0722 0x22444b487df1b5a 0x24745bf821b1236 0x1dca212c8ab1246)) (q (w 0x37aa212c4251cd2 0x2da426685cb0b92 0x1dd424b8ae10c4e 0x34ca2b3c9690f5a) (w 0x20ac07b834d03fe 0x24c04788f301c2 0x2244433894f1342 0xab448e891b11c6))) (q (q (w 0xe4c1ca80491156 0x159c404890111aa 0x246c47188911202 0x1b5437987e5140e) (w 0x21246d68393072a 0x265c15688d51c0e 0x38645589690e3e 0x24d42f685a90e41)) (q (w 0x10d447989271bda 0x14fc28e84110862 0x1d4c556884901c2 0xab43f287df1c0e) (w 0x109449188d51156 0x29e469a40e181b2 0x1e9c0ee82910b96 0x376c0458d8303fe)))) (q (q (q (w 0x224443381491342 0x1eb405d891b11c6 0x1bcc3f28a0712d2 0x36b41c983950daa) (w 0x159e45582ad11aa 0x159c480853f1809 0x22ac1568e071092 0x1094070877311aa)) (q (w 0x23ca070c0d91246 0x8245bf44258c2a 0xae44048097053e 0xe2c1c88a230542) (w 0x38412c80d9123a 0x1c7c1bd89488acf 0x3642b3877312d2 0x131c17c8ce086f7))) (q (q (w 0x25b46ed8b33092a 0x4fc6bc8d730776 0x1c7c1cb85271c0e 0x131e3f2876b12d2) (w 0x189c08a85cb06a5 0x1eb43ba849715c2 0x1044060850e86a7 0x1b4358806b0d32)) (q (w 0x8fc1a98809012a 0x5c19a82c5166a 0x253c0a489a101ea 0xc6c23280a110ce) (w 0x281c02480e10512 0x131c42487e50ed6 0x2244471891b1202 0xcec5118393072a)))))))) (q (q (q (q (q (q (q (w 0x248c4b4871f077e 0x25606c837b11aa 0x189c29285231ca5 0x254479848d1522) (w 0x224451183950726 0x1eb43ba891b11c6 0xdec46a892312d2 0x2ca04ac0d91202)) (q (w 0x13a41f989b7080e 0x1b44a780f50c2a 0xa8415c8809012e 0x24042638849012a) (w 0x38448d88e31122 0xdec46a87e5140e 0x1854070409581b2 0x249c54b892881c3))) (q (q (w 0x147428d84350976 0x3844798a910a42 0x1dd455687bd012a 0x36449189690fbe) (w 0x38606084b2812b 0x394a1a9c1c5008d 0xef431383950726 0x1b0c38f86c9149e)) (q (w 0x13d45b18ce08acf 0x2d420183f28b53 0x20ac08581bb09d2 0xae4404806d0b52) (w 0x1b0c38f85670542 0x248c48d88e31122 0x21222d4c8f3091a 0xbb456b463f8a7e)))) (q (q (q (w 0x1f943b58bc08ccf 0x143c2c08b168d17 0x139c49484ab12b2 0x1e2c4d080171826) (w 0x376c503876b0f7a 0x1f943ef87e11b96 0x52408680bb1122 0x13ac1f28c328d33)) (q (w 0x219c34c8901097a 0x1a66086891d08ca 0x15441fa809115f9 0xf6c1f9886708e6) (w 0x12e42668901173a 0x12347158a91097a 0x1d4c34c88f309ce 0x304c4b487e50eea))) (q (q (w 0x2543b980bb021a 0x22442af837b11aa 0x25606c89231236 0x27a41bdc0f50d15) (w 0x212448085270aa3 0x3640a9815b10ce 0x219a345c095025e 0x240404a812f0aa2)) (q (w 0x397c493469981b2 0x1e2c3ef87bd1252 0x23546e580f50fc2 0x1abc30785708d5f) (w 0x344918dcb01ea 0x2404433868b11aa 0xe4c72a46af81b2 0x374c24a8291072a))))) (q (q (q (q (w 0x1b24503856713e2 0x1c3c14846b1855a 0x1c4438589f10e3e 0xab456682c516a6) (w 0x34a4358894f01ea 0x22444558ded055a 0x4bc491891b11c6 0x219c292852311aa)) (q (w 0x1a2c4808699124e 0x311a358c0d9012a 0x12ac1ed850f0e9a 0x253c07a84e709d2) (w 0x246c47188910ace 0x240420c848d11aa 0x253c2d489648d7b 0x23cc246886711aa))) (q (q (w 0xcd40dd8b0c8b53 0x26dc3c080b50166 0xf642d480f509ce 0xeb414386870c0e) (w 0xa8414f82091962 0x10645c388090d7a 0xf24358861511e6 0x247418689270cae)) (q (w 0x17c02c812f1246 0x148c290868b00ca 0x149c42488670a4a 0x240434c86af012a) (w 0x159c6c745a981b2 0xab430688f3091a 0x235448d88e31122 0x22aa2b3c8671202)))) (q (q (q (w 0x14942d485670c1e 0x248c48086990a46 0x26122b3c0d90d16 0x27a46b08b3301ea) (w 0x2354424839710ce 0x364345856702aa 0x1dca2b3c095025e 0x36404a85671612)) (q (w 0x159e0d38866812b 0x328a04ac0d9012a 0x36627384c3079e 0x7360e681cf0c65) (w 0x218a15ac34f0569 0x139a2d4c85710ea 0x1a66086868b9126 0x33a357ca011291))) (q (q (w 0x3745a746b18086 0x15c644985708d7b 0x3582374c4070251 0x15a442b470f8676) (w 0x12ec1aa471190c6 0x1d362c08cb28e83 0xdda3c6c1a710bd 0x1c9c38983bb130a)) (q (w 0xf645a38b5c8e27 0x24610479b8096 0x1e9c1bf83388f4f 0xfac2ba8d470f36) (w 0x13a428984b50066 0x12c08784e7199a 0x2b545a484c28a27 0x351c01983eb1bc6)))))) (q (q (q (q (q (w 0x144c08784e709d2 0x29fa289c009184e 0x12d41f583d916ee 0x43c27384e91a8e) (w 0x2392289c5130096 0x1e9e69088590aba 0xfbe08784e907de 0x43c45245138a26)) (q (w 0x217c2ae88ea9117 0x13a425a8bf69127 0x157447649118062 0x2d1c5e2493d90c2) (w 0x27f448883d31293 0x43c289804b0a66 0x157440d4513999a 0x156c4304959901a))) (q (q (w 0x144c1f7496591f6 0x217c2ad88f887df 0x43c45286168a27 0x261612c838e92e7) (w 0x39344cac5330a31 0x199c1f7804b065a 0x12ec27384bb0c82 0x1d0c2ae88789403)) (q (w 0x29b6299851a9423 0x31fa53fc4bb0096 0x28045088a7f02aa 0xfbc025866715ea) (w 0x10d44ca46678976 0xc341f78c1303ae 0x199e25d804b0cce 0x26563a1855b10f9)))) (q (q (q (w 0xd9c6a582390165 0x70c11783331586 0x1202117c06300ba 0x15d42a4822f1a12) (w 0x12c50a865713ce 0x4344ca87a70216 0x58c2cf83ef0cce 0x19045c2859f09c2)) (q (w 0x199c3d3804b0c7a 0x27f46b8422f861a 0x29fe1e4804b1403 0x24fc24c89370ead) (w 0x13c438f85950892 0x255c4cb8a891786 0x70c1a882ad0156 0x27b41fa89e70326))) (q (q (w 0x171c53f85490a5e 0x2ee419686d91452 0x183430a830d045e 0x11944b2810b0abe) (w 0x12c33385130f4e 0x8be32a82448157 0x9162e383511785 0x12a24cc6510d59)) (q (w 0x2ad428984f1910e 0x5fa297c6670156 0x12dc273465181e2 0x144c29781630cab) (w 0x2ae02586670156 0xc32297c2ed18dd 0x2ac3d347578c1a 0x26dc65140ab8cce))))) (q (q (q (q (w 0x221e17489b88ccf 0x78c085836717c9 0xfbc50983ef03be 0x78c5948d7083c7) (w 0x14cc4fe83ef1422 0x1a2a0f1ce610096 0x26543d3810d0c2a 0x35c20f1c3ef03c6)) (q (w 0x1a2e0258519096a 0x12d423bc4770a31 0x10c4345495782c6 0x1a2e025853313fa) (w 0x18240f582831c8d 0x14cc58084b5178a 0x15d460889958096 0x388a53fc04b0a66))) (q (q (w 0x3c40078155075a 0x341f88b3d0386 0x14740aa81c29503 0x2a042048baf085a) (w 0x2ca42ba857718b2 0x14cc4fe810b14fe 0x2ac0f1868b0096 0x2a2605981c294ff)) (q (w 0x15d24a4c9491329 0x14cc3458a7f0cce 0x199e0f183ef0096 0x23c253fc42d0a31) (w 0x15744774a978aba 0x2a5c4324ad790c6 0x15dc62c81c2952f 0x183c2b8810b0aea)))) (q (q (q (w 0x146428e84b502aa 0xfbc025853316c2 0x1a2c44984350156 0xef20f1c1e30cce) (w 0x341c394810b174a 0x24c44d382450f72 0x64c24184a302c6 0x144c4b289e70aea)) (q (w 0x28a402587a70c2a 0x2f4428989ed03c6 0x12c05581e30f4e 0x15c626c8124848b) (w 0x12c594816309e1 0x1e9c5e88513048a 0x1472055c0ab03c6 0x12a0f1c42d02b6))) (q (q (w 0x12c29982458aea 0x10141f944f18f4e 0x1a2e30880aa8ccf 0x28444d3c4bd1541) (w 0x14cc0254aa183c6 0x23142ae885295f7 0x29fe53f8b009613 0x1fb2278c68b09e1)) (q (w 0x1462586c7fb0aba 0x2a0258bcb01086a 0x17142fd8aa9185e 0xabc24186270c4a) (w 0x29fc25a8c59161a 0x224c3058e611422 0x184c50f83ef09e2 0x2a0605587a70096))))))) (q (q (q (q (q (q (w 0x56c4ca8c3516fd 0x1bcc4d58b0903c6 0x28cc1578a810f72 0x29fc25a8c59161a) (w 0x224c2788e611422 0x287c3058ad707de 0x2ac3d3804b0c26 0x2842055c04b0aee)) (q (w 0x146c28c80671cc2 0xfbc3d380ab0976 0x1a2c02587a70a66 0x21442ae88b08157) (w 0x2e6c58041e38156 0x13c64a4804a87df 0xe443de84ff15d1 0xabc4d5847d0dd6))) (q (q (w 0x2c3402582471466 0x2aaa23ec1e305a6 0x1e6c28e8391025e 0x33f227fc3cd089e) (w 0x26dc67480f50676 0x1c1c35584ff07b2 0x24f42c086330f86 0x13c423e8a3b0c26)) (q (w 0x2b5c0f18a9705a6 0xfbc25a8c590956 0x11f644982450096 0x2a8428e86fd1765) (w 0x13fe0258577089e 0xfa4204821719d1 0x316430984ff07b2 0x4a210bc04b1126)))) (q (q (q (w 0x2c0848361007a 0xea41d380cd0386 0x2a843cd86ad0a3a 0x15dc62c83cd089e) (w 0x1d440258893048a 0x190c04186be807b 0x102467486710676 0x85c49e803d07b2)) (q (w 0x2c242bb84f10326 0x161c56b8a9708fa 0x12d462c8b0d0956 0x12c122889307de) (w 0x2c5c0698a10807b 0xc42738b570a36 0x8fc56340838096 0x12c2278b470dda))) (q (q (w 0x11f61a281e2842f 0x171c32381cf1afd 0x18cc11282b30b26 0x1ef431286210c62) (w 0x33f438186ff149e 0x11f42fd89b701ea 0x120c5168bc510d6 0x224c62c8b0d0bba)) (q (w 0x2a5c0f182d30096 0x2d1c54682168567 0x190c54142178096 0x3d4338833b19fa) (w 0xf644db840919d2 0x2a5c16982b3042e 0x20c25a84ab03c6 0x85e01e8893048a))))) (q (q (q (q (w 0x24f415781fd0191 0x183c3058959143e 0x284448880f50212 0x85c5848b610a76) (w 0x12f425a8c59161a 0xf42bb80830326 0x78c449804b048a 0x9144fe8956807b)) (q (w 0x22ca01ec04b007a 0x32605588510ab6 0x135c27141e3868a 0x126c0b1847b177a) (w 0x12c28987a7048a 0xf43d3860d007a 0x12c1f78574807b 0x15d210bc03d0976))) (q (q (w 0xf425d821708ee 0x17fc4bc42178096 0x126c53d81628567 0x12ec4c1808287df) (w 0x912041c217007a 0x144c3d3804b07de 0x1e9c306803d0106 0x20e57d803d8106)) (q (w 0xca44fc871f132d 0x290445083d8842f 0xf944f642458976 0xf428989ec88ef) (w 0x85a23ec0830096 0x279c07a819303c6 0x2ee40fe89ed156a 0x12c308861512ca)))) (q (q (q (w 0x32428987a7007a 0x1b62064c0831452 0x183421e41e3823e 0x44400380290902) (w 0x2f443358ab503c6 0x15ec23e83cd07ca 0x12c06487a70156 0x2dbc35640ab8106)) (q (w 0x127c0b184d509b6 0x1e9c28980c90156 0xf6025803d0106 0x2bc2025c1930af5) (w 0xfac2724083897a 0x32628885748157 0x19d411d86a70c79 0x1fdc60a88c4842f))) (q (q (w 0x22c460a87f488fb 0x13fe20184e289e3 0x2ae2288c44f0875 0x34407845139a62) (w 0x4ac18980f281a3 0x6ac41a453b824a 0xf44b4455b902e 0x1a2e22884368abb)) (q (w 0x2e82353c84d0ad1 0xa427446bf807a 0x6643f5402d805a 0x21c3fe46eb8346) (w 0x1bb601e8dcb1492 0x2bba2d4c5a910b1 0x142a376c03d0dda 0x21d237ec03d0292)))))) (q (q (q (q (q (w 0x1d9c37e46ff8956 0x213437e4703929a 0x15460a485508ea3 0x216a3cdca2f10b1) (w 0x6d60da881f1a4e 0x24220d4c1a911cd 0x2fc37a47a7834e 0x21ae0d388588f87)) (q (w 0x20ea3d3c7a710c5 0x202a449c8590332 0x3ec4a14911833e 0x1bba49ec03d1a7a) (w 0x23d2377c03d03fa 0x1a9c484494390d6 0x2012353c03d11ce 0x290439949498572))) (q (q (w 0x24abc4ab0e67 0x1bf42d449598c26 0x260e253857a92cb 0x215c40d81a11c61) (w 0x1aa0d0c03d11ce 0xd7465e40a7814e 0x1ab66a386ac932b 0x8e22b845f0045)) (q (w 0x138c33885b50c75 0x28460168b5493f3 0x2da250fc03d1629 0x6644884a29807a) (w 0x28b65f588749223 0x2540cab310c5 0x12344724a839b5a 0x23d46c7885a951b)))) (q (q (q (w 0x21d44278844952f 0xf43ef8a19007a 0x1ff42e38c149543 0x2a843d6890111f6) (w 0x1ff2559c03d12d2 0x2a84394883b085e 0x10be156803d0daa 0x10bc00086131565)) (q (w 0x215c1bd86ec885f 0xf41b488e51b9a 0x2394381885686f7 0x206c1a88bb68ddb) (w 0x2ace01e88f31072 0x218c27380f51941 0x347c55085690956 0x1f9450387df1432))) (q (q (w 0x1fc441d4aa1807a 0x1ca45508901103a 0x1fc6559803d0daa 0x1fc40c989830339) (w 0x1ff46898b7a833b 0x1f945508a0710b2 0x15ea1bdc37b007a 0x1fea3f8c4a70382)) (q (w 0x12ac21788570346 0x64c2bd840309c6 0x14840ce87f106f6 0xda42a489f513da) (w 0xfac4cf419d807a 0x4fc1cb889686f7 0x242441e8d19048e 0x35cc41c442f807a))))) (q (q (q (q (w 0x216a44bc8e711ca 0x2864484883d1382 0xf455087df0246 0x20e40d484c69307) (w 0x239c47488d710ee 0x66442d44c7807a 0x131a091c123107a 0x306c47a44c79306)) (q (w 0x148409184c711ca 0x216a263c03d033a 0x260e4848d1916b6 0x139c09c80d50c81) (w 0x12ac273810b133f 0x42c186899e9543 0x259425584e70e66 0x28644e389831c62))) (q (q (w 0xf41b487df0fca 0xf437e8a809567 0x15342908ab29503 0x21345404ab38a96) (w 0x153429087330956 0x3892426c03d0a96 0x28644c189651542 0xc3401e83690fbe)) (q (w 0x148455981a9109a 0x306a263c4c7033a 0x131c47288f510d6 0x67601e8521033a) (w 0x131e01e87050315 0x1592382c0e910d1 0xe5c5d083bb06a2 0x3d46e5882d10ce)))) (q (q (q (w 0x1ca428584ab09ce 0x347c3ef86d51432 0x192a2b2c521007a 0x154442d464b8f96) (w 0xf429085650a92 0xe5c3078a828acb 0x23d401e85491076 0x1d622b2c19d0aca)) (q (w 0xf42a84759879a 0x213624688568aa3 0x154601e8b690aa2 0x2394434c03d1849) (w 0x15462b285210aa2 0x20f22b2c10f17dd 0x27b24b2c03d16da 0x2cdc255896513ea))) (q (q (w 0x2be24b2c3690a42 0x100c27184ab1a3e 0x182c4b287590af6 0x15440c9819d0a42) (w 0x2d644cf4965807a 0x139c271810b07b6 0x1bf40cf84ab103e 0x1dac3c5894510b6)) (q (w 0x182c48387e50fc2 0xda429089650a92 0x259601e8551033a 0x20ec62c81ad0ff9) (w 0x23d42a085490af6 0x15440c9896511f2 0x2c745af862692cb 0x12343ed85c709da))))))))) (q (q (q (q (q (q (q (q (w 0x20fc41b88430aaa 0x1dac42788971092 0x25a43f287750f5a 0x20ea3edc03d0abe) (w 0x153c21f87db0362 0x1d6459b84ab09aa 0x15442ee85210c16 0x1f6e4b2855f033a)) (q (w 0xee2427c78d17a5 0x25c2ef4897855a 0x1a140ba80af005a 0xab433480010c86) (w 0x189c2fd82a1076e 0x171c3d687cf163a 0x69c433884d12d2 0x17442af89af0352))) (q (q (w 0xf40c98e250e0a 0x157c4d78e250086 0x25943ed884f0c16 0xd20bac19d0aa2) (w 0x331c50a403583e6 0x1db43558377058a 0x4fc1cb80010ad2 0x23d4473883d085e)) (q (w 0x85a09fc03d1212 0x15ec0f1863d065a 0x17542048789061a 0x19c46a386d913da) (w 0x29c0f0419d8c9e 0xd8c61386130046 0x218a011c45f038a 0x29e381882d13b2)))) (q (q (q (w 0x29c42c8d130aad 0x47c37680b91b4a 0x16d427480f50242 0x8c1ae865f142a) (w 0xc441d7827d1376 0x153c35a845708be 0x27e425584bf09aa 0x1b6409f868b0476)) (q (w 0x584290864f0ce2 0x1ab41b48175033a 0x5d40ce87590c9e 0x8e0ba819d0246) (w 0x320c31e84bf0fa5 0x2f4c2ea8789061a 0x351c36c83690046 0x8e0ba864f0ce2))) (q (q (w 0x20b43b683971731 0xf468f87030a16 0xe5c5d18b0e814f 0x64c053883b10b2) (w 0x10243c4857b01ea 0x19c46a3852113da 0xf436c833b0c9e 0x4863ac86ac814f)) (q (w 0x12ac305864f014e 0x23d4381885a814f 0x36fc3078000827f 0xf407a833b0dda) (w 0x216a09fc0f5027e 0x10be01e88f50ea2 0xd744fd8df1197d 0x4fc2178e2506be))))) (q (q (q (q (w 0x29c2a48bd30f12 0x8c3058c830956 0x8ec6a386d90a42 0x8e0ba864f0ce2) (w 0x18ec053c7330619 0x267a09fc3cf079a 0x2d3443040a7814e 0x1cac40d417590ce)) (q (w 0x290437f8914885f 0x5bc1df455191d6 0x197e01e8a228aaf 0x20b2345cd250fbd) (w 0x1bb6488880d0356 0x1c0e56a8abb1855 0x2cba395c4911785 0x212443388c1026e))) (q (q (w 0x265a3a8c03d1056 0x65c3fb47658eca 0x2314468883510a6 0x200c0fe87f48fa7) (w 0x1f563ea8c548fb7 0x10ba3d5cb810f55 0x26e2217c8e71c52 0x12ac53e484f9366)) (q (w 0x259627684b29223 0x260e036807704c1 0x267e10a810f15a9 0x2dcc032814f03a5) (w 0x74c1c349bb99b6 0x2e043d589b3029e 0x33fc10783328f57 0x53c43c49d985d6)))) (q (q (q (w 0x267c4dd49f582a6 0x290615684dc9447 0x74a4e5c03d1395 0x135459b4a7d84b2) (w 0x2a0e1a28ad29503 0x2a8626a84db1a99 0x36fa559c1a316f5 0x14c2569c1b70686)) (q (w 0x135426d82e70476 0x231c290887485cf 0x150405384ab11a2 0x1a8c32540a78a8a) (w 0xe6c4aa81f909b7 0x24f436384c7073a 0x6641a28b2f01f6 0x1fc42ad4531807a))) (q (q (w 0x1c8c3d883bf08fa 0x7f42e382ad1506 0x183c000860b119e 0xf445688d5068a) (w 0x2cc3618df48c97 0xb409b8b2f1972 0x70c4298c4d1a82 0x205c3cc83630222)) (q (w 0x15ec25f819303c6 0x1e2420684091906 0x1b6456f86710676 0x231c325864f0c16) (w 0x20d446689ed115a 0x8c46280a70a92 0x12144b240a7807a 0x214c0d3856d0ad6)))))) (q (q (q (q (q (w 0x1dac2aa8569018a 0x21d44b487e50eea 0x2324465852111aa 0xd8e01e88c511a2) (w 0x1036468830d1459 0x23144298e1f1b8d 0xcec6df89588aab 0x148441a81b10db2)) (q (w 0x2f4a325c03d1192 0x193c206864b0fe6 0x2334314852106c6 0x8c05388c5118e) (w 0x189c54187b086c7 0x1234206c5c7055a 0x2314307800103fa 0x8c30588cf11aa))) (q (q (w 0x23241b188ad007a 0x482325c023014e 0x399c3bd41218c9e 0x36241af85c50bf6) (w 0x2b7c65f86d90ce2 0x14840908bd31be2 0x27ec32788c9119a 0x29c1b1864b1b02)) (q (w 0xee2053c023118a 0x37cc156850b02d2 0x184c39980010956 0x105c3964121807a) (w 0x142c283813d0276 0x190c267863b0956 0x171c54186690402 0x48418688ed1c8a)))) (q (q (q (w 0x1f7c39489551432 0x27b41fa86d50fc2 0x20e44778dfd1162 0x21dc47588e511e6) (w 0x151429088e911ae 0x23e2090c03d0a82 0xf43f0413b8aa2 0x28644e08850827b)) (q (w 0x29dc42241698fbe 0x29dc41d4363807a 0xd14049836310ea 0x3d430980010b52) (w 0x105e01e83e909d2 0x105c4808875124d 0x4ec4f687330956 0x4842a085450a42))) (q (q (w 0x21440cc8daa882f 0x3d4283876d0d9a 0xfa439984e90956 0x20cc45e841913da) (w 0x420b88b31172 0x15042a285210c26 0x2fea20bc03d0242 0x139c320870701ea)) (q (w 0x148443a84ab0daa 0xae439544cf807a 0x209c3f888050a17 0x66409b85c70a62) (w 0x244c4228863123e 0x18a41a284cf1112 0x1a2c4334551861a 0x154401e8849124e))))) (q (q (q (q (w 0xf45bc45518a42 0x2446e182dc8c97 0x1b5452487010e52 0x14c401e81330332) (w 0x21ec47b881d01f6 0x4ce48085c7068a 0x4cc3f8850b0ff9 0x23ec1a281990b8e)) (q (w 0x154441d890110b2 0x4846e280230c52 0x148420b813b13da 0x20cc0b488bc8267) (w 0x48429081331166 0x3f46b64121807a 0x376c1fe84ed1432 0x2da44b687df13d2))) (q (q (w 0x20e442b8137007a 0x239c47488e511e6 0x36fc309889c8267 0x2424345885a8277) (w 0x306a0b4c03d107a 0x48c0b48417807a 0x23d41a2813a82d3 0x4cc0b481231202)) (q (w 0x48431485210246 0x20cc60f88b48277 0x148409d88b10a17 0x4ca09dc03d0242) (w 0x4ce47388b11c0a 0xe6c27984ed1c11 0x1ca44aa83bb0cda 0x1dfc3bb82b1056e)))) (q (q (q (w 0x171c1a28a9109ba 0x20ec48088fb11ea 0x153c21f812302d2 0x4ec099830d0792) (w 0x142c29086290242 0x48431485210266 0x287c3ba4121807a 0x2a0c39141339522)) (q (w 0x171c4588d11132e 0x2dac2bd413b91da 0x4ec54181930f62 0x23b42e382ad1a22) (w 0x5a64798dfd1162 0x218226ec5c71505 0x1372285c8431c5e 0x1c8c361850b03fa))) (q (q (w 0x142e1a289970e3e 0x219c69780930d51 0x4156850b1092 0x1374391450b807a) (w 0x23ec1a281fd132e 0x40b4850b1202 0xf4090860b0c1e 0x13c43f885568a17)) (q (w 0x1b243618a4f0e3e 0xab44288093177e 0x20cc45d89ed0b8e 0x142c45988c11172) (w 0x182c307800102d2 0x217a0b4c03d0242 0x1fb2285c8410332 0x14c6375882d035a))))))) (q (q (q (q (q (q (w 0x1504285857b18b2 0x5a60b485518326 0x4ee4798dfd0275 0x251439181fd1505) (w 0xd146df8997120e 0x243471088668aaf 0xf409d85210aae 0x1a2e2e38a408cdb)) (q (w 0x2304354c8b51176 0x183c000813b0cda 0x5a4090860b0a42 0x4860b48123007a) (w 0x5a601e8df311e5 0x306c01e8df31219 0x152429081690cdb 0xf430980010242))) (q (q (w 0x230450788b482d3 0x184c00081691162 0x5a601e81210a92 0x1b1e47a84cf1211) (w 0x10bc44d837b0f55 0x25bc363442f8276 0xf4186852114ea 0x155e29085568dd7)) (q (w 0xdec3d5866d0001 0x1524290842f0dd6 0x29c1d48a0b17a6 0x5a601e81690242) (w 0x15a4259814310a1 0x25b450c848509da 0x22f443a87df16d2 0x22c446088b7116a)))) (q (q (q (w 0x18a429081691166 0x282c5e983f50a92 0xf409080a70752 0x2a440498a0c82d3) (w 0x24346978867055a 0x10bc2ab86a8885f 0x183c000860b0276 0x4842a4852102d2)) (q (w 0x255c43a413b807a 0x5a629088f51212 0x5a40d389570b51 0x24320b4c1a90a42) (w 0x69c428442f8ace 0x15340b44557916a 0x4842a4813b0a96 0x21ac267886282d3))) (q (q (w 0x5a418686c7034e 0x10bc2ab83450352 0x5a609085490276 0xab404984dd137d) (w 0x133e483885b03fa 0x174442681fd0819 0x430584cf034e 0x10bc2ab81690c1e)) (q (w 0x4842a4813b0352 0xf44b74121807a 0x5a601e8af88277 0x216a206cc6510c5) (w 0x20f448487ff032e 0x184c356419791ea 0x4840ce87590c9e 0x1376327823a899f))))) (q (q (q (q (w 0x2a8c6878ad313c9 0x13741d383a31b6a 0x29c29082e70d6a 0x4090819d0c9e) (w 0x1ad2173c03d099e 0xc345408a151c1a 0x1d64090864f014e 0x159e65f8e32899f)) (q (w 0x27e426a86b5074e 0x1b6411d835f099e 0x29c0ce82e71a8e 0xe32173c1210c9e) (w 0x313408885f11bbe 0x18e42bd81e30f32 0x320c2048789097e 0x193c05389ed0ce2))) (q (q (w 0xb9c4fd85990c16 0x8ec65f41e38242 0x2a0435a83a3074e 0x193c05381e30eb2) (w 0x48417389fb0c16 0x7540a9817683c7 0x1e241bd811d023e 0xa1450a821705de)) (q (w 0x175436c8be1061a 0x47632783a90ce2 0x18142f88bcb197d 0x1b6456f811d13f6) (w 0xea45058bd30c9e 0x15342a585490ca6 0x29e053812103c6 0x231446886ff027d)))) (q (q (q (w 0x42558764823b 0x48601e86130e66 0x190c09089811c35 0x156c40b8351023a) (w 0x231446888d50832 0x1fc43e9411d807a 0x15142a089ed023a 0x4ca08ec8cd0a42)) (q (w 0x6c446284190a42 0x231c41a811d1192 0x399a08ec02311a2 0x2542b683e90ebe) (w 0x123450f85650eea 0x234420c88c9007a 0x231408e854917a6 0x8c29088cd118e))) (q (q (w 0x1594137411d814e 0x1a044f68b7319b6 0x48629787b70b3e 0x4ce01e8a2f10ad) (w 0xf420c8ac10a0d 0x78e1b18862827f 0x4cc0f1813f0f35 0x120c62c8a33055a)) (q (w 0xe8c65f8239081e 0xcec56186ed17c2 0x302451d80f50216 0x16cc27484ab0c6a) (w 0x27b41f487330b7e 0x4842cc830d0b1e 0x29c55085210a8a 0x173a099c03d023a)))))) (q (q (q (q (q (w 0x206c0d082ad06a2 0x19466d413f91e6 0xab44e541a196e6 0x4fc05c81971b4a) (w 0x8e41ac8123038a 0x32a40078c090466 0xe4434083a3074e 0x267c1688a3b0342)) (q (w 0xf5417585210c26 0x2a842a7845f08ae 0x4ce053811d0266 0x312434081a105a1) (w 0x4cc18686170f6e 0x304c053811d05d6 0xdec5614133814e 0x312466f83d904c2))) (q (q (w 0x26ec66d8a0b0342 0x2a84099854d0752 0x476053811d05d6 0xefc3f88351102d) (w 0x1b0c527871f08fa 0x66409b818d0d92 0xab42e388531c3e 0x23344f6860b119e)) (q (w 0x441a88d5118e 0xf4011811d0c1e 0x6c434588ce8267 0x409988c90c16) (w 0x231408e85210c1e 0xf4011883511aa 0x182c2b280948267 0x4cc2a48bd31192)))) (q (q (q (w 0x8c466811d014e 0x250469d4133807a 0x65e01e88570316 0x171c28484670c4d) (w 0x219c430885902ea 0x275c49f8a4f1b56 0x34ec38f87250d86 0x12ac0cb803d055a)) (q (w 0x42c6a68a3b0dda 0xe44340812f01ea 0x17dc66d8adb0e06 0x484305860f0afe) (w 0x29c099811d0a42 0x24c1c889c28243 0xb4442d81a1055a 0x1c0c07a810f012a))) (q (q (w 0xf451d8c13027e 0xd640058c2a827f 0x4fc08582e3197a 0x153c1ea860f0246) (w 0xbac29081210c16 0x4cc08e8def1542 0x43c3814121814e 0xea43078a231376)) (q (w 0x29c08e81330242 0x184c2aa8000823b 0x8c4648835118e 0x2e2436c4121807a) (w 0xe44283876d0e52 0x2a0431d86b50956 0x1d640d88121061a 0x10643278521106a))))) (q (q (q (q (w 0x232446288c711a2 0xf4011811d033a 0xc341968a148243 0x1b6433885d50f12) (w 0x193c053812117a6 0x48601188cd023a 0xab44298e1f145d 0xd743c4855b01ea)) (q (w 0x27b436c86710676 0x4ce01e88cd0c9e 0x4cc3ac860b0d59 0x183c00080230c9e) (w 0xf408e80a70242 0x2b7c4b58ab08267 0x23343278df117a6 0x29c01181210266))) (q (q (w 0x276465f4023823a 0x75c0d083a3074e 0x353425f89e3133e 0x33fc36c41218c9e) (w 0x278c090830d1bde 0x8e053811d0046 0x8c59b8a8118d5 0xce46248ca4814f)) (q (w 0x48601e818a823b 0x15ba099c03d031d 0xf42b5413f807a 0x62e01e818c82eb) (w 0x14320c6c03d0321 0xf4283418f807a 0x67601e856c8323 0x26c20f1c03d0a1d)))) (q (q (q (w 0xf42384217807a 0x9be01e84728477 0x11d2142c03d08dd 0xf44e142d1807a) (w 0xb9e01e8a4885c7 0x28ba1b1c03d1485 0xf44b6445f807a 0x11be01e8ae088cf)) (q (w 0x1c02238c03d161d 0xf436a4473807a 0x11f601e87de88eb 0x1a3a267c03d0fc9) (w 0xf45f94507807a 0x143601e8bc68a13 0x27a2287c03d1669 0xf44b0454b807a))) (q (q (w 0x601e80008a9b 0x25f22aac03d12e1 0xf45be455b807a 0x15b601e87d08ad7) (w 0x2e7a2b7c03d18f5 0xf459745a9807a 0x17c601e89d08b67 0x2cca31ac03d1a29)) (q (w 0xf454c4639807a 0x19b601e87208ca7 0x376a345c03d1405 0xf43d1468f807a) (w 0x1ad601e8d448d53 0x37ca363c03d16e1 0xf46d646d5807a 0x1bfe01e8dfa8dd7)))))))) (q (q (q (q (q (q (w 0x26221e5c03d0795 0xf47224701807a 0x1c8601e8ca08e07 0x2972399c03d1c79) (w 0xf471a4759807a 0x1db601e8e408ecb 0x2523bbc03d0fad 0xf45284095807a)) (q (w 0x1e6601e8e2a8ef7 0x262a280c03d0a01 0xf46e5479b807a 0xf601e8daa8f47) (w 0x29a3d5cdd9099d 0x36a42ba47b19572 0x4844a68d228fa3 0x1f5e04381328fa7))) (q (q (w 0xa1a3efc0850265 0x386413747e184a6 0x1fce03681788fcb 0x21ae27784f50e6d) (w 0x17c620c82470be1 0x34ec44dc6130001 0xd5c1878674913b 0xb861708cdc861f)) (q (w 0x233605980770389 0x1eb40ce844d0c49 0x9ba49ec4930eea 0x14940ce493f8126) (w 0x1dc3f04957890a 0x27414f47e1874a 0x176a04ec25902b6 0xae440345db8f12)))) (q (q (q (w 0x256609a818a8f13 0x335a4b0c0f70d41 0x266c099496582ae 0x1324062872c92d3) (w 0x132610f8290818b 0x14c00e821f0451 0x62c14a8293017a 0xbfc36686f30266)) (q (w 0x1cb61ad8aa68453 0x672466c8cd016d 0x91c497496b942e 0x25be113801e92db) (w 0x25c62908391155d 0xef24bec4c91ab5 0x8a639483bf0452 0x260639486f31ba1))) (q (q (w 0x19e42028231066d 0x21924c4c35d09d2 0x1b3423a498b834e 0x201a4cfc18d1337) (w 0x27b442381ad0fe2 0x262c48589190a92 0x26c604c8df8835b 0x6b44c585771215)) (q (w 0x157456741ad8326 0x20a40cf88649317 0x183c00041ad835a 0x26fe123850e9377) (w 0xe3a28ac515158d 0x2bc24e0c2e901a6 0x7424e1c15901ae 0xcdc19a821105d2))))) (q (q (q (q (w 0x12043068c989397 0x1a1a2b9c57313a3 0x275e32d86750622 0x78a4ecc581124d) (w 0x114421c47678ece 0x114614a80008873 0x27963aa86cd0315 0x34324f4c6111651)) (q (w 0x15da4fcc36106be 0x24fdc549037e 0x320c3384a0383fa 0x283e2998022941b) (w 0x285e11d8a1d16f5 0x4bc4f2c9e50475 0x287e28c8c330822 0x2682511cc0b0c61))) (q (q (w 0x300a516c1490ece 0x1a2c4564a2f8aba 0x1a1a51dcd49119e 0x1f9c41e4a41940a) (w 0x15745304a439192 0x1c843e988c69493 0x29463378b428e43 0x48252ec5210339)) (q (w 0x29860cc808b1ad2 0x141a53ac2ad1785 0x293c3324a77949e 0x11f2332c507145e) (w 0x73c2f647158e2a 0xb3c0004a838396 0x2af42834a9981ea 0x25064a081209543)))) (q (q (q (w 0x4822dac5b50ce1 0x1e7c2834aa3825e 0x265c049844a9563 0x190c5f0444b855a) (w 0x1c1c1614abd8722 0x37417942c38de6 0x2b3e24b819c9583 0x2b4e6cb87f113d9)) (q (w 0xca417d80bf0d39 0x1ca438383bb064a 0x28bc23a82b70562 0x4fe246813e95af) (w 0x2f8219fc33f05b9 0x1f62570c1eb0cb6 0x1a123ecc6430bf6 0x133a577c3a315ee))) (q (q (w 0x10645504af98ea6 0xe2444783869543 0x2bee20c81e2911f 0x2992584cab90aed) (w 0xde402780170486 0x133c503854b0316 0x285a532c47d13ba 0x121c39b4a17810e)) (q (w 0x12ec179448b8916 0x14cc28e4b0d897a 0x14640ae851a961f 0x1ec63d8857482bb) (w 0x1f9a58ac6130129 0x68c5174b178332 0x2cb61508a2e9647 0x96461c805f071d)))))) (q (q (q (q (q (w 0x18bc3de847c965f 0x2ac655885ec9667 0xafa59ac34511a9 0x20d215fc1e103be) (w 0x20d6416883b16b6 0x224e46388931339 0x224c41a8137031d 0x11d423e87291432)) (q (w 0x26760cc8848906b 0x11d25a0c6810a35 0xb4c2874b3b9676 0xa4c0998cec9687) (w 0x237a5a4c6f30d9a 0x2d3e1e183c70bce 0x2cfa5aac39317e1 0x91c33647b38f66))) (q (q (w 0x62a5abc8d3124a 0xcf41a083951af6 0x28bc32f86cd01fe 0x1a6a5acc47505ce) (w 0x61c6b483770726 0x11cc6af8d9e96b7 0x1aac1638b5b0a96 0x2340488b5b88ea)) (q (w 0xefc5ac83950682 0x2d662ae871f077a 0x88c192836b0775 0x113c5fa4b5f843a) (w 0x2dae07d87a296d3 0x4a23d9c7b31a75 0x6ec62f4b6d807e 0x2dde713813e96e3)))) (q (q (q (w 0x117e1a180fb08bd 0x15e62a481bd0af1 0xb425bcc14f02ed 0x2141b14b7d8126) (w 0xd7c32d867a86c7 0x2e060d187de86bf 0x2e0e19a82c50c71 0x7125c4cc310279)) (q (w 0xe2c34480b102e2 0x2334709828104fe 0x319a0b8c2df074e 0x9fe23e854b0f7a) (w 0x216a51eca3d0fd9 0x2e4e712881f033e 0x98251cca39120d 0x10f213cc0b304f2))) (q (q (w 0x22025ccc5330a8a 0x340a440c545074e 0x26a447e4b9b821e 0x26a44224b9f91fe) (w 0x26a65cf8137108e 0x26a4421813711f5 0x26a623e854b0f7a 0x2e7e0d686eb1151)) (q (w 0x281456fc68115bd 0x1abc031851d16fe 0x2e865cd815b000e 0x9f43f182370cf1) (w 0x56c3578ba1013a 0x292c5cd800705be 0x26a442b409d865a 0x2e862938a288d5f))))) (q (q (q (w 0x320a5d1c4d70985 0x19d433c8ba30c26 0xba419682eb013a 0x42c376409d8002) (w 0x292c5cd8b7f02a6 0x8f40654ba5865a 0x1bb433a86590cf2 0x118461140cb8326)) (q (w 0x54c344817d0716 0x2e940658c010a92 0xcb40c98b9b05be 0x11840858b9288c3) (w 0x2e9661a861688c3 0x30040a98bb396fe 0x9fc4324bb79496 0x2e943f1427f94b2))) (q (w 0xa2452582df0c0e 0x1aba5d2c32d013a 0x4bc0ad827f84fe 0x308c1ec838b0baa) (w 0x118407a82c5174a 0x19e433a86590c86 0x292c04e8289176e 0x1abe19682eb1736)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,297137347494716228791800496162),(17,133605495619790),(22,1171591),(23,68915671629080378624761991),(24,1720455),(26,7305586271207541497895),(30,10551893420373096783894),(35,435805674616520401644369838214),(37,15101198369),(56,2213875027614258954266),(65,8634062628074497925258),(74,1117019163707097185),(78,75263233171842782106673198),(83,1035949424961503432),(84,1504255607157899278),(85,115462211027079),(86,616564261504849560192244039702),(98,16617236416925606785221221818539524102),(100,1013430326843277515),(101,9187307310006182051873),(102,134700644655253),(103,7822248250200070234248),(104,954879131560116373),(108,73148498570856949995421830),(112,34458075586179676921987095),(113,12212194965348715659298),(115,98416425255046),(117,64383048328715367900954771),(129,117570471157442691138142214),(139,62871558931738411075223692),(142,6752310067930112245898),(144,1288047087694594070),(145,15033663521),(153,1288047087694561294),(156,8966135548799832473746),(157,9150512885652569948192),(158,420),(159,1585320401054588960),(165,122407096840672632358789126),(166,9187528012779088347305),(174,8117553796211801292946),(176,119859250954395),(177,1026944424327389391),(180,50583642456090),(181,133605830647955),(182,212523165492200682788326650029407069528578917757329434),(183,136351656902713),(184,2542589880196973353142190816805506861445005448),(186,1585320401323098144),(193,16711606453),(196,133605831172274),(197,1288047087694594062),(198,1288046537603203086),(199,1558296054712582170),(200,1558296054712647754),(203,62262557672470719500599318),(205,2332724721747607905148502559416349),(206,1585320401323032608),(208,1094478076094898315),(212,123159127375905),(214,16241279009),(215,8966135553747634798738),(218,123155504037921),(227,2213825487468602114080),(230,203417369329699),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,13578425000093626638381),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,1558295504352788506),(248,194621209362531),(255,2089335797133173826439968242941962),(257,10846928735012546469894),(258,2069053383298060412922936460328966),(259,747804643539490373091471999016),(261,788223404620783751),(267,15200662105623265411104),(268,1035923583082487942),(276,8782530966338077492384473463119886),(279,16309199026),(280,128108541313191),(282,62870562861605474578579596),(285,1504246261309063182),(290,1094495120203047116),(294,10994520702001000833034),(295,10994736874783114616842),(296,10994736881380184383498),(303,71032730817081812624703643),(304,1053937981860438154),(305,1053944578930204810),(311,1504246261309030414),(314,1053939631262097546),(316,4746598883509989897574609851596936),(319,2698708711537370352715999612171356080017981462),(322,1504246261309063238),(325,8929066404873044705419),(345,18112901908010467600567090409097199650),(346,1441218403963764753),(351,797232801355219078),(352,11879694480),(353,1072112596985051201050039861270),(355,2028404386284037923462673126735878),(359,1040432681274695830),(360,1504245711217672206),(364,1338782651207984607975840436797446),(365,11289920813158069854226),(366,282270278373146871828672757766),(368,101167352160403),(369,2213825479221526577166),(371,17594266599438),(376,837769598330101906),(377,1089971177462849682),(378,1089973376486105234),(384,8043600130098720235574),(387,126034796609696959604080660),(390,15705358563),(391,136901480063142),(407,194070782279728),(415,18942837722587165978532398015749111814),(425,4543695556892443121413238981492870),(426,120410617389210),(431,136904768397465),(433,14508844000472858901004305),(445,13490135175),(450,6936818046012461760659),(484,16309305557),(485,299615947693400735936191938592),(496,1468216364308684806),(497,1468229558448218118),(502,15503843478),(503,8966171587495073554639),(504,136904768413877),(518,1053962164874338334),(523,53332488609824),(525,57491443542417847953778846112267059206),(528,12175256455500821782538),(529,12175328513094859710474),(530,136351186878542),(535,136354475212833),(540,995415378242396298),(549,2914837791066583990303),(552,1360182748199043086),(559,2029358038484431085582),(560,75262569089056128562815009),(561,39216688545572550453213186462837874828),(563,53332488683552),(567,1585320401054203921),(568,10551803340134145040406),(569,30790016974870),(570,432),(571,1026944424931352775),(574,416),(581,15052993570294656000066),(588,9187573049875947495624),(596,1013422079767593006),(600,1522266157712302098),(601,34458075586179676921987090),(608,1094495670428213395),(611,16926990787607296603275286),(612,11142090152090762821673),(615,428),(616,123615100291544634567647238),(621,62476170255734852596577957397422997538),(622,16712097961),(623,9003002017000365203609),(632,13577731479838690967606),(637,16308682899),(639,14094573769),(640,544988887131815968),(643,424),(644,827043686533867342118183862342),(645,15369207841),(646,100957333674368742474727496),(647,32438948806682),(648,1053957225595887754),(649,8966144564247773536465),(650,599234314308446429700265689244),(660,123314123386407213708361757),(663,133605830877331),(664,10470162465),(669,64078972100324597892792456),(673,1026944420837302417),(675,1026944424931295389),(677,17594266632214),(678,1504253408134668358),(680,123709890461729),(681,544759813611972031365770264710),(682,53332220182560),(683,123157516566561),(684,8929061902373466046614),(685,517972787932479526),(686,413),(689,9187523510829667917998),(690,13490380935),(691,9187573048773214306472),(692,12765628834750780792858),(693,63779392733266),(694,4464575989929402900497),(695,53330005327897),(696,7859263322892843270280),(697,68010231746557456021676174),(700,123709018054809),(705,194620672491619),(706,9150675060325239652524),(707,16242262243),(709,1117027414004367540),(710,16242229475),(711,1859759),(724,32438814507037),(729,10551785325185745502233),(730,1121530463137849543),(731,15638257874),(742,13208413748962376736809),(743,194067560792096),(744,126450683093025),(745,13282196222757367775272),(749,128108541051030),(751,657601420891791393),(752,129207381745837),(754,824251651280019601),(760,264946674421302480245042307086),(761,130305953980587),(768,32947139713123221101887532),(772,130307833036972),(794,86446239585456102966550542),(796,32989308665882),(799,1117014218320576540),(805,66524144861216),(806,1675405039931916340),(808,4462655056206179551408873255616652),(809,481918149437308975),(810,16309198998),(811,133605830877365),(815,4026925088),(818,544984488548368416),(819,1049465170840576134),(821,133604555956371),(822,26391433527334),(837,463901001410535438),(839,436899196801646618),(840,14351864145614343323654),(841,1053944579265749130),(842,14499438098204019736582),(843,297135835857880420980431011864),(844,126456119541907),(845,14315123789751604543522),(846,2312442300355490579888528234397714),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,166029410254886),(851,70730425516595134570651674),(852,32989308600346),(853,3547451),(854,136905574105288),(855,5050906845617648558606889375916183),(856,64080484859455924719526033),(857,1094477525197996179),(858,252227419736555537),(859,14499591230488700059682),(860,14462490561363849658374),(862,116010826260627),(863,1116992767172804638),(864,3514653),(865,3383583),(867,355801964828868625),(869,14315123807345938333762),(870,3547423),(871,14647165183078376472610),(872,14794739135668052885538),(873,14499591248083033849922),(874,66524144853024),(875,503637843795665278203456558679590902759458),(876,16712097976),(877,10884029392041627942946),(880,3186987),(881,61146942240142593863819813062277922882),(884,7416487435122425118868),(885,4026916896),(886,10470228001),(887,463901001343385614),(888,936862535235256395),(889,3547439),(890,282280554095039643588122443794),(893,3187015),(894,12765561280206010277919),(895,517946946456313882),(896,14508844018487257410519054),(897,66527366414392),(898,720662262310920328),(899,3547447),(900,1026942225236975816),(901,3383611),(902,11031603344631304355874),(903,101711335620639),(904,104580717400684026562592794),(905,129361814882669232803545114),(906,63779392602162),(907,247606446115881701997610811420),(909,3350845),(910,80273610948675),(912,86446239720617418101612566),(916,3547457),(917,3837278582491696070673),(918,75264561328408890006929522),(919,11437499272096421175334),(920,14647165200672710262850),(921,708167595791243854139286085654),(922,14942313105852063088706),(923,15052993570294320398402),(924,3318091),(926,3318099),(927,1837511533753065478),(928,133605360902298),(929,80273610948638),(930,1441182120482701337),(931,1035908187906162790),(933,3383631),(934,109412029908202684592807978),(936,86447346507247450219020379),(937,3514703),(939,15436898511),(940,66527433523256),(942,1089951383434608754),(943,13289054361),(944,112443752355270242096283730),(946,62266542601536204991356950),(947,1292583126337929242),(949,3514715),(950,708167596529302768272017711126),(951,247616118703174372530829410332),(953,1116972981198831736),(955,3837359664879322398752),(957,30789479956497),(958,1053922586415644778),(960,136355885244595),(963,29922832695026112912244742),(964,133050571571249),(965,3449191),(966,15368724513),(968,14765433011),(971,1058470171944526011),(972,53332220174368),(973,66527366348848),(974,1612371138091737126),(975,3481963),(977,409860003831472150),(979,128657893703713),(981,409845160357371918),(983,1103503417291391130),(984,8486529218330452672712),(985,3984933612519854301216),(986,12013715603),(987,1099011914909311159),(989,120410080518298),(990,3416435),(991,8486511180284925698087),(992,8412728729037641613469),(993,282280554095039643588122443799),(998,123709018448075),(1000,1121520016233570488),(1001,86445058993852977741291542),(1002,115460936196248),(1003,10551893412126692392977),(1004,113652604950925601607049277),(1005,8486322008206566809616),(1006,7637699726526800527495),(1007,10551749296938616537105),(1008,71333523232276441975726225),(1009,1026919683100868776),(1010,1504246261308645390),(1011,1441184320109936669),(1016,123708548259985),(1017,66496823744058005491163275),(1032,684627416971264024),(1048,15101288656),(1050,65893320060404834345877535),(1062,113256207884318),(1063,73450877460084016599351430),(1076,121502545076256),(1077,123314123386405014953541657),(1079,819735405792378934),(1081,837749804301860922),(1082,481935743771099215),(1084,927821796849270862),(1086,981864992377716826),(1088,123708816973997),(1089,7822338331537795268742),(1091,70729060353993773749002378),(1093,13893034119),(1095,8633923006042299809964),(1097,11806898094157930905656),(1099,175925887434799),(1101,1892398),(1102,175937363083296),(1103,14094557385),(1104,133605361311945),(1105,931005871208383140415272714336),(1106,13892763783),(1107,2150183023526277184971203076702218),(1126,554660008236503444125805297800),(1160,10067009607),(1173,16309248198),(1174,1008901983707070513),(1175,1639370194860736556),(1176,11678122033),(1177,8929070911221921120426),(1178,1504255607157899334),(1179,196819561537603),(1180,196819561537571),(1181,136349106503729),(1182,1855536377958367264),(1183,12322785372643577421855),(1184,1445673074652561430),(1185,123159932780577),(1186,1117019166458323040),(1187,9150621011629736509529),(1188,128652524994609),(1189,1612416766616289350),(1190,10551947470165694996502),(1191,86447346669393527331102742),(1192,1666430276136091730),(1193,157783677075488),(1194,3449209),(1195,12986944727088460570656),(1196,10551803340134145040398),(1197,8264979067335235330075),(1198,3383599),(1199,1585320401054597151),(1200,1012654900665982928595003195398),(1201,8486484160886587252763),(1202,68916852234211894783967389),(1203,29319845682374531277381654),(1204,14508844018487257410486286),(1205,1508759207657734176),(1206,110016271317445334008168491),(1207,297137347494716231541116469282),(1208,7315628093),(1209,1053968768924237959),(1210,79171347423262),(1211,133606032556210),(1212,2028448957264014187371642338213922),(1213,3481959),(1214,411078048925822023393198867443441444667426),(1215,69520134534379144305860742),(1216,130872972157180921396854798),(1217,8633859946850014077069),(1218,842270998598467723),(1219,133605428519114),(1220,1121522763334623382),(1221,7248412720),(1222,1026937277300465809),(1223,981883686357368922),(1224,11142297321521979711530),(1225,269902968788123804504984715298),(1226,136901480038553),(1227,175925618925600),(1228,355801964828901393),(1229,287),(1230,1116978477548183583),(1231,17044175241230),(1232,10551947470165694996494),(1233,10551974509357457203214),(1234,584376614952216345828366868619),(1235,120960977428627),(1236,40213893525859269930569887017993494550),(1237,11142315338119512449038),(1238,91282533294896190184472590),(1239,15033565217),(1240,62871780292669494613074056),(1241,1094477525801844870),(1242,1396182408629731366),(1243,14027399318),(1244,8633918497494601515146),(1245,1925166),(1246,2629947),(1247,481917599077490714),(1248,842273747041968275),(1249,70730241049204429214081162),(1250,102816283861146),(1251,3514721),(1252,2892097),(1253,6899911046515867697290),(1254,3481935),(1255,481935193277063182),(1256,8154397743114857177230),(1257,3449143),(1258,3579078221848289452046),(1259,16711909557),(1260,9150638968851158327395),(1261,57128644878783260614418486),(1262,3416379),(1263,1008910230916694074),(1264,1008886590141939808),(1265,1121529913046163639),(1266,24181431311140196295327758),(1267,125359426756768),(1268,16711852239),(1269,120960977551387),(1270,125359426871496),(1271,120410416455834),(1272,3481903),(1273,2213825487468333629454),(1274,7600900817820719300686),(1275,1396217593001721878),(1276,9187505471138766872729),(1277,15100780689),(1278,1876188),(1279,2547999),(1280,123709823811791),(1281,95664424280103),(1282,125359158419656),(1283,3514655),(1284,1117015865104793657),(1285,1876156),(1286,1121530463070601422),(1287,133605764079822),(1288,7674566194725924208775),(1289,824241204979908742),(1290,136905506963634),(1291,24181431311140196295327761),(1292,3416411),(1293,16712098024),(1294,2744607),(1295,37887460552264118936836058937628549134),(1296,990912328639307915),(1297,1666395641519423511),(1298,1035930179346415677),(1299,1089973374874959933),(1300,53332488618016),(1301,1612355193964904486),(1302,27506087995559712257204238),(1303,3758489632),(1304,8412728722437417648273),(1305,113259361722383),(1306,1053905541636317214),(1307,1089999759597133854),(1308,8634112177563386011744),(1309,747786514375157185341655736334),(1310,13577452213776477978654),(1311,8265123215508995563547),(1312,1099003668102447292),(1313,96722330548270654896406560),(1314,14295441555),(1315,1035930179346415643),(1316,4026990624),(1317,16711983288),(1318,842274297670213779),(1319,3481969),(1320,616568194867789439816921628840),(1321,3449203),(1322,6494024117452704669832),(1323,8486484158686758821927),(1324,355810211233259542),(1325,7674750867052342616200),(1326,1585388571379499040),(1327,102816753819802),(1328,64639512227612888347525847018241212431),(1329,1053958323832209555),(1330,1193225992035504769351963476334033625973735442),(1331,2170465435547780508135207559380998),(1332,127007687368839),(1333,11142315338119445266446),(1334,123709756686490),(1335,1117021357562339383),(1336,2213825487468602064910),(1337,1117025764334076084),(1338,468418345470124064),(1339,369),(1340,9150422825756194070571),(1341,1094503367412719820),(1342,842269349062525062),(1343,8634067138824709456011),(1344,1035949424625959112),(1345,199018785882147),(1346,1441218404903419936),(1347,13577348630436500594705),(1348,515036255019335474890482483336),(1349,134156727894235),(1350,981897974974726225),(1351,927843788289327131),(1352,1585320401323024416),(1353,1026941125658230984),(1354,120410080764051),(1355,708169410360348741612343779360),(1356,1040432681273638935),(1357,1008885487811026959),(1358,123707675877493),(1359,12617424989),(1360,486447589735653418),(1361,1288114707726852118),(1362,163425616307353245215308726278),(1363,1089970077414260850),(1364,9150675061427435962580),(1365,11585073225236054728730),(1366,3416427),(1367,14765490285),(1368,58830449360938),(1369,1288072926217846801),(1370,13893181590),(1371,133605361270938),(1372,1026944424931451080),(1373,11208409223),(1374,128654404132925),(1375,115462613680263),(1376,1089987120515678387),(1377,136351858401432),(1378,13208332681419164295238),(1379,1090000867967975594),(1380,16711614569),(1381,16710967353),(1382,8486326530506415587462),(1383,1585320401322639377),(1384,16376365229),(1385,125359426314385),(1386,1094477526070509718),(1387,282280554242631612774928891936),(1388,100617260679225),(1389,1094477526070542490),(1390,15839494205),(1391,1121517816740552873),(1392,136904902672565),(1393,16309248150),(1394,129207314784410),(1395,133605831188693),(1396,134155519877308),(1397,6715398548333900587023),(1398,8154384215269987958920),(1399,129754922918058),(1400,8634062630277010899082),(1401,851278746333962378),(1402,1094498968359362743),(1403,134702725243050),(1404,335),(1405,12765628834200420999194),(1406,2028466290842674116885172300431366),(1407,1053941280395296874),(1408,8634067138824709456076),(1409,100616656593031),(1410,123709354000541),(1411,7505387856700126030729720984199195),(1412,1026944424797077664),(1413,62871485144761566481203340),(1414,986404329086156979),(1415,123709756620954),(1416,119857236893723),(1417,1094501716937072787),(1418,1116993324646973537),(1419,1441184320109928477),(1420,1657384043413250121),(1421,102815746965565),(1422,1657384043480358991),(1423,8966176068551893532811),(1424,12987052816778052313120),(1425,30789547057169),(1426,133055739748507),(1427,13355924648406880313355),(1428,16711991509),(1429,122407096840658888262115334),(1430,11878727712),(1431,6899915547366716153995),(1432,15101296721),(1433,63779392733234),(1434,1116994966062047287),(1435,126457931743432),(1436,130306826453197),(1437,30239925518358),(1438,136904768413865),(1439,1657384043010449455),(1440,1103502319323422874),(1441,517946396431958042),(1442,1630361895557636173),(1443,15906644173),(1444,130871532847269110891069454),(1445,1094503916765421707),(1446,1612355193965133894),(1447,199027308986435),(1448,136905507045596),(1449,94904624852840169098043423),(1450,15089887045796214743074),(1451,73148646000643767215185958),(1452,2028436574840827119644608366379039),(1453,1115127104275570395223909618900013957127421958),(1454,1062974870412394684),(1455,792375319070627035314632597536),(1456,1058466873409495179),(1457,1441184319908610073),(1458,986403780672577675),(1459,2028404384168196360188290884845583),(1460,7564079388915934544008),(1461,3357573164031870754841),(1462,7416419864085382987911),(1463,15503868111),(1464,7416298266895443984529),(1465,1094478076094898330),(1466,133605764063437),(1467,871584747920597216432744775712),(1468,56826413324833400558870668),(1469,10551893412126692425745),(1470,12322780866295170981919),(1471,8412557571358463312011),(1472,1288055334031769617),(1473,6789226060324322893850),(1474,133605831123122),(1475,2914918847612801204241),(1476,57181517660198),(1477,102816485294234),(1478,1094478076094660755),(1479,202317387923473),(1480,120409073991837),(1481,15033630753),(1482,8966108527751958323354),(1483,601707171482019217629267410998),(1484,1053966022695542922),(1485,842273747645948042),(1486,133055538430150),(1487,133052584837180),(1488,436899197002973213),(1489,1103514964244193426),(1491,986391685037965469),(1492,134155184070813),(1493,1622039),(1494,1666466560019808338),(1495,9187532516379252588744),(1496,103366643761299),(1497,5050899416164024112397496964300939),(1498,102816619479187),(1499,5050830079431864945170211021234315),(1502,134156123865292),(1505,468418345470132256),(1506,1117025764334338260),(1508,98967590600734),(1509,102816753819818),(1510,1089975025887764626),(1511,133056410894537),(1512,133055538389193),(1513,125359158263965),(1514,8929066404873380405418),(1515,9150648031032437604531),(1516,8929066404872709161106),(1517,1089999217559765193),(1518,7416311777694326096007),(1519,175933739171872),(1520,134156123603116),(1522,828762946549137542),(1523,1378133375638200343),(1524,134156123603115),(1526,111838108835827811588194388),(1528,1842027226665984034),(1532,409871001766641678),(1534,914333540640178315),(1535,1441182120080048145),(1536,1058449279075721355),(1539,133055538405577),(1540,1094477526137757862),(1541,679959),(1542,1666466566462398514),(1543,120960977158219),(1545,16308953235),(1546,202317119479825),(1547,1026942225773822109),(1548,2150183021712667094620374800023562),(1550,13651113095329265180691),(1552,8929061901822569136274),(1553,130307833036971),(1555,15503646855),(1556,129207381631133),(1557,73450729886136376067539078),(1558,1121523313157791897),(1559,136904701304985),(1561,1026941125658214554),(1562,136904701305001),(1563,936862535503716487),(1564,833262149740863630),(1565,129754989502557),(1566,134156727500975),(1567,136904768422005),(1569,1103514961828012178),(1570,9150566928848098377817),(1571,12322906976431257542726),(1572,100617260753031),(1573,8412701702492075384986),(1574,136905507045564),(1575,8486321992267675230262),(1576,435806883542358030672054009992),(1577,102816485359786),(1578,115460935975058),(1579,6494042137350181625991),(1580,1026944424327389329),(1581,1657391190574424112),(1582,1657391190574424111),(1584,12064621012759039246370),(1585,136905036882101),(1588,129207649484896),(1589,73148498570860252624437448),(1590,13355929156955920621615),(1592,289712427268387664956875931682),(1593,32342123247850964247633937),(1594,127555697836062),(1595,1099008064873668765),(1596,128106997809320),(1598,684613670324084766),(1600,134704335896755),(1601,128108541395150),(1602,599232499111769452597506064552),(1603,792729752825061391),(1604,136903292166328),(1605,6936818041062713122950),(1606,927841585306673206),(1607,927841582420713487),(1608,73148720008353628869181578),(1609,28723388447),(1610,14094033031),(1611,1582191371073917348503010435743750),(1613,73146875099735434166681735),(1615,13208386729564038815782),(1619,14462490573459618586630),(1620,1099011915244781735),(1621,1008919575893114961),(1622,100615447625752),(1623,1117025763930816617),(1624,1116991675178483832),(1625,13355924648408021327914),(1626,1117027414004105366),(1627,128103306305670),(1629,103366643605651),(1630,101167352135833),(1631,124806650757288),(1632,8412557571359201657000),(1633,1026919682631073959),(1634,8412526040113757872262),(1636,16711852216),(1637,1693419988130259000),(1638,16309248135),(1639,123615100178952994481725446),(1640,1012654900665982928595003260938),(1641,990912328102273181),(1642,1058466323049701515),(1644,101167352037511),(1645,1094478076094898346),(1647,1094477526137757831),(1649,85222285762590),(1650,133055739289750),(1651,74962440810702891814166700),(1652,136903225057464),(1654,79168125919262),(1655,2028374673607142817089751238328326),(1656,63475357844340111435972750),(1657,698140964632444958),(1658,120410617364555),(1659,69823878640316744065187990),(1660,111834271913060480336674846),(1661,15503015966),(1662,11437499272096421175318),(1664,102816485359770),(1665,842273747645841542),(1666,133605361016971),(1669,846779546028318867),(1670,1026919682631098536),(1671,927840490828922958),(1672,8486430115490425069607),(1673,981870484633411611),(1675,8486484121854260568154),(1676,8265123242997524987979),(1677,8633913996085943459883),(1678,1008905284121591904),(1679,85768014356507),(1684,225322920576877649162462814222),(1685,1035926881885814886),(1686,8080601732130087682126),(1687,9150620988537844391975),(1688,133605361328329),(1689,3367548648892260790728930442054176270729756678),(1691,8966176069101918019757),(1692,6124994650490130194503),(1693,175925887361056),(1694,1441184869798633497),(1695,94018513068170),(1697,8265069139324829949967),(1699,2040037),(1701,101716705263788),(1703,124806113878154),(1705,747805852612901954708832616486),(1706,1040432681274515591),(1707,6863017558368784269427),(1708,10847144907794660253719),(1709,411078048925814595148352666896638757109794),(1710,1914089222441812010),(1711,117570471193471488694116358),(1712,53330340937759),(1713,123708950970513),(1715,767576023550124882096065527823),(1716,117570471175457090184601610),(1717,963141229284199191599173033999),(1719,2028481146123219314910669719347234),(1721,12765583798204147130397),(1722,112443752355270242096021554),(1723,136905506914492),(1725,16616688732437931716369072554770653190),(1726,1026944424327372960),(1729,122406174417886809864421391),(1730,6494042137350181625995),(1731,1089998668676251814),(1732,15839207605),(1733,1010270902122921203043815292947),(1734,103916131229862),(1735,86441553765684210439553055),(1736,8929061902373466005673),(1737,75264672265580160560324774),(1739,123709823328401),(1740,1116992773615460380),(1741,247606446115877198397983440924),(1742,569508639874179046496250413171),(1744,9187514501979669201065),(1745,5756032695184325312527),(1746,113259362132049),(1747,1002758937318736161087940681743),(1748,136904030265528),(1751,16711590041),(1752,9187239741167089385617),(1753,68916815309192502525001883),(1756,1116992772810154000),(1757,3984933619667954950176),(1760,65889888668765151050661916),(1761,1441182670641168413),(1764,16712007737),(1774,8117346603139205382289),(1778,6863008500583537827867),(1779,66498483964537087903039633),(1782,9150639005139001606187),(1783,1094503914618151085),(1787,269901153960467280018316476444),(1788,62870046285209169762017416),(1790,1117005969499996217),(1791,9150404814659709632569),(1792,1121530463137374361),(1793,129757070459037),(1799,104576031436796394391986205),(1800,12765628834200420605963),(1802,7018293135022669957784852675117087),(1803,108203104088588605979025455),(1804,581655),(1805,113648177664765879021682744),(1806,9150639005135377129515),(1807,927843781712404495),(1811,9150422813660022513722),(1812,9150512885652569923662),(1814,6862837345655286128655),(1819,8965959893569615552647),(1820,127007687237782),(1821,66800715464475091397607563),(1828,8043618117555973234715),(1829,8043618171433854951451),(1831,133605360787591),(1832,1026944420635943057),(1836,11584825526706189361181),(1838,94907281256061970101428255),(1840,14698340499),(1841,4464575984980996653081),(1844,8486344547653704114310),(1846,8929174493463661822102),(1849,108202882727659721464569926),(1850,73450656099160081296490635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1784301814d0fc5 0x196433c86890d5e 0xcb452582df0cea 0x145612e8514829b) (w 0x19d43218c3504fd 0x1f8c65b817084ff 0xa1c160810b05be 0x153c22b827f0fc6)) (q (w 0x4bc02f815b00b2 0x1c07a82c50716 0x145433c865908c2 0x53452586750cfa) (w 0xcb404e8289176e 0x5c61758b9b05be 0x2bb45198b4908e9 0x8dc2ec823d07b2))) (q (q (w 0x8fc030838316fe 0x19e432c814d02e2 0x292c5cd80f50cea 0x5c6230809d065a) (w 0x185a13fc255050d 0x19e433e85d50a2a 0x5342a489ed0cea 0x292c5cd82eb02e2)) (q (w 0x53604e8289065a 0x5c65258b611765 0x185a143cba30ce9 0x5c433c82870b6e) (w 0xa240a6837f1b52 0xbac1748b9b013a 0x182c64142c1865a 0x36a40b882870582)))) (q (q (q (w 0x274144814d06fe 0x19e417582e91736 0x28745be409d865a 0x24c430414d807a) (w 0xb063c6890482e3 0x2dfa2dbcda51955 0x2e6c16f83a90196 0x11841bf832d1496)) (q (w 0x2dfc4d285728197 0x19f44f685d9080a 0x19e40b187d10aea 0x292c33a8cc913ce) (w 0x10144e88b7e88c3 0x15ce5258ce90bb2 0x1fb2301c54b10b5 0x133c4d489c7159e))) (q (q (w 0x8f457689a910b6 0x31e45e983d9046e 0x18343088573140a 0x196432186791496) (w 0x2cca11bc5210cea 0x8f64328861146e 0x1a40bf851d1351 0x152c097838b00b6)) (q (w 0x56c2a9405b847a 0x3c402d4553800e 0x196411b810b01ea 0x3d416286750c86) (w 0x1184308860d0196 0x27417582df065a 0x8f202dc2e91736 0x190c34085531352))))) (q (q (q (q (w 0x3d430686110cea 0x32c162805b0752 0xba41968b9b013a 0xe44375405b85d6) (w 0x2841c58001046f 0x2e6c02d805f00c2 0x11a02dc0cb013a 0x28ba023c00700de)) (q (w 0x10644f2409d855a 0x266c4d040cb9212 0x24b40da8362847b 0x3d45c143638ffe) (w 0x15ce394899688c3 0x25ba33ec49104dd 0x297c68643ff87fe 0x35ac2a54681845a))) (q (q (w 0x4bc0bc46af85ce 0x1186230854a8f1b 0x8c23e8c53302bd 0x16c19b492d8b76) (w 0xae0158e36934b 0x26a64e082771975 0x4846828b2b11c9 0x3d443b88d710ae)) (q (w 0x1a0465f897693a3 0x8b41758adb04ee 0x32ec0e946818622 0x353c57a497799b6) (w 0x344e080d71352 0xce43408b729383 0x30aa340c2eb066a 0x1a040b5858f0b7e)))) (q (q (q (w 0xbac00489c10672 0x2f2c6f78cbe9383 0x8b42df830d0bee 0x17de1758339066a) (w 0xc542cf83a70015 0xce419a822d0c7a 0x34dc4b94a1d85d6 0x8b410a800b143a)) (q (w 0x18f418a859f0672 0x6824b9c2eb066a 0x25cc0e88cc5074e 0x167c19c822d1382) (w 0xcd42fb863d062a 0xe9c662497385d6 0x25cc14d821119b6 0x17dc31e859f062a))) (q (q (w 0xbac19c8335045a 0x30f465482188bef 0xc5e0f383171b1a 0x65a4a0c9411a75) (w 0x163c18680010c1a 0x216c04282e2832f 0x26340b182ad0ffe 0x17e400086170902)) (q (w 0x167c33f80951cea 0x2bd431e89e309c2 0x17c376822f032e 0xe4407a815300ce) (w 0x42c1c0812f05d6 0x250400041978bee 0x21e44088615033e 0x4bc08581970e86)))))) (q (q (q (q (q (w 0xe442fb80f51382 0xd6c04a8a9a832f 0x29c40e381f31812 0x26340b182ad036a) (w 0x343408584e10902 0x2bd431e8b850b3e 0x96418680010c2e 0x74c0308069163e)) (q (w 0x27040cb8adb047e 0xc5c2fb83a70722 0x1b7c103419785d6 0x4bc56d823f13a2) (w 0x25741718121011e 0x206c38f819f0d86 0x302419d83590772 0x21e4156821b041e))) (q (q (w 0x18440008d0f10ae 0xc5c0cb85a10c26 0x3d44e082eb0636 0x43c2fb83a70722) (w 0x43c4bb41978bee 0x65e2fb81970342 0x2f520e3c5d914a1 0x308c304820783d6)) (q (w 0xc5e0ac8886841f 0x17de1e786591481 0x2f922fcc9a50665 0x3418b45538aa6) (w 0xf3c25a8c32862f 0x1b7e2b283d88cff 0x834443c35b0bf1 0x25060438808841b)))) (q (q (q (w 0x2e9a4b9c3550245 0x193c31d49a58752 0x28761e98a7a93a3 0x25da51bc0091cd1) (w 0xf5c2fb49778342 0x25fe004897e8bef 0x270a510ca2114fd 0x7046b149c3801a)) (q (w 0x117e0cf845e9483 0x19fa023c1e5008d 0x282c5ae467f87ae 0x97e215825e94a3) (w 0x2a02215c3cf0931 0x72c60c4499879e 0x71e2ea81c694bf 0x25b2062c3c50189))) (q (q (w 0x300428a496d84d6 0x287e5028a1e8a2b 0x10aa53dc6610129 0x3543da442b87ae) (w 0x2626085898894ff 0x2530ca610315 0xe8c65f4a818c2a 0x56c4c24a9b874e)) (q (w 0x1a1c22e8c4c930b 0x175c2ea8a9b07b2 0xd144284a9b8c9e 0x13400c82dc963f) (w 0x2d266898e489667 0x24b25aec1f30bf1 0x113c21b492d880a 0x242c51c8b88886f))))) (q (q (q (q (w 0x1640c04b61920e 0x23520b0c16502c2 0x23125c1c81706a2 0x2e1642b88e50292) (w 0x62a5c4c14915f5 0x190231ac6351c96 0x5925d2c4bf05de 0x1064516416580be)) (q (w 0x2e9e4cd818a945b 0xcac19482f905b9 0x64c0be81229767 0x24344a288a2976f) (w 0x2ee658f88669147 0x219a59acb351159 0x15b25ddc8611996 0x219c40687ed068e))) (q (q (w 0x15b642d886110a2 0x216c47a80cb11cd 0x216c22588e68197 0x23cc3cc890c977f) (w 0x1ffc6558a169783 0x242420c885b11ce 0x2d4250bc8f511ce 0x1fb2141cd770506)) (q (w 0xae432f4bc78572 0x2f566a1885a9797 0x206c4798e291cc5 0x41406f4be391da) (w 0x5860b0817a81bf 0x138a0bdc12f0a95 0xd341df447788ee 0x1cd439b81dd17e2)))) (q (q (q (w 0x15940f04beb8d2e 0x34c0eb864083c3 0x10d4273851b01ce 0x15964c384bb0062) (w 0xdd4029826714bd 0xd44433437586ee 0xcec65e8bef901a 0x5b61fe816c97e7)) (q (w 0x2fd60188cf309cd 0x1bb25fbccdf1855 0x3a45bc4bfb8752 0x2c4c186864096f3) (w 0x197a176c2ed097e 0x217c4f64b13978e 0x22f4542892690bf 0x9f41408688950b))) (q (q (w 0x7b45ed89ec9803 0x9f41408c4d0a82 0x28ba601cc010a66 0x100c19d857b0326) (w 0x300c5ce867913da 0xa040f682a1189a 0x3004299854104fa 0x300e20c823a9803)) (q (w 0xc4e09583130249 0x27b2602cd131c95 0xe5c41c4c098baa 0x306612386a89823) (w 0x22ca60dc1a30fe9 0x30544034c1f9bca 0xf3c2c58bbc984b 0x12445c7458b879a))))))) (q (q (q (q (q (q (w 0x2b445d184e6971f 0x9ec1c3805b1762 0x2eba615c3a70d12 0x7b4615815b03c2) (w 0xe2c5d885e11102 0x7861d3868904f6 0x15ca615c2ad0c49 0x11d44338cad06a2)) (q (w 0x184c25480f50a96 0xc4271847b07e6 0x15d42bb8193196a 0x7ac0f087810b16) (w 0xe1c2f08ad11102 0x1a2413d838b025e 0x7b423b41e1874e 0xe9c5d885410986))) (q (q (w 0x11ee0f0853304f6 0x25fc23bcba308ed 0x18540f681e10a66 0x18441d3847b0d0a) (w 0x12a44d484768953 0xe9c0f6847b0d0a 0x324223bc1e10a66 0x220430282570a2a)) (q (w 0x11ee0f08533074e 0xe9c02c8c0104fd 0x342c129838b02be 0xe9c0f58a730c2e) (w 0x11ec0f085330a92 0x2ec40af427f88ee 0x33c430b44a98716 0x12a41c5805f070e)))) (q (q (q (w 0x9ec2a08bb10986 0x11ec23b827f0502 0xe9c0f085490a66 0x7b45e789ec84ff) (w 0x7860f0827f0a66 0x9ec34485490fa1 0x336c0d08b731382 0x8a0f0c3a703c2)) (q (w 0xd44405427f956e 0x11ee1fc873688ef 0x110622084490bcd 0x12a6113821f0b59) (w 0x13746a383110acd 0x233a28acd770db2 0x22f22a0c8d10b02 0x91c4c8458b989e))) (q (q (w 0x220637382508fa3 0x14524bfc7f11571 0x306c42845158506 0x27060a481e29353) (w 0x10825b9ca770c4d 0x1654222827301c6 0x1086042822881c7 0x11164708865100e)) (q (w 0x9e2210c2ab0841 0x24c4517427584ea 0x20ac0cf886684f3 0x1e6c2e889449803) (w 0x306e21782ad16e6 0x281c5f78aa30715 0x1bac2678a2f0722 0x108423a4aa3855a))))) (q (q (q (q (w 0x30f60048c9a9863 0x103a620c1bf0a85 0x1dda01fc3e7007e 0x43c55f43e7855a) (w 0x217c0cc88408eef 0x1fc42bd85771462 0x48c37685310326 0x28c63f88b089083)) (q (w 0x1552584c71f1a75 0x4fa627c2ad0cca 0x2a2a4e4c9971392 0x12ec28d81390f5e) (w 0x13fe27f8b368f5f 0x138a62fcd731089 0x32cc44445b58b6a 0x672632c1cb039e))) (q (q (w 0x2046af432f865e 0x336a040c1330242 0x10645c34c678752 0x68c46a89010292) (w 0x23cc4048adb156e 0x284031809700be 0xc34493852f0ee6 0x28b2050c92910ce)) (q (w 0x23cc25589010346 0x393c433880911aa 0x26c01580a3192a 0x249c494807d0142) (w 0xaec59188088057 0xa7c61c82a10fc6 0xcec1848867123a 0x68c15c8a2e8143)))) (q (q (q (w 0x1a22184c8670147 0xc24404803715da 0x2b0c1bd865507b2 0x1a4c131827704f6) (w 0xcdc56a833b0142 0x1c108810f1892 0x2e2448040a1923a 0x62406388f304c7)) (q (w 0xbe411186f50c2a 0xeec1218a79058a 0x1c7c1bc8377077a 0x1b1436189dd1432) (w 0xc3418d89291236 0x9de493836910ce 0x1dac25584bb04c5 0x219c479871309ce))) (q (q (w 0x185453c4263924e 0x2d8c38f870b06f2 0x1aec37b810105b6 0x238c44880bf000a) (w 0x18e402483690636 0x40600b86290ee6 0xb6e1bc870b1611 0x40405088ab1bda)) (q (w 0x1f407a826305da 0x18a413b818b0242 0x406493836910ce 0xb3416b822314c9) (w 0x24a431c865f1492 0x246c47188910202 0x2502080c92710ce 0x185448688f31882)))))) (q (q (q (q (q (w 0x24741cb8849162a 0x21243a0890084c7 0x9de09781350292 0x2e3a184ce511011) (w 0x310434488090bf6 0x24344798a4f0a92 0x62c58a86150d92 0xe44433891d04c6)) (q (w 0xaa131c3971092 0x18a413180a1053a 0xae43382770202 0x2860e581cf0bd1) (w 0x35ea080c1bf0f11 0xf6c01a426396c6 0x6dc04e88a8806b 0x334a13bc82906a2))) (q (q (w 0x234c218852f8a7e 0xe741ca875d108e 0x2fac478888b1cc2 0x1c7c49e848d117e) (w 0x15bc1a484ef09ea 0x1bac233855d1452 0x238444682ad013a 0x20a40db88a9122e)) (q (w 0x364c343469384ee 0x22fc1c8833b03e6 0x15bc1de83bf16ae 0x22a423a8729036e) (w 0xe142a946bb86d2 0x23c4336888b047e 0x25c42fc8b3f03e6 0x293c1c882ad0a42)))) (q (q (q (w 0x23c21c2c8a90a0e 0x1a8c43587990c1a 0xe1446986bb072a 0xcec1a68349117e) (w 0x1bac2ae856f127a 0x238444682ad013a 0x20a40db88a9122e 0x1a4c29082771252)) (q (w 0xe161a1809c84ef 0x15be41481b71152 0x9a44698b5d0d49 0x1cdc3518693872a) (w 0x14944f884951252 0xd341a883490a46 0x119c28385550676 0x2384446809d0dd6))) (q (q (w 0x23fc0db88a9122e 0x24f43498bea8d77 0xcec1a489f10e3e 0x27437585070aba) (w 0x245c470888d055a 0x13d427781b71152 0x20a435d84f71252 0x9de2b788bf04ee)) (q (w 0x9a44698b5d0521 0x1cda2b7c8a9072a 0x119c2aa85230912 0x133c4e3895710d6) (w 0xa8c2b7865e8d27 0x15be28389f11152 0x1aee153834d145d 0x152c0988c41108d))))) (q (q (q (q (w 0x23c34d869101ee 0x24a4114856f0116 0xd441a483b1117e 0x1aec48c833b0686) (w 0x245c4328421100e 0x6b423a888d11c2 0x9dc48588a91052 0x22a40d6809d173e)) (q (w 0xaac569880684ef 0x15be13b88a91232 0x245c4468ad30889 0x15bc13b88a91232) (w 0xe2a222c1ad08ea 0x6ec0ab817d1306 0x2c40b9812c8adf 0x14e460b898d0086))) (q (q (w 0x14e60dd860d0ade 0x1a6c53081310d21 0x14dc358456f8682 0xcec1c88539140a) (w 0x1bac48c8277013a 0x154a358c8a9035a 0x1ac430683171116 0x211c1ce856f117e)) (q (w 0x281c13b89190a72 0xbfc1c8833b099e 0x22c03e809d0dd6 0x8a404988f1011e) (w 0x6b415688e108ea 0x14e64548917111a 0x357c2a58103137d 0x24945ab821f0d36)))) (q (q (q (w 0x14e446983950c1a 0x22c04e86eb05fe 0x8a404988f1011e 0x6b415688e108ea) (w 0x40e4548917111a 0x2d4c10f83210f85 0x22a448b892516ae 0x18340d688d30f46)) (q (w 0x11f44ee88d3072a 0x23c404e86eb05fe 0x238423a82290126 0x245c44681ad055a) (w 0x3040f145399152 0x262404a45538a96 0x3f445f88a50c22 0x242c0a1854b01ea))) (q (q (w 0x23fc13b8445035a 0x188c2f1818e8adf 0x89c29381370522 0x24940ee839f043e) (w 0x133c3b5890b0c1a 0xbfc28389f1149e 0x24c478809d0dd6 0xab447084750452)) (q (w 0x245c4468445035a 0x14e41b487191152 0xfc07482be8523 0xf64021812d016e) (w 0x1cdc03c806d098a 0x6ec24a85c5046a 0x9cc4238c2b0c46 0x245c4708265073a)))))))) (q (q (q (q (q (q (q (w 0x293c37582771232 0xab42ae893d0a0e 0x22a404e833b1216 0x23fc1488445035a) (w 0x360c047808b0d42 0x24c47881030ade 0x238423a822900fa 0x22a448b81ad055a)) (q (w 0x1004365403f911a 0x26345b98555098a 0x15bc348803f0906 0x22c04788f10206) (w 0x11d449e82290126 0x238444682ad0aba 0x242c4548919122e 0x154a01fc445035a))) (q (q (w 0x40e267876b0286 0x1044290896b0475 0x146211ac51f0a36 0x1b0c208877514ba) (w 0x8d4097818b13ca 0x23844468c30846b 0xfc40381ad122e 0x89c159403f9152)) (q (w 0x293c5b98c2b0802 0xfc43242778a0e 0x11bc2668276807f 0xaac24b893d159e) (w 0x9de2ae87750ef6 0x1402148c60f007d 0x11244c942b389ee 0x11162f98688873b)))) (q (q (q (w 0x3ec2a5836d064d 0x252237c4750e0e 0x184c5ec838f00b6 0x14e40d6817a8a73) (w 0xfc003800d04b2 0x2f320bdc86501ea 0xe2c07380d5021e 0x3d42a5812f071e)) (q (w 0x12241ee8c468a73 0x1e0c55886cb03e2 0x148c28188f10d22 0x18540a185251656) (w 0x245c470888d11fe 0x133c3a98925007e 0x115422780b28aa7 0x942a9851d0876))) (q (q (w 0x2442a5804d025e 0x23c4363880705ce 0x10ee29080f5035a 0x10ec3ae89c30aa5) (w 0x1dd40268a910122 0x15742a582e711e2 0x8fc14c829d0c2a 0x3d40d6803f0a72)) (q (w 0xfc307817b10ca 0x4bc2a5886482f7 0x14e607a81ad0877 0x1eb41508d851849) (w 0xe44657855d0cbe 0xe2c478805b0662 0x184c30a828b071e 0x6b429c803f04b2))))) (q (q (q (q (w 0x4dc1d488468663 0x14e453688fe8a73 0x133c50388650242 0x322c06b80f5035a) (w 0x242c198875d01a6 0x482198c03f02f6 0x14e647081331666 0xe2c5f48b9b1885)) (q (w 0x83449445538712 0x34f45538351117e 0xe441d183a71492 0x201c56988290aa6) (w 0x246430a88f10d8e 0x1c7c0048007007e 0x3d42a5812f0aba 0x5ec485833110ca))) (q (q (w 0xfa0bdc1ad0522 0x4042a143318c2a 0x78410341019232 0x824443455384a6) (w 0xe1c57b8cc10b0a 0x272c01f456f97c2 0xc5439685848d63 0x24642b782590d62)) (q (w 0xc9a18acbe1007e 0x22fc56b80fb0a72 0x5ec4328553062a 0x211c51383970736) (w 0x201c56981011052 0x133c15c89d3140e 0x22341488a2f027a 0xe4401f8919122e)))) (q (q (q (w 0xc560d88ba08203 0x23404881030d41 0x141c4e684191806 0x141c4e68c4708f6) (w 0x14e630a88f088f7 0x245c470888d08f6 0x14942aa84cd007e 0xa4449281ad1452)) (q (w 0x8fc14f447b90ca 0x1ac64b0886a8adf 0x1a5c2008e731631 0x219404881210d62) (w 0x104420e851d025e 0xf6c49a826f0a9a 0x1e2c48b88e1111a 0x27342ae87ad027a))) (q (q (w 0x14842678a070a0e 0x6b42aa8a29099a 0x2484330847b11fe 0x2d142d18b1c8d8b) (w 0x21922d1c5fd0a9a 0xfe436586af8d5e 0x6b448b88e1111a 0x234c07a88f1099a)) (q (w 0x10ec28e46f582f6 0x3d437a89350822 0x14842aa86c509d2 0x248430a88f10b46) (w 0xfc23d88ff0c26 0x1e7c0d68a29124a 0x15743d68507139a 0x146425a8aa88877)))))) (q (q (q (q (q (w 0x1b162fd89190822 0x3d40bd86af11a5 0x1b1449a83db09d2 0x32bc2d18b1d0d96) (w 0x245c470888d1242 0x1e7c4e6855d0f5a 0x28a426685210a0e 0x24a4279847b11fe)) (q (w 0xfc30981ad0aaa 0xfc29c843b124a 0xcc53d417b8522 0xce27482cf066e) (w 0x5ec01f848d0a71 0x13b4182897882f7 0x1d64334826d07fa 0x1c7c09e89550776))) (q (q (w 0x84c53d42918aba 0x184c01f42cf8422 0xff657c8c46807f 0x152c524836d08e5) (w 0x4060808a488877 0xe442fd8ce914a1 0x28bc32f86250676 0x15743d68483035a)) (q (w 0x201c5948c5888f7 0x242c48c847b0572 0x40223dc03f02f6 0x3094569882906a2) (w 0x246423d8929195e 0x242c2ae87ad035a 0xfc19888f102f6 0x242c0d6810088f7)))) (q (q (q (w 0x2b4c414410182f6 0x24642e38351184a 0xfc490817b1216 0x2f6a01fc33111e2) (w 0x15d433c89ed0a66 0xcec01f89291992 0x5ec48589190202 0xfe2ae87ad08f6)) (q (w 0x4063eb80870fc9 0x2c1a0bdc1490319 0x14fc255851d0822 0x186c336418d86aa) (w 0x6b6283897b193e 0xcc630a82ad0001 0x287a23dcc410fd1 0x2c6c32f4539896a))) (q (q (w 0x14546048a1a8b47 0x202c1c88a9c8d5f 0x203458b8a491996 0x310409a880a8d8b) (w 0xae43f484610deb 0x1bde4068823077a 0x202c31385491661 0x1bdc385c3970762)) (q (w 0x171c362833b02de 0x1bd437f46c59056 0x1bdc15c88150fd2 0x19e42e2870b077a) (w 0x1c7c40688230676 0x11ea37ac55d0f5a 0x2c5c517880b0572 0x2a6238cc80d1046))))) (q (q (q (q (w 0x31043f480810842 0x171c405869b104a 0x1bdc3858397072a 0x20ac0b7834b069e) (w 0x203c38c833b0dea 0x203441188211032 0x1b342ae87ad0e3e 0x15242bb408188ea)) (q (w 0x1bde0c986ed0deb 0x189a040c03f0102 0x205a38cc669076e 0x68c23d40818102) (w 0x11ee40688230dda 0x162650e85890791 0x1cb629986110045 0x15d462c8c310fd1))) (q (q (w 0x206440785890e5a 0x20423d88231042 0x16263098813101a 0x1b6438585c71055) (w 0x1eb469d83bf0676 0x205c156855d0e3e 0x1624412808108f6 0x11ec36288168e17)) (q (w 0x20943e787ad0e3e 0x1c2c540447b8b12 0x11ec28a80808b13 0x2042c48a0f0aba) (w 0x5c3b5841a8103 0x206c3d584cf0a96 0x2084407803f17a2 0x27b41fa86f70a42)))) (q (q (q (w 0x14cc40e81371046 0x106e2a4880b101a 0x1c61b860d1731 0x279c0cb81110386) (w 0x119424f866b156a 0x27b4299841b0046 0x106e04088230a92 0x208c3d585391039)) (q (w 0x13fc26b8bbc88f7 0x24c00086130c1e 0x129440d880b08f6 0x128c4fd8c59094e) (w 0x120c37b880d1046 0x262a23dc41b0aea 0xea4557449f8572 0x1fa40e18483093e))) (q (q (w 0x106c23d85750aee 0x144c01140818102 0x11ee06186328837 0x127e29185250d95) (w 0x207a0c4c189007d 0x339c5f044a58102 0x1fd404388b08a27 0x202404388f28a73)) (q (w 0xb9c09a8e2c8b13 0x19ae1738da30a96 0x112362c0fb0101 0x139409486e9004e) (w 0x131e09b84c68253 0xfa272c641007d 0x347c38846419a62 0xb341bb46e990b2))))))) (q (q (q (q (q (q (w 0x24c0bd43778732 0x97e12f8ae482f7 0xfa1ccca4b1b41 0x42c1b3463d8c7a) (w 0x20240d1865e8e17 0x249c4e789008e23 0x2a2c5868b408e5b 0x243462088488e83)) (q (w 0x21d40f1849f026e 0xf7434884e30956 0xff42c4809107b6 0x224448d88e30e5a) (w 0x10640818923123a 0x1dac48088f3124e 0x1d422c4c60f099e 0x24344048d971882))) (q (q (w 0x281c2c4848d0922 0x1d044808023099e 0x18542c788f3123a 0xe2c56d8b8b071e) (w 0xc222c4c8670092 0x24744ce842f0346 0xc262c48c0110ce 0x11d43838d6705cd)) (q (w 0xa7c04d893a8b13 0x3d455d872d8542 0xe4432f82a10b12 0xe3c16288c110ce) (w 0x32c22c4cadb0716 0x68c1d288090416 0xe2c5c58589133a 0xe3c18489b310ce)))) (q (q (q (w 0x197c5818c008613 0xe4414f827d1962 0x1c422c4c2110e5a 0x1cb443385890136) (w 0xe445e6830b0422 0x16261c580090612 0x1dcc06e80e709cd 0x2443d540dd8b12)) (q (w 0x12bc5528867133a 0x32cc31985e704d6 0x183c49385810832 0x294c3cf83a91092) (w 0x238c480813d0a0e 0x124479828906d2 0x185401f82c50716 0x39e06e83091246))) (q (q (w 0x12ac5368b151219 0x160409e8a530c66 0xa2c073860f124e 0x248c162858901ba) (w 0xff206ec309007e 0x1b941ef8731158a 0x1064558824d154a 0xe3a073c13d0f16)) (q (w 0x1acc01f40dd81ba 0x13ee27d803e8613 0x2ee42c4cbc7145d 0x28c40118d968d67) (w 0x14c428581931ac6 0x365a285c1230dda 0x24c5d346e590be 0x1fb40cf87e88e23))))) (q (q (q (q (w 0x6cc0d1880c8e5b 0x2d3446741b38e5a 0xb4c19e83748e5b 0xa3c59d43758446) (w 0x219a398cb4305a6 0x12ec01f474198fa 0xbd631482f48977 0xfa31dc63b007d)) (q (w 0x18a42c347519366 0xbce31482f28b0f 0xfa261c6290985 0x12dc01f464f8c9e) (w 0x12fe25f803e896f 0xfa31bc637007d 0xbbc01f42eb85d6 0x1d7655b803e85df))) (q (q (w 0xfa2c6c6290b19 0x2d4401f477b95ea 0x1e2656a803e8f07 0xfa3d5ca1d007d) (w 0x18a45e247e596ea 0x204e3148b9c900f 0xfa1e4c3c9007d 0x18a45e7481995ce)) (q (w 0x211e495803e9053 0xfa42fc629180d 0x2e5401f48659826 0x22363148bd0910f) (w 0xfa450c8a1007d 0x6bc01f44c18982 0x22963148c20835f 0xa2a454c9e3007d)))) (q (q (q (w 0x2e5c01f428b8c52 0x22fe3148b249157 0xfa469cb8d007d 0x333401f48e1942a) (w 0x23fe545803e91e3 0xfa485ccdf007d 0x336c01f47b78f6e 0x2466626803e922f)) (q (w 0x1612490c62914e5 0x4e401f45858c52 0x2496682803e8273 0x2b1a494cae3007d) (w 0x35dc01f492b8c52 0x1b6636c803e9277 0x321232bc657007d 0x18a42ac49418c52))) (q (q (w 0x25863148d908ab3 0xfa215c42b007d 0x91401f422f845e 0x25c63148e6c848b) (w 0xfa06cc62901b1 0x5ac01f49799cea 0x8e011803e82d7 0xfa4c1c987007d)) (q (w 0x18a45e641a18342 0x213e427803e930f 0xfa4c5c6291b0d 0x18a4499499395b6) (w 0x26763148c6a9267 0xfa4d9c9d1007d 0x18a462149c39436 0x83e314820e939f)))))) (q (q (q (q (q (w 0xa1a0cbc197007d 0x2a6c01f42878c52 0x1a06340803e93a3 0x2f624bbc977007d) (w 0x18a45b049e38c52 0x283e3148ba293cf 0x81a50ac62919c9 0xa0c01f42078c52)) (q (w 0x159e2b3803e8507 0xfa2b2c565007d 0x137401f427f84fe 0x28665a5803e89bb) (w 0xfa176c2ed007d 0x2fdc01f4a1b974a 0x287e633803e943b 0x30f2015c02b007d))) (q (q (w 0x145401f4a278c52 0x195632a803e8a2b 0xfa516c6291581 0x1ebc01f43ef87de) (w 0x154e31485528f5f 0xfa357c6af007d 0x18a4289441b8836 0xfe285803e8a27)) (q (w 0x365a228c93108a1 0x9ac4c8450b92fe 0x1cd43ca81dd0ba6 0x30ac313844d0802) (w 0x238c4488a4f13e2 0xef2226c2ad1236 0x1a6c1ca837304ce 0x1ca41a0833d063e)))) (q (q (q (w 0x30b44c443738d56 0xe5c524462986ba 0x37f466588f292ff 0x29f41c54a3191da) (w 0x12ec57848d391a6 0xaf415d800e94a3 0x2976241819c857b 0x3572530c16f145d)) (q (w 0x23bc539c5070b02 0x345c2f44a7991da 0x2a2e283879f1542 0x11d254cc99d166d) (w 0x12ac5c44a9b8de6 0x23442ad88ce953b 0x218c51a8c6c954f 0x171c64f4aa990c2))) (q (q (w 0x18941ff8622955f 0x233c70b88ac87ff 0x12546b74ab791a2 0x1f1e3e38d749577) (w 0x2b0646487991189 0x24aa562c2d3137d 0x2d8c5f84ac7847e 0x113c2b28b0095ab)) (q (w 0x2142227c9830976 0x155a0cac833032a 0x20522abc8b915a6 0x22d20cac557032a) (w 0x155c40a81b713f6 0xd920cac9a9032a 0xf6c40941b78622 0xd963e085768623))))) (q (q (q (q (w 0x1eb419d8ac90c4d 0xae42ae8a61145e 0x15d43fa81bd0906 0x6542a489fb0aee) (w 0x1f0629a80228aaf 0x1a2240ac1bd0aed 0x217c54c445988b2 0x2986042868a9353)) (q (w 0x231254cc2d308e5 0x1bfa4bfc83912fe 0x28245214ac9872e 0x2b5e19d86d89487) (w 0x6660cc81370e21 0x2b6e1938d590649 0x22b4459823d10a1 0x27840d2801295c7))) (q (q (w 0x2b9e306802295cb 0xa52398c731133d 0x35a434d81f50552 0x154409142a9830a) (w 0x25ce53689728aa3 0x6bc0c480d51251 0x56c47888aa81ab 0x24943d741af81aa)) (q (w 0x62417788f110de 0x24a20d7c1af01aa 0x19c478886f01a6 0xbbe25d89830a36) (w 0x6bc25d8b6f0ead 0x142c33e87f48eaf 0x259c36488b5139a 0x214462a8c8f08e2)))) (q (q (q (w 0x335450c88ad1066 0x17d413f80d310de 0x163c2de8895061a 0xf6c07a87571162) (w 0x148447888471252 0x65425d81af05de 0xbfc38b41af9172 0x34ec1f38273044e)) (q (w 0x1ca42468b3f132e 0x4fc3bc8a4f0efe 0x22c43cc88b484ff 0x3d44c042ef832a) (w 0x17d61a283ba8b7b 0x1d5e23a87290771 0x26423d7c53313f9 0x15241d74895855a))) (q (q (w 0x167c0f7868513fa 0x18821d7c59d03da 0x67c551459d8906 0x42c441882304ba) (w 0x130c27380f5021e 0xf443078001146e 0x351c5e483d707aa 0x1edc0f781e903da)) (q (w 0xf462cc859f075e 0x24542c083111699 0x351c48e83d707a2 0xebc3db813d0f16) (w 0x7b469585990b3e 0x2df2188c1ef03d2 0x182c1ed89150832 0x24c14a81f30b86))))))))) (q (q (q (q (q (q (q (q (w 0x23aa1d7c59b0b32 0x27c44e683af0c22 0x184c00082ad0a0e 0x7bc0f48bc90622) (w 0x37fa188c8f903da 0x7a40f7833b1496 0x154452441e983da 0x27f450585490722)) (q (w 0x280a0f4c31103d2 0x1ebc0f441ed8c2a 0x7be19d846083d3 0xc460f482c10cbd) (w 0x2541d7c10f144d 0xf5655d8a2887a3 0x2a42160c1e90581 0x222c04a43d78a42))) (q (q (w 0x4156831088c3 0x28a2188ca0b0722 0x1854475848d0582 0x24144fe85210622) (w 0x3440bf41e983d2 0xabe1578a608583 0x2782188c1e915a5 0x26bc04c85998bbe)) (q (w 0x5a42a48b108b37 0x214c2ba88590a42 0x12ac23281970976 0x2c3a2cfc1e902c6) (w 0x204c218848119c6 0x1d0c27081630b3e 0x167e0f480d71116 0x28bc19d867517dd)))) (q (q (q (w 0x15d425181b3178e 0x42c2cf84d709aa 0x1ebe30886ac8b3f 0x1ebc4338bef0565) (w 0x42c5c9885b195a 0xace2cf83cf09ae 0xc3436c832d11c1 0x10cc2618611012a)) (q (w 0xacc2cf885b0862 0x1ebe06b888b0e86 0x218c517834904ed 0x215442e87ed0c1a) (w 0x2e4c42d8cad1096 0x4198810b0b3e 0x263424042778c2a 0x1ebc13b83318132))) (q (q (w 0x222c27087430566 0x2ef213bc1e901ae 0x167e26b82b389aa 0x12044c6849d0c1a) (w 0x67c173449d83d2 0x127403e80991022 0x42c44580d701ea 0x64c6be89ae893b)) (q (w 0x127407a82e703d2 0xb9a3d7c07d04ee 0x1ede03e827701ea 0x1edc0c981790a61) (w 0x9dc24e805f00ae 0x15e3d784d509b2 0x222c02b86150149 0x1ad202bc277093a))))) (q (q (q (q (w 0x17e0098be50676 0x6cc35ac08505cd 0xccc2fc8c808f5f 0x19d467486790462) (w 0x1ebc3f483511012 0x6cc51786110676 0xab4085827701ea 0x15c24086150002)) (q (w 0x1d9a02bc277093a 0x1fdc399849d8292 0x6cc35a85a30ffa 0x17c218806900ce) (w 0x12ac30a8001055a 0x12744a6405f8822 0x35c07a805e893b 0x15c085888b04ee))) (q (q (w 0x185404e800080bf 0x9dc06b8811033e 0x67e19d810b1116 0x23844468a0f0d59) (w 0xd9a3d7c611061a 0x352c05982391b12 0x2e4a1b3cac30c12 0xd9a304c1930af6)) (q (w 0x26430a84790f5e 0x17421984310852 0x17c196810b01ae 0xaca0cfc057033e) (w 0x272159c813141e 0x254486881f06a2 0x19e431b81c686cf 0x30142a541c78cea)))) (q (q (q (w 0xf640e383671882 0x222c1598197096e 0x18240f484650002 0x10cc30a861108f2) (w 0x35c07a84290862 0x17c02b810b04ee 0x222c0cf8be5033e 0x19c0bc405781ae)) (q (w 0x7a4198405f80ba 0x67e4f5854a80cf 0x15a0e3c1bb0fe5 0x36e4517405789c2) (w 0x9de25182ad010a 0x1fd44018e171009 0x9840f582f28567 0x2012130c9e31372))) (q (q (w 0xd8a198c8630fbe 0x177c09943638f7e 0x1f4014874313c2 0x4a1b3c0d701ea) (w 0x1d0c4378747055e 0x67c2908a288867 0x2b20cfc00106c6 0x16040fe80ad8b8a)) (q (w 0x15b4676886116e6 0x6d4198819f10a2 0x263400084330212 0xd9c24086150906) (w 0x3d430884cf140e 0x12ec02b80d70956 0x7a427084b50c1a 0x7f40568866833f)))))) (q (q (q (q (q (w 0x21845438b730b02 0x1fb442d897519da 0x2022056c85110c6 0x2abc2e2856b187e) (w 0xabc40282b30b02 0x27dc0fe813d0f16 0xabe23a870703fa 0x200c48381a50d69)) (q (w 0xace57582e6834b 0x2b40d282af032a 0x4308855d0f5a 0x3d40cf80670c2a) (w 0x12d427080570956 0xaca056c60d0976 0x69408482af036a 0x12ac07a80010866))) (q (q (w 0x30c16c419f81ae 0x18cc583804d05fa 0x54173854b0ad6 0x21bc0ca88bd0b16) (w 0x4f4529886d115e 0x67a157c47d155a 0x2b421886110c2a 0x67e25d80570c1a)) (q (w 0x21cc2c08b071589 0x34ba159c77d0e8e 0x190c4128675068e 0xcac318833b03fa) (w 0x171455b82d319fa 0xacc0128109081e 0x2ab430a82610002 0xabc383878b14a6)))) (q (q (q (w 0x263423a813d08fa 0x35c25580f5033e 0xf6428b841109c2 0x10c430884b5084e) (w 0x12ec02b860d015a 0x278c429419f83d2 0x18cc2f682d3047e 0x11f451a8a53155a)) (q (w 0x21444318861027a 0x104428b8611033e 0x35c25584bb015a 0x2eea056c60d00ae) (w 0x23840cfc867163e 0x9862ae87cf061a 0x7b616281ed0655 0x11d438380f504c2))) (q (q (w 0x15c306885110c2 0x3d40f6863c84c3 0xc34130864310a2 0x15c43084750e0e) (w 0x19dc43341ed8c1a 0xca455785c50676 0x185400081fd1c2e 0x35c07a81ed141e)) (q (w 0x1e2c23a870710c6 0x15c4288861027a 0x7b6308860d015a 0x986459849d1159) (w 0x17e0c9805f0245 0x71e39981c70e41 0xf4c06b8a0f1779 0x2b4270881309aa))))) (q (q (q (q (w 0x1f6c5d942af8c1a 0x2bac042808f0ff2 0xda402486150002 0x11d42a582e70e0e) (w 0x2ff431b8bbc8567 0xcc6033842900d2 0xcc41b1c6110565 0x12dc0f6860d01ea)) (q (w 0xcc602b84e1055e 0x1b40dd81170e11 0x7a44c6809900ce 0x103e25b836306cf) (w 0x153c214806706c5 0x2b407a8331081e 0x138415784b703da 0x35c02b80070222))) (q (q (w 0x281c3998a808663 0x30141b38363899e 0x26c21b3c4b70a96 0x71c39981190236) (w 0x4bc60286150002 0x3d4267854b140e 0x12dc4c683628233 0xcc41b3811903d2)) (q (w 0xabc0f680ad01ea 0x15c003811109c2 0x26344d7411981ae 0x7a408c82af096e) (w 0x17408b83d8838f 0x17604c80670852 0xabc25b81c7135e 0x35c003811109c2)))) (q (q (q (w 0x7a402b81190326 0x7a44c6805c80cf 0x2b9408481b480bb 0x2b407a83628133) (w 0x35c0f680670132 0xb9c0428a80822f 0xcfc19440138026 0x7f43fc87e90656)) (q (w 0x1c1c0268aeb010a 0x69423a854b05ce 0x5408486150002 0x26408b83690026) (w 0x7b402b80d701ea 0x4e15780670c22 0x9840c889db0715 0xb7204cc8b3116a))) (q (q (w 0xb0c1b882f91186 0x7f44c8832b0652 0x1c1c097804d0132 0x152c173876b0de6) (w 0x5425584cf08ea 0x45e15085a28133 0x45c09787670241 0x26447d849d119e)) (q (w 0x422a80b30542 0x185413a8411087a 0x3d40128029186e 0x183405680570956) (w 0x2634033861103da 0x7a415784b70026 0x21cc30a884e8133 0x21f42a587a3025e))))))) (q (q (q (q (q (q (w 0x2b406b80f50132 0xabc03381ed0c1a 0x2d401282be8133 0x120421e845516d2) (w 0x19c05684e101ae 0x12dc009898d0c1a 0x7a404c8193055e 0x4c014859a8027)) (q (w 0x4e30a809901ae 0x12d40b180c90901 0x1f3421e406783d2 0x126c2cf40998902) (w 0x7a4033809902c6 0x44452080a480cf 0x35c30a80670052 0x183400984e100ae))) (q (q (w 0x1acc13b82e68053 0x272033c4a30002 0x64c03340999772 0x7a40b184d50aee) (w 0x1acc159866a80cf 0x6f426a88310986 0x15ec2ba81930382 0x407a80670c22)) (q (w 0x15c01480070222 0x4a033c01301ae 0x130c36c40a59062 0x15d408f84d5014a) (w 0xa400381110af6 0x19c00980d700ae 0xa1c08f8576814b 0x58c25a84b709aa)))) (q (q (q (w 0x4440098067014a 0x35c02b8029000e 0x227c009c61503d2 0x15e00984e28053) (w 0x5f2033c4c30045 0x19a03ac0751c76 0xf62052c3d30a7a 0x7a44f640ad83d2)) (q (w 0x3260f48a048167 0x4206bc1e902c5 0x7a4007401183d2 0x2e0f4800a801f) (w 0x305a088c1e9175d 0x7a45e9411783d2 0x58e0f487e28233 0x30ca0c8c1e91525))) (q (q (w 0x7a462c41a583d2 0x71e0f48cc0836b 0x33da017c1e9005d 0x7a472841ed83d2) (w 0x9d60f48db284c3 0x2dfa13bc1e91a19 0x7a462542af83d2 0xafe0f48ab88567)) (q (w 0x27e2161c1e90a8d 0x7a44b2433183d2 0xd8e0f4898c867f 0x27421b3c1e91985) (w 0x7a43d8437183d2 0x103e0f486de87b3 0x150a213c1e90acd 0x7a41f7442983d2))))) (q (q (q (q (w 0x10ce0f486ae87df 0x106a21ec1e90a15 0x7a44bc441b83d2 0xaf60f482bc88ab) (w 0x1f820f4c1e906c9 0x148428a43658576 0xd5c01785f888f3 0xc84517402f83d6)) (q (w 0x41238ab083d7 0x126e46183c70786 0xfb65b7801307d9 0x2702285caf916f9) (w 0x142a28bc3c50786 0x141a285c3c30782 0x7f42d8853d92f6 0x236a2a1c3c70782))) (q (q (w 0x68c0d387f90852 0x68e0c98855007e 0x229a214c0f51251 0x142c42a454784d2) (w 0x2374285c61111ae 0x18542a1c8990a86 0x18643078b4e8a9f 0x27343cf85ab050a)) (q (w 0xf0409e85070f16 0x23742a183c70786 0x25aa2a7c54f11ae 0x20dc49a848d0362) (w 0x1484299853f11b6 0x20c20d8c3c30782 0x24d414288db0906 0x153a2b3c3c30782)))) (q (q (q (w 0x28822a1c5430c26 0xfa438e82bf0aca 0x12ec53488471cc2 0x1c215fc543115e) (w 0x230c41b8247072e 0x4bc0ad8155007e 0x159c46b454f91be 0x2d343c787530c2a)) (q (w 0x2d3a2b3c3c70782 0x15b629987830bf6 0xf64273832d1911 0xa1424184bb0312) (w 0x235c2b687a10ea6 0xc342b388e30c2a 0x150c45783c30782 0x159e30782bf11ba))) (q (q (w 0xf1c1e0853d1699 0xfc0a6453d91ba 0x3d429a88d710aa 0x1f942738565048a) (w 0x14f447184bb0856 0x159c44c83c30782 0x1dec24d4245857e 0x159c2a188af0976)) (q (w 0xafc122830d11be 0xafe29b8110848b 0x1c72215c1b10a29 0x29a40d88a2110ca) (w 0x10ac4718b4d11ba 0x236c49a874f0f16 0xf1c1e083c3048a 0x182c25d8543115e)))))) (q (q (q (q (q (w 0x10ac4718b4d11ba 0xf0449a874f0f16 0x91446d83c70786 0x91630688d68363) (w 0xab42a7442b8362 0x10c43ae86151132 0x10ac17687770e3a 0x22bc25d81b111ae)) (q (w 0x8c2ba41b18a86 0x10ae011851485db 0x150c457819708ca 0x53444c449b8362) (w 0x21541d48bfb08aa 0x43c08689770e3a 0x22bc1e183c10216 0x22ba0a6c0f50a86))) (q (q (w 0x5360a68543032e 0x68229bc5bf0f11 0x195c38e8367074e 0x8b410a85371436) (w 0x5343c482eb066a 0x236a0a6c543115e 0x1d4c49a82851662 0x53446e8b4d0f1e)) (q (w 0xf1c1e183c10046 0x119424d88e30362 0x5362a188af032e 0x1e843b5851710a9) (w 0x91446f82470bda 0x53446183c70786 0x24620d0c1b111b2 0xe443078b4f0bf6)))) (q (q (q (w 0x1dac07a879f0e26 0x145c0a4849d0ed2 0xf141e188550346 0x6c446c814d1186) (w 0x150c45781a11132 0x2d3430888dc8343 0x215428b876912f6 0xf0446b81a111c6)) (q (w 0x230c0d888d9078e 0x120c17641a1829a 0x273449a828511b6 0xf0c1e085170ed2) (w 0x53446181b111b2 0x53642a81a108ca 0x22620d0c3971cb1 0x19c447141a38a16))) (q (q (w 0x1e2c49b85c5169a 0xf042b5813d0c86 0x23740a683c5078e 0x14f447141a38346) (w 0x68a0d8c1a30c26 0x171433841a38c26 0x4f4321878b126e 0xf1c0d188dd0ad6)) (q (w 0x5360d8814d078a 0x68e017820d04ed 0x6c604681470315 0x8b60a680f719a1) (w 0x152a122c1b50ae9 0xbb640f885b01f6 0x315a106c20d0015 0x2acc40142bb8576))))) (q (q (q (q (w 0x244431943c191da 0x254c0c543c38b56 0xf1e242819c878b 0x126e25a84990a35) (w 0xbca0b8c1711a21 0x1bdc5c9449d8f22 0x3ae25c80ea8a17 0x6e60dc85cf159d)) (q (w 0xf560a683b507a9 0xac415b87170a4e 0x6ae0d587e68a2f 0x8a229bcdfd0139) (w 0xa540e481eb116e 0x27c423a8a590126 0x2b229ec14d0a0e 0x1efc3f88d970a8a))) (q (q (w 0x122c24684f1098a 0x22ec351879b0b8e 0x34bc134864b116e 0xa5414981c9043e) (w 0xbfc28389f1149e 0x5bc29b82ad0dd6 0x22d2278c14d013a 0x22ec3cd848d0622)) (q (w 0x150e0b782ad1182 0x11322a2c31102dd 0x2f042468a91099a 0x1b541a085451412) (w 0x13c40448db90a86 0x271c283809d05fe 0x113629b86eb099e 0x5340998da70241)))) (q (q (q (w 0x150e18680d489e3 0x201a017c02f0419 0xe9c1c5420d8be6 0x159e21f80ac8a9f) (w 0x127a2b6c1ef1491 0x281c24481b11ad2 0x534267855508ce 0x127c1fc83fc8913)) (q (w 0x4822b0c14d0ac2 0x24fa2cfc32713fe 0x8e409345a395f2 0x8e607481bd0e0a) (w 0x26aa2dfc44d1375 0x2d9c33645cf9536 0x53428389f114d6 0x186608284e68bbf))) (q (q (w 0x7a2318c10509f5 0x30c400041bd837a 0x102c2bd463d829a 0x1163828239008a) (w 0x299a06fc4bf01bd 0x5340024239829a 0x102e0a6869e800b 0x1b8a32bc14d0d41)) (q (w 0x5343b7466b829a 0x1a7e0a687348cef 0x1cda350c14d0d95 0x53436946af829a) (w 0x1a460a686908d67 0x134234ac14d0d29 0x53455244d1829a 0x7fe0a681fe8d6b)))))))) (q (q (q (q (q (q (w 0x34ca365c14d199d 0x5346c146d3829a 0x1b7e0a68d688db3 0x357a163c14d058d) (w 0x53430046e3829a 0x14a60a685288c03 0xb720cdc14d0335 0x5340a542dd829a)) (q (w 0xf2e0a683ca8297 0x21aa114c14d0451 0x5345324709829a 0x1c760a68b5a8e27) (w 0x1a5a399c14d16b1 0x5342454697829a 0x1cd60a68c968917 0x5b239bc14d1575))) (q (q (w 0x534618416d829a 0x1a4e0a686928e9f 0x98a210c14d0841 0x53416c4263829a) (w 0xa460a6829085b3 0x127a073c14d01cd 0x534358449f829a 0x5360a682a88d63)) (q (w 0xa4a154c1671691 0x1bcc0c583bd06de 0x133c23a8a070e52 0x10c4450819086df) (w 0x4d435447678976 0x1dbe0098d9c8ed3 0x10c400680070a3e 0xacc27447778ece)))) (q (q (q (w 0x56c5b2867f0026 0x18443bb477b8862 0x227c06447778ef6 0x1dbc28c477d917e) (w 0x3400386110efa 0x1ddc3bd87670862 0xae46dc45198c2a 0x12023b3c65f0776)) (q (w 0x135400982b3136e 0x1474064851d0a3e 0x11fc27444818862 0x10c428f84810026) (w 0x56c30685428863 0x1a2223fc5190862 0xde42fd83910efa 0x22f468d88ad18da))) (q (q (w 0x11d4355812f0b16 0x10c40ad847d155a 0x1854000860d0a32 0x172439f855a86f3) (w 0x21c455b81fd0cae 0x2112240cac5119e 0x3f424088d11592 0x1e2c0c5801706f2)) (q (w 0x133c09e854b140e 0x4bc024846508fe 0x183430a800102aa 0xde628c843102b6) (w 0x218c4298ac501a9 0xcaa28fc30d10a2 0x23c0fe848105aa 0x1cc44cf88cf11a2))))) (q (q (q (q (w 0x4f43c584750e0e 0xa941bb814c8a87 0x222448988d1108a 0x3fc0c284811476) (w 0x1aac3c5854301fa 0x11fc23a813d0de6 0x183428f8379032a 0x428c804908ca)) (q (w 0x56c0aa812f0c2a 0x4ca0a6c6110862 0x12ec28d418581ea 0xdde50d80d4854b) (w 0x32cc2f3826b0d69 0x224149426b8832 0xcec52443798556 0x242c4bb83348863))) (q (q (w 0x3d4171447f85d6 0x107620e8b268903 0x192407282cb060d 0x1acc35b83930696) (w 0x39610186dd0d2a 0xb2e31c831f0a95 0xe54183c04f14bd 0xb4c31c8b43047a)) (q (w 0x176a18fc33d0682 0x1a6a26ec9c309ba 0x69c42945198d22 0x6b60d68a728a37) (w 0x2fba28fc50512a1 0x171463a45438216 0x28bc5b982170676 0x10044b745db8aba)))) (q (q (q (w 0xef41df813f05fe 0x176a200c71f0eea 0x3ec2cf4649909a 0x13c39a4347868e) (w 0xd1e16983468e63 0x1cfe55589bd0be9 0xb8a3b7c6df093d 0x5b2171c0f50722)) (q (w 0x28a46b0865f0d82 0x5b609b8c9308ce 0x195a233c0510e69 0xb9c2a580910286) (w 0x21b445b8693045a 0x1b062678a070362 0x121411d84431451 0xe7a221c4cf0ea6))) (q (q (w 0x1c24358871b03b2 0x1a820ecc0f90a4a 0x8ec1f184130df6 0x6743ba874b04de) (w 0xefc1dd82b103b2 0x268409980f9022a 0x13bc39486cd0362 0x76624689d509ea)) (q (w 0xac42e986011639 0x9cc200439f856e 0xef4209c6270c4a 0x1b0c001871f073e) (w 0x1bec3c9818b07c6 0x67435086b30a06 0x9bc11d8c0312ae 0x7643aa877f0f72)))))) (q (q (q (q (q (w 0xe24684f509de 0x19341a483050775 0xe7e07b840a83b3 0x2cfc27784f50c01) (w 0x1dfc3dc813f033a 0x123404982ad0452 0x2441ef82d0827f 0xfe4348849e833b)) (q (w 0x140c142823b0036 0x1ae2168c1b10286 0x253404883e38d2a 0x1a82242c1b11342) (w 0x6c436f848909da 0x11d2281c4cf140e 0xdc18945d38452 0x1b640ee464d8212))) (q (q (w 0x1ae634a873a8d67 0x1c6e161885f0f81 0x14ee29d857109cd 0x7f43ce80f50651) (w 0x414064815c8ae3 0x12ec423892907d2 0x1d2e0848bdc82bb 0x173e48485cf1191)) (q (w 0x1dde0ca868b18d2 0x2de05b845b015d 0x2b400583eb14b5 0x2c222dc07900ee) (w 0x64c508477b805a 0x15f41bd82c28efb 0x1df60c9877d135e 0x15f4161803b0ef5)))) (q (q (q (w 0x64c3be8b930366 0xb0c0b9874a8077 0x3bc22d41738afa 0xdc326812b024a) (w 0x18240848173135e 0x14ea01dc1930076 0x1bb42988109006e 0xee00481930076)) (q (w 0x23220b9c5d1120d 0x94274445b8a36 0x19c0554025804e 0x35c2bb85350586) (w 0x49401d800901de 0x940c986f70212 0x64c37b81090a76 0x1162013c0250012))) (q (q (w 0x4ac119800b04fa 0xdec05680b70c9a 0x42409280ef005a 0xec0918b93004a) (w 0x2940138193135e 0x241bd8031015a 0x42409280ef06c6 0x48c5c980250326)) (q (w 0x9601d8027135e 0x48c25e815112e5 0x16640aa87ba804f 0xb60918025004e) (w 0xaf4115898b0c2d 0x2c405784090806 0x3774056800f0086 0x10b415280ed01de))))) (q (q (q (q (w 0x5340aa843500c6 0x166429f806d00be 0x2e4c0128193004e 0x9e01689af0246) (w 0x9c29a81930aed 0x1bb421e8530805b 0x15da013c027005a 0x1bb2016c1e90e36)) (q (w 0x1040db403b93f6 0xea02fc127024a 0xecc54c40a58622 0x64c01640ab8dfe) (w 0xb60528531004e 0x2961d683ab001d 0x1e9a05bc0db0985 0x120c1ed83fd0c16))) (q (q (w 0x941f989430352 0x35e013802d0806 0x2aa0a8c4b709c5 0x138c07a84d50f1a) (w 0x3bc0a8819309d2 0x54614f80008157 0x1943ab88970542 0x5840bc839102ca)) (q (w 0xb1a032c55d0e3e 0x164c110839503f6 0xaf45b983b90002 0x306a0dbc0490542) (w 0x300c00087a70c16 0x6dc057807d012e 0x64c03280ed0236 0x1b44a1845b1726)))) (q (q (q (w 0x157438f89af0246 0x7cc23984cf0ea6 0x3d421783450652 0x120c23a8707032a) (w 0x2e4c3af85150352 0x204c27480250b32 0x35c01684e300ce 0xadc34d4065804e)) (q (w 0x1b40558064812f 0x26bc09180250b32 0x35c3af819508b6 0x13a2032c02d1726) (w 0x2e4c06b8065020a 0x4c02f402d805a 0x190c08c868d09be 0x1f3c3108ccb0bf6))) (q (q (w 0x2ee42e3855d0f5a 0x26bc0c9842f012a 0x69c0918b9301de 0xfb40128b2902e6) (w 0x13e41fc8a2a80bf 0x2fc414f876303e6 0x1aa43ac82fd047e 0xa841da83b70c72)) (q (w 0x43138719013e 0x27a42178c1b128a 0x4f43d687cf0f16 0x240c42d81490aba) (w 0xfb40b9805f10fe 0x44c2508363098a 0x2e4c4d7845b1286 0x17e0168483004e)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,163352485807477868378934013755221728239630),(2,1805962143481282566),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,14161666199),(15,297137347494716228791800496162),(17,121510666289266),(18,1105953),(19,1794081),(20,13893181591),(21,5030617007163986747475639488962592),(22,114912791052321),(23,1121499123834781831),(24,1720455),(25,6789226074074258546785),(26,5534662808035803062311),(29,123705259860001),(30,10551893420373096783894),(31,10469916705),(34,557121380504172481232619307142),(35,53199119357152700186869899),(37,15101198369),(43,13893157015),(45,1121499123834839191),(46,64080706283422559432220811),(47,123159329587233),(51,8154442781860782784658),(56,2213875027614258954266),(58,507612241893141447603477659787),(64,15100739608),(65,8634062628074497925258),(74,1117019163707097185),(75,14315123789751940120610),(76,1116992766300389406),(78,3758481440),(80,199018853261347),(81,3758350353),(82,103915124400267),(83,1035949424961503432),(84,1504255607157899278),(86,14228750536),(89,15101305032),(91,981901281160552563),(98,2028471242300489109506482273075206),(100,14832853192),(101,4746638510286148389512016805707790),(102,134700644655253),(103,7822248250200070234248),(104,954879131560116373),(106,1017933924792713330),(108,69521278336081311319507059),(110,74961887160650264221007992),(111,6567734528705788272754),(112,34458075586179676921987095),(113,2211005499581924213504224828604426),(114,312047499297970129331802322202770304161591971738107910),(115,9774940824157369249809953751065154881345405730826),(117,7859114700806605160595),(128,100955857835763100998164497),(129,409868250168680467),(136,1121524964841324744),(139,121510733349021),(140,14832697501),(142,6752310067930112245898),(144,1288047087694594070),(145,15033663521),(148,63475394688276016892379280),(153,1288047087694561294),(156,8338874179505261527154),(157,9150512885652569948192),(158,420),(159,17614299425294746123511120536621277209),(165,14942272559708702466054),(166,14698537099),(168,792727004046802990),(174,8523382152637258604658),(176,544759510679549847462585991314),(177,98968060395688),(178,981886983751221391),(180,50583642456090),(181,124255217016946),(182,2028481148541439834960613202976797),(183,136351656902713),(184,69520835506110756309753871),(185,126458870415393),(186,1585320401323098144),(189,86441553765684210439544854),(193,16711606453),(194,1288112508703596558),(196,124259512238194),(197,1288047087694594062),(198,61484137579594074254026127533993844763),(199,1558296054712582170),(200,120410617757896),(202,12214255649),(203,102816619053134),(204,409870999954382877),(205,284756435760206032662715162653),(206,12322888955435275247623),(207,13873068562593222656030),(208,1414162721943052317),(209,9187320822454533054599),(210,120410617741466),(212,123159127375905),(213,1441184320109912089),(214,4243233078741328805926),(215,120408737988662),(216,10551947481160811274251),(217,10201727009),(218,123709286916241),(220,436899745148305425),(222,123708950945945),(227,842273747646120104),(230,203417369329699),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,112441907680863969712799769),(237,13578425000093626638381),(238,14905419600110310195234),(239,92918531571846),(240,123707608981677),(241,1558295504352788506),(245,247724370401951767),(246,8523238036351483216022),(247,55310570122401846132989978),(248,194621209362531),(255,255045873156951779398740230154),(257,10846928735012546469894),(258,2069053383298060412922936460328966),(259,842273197487636595),(261,788223404620783751),(262,74961518338375825359200371),(263,8744810645413869043827),(267,15200662105623265411104),(268,1035923583082487942),(276,1072086298937728802744458010638),(278,15089589791725851959306),(279,14295646322),(280,128108541313191),(282,542281209391555010140188172302),(283,12683960352),(284,264949393471234821048244518918),(285,1504246261309063182),(286,409860003831472142),(290,123709823811729),(294,10994520702001000833034),(295,10994736874783114616842),(296,10994736881380184383498),(303,1058470171944525996),(304,123705595469969),(305,435578046205519662110949182453532078579718),(309,60149737269758787654810196241998233606),(311,1504246261309030414),(314,8043591158639566749851),(315,98967590625448),(316,95667175751712),(319,2028481147332071284488162704097308),(321,136903963025522),(322,1504246261309063238),(323,9187460449436949430387),(325,6899902034917157068915),(328,164713947582160565438961470180779509432352),(338,120960977158258),(340,981886975428763675),(343,842273746907775115),(345,986404880519848090),(346,1441218403963764753),(349,6457139642003507781767),(350,810745251450986635),(351,9187532511430980501704),(352,4462655063157798265682611194232972),(353,123709890822301),(357,18136064266755552825303066),(359,824254950284402785),(360,30512035821975053840924863109280808301809214152731),(364,143617366974359995321851920390),(365,2213875027064503140378),(366,34456525915544701768908806),(368,101167352160403),(369,6973549329796370259982),(371,17594266599438),(373,102816619585650),(374,8264825944945488822298),(375,1008919578443186230),(376,837769598330101906),(377,819754100241612915),(378,837768498751094899),(384,8043600130098720235574),(387,262473513392659557448776220687),(388,842266599142613106),(390,15705358563),(391,136901480063142),(392,15100747921),(393,815239503753166984),(394,53332421509149),(395,8634062617631083839635),(399,156547503083042126614544292330372497399834),(407,3837359667078345654304),(408,1121498023584948377),(415,8080516178031825715357),(419,299616248301339463385859964953),(425,4543695556892443121413238981492870),(426,120410617389210),(431,136904768397465),(433,116562259992721),(434,8707705472140105195665),(435,98967590600871),(439,2176931999320511864846),(440,75264229494205337497460850),(441,71952335094390630085134960507564015639),(442,52174531574135881641439197620817240110),(443,1017933924523991154),(444,1360130521329647633),(445,13490135175),(450,30239724142617),(460,1121522764744163497),(462,269902968788146322503121567778),(463,122404993754203550075928582),(471,837770147750010995),(480,86446682532540587306115098),(481,916183833466578105988018880562),(482,2066251526631850197006),(483,12986944727638216384544),(484,15168348274),(485,36574212364917082023460896),(488,74961887156151062975373409),(490,247617327702780955207162798114),(491,1585388571379490848),(492,1035951623313670344),(496,1468216364308684806),(497,16321753051493542756696070),(499,3837359664879322390560),(502,1892559),(503,1053966021890269298),(504,136904768413877),(510,481935193277063238),(511,7464223872398003729398358012690466),(512,68457675932073845092351129108810580000),(517,1823976541990764550),(518,1053962164874338334),(519,116561924251783),(521,560846487607654415443412557146536387297312),(523,53332488609824),(525,1013431426220671090),(526,13355924648407215857675),(528,130869909533786226404089873),(529,12175328513094859710474),(530,136351186878542),(531,1121495274805854322),(532,14697775127),(533,136903829078130),(535,136354475212833),(536,12415631392),(537,136904701649010),(539,1053962173599563979),(540,995415378242396298),(541,2176968032515577339926),(544,1630361895557537869),(545,436892599731879950),(546,990905181343809707),(549,2914837791066583990303),(550,9150621001736144674848),(551,990912328572190834),(552,1360182754641494030),(554,6899906538516918657138),(557,123157785034785),(559,247724369865023502),(560,1117019165318111329),(561,39216688545572550453213186462837874828),(563,193141315184890684246576979974),(567,18438295717155610491609113),(568,10551803340134145040406),(569,30790016974870),(570,432),(571,702645112874147868),(572,16711041117),(573,13651108582383788711955),(574,416),(575,846779546632380530),(576,5571186952628353622030),(578,47521746744197034613650580761506676754),(580,16617317566374689056132723329823137815),(581,1837523629186359375),(588,126458669998286),(589,1035948325114331290),(590,990891985593319539),(591,14315123814493904920648),(594,10201333784),(596,1612345298024603689),(600,1522266157712302098),(601,34458075586179676921987090),(603,14295916658),(605,14698569842),(607,14161174642),(608,990912325082046578),(609,981901281160478835),(611,225322014140726817328243908630),(612,11142090152090762821673),(615,428),(616,15089702383366206349318),(621,62476170255734852596577957397422997538),(622,136904633925746),(626,124258908258418),(632,1002817873374779577945752330262),(637,10067533938),(639,126457931768014),(640,544988887131815968),(641,1349331213576606419231832020547063060069867543),(643,424),(644,827043686533867342118183862342),(645,1245217),(646,100957333674368742474727496),(647,32438948806682),(648,1053957225595887754),(649,9150639006239251857523),(650,16711909490),(651,2028481148238950130156719084806178),(652,247603725516224686323537100806),(655,111832242766699426004688923),(660,15052993577442286829597),(663,120410080764061),(664,10470162465),(667,9150512902143968927776),(668,7600878292668978028559),(670,6714970653592272502815),(672,8634112156672665083962),(673,1116993323035729950),(674,1117016414861008953),(675,2150183024433192946639856491315210),(677,17594266632214),(678,1504253408134668358),(679,102815948423322),(680,14832336929),(681,1013412732241027187),(682,53332220182560),(683,123707273224246),(684,6863017558368784138355),(685,517972787932479526),(686,413),(688,960673812940915499691307376719),(689,9187523510829667917998),(690,129207382007922),(691,14228717645),(692,12765628834750780792858),(693,63779392733266),(694,6751778579393078878234),(695,792729752825872427),(696,108210298381827194577412143),(697,238048025894944),(700,123709018054809),(705,194620672491619),(706,9150639006238916313203),(707,15705333875),(708,79168595558430),(709,8634112154473641828406),(710,15436898419),(711,1859759),(716,1008886590141939745),(717,8265073670418691309601),(718,202324166148200),(719,16926990841650492131721238),(721,360331405596942367),(724,32438814507037),(729,10551785325185745502233),(730,1121530463137849554),(731,123159127916625),(734,130872971697813208642543630),(735,9150643532930032779296),(742,13208413748962376736809),(743,70730425426523139070091278),(745,30224916589484681816432654),(749,436893147541536798),(751,17780452830676257372643791779796344850),(752,129207381745837),(754,824251651280019601),(760,264946674421302480245042307086),(761,130305953980587),(762,1441218405239021600),(763,136903896244412),(764,1121499123901980838),(768,4021867640762111950892),(769,1008859095236821014),(780,14094114963),(788,16711606425),(792,10268860530),(794,86446239720617418101612558),(795,134704335839346),(796,32989308665882),(797,134155586912370),(798,6419917316307506421777),(799,1117014218320576540),(800,120410550640754),(804,927794852773756958),(805,66524144861216),(807,16712114290),(808,4462655056206179551408873255616652),(809,481918149437308975),(810,14295416946),(811,1841990940500246534),(815,4026925088),(818,544984488548368416),(819,1049465170840576134),(821,7464226347673656477517067024203848),(822,26391433527334),(827,30226576990133590396829724),(830,1504245710948802574),(831,14698586266),(832,842273745968218226),(837,463901001410535438),(839,436899196801646618),(840,1751918947952836614),(841,123314123386406114666217497),(842,1769933346462318598),(843,36271464338120168576712728),(844,126456119541907),(845,14315123789751604543522),(846,2312442300355490579888528234397714),(847,1824012830304206920),(848,1747451636638908488),(849,15089887040847405711394),(850,166029410254886),(851,70730425516595134570651674),(853,3547451),(854,136905574105288),(855,1837523629186318408),(856,16617317561419300461217300369379508230),(857,2028369720335754596056372753874959),(858,17531121683048928624328710),(859,14499591230488700059682),(860,1472695771055865862),(861,25841274978329),(862,116010826260627),(863,1116992767172804638),(864,450639494108667310295430193177),(865,3383583),(866,1013393482733314071),(867,355801964828868625),(869,15089589791726120427526),(870,3547423),(871,14647165183078376472610),(872,14794739135668052885538),(873,411077715827796721407849408258558233034758),(874,66524144853024),(875,503637843795665278203456558679590902759458),(876,14942074387581001416719),(877,10884029392041627942946),(879,14351814606019314769930),(880,3186987),(881,14351832620417824284678),(882,1013419877589983262),(884,856725237389638849465598566430),(885,4026916896),(886,10470228001),(887,463901001343385614),(888,936862535235256395),(889,3547439),(890,15100805277),(891,15100739617),(893,3187015),(894,12765561280206010277919),(895,517946946456313882),(896,14508844018487257410519054),(897,66527366414392),(898,720662262310920328),(899,3547447),(900,15052993577442018426905),(901,9150418327108396056727),(902,11031603344631304355874),(903,101711335620639),(904,355810211233259546),(905,145657469609199642671983077534381105168402),(906,63779392602162),(907,247606446115881701997610811420),(910,136122750940485778154724214206602305159174),(912,86446239720617418101612566),(916,3547457),(917,3837278582491696070673),(918,108207347195519275251580986),(919,11437499272096421175334),(920,193132550362018013742803050502),(921,247611886318976968973818789919),(922,193132550029904561722414415878),(923,30226724537062931430776866),(924,3318091),(926,3318099),(927,36574249064727902658232346),(928,1116976276981882910),(929,80273610948638),(930,1441182120482701337),(931,1035908187906162790),(934,109412029908202684592807978),(935,3689560502618242146321),(936,842271545871089778),(937,3514703),(942,120410080493682),(943,13289054361),(944,112443752355270242096283730),(946,62266542601536204991356950),(947,11807033199946923212832),(948,270248416054075421),(949,3514715),(950,708167596529302768272017711126),(951,16617317571327355649384538369299767306),(953,1116972981198831736),(955,554653359365509658197369298958),(960,136355885244595),(961,136905037152370),(963,29922832695026112912244742),(965,3449191),(968,14765433011),(971,1058470171944526011),(972,53332220174368),(973,66527366348848),(974,1612371138091737126),(975,3481963),(977,409860003831472150),(979,128657893703713),(981,128657961689202),(985,3984933612519854301216),(986,12013715603),(990,3416435),(993,282280554095039643588122443799),(995,120906233092572646318964786),(1000,91277847448039477437923375),(1001,86445058993852977741291542),(1002,115460936196248),(1003,10551893412126692392977),(1004,113652604950925601607049277),(1005,8486322008206566809616),(1006,7637699726526800527495),(1011,1441184320109936669),(1016,123708548259985),(1027,1117022464725647475),(1033,119860996128883),(1034,123709823361177),(1036,124259646742642),(1044,127008224387187),(1048,15101288656),(1050,65893320060404834345877535),(1056,10470211617),(1059,14698463346),(1062,113256207884318),(1071,119860794826867),(1074,12282126450),(1076,121502545076256),(1079,819735405792378934),(1081,837749804301860922),(1082,481935743771099215),(1084,927821796849270862),(1088,14905446625006609326090),(1091,8117517755320221515890),(1093,13893034119),(1094,119860660609139),(1095,8633923006042299809964),(1097,11806898094157930905656),(1098,1360143716006092842),(1099,175925887434799),(1101,1892398),(1102,175937363083296),(1104,120410416423026),(1105,113648177664786774172270688),(1106,6863013045421294633075),(1108,1121520564580049010),(1126,554660008236503444125805297800),(1129,6936818041062712983666),(1136,136904365719666),(1144,14697947250),(1151,134155586986098),(1163,846779546565165170),(1164,136905036890226),(1168,1117022462577901683),(1172,14698070130),(1173,1062978718233084019),(1174,15637995687),(1175,1639370194860736556),(1176,11678122033),(1177,6936818044912748806259),(1178,1504255607157899334),(1180,196819561537571),(1181,136903963148402),(1182,1855536377958367264),(1183,12322785372643577421855),(1184,569508639911113083534869594227),(1185,123159932780577),(1186,1117019166458323040),(1187,9150621011629736509529),(1188,128652524994609),(1189,1612416766616289350),(1190,10551947470165694996502),(1191,86447346669393527331102742),(1194,3449209),(1195,12986944727088460570656),(1196,10551803340134145040398),(1197,8264979067335235330075),(1198,3383599),(1199,1585320401054597151),(1200,6863017558368448749683),(1201,8486484160886587252763),(1204,14508844018487257410486286),(1206,13429720619805338624043),(1208,7785363769252576936051),(1210,79171347423262),(1213,3481959),(1214,411078048925822023393198867443441444667426),(1215,7600896313666168094752),(1216,130872972157180921396854798),(1217,120960977551474),(1218,986391134678147211),(1219,851280397144834163),(1220,136904634196121),(1223,981883686357368922),(1224,11142297321521979711530),(1225,842273747041992818),(1226,136901480038553),(1227,175925618925600),(1228,355801964828901393),(1229,287),(1230,69521278363136448215449715),(1233,10551974509357457203214),(1234,120409074057373),(1235,120960977428627),(1236,8486484175187420495987),(1237,11142315338119512449038),(1238,91282533294896190184472590),(1239,15033565217),(1240,62871780292669494613074056),(1241,136904365981810),(1242,1396182408629731366),(1245,1925166),(1247,481917599077490714),(1249,16712007794),(1250,102816283861146),(1251,3514721),(1252,3579064710501329395744),(1253,6899911046515867697290),(1254,3481935),(1255,1103481976277581939),(1257,3449143),(1258,3579078221848289452046),(1259,16711909557),(1260,9150638968851158327395),(1261,57128644878783260614418486),(1262,3416379),(1263,1008910230916694074),(1264,1008886590141939808),(1265,6899902032168378056819),(1266,24181431311140196295327758),(1267,70730646958599258543751206),(1271,120410416455834),(1272,3481903),(1273,2213825487468333629454),(1274,7600900817820719300686),(1277,15100780689),(1280,123709823811791),(1283,3514655),(1284,1117015865104793657),(1286,1121530463070601422),(1287,1103501769634365555),(1289,824241204979908742),(1290,121506437972083),(1291,579423646275164624718456422426),(1293,124257364500594),(1294,69520134538887693346193522),(1295,842273747042017394),(1296,1053963273782313099),(1297,1666395641519423511),(1298,1035930179346415677),(1299,6863013050369096867955),(1300,53332488618016),(1301,1612355193964904486),(1302,950359589014364275),(1303,3758489632),(1304,113648177664776878567620686),(1305,113259361722383),(1306,1053905541636317214),(1308,8634112177563386011744),(1310,13577452213776477978654),(1311,8265123215508995563547),(1313,792356586808438597562869219360),(1314,14295441555),(1315,1035930179346415643),(1316,4026990624),(1318,842274297670213779),(1319,3481969),(1320,8634062628074497851506),(1321,3449203),(1322,6494024117452704669832),(1323,8486484158686758821927),(1324,355810211233259542),(1326,1585381974309830688),(1327,262473513392659557448776220682),(1329,1053958323832209555),(1332,127007687368839),(1334,123709756686490),(1335,1117021357562339383),(1336,2213825487468602064910),(1337,517973337956999210),(1338,468418345470124064),(1339,369),(1340,70730646877534465519370282),(1341,1035928528602734689),(1342,842269349062525062),(1343,1466515),(1344,1695790),(1345,199018785882147),(1346,96723216208173269390852128),(1348,515036255019335474890482483336),(1349,69521277926230652866912298),(1350,981897974974726225),(1351,927843788289327131),(1352,1585320401323024416),(1354,120410080764051),(1355,708169410360348741612343779360),(1356,517946396499173398),(1358,104579868404599722252656671),(1359,12617424989),(1360,486447589735653418),(1363,70730646787462470421659686),(1364,896339319089083022074815307806),(1365,11585073225236054728730),(1366,3416427),(1367,13208413755560050876454),(1368,58830449360938),(1369,1288072926217846801),(1370,13893181590),(1371,7261682063565781206096727329161263),(1374,128654404132925),(1375,115462613680263),(1376,8265069188805604884512),(1378,4243233054552609906714),(1379,1062978718232633387),(1381,16710967353),(1382,8486326530506415587462),(1384,16376365229),(1386,1012731669890624789261702135833),(1387,16711041081),(1388,100617260679225),(1389,767611684168065468537604784168),(1390,15839494205),(1391,1121517816740552873),(1392,136904902672565),(1393,8043618185727237685262),(1395,129207449108594),(1396,134155519877308),(1399,129754922918058),(1400,8634062630277010899082),(1401,851278746333962378),(1405,12765628834200420999194),(1406,2028466290842674116885172300431366),(1407,1053941280395296874),(1408,8634067138824709456076),(1410,123709354000541),(1411,7505387856700126030729720984199195),(1413,62871485144761566481203340),(1416,119857236893723),(1417,79168863993886),(1419,1441184320109928477),(1422,1657384043480358991),(1424,12987052816778052313120),(1428,16711991509),(1430,11878727712),(1431,6899915547366716153995),(1432,15101296721),(1434,1116994974383554617),(1435,126457931743432),(1436,130306826453197),(1438,136904768413865),(1439,1657384043010449455),(1441,517946396431958042),(1442,1630361895557636173),(1443,15906644173),(1446,1612355193965133894),(1449,94904624852840169098043423),(1450,15089887045796214743074),(1455,792375319070627035314632597536),(1457,1441184319908610073),(1461,3357573164031870754841),(1462,7416419864085382987911),(1464,7416298266895443984529),(1465,6979977264),(1467,871584747920597216432744775712),(1468,56826413324833400894414988),(1469,10551893412126692425745),(1470,12322780866295170981919),(1472,1288055334031769617),(1473,1116994972370288697),(1474,981897980947316763),(1476,104576031409769848825667615),(1477,102816485294234),(1479,202317387915281),(1480,120409073991837),(1481,15033630753),(1492,134155184070813),(1493,1622039),(1494,1666466560019808338),(1496,103366643761299),(1498,102816619479187),(1499,8265132240304329556001),(1500,136351656124446),(1502,134156123865292),(1503,67707446389353955826417696),(1504,9150593980134220038176),(1505,468418345470132256),(1507,9664077854),(1508,98967590600734),(1509,4026794001),(1514,1008919572671488015),(1515,9150648031032437604531),(1519,175933739171872),(1520,134156123603116),(1521,614087780320919616370755624992),(1522,828762946549137542),(1523,1378133375638200343),(1524,134156123603115),(1526,111838108835827811588194388),(1527,136349642858526),(1528,1842027226665984034),(1529,1116993324847669278),(1530,115459123920926),(1532,409871001766641678),(1535,1441182120080048145),(1537,12322906976431257542670),(1538,981886983817388059),(1541,679959),(1542,1666466566462398514),(1543,120960977158219),(1544,927827290380279867),(1546,202317119479825),(1548,481918149437284378),(1549,9150621011624904220705),(1550,13651113095329265180691),(1551,8043618185727237677083),(1553,130307833036971),(1555,15503646855),(1556,129207381631133),(1557,202317387923503),(1559,136904701304985),(1562,136904701305001),(1565,129754989502557),(1567,136904768422005),(1570,9150566928848098377817),(1571,12322906976431257542726),(1572,100617260753031),(1575,544988886594871328),(1576,435806883542358030672054009992),(1577,102816485359786),(1581,1657391190574424112),(1582,1657391190574424111),(1583,856725235101792191927217176635),(1584,12064621012759039246370),(1585,136905036882101),(1586,1630431714076123171),(1592,289712427268387664956875931682),(1593,32342123247850964247633937),(1595,1099008064873668765),(1601,128108541395150),(1603,792729752825061391),(1604,136903292166328),(1605,6936818041062713122950),(1606,927841585306673206),(1607,927841582420713487),(1619,14462490573459618586630),(1622,100615447625752),(1624,1116991675178483832),(1627,128103306305670),(1630,101167352135833),(1636,16711852216),(1637,1693419988130259000),(1644,101167352037511),(1652,136903225057464),(1654,79168125919262),(1655,2028374673607142817089751238328326),(1658,120410617364555),(1660,111834271913060480336674846),(1661,15503015966),(1662,11437499272096421175318),(1664,102816485359770),(1665,842273747645841542),(1669,846779546028318867),(1671,927840490828922958),(1672,8486430115490425069607),(1676,8265123242997524987979),(1677,8633913996085943459883),(1678,1008905284121591904),(1684,225322920576877649162462814222),(1685,1035926881885814886),(1686,8080601732130087682126),(1687,9150620988537844391975),(1692,6124994650490130194503),(1693,175925887361056),(1695,94018513068170),(1705,747805852612901954708832616486),(1706,1040432681274515591),(1707,6863017558368784269427),(1709,411078048925814595148352666896638757109794),(1712,53330340937759),(1722,112443752355270242096021554),(1733,1010270902122921203043815292947),(1734,103916131229862),(1735,86441553765684210439553055),(1739,123709823328401),(1740,1116992773615460380),(1741,247606446115877198397983440924),(1742,569508639874179046496250413171),(1751,16711590041),(1752,9187239741167089385617),(1756,1116992772810154000),(1757,3984933619667954950176),(1760,65889888668765151050661916),(1761,1441182670641168413),(1764,16712007737),(1774,8117346603139205382289),(1779,66498483964537087903039633),(1782,9150639005139001606187),(1787,269901153960467280018316476444),(1788,62870046285209169762017416),(1790,1117005969499996217),(1792,1121530463137374361),(1793,129757070459037),(1799,104576031436796394391986205),(1800,12765628834200420605963),(1802,7018293135022669957784852675117087),(1803,108203104088588605979025455),(1804,581655),(1805,113648177664765879021682744),(1806,9150639005135377129515),(1807,927843781712404495),(1811,9150422813660022513722),(1820,127007687237782),(1838,94907281256061970101428255),(1840,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c0d981bd0a61 0x2ad2016c02d00be 0x14c42be82c30052 0xc44014c193135e) (w 0x29fc566405f805a 0x1942b8819480cb 0x41407481270676 0x48c01281930b36)) (q (w 0x4f43c584750e0e 0x27e0008173085e 0xcec0fe872f09f5 0x3a40328127032a) (w 0x40128193020a 0x2b3472e885a80cb 0x1f440ca810b14f6 0x183405a87a70542))) (q (q (w 0x27c032859900da 0x1bcc38386150002 0x64c23e847513ba 0x48c0168029004a) (w 0x10bc013894308b6 0x2e4a02fc05f02e6 0xb4014805f0076 0xee016804a8053)) (q (w 0x1aba025c6991b39 0x191c322805f8d46 0x65416985cd0c5e 0x2d341ed83dd0ebe) (w 0x24e42c085fd0bfe 0x165409e878b0b8e 0x1962c084190bce 0xab407a804b0eed)))) (q (q (q (w 0x9442d8bd502f6 0x281c013894308b6 0xa401d81a9099e 0x123460d404b8002) (w 0x6a430780010096 0x1943d3803b0052 0x1ef4556842f1286 0x116c0d4817308fa)) (q (w 0x9c014850b0076 0x5946ee800e8097 0x2e405883130466 0x13a41f984070256) (w 0x9c011802d0326 0x142c318859900da 0x12c01f80250052 0x1a2c0004065935e))) (q (q (w 0x2c415082bd00fa 0x1b4076811b0172 0x2c402080a4813f 0x2ae0bc818102ca) (w 0x1940858195013e 0x26bc0b9859900da 0xfc01680250326 0x12c31880270046)) (q (w 0x8c2be80290a16 0x9c0c980290096 0x10c08c4029805a 0x48c5c981931362) (w 0x18c42cc403f935e 0x2e4c0128023007e 0x46201fc1930af6 0x64c2bd8123111a))))) (q (q (q (q (w 0x2a640ca404b807e 0x19e407a810b0676 0x204c382866701b2 0x12c05384990086) (w 0x26bc0918025007e 0xfe0c9857b1726 0xa1c025cc830cf1 0x42c0ca8a990676)) (q (w 0x19601280d901ea 0x29142738b711339 0x48c032810501d2 0x379a032cb93135e) (w 0x291427380ad01b6 0x19c204fc10501d2 0x13a450783db1296 0x2940b040a789ce))) (q (q (w 0x4f43c580a70236 0x26c43d380410b02 0x223404f85990c1a 0x26bc091802500ca) (w 0x116c01f8b9302e6 0xb401481930af6 0x9c01f8515004e 0x64c016857b08b6)) (q (w 0x46404f40298052 0x3a4082819316e2 0xfc02289ae807f 0x210408280250326) (w 0x24b4452403f820a 0x42c3af835d0cf2 0x8c4148118808b 0x48c014802707da)))) (q (q (q (w 0x64c05540658076 0x16640368027005a 0x26bc0918025007e 0x17c2053c0650076) (w 0x182c3d385cf091a 0xa8415e807d0002 0x64c08d80b90162 0x9c4a1845b005a)) (q (w 0x1b401483ed0352 0x26bc012803f0b32 0xec09180a701da 0x2e4119812a8053) (w 0x64c01480a50082 0xfc2cc806d005a 0xec09189af004a 0x2b414084628053))) (q (q (w 0x2d40208043001e 0xa45db81650162 0x19405380ed01de 0x48c4d7859900da) (w 0x9c01281930076 0x9e285803f005a 0x10c32080631bf1 0x1d7430c81170b32)) (q (w 0x64c0ab84bb054a 0x26bc0918b93004a 0x8c0be4029804e 0x64c0a9860d00da) (w 0x3a406f402d804e 0x942cc8751029e 0xee0918b93004e 0x26bc01483a90059)))))) (q (q (q (q (q (w 0xb601381230076 0x8c01fc3a9176d 0x94035859b0087 0x1b40a98029001a) (w 0x48c01389af0076 0x3b41d08176801b 0x3bc1b1804280cb 0x29540588233025a)) (q (w 0x954030800f0082 0x26bc03680650052 0x2e4c091803b02a6 0x4b2021c193004e) (w 0x10dc119836301de 0x1ae02080b1015e 0x3bc02e83e50159 0x5f40bb80750046))) (q (q (w 0x18c035800f074a 0xb40328043001a 0xa401d815300da 0x48c5c980270326) (w 0x9542a7400d935e 0xe945bc859902a6 0x9c012819300ee 0xa64d781231726)) (q (w 0x54c1d4838b004d 0x20a2016c0270246 0x19b40fe81730a5e 0x9c0c985e5032a) (w 0x344d781231726 0x2b422b803e801b 0x8cc09680ef001a 0x295400080b10542)))) (q (q (q (w 0x8fc12c806900c2 0x1940078041005a 0x2e4c013819302a6 0x3601489af0246) (w 0x19400880410249 0x16640a7810501d2 0x9c0128193001a 0xa44d781231726)) (q (w 0x4417280ea801b 0x3a45b88041015a 0x1664382814f020a 0xa4006806d00f2) (w 0x64c5c98123135e 0x14c2006c027004a 0x64c28586f50622 0x32a006c00d004b))) (q (q (w 0xab42e9402797aa 0x152c60581688053 0xee0848abe805b 0x1dd43d189570a05) (w 0x140c2a5403f8aba 0x281c3a9852505a2 0x123426784f31452 0x244c44488ef0f32)) (q (w 0x2442684041801a 0x1cbc2d285828087 0x14a4292871717da 0x1a8c39e869f0f0a) (w 0x288c193405d83ba 0x19a4112805d0592 0x1f3c4898889153e 0x1c1c23e87bd0aba))))) (q (q (q (q (w 0xe4427684f308ea 0x187c334405d84da 0x18432383d480c3 0x2a14524805d1452) (w 0xc6c489888909da 0x19842ae87cf0e3e 0x1860a1854a80bb 0x6600c801b0ab5)) (q (w 0x18e02980551561 0x2032c2230991 0x56c157406b84a6 0x270c2ea80c880eb) (w 0xe544be40778a2a 0x29e1ca83bc80f3 0x23d2055c53f1079 0xec41ba40af92b6))) (q (q (w 0x9640ad80dc8163 0x1e6447640b58ee6 0x32e24a85548173 0xa5a06bc74f0ff5) (w 0x230206fc1cb0392 0x3a645d88b70796 0x2ac45178a6f1179 0x3b636d8ada81d7)) (q (w 0x63a077c2ad0529 0x6aa082ca2908d2 0x2c84281410986a2 0x255c46588d5115a) (w 0x1582089c4cf138e 0x249c24481178dbe 0x281c0d8891b1182 0x2a74273411b899e)))) (q (q (q (w 0x44e08988c8824b 0x1a8420c81030d21 0x281c0d888b7117a 0xd441f14127899e) (w 0x5bc58b412b85ae 0x4b629c88330622 0x139a0a1c9fb0ff9 0xc443fb414f92e2)) (q (w 0x874125871c82a7 0x2d0c39780ff072a 0x1e8c11e873f0c96 0x23cc47788b11bfa) (w 0x23a443b88c5170a 0x29220b2c4750e0e 0x313c44d41699bfa 0x2354464848d02e7))) (q (q (w 0x108c0814177918a 0x5243884179848e 0x1bcc1a5807882f7 0x11d404e86eb048e) (w 0x21dc47988ef055a 0x184c000817b11d2 0x5f618d85a10c16 0x53a0c0c7111135)) (q (w 0x3114000810b0426 0x23d42468799189e 0x5dc0be88e51202 0x11cc1648516829f) (w 0x13b432581131492 0x23544568b351192 0x232c4388ac1118a 0x5f636f869a82ef))))))) (q (q (q (q (q (q (w 0xe541c9804f056e 0x143c399823d0f46 0x224446082d30c72 0x12220c7c1491236) (w 0x58201fc03f09e6 0x20a404f84c309b2 0x2bf204fc1bb09ce 0x2c742c98663183a)) (q (w 0xff449a81cd0c02 0x13a427383db0956 0x1ef404880f50562 0x13b433287530f5a) (w 0x8f43d18a2909e6 0x1e64267855d08fa 0x1dba0b0c18f091a 0xae41e281b900fe))) (q (q (w 0x20a408c809f0ff6 0xe4460884f301ea 0x1cfc280859f1036 0x22c46fe82d3068e) (w 0x584474887711e6 0x4660a781770292 0x192c04682b70e39 0x167c1ca80ff047a)) (q (w 0x240c48682d30e7e 0x239c45a8a0910fe 0x53c0bb81490232 0x27e1c8809e8233) (w 0x224c3fe852101ea 0x28a462284731492 0xb4c1a287290572 0x11d4325848d0f32)))) (q (q (q (w 0x231c48088f51166 0x4660a7811911ca 0xad45c7834b1bed 0x53e2ae87ad0146) (w 0xaa40a789fb0fed 0x53e43888cb180a 0x11d4394889d0302 0x58608c88c511aa)) (q (w 0x28ca0bbc1490301 0x184c000819393f6 0x1ca444e81a79822 0x5840bb8475047a) (w 0x27ec3e941618232 0x20520d4c3110d8a 0x2e3c0a141ab8a92 0x30142a486890bf6))) (q (q (w 0x1ca444e81810722 0x23942ae87ad08ea 0x46608c81610287 0x58615c8497042d) (w 0x232208cc6110231 0x6ce46a8b350a02 0x1e8a08cc00d0231 0x1004313403f807e)) (q (w 0x2d5435741b7891a 0x23cc0bb88d48373 0x1b343a982d08377 0x11d426787991452) (w 0x21c4464848d0302 0x1b620bbc1771196 0x7746ad873902f2 0x22c1a5834f072a))))) (q (q (q (q (w 0x1bcc04e86eb055a 0x184c23a868f0002 0x23145c288e7047a 0x6ec0bb88e910ee) (w 0x24020bbc31b0b42 0x5dc47a8a8d02e6 0x13b417d851682e7 0x44c3258a4908e6)) (q (w 0x235443888cb0f32 0x5de59a88c9115a 0x46e448860b0235 0x12ac0938b890081) (w 0x2c8430584e718ca 0x1a3c54884cd0236 0x8f404881490f32 0x15743ba87a301ea))) (q (q (w 0x25a020c4cf0ed6 0x28bc36f83950726 0x240c50488b51492 0x234556804110fe) (w 0x5dc11e87a308fa 0x384439a404182e6 0x3f4259876b11de 0x133c05180170c16)) (q (w 0x23a411e87a30d1e 0x13cc27688c510ee 0x22c429b8dfd0a02 0x1045c288f311ce) (w 0x1532020c11902e6 0xe5c2748dc107b6 0x1d4c27984ed01ea 0x1e64514843b1492)))) (q (q (q (w 0x25e1a288c7099e 0x240447a88b3151a 0x1060b9804111ca 0x6040a4814f1139) (w 0x8f208cc4750e52 0x464462889d034e 0x10423a81bb0e52 0x10630880410286)) (q (w 0x4662c985950c45 0x10208dc24712f9 0x102c3734041801a 0x4020a1c24f024f) (w 0x11d426786cd0ea6 0x1eb40db414f891e 0x3043228c1c82e7 0x1b8c34886af0a96))) (q (q (w 0xe543de869b0d46 0x124c24a808f0116 0x1bac23e834b069e 0x5de04e8c4f0052) (w 0x3b20bcc48d189d 0x6061ca8393056e 0xadc04680910e39 0x69e39982e70562)) (q (w 0x29e38f80a702e5 0x6de46284171191 0x6820ddc4e112e1 0x2354460884905a6) (w 0x29c4ae8292837b 0x24346f68093055a 0x444888f311aa 0x23140bc88c883d3)))))) (q (q (q (q (q (w 0x24c156836e8427 0x23a443b81768443 0xa2111c22102ef 0x89643f890317aa) (w 0x40f482130446 0x8ae30585a10c26 0x2fc20f4c61303d1 0x2c72119c5290736)) (q (w 0x17d2127c5930b2a 0x3411541818302 0x16840f4422b8c22 0x2c5a0f4c60b085e) (w 0x1c7c09a83970596 0xfb40f442538aba 0x8d470f889a83d3 0x232424688c50976))) (q (q (w 0x9f6020822b118a 0xa1e049848d0469 0x2a3c608824705b5 0x622143c28711de) (w 0x130451081d503ae 0xa1c0ebc4bb0a7e 0x184c00084bb14d2 0x9f4115860b0082)) (q (w 0xab42148968850f 0x242444d8bd5048e 0x182c020827d050e 0x4ca13ec00d0456) (w 0x75c0ae428781fe 0x1040d988f11c4e 0x57613e822b0c16 0x6bc1a284290875)))) (q (q (q (w 0x7a4115804102ba 0x15fc20e415d84fa 0xe4c0ee80d50816 0xadc07f80fd155a) (w 0x69c23e8a490562 0x239c45a8a090e66 0x2424464887f1206 0x8ac305804102ba)) (q (w 0x1a9206ac00d04fa 0x184406a415d8392 0xb9c021854a81ab 0x3fc07e86568087) (w 0x24c01441d78086 0x246c44888f303d3 0x21c470f80288457 0x64c3b2427d9196))) (q (q (w 0x64e2678a070266 0x7340da88e901ad 0xf6c25584b50b46 0x15d424184e909ce) (w 0x3d4299813d14a6 0x35430980010326 0x113c2ba40d78082 0x10406b80d50a66)) (q (w 0x2322020c611001a 0x35646388c51c2a 0x242206bc6a711e9 0x25fa0c9c8fd18be) (w 0x157438f88931712 0x306214bc4cf0ed6 0x36215ac7111822 0xad40008a270d7a))))) (q (q (q (q (w 0x12ac0c982970676 0x1c8407a8c0509ce 0x133c3b580d5140e 0xa5e1d78a7a8327) (w 0x2a2c53c42b58002 0xb1e1cb87688587 0x72c41d883f007d 0x2aac5a182531822)) (q (w 0x301406a8a43037a 0x1dac2ae871f0636 0x35623a86ab099e 0x173423982671b35) (w 0x44c32585f50e9a 0x234459a88cf0a82 0x232c43888c511aa 0x157438f831b118e))) (q (q (w 0x11f4556813d0f16 0x35606a81670082 0xf1a089c16511c9 0x774351869f0a52) (w 0x18fc28e41658736 0x20f20dec12f026a 0x6360978135031a 0x386c27686470a2d)) (q (w 0x2cd40d9864b0bea 0x289c04a42cb915a 0x253c460800101ea 0xb6e2678a070456) (w 0x5da0bcc1791709 0x19aa0bbc1790e22 0x2a4459084ed091a 0x22ec45888b705de)))) (q (q (q (w 0xb6c0bb8001052e 0x1042ae87ad0eea 0x24040c788f282f3 0x1b8c127869a831f) (w 0x321c5a142fb970a 0x7410e82fb0316 0xe4c1ca81f30392 0x17d44da82a10876)) (q (w 0x40c7864b068a 0x5e418d82d3089a 0x281c2ae87ad0e3e 0x10409e89d3099e) (w 0x25c40f9879c803b 0x2d7c52f417989ce 0x2d0c325864704ce 0x3d40bc88b51146))) (q (q (w 0x239c54b87a30362 0x2bc481890d120e 0x1f3c38f801d11ea 0x274c2678a070aba) (w 0x76020813d0f16 0x52437188f70d35 0xbf629286ae85f7 0x1b7c371808d0315)) (q (w 0x3fc52483930d36 0x69c05882b1056e 0x41e888c10e66 0x224448d88f30456) (w 0x1aac2678a0711aa 0x1774486860d08ea 0x13b4279866a8163 0x15740db87990f5a)))))))) (q (q (q (q (q (q (q (w 0x1774462848d1196 0x183402088cf0162 0x3fc1c982048627 0x17d44da82b1056e) (w 0x22ec169864b034e 0x1c7c476890f110a 0x81609e89d30aba 0x2a4459084ed0cd5)) (q (w 0xd1e127848d0f32 0x13cc1ea87370cd5 0x17d4280839309da 0x23a44588dfd0c96) (w 0x8142e38939068e 0x17741118001052e 0x1eb43ba871f0162 0xc4c09e878b0aba))) (q (q (w 0x2782058c60d0082 0x26ea189ce61075e 0x1834058835d844a 0xd8e4458a7a8163) (w 0xa5c00081770425 0x5de020831b05b6 0x22b20c7c18f11a9 0x10a06ac0b101aa)) (q (w 0x1a8435780e50dbe 0x10742d58b4507be 0x16040e482b1056e 0x2abc33284ed0b8e) (w 0x12343cc8a91040a 0x2c8406a801d049e 0x5dc2268113031e 0x1e2c2ae87ad0eea)))) (q (q (q (w 0x2c423e8aad027a 0x104230401d8082 0xb2c46340d5803a 0x1c7c465887111aa) (w 0x1c72089c55d0f9e 0x90c125873517fe 0x3fc07e8ac51686 0x253c4608149047a)) (q (w 0x246c4488901124e 0x133c503855d0e3e 0x2d4c045812a82ef 0x6430a8001013a) (w 0x21b44598ae30f46 0x11d435588bd1176 0x119406a811302ee 0x4ae02080b1003a))) (q (q (w 0x2d0c0c5824b0e69 0x3fc07e805d05f6 0xadc28083930392 0x17d44da83270562) (w 0xb4c32583450daa 0x44c0bb81610256 0x1c7c00e846501aa 0x274c2678a070aba)) (q (w 0x7602080b1027a 0x40c34884ad0d41 0x10745c483dd168a 0x1dac47380d71a32) (w 0x21fc48488f5099e 0xb5c0ff40d59206 0x2d4c04585ff0726 0x3545408c5d0dd6))))) (q (q (q (q (w 0x2d3411e8aaf0042 0x2324481890d120e 0x28e447a80af1212 0x1e2c2ae87ad003a) (w 0x2ab423a86ab027a 0x7602080b108fa 0x35646a82130569 0x35e11583d10001)) (q (w 0x35406b82230569 0x59433b40d58082 0x17d42e684ed0562 0x2b045908b450c96) (w 0x150446281b7115a 0x21c446a88d1119e 0x15743ba871f1196 0x1dc206bc13d0f16))) (q (q (w 0x10745a2852d03ae 0x160454884cd04a6 0x249c4798bc11182 0x15743ba88911246) (w 0xadc01080e48227 0x2d3420e8b450562 0x2c842468a9116e6 0x22c445b858b155e)) (q (w 0x2ab42ae8775117a 0x4f43c585c71272 0x1742c083c281cb 0xc9c02ec50101ea) (w 0x171c07282d3068a 0x113406b8113040a 0x294c3c589d301aa 0x2c423e8aad027a)))) (q (q (q (w 0x35600e84fd0082 0x22c14780e31561 0x2abc375834b069e 0x150404e802918ba) (w 0x21c446a88d1119e 0x1e2c2ae87ad1196 0x38a06bc041027a 0x17a404583930952)) (q (w 0x1604375809d1562 0x248c4938ded0052 0x4f43c5891b1122 0x221408d40e58002) (w 0x143a089c91f121e 0x1b8c348896d05ae 0x1654351869b0f52 0x44c2e38c5d1272))) (q (q (w 0xdbc49e834f0116 0xab404e8393072a 0x406b80e50dd6 0xc6c04a80150c2a) (w 0x4f43c5855d0f5a 0x11f455684750de6 0x35e23284fd0082 0xc1408dcc6107c1)) (q (w 0x386c27980210562 0x2abc2e6864b0bea 0x22b459a81b30e5a 0x235446888cf0a82) (w 0x1f3c38f88cb10e2 0x4ae09e878b0aba 0x119427e861501c9 0xd1436a818081cb)))))) (q (q (q (q (q (w 0x221445d82d30c96 0x274c2ae871f121e 0x22c0714165827a 0x5de0fb8ab10726) (w 0x346c375802918ba 0x162c55786150002 0x11943d688bd116e 0x5942e389390aba)) (q (w 0x606020813d0f16 0xb4c1a2805d0875 0x3940b285c70302 0x35423280d70256) (w 0x2ab409e8a530f16 0x13f402080b108fa 0xa842b7405d803a 0x431385ed01ab))) (q (q (w 0x239c112846b08da 0x35e03e855d0f5a 0x317412381770dd5 0x1194540855d0f5a) (w 0x25140c581f301ae 0x241c0c68b4d155e 0x2424464887f121a 0x7427e805d1472)) (q (w 0x281c3c58a53155a 0x2c4267813d08fa 0x7fc2ef401d8082 0x524536890080bb) (w 0xb5c1668713025e 0x246c2b5862f0956 0x2c609e8a531122 0x39612182710bd1)))) (q (q (q (w 0x1a242fd8b310c49 0xe5c1d888490a92 0x26ea095c8d50722 0x15743d6812b0dd6) (w 0x20244fd88488257 0x235409580a30fce 0x102a095c55d0e3e 0x62c558801700a2)) (q (w 0xb5c1b6836b0a96 0x1a8c0ee87cb1aea 0x133c5038393072a 0x24020bbc13d14a6) (w 0x2c1c37e8411037a 0xb5c31584d30e26 0x1f2c4158d7503b2 0xc0c4048bf10622))) (q (q (w 0x5dc32f80b10572 0x1c7c448891b0952 0x1e2c267876b0aba 0x2c62c0813d14a6) (w 0x292451782b702ed 0x4ac49385810162 0x248c46a847d155a 0x74020891b1122)) (q (w 0x4ae3628cfc8163 0xe720c0c3110fd5 0xec462d862704e6 0x63e2e3834b069e) (w 0x3dc41a848b08cd 0x148440b862101f2 0x27ec2fd87210c6a 0x1a1457486870622))))) (q (q (q (q (w 0x191c32287f70d46 0x28c15882b70c86 0x63c04e8a2f1c36 0x15743e787ad0722) (w 0x232c00e84cf140e 0x233c05885c710e2 0x54a0d9c5dd0082 0x292432f8b830572)) (q (w 0x17fc3a78cee82a7 0xec41888c5b0fee 0x2e0c1a2834b069e 0x21c4465855d0f5a) (w 0x6a410141b782a6 0x1adc57486dd118e 0xadc32186470fee 0x28bc70d80a30562))) (q (q (w 0x1cb401081b7013a 0x6cc4688541155e 0x21c446781530722 0x1f3c058801d1196) (w 0x1e2c2678a070aba 0x20920d4c041027a 0xd44410880f031e 0x6de0d588428367)) (q (w 0x6ac417883f031d 0x6ce2ee81b3036e 0x26ea0dbc9fb1005 0x6f62ae871f132e) (w 0x7660d580a30301 0x1eb41cb81b30379 0xc1c4ac41b38aba 0x6f62678a07058e)))) (q (q (q (w 0x11da102c5fb0b39 0xac43f481bd13f6 0xd2c41082b9055a 0x602109c34f06a2) (w 0xb5c0a141818572 0xa34133804f002e 0x11c44ac81a10396 0x1aac2678a07058e)) (q (w 0x6ac0c0422388ea 0x292432f82130446 0x10405885dd0366 0x80a0d9c1a9003a) (w 0x843f586dd0e9e 0x2abc18886b7169a 0x2114417883f0b02 0xd1409e878b144a))) (q (q (w 0x6ac1a8834f0102 0xe4c1cb83510102 0x846534203872a 0x160435b85ab0427) (w 0x171c4cb82b7155e 0x2894422882f107e 0x15d4102868c8487 0x6dc2e38ccb0c86)) (q (w 0x4ac12185490146 0x15743e787ad0e3e 0xe4409e878b13a6 0x28bc1ca8393072e) (w 0xe5c10181d90406 0x1adc1098b4c8257 0x160455780e5055a 0x209c410880f104a))))))) (q (q (q (q (q (q (w 0x7cc557890e81cb 0xb5c000829f0e26 0x30640e5823f00fa 0xb1c4ac81a10446) (w 0x133c5038181026a 0x11d4355813d0f16 0xa84524834f0696 0xd3c07281ab0cbe)) (q (w 0x197c2fa834b06a2 0x6a40d9812b1492 0x157438f80b1003a 0x11f4556813d0f16) (w 0x17f4310401d8082 0x8142ba40b18882 0x293c66586430d06 0xeec391872512aa))) (q (q (w 0xb3438940e58b8e 0x4ae2a58639017e 0x60624682d11521 0x17d470d83050a2d) (w 0xd8c4568b350c96 0xf2c2768181118a 0x233c46a88711196 0x1f3c3ba871f118e)) (q (w 0x133c3a98a070aba 0x1a1a0d0c041003a 0x6a61c886890fb2 0x23242a481b382a6) (w 0x15743d687cf0342 0x301402088d5119e 0xbec0fc89b48343 0x9b41c9836d01fe)))) (q (q (q (w 0x192c1a285f50876 0x157438f814910f6 0x159a0ecc13d13a6 0x42c350865506f6) (w 0xf2c27684f3188a 0x21ec53d80150dc6 0x23ec0ec8c1f11ee 0x2e120ecc1491202)) (q (w 0x1ff431e8c150c2a 0x76405785c713f6 0x21ec47b855d0f5a 0x6840a4890111f6) (w 0x68600e8041180a 0x23120ecc4bb14d9 0x19fc29082b31522 0x2ba20fcc2a5108e))) (q (q (w 0x54c1c886890fb2 0x1f3c0fc88c90a66 0x233c2ae87750f5a 0x7e600e804111aa) (w 0x80e53683551079 0x80a055c5330155 0x228441c42038976 0xd540d285211522)) (q (w 0x15743ba84bb054a 0x68409781f9026a 0x7e409a8203003a 0x68600e81a1025e) (w 0x311a0d2c10f14f5 0xd1c16780371a72 0x235453d848d16ee 0x6cc46441f9919e))))) (q (q (q (q (w 0x2dec00087f703f2 0x233c462827d0046 0x15743e787ad0eea 0x1f42a580f50ea6) (w 0x231c2678a070316 0x2cc0d441b391aa 0xd8c4648153156a 0x1f3c3d688cf0366)) (q (w 0x23542a580f50aba 0xac41828c7082a7 0x29243818e1b056e 0x54c4568b350c96) (w 0x68400e855d0f9e 0x233c46a88711196 0x183c01541538082 0x1834015c22b0002))) (q (q (w 0xe5c0df88488367 0x31cc038857b1012 0x6cc4938ded07de 0x243430a8001055a) (w 0xae480802b08c2 0x23415b82b10e39 0x1b7c1b941b38e66 0x152c23a80a300fe)) (q (w 0x46f6889480ff 0x6cc479860d084a 0x152c11e86f301fe 0x240401588c108ea) (w 0x10448d88911246 0xae0a981a1003a 0xe4c1ca80bf00b9 0x91c60c89bf0116)))) (q (q (q (w 0x23bc47488770316 0x152c3888a0711da 0xc44401405d899e 0x22c20dfc907104a) (w 0x7e645988bd15f6 0x23b44748877031d 0x1c7c3888d3b132e 0x17744dd855d0f5a)) (q (w 0x28bc06a850e8407 0xb3c624833b058a 0x392019ca7b0066 0xf0406ac1a903de) (w 0x15743e787ad142e 0x23d20f7c4cf140e 0x133c3b58909024a 0x8c0f7824501ea))) (q (q (w 0x1f4019830d0792 0x3d42678a070316 0x7402e80010a96 0x35447341ef8082) (w 0x1f401981ef11da 0x1f3c50380f50316 0x1574267854b0f5a 0x8c101805d0002)) (q (w 0x6840a9802b0082 0xfc47d4033803a 0xd1c12788851176 0xfe2ae87ad0eea) (w 0x28bc27684f30371 0x21dc1e5868f1492 0x23b44728dfd11d2 0x155c096403f807e)))))) (q (q (q (q (q (w 0x6a40df405d916a 0x281c3e787ad16f6 0x17d42a580fb099e 0x23b206ac55d0e3e) (w 0x1742fa80d50352 0x1f3c3d6871f0046 0x133c503818b0aba 0x2e24246809680bb)) (q (w 0x1c7204bc4cf0ed6 0x23a443b82b71c22 0x17d4136809711ca 0x4e425581f90c96) (w 0x1dac2ae871f09f6 0x281c0c5801701ea 0x1774186854b099e 0x104019805d007e))) (q (q (w 0x6840a9802b003a 0x10401583630067 0x1761a787c2807f 0x2744df8393072a) (w 0x240c30a80010dd6 0x44a04bc31b1212 0xab41c983950352 0x2cc00086eb013a)) (q (w 0x183404b8615156a 0x15743e787ad0636 0xfc07a84750de6 0xac00e80410a96) (w 0xfe01981a102a6 0xe4c1ca805d0a1d 0x1bac68d809d116e 0x183430a80010daa)))) (q (q (q (w 0xcc0a9802b003a 0xae0d0803f0a96 0xac0d084290a95 0x14cc2b2401d803a) (w 0x139451081d48057 0x2a4429085648067 0x17604d8000807f 0x188204bcab50159)) (q (w 0x205a04dc5fd088e 0x72059c7f70622 0x26c357401d801a 0x1ff41fe87fa8137) (w 0x1eb431382b91292 0x171440983db0aba 0x35600e86750cb2 0xcec5e186131261))) (q (q (w 0x1fea06ac5c501aa 0x1d4c4a487fd188e 0xf6c2678a2f0146 0x19c432c833b1026) (w 0x16dc30580d50cf2 0x148404f40a3803a 0x1bfc07a88391036 0x1e8c1298b6b005a)) (q (w 0x2a3424688c5170a 0x204c2dd8d56813f 0xa0463b86590cde 0x1c403e8c11119a) (w 0x343c47782470e02 0x123415688c5170a 0x182c00085d50906 0x175c3098c27196e))))) (q (q (q (q (w 0x27c6468183185e 0x25b2038c01d0146 0xd2431186cf0f4a 0x8a41e287b9069a) (w 0x45ea82ad0e02 0x347425282650c26 0x175c2e28183185e 0x2bc481887f1192)) (q (w 0x8f400b81b281ab 0x354096c8b5034e 0x240c47388f5090e 0x7403888c910fe) (w 0x1a4424f817480e3 0x271c4a680f70d62 0x1c9c045808f0d86 0x2e1440d83c50e3e))) (q (q (w 0x265c47488c510ee 0x42468495055a 0x746178a8d0c26 0x2f5415683c481ab) (w 0x35405786130002 0x2b421f86790676 0x1c433886591052 0x27c6464071803a)) (q (w 0x239c09688f4813f 0x356464887f1206 0x1c60518071013e 0x21c440b800304fd) (w 0x29d2001c0931196 0x204c32c86750676 0x1b244e6826f07b6 0x19844ea80031b1e)))) (q (q (q (w 0xe0498c2f0b42 0x4fc08a824712d1 0x9941f38a75055a 0x21ec47b898f103a) (w 0x30d40498003118e 0xbf2001cc2f0306 0xd341a4832f0d46 0xab413284f509de)) (q (w 0x206c68783e714ea 0xc47288e910ee 0xe6178183186a 0x27e49f85730ea9) (w 0x271c3b686b112bd 0x1c9c045808f0d86 0xab44cb83c50e3e 0x27c43b8b851036))) (q (q (w 0x204c05683db087e 0x19e4338833b0cb2 0x20a400185930b8a 0x2b1c6944003985e) (w 0x279415686050822 0x23d40578d1d004e 0xc5ea88c911ce 0x30d40c186130002)) (q (w 0x1dc4221852c8007 0x75c2668187004f 0x23dc2aa8a29034e 0x307c0a2814910f6) (w 0x29dc127409f8552 0x22c456288ee8147 0x182c29e88c5170a 0xc3098001055a))))))))) (q (q (q (q (q (q (q (q (w 0xefa001c01d00e2 0x12344624071856e 0x1c61a08070822b 0x10aa096c091050d) (w 0x2df2001c01d0006 0xd5c170413987be 0x54e13e89ba827f 0x5d60a9817b1375)) (q (w 0x3dc35d83950d65 0x440d8d3b16c6 0x8f438f860f0c52 0x23a443b855d0f46) (w 0x1a420a9c15302ea 0x15841ef81030362 0xff45148419140e 0x45446884cf0aaa))) (q (q (w 0x232c43888cf118a 0xfcc594881282eb 0x244c34941a187ea 0x12ac24286571712) (w 0x319406c84e70176 0x2ab407a8017011a 0x1e8c11e8a070ed6 0x5d418d84cf08fa)) (q (w 0xadc2548a2e8373 0x15b42c0878b02ee 0x23a443b88ef027a 0x19841d781b911da) (w 0x6e600e81750292 0x1aec375858102ed 0x23b4474887711de 0x44c4817b1036)))) (q (q (q (w 0x19840a981750372 0x26ea0a9c01d0006 0x5d643d88f703d2 0x59c47b81a10ced) (w 0x2d1400e83af0326 0x40ba88fd0b02 0x11f42668aad03d2 0x2a3447285551452)) (q (w 0x54c47d887b11ee 0x10ac00e41538006 0x59e1ae815382a6 0x180c3b580f50249) (w 0x23d447388c9099e 0x54c0b38909015e 0x2ca41fa899c815f 0x3ec092c4e70d2e))) (q (q (w 0x2a44266854b01ea 0x22b4560818112ae 0x232c43888c7118a 0x281c2ae87750cc2) (w 0x2bf20a9c4cf0ea6 0xa140e680bb07ea 0xf6c25584c3133a 0x28c59484e909ce)) (q (w 0x1d4c0828523091a 0x4f452984cf0ed6 0x5c07a801d0292 0x14620b3c7a3047a) (w 0x3f41c98395009e 0x22c40388aab1686 0x5c0b388e910ee 0x1c7c3d1823d0292))))) (q (q (q (q (w 0x59e23a86ab0aba 0x4b40d9809f0315 0x23dc54688e51166 0x59c2678a0710f6) (w 0x2bc001801d02a6 0x27e23c8a288007 0x35400e80030855 0xcec4cb4003815e)) (q (w 0xc3c3618d570e3e 0x16e445280f5007a 0x24c2468235097a 0x7400186130002) (w 0x3562e081ba815f 0xd9c4f9860715b9 0xab406a85c303e6 0x324088848d046a))) (q (q (w 0x30d405783f10ac6 0x4049860b0b0e 0x2be00e80030c26 0x2b8434486071a1d) (w 0x324088823701ab 0x17542b14111986a 0x161c30980010222 0xc00e80af0c16)) (q (w 0x2bc03b801c815f 0x11ec32b40af8006 0x4cc2a58091018a 0x15045a28709045a) (w 0x12430784f511a2 0xebc0228873102e 0x28a443888cb1cc2 0x133c50381150aaa)))) (q (q (q (w 0x4556813d14a6 0x12600e827d08fa 0x1a40528209053d 0x554036851d02fe) (w 0x1b61ad896080d3 0x26a062c0690389 0x13d448f8bf1003e 0x114412860f16c6)) (q (w 0x133415b82b10002 0x2e405381e91522 0x3984330890f110a 0x15743d687750e3e) (w 0x2b4429f8844803f 0x1c5431986430b02 0x12ac19d8a4906da 0x284c2738559001e))) (q (q (w 0xb9c0c5895901ea 0x294c2678a071cc2 0x183c03683af027a 0x1a60688068808b) (w 0x201415e80c5008d 0x12ac321856b0b02 0x183c0078a2115a2 0xcec596829e801f)) (q (w 0x3c5f281d303a2 0x1f44348b2901e2 0x60c17a8995008a 0x12400f814f1cc2) (w 0x1b41d78003015e 0x884000400f803a 0xc0578049001e 0xdb42188334801f)))))) (q (q (q (q (q (w 0x139c2558633058a 0x281c173818b01ea 0x7e09e8a53099e 0x14fc05280730581) (w 0x4bc54783550cfe 0x1cc32840459a1e 0x30442fb8d2d0a7e 0x2654022856d0722)) (q (w 0x23140c182f51a1e 0xebc43c801d00da 0xe7c2a540459cc2 0xe4c1ca826303ba) (w 0x206c047808b069a 0x2624014809d0dd6 0xc00e80450002 0x157438f887711d2))) (q (q (w 0x3e057800f118a 0x148418688f10065 0xce25d8a91007e 0xfe25d864f1419) (w 0x2b5c04e4047803a 0x2bc00780468093 0x3e428c400f8006 0xd341ca81450282)) (q (w 0x29c438089690692 0x182c4848247177e 0x18a45ea82ad103e 0x240c43f86130002) (w 0x11e00788c9003a 0x139c2fb80ab00d1 0x3d41c8839706a6 0x180c2b6806f132a)))) (q (q (q (w 0x63468e82f5057a 0x398409e8a530306 0x1ffc03e890900da 0x183c51c801f010e) (w 0x7a400083af0626 0x240c001847d155a 0x7402388c910fe 0xfa007c00f11ce)) (q (w 0xc00e800f00ee 0x1eb4209865e801f 0x9f444d401f8aba 0x21b40f4889a808f) (w 0x62a034c8b1116e 0x281c09681b309a2 0xab429e406d899e 0x1c72037c6130002))) (q (q (w 0x1bac0a2808f072a 0x1c7c0388ac50052 0x23bc44d80738aba 0x182c03788e910ee) (w 0x11e007804700d2 0x1ab4034c4ab1759 0x8b4021406f966e 0x1bc1fa86af0d2e)) (q (w 0x22f42c58b45083a 0x2a4400084cd0c1e 0x22b443682ef03d2 0x1dd433088b1116e) (w 0x10e09e8a530aba 0x19dc34b86cb0b65 0x2d1403783f50d5e 0x133430788d10a82))))) (q (q (q (q (w 0x9f40968a910002 0x232c43888c51582 0x15743ba84fd0cc2 0x4f452984cf140e) (w 0x11c23e8aad0086 0x21e00e8003001e 0x22143978acb0b59 0x1e2c4e981c9039e)) (q (w 0x1334013409b827a 0x1e6454881b300da 0x94c2ae87750146 0x13f42678a07025a) (w 0x2924237881a804f 0x343c1cc833b06c2 0x14fc614825f13ae 0x1a0a036c2531072))) (q (q (w 0x190c2558bbd1672 0x1604051c62f0c66 0x20e429f806d11de 0xb4c04d802711da) (w 0x294c021808704a6 0xc23e8aad027a 0x74023858d001e 0x2df40648c0e804f)) (q (w 0xbc2021c3db07d2 0x11e4d988e1097e 0x804173801b1455 0x6e09e878b01fe) (w 0x72c02782690285 0x5c37f8b4301fa 0x21e27980ca80db 0xf82036c06d0315)))) (q (q (q (w 0x29607f80fd0d72 0x23c16a82c90471 0x4f44e982e70656 0xca417c82dc815f) (w 0x1340fe808f0656 0x99c2058880809b 0x61c377868b00a6 0x2a2029c0fd01fe)) (q (w 0x156046818b00aa 0x2b41f28057012d 0x484026813280af 0x2832026c6cd0e0e) (w 0x18bc31986430956 0x214c43082d3146a 0x1432046c13d14a6 0x33e204bc5610df6))) (q (q (w 0xfb435688610c86 0x31609e8a53111a 0x18cc2558cf51561 0xf0a065c13d14a6) (w 0x28d41698cfd01ea 0x294c3c584750e0e 0x28cc4d640d1827a 0x2078c00119da)) (q (w 0x96c00040f98412 0x45610880008223 0x2099c2590001 0xa2430b4143853a) (w 0x54e14d8000828b 0x8620aac2990001 0x163c00041678512 0x5ee1448a6282eb))))))) (q (q (q (q (q (q (w 0x20bfc28b0001 0x3124000418d8416 0x68664580008327 0x25020d9cd0b0001) (w 0x47400041b98512 0x6ee1448698823b 0x223a0dfc9cb0001 0x2cbc00041cf8512)) (q (w 0x75e4c2800083ab 0x28720f7c289062d 0xa2413c42018512 0x8162a980008407) (w 0x206ec0dd0001 0xa24228420988aa 0x84653e80008417 0x2109c8d30001))) (q (q (w 0xaec000421986ca 0x2d605a80008443 0x2111c2890ac5 0x114000422b875e) (w 0x11614480f08003 0x1834006831b0b7d 0xac41c984da81e3 0x192c52487cf056e)) (q (w 0x197a116c3450aba 0x27ec41642358722 0x29242c48397046f 0x1fb45e3872a847b) (w 0x3941cb882d13f6 0x15a072c5330b8e 0x303464142439652 0x2322122c6790cea)))) (q (q (q (w 0x8a125c853004e 0x2b212cc515007e 0x151a12dc88d1652 0x233c3458991009e) (w 0x1644317426390e2 0x26c367426f8b2e 0x112449782630f4a 0x2dcc311859504e6)) (q (w 0x15743d68dc90b8a 0xbfc15684750de6 0x1c7c3758071013a 0xcec122409b8aba) (w 0x183404d8258848b 0x26e07889bb0bba 0x9a412880bf024d 0xca402780170396))) (q (q (w 0x1a2c4c8872f064a 0x7d436b40f183fa 0xb4c1ca872f0726 0x225c07888cf110a) (w 0x3404d40f1855a 0x6d441887208137 0x2cc3fb80fb13f6 0x49c2488100824f)) (q (w 0x2ca080c8c510a6 0x232c42983850e9e 0x171461f40b390e2 0xf6c25585af0e2a) (w 0xcac07a84e909ce 0x4f43c584750e0e 0x1a6c371806c824f 0x10ec136839301fe))))) (q (q (q (q (w 0x11d43668d61145e 0xb4c09e8a5304de 0x26e305809a80db 0xe4c10e81c901d9) (w 0x2924517872f072a 0x294c13784750e0e 0x16d2076c2d3027a 0xab431141c989aa)) (q (w 0x87622d824a83eb 0x1d2435783f90a11 0x2ee42e380d084c7 0x74433886110a6) (w 0xafa068c09b0636 0x26c046426d879e 0x28e4051408d81a2 0x23401382530156))) (q (q (w 0x874169813d14a6 0x28ba055ca810136 0xb242568a490a2e 0x156c317856b063a) (w 0x204c35683db0c86 0x294c12d888d07a6 0x233c4658871027a 0x231c04d88d10a82)) (q (w 0x87605580d11192 0x1b447e8149063d 0x294c169826f1112 0x190c356406d827a) (w 0x294c16985810c5e 0x3fc3984149827a 0x268c5a1807f01fa 0x52447d8963129a)))) (q (q (q (w 0xb4c13784750d9a 0x1c4036813d14a6 0x1fe04d855d0e3e 0x2a0c43d85051685) (w 0x1b403f81cb039a 0x294c2ae871f00e2 0x26c23e8aad027a 0x241c0a4890880db)) (q (w 0x26c232888d00da 0xb4c05580d1018a 0x232036c09b043a 0x34055806d0006) (w 0x23bc1a3891e80db 0x1eb43ba8909124e 0x594491407f8aba 0x745948100811b))) (q (q (w 0x1d4c23a86cd10a6 0x2ae0368a81099e 0x21144a482610d89 0x23bc1298733034e) (w 0x91404640c590c6 0xb4c18d858101da 0x1a32046c13d14a6 0x8ec290861d046a)) (q (w 0x39c031804f0ad2 0x18bc26584af0c86 0x133c3b587530c66 0x17ec3a6813d14a6) (w 0x10642f385fd0bfe 0x312068c47d155a 0x2ee411e40c59112 0x283418d80e7803a)))))) (q (q (q (q (q (w 0x18cc31784ab0c86 0xb4c13780c5011a 0x2ac540813d14a6 0x1b6006809b00da) (w 0x8e436882d50f8d 0x1a941348019011b 0x172c69d833d01de 0x234404e81fd0b8e)) (q (w 0x232c4678541156e 0x157438f831b10e2 0x294c3c584750de6 0x2ae036809b027a) (w 0x7f4062c33b024d 0x157438f891f01e2 0x294c169826f0e0e 0x1bcc09e806d0156))) (q (q (w 0x249c330809b08ea 0x3b604d806d0daa 0x7f43e883b10e5d 0x295a078c2d30ca6) (w 0x7ec2fd814b1c06 0x1c435283ff03ba 0x59451282ad013a 0xe441c9839501e2)) (q (w 0x91c562865302ba 0x2ac169826f01da 0x15743d6871f0636 0x294c23a87070de6) (w 0x1b6006806d027a 0x2ae03686110495 0x262076c89b00d9 0x184403640418082)))) (q (q (q (w 0x406013822481e3 0x212c42d80a710ad 0x168415680f10202 0x3b402086610aba) (w 0x2ae055831b00da 0x2ce05580b301d9 0x20b2078c1cb02b9 0x1b5c039880d0356)) (q (w 0x1d1419e8397072a 0x1c7c03889970dd6 0xb4c13786610aba 0x1684059813d14a6) (w 0x2ac18d806d0082 0x3b423a86f301e2 0x1b61568a848083 0x214a020c00d0081))) (q (q (w 0xc2c5704073803a 0xc6c023c8e1008e 0x5d4055c0410136 0xc32076c0730167) (w 0x1cc080c0ab0866 0x2352039c09b0082 0x49e07682ad0c96 0x17ec4e383d70f05)) (q (w 0x52669d87b30e4e 0x246429085fb1b75 0x5260a483911276 0x2ac1868611118a) (w 0x3b404d8041024e 0x8ea039c0731192 0x2e3c04484910bc6 0x34039408986f2))))) (q (q (q (q (w 0x21742e3822c80e7 0x7443088671096 0x2ae006804100e6 0x52c07140ed9136) (w 0x7c44df80eb00c6 0x7743c281fb063a 0x1a8c05386a507fe 0x243470e833d072a)) (q (w 0x1bac03680711236 0x3c415686d5013a 0x11d438f87ad0de6 0x26c18d80ed0aba) (w 0x2ac2d080730082 0x29e0598063801a 0x2ae42d814910ad 0x29c03180410091))) (q (q (w 0x39c0394063801a 0x26c08080630636 0x10600680630082 0x18e12082a31321) (w 0x1372039c4a90255 0xf4c13640138026 0xadc17c81bc8137 0x197c31c8a4904ce)) (q (w 0x29e09a8397058e 0x2742ae87ad031d 0x38e45d80b38dd6 0x212c42e80b310c1) (w 0x2142059c01d10ce 0x1f72073c01d0082 0x2544ba8037020e 0x26ac2bc807d10b6)))) (q (q (q (w 0x1bcc241882d03e6 0x1e6c2d48bef0cda 0xab404e824708ea 0x219c429886310c2) (w 0x39c3068a81003a 0xe4c03c40eb801a 0x11d4375809d0de6 0x18440754079855a)) (q (w 0x5dc379806481d7 0x162c23a86eb013a 0x22f40ca88b710da 0x3ac330830d008e) (w 0x1045408d1b115a 0x104428860d0c22 0x1961ad8398808f 0x1b6416c87c91ae9))) (q (q (w 0xbfc076c08f0116 0x11f437580290f7a 0x150404e88730176 0x198402088711196) (w 0x3ac4458a810c1a 0x18ba080c14d008e 0x19b4321878706d6 0x2ec0f986750436)) (q (w 0x22c5f28d570372 0xe4c1ca833b011e 0x1bac04e836f0f7a 0x53444582ad08fa) (w 0x3ac02381831502 0x380c41640bb8202 0x214c55483970bf6 0x1bac05d8aad0722)))))))) (q (q (q (q (w 0x2ee540860d08fa 0x18425780bf0c65 0xa43de82ff01da 0x274463847d0dd6) (w 0x21c446588530a82 0x183407586610082 0xfdc1f041019502 0x7742e585af16e6)) (q (w 0x1cec09e878b03fe 0x22c04786d90d2a 0x49e2ae87ad0232 0x152c07b8989104d) (w 0x3ac16b8141137e 0x49c089412b9502 0x2741b782ff072a 0x119402082ad0dd6))) (q (q (w 0x4ac23a86f31502 0x11c23a86f301e2 0x2ec0808a810c1a 0x1a8c6c581fe808f) (w 0xe540fb87bd083e 0x19b423e8ab105fe 0xab41238a2f0cbe 0x218451a885910c6)) (q (w 0x404023884b10ba 0x2a0430680eb0cc2 0x12454040478176 0x34308804701d6) (w 0x21440d78002808f 0x214401388b48007 0xa013c0470082 0x168a001c0470082)))) (q (q (q (w 0xab42ed40bb9c32 0x216c42b848d01d7 0x9c02389bb001e 0x44e30582588203) (w 0x3c30580ab0165 0x17744dd81010006 0x175411140b3808e 0x219c44d82b48203)) (q (w 0x1a5c56a86ae824f 0x28d45a2806f07ea 0x218c42e884b10c2 0x13342ae871f0cc2) (w 0x176c55687bd1136 0x123423e87991452 0x92c093804710ae 0x9c023800f10b6))) (w 0x216c24680eb0166 0x11c013800f10ae 0x4f 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4442357790717704037885781978906655),(1,1008908583327121440),(2,1805962143481282566),(5,98967590600839),(6,33),(7,8265069188811980013599),(8,98967590600851),(9,1121522765214113906),(12,517972787932028935),(13,4464575966838048153607),(14,16644522015),(15,297136440615920120723518275616),(17,121510666289266),(18,1843233),(19,123157785501728),(20,3689560502618242146318),(21,129207717552242),(22,414381195644887066),(23,1121499123834781831),(24,1720455),(25,871579308971867047215581749280),(26,5534662808035803062311),(29,115462613704839),(30,10551893420373096783894),(31,1121522765750976626),(32,1523767),(33,827013769789286973745781923871),(34,91282533384974786244239390),(35,1695930),(36,136896848453664),(37,1121522765146996920),(38,8782565639842110285384908540207126),(41,2150190451166623591223145204506647),(42,100955857912324294663462923),(43,14228775116),(45,1121499123834839191),(46,79724190687278),(47,247613398103517349159771635746),(48,409845160357314579),(49,11142315362309238022189),(50,1121522764744155305),(51,8154442781860782784658),(52,1666466566462398562),(53,102815948431406),(54,96723216208173269390843936),(55,111834825828843083432616034),(56,175925551767584),(57,32702381573785837186729094338946722014899298623514),(58,986391135013634187),(59,136904701599858),(60,252569993336666962727736197152),(63,74962034928284578324758560),(64,15100739608),(65,8634062628074497925258),(67,66526963638304),(68,111233499189733038693408785),(70,276877832720684736982283334288412518613609320615788550),(74,1117019163707097185),(75,3724370105957341653705348326808291138479931464),(76,1116992766300389406),(77,136904902926549),(78,3758481440),(79,1121458985888251936),(80,199018853261347),(81,111834272381492016993550386),(82,193140409412957761349448032266),(83,32040223834340083970072605),(84,1504255607157899278),(85,75263897340159886560067614),(86,14228750536),(87,156547669236452464418905822690118446866454),(88,13578434000146190319693),(89,129207650172960),(90,614087780800692615215955509294),(91,981901281160552563),(92,8486430071511235362848),(93,360331404053307415),(98,75259875486049720714280998),(100,14832853192),(101,66194370739048437453832234),(102,134700644655253),(103,7822248250200070234248),(104,156547669297411123248971781355681008173088),(106,616564869842062079374484897870),(107,4036739808165791985887622189936601575897423887),(108,69521278336081311319507059),(110,74961887160647514367918126),(111,166029410197518),(112,34458075586179676921987095),(113,4665404855588101279403742742200352),(114,4564084415132639270387063971905566),(115,16644522166),(116,614087779435304764047528214560),(118,4125801216373927590813260811287268373718777871),(119,166029410222094),(120,20267261987),(124,100616656707630),(128,1121523315976511535),(129,409868250168680467),(130,856683827031219585549185794063),(132,1441218405171699737),(136,129205167022126),(137,136904969928818),(138,100616522227758),(139,1193225997186932651774779505996663598293901322),(140,24696889392),(141,2028434100774579986650773856731142),(142,6752310065730753216558),(144,1288047087694594070),(145,15033663521),(146,2776755873220271277443176813723700955470987288),(148,63475394688276016892379280),(150,10551893424771143294983),(153,102815813951534),(156,100949106322925775902466055),(157,9150512885652569948192),(158,420),(159,136901480063123),(161,11476787246),(162,128658297176111),(164,9186992012396492873760),(166,14698537099),(167,436892596711972881),(168,792727004046802990),(169,11476983854),(170,11879669806),(176,1855549573439946769),(177,98968060395688),(179,1035920284480225327),(180,9150512902143969034272),(181,124255217016946),(182,2028481148541439834960613202976797),(183,136351656902713),(184,69520835506110756309753871),(185,8356649893145104130266348722077728),(186,1859630),(188,108205723868545934391402599),(189,1053958323831988271),(190,2028377149487147582856308617043978),(191,6899902023371278147630),(192,3925385819705525377156455075451391926396510235),(193,16711606453),(194,1288112508703596558),(196,124259512238194),(197,1288047087694594062),(198,765704855117422638),(199,911160442831256894226009890850),(200,120410617757896),(201,100617260425262),(203,102816619053134),(204,409870999954382877),(205,284756435760206032662715162653),(206,12322888955435275247623),(207,13873068562593222656030),(208,6936818029517639565358),(209,9187320822454533054599),(210,1035928529743585377),(212,13873608989046855229501),(213,15100780697),(214,4243233078741328805926),(215,120408737988662),(216,10551947481160811274251),(217,846779545893888046),(218,123709286916241),(219,1035951619890266128),(221,126456119320623),(223,6899911046514189877294),(227,842273747646120104),(228,9187577554025263636693),(230,203417369329699),(231,8633923006042299793455),(232,91819019944070),(233,94018043199622),(234,6899915547366313254958),(235,986391134677852206),(236,123709756227698),(237,13578425000093626638381),(238,14905419600110310195234),(239,92918531571846),(240,123707608981677),(241,1558295504352788506),(244,3689704624953277808671),(245,247724370401951767),(246,8523238036351483216022),(247,8634062617631083618351),(250,202317388120111),(252,856725237389638863758578597914),(256,69520134538887691735285807),(257,79168595681312),(258,1013412732106334254),(259,842273197487636595),(260,6899906528070417137710),(261,1360166255457517582),(262,74961518338375825359200371),(263,8744810645413869043827),(264,842267148361449518),(265,6936818029516498550830),(267,15200662105623265411104),(268,8707705471039519727662),(272,6383339152709354840110),(274,8265069139324829958175),(276,1072086298937728802744458010638),(277,837770145065492526),(279,14295646322),(280,128108541313191),(281,247617327739620400158852005917),(283,123704789155868),(284,264949393471234821048244518918),(289,136904634392780),(294,10994520702001000833034),(295,202316918300751),(296,10994736881380184383498),(303,1058470171944525996),(305,67797402372311843970821542283622080588),(309,60149737269758787654810196241998233606),(314,8043591158639566749851),(315,98967590625448),(318,7600896259788017762335),(321,136903963025522),(328,164713947582160565438961470180779509432352),(343,842273746907775115),(353,579425459663894030720105799722),(360,30512035821975053840924863109280808301809214152731),(369,6973549329796370259982),(371,17594266599438),(373,102816619585650),(374,8264825944945488822298),(375,1008919578443186230),(377,819754100241612915),(384,8043600130098720235574),(388,842266599142613106),(390,15705358563),(392,15100747921),(394,53332421509149),(408,1121498023584948377),(415,8080516178031825715357),(426,120410617389210),(431,136904768397465),(435,98967590600871),(439,2176931999320511864846),(440,75264229494205337497460850),(443,1017933924523991154),(445,13490135175),(480,86446682532540587306115098),(481,916183833466578105988018880562),(482,2066251526631850197006),(484,15168348274),(492,1035951623313670344),(497,16321753051493542756696070),(502,1892559),(511,7464223872398003729398358012690466),(517,1823976541990764550),(518,1053962164874338334),(519,116561924251783),(525,1013431426220671090),(528,130869909533786226404089873),(531,1121495274805854322),(533,136903829078130),(536,12415631392),(537,136904701649010),(540,995415378242396298),(546,990905181343809707),(549,2914837791066583990303),(550,9150621001736144674848),(559,247724369865023502),(570,432),(574,416),(575,846779546632380530),(576,5571186952628353622030),(589,1035948325114331290),(590,990891985593319539),(594,10201333784),(596,1612345298024603689),(600,1522266157712302098),(603,14295916658),(605,14698569842),(609,981901281160478835),(611,225322014140726817328243908630),(615,428),(626,124258908258418),(632,1002817873374779577945752330262),(639,126457931768014),(640,544988887131815968),(643,424),(648,1053957225595887754),(649,9150639006239251857523),(650,16711909490),(655,111832242766699426004688923),(660,15052993577442286829597),(663,120410080764061),(664,10470162465),(667,9150512902143968927776),(670,6714970653592272502815),(672,8634112156672665083962),(673,1116993323035729950),(674,1117016414861008953),(677,17594266632214),(679,102815948423322),(680,14832336929),(682,53332220182560),(683,123707273224246),(685,517972787932479526),(686,413),(688,960673812940915499691307376719),(694,6751778579393078878234),(706,9150639006238916313203),(707,15705333875),(708,79168595558430),(709,8634112154473641828406),(710,15436898419),(734,130872971697813208642543630),(749,436893147541536798),(752,129207381745837),(761,130305953980587),(762,1441218405239021600),(764,1121499123901980838),(788,16711606425),(795,134704335839346),(797,134155586912370),(804,927794852773756958),(805,66524144861216),(807,16712114290),(811,1841990940500246534),(815,4026925088),(822,26391433527334),(827,30226576990133590396829724),(830,1504245710948802574),(831,14698586266),(832,842273745968218226),(837,463901001410535438),(839,436899196801646618),(841,123314123386406114666217497),(846,2312442300355490579888528234397714),(848,1747451636638908488),(850,166029410254886),(854,136905574105288),(855,1837523629186318408),(858,17531121683048928624328710),(861,25841274978329),(863,1116992767172804638),(864,450639494108667310295430193177),(865,3383583),(866,1013393482733314071),(867,355801964828868625),(869,15089589791726120427526),(870,3547423),(873,411077715827796721407849408258558233034758),(874,66524144853024),(875,503637843795665278203456558679590902759458),(876,14942074387581001416719),(879,14351814606019314769930),(880,3186987),(882,1013419877589983262),(884,856725237389638849465598566430),(885,4026916896),(886,10470228001),(888,936862535235256395),(889,3547439),(891,15100739617),(899,3547447),(901,9150418327108396056727),(902,11031603344631304355874),(903,101711335620639),(904,355810211233259546),(906,63779392602162),(907,247606446115881701997610811420),(912,86446239720617418101612566),(916,3547457),(922,193132550029904561722414415878),(928,1116976276981882910),(929,80273610948638),(930,1441182120482701337),(931,1035908187906162790),(934,109412029908202684592807978),(935,3689560502618242146321),(936,842271545871089778),(937,3514703),(943,13289054361),(944,112443752355270242096283730),(947,11807033199946923212832),(949,3514715),(953,1116972981198831736),(960,136355885244595),(963,29922832695026112912244742),(965,3449191),(968,14765433011),(971,1058470171944526011),(972,53332220174368),(973,66527366348848),(975,3481963),(981,128657961689202),(986,12013715603),(990,3416435),(1002,115460936196248),(1003,10551893412126692392977),(1005,8486322008206566809616),(1016,123708548259985),(1027,1117022464725647475),(1033,119860996128883),(1036,124259646742642),(1048,15101288656),(1062,113256207884318),(1071,119860794826867),(1074,12282126450),(1079,819735405792378934),(1082,481935743771099215),(1084,927821796849270862),(1091,8117517755320221515890),(1093,13893034119),(1101,1892398),(1102,175937363083296),(1105,113648177664786774172270688),(1108,1121520564580049010),(1136,136904365719666),(1151,134155586986098),(1163,846779546565165170),(1164,136905036890226),(1168,1117022462577901683),(1172,14698070130),(1173,1062978718233084019),(1177,6936818044912748806259),(1180,196819561537571),(1181,136903963148402),(1186,1117019166458323040),(1187,9150621011629736509529),(1188,128652524994609),(1194,3449209),(1201,8486484160886587252763),(1208,7785363769252576936051),(1213,3481959),(1216,130872972157180921396854798),(1217,120960977551474),(1219,851280397144834163),(1223,981883686357368922),(1224,11142297321521979711530),(1225,842273747041992818),(1226,136901480038553),(1227,175925618925600),(1228,355801964828901393),(1229,287),(1230,69521278363136448215449715),(1234,120409074057373),(1235,120960977428627),(1236,8486484175187420495987),(1241,136904365981810),(1242,1396182408629731366),(1245,1925166),(1249,16712007794),(1250,102816283861146),(1252,3579064710501329395744),(1254,3481935),(1255,1103481976277581939),(1257,3449143),(1259,16711909557),(1260,9150638968851158327395),(1261,57128644878783260614418486),(1263,1008910230916694074),(1264,1008886590141939808),(1265,6899902032168378056819),(1267,70730646958599258543751206),(1271,120410416455834),(1272,3481903),(1274,7600900817820719300686),(1277,15100780689),(1280,123709823811791),(1283,3514655),(1284,1117015865104793657),(1287,1103501769634365555),(1290,121506437972083),(1293,124257364500594),(1295,842273747042017394),(1298,1035930179346415677),(1300,53332488618016),(1302,950359589014364275),(1303,3758489632),(1304,113648177664776878567620686),(1305,113259361722383),(1306,1053905541636317214),(1308,8634112177563386011744),(1310,13577452213776477978654),(1311,8265123215508995563547),(1315,1035930179346415643),(1316,4026990624),(1318,842274297670213779),(1319,3481969),(1320,8634062628074497851506),(1321,3449203),(1324,355810211233259542),(1326,1585381974309830688),(1334,123709756686490),(1337,517973337956999210),(1341,1035928528602734689),(1343,1466515),(1344,1695790),(1348,515036255019335474890482483336),(1352,1585320401323024416),(1354,120410080764051),(1360,486447589735653418),(1363,70730646787462470421659686),(1367,13208413755560050876454),(1368,58830449360938),(1369,1288072926217846801),(1374,128654404132925),(1381,16710967353),(1387,16711041081),(1388,100617260679225),(1391,1121517816740552873),(1392,136904902672565),(1395,129207449108594),(1399,129754922918058),(1400,8634062630277010899082),(1401,851278746333962378),(1407,1053941280395296874),(1408,8634067138824709456076),(1410,123709354000541),(1413,62871485144761566481203340),(1416,119857236893723),(1417,79168863993886),(1419,1441184320109928477),(1422,1657384043480358991),(1424,12987052816778052313120),(1428,16711991509),(1438,136904768413865),(1439,1657384043010449455),(1442,1630361895557636173),(1443,15906644173),(1446,1612355193965133894),(1462,7416419864085382987911),(1465,6979977264),(1470,12322780866295170981919),(1472,1288055334031769617),(1477,102816485294234),(1480,120409073991837),(1481,15033630753),(1492,134155184070813),(1493,1622039),(1496,103366643761299),(1498,102816619479187),(1502,134156123865292),(1504,9150593980134220038176),(1507,9664077854),(1508,98967590600734),(1509,4026794001),(1514,1008919572671488015),(1515,9150648031032437604531),(1519,175933739171872),(1520,134156123603116),(1521,614087780320919616370755624992),(1522,828762946549137542),(1523,1378133375638200343),(1524,134156123603115),(1527,136349642858526),(1528,1842027226665984034),(1529,1116993324847669278),(1530,115459123920926),(1532,409871001766641678),(1537,12322906976431257542670),(1544,927827290380279867),(1546,202317119479825),(1553,130307833036971),(1555,15503646855),(1556,129207381631133),(1557,202317387923503),(1562,136904701305001),(1565,129754989502557),(1571,12322906976431257542726),(1575,544988886594871328),(1576,435806883542358030672054009992),(1577,102816485359786),(1581,1657391190574424112),(1582,1657391190574424111),(1585,136905036882101),(1586,1630431714076123171),(1601,128108541395150),(1604,136903292166328),(1607,927841582420713487),(1622,100615447625752),(1624,1116991675178483832),(1630,101167352135833),(1636,16711852216),(1644,101167352037511),(1652,136903225057464),(1655,2028374673607142817089751238328326),(1661,15503015966),(1664,102816485359770),(1665,842273747645841542),(1671,927840490828922958),(1672,8486430115490425069607),(1676,8265123242997524987979),(1685,1035926881885814886),(1687,9150620988537844391975),(1693,175925887361056),(1695,94018513068170),(1705,747805852612901954708832616486),(1706,1040432681274515591),(1722,112443752355270242096021554),(1734,103916131229862),(1739,123709823328401),(1740,1116992773615460380),(1751,16711590041),(1752,9187239741167089385617),(1756,1116992772810154000),(1761,1441182670641168413),(1790,1117005969499996217),(1792,1121530463137374361),(1799,104576031436796394391986205),(1803,108203104088588605979025455),(1820,127007687237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563692 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c0018047001d 0xf6c6238858801f 0x1d04656875f1252 0x133c3cc875309ee) (w 0xc075c867091a 0x215c0598863004e 0xe007885b008e 0x5d428a88ff0045)) (q (w 0x9c02380030c9e 0x313c05588668007 0x3c42b885b091a 0xe02380270006) (w 0xab404e8acb16e5 0x313c448801e801f 0x5e2013c48d055a 0x219c073850712f6))) (q (q (w 0x8da059c01d10c2 0x1fb40598cad0212 0x171c38f87ad182a 0x219c42988570aba) (w 0x74023800310c2 0x160403940b381ce 0x4d458b839712f6 0x20cc283871f014e)) (q (w 0x21442ab88bb0aba 0x104456886d116e 0xfcc201883080e7 0x129c41840e789d2) (w 0x1fdc2a0812780de 0x214c46287d71376 0x4f452984750d9a 0x1cc11580e701ea)))) (q (q (q (w 0x4ae00180470166 0x6023800110ad 0x244c43180a71089 0x29c2c08126814f) (w 0x49e09e8a5313f6 0x4d643187d71009 0x15d427f80691779 0x4f4529806f079a)) (q (w 0x4d42c0853300d3 0x1b340958001024e 0x8ac07380f508ea 0xc02380731376) (w 0x6dc52340018166 0x23b4430854b0d8e 0x3d40008003008e 0x11c039822b01ce))) (q (q (w 0x152405340018006 0x26ec2ba8aa70ab6 0x26741ed840303e6 0x36427489710972) (w 0x11c039822b09ce 0x214a053c0010006 0x14842a487210dd2 0x2ca426184ff0aea)) (q (w 0x29c07a810d1376 0x11d426786cd0ed6 0xc059804700e6 0x27ec51240a78002) (w 0x233c4cc856d1006 0x21844b1804711da 0xc0398001014e 0x1ce02081ae8003))))) (q (q (q (q (w 0x24a40858bef01c9 0x74429885710ce 0x4001804700e6 0x320c1968678814f) (w 0x5d449484bb0312 0x403980a70167 0x2cc00e4073808e 0x10403988bb10c2)) (q (w 0x202039c001008e 0x27ec6cb882d0212 0x1ca442980470046 0x1fc4372408188ea) (w 0x305404087ec814f 0x215c28385c7149e 0x11c001801d10ce 0x10aa040c0730002))) (q (q (w 0x60398001008e 0x400e40738102 0x6a2000c07310c2 0x14cc3758a4f12aa) (w 0x219c4308507027a 0x1ce0008003003a 0x2b4674833b0405 0x30a412f8b050aea)) (q (w 0x27ec29a8001008e 0x9f442940818006 0x20402240b3808e 0xab451980b306de) (w 0x1634000800313f6 0x11c039850713e2 0xe5c0f4882c808b 0xab437581191822)))) (q (q (q (w 0x11407880b30103 0x11c2838a4f13e2 0x2b5c10140458002 0x204000800313f6) (w 0x293c4f880f10166 0x402380730a0e 0x13fc2ba4045808a 0x1fb2040c4bb00e7)) (q (w 0x28cc1b740a7814e 0x40598047055a 0x1c4460886ea81cb 0xc07289fb1622) (w 0x402280470166 0x82c2d3867c808b 0x27ec51987ed147a 0xab43758397105a))) (q (q (w 0x2cc022886110ae 0x141c52789f1139a 0x600080470006 0x6d2022cad90139) (w 0x27419d857b1992 0x39e44d800081cb 0x168403c824719f5 0x104429885d1096)) (q (w 0x760738001003a 0x27ec07281c11015 0x1aec10f82951466 0xab428389f1008e) (w 0x1b5c48c4047813a 0xdac1ff85fb008e 0xe4c1cb8395048e 0x27408c80790722)))))) (q (q (q (q (q (w 0xab405980f10dd6 0x42d080030082 0x141c4f88a4f0cc2 0x39c00e813d14a6) (w 0x41c08a83368003 0x600680008007 0x200eca7b13c1 0x1e442c2404186d2)) (q (w 0x41d489a50a7e 0x1e04107868c808f 0x269429f835513de 0x1e600081570752) (w 0x14841c88a9102d1 0x17ec16288070712 0x1dd42c08a730196 0x2a42059c0010aba))) (q (q (w 0x17d459080e58466 0x243c42188ed0c96 0x73405988bb1246 0x1c7c578867f0956) (w 0x4f4529855d0eea 0x4ec69f8b6c8167 0x12ac40381910a42 0x2ac431685fb0822)) (q (w 0x4f4529858114e6 0xac40be40e7847e 0x192c038854b00aa 0x248c442890f11da) (w 0xbdc07388bb10c2 0x74c321865d019a 0x5642898be10b0a 0x1c7c059812f0702)))) (q (q (q (w 0x273423a86cd0aba 0x411f80470a0e 0x228c55e85f4808f 0x1f3c38f88b5121a) (w 0x1fc2ae80470167 0xd542f98bd6808f 0xea429789a50a7e 0x192a066c00102ae)) (q (w 0x2a0402340e581ca 0x4099806b1376 0x48c03c80cc808f 0x33ba023c9bb008e) (w 0x29242fa82b70696 0x2bbc49983910cbe 0x1c7c2fd85950bfe 0xa4203cc0010aba))) (q (q (w 0x2c7415b88e91bfa 0x8403c862118b6 0x2abc5a689390162 0x25ec2ae87ad0b8e) (w 0x862c085070f3e 0x63424e8c531961 0x2a4405a88090a42 0x219c09781591566)) (q (w 0x410380dd11e6 0x23b407285f480f3 0x22ec442890f1086 0x1c7c03c80870042) (w 0x11d4366855d0eea 0x157405980011722 0x2e44091807f040e 0x21b45f840218002))))) (q (q (q (q (w 0xd141a582170a52 0x8203cc55d010e 0x864dd80471502 0xe3c0bf8a2d15e1) (w 0x2023c0011716 0xb9400040b185be 0x2d61d180008167 0x2066c3a10001)) (q (w 0x97400040e584ae 0x426088800081cf 0x2088c7510001 0x564000412782b6) (w 0x4d60ab80008257 0x209dc3830001 0xe1c000414186fe 0x55e1c580008297))) (q (q (w 0x20acc38d0001 0xea4000415b8712 0x5961c7800082bb 0x9320b4c04104a1) (w 0xbac00041778082 0x1ae035800082f3 0x2099c1330001 0xdf4000419185d2)) (q (w 0x69e12a8000832b 0x20d4c3a70001 0xe0400041b7874a 0x6f602089de8373) (w 0x20e0ca4d0001 0x1e5c000417b82f6 0x7362f080008397 0x20f8c8870001)))) (q (q (q (w 0xc2400041f793b6 0x7fe454800083f7 0x2101cbb10001 0x10435a417f82fe) (w 0x85e0208be68417 0x210ecc630001 0x684000421f9722 0x71e0e380008343)) (q (w 0x354a111c9170001 0x7b4000422b8082 0x8b6680800083db 0x1c5a0d9c1b30001) (w 0xabc00042338082 0x8de4fa8000846b 0x211dcbb50001 0x6fc000423d9326))) (q (q (w 0x9164998000837f 0x2123c33f0001 0x75400041cf839e 0x83e107800083ab) (w 0x2125c9a70001 0x75c0004197832e 0x9364d2800083af 0x2128c5f90001)) (q (w 0xdc4000405b80b6 0x956340800084a7 0x1a7212bc9e30001 0x7bc00042598082) (w 0x81e103800083df 0x20f0c1e10001 0x804000425b9436 0x9765d480008403))))))) (q (q (q (q (q (q (w 0x2102c2050001 0x2e2c00040dd81ba 0x826104800084bf 0x2108c2110001) (w 0x86400042138426 0x98668180008433 0x20d1c1a30001 0x287c000402f805e)) (q (w 0x9be54a800084db 0x2138c52f0001 0x10413542738a9e 0x9e623f800084d7) (w 0x213ec9c50001 0x104029400180ea 0x136020804c80a7 0x3b203ac04101a1))) (q (q (w 0x34fc6d840418082 0xe40798c51038a 0x127413b824d02aa 0x12d402e806b13ae) (w 0x4cc12581d30062 0x14840a788050073 0x242443188ef1522 0x844dd855d0eea)) (q (w 0x14fc22240d19502 0x322076c15d04e2 0x3ce28e815b15be 0x152c34480f51429) (w 0xbcc079812f0372 0x87413b821d04de 0x29cc55885fb0822 0x53e11f858101e7)))) (q (q (q (w 0x7c15c80391005 0x23b4548848d0a42 0x15743ba814f110a 0x84068806b0cc2) (w 0x6e428e401f9502 0x2ac42fd84110d12 0x2a442c08a730a42 0x1dd400f885710c2)) (q (w 0x344540823f0aba 0x241c51c80f2803f 0x844dd801f10b6 0x34068806b047e) (w 0x3f432b8262803f 0x1542a584cd0a56 0x1e64548848d025a 0x2a0402388ef025e))) (q (q (w 0x22244318913108a 0x1dd427e88bd1212 0x273423a86cd0aba 0x1cd201cc21f0a0e) (w 0x28a068c8771796 0x11b4290855b0646 0x9141c880d11522 0x2ac42fd8051043a)) (q (w 0x15743ba858114e6 0x62c00b813d14a6 0x152c07e84750d9a 0x34aa051c047025e) (w 0xf04412818d1b5e 0x1b3407d80a30e8e 0x4ac093820708ea 0x28e023812f0a96))))) (q (q (q (q (w 0x21bc27483eb00dd 0x4f452980a30b16 0x152c07a812b024e 0x197a051c047025e) (w 0x18ca068c26704d2 0x3f405f80c10b16 0x13c068820a81e7 0x62c00b80390146)) (q (w 0x152c07984750d9a 0x48c5408047025e 0xe609e8a53043e 0x2784176837b00dd) (w 0x4f452988b51472 0x4ac093812f0072 0x87c0918a81008e 0xe440c68b128073))) (q (q (w 0x14844eb82450016 0x215c42d87431522 0x11c093812b0072 0x87c10381231502) (w 0x82a005c55d0eea 0x7c0054039809e 0x2942005c9bb0042 0x2f8200fc1890276)) (q (w 0x8632788e1032a 0x1f3c51880331145 0xfc321855d0eea 0x26ec186837711fe) (w 0x2e0068a810016 0xd642c089470171 0xcdc16281c70c66 0x2bc40c9810f0956)))) (q (q (q (w 0x25408a813300d6 0x64a019c13d14a6 0xcc03f403f8276 0xc3400f8095007e) (w 0x4ec06540338266 0x279c0f9811d058a 0x2424099823f1472 0x2a040198945003e)) (q (w 0x4cc00589bb061a 0x6942188336803f 0xce06e81570722 0x1f402e818b0b11) (w 0x54201fc4750d9a 0x1c7c01fc03f17be 0xcec66c40478aba 0x454019812f008e))) (q (q (w 0x2eac1734033812a 0x2d340f983db01ae 0x24244a28a39155e 0xcc42d890d120e) (w 0xce283897b0f3e 0x2a0401981790311 0x26ec005830d003e 0xd6c07c8250803f)) (q (w 0x84409f82768067 0x11e019806b0346 0x2f9202ec00b003e 0xe440c987430e1e) (w 0x52c0b281d70256 0x71a051c00b00ba 0xfa06bc03304e6 0x9840df81150676)))))) (q (q (q (q (q (w 0x1c7c06b812f024e 0x28c02d805d0aba 0x88201fc00b003e 0x1ffc01780a3822a) (w 0x4bc095899913c2 0x1ffa06bc16503ae 0x49c4cc82610146 0x35c0e38273025e)) (q (w 0xcc01f885b11ce 0x2c00f805d1502 0x2824524400b801a 0xfe4ec8922803f) (w 0x161200ec01d0ee5 0x240202ec1950166 0x93c2468a9100f2 0xeec6cc8dfd1c1e))) (q (q (w 0xe440ae801f0d7e 0x1eb43ba84750e52 0x1fc267876b0aba 0x8440d087b480f3) (w 0x2a044dd807902b6 0x273c5f440a38016 0x1e40ad80a30012 0x340058a811376)) (q (w 0x57409180788147 0x2a044dd80a302ae 0x7dc0b640798016 0x21b445b88b31066) (w 0xe440ae85f50d7e 0xc2051c4750e52 0x84c0ad8be90c6e 0x1e400581090146)))) (q (q (q (w 0x2a4408b854a8063 0x23cc48080550302 0x224443388c11782 0x1dd43a980311236) (w 0x1574267807f0d9a 0x424540800b08ea 0xc143c34031801a 0x6c0d8810300e2)) (q (w 0x241c48688b5003e 0x1e623a86cd0e52 0x1e4091815d17d1 0x17fc3e788a30c86) (w 0x34645508ab10aba 0x216c473890911ea 0x2c11f81090062 0x28c06e40319502))) (q (q (w 0x55c005815d0246 0x574091801f0062 0x7e01881570722 0x22c2018c24f11d1) (w 0x2ce45d88b30e9a 0x18743348c3b1451 0x17ec2ae87cf0c36 0x240206bc64b068a)) (q (w 0x35c49188f30e9a 0x6e403f82c30166 0x1e7c00f823f0212 0x43e540800b0a0e) (w 0x2f8208ac64b10a1 0x80c0a5813f939e 0x54610380a3029f 0x3fc02a80f304d5))))) (q (q (q (q (w 0x23cc01f89010a96 0x1fc0a888671182 0x1d4c23a86cd025e 0x294c283879f099e) (w 0x2a044dd810f027a 0x1a8207fc00b003e 0x13b436f8735082a 0x2842f5850100a2)) (q (w 0x1e7c06b834501fa 0x15740b080870a0e 0xac401c4051802e 0x5c32580fd00a2) (w 0x13b434780e080a3 0x14417788b303f2 0x11d4366854b0316 0x1eb401884cf0ed6))) (q (q (w 0x1882028c0870aba 0x218442680d70b8e 0x1fc051805110a2 0x45a028c55d0f5a) (w 0x24042a58a9100aa 0x219c4608bc111e6 0x1d4c01880511122 0x1fc36687750f5a)) (q (w 0x2a0423a855d099e 0x7c09789bb01fe 0x9aa00fc00d0016 0x6c445182b100f2) (w 0x1b343e7879f077e 0x6c50481030e52 0x346423a855d0a0e 0x241c48688b51212)))) (q (q (q (w 0x344dd88e711ea 0x2c00f885b1502 0x1abc36586768037 0x13345a2806f07ea) (w 0x1e640968a910b02 0x21ec47b88fb11fa 0x11d436688b311ca 0x141c3cf855d0eea)) (q (w 0x2ac200fc13d14a6 0x20e42c0827d0a3e 0x14609e8a5311de 0x1e645488c6505a1) (w 0x1dd423a86cd091a 0x1e7c26787530aba 0x8fc028406f8a0e 0x20e40ae815711da))) (q (q (w 0x1eb4018806e80a3 0x4dc028806f8aba 0x1d8200fc9bb003e 0x1f143ad84cd0962) (w 0x143cc8a910b02 0x23ec47e80550dbe 0x1b3445988e510f6 0x1d4c2ae877508ea)) (q (w 0x4f452980f3099e 0x28b413e8838800b 0x36bc01684e70a4e 0x1b3409080f51036) (w 0x148c092402d88ea 0x198401681050f32 0x3d40c584cf0ed6 0x1a3c23a86cd0242)))))))) (q (q (q (q (q (q (q (w 0xb62ae87ad0062 0xb407d86c11161 0x4840c58017000a 0x1b344dd8661003e) (w 0x2a042158a8108ea 0x13c0688176800b 0x1e7c3a686e11806 0x141c04f85610ea6)) (q (w 0x21642aa8a29099e 0x215c430884d10c6 0x2a044dd800510ba 0x2da002c00b0036) (w 0x3d400fc4e71652 0x1b340978121005b 0x17fc01c404f88ea 0x2ac403a8019018e))) (q (q (w 0x28d405481e30bce 0x1034430886310b2 0x1e7c027885d10ae 0x133c28387530ed6) (w 0xe60978a811376 0x23840a080231275 0x26ec18680050072 0x1600d800b1502)) (q (w 0x1201cc10304d5 0x6f40f84005801a 0x21d40978a3f0a42 0x23d44d984ab03c6) (w 0x4b4081826b1472 0x2a044738d190362 0x141c366876b0f3e 0xc344848475099e)))) (q (q (q (w 0x216c45a801b1376 0x34005800511ea 0x64c16283c2800b 0x23ec2c085c7034a) (w 0x294c283897b1202 0x13a200dc095027a 0x16045a683db034a 0x25a028c50712f6)) (q (w 0x2e420c8a91091a 0x1dd4043805111da 0x1eb401884cf0ea6 0x15401c40518aba) (w 0x144479803f0832 0x133c3a984750d9a 0x25400a85070f3e 0xb140c940158036))) (q (q (w 0x218442b8a3500ea 0x25403f801b002a 0x342ae87ad0062 0x2a044dd80050016) (w 0x2441ef8bf8802b 0x3408181b104d6 0x242451c8d1911ce 0x5442d890711ea)) (q (w 0x11d428386cd0f3e 0x5600589bb1502 0x74108826d0411 0x540bc819310ca) (w 0xb42a54015800a 0x2bfc037806b04e6 0xcc43188fd11de 0x9ca00dc1831376))))) (q (q (q (q (w 0x21644c7806b009e 0x84200ec1830066 0x592016c06b0346 0x3d402d854b025e) (w 0xbc00f82728073 0xb6016803901b2 0x4600881a90365 0x2f1c41685fb0431)) (q (w 0x176c5e483150bce 0x215c4268a35081a 0x74016879f10c2 0x444dd85070036) (w 0x2a0400580330306 0x9aa008c005002a 0x6c420c8581033a 0x141c50387530f3e))) (q (q (w 0x346447384cf0206 0x216c48388f51212 0x26ec540800d0022 0xc34470400b8016) (w 0x5400581791376 0x1ac0104005800a 0x3340db82768017 0x20c1084011848e)) (q (w 0x12f453640158212 0x140bf801504ae 0x83428e40159502 0x2bc425a801b8a66) (w 0x5400482570212 0x56002817f1502 0x15d200ec1d90009 0x72010c51d0a22)))) (q (q (q (w 0x6542c24015802a 0x1d9c2a283ba805b 0x1c7c0ad8391007f 0x84402e804f8aba) (w 0x14603580051376 0x240278987027d 0x1ac00289bb00a2 0x215c3a688588013)) (q (w 0xfa027c86110c6 0xfe1c8855d0e3e 0x26002800902ae 0xfc3448b471845) (w 0x540848a810046 0x219a004c009000a 0xfc0024015822a 0x26004815700a3))) (q (q (w 0x1a2402acb47041d 0x6e4002805d8a66 0x283a037c1090012 0x2cc45e407581b6) (w 0x1d40f3812880f3 0x144c2c283110632 0x1e436280f517c2 0x1e7c027812f0a96)) (q (w 0x6e4540806f0a0e 0x1411f810900d6 0x1440a7404f8012 0x26ec0278005040a) (w 0x260c2298b00809f 0x62457985330d12 0xc3409381350976 0x240278a811376)))))) (q (q (q (q (q (w 0x6ac3624051800a 0x10340f1406f8a96 0x155c037885710b2 0x96c272815f0956) (w 0x4cc09784cf0ed6 0xc3402780050276 0x2a044dd800900a2 0xfe01f814a80df)) (q (w 0x504343863709cd 0x152c07a8023007e 0x1bc0048005025e 0xfe0278a8100a2) (w 0x12ac31d8643033d 0x215c42c840d03c6 0x1dac186804f007e 0x1442ae87cf099e))) (q (q (w 0x2a044dd8009025e 0x12ec0254009801a 0x2a042998020807f 0x860bf80051376) (w 0x844dd81b900b9 0x16044a4404b800a 0x1a40da83c1077a 0x133c503812f0aea)) (q (w 0x14cc04d84750e52 0x26ec102814f0722 0x1400480211502 0x6343a1404f8096) (w 0x2d40278bc91626 0x4ac102814f0722 0x1401089bb024e 0xcc454440218096)))) (q (q (q (w 0x101c2a4867900f6 0x15d42bd83cd080a 0x55440989a907b2 0x241028b290286) (w 0x5fc0028a810042 0x95c53f81648097 0x135c356404b8096 0x13e42f84ff1352)) (q (w 0x32245e481d517e9 0x8742a584c305e6 0x2ca407a80d307b2 0x4bc00f804f00aa) (w 0x240028a81040a 0x7e02580211376 0x106c2bd811f0fa9 0x12ec4948189007e))) (q (q (w 0x7c0ba8a810102 0x19a010c0050012 0x26cc3d5851503f6 0x5d44dd8a810016) (w 0x14004801f0042 0xfe11f81568017 0x26cc3d580670a29 0x5d4010800b02d6)) (q (w 0x2400f8a811376 0x1292004c00d000a 0x292419d8351197a 0x12005c1590722) (w 0x6e00e849b0036 0x3e42038011019d 0x42c274833707e6 0xcec1a884a50006))))) (q (q (q (q (w 0x3740ab83911492 0x157c006849b0036 0x465408009000a 0x6e058802d02f1) (w 0x47200ecad91491 0x6c116827701f2 0x4cc03589bb0012 0xc08580d88037)) (q (w 0xe19d8351094a 0x292400fc39102ad 0x3400581910006 0x4400d823d01ba) (w 0x2454080050abe 0x2e02380088007 0x594008c1e1038d 0x1400180330016))) (q (q (w 0x363438540038012 0x152a005c3330672 0x133c503818b002e 0x240a9811c802f) (w 0x6e001813b0266 0x64c0e881df0015 0x2400d814b0017 0x8600181270256)) (q (w 0xb605881410b09 0xc00281e10042 0x72010c0091376 0x8413a80f9001a) (w 0x52c1c880b502ba 0x26ec00d8003005a 0x86002800903c2 0x9b40b582090015)))) (q (q (q (w 0xc3401081790446 0x26ec004801b0006 0x2d41b3801c8007 0x940f0814b0722) (w 0x24001801b0066 0xcc0028011000a 0xe44d80090006 0x15443768d970a61)) (q (w 0xa002c12304fa 0x6540ae80050dd6 0x17bc49040058722 0x34bc1a280e28013) (w 0x1a94078809d0232 0x27c42ae87ad055a 0x14004400b8a0e 0x248413d85848013))) (q (q (w 0x5c2002c009000a 0xab435282931322 0x4603087868013 0x6e17380530315) (w 0x14001801f0dd5 0x18340044005801a 0x1bac1c8803f0006 0x76001850713e2)) (q (w 0x7400fc60d1161 0x7600182ad0a7a 0x86134870d0455 0x21440fe899100e2) (w 0x1c7c2ee801d10c2 0xbfc28389f101e2 0xab408c86eb013a 0x76001855d0f5a))))))) (q (q (q (q (q (q (w 0x23ec31785ff0021 0x17144f7864303ea 0xcec33c82430cea 0x23c375809d05fe) (w 0x3c423a82290116 0xab408c850713e2 0xc74001855d0f5a 0x1a94004891f03d6)) (q (w 0x27c404e823f1322 0x1c7c03882ad0a0e 0x140ab80030aba 0x1bac1c8847d0f7a) (w 0x32a004c003003a 0x152c459823f0186 0x104079806102ae 0x8a4004858b117a))) (q (q (w 0x1ef423a80050cc2 0x141c4f880f108fa 0x1bac04e82ff0722 0x15743d682ad0232) (w 0x2642002c01d0006 0x144308851007e 0x27c437582ad0722 0xc92002c0030a0e)) (q (w 0x12004c2c9067a 0x37c00d4005801a 0x141c4f884cf140e 0x7f406283248023) (w 0x6e001813d13a6 0x1774001828d0015 0x19b411f825e8017 0x440fe80050016)))) (q (q (q (w 0x248a005c0030bba 0x2e001800b0daa 0x4600d82c50459 0x7d441285c506bd) (w 0x8742fd80110e8a 0x1eb438f80050016 0x1a92005c0030aba 0x1bac4cb83410042)) (q (w 0x21840fe8011855a 0xbdc005884b10ba 0x27c42ae871f000a 0x2e2ee80030a0e) (w 0x17ec33d85c50c45 0x63c460821d0cb6 0x265c19d88b710da 0x2c45d82ad0dd6))) (q (q (w 0x1eb438f80050bba 0x292005c0030aba 0x385c2ad824907f6 0xec42328119015e) (w 0x3c41a0806d0d4a 0x2b84375844d132e 0x15743d6871f016a 0x7f4283897b13e2)) (q (w 0xe4457089228037 0x6c3758997068a 0x18ca00dc55d0e3e 0x8e416a832b0182) (w 0xab4352868b0032 0x28d40fe8e170b96 0x6c42e886110c6 0x141c4bd89f105ee))))) (q (q (q (q (w 0x6e09e8a5313a6 0xf6c24186f11561 0x2abc5a6879b051e 0x7603e850712f6) (w 0x323c00e8ae11181 0x1bac01482ad0722 0x22ec428858b117a 0x2c00d886d116e)) (q (w 0x1600680050006 0x1c419e83210da5 0x2e4cb8d3b055a 0x5a200dc885121e) (w 0x1b9c3528d3b04d2 0x183468888770db2 0x27c407e818b0116 0x141c2a58a070e3e))) (q (q (w 0xc38884cf0aba 0x862ee8005025e 0x274c008c0090021 0x141c09e871f13e2) (w 0x217442585dd0aba 0xc010886103fa 0x4bc388801e8043 0x84002800310a2)) (q (w 0x156c2e480a4803f 0x6c00140219c2e 0x860fe80208037 0x3c401089130021) (w 0x3cc045801b03fa 0x152c38880170316 0x1bcc2ae871f025e 0x1e2c23a87070d9a)))) (q (q (q (w 0x46001813d14a6 0x192c51782270119 0x385c5298019051a 0x6b4120813d0f16) (w 0x11d438381fd0012 0x7f423a86f301de 0x212c42e8863146a 0xc002801110c2)) (q (w 0x746ba4009803e 0x1bac156821705fe 0x294c2ae871f132e 0x22f445d858b027a) (w 0x1f2437c87111162 0x294c2a580f30db2 0x14097818b027a 0x7c00184750d9a))) (q (q (w 0x16004885110da 0x3f430888e90015 0x1c7c049808f0a96 0x11d437980f10aba) (w 0x1e540ed81dc8013 0x55c07688388017 0x1b64278813111ca 0x1c419e83910016)) (q (w 0x23a44cb86d50dd6 0x15743d6871f0126 0x11d437980f10d9a 0x243088187025e) (w 0x2600180050b42 0xc23a86f301dd 0x4419089968023 0xc173855d0e3e)))))) (q (q (q (q (q (w 0x5e0f582948023 0x216a004c0090021 0x1fb4120831102e6 0x1b54044880d0526) (w 0xc4258745055a 0x142d087ad0e3e 0x1d4c23a86f30aba 0x460048863099e)) (q (w 0x14008861110ad 0x19245ea40118012 0x1d14156880d0622 0xc519855d0e3e) (w 0x1430880090022 0x10c1808b7c8013 0x4bc00184e907b6 0xb9c388875301ea))) (q (q (w 0x22f44588003099e 0x2442880050c22 0x441f68c8e8023 0x182c00280030012) (w 0xa40014005800a 0x123405d8a588013 0x11d42de8a588023 0x4443c401b8126)) (q (w 0x194000401193c2 0x72c594840f0022 0x7e00181bb0b1a 0x73430284391255) (w 0x6ec008802f01ca 0x39c01c80d88023 0x6ec00f8011000e 0x1e002860b0006)))) (q (q (q (w 0x464476818f11e5 0x1bcc3d6801b01e2 0x157404e86eb055a 0x462ee800308ea) (w 0x1e3058007000a 0x51c32b869307c5 0x1764118401f817a 0x861ad8b3d04a2)) (q (w 0xbc0b381630089 0xc010818303c2 0x182c00280070022 0x461a58dc2800f) (w 0x21843cd800f10cd 0x213400182ad0c16 0x845e4400f800e 0x1eb40c788670306))) (q (q (w 0x7842ae809d0dd6 0x217442585dd0006 0x216c3058861000a 0x1a1a003c007001e) (w 0x138c4098a0f09aa 0x6e156801a801f 0x6a406a40218006 0x32443c840f005e)) (q (w 0x22012c0010136 0x92004c87711d2 0x2c2a012c00303de 0x20e40e2852714ba) (w 0x1640d48237001e 0x60c43c8d0f046a 0x18a447288e7184e 0x51461a8101004a))))) (q (q (q (q (w 0x1400385870006 0x5ec71c823a801f 0x3dc278402d821a 0xbfc1a6800b0816) (w 0x1b34527889d132e 0x3c3bf87790e52 0x23c01288e5005a 0x2403e8a330116)) (q (w 0x8447488771036 0x30d433086290202 0x140a285a10b0e 0x2392004c0070006) (w 0x99400082330336 0x2e43b88e903ca 0x21e4005810b03d9 0xcec40d8d550382))) (q (q (w 0x1bac1a783510696 0x6c47388f3013a 0xdc01a85aa8017 0x160455785c7020e) (w 0x23cc5f1807d1466 0x3c40f4802911da 0x1eb43c58031012a 0x157409e82250de6)) (q (w 0x24005807f08ea 0x260038003000a 0xab404984810671 0xe4405a8d0f06ce) (w 0x2e0f081c7039e 0x3e36681851301 0x1c0018c350015 0xc0a280050012)))) (q (q (q (w 0xc4440d400b800e 0x1d3c04e87fb06a2 0x6c474887711e6 0x2c0048003000a) (w 0x1a240d48bc88013 0x2cfc29085fb0306 0x2e3bf87b91522 0x52c507805b09d5)) (q (w 0x7440d386730002 0x2f2410a85b90b82 0xe4419d8ae104a2 0x2c394889d132e) (w 0x1461a8003005a 0x216c4268c4f10ce 0xc004800710ae 0x2e05a8ae08003))) (q (q (w 0x1c61a81e11792 0x6e00080050012 0x1eb45f78089014d 0x157404e86f30ea6) (w 0x400d8475099e 0x24003886310ae 0xc00381450006 0x2fc06087148003)) (q (w 0x263068000800f 0x3e23a82ad001d 0x8cc09880070a95 0x190c10d82690da6) (w 0x7cc33a81670d4a 0xab419d82ff04a2 0x1bcc078809d0dd6 0x16540fa400788ea))))))))) (q (q (q (q (q (q (w 0x23c003801b8b26 0x222c0018611001e 0x14000855d0f5a 0x3e3088000800f) (w 0x28e401482ad0039 0x6c4838909121a 0x161200ec55d0f5a 0xe440f081cf0162)) (q (w 0x3c404a801d0dd6 0x11d4379860d0006 0x140008007001e 0x1e00280011116) (w 0x172412080190235 0x16b42d886a5052a 0x150c19b4019855a 0x212c00c81f304a2))) (q (q (w 0xbfc254833b10ba 0x28d4232809d0dd6 0x4f43c584750de6 0x24431800f10c2) (w 0x140008003000e 0x9c5044001801a 0x11342d08537013a 0x28bc0448db8800b)) (q (w 0x1d4c156806d0a6e 0x11d43798729099e 0x44a003c55d0f5a 0x182c22640098002) (w 0xc5c98009001f 0x1a240ae81c28033 0x30ac25b85fb036a 0x15d42bb848309fe)))) (q (q (q (w 0x8c4cb8725149e 0x182c00680010056 0xc004816f0032 0x216c3a089c88033) (w 0x8fc097823c803b 0x74049844b078a 0xc1568001032e 0x9e404982e28043)) (q (w 0x8e19d8bef0402 0x65c00182ad0042 0x70a010cb930002 0x15dc2ba825d036a) (w 0x952012c6690c86 0xf40c580f5025e 0x24c00081970006 0x9e00081970006))) (q (q (w 0x218443385c70049 0x1c8c3618955004e 0x1bdc00189970e3e 0x8bc57382ad0046) (w 0xc0cb81790056 0x430580210dee 0x22c200cc0090032 0xa010c81b0686)) (q (w 0x664459402394b2 0x962ab81af1066 0x22d2015c04d08e9 0xab40a4881f08be) (w 0xb600180930002 0xb601680050005 0xb4010c0210139 0x1da016cb930006))))) (q (q (q (q (w 0x2ac00e402f8002 0x215c5c980010006 0xb440688510686 0x943628022803b) (w 0xc01080010006 0xa00ec00d003a 0x21444068343013a 0x19c200ec01d001a)) (q (w 0x7fc327830d04a6 0x860008179045e 0x8e19d839104f1 0x272012c99b004d) (w 0x940bc802117e6 0x86001800d0002 0xa00cc019003a 0xa004c009001e))) (q (q (w 0x272007c0010092 0x65c001800f02de 0x34000801908ca 0x40158002801f) (w 0x7621087f48033 0x40bc8995001d 0x36e426387ea804f 0x22015c7fd0fb6)) (q (w 0x8c51740098c1a 0xc00482ad0cbe 0x23fa004c00d0002 0xbc18680010c9e) (w 0x72440c40238012 0x11744e185d5015a 0x109c14181a91232 0x3c005864f1c02)))) (q (q (q (w 0x10aa005c0090002 0x4e00089b30026 0x24011800b061a 0xc1f680048017) (w 0x2c22640058016 0x442011c0050006 0x624011814d0076 0xc3400780010976)) (q (w 0x5f2011c009000a 0xcf4045801900c6 0x27401480711246 0x1b400d80f10daa) (w 0x27c42ae87ad0e3e 0x1400480030a0e 0x4e400f40198016 0x22c40c582e70832))) (q (q (w 0x273445b886d191e 0x17fc02f401b8a0e 0x21c0748c5d09da 0x27421f834f0696) (w 0x41e4801b00ae 0x22f445b886d061a 0x1eb445d88b31182 0x133c50380030aba)) (q (w 0x140048019116a 0x2c04c80230016 0x2e01280058006 0x218c00080eb032d) (w 0x14005885b004e 0x10ca002c00d0012 0x6ac007400b8002 0x12ec50080728033)))))) (q (q (q (w 0x428a401b8002 0xc1f68006803f 0x2c00783110012 0x14cc0094007800a) (w 0x22dc00e4013803e 0x14cc00d401d90da 0x26d415382588037 0x192c008806301fa)) (q (w 0x1fbc40088050fd6 0x2024401802b0fb6 0x274c2ae871f0002 0xc28389f1027a) (w 0xaac00b8b808023 0x141c4f88011010a 0x7400184cf140e 0x4c23a83c90036))) (q (q (w 0x40018007061a 0x6400783110012 0xc340094001800a 0x1fb415580150016) (w 0x3c00183110002 0x8400680050012 0x12 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h79 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563692 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3910,(R u1 Z8 1),(R u1 Z8 1)⟩,Z937,(R u34 Z1813 34),(R Z2778 u62 62)⟩,⟨⟨Z305,Z4000,Z305,Z305⟩,(R u82 Z1115 82),(R Z2006 u111 111),(R u126 Z3222 126)⟩,⟨⟨(R Z536 u43 43),Z4131,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u18 Z1302 18),Z2283,Z3575⟩,⟨Z723,Z1481,Z2499,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),Z1874,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z342,Z4026,Z342,Z342⟩,Z1182,Z2044,Z3327⟩,⟨⟨Z599,Z4155,Z599,Z599⟩,Z1349,Z2329,Z3615⟩,⟨Z784,Z1532,Z2594,Z3808⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,Z1027,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1232 u96 96) u120 120),Z2109,Z3456⟩,⟨Z630,(R u32 Z1399 32),(R u126 Z2367 126),Z3661⟩,⟨Z821,(R u34 (R u1 Z1663 1) 34),(R u119 Z2639 119),Z3840⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3975 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1072,(R u98 Z1950 98),Z3071⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,Z1264,(R u107 Z2211 107),Z3517⟩,⟨(R Z667 u79 79),Z1440,Z2446,Z3726⟩,⟨(R u82 Z902 82),(R Z1768 u43 43),Z2707,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u98 Z1837 98),(R Z2802 u120 120)⟩,⟨⟨Z310,Z4007,Z310,Z310⟩,Z1129,Z2016,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R u107 Z547 107),Z4136,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1316 82),Z2298,Z3582⟩,⟨(R Z745 u31 31),(R (R Z1496 u95 95) u125 125),Z2525,Z3786⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z986 18),Z1882,Z2912⟩,⟨⟨(R Z351 u79 79),Z4031,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u56 Z1189 56),(R Z2060 u120 120),Z3337⟩,⟨⟨(R Z615 u108 108),Z4165,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1366 u31 31) u59 59),Z2342,Z3619⟩,⟨Z788,(R u126 Z1536 126),Z2610,Z3817⟩⟩,⟨⟨⟨Z194,Z3959,Z194,Z194⟩,Z1039,(R u34 Z1917 34),Z2981⟩,⟨⟨Z429,Z4056,Z429,Z429⟩,Z1239,(R u34 Z2122 34),Z3464⟩,⟨Z634,(R u32 Z1406 32),(R u126 Z2371 126),Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),(R u56 Z2653 56),Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3981,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1081 18),Z1962,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,Z1273,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3536⟩,⟨Z674,Z1447,(R Z2456 u64 64),Z3738⟩,⟨(R u82 Z909 82),(R u107 Z1780 107),(R (R Z2722 u55 55) u61 61),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z1852,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z318,Z4013,Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),(R u56 Z2021 56),Z3317⟩,⟨⟨(R Z559 u79 79),Z4142,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1325 82),Z2307,Z3594⟩,⟨(R Z750 u31 31),Z1500,(R u34 (R u18 Z2551 18) 34),Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),Z1893,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z401,Z4038,Z401,Z401⟩,(R u56 (R u32 Z1197 32) 56),(R Z2086 u43 43),Z3385⟩,⟨Z619,Z1381,Z2357,Z3635⟩,⟨(R u32 Z793 32),(R u32 Z1617 32),(R (R Z2620 u55 55) u59 59),Z3828⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3964 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,(R u98 Z1936 98),Z2994⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R u34 Z2132 34),Z3489⟩,⟨Z651,(R u32 Z1413 32),Z2384,Z3684⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),(R u56 Z2665 56),Z3860⟩⟩,⟨⟨⟨Z277,Z3985,Z277,Z277⟩,(R u18 Z1089 18),(R Z1982 u55 55),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4111,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1282,Z2239,Z3542⟩,⟨Z701,Z1464,(R Z2461 u64 64),Z3749⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z1792 107),Z2733,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,Z1866,(R u56 Z2871 56)⟩,⟨⟨Z330,Z4020,Z330,Z330⟩,(R u119 Z1159 119),Z2033,Z3321⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,(R u82 Z1334 82),(R (R Z2323 u111 111) u125 125),Z3603⟩,⟨(R u32 Z780 32),Z1506,(R u98 (R u82 Z2577 82) 98),Z3801⟩⟩,⟨⟨⟨Z173,Z3949,Z173,Z173⟩,(R u82 Z1010 82),(R Z1900 u97 97),Z2958⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,(R u56 (R u32 Z1202 32) 56),(R u107 Z2094 107),Z3424⟩,⟨Z624,(R (R Z1393 u95 95) u123 123),Z2362,Z3642⟩,⟨(R u32 Z797 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u119 Z2627 119),Z3832⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3971 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,(R u98 Z1943 98),(R u126 Z3003 126)⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R u98 Z2152 98),Z3496⟩,⟨Z663,Z1428,(R u63 Z2396 63),Z3697⟩,⟨(R u18 Z887 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2693,Z3875⟩⟩,⟨⟨⟨Z288,Z3994,Z288,Z288⟩,(R u82 Z1108 82),(R u119 Z1987 119),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z517,Z4126,Z517,Z517⟩,(R u18 Z1290 18),(R Z2245 u43 43),Z3560⟩,⟨Z719,(R (R Z1471 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3761⟩,⟨Z926,(R u34 Z1801 34),(R Z2751 u125 125),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3912,(R u1 Z10 1),(R u1 Z10 1)⟩,Z938,(R u98 Z1826 98),(R u126 Z2787 126)⟩,⟨⟨Z306,Z4004,Z306,Z306⟩,(R u82 Z1120 82),Z2011,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,(R u18 Z1303 18),Z2285,Z3577⟩,⟨Z726,Z1490,Z2511,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3933,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z1875,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z345,Z4027,Z345,Z345⟩,(R u32 Z1184 32),Z2046,Z3328⟩,⟨⟨Z612,Z4156,Z612,Z612⟩,Z1355,Z2330,Z3616⟩,⟨(R u32 Z785 32),(R u126 Z1533 126),Z2597,Z3810⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,Z1032,(R u34 Z1910 34),Z2965⟩,⟨⟨(R u1 Z423 1),Z4051,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1233 u96 96) u120 120),(R Z2115 u97 97),Z3460⟩,⟨Z631,(R u32 Z1400 32),Z2368,Z3663⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3976 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1074,Z1955,Z3085⟩,⟨⟨Z466,Z4099,Z466,Z466⟩,Z1265,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3519⟩,⟨(R Z668 u79 79),(R Z1441 u96 96),Z2448,Z3732⟩,⟨(R u82 Z903 82),(R Z1770 u43 43),Z2710,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,Z949,(R u98 Z1838 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z314,Z4008,Z314,Z314⟩,Z1130,(R u56 Z2017 56),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R u107 Z548 107),Z4138,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1319 82),(R Z2299 u61 61),Z3589⟩,⟨(R Z747 u31 31),(R (R Z1497 u95 95) u125 125),(R Z2537 u97 97),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),Z1886,Z2922⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,(R u32 Z1190 32),Z2064,Z3339⟩,⟨(R Z616 u108 108),(R (R Z1367 u31 31) u59 59),Z2344,Z3620⟩,⟨(R u32 Z789 32),(R u126 Z1545 126),(R (R Z2615 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3961 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1043,(R u34 Z1918 34),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1241,(R u34 Z2125 34),Z3465⟩,⟨Z637,(R u32 Z1407 32),(R u126 Z2374 126),Z3680⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R u56 Z2654 56),Z3849⟩⟩,⟨⟨⟨Z244,Z3982,Z244,Z244⟩,(R u18 Z1083 18),Z1965,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z489,Z4107,Z489,Z489⟩,Z1274,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3538⟩,⟨Z693,Z1452,(R Z2458 u64 64),Z3739⟩,⟨(R u82 Z910 82),(R u107 Z1781 107),(R (R Z2724 u55 55) u61 61),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3922,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,Z1854,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z320,Z4014,Z320,Z320⟩,(R (R Z1153 u31 31) u55 55),(R u56 Z2025 56),Z3318⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,(R u82 Z1328 82),Z2309,Z3595⟩,⟨Z777,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z1894,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,(R u56 Z1198 56),(R Z2088 u43 43),Z3390⟩,⟨Z620,(R (R Z1389 u95 95) u123 123),(R u126 Z2358 126),Z3637⟩,⟨(R u32 Z794 32),(R u32 Z1618 32),(R u119 Z2621 119),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3965 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R u98 Z1937 98),Z2995⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,(R u34 Z2134 34),Z3491⟩,⟨Z652,Z1418,(R u63 Z2385 63),Z3686⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2671,Z3861⟩⟩,⟨⟨⟨Z281,Z3986,Z281,Z281⟩,(R u18 Z1094 18),(R Z1983 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4112,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1285,Z2240,Z3543⟩,⟨Z715,(R Z1468 u31 31),Z2476,Z3756⟩,⟨Z917,(R Z1795 u97 97),Z2736,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1867,(R u56 Z2872 56)⟩,⟨⟨Z332,Z4022,Z332,Z332⟩,(R u119 Z1168 119),Z2039,Z3323⟩,⟨⟨Z593,Z4149,Z593,Z593⟩,Z1341,(R (R Z2325 u111 111) u125 125),Z3604⟩,⟨Z781,(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3803⟩⟩,⟨⟨⟨Z174,Z3951,Z174,Z174⟩,(R u82 Z1011 82),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,Z1211,(R u107 Z2102 107),Z3427⟩,⟨Z625,Z1394,(R u126 Z2363 126),Z3644⟩,⟨Z814,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2630,Z3833⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3972 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,(R u98 Z1944 98),(R u126 Z3004 126)⟩,⟨⟨(R u65 Z450 65),Z4085,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,(R u98 Z2160 98),Z3498⟩,⟨Z664,Z1429,(R u63 Z2398 63),Z3703⟩,⟨(R u18 Z890 18),Z1746,(R Z2696 u120 120),Z3880⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3997,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),(R u119 Z1990 119),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z518,Z4127,Z518,Z518⟩,(R u18 Z1293 18),(R Z2247 u43 43),Z3564⟩,⟨Z720,(R (R Z1473 u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3762⟩,⟨Z934,(R u34 Z1802 34),Z2753,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3913,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z940,(R u98 Z1828 98),(R u126 Z2788 126)⟩,⟨⟨Z308,Z4005,Z308,Z308⟩,(R u82 Z1121 82),Z2013,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u107 Z542 107),Z4134,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u18 Z1306 18),Z2294,Z3578⟩,⟨Z729,(R Z1494 u95 95),Z2512,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),Z1877,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4028,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u56 Z1186 56),Z2052,Z3333⟩,⟨⟨(R Z613 u108 108),Z4159,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1363 u31 31) u59 59),Z2331,Z3617⟩,⟨Z786,Z1534,Z2598,Z3813⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3956,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u34 Z1911 34),Z2968⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,Z2117,Z3462⟩,⟨Z632,(R u32 Z1401 32),(R u126 Z2369 126),Z3665⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 (R u1 Z1668 1) 34),Z2647,Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3978 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1076,Z1958,Z3091⟩,⟨⟨Z469,Z4104,Z469,Z469⟩,Z1267,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3521⟩,⟨(R Z670 u79 79),(R Z1442 u96 96),Z2450,Z3733⟩,⟨(R u82 Z906 82),(R u107 Z1777 107),Z2719,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3919 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u98 Z1841 98),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z315,Z4011,Z315,Z315⟩,Z1132,(R u56 Z2019 56),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u107 Z554 107),Z4139,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u82 Z1322 82),(R Z2300 u61 61),Z3591⟩,⟨(R Z748 u31 31),(R Z1498 u125 125),(R Z2538 u97 97),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3940 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),Z1887,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z378,Z4034,Z378,Z378⟩,(R u56 (R u32 Z1191 32) 56),Z2070,Z3341⟩,⟨(R Z617 u108 108),Z1370,(R Z2354 u62 62),Z3632⟩,⟨(R u32 Z791 32),(R u126 Z1546 126),(R (R Z2616 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3962 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1044,(R u34 Z1922 34),(R Z2991 u62 62)⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,(R u34 Z2128 34),Z3467⟩,⟨Z638,(R u32 Z1411 32),(R u126 Z2375 126),Z3682⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2656,Z3854⟩⟩,⟨⟨⟨Z275,Z3983,Z275,Z275⟩,(R u18 Z1087 18),Z1971,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1277,Z2235,Z3539⟩,⟨Z694,Z1453,(R Z2459 u64 64),Z3741⟩,⟨(R u82 Z912 82),(R u107 Z1789 107),(R (R Z2726 u55 55) u61 61),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z963,Z1855,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z323,Z4017,Z323,Z323⟩,(R (R Z1154 u31 31) u55 55),(R u56 Z2028 56),Z3319⟩,⟨⟨Z575,Z4144,Z575,Z575⟩,(R u82 Z1329 82),Z2311,Z3596⟩,⟨Z778,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3799⟩⟩,⟨⟨⟨Z139,Z3945,Z139,Z139⟩,(R u82 Z1008 82),Z1898,Z2946⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,(R u32 Z1199 32),(R u107 Z2091 107),Z3397⟩,⟨Z621,(R (R Z1390 u95 95) u123 123),Z2359,Z3639⟩,⟨Z795,(R u32 Z1620 32),Z2623,Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3967 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,(R u98 Z1938 98),(R u126 Z2997 126)⟩,⟨⟨(R u65 Z446 65),Z4063,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1251,(R u98 Z2148 98),Z3493⟩,⟨Z653,Z1423,(R u63 Z2390 63),Z3688⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2681,Z3866⟩⟩,⟨⟨⟨Z282,Z3991,Z282,Z282⟩,(R u82 Z1103 82),(R Z1984 u55 55),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,Z1286,Z2241,Z3553⟩,⟨Z717,(R (R Z1469 u31 31) u61 61),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3758⟩,⟨Z922,Z1799,(R u119 Z2738 119),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3930,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),Z1868,(R u56 Z2875 56)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,(R u119 Z1171 119),Z2041,Z3324⟩,⟨⟨Z594,Z4150,Z594,Z594⟩,Z1343,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z782,(R u32 Z1514 32),(R u98 (R u82 Z2586 82) 98),Z3805⟩⟩,⟨⟨⟨Z175,Z3952,Z175,Z175⟩,(R u82 Z1012 82),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,(R u107 Z2103 107),Z3434⟩,⟨Z627,(R u32 Z1395 32),Z2364,Z3649⟩,⟨Z816,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u119 Z2632 119),Z3835⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3973 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,(R u98 Z1948 98),(R u126 Z3010 126)⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,(R u98 Z2163 98),Z3500⟩,⟨(R Z665 u79 79),Z1430,(R u63 Z2402 63),Z3704⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,Z2700,Z3881⟩⟩,⟨⟨⟨Z300,Z3998,Z300,Z300⟩,(R u82 Z1113 82),(R u119 Z1996 119),(R u126 Z3220 126)⟩,⟨⟨Z524,Z4128,Z524,Z524⟩,(R u18 Z1297 18),Z2276,Z3572⟩,⟨Z721,Z1478,(R (R Z2487 u108 108) u128 128),Z3763⟩,⟨Z935,(R u34 Z1810 34),(R u56 Z2756 56),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,Z941,(R u98 Z1829 98),(R u126 Z2799 126)⟩,⟨⟨Z309,Z4006,Z309,Z309⟩,Z1126,(R u56 Z2014 56),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1311,(R Z2297 u61 61),Z3579⟩,⟨Z735,(R (R Z1495 u95 95) u125 125),Z2513,Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z1880,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R Z350 u79 79),Z4029,(R Z350 u79 79),(R Z350 u79 79)⟩,(R u32 Z1187 32),Z2055,Z3335⟩,⟨⟨(R Z614 u108 108),Z4160,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1364 u31 31) u59 59),Z2333,Z3618⟩,⟨(R u32 Z787 32),(R u126 Z1535 126),Z2604,Z3816⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3958,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,(R u34 Z1916 34),Z2969⟩,⟨⟨(R u1 Z426 1),Z4055,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,(R u34 Z2119 34),Z3463⟩,⟨Z633,Z1404,Z2370,Z3668⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 (R u1 Z1669 1) 34),(R u56 Z2652 56),Z3847⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3979 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1077 18),Z1959,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z478,Z4105,Z478,Z478⟩,Z1268,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3524⟩,⟨Z671,(R Z1446 u96 96),Z2453,Z3735⟩,⟨(R u82 Z907 82),Z1779,(R (R Z2721 u55 55) u61 61),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3920,(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,(R Z1850 u108 108),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z317,Z4012,Z317,Z317⟩,Z1141,Z2020,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u107 Z558 107),Z4141,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u82 Z1323 82),(R Z2302 u61 61),Z3593⟩,⟨(R Z749 u31 31),(R (R Z1499 u95 95) u125 125),(R Z2539 u97 97),Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),Z1892,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R u56 Z1192 56),Z2083,Z3382⟩,⟨Z618,Z1375,Z2356,Z3633⟩,⟨Z792,(R Z1547 u96 96),(R (R Z2619 u55 55) u59 59),Z3827⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3963 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1046,(R u98 Z1932 98),(R u126 Z2992 126)⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1245,(R u34 Z2131 34),Z3488⟩,⟨Z650,(R u32 Z1412 32),Z2377,Z3683⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R u56 Z2664 56),Z3858⟩⟩,⟨⟨⟨Z276,Z3984,Z276,Z276⟩,(R u18 Z1088 18),(R Z1979 u55 55),Z3112⟩,⟨⟨Z498,Z4109,Z498,Z498⟩,Z1280,Z2236,Z3540⟩,⟨Z695,Z1455,(R Z2460 u64 64),Z3745⟩,⟨(R u82 Z914 82),(R u107 Z1790 107),(R u119 Z2730 119),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,Z1860,(R (R u119 Z2855 119) u120 120)⟩,⟨⟨Z329,Z4018,Z329,Z329⟩,(R (R Z1155 u31 31) u55 55),(R u56 Z2031 56),Z3320⟩,⟨⟨Z588,Z4147,Z588,Z588⟩,(R u82 Z1332 82),Z2320,Z3602⟩,⟨Z779,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3800⟩⟩,⟨⟨⟨Z172,Z3947,Z172,Z172⟩,(R u82 Z1009 82),(R Z1899 u97 97),Z2948⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,(R u56 (R u32 Z1200 32) 56),(R u107 Z2093 107),Z3408⟩,⟨Z622,(R (R Z1392 u95 95) u123 123),(R u126 Z2361 126),Z3641⟩,⟨(R u32 Z796 32),(R u32 Z1623 32),(R u119 Z2626 119),Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3969 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1058,(R u98 Z1942 98),(R u126 Z2998 126)⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,(R u98 Z2151 98),Z3495⟩,⟨Z654,Z1424,(R u63 Z2392 63),Z3691⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2682,Z3868⟩⟩,⟨⟨⟨Z287,Z3993,Z287,Z287⟩,(R u82 Z1107 82),Z1985,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,Z1288,Z2242,Z3559⟩,⟨Z718,(R (R Z1470 u31 31) u61 61),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3760⟩,⟨Z924,(R u34 Z1800 34),(R u119 Z2739 119),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3931,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),Z1872,(R u56 Z2878 56)⟩,⟨⟨Z336,Z4025,Z336,Z336⟩,(R Z1176 u95 95),Z2042,Z3325⟩,⟨⟨Z597,Z4153,Z597,Z597⟩,Z1344,(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨(R u32 Z783 32),(R Z1525 u62 62),(R u98 (R u82 Z2587 82) 98),Z3806⟩⟩,⟨⟨⟨Z176,Z3953,Z176,Z176⟩,Z1023,Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4047,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1230 u96 96) u120 120),(R u107 Z2106 107),Z3452⟩,⟨Z628,Z1397,(R u126 Z2365 126),Z3651⟩,⟨Z818,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u119 Z2633 119),Z3837⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3974 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1070,(R u98 Z1949 98),Z3015⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1262,(R Z2166 u108 108),Z3505⟩,⟨(R Z666 u79 79),Z1436,Z2435,Z3706⟩,⟨(R u82 Z901 82),Z1765,Z2706,Z3882⟩⟩,⟨⟨⟨Z302,Z3999,Z302,Z302⟩,(R u82 Z1114 82),(R u119 Z2003 119),(R u126 Z3221 126)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R u18 Z1299 18),Z2281,Z3574⟩,⟨Z722,Z1479,Z2488,Z3764⟩,⟨Z936,(R u34 Z1811 34),(R u56 Z2757 56),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
