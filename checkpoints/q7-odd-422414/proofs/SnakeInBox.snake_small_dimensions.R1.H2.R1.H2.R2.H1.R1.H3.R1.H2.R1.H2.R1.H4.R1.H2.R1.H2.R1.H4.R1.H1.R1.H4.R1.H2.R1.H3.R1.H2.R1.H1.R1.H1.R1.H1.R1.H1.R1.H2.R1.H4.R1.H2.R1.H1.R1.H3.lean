import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2546579 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 121510733373595) (lf 3195205)) (node (lf 113811198713999) (lf 68723570860085) (lf 1612345848116297798) (lf 3539321)) (node (lf 981886983818403986) (lf 50033081278475) (lf 13577380161132188794928) (lf 12483584058)) (node (lf 2751782921) (lf 1728595) (lf 8658067569) (lf 14630559834))) (node (node (lf 10134610055) (lf 7717953587) (lf 16980353243) (lf 3359063)) (node (lf 7674638247921714299016) (lf 680003) (lf 7047274537) (lf 9663873040)) (node (lf 2214813711) (lf 5436448843) (lf 1666395090623021106) (lf 102266258800686)) (node (lf 32438747488267) (lf 1089990970954121427) (lf 3457297) (lf 16913309820))) (node (node (lf 2885902347) (lf 16443154611) (lf 6376054863) (lf 3457383)) (node (lf 29139004497941) (lf 98531217785703672605851654) (lf 130307900334283) (lf 138548129792016)) (node (lf 1319057) (lf 12322848423588720623686) (lf 112434676543674628493180980) (lf 12483076154)) (node (lf 3020251149) (lf 16443482325) (lf 3326245) (lf 3020251149))) (node (node (lf 86321394720907) (lf 1531963) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 50029725442067) (lf 14027399367) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 1876149) (lf 62127843434569) (lf 1693423835615526968) (lf 119860592590926)) (node (lf 1360113478899417102) (lf 5973401673) (lf 3408183) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 11879702697) (lf 120960977617050) (lf 3211591)) (node (lf 927820697673220230) (lf 68723570810909) (lf 15638257891) (lf 3391869)) (node (lf 33537051025429) (lf 120410416455883) (lf 132507057660081) (lf 14362632278)) (node (lf 11879653543) (lf 50033618214931) (lf 3195139) (lf 131956025983066))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 139103053766861) (lf 3539287)) (node (lf 3422773267) (lf 1745097) (lf 132506789404873) (lf 95667175669776)) (node (lf 157236471267354) (lf 6241787981) (lf 134706483716275) (lf 119858445107246)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3522841) (lf 138553901154406))) (node (node (lf 9597722763) (lf 3825623079) (lf 14832836769) (lf 3359083)) (node (lf 98966516703378) (lf 113812943986823) (lf 129758144512202) (lf 12482723864)) (node (lf 811043) (lf 114912858300615) (lf 1135041812513980628) (lf 131953878499386)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 3162411) (lf 7315365933))) (node (node (lf 1140973579) (lf 32439015923739) (lf 1089999767986790562) (lf 3391859)) (node (lf 3959644171) (lf 15638077641) (lf 132507057873069) (lf 113260167282716)) (node (lf 6912548903) (lf 132505178595533) (lf 14020102025498824900668) (lf 128656685744206)) (node (lf 97318524510351) (lf 14564384981) (lf 3522871) (lf 97318524510351)))) (node (node (node (lf 1105927) (lf 11879686289) (lf 1810525) (lf 3457359)) (node (lf 82208726765350394861289480) (lf 12416589985) (lf 15504007367) (lf 3539325)) (node (lf 121506840682651) (lf 129207314800843) (lf 132506990543024) (lf 15435874339)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 3350935) (lf 15436914790))) (node (node (lf 40133852274697) (lf 1089970077883973778) (lf 14832803997) (lf 3539291)) (node (lf 10403111059) (lf 1876181) (lf 1049465172316979368) (lf 117657408552976)) (node (lf 1318945) (lf 14832771277) (lf 16309182643) (lf 128654538260526)) (node (lf 102816082649227) (lf 7852466261) (lf 3440927) (lf 133057014022256))) (node (node (lf 11476787339) (lf 20804157478) (lf 14765719712) (lf 3506539)) (node (lf 14362534034) (lf 963883583378350214) (lf 129207784521898) (lf 14630469656)) (node (lf 1859747) (lf 114363102478534) (lf 1990871) (lf 14362001475)) (node (lf 15906218125) (lf 119311441748167) (lf 3408175) (lf 15906218125))) (node (node (lf 43433863553039) (lf 1414162721943142426) (lf 893029) (lf 3539315)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 139104396091565) (lf 126454307012636)) (node (lf 88859811084653856798556166) (lf 14027448465) (lf 139104597410012) (lf 119861129461846)) (node (lf 96768768688270) (lf 51133398278219) (lf 3473723) (lf 96768768688270)))) (node (node (node (lf 4765048839) (lf 16174686353) (lf 51133398229021) (lf 3195219)) (node (lf 114910844559501) (lf 1441952) (lf 1044962122311188646) (lf 3441023)) (node (lf 8117288054694580748428) (lf 981897982156300426) (lf 64329148424243) (lf 16107462768)) (node (lf 15637749897) (lf 120410819158163) (lf 3547567) (lf 16108003440))) (node (node (lf 2885787659) (lf 4094107701) (lf 9298154428528259072156) (lf 3309923)) (node (lf 14161436819) (lf 56630687948871) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 18143888220177) (lf 15906480269) (lf 7852679253) (lf 12482797626)) (node (lf 6862972516324592599178) (lf 14295916693) (lf 3178789) (lf 6862972516324592599178))) (node (node (lf 13624500363) (lf 466969) (lf 1859683) (lf 3285391)) (node (lf 1269787) (lf 5436416071) (lf 62129722712109) (lf 15704342552)) (node (lf 1482921) (lf 113813011087502) (lf 1693423836420964440) (lf 16107044931)) (node (lf 26941189349391) (lf 14430134423) (lf 3522863) (lf 26941189349391))) (node (node (lf 5301723143) (lf 12550750362) (lf 1941733) (lf 3408249)) (node (lf 120409073868947) (lf 43435877294091) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 783718705347707014) (lf 16174948553) (lf 139104597410012) (lf 128657222615126)) (node (lf 26941189365777) (lf 12765570287955624935450) (lf 3309885) (lf 26941189365777))))) (node (node (node (node (lf 1138823) (lf 62125695639569) (lf 120410684874907) (lf 3293509)) (node (lf 113811198697611) (lf 33539064438813) (lf 1612345848116297766) (lf 3187075)) (node (lf 981886983818403978) (lf 58829174300683) (lf 13577380161131920359472) (lf 13825064995)) (node (lf 3825606697) (lf 50033618231379) (lf 1056881) (lf 15369715802))) (node (node (lf 11208351879) (lf 3959840787) (lf 14832853149) (lf 3408215)) (node (lf 7674638256168252850316) (lf 811075) (lf 7584161865) (lf 85771570872336)) (node (lf 6375563279) (lf 6241755211) (lf 16443662563) (lf 11677491246)) (node (lf 58827831894059) (lf 981902380739747986) (lf 3178773) (lf 128658296356966))) (node (node (lf 5033385995) (lf 12416622741) (lf 778327) (lf 3506535)) (node (lf 46731190542357) (lf 98531217821732469624815622) (lf 130307900334251) (lf 10469212184)) (node (lf 319523) (lf 12322848423588720623630) (lf 139104664576213) (lf 15369453626)) (node (lf 7315234859) (lf 16443416725) (lf 3211559) (lf 7315234859))) (node (node (lf 918828891648401546) (lf 33539064487979) (lf 133606435250403) (lf 3482023)) (node (lf 50031738724379) (lf 14564270279) (lf 110016824881924623227781164) (lf 10940022812)) (node (lf 1026919682631073954) (lf 44535523123217) (lf 2072701) (lf 13825253454)) (node (lf 1360113478899384334) (lf 5973401625) (lf 3424567) (lf 1360113478899384334)))) (node (node (node (lf 1335435) (lf 132503030849705) (lf 120960977551514) (lf 3293511)) (node (lf 927837190347636870) (lf 68723570745373) (lf 15638257863) (lf 3416479)) (node (lf 85837127537679366701088780) (lf 129206509478091) (lf 132506789224625) (lf 14630469667)) (node (lf 12416524455) (lf 63227757748243) (lf 3260675) (lf 133055537627226))) (node (node (lf 7305658333200028598407) (lf 102816485367955) (lf 121510733389981) (lf 3391835)) (node (lf 5570256915) (lf 1876169) (lf 132506789404841) (lf 102264245534736)) (node (lf 1288081172622163982) (lf 14027432139) (lf 134706483585203) (lf 11677769774)) (node (lf 102816082665643) (lf 5973385299) (lf 3391773) (lf 131957099724906))) (node (node (lf 10403029131) (lf 170428060811302) (lf 14832771233) (lf 3391851)) (node (lf 116558702747794) (lf 127008023109831) (lf 129758144512170) (lf 548888)) (node (lf 1368227) (lf 114912858300559) (lf 1135041812513980596) (lf 133053390143546)) (node (lf 11879686315) (lf 1540282755513507922) (lf 3309867) (lf 11879686315))) (node (node (lf 1140973575) (lf 1414163272303001642) (lf 1876069) (lf 3424627)) (node (lf 6107127819) (lf 15638143177) (lf 139104127639757) (lf 117658213859356)) (node (lf 3154436103) (lf 14027448521) (lf 14020102025498824769596) (lf 131955220676686)) (node (lf 97318524477583) (lf 14564384969) (lf 3359035) (lf 97318524477583)))) (node (node (node (lf 4764803079) (lf 16174686381) (lf 68725718605909) (lf 3490127)) (node (lf 82209907429036952849072140) (lf 12349472928) (lf 15504007335) (lf 3359103)) (node (lf 121506572230797) (lf 120410416439435) (lf 132506722107568) (lf 15436374118)) (node (lf 15637815465) (lf 120410953392339) (lf 3449251) (lf 15704342629))) (node (node (lf 92368641532038) (lf 1482805) (lf 16980353229) (lf 3318163)) (node (lf 12013723795) (lf 125358554317000) (lf 1080992018976014504) (lf 119856431841296)) (node (lf 2214830105) (lf 15906513101) (lf 1099011914909499570) (lf 131953073193006)) (node (lf 129205167055019) (lf 14564368595) (lf 3473695) (lf 138554572243056))) (node (node (lf 13624270987) (lf 1515577) (lf 14765654176) (lf 3539307)) (node (lf 14362534022) (lf 1035941177416278150) (lf 1941613) (lf 827416)) (node (lf 10773348927599370633250) (lf 936862535504150670) (lf 1892567) (lf 1876035)) (node (lf 1062946280693907596) (lf 14564384979) (lf 3440943) (lf 1062946280693907596))) (node (node (lf 3154239499) (lf 102816351084699) (lf 958565) (lf 3342709)) (node (lf 102814874558603) (lf 1663051) (lf 139104127393965) (lf 128653330300956)) (node (lf 96218610196615) (lf 132505178595473) (lf 16980541676) (lf 14362124374)) (node (lf 96768768655502) (lf 50033349713947) (lf 3506491) (lf 96768768655502)))) (node (node (node (lf 9666409167489381498887) (lf 8855234388183685070992) (lf 68725718605853) (lf 3277139)) (node (lf 114910844690577) (lf 12349472928) (lf 1908841) (lf 3473791)) (node (lf 990879889489084564) (lf 1053955576194228362) (lf 1666395641519816786) (lf 16241279011)) (node (lf 1400875) (lf 133605361377491) (lf 3383707) (lf 16241279077))) (node (node (lf 1812062219) (lf 7852204085) (lf 6376087639) (lf 3342691)) (node (lf 7748434236364146507923) (lf 47834057990151) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 10805813393) (lf 1695823) (lf 68727329415253) (lf 113262180548666)) (node (lf 8633859947400709554314) (lf 14832836821) (lf 3195173) (lf 8633859947400709554314))) (node (node (lf 15944059559947) (lf 3825639449) (lf 63229100089443) (lf 3375473)) (node (lf 1946378251) (lf 5973286983) (lf 68726792478765) (lf 16107044888)) (node (lf 1876137) (lf 1712209) (lf 1693423836420964408) (lf 16241279043)) (node (lf 26941189316623) (lf 972895731106496662) (lf 3277107) (lf 26941189316623))) (node (node (lf 5301985295) (lf 102816283967642) (lf 2007269) (lf 3424633)) (node (lf 120409073868939) (lf 58829979623499) (lf 1974385) (lf 11677319203)) (node (lf 1035920284480454790) (lf 14027399313) (lf 1056863) (lf 131955757547606)) (node (lf 62125695688749) (lf 12765570287405265141786) (lf 3350935) (lf 62125695688749))))) (node (node (node (node (lf 1204359) (lf 11879702701) (lf 120960977617098) (lf 3342661)) (node (lf 113811198697607) (lf 68723570860077) (lf 1612345848116068390) (lf 3219847)) (node (lf 33537319477275) (lf 58829979607051) (lf 132507057856721) (lf 13825761358)) (node (lf 7046832169) (lf 63227757764691) (lf 3162371) (lf 126458467762266))) (node (node (lf 13355835527) (lf 7718002739) (lf 139103053766869) (lf 3424599)) (node (lf 7674638256168252850312) (lf 11953940565911115726914) (lf 7584161833) (lf 9663963152)) (node (lf 157232310468622) (lf 7315497035) (lf 16443662547) (lf 113261375242286)) (node (lf 58827026554891) (lf 1089988771796639890) (lf 3424537) (lf 131956831289446))) (node (node (lf 5033517067) (lf 16443187381) (lf 778319) (lf 3539303)) (node (lf 10182981059645553156114) (lf 118211393167559) (lf 130307900137643) (lf 286744)) (node (lf 352291) (lf 12322848423588720590862) (lf 139104664576181) (lf 126456320278586)) (node (lf 4094042157) (lf 9003002018649834406036) (lf 3260711) (lf 4094042157))) (node (node (lf 918828892453707914) (lf 33539064487963) (lf 1053968771944571042) (lf 3539313)) (node (lf 3959644179) (lf 15638012103) (lf 139104396091627) (lf 95667980976156)) (node (lf 1368103) (lf 62127843434513) (lf 68727329366109) (lf 15369617486)) (node (lf 1360112928808026126) (lf 5973385241) (lf 3473719) (lf 1360112928808026126)))) (node (node (node (lf 1335443) (lf 11879702673) (lf 990912328639266970) (lf 3342667)) (node (lf 1187857) (lf 11658900734477227950124) (lf 15638257831) (lf 3441021)) (node (lf 85837127663781805736280084) (lf 113813212455051) (lf 132506990739664) (lf 14631067738)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3293443) (lf 138553095848026))) (node (node (lf 13745036271623) (lf 133603213615283) (lf 139103053766813) (lf 3473755)) (node (lf 5570453523) (lf 1745101) (lf 132506789159081) (lf 9664225296)) (node (lf 157236471267342) (lf 14832738507) (lf 16309313747) (lf 15369355310)) (node (lf 129204361732267) (lf 6241820755) (lf 3490077) (lf 133056611369066))) (node (node (lf 13624254603) (lf 20804206642) (lf 14564335777) (lf 3441003)) (node (lf 116560313417877) (lf 118211393151111) (lf 129758144315562) (lf 13825064984)) (node (lf 1400995) (lf 114912858267791) (lf 1103514964915290292) (lf 138550948364346)) (node (lf 15906218155) (lf 1540282755513507910) (lf 3326251) (lf 15906218155))) (node (node (lf 3154255887) (lf 1414163272303001626) (lf 827491) (lf 3473779)) (node (lf 6107389979) (lf 14564270217) (lf 139104127639725) (lf 119857237147676)) (node (lf 6912598055) (lf 132505178595529) (lf 14020102025498287898684) (lf 133054732320846)) (node (lf 96218744414351) (lf 119311374647496) (lf 3391803) (lf 96218744414351)))) (node (node (node (lf 2617368583) (lf 11879653521) (lf 51133398294557) (lf 3539279)) (node (lf 97316511015053) (lf 1507504) (lf 127008828350631) (lf 3383707)) (node (lf 121506572181645) (lf 129206509461643) (lf 1990771) (lf 15704809578)) (node (lf 12416524425) (lf 133605092925651) (lf 3482023) (lf 15705350250))) (node (node (lf 109962438189190) (lf 3825639475) (lf 14832738461) (lf 3514795)) (node (lf 12013756563) (lf 1630279) (lf 1925227) (lf 9664503824)) (node (lf 2214830097) (lf 14027432077) (lf 2007157) (lf 133052584837166)) (node (lf 129204361715851) (lf 14832804051) (lf 3490079) (lf 138554706460786))) (node (node (lf 11476885643) (lf 466997) (lf 14497218720) (lf 3178861)) (node (lf 10330573028833030774804) (lf 1035945575462789254) (lf 68727060930667) (lf 1875992)) (node (lf 1482915) (lf 114363102478478) (lf 16242229462) (lf 15435874371)) (node (lf 1433647) (lf 14564384967) (lf 3457327) (lf 1433647))) (node (node (lf 5301723147) (lf 12550815914) (lf 1876195) (lf 3252619)) (node (lf 120407060603019) (lf 50033081294923) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 127005338443943) (lf 16174948557) (lf 16980541660) (lf 15369683030)) (node (lf 96218677297294) (lf 12765570287955625001034) (lf 3522875) (lf 96218677297294)))) (node (node (node (lf 9597689991) (lf 1466419) (lf 14832853205) (lf 3293523)) (node (lf 6493974569610265067656) (lf 581699) (lf 7584161895) (lf 3506559)) (node (lf 990878240020267148) (lf 1053962173263995018) (lf 1666395641519816754) (lf 16241680498)) (node (lf 32438747504683) (lf 120410953375891) (lf 3424519) (lf 16242221170))) (node (node (lf 2885804043) (lf 12416622771) (lf 6376087631) (lf 3359079)) (node (lf 1220629) (lf 56630687883271) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 10805813393) (lf 44535523139655) (lf 8389566549) (lf 117660227125306)) (node (lf 8633913990596238000266) (lf 16443449557) (lf 3227941) (lf 8633913990596238000266))) (node (node (lf 24740957921293) (lf 3825541145) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 3959660571) (lf 7047028807) (lf 68727060930637) (lf 16241279000)) (node (lf 1482925) (lf 62127843434573) (lf 1693423836420833336) (lf 16912449603)) (node (lf 25841409253391) (lf 1777753) (lf 3309875) (lf 25841409253391))) (node (node (lf 113809185431691) (lf 102816283967642) (lf 1892455) (lf 3449251)) (node (lf 837755303000948874) (lf 58829040082955) (lf 13577380161132188991568) (lf 11678277678)) (node (lf 1384489) (lf 16174948497) (lf 25636634718) (lf 133055269191766)) (node (lf 26941189333009) (lf 121510733439179) (lf 3547567) (lf 26941189333009))))) (node (node (node (node (lf 1335431) (lf 132503030849709) (lf 990912328639266970) (lf 3162439)) (node (lf 783705509597364358) (lf 68723570860061) (lf 1612345298024710182) (lf 3375485)) (node (lf 51129505521691) (lf 99740291179273090748661770) (lf 132507057856689) (lf 14362001443)) (node (lf 7046897705) (lf 63228026216531) (lf 3187075) (lf 128657491050586))) (node (node (lf 11208417415) (lf 7717937171) (lf 121510733455517) (lf 3490135)) (node (lf 7674638256168252833928) (lf 1679561) (lf 108807456308923179341512744) (lf 10939924496)) (node (lf 1288081172622163982) (lf 5167996941) (lf 16443662515) (lf 117659421818926)) (node (lf 90067113590792198824411146) (lf 1089990970819895442) (lf 3490073) (lf 133056342933606))) (node (node (lf 80396297311661228071944203) (lf 1098979476296319124) (lf 14832836817) (lf 3211625)) (node (lf 117108525670547) (lf 127007486189767) (lf 129207851638955) (lf 11677319192)) (node (lf 417827) (lf 12322848423038629232654) (lf 139104664330421) (lf 128655343566906)) (node (lf 7315267629) (lf 1761367) (lf 3309863) (lf 7315267629))) (node (node (lf 1171471) (lf 33539064422427) (lf 1089997568963535010) (lf 3359091)) (node (lf 6107127827) (lf 14564335817) (lf 132507057873101) (lf 102265050841116)) (node (lf 3154452519) (lf 14027448525) (lf 14020102025498824900700) (lf 126457662455886)) (node (lf 97318524510375) (lf 5973286937) (lf 3506487) (lf 97318524510375)))) (node (node (node (lf 89070240874630) (lf 16174686383) (lf 120410617757850) (lf 3440975)) (node (lf 26939175837705) (lf 11658900734476825231388) (lf 128108608413863) (lf 3506557)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 132506990739632) (lf 1876003)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 3326211) (lf 15435874405))) (node (node (lf 22541666230281) (lf 133603213598867) (lf 16980353237) (lf 3490139)) (node (lf 10403094675) (lf 1876173) (lf 1080992019110461608) (lf 113259361976336)) (node (lf 157236471218190) (lf 15906480331) (lf 16309313715) (lf 126455514972206)) (node (lf 129205167038635) (lf 5704933397) (lf 3408159) (lf 138554169589866))) (node (node (lf 10403045515) (lf 20804206630) (lf 14765719760) (lf 3457387)) (node (lf 10134634630) (lf 127007486173319) (lf 1062978719843958954) (lf 14362001432)) (node (lf 1466531) (lf 113813078204559) (lf 1990887) (lf 13825065027)) (node (lf 15906250925) (lf 1540282755446358086) (lf 3359023) (lf 15906250925))) (node (node (lf 5301739535) (lf 1414163272302936090) (lf 860261) (lf 3506547)) (node (lf 102814874558611) (lf 15638012041) (lf 139104396091597) (lf 15369207836)) (node (lf 6912532487) (lf 16174948559) (lf 139104664527069) (lf 138552290541646)) (node (lf 96768768688294) (lf 1794139) (lf 3440955) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 16174686377) (lf 68725718605901) (lf 3162451)) (node (lf 97317584773263) (lf 1507488) (lf 15503777959) (lf 3408255)) (node (lf 720662262378037388) (lf 129207314768011) (lf 64329148555315) (lf 16107044899)) (node (lf 15637881001) (lf 133605361361107) (lf 3514795) (lf 16107044965))) (node (node (lf 1138699) (lf 3557187605) (lf 16980353181) (lf 3162467)) (node (lf 14161240211) (lf 47834058006599) (lf 59930565173291) (lf 15369109520)) (node (lf 2214797329) (lf 15906611405) (lf 8389566579) (lf 138550143057966)) (node (lf 129205167022219) (lf 16443416787) (lf 3522847) (lf 129205167022219))) (node (node (lf 13624369291) (lf 466985) (lf 120960776274080) (lf 3342701)) (node (lf 10330573028833030774792) (lf 1646665) (lf 62129722712141) (lf 15435874328)) (node (lf 1417385) (lf 114363102445710) (lf 7852597305) (lf 15704342595)) (node (lf 26941189349415) (lf 14430134471) (lf 3506479) (lf 26941189349415))) (node (node (lf 3154239495) (lf 12550815898) (lf 1908965) (lf 3375481)) (node (lf 120409073885339) (lf 58829174317131) (lf 9298226494919463764140) (lf 133051376877596)) (node (lf 127005338427527) (lf 14027432081) (lf 16980476124) (lf 126458199326806)) (node (lf 1450033) (lf 12765570287955625000986) (lf 3244349) (lf 1450033)))) (node (node (node (lf 11208302727) (lf 3959857203) (lf 14832853197) (lf 3342675)) (node (lf 7674566190327676371080) (lf 614467) (lf 7047274569) (lf 3539327)) (node (lf 990879889489035404) (lf 1679437) (lf 1666395641519685682) (lf 16912769148)) (node (lf 58827026571307) (lf 133605361344659) (lf 3391755) (lf 16912449637))) (node (node (lf 5033287691) (lf 12148170901) (lf 778331) (lf 3424615)) (node (lf 15944596496403) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 1319069) (lf 43435743043599) (lf 8389566517) (lf 119859250413626)) (node (lf 4094009387) (lf 14564368533) (lf 3309861) (lf 4094009387))) (node (node (lf 42333143965709) (lf 12416614568) (lf 106994141352965631956762658) (lf 3441009)) (node (lf 6107144219) (lf 5973352521) (lf 68727060930605) (lf 16912449560)) (node (lf 1876141) (lf 44535523155985) (lf 1693417238545760312) (lf 117661569302606)) (node (lf 1360113478899417126) (lf 5973401685) (lf 3359031) (lf 1360113478899417126))) (node (node (lf 113809185431687) (lf 33539064504349) (lf 57731273252903) (lf 3473785)) (node (lf 981870491076804746) (lf 58829979639883) (lf 13577380161132188991536) (lf 12482723875)) (node (lf 3825541159) (lf 8855378520966094717072) (lf 1056893) (lf 138552827412566)) (node (lf 62125695688745) (lf 121510733439131) (lf 3178821) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a270c47109c1 0xaca3dbc1430292 0xb841aa47b985ce 0x1b40f047bb86b2) (w 0x18f634a863c8f7b 0x4a23dfc67d0ba5 0x14404347c181da 0x1f1606c82768f87)) (q (w 0x197a3e3c67d0cf5 0x19ee33d87c98cfa 0x15622e7c6950b9d 0x3b43a247cb893a) (w 0x1a4c2be47cd8f0a 0x1a5433b47cf8b36 0x1f4e34a86928fa3 0x12043eac63d0ced))) (q (q (w 0x17aa3ebc49d0f96 0x165432045eb8d2a 0x19da3edc4870fb3 0x1f762be87d38fa6) (w 0x19dc2ad47df8f96 0x1f463e885de8fc3 0x9d23f1c3110809 0xcac3dc47e58366)) (q (w 0x196a3f4c3570fcf 0x140c34987eb8d2a 0x16642db46938afa 0x1fb60d981f48b6f) (w 0x9e23f7c16d03bd 0x173c32d47f18336 0x1fce34e857c8b9f 0x16ca3fac5b50b2e)))) (q (q (q (w 0xd5a3fbc5d50cc6 0x3b409547f9856a 0x1fa63f483588ff7 0x3a3fec1a303c1) (w 0xd5a3ffc14f045e 0x123c258480186e2 0x19ec27f448f85ca 0x15fc26a849d0ac2)) (q (w 0xb4c1b482b29007 0x1fdc095480585c2 0x2026272850c900f 0x114422983b30fcd) (w 0x1152405c40b0812 0x1c24007480d86de 0x20462cd8686901f 0x1152409c6630c21))) (q (q (w 0x18d4309481586f2 0x20662c985e2902f 0x1a2c2f6481b849e 0x3a40fc5af103b) (w 0x1c7c007470d8e1a 0x1c06380800e9043 0x170415285910c09 0x20961b582b29047)) (q (w 0x114422a8433085e 0x20a61658350904f 0x15f2412c41f1049 0x10bc15946998d32) (w 0x73c14c482b8866 0x102a417c577105b 0x1752418c4290612 0x2408048338b2a))))) (q (q (q (q (w 0xd9c15941018206 0x20d6221877e8207 0x20de22284430ebd 0x93a41cc6950bbd) (w 0x165c2f3483b8fa2 0x20fe2da824f107b 0x210623c847b0ae1 0x16c4421c67d0c49)) (q (w 0x1882423c3cd108b 0xf34424c6770d2a 0x20642d8484b8aba 0x213e41f8124909b) (w 0x214628185990cc9 0x15f42ea86630d35 0x1762429c1e30bab 0x215e0f188558b32))) (q (q (w 0x21661e688430c1d 0xaca42dc2050531 0x1a2c34444298852 0x165e2cb85b490bb) (w 0x1c263ba870902c5 0x15ca42fc5ff0549 0x58a430c47908f6 0x170238fc7a10e3e)) (q (w 0x9d22c8c1530b22 0x7ba2e0c27700aa 0x83c14a48638366 0x219e40e85e090cb) (w 0x188c434c68b0c55 0x21ae42681248c47 0x1eca436c2c506ad 0x20aa437c76f06de)))) (q (q (q (w 0x21c61b783790eca 0x178a439c8130b65 0x84c14c47bf8f7e 0x21de221872690eb) (w 0xd5c1a88053010d 0x21ee221877490f3 0x114c1a8832d0565 0x21fe423812c90fb)) (q (w 0xd9c43e48818e4e 0x220e222872490fb 0x2216221843f0ee1 0x1212443c3130809) (w 0xd143af4889893a 0x16543128611079a 0x4b42d885b30b26 0x1bf637e800e9117))) (q (q (w 0x4b2382c705001d 0x144a446c1e30fee 0xba42584805900a 0x1bc2447c5110a1e) (w 0x1a72448c74501ba 0x16d62da869d8c6a 0x144a449c7f50259 0x198244ac2e705d6)) (q (w 0x226628188978b2a 0x226e02b84cd08d1 0x227623c833309f1 0x19dc44fc6950c91) (w 0x13f433d85609143 0x229616783569147 0x229e0ab815d04bd 0xc72454c67d0cd5)))))) (q (q (q (q (q (w 0x22ae1ab83590656 0x199a3f5c7eb0c91 0xccc27b48ad8d2a 0x56c0cb85130a1e) (w 0x22c61668356915f 0x1024207832d0635 0x22d60b687849167 0x178245bc8ad0cb5)) (q (w 0x9d245cc6690d16 0x22f60cd88bb843a 0x15ac333c8110ccd 0x15ec11282870a3a) (w 0x22fe33b85609023 0x1ac2460c7eb0979 0x13da461c6bf0aa2 0x15443d348c588f2))) (q (q (w 0x153c3be48c78aa6 0x231e46388c98eee 0x15ec26a849d1145 0x232e11e82769147) (w 0x792466c85d0cf1 0x1a0c2c248cf8f7e 0x54c00085b911a3 0x67e0cf81a511a7)) (q (w 0x19a20d2c34b0a25 0x22e412646698d16 0xbcc25c48b98a3a 0x161c2c2800091ab) (w 0x161e17082d48b0b 0x235e0dd81cb0529 0x12f246cc259049d 0x217432e46498c92)))) (q (q (q (w 0x19262cd864891b7 0x206a46ec5370a3d 0x1f442b0481b84b2 0x161c1aa47d1849e) (w 0x72c0de458786b2 0x238634585d091bf 0x237c0f948e38bda 0x5340fa48df83ea)) (q (w 0xa5246fc8df0296 0x5b412748e5842e 0x23a61b682b291cf 0x792475c22504e1) (w 0x16642fa48ed82da 0x17d629b856a8b33 0x119a477c16d090d 0x1342478c15108ea))) (q (q (w 0xd62479c05500ae 0x127445f48f58622 0x23de24e8560917f 0x147247cc4e50995) (w 0x14d42b848fb8a6a 0x5940cd81f491fb 0x24060d981f091ff 0x15d2481c2590d99)) (q (w 0x96436749058a6a 0x24261128520920f 0x1014212c4250851 0x242e1de854c8853) (w 0x21ae12c886b0499 0x23f2486c2410ae9 0x3e420448fd89a6 0x193e331864e921f))))) (q (q (q (q (w 0x12f2488c18903e1 0x1a2c32549138346 0xe9248bc5e1122b 0x142427a4919876e) (w 0x247626985769237 0x12fc335867d0c99 0x12a4286464d8a36 0x173e2e781e08cd7)) (q (w 0x192a48fc1650931 0x7dc289464b91c2 0x24861e0857691c3 0x185e2ff86830c2d) (w 0x2092491c5370edd 0x114422a8825883a 0x249e1b7844e924b 0x23da494c3e30ac1))) (q (q (w 0x13542b648f78af6 0xe6e1cd840e9257 0x18fa496c4d50a01 0x107c159463f8cfa) (w 0x24c620f8404925f 0xaca41dc83b0ab5 0xb141a849338776 0x120c25b84fe926b)) (q (w 0x64c25844b783be 0xaca49bc50d0a22 0x77a49cc3e907d6 0x144249dc24f0f7e) (w 0xb8c159493d86de 0x250649c83da927f 0x24ba4a1c32d07fa 0x215c3404945883a)))) (q (q (q (w 0x14dc1f1855c90af 0x2526433824c928f 0x196c2e98641096d 0x17942cd85930b2a) (w 0x127412785df0bc6 0x8040b6857b04b2 0x164e0da81f4896f 0x40a2cac64f0979)) (q (w 0x20cc0f0410386d6 0x177e416889c8b37 0x23da2f1c36f06a1 0x1762416c16d10ae) (w 0x7dc14d45d990a2 0x23ac112894890a3 0x57410d829890af 0x1efc127494982b2))) (q (q (w 0x446885fe9297 0x88c46948d1854a 0x63c12f494d843e 0x254614c8297129f) (w 0x11424a9c3790565 0xfb44aac4550662 0x54a4abc2a7055a 0xb9c22848239046)) (q (w 0xef42b8495988a6 0x1c94220872692b7 0x1dc407186ea92bb 0x1c9c21d872892bf) (w 0x119623a846492c3 0xd424b1c2e305a1 0x1c9408189658622 0x1cb4231872f0572))))))) (q (q (q (q (q (q (w 0x10842ba4967856a 0x25ae221812892d3 0x16ba24ac49511e1 0xddc229496d8d16) (w 0x1f4c2ae496f8282 0x25ce29b89718afa 0xfd44bac8690d2d 0x154c23349778afa)) (q (w 0xc0446844678aa2 0x207c137497985ea 0x101402b831a92f7 0x2134096497d8812) (w 0x14ac2a6497f849a 0x4f41bf452b8482 0xab4154844f08a2 0x13de19b84f69303))) (q (q (w 0x143a4c1c4c704f9 0x135425c4985842e 0x25b64b6862a930f 0x262607683f90f82) (w 0x23461c4838311a1 0x198c34dc69b0af9 0x254a320c6411317 0x37c1fc495386ea)) (q (w 0x13da4c7c2ff131b 0x2646289850d039e 0x4a24c9c24104e9 0x4d4361499581ba) (w 0x7401a49978d42 0x7d201ac0a70146 0x13c1aa40a39222 0x16d4095491180ae)))) (q (q (q (w 0x17ec30645b58afa 0x266600083070b1e 0x93441ec83d0c4d 0x4a4426824c9337) (w 0x1ccc2728736933b 0x4b24cfc5830afe 0x4a24d0c3cb108a 0x1fd40944847908e)) (q (w 0x269634b857c9347 0x26a634489a78d16 0x159c20d811d0dc9 0x15f434e8626823b) (w 0x1f024d5c3cd0d3b 0x1a2c34b49ad8fea 0x26a42b346898d12 0x181630282a4935f))) (q (q (w 0x1b1a4d8c1950535 0x190424049b387c6 0x113a4dac733093a 0x1f542b049b786b6) (w 0x1cbc399849d0902 0x1a3e31a868e8fab 0x148c27c81cd09a1 0x1b1a4dcc2ad0a86)) (q (w 0x26cc2b049bb84b2 0x1984331867f1376 0x1ccc24e89bd89fa 0xb541a8835b0bc6) (w 0x1cbc26985510e4e 0x270631a8626937f 0x1a262be86890ad9 0x270e15c843d1355))))) (q (q (q (q (w 0x13e44e2c82b0ae9 0x1f524e3c4d1039a 0x1cb44e384591376 0x270c39347d5855a) (w 0x1ca44df87250aa2 0x166434f49bf8e5e 0x26fa4e1c57d04e2 0x26fe2a887271366)) (q (w 0x26fc4e3c41d0809 0x1f2c33d84fc937f 0x1cbc399849d0cf7 0x184c347811c9393) (w 0xae41a088f3009a 0x27241b787250632 0xab4269844f06b6 0x1c9c26082f30e5e))) (q (q (w 0x14d42a889610e52 0x1cdc1e083c3077a 0x154439389b30a86 0xf0e15c89aa823b) (w 0x1a7c2f4c5fd0bd1 0x964309c57d049a 0x13f24e4c6c70d1f 0x25844e449cb86b6)) (q (w 0x2736299821d0aa2 0x273e4df84c1023a 0x1c9c4e8c9b31355 0xc4439282b912ba) (w 0x26fc2a88727139e 0x941a849bf8e5e 0x96442549cf86aa 0x1c9415c86c707c6)))) (q (q (q (w 0x4744b089b9124e 0x1544393872f0e5a 0x4761e083bd0a6a 0x1b1c1a083e310b1) (w 0x257415c844f06b6 0x101417983110e4a 0x1cbc1de83c1023a 0xa6a08ec5510e4e)) (q (w 0x8744e4484b84a6 0x19824dcc53310b3 0x262e27e86619316 0xae439289cf06b6) (w 0x134c39987d5093a 0x26fc08e87270e5e 0x273a3eac55112c2 0x85c14c49c986de))) (q (q (w 0x15441e1872693a7 0x1cbc3ea89c90e4a 0x26cc2a88961137e 0x27323eac5510e4e) (w 0x1f5608e87d50982 0x257442c49bf938e 0x26fc26083110a66 0x153c2a8811d0faa)) (q (w 0x1f562f48250823b 0xb5208ec99f0239 0x113a42cc351139e 0xfb422749bf87ba) (w 0xccc19b8551138f 0x476396811d0566 0x273619b8333089d 0x17fa4eac7dd0ac1)))))) (q (q (q (q (q (w 0x118415286370d06 0x1f2c24083610a7a 0x196c33b864309fa 0x188431386950c6a) (w 0x17fe15c849d0792 0x13f2310c49d0901 0xf241ae86250f92 0x26cc24e82b90bfe)) (q (w 0x17fe42183ca86bb 0x189627e88db0acd 0x9bc2f6c9a70bd9 0x1c944ae835c8c4f) (w 0x13ac19988590e6e 0x1cac37d8723065e 0x1c9c39784d3096a 0x26f21aec733133e))) (q (q (w 0xecc1da844f06b6 0x1ccc24e835d0566 0xe0426985150e5a 0x1c9c2a7872f023a) (w 0x27421aec99f0aa2 0x249c34ac7250572 0xe5c1d983b512c2 0x267c1ae84e70566)) (q (w 0x153c2a8872f0e4e 0x216208ec72d023a 0xd7615981030616 0xfe23e4c30f1261) (w 0x180c15248db81da 0x24c621f857c8c07 0x96449887d30ac1 0x1f763ee85588fa7)))) (q (q (q (w 0x184433185b30255 0x185e30b82a48c23 0x103a317c6350c5d 0x1f7c399493181f6) (w 0x26d64da872e934f 0x26cc4d3c9a70e5d 0x27461b78936937b 0x132c26480590631)) (q (w 0x17b62f6826c93af 0x25844ecc41d0fc5 0x150c217857093b7 0x277e2bf873713bb) (w 0x1c9a4f0c253052d 0x1a5639785510d2a 0x1b1a4f1c9b30e4d 0x1ccc24e89e30fa6))) (q (q (w 0x25d41fb49e38e5e 0xeec22a49758afa 0x15444f149e588a6 0x1a544ec872913a2) (w 0xa5234ac11d0e5a 0xae44da49d1832e 0xf0e1e1872e93c7 0xf0a4f3c82b0ae1)) (q (w 0x27a639283c39366 0x27a24f5c953126d 0x1a542a8872706ba 0x276c1ae46958e5a) (w 0xd024edc72d12ba 0x276c34a49e98572 0x27ac39946958aa2 0x1cb434a858313be))))) (q (q (q (q (w 0xfda34ac54f023a 0x1a5c345862b01be 0x1bc449462b8afa 0x1b94208862a8d2f) (w 0x277e037812a93b7 0x1bc35449eb81be 0x11960a8846493db 0x15220bcc14b02f1)) (q (w 0x11ec2a6454988f6 0x11a60a884688a9b 0x6e2118c14f0461 0x5340de41b9829a) (w 0x6ee0a681ba837b 0x123a0bdc14b02f5 0x11ec2a5448f88ee 0x13d623c84f48a97))) (q (q (w 0x12ca257c477095d 0x11e427c44b388ee 0x12c623b84b089f3 0x14aa485c47b1215) (w 0x544233452b88f6 0x6a60a281a888cf 0x129a3e5c5830f95 0x11cc2a044a788de)) (q (w 0xb0e14e82c28a83 0x8a2183c29f060d 0x11c42714229828e 0xe46150839089c7) (w 0xe3a1c6c2a10719 0x5140d3438f8542 0x5c60a18170834f 0xafa160c29d0581)))) (q (q (q (w 0x52422f42bf853a 0x11760a4845c88bf 0x246a230c14908c1 0x10fc3e0491b88f2) (w 0x1f5e2c187d68f83 0x260246bc14d11ad 0xa7c4cc49818862 0x226e0a8889a9333)) (q (w 0x25e20cfc145033d 0xa844684979853e 0x21f6153887c91a3 0x222a440c8771101) (w 0x1634000488b906e 0x163e2c780008b1b 0x22c4c5890001 0x167400d40018b16))) (q (q (w 0x11e2cf80468037 0x54a2c5c5b902a5 0x16f40a9459d8b76 0x54e2df81528b3f) (w 0x15f2152c6010549 0x1a2c2d5457d8d3e 0x11e34580468b57 0x6a2d2c67d0b49)) (q (w 0x198c2d0401b8cfa 0x169e31a85a68b43 0x16a22d6c6350b59 0x1a0c31b45a98bfa) (w 0x16ee34186068b73 0x18622dec6830b91 0x1a142c445bf8d0a 0x1676342859c8b13)))))))) (q (q (q (q (q (q (q (w 0x167a152c6850549 0x19642e2459f8cea 0x632c80008b8b 0x18722e4c6330c15) (w 0x18cc2c645fd8c66 0x180631986028b1b 0x163a2e6c5fb0b99 0x52c007458f8bf6)) (q (w 0x5560aa800e8297 0x3a0a8c151001d 0x53c007414d829a 0x17ee389800e829f) (w 0x3a301c71d001d 0x1b8c00746078e32 0x186638a800e8c17 0x58a007c6a7001d))) (q (q (w 0x2c0b14007800e 0x3600681628017 0x11720b1c2a308bd 0xa8c230445d8546) (w 0x58e236816288bf 0x117a22ec46d08b9 0x11d4234445f88da 0x11a60c6848e88c3)) (q (w 0x246a247c3b70a55 0x10fc4c4452b8666 0x18ce02a889a8c3b 0x21f231ac4431355) (w 0x159427e4637855e 0x26f4434889707ea 0x1ccc24e89a50d36 0xd6c2bf82f3124e)))) (q (q (q (w 0x14b422784c913ae 0x258439389e70e6e 0xe541d983b70e52 0x1cb41598397076a) (w 0x1cbc34a8381023a 0xf841ef8600872b 0x159615a835087c3 0x2574392857f0785)) (q (w 0x279c393835d0e6e 0xe5415685250aa2 0x153c34a811d0e5a 0xd7617f89e8823b) (w 0x279c39b43958e4a 0x127427e84d309aa 0xf0e08e87310e5a 0x19661ad836f0729))) (q (q (w 0x73c0ab84b10a25 0x19d649b8663918a 0x1a6c40986591379 0x1cbc394872712c2) (w 0x19f622787370afe 0x1a0e0058007029d 0xdd4342c3c30e65 0x10fc394468b86b6)) (q (w 0xd6c1b383948d2b 0x1a7e17f8976872b 0x208a16fc2df1045 0x6ea24fc49f0942) (w 0x2dc13b46a780aa 0x1c4e33085008dc7 0x25aa2eec58d0bb9 0x1c663f987158b2e))))) (q (q (q (q (w 0x1c762ae88490795 0x1cca424c69d0795 0x226e1ba887d8b06 0x1a1248dc30910b1) (w 0x474398835b0cb2 0x15444b087290e4e 0xed41e089b88cb3 0x258439682b308ca)) (q (w 0x19f2342c11d0aa2 0x1cc429a83bd0a86 0x26e233ec551023a 0x19f432c844f0766) (w 0x1f3c34d865b1026 0xacc39784650d0a 0x4742a889610e5a 0x19f62a185748cb3))) (q (q (w 0x19642bf87371056 0x158232cc72d0566 0x25ac1f185b10f8e 0x12744dd81310d8e) (w 0x19942f4824c8d0b 0x14cc1e18259043a 0x1a1449283bd0d8e 0x1cb41ad836f0e66)) (q (w 0x1c9c08e84650e5e 0x179a1e1c3970aa2 0x874342c24d0e2a 0x4c44dd83bd0a66) (w 0x11941e189e5089e 0x4744be85510e4e 0x10741cb840901b2 0xf0e32c872d0566)))) (q (q (q (w 0xf0c2bf867d0e6d 0x1cb41598659083a 0xd8401d88d08787 0xd1c1fc83f502de) (w 0x204c317848509fa 0x1a6c3f9863f0cb6 0xbfc15c86990f9e 0x1ccc39284d5093a)) (q (w 0xcc449b88590e6e 0x104419b832d1056 0x1cbc37d872b0e5a 0x25841e1831f0e4e) (w 0x47439887290aa2 0x121606f896a86c3 0x1a6c4098395138d 0xab4393872f06c2))) (q (q (w 0x1ca42a889610786 0x24da08ec11d0e62 0x1cdc399836189de 0x1cb444d857f0b06) (w 0x198434543958786 0xd9c202895d0a4a 0x271c20f85510656 0xab41ca811d083e)) (q (w 0x47639785510786 0x1bc06f8611068d 0x50409f86a90dca 0x18bc4c743958262) (w 0x14c18e43c38fe6 0x19661ab83510c23 0x143428981cf1189 0xdf44f683428cc3)))))) (q (q (q (q (q (w 0x106c4c7468b86b6 0x4762a7811c8e2b 0xfb244dc6970d51 0x4f4229495d855a) (w 0x26ae21a83771313 0x26e610e89e10c25 0x187a4dec0510375 0x1c37e461f8b1e)) (q (w 0x25c24e3c00b001a 0x19c09549e784b2 0x4fc24286e493d3 0x135434449ed8262) (w 0x17fa344c7310e66 0xa522ffc5b107c6 0x135438949ef84a6 0x27c64ae844e8e27))) (q (q (w 0xa624f9c32b0809 0x225c28189f583ee 0x1ca24fcc62d13ef 0x10fc26482f3131a) (w 0x10c437285df13f2 0x1354398844b11e2 0x1074394835b0c4a 0x1cdc3998411023a)) (q (w 0x127439682b3085e 0x1cdc39a85370e66 0x1cbc39682b3085e 0x134c4d749f9823a) (w 0x1cd429b89d713f7 0xdbc392843d11e2 0xf0c39849fd8e52 0x1b9420889fd13ff)))) (q (q (q (w 0x10bc39b811d0862 0x27e41b78725087a 0x1cb4159841d0e52 0x27f606f89a293f3) (w 0x279421f86e50262 0xacc20e87290862 0x188c1e54a018e5a 0xe1c1f183f71407)) (q (w 0x27e64fc8a00940b 0x154c393838713b5 0x10c420e872913f2 0x47439a872d0566) (w 0x25862a9896093b7 0x276a315c3870c55 0xacc20e89f912c2 0x25b41fb49618e5a))) (q (q (w 0x276e09880df12d6 0x12744eb84d30c49 0x14dc1f7872f11e2 0x37c50249f98e6a) (w 0x21140934a018d8e 0x281e26984c8940b 0x13e24cec2251339 0x282e2688a09839a)) (q (w 0x17fc4f64a0d8992 0x1b922ffc6c7070e 0x1144098813f13fa 0x134c27e49fd92c2) (w 0x2846011814a941f 0x1c9c1c383dd1091 0x1cd439682b307d2 0x1c724fec9fd023a))))) (q (q (q (q (w 0x4dc4d0471d84b2 0x13944eb4a1387c6 0x16d603785b4942b 0x4c409f86e501be) (w 0x2866037812c942f 0x129e2ce8647094d 0x116c3e588a1130d 0x19c3fc46478a6e)) (q (w 0x114409889a28ff3 0xe4c20480d912c2 0x22864b0872d0566 0x4c420480d90e31) (w 0x286c1c088489437 0x114445087271366 0x273c37e484992c2 0x1ca237ec4031222))) (q (q (w 0x284a424c9fd1092 0xe04450c6c700de 0x1a2c43989de9367 0x279a345c37d0d52) (w 0x25a439b4a1b8a6e 0x4dc4b54a1d9436 0x1b1c1ee8a1c943f 0x27f43948849077a)) (q (w 0x47439a872d0566 0x90c10d82949093 0x27f6064815902ba 0x1a40b484d911a5) (w 0x227c092824f0972 0x89c11085b70bd2 0x156c45c86810cee 0x444fe83c50a6a)))) (q (q (q (w 0x26ec067849d08b6 0x25042a980b10e5e 0x1cac396813f10ee 0xbcc09886fb0e46) (w 0x1ccc202834901b2 0x113c1b886a9124e 0x102444187e30e62 0x250639a869508a2)) (q (w 0x1a544a0839310ed 0x25041f488769283 0x1cb4159811d1092 0x1374411484992c2) (w 0x7dc281494189be 0x94c2ab829b12c3 0x156432d86770ac2 0xe1c39345578cee))) (q (q (w 0x15f42db89ec93fb 0x3642054a1d8e4e 0xbcc2024a2185e6 0x2832512c3811447) (w 0x106c1fb4a0d8622 0x27ac3544a2781be 0x4c42be81410b6e 0x21244aa813f0dca)) (q (w 0x9da4f5c7290e4a 0x1f72514c0d9043a 0x14dc273850d0936 0xf744f386c68fbb) (w 0x47439a89e78a6e 0x28b619985769457 0x28ac39b843308a6 0x271a515c9eb1092))))))) (q (q (q (q (q (q (w 0x185c1c749c78e5a 0x28be2a289c68c2f 0x256a32bc5910cad 0x60c2ad495b8776) (w 0x159a518c4a50a06 0x27d42804a3389aa 0x28de2a98936946b 0xf2a51cc2190531)) (q (w 0xb842864a3b870e 0xba42874a3d85ca 0x8642894a3f8a22 0x290e23184c89483) (w 0xf32522c32f0635 0x18e422e4a478572 0x139c18784c89493 0x293610c829a9497))) (q (q (w 0x28ca527c4e50aed 0xc5c2054a338a6e 0xbcc1a14a5181f6 0xb9c175880894a7) (w 0x295e175850c94ab 0xe9252cc2590499 0x1f2452dc40b016e 0xc3e156841f061e)) (q (w 0xdd44f583dd0fb9 0x114a3eec8490676 0xbac3304a5d92a6 0x278e4f1872e94bf) (w 0x212439a830f0fb9 0x21241ba89f08fbb 0x1ca41c3869e93e3 0x1cc44f88411083e)))) (q (q (q (w 0x1cd439388490fba 0xf7412989708fbb 0x1aa24f8c455052e 0x27c409881411432) (w 0x1f741bc87350a6e 0x1f762be85b70e6e 0xae436383e30c69 0x1f74393854f0e5e)) (q (w 0x1b1c1f18a1a8fbb 0x2e437149f18e6e 0x1c9a530c3a51433 0x298e39a89f193e2) (w 0x226e09881411135 0x291e2a78a470e5d 0xa6413b81cb0d4d 0x291a4dcc9b904ea))) (q (q (w 0x210c393845507ba 0x28d2523ca630d32 0x225c399873109aa 0xc941f04a358d36) (w 0xd0427e85570c72 0x278c15c849d08be 0x28d425a854f0e5e 0x1c8c3958a4706b6)) (q (w 0x205c3e787270e6e 0x1ccc34d88970fe6 0x226c53185150fba 0x1f762dc816287c3) (w 0x114251ac4c30a65 0x2122523ca5d07d2 0x298e227837906ea 0x299651583eb1029))))) (q (q (q (q (w 0x299e15384a90cc1 0x21244f5841f14c5 0x10241c0851e94c7 0x1cd44dd897294d3) (w 0xcec53183dd0e6e 0xfac44d881494c7 0x1142531c3e114c6 0x28841a149e793ce)) (q (w 0x279c098806f13be 0x1cd43f988170b2e 0x298c39983650e6e 0x1ca450b8a2a93cf) (w 0xcec4b786a913ce 0x11244f54a179092 0x212450b841f1456 0x37c39449eb8676))) (q (q (w 0x1b9435489df13ce 0x2564098813f0282 0x279e4f587f30b2e 0xeac31d845d0a35) (w 0x25cc4a08591093a 0x7dc1298a310a06 0x115414c829706b6 0x1a643e388a90a6e)) (q (w 0x285e26f869b112e 0xf941b28a311281 0x50436386a91436 0x108c3728289142e) (w 0x1f1c37d87230e56 0xb5c34d88970d32 0x159c1f089eb07d6 0x279c208856b1466)))) (q (q (q (w 0x298c39989a510ba 0x285e39b87350a6e 0x4fc22a835b13f1 0x285c39484390aa6) (w 0x279c2088a330e62 0x27ac15382a907d6 0x298c39989a510ba 0xf8439b833b0e6a)) (q (w 0x21221f0c3e10aa2 0x279e4ac8453145a 0x275a4f5ca551029 0xf0c44b8731141e) (w 0x23c41ad849d0d36 0x154c22a87330e5e 0x18ac39383eb14ca 0x10dc21086e50e52))) (q (q (w 0x279c208882b0866 0x1cd41f0833b0e5a 0x279e27785768c57 0x2dc4fcc31b0815) (w 0x283e4be83a50012 0x23c2315c89b0c55 0x139440489d70952 0x10444f589fe942f)) (q (w 0x108439484370dca 0xf84315811d12b2 0xbd432a84e093d7 0xae422f83410b72) (w 0x14541f0856313c6 0x1c9a17ac72f0c56 0x140c0e382f50aa2 0x153c397849d09fa)))))) (q (q (q (q (q (w 0x104422a835b0786 0x108439484370dca 0xf84315811d12b2 0x1ccc34d88971026) (w 0x9642b042f593d6 0x18ac2a7872f093a 0x1b1c39986990f8e 0xbd64f582f507ba)) (q (w 0xbd21e1ca2f0ae5 0x21cc1a142f59136 0x10ac21382b287c3 0x134419b8a08884f) (w 0x139c264442b8992 0xeec19887b889c3 0x1956273850c8c57 0x15da3dcca5b0809))) (q (q (w 0x2d4118489b89da 0x69a4f1c27504f2 0x146a2dec58b0b7a 0x281a4f5c6991152) (w 0x21224ffc4fd05e6 0x1322503c2a9055a 0x254c4044a0991e2 0x19564a986549443)) (q (w 0x1012515c4d30ae5 0xaca517c337065e 0x13c42b943318662 0x296e14387209463) (w 0x1ee22b2c2f30ac9 0x298e506842b055a 0x29963f183b30f71 0x29ae1a882e310b1)))) (q (q (q (w 0x1ee2536c3b30fc5 0x116c2404a6f8612 0xd4441482b50e5e 0x29ce276857294e3) (w 0x29d61e083b70fc5 0x27a2531c31114c5 0x13ac2bb49e981b2 0x1441aa44eb8566)) (q (w 0x29e618a84d114ef 0x1382536c3bb14d9 0x2dc37e44e18616 0xc443f1840b0dfb) (w 0x29f6152860894f7 0x128625081690905 0xd5253fc2490ab5 0xcb44994a8185e6))) (q (q (w 0xe7c07c840e9267 0x2a16197850c9507 0x24d2474c36911d1 0x256c159493586da) (w 0xd5a543c4e514aa 0x184616588290c22 0x198a544c2c50cb1 0x2a143304663865e)) (q (w 0x198e3318936950b 0x4ba4c2c4ab1309 0x3b41fc8a8b92da 0x2a3e1678358951b) (w 0x5e2337c9c10cdd 0xab427a4a918312 0x20c437e84049527 0xb241ab46fd8612))))) (q (q (q (q (w 0xb2c4fe83fa9063 0x27f61aa835705e6 0x269a1e4c3870791 0x12743e94a958a6e) (w 0x286c39a854f0e5e 0x1b1c3948a410e66 0xf74424842305d6 0x40c22a89ab08a6)) (q (w 0x1cb417a8725140e 0x268250dc13d0e6e 0x4fc22949a1870e 0x1c945038103152f) (w 0x22fa54cc72d05ea 0x19c44948bf8f9e 0x11541718a9b86ae 0x40c54c84351092))) (q (q (w 0x1cb417a8725140e 0x286c35486c7026e 0x841d383da9437 0xb1454cc879000a) (w 0x286e09f8a1a953b 0x2a521e4c69d0791 0x281c08182cb126e 0xf7439682f50e4a)) (q (w 0x1a741e487268d3b 0xa9c31b8337056a 0x115422983dd0872 0xbd43928a070206) (w 0x286c39b87290e5a 0x18de2a989a68793 0x269e1a8832f146d 0x18dc4d389fb0d39)))) (q (q (q (w 0x40c1f589390a6e 0x1cb417a8725140e 0x1b9439b87290836 0x276a31bc3dd1436) (w 0x18dc393869d870e 0x1b9439b87290836 0x1cc231bc3c91436 0x269442e84c91466)) (q (w 0x1cdc394841b0e66 0x145447889cd0dca 0x286c21c832d1052 0x281c0818637089e) (w 0x269e17a87250e5a 0x40c41485151411 0xbd4392872d140e 0x1cc43208a7093b7))) (q (q (w 0x269c286849b13b6 0x286c21c832d139a 0x281c0818637089e 0x18de17a87250e5a) (w 0x1ca420d869d0791 0x18dc39386e50e6e 0x1fd44f443c99436 0xd5409883d1080e)) (q (w 0x107c184845306a2 0x1c9450381031272 0xf244f8872d05ea 0xb8c4b286608c6f) (w 0x281c081884905d6 0x107c53746418e5a 0x40c1628a9a8d3b 0x1cb417a8725140e))))))))) (q (q (q (q (q (q (q (q (w 0x1fd620f88490262 0x18dc227845513e2 0x1c943968a070206 0x2a6a1e4c3c905ea) (w 0x114c31bc2e30262 0x281c0818439089e 0x286c39682f50e4a 0xf2439a811d054e)) (q (w 0x276e098812c934f 0x104434489b914b5 0x15f42db89db08a6 0xd5c1a880670622) (w 0x281c08182e30c82 0x1cdc39682f50e4a 0x4741538a1b0dca 0x19064d383c90e6a))) (q (q (w 0x113c22a87f5134d 0x1cb450381030c82 0x26d23fac2f50e4a 0x153c506845912ce) (w 0x1cd44d3811d054e 0xbd43928a070792 0x3524b3c7f50e4e 0x26ec1f1896b0212)) (q (w 0x15f42db85a90d8e 0x1b9439b89670d12 0x104422a81311436 0x1cb45038103089e) (w 0x1c9432087f50e4e 0xf8c440410985ea 0x19c39381310d8e 0x40c1a88355056a)))) (q (q (q (w 0x2a6a2d4c72d140e 0x16a4188899105ca 0x269c08e87f50212 0x115409883c90e6a) (w 0x281c0818641089e 0x42617a87250e5a 0x26821e4c82b09d5 0x1c9c1ee84530262)) (q (w 0xb8c1ab806707d6 0xbd43928a070206 0x10444bb44eb8e5a 0xd441c382f309d6) (w 0xf241f582e30e4e 0xbd43928a070206 0x13ae39a81090e5a 0xad4397845b1369))) (q (q (w 0x281c081835713fa 0x19c39682f50e4a 0x4fc37280df0256 0x40c41584530262) (w 0x1cb417a8725140e 0x18bc2be85b70212 0xb8c32c45a98fe6 0x1cc42d482a70c83)) (q (w 0x1c94503810309d6 0x1cd4394872d05ea 0x212441589e689d7 0x19622d4c1090e5a) (w 0x1a2615382e314aa 0x281c08184eb0b52 0x42439682f50e4a 0x1fcc317898c89d7))))) (q (q (q (q (w 0x1ca4162835105e6 0x10dc372882b0822 0x281c08184eb089e 0x42417a87250e5a) (w 0x16a450087268b53 0x1b9439a84110e52 0x40c275844f086e 0xbd4392872d140e)) (q (w 0x26ec4ea44eb8212 0x1ccc2a7872f093a 0x12122d4c4eb07ba 0x4c4394857d0b6e) (w 0x113c21b86e508aa 0x16a42a887270212 0x1cb4503810309d6 0x28d22d4c2f50e4a))) (q (q (w 0x15cc0db80ff016e 0x87429a827504ee 0x20643e3824d0ab6 0x1b9439484850b62) (w 0xa9c54386408e5f 0x1cbc30e87208feb 0x115409889bb0e52 0x126c22784370822)) (q (w 0x40c3fa85510e4e 0x288417285e305e6 0x16a408e872d140e 0x42417a872509d6) (w 0x19641628a1c8e43 0x16a43fa84550e42 0x1ca4275811d054e 0xbd43928a070206)))) (q (q (q (w 0x2122275c1090e5a 0x114c22786fd0c6e 0x40c08484eb0842 0xbd4392872d140e) (w 0xbd62bf87368213 0x21f408444eb8212 0x17400980908b53 0x97430485910586)) (q (w 0xd8c2af82a50c0a 0xd0c1198535082a 0xe544e3857907f2 0x21a43e385a11026) (w 0x7dc0c9821308fa 0x16bc2d885b305fe 0x277c3988511126e 0x37c1e4831f09de))) (q (q (w 0x1aa41f4893900de 0x50439386c70dca 0x114c09885ff027e 0xbac08e882b0e6a) (w 0x1c8c395872d0936 0x15d2048c3dd0df6 0x17fc39a82a58a8a 0x280c1fa436388a6)) (q (w 0x153c2328532872b 0xe541c083870e6a 0x11242b78297047a 0x271c39383630822) (w 0x13c410b82ff1272 0x1434289873109de 0x1cb41ee80911012 0xd8e2a285728123)))))) (q (q (q (q (q (w 0x144425681cb0785 0x267c51084cd142e 0xfe44c782f30e62 0x37c4ef85af10d2) (w 0x20ac21986e50d52 0x4fc0a08411085e 0x24422a844f0262 0x42439287290e5a)) (q (w 0x15d2048c5a909d6 0x254c2178395877a 0x205c32843c38e5a 0x1cc44cf857687eb) (w 0x1b9406f868b05fe 0xf0c2288131027e 0x16a40488953085e 0x1c94394872d09d6))) (q (q (w 0x17a412740918212 0xacc19b850c8787 0x1c9c4f38938882b 0x1cb408e87350bfe) (w 0xdbc22984eb0e52 0x42404885830e66 0x1ccc1b786891056 0x244084872d0b06)) (q (w 0x2a741ab411d89d6 0x1cd42ff8727058a 0x113c415842f0e52 0x1cb408e88270282) (w 0xf322d4c09109d6 0x21a442183f90aca 0xf8c4f685af0b62 0x37c2d485510e4e)))) (q (q (q (w 0x104421b86e50d8e 0x4744138729089e 0x47604884eb0e5a 0x42408e836f10f9) (w 0xecc4be40918122 0x13bc27282b3023b 0x13ae210872d0aee 0x29544be89b30e4d)) (q (w 0x1aa427582a707d6 0x114c2c187330282 0x1c942bf87370842 0x21f22d4c0910212) (w 0x1cdc2d482e709d6 0x13ae04881090afe 0x1bf415983bd12d1 0x16a6396842106de))) (q (q (w 0x24644c980fd0811 0x271c4b488d70a8a 0x85c1488313000a 0x14342f18879039e) (w 0x16a417582e3112a 0x1bf409f81411272 0x10841b7845314f6 0x15fc2c187370e66)) (q (w 0x244084872d09d6 0x113c21082f489d7 0xbd627580910212 0x16cc202881314a5) (w 0xd6c45089db0702 0x1cdc210845100de 0x1c9427580910afe 0x160c399837d0d52))))) (q (q (q (q (w 0x25f22d4c10905ea 0x16a43938393149e 0x1ccc210895306ea 0xbd42bf85830e6e) (w 0xbd604881090e5a 0x1cdc3998421124d 0x13ac17a857f0b06 0x15ca048c1090122)) (q (w 0x7dc14a4109839e 0x13ae0c984b285eb 0x16a629f853d1281 0x133a2ffc0e307ed) (w 0x6c413c44cf8a52 0x18160d9827c8a53 0x15b231bc46309a1 0x12944a04651850e))) (q (q (w 0x8b4003468b8946 0x394074858e8d53 0x39c075858c8dcb 0x10d421882b28df7) (w 0x15da390c44f0dfb 0x3dc13c4725885e 0x8c0f58a908e53 0x1cae24681ee83d7)) (q (w 0xd62396c1b304f1 0xecc1d1472f8106 0x28c0bd81f48e63 0x1fd601481f48e6f) (w 0x299243ec5150929 0xeec49748818622 0x102c05b84049143 0x259e0988298925f)))) (q (q (q (w 0x25de1dd83b30811 0x263623285330aa9 0x9d24cfc95907d9 0xef41f649a7845a) (w 0x132c19783189367 0xdc422949b589a2 0x26ee10882989373 0x24fa4e3c22f04ed)) (q (w 0x24fe1aa8357065a 0x276e24582e50961 0xd224bc49702f5 0xd6053819905de) (w 0x5ea053c1cf0aed 0x118c50549e9831a 0x5d40f744639486 0x9e405a827493db))) (q (q (w 0x37c21f812a93e3 0x14941db854c93f7 0xb3403f83568a4b 0x2806212840893fb) (w 0x1472501ca5f0cc5 0x22dc27e4a07844a 0x28261b68350916f 0x140a505c2410461)) (q (w 0x78a50dc4bf0fd6 0x68c2e745d98bb2 0x2cc0a745cf925a 0x102c1da83308167) (w 0x156a198c2e1081e 0x6fc4694a1d8f8e 0x5340a581f49487 0x784471826a94a7))))))) (q (q (q (q (q (q (w 0x296e32584bc91c7 0x1efc1284a6f83c2 0x121a3dfc16d11da 0xcc41aa4a71856a) (w 0xc44268433186b2 0x2a4622d851a94f7 0x133254ac2250a3d 0x29f415f4a9b89a6)) (q (w 0x21540ef4a7d853a 0x2a7e112824a953b 0x2a86151846d11a5 0x156a551c2130529) (w 0x66c54d4aa5919a 0xe941da840a9537 0xb941ab4aa79262 0x9aa1b6c36d0cc2))) (q (q (w 0x40a554c21f0502 0x20aa555c4550862 0x15ec4944aad858e 0x2abe17282d49253) (w 0x234e02d805d11a5 0x2ac607080bf0219 0x1342559c45b0a39 0x1aba55ac4cb065e)) (q (w 0x24255bc07b00da 0xae41a24ab99106 0x2af61b285029577 0x224a2eac5d503c9) (w 0x5b44294abf80f6 0x1cec06e86e890a7 0x1d2406e86f49583 0x13a627484ca9587)))) (q (q (q (w 0x172a562c58109f9 0x1afa0d3c1a70b1a 0x1c30145cb841a 0x1a563c79d0016) (w 0x1a0a564c209040a 0x1c02565c209040a 0x1c063a1800b000e 0x1c0a6814b03dd)) (q (w 0x13c508414b8016 0x1c02508c1f103de 0x27c45084701801a 0x52e006814a959b) (w 0xe9a566cacd04f1 0x15321d3c3ff076a 0x15dc567c5730782 0x1a3424e8a1c95a3))) (q (q (w 0x144c19988c4943b 0x62c0f743338a1e 0x2b3c44d4ad3831e 0xed41d1489b89da) (w 0x2486490854c8747 0x152a567c23d04e9 0x254c289454b9242 0x2b56272850e9243)) (q (w 0x47a56bc18b02f5 0x2b6621a8453066a 0x9da56dc32f1271 0x1afa56ec8cb0462) (w 0x19256fc6c10a6e 0x27604e80a5066a 0x6cc19ac33709e9 0x2b3c570c5750ae6))))) (q (q (q (q (w 0x6cc4da4ae3848a 0x2b965678296936b 0x2632573c1b309a1 0x118424c4ae98a9e) (w 0xaa421c4aeb8a9e 0x2bb64ac8439854e 0x14cc0d9854f08c9 0x2bbe4e380b713e2)) (q (w 0xcd62b983350ae9 0x6cc1994af1848a 0x2b8c14b4af383de 0xe8e1ff83a295c7) (w 0x7ca1ffc5330aa2 0xdec1594af582ee 0x9c0f9437786ee 0x6b42744af78042))) (q (q (w 0x8e419482de95f3 0x159c27e81c50306 0x60e2c084ff0ad2 0xb7e0f980510379) (w 0x63c0c5815715a6 0x2bf624e84fe95f7 0x299a57fc14108a9 0x15da533c2a912a6)) (q (w 0x1a9c4654b019056 0x2c164a9844e9607 0x18a2583c4e50ae5 0xbfc1fc4b0990aa) (w 0x160426a898a9617 0x2c3617584b29317 0x68c25d4b0f832e 0x1c761f1871c9623)))) (q (q (q (w 0x208a2a0c6730a81 0xd52339c031005e 0x1f6c34d4b138622 0xf8c36447db88b6) (w 0x2c5e17484b2962b 0x2c6615482ad06fd 0x7ba333c6670ad1 0x2ada028c1f300a2)) (q (w 0x148258dc36f06fa 0x14861c38a3b0cde 0x19be0c9818d03e5 0x1eea1b6c2a706d9) (w 0x4a258ec2a7063a 0x17343064b1f8266 0x18360cd84cc8b9b 0x40a590c4231015))) (q (q (w 0x1152591c45307d2 0x18340f04b259272 0x254c1bb821a8c1b 0x2ca62a382b2964f) (w 0x119a595c3eb1141 0xf1c442446788ea 0x14ae0e7852a965b 0x13da1d3c0b7074d)) (q (w 0xa424b44f788f2 0x236e21f88da892f 0x1a0a496c5811259 0x15fc2fa4683801a) (w 0x24ae2c0892a8beb 0x28ea1e5c4430795 0x11d43194a3b8876 0x263e21e898e8c67)))))) (q (q (q (q (q (w 0x289a1aec43d06b9 0x11144ef4a27887e 0x1c5621e871493bf 0x12123fdc43f0ff5) (w 0xb9c3444b2f8266 0x2cc6221812c8d13 0x226a550c1491541 0xa8430b489b82ba)) (q (w 0x24fe1dd893e8c2f 0x2b8a0d3c145034d 0x160c3ef4ae382ba 0x25ce2bf89728fbf) (w 0x246a312c5810c49 0x110c509491b854e 0x250623889409427 0x16a2345c46f0d15))) (q (q (w 0x10fc4d045a988e2 0x127e237849e9343 0x1c6243fc44310fd 0x160c2ab47198886) (w 0x34400280d28aaf 0x34e1178aee81a3 0x24fa117c5831465 0x10fc5464a338c56)) (q (w 0x1a7e21e869e951b 0x1f4a50bc2a7142d 0x16042e747d38afe 0x2bbe0e684f48b9f) (w 0x2cce249852f11e1 0xc7259ac8a70529 0x1c0259bc0570802 0x1407e47018e86)))) (q (q (q (w 0x116c2414b398006 0x1440e681bc9677 0xa9c4624b3d83de 0x19c0b281f2967f) (w 0x11dc23c850e9683 0x2cfe59f84b09687 0x284258ecb1d05a9 0x12743d44b4580aa)) (q (w 0x132402c81b8968f 0x1f7425d41b98996 0x15342b947dd8b16 0x132c55a84f89693) (w 0x2d2e24e87a689f3 0x2c529c00d14a5 0x2d3610282091592 0x2d3e3be85370efd))) (q (q (w 0xb4a5a8c2ff097d 0x6cc5664b538552 0x2d5e05880fe96ab 0x49e09382ff07c1) (w 0x9da19cc33900c9 0x97441143e18d4e 0x2d66210857684bb 0xe1c28d4b5b89ca)) (q (w 0x13c42a58a3096bb 0x28c621a89388a97 0x1e825afc141052d 0x2b1a5b0c79d0a6e) (w 0x2c00688210a6e 0x542410cb61000e 0x11d4003800b001a 0x1afc1b2876c96c7))))) (q (q (q (q (w 0x1ecc29b87b096cb 0x1bdc20d878a96cf 0x16f60df85bc96d3 0x27c413c805701fd) (w 0x2db62268a6a96d7 0x2a3a5b7c49d0ab5 0x3044694a8f810a 0x2fe087810d017e)) (q (w 0x2bc2498c3171261 0xf8c51d4af182ba 0x914577857296e3 0x65c259825f054e) (w 0x2b44549854c8967 0x10045b54a93866a 0x2cfe59f833296e7 0x26a62bf89a90be9))) (q (q (w 0x24f25bac36f0a25 0x3e45084b77842e 0x9641f187d096f3 0x2dee112824c8fa3) (w 0x2d8a333c6670a39 0x1b3a5becacf15a6 0x154c3674b7f8886 0x1b225c1c4431703)) (q (w 0x2cc29b881104ee 0x250c20083130042 0x1b0c208835106ae 0x116c21086df0846) (w 0x2e0c36b85510dba 0x2dfc16289650db2 0x107c36a841d0566 0x250e21f86d09023)))) (q (q (q (w 0x20944a148119022 0x1b32408c6d51022 0x20464088b83888a 0x3400580070c31) (w 0x1c0a646198f2a 0x5b43b34b85801a 0x2e2606e86ec970f 0x1ff25c5c12b0ff6)) (q (w 0x1e1252dc1a314b6 0x3b45c44b8d88b6 0x2c4448b824a9713 0x245e112845b02da) (w 0x2e3e0b2819b03dd 0x9c25c8c0710ed9 0x18a5c9c24d10ce 0x18e08f811b0096))) (q (q (w 0xc01181bd03e1 0x2e5e06f86e6972b 0x3a5cccb9502f5 0x1c2fd400f8016) (w 0x17ee3c8800b001a 0x1b5a5cdc2590db1 0x345634b9d84b2 0x2e7e12c86dc958f)) (q (w 0x144a54eca9d0af9 0x160434d4ba186e6 0x77c01e8a429747 0x37458f403d83c6) (w 0x2e9611182509487 0x11cc0bf823b02a5 0x2a561c38a94974f 0xa62588c4d51621)))))))) (q (q (q (q (q (q (q (w 0x5dc24c4ba9841a 0x5ce0b981f29757 0x178c171813f08a9 0x15b62bf856c975b) (w 0x16dc5d7c0dd0249 0x1bac143856d0d22 0x28f42698067175a 0x11540988b050822)) (q (w 0xd542f182b305c6 0x13422b6c77512a6 0x18e40b14bad862e 0x95c12a85909763) (w 0x2ed65a7855a9767 0x281a5dbc0ef101d 0x243a503c77d169e 0x1fc4524bb9873e))) (q (q (w 0x2a060338a809777 0x24ba5dec64f0975 0x24444074bbf8622 0x2f0e18889ce9783) (w 0x27225e2c0e90b09 0xdf428849c98622 0x82c1038708978f 0x2164154856c9793)) (q (w 0xc2c266456d86de 0xc44442485989ce 0xdc422a4bcb906e 0x11442188376979b) (w 0x3b42f64bcf88aa 0xa625e8c771110a 0x15fc4d14bd3841e 0x2f563b8888501da)))) (q (q (q (w 0x1bac211813f1015 0x2f5e3ba80d901ba 0x2f545ecc57f1346 0x90c0314bdb8e7a) (w 0x4fc14b895717bb 0x246a5f0c42317bf 0x5a42d44be386ce 0x156c12784ff07ce)) (q (w 0x178432e8be591ee 0x197624e857b0cf2 0xd5c2f2835b1131 0x7d40b2849711b2) (w 0x206444b8be49133 0x4942d885b30f8e 0x9bc0cd889900ce 0x1dec24e865d103a))) (q (q (w 0x1d440fb820f0412 0x236232ec57b0e0e 0x66c0b2826f10ce 0x93a44cc1f103e6) (w 0x20641378b8f971e 0x4942d785b1103a 0x1b3c32e889900ce 0x20dc2a78bd70eee)) (q (w 0x197639e8bd517b6 0x97a44ccbd90e79 0xa5c104820517c2 0x108c09f89b90532) (w 0xa1c3758899106e 0x241c39e8bd50cba 0x226609f82988cbb 0x94c2c088650ef5))))) (q (q (q (q (w 0x2214076899d1346 0xab434e4bd58ee2 0x1b3c12c8b7a8d3b 0x2f5c13685ef1032) (w 0x1cf43be8bd5044a 0x2f6e033812497b3 0x8341028be10e11 0x226414386eb0412)) (q (w 0x2f545ec82870dd6 0x46a5eac73d0efa 0x2f525ecc2970486 0x4dc367465d8cba) (w 0x2f861068bd58d62 0x2f5e0768bd70ee1 0x19740988be10531 0x2f9611e88648cbb))) (q (q (w 0x27a25f3c96d131d 0x23f427f4be98046 0x113a47ec49d0ab6 0x30c30b4beb8206) (w 0x43455885ff064e 0x4362d58869021e 0x17b433480d914d1 0x92a534cbd1134a)) (q (w 0x10844424ab182ca 0x2641df811e97a3 0x2fb6228845306ee 0x1df25f7c2250bd9) (w 0x2fc62ba8545133a 0x1a743dc8bcb09e9 0x25a42bb85450a8e 0x3745f88837110a)))) (q (q (q (w 0x8341078bdf0dd6 0x824384890717c2 0x257c4d14bdf840a 0x2f7c5e884370842) (w 0x83c3bd858317c2 0x2f7e32e877f0e7a 0x2bea5f0c2450ae9 0xa525f8c19715aa)) (q (w 0x160c5b74bf397c2 0x1ddc3bd853517eb 0x153c5f887c70aea 0x2c7c3be825f0b62) (w 0x19743bf899d17e6 0x1b3c0988907052a 0xa6409f86eb01ba 0x2bea5fbc73d17be))) (q (q (w 0x914292825f0fc6 0x2fdc41b888512d2 0x2f7c32e877f052a 0x18744ce810c97ef) (w 0x2f4458f81330b5e 0x43636784110ee6 0x42c2fe80c3071d 0x5bc0b488d302a6)) (q (w 0x93412787770446 0x21a440c854f0bfe 0x16bc2d8877d0b56 0x2c7c4ce827f0506) (w 0x2f4408686cf0d62 0xa6448381310282 0x1bac16b877112be 0x104421b882b0842)))))) (q (q (q (q (q (w 0x1dcc3a88bdf17ee 0x1dfc39e87070eea 0xcdc15940c38cba 0x1ac2086c511112a) (w 0x8645d0438f8432 0x944134812e8bfb 0x17a43f9859702da 0x59c125465d8afa)) (q (w 0x27d40ef495f84ae 0x88c4e1499d8346 0x59c4ce4bdf81ca 0x5ac0b38aa0933b) (w 0x9ac074828504a2 0x17a45548bdf1386 0x29a2074c57d0b32 0x942534c9a90822))) (q (q (w 0x8942be85e902da 0x16440b38a9e9543 0x2a8422e863b1766 0x1dcc25a8a690502) (w 0x6742be85e90e0e 0x120a074c22501d2 0x18ec2c5845f030a 0x1cc03b858f0b0a)) (q (w 0x29a60b681df03ca 0x2f12550c54f0eed 0x5ac0b3858b01ca 0x9ac5548251050a) (w 0x15f42cc85e91386 0x1c9c4768aa09767 0x2f1606185f11066 0x1b41aa83710d61)))) (q (q (q (w 0x1c9c5e58bc500ce 0x15fc40e89a5106e 0x1dea5e2c0c30efe 0x2fde26984d5127a) (w 0x20cc28a88ed118d 0x1dea2f8c26f0be2 0x1044450892b06da 0x5041b88bcd08a6)) (q (w 0x17c4033806d0d62 0x20dc4428bc50ef2 0x17ac40e8687134a 0x30c393877504de) (w 0x1dfc2bf873d17ae 0x12d453488c68be3 0x1c9c38387730ea2 0x17c414082850a2a))) (q (q (w 0x18fc2be885517be 0x30c3bf857f0d32 0x26744a642818e7a 0x1de4097807300ee) (w 0x270c2cb88550502 0x1dcc3a887f30afa 0x2f5c06187270e0e 0x1bac09f82850afe)) (q (w 0x1cf43bf85f1050e 0xa162e787788503 0x1ac4536820100da 0xdbc1b881030ef6) (w 0x108c229845106b6 0x4fc1408837110a 0x1dd42f882870dd6 0x1dfc06187270e7a))))) (q (q (q (q (w 0x145432e88c68503 0x95c12745cf8afe 0x173c03b81dd129a 0x1c1c3b987510bda) (w 0x17a40ce81a117ae 0x9422e7c57f0afa 0x98c09785f183ba 0x15f42cb85e90b9e)) (q (w 0x173e2bf8bd70fe6 0x8045358aff0d61 0x196c27e8afd06b6 0x1dec24e84830c7a) (w 0x1164269816d0ada 0x1344266877717c6 0x20dc4428bcb0c6e 0x66c0d187790b9e))) (q (q (w 0x1dfc393857f0502 0x2532140c73d0186 0x6740d0816b02ce 0x1f8c5fb87788adb) (w 0x17d42b483810822 0x17ac45486870a3e 0x238c13581f70bde 0xa1228fc57f044a)) (q (w 0x1dec3588a6d0402 0xd6c1b783710206 0x4fc211845108a6 0x1dd428f82870dd6) (w 0x48c4838856850b 0x2ecc41b8885050a 0x1dcc3a8857f169e 0x1df4112877f0e0e)))) (q (q (q (w 0x3a44548a06850b 0x1dfc2bf877d0d32 0x299422840e9969e 0xa1c375813f0846) (w 0x134426984590cce 0x20dc4428bcb099a 0x1dfc2bf8b4f01d2 0x68c3bc877d044a)) (q (w 0x1cf414082850336 0x93a074c0c30e4e 0x16e422e4281920e 0x5b414042858b16) (w 0x1dec10b8ad48503 0xd8a28fc49b093a 0x147c3bd870909ca 0x84c56a451f893a))) (q (q (w 0x126c24e851f0ef6 0x1dc039858c8a3f 0x7140ce81de8b9f 0x17ae4f788e6838b) (w 0x14422f7c5e916f5 0x1d442e7465d89ca 0xdf44c446678e0e 0x20745eb826e90af)) (q (w 0xf0c2be48e38ba2 0x19744ee89529257 0x199c0a9499d89ca 0x26743bd81fb03fe) (w 0x238c0f281df03ee 0x87c38387750ee6 0x199e112877d0446 0x24ac4eec16d118d))))))) (q (q (q (q (q (q (w 0x85c1b18708940f 0x1dd4272899d0426 0x196c33b88fc933b 0xa0641c828091fb) (w 0x1dec1408bd111f9 0x8943be8779133a 0x1ddc5e5863691fb 0xec42a046378efa)) (q (w 0x7fc47b855b0b22 0x147c14088fd0cee 0x281c4ce877b0c6e 0x2774333819b033a) (w 0x158c38387730ef2 0xa06112877d043e 0x48c1378867049d 0x68c47181e51256))) (q (q (w 0x5b411288c88247 0x147e0a089b88763 0x48e14083b10245 0x2f3428f89e50219) (w 0x1b43af86b10282 0x77c0fb8b1b00f6 0x68c3ba88e303ca 0x4361dd810c8503)) (q (w 0xa041d8c16d1541 0x160c3bd899d0ef2 0x48e112877d0246 0x77c0ff85cf02a5) (w 0x1d4442a81c503ca 0x147a140c7070ee6 0x804358883717a2 0x2774140857d1276)))) (q (q (q (w 0x1df44ce877b0b06 0x157408189be8503 0x2f444b485350a86 0x15063ba8837110a) (w 0x2de29980b707fd 0x1a041ffc5410af9 0x4922a0c77d0786 0xec42a0459180da)) (q (w 0xa3a1d8c2250efa 0x79458f85cf0bf2 0x179c4198597038a 0x1d44367824f0bca) (w 0x18720e2c5630e0e 0xa0c099894d060a 0x10dc21086eb0ee2 0x1c1c3b987510822))) (q (q (w 0x12a410b8512851f 0x15144a982b30e12 0x15d427884ef0a86 0x1ddc14787750aee) (w 0x7140b6816b02ce 0x15ec2c1877b0d9e 0x98c14087790762 0x88c10f812304ca)) (q (w 0x1cf448382250efa 0x48e07480c30e4e 0x20e42f4867707fd 0x2f5c5c941c5849a) (w 0x1dec4ce87790346 0x1cf448381c50b06 0x48c07480c30e4e 0x1b409b886a838b))))) (q (q (q (q (w 0x2f4428f86cf0d62 0x116447d4263906e 0x1de427288f90ae6 0x19a4138819b0346) (w 0x17841264281903a 0x184c2c1877b0502 0x1c9c3be8bd704c6 0x1cf409181c5120e)) (q (w 0x202a061c0e90186 0x20ac22840e9886e 0x7162c886b08247 0x2fc2131c1a304d5) (w 0x9142b942818416 0xec632b84e2851f 0x26221ffc49d0d25 0x1ec3fd44e38846))) (q (q (w 0x178625682b28a83 0x25f22fcc2ff1225 0x2a0425e4637876e 0x199e1c388dc8caf) (w 0xcca2eec5dd0451 0x1fdc0f246938356 0x2140f94707825a 0xa7415083ce8fef)) (q (w 0x51c05485dc8ff7 0x20e60428af48bbb 0x7d2433c2b911dd 0x19c59848c9810a) (w 0x23be03686a291c7 0x13a237dc0770df5 0x1ec09644e9835e 0x23f60058b8491f7)))) (q (q (q (w 0x244e006800b01fd 0x27c2495c06d0d79 0x24ee11880090376 0x2b1a1f0c3e104e9) (w 0x131452249898f3a 0x13c07f499d80b2 0x1bd406f87889373 0x29165f389fa940f)) (q (w 0x244e47e891304f9 0x27ea133c26703c1 0x3cc5db4a698b2e 0xc00280fe9503) (w 0x244e34189129543 0x3e003800d001d 0x942563c2410d05 0x1fc425e48cf919e))) (q (q (w 0x2b5615c84868fe3 0x1daa57ac22d04ed 0x182a57fc76909aa 0x182e0058007001a) (w 0x2c003800d0c0d 0x1e5c3ac88228c0f 0x87412848238e2e 0x18925c9c275170b)) (q (w 0x72c47e4bb789aa 0x2f460b68b3a978b 0x86a5ebc15d0669 0x1cea5efc15902ba) (w 0x3744ef4be780f6 0x2fc603886b093bf 0x2fde35580dd0d45 0x3fa5fccac30402)))))) (q (q (q (q (q (w 0x1d222e0c2770b82 0x1c3864bfb9176 0x26125fec00d0016 0x1e643034bff89ca) (w 0x300656089a28c0f 0x2ff2601c8fd04e9 0x1adc0074bfd8f06 0x301603686aa801f)) (q (w 0x301e10882190c0d 0x2c2a57fcaff0edd 0x28e2604c12b12da 0x2afc6004c0b8276) (w 0x303603689a09803 0x6e22a5c15d0a95 0x4ec4dd41b989ca 0x1acc07686aa981f))) (q (q (w 0x3046096812900da 0x304e3a681a30f5d 0x18da084c1090669 0x15d42bb854d09e6) (w 0x18de09d811a89e7 0x55c10b84ab0665 0x305e0e7821a982b 0x306637380df0e7d)) (q (w 0x1ec43d58b671565 0x26543e086ec96cf 0x307626a89ae9837 0x78260fc14d09a1) (w 0x1bbc3054807900e 0x1bbe5c886be8c17 0xce259bc32d166d 0x50c5d341d183a2)))) (q (q (q (w 0x2e4610a8c068673 0x2aea533c2ab14cd 0xabc32a44418882 0x2aee2c18afc8cab) (w 0x15d2447cb43111d 0x5142de4afd885e 0x2e9e221897e8b7b 0x211a2b6c1470ad9)) (q (w 0x11c41d848478886 0x20165a188048763 0x2afa4a6c1471299 0x2dcc13c4abf888a) (w 0x16d622285b496e7 0x2c2a05fc139017d 0x150c57e443d887a 0x10ee21d852095fb))) (q (q (w 0x432290c5810e25 0x2d9c3d2410d9686 0xed415689f88e27 0x23f21d2c8b3074a) (w 0x1a0c60143b5839a 0x15d44f38b2893f3 0x6ea585c161084a 0x3dc13b4b298396)) (q (w 0x300e1f186a096cf 0x15342278a751631 0x2c6621089691216 0x2d624dbc411136d) (w 0x27941f64c0789a6 0x255c1bf8c2188aa 0x309658a873c9847 0x254a613c0e30df1))))) (q (q (q (q (w 0x4dc3684c29883a 0x4dc3514c2b8d66 0x1b409a89fa985b 0x1b043c686f913f7) (w 0x1e2c4fd86f6985f 0x4cc37c49fb8d7e 0x30ce09986f49863 0x1f9e22987e70f71)) (q (w 0x265e4cb81331859 0xf3451d82b90f09 0x11444858574985b 0x209c0818640986b) (w 0x30de21784211056 0x190622a86411841 0x110261cc4d51575 0x255c320436586ca))) (q (q (w 0x1fee3fd87508c83 0x281261dc42108a5 0x23044964a0581be 0x30f606e896a9183) (w 0x24259fcb3f111d 0x26543784c3f97a6 0x1b6a621c7451883 0x6453e4c459866)) (q (w 0x80435c4a7d8906 0x37c0934c478f4a 0x156c24e85fa824f 0xd52624c6071042) (w 0x4cc37b4c4b83d2 0x15340844c4d8dba 0x7dc5158aba989f 0xb7e16f81ee9457)))) (q (q (q (w 0x237a502ca0516e1 0x10dc61a4c5182ca 0xa642958576986b 0x23f2629c43708a6) (w 0x10ac4974c558356 0x26b43b04c578622 0x6d45d64c598e76 0x2eb615c876c836b)) (q (w 0x1e9a53bc05914ed 0x2eb651d83cd175a 0x6e21b0c3610565 0xcbc49b4c5b8a96) (w 0x19641a882a7055e 0xab41b4836098bb 0x15c027858686d3 0x31861a5831898bf))) (q (q (w 0x161a631c45b16a1 0xe6e18980830736 0x1de22c3c3970205 0x11143b04c658886) (w 0x142414c4c67887e 0x31ae188833098d3 0x31b628f8a331799 0x2a5a629c13f18a5)) (q (w 0x29d44b44a978846 0x31c6585800698df 0x1d9a639c4450ec9 0x11143b54c75888a) (w 0x7d40c78c5498ef 0x40c4e74c5583e6 0x31ee21f878498f3 0x1e0a63ec43f0f19)))))))))) (q (q (q (q (q (w 0x317c1cd4c7f887e 0x1c1622287048737 0x1c3262fc4450edd 0x10fc3c4470d887e) (w 0x320e02983569903 0x203a642c6470ef9 0x110c3bb4c878886 0x322e221877a9913)) (q (w 0x2a9e00480fb154d 0x191c646c43f0f15 0x1e1a647cc8118f6 0x10fc3594c91887e) (w 0x13d40ae84f29927 0xbc2279c4210aee 0x1db264ac4af0066 0x261c22d8c97888a))) (q (q (w 0x135427e865b113e 0x11143b44c998af6 0x22b41c08a909937 0x13f4179865b080a) (w 0x15ec24e85371932 0x326664b8c9b09aa 0x19fc53588971395 0xf7432387cb05e6)) (q (w 0x1f2e24e84d50af6 0x191c2b2c5650fad 0x1e743ca8b6108b6 0x2d8426a867a8faf) (w 0x12742bd87950f42 0x12e43f584fc8cf7 0x22dc54847eb8af6 0x324a45bc57b09aa)))) (q (q (q (w 0x25a24e5cc810402 0x13d2649c15d1216 0x10842bb8c931102 0x2f2c50148818d3a) (w 0xdbc48d887b16da 0x2f2c52f4a03910a 0x20342298a6b1142 0x22141b7891b10f6)) (q (w 0xfa41f583609143 0x178c1e884049237 0x198c23b8a8494bf 0x198423b86748cc7) (w 0x2db61b7891a8ceb 0xb1449b83370ce9 0xbac542433798ba 0x19d653583110cc6))) (q (q (w 0x327623b84790a19 0x102a4aec2a712b9 0x243a64fc3131222 0x111439d4ca1873a) (w 0x111622286ae9947 0xc5e4be83170809 0x1ac2516ca2d1271 0x329664582010886)) (q (w 0x101239ec4430e79 0x22b454883810cc6 0x317c29b855d0cee 0xfac1ee857b13ce) (w 0x2e0c12c8c731272 0x325c64d8837089e 0x6cc55c4a9198ea 0x32a64f9897c994f))))) (q (w 0x13ce2bb89cd09e5 0x191a655c2591705 0xf741e98c771446 0x31d464b844f1522) (w 0x191e64d88370aa6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(13,15532473782929018912775),(26,8597119583838905966732),(30,3367548648892260790728930442054176270729756678),(35,126033247002113479417102347),(40,96768768655499),(49,66498447125093785481150608),(72,11677712430),(78,435806883542358030672054009992),(81,96218677321870),(83,139102986313901),(89,98416425255046),(91,9003105606939358675099),(95,3166841946425577600608726120151796729356886022),(97,14362820694),(104,1753239),(105,1099011912291967123),(116,9335079442419335536794),(128,119859250954395),(129,125358554357967),(132,1139544862251368625),(134,1085489020795486384),(142,70730278001255868624650444),(145,1139536064547455136),(147,264947581521500075432203231246),(165,8412526042313250930856),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,99515601338502),(177,194621209362531),(184,10847144907794660253702),(185,792729753027199111),(188,95668787273862),(189,126455112851590),(193,34714767393885933500583382057903757640672481845282),(207,2170465435547780508135207559380998),(210,8892375592454631850127),(211,163425616307353245215308726278),(212,10994736874783114616842),(218,1058470171944280203),(220,76473450479738993033724076),(221,1053937981860438154),(222,1053944578930204810),(226,86446091957475162175307802),(232,130302598029450),(245,11879637135),(276,11289920815357093109778),(279,14020088509202183315548),(280,133052988022930),(302,16617053857906804222971016431100248089),(305,11585037196439035723823),(307,91276150149420264703877134),(320,9335137971074227364009),(322,262474119626695491017844785186),(327,139104060121269),(338,139104530170037),(351,12027664488512367419398),(352,12027736546106405347334),(353,12027736550504451858438),(367,8633913992795529773222),(378,1507377),(387,12175328513094859710474),(391,1090000317138518221),(395,8117553796213143863435),(408,8412701699742960402574),(409,9298244509318241452204),(410,1139544862251368620),(411,41875570507364790081938616507128479951),(412,1819518574713471015),(430,100949254004974105169363023),(432,76473450457222096153608392),(433,139104530301109),(434,100949475365900790123339790),(436,76473450457222095818039496),(438,9298244509316563935374),(443,125358554357905),(454,12470404365078758055954),(455,1085485169819435024),(456,12470512453668838203410),(458,139102986641621),(461,601708380407960443194759536774),(465,995413179554291858),(466,599233709255209296722970951818),(467,133055739748507),(472,307042983687456028022492430370),(474,1067478468093370536),(481,29058596902),(484,1139539913643557064),(485,188022394642514),(496,1053945129088696492),(506,2974031),(511,4722875446258695798832),(522,72846340947973834312122568),(530,1139536064883155144),(531,1026942225773822109),(532,9335079442422691348680),(533,9298240006267967611082),(540,1135028616763613340),(541,4243192539750364536882),(542,12765628834750780792858),(544,12322888959833724805134),(546,113259362115600),(558,194620672491619),(559,194621209395299),(560,16242262243),(561,76171292834334579537576138),(562,15705358563),(563,1859799),(564,15637995687),(578,1288079527045759005),(583,16443400371),(586,133056142303399),(587,13356040359),(591,259998541189180248672323338274),(592,196819494387753),(595,2271889873848535090615370251567138),(599,131957033582760),(600,128108541313192),(601,9335133493866100367531),(603,34156102471268039605297169),(615,74055672631994578025996458),(624,1085496717980852429),(625,120410483171473),(628,1085496717980688557),(629,131957033337009),(633,626470808745980222818393718990),(634,1080994218401956012),(635,1135037413930541228),(636,9298240006267967209642),(655,14765645969),(656,4612194984015461744688),(658,16443400372),(660,102816082509963),(661,130307833077937),(672,10551947481162623344672),(676,138554908754132),(677,139104463233197),(678,134706416484532),(683,15200837754806436823120),(690,515045622534036839907761782859),(694,30225580726323877744304167),(702,28992077918),(706,14351864145614343323654),(707,8966144560948567482575),(708,14499438098204019736582),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,1288055334098911249),(713,1058442130840731787),(714,1914089222441615402),(715,3514655),(716,3547451),(717,1914056233065988110),(718,14499591230488700059682),(719,14647165183078376472610),(720,3481873),(722,3449113),(723,3514649),(724,309520375071023889232731373602),(725,3416349),(726,3514653),(730,576504185160417297),(731,3547423),(732,3187043),(733,3187015),(734,247606446115881703097323814922),(735,3219795),(736,981887535050621074),(738,3285287),(740,3318087),(741,1089968428347703312),(742,2711851),(743,14942159963120948363279),(746,4722789847075960176654),(748,316946806048744545341571121166),(750,282270278373146871828672757766),(751,1135039063399211168),(752,8892380107599735521449),(753,132505044336838),(756,3547447),(757,170436114309167),(758,4722789854223926706202),(759,238051985416248),(760,1396143375430017039),(762,1711436585595797564),(764,109411771653779054783848495),(765,1035926881885814886),(766,132506722099345),(767,104575551798932480008347677),(768,14942313105852063088706),(769,1089951383434608754),(770,1058448728716075162),(771,1080962878159519856),(773,810742502202245148),(774,91282607302564259926761486),(776,70730683825120790760251596),(777,70375052869682),(779,282280555275775397087943393298),(780,1053941280395296874),(782,414381198463688736),(783,12507189738243388162054),(784,1612350795918622790),(785,2842967),(786,37783212016548400826384464),(787,4722789854223926640666),(789,125359158403281),(791,3514715),(793,1090000867430719627),(794,70374650470470),(795,990878240020267153),(798,3383655),(799,3449191),(800,8634058128876541436064),(803,599233709292125303971528024159),(804,1860046026913169450),(805,2973999),(806,35063092001900240965287978),(807,3481963),(808,114852675792881974466011165),(810,1085496718383546573),(811,109415461452963107158966287),(812,8634058125577939419334),(814,1139543212648169648),(816,9298244509318241714380),(817,76171219020333936612565192),(819,13651153627726515724338),(820,3416435),(821,1085497268072218825),(823,128104850071694),(825,16617053857904990317674203731435069449),(826,623994626066952121493097152719),(829,5111766453829844636092713312911440),(830,139104530170069),(833,1026919683100868776),(834,391843957262516250),(836,9335137988668561154249),(837,309519165997612314212440637474),(839,70375052820505),(841,623994626214584604382704558251),(842,119858445148206),(843,576512434651791377),(844,28186771550),(845,28455207006),(846,1089991520709894349),(847,4722848418613416312911),(851,1053937981860438171),(852,73450656099157882072006791),(881,116011027546259),(882,15089733922307694616582),(887,8929151952371149299727),(893,122407096840666035289022479),(894,125359158263965),(896,837768498281513018),(898,927821796849270879),(899,3468199578132176699406),(900,963869287847886934),(902,981864992377716831),(905,916151800327122249307646722098),(906,12765709907790410670109),(908,70374582911002),(910,4722888952109305839641),(911,1135006073687965820),(912,1026939476256555165),(914,16980476117),(916,120409073991837),(917,1049465718582927530),(918,129205167055002),(919,932356186829086859),(920,981904030141407378),(923,1035924132972314758),(926,117660227199034),(987,196819561537571),(988,8929215044004330766538),(989,113813011112078),(990,1360113478899417105),(991,463898252564316174),(992,157236270161952),(993,783720353071489158),(994,12550815771),(995,3449209),(996,129207314825421),(997,313095837217597252370290798320605933133919),(998,1035947773545725979),(999,27717009502),(1000,576517932746850329),(1001,563007134133583897),(1002,29058547750),(1003,41875590789774090764221272319784181848),(1004,3481959),(1005,38689869460746878073749542),(1006,492747810991224017340240771176099479879714),(1007,522479686094930008),(1008,1855553423006302264),(1009,1058466873409683663),(1010,129205167079599),(1011,599231895903395886976105873568),(1012,8412692695292820635790),(1013,279807093823697197132455477322),(1014,1058448728514674830),(1015,1360143715536330794),(1016,13356284967165677625418),(1017,28723642462),(1018,896312544523829383),(1019,932341891634348167),(1020,114363101405199),(1021,188030850416707),(1022,11142315338119512449038),(1023,1094477525801844870),(1024,113812742217870),(1025,37783101309059610951745584),(1026,72846340956976084891861126),(1027,28411527860067136100843534),(1028,1139543212648366288),(1029,1026941676017680538),(1030,132505648357536),(1031,963850593868234838),(1032,14831837208),(1033,3481935),(1034,132505648308384),(1035,3514703),(1036,3449143),(1037,28253143065),(1038,3416379),(1039,2580767),(1040,9298248983227028275317),(1041,594245071879327059109264850984),(1042,1026942225773895887),(1043,1139536064547512480),(1044,1040449725382910154),(1045,139103523545288),(1046,279805582223628740390021357582),(1047,139102986281120),(1048,936862535436583047),(1049,3481903),(1050,138552827412575),(1051,14362984543),(1052,1040445325188653191),(1053,576524530957615142),(1054,2810167),(1055,19260702758),(1056,16980418780),(1057,3449175),(1058,2810143),(1059,396364600662294554),(1060,918844286824349742),(1061,11812470841),(1062,2547999),(1063,252222472001372174),(1064,12349341745),(1065,4722830405311532490766),(1066,3547439),(1067,132505916383377),(1068,1085496716705767594),(1069,11745468576),(1070,3416445),(1071,14315123807345938333762),(1072,2072805),(1073,1058448728581857446),(1074,16174743727),(1075,13208332681419566997551),(1076,3416411),(1077,225197575299604494),(1078,968388282987126926),(1079,1135022013384884302),(1080,1139543211708653646),(1081,2744607),(1082,16174653600),(1083,117659421892654),(1084,7674777888649368436870),(1085,15369683039),(1086,124807925784691),(1087,396364600662294542),(1088,76473487395741292379685071),(1089,113261375381550),(1090,14631485535),(1091,990912328639307915),(1092,1612350795918393382),(1093,64685131804301781553643534),(1094,3468204084480583139342),(1095,1085497268004847784),(1096,1035930179346415643),(1097,70375052673038),(1098,132505715417264),(1099,3481969),(1100,1441949),(1101,139104463184045),(1102,1135039063399211180),(1103,3383659),(1104,76171219002310741942599775),(1105,309519165923816336767138267192),(1106,1040445877024571527),(1107,1515693),(1108,3449203),(1109,8634058125027579117706),(1110,3383667),(1111,76171219020309195453202601),(1112,968388282986643591),(1113,8634062630277010899082),(1114,1035947767102824487),(1115,20771540478413699246004402465329004624),(1116,522480785270702130),(1117,12550750259),(1118,12549775403),(1119,4722875446258695864376),(1120,309519165960727831065789857834),(1121,79172488314896),(1122,1135037413930401964),(1123,7651246166),(1124,932341341542989959),(1125,102816753819802),(1126,3121529),(1127,225205822710661134),(1128,2028466291749516060052333485178886),(1129,16616688715103144019930474951534026758),(1130,1630414672786972770),(1131,1053943479552794762),(1132,20804059161),(1133,1558296054712582203),(1134,1666400589322010674),(1135,8633913992245169733770),(1136,132506722107441),(1137,157239760052256),(1138,16174743721),(1139,170431214977071),(1140,1085492868750647503),(1141,1414193508872699930),(1142,1360143715469180942),(1143,702640709861343247),(1144,16242229475),(1145,129207784136843),(1146,1058466322848465038),(1147,13872460506818700574776),(1148,1139543212648317098),(1149,1288081175776452640),(1150,1026919682631098536),(1151,96216797241383),(1152,1058448728581857422),(1153,13825065017),(1154,16980344949),(1155,14362001465),(1156,1666395090623021115),(1157,134706416525492),(1158,139102986346675),(1159,990912328639144083),(1160,114363102093451),(1161,68916815340722098231640220),(1162,3416427),(1163,34760602292582298973306927),(1164,1103514963975757970),(1165,76473450457222096489210064),(1166,16980344941),(1167,1044962122311188519),(1168,1085495068847669424),(1169,1135020363647705166),(1170,1026941126060925088),(1171,132505916866767),(1172,13872419970023470596121),(1173,1080943082922696719),(1174,13577366650333239574576),(1175,120960977551507),(1176,1058466323049701515),(1177,1026942225639629000),(1178,1085485721589465289),(1179,8892393619499203035336),(1180,125358889951436),(1181,73148646005183659518574764),(1182,132506990534832),(1183,8412710712440176369806),(1184,2535581007851665260734022372622370),(1185,14630510616),(1186,125359158419656),(1187,113643749973271193246433305),(1188,1080963428049485968),(1189,20334444582),(1190,247607957310045204831870730246),(1191,12416614577),(1192,1474720),(1193,132506453704913),(1194,14497194144),(1195,14362976416),(1196,14765596832),(1197,139104060383445),(1198,14564376781),(1199,170427658133545),(1200,13577600845760602898512),(1201,977398780709625990),(1202,1058466322915647686),(1203,1441825),(1204,16980541659),(1205,157236001505306),(1206,2842911),(1207,14765629585),(1208,576524530286788664),(1209,563013181648863288),(1210,4722789871818260496410),(1211,120411087610010),(1212,2028466290842674116885172300431366),(1213,1292566082363932698),(1214,8634067138824709456076),(1215,423369154654109710),(1216,1080982672120594589),(1217,8670992143371883397274),(1218,132506990731433),(1219,13356005721448725102666),(1220,1089970077414260850),(1221,4612194984016132948048),(1222,9003065076741266096306),(1223,12765628834750780792861),(1224,76171219020335037466517712),(1225,134702725243050),(1226,1288081174434152477),(1227,10470162465),(1228,262466865186225991416331452422),(1229,23018799154),(1230,130305953980587),(1231,990911229396156576),(1232,4243161012903637942286),(1233,70375052673050),(1234,27918336094),(1235,133603213615274),(1236,563013181648896060),(1237,13758603409),(1238,576512435457318944),(1239,4722929496601989464156),(1240,96768365953161),(1241,134704738779336),(1242,71032730812578761746538634),(1243,14496276561),(1244,981870491076804751),(1245,11611144337),(1246,1053937981860438159),(1247,14765654105),(1248,3514711),(1249,4722789853673566847002),(1250,139104597344456),(1251,133603213394067),(1252,1085496717511090311),(1253,8855419019270564487215),(1254,15906570445),(1255,114363102478471),(1256,15637807273),(1257,16174620832),(1258,576517933217022008),(1259,8707921672962785788108),(1260,1058466323251216591),(1261,15637995688),(1262,62677934530599),(1263,10551893426970166534161),(1264,1310777),(1265,133053457793194),(1266,14295892128),(1267,139104395952333),(1268,128108541042822),(1269,4722888963654916227154),(1270,1040428282691272873),(1271,1441849),(1272,12550750355),(1273,990912328639324365),(1274,1310769),(1275,15680453108969826484304),(1276,1026923531458674856),(1277,86447125308448151752818735),(1278,968388282986668167),(1279,911194901644447085988177117259),(1280,9335079442422691332250),(1281,623994626066943112644104822879),(1282,284754622150097659189256200206),(1283,1080983767806246939),(1284,1085481323207401670),(1285,134706416214162),(1286,76171182131347190535807180),(1287,599233709292125307270466224332),(1288,792729753094414482),(1289,391858249235832846),(1290,76473450479738995181469900),(1291,626470808782878213465190285513),(1292,14161502355),(1293,2596428236058895349062786290679850),(1294,14056995508698240311352),(1295,1288077323928805393),(1296,9335137998015416795348),(1298,120960976576587),(1299,1558314196654506013),(1300,12549775387),(1301,13577943183108252508263),(1302,9335079442972917031121),(1303,130306826453197),(1304,1026942225639727261),(1305,1026942225639661710),(1306,73753441181594520896553131),(1307,8892393618398818992328),(1308,16174547089),(1309,1540294300586934359),(1310,132506990485703),(1311,132506990485680),(1312,132506722107537),(1313,1288081174434127897),(1314,32342160285471891928621070),(1315,1085492869287567520),(1316,222108463186019),(1317,1085496717980950733),(1318,132503500488849),(1319,139104396075228),(1320,1058466873409495179),(1321,564555066033151200969620537478),(1322,1139543212648243401),(1323,1085497267132694729),(1324,20804157465),(1325,32644945066125572801159182),(1326,1085492869287542944),(1327,72845898185581469814612170),(1328,1089988771796639931),(1329,623994928667413969166757707983),(1330,599234011523580212577161568458),(1331,1135039612953878729),(1332,1932094270068727822),(1333,8486479672687237652682),(1334,1058466323519676623),(1335,32644945066119525420056590),(1336,1612398074918617126),(1337,139104597401773),(1338,1103511116020621519),(1339,114363102224523),(1340,1058470171206344843),(1341,1058470171944542378),(1342,487301631484064890391735115939970007236679),(1343,13872528067960540389415),(1344,7896048723000072126550),(1345,1094495119531794579),(1346,9298244509318241714379),(1347,9335137998015148269772),(1348,70730204196260227071967433),(1349,190771575865358),(1350,414381198463688718),(1351,1040445326933483655),(1353,9335142504363957059756),(1354,13651113095329869389883),(1355,14698545309),(1356,329429557023886424276479991291152797139087),(1357,129206173147179),(1358,4722789847626051567654),(1359,1396179110363332646),(1360,119857237680263),(1361,16174743725),(1362,1715941834557816888),(1363,8929210537655118815371),(1364,1414199006430928938),(1365,8412710711890353062045),(1366,9335092958170114023623),(1367,1049465171377447046),(1368,170435509944370),(1369,13651113095330943262770),(1370,129207784546474),(1371,113259361722383),(1372,13825851438),(1373,1657386792527913008),(1374,111225898279992691517685777),(1375,70374046162976),(1376,927843788289327131),(1377,1080966175620202523),(1378,13577366650333306880080),(1379,1103507265045233832),(1380,1026919682966675591),(1381,8412526043962652614802),(1382,102816149790890),(1383,102816753819818),(1384,139104463192244),(1385,101716571013289),(1386,13208332681419566997542),(1387,126456253702278),(1388,112710680551572),(1389,1067478470576758987),(1390,1089973926577258642),(1391,1135040156668960784),(1392,76473561182699992212930731),(1393,9335133468024087371936),(1394,102816485294240),(1395,1058470170803527855),(1396,9003105611336935686322),(1397,1053969871657287846),(1398,1135026966354985116),(1399,1080994218401956011),(1400,1139542662825058485),(1401,623994626140594960057253593254),(1402,133603213615258),(1403,96768768532615),(1404,1085496717980590253),(1405,1053944579802652841),(1406,16980533461),(1407,9298240005716868702286),(1408,139104060473544),(1409,70729060363004822636822699),(1410,1085492869287575764),(1411,139104597450987),(1412,2810159),(1413,1139543211574362293),(1414,131957033476264),(1415,131957033476281),(1416,109412398870107956040917039),(1417,1058466322915647630),(1418,102260554784826),(1419,131957033410728),(1420,76473487395750088606646416),(1421,132505177284623),(1422,4746653365566915461945481910894726),(1423,1288081172420837401),(1424,1026941122302419098),(1425,8412706208841018761376),(1426,1026938926500774048),(1427,68916594078870756385980584),(1428,1053939631262097546),(1429,1026942225773961431),(1430,14630510679),(1431,1288079527045734425),(1432,157236001505294),(1433,15235178663),(1434,1441965),(1435,128657693171867),(1436,102265051635847),(1437,13208386729564038815782),(1438,8744810635517526139046),(1439,76171219020333934464827560),(1440,96768767614991),(1441,16175112368),(1442,792729752087707787),(1443,1135033558256984169),(1444,1139543762471125172),(1445,1089997561312190569),(1446,1026919682966675598),(1447,1135040161366581334),(1448,13355924648408021327914),(1449,1035945026109628550),(1450,129205167063215),(1451,981870491076845706),(1452,16980476123),(1453,139104396075227),(1454,13651113095330339184727),(1455,1507473),(1456,138554707320949),(1457,124806650757288),(1458,8929151952371149840465),(1459,120409074057373),(1460,8929206002164486258781),(1461,981896331747737756),(1462,76473450457222096489210063),(1463,13872528067961144795192),(1464,1540294300586926105),(1465,995407130629849244),(1466,132506722099376),(1467,132506990534825),(1468,8080516174183870578843),(1469,170432020308024),(1470,8375664084311025746090),(1471,14362075160),(1472,15502852120),(1473,13825204248),(1474,20805214246),(1475,1035941169227751463),(1476,119857236893723),(1477,86446239585475346231984142),(1478,8486484121854260568154),(1479,1396212653252608043),(1480,98967925956720),(1481,170436853055526),(1482,70729023428980979902242951),(1483,837755298705260571),(1484,579425458483167335003517681831),(1485,15704342585),(1486,15435874361),(1487,16241279033),(1488,1085495067438088337),(1489,233104854622302),(1490,170428262039571),(1491,391843957262516238),(1492,11745362065),(1493,8560329705973257461895),(1494,846824135369716860208856891479),(1495,1288061931168702478),(1496,222109000056931),(1497,21270183481375530474336862734947532834),(1498,931007080798429660733552377912),(1499,37783212016547851070570576),(1500,1094495670428459155),(1501,1040445877024596103),(1502,1914089222441812010),(1503,1058466873409659027),(1504,64685206127247668836089942),(1505,1058466322915647623),(1506,1026919682966642856),(1507,132506990280849),(1508,8892294512816187367510),(1509,129206979223647),(1510,118761148645521),(1511,1026939473034977425),(1512,13208386729564038815791),(1513,16174669984),(1514,117657408552993),(1515,1139544862251368629),(1516,990891434562527386),(1517,157239759601690),(1518,544755279328478220417351524496),(1519,1080963428250927248),(1520,139102986379445),(1521,1035948325181448397),(1522,132503299317935),(1523,927843781712404495),(1524,128108541042831),(1525,1026941675816779983),(1526,8412706186847094808721),(1527,4722884448507866341402),(1528,7895855029178331422735),(1529,139102986346672),(1530,1693417239149862968),(1531,837755302261776400),(1532,72542412068313880431288347),(1533,1080957376573947955),(1534,981883686357368922),(1535,1139543212648358057),(1536,62266542601580739373162528),(1537,79170810601488),(1538,837748699420811279),(1539,16980336749),(1540,264947581558443103175523385358),(1541,16174522513),(1542,34759975017706603029987345),(1543,11611119761),(1544,86446239720610825192726560),(1545,9298212957725321977899),(1546,1135039612953878697),(1547,8855504605810728960144),(1548,981886983817609243),(1549,10552519480648845975584),(1550,38690238436166247341867100),(1551,8670987639219748421766),(1552,117661704454304),(1553,8855401038963962806416),(1554,117660227149882),(1555,9297861642867312123931),(1556,1085492869354709201),(1557,119856431841313),(1558,846820508149126330986011484239),(1559,86447494243329625943932975),(1560,1134992876326101017),(1561,1080949679992348697),(1562,1139543758712602781),(1563,76473192193794016338870432),(1564,13577366650333239762992),(1565,139102919458976),(1566,1288077326143455261),(1567,132501889335342),(1568,86446682307337515656765472),(1569,86446682442475191828987936),(1570,131951865233441),(1571,8855473062466562695215),(1572,62478827568346689297039713750754525240),(1573,7674777890848593273003),(1574,133051376877601),(1575,76473487395749538381070513),(1576,8633913992243559088167),(1577,16980459677),(1578,68915671633582329186009230),(1579,76171182131347190535807123),(1580,65894058065295564100714528),(1581,76473487400253688703828142),(1582,72846414743955678869184710),(1583,138552290541663),(1584,8043721780623295242378),(1585,109412029908202684592807978),(1586,128657222615135),(1587,14631419999),(1588,132507057660064),(1589,8670996655768945770638),(1590,1026934525232554126),(1591,1139539913039585487),(1592,626470506071735896399389458567),(1593,15369617503),(1594,126457662455903),(1595,131955220676703),(1596,1026937277166207111),(1597,126458467762271),(1598,138553095848031),(1599,15369715807),(1600,131956025983071),(1601,936862535571259531),(1602,4908873000203619694412502588375114),(1603,963850593868234847),(1604,126458199326815),(1605,131955757547615),(1606,133055537627231),(1607,4908937404823839196393284970414154),(1608,128657491050591),(1609,1139543761330315437),(1610,4868347822584141186730820541481094),(1611,133054732320863),(1612,40213893501100773221032159584287711312),(1613,128656685744223),(1614,16175112400),(1615,990912328505090187),(1616,990912328974688403),(1617,113262180687930),(1618,8855401004872055005231),(1619,1058459174680485934),(1620,8634067138824709480654),(1621,13825204281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546579,get4 s2546579 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546579 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32641c9895318ed 0x31cc323835b1952 0x191e41b855318ea 0x24e42bb83d3145d) (w 0xe4c4a984f29447 0x317c511844f1952 0x13ce41b8c730c8e 0x191e49c83d30f91)) (q (w 0xb4c38280b107b5 0x4fc59c42d3906e 0x22ec435470584c2 0x220c58d8b830262) (w 0x36428484c516f2 0x5b44a588ec9447 0x66c0d988831636 0x1c146518a230996))) (q (q (w 0x113c63a837905a6 0x101420484511956 0x1112169c7c9062e 0x6cc44182010282) (w 0x132c0cd88eb1946 0x225c27e850309a6 0x156c340867f0b32 0x3641698c77093a)) (q (w 0xd6c63a857b0812 0x14dc2288cab089e 0x328c65384ca85a7 0x140c11284d30402) (w 0x22b444b88dd09fa 0x12742ad86770cfe 0x254c1bb8c77088a 0x14dc16983810726)))) (q (q (q (w 0x31d463988370af6 0xb4e655844f06b6 0x156a18bc91d09f9 0x111632f87c7120a) (w 0x31dc24e83170af6 0xd6c63a857b149e 0xb4c62f8cab089e 0x325c2a98c730c8e)) (q (w 0xb4e279883708ce 0x24e2222c44509f9 0x19ec3cc44f38612 0x3274279467b8f22) (w 0x1f5c3d0470594be 0xf7427987910f32 0xf441a847d78aa6 0x1c143eb8883880a))) (q (q (w 0x13cc441470585a6 0x1c1616987051082 0x1c144b283d10fc5 0x4921e8c44f05a6) (w 0x156434087058b6e 0x220e098857b0a6e 0x220c475c443118d 0x11f4452849b00ce)) (q (w 0x20d41ee8a030cc2 0x1c143324883990e 0x329424d84ff1407 0x21401188770932) (w 0x22945dd82cf00ce 0x322c26a84610af6 0x110c6424a2398ca 0x220c6458a231912))))) (q (q (q (q (w 0x20d434e83dd190e 0x114c09883d118ca 0x102406c82d3110e 0x30a441c40505e6) (w 0x243c4414a238886 0x2982441c3d11446 0xf4451188830766 0xb4c5e58a649107)) (q (w 0x12a42558c70945f 0x229416780230932 0x220464984610aaa 0xf4443d8a2f1106) (w 0x243c5114a5f85a6 0xf4464f8a5f190e 0x12642aa4a5f85a6 0xb8c44a835703d6))) (q (q (w 0x297c1d983ed05d6 0x28bc23088831102 0xf4622782d307a2 0x11d450685530cf5) (w 0x3f233dc3dd1272 0x1b44274881827e 0x1a4092484f82da 0x194c30d85b70002)) (q (w 0x66c32684bf071a 0x89c427873303ea 0x1af422d82591172 0x1eac38b87590db6) (w 0x280c49640018f4a 0x1a635c8c4700da 0x7cc0cd81f71181 0x1354034884903ea)))) (q (q (q (w 0x1faa034c57b0f46 0x2582092c4d508b6 0x212433f81f3112e 0x1aec12c884f0ab6) (w 0x1a424e81250db2 0x40a034c5370af6 0x1a43cc80010752 0xdc41b7835b0a6e)) (q (w 0x286a000c36706d6 0x7d40f9819b03ee 0x116c24e84b71092 0x1ea436f87b30d82) (w 0xd6c2bd80010f5e 0xd9c1b5837106de 0x196c0cd86488003 0x135442484fd03ea))) (q (q (w 0x2d2c3d687b5096e 0x1ec43d388c30dba 0x33c00880270002 0xdc41b7835b0af6) (w 0xf6c058836706d6 0x364179834b0692 0xf1c1f78409080a 0x4c41ad83670cf6)) (q (w 0xb4c1e8836f0aa6 0x1e4424e88b68003 0x1e843ce8b610f2a 0xe041c981030f32) (w 0xdbc1ad85530002 0x40a000c2d307a2 0x1f8c506839308ea 0x1142013c36706de)))))) (q (q (q (q (q (w 0xdbc1b3867b0002 0xb4c1e8802706b6 0x14ac59a84f48003 0xdbc4ec80278aee) (w 0x2104081839306ce 0x616983d10002 0x197c3e389e10ab9 0x2eac43b40698af6)) (q (w 0x24b427e8ca50936 0x2c664584d50af6 0x2c2067c443169d 0x1df2034c3dd00d2) (w 0x1a464484430f96 0xd24511890f190e 0x11341d98887080a 0xdbc645837106b6))) (q (q (w 0xb4c1e8887b0206 0x319423080cf106a 0x8fc1e240698002 0x66c13a82311326) (w 0x2c432d889f097a 0x243c1798349190e 0xdc41ad8887080a 0x1354230887b0206)) (q (w 0xdbc0008c8b18ca 0x321a1c6c2d307a2 0xd261678349154e 0x8c225bc313154d) (w 0x66c58b827502b2 0x8c65281e10932 0x2a3c1ac887700ce 0x1fc230dc36f06e2)))) (q (q (q (w 0x227c30d82f30806 0x2c4332865b10aa 0xe341cc8349190e 0x21ec081837106b6) (w 0x322c63284d508c2 0x425b83d106de 0x289445b40b185a6 0x110c24e877d024a)) (q (w 0xf441b78c8b06b6 0x3194067883505a6 0x2c451141258002 0x20d40928c8900d2) (w 0x2a6c28040698002 0x19b442a889703c2 0x23aa058c57b0ce2 0x21dc65280b10a36))) (q (q (w 0x54447a8067010a 0xd6c5118a510692 0xf441b78c8b06e2 0xe040008bcb125e) (w 0x11f422c82d30fc6 0x33c0348a6311e2 0x416983d106de 0x1a41b3802680d3)) (q (w 0x9e16983d106de 0x40c0138a750ae9 0xb4c1e8800110f6 0x5b42de400180d2) (w 0x15a425c804508de 0x8941108481090e 0xad426984a10976 0x317449b845b1566))))) (q (q (q (q (w 0x22b442e855318f6 0x19dc33c863d113e 0xfac4a182590aba 0x22142bd892707ba) (w 0x323429b8c7f18ce 0x323a013c0011922 0x320429b8c670aca 0x26fc6468c7b08b6)) (q (w 0x324444280270aa6 0x29fc55940278002 0x18f445687c70906 0x116c27e865b0cbe) (w 0x154c26a8c7b093a 0x9c1ad836f1902 0x319c442857b1922 0x9e0008c8d0a6e))) (q (q (w 0x24e2022c30b1271 0x114414893709ce 0xd42034c92707d6 0x2214022c04507aa) (w 0x1cfa058cc6718fe 0x2c42274125887e 0x2c60008c7d004e 0xb4e00085531109)) (q (w 0x492185c2591285 0x6cc0f98165153e 0x1a54264834b0996 0x140c26981f71396) (w 0x19fc2f4889709fa 0x15ec185855b0d02 0xb4c63d849d11e2 0x14dc013835b06e2)))) (q (q (q (w 0xdbc6408c8d18fa 0x9e0008c670162 0x182400682330b39 0xb6415f82050412) (w 0x66c0f781f70a06 0x12fc386847109b2 0xbcc18680850972 0x1a5432c835106ae)) (q (w 0x5940b6816f056a 0x1edc24186210942 0x19fc31e889f112e 0x320447b849d0cee) (w 0x154c63d845b16da 0x15ec22783dd0616 0x323463f8885165a 0x32440138c670676))) (q (q (w 0x225c18b40b18002 0x15d429a855b0cfe 0x9c185835b0af6 0x22142a98c7b093a) (w 0x319c058836f1902 0xfac1e440b18002 0x111215fc44f07d2 0xd6c2bd84c909a6)) (q (w 0x31ec24e88f10616 0xafc1b78c8105a6 0x221463f80270162 0x9a186c00118ce) (w 0x240434a43178aea 0x140c092816d03ee 0x17a444b8b7b049e 0x14d42ad86810cfe))))))) (q (q (q (q (q (q (w 0x1274186834b062e 0x15ec18582d318f6 0xdbc640835b191a 0x9c44280b1057e) (w 0x60008c6718fe 0x9645bf40278aa2 0xafe0a08ca48163 0x327c49789cf190d)) (q (w 0x59412742d3906e 0x227c5c784bc861b 0x1a0433b88770bd2 0x200c47b81f7057e) (w 0x2c41798c8b09aa 0x114c1698c890cea 0x319441b80010a9e 0xc5e1ee8027106a))) (q (q (w 0x153c64480b11145 0xc5c1ad836f1916 0x319441b800107ba 0x32218bc027106a) (w 0xf144c680af047e 0x1f1c2ad8535027e 0x322424e84fd0cbe 0x2c41cb84090a9e)) (q (w 0x113c228835b0206 0x135443d80010af6 0x20dc18b89271916 0x2be0138c65106a) (w 0x1cf410b86a904e9 0x21dc43c81bb14b6 0x83c0fb8c65106e 0x29c04b84d300ce)))) (q (q (q (w 0xb8c44a850d0fd2 0x327c229836105d6 0x20dc2a782d305e6 0x113c0008841004e) (w 0x329441640a7815e 0x2ee451140c99916 0x32443b8085190e 0x2c403388370002)) (q (w 0x29c17187e90282 0x32245f1867d0566 0x114c1ee854f193e 0x2bc0008841089e) (w 0x40a053c027106e 0x20dc05380c995fa 0x40578841004e 0x1f8c2c382d2814f))) (q (q (w 0x9c41b887b1796 0x2212013c001014e 0x600080270aa2 0x78c013c141156d) (w 0x2ae41078510814f 0x120c2b3816d09a6 0x19dc33c863d10ba 0x15ec4c8849b0ab6)) (q (w 0x317c63980010822 0x31dc50e822e815f 0x154c63a845b015e 0x317c208857b0a6e) (w 0x325c0008c9b0842 0x215405340af9956 0x7dc26985670d22 0x10442bd85130a1a))))) (q (q (q (q (w 0x126c41d40a78002 0x11542bd816d014e 0x8fe1078512814f 0x2dec10e87e51945) (w 0x156c34085e9049a 0x29c55c823f0936 0x31cc49c85370af6 0x42108c5f083e)) (q (w 0x5b401381e4814f 0x6cc5bd8ca285a7 0x132c0cd82d31572 0x17a442e856709a6) (w 0x156c340867910aa 0x31d40538c77093a 0x15ec29b84670aa6 0x108462f8c970822))) (q (q (w 0x24e422a8cab015e 0x29e000841f18e6 0x2042057cc9d1655 0x219404342d384b2) (w 0x96436a43178282 0xb4e16980008693 0x28341ea87d706a1 0x1084057855311e2)) (q (w 0x2be00080a7083e 0xc5c4538291167d 0x115418bc0010842 0x259454284ad0aa6) (w 0xf6c1ab80210842 0xc4c05782c507fa 0x107c64e82b3126a 0xd2e0538001083a)))) (q (q (q (w 0x1e5462488cd045d 0x57c3cc87a10f3a 0xa521c6c16102b6 0xbc21ccc209032a) (w 0xe66104839913a2 0x32521e8cad30529 0x11540a080870732 0x1044210838d0566)) (q (w 0x420e841f0af6 0xd4418983570042 0xb141a883fd07b6 0x28341c6841d0566) (w 0x104421082d308ce 0x29c2a9834b0af6 0x1544000841f015e 0x156c4fb867e8043))) (q (q (w 0x14dc24e881104b2 0x254c63b855318ea 0x15ec6398c9718be 0x112c1ad841d0842) (w 0x2eda053c0010042 0x2d843c88795093a 0x283441287990f42 0x29c1b784670aa6)) (q (w 0x420f84210822 0x862a8802106b6 0x421184430dd5 0x8405840a78042) (w 0x126410e8ab0815f 0x156c511849b04fa 0x1f1c25e819b015e 0x1a1c34685e9113e)))))) (q (q (q (q (q (w 0x322c26a85670d22 0x319453382f30802 0xb1c4b2835108c2 0x10442bd8555019e) (w 0x20dc4128421106a 0x107420f887b0566 0x21a058c0210002 0x29c41a840cf83d2)) (q (w 0x261c28e82f30492 0x1a1c31e889f115a 0x135422d857b0ace 0xb4e10e824c84fb) (w 0x196c22a82bf1575 0x21dc0b688890c7a 0xad41648c870736 0x21ec1598837104a))) (q (q (w 0x2c4000841d083e 0xafe0108c8b1912 0xafc3288a830e79 0x8441a84110af6) (w 0x2c405380010842 0x21412f88d68697 0x14cc13c87ff045a 0x159c32885350e7a)) (q (w 0x29c41a84110af6 0xdb4058854f08ca 0xc4c20083fd095a 0x10844c882e50bc6) (w 0x107c43d82b3104a 0x8441b8001083a 0x14d41698532871b 0x1a342f487c70ab6)))) (q (q (q (w 0x2bc058857b0d22 0xe6610988fc85a7 0x1cf413b8279045a 0x8441a887b050e) (w 0x2c405380010842 0x1efc0d1873c8737 0x83c0038877045a 0x319464483170426)) (q (w 0x874189836d00ce 0xe6c2b585350a66 0x10041c684d30a22 0xb4c41a8411095a) (w 0xff42bd88a10936 0x10844c882e50bc6 0x107c43d82b3104a 0x40108837083a))) (q (q (w 0xc5e058854f08ca 0x194420089c70e79 0xafc1cf82d30696 0xacc208857b05c6) (w 0x29c20e841f10f6 0x153c644849d08ca 0xc5c64584d50162 0x1084010883518ca)) (q (w 0x1efc43b42bf8002 0x8743ff819b010a 0x14d439e853304f2 0x19c16985670ca2) (w 0xd5c1fe84010626 0x127426a82bf06a2 0x319423283171916 0x108441a84110af6))))) (q (q (q (q (w 0x20dc000887b104a 0x2c42a78c89014e 0x33c26840a78042 0x83c04340cf94f2) (w 0x33c296840f1222 0x31e45898805012e 0x107c159896505ca 0xc445358925083a)) (q (w 0x2094058854f014e 0x8443d88370002 0x30c4948810857f 0x244433b8c871506) (w 0x14b4240840f0c7a 0x322c506849d08b2 0x259463c82b5057e 0x153c64480a70622))) (q (q (w 0x108420e841f015e 0x20dc000887b104a 0xd4a010c0b10042 0xcb430840a787fa) (w 0xdbc19b80af9052 0x31fc63388850002 0xb1441540b18042 0x41b780b118ba)) (q (w 0x22142a98c7f18ce 0x9f455240b18042 0x10442bd8537045e 0x12740108c670002) (w 0x20ac2198a8884fb 0x2214000827d18fa 0x846488c7f18ce 0x31f429b8bb684fb)))) (q (q (q (w 0xd6c1b3844b186e 0x2c4640849d04fa 0x319c00084111922 0x154c63d8c8d18fe) (w 0x1342058c021110a 0x66c092827d96d6 0x1a540b681df153e 0x126c289823f03ee)) (q (w 0x21542f487c70ab6 0x14dc2b386910d1a 0x28dc3908c7d09a6 0x4208857b1056) (w 0xc2c1b7855318f6 0x31fc23384e11272 0x77e0108c67110a 0xafe000813f0871))) (q (q (w 0x221463f8939101a 0x2a62169c02118ce 0x197447c81e9012e 0xaa4162835705a6) (w 0x138449c880d03be 0x323463f8c6706de 0x25e010888508ce 0x9c414380ed0dd9)) (q (w 0x1fe444441df844a 0x6cc34a816d11da 0x132c0cd81df024a 0x21742fa856709a6) (w 0x19e442a85990c7a 0xc2c2ad86810cee 0x10ac29b89330e42 0x10442bd882b18fa)))))))) (q (q (q (q (q (q (q (w 0x127463f8c670002 0x11520efc0211902 0x8444283eb057e 0x66c45d8124857f) (w 0x5b44768a9f0496 0xb4e2f488550042 0x49418bc1b316d5 0x17a4169869516f6)) (q (w 0x32342bd855b0d02 0x421b849d0042 0x78c0a089ca866f 0x2a7c1a5c5e51066) (w 0x15ca1c6c02102da 0x28ac64a83d1098a 0xd4415f83370a6a 0xe3434a8081010a))) (q (q (w 0x319c162835700ce 0x11541858c810cca 0x2c404b81df07d6 0x154c63d8c8d08ce) (w 0x4942f78021110a 0xe360108c8d0616 0x120c28b834b0495 0x840b682d30c8a)) (q (w 0xb4c18b869485a7 0xafc21b8337071a 0xd441ab830b00ce 0x77c1f582c508aa) (w 0x119c6468c670002 0x2c404b8c81093a 0x84442855318f6 0x5b40d9869483bf)))) (q (q (q (w 0x17a45bd824f024a 0x204412c855b0d02 0x14dc31284d30996 0x112c223882718fa) (w 0x320424e81df06b6 0x154c63d80b1012e 0x10442bd8c8d08ce 0x31fc63388850002)) (q (w 0x8444285510042 0xab41cb897c8003 0x25e1f186cc8043 0xca058c27718b5) (w 0xce28982f10322 0x35406b80c10ce5 0x4960d887368183 0x820c8c32b0635))) (q (q (w 0x43e74021928a 0x160c2bf87b283bf 0xb4e613878c857f 0x1aca185cb3d0a21) (w 0x44d6889300de 0xfda18bc00118b2 0x25b419bc00101da 0x43f9434b8f82)) (q (w 0xe6e4fa892c871b 0x17521e8c1410531 0x11521fec00102da 0x5a4127440186f6) (w 0xbfc4c3425784ae 0x10ae43488da8807 0x10e6000883f0251 0x9c221fc4e5147d))))) (q (q (q (q (w 0x160c3b54443903e 0x11c62c187aa888b 0x2a2a256c5830f11 0xcde000833701da) (w 0x1e92200c1410801 0xfac41544b78b06 0x1ba409986cc89c3 0x146e51386e88a2f)) (q (w 0x1ae22aec07b07f9 0x6ac341456582da 0x15ee13c8277045a 0x5422c3c0011811) (w 0x23ea2cec0f301de 0x6c40a645bd8002 0xa5c4a4894e8bab 0x5b43d245ef8532))) (q (q (w 0x15762ae87a48c23 0x1a6230dc06f0d55 0x20fc47d46258002 0x1e8c0b6863d8002) (w 0xcd40848b348c8b 0x193600089748c93 0x4a21ccc2170731 0x409641298002)) (q (w 0x4ae000812a825b 0xfe2097c001025d 0x41fb43f98002 0xf3600083cc87ef) (w 0xfea1e7c001079d 0x41a143fb8002 0xd1600083448687 0xd1a1a0c0010681)))) (q (q (q (w 0x444943478002 0x197e000888c8ca7 0x25ca332c00112fd 0x44ca466d8002) (w 0x184e00086128ce7 0x25c233ac0010d1d 0x42be46798002 0x19ee00089a48afb)) (q (w 0x1c7233fc0010d35 0x44e1468d8002 0x1a4600089a28d1f 0x17fa048c0010121) (w 0x44c545ff8002 0x1a6600087da8d2b 0x1f7a34dc00113d5 0x458f46a98002))) (q (q (w 0x1c7600089ae8e1b 0x26a239ec0011715 0x42f647a18002 0x1ede0008a428bdb) (w 0x14823dfc0011745 0x45d945218002 0x1f3e0008a9c8f97 0x189a3ebc00110a5)) (q (w 0x434b46278002 0x1f6e0008bee8d2f 0x22fa3efc001100d 0x460e47e58002) (w 0x49e00081268fd3 0x30b2383c0010e0d 0x460d47eb8002 0x1fce0008c108fe3)))))) (q (q (q (q (q (w 0x30fa3fcc0011885 0x44ea48038002 0x20460008c00900f 0x2eb23fdc0010ff5) (w 0x4502481f8002 0xffe00083fe905b 0x310241ac0011359 0x29a41c640018002)) (q (w 0x20ee0b6865e906f 0x2cbc179896d07f1 0x21260f88090907f 0x190c427c9c10799) (w 0x214e4cd83ca8c87 0xf3a43bc1f30121 0x741784845908a 0x4fc43a401d804a))) (q (q (w 0x1d1c52286e690f7 0xd0a441c73f0e76 0x1c1c2d98b871026 0x16dc0964885825a) (w 0x7c4011817a910f 0xae432188669113 0x219e04481f28c87 0x22361ba850513ad)) (q (w 0x224e2d7886907ed 0x227e0f78be903e1 0x1dbc3b083870a35 0x1f045cb451b8ebe) (w 0xbfc32248a18252 0x19163838885170e 0x1ac241dc83b0eed 0x165c096488580da)))) (q (q (q (w 0x278a451c1e10bae 0x1bc09648ad82ba 0x9f60d9827c916f 0x19c03d88010ed9) (w 0x22ee08684549173 0xd1245fc07b0689 0x1b4451487390e6 0x230e1a9876c9183)) (q (w 0x27a04ac095022d 0x47a089c4470226 0x44a04cc4530132 0xa62089c6fd05da) (w 0x114c1bb83bf0132 0x44c3ce8131179e 0x45e3ce8131179e 0x114c1bb83bf0c6d))) (q (q (w 0x47e3ce8131179e 0x4407680eb0bb9 0x2ec2cb8603025e 0x8cc11e838d0c26) (w 0x85439a89891172 0x2940308115041a 0xb8c3c583a1013e 0x1bf4218842305da)) (q (w 0x229c08b811f088e 0x24e43ad858301a2 0x1e744d58131179e 0xbb4610401184a6) (w 0x1ec410c837d014a 0x4c45e789390022 0x114a008c79d1356 0x8641be8061821a))))) (q (q (q (q (w 0x165c06c812e813f 0x2624121838d012a 0x440338299042a 0x27c3d88583114e) (w 0x463ce8131179e 0x4bc04ac5b70af9 0x4c40088296813f 0x2962b6824e8023)) (q (w 0x1b7400881370d7d 0x15b40f14011989a 0x45e0048b44822b 0x18a208fc43717d9) (w 0x68c34742ed910e 0x10c61958c608743 0xb9e17382e312c9 0x53a223c2010f79))) (q (q (w 0x273231bc8c90106 0xe1c32647bd87da 0x139421f8b00910f 0x20f641e83cc9173) (w 0xfea466c38707f5 0xcb418c48d792da 0x23b658483ce91d7 0x5ec00f849705e1)) (q (w 0xd0c3828614892f 0x294a382c2f301b2 0x22da47bc00b000e 0x742439c06f10e6) (w 0x1361aa80a1009a 0x29dc18e8c4b0375 0x2ab432c40a18396 0xc7656789e283a3)))) (q (q (q (w 0x1212444c88903dd 0x1962242c0df11ae 0x108450748d785ca 0x243e21989e691f7) (w 0x942488c22510a5 0x20540914929844a 0x13bc272897c8247 0x250e335882a925b)) (q (w 0x285a4a4c44f0ade 0x253e210882b0896 0x1c1620287051401 0x194a4b0caa115b9) (w 0xe1c1e7497180ce 0x25d606c869092e7 0x1cfa4bfc19b11f1 0x275a3f8c7f11142))) (q (q (w 0x12ba195c4c90656 0xf8c1e548a18326 0xc1c2e681a8930f 0xc1e4e083ce8353) (w 0x173621b813f105d 0x1a8a4c5c07b025d 0xcfc1e74995916e 0x1c3219fc3fb025e)) (q (w 0x152c3bf499b81be 0x268e2c1857f0ef6 0x19fa4d2c1350b69 0xdcc28849a99026) (w 0x6cc1078acc935b 0x7dc284860c935f 0x1c41a182f30532 0x205c42a89af0e4e))))))) (q (q (q (q (q (q (w 0x26fe1ad838d0afa 0xd0c40b857f0719 0xa64107872700e2 0x270e3bf877905fe) (w 0xd6c4e1857f137d 0x112c3bf87710ebe 0x1ac43ba89451056 0x124c0fa49bf86fa)) (q (w 0x272e0988a389387 0x127418c84630eed 0x19b43e9807f0efa 0x47c1ee81130efe) (w 0x1dd44ab8099179e 0x6ec3b886cf0ef6 0x2a0407b80f3159e 0x26ec09986eb1196))) (q (q (w 0xa64106824304a6 0x30c14b86cf1396 0x85414c407f8262 0x4c44dd807f0e12) (w 0x2662ca867e80ff 0x144a03fc07f17a9 0x81456641138956 0x94168411f8356)) (q (w 0xb46327867e804b 0x72c59a43198976 0x118e13a83e10397 0x9643328595843a) (w 0x1f4e061807f0d9e 0x22124e5c1cf16a9 0x20ea4eac72716be 0x1ac4100847d00fe)))) (q (q (q (w 0x27564ea872716be 0x2f7c4f1819b1145 0x1ac44428201052a 0x153c39384fb00fe) (w 0x2d7c4ea87770186 0x1a4406c88ca93ab 0x26ec10a85830e12 0x30c4ea807f0532)) (q (w 0x66c18e49d78282 0x1fc41d88a30a9e 0x80444280c313aa 0x2b4241dc7270d62) (w 0x276618e89d5839a 0xf4241dc9d71075 0xf0c2be49d783ee 0x27ae0bb88c893cf))) (q (q (w 0x1bac3868a2904a1 0x30c14b813f0d9e 0x20642cb89e704a6 0x279e2c18625071a) (w 0x160c46485b50ebd 0x1ac406c804f101e 0x7bc106872d13e2 0x20ec03f81b30fda)) (q (w 0x279e4f381650186 0x36403f85830d21 0x94c2c1861293ef 0x1dd42bd8209052a) (w 0x20ec4fb8277043a 0x904549457b8186 0x280e0d58a01866a 0xe041f8840d0ee1))))) (q (q (q (q (w 0xbcc11788dd0822 0x280c3bf84d5097a 0x1894343864f1152 0x1df42c181df0cfe) (w 0x9e410e819b0af6 0x20ec27d89f704ee 0xfc64f387790186 0x7cc289834d0931)) (q (w 0x2f242558175069b 0x6cc47c440d8e12 0x20ee1478ad08af7 0x1df43bb845b0631) (w 0x91429243198ef2 0x1dc4210896912fa 0x19fc32784bd05fe 0x66c2bd87790ebe))) (q (q (w 0x20ec27784d3159a 0x2dd24f3c20f052a 0x9142ba882b0952 0x1dd44f3840d881a) (w 0xc6410782950a96 0x2b340cd883b09a6 0x1dec2bd820f052a 0x103218cc0c307e2)) (q (w 0x103610782950eea 0x25a421089191259 0x12f417f877101f2 0x16bc10e891504ee) (w 0x1d7c03788b70cca 0x15ec3bc807f081a 0x2b340cd829504a6 0x83c14c81410d62)))) (q (q (q (w 0xa5441d855509a6 0xfc43bd89a3041e 0x248218cc3190186 0x1036415842f0952) (w 0x920c2c185094d 0x44c0f9849905c2 0x2b32012c4ab02ea 0xfc43bd80c30a0e)) (q (w 0x129e2848acc85c3 0x1dea2bdc1b30996 0x144a48cc3f1041e 0x132c48c82e10af6) (w 0xfc43bd80c30366 0x15ee48c8acc85c3 0x77c3f0492d8186 0x126c43282530fc3))) (q (q (w 0x24b40d589190666 0x30c2bf8b4f05c2 0xc643bf83f10ef6 0x2cfc0d9888885c3) (w 0x15ea18cc15902ba 0x30c17084610366 0xa5c225894285c3 0x1dd427285771076)) (q (w 0x23c41f8877b08c2 0x24b612c86788af7 0xfc43bd84890a19 0x16dc0e2494391e2) (w 0x8645a7851d0ce2 0x9d414a80d9043a 0x1fc261831d04f2 0x1c9c3be83f10ef6)))))) (q (q (q (q (q (w 0x15ec230845905c2 0x7dc30646718186 0xd0c24d82f30a1e 0x19dc42a88170ab6) (w 0x9640ef857d071a 0x1d7c36786b100e2 0x18361ad836f06fa 0x1832367c0d90389)) (q (w 0x250c3bf8b4f0afe 0x1dec17087270ce2 0x15ee2bd846107e2 0x18361f8837d0ef5) (w 0x19c603f86cf0815 0x7943bbc91f0eed 0x1344446819b07fa 0x19c43b882ff0ef2))) (q (q (w 0x1ac40388379137e 0xd1415a82f30ebe 0x183435880710686 0xe3442a85b7102e) (w 0x1dec061875f0afa 0x15ec170872707e2 0x1fc367460d86b6 0x1dec1b7860c8ce3)) (q (w 0x1c41c7460d87e2 0x66c1c7c1f703c2 0xfc43bd88f90cba 0x1b3e17087270af6) (w 0x126c14a82531769 0xe3c48fc513111b 0x15f442a81df0cee 0x1b3c1f8877b0336)))) (q (q (q (w 0xb84393857d10aa 0x22324a1c60d0ebe 0x1f5c3bb488d8a0e 0x1dde1a382b503c6) (w 0x7dc3bb8a4117e1 0x132c179888d0a26 0x205c367894309a2 0x15f41c6867710aa)) (q (w 0x15ec1f8877b03be 0xb84393875f0c1a 0x237405581c48d9f 0x59c0b5819f044e) (w 0x1c24038823303c6 0x86410b838f0d62 0x1d443b981f70426 0x1df41f8877b00fe))) (q (q (w 0x22a42be85b710aa 0x247c17087270c4a 0x18341f8877b0efe 0x1b3c0ef86770ef2) (w 0x2c0c12f41c58ebe 0x144c14a831d032e 0x19c413c47778a96 0x1ddc10c838f0336)) (q (w 0xfc43bd80c3038a 0x15f42db88550c1a 0xb84393875f0d9e 0x9e44f88bc0838b) (w 0xd544e789bd071f 0x71417080c3150a 0x1dec289850d039e 0x1b3e25a860d07e2))))) (q (q (q (q (w 0x7ae24c81eb06ad 0xb3c58580a1071d 0x1c242aa81eb058e 0x144c0e7857b042e) (w 0x1dec28684ef0186 0x71425a86cf07e2 0x33c1aa40a18c1a 0xb3c40789f1098a)) (q (w 0x17f453c855503d6 0x15ec06180a10ef2 0x1dec289850d038a 0x1f82050c60d07e2) (w 0xa54129849b169e 0x13943bb40cf8142 0x1dec0618511019e 0x33e30682e107e2))) (q (q (w 0x77c33b89070ab5 0x14d42b98b4e838b 0x126c0678507038a 0x2861f8877b0142) (w 0x2b3c46584e50d4d 0x25fc46040cf851e 0x7dc35888850fa6 0x1fc067829516be)) (q (w 0x152c2bd82e10e4e 0x1dec061857f0efe 0x2b720e2c0a107e2 0x6ec14a800900aa) (w 0x1c244f184e5042e 0x1dfc2a581c515a2 0x30c17080a10afe 0x19f2050c3f10ef6)))) (q (q (q (w 0x1dd428989210896 0x85c14a81970532 0xfc43bd80a10e12 0x73e4538aa2838b) (w 0xe8a170c3f10ef6 0x13940dd8ae901a6 0x9dc2b9857500aa 0x714116854504ea)) (q (w 0x2841f8877b05c2 0xbfc04c40d38186 0x14544ee87268133 0x7142a78318838b) (w 0x97c46580d90872 0x28403f829504a6 0x30c1f8877b01a6 0x5b43e741c593a2))) (q (q (w 0x8b413a819b118e 0x1454170c2130e12 0x34c3bf857f0142 0x7dc06183f10ef6) (w 0x24218cc1c50326 0x71418c838f841e 0xb820e2c3f10ef6 0x15fc0508515042e)) (q (w 0xfc43bd80d30efe 0x246439381f70186 0xc663ea857c85c3 0x5b4069877f0afe) (w 0x15fc2be43a3843a 0x16f22bdc0d30efe 0x1dec2fe875f00fe 0x9da306c1c507e2))))))))) (q (q (q (q (q (q (q (q (w 0x15ec2db860d0ce2 0xbcc1a1457b8186 0x19c603887d68c1b 0x145446383a30af5) (w 0x1a4c56640a18142 0x7c408b80888747 0x15fc03f86528af7 0x6cc0f880670efe)) (q (w 0xfc43bd81c50746 0x30c050872705c2 0x10dc52740a181a6 0x2a8405840c398a6) (w 0x235a058c87911e2 0xf5462e40d3854e 0x251408e41c58aa6 0x2514228411d8566))) (q (q (w 0xcb41a8411d823a 0xa5c0c78bc485c3 0x19bc58b432d8532 0x2fa1d1c4990a16) (w 0x15142aa43f18822 0x20ac22482f08a17 0xae431a42f18896 0x1a4e29b871c8cfb)) (q (w 0x1cca353c2e31265 0x1bc03d86bd1752 0x114c35384548d9f 0x1b3c3b5835506ae) (w 0x211a353c0670f32 0xafc1f18421140e 0x4fc09882c50ef6 0xafa367c2b50db6)))) (q (q (q (w 0x1b3e3cc86cf1056 0x281c18489770565 0x1dea184c79901b2 0xb8c184884707aa) (w 0xad4367844f07ba 0x1bc3b5835506ae 0x4c40a0813f0d7a 0xc26033835b0d4e)) (q (w 0xf562298437057d 0xafa353c421057d 0xd42367c79909c2 0x20ac17186db107e) (w 0x1e24503877b057e 0x104435386cf0dea 0x1e64229845507aa 0x1e2450383f887ab))) (q (q (w 0x114c353c4110842 0x4b419e85af10d2 0xf543b58c3310fe 0xf8c15f835b0612) (w 0x9140c78606867b 0x17342ba82970532 0x1b6c15f833d086e 0x114c3678454867b)) (q (w 0xf5419e877a87ab 0x1304299433d86b6 0x1a9c29a8571131a 0xd4423f82f30abe) (w 0x1f1c40c876b049e 0xad415c821d10d2 0x21fc33285af0b62 0xf8c12c8b310702))))) (q (q (q (q (w 0x153c3bd87a51426 0xfc21eac6db0aa2 0x134c1d885770392 0x116c25f84bb0642) (w 0x5b439981b30f56 0x95c0cd80d902de 0x206413a8277049e 0x16c43a485ab122a)) (q (w 0x87411082250b5e 0x1d6412c8665025a 0x1b6c37a87970e2e 0xafc1ea87b10afe) (w 0x4c409f81410d7a 0x2fea12bc35b0612 0x96443584c516f6 0x324c19780d909ea))) (q (q (w 0x101422785770812 0xe042d884211032 0x20b4509812d0f12 0x95c3d285530ef6) (w 0xc241ad83d50f62 0x1bd40a086bd0262 0xcf415f86db027e 0x1024247827684af)) (q (w 0x29ca184c4210aea 0xa52190c4ed099e 0xa2c2c5433d97be 0x5bc00d428b8512) (w 0xc941d8401b805a 0xf565788a92864b 0xfc63d7841b0de5 0x1b9a168c2d1097d)))) (q (q (q (w 0x2cc2247c6ed11b6 0x3b43a444bf8022 0x149c13b44cf8f12 0x15c612f829489db) (w 0x1a822e6c2250d1d 0x16041c6468f84b2 0xa645718bde8d4f 0xc740c783b48d9f)) (q (w 0xa6414b86cf1076 0x15cc26182748d9f 0x153c291852f08ca 0x1b410087d68a47) (w 0x1bb63db86dc8a5f 0x2407c8a191165 0x84c10b89888e13 0x63c12289888e4f))) (q (q (w 0x1eea399c299052e 0x1b43ef475f8622 0x1de605a89b88eef 0x1f4e14b823d0659) (w 0x197a029c0530861 0x2114598443180da 0x436315810c8fab 0x1aca103c2070d05)) (q (w 0xae44b947e19476 0x1fae3f58760901f 0x132a416c8c10d71 0x232c47e483f8366) (w 0x83414d48458316 0x130c575486b8282 0x5d425589ed0932 0xb7427e488d930a)))))) (q (q (q (q (q (w 0x4445b942d985b2 0xb7613a8279121a 0x1eec1aa852b1601 0x15dc1978aee91af) (w 0x90413b88d7166e 0x6cc19a81f3169a 0x160c303432f823e 0x235e2bf871e8c0f)) (q (w 0x22160368c031109 0x1dda483c57f0f69 0x1a24415477781ba 0x32744138c3b08a6) (w 0x26cc2ba468986de 0x24661b78c9c904f 0x13d22f0c5e11241 0x1f9a48fcaef115a))) (q (q (w 0x114461d83bd145a 0xed623c83b48fcf 0x30f232ac2ad0ca9 0xba406949438266) (w 0xba62bf894681a7 0x4324a3c9cb107d 0x32744c8410d9686 0x24de64e893692e7)) (q (w 0x1a24bbc8611601 0x11bc0c2406986de 0x33e0ae80ce830b 0xffa3f4c5810fd1) (w 0x82c01243ff8b06 0x25fe09f8c34804b 0x280a4a4c47b1291 0x4e406049918366)))) (q (q (q (w 0x109621287048183 0x1a4a382c5830fc9 0x5744ec46938afe 0x13b627685328fcb) (w 0x1f5615c806f0fa9 0x2da3e8c49d0fa1 0x148e13b85750a46 0x11024d1c13f08a1)) (q (w 0x73444749b980e2 0x95e2c18256937b 0x1af24dfc5831585 0x2a1c4be49cb8b06) (w 0x210452e83750766 0x15fc3c643759876 0x27462bf86c0939f 0x1d324ecc06f001d))) (q (q (w 0x15fc16949dd8afe 0x279e43089f885a7 0x1acc3c483650f09 0x313c14c47718ee2) (w 0x1bd2417c82f085e 0x160c3a449ed8b06 0x27e60a08a4c93ef 0x4aa501c90d0d05)) (q (w 0x1cea4b6c3f712da 0x1cf2502c76101da 0x22224bdcb8912f6 0x30640954a19835a) (w 0x24044473d8e7a 0x8d42ee4a1b800a 0x185a50ec251049e 0x20d439d46178756))))) (q (q (q (q (w 0x12e41fa83429447 0x288e511876087eb 0x7d2103c20b040d 0xed426846378c6e) (w 0x96c12e43b58992 0x213a12dc3e507ce 0xe8a12ec5e7056a 0x1ed2427c4c703ce)) (q (w 0x18ac20a4a2596d2 0x320c49a43bb8776 0x260220ac2c511d2 0x24e41b8837706fa) (w 0x1a32474c9ab164a 0x1b44e54981870e 0x28ae2a88b489357 0x2b12516c2ff0685))) (q (q (w 0x1de413a4a2f89aa 0x2e2460c477984f2 0x1aec09a86f2946f 0x224e44981289487) (w 0x1bc22082570d21 0x293625b838c948b 0x272c35588350d65 0x2dea522ca4d148a)) (q (w 0x29362d8881913de 0x19a633489051529 0x242482c45d0d35 0x2a8413c466f8cde) (w 0x294e0a0821a94a3 0x115252fc06f024d 0x168a530cb0d162e 0xc406282c10b76)))) (q (q (q (w 0x35406b83af046e 0x284c2d880ad0b4a 0x35a062c3e3025a 0x3142d880130b4a) (w 0x9641f18665025a 0x31632a89388027 0x121a11bca7d0901 0x17fa15ec2bd02de)) (q (w 0x168e1c38a3b0c46 0xcb22ffc2590d85 0x195613b8279045a 0x28a63488a290c25) (w 0x298e2108647089d 0x61e0c3817f0905 0x120e3a3845b0e89 0xaca532c1a30fdd))) (q (q (w 0x1342173ca6d05ce 0x205c1a34a6988ce 0x27fe4ff834294db 0xe5c59c84270fc5) (w 0x2792213c2a918d6 0x20323f1c371027a 0x12be25784b105d6 0x1e043cd8b5d0ee5)) (q (w 0x1b023b9c47308da 0x1eb2333c6b30cce 0x1e063d387b51872 0x492538c9c10795) (w 0x1bc2041c0030106 0x77c33b8b6f0aa6 0xf8c37585370b06 0x4962ff866d0d86))))))) (q (q (q (q (q (q (w 0xfda2ffc94709f1 0x173c5d843f78c46 0x188e0d187fd0fde 0x16e42e783fd02c5) (w 0x7ec0ff858b02a6 0x58e0d18b110c46 0x24422e0c6e30b81 0x14ec4824623870e)) (q (w 0xbfc2c689790c72 0xae4050453b8602 0x1bae0b284388dc7 0x23a2482c9bd113d) (w 0x52425d48e9827a 0x96431e4911828a 0x3041d780d48c7b 0xd44260849881ab))) (q (q (w 0xacc25482c70cd6 0x6cc2ff43af90b2 0x7d4033809e8bff 0x21663da858102ee) (w 0x227424a89a51185 0x13c02b86330b26 0x21642ce81510dee 0x27c413c85cb01b2)) (q (w 0x1ed42c0811f16aa 0x17fc47881b30f62 0x9e40cd88c0892b 0x2d439a859d8402) (w 0x1992319c1310d7e 0x1c9c098885993de 0x8ac10e86330f62 0x18ce39a86bf00da)))) (q (q (q (w 0x1c9c14d82530cc9 0x44036859d0f62 0x87439a86bf0c66 0x25422cec22b016a) (w 0x1676115859d0282 0x199403681410d7d 0xa5c12c86338262 0x8c411e821d0e6a)) (q (w 0x29622cec6dd0b3a 0x1c9e38685b11032 0x23022c8c1350b21 0x1f14348489d8402) (w 0x160c3e2c0110b3a 0x85c2f048c38f62 0x28f443c894e928f 0x2a8410c844b1056))) (q (q (w 0x293c27280c30246 0xf845438b5b1172 0x241c13b854b121e 0x1e742ce88c30f8a) (w 0x1eb418280468187 0x7dc0fc88b9129a 0x59c2b681e111a6 0x87c21c883302d6)) (q (w 0x1b42d785b30446 0x27ec07686f70c66 0x50409f82590d7e 0x1d6c38d86890dba) (w 0x1e2c3a5879d0f36 0xec22cec9070022 0xa0c2fc81e502ce 0x2454419841904fe))))) (q (q (q (q (w 0x16bc2d9858712f6 0x38c0d1854100f6 0x13ec008871b0dee 0x1ccc2ba427f8f16) (w 0x4fc43d84370507 0x1db42bf827e8763 0x1d2c48383b10b3a 0x12243928a2084ff)) (q (w 0x1eb42728c5b11e2 0x241c39a879d04fe 0x160c3d8427f8186 0x211a13fc27f0763) (w 0x4441a40138026 0x30c3a5827f0833 0x1f9c4b4427f8f16 0x2afa2a0c79d0842))) (q (q (w 0x9fc0088541120e 0x4543bb45418e6a 0x4565d785b31066 0xbe41f180d5130d) (w 0x231c4a688d3008e 0x5b40b581d70492 0x16942d780dd0e36 0x88c5d785b11086)) (q (w 0x4540fc81fd043e 0x18f43ad879b0022 0x1bdc00880dd0e4e 0x50409f86bf0dde) (w 0x1cd419d86dd0a82 0x262208ac0c30e96 0x12ac254854b1616 0x5b45ba89070f4e)))) (q (q (q (w 0x111c0f281f70f62 0x1eb42be81a30ffa 0x124447841d780da 0x178c58987c314f6) (w 0x926188836f1392 0x78c2b682590cc9 0x1e6c3ad8201088e 0x1b409685b31066)) (q (w 0x9243d842f98022 0x16dc41981d705f2 0x1cd4036812d0b66 0x1db400880c30e96) (w 0x75e046827f022a 0x10b409d8c0f0505 0x1ed455481628493 0x37407286f70492))) (q (q (w 0x1a44419864f103a 0x1ec42c1867f0cf6 0x443cd875b0e36 0x195a124c7ad0346) (w 0xa0e33f86530c9e 0xbe648384210a3d 0x31ac09d8a390491 0x1edc06c80670dee)) (q (w 0x443ce8129025a 0x75c35f82f9012a 0x9fc061874b0e6a 0x30e36e81150eda) (w 0x114a030c0611019 0x39c34841159176 0xd6426383a283af 0xb3c0bb89eb114a)))))) (q (q (q (q (q (w 0x2b8a0bbc0851072 0x6cc57389e305ba 0x1a44132824c8493 0xd32132c57d0bd2) (w 0x9fe25581750416 0x170a17cc99b0db9 0xd361c881710b7e 0x1bb21d1c49315f1)) (q (w 0x1bdc483857d0b6e 0x17c0d4442d8e96 0x9bc1fc81c10072 0x16ac40e8869021e) (w 0x17e1f183cc8073 0x10b2087c1b31325 0x24fc22a41a9827e 0x158c48386268383))) (q (q (w 0x15062da876c84df 0x19c3be87050025 0x11540e08b2507ba 0x2b6403186fd06d6) (w 0x1b7412185410676 0x172c12987b11312 0x1bdc102820f0412 0xa1c14c82971752)) (q (w 0x30c3ce81a904de 0x4e2b1890704c2 0x9be2b189070d21 0x262414786eb1679) (w 0x219445c82530502 0x152c061820f0f3a 0x9be13787b504c2 0x189a2b1c79d1171)))) (q (q (q (w 0x1ec42c1825904ca 0x140a132c6dd04de 0x165c3db426f9696 0x161e0d588ac8adb) (w 0x287219fc389067d 0xec03581f302ca 0x30c3ad865300ce 0x1d2a2cec6251032)) (q (w 0x30c0cd81b30026 0xd6402c88aa8027 0x7cc234835680b3 0x6922dfc51308d3) (w 0x2404573802313d2 0xb1c50441a590c6 0x18ce23e88c68bc7 0x195e31983c712b9))) (q (q (w 0x1e741e481a912a9 0xf2632b82ad054e 0x216c00989c309f1 0x1ed4061801101da) (w 0x1334076801289f3 0x1d2c00884f900a6 0x11542ef83ef0f6a 0xe433d40538352)) (q (w 0x75437b8a25050e 0xfbc3da80110186 0xbcc21540398676 0xb8c5ed83510b5e) (w 0x104431586fd0382 0x443ce803900c6 0x90c2e5820d0a82 0x4c56989890532))))) (q (q (q (q (w 0x1ed42c180c30022 0x1d2c0d48297114e 0x1ec41e48053096a 0x93a009c74b01da) (w 0x88c25283cb069a 0x27042f4853d0576 0x19e431a8613100e 0x1db412c838d0afa)) (q (w 0x1e741ee82e70dba 0x18cc23e80c303aa 0x2af201cc78b0b06 0x14fc34585a90406) (w 0x21742b586510a7a 0xa1c3df867b112e 0xb5c1bd86f70d7e 0x10444a284230eda))) (q (q (w 0xe42288455124a 0x1c6c0d480130f16 0xf243a5879d0eb6 0x4e3da87b10b06) (w 0x1ec42c184190e95 0x1bdc06e87188073 0x14e2c18011027e 0x1e7402989751015)) (q (w 0x10842c1874b0022 0x18cc00980390f16 0x27c430140138f62 0x2b9c248872f0073) (w 0xe2029c0c30366 0x6cc0bb8053062a 0x23aa01cc0c30026 0x15c120890d12d2)))) (q (q (q (w 0x6cc396827513c6 0xe601c80130186 0x180c4b4843714a1 0x27c40278241121a) (w 0x6cc396827513c6 0x2b9c24987ed0186 0x125400980c30072 0x30a009c0c30026)) (q (w 0xe8c0f74039935e 0xe601c801280a7 0xe43ce88b90859 0x4c061820f0026) (w 0x15e40a86fc8073 0x6b40294177821a 0xab41df837d00c6 0x5dc52e845308a2))) (q (q (w 0xe400980c30f3a 0x4fc00980c3041e 0x6ac42240138072 0x30c3ce80dd0e96) (w 0x226437b403981b2 0x12fc03381f10072 0x93c21c85e70b2e 0x440b2829504a6)) (q (w 0x5c201cc6330186 0x6401785db0b8a 0xf3406b86bf0452 0x261c1f18141015a) (w 0x98436e82330532 0x440ea81bd1312 0x1440f7801308fa 0x93412788430b4a)))))))) (q (q (q (q (q (q (w 0x19c25f85b11032 0x30c319803903e6 0x1ec2017c295114e 0xf342c182b5111a) (w 0x4436e83e30ca6 0x19c25f85b11086 0x18cc061803903e6 0xa54129802e8073)) (q (w 0x160c329402f8072 0x83c3d8801100ce 0x10e201cc02f0186 0x4406e826511fe) (w 0x4fc37b8b9f0186 0x160c51440398072 0x1ec400880390e96 0x2e7c061802f041e))) (q (q (w 0x17a418684988073 0x160c31a857d056a 0xe436e8a6107c6 0x1ec410484610c66) (w 0x4c01780c3041e 0x25dc3da4013973e 0x14ac10787b10a42 0xd6c3d680c303ee)) (q (w 0x1a4406e859c805f 0x297c3c540398022 0xedc1b7897d0eda 0x2734122854d09ea) (w 0xa542bb85870aea 0xd6c3d680110186 0x102c08b80fc80a7 0xd0c3c582f3125e)))) (q (q (q (w 0x44061806f024e 0x1d2c3db85b31026 0xec207ec6f70dba 0x14c07e876d06de) (w 0x1bdc35f8039120e 0x4fc0a0844b089a 0xa64017835b0f5a 0x444b8402f805e)) (q (w 0x241c1ca836080a7 0x50437b86bf0072 0x1e740868453027e 0xbc061820f0026) (w 0x113c41584f681fb 0x144444f81cd01fa 0x30c3ce820f0a26 0xbe207ec02f0026))) (q (q (w 0x1ed43c586a70b2e 0x1c8441589450dee 0x1ec4017879d089e 0x14c1aa411781fa) (w 0x196c5d4839b16ca 0x24cc3da890703be 0x30c3ce882b0892 0x3f43d8802f0f5a)) (q (w 0x7dc3c04053822e 0x241c0ef80390cb6 0x45e07e87b10026 0x37c3a583090f15) (w 0x4434880d901ba 0x1bdc08b8583035b 0x1ec40a0813f0d7e 0xbc029845301fa))))) (q (q (q (q (w 0x17844828b3e805f 0xa9c4a9820f0cc2 0xe437b40538552 0x1154200813f0d7e) (w 0x1e9c12c870507ba 0x1e040fb802f0026 0x14c3d881df0cb6 0xbc36e80c30026)) (q (w 0x2d2c34a40398f3a 0x14c3d8803906b6 0x4c061879d0f6a 0x185a01cc02f0f5a) (w 0xd7421e869f01c2 0x1084225878b0aae 0x226437b85770822 0x13f40fb84d309ae))) (q (q (w 0x1ec43b68b4b04de 0x1e6c1ad837906d6 0xb5c3d680130f4e 0x205c0ef865b005e) (w 0x14e01c838d0c5e 0x108437b899b0f15 0x1bda070c6dd086e 0xe4229813f035a)) (q (w 0x16dc01c80e100a6 0x6c46840398afa 0xad416280670efa 0xc1417d83510f76) (w 0x263c1fc876d05e6 0x16bc2d8889310d2 0x50435f899b01be 0x1e9c008879b0e36)))) (q (q (q (w 0x225200dc2d70026 0x160c3d88053841e 0x207a070c0c308aa 0xfac171877d0cb2) (w 0x16c4227884307ba 0xfbc00d899b0822 0x4fc37b87ad0026 0x155200dc2a70dba)) (q (w 0x1e2c210844f07d6 0x241c00980e10036 0x3861bc83b08037 0x6e01c802f0036) (w 0xe3432d881713fd 0xd6c00988f103be 0xdac3b683790f62 0x4c3d3849d01c2))) (q (q (w 0x1db403783790f62 0xbe1bd86bf06d6 0x23c406185ff0351 0xbc00d40398026) (w 0x38610e8604805f 0x4c47882490185 0x1a4207ec01b0072 0x1bdc06e85830022)) (q (w 0x1ec407e874b027e 0x2c141ab894e81fb 0x202452a81e905ca 0x45e154865d11f2) (w 0xa9c10789471111 0x45c0d481b30552 0x4c478879d01fa 0x3f601780c30036)))))) (q (q (q (q (w 0x3f406180531029 0x6b612c870480a7 0x1ec422a86dd07ba 0x1e9c01780fd00a6) (w 0x17fc216402f8026 0x1e74228882b0dfa 0x13ec061801311e2 0x1bdc3db874a80a7)) (q (w 0xe409f82490dba 0x4c47880c300a6 0x16dc27d802f0036 0x160c382857d07ba) (w 0x1c32009c0130f4e 0x1bdc35f82610b3a 0x4fc0a081a90dba 0x16dc061820f0022))) (q (q (w 0x30c10782990afa 0x30c10785628023 0xbc4838010805f 0x2e7c00d80130f62) (w 0x4e283889e8023 0x4ba00dc137116d 0xf042a4402f81da 0xe61b789271292)) (q (w 0x14e08381050be9 0x11636686d50089 0x1884415891d05b1 0x196c3ec86df046e) (w 0x77c33f85370a72 0x1b4c2c1849d0d52 0xc7c1f583dd078e 0x30e00886d51272)))) (q (q (w 0x12ec11c81bf093d 0x1a1c32785590ad2 0x77c33f83ad0cee 0x15fc33686930d36) (w 0x24dc36f84d30a6e 0x1b5436586c506d2 0x3f636b845b063e 0x116c07e80c30db5)) (w 0xf7436b85510022 0x1b34081893907d6 0x154c36c83e90daa 0x3f62a780108187))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10552573523844911292448),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(8,1982578),(9,8892398124748231794858),(13,157235464577041),(14,8560262142083443318919),(16,73450877644756344293146824),(18,72846304045474638944657577),(19,113260502573071),(23,157236270161934),(25,596757224603021240072737521798),(26,8597119583838905966732),(28,9039994599734159016143),(30,3367548648892260790728930442054176270729756678),(34,8670947113974087925784),(35,126033247002113479417102347),(38,586846450401634976841080094856),(40,96768768655499),(41,14020088509196813967387),(43,8892357585753576046749),(44,8634058125027579355278),(47,188022327394329),(48,1085481873298555040),(49,66498447125093785481150608),(52,8892389114799527223503),(63,14362001441),(65,1035941726299480203),(72,1425454),(74,2351232),(75,113255671062606),(76,4722852930459380867114),(78,435806883542358030672054009992),(79,8590147598),(80,1753174),(81,96218677321870),(82,767553049937662097064248860715),(83,66801232157986431163744398),(87,70730683838633239379574991),(88,23112693358535177049150766490489973722223033417872),(89,98416425255046),(91,9003105606939358675099),(95,3166841946425577600608726120151796729356886022),(96,3122240455364267479428002563906189049081307153),(97,1053961624245354520),(98,8892389116999087366359),(100,1139544311690043599),(103,9335137971623983227054),(104,1753239),(105,1053970420540760265),(106,25577393810343913037974723889035387715841069096977),(112,1058448728514576435),(116,9335079442419335536794),(126,1892466),(128,119859250954395),(129,125358554357967),(132,1139544862251368625),(134,132505983983792),(135,1103511113872875695),(137,1085494517749383337),(138,132505111232672),(139,42041744306580179925014370971609850017),(142,70730573149155000059494560),(143,12550791341),(145,1139543212178473120),(146,702630269064978460),(147,32342123342444148608442382),(148,19193397274),(149,157232310468622),(150,19193397262),(151,19193348110),(165,8412526042313250930856),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,14905419600110310195234),(170,99515601338502),(177,270908146740281344097336323645859752025176091763425298),(184,10847144907794660253702),(185,792729753027199111),(187,8892357585750891692189),(188,95668787273862),(189,126455112851590),(193,34714767393885933500583382057903757640672481845282),(194,277330306866150144393750085666),(195,1612345298024603689),(200,1053957225595887754),(207,2170465435547780508135207559380998),(210,596758131813975853199575613615),(211,163425616307353245215308726278),(214,62129319903257),(218,1058470171944280203),(220,76473450479738993033724076),(221,1053937981860438154),(222,1053944578930204810),(224,8412710707492306550926),(226,72846414689911934054695119),(229,1417387),(231,1974445),(232,5132029055486136968685132136964300),(235,70374851346451),(239,3383424),(245,70126220951338424833982641),(259,8892357563211104788655),(279,14020088509202183315548),(280,133052988022930),(287,132506722107567),(292,76473487395750089076465839),(299,16107184209),(301,247614909260764848597254815769),(302,170987413504087),(305,11585037196439035723823),(307,91276150149420264703877134),(318,8670987648018593210524),(319,8892371099300633370793),(320,9335137971074227364009),(321,62871780148527365951406112),(322,262474119626695491017844785186),(325,117270416639030957860732957),(327,139104060121269),(338,139104530170037),(350,1612345298024849415),(351,16913399937),(352,12027736546106405347334),(353,12027736550504451858438),(360,576519582752784426),(361,9298140883638945275931),(366,9334966834837874622625),(367,8633913992795529773222),(368,995409880751382726),(371,8670996655769617293516),(372,13872514556610761654297),(374,23018602510),(376,76473118406817720896331912),(378,1507377),(387,235851083300934),(388,139102919286938),(389,72846414644858892733243558),(391,1090000317138518221),(395,65894058065304362475282464),(396,8590344230),(398,133053457834154),(400,76473524266702093262626986),(402,307042983687451524422865059874),(405,8707921672962785812686),(406,125356406562976),(407,5132043909859139112140333930299534),(408,8412701699742960402574),(409,9298244509318241452204),(410,1139544862251368620),(411,414381199000559630),(412,1819518574713471015),(414,1080965077786804368),(415,856757880895007686586643202067),(416,1504246261309063238),(417,1504246261309063182),(418,1504246261309030414),(419,1504245711217672206),(420,1876025),(421,414381199000559648),(433,139104530301109),(434,100949475365900790123339790),(438,9298244509316563935374),(442,76473450412181152413106336),(443,125358554357905),(454,3506304),(455,16174686254),(456,12470512453668838203410),(460,1085492866602901675),(464,4722848400468722704410),(466,599233709255209296722970951818),(467,133055739748507),(471,4888642616122395453820420647895206),(474,1058470170803470504),(477,8892375604000712237256),(481,29058596902),(485,188022394642514),(486,188022394642502),(487,188022327492678),(488,1441937),(490,9335142504363957100716),(496,1053945129088696492),(504,9298212941231439978587),(506,32644945174223510810738702),(507,1544785255830536218),(508,1558296054712582170),(509,1558295504352788506),(510,576517380306714638),(511,62129319837744),(512,14497161361),(513,109412398870107956041179215),(518,9335137995816125046960),(522,72846193315469501341966475),(530,5132014196578223907839825143922702),(531,4929207434422672393067064959549575),(532,9335079442422691348680),(536,216198623187435537),(540,30788875976730),(541,4243192539750364536882),(542,12765628834750780792858),(543,1139543212648112304),(544,12322888959833724805134),(545,1292565532004139034),(546,131955220815950),(547,1360149213027319825),(558,194620672491619),(559,194621209395299),(560,16242262243),(561,128655411265710),(562,15705358563),(563,1859799),(564,8597119600882410184846),(568,131957099864170),(577,8634112156672665083962),(578,3357699279667662684189),(583,104580127014836859749089308),(587,70126184012814280738275495),(592,196819494387753),(595,8892398111551206580394),(598,131956026122330),(599,1049465170907431072),(600,128108541313192),(601,9335133493866100367531),(603,131956831428710),(615,1080983769819512859),(624,1139536064883138775),(625,120410483171473),(628,1085496717980688557),(629,131957033337009),(630,8966135548799899549850),(633,8412701705241391390923),(634,1080994218401956012),(635,1135037413930541228),(645,1139545411335930037),(651,113260167282721),(653,856730677555863171585989828686),(655,14765645969),(657,1139544862452310194),(658,16443400372),(660,102816082509963),(661,130307833077937),(663,576522881622990865),(669,95792390568091402064855578647472985836203183930753030),(677,139104463233197),(678,134706416484532),(686,72544035255673987132678186),(690,1035907082286850064),(694,235849203818521),(696,12081037480),(701,62266173752290751940788358),(702,3539072),(706,14351864145614343323654),(707,133053457752237),(708,14499438098204019736582),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,1288055333897584657),(713,1058442130840731787),(714,128655411232819),(715,3514655),(716,3547451),(717,1914056233065988110),(719,14647165183078376472610),(720,3481873),(721,34760011924706101771591709),(722,3449113),(723,3514649),(725,3416349),(726,3514653),(730,576504185160417297),(731,3547423),(732,3187043),(733,3187015),(734,157235464757280),(735,8892267506061763010702),(736,981900729794314396),(740,3318087),(742,576523978181787674),(743,14942159963120948363279),(746,842269349062525062),(748,316946806048744545341571121166),(750,282270278373146871828672757766),(752,8892357580804968546473),(753,1085494517682487497),(756,3547447),(757,170436114309167),(758,576493741612089370),(759,131953073586320),(760,1396143375430017039),(762,1711436585595797564),(764,109411771653779054783848495),(765,1035926881885814886),(766,132506722099345),(767,9298240006267967332527),(768,14942313105852063088706),(771,1080962878159519873),(773,810742502202245148),(774,1504313881341321230),(776,1080990361922691111),(777,8590393394),(780,1053941280395296874),(781,837748700830187535),(782,414381198463688736),(783,12507189738243388162054),(784,1612350795918622790),(785,4243161012903638163512),(786,3440768),(787,576493741612023834),(791,3514715),(794,70374650470470),(795,7637758287067730985106),(798,355810211635920921),(799,3449191),(800,8634058128876541436064),(801,3800470680332000682031),(802,38884584340976431366338049667162701838),(803,1058471271456252119),(804,139104597442794),(805,2973999),(806,576511335945879578),(807,3481963),(809,8590196750),(810,1094500066327265434),(812,8634058125577939419334),(815,216198623187435534),(816,9298244509318241714380),(817,76171219020333936612565192),(818,30789681283086),(819,916151799441246122774821748752),(820,126039851738181534543962171),(821,1085497268072218825),(822,68727194976312),(823,128104447197230),(824,4722830397065195282449),(825,157234122457117),(826,8590344217),(828,70376529526840),(829,3408000),(830,576517383058546767),(831,3473536),(833,1026919683100868776),(834,391843957262516250),(836,139104395845792),(838,576524529816977433),(839,9664143376),(840,8590196762),(841,68727195140188),(842,563012083009781840),(843,70374046040081),(844,4722884455657577693222),(845,576524531696156754),(846,1089991520709894349),(852,63779258556504),(871,76473487395746238168301712),(881,117654657032263),(882,15089733922307694616582),(893,122407096840666035289022479),(894,125359158263965),(896,837768498281513018),(898,62129319903288),(899,211692274780995598),(900,1053962723153895571),(902,157232109142041),(905,916151800327122249307646722098),(906,12765709907790410670109),(910,576529479565672540),(911,1135006073687965820),(914,16980476117),(915,27489737064473),(916,120409073991837),(917,1049465718582927530),(918,129205167055002),(920,981904030141407378),(923,1035924132972314758),(926,10552519497145680920590),(943,1058466322848489614),(952,6774919088359793276237139554197518),(953,1666464917665529957),(955,17833426938439130822189073),(956,981887534513750159),(976,68727195009084),(987,157234122432537),(988,8929215044004330766538),(990,1067470773659738312),(992,157236270161952),(993,783720353071489158),(995,3449209),(996,129207314825421),(997,2596457944502815885657300934148130),(998,1035947773545725979),(999,576487143736950822),(1000,4722875446258225692697),(1001,125356339454112),(1002,3800421137437027467281),(1003,576517380373864462),(1004,3481959),(1005,576523978249035802),(1006,492747810991224017340240771176099479879714),(1007,1771099123350495248398),(1008,103371201006048505968123920),(1009,117111881179281),(1010,1139543759182569645),(1011,76473598085217881895428256),(1012,563013732679901276),(1013,846820508149536170097108516951),(1015,1360143715536330794),(1016,1288149352678916128),(1017,10552519497144875737120),(1018,896312544523829383),(1019,932341891634348167),(1020,10552573540341209940000),(1021,22952984643),(1022,11142315338119512449038),(1023,1094477525801844870),(1024,113812742217870),(1025,16174546990),(1026,72846340956976084891861126),(1027,70375724220472),(1030,132505648357536),(1031,12618090917005437362255),(1032,7600896313669523464224),(1033,3481935),(1034,132505648308384),(1035,3514703),(1036,3449143),(1037,28253143065),(1038,3416379),(1040,9298248983227028275317),(1041,594245071879327059109264850984),(1042,1026942225773895887),(1043,1139531666568167624),(1044,1040449725382910154),(1045,139103523545288),(1046,69518547749527959321788448),(1047,76473487395749536233529504),(1048,936862535436583047),(1049,3481903),(1050,70374851567648),(1051,576510782230208526),(1053,139104463192249),(1054,170979964411974),(1055,1062978719843836079),(1056,16980418780),(1057,3449175),(1058,68915671633577930871070874),(1060,96768432914478),(1061,11812470841),(1062,2547999),(1063,4766938248330156740082952647827598),(1064,12349341745),(1065,396364601467797554),(1066,3547439),(1067,132505916383377),(1068,96760378949646),(1069,11745468576),(1071,14315123807345938333762),(1072,2072805),(1073,1058448728581857446),(1074,16174743727),(1075,62266173752288552179286150),(1076,3416411),(1077,12349464721),(1078,968388282987126926),(1079,1135022013384884302),(1080,1139543211708653646),(1081,360331405596819473),(1082,16174653600),(1083,96768164479022),(1086,124807925784691),(1087,396364600662294542),(1088,837758051780018314),(1089,4746623651378161906564458566909966),(1090,963849491067559951),(1091,4722884447410435317786),(1092,1035924683063902376),(1093,64685131804301781553643534),(1095,1085497268004847784),(1096,1035930179346415643),(1097,414381199000338458),(1098,132505715417264),(1101,139104463184045),(1102,508932599234953233),(1103,1049465168827113642),(1104,131957033582769),(1105,216198623455870990),(1106,1040445877024571527),(1107,1515693),(1108,3449203),(1109,8634058125027579117706),(1110,133053457735850),(1111,76171219020309195453202601),(1112,968388282986643591),(1113,8634062630277010899082),(1114,1035947767102824487),(1115,157235464634385),(1116,1139543212648333488),(1118,12549775403),(1119,1504246261309030447),(1120,216198623455870993),(1122,1135037413930401964),(1124,932341341542989959),(1125,102816753819802),(1126,12765664862997775466522),(1127,225205822710661134),(1129,16616688715103144019930474951534026758),(1130,1630414672786972770),(1131,1135006073687965825),(1132,20804059161),(1133,1558296054712582203),(1134,1666400589322010674),(1135,8633913992245169733770),(1136,132506722107441),(1137,157239760052256),(1138,16174743721),(1139,170431214977071),(1140,125358755258513),(1142,166581850751046),(1143,702640709861343247),(1144,16242229475),(1145,129207784136843),(1146,1058466322848465038),(1147,8412526041763293757582),(1149,626470808524551736640463814860),(1150,1026919682631098536),(1152,1058448728581857422),(1153,13825065017),(1156,1666395090623021115),(1157,134706416525492),(1159,16980517069),(1160,199018853261347),(1161,68916815340722098231640220),(1162,3416427),(1163,34760602292582298973306927),(1164,16175112399),(1165,76473450457222096489210064),(1166,16980344941),(1167,8929305125893824938171),(1168,1085495068847669424),(1169,1135020363647705166),(1171,132505916866767),(1172,170432020308006),(1173,1080943082922696719),(1174,70376529526809),(1175,120960977551507),(1176,1058466323049701515),(1177,1026942225639629000),(1178,1085485721589465289),(1179,1085497268005109960),(1180,125358889951436),(1181,73148646005183659518574764),(1182,132506990534832),(1184,2535581007851665260734022372622370),(1185,1288077326143430681),(1186,125359158419656),(1189,20334444582),(1190,247607957310045204831870730246),(1191,626470808782878218963620839585),(1192,1474720),(1193,132506453704913),(1195,14362976416),(1196,14765596832),(1197,139104060383445),(1199,170427658133545),(1200,73148055709376048048259207),(1201,977398780709625990),(1202,1058466322915647686),(1203,1441825),(1204,16980541659),(1205,157236001505306),(1206,3394610782210772647950),(1207,14765629585),(1208,9597616160),(1209,9298244509318241820880),(1210,10402922528),(1212,2028466290842674116885172300431366),(1214,8634067138824709456076),(1215,139104462733469),(1216,4722888963654446407705),(1217,8670992143371883397274),(1218,132506990731433),(1221,157235464757274),(1222,9003065076741266096306),(1223,12765628834750780792861),(1224,76473487395723697643184299),(1225,134702725243050),(1226,10552240250873872384028),(1227,10470162465),(1228,262466865186225991416331452422),(1229,157236269916185),(1230,130305953980587),(1231,990911229396156576),(1232,4243161012903637942286),(1233,14765719709),(1235,133603213615274),(1236,2744448),(1237,1080943084063547407),(1238,1085497266461343889),(1239,132506923262127),(1240,96768365953161),(1241,134704738779336),(1242,71032730812578761746538634),(1243,14496276561),(1244,100949106358957873603928081),(1245,11611144337),(1247,1080966175620341787),(1248,3514711),(1250,139104597344456),(1251,133603213394067),(1252,1085496717511090311),(1253,131951060066320),(1254,15906570445),(1255,138553095888986),(1256,138548129832976),(1257,16174620832),(1258,1139543758712709291),(1259,1187889),(1260,6641602578039987363855),(1261,15637995688),(1262,138550948405306),(1263,10551893426970166534161),(1264,1310777),(1265,133053457793194),(1266,14295892128),(1267,1139513522142937256),(1269,1040445325121503367),(1270,131951865372700),(1271,1441849),(1272,12550750355),(1273,990912328639324365),(1274,1310769),(1275,131953878638650),(1276,16174743697),(1278,968388282986668167),(1280,9335142504363957051564),(1281,9335079442970366541992),(1282,981897980947316763),(1283,1080983767806246939),(1285,134706416214162),(1286,76171182131347190535807180),(1287,599233709292125307270466224332),(1288,792729753094414482),(1289,391858249235832846),(1290,76473450479738995181469900),(1291,626470808782878213465190285513),(1292,8671005639326553186472),(1293,113259563843727),(1295,1288077323928805393),(1296,9335137998015416795348),(1297,8043708259923774783520),(1299,1558314196654506013),(1301,1139540462526955700),(1302,12322906976431257542670),(1303,13577366650333239771216),(1304,1026942225639727261),(1305,1026942225639661710),(1306,73753441181594520896553131),(1307,119859250954267),(1308,16174547089),(1309,1540294300586934359),(1310,132506990485703),(1311,132506990485680),(1312,132506722107537),(1313,1053928084376207393),(1314,582618912305818492874783244900638161895450),(1315,1085492869287567520),(1316,222108463186019),(1317,1085496717980950733),(1318,157791730688059),(1319,139104396075228),(1320,981887534513750151),(1321,8855234388183685071009),(1322,1139543212648243401),(1323,1085497267132694729),(1325,32644945066125572801159182),(1326,1085492869287542944),(1328,131957033074848),(1329,9335110972568489353424),(1330,11142315362309506465839),(1331,1135039612953878729),(1332,129207046324394),(1333,8486479672687237652682),(1334,1932087675817869326),(1335,32644945066119525420056590),(1336,235851150450770),(1343,13872528067960540389415),(1345,1094495119531794579),(1350,414381198463688718),(1353,9335142504363957059756),(1355,14698545309),(1360,119857237680263),(1361,16174743725),(1365,8412710711890353062045),(1367,1049465171377447046),(1369,13651113095330943262770),(1370,129207784546474),(1371,113259361722383),(1375,70374046162976),(1376,927843788289327131),(1377,1080966175620202523),(1379,1103507265045233832),(1380,1026919682966675591),(1381,8412526043962652614802),(1382,102816149790890),(1383,102816753819818),(1384,139104463192244),(1385,101716571013289),(1386,13208332681419566997542),(1387,126456253702278),(1388,112710680551572),(1389,1067478470576758987),(1391,1135040156668960784),(1392,76473561182699992212930731),(1393,9335133468024087371936),(1394,102816485294240),(1395,1058470170803527855),(1396,9003105611336935686322),(1397,1053969871657287846),(1398,1135026966354985116),(1400,1139542662825058485),(1401,623994626140594960057253593254),(1402,133603213615258),(1403,96768768532615),(1404,1085496717980590253),(1405,1053944579802652841),(1407,9298240005716868702286),(1410,1085492869287575764),(1411,139104597450987),(1415,131957033476281),(1417,1058466322915647630),(1418,102260554784826),(1419,131957033410728),(1420,76473487395750088606646416),(1421,132505177284623),(1422,4746653365566915461945481910894726),(1424,1026941122302419098),(1425,8412706208841018761376),(1426,1026938926500774048),(1427,68916594078870756385980584),(1428,1053939631262097546),(1432,157236001505294),(1433,15235178663),(1434,1441965),(1437,13208386729564038815782),(1438,8744810635517526139046),(1439,76171219020333934464827560),(1440,96768767614991),(1441,16175112368),(1443,1135033558256984169),(1446,1026919682966675598),(1448,13355924648408021327914),(1449,1035945026109628550),(1450,129205167063215),(1451,981870491076845706),(1452,16980476123),(1457,124806650757288),(1459,120409074057373),(1461,981896331747737756),(1462,76473450457222096489210063),(1464,1540294300586926105),(1465,995407130629849244),(1466,132506722099376),(1467,132506990534825),(1468,8080516174183870578843),(1469,170432020308024),(1470,8375664084311025746090),(1472,15502852120),(1474,20805214246),(1475,1035941169227751463),(1478,8486484121854260568154),(1480,98967925956720),(1481,170436853055526),(1482,70729023428980979902242951),(1484,579425458483167335003517681831),(1485,15704342585),(1486,15435874361),(1488,1085495067438088337),(1490,170428262039571),(1491,391843957262516238),(1492,11745362065),(1495,1288061931168702478),(1502,1914089222441812010),(1503,1058466873409659027),(1505,1058466322915647623),(1507,132506990280849),(1510,118761148645521),(1511,1026939473034977425),(1512,13208386729564038815791),(1513,16174669984),(1515,1139544862251368629),(1516,990891434562527386),(1518,544755279328478220417351524496),(1519,1080963428250927248),(1520,139102986379445),(1521,1035948325181448397),(1522,132503299317935),(1523,927843781712404495),(1525,1026941675816779983),(1529,139102986346672),(1530,1693417239149862968),(1531,837755302261776400),(1532,72542412068313880431288347),(1534,981883686357368922),(1535,1139543212648358057),(1538,837748699420811279),(1539,16980336749),(1541,16174522513),(1542,34759975017706603029987345),(1545,9298212957725321977899),(1546,1135039612953878697),(1547,8855504605810728960144),(1551,8670987639219748421766),(1552,117661704454304),(1553,8855401038963962806416),(1554,117660227149882),(1556,1085492869354709201),(1557,119856431841313),(1559,86447494243329625943932975),(1560,1134992876326101017),(1565,139102919458976),(1570,131951865233441),(1571,8855473062466562695215),(1576,8633913992243559088167),(1577,16980459677),(1578,68915671633582329186009230),(1579,76171182131347190535807123),(1582,72846414743955678869184710),(1585,109412029908202684592807978),(1588,132507057660064),(1589,8670996655768945770638),(1590,1026934525232554126),(1591,1139539913039585487),(1614,16175112400),(1616,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546579 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3408180450185 0x1b7a022c3e90daa 0x1aa429a8537138a 0x1b6c36a83eb07ba) (w 0x154c36b85510022 0x254c2a9891a8187 0x41636a83e90186 0x7dc10786710d8d)) (q (w 0x27e43508295020f 0x1141ee867904a6 0x15fc06185530dae 0x42022c1050dbe) (w 0x6a629b80c38aa2 0x11608286df008a 0x41c14d81310b79 0x2dca082c9f90d42))) (q (q (w 0xaa420a89350376 0xdbc27b813f126e 0x4143668927101a 0x16dc02286d50d8e) (w 0x1b5c36f857f0afa 0x94c43282531546 0x83c59a8332820b 0x5b42ca824a820f)) (q (w 0x156c24d81070d8e 0x77c2f48677020a 0x6a436b857f0afa 0x129c22741058dbe) (w 0x14dc269871d0822 0x15442338011107e 0x1b7c2bf80450366 0x66c1798a6883e3)))) (q (q (q (w 0x1a8403883fd0686 0x113c366835b06fa 0x204c02286d500d2 0xdbc19542038cfe) (w 0x1fbc0fb85111852 0x159c26984cb0336 0x215434382030822 0x1b54233857d03be)) (q (w 0x7c436386df0afe 0x1b5c08286df0352 0x1b0c09f8056820b 0x1b54208856b050e) (w 0x277c3504057808a 0x4c40a086cd0d86 0x15c22889271346 0x15f40ef85b70d0e))) (q (q (w 0x1b2436f857f008a 0x154c36f81a9020a 0x50445b86a080af 0x263c09886310b6e) (w 0x48c3668a170db2 0x1b44415841112a6 0x10dc36185510842 0x15c36a8045160a)) (q (w 0x1b1c06f87de820b 0x45c033819b03ee 0xd5c27284cb087e 0x1b0c08282c518ba) (w 0x20ac21084370da2 0x48c0988953160a 0x23c402286d500ae 0x24741fa41058aa2))))) (q (q (q (q (w 0x285436c845b05fe 0x154447880110da2 0x1bc36b835b055a 0x1b34227837d0d42) (w 0x15c082842f124e 0xe4c2124117808a 0x48c098806f022e 0x1b341ad82a90daa)) (q (w 0x113c1be86a1124e 0x11402b8105085e 0x116c20140578aa6 0x12742a986d6820b) (w 0x8ba08bc5830a06 0x14720d4ca2f136e 0x1b7c324853514fe 0x1f644548b3b0352))) (q (q (w 0x189432d86770d0e 0x1b6422d81df0cfe 0x15440088583008a 0x1b6c2a986d7093a) (w 0xd6c53141a980ae 0x5b441b85d90da2 0x1b1c361806d0402 0x1b3c1248131027e)) (q (w 0x119c04685830daa 0x154c36b849d0aa2 0x7c60d480570db6 0x7c42ff852f0d8d) (w 0x154c23386d70352 0x6a602b86db0b06 0x77c32d89f5022d 0x50422a811786b6)))) (q (q (q (w 0x15c36d8583008a 0x7c40d486a083e3 0x160414385ec8353 0x1b6c2c1811683e3) (w 0x28c444411780ae 0x2442e680670336 0x1a8410080dd175e 0x4c409f81410d86)) (q (w 0x16dc28181f7022e 0x440ef857d0cb6 0x154c36b849d0aa2 0x160c0d486c906b6) (w 0x21b2051c0570db6 0x1b7c5d7882b00ce 0x8942be81f10b6e 0x4c422785830daa))) (q (q (w 0x115409f86c301ba 0x11405181a90d92 0x45e06180570db6 0x37408b85b50d99) (w 0x4fc0a086c30d42 0x160c05184550262 0x15c36d81a90d92 0x256c1f64045808a)) (q (w 0x17e202bc4e514aa 0x18b4327857309a6 0x68c3e540a3887a 0x87c1118162822f) (w 0x45c42a864f044a 0x1b6a08bc57d0cfe 0x7c610781638b06 0x242c12f89270049)))))) (q (q (q (q (q (w 0x15542068575048a 0x2d5423085830db6 0x1b5402281f1052a 0x9fc2a9802483e3) (w 0x11843f2825f1526 0x3644b58b80804b 0x116c36b80251196 0x19fc2db864f0976)) (q (w 0x1b64269819b0afa 0xa545aa883b063a 0x7d2101c1f10022 0x25a412487791666) (w 0x43c13a85750222 0x279c571872d0366 0x87e10782050412 0x2b8c09881f10d21))) (q (q (w 0x424120827701b2 0x8244f3820f043e 0x4c410141f1840a 0x24820f8c1f10532) (w 0x9142a1825f032e 0x9cc14a88610a46 0xa9c3de4203959a 0xad402f421f89ea)) (q (w 0x12cc10f857705e2 0x97c0ca8543159a 0x2d541018335048a 0xa54430811f0142) (w 0x4c409585b11086 0x65603380d90532 0x65436d8583013d 0x19c2a880d90406)))) (q (q (q (w 0x28410e8ba6832b 0x94c14c81310aa2 0x19c0ca8277052a 0x279c2a28522832b) (w 0x2184422818b04e6 0x80c0ca81f28407 0x65614a811f159a 0x279c4d3854515c1)) (q (w 0x6541078209040a 0x13c5998592832b 0x80e0d982750e5a 0x80c0a7842114a1) (w 0x44413a89f10492 0x15d419a872d0366 0x8244f38ae3032a 0xf8c0504203841e))) (q (q (w 0x111403789a08447 0x4434889cb095a 0x87c0f88b590446 0x4c410680a1032a) (w 0x151c087820f15c6 0x80c120827701b2 0xcba087c20913ce 0x79c08781f190c2)) (q (w 0x279c101899303d2 0x1032087c20f0412 0x94122857510c2 0xa5418e81b307aa) (w 0x6542aa8195021e 0x2752012c1950b0e 0x1aca087c8ad02ba 0x18420cac789113a))))) (q (q (q (q (w 0x1b40f1854f0b06 0x1a442d989cb1066 0x15bc0e981f70252 0x36404881410c92) (w 0x314c07f804b004a 0x43c0e5827913e2 0x3fe0ae89508097 0x55c2bb8c171669)) (q (w 0x74c098804a83a7 0x12e01280ff0282 0x4440258b730641 0x3fc0a081d30842) (w 0x940e5827904ea 0xcf2025c1cf021e 0x1992087c9e3063a 0x73e45181cb917a))) (q (q (w 0x272c2b287d10d71 0x74e495806d0d42 0x197c0e7816d1739 0x94c12741e383a6) (w 0x16c414a816d1032 0x78c09681f7188e 0x17bc098809103a6 0x2e4a0e9c0250142)) (q (w 0x1c1c2d8819b1032 0x93a0f1c16d025a 0x1b4347835704ba 0x19c4428b1b156e) (w 0xe620f1c16d03c6 0x9d445c8b070a16 0x964332821d07c2 0x78c35c86d700da)))) (q (q (q (w 0x74c02588610142 0x78e01280910262 0x78c14b80cf12a1 0x15520e9c02503a6) (w 0x2544122823d0a46 0x74e0e98141052e 0x13220f1ca0107c1 0x303435042038912)) (q (w 0xe44a7421f8da2 0x218402b8a4f160e 0x74201cc1d30a9e 0x16dc59840578842) (w 0xe1c1f186d083a3 0xca111c3cd079e 0x112c41582f1003e 0x18a411182b515d6))) (q (q (w 0x141c02b8ab703a2 0x1124210844b0ae6 0x33c14a8a030482 0x4c443080a102b2) (w 0x243c00880910282 0xe41f081d30a9e 0xf8449d80250096 0x12c012854f0072)) (q (w 0x153c0e9401f83a6 0x12c00f802503c6 0xad417682228067 0x64c56884c30932) (w 0x445ef821b0312 0x62608788590073 0x1a8c0c9c0df0e4d 0x654442806d043e))))))) (q (q (q (q (q (q (w 0x66c13983090312 0xcc2a78011021e 0x74c02580a1043a 0x4fc00f81410262) (w 0x1f82019c0250122 0x224a087c88500da 0x113c1c381898822 0x2c3c0cb8b17032a)) (q (w 0x93c26181650932 0xe414a82531076 0x50411182b5021e 0x9d40cd8091003e) (w 0x12c1f0854f0022 0x210c40c81d3004a 0x9dc06c896b0b62 0xe609880a10066))) (q (q (w 0x2c642a384c50f71 0xe4210896916b2 0xcc1f082750a9e 0x5040e9804b004a) (w 0xb1c4b1401f803e 0x5e441584990802 0x17bc0e988611542 0x232c02a8b290986)) (q (w 0x15d421b828f159e 0x63c530824512d2 0xa5c4a880cf0532 0x282a00fc025003e) (w 0x3012019c0b50a4e 0x23bc348865301ba 0x3a43c340398ca6 0x37407681310de6)))) (q (q (q (w 0x1e54097812d01b2 0x50434484708097 0x1ec03687690d76 0x9640528726816b) (w 0x3b439340a581ba 0x12a067c13f0de6 0x12e05a8b7b109a 0x2d609184e1148d)) (q (w 0xf7405a86230141 0x9643ca80cf0246 0x96402540cf844a 0x1a241ba81228097) (w 0x206405240e98842 0x4fc37987b70b62 0x93a052c7570f26 0x1e8c0b682b9107a))) (q (q (w 0x1da41ee80a10a9e 0x2943448123016a 0x1e5412c804b0022 0x1d1c2bf8c130db2) (w 0x1c9c36c40a58f56 0x314c10e80d90de6 0x1eba087c27504f2 0x29408781798afe)) (q (w 0x13ec23840a58336 0x4cc37340a5814a 0x104421084371106 0x442a78744821f) (w 0x93c5b881d182da 0x185430785e91086 0x1b240388259145a 0x114c1ad837d0d56))))) (q (q (q (q (w 0x2d405086890e76 0x74e3a180e90e7e 0x28e43558071021d 0x1a2439d81d30d92) (w 0x43e05281a313ee 0x8b40c780ff13cd 0x9d414b8299063a 0x235a07fc19b021e)) (q (w 0x22ba087c16102b6 0xafc43a88d7042e 0xa5c0cd80ff15ca 0x74e2bf876e831f) (w 0x5ac1138221033d 0x78e127824d02ce 0x68c07f818f13b9 0xcc13c40ff814a))) (q (q (w 0x66c15f864904ea 0xce05281a313ee 0x206412781e303a1 0x1b412c812d0b62) (w 0x1ce40a086c90d56 0x4c405281a30e82 0x1b40e580a581fe 0x63e12c80ff0262)) (q (w 0x7a0e5c57f0dbd 0x2940c781cb0352 0xa5410c868e831f 0x16c440c824d04a6) (w 0x9e410e80d90252 0x2940c7813104ea 0xce0cd80ff0066 0x228a052c2f306b1)))) (q (q (q (w 0x2ada07fc13103ee 0x1aca0c7c06706ae 0x1b435086a30326 0x25a409f821901fe) (w 0x11ec56340ff843a 0x8f443086828327 0x64c01980ff052e 0x235a07fc2170426)) (q (w 0x6a61098217047a 0x74609888c113a1 0x86407f81a9052e 0xafc07fc1f70066) (w 0x27b43bb89ca8353 0x78e098813f0282 0x272a10dc1350eed 0x254409881411182))) (q (q (w 0xcc084824103ee 0x199207fc1a901fe 0x4c44e581a980da 0x199210fc14104a6) (w 0x97c0cb8b75156e 0x94c11e8141043e 0x87414c82950262 0x6a44e840ff81fe)) (q (w 0x4b20d4c1410262 0x4cc36b421f932e 0x108420442298de2 0x5b40368706846f) (w 0x1ea211cc13113a2 0xdbc030425d8afe 0x50411c825c80c3 0x9960198c150532)))))) (q (q (q (q (q (w 0x15fc3cf87dd0f5d 0x51c01989dd044a 0x75426983e104df 0x24540fe81f901fe) (w 0x9fe036812d0b5e 0xf84137857f0649 0x14440e9835b0686 0x2454409827f127a)) (q (w 0x51c09685af0b66 0x7f40d4823300da 0x274411c825f03f2 0x5040e88253114e) (w 0x75414c82950262 0x99427d80ff0066 0x9961b783548473 0x3fc137c1d507c1))) (q (q (w 0x114a13fc2390426 0xa1e1b784af12e6 0xaa600885510141 0x2d441a3845b0572) (w 0x110405042c785fe 0xb662298a4706b6 0x251427b8a5708a9 0xb1c4e782d91852)) (q (w 0x205c14381d300e2 0x1fbc2e885d7122a 0x7dc0e8821704ba 0x2744109810f0066) (w 0xa1e0bc82390432 0x1bf44e782d30879 0x472163c411128a 0x291c01789cf12ae)))) (q (q (q (w 0x175c4348597058e 0xcec03881e10ba2 0x43c01981f703a2 0x8e410c89d10426) (w 0x299c13f89dd02f2 0x2bc4ab411d850e 0x279422982b3128a 0x299c08e81d306de)) (q (w 0x84c0e8810f050e 0xcc11c81f70432 0x1fbc1c088ec815f 0x20140fb882d131a) (w 0xb2417280a10ade 0x15c15a82c5147a 0x1a2432c81310282 0x10bc21080ff0066))) (q (q (w 0x15e05784331056 0x1c1c0fb840d170d 0x10040988ab71146 0x1aba08ec82b0246) (w 0x4340fb82190436 0x474270801f0e76 0x10dc01980570dd2 0x21c464e80af10e2)) (q (w 0x63c4514057815e 0x15d449c89b305c6 0x4c428681f709de 0xdbc28f892716ea) (w 0x2bc42080330d12 0x2adc47088a2821b 0x47622981310282 0x154c05083e31115))))) (q (q (q (q (w 0x12ec22c8499056a 0x2e1c287891509a6 0x1c1c0fb85af02ca 0x4c436688c1025a) (w 0x2d441381228473 0xd6c4208ab70472 0x4741be86af06f2 0x15c019810d0ed2)) (q (w 0x14142bc40b5815e 0x48c2298a5d077a 0xbf4023410d9082 0x35c06a894d011e) (w 0xf8c509873b1582 0x1d8c3a780a1003e 0x96433286e90e06 0x4b42d885a50b5e))) (q (q (w 0x7f40b58b870aa6 0x2adc460870703f2 0x4fc0a086cd0d5e 0xcc3b4810d0262) (w 0x11e05a80af00ae 0x249c420855316d9 0x11c49382eb104e 0x11e0578057016a)) (q (w 0x7a02bc54b07c1 0x1454568408f8aa2 0x35615a8498816b 0x116c0f2864b0975) (w 0xd8c2b8410d82da 0x182c10d8700823b 0x7dc10c8213001e 0x10dc2a8801f023a)))) (q (q (q (w 0x102a08ec57706c6 0x2ff421080e91102 0xc6c0388a5b05fe 0x34005800f0e02) (w 0x228a005c33b0c32 0xa9421b8ab7132e 0x7dc10c808f0016 0x13bc27884d310c2)) (q (w 0xcc023833b023a 0xcdc45a411d815e 0x4c403d87071106 0x2ba41c0840d0532) (w 0x104421b8551003e 0xcc2a282a512d2 0x2184023833b01fe 0x47608e8571015e))) (q (q (w 0x1b620fecbf3015d 0x2bc07680a3019e 0x96448b40a3808e 0x28c3c387850da2) (w 0x2f9c08640a389a6 0x28c1f087470e8a 0x1044210856f081a 0x3fc01981d503fa)) (q (w 0x134c23c80470676 0x442b880af09e2 0x12c36c40a3823a 0x30ac2de404b815e) (w 0x24542cb804b0bf2 0x2adc0f085d10bae 0x44023833b0066 0x8640fb811d09a6)))))))) (q (q (q (q (q (q (q (w 0x151c47d404b8146 0x10844b4844f1272 0xbfc0388a6e819f 0x12c3a3873f0d56) (w 0x14ac1f0800b019e 0x13bc05181f70432 0x75423c84d309e2 0xcec05780ff0066)) (q (w 0x28e2005c11d008e 0x165c39e404b8282 0x7dc55b81e10bae 0xa3c14b82950262) (w 0x15cc62984210a9a 0xcec01985770e4a 0x2bc02b804b008e 0x47400581d501fe))) (q (q (w 0x15e09887068017 0x10a457586451169 0x15d417982b5076e 0xde42258343068a) (w 0xcec289892106b6 0xcc02b816502b6 0x87c2d9881304a6 0x85c03d8295032e)) (q (w 0x274c098813f0282 0x2e02380af0016 0x1842010c0210021 0x7940f085650402) (w 0xa5c5298294808f 0x26aa02bc607048a 0x15b402240a3842a 0x1a1413880a10be6)))) (q (q (q (w 0x110c5d740af81ba 0x56c0af8606819f 0x2fe421c410d82c2 0xa54098814104a6) (w 0x93a08ec1f70532 0x2c01981e313c2 0x4743f785d31032 0x153c62984b702da)) (q (w 0x2c04789f70066 0x15145eb411d8022 0x26fc11280ce83c7 0x1112067c9ed13ee) (w 0x4bc033807b18da 0x165c2c889cb0282 0xcc4df82710be6 0x4744fb8225021a))) (q (q (w 0xf84019c00b13da 0x25fc0ea80ff02ae 0x79608e851502b2 0xa5c02b8245105d) (w 0x14540ea82990212 0x47600581e5023a 0x47409f84630065 0x2c15f80ff03aa)) (q (w 0xce09b88c08017 0x274207fc23d0529 0xafc0fb82190066 0x274409b84308067) (w 0x4760fb82bf0432 0x93a0f2c1cb0532 0x4b42d8881913de 0x5044e8806d023a))))) (q (q (q (q (w 0x4760e581e50262 0x22e44df82590871 0x2c1498131027e 0x27b4099843883cb) (w 0x15d4256843701da 0x94c1228b0712d2 0x2c0b0826103ca 0x7f645c89f683cb)) (q (w 0x94c06c81310871 0x7f414a88cb0532 0x796005816103ca 0x2c0f288b902c5) (w 0x254c33541e582c2 0xd8c392882b11e2 0x1b6c0dc84e5149e 0x7540228583003e))) (q (q (w 0x7f6005816102ba 0x285c2548a3d0161 0x20ac0c989531442 0x1c94058c421086e) (w 0x293c583821906c6 0x5840ae81d509ca 0x86e08e81e50016 0x14cc2f3838114e1)) (q (w 0xa5c129823d049e 0x190c222421f8142 0x87c22c84c114d6 0x15141b1854f096e) (w 0x7c4fb85a30022 0x100459283dd0142 0x20ac2568b2713da 0x10cc210842f086e)))) (q (q (q (w 0x2c0b0815d0822 0x75410d8bdf0282 0x26ca10fc11d03ca 0x25bc4ac85751272) (w 0x5040b0821f08a2 0x7940ea821b17be 0x12c058411d823a 0x293c58383630e4a)) (q (w 0x5840ae81d509ca 0x9d44ee40b18016 0xd0c179820283cb 0x4dc2de85b31026) (w 0x1444287835b10de 0x72c2bf800b09f6 0x792101c04b13a2 0x66c0f2c21d044a))) (q (q (w 0x4401981370cca 0x80c4e881cb04b2 0x74422940338096 0x1c40ee81db10de) (w 0x153c019404b89f6 0x2f1a019c16d04ba 0x7440e042038432 0x76c02581d310de)) (q (w 0xcc033807103ba 0x13ec0b0820313a2 0x21bc0e040338afe 0x28e44e8421b83a6) (w 0x19c27d821b00e2 0x7460a081d08437 0x114c1be804b13a1 0x7740ed81d10436)))))) (q (q (q (q (q (w 0x74663484528097 0x27742618acf0529 0x4415a82250932 0x21bc282854f117e) (w 0x2c27d835b0a12 0x73c0fc818483b7 0x284c4ee85190abe 0x440508031044a)) (q (w 0xf742a7893901ae 0x169440981db089e 0x4b42d885b30f8e 0x4c40a081a913a2) (w 0x50c0b2823303a2 0x9640b6825d09f6 0x2c01984e70396 0x6160b0857f0096))) (q (q (w 0x2fc2cf85f70519 0x9dc0e780d903f2 0x1d74119822513ba 0x16bc2d5821d0f3e) (w 0x274437c80fd025a 0x4c40a0813f0352 0x9740b581670286 0x141c08a41a982da)) (q (w 0xb8c61041cf8a0a 0x154c14c850908aa 0xd7c06041d18932 0x234c05f8093037e) (w 0x78437c80d90272 0x169c2d68423081e 0x179c4e785a11066 0xe041c583850bca)))) (q (q (q (w 0x794429824d0876 0xf7405089d103a6 0x2c9452083af03ee 0x58408a845513ca) (w 0x1d740e5800b0466 0x31a400884110f3e 0x74422c84c10986 0x10440d4854f039e)) (q (w 0xcc273804b030a 0x5940b0857f04b2 0x59c0e5800b0286 0x4740b6825d02d6) (w 0x154c00f40338162 0x27b41f185a28097 0x2842568411086e 0x154c4b485750022))) (q (q (w 0x5740ea80570a9e 0x12dc02589f703fa 0xcc15f811d02da 0x5b421889ca8067) (w 0x12dc0fb82110262 0x226c2a7829512a2 0x2c019825f0c0e 0x2d8c4f381b880af)) (q (w 0x22e2058c00b03aa 0x15c058815f0426 0x15c202bc0330016 0xafc01988d70426) (w 0x1834266403380ae 0x1c1c2d9819b1026 0xd6c0b68137116e 0x74c55b825d13a2))))) (q (q (q (q (w 0x2ddc4c282030a22 0xcc15f82170016 0x50408a40578396 0x15fc3cf40b186fa) (w 0x278c52689dc817f 0x18f40b284990986 0x153c4398011056a 0x12ac1ad836f03a6)) (q (w 0x4b402b81590226 0x2c44e8806d026e 0x72c01982bf042e 0x17ac12e40578016) (w 0x4b42d8881900ae 0x27440e5813700da 0xafc01982170162 0x25b4208866880af))) (q (q (w 0x2c6425680ed070e 0x2842a780b18022 0x4dc09685af0aa6 0x12c5ff89f702b2) (w 0xcc02b806d011a 0xf444e5408d8016 0x15c5ff8163011a 0x16ba046c00b0066)) (q (w 0x2844f689430162 0x154c051897f0262 0x23410a854f0bde 0x12c4fb815903aa) (w 0xcc02b8bff02c6 0x5644a8408d8016 0x206c2d840a38066 0x5044e5806d025a)))) (q (q (q (w 0x12dc0b680a30262 0x85c45c408d811a 0x2340b140a382b6 0x2c01980570146) (w 0xce0af810e8017 0x19a2017c07b005d 0x16bc07683870312 0x2e6459e40578f82)) (q (w 0xf6a046c00b0122 0x83c0bd8af70052 0x2582014c00b0122 0xdbc4be80891436) (w 0x1494156844f123e 0x1442a6890b10c6 0x4fc0a0808f18aa 0x62c43085770532))) (q (q (w 0xa542ba82450ae2 0x1112047c00b0122 0x2ec0a687f7148a 0x40405080d1019a) (w 0x10142a785510a86 0x1494008821d1026 0x2bc2d98597098a 0x15dc2ba8067019e)) (q (w 0x7cc028819b0ce6 0x2b4c4fb89ed137e 0x15c41408afb0316 0x504098829504a6) (w 0x2c0488299027e 0x23e14a8be1011e 0x15455080d310cd 0x232c56784b10052))))))) (q (q (q (q (q (q (w 0x65c01285530b82 0xa611e800b0122 0xa4185848d0119 0x144c28881970296) (w 0x4fc0a08b431172 0x112c2248295114e 0x108400580910532 0x28d41b14029811e)) (q (w 0x740a64055848a 0x15c406681970176 0x6f4068882b00aa 0x7cc02881ef0aa2) (w 0x112c2178449114e 0x10444498381021a 0x4c406f843902ca 0x8940088101043a))) (q (q (w 0x16c440c824d13ee 0x23c21084ad1336 0xa54129813f13da 0x2c048829902c6) (w 0x13d4515401d8052 0x9413a81b315e2 0x2064126821d003a 0x27b4256899b0b62)) (q (w 0x10cc210802902c6 0x4fc453808f085e 0x24414a829904a6 0x301c25d401d8016) (w 0x16bc0938915095a 0x1114386825700de 0x79c13b81f101b2 0x64c22d819b03d2)))) (q (q (q (w 0x92408484711326 0x272c2a8801111e2 0x942a984b7041a 0x2b8c09f89ed0262) (w 0x814104860702c6 0x2c048801d041e 0xa64df8726804b 0x78c4f68011044a)) (q (w 0x824303816318a6 0x83c01289f7040a 0x1460058091003a 0x4fc112802913d9) (w 0x9142a282970022 0x814104860702c6 0x74107802513ee 0x29a2014c00b0122))) (q (q (w 0x15c13880a10336 0xcec4cc4057844a 0x7d4193805b0112 0x42c0028009057a) (w 0x2f406584590986 0x51c10e82470a66 0x28424b83890e4e 0x153c2a888a1096e)) (q (w 0x207431f80570022 0x16c41c082f30b56 0x1edc1a5861d0b5e 0x12d414884490896) (w 0x20ac21784110ae6 0x58c09c8051021a 0x272c10282090c0e 0x10dc4f680e3041a))))) (q (q (q (q (w 0x12b401289f70aea 0x74107802912d2 0x208a02dc00b0122 0xc9c02e899906ca) (w 0x17412b809280bb 0x2324222405d9396 0x17401b830102aa 0x5bc1c180bb00ce)) (q (w 0x28406881f502d2 0x153c2a88055096e 0x15c1268011015a 0x207440c85a11026) (w 0xe0417981650286 0x10e42d785b10b66 0x1edc1a5861d0202 0x104425a823303ee))) (q (q (w 0x144086882b05ae 0x8344e581630272 0x15d421b89ed01c6 0x25a4256802513ee) (w 0x90c11e82530052 0x824303805b052e 0x24400e8205041e 0xe1c242401d8016)) (q (w 0xa60378364804b 0x154443986e304b9 0x144c008835b0a9e 0x2394129819716f6) (w 0x83c0e5813713ba 0x740058091057e 0x2445e982be806f 0x74a028c01d0016)))) (q (q (q (w 0x239401b819716ea 0x83c028814113a2 0x2c048801d057e 0x94201bc5b11032) (w 0x594011857b01c2 0x2bcc5ba89010366 0x16c440c8157020e 0x2c04882bf041e)) (q (w 0x7401b80510282 0xafc0cb88648047 0x7400580910046 0xde0e289cc8047) (w 0x73c03381310259 0xdbc5ba8b7708d2 0x24400e82bf041e 0x274202ac0230016))) (q (q (w 0xa6c4358131116e 0x2c04882bf041e 0x7402a81d30046 0xdf400d89d080af) (w 0x74c02b81970a26 0x83c0e5802300aa 0x2c048801d057e 0x74c1b785be8047)) (q (w 0xafc107806700de 0x1560058091003a 0x21fc0508adb1051 0x5c42e385c90582) (w 0x604018802d08fa 0xf7444a80d70962 0x16940e580230066 0x74c49e8b7506de)))))) (q (q (q (q (q (w 0x2c04882bf041e 0x4b42d88819049e 0x740a089d100aa 0xd42016c0510262) (w 0x113c27b84c513b6 0x93c0b281ef005a 0x4b42d888190046 0x4c40a089d100aa)) (q (w 0x2dd41b78051127a 0x2c04882bf041e 0x2192016c01d03a6 0xafc0ae802d04a6) (w 0x15c400e800b0122 0x2c04882bf041e 0x15c2016c01d0046 0x24400e82bf041e))) (q (q (w 0x2222018c0230016 0x24415f820f0e56 0x15e00e80230016 0x154412e87d50141) (w 0x44299854f0702 0x277459e8b7b0986 0xb40f7824517ca 0x2194129824f02ca)) (q (w 0x4b42d888190062 0x4c40a089d100aa 0x7415f820f00a2 0x273a02dc00b0122) (w 0xbfc2a785530f72 0x231427b84bd055a 0x16c0d98b3f02f2 0x5940f7819b133a)))) (q (q (q (w 0x5744328253049e 0xafc10784d30062 0x2454011800b0122 0x4b42d888190b5e) (w 0x740a089d100aa 0xb419d80510262 0x28415b885e8063 0x89c00c83930b0a)) (q (w 0x93c1e289cf028e 0x28b418182f70cca 0x4412982450486 0x153c0a5886502f2) (w 0x206405f81ab0366 0x1134011888f0b62 0x16cc40983430896 0x254c1d48055025a))) (q (q (w 0xd6c439829d0066 0xafc10780310a22 0x5044e8800b0122 0x144098802d003a) (w 0x94c5bd80fc8033 0x206400c89dd10ca 0x223c02a812d0b62 0xafc10780310046)) (q (w 0x5044e8800b0122 0x15c0288131003a 0xafc10780310a1e 0x2e0058091003a) (w 0x2c4ba4019812a 0x8e0058970803b 0x17a4016c00b0af9 0xce00586968063))))) (q (q (q (q (w 0x88a028c00b0719 0x50c4674055856a 0x1a6a02bc145028e 0x16e00583870a6e) (w 0x2c20b84dd0e39 0x236073833e80bb 0x173411281dd0631 0x8b4008408f8016)) (q (w 0x25629980108127 0x1182051c7ff0021 0x14b400840ad8a2a 0x2c628a8230815f) (w 0x4205dc00b0ac1 0xe7c00840bd872e 0x3062988010817f 0x13f2065c00b0a01))) (q (q (w 0x2c27f40cd8016 0x34628a8554819f 0x23c206bc00b0ca5 0x2c30940e18a2a) (w 0x39e005867481c7 0x77a080c00b0c69 0x2c31241078016 0x42e005867a8213)) (q (w 0x1a32086c00b0cfd 0x2c348410f8016 0x47628a8a0e8227 0x42093c5150f71) (w 0x145418741399506 0x53628a83a68297 0x1a6205bc0b70021 0x271c00841598016)))) (q (q (q (w 0x5a6005869a82c7 0x20820b7c51515bd 0x145454941798a2a 0x60628a869c82f7) (w 0x1f5a0c2c00b0f9d 0x2c55f41898016 0x64e00586268317 0x1f6a0d4c51513c5)) (q (w 0x14542a541b98016 0x6fe28a8712837b 0x20420e2c00b100d 0x2c41a41cb8016) (w 0x74600583fc839f 0xc5a0e9c00b0c99 0x2c2ae41db8016 0x77e005888683bb))) (q (q (w 0x282a0f1c5150749 0x2c33e41e58a2a 0x7c6005883683df 0x2620fac00b05a1) (w 0x14544c840998016 0x27e005809e83f3 0x420fec5150fcd 0x1954008420389da)) (q (w 0x84e00583a08423 0x288a10dc00b1259 0x2c4c0421f8016 0x8c657a8010845b) (w 0x1dca11cc9a70021 0x2c29d423d8a2a 0x3260648010848f 0xa0a008c4270021))))))))) (q (q (q (q (q (q (q (q (w 0x2c0eb42498016 0x95e00589a883af 0xe208bc00b022d 0x175413c400b8016) (w 0x894071403982c6 0x43422d8bbc82c7 0x9c63b3876904bb 0x193c04c8b8d0975)) (q (w 0x5643a24099821a 0x1e4097427f8e8e 0x10141d981268503 0x28ec42181088507) (w 0x4f609e8bce850f 0xa3609f8b231345 0x1bf421a836b1649 0x1142146c13f051a))) (q (q (w 0x4fc4a8428f9556 0x24403881888523 0xa9603681888527 0x27a15bc7d90219) (w 0x89439f408f811e 0x28ea15ec0e3050e 0x147215fc38707ee 0x43a163c45d0672)) (q (w 0x964336410f8a6e 0x422164c2870f1a 0xc1c02842d19152 0xb661f186d485a7) (w 0x5e416c821b0da9 0xbb60b0815f02b6 0xd6c3b289b90121 0x24dc48c820f0d6e)))) (q (q (q (w 0x94c38287991722 0x11e415582970532 0x5840ad815f0bf6 0x964382879885e3) (w 0xbc422586d5193a 0x57c07e85fb05b2 0x204c176816102b6 0x96c36a42f1821a)) (q (w 0x11ac26e8bf50d52 0xa4a12dc7530e1e 0x7dc35b8765041e 0x24dc5a1837d1232) (w 0x4243e3825b0f32 0x1a4c0bc87a10392 0x1dd42a980c30bf6 0x1c7c23c82ab05e2))) (q (q (w 0x10440b0815f02b6 0x8b611686d48393 0x154c2fd834917e9 0x4243e382ed0eea) (w 0x57c0ad816102f2 0xb641a4870484b7 0x3f406185fb0142 0x5840af815b04b6)) (q (w 0x5844ec844084b7 0x14341ad815f02b6 0x204c3b2847908ee 0x213c0484293821a) (w 0xd040338071056a 0x47417984cb0686 0xac41578475024e 0x3f43b2835b08f2))))) (q (q (q (q (w 0x1c4116878280e3 0xa4c3c880fd02f2 0x57c0ad810d1026 0x1adc5a181c902c2) (w 0x11e423b850d06fa 0xf1c12d87991232 0xbcc4ec834280e3 0x57c3b28475076a)) (q (w 0x434409816102b6 0x1e0c4ec8a2c823b 0x116c0b4838112fa 0x434409811d0f2a) (w 0x154c06185fb02f2 0xd6c3b280710eea 0x1e64286837d1232 0x56c0b081c904b6))) (q (q (w 0x11e423b82af02be 0x1c623c847b0ae6 0x24208ec4d504b9 0x8041524127907e) (w 0x57e51b811282b7 0x842053c0a7089d 0x19c546416180e2 0x1aec08b86c082d3)) (q (w 0x1aac35686b50d4a 0xe4c08180a682f3 0x1c447440a780e2 0x80603882b28393) (w 0x24e2081c0710205 0x1c44a9421180e2 0x36038800c845b 0x291a003c071000d)))) (q (q (q (w 0x1c452e425b80e2 0xa960388a328527 0x2b2a155c0710661 0x1c456442af80e2) (w 0xace03883768563 0x209216cc0711609 0x1c449942ed80e2 0xbde0388b4c85e3)) (q (w 0x191a17cc07111f9 0x1c427942fb80e2 0x1a6038806885fb 0x28c2180c0711289) (w 0x1c41cc430380e2 0xc1e03886fc860b 0x244a184c07111ed 0x1c4091430d80e2))) (q (q (w 0xc3e0388b248247 0xcb218ac0711641 0x1c42f0431780e2 0x7f603881fc8633) (w 0x31218dc0710775 0x1c410340c580e2 0xc760388c6a840f 0x2faa0e0c0710381)) (q (w 0x1c4064431f80e2 0xc8603887d28193 0xb9a008c0710021 0x1c401042e780e2) (w 0x3a603880e88043 0x22e20bbc07102ed 0x1c409e432580e2 0xa36038828c827b)))))) (q (q (q (q (q (w 0xa4a038c071051d 0xa3e15682a7060e 0xa9e46f816511b1 0xeac055861f0721) (w 0x1e415c81ef05a6 0x2ae06b81130076 0x1444e085530ff5 0xa841518908855b)) (q (w 0xa7416942d185a2 0xa8606187510542 0x4c11f432785a2 0xc9c39c81b3107e) (w 0x8fe15682a101c2 0xd02168c2d10e71 0x14240d2874f04ae 0x38414f829d107e))) (q (q (w 0xa8411f82d106b6 0xadc24341a5855a 0x69411fc72302da 0xab43aa82a3053a) (w 0x134c107850e834b 0x193c24084b90936 0xa74084810d0c7e 0x6943ab82a3053e)) (q (w 0x1d5411f82ad0eaa 0x696151829d055a 0xa74084863f0c41 0x1d540d287590546) (w 0x3ac09541a5855a 0x108c22b407580ea 0x4ae0ab8a1881d7 0xad416581010141)))) (q (q (q (w 0x4dc0e486c0847f 0x1bec09442579862 0x15da14ec1a5025a 0x127405d429f933a) (w 0x52456a87108543 0x82c28942a38286 0x93442681288417 0x165c38686da855b)) (q (w 0x3c437a80d900a2 0x3114561811281e3 0x2fc07884090846 0x28c4c18202856f) (w 0x2fc20782b7000a 0x1192165c00901e2 0x28c165820301fa 0x3c405f82b7000a))) (q (q (w 0x87407342b78012 0x58c15b42cb8db6 0x58e36d82590e92 0x58c07882cb04ed) (w 0x58e22d87aa81e3 0x9da15bc16d11b1 0x2400280ef0146 0x11fc07e87a48597)) (q (w 0x96446c80bb00be 0x72409e877b07ba 0x19dc2f489c10d7a 0x41c0168051026e) (w 0x1e241658749039e 0x1daa02fc6db01e2 0x114c1b380338066 0x2ee09b82110606))))) (q (q (q (q (w 0x4dc05d80710065 0x1eca019c6db0d7a 0xe1c36d8437021e 0x1e2402f80330ef6) (w 0x31c08d40bb81e2 0x114c50f810301b2 0x1bc314876b0b6e 0x11441ee89a11476)) (q (w 0x4dc019877b0176 0x17c07887890d7a 0xf7414340338db6 0x4f4078878900be) (w 0x7243bd405f8066 0xce09f803300be 0x3c40198a070225 0x67a019c033188a))) (q (q (w 0x6942c6405f834a 0x31e0d2858e8177 0x217a078c1a50c01 0x6942c2410f834a) (w 0xb2e0d28588833f 0x1b92168c1a51281 0x6940d34327834a 0x60e0d28182834f)) (q (w 0x173a01ec1a50079 0x6944a6432b834a 0xcbe0d285dc865b 0x45a123c1a5048d) (w 0x6940554117834a 0x6961e1802c8157 0xb7a198c21d01c5 0x9840ed42df972a)))) (q (q (q (w 0xcde18982aa83b7 0x267a0bcc1790d79 0x101c08c89a30772 0xcdc02483130846) (w 0xcdc03e89970262 0x46621189968093 0x101c22983930205 0xc4c09880490232)) (q (w 0xcdc011833700fa 0x3d41b889968093 0xc4c024804f06aa 0x307a024c049003a) (w 0x1240a88049177e 0x146407e404f925e 0x4243d488430796 0x1dbc0f7821b01ce))) (q (q (w 0x1f63bf83e30fc6 0x7bc3d482c901f9 0x39e3bf83e30ede 0x1c143d4828701f9) (w 0x1e3407385fd0f66 0x80415982eb09c6 0xf8c09e825900fa 0x4dc618877f0d82)) (q (w 0x69a03ec6df04ae 0xbfc5a884b90386 0x1144176845481cf 0x14428c8a70834f) (w 0x70e12c821b01c6 0x9b200cc0191315 0x162a020c26b0082 0xc440274257833e))))))) (q (q (q (q (q (q (w 0x2b5c0f9404f9786 0x142164c20d10d6 0xab2189c2b914da 0x239a156c22504b2) (w 0xcde01686f10bd2 0xce611289e101c5 0x162a19dc20d12cd 0x68428e819f08e6)) (q (w 0x5160a28225033a 0xbc410b8829095d 0x96c08a83eb0636 0xcb2178c36f101a) (w 0x9b40c9819d0342 0x1ae20c9c02d0b32 0xc3c1ad855307fe 0x3c35e824315b2))) (q (q (w 0xa5c0fb8209041e 0x4c442d81370532 0x68619d8997008a 0x1fba136c32b02a5) (w 0x154c19b431b9296 0x2440e480450266 0xcae02282590342 0xc1c18188150bdd)) (q (w 0x68419589970262 0x10c16586088607 0x1c14251816b0586 0x93c05483450686) (w 0x1a9435786bd049a 0x9640e28137013e 0xb42f48051102e 0xf741ad8ab7078e)))) (q (q (q (w 0xc0c228845304b6 0x2441958997051a 0x10e09880450342 0x49637c81250de9) (w 0x6860478be7013d 0x7164af82850a39 0x93603381890121 0xa1608785bb0581)) (q (w 0x17a40338c5104a1 0x562160c02d01ae 0x2420acc015002e 0x6ac048411f823e) (w 0xb0e037851a8357 0x1e32181c72d0121 0x18a43408a3b05d2 0xcde14387ea8657))) (q (q (w 0x242095c2050255 0x2ec2e3433d95ce 0x22dc355433f82e2 0x28dc12388cc8683) (w 0x27042cb808d0dc2 0x1443178387144e 0x117c063863a848f 0x1e140178744818f)) (q (w 0x1aac0e480a0805f 0xb8617086588687 0xb6c00b83df0509 0x262c1698287025e) (w 0xfec191802d0b6e 0x77c1c380510c5e 0x1084637831e850b 0x9a61348250863f))))) (q (q (q (q (w 0x7f621081fd0ae9 0xc5414180f50321 0x3d6211845308a2 0x9c2064c0c91875) (w 0x198c13240998132 0xa0e1b7836d0323 0xad41ab8067025d 0xc4c1f983ce8647)) (q (w 0xf7407542b98572 0xe0405e83cb0566 0x1fc09880d90812 0x4b2075c4230086) (w 0x94c435407980f2 0x42440c81db16f6 0x5fc0a1833e8567 0x5c40c589028627))) (q (q (w 0x540bf82cb0b86 0xec07289290286 0x42406b81131032 0x70a00ac22501c6) (w 0x28400a86c9162a 0xc0200ac47d0aa6 0xc520b8c4510802 0xb2e06c817f827e)) (q (w 0x5c219fc1130396 0x5407e41718282 0x3941898250802b 0x70c364822516f6) (w 0x1c411183dd002e 0x206402889c1027e 0x5e51b803b0212 0x1fcc11182b51001)))) (q (q (q (w 0x19c2a980a1002e 0x35c08985971382 0x5e00a847d00a2 0x594189c8d90d91) (w 0xc7416088df044a 0x44c40c806701b2 0x54024810901ae 0x5c44424345802e)) (q (w 0x8dc0bc434787ba 0xd5c400838106de 0xc741a3823f0796 0x2704033806d01b2) (w 0x5402880d70226 0x24400b85530142 0x190200ac0fd068a 0xcaa00bc36f027e))) (q (q (w 0xf8c12c8b7b0bd2 0x2f6414842378da2 0x36451b813f086e 0x8de11b86d1055a) (w 0x8fe00a81310671 0x14dc1ee821b0d91 0x7f411f874d034e 0x13aa0fec0150262)) (q (w 0x94c24c829b01a6 0x2b44948b7b02ca 0x1444e0805481a7 0x1c202ac04300fe) (w 0xa141438a3707ba 0x154069821b8e7e 0x206445481fd047a 0x1fc098847d0212)))))) (q (q (q (q (q (w 0x15604880150086 0x4c40a582e7034d 0x15400a80d38086 0x8f411f821a80ab) (w 0x4c423e81091152 0x15400a804300fe 0xdc40e040558122 0x206040814b8a3e)) (q (w 0x1aac0fec1370d91 0x15404083390437 0x51202ac0150262 0x22a40f087fd08ba) (w 0x51601688550212 0x51422e823b0a39 0xc9c31d88510ffa 0x15c494816b02ce))) (q (q (w 0x2064454885504a6 0xb4071812101ca 0x11f411281a10212 0x51602a80150262) (w 0x5c41ee81c30d91 0x1b9a0b3c04300fe 0x59c3558135062a 0x68406c81450262)) (q (w 0x1b2202ac055002a 0x270402a873f16e2 0x54021807f00a2 0x25641bf4055828a) (w 0x68608c814588a6 0x4f42088a3703bd 0xaf439f83dd08a2 0x1aac435825302ce)))) (q (q (q (w 0x154048823f03fa 0x54021807f0262 0x2ec31d82c680ab 0x9ac0728327033a) (w 0x8940dc82630082 0xb42cc81091152 0x99a020c16b0286 0x2144020808f0242)) (q (w 0x94c01688550262 0x2064494822501c6 0xdf427140418212 0x4dc09986ab0dce) (w 0xaec123408f8d92 0x48c39d83070e9a 0xb6c406881508a2 0x11f414382d307ba))) (q (q (w 0x1cfc1c387410262 0x1fc11f8055011e 0x18200ac0150086 0x156098821b0432) (w 0x93a00ac01501f9 0x7cc0b2808f9096 0x4c404f806701cb 0x145a091c1091032)) (q (w 0x24a20a1ca371316 0x942020c04102da 0x45c3d44167916a 0x7ec19641178f1e) (w 0x45c3d2416b83fe 0x68c0e88057022f 0x5b40fb808e80af 0x84c0a3811714ca))))) (q (q (q (q (w 0x42440c80570242 0x15e098802d10aa 0x23e1ac87f50e6d 0x206404880ed02cd) (w 0x45e11280150212 0x742063c149018d 0x4840a3c16d04d2 0x42440c80e482cf)) (q (w 0x80400882d481cb 0x942008c75f11ea 0x42440c80d71682 0x68e0988bd2833b) (w 0x9441278235065d 0xee01d816d00ee 0x2440dcc16d0625 0x4a401d812c83e7))) (q (q (w 0x1b2201dc5b70bd2 0xa3461281fd835a 0x364033831d0fe2 0x165c3a2811301ae) (w 0x2ea20ffc01500a2 0x22dc04886ab0282 0x165c0ff873b0316 0x28320ffc74900a2)) (q (w 0xc44264831f139a 0x84c17d80d08427 0x28da109c01501c2 0x8ee1098113051a) (w 0x8ec05081cf046d 0x42109c21303fe 0x30c00a8be30046 0xf8c0d640118426)))) (q (q (q (w 0x73c26787cd0da2 0x4405081ad8226 0x84c0ff80150186 0x4fc4ca86e88023) (w 0x2dec1068253052e 0x1442cb8225033a 0x44c06e81091032 0x84e19f8091033b)) (q (w 0x1fe437486e10155 0x37406180a102fe 0x144089859701b2 0x84e10983ef002a) (w 0x45e08982b3022d 0x8960ff80110426 0x1c2c0e480ab0141 0x76c51b87cd140a))) (q (q (w 0x73e00a8113039e 0x7fc0088213044a 0x240c04b82a08023 0x2dd204bc76b0ece) (w 0x10041728087041e 0x13c20f830105ce 0x1244e48b1312ca 0xd4520404f86de)) (q (w 0x1aac032837d0282 0x83c57c81b502fe 0x35c04880d900de 0x13c39d818b0226) (w 0x4400a80e11496 0xd6008804f0426 0x1cec032c0ab0551 0xfbc00a86ff0e8a)))))))) (q (q (q (q (q (w 0x84c01a8011009e 0x24201ac011009e 0x9340e0404f90ca 0x4542298bd303ee) (w 0x28dc3e6836f027e 0x4401a8113002a 0x4fc5d486aa810f 0x165c04887f1116e)) (q (w 0xd439d80510316 0xd408b40ab810e 0x215a055c0ab010e 0x4fc355820f02ee) (w 0xec3f888b70122 0x1cec028802d0b2e 0x440e780150e8a 0x460558087006a))) (q (q (w 0xa41ee81710d55 0x1d143a4873b03de 0x10c028881700fe 0x10c0684029802a) (w 0x21e00a8011006b 0x2ae0d38be305cd 0xb404085e903e5 0x4409887450436)) (q (w 0xa945ee4115802a 0x4c4038829712ae 0x39417b89970086 0x30ac076809f00ce) (w 0x10c055812b0102 0x59c3c241178262 0xbcc1e688db0646 0x147c53583dd0822)))) (q (q (q (w 0x1fc0988371179a 0xf40c941778086 0x31c11a816b030e 0x15945d2824f04a2) (w 0x24ac35c86b50d4a 0x27c039807700da 0x2440bb8c2b01da 0x21542f4863f022e)) (q (w 0x4242cb89c10c5e 0x2ac25a8051005a 0x21c08a81310086 0x30aa01ec0150022) (w 0x10440e082f302d2 0x1542298a6b0432 0xf41b7880d00c2 0x10c09880150156))) (q (q (w 0x464228403d8022 0x1f240d040558262 0x1541ee83cb0702 0x270403f81310676) (w 0x44021803d00a2 0x262c075889080ab 0x5c404b83dd03de 0x1444e0859700fe)) (q (w 0x5402181070cee 0x59c0bf86f08157 0x2adc04f80d901ba 0xb42f480290156) (w 0x15404840ab802a 0xf404380110156 0x21e0d1801080ab 0x2adc4cb82cb013d))))) (q (q (q (q (w 0x15404380911472 0x15601e80110262 0x25e2043c33b0021 0x236c03783830d6a) (w 0x104404f828103a6 0x3b404682a305ae 0x30ac04b8c23028a 0x10c03f813112ae)) (q (w 0x14431789c10b2e 0x42431f81070cee 0x44043806f8436 0x21e01e801500aa) (w 0x25c1ee81ef005d 0x19dc0288597027a 0x1540a1402f820e 0x4401e80510b2e))) (q (q (w 0x281415c8770811b 0xbc55b809f0f9a 0x205c02a807f011a 0x10c01e80511382) (w 0x242046c0150022 0x2f4c043c08d010e 0x1cfa046c0110262 0x1f3450282b902ce)) (q (w 0xb404f89c10bd2 0x2340488ab700a2 0xf402a80871472 0x10c03f80150262) (w 0x36408d40118022 0x114408183bf0226 0xf609f842308a6 0x1cec45b81ef0685)))) (q (q (w 0x108c22883dd007a 0x1d140288597027e 0x136446a4055802a 0x61c15a815306b2) (w 0x2ec197848304fe 0x8d443586ab00d6 0x237c0b2824f04a6 0x35c05480db00ce)) (w 0x17a402482c10226 0x2454084863f005a 0x1d1437f87410216 0x1ae0088747002a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10552573523844911292448),(3,98967590600839),(5,837755302261940256),(6,98967590600851),(7,810742502202146832),(8,1925306),(9,8892398124748231794858),(10,1892538),(11,8892384605701938995357),(12,5301985306),(13,157235464577041),(14,1269792),(15,16980295867),(16,8634062631926278717554),(17,1171488),(18,4243161012353009713181),(19,113260502573071),(20,8855423556961159299105),(22,432),(23,4868347823188530241985304347729967),(24,311),(25,16107331696),(26,15435980833),(27,596758736424423588706276466893),(28,842269347921576050),(29,15975393834818733465632),(30,120410416062496),(32,1396179110363258913),(33,1761313),(34,1761304),(35,91282754853966965561966606),(36,14698537099),(37,16980435131),(38,586846450401634976841080094856),(39,16174743598),(40,428),(41,14020088509196813967387),(42,986390583512088608),(43,76171182108763760718372897),(44,8634058125027579355278),(45,563013181917323351),(46,563013732679770189),(47,264949393471234821048244518918),(48,132505044123808),(49,66498447125093785481150608),(50,4206321569050722058272),(52,1085496717578264783),(53,542280305981138604946650038301),(55,72544035661049637823971361),(56,118761148645533),(58,1288079526508888075),(60,157235464634375),(62,138552156323873),(63,14362001441),(64,113811198836881),(65,1035941726299480203),(71,8486434630091679285390),(72,1425454),(73,102816485367922),(74,1099002567986659442),(75,13873032533797814067278),(76,579425459663894030720105799722),(78,435806883542358030672054009992),(79,213006),(80,1753174),(81,842271545871089778),(82,113812742193227),(83,66196658585730722096005262),(85,72543629778625820736479265),(86,15705333875),(87,15235440754),(88,98968060182643),(89,98416425255046),(90,139104060080243),(91,9003029042994028437618),(94,120410819158130),(95,120410684416114),(96,14161436786),(97,1761394),(98,1085496718383587543),(100,1139531116140822642),(101,1657386792527724592),(102,1657386792527921232),(103,1657386792527921200),(104,15436791923),(105,1058466322847784993),(106,1044962122310926407),(107,262158),(112,15436898419),(113,458802),(114,96768768606350),(115,60149737269758787654810196241998233606),(116,139104395944096),(120,1824012830304206920),(122,70730241085243672197570675),(126,1892466),(127,12148170928),(128,5906292806),(129,14228791503),(130,896306371617738378730550288463),(131,413),(132,420),(133,416),(134,424),(135,1747451636638908488),(137,262170),(140,121510732890145),(142,4612203994514123972650),(143,12550774830),(145,96768767565850),(146,1135039057962623004),(147,1062978719843835950),(148,19193397274),(149,129208052736173),(150,19193397262),(151,19193348110),(156,986399381619105906),(158,14496800913),(161,86446239810705911645069345),(162,8855428060561995464848),(163,11437445228900288520206),(165,113810192081038),(166,121510196109427),(167,98416089710726),(168,124804368777350),(170,99515601338502),(172,517972787932028935),(173,62129319567377),(175,119859250954272),(176,102815075876978),(177,8855491060922825105507),(183,1134986278787244048),(184,14698610833),(185,792729753027199111),(188,76171182126821595641405456),(189,9335133493862543491187),(192,986405980031524979),(193,4237642504136466491770432380115204790121078818),(194,26391433527334),(196,56628070440974),(197,5301985312),(199,936857583808274447),(200,623994626214575608730402488462),(202,72543592605861715365937184),(206,927837738223755296),(207,1751918947952836614),(210,458790),(211,120411020452000),(212,102816418185331),(213,102815948431406),(214,72544035661038636063219744),(218,1058470171944280203),(220,1396218145978925103),(221,1053937981860438154),(222,139104395567219),(223,916151800253308249208303517746),(224,995409880751014030),(225,63227824889881),(226,4126059831139285923338622190640939315199574050),(228,14429692049),(229,927843788289073184),(232,56628003291150),(235,6107168787),(237,981897978128588832),(238,8855473044872833130538),(239,517964540790104090),(241,579422134970316159343226077299),(242,134702188085363),(245,70126220951338424833982641),(247,56630755123279),(248,50029926785038),(250,58830449360938),(252,76473413370052224239362163),(254,837731660010815546),(256,14228750536),(257,8338874180054748971122),(259,1085466478256726191),(261,1085495067505189033),(264,14564384972),(269,102264245534753),(271,981897980947316768),(273,1540350927046369350),(276,126454307012641),(278,16174973137),(279,14020088509202183315548),(280,102816485163122),(284,102816485294194),(286,1666451723256750181),(292,7674777839166848057376),(299,247603725516224686323537100806),(301,132505916858528),(302,517973337956999210),(306,132505044336782),(310,247603725626923168463912583183),(311,1053945129088679983),(312,70730646877534465519370282),(318,8670987648018593210524),(321,9298244509318107488398),(322,34760380900121621876301850),(325,117270416639030957860732957),(326,14430101661),(327,132504909775005),(329,132505916833952),(334,14943150779229098229792),(335,1139531665829879979),(339,93700384934126004598816793),(341,986402131404865678),(343,810746351097077906),(344,98967926202503),(347,170431214903321),(348,103366958016205378753355790),(351,4243165518152600313882),(353,7018337710537631101632428676096015),(356,1035924131294593158),(357,14698127387),(360,309519165997517732022256468002),(361,5839142982),(364,132505916866772),(366,9334966834837874622625),(367,8633913992795529773191),(368,8634071641874446803142),(372,13872514556610761654297),(374,121510733422799),(376,132505581248672),(378,1507377),(379,98967926202510),(380,98967590625448),(382,986407629835854027),(384,14832853192),(385,129205166882862),(386,132503232192683),(387,14832697501),(388,810744151738220686),(389,72846414644858892733243558),(390,8043622688235273388188),(391,118211460300960),(395,12080996512),(396,1085484072120484009),(397,3800281507154733908006),(398,1058466322848104590),(400,12013887648),(401,1288143856529367066),(402,139104396075184),(408,1466424),(409,9298244509318241452204),(410,1139544862251368620),(411,103371644061222677013790807),(414,1058470170803527726),(415,986401580574433312),(416,10552375358862693711904),(438,9298244509316563935374),(455,16174686254),(485,188022394642514),(504,9298212941231439978587),(508,1558296054712582170),(509,1558295504352788506),(547,1360149213027319825),(558,194620672491619),(562,15705358563),(583,104580127014836859749089308),(592,196819494387753),(625,120410483171473),(628,1085496717980688557),(635,1135037413930541228),(651,113260167282721),(653,856730677555863171585989828686),(655,14765645969),(660,102816082509963),(690,1035907082286850064),(696,12081037480),(715,3514655),(717,1914056233065988110),(731,3547423),(732,3187043),(735,8892267506061763010702),(746,842269349062525062),(753,1085494517682487497),(756,3547447),(760,1396143375430017039),(762,1711436585595797564),(765,1035926881885814886),(767,9298240006267967332527),(781,837748700830187535),(791,3514715),(795,7637758287067730985106),(800,8634058128876541436064),(807,3481963),(816,9298244509318241714380),(819,916151799441246122774821748752),(821,1085497268072218825),(822,68727194976312),(823,128104447197230),(825,157234122457117),(839,9664143376),(841,68727195140188),(842,563012083009781840),(852,63779258556504),(900,1053962723153895571),(906,12765709907790410670109),(916,120409073991837),(920,981904030141407378),(923,1035924132972314758),(956,981887534513750159),(993,783720353071489158),(998,1035947773545725979),(1004,3481959),(1012,563013732679901276),(1015,1360143715536330794),(1024,113812742217870),(1025,16174546990),(1030,132505648357536),(1031,12618090917005437362255),(1034,132505648308384),(1036,3449143),(1048,936862535436583047),(1049,3481903),(1060,96768432914478),(1064,12349341745),(1069,11745468576),(1076,3416411),(1082,16174653600),(1083,96768164479022),(1086,124807925784691),(1096,1035930179346415643),(1103,1049465168827113642),(1106,1040445877024571527),(1108,3449203),(1109,8634058125027579117706),(1112,968388282986643591),(1113,8634062630277010899082),(1114,1035947767102824487),(1115,157235464634385),(1122,1135037413930401964),(1125,102816753819802),(1126,12765664862997775466522),(1132,20804059161),(1134,1666400589322010674),(1137,157239760052256),(1145,129207784136843),(1153,13825065017),(1159,16980517069),(1160,199018853261347),(1162,3416427),(1169,1135020363647705166),(1173,1080943082922696719),(1176,1058466323049701515),(1192,1474720),(1195,14362976416),(1196,14765596832),(1209,9298244509318241820880),(1221,157235464757274),(1227,10470162465),(1238,1085497266461343889),(1239,132506923262127),(1240,96768365953161),(1242,71032730812578761746538634),(1245,11611144337),(1248,3514711),(1259,1187889),(1269,1040445325121503367),(1272,12550750355),(1273,990912328639324365),(1278,968388282986668167),(1282,981897980947316763),(1288,792729753094414482),(1307,119859250954267),(1308,16174547089),(1311,132506990485680),(1313,1053928084376207393),(1316,222108463186019),(1328,131957033074848),(1333,8486479672687237652682),(1355,14698545309),(1361,16174743725),(1367,1049465171377447046),(1369,13651113095330943262770),(1370,129207784546474),(1371,113259361722383),(1376,927843788289327131),(1383,102816753819818),(1387,126456253702278),(1393,9335133468024087371936),(1397,1053969871657287846),(1398,1135026966354985116),(1401,623994626140594960057253593254),(1407,9298240005716868702286),(1419,131957033410728),(1421,132505177284623),(1422,4746653365566915461945481910894726),(1428,1053939631262097546),(1439,76171219020333934464827560),(1443,1135033558256984169),(1449,1035945026109628550),(1451,981870491076845706),(1457,124806650757288),(1459,120409074057373),(1461,981896331747737756),(1464,1540294300586926105),(1466,132506722099376),(1468,8080516174183870578843),(1470,8375664084311025746090),(1474,20805214246),(1475,1035941169227751463),(1485,15704342585),(1488,1085495067438088337),(1492,11745362065),(1510,118761148645521),(1512,13208386729564038815791),(1513,16174669984),(1515,1139544862251368629),(1519,1080963428250927248),(1521,1035948325181448397),(1522,132503299317935),(1530,1693417239149862968),(1531,837755302261776400),(1541,16174522513),(1546,1135039612953878697),(1552,117661704454304),(1557,119856431841313),(1559,86447494243329625943932975),(1570,131951865233441),(1571,8855473062466562695215),(1579,76171182131347190535807123),(1582,72846414743955678869184710),(1585,109412029908202684592807978),(1616,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546579 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x834164885b05bd 0x35c35580670282 0x1b9c035873b116e 0x1442cb874900aa) (w 0x44a02ac011002a 0x504040406b8596 0x19c15386c2810f 0x1442cb80d70ce6)) (q (w 0x124008802d0bd2 0x192046c06b00aa 0x6740008ac10dc2 0x165c1f781130ce6) (w 0x1ac02a801500a2 0xefc0314001811a 0x114c4cb810310b6 0x21c0d38be30232))) (q (q (w 0x51202ac0430262 0xf2c1c08ba913e6 0x2704228845307ba 0x2ea44cb406580a2) (w 0x1fc02a80650846 0x5400081310086 0x2c033814a8003 0x2a02ac03d01ae)) (q (w 0x24401e80550282 0x1b6201ec0010017 0x32402b8179026e 0xb42f4821b0082) (w 0x15609880150022 0x19c44881470371 0xdc440084e30646 0xf7408082b500aa)))) (q (q (q (w 0x4c4021807f034e 0x17a40288597007a 0x40488015005a 0x419f8090807b) (w 0x1040554055807a 0x24401e80550052 0x601685e90002 0x114c61082eb12e5)) (q (w 0xdbc17881a701d2 0x16fc0f6889e8053 0x54107830b16ea 0x4005836f0022) (w 0x2a5c0148141132e 0x2e000801106de 0x256414980f50041 0x409f842304b6))) (q (q (w 0x242010c0110016 0x2c0008bd30396 0x22dc5fb403d8042 0x1442cb81131582) (w 0x84005803d0282 0xf651c89968017 0x4010800b0262 0x1d140fe87488003)) (q (w 0x4fc1b886408017 0x16400187368043 0x1a3c12740419156 0x244036856500ab) (w 0x3b404f80670082 0x2c0d680211856 0xb408085e9056a 0x1c414683dd0142))))) (q (q (q (q (w 0x4400a8001027e 0x84000815e8043 0x123c09986d08083 0xad41a982f307f2) (w 0x147c1ee84110202 0x19c0988371179a 0x1fc0008a37013e 0x265c02180510c5e)) (q (w 0x2a010c0210082 0x4f405083dd035a 0x2e00a80010392 0x4a40ed83411409) (w 0x165c01080010016 0x1f34091400b80a2 0xf7404881ef041a 0x409e802f012e))) (q (q (w 0x5408386770042 0x1bc005804300fe 0x8400a80010016 0xbe000815f0017) (w 0x50c020cba90121 0x1442cb81310042 0x265c01780010016 0x5a005c00b005e)) (q (w 0x76c30d4021851a 0x2812017c21f01ae 0x1fc09087cd0572 0x83c07240578086) (w 0x19c032cab70122 0xbc6158057013e 0x302c01080511382 0x40088015027e)))) (q (q (q (w 0xd3c535402f8016 0x203422982e10382 0x57a02bc36f05e2 0x192035c001005e) (w 0x15c04f80671472 0x28dc0058011002a 0x1aa000c001005e 0x1022000c0010262)) (q (w 0x2364368400b817a 0x248c5594011916a 0xf8c0e140158ece 0x15e1068090805f) (w 0x242032c1b30121 0x7543e1406b810a 0x2160ea81ba80df 0x242043c1b10121))) (q (q (w 0x7b4048408d8412 0x22e0ea808a8153 0x242055c1e90121 0x79c04840bb82ea) (w 0x31e1028090817b 0x242064c7370121 0xabc04840db8a52 0x396158809081bb)) (q (w 0x242074cae30121 0x284404840eb95e6 0x3d64da809081db 0x24208ac2f70121) (w 0x2df4048411782e6 0x4865bc80908237 0x2f7a091cbe50121 0x6d4048412983aa)))))) (q (q (q (q (q (w 0x51618480908287 0x2420a3c27d0121 0x7e40484153935e 0x59e0ea8b2882bf) (w 0x2420b4c9eb0121 0x81c048416b8c6e 0x20e041809082e7 0x2420bac5ff0121)) (q (w 0x175404840138026 0xe601c809082ef 0x2420bcc20b0121 0x23c048412b8256) (w 0x2060408090811f 0x19b203fc04300fd 0x1ebc0d383dd1736 0x11cc236851c8123))) (q (q (w 0x58e0b187a482ff 0x1aea0c3cb1d1155 0x203c36b4193916e 0xcda0cec6cd0da2) (w 0x20d0c0511382 0x1ac0a841a384c2 0xc440478139067a 0x38400080650106)) (q (w 0x23e0008311067a 0x209cc1e50669 0x9e400041a78e52 0x6c61158000835b) (w 0x2049c0930001 0x6dc00041af835e 0x19603280008367 0x2051c0a30001)))) (q (q (q (w 0x3e400040fb81f6 0x3de07b800081f3 0x20dac2730001 0x3bc00040f381e6) (w 0x6de13a800081df 0x20dcc27b0001 0x6ac00041bb84ee 0x21e04380008357)) (q (w 0x20e0c8cb0001 0x36c00041c393e2 0x3a6074800081b7 0x2075c0eb0001) (w 0x2b3c00040f581ea 0x72e49880008393 0x20e7cb6b0001 0x484000411b8236))) (q (q (w 0x74e18680008243 0x20d4c1a90001 0xc0c0004147828e 0x54e0a9800083ab) (w 0x20edc26f0001 0x1c240004127824e 0x57e0af800083cb 0x208fc11f0001)) (q (w 0xcf400041e79942 0x7b6274800083d3 0x20f7c2030001 0x58400041f385ba) (w 0x7e63bc800082c3 0x20fec2310001 0x20c00041ff8472 0x5d60ba80008107))))) (q (q (q (q (w 0x2101cb670001 0x5dc000401f803e 0xe601c800082ef 0x39a000c04b0001) (w 0x68c01d404b8346 0x28c05f81ee8077 0x10c00f40a382ee 0x39e1c78b3e817f)) (q (w 0x200a0d1c1230161 0x6c40bd41ef8262 0x6a40f980e882f7 0x3a6070817509a2) (w 0x1e943c48c630ed5 0x81647980f483e7 0x3d610280db01e9 0x9c2025c1d70095))) (q (q (w 0x38407a41d795fe 0x1ebc22d804a81eb 0x1d4086864f0f52 0xd5a025c02d0b6e) (w 0xbb418082c50046 0x6b40bb80d103ce 0x29c176840880eb 0xaac17e82cd06ae)) (q (w 0x1d603a806b01a2 0x1940bb839d1165 0x1d406880db035a 0x108414f840a814f) (w 0x514072811683cf 0x6c34780e2822f 0x165c0dd8045043a 0x75c0b8801b80a2)))) (q (q (q (w 0x22cc1e981e70336 0x36c0d6806503c6 0x516053800500ea 0xbbc05580bd0055) (w 0xc0427b8973147e 0xf5c0a2822d05b2 0x79c0d583d907a6 0x1940f188b30726)) (q (w 0x29c00281ad01b6 0x20c4100402b80ea 0x107400540758206 0x2f8c03580748017) (w 0x6b423280c30146 0x2e0058049011e 0x1260e580af0285 0x6e203ac0870145))) (q (q (w 0x1d40d640a38182 0x1d601581d508ca 0x6ac053c1fd022d 0x28c011802b00ea) (w 0x75403a80031166 0x5e2001c02b0016 0xbe41b7804f032e 0x6ac0dd81b102be)) (q (w 0x1ac16680588017 0x754068800b02ee 0x5ec0dd400b8006 0xf6c5a983188057) (w 0x2e405982f902e6 0x34410881bb0362 0x7540bb802b121e 0x6ea015c0870356))))))) (q (q (q (q (q (q (w 0x68c0dd404f8272 0x2c0158005009e 0x21da005c1ab03aa 0x1e1a015c29515ae) (w 0x13e3c2878d023a 0x165c05088e3030d 0x19c0f8407580a2 0xa3404681250056)) (q (w 0x1d40dd81b105f2 0x66c0bb8033009e 0x75400580870356 0x88c05040758006) (w 0x16415a82cd0147 0x1444e0807500d6 0x231202cc00303aa 0x3ac2888aaf006e))) (q (q (w 0x317403580a90156 0x75402c836f0506 0xde00581ab0006 0x75c01580570035) (w 0x7540cd800b006e 0x12c08286b88037 0x165c03c8193116e 0xae086864f00a2)) (q (w 0x165c00d80670259 0x2dc40ce401b80a2 0x1444e0801b0142 0x5dc019804f006e) (w 0xc0ea819b0016 0xccc044866e8037 0x200c1c780e70282 0x2cfc0c688768097)))) (q (q (q (w 0x12c00d40598666 0xdc00580870356 0x70414a401b83aa 0x13e02787888097) (w 0x6ec03ac0ff0161 0xac0f94079800a 0x165c03c80570326 0x75c086864f00a2)) (q (w 0xae0ea819b009e 0xac1c7802300b1 0x6ac00580370036 0xe0d6800303aa) (w 0x8c053400b8072 0x6b40d580030016 0x1ac4584003803a 0xd3c5ab83da8017))) (q (q (w 0x1a4064814d0222 0x344187800b018a 0x49c074836f0026 0x20c07084d1156a) (w 0x45400380888017 0x15c04680c703fe 0x3440ea80490242 0x1940018043011e)) (q (w 0x3d400581d4800f 0xa6a003c00700ca 0x7fc08d8b63011a 0x54c0ba80650256) (w 0x1c0018131017e 0x2e01a8002800f 0x2c001813102c1 0x4c402089968027))))) (q (q (q (q (w 0x2dc031401b81ee 0x914121899712ae 0x6d40208317052e 0xae02181310356) (w 0x6da01ac0571091 0x265c077829901ba 0x19c01581ff006a 0x4c40288597025e)) (q (w 0x2c00384650006 0x6b2001c01301b2 0xbfc1f840078336 0x1ac2005c1df119a) (w 0x8c43b40138cce 0x8e17c80bb011a 0xb3c4528b1715d5 0x23408a81b102ee))) (q (q (w 0x94c0b282950156 0xb42f480e304a2 0x19400181bb043a 0x35c09f82c28057) (w 0xc8403a80570026 0x21c10e855303c6 0x18bc00180010376 0xac08488a900a2)) (q (w 0x6c4011402b80ca 0xc0dd81ab0056 0xc82011c00301fa 0x8e0dd80230262) (w 0x6b2015c411045d 0x48c0dd40238046 0xc0008c1505f2 0x6b403281ab0046)))) (q (q (q (w 0xa01bc01d0047 0x35405140398002 0xa6405e808d14c2 0x1940218131015a) (w 0xdc02889c10036 0xda00dc0230006 0xc07e801b03de 0x3ec0a881e88037)) (q (w 0x6a2020c31101f2 0x12607780f302aa 0x73c0b5887d06b1 0x51c0db81c303f2) (w 0xc0b480410092 0x3ec0a781b68083 0x13e001816901f2 0x1af4360841b0fd1))) (q (q (w 0x204359816f1486 0x4c40248125026a 0x5a401c8041009e 0x8c01b801b0006) (w 0x5d408d82968073 0x4c40018001023e 0xa5a020c0370036 0x12407680e50392)) (q (w 0x19c01a404981de 0x4d4005809f0d66 0x1fc02180d90a36 0x265a005c0510c5e) (w 0x494005812100ae 0x4098801b0092 0x8c02080370072 0xdc09888030006)))))) (q (q (q (q (q (w 0x311a001c00301fa 0xd6c06580cd093a 0xcc0a0806f06aa 0xc083865b000a) (w 0x20cc55b80468017 0x2c0a0801b821a 0x134c0e68085098a 0x240cd8003016a)) (q (w 0x2e0dd83210162 0x8e2fa841b0329 0xc5a01ac0b10375 0x50419040378276) (w 0xb440c140398376 0x2fd424e83e507ce 0xa2c2dc845d0d52 0x14dc144851d0292))) (q (q (w 0x1140928c2f0046 0xc840688131027e 0x6ec10e817f0066 0x19dc34388a90072) (w 0x41c08485970cb6 0x315c006817d00a2 0x66c07084b5035e 0x2140ab85708047)) (q (w 0xd4004802302ce 0x6a011c00b0006 0x272019c19b006e 0x2404581411362) (w 0x6bc0068215000a 0xd4019819b0036 0x262002c0030046 0x7443d187a909aa)))) (q (q (q (w 0x7940eb81dd00f6 0xc0118035000a 0xcc2002c00b0336 0x140d6400b84a6) (w 0x360a0814a800b 0x1ea43d78b4717a1 0xc9400480848037 0x6ec0de83050162)) (q (w 0x260028003035a 0x26b40e981990099 0x8e6058ba106e6 0x42440c831d00aa) (w 0x1ec481824e8067 0x19c03681f70066 0x43441981d10fde 0xc0b681091032))) (q (q (w 0x8a019c1ed000e 0x1b43b386b9063a 0x85c001806700f6 0x7b401980d70bf6) (w 0x92a011c00501c2 0x9b2019c22104aa 0x9740c281c70e06 0x116c11384a100be)) (q (w 0xa0c3b480150ec6 0x35c033807700f6 0x206408687d90066 0xc0b681091152) (w 0xdb41b98190802b 0x1ec03687670d72 0xc00a80d700ce 0x136c01f8256802b))))) (q (q (q (q (w 0x74412e81f502b2 0x1401180148067 0x17c01940098012 0x4c44288188802b) (w 0x85c007402384a6 0x1b4551829b0432 0x5b412782530046 0xc08488190262)) (q (w 0x1b5c12982e8801f 0x1ea42fd82170536 0x19dc007801f10ea 0x10c0988005020e) (w 0x9a002c00900fe 0xa5c0f0809b13fa 0x7c14a81f70252 0xbd43f740098336))) (q (q (w 0x3c2007c10d1066 0x18e425183ad0652 0x117406580cf0d26 0x71428e81fb09be) (w 0x41c32d853711ba 0x424454817f1032 0x3c38887a50f52 0x6c40a780090466)) (q (w 0x6ec0cd81b3043a 0x20cc00281ad0382 0x2625a8003021a 0x5740ed824117ad) (w 0x1fbc4eb86ba801f 0x2e140dc4023823a 0x6c0ad80230336 0x206408687d91066)))) (q (q (q (w 0x6e0b6800f0212 0x128411380770029 0x58c3d581bf01ae 0x6c38b87970f66) (w 0x22a408687d90466 0x26200ac00f0212 0x1ae4179840b0a3e 0x193c4198447097a)) (q (w 0x8bc20884d5021a 0x1a1c3d287a90f46 0x3c00a8007020e 0x2600280030012) (w 0x432007c16d0309 0x7dc02540158b36 0x1ae410c804a8037 0x2400280d700da))) (q (q (w 0x1c00740098006 0xc00280090036 0x260e08296800f 0x1600280070262) (w 0x60008007803a 0x154c050802f0d99 0x35c001807b000e 0x28401786de801f)) (q (w 0xa74524401b8aa6 0x3435286b300b6 0x36418e85530142 0x11f402881130b2e) (w 0x35c03680670036 0x12d40018001001e 0x764124401d800e 0x135434a80cf06b6)))))))) (q (q (q (q (q (w 0x1aea011c1070cb6 0x17c425e4027801a 0xaac0dd82f3043a 0xb42f480670006) (w 0x43a017c10b122a 0x128c02e819f0826 0x5bc3598227045e 0x2444017800d0026)) (q (w 0x1cc01184d508de 0x22a4083868700ee 0x36408589150212 0x19c089806d004e) (w 0x6c06b801d0aa6 0xc0038001001e 0x4c006892a8027 0x3c00180d700ce))) (q (q (w 0x1e345b886de8027 0x122c0c780d68037 0x60401486610282 0x742a9800106de) (w 0x4c0018007001e 0xbcc01286b28003 0x1b4132800d0d46 0x401080d700ce)) (q (w 0x4c00e85530142 0x6003800f0006 0xc840d34007817e 0x4e098800f8406) (w 0x1b7c029898b0d99 0x1c00981250266 0x14408385970d0e 0x6b2003c0030002)))) (q (q (q (w 0x4c406c81bb0642 0x262c14287608027 0x165c454823d0026 0x10c00380510212) (w 0xc23e800100fe 0x4c4007803c800f 0x36415f40138002 0xc1c40a83dd0012)) (q (w 0x30ac12180630822 0xa3c14b821704be 0x21d451c89970532 0x403f81310026) (w 0x1ec04b4007800e 0x1fc083809f0cee 0x1c00280d90006 0x6428b40098002))) (q (q (w 0x4e06c800301ee 0x27c1ee8b1b08a9 0x36400480130342 0x4c40018007000a) (w 0x1f2003c00100fe 0x265c343851f0056 0x3c0838091188a 0x1c09880d30302)) (q (w 0x260008043003e 0x27c1fd80670149 0x59a009c0510c5e 0xad4009401981e6) (w 0x1b441c380df05a6 0x19b2009c07f0266 0xa5c1ee801b04a6 0x2704009812500e2))))) (q (q (q (q (w 0x2fc004813100a2 0x26000807f000e 0x178c33584c103d5 0xb8c0308043002e) (w 0xdbc229830705d6 0x12009c131101a 0x30ac15f801301b2 0xf742088119132e)) (q (w 0xdbc4068a3908a6 0x1fc09880070012 0x1607e80018002 0xada003c03b0059) (w 0xec3b340098062 0xc000802d0316 0x1c0014013800a 0x3435c40078002))) (q (q (w 0x1c06b806700da 0x1e00280130006 0x2e14b800b036d 0x36003813112a1) (w 0x7dc0cd82530635 0x414c81ff052e 0xc003816d0262 0x3c114800d0027)) (q (w 0x407e80070262 0xa6c12981a4801b 0x5b400981d3042a 0xc4cb82291376) (w 0x407e80070262 0xd645c3400f801a 0x19c03d82b5098e 0x540808185012a)))) (q (q (w 0xf8c35c813d0e62 0x4c0cd86d7026e 0x7dc122809303fe 0xa6414b895101de) (w 0x3f4006800f02c2 0x10c09880010006 0x2a007c00700fe 0x2e0b082990032)) (q (w 0x1b3436c87150d85 0x3084004801106e2 0x1f44cb8aed0452 0x10c00f813112ae) (w 0x42c43481091032 0x3c00680050016 0x1c09880010006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h11 h15 h27 h31 h55 h59 h60 h61 h76 h79 h94 h95 h96 h97 h112 h123 h124 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546579 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,Z2311,Z3633⟩,⟨Z336,Z1507,(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨(R Z667 u79 79),Z1867,(R Z2883 u55 55),Z3986⟩,⟨(R u18 Z973 18),Z2064,(R u63 Z3266 63),Z4125⟩⟩,⟨⟨(R u65 Z125 65),(R u27 Z1239 27),(R u112 Z2358 112),Z3716⟩,⟨Z402,(R u34 (R u1 Z1668 1) 34),(R u60 Z2656 60),(R Z3895 u76 76)⟩,⟨(R u15 Z726 15),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z4018⟩,⟨Z1037,(R Z2111 u97 97),Z3395,Z4152⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),(R u63 Z2399 63),Z3789⟩,⟨Z471,Z1769,Z2732,Z3917⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z1979 u55 55),Z2990,Z4057⟩,⟨(R u18 Z1082 18),(R u98 Z2160 98),Z3496,(R u18 Z1082 18)⟩⟩,⟨⟨Z275,Z1447,Z2513,Z3829⟩,⟨Z625,(R u98 Z1826 98),Z2778,Z3941⟩,⟨(R u82 Z914 82),Z2017,(R u60 (R Z3096 u59 59) 60),Z4104⟩,⟨(R (R Z1153 u31 31) u55 55),(R u60 Z2231 60),Z3574,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1213 96),(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨(R Z348 u79 79),Z1519,(R u123 Z2622 123),Z3874⟩,⟨Z677,Z1880,Z2901,Z3996⟩,⟨(R u82 Z997 82),Z2077,Z3319,Z4129⟩⟩,⟨⟨(R u65 Z130 65),Z1260,Z2363,Z3724⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),Z2679,Z3900⟩,⟨(R (R u15 (R Z747 u11 11) 15) u31 31),(R u34 Z1916 34),Z2947,Z4024⟩,⟨Z1046,Z2117,Z3439,Z4157⟩⟩,⟨⟨(R u65 Z221 65),(R u27 Z1343 27),(R u112 Z2474 112),Z3801⟩,⟨(R (R Z506 u66 66) u76 76),Z1779,(R (R Z2747 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,(R Z3012 u124 124),Z4061⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),Z3517,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z302 15),Z1464,(R Z2539 u97 97),Z3835⟩,⟨(R u15 Z632 15),(R u98 Z1837 98),Z2783,Z3949⟩,⟨(R u27 Z926 27),Z2040,(R Z3199 u61 61),Z4109⟩,⟨Z1158,(R u112 Z2250 112),Z3579,Z1158⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1222 96),Z2329,Z3684⟩,⟨Z374,(R u96 Z1649 96),(R u123 Z2634 123),Z3879⟩,⟨Z701,Z1892,(R (R Z2909 u119 119) u128 128),Z4005⟩,⟨(R u82 Z1008 82),Z2089,Z3328,Z4142⟩⟩,⟨⟨Z159,(R Z1285 u91 91),(R u112 Z2368 112),Z3741⟩,⟨(R u65 Z443 65),(R u98 Z1742 98),(R Z2697 u124 124),Z3907⟩,⟨Z777,(R u98 Z1942 98),(R u123 Z2954 123),Z4029⟩,⟨Z1063,(R u34 Z2131 34),Z3463,Z4162⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3808⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),(R Z3930 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4081⟩,⟨(R u82 Z1121 82),Z2198,Z3538,(R u82 Z1121 82)⟩⟩,⟨⟨Z310,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z651,Z1850,Z2794,Z3955⟩,⟨Z940,(R u112 Z2046 112),(R (R Z3224 u125 125) u128 128),Z4114⟩,⟨(R (R Z1179 u95 95) u119 119),Z2281,Z3594,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1228 96),Z2338,Z3699⟩,⟨Z395,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R Z2643 u119 119),Z3883⟩,⟨Z719,(R Z1900 u97 97),Z2922,Z4010⟩,⟨(R u82 Z1012 82),Z2097,Z3339,Z4146⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1299 18),Z2380,Z3773⟩,⟨(R u65 Z452 65),Z1763,(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨Z788,(R u98 Z1950 98),(R u60 Z2968 60),Z4051⟩,⟨Z1070,(R u98 Z2152 98),Z3488,Z1070⟩⟩,⟨⟨(R u65 Z239 65),(R u60 (R u27 Z1404 27) 60),Z2488,Z3823⟩,⟨Z618,(R u34 Z1800 34),Z2757,(R Z3935 u76 76)⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),(R u60 (R Z3092 u59 59) 60),Z4095⟩,⟨Z1132,(R u123 Z2212 123),Z3543,Z1132⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3859⟩,⟨Z663,Z1856,Z2805,Z3960⟩,⟨(R Z964 u91 91),(R u112 Z2054 112),(R (R Z3229 u94 94) u128 128),Z4119⟩,⟨Z1185,(R Z2300 u61 61),Z3603,Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1201,Z2320,Z3639⟩,⟨Z342,Z1508,(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R Z668 u79 79),Z1868,(R Z2884 u55 55),Z3993⟩,⟨(R u18 Z981 18),Z2065,(R u63 (R u60 Z3269 60) 63),Z4126⟩⟩,⟨⟨(R u65 Z126 65),(R u27 Z1247 27),(R u112 Z2359 112),Z3718⟩,⟨Z403,(R u34 (R u1 Z1669 1) 34),(R u60 Z2664 60),Z3896⟩,⟨(R u15 Z739 15),(R u34 Z1910 34),(R u123 Z2940 123),Z4020⟩,⟨Z1038,(R Z2112 u97 97),Z3412,Z4153⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1328 82),(R u63 (R u15 Z2401 15) 63),Z3791⟩,⟨Z472,Z1770,Z2733,(R Z3918 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u55 55),Z2997,Z4058⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3500,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1452,Z2525,Z3830⟩,⟨Z628,(R u98 Z1827 98),Z2779,Z3942⟩,⟨(R u82 (R Z916 u66 66) 82),Z2018,Z3177,Z4106⟩,⟨(R (R Z1154 u31 31) u55 55),(R u60 Z2233 60),Z3575,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1215,(R (R Z2326 u111 111) u125 125),Z3649⟩,⟨(R Z352 u79 79),Z1520,(R u123 Z2628 123),Z3875⟩,⟨Z693,Z1881,Z2904,Z3997⟩,⟨(R u82 Z998 82),Z2080,Z3323,Z4130⟩⟩,⟨⟨Z139,Z1267,Z2364,Z3735⟩,⟨(R u1 Z424 1),(R u98 Z1737 98),Z2680,Z3902⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1932 98),Z2948,Z4026⟩,⟨Z1051,(R u34 Z2119 34),Z3452,Z4158⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R u27 Z1363 27) u31 31) u59 59),(R u112 Z2476 112),Z3803⟩,⟨(R (R Z507 u66 66) u76 76),Z1789,(R (R Z2748 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,(R Z3013 u124 124),Z4062⟩,⟨(R u82 Z1103 82),(R (R Z2193 u11 11) u59 59),Z3524,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1469 u31 31) u61 61),Z2541,Z3837⟩,⟨(R u15 Z633 15),(R u98 Z1839 98),Z2787,Z3950⟩,⟨(R u27 Z934 27),(R u112 Z2042 112),(R Z3200 u61 61),Z4110⟩,⟨Z1161,(R u112 Z2254 112),Z3589,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u96 Z1223 96),Z2335,Z3686⟩,⟨Z377,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u123 Z2635 123),Z3880⟩,⟨Z706,Z1893,(R (R Z2910 u119 119) u128 128),Z4006⟩,⟨(R u82 Z1009 82),Z2091,Z3333,Z4143⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1288,(R u112 Z2369 112),Z3756⟩,⟨(R u65 Z446 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2699 u124 124),Z3908⟩,⟨(R u15 Z778 15),(R u98 Z1943 98),(R Z2963 u125 125),Z4030⟩,⟨Z1064,(R u98 Z2145 98),Z3464,Z4164⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3809⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R Z1795 u97 97),Z2753,(R Z3932 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2006 u111 111),(R u127 (R u123 Z3061 123) 127),Z4088⟩,⟨(R Z1126 u94 94),(R u123 Z2199 123),Z3539,(R Z1126 u94 94)⟩⟩,⟨⟨(R u15 Z314 15),Z1490,(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨Z652,Z1852,Z2799,Z3956⟩,⟨Z949,Z2047,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4116⟩,⟨(R (R Z1180 u95 95) u119 119),Z2294,Z3595,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R Z113 u11 11),Z1231,Z2339,Z3703⟩,⟨Z399,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2647,Z3884⟩,⟨(R Z720 u94 94),(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61),Z4011⟩,⟨Z1023,Z2102,Z3341,Z4147⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),(R u63 Z2394 63),Z3774⟩,⟨Z455,Z1764,(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R u96 Z817 96),Z1958,Z2971,Z4053⟩,⟨Z1072,(R u98 Z2154 98),Z3489,Z1072⟩⟩,⟨⟨Z249,(R u60 Z1410 60),Z2499,Z3826⟩,⟨(R u15 Z620 15),(R u34 Z1801 34),Z2762,(R Z3936 u76 76)⟩,⟨(R u82 Z909 82),Z2011,(R u60 (R Z3093 u59 59) 60),Z4097⟩,⟨Z1135,(R Z2218 u111 111),Z3559,Z1135⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1498 u94 94) u125 125),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨Z664,Z1860,Z2859,Z3981⟩,⟨(R Z967 u91 91),(R u112 Z2055 112),(R u63 Z3235 63),Z4120⟩,⟨Z1186,(R Z2302 u61 61),Z3613,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1210 96),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z345,Z1509,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z674,Z1872,Z2897,Z3994⟩,⟨(R u18 Z983 18),Z2067,Z3317,Z4127⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1248 27),Z2361,Z3719⟩,⟨Z404,(R u34 (R Z1729 u2 2) 34),(R u60 Z2665 60),Z3898⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),(R u34 Z1911 34),(R u123 Z2941 123),Z4022⟩,⟨Z1039,(R Z2114 u97 97),Z3434,Z4154⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1329 82),(R u63 (R u15 Z2402 15) 63),Z3792⟩,⟨(R Z484 u2 2),Z1777,Z2736,(R Z3920 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u55 55),Z2998,Z4059⟩,⟨(R u18 Z1087 18),Z2166,Z3503,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1453,(R Z2537 u97 97),Z3832⟩,⟨(R u15 Z630 15),(R u98 Z1828 98),Z2781,Z3943⟩,⟨Z917,Z2021,Z3194,Z4107⟩,⟨(R (R Z1155 u31 31) u55 55),(R u60 Z2239 60),Z3577,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1216 96),(R Z2327 u125 125),Z3670⟩,⟨Z353,(R Z1522 u32 32),(R u123 Z2629 123),Z3876⟩,⟨Z694,Z1882,(R (R Z2906 u119 119) u128 128),Z3998⟩,⟨(R u82 Z1000 82),Z2086,Z3325,Z4132⟩⟩,⟨⟨Z146,Z1268,Z2365,Z3738⟩,⟨(R u1 Z426 1),(R u98 Z1739 98),Z2692,Z3904⟩,⟨(R (R u15 (R Z749 u11 11) 15) u31 31),(R u98 Z1936 98),(R u123 Z2952 123),Z4027⟩,⟨Z1053,(R u34 Z2122 34),Z3456,Z4159⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R u112 Z2479 112),Z3805⟩,⟨(R (R Z511 u66 66) u76 76),Z1790,(R (R Z2750 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,(R Z3015 u124 124),Z4064⟩,⟨(R u82 Z1109 82),(R (R Z2195 u11 11) u59 59),Z3525,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨(R u15 Z634 15),(R u98 Z1840 98),Z2788,Z3951⟩,⟨(R u27 Z935 27),Z2043,(R Z3201 u61 61),Z4111⟩,⟨Z1167,(R (R Z2273 u76 76) u124 124),Z3591,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1225 96),Z2336,Z3688⟩,⟨Z382,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2636,Z3881⟩,⟨Z715,Z1894,Z2912,Z4008⟩,⟨(R u82 Z1010 82),Z2093,Z3335,Z4144⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u18 Z1290 18),(R u112 Z2370 112),Z3763⟩,⟨(R u65 Z449 65),Z1746,Z2700,Z3910⟩,⟨(R u15 Z779 15),(R u98 Z1944 98),Z2965,Z4031⟩,⟨Z1065,(R u98 Z2148 98),Z3465,Z4166⟩⟩,⟨⟨(R u65 Z237 65),(R u60 (R u27 Z1398 27) 60),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3810⟩,⟨(R Z588 u11 11),(R Z1796 u97 97),Z2755,(R Z3933 u76 76)⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4091⟩,⟨Z1129,(R u123 Z2204 123),Z3540,Z1129⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z653,Z1854,Z2802,Z3957⟩,⟨Z950,(R u112 Z2051 112),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4117⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2297 u61 61),Z3596,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1235,(R u112 Z2356 112),Z3704⟩,⟨Z400,(R u34 (R u1 Z1663 1) 34),(R u60 Z2652 60),Z3885⟩,⟨(R Z722 u94 94),(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨Z1025,Z2103,Z3343,Z4148⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),(R u63 Z2396 63),Z3784⟩,⟨Z459,Z1766,(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u112 Z818 112),Z1959,(R u60 Z2977 60),Z4054⟩,⟨Z1074,(R u98 Z2157 98),Z3491,Z1074⟩⟩,⟨⟨Z261,(R u60 Z1414 60),Z2511,Z3827⟩,⟨(R u15 Z621 15),(R u34 Z1802 34),Z2767,(R Z3937 u76 76)⟩,⟨(R u82 Z910 82),Z2014,(R u60 (R Z3094 u59 59) 60),Z4101⟩,⟨Z1141,Z2223,Z3560,Z1141⟩⟩,⟨⟨Z330,(R (R Z1499 u95 95) u125 125),Z2594,Z3861⟩,⟨(R Z665 u79 79),Z1862,(R Z2880 u55 55),Z3982⟩,⟨Z970,(R u112 Z2057 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4121⟩,⟨Z1188,Z2307,Z3620,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1212,(R Z2324 u111 111),Z3642⟩,⟨(R Z347 u79 79),Z1510,(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z675,Z1875,Z2898,Z3995⟩,⟨(R u18 Z985 18),Z2076,Z3318,Z4128⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1251 27),Z2362,Z3722⟩,⟨Z405,(R u98 Z1735 98),Z2670,Z3899⟩,⟨(R u15 (R Z746 u11 11) 15),(R u34 Z1912 34),(R u123 Z2942 123),Z4023⟩,⟨Z1044,(R Z2115 u97 97),Z3437,Z4155⟩⟩,⟨⟨Z218,(R Z1337 u94 94),(R u112 Z2472 112),Z3794⟩,⟨Z492,Z1778,Z2745,(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u55 55),Z3010,Z4060⟩,⟨(R u18 Z1089 18),Z2170,Z3505,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1455,(R Z2538 u97 97),Z3833⟩,⟨(R u15 Z631 15),(R u98 Z1836 98),Z2782,Z3945⟩,⟨(R u27 Z922 27),(R u112 Z2039 112),(R Z3198 u61 61),Z4108⟩,⟨Z1156,(R u60 Z2243 60),Z3578,Z1156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1217 96),(R (R Z2328 u111 111) u125 125),Z3683⟩,⟨Z365,(R Z1526 u32 32),Z2630,Z3878⟩,⟨Z695,Z1886,(R (R Z2907 u119 119) u128 128),Z4002⟩,⟨(R u82 Z1007 82),Z2088,Z3327,Z4141⟩⟩,⟨⟨Z158,Z1280,(R u112 Z2367 112),Z3739⟩,⟨(R u65 Z437 65),(R u98 Z1740 98),(R Z2695 u124 124),Z3906⟩,⟨(R (R u15 (R Z750 u11 11) 15) u31 31),(R u98 Z1937 98),(R u123 Z2953 123),Z4028⟩,⟨Z1058,(R u34 Z2126 34),Z3462,Z4161⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3806⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1791,(R Z2751 u125 125),(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,(R u127 (R u123 Z3055 123) 127),Z4079⟩,⟨(R u82 Z1115 82),(R (R Z2196 u11 11) u59 59),Z3536,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z650,(R u98 Z1841 98),Z2793,Z3954⟩,⟨(R u27 Z937 27),(R u112 Z2045 112),Z3220,Z4113⟩,⟨(R (R Z1177 u95 95) u119 119),Z2276,Z3593,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1226 96),Z2337,Z3697⟩,⟨Z387,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u123 Z2640 123),Z3882⟩,⟨(R Z718 u94 94),Z1898,Z2921,Z4009⟩,⟨(R u82 Z1011 82),Z2096,Z3337,Z4145⟩⟩,⟨⟨Z194,(R u18 Z1296 18),(R u112 Z2371 112),Z3765⟩,⟨(R u65 Z450 65),Z1751,Z2707,Z3911⟩,⟨(R u15 Z782 15),(R u98 Z1948 98),(R u60 Z2966 60),Z4033⟩,⟨Z1069,(R u98 Z2151 98),Z3467,Z1069⟩⟩,⟨⟨(R u65 Z238 65),(R u60 (R u27 Z1403 27) 60),(R (R u112 Z2487 112) u128 128),Z3817⟩,⟨(R Z590 u11 11),Z1799,Z2756,(R Z3934 u76 76)⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),(R u60 Z3086 60),Z4093⟩,⟨Z1130,(R u123 Z2210 123),Z3542,Z1130⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨Z654,Z1855,Z2804,Z3958⟩,⟨Z962,(R u112 Z2052 112),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4118⟩,⟨Z1182,(R Z2299 u61 61),Z3601,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u27 Z1236 27),(R u112 Z2357 112),Z3706⟩,⟨Z401,(R u34 (R u1 Z1666 1) 34),(R u60 Z2655 60),Z3886⟩,⟨(R Z723 u94 94),Z1905,(R (R Z2935 u59 59) u61 61),Z4016⟩,⟨Z1027,Z2109,Z3363,Z4151⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1322 82),(R u63 (R u15 Z2398 15) 63),Z3787⟩,⟨Z460,Z1768,(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨(R u112 (R u96 Z819 96) 112),Z1971,(R u60 Z2978 60),Z4055⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3495,(R u18 Z1081 18)⟩⟩,⟨⟨Z262,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2512,Z3828⟩,⟨(R u15 Z622 15),(R u34 Z1810 34),Z2768,(R Z3939 u76 76)⟩,⟨(R u82 Z912 82),Z2015,(R u60 (R Z3095 u59 59) 60),Z4103⟩,⟨(R (R Z1151 u31 31) u55 55),(R u60 Z2226 60),Z3572,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z333,Z1506,Z2604,Z3862⟩,⟨(R Z666 u79 79),Z1866,(R Z2881 u55 55),Z3985⟩,⟨(R u18 Z972 18),Z2060,(R u63 (R u60 Z3265 60) 63),Z4123⟩,⟨Z1189,Z2309,Z3632,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
