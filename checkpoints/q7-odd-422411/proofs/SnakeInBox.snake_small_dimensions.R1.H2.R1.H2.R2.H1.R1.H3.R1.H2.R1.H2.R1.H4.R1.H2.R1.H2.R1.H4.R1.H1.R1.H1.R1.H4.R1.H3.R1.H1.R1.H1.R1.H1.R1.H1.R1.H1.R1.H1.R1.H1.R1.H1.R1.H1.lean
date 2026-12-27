import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119857237147676) (lf 90119) (lf 90119)) (lf 166029477330958) (lf 50033618214931) (lf 1990771)) (node (node (lf 5301723143) (lf 138553095848026) (lf 5301723143) (lf 5301723143)) (lf 100617260679318) (lf 66526963769417) (lf 3129438)) (node (lf 88520954929289) (lf 1745097) (lf 139103322218709) (lf 3506491)) (node (lf 1008911880453062800) (lf 13758980237) (lf 1071984270166999238) (lf 3408241))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 106114751733905) (lf 1089990970819895442) (lf 68727597867123)) (node (node (lf 114909770817673) (lf 133057014022256) (lf 114909770817673) (lf 114909770817673)) (lf 66524279119897) (lf 136904298930377) (lf 3383707)) (node (lf 3959644179) (lf 118211393151111) (lf 6376087639) (lf 3260741)) (node (lf 100616656707719) (lf 131405666967755) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 900812294652502150) (lf 117660629778496) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225878437907) (lf 16443449557) (lf 1135043461982863540)) (node (lf 14161191059) (lf 12550815914) (lf 122610379350171) (lf 3490079)) (node (lf 1286173) (lf 14027399367) (lf 1585320401457348688) (lf 3359063)) (node (lf 15637749927) (lf 53331750412305) (lf 1639378441399271468) (lf 100065222246416))) (node (node (node (lf 86321394720907) (lf 136353267253326) (lf 86321394720907) (lf 86321394720907)) (lf 7852171315) (lf 999917878962176198) (lf 136905574121688)) (node (lf 100615582834823) (lf 68723839311901) (lf 68725718605853) (lf 3506479)) (node (lf 19193905178) (lf 120410416455883) (lf 1884387) (lf 3490145)) (node (lf 4094042157) (lf 132505178595473) (lf 1657386792527921200) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (lf 4362477609) (lf 12470512453668838203410) (lf 1666395641519816754)) (node (node (lf 79174434898054) (lf 133055940280416) (lf 79174434898054) (lf 79174434898054)) (lf 12282282134) (lf 123709622509781) (lf 3187075)) (node (lf 119307280490633) (lf 47834058006599) (lf 139103322218653) (lf 3309885)) (node (lf 1417385) (lf 15906611405) (lf 1071983720075411622) (lf 3506545))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 864788446778294416) (lf 6241820755) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 138554706460786) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279021593) (lf 9150593986187843240136) (lf 3277077)) (node (lf 6107389979) (lf 1035941177416278150) (lf 778319) (lf 3211591)) (node (lf 126455112851590) (lf 8781650092566125297862) (lf 136905372803273) (lf 3375485))) (node (node (node (lf 5033287691) (lf 1572928) (lf 5033287691) (lf 5033287691)) (lf 133603213615283) (lf 16443416725) (lf 2039929)) (node (lf 12013756563) (lf 102816283967642) (lf 120410684874907) (lf 3227941)) (node (lf 88521223397517) (lf 14564335817) (lf 123710025179345) (lf 3277145)) (node (lf 1044931881915957384) (lf 62128917192777) (lf 139104127393965) (lf 117657408552976))) (node (node (node (lf 112710479093899) (lf 126458199326806) (lf 112710479093899) (lf 112710479093899)) (lf 4094074901) (lf 999917878962077846) (lf 68727329235005)) (node (lf 118209782145159) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3309875)) (node (lf 106113677893785) (lf 113263389532298) (lf 1612345848116297766) (lf 3342691)) (node (lf 11879686315) (lf 132506252353737) (lf 132507192107217) (lf 123155503644696)))) (node (node (node (node (lf 2617319431) (lf 102266795671606) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 133605361361107) (lf 134706483585203)) (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 136904298930391) (lf 3285391)) (node (lf 972865490711134344) (lf 12027664488512367419398) (lf 8265136760400524181660) (lf 3440961)) (node (lf 1368103) (lf 1695823) (lf 66527500755017) (lf 3424627))) (node (node (node (lf 92918464454791) (lf 123157785346106) (lf 92918464454791) (lf 92918464454791)) (lf 1080969475564830864) (lf 7852499029) (lf 136905641320661)) (node (lf 1204243) (lf 33539064487963) (lf 1794139) (lf 3522841)) (node (lf 102814874558603) (lf 5973286983) (lf 14967070935) (lf 3359055)) (node (lf 3825606697) (lf 8781650092566125265038) (lf 1117024664621465768) (lf 3383707))) (node (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (lf 133603213598867) (lf 1540282755513507910) (lf 1693419988130267224)) (node (lf 10182981059645553156114) (lf 68723839311931) (lf 999920078253801626) (lf 3162407)) (node (lf 121506840682645) (lf 14564270217) (lf 123709622460577) (lf 3490139)) (node (lf 1342104577746755594) (lf 123709085573325) (lf 16175194319) (lf 1179664))) (node (node (node (lf 918828892453707914) (lf 136353804124246) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443154581) (lf 66526426882133) (lf 1711436585662906428)) (node (lf 963870386017198214) (lf 175926223011888) (lf 123709890977997) (lf 3522871)) (node (lf 123708011454621) (lf 6241755211) (lf 128108608643271) (lf 3211625)) (node (lf 15906250925) (lf 8855446076609906966728) (lf 132507057856689) (lf 133051108442136)))) (node (node (node (node (lf 10134560903) (lf 119858981978166) (lf 10134560903) (lf 10134560903)) (lf 62126769446929) (lf 133605361344659) (lf 134156727763122)) (node (node (lf 114909770817679) (lf 1966192) (lf 114909770817679) (lf 114909770817679)) (lf 66524279136297) (lf 136903762043033) (lf 3449251)) (node (lf 1946378251) (lf 113812943986823) (lf 6510338139) (lf 3547567)) (node (lf 3691307015) (lf 12322848423588720623630) (lf 13282160193960348811304) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 133053390143546) (lf 92919001391241) (lf 92919001391241)) (lf 63225878454323) (lf 14832804051) (lf 139104933028053)) (node (lf 5570256915) (lf 1414163272302936090) (lf 12765570287955625001034) (lf 3359007)) (node (lf 120409073868939) (lf 5436416009) (lf 1843297) (lf 3178833)) (node (lf 7046897705) (lf 62127843434573) (lf 1941613) (lf 3506559))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 122610110881943) (lf 136905641238745)) (node (lf 954862087250813074) (lf 35738221977629) (lf 53332555817045) (lf 3326251)) (node (lf 990879889489084556) (lf 50033081294923) (lf 1013431976714698912) (lf 3375457)) (node (lf 12483649674) (lf 132505178595529) (lf 62129722695729) (lf 138548129792016))) (node (node (node (lf 5301739535) (lf 1785946) (lf 5301739535) (lf 5301739535)) (lf 170428060852274) (lf 53332287348761) (lf 16980541676)) (node (lf 1261056277933662216) (lf 12953452704) (lf 121510733455517) (lf 3309881)) (node (lf 123708011454609) (lf 6241755149) (lf 131407143526599) (lf 3309933)) (node (lf 3288653839) (lf 1728595) (lf 1085498367919587504) (lf 102265050841116))))) (node (node (node (node (node (lf 141838208024582) (lf 123155772080156) (lf 141838208024582) (lf 141838208024582)) (lf 166029074677774) (lf 63227757748243) (lf 64329148424243)) (node (node (lf 647183) (lf 126458870415456) (lf 647183) (lf 647183)) (lf 12282380454) (lf 66526963769369) (lf 1958111)) (node (lf 119307817394327) (lf 1745101) (lf 123709890928797) (lf 3522875)) (node (lf 1008911880453030032) (lf 14832771277) (lf 1071984270166999206) (lf 3441009))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 132504104607913) (lf 1089990970954113170) (lf 66528306159701)) (node (node (lf 114910844690577) (lf 136355548954736) (lf 114910844690577) (lf 114910844690577)) (lf 35737953443865) (lf 123709622395033) (lf 3260681)) (node (lf 6107127827) (lf 127007486173319) (lf 778331) (lf 3293509)) (node (lf 127005875314855) (lf 131405666967751) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 1138699) (lf 119859653066816) (lf 1138699) (lf 1138699)) (lf 11289920815357093109778) (lf 14564368533) (lf 1117027414004367540)) (node (lf 10403111059) (lf 12550815898) (lf 121510733439179) (lf 3522847)) (node (lf 51131384569883) (lf 14564270279) (lf 1585320401457315920) (lf 3424599)) (node (lf 11879653513) (lf 62127843434513) (lf 139104396091597) (lf 102264245534736))) (node (node (node (lf 95117487743115) (lf 138552290541646) (lf 95117487743115) (lf 95117487743115)) (lf 4094107701) (lf 8191327264458147414166) (lf 16712007896)) (node (lf 118207768879239) (lf 68723570810909) (lf 68725987057749) (lf 3522863)) (node (lf 157236471218190) (lf 113813212455051) (lf 1982691) (lf 3514795)) (node (lf 7315267629) (lf 132506252353741) (lf 1657386792527724592) (lf 113259898847256)))) (node (node (node (node (lf 9799024774) (lf 133051376877596) (lf 9799024774) (lf 9799024774)) (lf 4362477585) (lf 120410953392339) (lf 1666395641519685682)) (node (node (lf 113259362508938) (lf 136354475212896) (lf 113259362508938) (lf 113259362508938)) (lf 100617260679318) (lf 136903762043093) (lf 3195139)) (node (lf 720660063086346376) (lf 56630687899719) (lf 139103053717661) (lf 3350935)) (node (lf 1482921) (lf 14832738445) (lf 1908841) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 113262180548666) (lf 40133852274697) (lf 40133852274697)) (lf 1080969475564863656) (lf 7852433491) (lf 13724936101522781667380)) (node (node (lf 7674638256168252850316) (lf 138555109113976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 94300641405253634983526424) (lf 8265118743802991411352) (lf 3375385)) (node (lf 85232590957988797898440714) (lf 1035945575462789254) (lf 15101321435) (lf 3293511)) (node (lf 1384489) (lf 8191291231262545068174) (lf 136905372803241) (lf 3391869))) (node (node (node (lf 9597722763) (lf 131954281152576) (lf 9597722763) (lf 9597722763)) (lf 102816619585683) (lf 1761367) (lf 66528306077785)) (node (lf 14161240211) (lf 35738222026805) (lf 999920078253867210) (lf 3260709)) (node (lf 121506840682651) (lf 15638077641) (lf 123710025113761) (lf 3359067)) (node (lf 1400875) (lf 53331750363153) (lf 131957301805228) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 1753174) (lf 95118293082253) (lf 95118293082253)) (lf 7852236853) (lf 999917328870719638) (lf 68726792364093)) (node (lf 819738705199775878) (lf 1581121) (lf 68725987057693) (lf 3359031)) (node (lf 123705863938201) (lf 119860459298954) (lf 1612345848116068390) (lf 3424615)) (node (lf 11611234445) (lf 123709085524113) (lf 132507192107185) (lf 126454038577176)))) (node (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 62126769446957) (lf 133605361377491) (lf 133605898215603)) (node (node (lf 10035389090457605750796) (lf 133056342933606) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35737953558553) (lf 123709622509721) (lf 3293443)) (node (lf 972865490711117960) (lf 12027736546106405347334) (lf 9298154428528259072156) (lf 3473729)) (node (lf 3691323431) (lf 44535523106831) (lf 66527500754985) (lf 3539315))) (node (node (node (lf 110510650499207) (lf 126456320278586) (lf 110510650499207) (lf 110510650499207)) (lf 1466419) (lf 6241820693) (lf 136905641320629)) (node (lf 1812111379) (lf 33539064422427) (lf 51133398278219) (lf 3244315)) (node (lf 120407060603019) (lf 7047028807) (lf 14967070927) (lf 3457359)) (node (lf 3288670217) (lf 8781650092016033906830) (lf 1080992019110232232) (lf 3408255))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 837769598330101906) (lf 1540282755446358086) (lf 1693419988130267192)) (node (lf 86321931657363) (lf 33539064504349) (lf 990912328639266970) (lf 3309863)) (node (lf 720662262378037388) (lf 15638012041) (lf 1013431976714764496) (lf 3539291)) (node (lf 102815948431499) (lf 132505178595533) (lf 16040911055) (lf 131951059927056))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 134152566751380) (lf 48934106603545) (lf 1711436585126035516)) (node (lf 963870385950048390) (lf 175926222979120) (lf 139103322218715) (lf 3178809)) (node (lf 106113677861009) (lf 6241787981) (lf 131407277777095) (lf 3309929)) (node (lf 15906218125) (lf 8265082710607389065360) (lf 132507057660081) (lf 136349643374616)))) (node (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 1089990970954121427) (lf 1099011914909499570)) (node (node (lf 97317584773261) (lf 1982578) (lf 97317584773261) (lf 97317584773261)) (lf 66524279136281) (lf 136904298930389) (lf 3482023)) (node (lf 3959660571) (lf 127008023060679) (lf 6510338135) (lf 3178821)) (node (lf 6912663591) (lf 12322848423588720590862) (lf 13282196222757367775272) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 32439284424723) (lf 16443416787) (lf 139104933028021)) (node (lf 5570453523) (lf 1414162721943142426) (lf 12765570287955625000986) (lf 3408159)) (node (lf 837755303000948874) (lf 7047159881) (lf 53332555800657) (lf 3211601)) (node (lf 7046766601) (lf 53331750412361) (lf 68727060930637) (lf 3539327))) (node (node (node (lf 13624369291) (lf 1687630) (lf 13624369291) (lf 13624369291)) (lf 3825639475) (lf 119311441649815) (lf 136905574121688)) (node (lf 954862087519248530) (lf 68723839311925) (lf 53332555817037) (lf 3359023)) (node (lf 990878240020267148) (lf 50033081278475) (lf 1013431976446263456) (lf 3408225)) (node (lf 1417261) (lf 114912858284177) (lf 62129722499121) (lf 85772107743256))) (node (node (node (lf 122891) (lf 131956025983066) (lf 122891) (lf 122891)) (lf 170428060852262) (lf 66526426882121) (lf 16980541660)) (node (lf 88520954929301) (lf 12953452704) (lf 139103053766861) (lf 3326265)) (node (lf 864779649611399312) (lf 14027432139) (lf 131407143526567) (lf 3342701)) (node (lf 2886000655) (lf 50033618231379) (lf 1085498367919390896) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 63228026183699) (lf 63228563054643)) (node (node (lf 113809185431691) (lf 1835104) (lf 113809185431691) (lf 113809185431691)) (lf 12282380438) (lf 66526426767385) (lf 1949918)) (node (lf 119307280507017) (lf 14228750536) (lf 139103322218701) (lf 3244349)) (node (lf 368681) (lf 15906513101) (lf 1044962122311188646) (lf 3457393))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 132503030800529) (lf 1744981) (lf 66528306159669)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 66524816023593) (lf 136904298930329) (lf 3457297)) (node (lf 3959644171) (lf 127008023044231) (lf 6376054863) (lf 3342661)) (node (lf 127005875298439) (lf 131405532717255) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 1812062219) (lf 123158187999296) (lf 1812062219) (lf 1812062219)) (lf 102816619602099) (lf 16443482325) (lf 1135041812513849524)) (node (lf 12013723795) (lf 12550750362) (lf 121510733439131) (lf 3178789)) (node (lf 10478164998020038606868) (lf 15638012103) (lf 123710025212113) (lf 3490135)) (node (lf 15637815465) (lf 62128917192781) (lf 139104396091565) (lf 105562780467216))) (node (node (node (lf 112709673787531) (lf 119861129461846) (lf 112709673787531) (lf 112709673787531)) (lf 3825639445) (lf 999917878962176150) (lf 2072701)) (node (lf 118209782161559) (lf 68723570745373) (lf 53332555767837) (lf 3162419)) (node (lf 19193905166) (lf 120410282221707) (lf 1892455) (lf 3539297)) (node (lf 4094009357) (lf 123709085556881) (lf 1657386792259289136) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 7583834161) (lf 133605092925651) (lf 1666395090623021106)) (node (node (lf 113259362508934) (lf 138553498501216) (lf 113259362508934) (lf 113259362508934)) (lf 35737953558581) (lf 119311441764505) (lf 3219847)) (node (lf 972865490711134356) (lf 56630687948871) (lf 139103053652125) (lf 3375425)) (node (lf 1482925) (lf 15906480269) (lf 66528037642343) (lf 3359091))) (node (node (node (lf 9740205152083657170950) (lf 117660227125306) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1080961228892078224) (lf 5704933397) (lf 13724936103172250435636)) (node (lf 7674638256168252850312) (lf 94300641436780481642561560) (lf 9150562459341049888920) (lf 3424537)) (node (lf 102814874558611) (lf 1646665) (lf 15101321431) (lf 3342663)) (node (lf 3288670247) (lf 8781587041621250719886) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 10403029131) (lf 133053792796736) (lf 10403029131) (lf 10403029131)) (lf 133603213631667) (lf 12617996333166656897094) (lf 66528305946681)) (node (lf 14161436819) (lf 35738222026797) (lf 8191345281055680184474) (lf 3309861)) (node (lf 86322065875085) (lf 14027399305) (lf 123709890961569) (lf 3391835)) (node (lf 3959791659) (lf 62128917192721) (lf 138554371571884) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 12148170901) (lf 1777753) (lf 1711436585663037532)) (node (lf 963853893275631750) (lf 35738222010417) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 106113677893777) (lf 1679437) (lf 1612345298024710182) (lf 3457383)) (node (lf 15906218155) (lf 132505178546321) (lf 132507192074417) (lf 1245208)))) (node (node (node (node (lf 2617368583) (lf 113261912113206) (lf 2617368583) (lf 2617368583)) (lf 35737416572945) (lf 120410953375891) (lf 134156727894226)) (node (node (lf 10035389090457605750792) (lf 136354877866086) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 66524816023607) (lf 136903762043081) (lf 3326211)) (node (lf 1269787) (lf 118211393167559) (lf 9298167940976408625308) (lf 3506497)) (node (lf 6912548903) (lf 43435743043599) (lf 66528037642313) (lf 3309941))) (node (node (node (lf 92919001325703) (lf 1523770) (lf 92919001325703) (lf 92919001325703)) (lf 32439284441139) (lf 7852433429) (lf 139104664576213)) (node (lf 3422724115) (lf 32439015923739) (lf 51133398278171) (lf 3326235)) (node (lf 120409073885339) (lf 5973352521) (lf 14967038159) (lf 3490127)) (node (lf 7046832169) (lf 1712209) (lf 1117020816129196200) (lf 3441023))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 1089971177462849682) (lf 119311441748167) (lf 1693419988130136120)) (node (lf 99516339658901) (lf 33539064438813) (lf 999919527894007962) (lf 3162411)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 8302034753247350751392) (lf 3244381)) (node (lf 12483657899) (lf 114912858316945) (lf 131957436235982) (lf 133050571571216))) (node (node (node (lf 139279) (lf 123159932829786) (lf 139279) (lf 139279)) (lf 1499191) (lf 53332287348809) (lf 139104664527069)) (node (lf 1253401) (lf 1581232) (lf 123709890977949) (lf 3211577)) (node (lf 123705863905425) (lf 7315529805) (lf 131407277777063) (lf 3342697)) (node (lf 1062946280693907596) (lf 8855378520966094717072) (lf 132506789224625) (lf 138548666662936)))) (node (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 981902380739747986) (lf 133605831098546)) (node (node (lf 114909770817677) (lf 2031736) (lf 114909770817677) (lf 114909770817677)) (lf 35737953542169) (lf 123709622493337) (lf 3514795)) (node (lf 6107144219) (lf 118210990497927) (lf 6510338127) (lf 3195205)) (node (lf 6912532487) (lf 12322848423038629232654) (lf 13282196226605859799080) (lf 3424633))) (node (node (node (lf 756688309946753158) (lf 138550948364346) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225878470707) (lf 14295916693) (lf 136905641074869)) (node (lf 10403094675) (lf 102816351084699) (lf 12765570287955624935450) (lf 3440927)) (node (lf 981870491076804746) (lf 5973286921) (lf 12986944728738600517712) (lf 3293523)) (node (lf 11879653543) (lf 62127843434569) (lf 68727060930605) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 4094074931) (lf 118211661586583) (lf 16712106216)) (node (lf 100615582834835) (lf 35738221912093) (lf 68725987057755) (lf 3440943)) (node (lf 990879889489035404) (lf 1486230763086635018) (lf 1013430876934635680) (lf 3440993)) (node (lf 4094009387) (lf 132506252353743) (lf 62129454063665) (lf 100065759117336))) (node (node (node (lf 5301723147) (lf 133055537627226) (lf 5301723147) (lf 5301723147)) (lf 170427993702438) (lf 66526426882073) (lf 16980476124)) (node (lf 84122774184073) (lf 178126521466952) (lf 121510733389981) (lf 3359035)) (node (lf 1008894837687255184) (lf 14832738507) (lf 127008828350631) (lf 3285391)) (node (lf 166029477363750) (lf 63227757764691) (lf 1085498367650955440) (lf 113260167282716))))) (node (node (node (node (node (lf 1204359) (lf 1277980) (lf 1204359) (lf 1204359)) (lf 4362477613) (lf 12470404365078758055954) (lf 1666395641519816786)) (node (node (lf 113809185431687) (lf 131956428636256) (lf 113809185431687) (lf 113809185431687)) (lf 100617260679318) (lf 103972048106303450790821912) (lf 3162371)) (node (lf 119307817394325) (lf 1630279) (lf 123709890863261) (lf 3277117)) (node (lf 160532187676712) (lf 14027432077) (lf 1071984270166769830) (lf 3482023))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 5973385299) (lf 68727597867093)) (node (node (lf 7674566190327676371080) (lf 136355683172466) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524816023577) (lf 136903761928345) (lf 3178773)) (node (lf 6107127819) (lf 963883583378350214) (lf 778327) (lf 3162439)) (node (lf 100066833784966) (lf 131405532684431) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 2885804043) (lf 126456722931776) (lf 2885804043) (lf 2885804043)) (lf 133602945179827) (lf 14832803989) (lf 1135043461982617780)) (node (lf 14161207443) (lf 102816283967642) (lf 121510733373595) (lf 3195173)) (node (lf 88521223397525) (lf 13490512009) (lf 123710025212065) (lf 3211609)) (node (lf 15637749897) (lf 53331750395921) (lf 132507057627309) (lf 113259361976336))) (node (node (node (lf 95118293049483) (lf 123159664394326) (lf 95118293049483) (lf 95118293049483)) (lf 7852204085) (lf 972895731106496662) (lf 68727329366077)) (node (lf 118209782145171) (lf 95509714830349899919687724) (lf 68725987057741) (lf 3277107)) (node (lf 88521223381137) (lf 120410416439435) (lf 57731273482279) (lf 3162467)) (node (lf 7315365933) (lf 132505178579089) (lf 132507192107241) (lf 119856968712216)))) (node (node (node (node (lf 1006706695) (lf 138548935098396) (lf 1006706695) (lf 1006706695)) (lf 7583703057) (lf 118211795902611) (lf 134706483716275)) (node (node (lf 113259295359110) (lf 1884262) (lf 113259295359110) (lf 113259295359110)) (lf 31339772813337) (lf 123709622509769) (lf 3227907)) (node (lf 972861642219094152) (lf 47834057990151) (lf 9298167940976811344076) (lf 3408193)) (node (lf 12081004712) (lf 8707854109071898132620) (lf 62129454243881) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 119859250413626) (lf 84122371432583) (lf 84122371432583)) (lf 1080969475564863632) (lf 6241853525) (lf 139104933028083)) (node (lf 7674638256168252833928) (lf 1531963) (lf 9150593986187708924056) (lf 3490073)) (node (lf 120407060603027) (lf 5436416071) (lf 15101321423) (lf 3342667)) (node (lf 3825541159) (lf 8781650092566125297806) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 133602945163411) (lf 1540282755513507922) (lf 66527500640313)) (node (lf 1220629) (lf 35738222026781) (lf 999920078253867162) (lf 3326245)) (node (lf 121506572230805) (lf 15638143177) (lf 123709890896033) (lf 3440987)) (node (lf 3959775243) (lf 101553901283135817486237712) (lf 16175194343) (lf 126453501706256))) (node (node (node (lf 918828891648401546) (lf 133055269191766) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443154611) (lf 53332287348821) (lf 1711436585663037500)) (node (lf 963870386017198226) (lf 175926223011896) (lf 123709890978005) (lf 3506487)) (node (lf 123705863938193) (lf 5436448843) (lf 131407277777123) (lf 3178857)) (node (lf 11879686285) (lf 132506252353681) (lf 132507057856721) (lf 131951596797976)))) (node (node (node (node (lf 4764852231) (lf 117659958689846) (lf 4764852231) (lf 4764852231)) (lf 62126769446953) (lf 133605092909203) (lf 134156727894194)) (node (node (lf 97317584773263) (lf 138553901154406) (lf 97317584773263) (lf 97317584773263)) (lf 31339772715033) (lf 119311441666201) (lf 3350935)) (node (lf 1946378259) (lf 127007486189767) (lf 1826911) (lf 3522881)) (node (lf 56628540153895) (lf 12322848423588720623686) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 110511187370119) (lf 131953878499386) (lf 110511187370119) (lf 110511187370119)) (lf 63225610018867) (lf 14564368595) (lf 139104664576181)) (node (lf 3422773267) (lf 1414163272303001626) (lf 51133398212635) (lf 3391773)) (node (lf 120409073868947) (lf 7047094345) (lf 1008928926708973774) (lf 3539279)) (node (lf 3825541129) (lf 53331750412365) (lf 1117024664621220008) (lf 3473791))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 1089973376486105234) (lf 119311441748119) (lf 1693419987324829752)) (node (lf 117108525703317) (lf 68723570860061) (lf 1810525) (lf 3244331)) (node (lf 990879889489084564) (lf 1663051) (lf 1013431976714764448) (lf 3318163)) (node (lf 11544125578) (lf 123709085573321) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 5301739535) (lf 126458467762266) (lf 5301739535) (lf 5301739535)) (lf 1396146674501828646) (lf 66526963769431) (lf 139104597410012)) (node (lf 1261056277933662228) (lf 1581216) (lf 139103053766869) (lf 3277113)) (node (lf 123708011454617) (lf 7315628109) (lf 128108608413863) (lf 3244397)) (node (lf 3288686607) (lf 8855446076609772716176) (lf 1085498367919587536) (lf 100066027552796)))) (node (node (node (node (lf 10134610055) (lf 1490998) (lf 10134610055) (lf 10134610055)) (lf 132503030833297) (lf 1089988771796639890) (lf 2007157)) (node (node (lf 97317584773257) (lf 2064508) (lf 97317584773257) (lf 97317584773257)) (lf 66524816023605) (lf 136903762026649) (lf 3547567)) (node (lf 50031738724379) (lf 127008023109831) (lf 794719) (lf 3227973)) (node (lf 10847144912192706764806) (lf 114912858300615) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 900803498022609030) (lf 113262583201856) (lf 900803498022609030) (lf 900803498022609030)) (lf 63225610002451) (lf 14832836821) (lf 139104664330421)) (node (lf 12013707411) (lf 102816283967642) (lf 12765570287405265141786) (lf 3473695)) (node (lf 981886983751221386) (lf 7047028745) (lf 1585320401457348696) (lf 3342675)) (node (lf 11342766217) (lf 62128917192783) (lf 1639371844329504812) (lf 85771570872336))) (node (node (node (lf 7453250302387237781643) (lf 133054732320846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3557187605) (lf 122609976533143) (lf 16712106200)) (node (lf 118207768879251) (lf 68723839311917) (lf 53332555816989) (lf 3457327)) (node (lf 19193348110) (lf 1486237360156401674) (lf 23757373539) (lf 3473761)) (node (lf 7315234859) (lf 123709085573265) (lf 1657386792527921232) (lf 102264782405656))) (node (node (node (lf 122887) (lf 136354072559706) (lf 122887) (lf 122887)) (lf 100617327796375) (lf 66526963769429) (lf 139104597410012)) (node (lf 119307280507029) (lf 1679561) (lf 139103053766813) (lf 3391803)) (node (lf 1008911880453062808) (lf 15906480331) (lf 131407143297191) (lf 3375473)) (node (lf 166029477363726) (lf 63228026216531) (lf 1085497268139327664) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f12456c20f0f99 0xc12457c20f041a 0xd041d748b18692 0x1ec435c48b38766) (w 0x58445bc70d116b 0x1b763cf86dc9173 0x22ee441858d1115 0x163445ec4830fd5)) (q (w 0x23063d8870c917f 0x1fba461c8b705e1 0x231645188870906 0x222463c12902c1) (w 0x1a7c38b48c980aa 0x225445e88828e2f 0xbcc34e8714917b 0x1e7c3ce48cb8d82))) (q (q (w 0x1e743cf8782919b 0x233e09488308f07 0x1e8a468c349095d 0x234e36186550d3e) (w 0x1b6a46ac4970609 0x1e7c3ae48d78f62 0x150a3cec79d11b3 0x163432848db8a3e)) (q (w 0x21dc094883291bb 0x238645a875891bf 0x1ebc34048e382ca 0x1ec43cd48e58d42) (w 0x23a63d887ae91cf 0x23b634088eb8eb2 0x1ec437e48ef8a86 0x22441e687ce8dfb)))) (q (q (q (w 0x1db634d876c91e3 0x1a04474c8e90f35 0x239e47386ea91e7 0x16da47ac34b0b6d) (w 0x7c1d848f78382 0x23ee1bd88b091f3 0x1ec43bf48fd8762 0xf6c18248ff8f5e)) (q (w 0xd8c182490187aa 0x241602d800a9207 0x7f2483c69f0d85 0x72c16249098336) (w 0x58c0ff890b822a 0x1a8435c86db121b 0x1b6e46b877e8d73 0xb02487c1150589))) (q (q (w 0x8341794911849a 0x21ec26f88089227 0x245e3dc8680922b 0x1b0c340869f0f75) (w 0x1b7c3c386be9233 0x247616788089237 0xa1248fc3070761 0xf342a1492181ba)) (q (w 0x249607184689247 0x7d2493c12902c5 0x154042804b0462 0x23f647e83b29253) (w 0x1792494c929031d 0xbcc2a1864f8c9e 0x24ae38687590efe 0xec2496c2510015))))) (q (q (q (q (w 0x1e94372492f87be 0x24c614a82768dcb 0x11a2499c01b0081 0x19e249ac3410692) (w 0x1b2c0c3493783da 0x10dc47d49398d22 0x133c2ab85591277 0x198a49ec52b09a2)) (q (w 0x18bc30c493f8932 0x250e45b81649283 0x1c8417e494585e2 0xf742ad47218d22) (w 0x1a8635087a8928f 0x1c544a4c7630ec1 0x1cce3c387329297 0xfa42ad494d8f6e))) (q (q (w 0x1cd63b18734929f 0x150234cc6990dd9 0x1eb4387495191c2 0x4cc005470f8f56) (w 0x4c40054953825e 0x1d2a4abc12d12ab 0x1bfa3a5c7590f62 0x256635d86ff8f5a)) (q (w 0x255e4ab8953105d 0x1b3c17e86970e49 0x25761eb830492b7 0x155c2ad85050a02) (w 0x258618f83a892bf 0x2a4aec4f112b9 0x1ed43404963882a 0x14141e885588f6b)))) (q (q (q (w 0x257c251849d060a 0x140418249658a5e 0xd8426849678a0a 0x123446a496989f6) (w 0x25ae209846091ab 0x8044b6c69b0dbd 0xc124b8c71312df 0x149c429497387a2)) (q (w 0x174c19549758a52 0x128c24e897292ef 0x1baa4bcc5570ab2 0x239c13d46eb8f62) (w 0x25f6375870c92f7 0x1bba469c8d302bd 0x25fe360827b0d3a 0x1af44c0c79f0e85))) (q (q (w 0x1d024c2c4511307 0x1a6435e47418f62 0x26264bf815e930f 0x1eda4c5c0c301e5) (w 0x80434086df0f0e 0x1b8e34f86e28dbf 0x210440b829510e1 0x263e27d8304931b)) (q (w 0x206c40b84771049 0x26463a08758902f 0x1b024c9c7ad0f55 0x126432f49958d3a) (w 0x26660e0818e932f 0x206c42282951115 0x1bd43d386c69337 0x1d842a046f5830e)))))) (q (q (q (q (q (w 0x1a44373469d8d3a 0xbf2348c6cb0486 0x1a5c36746cb8e36 0x18bc32f4697830e) (w 0xbd40f482c08d9f 0x198c31989988dcf 0x1b1c0c349998cbe 0x1bd4156468d8d1a)) (q (w 0xb0c02c82c08d8f 0x267646b87588deb 0x11924a5c94b05e1 0xdf41b4499f882a) (w 0x268e0e9800a9343 0x2a4d2c5d30ac1 0x18bc30b49a786ce 0x26ae125800a9353))) (q (q (w 0x1a124b8c97105e1 0x146c2a049ad8a5e 0x1cc63d88730935f 0x1eb43a647b18eb2) (w 0x26ce4c3815e9363 0x26d61cd87330d7d 0x26de436859f10d1 0xbda36ec6dd0dd9)) (q (w 0x15c04446ed82ee 0xc124dcc3b10752 0x26ee2ac83a906fa 0x26ea4dec98502c9) (w 0xd9c26549bb87a2 0xb44167880e937f 0xbc446087ae9383 0xb8444f47af8d02)))) (q (q (q (w 0x16342b548c1900e 0x232e46581649387 0x2f4223814f01b5 0x271628f8884829f) (w 0x21d24e3c26d01b5 0x1ee24e4c803023a 0x1b0636087b98ec6 0xb024e5c91902c9)) (q (w 0x92c14249cd848a 0xd3c2fe49cf81ba 0x1a6c3c249d18692 0x2234270887493a7) (w 0xc0c1fb49d59006 0xc8c1d849d78602 0xb14064825493b3 0x1e424eec2c113b7))) (q (q (w 0x4d40be47918f3e 0x27861bd836a93bf 0x17e44f1c3850b99 0x16d42fe49e58bfa) (w 0x133c4d084d493cf 0x27a620583049343 0x27ae0e582330581 0x1a8633886a10f19)) (q (w 0xec23c6c79b0cad 0x1c3417749ed876a 0x27c63d2868693df 0x27ce0c380030d8a) (w 0x19524fac6230ca9 0x1eb43c749f78906 0x27e614a88488f1f 0x8cc14049fb913a))))) (q (q (q (q (w 0x1a1c00142818322 0x7a417a46878d12 0x1e064c987808d13 0x182a4fec0270761) (w 0x239c32b49ff8c42 0x10e428a4a0184f6 0xa4c14a87f29407 0x281e11182f4940b)) (q (w 0x1c0a504c3d90609 0xa6c4fb469f8d3e 0x27de275866c8e07 0x1c4a505c29505e5) (w 0x19ea34dc7850d36 0xf342f247858c3e 0x263e27b898e941b 0x11043214a0f8996))) (q (q (w 0x25f64be82789423 0x26ce14d89b304f1 0x75a509c26f0cf5 0x1d43e64a1583da) (w 0x286626b8784942f 0x19f250dc3210015 0x8f415b4a1d86fe 0x288621d841e943f)) (q (w 0x952511c3d90761 0x17cc2e54a2584de 0x289e2dc867c8be7 0x7fa514c5a10bed) (w 0x111433e46db8db6 0x28b631088629457 0x156c4aec4ef12b9 0xf742a94a2f8aae)))) (q (q (q (w 0x28ce10587d29463 0x22bc5194a35841a 0x28de14d884e9467 0x119418a84890609) (w 0xd0c1944a3988d6 0x11a251dc46b08ca 0x135251ec48f062a 0x1e7c3b54a3f8826)) (q (w 0x290612b82848ed7 0x290e2e9831f0765 0xc124b0c5d312c1 0x25ec3294a4589e2) (w 0x291e21f830492f7 0x292601080290755 0x1192525c3150751 0xd841824a4d8186))) (q (q (w 0x24ee49d8468949f 0x16d2528c37b06d1 0x294e2fb85fb038a 0xc1252ac4410609) (w 0xc1252bc44106a2 0x296e2448a59891e 0x7f252ec32108d5 0x128418246dd8dba)) (q (w 0x298621c830494bf 0x8ba531c4ef1489 0x182a117c2310312 0x8c611e82d70d42) (w 0x198a350c39f08c1 0xf5c4b94a658b16 0x1b6e36d85e292e7 0x299e2e883dd0751))))))) (q (q (q (q (q (q (w 0x29a61eb83d114c1 0xe8e2ad83a308c1 0xbf400189f10e35 0x8d411d89f28e37) (w 0x8ee1f48304846b 0x155a145c24d0515 0xc0c256855b0706 0x172c33b43e985fe)) (q (w 0x29ae00f800a93e3 0x15824adc95b030d 0xd242ab4a6d8b9e 0x82c3e34a6f8ab2) (w 0x9f2519ca330ba2 0xd0c19346dd8dba 0x252e4a5853e94e3 0x1e22539c05b0765))) (q (q (w 0x104c23247898ec6 0x249646a892494eb 0x133c53bc4450c29 0x11e429f4a798822) (w 0x29f6279867a94f7 0x61a53fc0750f81 0xe2c05446918d22 0x238429f4a818706)) (q (w 0x2a1626b81611507 0x133a543c4cb022a 0x582544c4d506fa 0x93430e4a8b8a4e) (w 0x2a3e3d686ba951b 0x23a634088e90ca9 0x23b429f4a918c42 0x2a564d887b29527)))) (q (q (q (w 0x146426e86810972 0xd641ad871a8973 0xd2c1a08586952f 0x132c02d83689533) (w 0x261c0b24a9b899e 0xb841774a9d84f2 0x9bc3088642953f 0x155c0b783f49543)) (q (w 0x2a8e18183010aa6 0x299a552c3890b99 0xd1c0204a678a5e 0x167c2fe4aa7803a) (w 0x2aae0b482f69553 0x1c6a3a6ca8f0e99 0xc12547c40107f6 0x17f2556c4a3093a))) (q (q (w 0xbcc32b82050b16 0x126c52f4aaf854e 0x8ee1f1823a94bf 0x17f42fb81f11549) (w 0x2ac613782c0954b 0x58c559c8e10a85 0x58255ac0770782 0x11e44c24ab78236)) (q (w 0xc7c2354ab99516 0x137425e4abb8a6a 0xec401089b8957b 0x16c02983ae957f) (w 0x12ec3a5853e9583 0x1a0436081628e97 0x1a54385872e8d83 0x1d821aec00306ba))))) (q (q (q (q (w 0x261c13c47618f12 0x1d0c46c853e8f13 0x113c4c181648e87 0x2b0e559816091b3) (w 0x2a4a562c3bf0bbd 0x26140b04ac789be 0x68c2d18582930b 0x2b261dd85428b47)) (q (w 0xbea565c4830a7d 0x6f40d44acd8442 0x1a043dc8744959f 0x1ecc34047b988a2) (w 0x2b4e2758a9295a3 0x2a4a56ac1a10511 0x1eb43d94ad789ba 0x19b43d5c6810f56))) (q (q (w 0x1c9639282fc8f67 0x1d12339c70f0ce5 0x1a7c3dd470f8ec6 0xaee34082bb0e8b) (w 0x2b663b28717153d 0x1eec378c7190de1 0xa6c56dc68104f2 0x1184013846495bb)) (q (w 0xebc01183a895bf 0xc601880a895c3 0x1182571c6f104f9 0xcaa572cadf0652) (w 0x178a573c3a915c2 0xcac1d64ae9877e 0x197a575c6830a6a 0x12442a94aed8922)))) (q (q (q (w 0xa1401281a895df 0x23fc3404af18506 0x1c8c3ab879491ff 0xbea579c2fd0c56) (w 0x26042274af5844e 0x31c1424af78eba 0x2bee2d3866295f3 0x2bf631982470c2d)) (q (w 0xc9a38fc71f05f9 0xc9e2c085830052 0x162257fc3230b11 0x196a47bc58111ee) (w 0x841d84b018b3e 0x19de31786769607 0x19c2582c1c10b65 0x91c30c4b078c3e))) (q (q (w 0x4a425e4b098c66 0x1c8e39182fc9617 0x191a586c5230d01 0x2c3e30a861d04de) (w 0x592588c79d0ca1 0x197a361c7190d86 0x1d8c3a84b13893e 0x2c5609c84d48ea3)) (q (w 0x14fa3a2c7450d01 0x1d1415b4ad995b2 0x2c3447585408e8b 0x2a5425d48eb89ba) (w 0x162c2fc4a958d02 0x14bc5184b0d840a 0x2c5e2c586509463 0x17da58cc31f08c1)))))) (q (q (q (q (q (w 0x25343404b1b8b3e 0x2c7603b8162929b 0xa0a58fc3070735 0x58a590c285004a) (w 0x24ca4dac077136a 0x2fc4e34933837e 0x25a62998968938f 0x258251fc531147d)) (q (w 0x14b457749618a6a 0x2c8e28f816495df 0x29724dfc533137d 0x14b451e4a5d8a6a) (w 0x231e29188c6947b 0x2b52519c2eb1465 0x146455e4ad581c2 0x257e297895e957b))) (q (q (w 0x2ad2551c5031545 0x146456b4ab58a52 0x2ae628f8ab895af 0x1d2a561c51f1585) (w 0x14a44da45198a32 0x26d617f89ba8e97 0xa475c51f11d5 0x1a5400146938d26)) (q (w 0x1a2e34580028d2b 0x61a001c68f0005 0x1b240c3468f8d8a 0x61e36681868d8b) (w 0x1a0217ec71d05f9 0x1edc34046c98f76 0x1ade3d686b68d03 0x1a92356c79f0d59)))) (q (q (q (w 0x1d8c35746a58f0e 0x1ac638c86b08d5f 0x1c9a366c7a50ecd 0x1e9436847198f4a) (w 0x1b563d286d48da3 0xbf2345c7a70d15 0x1e6400142fd8f4e 0x1b163cc86c48007)) (q (w 0x1a8a38ec7990e3d 0x1d5c39546a38efa 0x1c9e3ab873c8e3f 0x1c8a349c7570d25) (w 0x1c2c35a47238eae 0x1b6638586d88d6b 0x1a5237dc70b0df5 0x10ec55046958e16))) (q (q (w 0x17ce1c285f28e17 0x1ee2395c52d1471 0x11c4391473d8a4e 0x6244f3447b88f6) (w 0x294c3abc5cd03e2 0x1d9e17686528ec7 0x264c3cd85e10cde 0x1a0456888e513a6)) (q (w 0x1e1e1c485fa8efb 0x164e2c8859312b5 0xb0a3ccc05903ad 0x2394386479f8196) (w 0x1ba634986e88f4b 0x2a2a3d3c36115cd 0x170c52947ad823a 0x1ee621c8a768f6f))))) (q (q (q (q (w 0x1eee30b843b0c39 0xdaa4ddc5cf0d09 0xec41d489e780ae 0x17f40f885cc9473) (w 0xb7c34b45cd8bee 0x2a863188b0094ef 0x1a6e168869b05e1 0xbc2592c9d30bc5)) (q (w 0x31c20e46738ce6 0x2ca6066841c964f 0xf94595c16f0ab1 0x1e043374b2d8a0e) (w 0x2cbe3d282f28f03 0x19ca598c6950e7d 0x17dc2fe85b9040a 0x3a400546738b3e))) (q (q (w 0xfe42674b3381ce 0xb0a59ac44f022a 0xdec2654b37849a 0x2cee48c8a8a9673) (w 0x11aa59ec41708d5 0x126c5504b3f864a 0x245c4ca81609683 0x2d164c986709687)) (q (w 0x19c25a3c71705dd 0x2d1435d4b498f52 0x1e963d282ee968b 0x2a5a5c43b0cf5) (w 0x88c0c74b4d8042 0xc3c1848a96969f 0x2d4e23e88d896a3 0x1de62df87230ef1)))) (q (q (q (w 0x1dc42cc4b5583ce 0x1cc48f468d8d1a 0x384005477188a2 0x2d5e2958a9a923f) (w 0x2d662de85bb12b5 0x2d6e34a872d0625 0x13425aec6390cf5 0x138425d4b5f822a)) (q (w 0x33457c44e1823a 0x2d8611982c295f3 0x2f406c4b63822a 0x11aa5b2c15d02b2) (w 0xe1433e4b678046 0x2dae0dc859896d3 0x2db6285850d0609 0x87c0c74b6f8cfa))) (q (q (w 0x31c2104b71844a 0x16fa5b9c46908c2 0x16842c045bf8eee 0xb0a3bbc31b0b9e) (w 0xd2c2fc4b7584de 0x99c3154b778bf6 0x103430a462b8cae 0x18ac3284b798c6a)) (q (w 0x2dee07284688c57 0x61a5bec6370c2d 0x16842e64b7f854a 0xda25c0c5cf05fe) (w 0x2dac32a4b8386fe 0x31c0054b6b8ca2 0x2e1e110818e970b 0x13b638e875509d9)))))))) (q (q (q (q (q (q (q (w 0x182430380bb080d 0x181e1c080a6880f 0xc1238ec0e9167d 0xd5c1cc47558eee) (w 0x16241a28582967f 0x2bde57b853e9713 0xb0a5c5c05d03ad 0xc942344b8d826a)) (q (w 0x2e3e4a88160864b 0xb125c8c70d05e5 0x37c0054b938262 0x32c20f4b9581c6) (w 0x8ec2ac4b9789a2 0x2e6e16887ae9733 0x1e7a5cec64d0ce1 0x7a43cc4b9f819a))) (q (q (w 0x2e8e2dd85de9743 0x14b45cc84890aad 0xc0418d8b72974b 0x2ea61b484d0974f) (w 0x2a6c20f80090196 0x2eb612682829757 0xc125d7c78511d1 0x19725d8c4fd09f2)) (q (w 0x264c3388bb38c3e 0x19cc1da85410eb6 0x1a7448b46738b3e 0x160401481a68d3b) (w 0x11b432f4bb58b06 0x114a5dcca93176f 0x16a41824bbb8806 0x12542458304977b)))) (q (q (q (w 0x2f062d28580977f 0xc12192c0e90649 0x198a5e1c4a7093e 0xe0c4584bc58b3e) (w 0x16a433148b1887e 0x2f26322865e978f 0xbba5cbcb970995 0x4bc2674bcb85a2)) (q (w 0x2f3616882f0825f 0x19ea5e7c63b0cb9 0x162c2b54bd18c76 0x2f5612282c297a7) (w 0x17925ebc63b031d 0x62c322469b8d36 0x14b45b94bd98b66 0x2f761da85fc97b7))) (q (q (w 0x197a5efc02714e1 0xdfc2654be18c66 0xe0c1824be38712 0x18cc124861897cb) (w 0x2fa62e2867897cf 0x2ca630a8b290c2d 0x16025f5c24d15e1 0x2b9a5f6c5d3063e)) (q (w 0x2e5a573c3a90686 0x158c2c44bef86c2 0xc8447c846897e3 0x2fce31c865e91f3) (w 0x2fd604380850015 0x2fde2d5859f0351 0xc125fcc6390609 0xc0c5f74bfb96ba))))) (q (q (q (q (w 0x2ffe06282c297fb 0x2dca600cbb109a1 0x19c2601c301062a 0x1e7429f4c058c42) (w 0x301e17e87288f3b 0xbda604c3010a21 0x85c34b4c0b82e6 0x840d342138426)) (q (w 0x303e0b682f6981b 0x161a608c37d148d 0x3242674c138b16 0x105c0738464982b) (w 0x30663188614982f 0xdfc2fb4c1b881a 0x28261e98a08983b 0xc141ec85a90b99))) (q (q (w 0xf645254c1f8ba2 0x25844f383b09497 0xc0c25449e7863e 0xdfc3ab44a985fe) (w 0x307660e85cc8eaf 0x29823abc75714a5 0x1c8c3ca4a6186fa 0x30863b085428f2b)) (q (w 0x4ba57fc1a515fd 0xc8c2c3412f8832 0x10dc2104c23834a 0x11a40638b18984b) (w 0x23da613c31f0a6a 0x150a614c581069e 0x187c3054b119622 0x30b62e1867c9857)))) (q (q (q (w 0x2f02617c5c5031d 0x69a5e0c5d3062e 0x169c32e4c31837a 0x30d6181836a9867) (w 0xbca61bc3030b95 0x1c342a186570bba 0x1ed44728949119a 0xed45614c39922e)) (q (w 0x30f63b085e49877 0x113a61fc3cd1246 0x16342f24c4187fe 0x31161a18a389887) (w 0xffc46c4c4785fe 0x104c18a846091b3 0x311e2e88c469893 0x259a625c63b0cbd))) (q (q (w 0x31362ad85590942 0x2d3a627c6370cf5 0x1a7c15c4b4f843a 0xc141c485f68573) (w 0x314e066841e98a3 0x1a1262ac3d114bd 0x7c433c4c578baa 0x316e10282f498b3)) (q (w 0x197462ec4410c89 0x31861c0806e98bf 0x194a631c1e903ad 0x945c24c659336) (w 0x319e1908468970b 0x252a56cc4eb15b1 0x2092634c2e109d6 0x120c56b4c6b854e)))))) (q (q (q (q (q (w 0x11a421b88fc98db 0x2d62637ca5d0642 0x256a2cac5950b2e 0x49434a459788fe) (w 0xb6c1774c718242 0x99c3384c73853e 0x81c104868e84cf 0x48c093869298eb)) (q (w 0x141c281830498ef 0xb2c14e82ee98f3 0x81c104818698f7 0x31fe09a82c498fb) (w 0x1852618c0211861 0x1072640c441086e 0x1241ae4c83886e 0xd7621f8a448093))) (q (q (w 0x291626880cb0995 0x18aa593c437164d 0xf7c2ac462b8f2a 0x2ac0e18aa68f2b) (w 0x2f40ae4aa7814e 0x7c433e4c8582b2 0x9243198616990f 0xb1406482c09913)) (q (w 0x47429181629917 0xc8404383aa991b 0x324604383b0991f 0x263c2674c938642) (w 0x325e0c88200992b 0x2f663318bd90cbd 0x11a264bc6e3192d 0x187264cc461170a)))) (q (q (q (w 0x3140054c9b8ac2 0x134421c8be4993b 0x9bc1294be589aa 0xec264fc61d0c2a) (w 0x7b40c749e193c2 0x24ee49d83b09943 0x1872651c4130c39 0x3296209861504de)) (q (w 0x1872653c1dd13e5 0x32a62098ca504a6 0x69a655c9c11069 0x32b62c085890382) (w 0x11a2657c2cf05e1 0x32c61908a5d086e 0x82c44383e10f99 0x174c4ec4cb3841a))) (q (q (w 0x32d618f858893b3 0xecc1d7834117c9 0x32e634c827c996f 0x32b265dc31b0609) (w 0x62c5204cbd863e 0x27ca520c2890352 0x14420cac19d032a 0x19ec33c819d8712)) (q (w 0x95c137865c997f 0x187c3c085e09983 0x1e06331865f0b16 0x7f2661c78f0c15) (w 0x8f413b4cc58dc6 0x290c49d8aba998f 0x87417a493b863e 0x332e0f481d49993))))) (q (q (q (q (w 0x33360f681f300bd 0x162601080230b11 0xc12667c6210ca5 0x82c5e64cd192d2) (w 0x107c21c84d099a7 0x7c42e54cd5962a 0x336617a867919af 0x1a1266dc439083d)) (q (w 0x66c4414cdd8ba2 0x174418c8a2299bf 0x17341a283b09447 0x3252670c5d107b2) (w 0x338e18084f71696 0x1972672c59f0b05 0x140c4b94ce78882 0x33ae2ab8ce98ab6))) (q (q (w 0x1562676c28d13e5 0x172433e4cef9822 0x33ce1bf836a99e3 0x156267ac36b0765) (w 0x271428b855718aa 0x33e61be836a99ef 0xcaa67dc6010ac5 0xd0c1954cfd868a)) (q (w 0x34062d485f699ff 0x1d43e34d038ba2 0x12444ba4d058106 0xf0c2f24975938a) (w 0x342604189ca9a0f 0x1ff266fccdf1035 0x2022685c82b0236 0x14fa686c8370236)))) (q (q (q (w 0x4744044d0f89d6 0x344e106883e9a23 0x177e2ef85e1077e 0x19f268ac083107d) (w 0x34662dc8d1789ae 0x346e26284390841 0x19f433c84450c85 0x1e763ce86549a3b)) (q (w 0x347e423830d1081 0x190a690c4390839 0x24dc0eb4a2b9456 0x34962b185849a47) (w 0x2172320ca2b0c81 0x203a515c3c1079a 0x1f6a693c4dd09be 0x1f9a694c80d0906))) (q (q (w 0xc12695c87f0906 0x13ac440440f881e 0x217a693cd271002 0x188444d4a2d945a) (w 0x1f6431087d49a5b 0x34c624187ec9a5f 0x2c3a699c5eb0cf1 0x75c15f4d359902)) (q (w 0x34de0f4818e857f 0x310269cc62f0cf1 0x7a416247438e86 0x19e41c485ca9a77) (w 0xc042894d3d8cf6 0x349c4ea451385fe 0x119456f80ea93ab 0xf941f583049a7f))))))) (q (q (q (q (q (q (w 0x259c4c7851087cb 0x35062228b6d0706 0x197432f834f1609 0xc0458286629a87) (w 0x35166a186450882 0xb0a6a3c30307e5 0x35261378ab100b2 0x17826a5c3bf0a81)) (q (w 0x353e1068d4d8b1a 0x2e026a8c225031d 0xb26a9c3010476 0x150c1cd833d0026) (w 0x28a2016c3c1012a 0x16a42ff4a298b9e 0x19e46a0867c9aab 0x167c2e785f89a83))) (q (q (w 0x356602d813a9aaf 0x17ec2ff85cf0b69 0x356e31d86788b6b 0x357629c89c51525) (w 0xc126afc23b0aa5 0x4d42674d6187da 0x2dcc00383289ac7 0x16941824d658842)) (q (w 0x35a602d813e9acf 0x1a126b5c8ff0bc1 0x1a0c1d64d6d8ba6 0x2bac1d743ab8756) (w 0x35be2e885fc875b 0x35c62e885d30b65 0x35ce41d847d0fbd 0x35d6412847d0fb9)))) (q (q (q (w 0x35de23b847d0fd1 0x35dc3f984791115 0x219c24187e49aef 0x184406682568fcb) (w 0x1f944384d7984de 0x11e442947e59aee 0xd4c0544d7b8fc6 0x11841a28ae49afb)) (q (w 0x221423c87ec9aff 0x95a6c1c86b1b03 0x36161448283018a 0x27c6181850113e1) (w 0x19f4026838d00dd 0x253a037c15702ba 0x34126c3c2ff155a 0x33826c4c3dd07de))) (q (q (w 0x16ac4f24ce185fe 0x11841a2866293cb 0x36361e087d09b17 0x363e23686630fc9) (w 0x178a479c8f311b9 0x364626b8a27944e 0x2e1a6c9c63d0609 0x13d449e4b878436)) (q (w 0x156424489729b2b 0x366652d855a9b2f 0x9ca6cdc0d50225 0x19c406782330c3e) (w 0x1bfc4c98145056e 0x1a52067c2d70d6e 0x150a139c72500f6 0x18fc1824d9d877e))))) (q (q (q (q (w 0x367e5e18d9a8c7f 0x12aa1aec48f06b9 0x17ca6d0c2ff0606 0x115c59345f383e2) (w 0x346e0658d1a964f 0x25aa630c05118c1 0x173c58d496b8a62 0x290e29a8a429637)) (q (w 0x2c62566c1731599 0x148c5854b198a6a 0x292e29a8a4a9617 0x323a649c5351925) (w 0xf646814c8f8a6a 0x32c629a8cb09a07 0x31026d1c527089d 0x174c65a45218a42))) (q (q (w 0xe8e29a83a29883 0x2c72270c52309c1 0x148c4934b1d8a52 0x23e629a88f8924f) (w 0x2eea601c5351805 0xd246234bbb8a4e 0x312629a8c48988f 0x245a65ac52702c9)) (q (w 0x12546c54da58a3e 0x26d618189b49b17 0x24ea4f3c53513cd 0x174c65e493b8a6a) (w 0x27960c489e4997b 0x2d4a3d3c2ff0f4d 0x148c46c4b538a4e 0x32de2998cb691b3)))) (q (q (q (w 0x2cea4dec5271379 0x173c3394b3b8a4e 0xb628e802c8ce7 0x22e04580050119) (w 0x236077800701e1 0x300a077c5d11495 0x14746a540f1892a 0x26d629789b49497)) (q (w 0x24ea4f3c5d313cd 0x14cc3d3493b8ba6 0x300e29a8c6e8f4f 0x172a637c2cf0f5d) (w 0x131c1b54d4b83da 0x191c30b4da780b6 0x7c5b346178f76 0x14003813a96cf))) (q (q (w 0x36ae26b84ce9b53 0x1f626d6c1e712b5 0x6a26d7c8630782 0x225a6d8c257000e) (w 0xa226d9c863061a 0x2e242db4db5803e 0x163445545b78b06 0x291c2ad4b89912e)) (q (w 0x215a6dbc3e90ab2 0xa121e1c7cd0786 0xa0a6dcc65d04de 0x16344534dbb848e) (w 0x163444e4dbd9126 0x21d429088669b7f 0x63a6e1c8891b83 0x18844394dc584de)))))) (q (q (q (q (q (w 0x30c09e4dc790de 0x372e29584d09b93 0xafa6e6c38d00e1 0xb0a15fc0090186) (w 0x6344e687998f32 0x373e0728284939b 0x15826e8c5c50cf9 0x9345d686170346)) (q (w 0x17143208be89ba7 0x37560f682c08c83 0xbda6ebc4c308c1 0xb940c34dd982f2) (w 0x376e122818e85cb 0x22826eec43b0c89 0x1c1a6efc8a50c42 0x16c09e47079272))) (q (q (w 0x2f626f0cc8b058a 0x1b643924de3888a 0x379629984d48db3 0x2b7a6f3c4130c29) (w 0x45c34a4de98826 0x4d42684deb8232 0x63c6ed89cc9bdb 0x2c1e583865e9bdf)) (q (w 0x37c610d82211bb5 0xa126f9c0270511 0x37d61268bad004a 0x940d08ddb0509) (w 0x37e6373818e9bef 0x19ea6fdc16d0459 0x291a6fec70b1a36 0x291e232846b0686)))) (q (q (q (w 0x190a6ffc5090279 0x30de69e8d1d186e 0x3782700cbe30b95 0x846da44c7898e) (w 0xd2c1a486629b6b 0x381618c83aa9c07 0x1244703c4a501d9 0x93412286449c13)) (q (w 0x383606182849c17 0x383e61b81f11a39 0xa12708c00903ad 0xfe46d54e1381ce) (w 0xa240d18dda9b57 0x1eac6024e15850a 0x317e62f8662980b 0x3a41444e178b56))) (q (q (w 0x2d264728b489c33 0x280270dc5350d09 0x26b2500c29b08fa 0x8f413c49ad8ba6) (w 0x16402e8a3e9c3b 0x309e613800a9c3f 0x388623084c30751 0x6dc19e846f12b5)) (q (w 0x236c2a0837903ca 0x24c04a82f105e6 0x22d4352870d0eb2 0x246449340938d7e) (w 0x14c429a8854812b 0x21640cd8814836f 0xcf608d880083cb 0x19721bcc163124e))))) (q (q (q (q (w 0x17c617a86790be2 0x17c2711c59f1769 0xbd410e8a0717ae 0x2ece2c58bb28be3) (w 0x19725ebc11b100d 0xc3455c4e258c5e 0x4a419e4ab990b6 0x389e11e8834867b)) (q (w 0x22243f884831525 0x120c44e4e29938a 0x38b608e87f89c57 0x1b7a4cec99d03fd) (w 0x26544934e2f8336 0x38ce03a87d09c63 0x2252662ccc50d91 0x160a71ac8250336))) (q (q (w 0xf846b74e378b9e 0x2a2452384ce9c73 0x25aa71dc5310826 0x25aa71ec345069e) (w 0x35fa71fc3410692 0x15c4062800b06ce 0x1ee46f4896b0c32 0x38f41828c11088a)) (q (w 0x133c5448e3b147e 0x238a2b8c4130a62 0xe72720ca4b0106 0x329a721c30d0106) (w 0x329e10081fd008e 0xbba722c20d05e1 0x37dc1444e478526 0x392e071800a9c93)))) (q (q (q (w 0x1b7a726c08310ad 0x1d342704e4f8106 0x54c036850e9ca3 0x1c3c6e14e5382ae) (w 0x395e03a88ca9cab 0x187c5db4e598416 0x3976338853f1cb7 0x22be51a88af1095)) (q (w 0x207c72fc19b111d 0x141c5564e618402 0x29c0e1822a9cc7 0xa545974e658156) (w 0x399e0e98910965f 0x2aa734c24d0c31 0x562735c1f303e2 0x1d40b14e6d89ae))) (q (q (w 0x138c3914e6f8252 0x29de16d8a769ce3 0x17942f083c51b59 0x2e8e1e28ba29ce7) (w 0x39d627384e30e49 0x39c2564c4811591 0x3841444e7189ce 0xc1273cc1a51cef)) (q (w 0x4e40054e7b94f2 0x39fe04389d89cfb 0x2d62740c4dd0a81 0x1ffa741c47f0902) (w 0x20c0b14e8589d6 0x1ea45ce8a929d0f 0x27be47289ef11ca 0xeba5cec3671709))))))))) (q (q (q (q (q (q (q (q (w 0x1de2744c08506ce 0x494343477983c6 0x3a362cf865c9d17 0x16fa747c4a50cbd) (w 0x46c3ff45bf8d8a 0xae615c86c89d23 0x156a3d2c51f0f49 0xf92749c52f07be)) (q (w 0x3a562ad85570a06 0x307a74bcb2d155a 0x14cc3424e9989de 0x18743dd841c9d37) (w 0x3a7e1e0869c9d3b 0x24f25a0cb410475 0x292a49ec4f502e2 0x1e9a750c8b50eb2))) (q (q (w 0x39c40c34ea387a2 0xc0c2788bee9d4b 0xf347404bef8a56 0xf34275869c9d03) (w 0x156a753c9c510ce 0x46c3a24ea987ca 0x1502755c51f05ae 0x274c4a485e31a32)) (q (w 0x1582389c7130e2a 0x25cc2a947158b4e 0x10ae215862c9a33 0x16ac316cbc30cc5) (w 0x14ac2674ead8b86 0x3ac61f2855c9d5f 0x3ace5cc849b0aad 0xf9275ac44302b9)))) (q (q (q (w 0x3ade2ab8559093a 0x196a75cc62f0cf5 0xefc4294ebb8cea 0x15b4199859c9d7b) (w 0x89c71c43338ad2 0x16760908e8a8adb 0x3a4c67b84f114bd 0x64c11a4cf782f2)) (q (w 0x73e0e681cf0332 0x7fa11ac52f128d 0x141c52f4947840a 0x2822745c5590ab6) (w 0x10ac3064ebf8c72 0x1b343cb855f0c12 0x1a4a215c68f0d2e 0x94a304c07f00f6))) (q (q (w 0x18d433d40cd819a 0x178419b859a8c1b 0x79e0f081e70bc6 0x1e522cdc3ef1655) (w 0x259c2ab46cd82f2 0x1e5e48d81fe8f2b 0x121a595ce7118f9 0x2ef23a3c2fd0e8e)) (q (w 0x171e2fd85fd0b8e 0x171c5dec3e71ac1 0x3b0603580aa9ac3 0x3512761c0750f91) (w 0x231a762cd4304de 0xed44774ec7916a 0x2dfe5bf82f29d93 0x3b2e2fd8b771a81))))) (q (q (q (q (w 0x2a4a766c0dd0015 0xd3c5b64ecf89ae 0x3b463678e251d72 0x18ec2d9834f0cbd) (w 0x91c5be4bcf979e 0x3b4e1f68a2896fb 0x198a76ac16702b1 0x2e6a76bc5a5094e)) (q (w 0x2ab42a94ed9841a 0x3b7604189269db7 0x1d9e2c687671a99 0x155a76fc63b1b09) (w 0x5d475b4ee194be 0x29c084815c9d6f 0x13745418e6e9dc7 0x3b9e2cf8af09dcb))) (q (q (w 0x3ba64058621101d 0x218c105807903fd 0xa541774eeb90a2 0x3bbe42888271ddb) (w 0x2272778c2950fed 0x1ba41214ef388ee 0x3bd625a8da28dd3 0x32d277bc0771969)) (q (w 0x218277cc765120e 0x61a77dc87f0a66 0xbc414682910422 0xa5472b421185de) (w 0xffc3054e578416 0x3bfe47185429dfb 0x2a2c1488c77030d 0x3c0e03a89ca9e03)))) (q (q (q (w 0xb0a782cd3b0451 0x3c0c3e84f079bb6 0x14fc0a182ee9e13 0x26544a4870d1516) (w 0x2a785c6ef0dd6 0xa5440f4f0d826e 0x3c4604181649e1f 0x1ace00186b30255)) (q (w 0x32d43d680831df5 0x59448d82029df7 0x1fc08b89f28407 0x3c4e0b2816100f6) (w 0x31f278ac24d1135 0x37d40054f178d26 0x1d944838f129e33 0x14fc1048207053e))) (q (q (w 0x201c2758c6915b2 0x7b41624ad988ee 0x227456c889e9e27 0x2b4a78dc16715b3) (w 0x213c42887fb08ee 0x1b0c3c94f1b9e36 0x1ad439f47938c16 0x1cfe05c84090256)) (q (w 0x2ee6338861f1771 0x1d6435d89931cb9 0x26546d24e5d916a 0x1eae3d58bb89e3b) (w 0x1aca5dcc4030d65 0x114402280b9002e 0x1ba605b86e89e3f 0x1d468285330f95)))))) (q (q (q (q (q (w 0x3c8e299885a9e43 0x272a792c7971969 0x4545a14f279e42 0xa4410a82f29e53) (w 0x1c8c53b8210842b 0x11bc1e382150e4a 0x2b5c34e870d08ea 0x2a2a108c4dd11ca)) (q (w 0x1c1c17442158f12 0x301e60383128e0f 0x56a795c3cd1149 0x2512796c2c5009e) (w 0x18c44e34f2f80ea 0x1ff2798c65f021e 0xb843d54f3385c2 0x3cde27588069e6b))) (q (q (w 0x358442d8e411131 0xe40874f3983d2 0xfe42368af69e77 0x2bde3198be70cbe) (w 0x275479acf35100d 0x3cfe0418cb49e7b 0x3d0642e859f10b1 0x1d3c32f87911855)) (q (w 0xffc28c84bb08da 0x30ae615865e8e9f 0x1ff279ec5331e79 0x1eaa7a1c2e11a12) (w 0x3cde79e8f431e6e 0x1d3a79ec21f1ac1 0x35240c7474f823a 0x113c72d860a9a93)))) (q (q (q (w 0x245c3da870f0f22 0x3cbe1058f2e9cb7 0x218a7a1c9c91685 0x1d43df4f459a12) (w 0x3d263d68cb51e8f 0x11dc3eb4f4b9232 0x3d2e7a58f269e9b 0x1f427a7c7ad100d)) (q (w 0x11b45494a2b9456 0x3d4e275889e9ea3 0x3d2e0b981691e95 0x22827aac5ab031d) (w 0xbd27abc8090e9e 0x241c0b04f599a76 0x34140b247538ea6 0x228a7adc765120e))) (q (q (w 0x150429f83cd08ee 0xffc66186ba9ebb 0x265465a4f5f991a 0x3c927b1c6e11ec3) (w 0x1fc63b4f258416 0x3d9e14a889c9ecb 0xb0a7b4c1f91969 0x13041614f6b8296)) (q (w 0x3dbe2228e0a9edb 0x1d943e880750d85 0x3dce0b38f089ee3 0x3dcc44f8f371091) (w 0x3dcc78d81809e6f 0x3c6e4428f4b1e6e 0x150c26e83c110a9 0xd3c2554f378a7e))))) (q (q (q (q (w 0x197c32e843f1e97 0x2d2626e8b489ee7 0xf842d582250bf9 0x35f67018d7c9eeb) (w 0x1f727bbc0831539 0x1f82635ca0518d6 0x113a51bca05146e 0x1d0454581651e3e)) (q (w 0x3c7e3b28759120e 0x9527bcc20d0f5d 0x4b40a58bd11d72 0x1f2c7908f249ef7) (w 0x1e3c77e87d49e4b 0x1f541ff8e5a9efb 0x396e1198f030d9e 0x9527bfc62f1135))) (q (q (w 0x312c7c0c0c90d9e 0x7b47084f839e36 0x3e1675c867d04aa 0xb140e58e5b1e49) (w 0x21e2792c46d02ce 0x3140874f878a66 0x1b3c31c8255138e 0x3e2662580390cbe)) (q (w 0x202c7c5ca8f0c15 0x474093807f0f1e 0x3e365a189cb15a2 0xdb4317861f1f0e) (w 0x14cc0f6867d0a22 0xb140c789370c72 0x1e3c77e4f8f8466 0x1b3c35d861f109a)))) (q (q (q (w 0x1f1403a8cb50cbe 0x59c7bd8f251086 0x3c9623682330a66 0x6047c48f811f1d) (w 0x3c6c62584751e4a 0xc1c4c24f2588da 0x2145e183d50756 0x3e0c09e81811bc2)) (q (w 0x45415e80c91ef6 0x13b27c0cf1b0a66 0x368c29f8f838852 0x26043ac83cb078e) (w 0x98c35e88b50126 0x82c7978cb5153a 0x24e40c87cb1e42 0x2f42797cb6d1f09))) (q (q (w 0x396c2538f2f16da 0x5040b382c50126 0x24e11986650a66 0x396e6258f89031d) (w 0x3cbe75c819d1a71 0x356a7c4ce1104a9 0x3e3e7c48bd1033a 0x3e460f68ecf0cf9)) (q (w 0x3e447c74f939cb6 0xb147c9849f1e5e 0x2ca27c7cf1b0a66 0x14d43178e250e2a) (w 0x6027c8c49f0a66 0x3e0478d80931f1e 0x135c75c40939e4a 0x1d64290853f109a))))))) (q (q (q (q (q (q (w 0x32d435e88b51302 0x3e060b387c500ea 0x2a0e3d684df1505 0x24c4218f810ff6) (w 0x24e78d85331e4a 0x59c792cf030f99 0x61c3048f5e9f03 0x76c30f88890162)) (q (w 0x396c32f86cf04aa 0x3d7e40182331896 0x11b424f8f2f1b85 0xa3414889811ebe) (w 0x27243d682150d7a 0x206c7c081811006 0x8cc049884510ea 0x24e78d85330a6a))) (q (q (w 0xb0437a8a150cf9 0x3ca41614f5f9ed6 0x178443d40938126 0x3dae33e85b90b8a) (w 0xed41e685fb10f5 0x52c33a85411e0a 0x1a0c0c48f6b09ae 0x283443d4f058f96)) (q (w 0x1e2c7828ddb0b56 0x3c8410586c30eca 0x197c29988430f96 0x35aa506c6630b16) (w 0xb140a481f50b72 0x98c0d787068293 0x1c5c371891303fa 0x5240e586c90f5e)))) (q (q (q (w 0x76c0a08665055e 0x1d41ff87928293 0x22bc0a487d31142 0x187c1268233045e) (w 0x1e4e331858b0cbe 0x35ae2e28d0316dd 0xf3447fc8ff0bc9 0x22bc3c987c51096)) (q (w 0x2834331858b1ad6 0x244c1318e728f27 0x23943d787170efe 0x1d43e987c50d92) (w 0x6ac2d588af1396 0x162c0b387931bb6 0x11d42378e738cc6 0x59c78d8f2508da))) (q (q (w 0xc2c7394f058126 0x1c3c47884d908a2 0x16ac48b88ef1526 0x28343c98ddb15f6) (w 0x35ba185c1670cc6 0x171432c8ddb037a 0xed443d867d0cf6 0x14fc2a1892309ae)) (q (w 0x1f2c79086c30eca 0xf347be47938a66 0x2ecc506c8ef15a2 0x1d43e941498292) (w 0x5260a486c31767 0x1f14739c0750401 0x22bc36486e30292 0x1f4a0a4cd6b045e))))) (q (q (q (q (w 0x1b2450686e31ce6 0x3b242fe4a0d915e 0x6f432e861f141a 0x1e4c0a48ddb0382) (w 0xc2c08182890322 0x93411981670d06 0x3c6c78281671e4a 0x1bd400541498126)) (q (w 0x5243c9cb210617 0x17ea0a4c093139e 0x28361f0821f0b8a 0x17842f283751f19) (w 0x11d41268233041a 0x1d3a6b5c8e50efe 0x1d3e3fd884d09be 0x35ac40484df1ead))) (q (q (w 0x162c32f861f0466 0x2834126846d0cc6 0x93411986830e9e 0x2d0c6b58d10941b) (w 0x187c12682330e9e 0x11b4331858b0cbe 0x3e1c5068ddb1eea 0x14cc7a1874f8d06)) (q (w 0x1e3c77e880a941b 0x202e5498ad109be 0x197c30f824d0466 0x35ae30f880a9a23) (w 0x19e433d85c90a21 0x202e299880b0c3e 0x38547ba8d6b1a85 0x93411986831bb6)))) (q (q (q (w 0x40c24f880b0512 0x9341198f1b1a22 0x3c6c5068f87110a 0x1e4c04981490302) (w 0xc12049c093139e 0x23aa0a4cb6d185a 0x6f45da480b879a 0x2ed629a886a941b)) (q (w 0x9ca688c11d1685 0x1014213836f00fe 0x241c25d84bd191a 0x1b2454989b1066a) (w 0x47426f8ad10d3a 0x24e0498bb484e7 0x3c8478581671001 0x11dc14a8a9d04f2))) (q (q (w 0x101643f88191086 0x82c03a8f671195 0x301a5dac81f0fa2 0x66c1fd83c70796) (w 0x113c22885430332 0x1a644c0875904fa 0x1d465a86bd116a 0x213c3e2881308ee)) (q (w 0x59c1198391176a 0x14cc0498233080a 0x47414a880c8333 0x301e1198b4315b6) (w 0xa9414f82dd030d 0xb76106891305e2 0x2a0a603cc07103d 0x301c42787fb08ee)))))) (q (q (q (q (q (w 0x24c29984050332 0x3e2c3ea41998466 0x101603a807f00f6 0x272a541cc7718f9) (w 0x187c3288337080a 0x1e4426b84db0cf6 0x1ed454988ef119a 0x2b540c7440588ee)) (q (w 0x21e4202889c980f 0x1cec1e7440582ce 0xcdc39182fd05ba 0x13a433d861f0ca2) (w 0x1c5c46684d709ca 0x1b243da8a9311de 0x226c139880685bb 0x10141268f8705fb))) (q (q (w 0x3c6c1198199049a 0x201a0ccc5330126 0x101644e8477158e 0x272a39dc2610dd1) (w 0xbca6b5cb2f03f2 0x39ce38b89071ed2 0x2d0c38784b5089d 0x1012764c9171526)) (q (w 0x24c0cc8f871ebe 0x14d443588851e36 0x6667c282c28127 0x31fc27f813517a2) (w 0x263c75c44058302 0x276a77ec6cf094e 0x322a4edc18d03da 0x954782c00903ae)))) (q (q (q (w 0x3d0e4ed8d3d0c76 0x170c2e28bc31cb5 0x3c6c0b38efd1e86 0x3ce277ec44b0a6e) (w 0x19e416284d7088a 0x4dc78286830cfa 0x3bf46ad8d3904aa 0x3c6c2258537080a)) (q (w 0x1e6416044058126 0x101477ecdd50f33 0x3ce67b6867c9e0b 0x1a0c2d582250bf1) (w 0x10147828f388bf3 0x24c78d844b0a6e 0x26742a04405910a 0x19f416284d70396))) (q (q (w 0x112c0498536933b 0x17e675685f89e0b 0x1f02756c4a7131d 0x134a7a1c7d7052a) (w 0x19f43858f131716 0x13fc09a867b0586 0x35ac13d4b8b98fe 0x1ff414a84771e16)) (q (w 0x20326b5c81510c2 0xefc4104efb9df6 0x11dc47488ef052a 0x3c2e36489071df6) (w 0xefc592cb250d7d 0x3d5e4518efb041a 0x3c2e26087851e15 0x8341df87131225))))) (q (q (q (q (w 0x3da614a8f769ebf 0xefc49588d703fd 0x3da44108083041a 0xb1416181cb0466) (w 0x16e47ab8f0b9e16 0x19ec38584d29eaf 0x2f762c58bdc9ed3 0x1d6432882250a86)) (q (w 0x22d430f818f119a 0x58c33d8ab10d7a 0x1a0c08a84c1057a 0x2a437189469ed7) (w 0x14fc01d83ed0eca 0x1547b484d7131e 0x72c0eb805d009e 0x1e640418f6b058a))) (q (q (w 0x3d5c2e2889d08ee 0x39024a3cb8b1ad6 0x35ac78588a31a2e 0x9f47698e349a2f) (w 0x3ce433e8233131e 0x3bec35e8699104a 0x7fc58686509da7 0x1d740e586e3119a)) (q (w 0x187c29f82c50eca 0x19f433c84d70982 0x3b4c23b80830d06 0x2e2c4a38d171ad6) (w 0x1d74684883e8ebb 0x8cc77e8f388ebb 0x206c4cd8083153a 0x2e2c0c0875d10ae)))) (q (q (q (w 0x3c6c04984051e0a 0x1d7602e8b82880b 0x3ae433e8a2109a6 0x31fc27f81350cf6) (w 0x274c2ef8898928f 0x177e04181630d7e 0x4542ef858b0c59 0x177e2dc8f130b92)) (q (w 0x2a574c20d15d1 0x130409c8bd1180e 0x28842694b0d939e 0x1742e58d3d09f6) (w 0x9140c78ad50016 0x2c3416282c3049a 0x134e22585df139e 0x1e6412285f9031d))) (q (q (w 0x134e42d84d30b8a 0x376c07081d31939 0x198c01d85af021e 0xb1406d8bc3060a) (w 0x3ce426084fb088a 0x273c4a3867d0cf2 0x134e2698d5b0896 0x22122efc0e11c91)) (q (w 0x273c4a3818109a6 0x3c6c2258537080a 0x3c4c68e44d38126 0x17e6161818f049a) (w 0x2c0178db50151 0x2444321830107e2 0x37440f985c903e2 0x19ec4e7818d03da)))))))) (q (q (q (q (q (q (q (w 0x37dc00549478cfa 0x4e44a3891f0512 0x2a248fc9cf0982 0x13c02a898f07da) (w 0x75c02e8f69044a 0x17e47898039186e 0xb0c12682451a3a 0x24c78d891f058a)) (q (w 0x3c6c2698b8b0302 0x17e21f6c4051e0a 0x3c740b144058312 0x45468286c089a7) (w 0x27c6b085b28d83 0x95479886310076 0x63434182c11916 0x247e32f81670312))) (q (q (w 0x23c2338d7d0651 0x7ac09e8007173e 0x59c48f805903d2 0x292a047c93f0932) (w 0x2b1248fcae90ec2 0x216c44c8a4b0ec2 0x18c04f81f50b72 0x322c12a813d1e62)) (q (w 0x12640b3818d0582 0x1ff204fc93f0b16 0x34523b0c1b71a22 0x274c1cd85e5041a) (w 0x292c3ac875f0e62 0xc1c3b08899077e 0x16409e8b9f08ce 0x59c047859f013e)))) (q (q (q (w 0x23e49f858b0932 0x27e05e844901b5 0x1d7e1df8c3d1495 0x20c42582e11289) (w 0x8143af88a51012 0x162c2d9885b1afa 0x183c3188cad1e7a 0x6240c6868304aa)) (q (w 0x14c37a89478cbe 0x37c22f813d00c6 0x12640b3808f01c6 0xb845a44063927e) (w 0x6dc431883f0ffa 0x27540318884811f 0x24c36081670a6e 0x20c72e816280c7))) (q (q (w 0x21cc3ff82e109d6 0x14c4433884110a6 0x454360816700c6 0x3d02031c3ed0126) (w 0x1b06105880b1c5e 0x202e45284dd10f5 0x25243bf85410bca 0x22bc0ff86e111ae)) (q (w 0x13743e548d79456 0x13744214ac58fb2 0x1504562820b1dd6 0x1cc4371875903fe) (w 0x2c7c23347318e6e 0x19143088731172a 0x17ec1da83f30606 0x1a0c42d88d70b52))))) (q (q (q (q (w 0x14dc24c81cb1a0a 0x24fc32f88850b16 0x21aa1f9c5370932 0x7b41f987318a62) (w 0xb1416181e903a6 0x18c0c683ed0126 0x1d7e106875e87e7 0x323445282e11cb9)) (q (w 0x1d7c43d88090106 0x2c3622489c695d3 0xed458fc8e30a81 0x212c7508c8c9707) (w 0x2ba44218d150ff6 0x37c22f894695d3 0x27404c810f01c6 0x2ba410f85fb0142))) (q (q (w 0x24fc2c58683011e 0x126432f8b0d0c3e 0x2d14646409982ce 0x215c401808305c2) (w 0x264446884510ea 0x275424c865f0c3e 0x17ea04cc1670a6e 0x1d7c5c1886d16e2)) (q (w 0x20c34186630b16 0x8346b0886c813b 0x11b424f8c69040a 0x21cc3ff84eb013a) (w 0x14c4433884110a6 0x59c1618f130132 0x24c341806307e6 0x2292031c18d07da)))) (q (q (q (w 0x4f204cc80905c2 0x34443fd409d80a6 0x47443d40a19086 0x1b043e343f39012) (w 0x6dc4318815107e 0x23ac43d445f9a0a 0x1d7c7aa8a2b114a 0x58c08a8b750b16)) (q (w 0x1b0622f8d051e3a 0x6ac01686a30e91 0x1a943998759090e 0x22d42178331031e) (w 0x58c55a874b0d7e 0x2ac416283c1022a 0x2dd2016c20b01ea 0x26540c78163022a))) (q (q (w 0x7fc46b86e10b56 0x2b14105802d0396 0x197c68286490d82 0x24fc22f858b0932) (w 0x1f1426e8e9e805b 0x117c01688511086 0xfb40498537127e 0xcc43a3402d80c6)) (q (w 0x15042a1837109c6 0x1cdc3b283990736 0x21cc3e483c10d86 0x3d4016853110a6) (w 0x24c682864907da 0x187c047402d910a 0x119a047c4990cbe 0x1c06f80cb0652)))))) (q (q (q (q (q (w 0x2dd40c74371827a 0x16a42cf8d4906e2 0x197c2c58ae90b56 0x27540478499127e) (w 0x59c44287310a6e 0xfb40498063005a 0x218472b87c6805b 0x31f2031c815107e)) (q (w 0x34144e5408f8e46 0x10be4a18a9e86e3 0x21cc4c687ff0106 0x2a7a22fc84110a6) (w 0x1ff414a811d1172 0x218c40a883f10c2 0xa542174467836e 0x2032217c87f1002))) (q (q (w 0xedc04744879a22 0x23ac16d847f0902 0x121c59789ef15ae 0x27ba047c083085e) (w 0x23c3fb882505c2 0xb641db8596811f 0x14fc103820905b3 0xbcc7778ac90a82)) (q (w 0x323445a870d0eb2 0x2204413880f052a 0x284041808f1156 0x117c29889d508ce) (w 0xb41b88167110a 0x21aa016c3ed0126 0xf0458f408f87da 0xb12050cd050fa2)))) (q (q (q (w 0x3dec77e41998332 0x28426b867d0332 0x1264625818110b6 0x6660168093011e) (w 0xe62050c0a100c5 0x241c0b184b7129a 0x210c3e283c10d92 0x2e2c03180a1176a)) (q (w 0x24c0cc81811a0a 0x1c32031c885005a 0x16e459240a18d72 0x135c0a1867d02c6) (w 0x20c38982f11c82 0x37520a1c20d077e 0x59c3b0419993b6 0x37c05e8f3a885f))) (q (q (w 0x1bd4161813d031e 0x126462585311cb6 0x135c0cc867c817b 0x24fc367858b0ebe) (w 0xf9c28841998932 0x87c31c845f8bf6 0x1a0c6e88be90b8a 0x22640cc884888cf)) (q (w 0x2f629880bd08ce 0x22820ccca650bc9 0x121e404887b04e6 0x59c43580bd085d) (w 0x28417940bd910a 0x13a427287248143 0xa540a1880c885f 0x22d449541439ebe))))) (q (q (q (q (w 0x20643fb8825191a 0x20c1df820d0286 0x150416c853e8287 0x81c10482ef1592) (w 0x22d4050870d0eb2 0x228c0b184df052a 0x202441083f310f6 0x111422f40a18106)) (q (w 0x1a0c5f485c51ba2 0x8cc54e42d9843e 0x20c44e82950f32 0x28440f853105b2) (w 0x221442485310286 0x59c05e886b10b6 0xfb4049802d00c6 0x18e64b8288805b))) (q (q (w 0xdc2050c24d1b9d 0x28442f40bd8126 0x215c0db87fd04e6 0x23c0498d0902ce) (w 0x227a016c0bd005a 0x4a45a1408f85a2 0x1f0c108883c8127 0x24c3e140a19022)) (q (w 0x25441a40bd80ea 0xb404acf27017a 0x84668887f88287 0x46c5a142d9905e) (w 0xb64049880107db 0x50c0b3845f8a66 0x342442d402d805a 0x3c82016c02d0287)))) (q (q (q (w 0x24c3e544e58126 0x82c047894489d3 0x23e29984e509d2 0x3612272ced11135) (w 0x39bc3e845978346 0x1a960498f268d47 0x3e1a35cc32f08a1 0x7dc49346c18126)) (q (w 0x245c5cd82b9132a 0xa22389c12905a2 0xacc0ff47318322 0x1d2e1198dce8e93) (w 0xc2e1268df50615 0xdbc23781230e35 0x12e625c8b43066a 0x19b4338837516a9))) (q (q (w 0x2d0c4858cc48cdb 0x1bc4176827a8ebf 0x1d8636487ab0ebe 0x666236853b0331) (w 0x207c106819b0ebd 0x1fde3c581988a77 0x2a0a45cc21f1d81 0x1bc413e827b04b6)) (q (w 0x235e3648b430ebe 0x197a485c07f0336 0x11b408a893f96ea 0x2bdc41187431686) (w 0x13745e888269047 0x22e40c7882309ae 0x208e41083e11eea 0x14ec34180731216))))))) (q (q (q (q (q (q (w 0x79c780453b9396 0x64c343828d0ede 0x241c4e981231ce6 0x1a045a1875f0f5e) (w 0x83403d807f0d92 0x64e40f853b0c92 0xb7c3b08f011ce5 0x241c26e87ab05b6)) (q (w 0x16bc5fc453b8d92 0x197c1b6875f831e 0x11d41e78c4b0cc6 0xdb6549869d08da) (w 0x2f440ab80d304a9 0x227c768836d09ae 0x1ce417482c303b6 0x1a1c3d7828d0e12))) (q (q (w 0x235c0fc8e7318ee 0x2d0c08a81230a76 0x50404882af0d92 0x64c411807b00fe) (w 0x272c7c3868300e6 0x197c1c58bc28327 0x3545ba815702a6 0x64e0c9886a85d3)) (q (w 0xdb6367849f1e5d 0x201a1e7c3310625 0x3e1c5a1853b823a 0x64e784802d0326) (w 0x3b22384c1c50159 0x64e0c98f871de6 0x1a744d8836f0979 0x21aa1b7c4db15a2)))) (q (q (q (w 0x63a0c9c85b0326 0xb7c49c47399eea 0x1be40b08c771102 0x33140d782ab0dee) (w 0x244c16282630396 0x1b243d78717120e 0xc2a155c20d04ea 0xffc25c430b939e)) (q (w 0x229445088eb15ae 0x3c1a155c2ab10f6 0xaac1f08f751172 0x192407a86831e52) (w 0x1cc185807b00fe 0xf5405342ab8a66 0x177c088806b1786 0x3992185c02f01c2))) (q (q (w 0x23ac1da80ab1a76 0x63c0e982c48973 0x3dd425c45df8262 0x4c403082e90bbe) (w 0x2194439830b0016 0x14cc34180730556 0x21c18542ab939e 0xaae15589ca85d3)) (q (w 0x2db2185c9cf12a9 0x63a25cce6507b6 0x1a0c1f08f751172 0x2140e981590972) (w 0xb14122800b00c2 0xaac174830b0586 0x3cd444f42ab939e 0x3c240c982ab1a4e))))) (q (q (q (q (w 0x3992174c533005a 0x19f446d83b51cd6 0x23944e987590332 0x135c10685d70d02) (w 0x245423387388617 0xb0a233c4d717a2 0x373225cca930e9e 0x19f41858f13009e)) (q (w 0x135c4e58073058a 0x119c25c430b8972 0x14cc01686830616 0xaac174886b1e52) (w 0xaae0c98f09005a 0x562174cddb15e1 0x37dc287830b80d6 0x42c14484a901ae))) (q (q (w 0x119e01780e10222 0x26ba25cc9a30589 0x21405383b51cda 0x63c01c800b00c2) (w 0x2f544e784670972 0x119e29988e50eb2 0xdd43918c7d16fd 0xb6c16f848108fe)) (q (w 0x2a4c34e87b30e2e 0x371c26e86c91692 0x119c432887110e6 0x119e7948533166e) (w 0x21461b83e1014d 0x934125800b00c2 0x1014161803915aa 0x3ca45ea84670bf2)))) (q (q (q (w 0x14003813c880b 0x101456c886a88cf 0xb478481930556 0x1ffc139886e8973) (w 0x11dc16e427390ca 0xbf4048880110fe 0x14cc2028b3704e6 0xb41558f290972)) (q (w 0x3c320c9c1931e12 0x64c42d42ab8272 0xb140f581528327 0x64e684819285bb) (w 0x39d2202c1351e0d 0x71462f44b994ee 0x14003813e8bbf 0x3c9c05e84d28bf3))) (q (q (w 0xf547678ee2817b 0x134e035846d1786 0x35a41ea8e6b071d 0x35c069814f060a) (w 0x134c088810d0076 0xe3e2fc898b00d6 0x11b429f84d71909 0x22d40698759021a)) (q (w 0x1cc0428163027e 0x262c08a806b071e 0x214732438f8bf2 0x5345e1813f07aa) (w 0xe4085811101a6 0x1a0c1c7818f1eea 0x1a720a6c5f91316 0x364c32f438f89ae)))))) (q (q (q (q (q (w 0x134e6cf8bc30076 0x3c9c05e81290141 0xdf402f800a8143 0x54c0ac80d70a1e) (w 0x29c055802f03d2 0x54a05ecbf500d6 0x1ac29980bd01a6 0xe3e1c78154817b)) (q (w 0xf541c780d70609 0x1ac05e83b507b6 0x127c222865e817b 0x39921c7ce5302ae) (w 0x1c24316449f97ea 0x1b4030800b010e 0x2840c78039093e 0x34c1c7462d90d6))) (q (q (w 0x24047ba862c8def 0x1bdc0c7838f01ae 0xb405080bd0d06 0xe3e0c9853310d6) (w 0x3540a9806d09a5 0xb4050838f0c5b 0x33b2050c19310d6 0x82403f807b0242)) (q (w 0x272c5a187a5040e 0x20544318b9b05a2 0x64c79480a11056 0x536299814c8143) (w 0x18ec269850d0cf5 0x53604a814d071f 0x444053801f01e5 0x14345b68bc30076)))) (q (q (q (w 0x5640698b6d07b6 0x63a37bc06b02a6 0x1d7c32f47098b5e 0x1d7e5e1874f8cc6) (w 0x1d863af806d093d 0x2f0c5b6806d02a9 0x63c01c8113094e 0x2fca3b0c76101a6)) (q (w 0xf6c1ea83051786 0x1dbc39c87608edf 0x53437b838f0d06 0x1b43af4095812a) (w 0xe3c794830b02b2 0x25429b84ff06e2 0x2560c9802d0142 0x252050c5ab0cc5))) (q (q (w 0x2f0c08940959a12 0x63c0aa803900da 0x14c575414d81a6 0x1bde06489208617) (w 0x23e0478f030f85 0xc1406b844502ad 0x2f0c331865f0e12 0x34c72944d389a6)) (q (w 0x3dd4316818e8e13 0xf540368709093e 0x23c05e84d30606 0xb434185331e52) (w 0x442047c85b0326 0x3b5c1a98af104fe 0x198c32f8639060a 0x143467840bd9786))))) (q (q (q (q (w 0x3b4405e8d84893f 0x2f60c68189093e 0x127e5e18c4b0e9d 0x198c36781c11b09) (w 0x68c61d8aea89a7 0x134c2368f911b0a 0x35a42fc8115031e 0x14cc37b813f00a6)) (q (w 0x1be06a806e827f 0x3892316c4d3031d 0xa1414482570382 0x2c034815501fe) (w 0x1434316818f15aa 0xa240df810a80d3 0x1a406980dd031e 0xbfc286806f027e))) (q (q (w 0x1a2037c0bd093e 0x143409f8069829a 0x3761c7849f05fe 0x37209fc0d502ad) (w 0x1a2037c06f017a 0xe3c0c78ad512a6 0x13fc05e849f06e2 0xb4047806f0a6e)) (q (w 0xa22016c0950326 0x34240164069837e 0xb60a1819308be 0x3b22037c4fb1859) (w 0x14cc417883b08ee 0x64c016886b0d82 0x14d442d402d8286 0xb64428d09005a)))) (q (q (q (w 0x38e2047c20d165d 0x29a04ac2250b5a 0x382c32f40bd80c2 0x536106889881bb) (w 0x20320c9c3bf1131 0xa5443041bf9de2 0x13fc33e438f902a 0x127e26e887888bf)) (q (w 0x19405245ad913e 0x442032c1051786 0xb4424406980d2 0x18b6119827c805b) (w 0x183c32e46c18582 0x1c2622585368def 0x58a39cc1c51a6d 0x3b7442d474f8236))) (q (q (w 0x1a8e35188348ebf 0x216c40380830e9d 0x20c1bc474f906a 0x1d3a3b0c82f10aa) (w 0x1b7a3b7c6c9120e 0x254464647ab9a0a 0x63469e44df89be 0x226410787d09047)) (q (w 0x235e64687609173 0x242e0c5818d0459 0x20aa490c17315e9 0x13ac72049398106) (w 0x235e46b87f89287 0x289c48a494786f2 0x274c3ac854109ae 0x1b6a4a6c6bf116a)))))))))) (q (q (q (q (q (q (w 0xb144ce81cb0b72 0x25340b1811507e6 0x218c75587fc87e7 0x2546748882c8db7) (w 0xaae59082ab0585 0x241c4a9c6a310f1 0x2024688887a92ab 0xf3427487c29317)) (q (w 0x254a274c1730d3a 0xb624c6c917132a 0x89c16cc5330d4a 0x50c0168aab05ea) (w 0x1efc68887ca8d4b 0x19f426b869d079a 0xbdc0b9822d03e2 0x50c17a85331316))) (q (q (w 0x26760168aab005a 0xbda4d1c8850d4a 0x2aac4ea898b09d2 0x1a944d188850a66) (w 0x3b3a274c143005a 0x9bc77d867b08ee 0x265410e8b4f0f32 0x2aac2f8891705ea)) (q (w 0x14d4435802d09d2 0x2192274c8850286 0x13a44ce46a59a22 0x3c6c43544e9910a) (w 0x50c29a84e905ee 0x1d426f44e9805a 0x2aac16c499d879a 0x50c01684e9159a)))) (q (q (q (w 0x26547a487ca85b3 0x14cc4778917079a 0x3c841e683f29347 0x268c24343f38f96) (w 0x198c23682730a66 0x2aac299853506da 0x265423b8efa84e7 0x14cc4c589171346)) (q (w 0xfce1f9887a86db 0x1ffc436899d0f91 0x71413983f306da 0xb6417a82050446) (w 0x2b3455585330a6a 0x22140a1802d09d2 0x7147a8866284e7 0x2aac4ea8f1b05f6))) (q (q (w 0x3a9c3e442d98a66 0xb643ff887310da 0x14d45038acd1556 0xdb435287fe85b3) (w 0x14d450382d91556 0x13a456681430a66 0x2b347928273005a 0x4f2016c02d09d2)) (q (w 0x8420a1c2c30dea 0x3dcc33d42118126 0x1f7a16cc63b04e7 0x1f7a1b6c7e70126) (w 0xfce3f187e71dba 0x248a243c4791d91 0x1f2c43d816511c2 0x13a623c84871e42))))) (q (q (q (q (w 0x13a4352cf030f91 0x1ef2274c5350a66 0xbdc0b684e91e06 0x13a629c802d0be2) (w 0x14fc1e583731f05 0x59445a87590a86 0x303c79087cb16a6 0x262e0a0848710fe)) (q (w 0x262c17b816d0d49 0x14e401687e50cca 0x14e401687ec8d4b 0x14d429984e90d4a) (w 0x86c16c818e89d3 0xbd417b817d0442 0x21fc563880c85b3 0x20041f6882e8d4b))) (q (q (w 0x21921b6c36d090e 0x1f941b687ff158e 0x372414243ed8a72 0x5f46f882c30dea) (w 0xfb44c5c2f505ee 0x14d401682d90a72 0xfb629c853309d2 0xbdc17a822702f9)) (q (w 0xfb61f6884889d3 0x267678883bf1565 0x3a1a4d1c89910b6 0x37c4155495192a2) (w 0x13a44d142ab85ea 0x26be29c802d0fca 0x26ba4edc30d1121 0xb6629c802d05b2)))) (q (q (q (w 0x26be3f1848310c1 0x20c1df84df1a55 0x137e69488c5135e 0x289e3fe8ac7036d) (w 0x1d641df89150a7d 0x20c4a388b5129a 0x81426f8531144e 0xb427482f51316)) (q (w 0x137e29c82d90a62 0x19ec33c848b0339 0x8840c7863b0cbe 0xbdc17a817d0436) (w 0xb416c84df0a62 0x4a441d419d8a72 0x120c41d42d990fe 0x26bc1f98edd09bf))) (q (q (w 0x120c3de43f39a56 0x15044d783c10fae 0x5b41b849478a7e 0xfb4424819d05ee) (w 0xdc673787c8833b 0xfb641685351055 0x1f0a4a6c5ad0a7d 0x29960b28a2780ea)) (q (w 0x2a0e3fa84831155 0x1f7a46bc93911ad 0x6dc42944df89be 0x1f942988d2a836f) (w 0x14c44a84a9f8a72 0x21ca4a8c1b70ec2 0x14e44ea85311d0a 0x14cc29a88649567)))))) (q (q (q (q (w 0x13ac406495192a2 0x1ff42758862956b 0x1d9448386a2959b 0x21cc29a8dae8d47) (w 0x1a8c2a1853f09ba 0x29940948a8a95ab 0x246656a891914cb 0x14d435184dd128d)) (q (w 0xb448c87e51506 0xdc41f646a38a72 0x3d6c1c8853514ca 0x36ba1b8c765120e) (w 0x24662a1853f09ba 0x198c10e8dc51dcd 0x1b0c3fb4a658cbe 0x28ac2a084dd114a))) (q (q (w 0x341448c846d14ca 0x299443647f7840a 0x1f247728e8108da 0x25321f6c3ed10e6) (w 0x3a043de494d8962 0x11e453287ef0fea 0x14d41f6894d08da 0x1a8c1b887f70722)) (q (w 0x1f221b8c539005a 0x6dc1e087cb0a62 0x21b4298887a87db 0x15040cc846d14ca) (w 0x1b0c1f6878b0a86 0x3c9a0cccd05040a 0xbd417b816d06e2 0x2294275880886e3)))) (w 0x1b0e29f8acd133a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(22,123160268841054),(24,62870636635062723996123271),(36,2878034390303264333830),(49,1950159254032089102),(50,5050857310484955500883208381251723),(52,7969817691493806317718),(55,139104395944141),(69,13825605775),(70,117659959230615),(71,544997683627565111),(73,6308978747),(74,1085481323140030609),(76,9298239962829606625341),(78,981870491076804751),(79,1103480875222524053),(80,136905372663977),(94,62870046285209169762017416),(102,950361788171845811),(103,126037194979180309236654106),(110,76171514087164425658622131),(119,1085485721589465289),(120,9187568539678377894089),(151,8966117539901095518355),(159,8117382631936224346265),(161,981887535050621074),(164,1139543211104600221),(166,16106659889),(167,121508115734677),(195,222104838832168),(201,131947905556559),(202,3800263490556664102922),(204,32155812767623184092388951570057707544596406026326),(206,9335056904625761009728),(219,1004415972641783886),(223,9150404801458388541468),(231,265742618007527463),(242,1035941176207327271),(243,911232676665532739478851264552),(257,51679865389070),(264,102265051136091),(265,1842034374364004401),(266,391843957598208026),(279,131954281685136),(280,309520072913279406173699104797),(282,1085491219751624864),(285,132506252378321),(307,14020088496554242416693),(313,9335174031759701098648),(320,100615380688935),(325,1094477526070509718),(341,986394433817075857),(348,423371354281426970),(349,423370803921633306),(351,842270998397116563),(364,1117012566838542363),(366,6899861494274374975636),(370,14905532195049333653533),(372,1035930730914742440),(382,1089956878240956507),(389,4665506392969185958954791938908294),(402,8523395679932774801543),(403,71939646596776410226475208),(409,891425031574052344718489354278),(414,119857236893723),(430,1013431426891849943),(438,65893320060437821238526039),(439,436900847008981018),(440,5111719399715276035889691288674398),(444,10552519480648845975566),(455,9150512902143969075257),(465,72241619729702993593491616),(469,936862535504150670),(470,589328979609246742879665242246),(481,8265069165717538734161),(487,12027736552154121953286),(498,123709286916241),(500,74961702850856956909060248),(502,67405215150645623520936017),(505,708176663915761884176516391001),(514,8080516178031959933085),(515,916177787583101432530488442964),(519,968389932053233811),(533,7504798598752878630140239046606888),(535,1837521980522823709),(559,139104060399773),(563,119857237680263),(573,1824024375511933004),(579,436900847009062937),(591,119855156830301),(596,1117015867454570701),(604,37782510950181813489213480),(611,8154375214119725007003),(617,76473745542053789032677545),(623,9150422813660022513722),(624,1558314196654506013),(626,139104932307058),(628,1085490668451889304),(630,37480131907821365445066780),(649,1135028616763613340),(652,3579082731499056414746),(656,1540294300586934359),(669,10469728283),(694,1085495067438227601),(696,1094502817254269082),(708,1071983720074961031),(713,36573880323514957748928556),(714,37783396483989687744757812),(715,8929264565456209346729),(717,8892344075504718160017),(718,213858971246598),(721,8892402627248079167657),(726,138553095626845),(730,74962293209714411527602344),(731,74962256325246109491724454),(735,4132561606655254822952),(739,75264524673627467636146349),(742,9298244511517264969932),(751,9298280542509817274537),(760,139104932995265),(761,15906513073),(764,119859250946183),(771,62871706699349633019265160),(772,27179237391),(774,139104530170069),(779,9298276039463032750258),(789,7626493056676983223126425174900808),(790,170436315242534),(799,1139545409590984885),(800,9335169527061702672557),(807,111225640025567413313937456),(822,940872213068901044927098134600),(825,5050916748228279694519476251271228),(827,1139547611231781084),(832,3473502),(835,213856219643910),(836,12953428139),(837,216055242899462),(838,33853797224871843798024232),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,37783101295536166142435376),(846,53332622934096),(847,3547451),(848,67103352950441144355512523),(849,623996741428733371134488854619),(850,74961444299150665274081368),(854,3449113),(855,3514649),(856,3547417),(857,27202970889757340920266758),(858,3350811),(859,3416349),(860,12617996333166656888905),(864,1396218700231008294),(865,871585958838908417839230337112),(866,218256548134952),(867,36270136028414079079350296),(868,3539038),(869,213310893555784),(870,8302034753246746648721),(871,139104933011672),(872,3186983),(874,3186987),(876,164382626119752),(877,76169927396894879760474162),(878,247725470517641254),(879,51680268042254),(881,3547439),(882,3186995),(883,106115422896301),(884,34456525915544701768908806),(885,3383607),(886,15101075609),(888,3547447),(890,12550815883),(891,1121529913449144499),(893,3350841),(894,3383611),(895,3416379),(897,13872496542762679066649),(899,37478951172067865624117276),(900,1008928926708908119),(901,136355885244595),(903,3514711),(905,563001636575256635),(906,136904835883177),(907,3547457),(908,3187015),(909,3099395317538511470598),(910,8523395679382683443335),(911,3318087),(912,220457719136328),(913,222656742391880),(914,224306009833544),(915,3318099),(917,8302003222551797006486),(920,12282150951),(921,3481935),(922,3514703),(924,128105185681579),(925,35365286342613526883942406),(926,5906292806),(927,282277532887434866873424109578),(928,3383639),(929,34760196405659837041147991),(930,423371354281492506),(931,36271058496239748084465688),(932,11142108172536653242382),(933,118209782161459),(934,2842911),(935,1288142755609149534),(936,3514715),(937,23287545882),(938,8892371099301170544844),(939,623996742093050392255105949896),(942,130305953980587),(943,157243987943483),(944,86446239810705911645454426),(945,623996742093050392255105958088),(947,7627097171416228316220263823319101),(949,3449191),(950,3481959),(951,113262181187678),(952,6937173411010628892444200111104015),(955,1085494518957662409),(956,4132561611054912176177),(958,309521584107542002496432750657),(960,75263601827462591728287792),(961,3088753),(962,16980344949),(963,8892402621749313249456),(964,157783677132850),(966,1855549573910167608),(967,3416435),(968,3449203),(969,102816619577490),(970,9335065933273479315616),(971,157783140155406),(972,12550815916),(974,36574286124868480227016760),(975,116011027546259),(978,53330676514872),(979,71939572755750322387411149),(981,927820694384148518),(982,157236270391325),(983,51681409073200),(984,2892111),(985,563013732344250460),(986,3440734),(987,626472622171621152804904214728),(988,133605831188693),(989,133605831123122),(1010,1117015867252736089),(1019,3925274200943646001965486337136972130132148315),(1029,9298239996914467348573),(1035,9150593984536427307062),(1041,139104597442741),(1110,1008885488952279089),(1111,131954281414705),(1112,14832836817),(1113,8781650092016033931406),(1114,3383583),(1115,2629919),(1116,16107307057),(1117,9150621011627119288416),(1118,9150621011629736509529),(1119,69518842983037269615321177),(1120,138548934615101),(1121,157784281153584),(1122,9150666047626010296409),(1123,19193880635),(1124,94017909022854),(1125,423374102859218958),(1126,3449209),(1127,1008908577555570715),(1128,9150593986187708997784),(1129,4464634531776756400142),(1130,119311441690777),(1131,86446239810705911645454394),(1132,517963990832963598),(1133,193520556769360),(1134,13872496542763753201752),(1135,1035947773545725979),(1136,2892063),(1137,23690199054),(1138,3383390),(1139,3088695),(1140,544999332895195192),(1141,68725987041360),(1142,2891870),(1143,53332622901328),(1144,8855473062466563088465),(1145,4464634545523806421080),(1146,1117024664621293736),(1147,74962256325246109491986630),(1148,8781623074816718921863),(1149,119311240405195),(1150,71939277598836844201033870),(1151,508963938806399024),(1152,116562259992721),(1153,954876934080757899),(1154,111610833289350),(1155,3547423),(1156,1360143716006101034),(1157,131953543487632),(1158,11143121552824642961422),(1159,12550750235),(1160,133603213631658),(1161,175929444278328),(1162,8855419025868775497821),(1163,3506270),(1164,871585957584250565214289485912),(1165,2482463),(1166,8855139778499468304443),(1167,4169450602750603288641),(1168,132504104411281),(1169,12987016787982040104977),(1170,8191322754810400415879),(1171,157236270161934),(1172,594282553118156631684418756747),(1173,1020099166546597750554042572848),(1174,1094477525801844870),(1175,71939388301816535211712654),(1176,11437526296992653131814),(1177,109962371203209),(1178,999917328803635350),(1179,139104596893867),(1180,113262180384783),(1181,1040449725315334286),(1182,1013430325634900122),(1183,1121515067021893786),(1184,1139547611231568050),(1185,4612194978517903597597),(1186,423374103127654414),(1187,871584748658467005220858347612),(1188,3514721),(1189,29319919527920163474604080),(1191,8892344075504450085024),(1192,86446424188058159358361686),(1193,1288149352678817886),(1194,1950178497902280798),(1195,707150362641645626),(1196,2580767),(1197,3099395317540793450536),(1198,1013431426891784399),(1199,1139534415280070816),(1200,1040449725382910154),(1201,986406530055225478),(1202,1139534414675706009),(1203,139103322218696),(1204,1139531116141191322),(1205,1094495120471548102),(1206,3481903),(1207,233649442439182),(1208,292766964349452302),(1209,123709286916303),(1210,136903761969247),(1211,8818507551366299836550),(1212,8302034753246746378393),(1213,4464634540572849659942),(1214,176475374805042),(1215,157783677132838),(1216,3449175),(1217,2810143),(1218,423386749323493402),(1219,2547999),(1220,252231818252861454),(1221,67707889548132915849953432),(1222,119859250856030),(1223,139103053766856),(1224,2892119),(1225,3416445),(1226,3514655),(1227,136905573982361),(1228,1121529912374952103),(1229,9150593972441799458873),(1230,508960090515767375),(1231,8191340775807120490643),(1232,8191340772507981660298),(1233,1080977166776909912),(1234,16040878287),(1235,986402131471908998),(1236,1139547611231699122),(1237,842273747645841542),(1238,15503990991),(1239,9150512885652569923662),(1240,3416411),(1241,4464359791306752598030),(1242,8781663602815117344928),(1243,9187528005075795230806),(1244,71939277558301698171207814),(1245,16175128798),(1246,48384350666766),(1247,990912328639307915),(1248,1134992872366907451),(1249,13208413754460270542886),(1250,1835103),(1251,116560246309013),(1252,1008926173768187931),(1253,770062),(1254,102816619602098),(1255,102816619372691),(1256,1085498366644265136),(1257,3481969),(1258,1135030266030686301),(1259,1080987070167130256),(1260,8523395675534191083655),(1261,8855473044873370263623),(1262,1089973926376145066),(1263,67707926414585169974591632),(1264,589326562126542395645128458378),(1265,138554371612844),(1266,9298280541963953766569),(1267,8523377664984039940300),(1268,986406530055766216),(1269,12549775403),(1270,8781650092015765012561),(1271,37783396411923846497050684),(1272,9335151511562608091308),(1273,1918659564040838266886),(1274,13872496542212319518776),(1275,14020088509751603503133),(1276,105561236906039),(1277,136352327213111),(1278,71939277558301695017074823),(1279,13651153631026661179442),(1280,4464580488031405129753),(1281,9298167940976341516444),(1282,1116976274834137143),(1283,16174817449),(1284,132505379938511),(1285,1441218405574565936),(1286,71939646596776408078753959),(1287,9335052420824927125704),(1288,1117027414004408500),(1289,139102986346675),(1290,15906201738),(1291,123154966773775),(1292,16979501149),(1293,968387732693991562),(1294,139102986543307),(1295,11585073225236054728730),(1296,1103514963975757970),(1297,8892330556458223648903),(1298,1103514961828012178),(1299,102264245534735),(1300,1085497268072218825),(1301,1080977169931051089),(1302,9298248997517256466510),(1303,8302034752697594929312),(1304,1085491220020134095),(1305,1076439481013772337),(1306,131951059542065),(1307,1116998270905163831),(1308,71939277603338244805198022),(1309,69521425950599287017750662),(1310,1013428127551529110),(1311,1094495120404332698),(1312,73148498426729117535846534),(1313,1040449725315760270),(1314,999920078253801619),(1315,8191349782456284315798),(1316,8191291231262544814215),(1317,1585329197751697487),(1318,8191327264458147061907),(1319,986404880519880904),(1320,114912791191690),(1321,74962293218737005958660296),(1322,134704738697416),(1323,134704738697353),(1324,1013429227600117964),(1325,123709622509772),(1326,968389382498336903),(1327,136904298930380),(1328,121510196502728),(1329,123709890977992),(1330,75264524574537828795818152),(1331,1085491219147604166),(1332,1013431426354913487),(1333,83022926962826),(1334,16175194339),(1335,1013431976714641568),(1336,977398780709625990),(1337,71939277553793147855814795),(1338,8966117539351138853014),(1339,1842040971433844776),(1340,8966135555399117086874),(1341,12986944728738600509465),(1342,139104597319899),(1343,100065222246415),(1344,8154384215269987958920),(1345,9298275989428407902297),(1346,995348850271780890),(1347,549711573879875066303928320088),(1348,999919527894032538),(1349,19193847834),(1350,1094498968359362743),(1351,27506272503542194532073478),(1352,4612231017210527285304),(1353,53332622934104),(1354,423388948615282714),(1355,27506161805062804009533446),(1356,1071983718934585510),(1357,8191345281055680217292),(1358,423369154989801486),(1359,9150589446846235230297),(1360,9187573055923462799573),(1361,72543851211628798608523421),(1362,9298244511517265076432),(1363,62871485144761566481203340),(1364,9187564047074940551344),(1365,12953297049),(1366,123709622419609),(1367,7626978365444732941555844298317849),(1368,134702725243050),(1369,9298163401634934923350),(1370,9150287690829337993309),(1371,157236471488541),(1372,7600522482462107058201),(1373,1040449725517127830),(1374,12765709902292852490266),(1375,71939277558301698171396240),(1376,8781650092566124912779),(1377,53332220182554),(1378,9298140877039728304144),(1379,436900847009071133),(1380,12987052816779058995273),(1381,12987052816779059101721),(1382,9298086840441269624910),(1383,126455716831366),(1384,3407966),(1385,563003286044213277),(1387,68725987041368),(1389,51680805052466),(1390,544987235649732633),(1391,999917878962176135),(1392,8781650092566125297799),(1393,238047958810662),(1394,69521425955105635693084872),(1395,589328980125800619537413562570),(1398,136905574064343),(1399,1121520017039089872),(1400,126456119574696),(1401,37481017459623294560436276),(1402,132504104468625),(1404,14161469587),(1405,136904701575337),(1406,1121529913046130869),(1407,8781690634858376126599),(1408,1121530463808970968),(1409,71939277558301698171396231),(1410,1080992019110232231),(1411,14020647011082119643196),(1412,1121529911972389045),(1413,1558296054712582203),(1414,134702188167317),(1415,9298276039463033012434),(1416,36574286156395327020269648),(1417,136905573965977),(1418,8191340772507713495179),(1419,1693481561117065304),(1420,1040450275608510671),(1421,1121528814205984976),(1422,157235464585233),(1424,12282380423),(1425,19193929742),(1427,119861331779735),(1428,9003105606939157643476),(1429,37782510950181813489139761),(1430,1013431975707648145),(1431,544987236320862256),(1432,186368428949510),(1433,118209782145162),(1434,846818090371742452383746809883),(1435,133603213631642),(1436,8191345281055680241869),(1437,712730),(1438,8966117537150907105427),(1439,12323339323644752551950),(1440,9187573055923462873297),(1441,770074),(1443,238048629981240),(1445,139102986608851),(1446,91819019985034),(1448,27506272508047443628711954),(1449,544983389170769934),(1451,8302025745497937526988),(1452,37783101318056363772248104),(1453,30830486416546749686562822),(1454,139104932823253),(1455,999920078253801499),(1456,12550619187),(1457,12549775387),(1458,66498742309027761852973196),(1459,999917328870269063),(1460,139102986576077),(1461,931039717331005828323848421448),(1462,139103053611165),(1463,139104060244125),(1464,132503232192657),(1465,73148203422957272563351750),(1467,1085498367919333552),(1468,1139544311555875029),(1469,8191327264457341984921),(1470,1139544311555612853),(1472,1135039612752363721),(1474,116009685147786),(1475,106114953126033),(1476,9298276032309361516649),(1477,1139547059864952989),(1478,120409074057373),(1479,436900847076114458),(1480,226503757856816),(1481,102815746990219),(1482,118207768879242),(1483,73148203431966121018425546),(1484,8892344075504718610592),(1485,563001634830377008),(1486,8080624277619236724887),(1487,14161502355),(1488,11879669915),(1489,13577366650333038387277),(1490,1085491220020125856),(1491,73148535482366097423524041),(1492,67103500542405933182173322),(1493,599230082514666463382942105804),(1494,133603213631654),(1495,9335043359741817061432),(1496,121510733349021),(1497,131951059927055),(1499,16712106073),(1500,2332699959924212464562009437978630),(1501,1540294300318351379),(1502,132505379938449),(1503,136903762043084),(1504,1121523315976560841),(1505,136903761952921),(1506,136905372786904),(1507,136905372664009),(1508,9298280542512233480372),(1509,1441220604597854264),(1510,1441220604597854256),(1511,9335174029561080225960),(1513,1612416766616059942),(1514,102816619602074),(1515,10469466139),(1516,623997044361407791259610415304),(1517,73148314103421714820661446),(1518,1085498363892015185),(1519,977398780709626007),(1520,136905506881717),(1521,1067475172176052429),(1522,8191340771957957787802),(1523,1121529911972421813),(1525,1094501165839081640),(1526,1044962122311327951),(1527,8929237562002467578061),(1528,1090001967211135142),(1529,139104932790485),(1530,113809252556943),(1531,1121528814004134022),(1532,1139547611365736648),(1533,1139547609688015048),(1534,73148203431966121018384589),(1535,102814673199251),(1536,8191340768109532520602),(1537,8781618566815152193671),(1538,4612231017210527318076),(1540,8265136760399987286172),(1541,12953264273),(1542,100066833784975),(1543,12953297041),(1544,121510599155912),(1545,1071983718196101225),(1546,8191345281055679996051),(1547,8966117537701804040339),(1548,1121529913046376658),(1549,1121529913046393045),(1550,9298244511517264969931),(1551,9298280541962209190092),(1552,1661881595122614352),(1553,8781695141206782566535),(1554,1089990971155439762),(1555,8523368657784717525126),(1556,74962256325246109492125894),(1557,13651712129607257440306),(1558,139104395952333),(1559,1139543212782157992),(1560,100067437764751),(1561,136905574113449),(1562,119861063278730),(1563,9335169527061635563692),(1564,36574175444404037701083192),(1567,34155991763781452579602449),(1568,1040455773166624934),(1569,13577348635934461657136),(1570,589326562126587434390785720521),(1571,8892330562506611876041),(1572,8966104026902922125513),(1573,139104932790453),(1574,9335174021314206367904),(1575,139104530170037),(1576,72846562326917117336223944),(1577,1089988771796639923),(1578,1121520016837714127),(1579,131956832190670),(1580,139104596926637),(1581,1581105),(1582,1135041812513890484),(1583,1135044011537268916),(1584,111611974123661),(1585,11879669898),(1586,7626800096939443895885715120914528),(1587,8191327264457945694343),(1589,1116992773347090489),(1590,563016480385097753),(1591,423374103060545565),(1592,224854087524358),(1593,1441220608355999797),(1594,213309618290737),(1595,222657211752454),(1596,123709890822301),(1597,1441187618846318617),(1598,222105711312945),(1599,120409073991837),(1600,133605831155925),(1601,981904030141407378),(1603,139102986313901),(1604,1121529913046163637),(1605,12550750355),(1606,157236269916174),(1607,7933036814230610911367),(1608,71939277558301698171216007),(1609,8781618567368733237383),(1610,9335052420824927109274),(1612,8191327264457341853834),(1613,133606099534002),(1614,98416425255046),(1615,8966135548799832473746),(1616,130304208887976),(1617,1094498968963571890),(1618,1094498968963571893),(1619,747734221765796387574675292166),(1620,73450582456316567458594962),(1621,1135009371148263485),(1622,8781690634857772138630),(1623,1441187618846277661),(1624,968391031765778567),(1625,8265082711149896015921),(1626,19193847822),(1627,8781636581217151434894),(1628,231450889044006),(1629,1040449725651321031),(1630,8523413693780991590534),(1631,9335151502766045298844),(1632,9187568547373012902034),(1633,1878064824006098994),(1634,51680268075046),(1635,11437499272096421175334),(1636,16174817453),(1637,12483698859),(1638,8744666513181148037259),(1639,13872514559911175979064),(1640,9335038906177552973978),(1641,1441220604597854225),(1642,4908892835657731691631724427624587),(1643,131957301805233),(1644,1139544862251122881),(1645,1089992620221554834),(1646,16175055055),(1647,1035951071812124711),(1648,9298244502719494168718),(1649,1139532766214004890),(1650,9187564047074940698790),(1651,136904768692437),(1652,68010268703105896915665053),(1653,8302034751047723122845),(1655,68010268685087100091564192),(1656,139102986543277),(1657,130306759286922),(1658,589326562126542396194884272266),(1659,75263934292245966224498783),(1660,121510666264714),(1661,1859699),(1662,1049465171377447046),(1663,1035947225669755014),(1664,9187564047075276095689),(1665,1121528814205788361),(1666,13825605647),(1667,13577312602188029493265),(1668,770127),(1669,927843788289327131),(1670,1080966175620202523),(1671,12987070831177568550941),(1673,927847083938529329),(1674,113262583087119),(1676,8302034753247350784207),(1677,133055739748507),(1678,1139547061408858292),(1679,8486466149785069477952),(1680,995415378779332754),(1681,139104596877450),(1682,1089998668676251814),(1684,9150287705671201398812),(1685,9150566928848098377817),(1686,133049296560245),(1687,9298248963432396005392),(1688,83571004678233),(1689,1139544862318518449),(1690,9298276039463033053394),(1691,98967926169768),(1692,139104933011692),(1694,139104597442732),(1695,67103352950441142543122578),(1696,139104060317896),(1697,1121530463741853863),(1698,76171514204273412018700455),(1699,8265100726655300206736),(1701,131957301805227),(1702,13577348635934797389872),(1703,13577348635934797389889),(1704,1085466478122467473),(1705,1135039612752502985),(1706,9187564045973885362352),(1707,1121528814205984944),(1708,914332989407846546),(1710,6510313560),(1711,8892344075504718643412),(1713,8191345281055680061597),(1714,40213812376413816909377341111314006216),(1715,1121524415823773900),(1718,15503966415),(1719,1085495067505451184),(1720,1076488417939357864),(1721,9150422813659485626426),(1722,9150404799260976144438),(1723,1117015863091470423),(1724,134704335896755),(1725,7896134288640320413774),(1727,70428415494743934782554318),(1728,123155503587415),(1729,123159664853081),(1730,1089973376687440038),(1731,8892344075503443116185),(1732,132506252353551),(1733,1121518367436062921),(1734,79171347423311),(1735,1044958273214808153),(1736,13577943111084603473968),(1738,1013430323420307610),(1739,68010268698602847581364384),(1740,8302034750498034778272),(1741,7969808679346547925128),(1742,12987016787982040105039),(1744,1008925627905581208),(1745,188022394642514),(1746,3506273),(1747,121509726740635),(1748,102265051635847),(1749,999919524135018579),(1750,32946327979816186408239144),(1752,73148498426727470214742183),(1753,9298194954321929101383),(1754,12282093703),(1755,614086269754220192650973413528),(1756,1121523862846480534),(1757,133602945179814),(1758,9150675058121249792105),(1759,136347026006119),(1760,103371422700298190545748056),(1761,103372086810108647520862296),(1765,1013430877135913114),(1768,139104395952301),(1769,76171477315259724014715049),(1770,130304678707373),(1771,67103537435899578898014406),(1772,15101075601),(1773,842273747646120104),(1774,1135041812513841332),(1775,9298249016208954138736),(1776,981896331747737756),(1777,5111783788315420822729688700616904),(1778,986403781008244890),(1779,1099011914909573335),(1780,8966117539351138852999),(1781,224852074258438),(1782,8191345281055143190685),(1783,102816619528360),(1784,7121285486199533084817),(1785,109413689245831),(1786,133603213631623),(1787,842273747176317063),(1788,869297544500756648),(1789,72542670417321905689469085),(1790,9335169527059689398427),(1791,76472860120873839417770122),(1792,8855504630552760828076),(1793,16711819465),(1794,7674777890850203615367),(1795,75263934283242612441890950),(1796,9187491977930661314694),(1797,9298262511619103187123),(1798,100617260589203),(1799,9335169527061635563697),(1800,11544125587),(1801,118209782366355),(1802,1040434330542112918),(1803,9298280542513910939817),(1804,118209782268039),(1805,15973671119),(1806,1396179110363332663),(1807,1094495120404078731),(1808,4827763197847772450249778675704006),(1809,75264524673637914204618920),(1810,139104933011688),(1811,102262299353139),(1812,8929233021562958790748),(1813,136345952133145),(1814,837755298705260571),(1815,463922442357047310),(1816,235851351547918),(1817,1179663),(1818,1117019163639873575),(1819,1085495069049110694),(1821,1094495120403939478),(1822,1094502817254269129),(1823,1094495120404390089),(1824,508960090515800143),(1825,12322888963682485264458),(1826,175929444278332),(1827,1441187618913443865),(1829,968358042658816138),(1830,123159127523343),(1831,51682348498982),(1832,1292601818639646749),(1834,129666223386726832070721624),(1836,51681409040401),(1839,15435489319),(1840,1360213543517290510),(1841,1013431426757140633),(1843,1094477526070567051),(1844,1099011913835569335),(1848,1824026575072108616),(1850,1837537373954220104),(1851,100616455266439),(1852,127005875183751),(1853,73450582469829566572069018),(1854,986391133134405766),(1855,8523395675534191108231),(1856,106390084321065885277839377),(1857,309521583996843517607345029160),(1860,71939277607841844432085131),(1861,9187491980683265704093),(1862,136905574195431),(1863,136905574064281),(1865,1013428677307007121),(1866,8302034751044568981649),(1867,8302034720258042044561),(1868,623997044324446744170179715276),(1869,15973703887),(1870,8966135553199758000274),(1873,71939572782774669333356749),(1874,37782510950181812616658984),(1876,8302034751048058667153),(1877,563003283695091741),(1878,9335174019114981859481),(1879,1013430877135978650),(1880,8302025743848803926161),(1881,9187564039927511089312),(1882,8117544790660069171340),(1883,1013431976714248337),(1884,139104933011676),(1885,9335174027911947329752),(1886,7896134267199843647569),(1887,9335174032310597722319),(1889,117657408552975),(1890,76171514204273412018692263),(1891,27716706363),(1893,1139543212849725616),(1894,824242854582894726),(1895,121502545199192),(1898,8117274542246364061836),(1900,563012082137047099),(1901,8302034753246813847705),(1903,76473745672688964753350822),(1904,9187491980684071370912),(1908,9298248970029465772060),(1910,1441218405574606903),(1914,12617991831216364118043),(1915,157236001890321),(1916,23690141710),(1919,436900846807678990),(1921,770065),(1923,842273747176325274),(1924,1179742),(1927,100063678832697),(1928,19193905231),(1929,130304678666394),(1930,102816619585650),(1931,2398310943702107897862),(1932,1094477526070345866),(1935,106691171974249232877436956),(1937,14967070798),(1940,1269854),(1941,9298239945236414078993),(1942,8117409651884519751819),(1945,7600761188634916823101),(1947,871575681714698272473384419345),(1949,7969754632302258978961),(1950,9187564047073665196177),(1951,19193847887),(1953,9150404794861318774800),(1954,138552290541662),(1955,85771570872335),(1957,8597191663976556691608),(1958,9150233632238566301712),(1959,157240632500311),(1961,138544975421469),(1962,1121528814004240556),(1964,106115422855322),(1966,871584749912597876765476184081),(1968,28790415374),(1969,20334698510),(1970,222657211752463),(1971,136343804387383),(1975,9298262516566905512115),(1976,23690608734),(1977,9187577550176570228888),(1978,9187564047073329619089),(1980,62128715735100),(1983,139104933027954),(1985,37480131907820815689252892),(1988,8929043885775664808107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb43618d091af5 0x20223c5c44b0a72 0x343441b818f019e 0x6dc52586bb114a) (w 0x1e2e3c58ab312a2 0x1f9c4ea8a7b10c9 0xb43c585330a6a 0x86c10888ed0a72)) (q (w 0xbd41b884e902fa 0x84629c802d05ee 0x11b433186a3153d 0x202a1b8c539005a) (w 0x28ac2998ac51246 0x3812274c5430a7e 0x23b427446a386d6 0x88c0e283710f17))) (q (q (w 0x84610882f50442 0xfb422584050a6d 0x299454f43718a72 0x8741b8854308da) (w 0x4d4384819886e3 0x8b42748f59153e 0x14e4016817d06e2 0x5b4155898a8333)) (q (w 0x84429c802d0332 0x2a0a0ccc2f505ee 0x1fdc155c94709ba 0xdc629c802d1232) (w 0xdc41f6c16d1315 0x14e401681990962 0x66617a82f70422 0x376c5ea812d0f25)))) (q (q (q (w 0x13a4096c21d031e 0x21944c5847902da 0xbd417b85390fce 0x4b609682f486e3) (w 0x10163fa847910e5 0xd5c20287531579 0x2c6da83230756 0x191418089d70b66)) (q (w 0x93408a81310cbe 0x11b46c787e50496 0x8b427486e71eb2 0xbdc0be812d1216) (w 0x14cc29a837105ea 0x14e401682110332 0xbdc0cc853307da 0x4b61088539005a))) (q (q (w 0x24620cccab51155 0x23b409642ab8556 0x1b8c483890c825b 0xb454f85430eca) (w 0x238c15543718a72 0xb46828a2b06e2 0x1f943c543718a72 0x2eb462f83710a6a)) (q (w 0x88411181bd038a 0x4b40c582f5040a 0x4b61088539005a 0x884108c16d05f5) (w 0x7145d68c5e86e3 0x23121f6c18b037a 0x14fc2a089af077e 0x1aec0b044e98a72))))) (q (q (q (q (w 0x2122067c11b019e 0x362096c19d025a 0x6760a98159088e 0x29b4384cafd031d) (w 0x2d0c4c08b348ea7 0x26043b8478b8f6a 0x1e2a3b8c7b51396 0x1dc23c5ca9309ae)) (q (w 0x127a3b8c8ef076a 0x28ac77f47938f16 0xd3c6b847f79a0a 0x12aa405ce250d9e) (w 0x38943678c810b5e 0x1b9c2bd8708921b 0x1a141268bad17d6 0x3b40618b368e13))) (q (q (w 0x9346fa82851233 0x18bc7b98eb8929b 0x1fdc607876e92a3 0x2a4c3c988809317) (w 0xbac096878b090e 0x11e43c5479388f2 0x29967c1844e8f17 0x26041b983c90236)) (q (w 0x1ed4477882f10f6 0x1e2c2438b431526 0x4b43c986650be2 0x268a53dc47905d6) (w 0xbac09684791376 0x2ace664818e953f 0x175255ac30d1379 0x2af657882471566)))) (q (q (q (w 0xbac0968685153e 0x7c422f817c953f 0x117e17b82f50436 0x2b5607a8539031e) (w 0x2334315c4310c55 0x163447983c906e6 0x2b664778a930f6a 0x2b5443f887b10ee)) (q (w 0x33742e9856116fa 0x19943428487153e 0xbac09686010f26 0x190253dca7b08f2) (w 0x4b43c54641831a 0x260c463478b85d6 0x20ac42a885f0a42 0x29ec23c878b1a12))) (q (q (w 0x4b42e8877094f7 0x299254fc47905d6 0x5044c083730792 0x2a4c3da88ef10f6) (w 0x1e2c54f848706da 0x3d43c9866514f6 0x26ec5f5436d88f2 0x299423c89a294cb)) (q (w 0xa2a4d1c2eb025a 0xed40d289d9003e 0x45409b8ac30016 0x15840c78e670586) (w 0x11e44d189cd0c2e 0x4b41b68709049a 0x342442a428b85d6 0x268e23c8f4515ae)))))) (q (q (q (q (q (w 0x273430b89a50ee1 0x934384828b1346 0xdb423c82eb025a 0x1dc60418ab48517) (w 0x21e444d85ad0e85 0xa2e23c828b0f16 0x93416181151675 0x17c43208dee8e87)) (q (w 0x376c2e48d4a9347 0x135c16282c30cfa 0x268c5a18a93022a 0x11e41b6828b0e86) (w 0x13fc700867c8517 0x34f41108d7902fa 0xdb60c482f705ea 0x1d44008c0f0f95))) (q (q (w 0x2d0c4e5882f0236 0x314a3c5c78b090e 0x13fc6b182c319c6 0x3c7c49149a3826a) (w 0x121c4d187cb10f6 0x884111817d0282 0x1e4c3a182f505ee 0x11e4145878b055e)) (q (w 0xbac09685390896 0x91c559428b81ea 0x28ea3a1c9bb15e2 0x1e2e144846b0052) (w 0x135c0b088e109d1 0x18723c9c4cb022a 0x1bda4d2c2830af6 0x15cc4b546f78ade)))) (q (q (q (w 0x15fc2354a7b8cc6 0x116c2c24a9f8512 0x29ec32c827f1567 0x104c4d286f71bce) (w 0x1e4e3c984d494f7 0x1fdc0b6843f0a29 0x39ea55ac53908da 0x2ad44b5831b0af2)) (q (w 0x1e4c1b2805b1536 0x29ec4d28c9d05ee 0x21ac209871d153e 0xbac09686850baa) (w 0x4b407a828b0e86 0xa2c435457985d6 0x34141b88d0a8e87 0x241c0b281610106))) (q (q (w 0x133c26b84e90eca 0x29ec3c98c9d00b6 0x175438e8a9f134a 0xbac09684130d0a) (w 0x3d42bc8a070e86 0x10410d80a88af3 0x5f4458804d00a6 0x132c0a5813b1b52)) (q (w 0x198c5278413147e 0x93c6c58c1b1ae2 0x104c651818f05ee 0x132a3a1c685194a) (w 0x32043dc896b074a 0x1d0c58743a58826 0x1a146b68561074a 0x5f23a1c5390826))))) (q (q (q (q (w 0x2ad617b82f50442 0x28fc265814b05ed 0x362c55a8a4f0826 0x35b42b083a5161e) (w 0x21ac3a184130d0a 0xbac09685390af2 0x16ca1d2c28b01ea 0x15e632f865d092a)) (q (w 0x241c46b88c70ec1 0x7bc0ad47438eca 0x86c17a4a4f85ea 0x143c527817c95ab) (w 0xbfc0c782f715aa 0xa240148469095e 0x13a2527c5f901d2 0x2ba629c89d50e86))) (q (q (w 0x1d642a182ab1a55 0x34145158163116a 0x56c0ae811502da 0x1a14664875295d7) (w 0x2c9c2ba86628ea7 0xa2257bc2850506 0x197c32e84570aea 0x1d4c2ea8af71af2)) (q (w 0x15cc2304af78d0a 0x196455945738cc6 0x9fc37b86150ae6 0x1d4c2ea8a9f134a) (w 0x3cda37bc68515ee 0xaac56288811a56 0x2b2c44e42ab928e 0x27543a9c8b50eb2)))) (q (q (q (w 0x4a428c49478a72 0x251c1f988d70ec2 0xfce07a853913aa 0x63417a8dfb05ed) (w 0x173c141857b0c2e 0x52c1be805e8ec3 0x2bac04581e90a1e 0xbdc033816d05ea)) (q (w 0x364527800b031e 0x3d429c8761048e 0xfe41f9840d082e 0xe94145886b0dee) (w 0xbac09686850b9e 0xbac0968685157a 0x341447182aa80cf 0x2ba417b816d0117))) (q (q (w 0xa2c43586f701ea 0x4b434285cf074a 0x320457242ab85d6 0xaac2b08b0f0602) (w 0xe9443586f700ce 0x19e175812d0516 0x1b7a155c57d08d5 0x15f668283f398b6)) (q (w 0x2ad423683710fed 0x2ba237bc53915f6 0x26ec37b808b06e2 0x22a37bc2eb025a) (w 0x1872045cab506e2 0x11b422b87f714da 0x1a140c482831332 0x197a3b0c2eb025a))))))) (q (q (q (q (q (q (w 0x72246bcd79164e 0x11b43fb82230b56 0x362c194803f08c2 0x3a43b0827f11ae) (w 0x19723b0c2eb025a 0xa243c581c11af2 0x2ad41b88761050a 0x1bdc175812d0a72)) (q (w 0x8841088ab486e3 0xdc429c808a8423 0xdc60de82f48117 0x3d4435808b00cd) (w 0x3caa033c3a50516 0x150c29f8ac5093e 0x220224fcf710117 0x127a37bc83d0252))) (q (q (w 0x35c4331846d15aa 0x91c0c788d71b16 0x33746b6868515e2 0x127a3b0c2eb025a) (w 0x2adc694478b9c56 0x251c54988d789be 0x1e2c60788e393aa 0xe9407a853919ba)) (q (w 0x1d8403382eb025a 0xa2c1d2806710d6 0x231474087d68ec3 0x14e454184831a56) (w 0x15e4527478b81ea 0x32c46bc80d919ba 0xa246b681a914ba 0x251e142824f048e)))) (q (q (q (w 0x251a4cccc2908d1 0x4b429c886b0ec2 0xe9414580f505d6 0x4b46b6476180ce) (w 0x14e4471494785d6 0x4b466e48e381ea 0x1e2c0454a4f85d6 0x88c2e889e48117)) (q (w 0x198c0e282f48f17 0x127e3c5849f08da 0x293c04589550ec9 0x84403383a5093e) (w 0x19e29c80f50ec2 0x214c43687e51b39 0x2c45a80e90eb2 0xb0c08a80c302c2))) (q (q (w 0x1c24532818f1cce 0x22e12689cd0a72 0x15821d2c24d0509 0x1c2404586171ada) (w 0x22e12689cd074a 0x2a344a68413164d 0x374c14285610cc6 0x22c14181a30382)) (q (w 0x4b4033824d139a 0x19e14580f505d6 0x22e0c6822d05e9 0x218c56680cf0ff9) (w 0xbd41028e4f1056 0x15d462f808b181e 0x4b43428d6d1376 0xa0c0c88af105d6))))) (q (q (q (q (w 0x22644a18806819f 0x127e607889f10b6 0x2a1a067c067019d 0x14fa384ca8906ca) (w 0x2efc38489d50e86 0x3104045816d0016 0xbac09685391d1a 0x1c2632f846d05ee)) (q (w 0x216c3a1cd8d0a85 0x34140b288b50eb2 0x89c2fa85ed1372 0x115c22d87090af2) (w 0x11b42b1886b01d2 0x9bc17a865f0cba 0x33c062827f04ae 0x19c14582eb025a))) (q (q (w 0x3d468489ae819f 0xbac09689ba8af3 0x64424f857c8e13 0xa0c57887091ada) (w 0x1d0a24fc2eb025a 0x22d43ac885b0af2 0x13322bccd0502ca 0x33742bc44cd8266)) (q (w 0xbd4175812d044e 0x58426b87528af3 0x17c22e81150996 0x1dbc47183670756) (w 0x25c0b680e90016 0x22c435809b0146 0xbd417b81d50af2 0x127c0628257031a)))) (q (q (q (w 0xa2c175812d019e 0x36e462f409b80ce 0x17b455f87aa8147 0xbd410282270bea) (w 0xbac0968bf70052 0x15d434240cf8322 0xa2405180cf1d8a 0x28e175812d050a)) (q (w 0x3414144819107e5 0x89c17a40cf8136 0xfce52780cf044f 0x20ec4558eab1019) (w 0x15f656a818e893f 0x17d64528a911141 0x80404186db1271 0x1b844a486c28db7))) (q (q (w 0xbd40b682050db6 0x22c142823305ee 0x120c607849e8db7 0x8cc0c8857d0db6) (w 0x28c1f982850512 0x33e06780670136 0x174c2bec31f1331 0x158c175812d019e)) (q (w 0x26c05183f310d6 0x36c2067c28b00ce 0x26c14282890116 0x22e06783f300ce) (w 0x1b6e77488dd1009 0x1ed446688991ea6 0x5b4476849f0a7e 0xa4234846d05ee)))))) (q (q (q (q (q (w 0xa1414482330352 0x33c04582eb025a 0x26c05183f310d6 0x2582045c0670516) (w 0x23d458c8ba7173a 0xc7c5f68c2911ee 0x62c2cb409b8b6e 0x33e503808a8147)) (q (w 0x25243e889231131 0x3d429c8211122e 0x2272067c08b019e 0x120c6c281c10cc6) (w 0x22c0c580cf08da 0x3324174408b80ce 0x342451688e8819f 0x22c38480ce8423))) (q (q (w 0x21b44ce8852819f 0xfce12289cc85d3 0x317a24fcdf105e9 0x165e34283f30aea) (w 0x4b43fb849f0506 0xbac0968d6d05d6 0x1c2624f8df88b6f 0x22c06787f707e6)) (q (w 0x1d4e2fa88a28e87 0x174c43585630135 0x21ac2b1857c8ec3 0x16dc3a185d30ec2) (w 0x19c14582eb025a 0xa0a2dbc0cf0116 0x127c5784743893e 0xc041a78bc88ec3)))) (q (q (q (w 0x2bc41228c5f0b66 0x1f4c69788dc8f17 0x61a3d5c7d711e2 0x39c40ed82a10552) (w 0x2294451818f0bea 0x1eac49183cb07e6 0x23944a4879b0ec2 0x1e2c4778a93122e)) (q (w 0x22c03380cf0b6e 0xaa60c58e168543 0x1fdc1e5c22105e9 0x16de175812d1ada) (w 0x315a1f6c3ed05e9 0x1eaa2fac2eb025a 0x23bc4e580750796 0x16dc1f688e50f36))) (q (q (w 0x19c04582a1140e 0x16de2b18c408543 0x21b43e489d31a0d 0x15cc35f82051af6) (w 0x341421d816505ea 0x165c1f987430c8a 0xbac096865f0d0a 0x15ce23686630b16)) (q (w 0x255c3998b3f09a1 0x13740cc86bf1a56 0xabc720816509ae 0xc941df80831506) (w 0x15cc3f288a3135e 0x3d4175812d0a72 0x120c236808b00ce 0x666067828b0542))))) (q (q (q (q (w 0xc7c58c843b16e5 0x165e18f84688ae7 0x22720ccc9470331 0x19c06781990f16) (w 0x19e15084830116 0x120c03383ed1139 0x119a033c08b0542 0x1e32045c14b098a)) (q (w 0x284c12b40cf91ca 0x19c2f885788333 0x185453d8b268543 0x15d42b789510512) (w 0xfb63178e250d9e 0x1e4c267805b1939 0x15e60748413134a 0xefc42a8ac70ff9))) (q (q (w 0x150c26b8579122a 0x1d3c45a87590a7e 0x35b417487f7181e 0xbac096868507da) (w 0xbfc66c42e98a72 0x2a7c5bc8d79095e 0x15fc2bd886b08d2 0xfb417482850512)) (q (w 0xbac09686850a72 0x24e4094885485d3 0xfb60b281610106 0xa8414580f505d1) (w 0xdb40c742e980ce 0x34f21b6cca308be 0x2c9c30a454398b2 0x21da2bcc62f0d9e)))) (q (q (q (w 0x18aa2bdc805158e 0xf141e488f30b1a 0x239447789150f36 0x303c352857b1526) (w 0x21ac1b68579131a 0x199429c856116fa 0x3d4175812d0c02 0xba403382a10516)) (q (w 0x1a1415085d486db 0xba42bcc2eb025a 0x11ac1a184ae8aff 0x2de4317846b88ca) (w 0x15844358de70826 0x1d3e3178d428c57 0x234417f836b1491 0x141908c99095e))) (q (q (w 0xdc61b881a8895f 0x21ac5bc874f095e 0xa242bf85610c56 0xa8414580f50a72) (w 0xba403382eb025a 0x163406742e986da 0x11b4367889c86db 0xba603382e90906)) (q (w 0x198c32f85751dbd 0x251c150898a895f 0x11b425786848aff 0x2a6a257c483113a) (w 0x19f432185c90876 0x12bc2bf462b8cf6 0xba403382eb025a 0x15fe1378256895f)))))))) (q (q (q (q (q (q (q (w 0x6a4578800704ad 0x197c31d8d850382 0x12bc2bc474f8cc6 0xeac1b18bbe8af3) (w 0x272c1da800b00e6 0x3a4073845b11de 0x29741b847618e9e 0xa141448d431af2)) (q (w 0x13421b8c86b0ec2 0x2d0c08a8761934e 0x30523c6c0e901ce 0x1e34142819915f2) (w 0x31c46f587f88333 0xf2447984310e4a 0x1fc35289150af6 0x26345a189cb181e))) (q (q (w 0x6644778a9306e6 0x4b44358a9309ae 0x22720ccc37105d6 0x66423684830e9e) (w 0xdc60b681568333 0xba425781990af1 0x66615080670516 0x45450a8a850cf9)) (q (w 0x244412682c300b2 0x305c192800a85d3 0xba469c846d0fca 0x3d429c85d5142a) (w 0x164175812d0d0a 0xba6488824d0586 0x19f417c808b0015 0x2a340f681e915f2)))) (q (q (q (w 0xba42e9856103ae 0x93448882c300b2 0xa84175812d0d0a 0x1c22045c0670332) (w 0xbd41f987f70442 0xbe670782f485d3 0xb14257c14b0cf9 0x376c0be81e903e2)) (q (w 0x15d414187430af3 0xbd417b8afb0cc6 0xfcc174846d05f2 0xbac09685390d0a) (w 0x6f46ed42e98bea 0x15d617a82850512 0x66415080f505d1 0x15e2174c08b00ce))) (q (q (w 0xbdc17a8af10e12 0xeac03989ca8af3 0x19f42e585f306fe 0x198c24a845b16da) (w 0x62411081c502fa 0xfcc6b685390af2 0x2dba2bcc2f505ee 0x117c0f8817d01e2)) (q (w 0x15e414285751be2 0x14e417a82f710d6 0xbac09683f305f2 0xa2c07a82a10116) (w 0x19e03382e90332 0x25842da837f1471 0x1fb2045c31f0ba2 0x116c538406780ce))))) (q (q (q (q (w 0x24843e8412d804e 0xa2e0f8822c8333 0xa863fc811d105d 0xbd2174c47710d5) (w 0x35146c242f99216 0x117e01481a887e7 0x36122bcc58d11fd 0x3c222bdcaf11b62)) (q (w 0x30fa033c0671816 0x231c40045b5841e 0x1d6436145f3956e 0x40c2ba45f591ca) (w 0x21b22bac2f70cc6 0x20b2352c7ef08f2 0x1f9a361c7df08f2 0x16d4452470988f2))) (q (q (w 0x11e43e445b58fb2 0x2e242da47438f7a 0x188447945b5914a 0x1e362098b668e9f) (w 0x294055834d0081 0xd361be8da6814b 0xb204fc271013d 0x14c46f4402d8a2e)) (q (w 0x168e2e785a284e3 0x3dd2366c52f0d99 0x147c55b47938ba2 0x1fde2f886408fa7) (w 0x390a15fc0c5057d 0x14a472745258a4a 0x147628e8ac891a3 0x19ea154c5f10551)))) (q (q (q (w 0x59c74b48e38a02 0x23c6293898491db 0x2e3a2b9c5350ae5 0x33dc4e2451f8a3e) (w 0x6160c281e691ff 0x3d720f3c5291a11 0x14d42be451b8a36 0x131e26382c48afb)) (q (w 0x238a04dc5350135 0x173c71146358c6a 0x134e0c584d291c7 0x351a032c10300c9) (w 0xf343d549158602 0x10e41818ba88f57 0x21ea490c9a1083e 0x163461f49439a9a))) (q (q (w 0x20cc41d87c3041e 0x113c4354947906e 0x19ec616863e929b 0x22124a8c98f0c7f) (w 0x162c2ff495580ce 0x25540bc8f08930b 0x1f5c23e87bc92ab 0x132c1278d589317)) (q (w 0xfca4c6c61d099e 0x35cc41642f985f2 0x33c5488b889333 0x140c75a85569343) (w 0x25564aa82f6934b 0x2e5a4d7c0751919 0x2e6247dc55911f6 0x177a24ec557093a)))))) (q (q (q (q (q (w 0x31146db45df8316 0x15621f4c3e90ab6 0x1e0c46e49cd89e6 0x11dc41847839a9a) (w 0x26846de482d905a 0x46c54549a1819e 0x21b46868a8a940f 0x1d4e4d087529427)) (q (w 0x2686446847710e5 0x15ea50acad9112d 0x26a516cd85037a 0x2fb4620857d0382) (w 0x104c265409b8ba6 0x31041ee8abe8afb 0x26bc3e14a4f863e 0x2c3a4d7c82f0ff2))) (q (q (w 0x2996209898d0f72 0x250e43b894310fd 0x263620984f31319 0x228c4368477110d) (w 0x1e0e2dc878290db 0x270a416c82d1075 0x173c52747318e62 0x29c61258e12949f)) (q (w 0x1ed446687ab11dd 0x20cc3a788388f57 0x333a53dc83d106e 0x23143cd87f10b1a) (w 0x239424188bd1506 0x11042354a858ea6 0x305c12780e70c32 0x39c4cf446b882e)))) (q (q (q (w 0x2a4030817e933f 0x1d3c4264a87815a 0x1d3e423884b10a2 0x1d3c54282a70fd9) (w 0x255429c87e5150b 0x15845ea8616953f 0x24641d24617849a 0xf343e24919953e)) (q (w 0x22bc4a38b9b11de 0x3b6442145b58b6a 0x251e50a8ad7105e 0x1342559c3670ba9) (w 0x251c3428ab31d9e 0x14e43f289550c02 0xa9c16887a49567 0x212c45288370fde))) (q (q (w 0x2a7c48c89551566 0xed455383aa9567 0x4cc0bf88ef0bea 0x14e43f285b5128e) (w 0x16c02680530c02 0x138c3148592809b 0x33c10388ef06e6 0xa9c5cd8a9311d2)) (q (w 0x229444888370fde 0x13455945b59096 0x1f9454f89190b6a 0x326a026c9550a72) (w 0x134005824f0832 0x255430085b5128e 0x14e43f28a9f1232 0x34c429c8a84809b))))) (q (q (q (q (w 0x3ca430b45f592aa 0x241426549198bea 0x104c2358905899e 0x16d4549894709ae) (w 0x17d4300853912aa 0x84a026c919009a 0x2e8c3928b9b18e6 0x1a0447289d30e1a)) (q (w 0x2a0c46288bf0fc2 0x120c23f848109be 0x14e44aa8919009a 0x11ae0308ed4809b) (w 0x2b4c56b86db12ae 0x2a4c26b88e50f36 0x2c15787ab113e 0x1eba26fc04d139e))) (q (q (w 0x39d47388a7718fa 0x137c44c45b59526 0x226c3a5860a89bf 0x21ac072846507f2) (w 0x1e3c23b846d1a5a 0x137c44f85f595a2 0x158474e44df809a 0x39400586170272)) (q (w 0x137c12683a5139e 0x176c33744df809a 0x224c1688b9b0c42 0xb343d746db912e) (w 0x1c8c39281870426 0xf2436d88f30862 0x1ea4152829f078a 0x23943a988ef1526)))) (q (q (q (w 0x255426f874f14f6 0x164c0f187ae8427 0x139c27186510cde 0x30143cd87a9053e) (w 0x377c44888e50ea6 0x1d3c45282d11142 0x137c53d821312aa 0xbbc16888388427)) (q (w 0x225a36dc64d0c42 0x1ed43b589c30bea 0xa240c88469060e 0x11dc43580e508da) (w 0x84e44c8213009a 0x3b643358d4f1065 0x3de4549877f142a 0x2554424860111ca))) (q (q (w 0x3002109c4df0426 0x84c44c44df8266 0x1dac398888e8427 0x11b423483070f6a) (w 0x84c23b886b01ca 0x3c1a026c899009a 0x3342109c2c503a6 0x26ac16145f5862a)) (q (w 0x1a479d81808cd7 0x20ac049885480d3 0x1cc661085e48303 0xf14152829f1b59) (w 0x1dfc49589131a9e 0x8344728f790e1a 0x2b6431188f28e97 0x15e41e4874b08fe))))))) (q (q (q (q (q (q (w 0x11944354579841a 0x223a311c46d08ee 0x13442486650af2 0x3943f6404d92aa) (w 0x13602688988af3 0x2a3a5c0e511ad 0x13fc267474f94e2 0xca649a83288ea7)) (q (w 0x22723d5c03b014d 0x106430e404d809a 0x11240ad48a1849e 0x226a462c643117f) (w 0x21ac48b870f0a42 0x2aa46bcb3705d2 0x235c43c491982ce 0x62c462867a91af))) (q (q (w 0x16b43e8821300c2 0x23165498f0309ae 0x227c34e86210cd9 0x23943d485d70b5a) (w 0x1fb249ac48108fe 0x17a42f587d11232 0x13c02a82451a3a 0x24d434282c50586)) (q (w 0x56a2f4cf030906 0x1194210843d0872 0x1f543f8806101ca 0x120c78185e90012) (w 0x235c02688c508da 0xe405442fd85fa 0x21e459b82fc8073 0x16442da42fd8cd6)))) (q (q (q (w 0x2a446398651054a 0x1c343da88cd0c42 0x17441d945e991ca 0x1a142e8875e918b) (w 0x245c4ca804d106a 0x1edc18242fd85fa 0xbfc1bf8a528ebf 0x20f23dbca390752)) (q (w 0xf4c3af48d795ae 0xbf443c49198606 0x30142408b2a85fb 0xb442f48b9b18e6) (w 0x16d249ac8e50e1a 0x2e6c63982090d72 0x2394386847711de 0x19c22dac9170e1e))) (q (q (w 0xbbc63e864d1ce2 0x1c341688b9b18e6 0x193624088e50f52 0x1ae602e800919a9) (w 0x21a443785e910e5 0x174162444f889e 0x13445cf800b10d3 0xbf454984d7099e)) (q (w 0x19ac35c82c490df 0xe611280388cd7 0x1ae60c787d51c52 0x63c69780391505) (w 0x3c0c35c860b13fe 0xfe426b869d076a 0x8cc12284d509a2 0x74c02e804f00aa))))) (q (q (q (q (w 0x13429c82c50586 0xbf443787b50f22 0xe617e866b0e9e 0x376c3f680e500d1) (w 0x11b41618641138e 0x1354268843909fe 0x21a4241853912aa 0xbf443782e90e9e)) (q (w 0x113a01cc04d0072 0x1a61fc89170e1e 0x1fc2108c2a70421 0x1f7c3fa87eb126a) (w 0x1a452080e50422 0xbf4424800906ce 0x227a034c9550072 0x31cc59542118bd2))) (q (q (w 0xba64198897179a 0x84441c85b51151 0x21ac226832f05d2 0x1c3c38688ef1526) (w 0x1a44b188e5122e 0x135c26784d107f2 0x255401c88491526 0xb4441a406985fa)) (q (w 0x20d2108c6db0ce2 0x193441c444f926a 0x17a422782e88bd3 0x1ea438684810422) (w 0x2124034889f11ca 0x2532034c9550072 0x2be4520421181ca 0xa9c3f68211089f)))) (q (q (q (w 0x135c2678baf07f2 0x1c3c17e88491526 0x255401c8069122e 0x267c2bc8a4080d3) (w 0x13fc3a5421188da 0x11dc43584cf0c46 0x120c108886a8af3 0xbf401c806908ee)) (q (w 0xc341748d1e8073 0x16d4415406990d6 0x1a44d38db3107e 0x1c34387844d065e) (w 0x239448b8a9311de 0x104c30b886b08ee 0x133c26883f90832 0x1a617e803912aa))) (q (q (w 0x1d2c2b084f9161d 0x2654435841308ca 0x2a4c48b846d08ee 0x135c17e80390c2e) (w 0x1c3c4a6406980d2 0x133c1fc8413122e 0x133c209886b08ee 0x15e2108c2fd0072)) (q (w 0x265423b886b0826 0x84426b89171526 0xbf401c8069166e 0x1a650483a88073) (w 0x244201ccf290071 0x32c30e421180b2 0xe444e42e98192 0x17441f08e8885fb)))))) (q (q (q (q (q (w 0x149e293886a8af3 0x16d64e28517145d 0xbe22f4c36114bd 0x187c3c142f991fe) (w 0x271230bc67b0cfa 0x14a442d464d94b6 0xd846da83aa8a53 0x11a44e2864d07a2)) (q (w 0x149c28b80e90642 0x148c43c466b8a52 0x2972335c66b0a47 0x1ae60038cb10842) (w 0xa1a36dc5d10f6d 0x2a3a5cc410c26 0x362c182474f8cd6 0x13c42778b0f0f07))) (q (q (w 0x198c58747b789e6 0x133c53c8a5b09e6 0x271428b85711512 0x1e0c53247d58826) (w 0x132c4c684f109de 0x2c3ea805b0266 0x271428b88a1151a 0x149c2b084130cd6)) (q (w 0x15c1d8405b8a46 0x2409c8cd48f07 0x28f4207872a8fab 0x102c22b8d18881f) (w 0x1cae4e285170996 0x102c350c6a10995 0x124428b8aef12e6 0xd8420747f1938a)))) (q (q (q (w 0x2914278864c881f 0x10544cf8a3b081e 0x271428b874f01ce 0x103e29185270cd6) (w 0x1cac6e581391481 0x2433583670e57 0x19f23a7c9c509e6 0x115c52d883997c6)) (q (w 0x21be4e284f30a2e 0x19f42e5818d0c55 0x18ae4e284f30a2e 0x145c437855316d2) (w 0xa0a437c9c509e6 0x18ec6e5813904ae 0x2fec5768b0506ca 0x25d457786630696))) (q (q (w 0x2714279800910de 0x16c293840f0e9e 0x4e4335844e90df 0x13cc31583651b96) (w 0x145c4378a3b138a 0x16c207874f0cd6 0xca4234444f8a4e 0x21bc227897515de)) (q (w 0x271428b84f30e9e 0x103c293805b0cd6 0x19ac39589c48653 0xd9c004852700b6) (w 0xf41aa444f881e 0x28b417a403d8b62 0x5ec01e818b058a 0xeac68d8055010a))))) (q (q (q (q (w 0x296c2ad831508c2 0x271428b8973060a 0x394207805b0cd6 0x1e2c17c403d8a4e) (w 0x16bc1d5808502f6 0xc1433185b5062a 0x16c01e849112e6 0x13c420783670652)) (q (w 0x271422784f509de 0xc1201ec52701ca 0x13c4277803d147a 0xf629389c5089e) (w 0x14a202dc3650995 0x29f201ec523007a 0x2e5a17cc18d1422 0xfd2194c30306fe))) (q (q (w 0x123c3af43659c06 0x13cc5188aef0912 0x103e2e889c507ba 0x145c53384550995) (w 0x15343ab844f938a 0x27141ee8491091e 0x375a2a6c40f0ba2 0x16d618280ef062a)) (q (w 0x153451884f109de 0x153601e89c50a2e 0x124424784f10ec5 0x103c2a682350ab2) (w 0x17444e283dd0a2e 0x14a4291803d0a4e 0x2c5998b3c807b 0x25c52742358ac6)))) (q (q (q (w 0x23dc5d285a30116 0x296c6088361046a 0x15c6138491091e 0x174c4b0831f0762) (w 0xf433589c50a2e 0x2a6a045c5290a4e 0xf74294405b80b6 0x296a04bc08b138a)) (q (w 0x102c4b9423596d2 0x158c32f809a881f 0x296c2058b18891f 0x271404583d112e6) (w 0x15cc247454d807a 0xf404b854d14b6 0x2714045852907a2 0x103458c40978a4e))) (q (q (w 0xf44b98a5b091f 0x2714045852907a2 0xb0201ec527012e 0x2ce45ab408b9bfa) (w 0x296a04bc9c50a2e 0xf440f454d86c2 0x18ae4d987ea8ae7 0x113e4e2854d089d)) (q (w 0x234a335c54d1389 0x224c3f586210536 0x1d3e483815e8e57 0x1cac31088dd0f46) (w 0xf444c881f1136 0x1cae03985630136 0x1f5c35f820f12dd 0x2c71a8c8f02be))))))))) (q (q (q (q (q (q (q (q (w 0x227a3b1c03d1146 0x1cc02987630e56 0x134422a81150756 0x145c3358a450996) (w 0x158c04d849308da 0x14a422789c515de 0x224c11e862a8cd7 0x226401e8617103a)) (q (w 0x2cb40b88849146a 0x271428b82af0276 0x22c41a4617822a 0x14c0eb87630c2e) (w 0x115408a83ab00e6 0x296c52284cb09a2 0x19ac17c85590a9a 0x2bbc28b85630136))) (q (q (w 0x113c4e2849308da 0x145c4e285530a52 0x1d44c4408b8a4e 0x1fb43e8829b0336) (w 0x15cc4e283df111e 0x118c0618e4b113a 0x133c2658115073e 0x145c1e8864d137e)) (q (w 0x22c1ee85630136 0x22c2078529138a 0x14a43f88529138a 0xd9c3ea408b8a4e) (w 0x22e045852285f3 0x2714294854d0aa5 0x145c04584130996 0x25c2a686a0873f)))) (q (q (q (w 0x271420984cb073e 0x148c29385170116 0x145c1ae85b48117 0x25e4e284ef09e2) (w 0x3ac0bb8f0f1091 0x105426183ab003e 0xc1418a8a3d08c2 0xf428b864d0ab6)) (q (w 0x271404584ef09e2 0x38d44b8439f8a52 0xf4455880d05c2 0x201c1188834881f) (w 0x187c162889f1136 0x28cc2b9840f0cbe 0x5d40bb88c91092 0xeac039801f01d6))) (q (q (w 0x105426184c50ba6 0x28f42308e2107f2 0x135c01e8305062a 0x14a41c884f509e6) (w 0x13c42778a590ab6 0x8c64e285170116 0xd74045439f873e 0xc7c710440f938a)) (q (w 0x34b441e444f8ba6 0x194c0af8ee90236 0x95445a88cd0592 0xbcc0c5870d0e22) (w 0x28cc324858b0b62 0x2324424823106aa 0x3ac0ba81770202 0x13141d58073003e))))) (q (q (q (q (w 0x118471084150986 0x113c1828315147a 0x13c4279803d012e 0xe7c1c884f509de) (w 0x22c294840f0ab6 0x1eda01ec9c50a2e 0x145c4e2808b0826 0x296c4b5831b0ac2)) (q (w 0x22c27784f1060a 0x271201ec03d138a 0xf4045852912ba 0xa6c3f6403d8a4e) (w 0x25e26183aa8117 0x4064b0837d13cd 0x259a01ec03d0a45 0x378c32f415f862a))) (q (q (w 0x5ac36785128463 0x103e1b583aa873f 0x154a227c2371261 0x104454d446394c6) (w 0x7bc03845138606 0x145e05380ad00e3 0x2792291ccbb12d5 0x238c2cf8e37037a)) (q (w 0x14a61a084608a4f 0x362289ca630a25 0x28dc40940c18182 0x22e045881e8ae7) (w 0x34544238e2f1025 0x7c23445b1807a 0x1dc3e540238046 0x60401e80931396)))) (q (q (q (w 0x4a425d4181807a 0x12ee463874d007a 0x27ba2dac03d1735 0x66c1014617807a) (w 0xe0c3c3462b807a 0x24e01e80928c9b 0x65c13d466b90f2 0x169433141978532)) (q (w 0x1c4601e88e48d43 0x156a395c1711d15 0x5d42ad476387d6 0xc74492478787d6) (w 0xf44bf8160863b 0x1e8e17f8c088f17 0x1d8a3dbc21d0bfd 0x366c129476382f2))) (q (q (w 0x13a601e84e884a7 0x212a3eac129056d 0x31ac17947f1923a 0x1ede2e287b690df) (w 0x1eba29fc03d0a7d 0x3ccc43147af807a 0x232601e8b429127 0x20d229dc8790a76)) (q (w 0x1384403466b8cd6 0x1fe472889ae91a7 0x2b4246ec82f107a 0x66c3e048e5807a) (w 0x79c42d48f78f9e 0x2476593828491ff 0x272a492c69904f5 0x251e6828935807a)))))) (q (q (q (q (q (w 0x75a4a6c03d1e21 0x20824abc2c51eb2 0x1a724b1c8910336 0x150c17a469d807a) (w 0x25be01e8a948a87 0x25c601e80830735 0x25d601e85411109 0x1e72108c211166d)) (q (w 0xf40b0479d807a 0x59601e816482c3 0x58a226c03d0899 0xf44914163807a) (w 0x12f601e84bc9247 0x14f22a0c03d0a81 0xf4228453d807a 0x114e01e845288a3))) (q (q (w 0x24aa25fc03d097d 0xf41cc492b807a 0xe6e01e839a8733 0xe721cbc03d072d) (w 0xf44a2439d807a 0x1b7e01e86de928b 0x2a72465c03d1195 0xf44a5497f807a)) (q (w 0x262601e8a909297 0x2b6a4c6c03d156d 0xf456e49af807a 0x23a601e88e89367) (w 0x1b223bec03d0ef9 0xf43da46c9807a 0x245e01e89168f6b 0xaea340c03d0d01)))) (q (q (q (w 0xf433942bb807a 0x23be01e88ee8ce7 0x23ca4e2c03d1621 0xf43d948f3807a) (w 0xde601e83788f67 0x1d124e3c03d1809 0xf45974745807a 0x273e01e8ed89397)) (q (w 0xdba4f2c03d1989 0xf415c436f807a 0x279e01e8e588573 0x1c4a4f7c03d18dd) (w 0xf42434713807a 0x23e01e808e890f 0x2b62508c03d1ef1 0xf44a94a15807a))) (q (q (w 0x19e01e806692a7 0x80a1b6c03d06d9 0xf42f94203807a 0x28b601e8d0e8be7) (w 0x1dba067c03d019d 0xf41f6476f807a 0x28ce01e8ad287db 0x1cc24aac03d12a9)) (q (w 0xf401c4731807a 0x13601e804c8073 0x30e24cec03d1339 0xf45d74a3b807a) (w 0xf601e82fc949f 0x114217ec19b0dbd 0x17a45734a598e1e 0x14ac24885d107ba))))) (q (q (q (q (w 0x29c6483816494cb 0x37ca30dc91d0c35 0x29ee1d8891d8052 0x114a542c99512a5) (w 0x297c5e349839306 0x38b2544c50512ce 0x197a546c161118e 0x3b2548c4210876)) (q (w 0xa141418df7057e 0xaa666482a91bb6 0x592549c07702c9 0x8c6134a9580ea) (w 0x1840aa40238a6a 0x11341fd835e953b 0xef41dc872508e6 0x4187839b073a))) (q (q (w 0x1a3c39786d1033e 0x1ccc0ff81dd0d2e 0x6bc131898112da 0x251446586bd0d7e) (w 0x8340418f3f11a2 0x32bc45b81628003 0x2141d8435f8236 0x2a4035817e873b)) (q (w 0x15041bb85e28773 0xfee1e287590efe 0x11ce29a80e918cd 0x5922f1c11b02c5) (w 0x1cbe03a86d18f2e 0x1e5e002800901d9 0x22de21480b90e35 0x10ce21980b30e35)))) (q (q (q (w 0x2aa2465c4151575 0xee405648d18b9e 0x2a7e31c8b008773 0x2342553c7b10a81) (w 0x1702554cb1b03e2 0x14d42cb45c1979a 0x3dc05981608b2f 0x245c4a4853c8167)) (q (w 0x241c364453d88ee 0x58a55ac1631567 0x21405e4ab7932a 0x55408480ae817b) (w 0x7ac0eb406d80da 0x9b408380d8957b 0x13c0ad81590886 0x4c400482c50586))) (q (q (w 0x236c3d8839a958f 0xb8472247b1877e 0x2b26290884285c3 0x153c565c34d0755) (w 0x25be1ff896e8a9f 0x852566c5ab0cb9 0x12fa568c23d0236 0x1d3425f4ad387fe)) (q (w 0x2b56296886a8e9b 0x3aea39bc74f0e6d 0x1eb23a7cd030b52 0x263a3d6c11d0e9a) (w 0x31ac2b9474f8e9e 0x2b662b785608ae7 0x2b6e284816f0aad 0x2fea56ec23d04f9))))))) (q (q (q (q (q (q (w 0x253c3ca4ae78606 0x18e46b2841a8f2b 0x1cde39b83988837 0x63a4a7c5a90bf9) (w 0x18ec42d8a091552 0x2a7e5808a9f15f6 0x30ba574c7111721 0x198a575c6630b56)) (q (w 0xb1c5424af79eaa 0x2b0257cc969122e 0x95c57c430b8616 0xc141b1830b058a) (w 0x58a185cd390c72 0xc2c32f4af980ea 0x2c2fd81e9043e 0x198c2d48aeb15ee))) (q (q (w 0x34e46c2430b8ba2 0x17442fd8acf1916 0xc141be83ac959f 0x1cc33c867d0c72) (w 0x16a4340896d1cc2 0x198c1858acf040a 0x2bac2fd8af703d2 0x1d3c4a9430b8ba2)) (q (w 0x277448b89950cfa 0x34e42fd81e9043e 0xeb657585d115ee 0x1a142608b6d08cd) (w 0x2c8412b82c50cfa 0x34e41858007075a 0x2bac2fd8af703d2 0x312c33185a90ba2)))) (q (q (q (w 0x2fcc5044257953e 0x2a34417425784ae 0x1467a430b8be6 0x17ce12b885a875b) (w 0x216a3a7c4d70a81 0xd042c04a8d8a5e 0x274c3404341864e 0xbee0bc82fa953f)) (q (w 0x368a1c7c38f107d 0x274c3274acf88fa 0x114a327c68115d2 0x383478c4aeb8e1e) (w 0x93416186f5049a 0x2bf670682c295ef 0x1bd46ea8dff0cf9 0xb0c2958afd113e))) (q (q (w 0x2bf629588788deb 0x151c33e81f105e9 0xcc0574b0185ee 0x7ac04181ff115e) (w 0x4f416281cb03d2 0x25bc44d40af8016 0x2bc109811510d6 0x142436486e312ce)) (q (w 0x2a3426b85450a8e 0x1bd4125852b0a5a 0x6243328afd15ee 0x7fe0418ab4815f) (w 0xffc2a3ccc311c9 0x2c4654987be8deb 0x12fc0b1839508a5 0x12fe08e8160872b))))) (q (q (q (q (w 0x2c6e1448bdf0cc5 0x2c7e1f085d10bf5 0x1272592cb470d91 0x42a24ecd8718f2) (w 0x14fa01ac03501c2 0x634115410b89ba 0x174c74d422b8316 0x2cae01684aa964f)) (q (w 0x1b3a597c1770059 0x9bc4114b359786 0x13de27b8b5c9047 0x1e1a59cc3cd0a81) (w 0x3adc4b387878946 0x97612e8690967b 0x25ca348c53317f9 0x2cfe2a9867b0c72))) (q (q (w 0x2d0e1e68d911671 0x19e25a2c28f0dd1 0x18ec69e4b478b72 0x16e43b34b49831a) (w 0x2ac433c47678c3e 0x1a360da868c9563 0x37b224ec16b0939 0x13ac43287ff0a66)) (q (w 0x1eba3ffc4d709ba 0x2ef42ff4b4f8416 0x1314065841c96ab 0x2dc09540cb8872) (w 0x2d7621b8b568257 0x135454c84191699 0x11144804b4d97ca 0x2c06480890c32)))) (q (q (q (w 0xea41d98b4d098a 0xfda044c5330ba6 0x844ae8a991376 0xe0c1d98089010e) (w 0x2262e985330752 0x3d8c45cc8b90401 0x21ac1ec8a990322 0x2140298a3f17ca)) (q (w 0xecc03983a90112 0x2322044c5330ba6 0x11d43924b4d8236 0x1e6c557472588de) (w 0x148440c4b678e1a 0x236c4c8852096df 0x13ac34e499188f2 0x78413489f296eb))) (q (q (w 0x2cc07b81b3001e 0x6ce0b280f905e6 0xebc1d883431821 0x132c6ac84ce84d3) (w 0x1a8625086a08687 0x20a20d9c1b305dd 0x33ba5bec83b052a 0x2dfe1ef852f0946)) (q (w 0x20064008b0b0ff1 0x14bc5bf8cf90aa9 0x2ab47494b0b87be 0x2c2e585836316ff) (w 0x2c2e585836116fd 0x33fa5bfc0731269 0x29c1d585d3005e 0x2ab41c58b7f075e)))))) (q (q (q (q (q (w 0x14bc7498eb70926 0x20da585cb0b07be 0x1b225c1c87b0252 0x8f415d4ae395c6) (w 0x2e3e10681fc9713 0x2e463de829b0fad 0x181a1a4c34907ed 0x30c5ff460786f6)) (q (w 0x2e6e01b810e8187 0x15621f8caa307e1 0x3b32551c50902d6 0x32404e4b9d81c2) (w 0x3264c18cb4813b 0x260e2688a0309a9 0x3b2501c4570461 0x3725cfc4911d1e))) (q (q (w 0x317c2d98301069e 0x2caa06ec245049a 0x243a22cc4591c0e 0x24d25d1c8c903ae) (w 0x6245d14a17942e 0x29c0a5817e9747 0x7c40f782c50cfa 0x91424f83b91a6e)) (q (w 0xa2c257817c8297 0x17c47ac82f505ee 0x7c4680822e8773 0xd347028536893f) (w 0x3414368434d8982 0xb740e587a30a66 0x23c216ec34d058a 0x223c435885b061a)))) (q (q (q (w 0x57408a813d0a66 0xb7433e81f31e26 0x60c24f85c7115e 0x2e8c0c7814b0772) (w 0x11b41a78d2518be 0x3a46da827f049a 0x380c34180270032 0x26ac070830101b2)) (q (w 0x22121a6c2450496 0xc3444c8d810f62 0x3414447886b10b6 0x3c4c0ae813d0a66) (w 0x22bc16e867d03e6 0x63c0a583b90306 0x382c2d785a90b4a 0x36d41a6865f0cc6))) (q (q (w 0x364701801901d2 0x92c4d580e10602 0x79c54642dd848a 0x277a16ec2dd069b) (w 0xbd44ab82f71be2 0x21ac6c087708773 0x3a4070834d111e 0x130679184af9356)) (q (w 0x12ac32f867d1c15 0xeac1b5837f0606 0x357447784d7076a 0xb740138db51b86) (w 0x26041a6853701c2 0x9344d580e90f6a 0x6240eb82c48b8f 0x23242f981150b66))))) (q (q (q (q (w 0x363c442840508da 0x3841a682dd0b8e 0x130425789ab01d2 0x137438487fe85bb) (w 0xdac1d583b50d3a 0x197c7058303110a 0x36d429b85c708da 0xd3416e8665004e)) (q (w 0x13064d580e101d2 0x260435980b91b45 0x35ec51987b500f6 0x6dc42b89351192) (w 0xb7426084b10a66 0x3841a6800d055e 0x6de4d584af01d2 0x260403d8bb91b45))) (q (q (w 0x28cc3da89351192 0x1f9c432887508f2 0x12be7b78f7285bb 0x9343418bf1036d) (w 0x6de4d5802704fe 0x377420f84370cbd 0x14de08a88c88983 0x91426085c7899e)) (q (w 0x3a4257824d0496 0x12be0db89ab01c2 0x223c4358ab90fd9 0x17444dd8921022a) (w 0x2b43a144c18d0a 0x131c1d0853f18c6 0x1d42678de509ae 0x232449a8949022a)))) (q (q (q (w 0x175427b841f122e 0x19f2263c9a302fe 0x16944c78bfb0652 0xee426385630b0a) (w 0x93434284af0982 0x3846da827f0496 0x6dc013801901d2 0x36ac6d143299356)) (q (w 0xee63da89811aba 0x1c92194c3291109 0x48c08584af8d2a 0xb7616e887c8983) (w 0x42c35283c50981 0x252446482dd11d6 0xb7649a807b122e 0x22a444084050a41))) (q (q (w 0xb763da898105ba 0x79c42d89e10765 0x1f844c888408983 0x1794106884d1086) (w 0x236c6c786a50b16 0x12ac33e8bd8898f 0xbfc181837d06fe 0x131c1da83ab06d6)) (q (w 0x274c0f3885b0ba2 0x131e48b89490d02 0x52c16e8ebd136d 0x93415783b51456) (w 0x3a40708db5001a 0x52e122818f0032 0x217c3f1899110a5 0x442142dd83ce)))))))) (q (q (q (q (q (q (q (w 0x1f9c42a886510f6 0x174c2d3814b05ba 0x131c2b289bb1a4a 0xca407084c104ea) (w 0x36d40748027036e 0x2214126827f1356 0x11b43c78c2a8003 0x1d40b288d90d76)) (q (w 0x219c43a87cd07fe 0xbd46f880671112 0x3a412683290466 0x335a000c9ab0002) (w 0x52e33e84cb06fe 0x177c0c785371eb1 0xb7617a824d048a 0x29f42798a210295))) (q (q (w 0xaa40db824b05ba 0x384074824d0002 0x255a0a5c2f51356 0xbdc0b8814b027a) (w 0x3b820a5c0010496 0xaa663c8b2d02de 0x61c30580b90d25 0x199c151878f008a)) (q (w 0x2394464893505b6 0x21243f687af15d2 0xb6e2f085bd1136 0xb6c16ec20d1091) (w 0x2af405442db953e 0x226416d889e8653 0x52c070800d0466 0x93462f858b1356)))) (q (q (q (w 0x3154626414b848a 0x31545f942db92be 0x14141b544c192e6 0x2b2442044c789e6) (w 0x154c50e8a5e8bbf 0x175426083ab098e 0x259c6788bfa898f 0x34942d385a5031e)) (q (w 0x14162828cf08ccf 0x52c3428667098d 0x36d413f8245049a 0x26ac00081b7004e) (w 0x1a142e888fe8003 0x60db80010297 0x6de0c485370425 0x894263ce331269))) (q (q (w 0x170c1f385fe844b 0xd440828a57007e 0x28432e82250392 0x9140db818f0b56) (w 0xfe000800504fe 0x3b2082c5cf19c9 0x23220dbcbbf1786 0x63c0e98225921e)) (q (w 0xfc62f85ab07cf 0xfe000824d048a 0x199e7b788bf1c15 0x221a033c0671109) (w 0x3dcc57346a58d4a 0x1082384c6591656 0xb406c47438876 0x17545b6868502b6))))) (q (q (q (q (w 0x1ec63318afb0b5e 0x6dc3ffc50d158d 0x13c69e86390f62 0x4c410982c50312) (w 0x34942ea47b1800a 0x13ec65f884d8cb2 0x213433d487d8606 0xc0c22c868510fa)) (q (w 0x140db812d05fe 0x3b4298853a825b 0x175422cc685005a 0x92c2e4818f15f6) (w 0xfc0008005048a 0x21346a58224909b 0xfc12287b1025a 0x934125827f0002))) (q (q (w 0x2a044a3484d8cfa 0x7142d781c7060a 0x89402a82bd0426 0x197c3318639109a) (w 0x92c12687b1025a 0xfc000827f048a 0x79c6ae8856825b 0x135c7b7865f08da)) (q (w 0x110c06c47b1825a 0x56c0ac865f020e 0x41e122824b0cce 0x4c40838061128d) (w 0x116409680010f62 0x1412585a70baa 0x91462f803f0002 0x9141f3824d025a)))) (q (q (q (w 0x31745cf41078002 0x212c04c82f0825b 0x274c38685e10133 0x1e021f3c6bf116a) (w 0x2174431883f1126 0x216a1f3c3e7129a 0xb8441f4459929a 0x199e42e87fd10c6)) (q (w 0x16ec1de86d903a1 0x1f621dec1df0bca 0x15741de80ed02ea 0x341c2f283b515de) (w 0x199c04186d10132 0x1afc45a89d30e1a 0x1415783e708b2 0x83442843bd8086))) (q (q (w 0x344c42e43e7914a 0x317c2c583bd03ce 0x2bba1dec005025a 0xbd46f880ed06ca) (w 0xc0c7b7803f0dda 0x41c096865f1c16 0x92c1228001000a 0xfc1de4365849a)) (q (w 0x197c70584251ede 0x40028107025a 0xd94126824b048a 0xef602782c486cb) (w 0xd9422481311e59 0x4b432f8e0b1ede 0x14122824b049a 0x3621b2c1070002)))))) (q (q (q (q (q (w 0x13c0ad815902d6 0x14ea22cc131058a 0x116415e805d1b96 0x41c1b2867b0c72) (w 0x89412582450002 0x1a1458080ae88b3 0x16942d785d5031e 0x11644b384a10cc6)) (q (w 0xfc122810706ca 0x41e6128a90815f 0x197a1b2c49b17e5 0xf0c4434459973e) (w 0x16b444243c39456 0x3b437680668ccf 0xbd40e280dd0b6e 0xfc002824d18be))) (q (q (w 0x91413f8001015e 0x35c434240678496 0x40c59787a30cc6 0xa2c09c817d0cfa) (w 0xbd41098d371726 0x1ffc0be427f85ee 0x7143318575036e 0xbd4002827f0312)) (q (w 0x13cc078427f85ee 0x1bb459f80ed12ce 0x37c413f852f1c12 0x92c126806705ea) (w 0xfc0008005048a 0x24a42a74067815e 0x259c2d783450426 0x198c4b985530cea)))) (q (q (q (w 0x1164704836505b6 0x84a078c0050a5e 0x380c2d783451596 0x263c5b6853a8427) (w 0x3b213fc6630426 0x1416dc02d0a6a 0x56c268853a88b3 0x454162804f00ba)) (q (w 0x4e43b0454f9192 0x3642a74575800a 0x4c41de81588db3 0x1b642a7853b01f6) (w 0x197c31c827f0aea 0xfc03380f108b2 0x92c00080af048a 0xef622d832a84ff))) (q (q (w 0xef41d583851a81 0x9fc0db82ff06c6 0x3c400284591ada 0x401f80af00ce) (w 0x3c65bf824b048a 0x269c58a8a0309a1 0x9fe002813905f2 0xef654081b70461)) (q (w 0x4b40db83d5150d 0x154c543412d800a 0xf7c3338974836f 0x39409681b7076a) (w 0x14ea096c9171292 0x2f64224811302ce 0x4b407680650cbe 0x9fc2638005077a))))) (q (q (q (q (w 0x3740e285af038e 0x91462f80010496 0x3c4057824d00ce 0x2bc6b68b7f007e) (w 0xfc54682da807f 0x400280af0722 0x121c43c40018496 0x1961028ae8807f)) (q (w 0xa22033c1151569 0x385476240af8002 0x9340c78e17015e 0x24d206ec001048a) (w 0x386c47f40f180ea 0x5920dbc683025b 0x38c448b41c791c2 0x20f42f1880e8497))) (q (q (w 0x9fe0c08834849b 0x21d450389590fa9 0xb6e41888671006 0x3a3216ec2dd0bc9) (w 0xef62e78f3d0c62 0x3a2a1eacb411551 0xe440b78a8d07be 0x18cc30d8be088b3)) (q (w 0x8ec255454f848e 0x2f14468844113a2 0x34f22bac5cf1d1a 0xdec1d8461b84de) (w 0x2a7c2f2437b8766 0x1b6654289168ccf 0x1d8644388ad0dbd 0x1e062e9880b0af5)))) (q (q (q (w 0x117e0d4845f1605 0x1ec603a898b1d85 0x12f440082d71101 0x1aec37f89b1056e) (w 0x259a16bc33d06f2 0x257c4e68559188e 0x13cc09e437987ba 0x2be0578282827b)) (q (w 0xe9225ec6e70f31 0x174c57843a58186 0x2e6a373c18910b6 0x16bc57847d59786) (w 0x1a4627d86908fff 0x172c400c18d13b9 0x11dc29f480b9a96 0x22645aa87d0909b))) (q (q (w 0x325243ec20d0416 0x2ba444c3010816 0x8d447d48a98342 0x8d62ab89cd0882) (w 0x2ac054802f02fd 0x11060438a2282ff 0x21aa034c5d100d1 0xaac2b048ad9b46)) (q (w 0x26e2155cca30826 0x14cc2bc439d873a 0x22fe298899e8af3 0x18522bec5310af9) (w 0x14ac4e648d98c5e 0x16e4df805a91c3 0xc7217cc53305f1 0x5d4585431d85fe))))))) (q (q (q (q (w 0xde6297837891f7 0x1ffa487c52d1b31 0x141ce47ff8b4a 0x24662e88918873b) (w 0x1b21cfc4a5073d 0xc041f8406d82ce 0x1d2e3a58aba87e3 0x1702490c3c10d39)) (q (w 0x81443e41df83be 0x106e32c841a8b83 0x222201cc6490071 0x173c293487d8a62) (w 0xfc618183f08a4f 0x106a3eac0e10fa9 0x230c0b1441b8c5e 0x9c2444c0750416))) (q (q (w 0x5439d48c38932 0x23441de89e28e77 0x163450043bd9aae 0x19ec065861891a3) (w 0x11dc3ce49298586 0x251e44e88850f3b 0x357a0a3c14701b5 0x7e413d49578a56)) (q (w 0x257e458896092b3 0x2d724c5c1710aad 0x23842958b9907c6 0x234e1ff88d291c3) (w 0x1b861008ab70dc1 0xc2a4c8c9951425 0x350a4cfc917132a 0x26541f649a39af2)))) (q (q (w 0x26cc44549a7922e 0x43a4dbc81b0fd2 0xa9c41d401d803a 0xa6c47449b98fbe) (w 0x2154094882a937f 0x21e40948834939b 0x20d44e0884893a3 0x21d404988309383)) (q (w 0x105c128861c93bf 0x27861068ae8882f 0x9ec12dc25b0dd1 0x249c43c49e384fa) (w 0x222c45d8c649407 0x2df440848bb910e 0x212c14a88a2940f 0xa139042)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121499123834839191),(1,218254266155014),(14,7969889740291080093831),(17,8523368657784717566090),(22,15034212505),(24,62870636635062723996123271),(26,6752269527285920596103),(28,8486502173637977514081),(30,9150621010532305518689),(31,119853277700121),(36,2878034390303264333830),(38,74962256289212361784475745),(45,999920078253867147),(49,1950159254032089102),(50,11878801464),(51,1269774),(52,8892330559207405863110),(54,4462667441652123926058495919726737),(55,139104395944141),(56,918831641232777354),(68,73450766932766704241557702),(69,100065759666233),(70,117659959230615),(71,66528037314615),(73,745531),(74,1085481323140030609),(75,66801232157986431163744398),(76,96723363809152957745594416),(77,74962330121229603585056975),(78,981883135527706767),(79,134700644655253),(80,136905372663977),(81,1089998115900416169),(82,435805674616520401644369838214),(87,136901748514982),(89,10552798666439797186579),(94,62871780292669494613074056),(96,954879131560116373),(97,12550594707),(100,47834259308558),(101,121510397894811),(102,950361788171845811),(103,66527433523256),(110,9298280512273448853676),(119,1085485721589465289),(120,17),(128,8523391177432659263695),(130,1121528813870399654),(131,1121529362753675410),(133,1585335794821455960),(149,85232590958001442349342730),(150,1949911),(151,8966117539901095518355),(158,76472860120839754557309066),(159,8117382631936224346265),(161,981887535050621074),(163,7822230223706865705106),(164,1139543211104600221),(165,1974494),(166,16106659889),(167,121508115734677),(175,9335065932723656450247),(176,2342938),(177,19193348110),(178,2342926),(191,4543774792309250191215954465226887),(192,981897980947857467),(194,111234457600773039487164461),(195,222104838832168),(201,131947905556559),(202,3800263490556664102922),(203,1396182411850997801),(204,132504104411152),(206,54407565547911714012545164),(217,792368073669318855703874707466),(219,1827031),(223,9150404801458388541468),(227,2891790),(231,265742618007527463),(239,901317066687058527838989058091),(242,1035941176207327271),(243,79),(255,647194),(257,2818883598),(264,133603213631627),(265,5050896938168362313852087939743883),(266,391843957598208026),(274,1532074),(275,16174817425),(277,131954281717937),(279,131954281685136),(280,623997044361407791259945992392),(282,626471715514091378788045381792),(285,132506252378321),(293,6107389966),(294,10552672619533012271118),(297,4381461043096104420541146531512456),(299,9335174030109896728654),(301,34456525938062699905761286),(302,34456636623030742931537938),(307,14020088496554242416693),(308,71939277616853991556767886),(312,1094495120471548039),(313,9335174031759701098648),(319,119860593377424),(320,100615380688935),(325,1080994214576455824),(336,981886983817609243),(340,9187491980682728808593),(341,73450434882363977245188246),(348,32989308600346),(349,32438948806682),(351,102815881158803),(363,5111707018198155783237668954325006),(364,1117012566838542363),(365,554663031953063579291558051890),(366,1657430223572762704),(368,1441220607819128861),(370,14905532195049333653533),(372,133605830647955),(380,8929210537655454359691),(381,123708011577489),(382,56628540211214),(389,157244794028188),(398,999917328266371207),(402,8523395679932774801543),(403,71939646596776410226475208),(404,62870636644069923250847880),(409,891425031574052344718489354278),(414,119857236893723),(416,71939646596776410226499790),(417,67103500542408130997485714),(420,8855446081008154804368),(422,1843423),(430,1013431426891849943),(431,292766414593564686),(434,139104932864213),(438,544997684231733304),(439,53332421484570),(440,8117436673482283974801),(444,1139543211977072800),(445,8781650092016235233422),(455,9150512907648506642489),(458,856757880895007686586844962842),(459,1504246261309063238),(460,1504246261309063182),(461,1504246261309030414),(462,8781650092566125265035),(463,616567590109691214169331998873),(465,72241619729702993593491616),(466,133603213631635),(469,936862535504150670),(470,589326562126542396194884272263),(476,8191340741714340675671),(478,76171514208777561468960913),(481,1080987069696835665),(485,12953395345),(487,12027736552154121953286),(490,9187573055923462873261),(498,123709286916241),(499,1135039060378615857),(500,41210895639958182262732954759022772376),(502,157244794192058),(504,72543740504141109051113629),(505,623997044361407791257596911796),(509,1855545175393804336),(514,9298122867041077305433),(515,916177787583101432530488442964),(519,65894131946889239535403146),(523,1094498968694907027),(525,42041886293350321411849540881532698824),(533,7504798598752878630140239046606888),(535,1837521980522823709),(537,28110329535413350150782982),(544,8892330556458223673479),(550,1540279456911474758),(551,93696215650149293718151206),(552,188022394642502),(553,188022327492678),(556,1121520016166199441),(559,71939572769257822667210919),(561,8302034752697594937544),(563,119857237680263),(565,8117274542246364061835),(569,972895730905047175),(573,1824024375511933004),(579,53332421566489),(583,8966158070098450620623),(590,1085491220153868441),(591,616566078325137311088929775760),(596,1117015867454570701),(599,29319735037954828017942534),(604,37782510950181813489213480),(605,50583642456123),(606,12953542834),(607,19193880605),(608,1139547610023600335),(611,144),(614,67103500542408132071235723),(617,9335174016363987919017),(623,8191340768109532520587),(624,1558314196654506013),(626,139104932307058),(628,106394622792125097779667036),(630,37480131907821365445066780),(635,139104932815061),(642,139103322087597),(649,73450545576341419756994760),(651,515044717463179285298995609736),(652,3579082731499056414746),(653,106394622792065170369339409),(654,1585333595798102089),(655,53332488618010),(656,1540294300586934359),(657,73450766923757856256327884),(658,1504258906229694538),(659,9298280541963484414134),(660,8191327264458147504329),(667,155),(669,1786012),(670,544988887400505424),(671,193520556802136),(672,193520556802128),(673,139104597442753),(675,63779392602162),(678,8302021240799134081227),(679,9187573047676252905653),(694,1085495067438227601),(696,1094502817254269082),(697,1116998272919207993),(698,9187564043225508741272),(700,1085487920612253835),(701,8929260061856581976232),(702,1094495670428688586),(703,1103514962096447634),(708,1071983720074961031),(713,36573880323514957748928556),(714,37783396483989687744757812),(715,1040450275608486038),(717,8892344075504718160017),(718,213858971246598),(721,1085494518957400233),(726,138553095626845),(728,8486430120994962669616),(730,68723839295536),(731,1089998117846769830),(735,4132561606655254822952),(736,1062977069635870769),(739,122060556427474),(742,9298244511517264969932),(751,103371201321342812893675584),(753,157234122432526),(756,9187491979034602627275),(760,139104932995265),(761,1139547611097399374),(762,76472638732920062094139546),(764,119859250946183),(771,7564079388915934544008),(772,27179237391),(774,139104530170069),(779,4612231007314788229180),(781,1139542659268239532),(785,8191300207120281772121),(789,56628540162062),(790,170436315242534),(794,139104530211029),(799,1139543211641471157),(800,1139547061408899245),(806,1085498366912733360),(807,4464621021529241034800),(819,62129386946608),(821,1786042),(822,940872213068901044927098134600),(825,616566985867709923647262564412),(827,1139547611231781084),(832,424),(835,213856219643910),(836,12953428139),(837,216055242899462),(838,33853797224871843798065196),(839,213308745809960),(840,9335142492817743012045),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,37783101295536166142435376),(846,6510313552),(847,3547451),(848,136904701649097),(849,539804728908916651923290013831),(850,8855446079355061403737),(854,3449113),(855,3514649),(856,3547417),(857,27202970889757340920266758),(858,3350811),(859,3416349),(860,8929206034605582499975),(864,1396218700231008294),(865,7896044216647773003834),(866,218256548134952),(867,36270136028414079079350296),(868,432),(869,213310893555784),(870,1013430876330533009),(871,139104933011672),(872,3221569550),(874,3186987),(876,14631256208),(877,614091105752682590642139422918),(878,247725470517641254),(879,3221536782),(880,26390829416462),(881,3547439),(882,3186995),(883,1076460928202285134),(884,34456525915544701768908806),(885,3383607),(886,15101075609),(888,3547447),(890,522480784801194034),(891,1135026965348057115),(893,3350841),(894,3383611),(895,3416379),(897,13872496542762679066649),(899,37478951172067865624117276),(900,5132066194291630874954753923154072),(901,136355885244595),(903,3514711),(904,413),(905,68725584175163),(906,136904835883177),(907,3547457),(908,3187015),(909,3099395317538511470598),(910,8523395679382683443335),(911,3318087),(912,220457719136328),(913,222656742391880),(914,1837521980254511180),(915,3318099),(917,9187491980683265974429),(919,3221569553),(920,4169432588351825379376),(921,3481935),(922,3514703),(923,360331405865205774),(924,128105185681579),(925,289712425718690018831466881034),(926,5906292806),(927,282277532887434866873424109578),(928,3383639),(929,1103514964244193426),(930,32989308665882),(931,36271058496239748084465688),(932,11142108172536653242382),(933,73450766905738507796660374),(934,1292583126337929242),(935,193528878342224),(936,3514715),(937,9335052420824926757018),(938,8892371099301170544844),(939,623996742093050392255105949896),(942,130305953980587),(943,626472622171621152805172674760),(944,8855446040868395728910),(945,8302034751047320739985),(947,7627097208897392872371151748735037),(949,3449191),(950,3481959),(951,13825949852),(952,56630755123279),(955,1085494518957662409),(956,4132561611054912176177),(958,37783396497502685851615297),(960,626472924329149444387977461928),(961,71939277558301698507194507),(962,16980344949),(963,1013431975439179921),(964,157783677132850),(965,30790016876570),(966,8966117539351071154311),(967,3416435),(968,3449203),(969,1121528812259319953),(970,9335137992517187469472),(971,117657945956491),(972,12550815916),(974,4464634536726975143992),(975,116011027546259),(977,1008927827197239452),(978,53330676514872),(979,71939572755750322387411149),(981,62871558931738411075223692),(982,409875400350056477),(983,4362567728),(984,9150548914452743004175),(985,68727262249052),(986,420),(987,9335137996364538454189),(988,133605831188693),(989,133605831123122),(1001,157236672815133),(1002,75263159447916880306798727),(1010,1117015867252736089),(1016,8855301932278463569979),(1019,1139543762806513837),(1023,1121524413810270386),(1024,1089973926376087722),(1029,8929305125891811532982),(1035,9150593984536427307062),(1041,139104328523955),(1046,9150593984536695742522),(1052,9335052421375286984909),(1062,1585333595798208599),(1076,111612980838539),(1078,9150666047630171045977),(1079,11807033199947460124720),(1086,1139531116678127770),(1092,35738154647569),(1097,9298086840439994327101),(1104,1094498968963309715),(1108,1121499123834757255),(1110,188030850367570),(1111,131954281414705),(1112,14832836817),(1113,8781650092016033931406),(1114,3383583),(1115,28110587807869520008265734),(1116,1360219038525210638),(1117,7626800101776549316084055187292256),(1118,9150621011629736509529),(1119,986407080079843475),(1120,138548934615101),(1121,9187573043827760636039),(1122,8892330556458291216526),(1123,19193880635),(1124,26),(1125,8523382168583599734931),(1126,3449209),(1127,1008908577555570715),(1128,36574175471421784959795225),(1129,12765849529276074516567),(1130,119311441690777),(1131,9297996736012726501434),(1132,1139547611231699154),(1133,193520556769360),(1134,76170370253893077633220666),(1135,1035947773545725979),(1136,626470505961059946005140193440),(1137,9187564043226314096808),(1138,416),(1139,3088695),(1140,66528238829624),(1141,68725987041360),(1142,1013431972486389905),(1143,6510280784),(1144,48384350666778),(1145,544999334170386520),(1146,1117024664621293736),(1147,1035927979517337616),(1148,8781623074816718921863),(1149,123708950913169),(1150,71939277598836844201033870),(1151,206),(1152,116562259992721),(1153,954876934080757899),(1154,8191345281055679725702),(1155,3547423),(1156,1360143716006101034),(1157,131953543487632),(1158,626472924476808986263375126680),(1159,1013428127618662560),(1160,133603213631658),(1161,175929444278328),(1162,1008923428546789520),(1163,428),(1164,76473708761179823164465352),(1165,2482463),(1166,13356163207),(1167,4169450602750603288641),(1168,53332488609809),(1169,1585329197751664657),(1170,231450956193830),(1171,157236270161934),(1172,9335151513211137122482),(1173,124523824041332732282282032),(1174,1094477525801844870),(1175,71939388301816535211712654),(1176,11437526296992653131814),(1177,109962371203209),(1178,14),(1179,139104596893867),(1180,113262180384783),(1181,1040449725315334286),(1182,1013430325634900122),(1183,1121515067021893786),(1184,1139547611231568050),(1185,911198831170329092483483123760),(1186,35738154827790),(1187,9150593930654317731896),(1188,3514721),(1189,3579082729848245289008),(1190,2342991),(1191,9187564047073396990128),(1192,1139543211574362293),(1193,157244794028176),(1194,1581239),(1195,8892344074405139906772),(1196,1396146674501820431),(1197,3099395317540793450536),(1198,1013431426891784399),(1199,8523391176882903441610),(1200,1040449725382910154),(1201,1080990366620844071),(1202,1139534414675706009),(1203,139103322218696),(1204,1139531116141191322),(1205,1094495120471548102),(1206,3481903),(1207,517964540790104090),(1208,183623811194950),(1209,123709286916303),(1210,193529079627856),(1211,8818507551366299836550),(1212,8302034753246746378393),(1213,4464634540572849659942),(1214,176475374805042),(1215,30790016974862),(1216,3449175),(1217,623989487837070846992120512666),(1218,1085497266528452713),(1219,2547999),(1220,563016481593032760),(1221,8302034753247350628509),(1222,19193618461),(1223,139103053766856),(1224,15828387396813591904368),(1225,3416445),(1226,3514655),(1227,136905573982361),(1228,9150548933144977547322),(1229,9150593972441799458873),(1230,62128917250127),(1231,14631256220),(1232,9298167937122211668057),(1233,75264487744109971965894823),(1234,8302034749395301539980),(1235,14631420090),(1236,1139547611231699122),(1237,842273747645841542),(1238,15503990991),(1239,3758546994),(1240,3416411),(1241,66524144877593),(1242,8781663602815117344928),(1243,9150593966942228054066),(1244,9150422813657874776121),(1245,16175128798),(1246,48384350666766),(1247,544999332492271641),(1248,1135012671697158205),(1249,13208413754460270542886),(1250,4464634540575601393744),(1251,563016481593065532),(1252,1008926173768187931),(1253,66524816007216),(1254,981897980947316763),(1255,68727060570171),(1256,14631256091),(1257,3481969),(1258,1135030266030686301),(1259,1080987070167130256),(1260,8523395675534191083655),(1261,8855473044873370263623),(1262,1089973926376145066),(1263,123159933567072),(1264,7583834168),(1265,767557280882864818791282458630),(1266,3221569574),(1267,4362534929),(1268,986406530055766216),(1269,12549775403),(1270,8781650092015765012561),(1271,35738087718941),(1272,9335151511562608091308),(1273,1918659564040838266886),(1274,13872496542212319518776),(1275,14020088509751603503133),(1276,105561236906039),(1277,136352327213111),(1278,71939277558301695017074823),(1279,13651153631026661179442),(1280,4464580488031405129753),(1281,157244792987662),(1282,1116976274834137143),(1283,9150449853955188408377),(1284,132505379938511),(1285,1441218405574565936),(1286,71939646596776408078753959),(1287,9335052420824927125704),(1288,7583834172),(1289,9150666030035837517881),(1290,37481165033591828967596120),(1291,15033565280),(1292,16979501149),(1293,968387732693991562),(1294,139102986543307),(1295,11585073225236054728730),(1296,1103514963975757970),(1297,8892330556458223648903),(1298,1103514961828012178),(1299,102264245534735),(1300,1085497268072218825),(1302,1585335794821431325),(1303,8302034752697594929312),(1304,1085491220020134095),(1305,68725987016733),(1306,131951059542065),(1307,1116998270905163831),(1308,71939277603338244805198022),(1309,4464621025927824416824),(1310,1013428127551529110),(1311,1094495120404332698),(1312,73148498426729117535846534),(1313,1040449725315760270),(1314,999920078253801619),(1315,8191349782456284315798),(1316,8191291231262544814215),(1317,1585329197751697487),(1318,8191327264458147061907),(1319,1139531660124684344),(1320,114912791191690),(1321,74962293218737005958660296),(1322,134704738697416),(1324,235851150450758),(1325,123709622509772),(1326,968389382498336903),(1327,136904298930380),(1328,121510196502728),(1329,123709890977992),(1330,75264524637605818181296335),(1331,1085491219147604166),(1332,1013431426354913487),(1333,83022926962826),(1334,16175194339),(1335,1013431976714641568),(1336,3547150),(1337,71939277553793147855814795),(1338,8966117539351138853014),(1339,1842040971433844776),(1340,8966135555399117086874),(1341,71939277558301697164558471),(1342,139104597319899),(1343,100065222246415),(1344,8154384215269987958920),(1345,9298275989428407902297),(1348,1139547611097473245),(1349,19193847834),(1350,15101321294),(1351,27506272503542194532073478),(1353,19193782289),(1354,2342929),(1355,27506161805062804009533446),(1356,1071983718934585510),(1357,8191345281055680217292),(1358,66496823744058005491163275),(1360,9187573055923462799573),(1361,9335065933272942092441),(1362,9298244511517265076432),(1363,184174707966032),(1364,1121528813870252205),(1365,12953297049),(1366,123709622419609),(1367,7626978365444732941555844298317849),(1368,1139540460647653546),(1369,287),(1373,1040449725517127830),(1375,71939277558301698171396240),(1376,8781650092566124912779),(1377,53332220182554),(1378,9298140877039728304144),(1381,8154397743114857177230),(1382,136905574195369),(1383,1540297598853333017),(1384,4243142982560129671197),(1385,12765664862997775466522),(1386,15101321302),(1387,68725987041368),(1388,16040927459),(1389,9335065933273478963345),(1390,1396179110363324454),(1391,999917878962176135),(1392,8781650092566125297799),(1393,3691397158),(1394,69521425955105635693084872),(1396,4362534960),(1397,235851083300934),(1398,136905574064343),(1400,126456119574696),(1401,37481017459623294560436276),(1402,132504104468625),(1403,16308986039),(1404,19193348113),(1405,136904701575337),(1406,15101321306),(1407,8781690634858376126599),(1410,1080992019110232231),(1411,14020647011082119643196),(1412,1121529911972389045),(1414,134702188167317),(1415,9298276039463033012434),(1416,1288115264999251996),(1417,136905573965977),(1418,8191340772507713495179),(1419,1693481561117065304),(1420,1040450275608510671),(1421,75264192524144450668519590),(1422,157235464585233),(1423,1085497266461343889),(1424,12282380423),(1425,19193929742),(1426,4362567736),(1427,15503941839),(1428,9003105606939157643476),(1429,8265145767050157392072),(1430,1013431975707648145),(1431,122608499826841),(1432,186368428949510),(1433,118209782145162),(1434,1139547611231518873),(1435,133603213631642),(1436,1585329197751697425),(1437,712730),(1438,1139534415682281617),(1441,111234163051846610238963729),(1442,2312338313090069833496874815930374),(1443,16980541549),(1444,139104932987061),(1445,139102986608851),(1446,483357),(1447,4362567697),(1448,27506272508047443628711954),(1449,544983389170769934),(1451,8302025745497937526988),(1452,37783101318056363772248104),(1453,30830486416546749686562822),(1455,999920078253801499),(1456,12550619187),(1457,12549775387),(1458,66498742309027761852973196),(1459,1020135438933372122259253633049),(1460,139102986576077),(1461,931039717331005828323848421448),(1462,139103053611165),(1463,103371201177185291808202806),(1464,132503232192657),(1465,73148203422957272563351750),(1466,68725986951197),(1467,1085498367919333552),(1468,1139544311555875029),(1469,8191327264457341984921),(1471,143),(1472,1135039612752363721),(1473,1080983769819512859),(1474,116009685147786),(1475,106114953126033),(1476,517946396431958042),(1477,1139547059864952989),(1478,120409074057373),(1479,1360149214235279398),(1480,9150269686871960772624),(1482,118207768879242),(1483,73148203431966121018425546),(1484,8892344075504718610592),(1486,100615582834826),(1488,11879669915),(1490,1085491220020125856),(1491,73148535482366097423524041),(1493,599230082514666463382942105804),(1496,121510733349021),(1497,131951059927055),(1499,16712106073),(1501,1540294300318351379),(1502,132505379938449),(1503,136903762043084),(1504,1121523315976560841),(1505,136903761952921),(1506,136905372786904),(1507,136905372664009),(1509,1441220604597854264),(1511,9335174029561080225960),(1513,1612416766616059942),(1515,10469466139),(1517,73148314103421714820661446),(1518,1085498363892015185),(1520,136905506881717),(1521,1067475172176052429),(1522,8191340771957957787802),(1523,1121529911972421813),(1526,1044962122311327951),(1527,8929237562002467578061),(1529,139104932790485),(1530,113809252556943),(1532,1139547611365736648),(1533,1139547609688015048),(1537,8781618566815152193671),(1541,12953264273),(1542,100066833784975),(1543,12953297041),(1545,1071983718196101225),(1548,1121529913046376658),(1549,1121529913046393045),(1550,9298244511517264969931),(1551,9298280541962209190092),(1553,8781695141206782566535),(1554,1089990971155439762),(1555,8523368657784717525126),(1560,100067437764751),(1561,136905574113449),(1562,119861063278730),(1563,9335169527061635563692),(1568,1040455773166624934),(1569,13577348635934461657136),(1572,8966104026902922125513),(1573,139104932790453),(1575,139104530170037),(1576,72846562326917117336223944),(1578,1121520016837714127),(1579,131956832190670),(1581,1581105),(1584,111611974123661),(1585,11879669898),(1589,1116992773347090489),(1590,563016480385097753),(1592,224854087524358),(1593,1441220608355999797),(1594,213309618290737),(1595,222657211752454),(1596,123709890822301),(1597,1441187618846318617),(1598,222105711312945),(1599,120409073991837),(1600,133605831155925),(1601,981904030141407378),(1603,139102986313901),(1604,1121529913046163637),(1605,12550750355),(1607,7933036814230610911367),(1608,71939277558301698171216007),(1609,8781618567368733237383),(1610,9335052420824927109274),(1615,8966135548799832473746),(1616,130304208887976),(1617,1094498968963571890),(1618,1094498968963571893),(1619,747734221765796387574675292166),(1620,73450582456316567458594962),(1621,1135009371148263485),(1622,8781690634857772138630),(1624,968391031765778567),(1625,8265082711149896015921),(1626,19193847822),(1627,8781636581217151434894),(1628,231450889044006),(1629,1040449725651321031),(1630,8523413693780991590534),(1631,9335151502766045298844),(1632,9187568547373012902034),(1635,11437499272096421175334),(1636,16174817453),(1637,12483698859),(1638,8744666513181148037259),(1641,1441220604597854225),(1645,1089992620221554834),(1646,16175055055),(1647,1035951071812124711),(1648,9298244502719494168718),(1649,1139532766214004890),(1651,136904768692437),(1652,68010268703105896915665053),(1653,8302034751047723122845),(1657,130306759286922),(1660,121510666264714),(1661,1859699),(1662,1049465171377447046),(1663,1035947225669755014),(1665,1121528814205788361),(1666,13825605647),(1670,1080966175620202523),(1674,113262583087119),(1676,8302034753247350784207),(1678,1139547061408858292),(1680,995415378779332754),(1681,139104596877450),(1685,9150566928848098377817),(1689,1139544862318518449),(1690,9298276039463033053394),(1691,98967926169768),(1692,139104933011692),(1694,139104597442732),(1695,67103352950441142543122578),(1697,1121530463741853863),(1698,76171514204273412018700455),(1703,13577348635934797389889),(1704,1085466478122467473),(1705,1135039612752502985),(1706,9187564045973885362352),(1707,1121528814205984944),(1710,6510313560),(1711,8892344075504718643412),(1715,1121524415823773900),(1718,15503966415),(1719,1085495067505451184),(1720,1076488417939357864),(1721,9150422813659485626426),(1722,9150404799260976144438),(1723,1117015863091470423),(1724,134704335896755),(1727,70428415494743934782554318),(1728,123155503587415),(1729,123159664853081),(1730,1089973376687440038),(1732,132506252353551),(1738,1013430323420307610),(1739,68010268698602847581364384),(1744,1008925627905581208),(1745,188022394642514),(1746,3506273),(1748,102265051635847),(1754,12282093703),(1755,614086269754220192650973413528),(1757,133602945179814),(1758,9150675058121249792105),(1759,136347026006119),(1760,103371422700298190545748056),(1768,139104395952301),(1772,15101075601),(1776,981896331747737756),(1778,986403781008244890),(1779,1099011914909573335),(1781,224852074258438),(1782,8191345281055143190685),(1786,133603213631623),(1787,842273747176317063),(1790,9335169527059689398427),(1793,16711819465),(1794,7674777890850203615367),(1800,11544125587),(1804,118209782268039),(1805,15973671119),(1806,1396179110363332663),(1807,1094495120404078731),(1810,139104933011688),(1811,102262299353139),(1817,1179663),(1818,1117019163639873575),(1821,1094495120403939478),(1822,1094502817254269129),(1823,1094495120404390089),(1826,175929444278332),(1827,1441187618913443865),(1830,123159127523343),(1834,129666223386726832070721624),(1839,15435489319),(1840,1360213543517290510),(1841,1013431426757140633),(1844,1099011913835569335),(1848,1824026575072108616),(1850,1837537373954220104),(1851,100616455266439),(1852,127005875183751),(1854,986391133134405766),(1855,8523395675534191108231),(1857,309521583996843517607345029160),(1861,9187491980683265704093),(1863,136905574064281),(1865,1013428677307007121),(1866,8302034751044568981649),(1868,623997044324446744170179715276),(1869,15973703887),(1873,71939572782774669333356749),(1874,37782510950181812616658984),(1876,8302034751048058667153),(1877,563003283695091741),(1878,9335174019114981859481),(1879,1013430877135978650),(1880,8302025743848803926161),(1881,9187564039927511089312),(1882,8117544790660069171340),(1883,1013431976714248337),(1884,139104933011676),(1887,9335174032310597722319),(1890,76171514204273412018692263),(1891,27716706363),(1893,1139543212849725616),(1901,8302034753246813847705),(1910,1441218405574606903),(1914,12617991831216364118043),(1915,157236001890321),(1916,23690141710),(1930,102816619585650),(1931,2398310943702107897862),(1950,9187564047073665196177),(1951,19193847887),(1953,9150404794861318774800),(1955,85771570872335),(1957,8597191663976556691608),(1958,9150233632238566301712),(1959,157240632500311),(1968,28790415374),(1970,222657211752463),(1971,136343804387383),(1977,9187577550176570228888),(1983,139104933027954),(1988,8929043885775664808107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57606c818302b9 0x2f2a515cbb71ab9 0x24c43f4a57852a 0x17ec0e285f6950b) (w 0x20c42e4a878d06 0x2a7e186844c9523 0x118255ac09d1595 0x82c3e5415f82be)) (q (w 0x1fd462587f2956f 0x134466d84d48fe7 0xb9613182e49573 0x15aa26fc36709bd) (w 0x1cc2ee83ab060e 0xed431589090336 0x1bbc1838a58957b 0x276e4ed885c94b3))) (q (q (w 0x2b1e21f88b118a1 0x2b2642583bf107d 0x38401b81470221 0xeec73a41478faa) (w 0x3ba1ddc53f11b6 0x174418a8a090f06 0x11dc138886a81df 0xfac154427188da)) (q (w 0xfbc1f843eb9d16 0x29bc52a43ef87ca 0xfba1f8c50915b6 0x2cb44878a5b07be) (w 0x118e532846287df 0x212440f8a0b1139 0x211c621884e8f07 0x36fc2f24a0b9096)))) (q (q (q (w 0x47c16288348bcb 0x7a4403896f022a 0x21e464384d70a12 0x34e444d8c8709e6) (w 0x2f6c4354a5583e2 0x14044b3834514aa 0x321c27981f11a72 0x2b6e69c889a94ab)) (q (w 0x1fe252aca550cc5 0xa823fcc11d0252 0xb3c41f42a1867a 0x11f45b34ae78ffa) (w 0x1f9c149884295df 0x14ee295853a9603 0x2c0e08a8a8b10d5 0x214c42a86f510bd))) (q (q (w 0xbbc7228a128deb 0x245c4ca8f4e9617 0x19f40f68224967f 0x21ac4b78942844b) (w 0x2b2c67f865b1b7a 0x17842c58467013a 0x274c4248899041a 0x19d426b89550d02)) (q (w 0x7b416282c1022a 0x14242798d6d0b72 0x2ad204ec34d044a 0x274523815f08b6) (w 0xb0428084210a0a 0x13cc0f68c8b058a 0x25cc1a682250a12 0x103a04ec2250a02))))) (q (q (q (q (w 0x198c6b883450426 0x1a14279806300e6 0x212444c820d069a 0x14044b981890d92) (w 0x347452f8955044a 0x18e282818d013a 0x1a1403180010dcd 0xe440c6809d1a3a)) (q (w 0xd3462b4063869a 0x296c5d3409d80c6 0x8cc30f86f482bf 0x45416282c3126e) (w 0x259c0af885312de 0x14141a6885510be 0x151a109c4f309ae 0x103e1ff896f16c6))) (q (q (w 0x21ac112861f09ae 0x4544b7886a8dcf 0x135c3738937058a 0x3cfa373c89b044a) (w 0x1b9c4328917132a 0x18c04e821309e6 0x57c4b34063844a 0x14141a6809d00c6)) (q (w 0x3552031c22509e6 0x295428089670476 0x18c32085c514be 0x4f2031c505044a) (w 0xe940f6867d0a12 0x18c4888211166e 0xc4c38c86a680c7 0x10b412f802b01a2)))) (q (q (q (w 0x2ec35680f701f2 0x11f40b28b530d7a 0x4c35680f88057 0x25fc0b2802b0d7a) (w 0x309a009c29b08fa 0x23e44b083b100ae 0xc14504894e8057 0x276285860c80af)) (q (w 0x10ca05dc47711dd 0x14c43c6413d8672 0x7b63c38a6282bf 0x4146ab81bd11c5) (w 0xf7c1ee88ae820b 0x1b3c52f8f728427 0x1ef2112c62f166a 0xf5c2aa425f893a))) (q (q (w 0x174c61143a58946 0x128e4aa8848885b 0x29c2280c5d315fd 0x21b4477450580ea) (w 0x1124330450b910e 0x360c070802f021e 0x155623688a90b66 0x1554285820d0bc9)) (q (w 0x252446d87110efe 0x24041ed888f122e 0x14041da83e107be 0xf7c4428af70ac6) (w 0x24cc00c82888a17 0xca2017c02f0066 0x2924144403398c6 0x265458182c48653)))))) (q (q (q (q (q (w 0x21c0178033122e 0xbe25184c70a16 0xca2285c53319b9 0xba2aac3ab004e) (w 0xd2c351402f800a 0xca22f2c00505fe 0x3952194c555003e 0x1f322aac91711de)) (q (w 0x1f243e587bd090e 0x18344ca8a948c1b 0x148443f46a3922e 0xb6a373c871114e) (w 0xb6e4ea8cab1296 0x223237ac37d15c1 0x227a38cc8310b6a 0x235c41747878b6a))) (q (q (w 0x5fa38cc7190f0e 0x81451a808700da 0x1e1c07887c280db 0x5fe2fd820516e2) (w 0x44237ac3830de9 0x14541a987d502a2 0x5465e180e1060a 0x380c32f84490609)) (q (w 0xdec5e1810f06a7 0x8401680e108be 0x6c01481a1034a 0xe140fa40299cee) (w 0x2404182822f070e 0x7642e889551c06 0x28d438c41d9800a 0x1c62117c02f0946)))) (q (q (q (w 0x181c0b38da900da 0xbc2518955045e 0x11b41c0836106fa 0x8417f8d710cc6) (w 0x18c40ec83290036 0x9bc3c0818f1a8a 0xa140d285d11a86 0x39dc0d0802901c2)) (q (w 0x133a00dc02d005e 0xdac331814702a2 0xca400d8bc3060a 0x63c6a2863103b2) (w 0x350c6bc826f0f02 0x68401485d1050a 0x3840168e77034a 0x6e0178005000e))) (q (q (w 0x2214014c4791ab9 0x14dc26784d70fda 0x197c6b88d790bca 0x1a0c017886b0cc6) (w 0x174c5788db50036 0x221c4e7888c80db 0x35e42e340e19062 0xd3c702865d06d6)) (q (w 0x339a0a3c0051c06 0x51a0a8c4ab1ae2 0x3846ae84d705fe 0xd3c32e826f0f02) (w 0x2bc4036846d02a2 0x1a0c01784a31b6a 0x1b600d85d10ba6 0x31d40a3c59d1515))))) (q (q (q (q (w 0x1fbc41b815198f6 0x2ba44ca8717041a 0x76600689170d92 0x2264117c20d0f0d) (w 0x24341bec83504df 0x1b40c581a11b0a 0x128c2e985d10ac2 0x20ba036c01b005e)) (q (w 0xec429988c91dea 0xed43e18087123a 0x1b0c6ae88ef1246 0x6c43588371062) (w 0x245c4a4870f00da 0x24c2764387805e 0x10a410689cf13de 0x2e0c54544299b46))) (q (q (w 0x35741e484288893 0x83438883fb11de 0x134c367857a8853 0x11b420284790fe6) (w 0x1c3c214864910d6 0x245c4ca8449139e 0x24c43a442990d6 0xbc25185330852)) (q (w 0x1a3a214c3870036 0xa8c50882cd028e 0x343f4888718f6 0x23bc1da8a7a828f) (w 0xfec63887248893 0x134e38886a51192 0xbb42698db50891 0x6c43584a3001a)))) (q (q (q (w 0x5443f7406d80da 0x1b2438b8a110f5e 0x10a40ec814700da 0x21ac251800d070e) (w 0x1c5c48b89950036 0x10b2036c02f0d92 0x1c3c6d141478b3e 0xc0c595865e82a3)) (q (w 0x14cc590836b0c1e 0x1cc41da89d90756 0x10b428085a50b16 0x14251820d0646) (w 0x51c44c41d98a72 0x2ccc3a586b8870f 0xeca214c1a5000a 0xdac51c83f7010e))) (q (q (w 0x1400d84ab0606 0x10b42d283230ba6 0xfde0a38b270852 0xa1c12380d902b5) (w 0x2c9c214802f0bf2 0x26d40bd86f50936 0x1964747800712aa 0x315457083811cfe)) (q (w 0x6941fb8a5f0ba6 0x276400f842d0646 0xe1a1fbc3f718aa 0x2c9c214846d03b2) (w 0x1a6c44641d99b6a 0x76441888871966 0xc0c1b583ab076a 0x39e46da84ab0e12))))))) (q (q (q (q (q (q (w 0x162c2d283f70a5e 0x10a4251802f085a 0xc8c0028147164e 0xa0c307865e828f) (w 0x158c0a38501034a 0x33e42a941478a02 0x254c0b783ea834b 0x245c46489950542)) (q (w 0x124423941d98a5e 0x154c2f483288647 0xbc0ec852f0653 0x18f41f943878646) (w 0xc14260865f0c62 0xf461e883d714be 0x13cc27a8cab05e1 0x1b2438b83d1070e))) (q (q (w 0xbc0a381d90946 0x19c41f343878646 0x1c443d4865f0c3e 0x32ac26b838712aa) (w 0x76427a84a309e6 0x13c452f8323005e 0xca4191802f03b2 0xc8c01781d90a5e)) (q (w 0xca41ef8a348653 0x3a62194c4a3070e 0x299451882571d46 0xbc0ec83290ba2) (w 0x7660a383910646 0x8a4143890d1981 0x110424f8abf003e 0x15c18c85a91446)))) (q (q (q (w 0x25540038c1f060a 0x1e9c0ec801b005e 0x51c2e885330ac2 0x7c4fe405789ee) (w 0x30742d5845f0512 0x17440a38ae100ae 0x33cc0bf40578a66 0x15c00284a30ba2)) (q (w 0x5fe5908247005e 0x63c0bf85c51a71 0x12aa0bfcb21048e 0x197c32e834f186a) (w 0x6840bf82298afe 0x6c0178005000e 0xeac590805703b2 0x8a20d0c91d1b6a))) (q (q (w 0x6c0178005000e 0xb6a114cb2103b2 0xdfc102850f02ba 0x11b40e48e250c62) (w 0x16ac5668a8718c2 0x5fc0c487930142 0xa2400c82291b76 0x36d411983ab0342)) (q (w 0xbc4aa8b21123a 0x76400d80070946 0x237202bccdd00ae 0x55411989d505ae) (w 0x153c2fc80d9050e 0x30942b0867715ee 0xd5c1b0837f0702 0x298403980210306))))) (q (q (q (q (w 0x2efc24c849507f2 0x32c46018c9315c2 0x14d423980e914ba 0x51c4aa800700ae) (w 0x11ca010c5d103b2 0x15e01083d3177e 0x10143de82d1169d 0x28643586c308f2)) (q (w 0x20c44468cb30b69 0xe4423685f30142 0x17bc32e40a187c2 0x22345b68ebf0cfe) (w 0x32cc4f785b51006 0x28447783d91062 0x15c01784a30036 0x6e0ec8021076a))) (q (q (w 0x86179820503e9 0x297414489a30509 0x15e00d814701d2 0x2efc2e484fb0cf9) (w 0x3a435c8df71d8a 0x37d40578af108e6 0x6c0a3802f1152 0x28402b806c8143)) (q (w 0x6e00d81d9028e 0xd5202bca090db5 0x297201bc319006e 0xd3459e406d81d2) (w 0x83432788ee8143 0x51e1088caa81b3 0x50a0aecd3515bd 0x94601417f8f3e)))) (q (q (q (w 0x966208cbd181a 0x23fa0d0c37b0609 0x22c424741018202 0x40647f81011412) (w 0x6820e4c52915c9 0x2c6420681a1863e 0x280444541d9836e 0xfba0fac81b0fd2)) (q (w 0x3a0c4e2421182de 0x27c2114c5d90bb6 0xf941f889a500d6 0x14241a68559165a) (w 0x95e23b8a2c848f 0xb5e0b0829b0f11 0x37b2147c28f030d 0xa8c57442db89fe))) (q (q (w 0x48c46442a38412 0x135c55383988633 0xc8e26a84cf06ae 0xd5c3ac874f0995) (w 0x4540b18737116a 0x1d7433e43238646 0x232415882788653 0x9ea158c6c90de2)) (q (w 0x5dc4bc43558536 0x9a42ad437b8a5e 0x78c2df42698a5e 0xe562008394870f) (w 0x256a1e8c3370d19 0x78419a847f04d6 0x233417780cf0ca6 0x9ae388870d0f6a)))))) (q (q (q (q (q (w 0xf4e153847d149d 0x7221ecc4f50aad 0x28c42a98d5f081a 0xc0407741c98a5a) (w 0xfbe18f802a87cf 0x2c1a1f8c2190b69 0x174c1f743f385a2 0x136426d86ca87df)) (q (w 0x13e45df852287ef 0x328c44d440189fa 0x1dfc3ac8b42880b 0x32c308867a8853) (w 0x255434488008197 0x207c16b889c885b 0x150c31784498fda 0xb04119811512aa))) (q (q (w 0x117e2168689058a 0x62433e828b05e9 0x1bb4664845e8517 0x1f5c28d888a88bf) (w 0x12464268884891f 0x2a2c45a8759091e 0x19f469c811509ae 0x33240f481f1058a)) (q (w 0x21ac17b817305ea 0x1e72247c45f085a 0x22e44e88850116 0x19e469c84d70c3e) (w 0x332410d81f10516 0x117c4aa886b05ea 0x34f20f8c42d091e 0x86e2f881f10c5e)))) (q (q (q (w 0x18ec4ee8f890f31 0x34f410d81f112aa 0x25fa145c5f103e2 0x1f3a216c6d113d6) (w 0x1ef43eb88f711a2 0x1faa22fcbb300ea 0x10b471a819b0536 0x255462d845f0dbe)) (q (w 0x178430f8b46885b 0x1afc46689d30ca2 0x5942c6820f0d7a 0x20943e08821103a) (w 0x21ac2168d7514fe 0x205222fc9550516 0x20744de830d19ba 0xa2c4358d7514fe))) (q (q (w 0x123e4aa845f069a 0x1af40e586990d81 0x80e0cd81650406 0x2e441d88a5904f5) (w 0x362468280750ba2 0x66c10180730f62 0x25fc1198798892b 0x1fac03a849b8536)) (q (w 0x123c24a88950f9e 0xd3414581f110d6 0x234222fcdd908be 0x216443087e303ca) (w 0x26da247c85d102a 0x92449444959aba 0x186c3cc42498c6e 0x16340fa449f83e2))))) (q (q (q (q (w 0x222c66f8883110e 0x22e4aa808a83eb 0x183419582210061 0xe341c28be30756) (w 0x19f42e582ff06fe 0x187c385808b09ae 0x20c03a848f1a7a 0x127c0c7893500e6)) (q (w 0x21ac145845f03e2 0xf2c216403192aa 0x123c29988188117 0x20843ee899d090e) (w 0x63c3f280310116 0x117c0fa81f1093e 0x1e644aa886b0516 0x255440f403183e2))) (q (q (w 0x7d622f88848117 0x162c2b68e9b0c19 0xc40cd85d11402 0x1f5c3e7886b08be) (w 0x886018828b044e 0x37ac4a4842f0a7d 0x164413d878b0dde 0x280414d807f0ffa)) (q (w 0x2164430820302da 0xbdc11081e50f8e 0x21ac22f828b0fca 0x80a0b6c1f512aa) (w 0x4c4de41f580ea 0x5040fa889500ea 0xbdc0b6809102fa 0x21ac22f828b0fca)))) (q (q (q (w 0x2254041849a8027 0x1f940f880130ee2 0x4e435845f0516 0x80c03a82270f79) (w 0x207c01880130fd6 0x186c61b401392aa 0xf2c0c782490f32 0xc611381f10516)) (q (w 0xffc3f3847d10fd 0x1b42048c45108a6 0x34140e582f5040a 0x4e0188013135a) (w 0x4c16281150891 0x1e6411989550516 0xc4351801383e2 0xc4009817d1716))) (q (q (w 0x1b82009c2f70516 0x119c4a88a231a0a 0x6f40c7822d034e 0x255455581911862) (w 0x2cbc0b982f5040a 0x45400981f105ee 0xbdc59786848063 0x119c079416d8026)) (q (w 0x2c342548be3021e 0x32e20becd3d0b96 0x147c35e881b19be 0x7c56583b502c2) (w 0x6f626b811501e6 0x1d64100853f19bd 0x58c35f88b512da 0x11b44588acb00e6)))))))) (q (q (q (q (q (q (q (w 0x16142ea81bd021e 0x19e426b814f0c1e 0x814555817d0cfa 0x5b40188115165e) (w 0x322c11681c3038a 0x86c16080cb0466 0xbd4485895513ba 0x7c417b817702e6)) (q (w 0x1d43b040318026 0x23c2065ccdf0f9a 0x23da087c0751e9a 0x25b410089630852) (w 0x43c0b186bf116a 0xbd410289550196 0x217421487c68197 0x22d4399897110ae))) (q (q (w 0x34141e181630d7e 0xc418380cb0ba6 0x255443589dd0436 0x5b408a8177040a) (w 0xbd417b81731216 0xc617a8ba10026 0x63c3cc82bd1561 0x5b401882230bd6)) (q (w 0x1b72018c1f105ea 0x1b4468285d311ee 0x1a144aa872f0f82 0x8cc16281cb040a) (w 0x5cc59780310586 0x4e00982f505ee 0x232449a811b144d 0x3a2a018c9351e8e)))) (q (q (q (w 0x1e52065c5030476 0x13cc1a6837911c2 0x53e6998684821f 0x5b64b586db11fd) (w 0xeba0bec4f31d5d 0x226a0dec5d107ba 0xd3434241c38c3a 0x7d6289889a83e3)) (q (w 0xb0c0a1817f1499 0x38920a1c6830026 0x5fe44d89a915b2 0x2be2101ca0d0b05) (w 0x8e415b421b9236 0xfe40a8422185a6 0x1b1438282e68447 0x8e64a0889a845b))) (q (q (w 0x1eba124c3ff0f59 0xa2e41b884b0fe2 0x15146c4806702ad 0x15241f183530a96) (w 0x83433340678a76 0x1524331858b076a 0xbdc03388991092 0x7bc5b240678a96)) (q (w 0xb4e1f8882e857b 0x368a173cf61122d 0x2a3c0918a9708e2 0xc3c1ad835902c6) (w 0x1cd41cd83990612 0x1ed448b8981132a 0x14b443583b5113a 0x2bf43e8807700ce))))) (q (q (q (q (w 0x48c1ca4067951a 0x25c45a883988613 0x1cd43a883090106 0x1ed448b8981132a) (w 0x19c54683e5084a 0x14ac43c8ad5076a 0x14cc5d884cc8613 0x2e1c682430f86ce)) (q (w 0x8f40fd8ae28657 0x2f4c33141fb9712 0x26fc50c8d5c86a7 0x104c44d43598906) (w 0xdfe319889a86b7 0x226a1c2c6151135 0x180432143958c32 0xf0e30086448737))) (q (q (w 0x226a1e5c92d1135 0x180412a43e38c26 0x104e300842084ab 0x226a206c40d1135) (w 0x180420f44118822 0x10863008422883f 0x226a20cc4191135 0x18c444d44238c22)) (q (w 0x946128889a8853 0x226a127c24f1135 0x1804510442d947e 0x114e53c889a8893) (w 0x226a22fcb0f1135 0x18d444d44679612 0x123e3008b7288e3 0x226a24dcaa11135)))) (q (q (q (w 0x1ee444d449f96f2 0x12ae3dd889a8953 0x226a260cc1b1135 0x18045d544cd92d6) (w 0x13de3008b9689a7 0x226a27ecb291135 0x320444d450397c2 0x144e624889a8a1f)) (q (w 0x226a097c12f1135 0x1804520451b9952 0x150e652889a8a53 0x35122a2cc891135) (w 0x26a444d45498c02 0x153e6f3889a8a97 0x30da2b1c6010c81 0x18046fe456d8c02))) (q (q (w 0x160e734889a8aff 0x226a2c2ce251135 0x327c44d459197ce 0x171e70f889a8b57) (w 0x226a2b8c5711135 0x38ec44d45c99c7e 0x176e71e889a8bb3 0x226a2f0ceb91135)) (q (w 0x18045f745e58d9e 0x26e300809a8bd3 0x1fda2bdc6010af5 0x243444d45eb8c02) (w 0x17e6450889a8bdf 0x28a303c6010d71 0x180417c40a38c02 0xe7e1cf889a85f3)))))) (q (q (q (q (q (w 0x226a174c2e91135 0x148c44d457d8afa 0x8c630082308a47 0x226a306c60113b9) (w 0x1804512460f91b2 0x226044889a8c23 0x226a309c6011015 0xef444d461595ee)) (q (w 0x41e3008106877b 0x1a421eac3d51135 0x180411a46198c02 0xaae155889a846b) (w 0x16da30dc8c31135 0x18043a145b78c02 0x18be30088008c3b 0x2ae2318cc191135))) (q (q (w 0x313c44d46338c02 0x9c6138889a8c6b 0x226a20bc4171135 0x51c44d41018202) (w 0x27604e889a828f 0x1b9a112c2251135 0x76444d46378c02 0x18ee53a889a83b3)) (q (w 0x15520aec15d1135 0x57c44d45558c02 0x7260e4889a82bf 0x226a200c4011135) (w 0x3d0c3e2416d82da 0x7b60f68eb68c03 0x19e2ab80670ab9 0x211231ec7f1106d)))) (q (q (q (w 0x1a74442464181c2 0x19164e5889c8c87 0x2c9233bca831119 0x31ac574467f8526) (w 0x21d423b887e8d13 0x1a6e0c58bce8d23 0x26ba351c07313d9 0x10dc27b46a5847a)) (q (w 0x26043da44cb8996 0x3ac235cc52109ef 0xec63c80d70212 0x42625285028077) (w 0x84235fc2330729 0x5bc74a42118a5a 0x5c46cb898a8d83 0x141c1eb890e8d87))) (q (q (w 0x141e0b886c318f2 0x1cac62a8ce900cd 0x2a8a033c52f02e2 0x17da361c34d16d2) (w 0x15822fbc5db0b92 0x1a7444546c59452 0x28dc01686848d97 0x1c4438646cf8f3a)) (q (w 0x1b3c422899b0042 0x21ac36283b50d96 0x7bc33c861f0bee 0x29b45bb821d1a6e) (w 0x17140c4818d04ea 0x864c784f309ae 0x227444289f90f39 0x171410e86790c3e))))) (q (q (q (q (w 0x15aa10ec4f309ae 0x14f43b583b5130a 0x66c26b830d0f6a 0x221442d888f0b8a) (w 0x2ddc2e885cf113a 0x13cc2e2886b043a 0x25f4437421d931e 0x16c4005831d140a)) (q (w 0x81469b82c50272 0x17fc2e882330b56 0x10143bb80c50f6e 0x291c2ed85c90bee) (w 0x8410e81b706b6 0x6240c68275131e 0xbba010c4fb0b8a 0x1b2438b88491ece))) (q (q (w 0x1714010867c843b 0xbf2010c5c515b6 0x263a03cc20500f2 0xa4c03242ef978e) (w 0x14fc2ff87e9108a 0xbbc23688b11786 0x13cc4c785a909f6 0x1c443ac85c509ae)) (q (w 0x171433e80210bd6 0x19f2010c0210ac6 0x238a177c5c50a12 0x2f1c5b6431d8312) (w 0x33ec18e44fb9ba2 0x35744c08dc0863b 0x13ec2368bbf0f6a 0xbbc6e884d70a1a)))) (q (q (q (w 0xbbe01085c515b6 0x1d417e44fb8ac6 0x23fc18a816c8a1b 0x11b43f0886b005a) (w 0x35741ac884d076a 0x27442281490d3a 0x135c28487110eb2 0xbbc2e284fb0cfa)) (q (w 0x17fc1da897482db 0xa5432980650b16 0x1c44466875902da 0x19f428484d70f6a) (w 0x5b62e286790c3e 0x14f610f8b1f11fd 0x5b6177816d1139 0x52451483b50d95))) (q (q (w 0x19f428484d7013a 0x1a7442245ab8b8a 0x2ddc1da82051396 0x16ac0a485cf1452) (w 0x135c04e82ef02da 0x171427d867d0a12 0x340c56341499992 0x17cc42d86590ba2)) (q (w 0x1e43e8416d8b8a 0x1e62e28ecb1e7a 0x16a432c841b1afd 0x72c43589e50b82) (w 0x1e4341862f081e 0x18e40cd816d0722 0x19f433c84d70c3e 0x171413a883510f2))))))) (q (q (q (q (q (q (w 0x223c66488490042 0x47c43c40798ac6 0x1b2434f82cf143e 0x3324424802100f2) (w 0x158a03cc149100e 0x1e613a8079063a 0x221208fccc90439 0x178426b8f7f1456)) (q (w 0x17820b6c079023e 0x1e40b6811f1512 0x14f44f387d6823f 0x194424416d909e) (w 0x5b4329858b0bfe 0x8ec30f87b5119a 0x2b6c33e8679088a 0x19666480790b8a))) (q (q (w 0x38d4100811d0435 0xa5417681bf10fe 0x8b208ec07504ea 0x210c427824b0532) (w 0x2843008075023a 0x28a40328263146e 0x9d433289670476 0x33240a4802103b6)) (q (w 0x19e4222807915b6 0x1962e2811f0cfa 0x171456d8cc913f5 0x251c435411d80f2) (w 0x23fa080c4d70202 0x144408e81011232 0x187c22280650f46 0x1e433e867915b6)))) (q (q (q (w 0x862e280210292 0x1960028cbb1959 0x101417480c50bb1 0x187c35f40798a36) (w 0x9b405f8254818b 0x10aa05fc2c302ae 0x87c2ba4101859a 0x47e0748606823b)) (q (w 0xf620a4c20f0a19 0xbe4210416d82de 0x13dc6d141bf8c2a 0x83e29a85528403) (w 0x14d41f3890300d1 0x21448083aa8437 0x8b60268884843b 0xf7c480843b0cbe))) (q (q (w 0x14d446283ab1486 0x115c0638bf508e6 0xa0c0578d788497 0x197c7018663160a) (w 0x3c43de82a70fae 0x39422b8ae91486 0xeac4248955115e 0x25541258b7f118a)) (q (w 0x4a43a6424b8a6a 0x16dc54c81d884db 0x9b613688c685d3 0xb72177c03d1109) (w 0x43308b830b16 0x23243bf8885009a 0x255417482830e22 0xed422b84730a6a))))) (q (q (q (q (w 0x198417740018876 0x197c04d4283960a 0x11cc29a80010506 0x103467d843b08ae) (w 0xf7c48083e107b6 0x131c04285350762 0x2212000c24b06ce 0x41c21c803d041e)) (q (w 0x83e2398535091e 0x221c3f482a713c1 0x255401e888b108a 0x198c21187fe8507) (w 0x1b044cf42dd8cbe 0x103418282dd0506 0x11cc29a820f0c2a 0x42e985d10742))) (q (q (w 0x115c063836306ce 0x2c263824b01ca 0x6063845708e6 0xf7c04bc0970aa5) (w 0x368c23687b10fca 0x21ac49a87b51302 0x2e74076801b003e 0x406383f90a66)) (q (w 0x14bc1ef8552841f 0x26546d189530fca 0x21ac3da89171302 0xfe4076801b005e) (w 0x83c0638d211906 0x227a076cb9d0002 0x1c344248cd3013a 0x25544a987d1116a)))) (q (q (q (w 0x18429b8154813b 0x27441a415582ce 0x10f40df899f02aa 0x1e5c690841d0842) (w 0x276063800101da 0x5561b3821d0061 0x1a142e9804d0c81 0xb72107c00512aa)) (q (w 0x13d427f820f094e 0x55409984df09a2 0x6fc3cb841100d2 0x14cc1b38001018e) (w 0x23220aac0ed013a 0x6fe21c853316be 0x2741b38155083e 0x600080c701da))) (q (q (w 0xfe404ecaeb122d 0x1174076c86b060e 0x59c54e40018002 0xf7c0ba855c82ab) (w 0x282c3008ae8841f 0xf7c1da821300ea 0x92e388877f07ba 0xe841eb853717c9)) (q (w 0xd8476d42838a66 0x3a6c14183ab0986 0x7c0138533011a 0xa0e00080c701e6) (w 0xb0c0eb818d04a9 0x2a543e842dd858a 0xbbe4d088aa85d3 0xc7671a847719bd)))))) (q (q (q (q (q (w 0xda100c46d0401 0xc1406a818f038a 0x2b41b0807103de 0x3fc48083ab014e) (w 0x640138005087a 0x8040894037803e 0x23443583f9006e 0x406380f30032)) (q (w 0x227423b8640806f 0x26344064071858a 0x22ec1618477105a 0x1c433d861f0e16) (w 0x2654388879b0066 0xfe448b870f1b46 0x2844424407190d6 0x29c68688c8814f))) (q (q (w 0x108c0bf82c31382 0x130c038865f0892 0x174400283ab0992 0x6fc48040718ba6) (w 0x40c0b380710742 0x64046803702e6 0x31c079801f004e 0xde0008e9b0506)) (q (w 0x207c3e88149111d 0x174c2e880719132 0xde01b80011d36 0xdec109870d0f05) (w 0xdac1d589d70e22 0x1404683030cbe 0x4079801f004e 0x107421d8d211906)))) (q (q (q (w 0x1502053c0c7006e 0x2312056c7cd158a 0x9c002836b005a 0x2340538a31003e) (w 0x3484641800101e6 0x31c01b841d0606 0x7c01383ac814f 0x3cc01b841d0606)) (q (w 0x9f2013c001018e 0x1bc46d18817063a 0x245c36482330e1e 0x174c32f85610956) (w 0xb401340f390d6 0x10ec053820f01e6 0x320c690841d0842 0x31c1fc808d006e))) (q (q (w 0x31c53540278002 0xeac48082e8806f 0x102c48b8995006e 0x1f3a01bc02708ba) (w 0x32f4038408d81e2 0x1a401b8005043a 0x102c22e85350002 0xde013835b19f6)) (q (w 0x1fac32f829b1c69 0x9f4305819b0c3e 0x38c41a823d1c3a 0x1bc43c882dd0016) (w 0xfe436487b5103e 0x31042648457018e 0x33ec01b8367170a 0xde013835b0002))))) (q (q (q (q (w 0x2e140118a990341 0x174c22e84570056 0x9b440840238a6a 0x55418540a79032) (w 0x7ec41a40f392a6 0x3cc08a8163103e 0x140758917132a 0x123c21c843d018e)) (q (w 0xdc29a845708ba 0x34aa07fc001004e 0x197c37b88ef11d6 0xed446489df0cf6) (w 0x2c00f80e30756 0x31c30e80ff06d6 0x117424784390606 0x9c01b853508ae))) (q (q (w 0x232408a82dc81ff 0x40e07f8001018e 0x44e464811510d1 0xed42a0867b13a9) (w 0x1d644e481130756 0x24d403988c90e22 0x44c0aa87d08227 0x232449a811500ea)) (q (w 0x3fc081800501d6 0x123c30e843d0872 0x115c29a8001018e 0x3fe013803708ba) (w 0x1d403f88f713c5 0x40e157804314fe 0x40c521805102b5 0x232449a86f100e6)))) (q (q (q (w 0x4c40aa81310d92 0x400280eb004e 0x40a089c0ff018e 0x1b2446489350de2) (w 0x87402e8de08207 0x5fe1f182c882b7 0x76402e834b17da 0x14d42e9802b0766)) (q (w 0x1540bf8cbc837f 0x29ca02ac1bf000a 0x40c2e9805500a6 0x115c29a811302b6) (w 0x117407f840d006e 0x161a02ac001004e 0xac28181a711ea 0x56c0c581030ba6))) (q (q (w 0x86c002853501b6 0x13c163402b881a 0x32f41f1813102b2 0x103410d8071000a) (w 0x36c48080bc81b7 0x15407d80fd0056 0x103401b845d08ae 0x14075802701fe)) (q (w 0x2982015c0c70002 0x87403081670f56 0x1c202ac901010a 0x5fa06dc53507de) (w 0x174c521806500ba 0x86c06d83830206 0x1545bf8131081a 0xfbc0814055881a))))))))) (q (q (q (q (q (q (q (q (w 0x14441b18383043a 0x115c29a802b00aa 0x117407f840d006e 0x400280eb004e) (w 0x12ec41a402b818e 0x1561fc84d710f2 0x254c07d80fd0179 0x265408a82a101e6)) (q (w 0x1b6202ec9171192 0xac02a805d1202 0x9c07f840d006e 0x31c000800501d6) (w 0x15601b86d88057 0x1ef413e8b4504f5 0x11453f80750336 0x1b2446489350de2))) (q (q (w 0x2c00680e3011a 0x40638055055e 0x3fc206802b0046 0xb140534055804e) (w 0x9ec15a825a80bb 0x1740cd890904fa 0x1b8c3788115008a 0xfe436488c9126a)) (q (w 0x1d340b0405d801a 0x9b441982c5022a 0x2a4102805d10ee 0xcc1ab836b0702) (w 0xfe400c801f191e 0xac01180370002 0x3fc20680551202 0xac063800b004e)))) (q (q (q (w 0x102c4b980968033 0x6941d5401f8a6a 0x8c1ef84c68047 0x31c5358535003e) (w 0x64013845d08ae 0xdec534855a8047 0x92c49a402b82ee 0x25cc2068cfb197a)) (q (w 0x40c0184033800a 0x2dfc00f40558826 0x5d40b5843900aa 0xcc1f7855b0aa6) (w 0x14075802b08ba 0x6406380010046 0x7e013853508ae 0x23240c487990541))) (q (q (w 0x104c1cf84230b66 0x10e44cb8663006e 0x156c2a985d102d6 0x3ac22e83ef073a) (w 0x31c0008023000a 0x9c29a84570032 0x41c2064023803e 0x7c01189730816)) (q (w 0x660638019004e 0x7e18183610839 0x23dc66f83cd12c5 0x116c24688fc8047) (w 0x14d466e40278a6a 0x191c12983948067 0x54c22380fd01aa 0x2aac075403782b2))))) (q (q (q (q (w 0x102202ac955000a 0x27421380b91662 0x114040830d0ee2 0x3e202ec9351192) (w 0x1961b980f7027a 0x33fa046c46d0bc9 0x3be459c409788aa 0xd6c268886b09ae)) (q (w 0x642cb40a789aa 0x31e5df80bd9632 0x2f206ac46d07e5 0x122447e40db92be) (w 0x14bc2e9831f017a 0x156424e83f481d7 0x29bc05089650d86 0x1f4093816281e7))) (q (q (w 0x216458e87ce80fb 0x1344522813a81f7 0x3fe1a8851681fb 0x324a081cbbf0cc5) (w 0x277a083c5d107c2 0x22dc6d141139aba 0x9ec022825a827b 0x1bc45458cb504fa)) (q (w 0x16bc63c4153920e 0x14ec25286630aba 0x221c1f8883082b7 0x5fe42287cd111a) (w 0xc2429d816b02b5 0x2c6c2c3415b805a 0x68e2d386830346 0x16120d2cf7f04e5)))) (q (q (q (w 0x56c1a685ef0e2a 0xfc44641a7836e 0x21cc0ad87f5069a 0x21aa01fc1a7036e) (w 0x1fb426e81b70052 0x221443c803f02b6 0x13645794029869a 0x1cf4435403f89b6)) (q (w 0x232a0adc307063e 0x1c3458540e781ce 0xe3c4f041a78e22 0xbac0f381bf90ba) (w 0x76649287b4838b 0x284c0f7c82112c6 0x256449a41fb85d6 0x1ed44e586990403))) (q (q (w 0xbac50988a31042 0x1fc0fc8152841f 0x84e49a86c915d2 0x86e0b28f6502c1) (w 0x114091801716b5 0x24d4464809d08ea 0x16b2125c3ff0d72 0x14ac44242538bca)) (q (w 0x1b2448387d284b7 0x96c299882b0ffa 0x1b244838b1104db 0x1f4c77b87c284e7) (w 0x96c298886b04e6 0x96e364890704da 0x2a136c47911b5 0x261c0b042738bf2)))))) (q (q (q (q (q (w 0x296c1a4428384f2 0xecc1d48461010a 0x2f424c809a856b 0x26540fb85e28593) (w 0x20dc48b828b0572 0x7b2145c63d1012 0x1dd42cc41ed8a56 0x1cf41c988ee85bb)) (q (w 0xc362618cb68613 0x2a7a18ec4f506f5 0x1cd438783970966 0x217444889db122e) (w 0x33ac73189788693 0xcdc01f434b82d6 0x195c29f810b04c2 0x22d446687590caa))) (q (q (w 0x58456182830d7a 0x23a406289ae86a3 0xd8e1a68aa2818b 0x18ea1bdc34d14dd) (w 0x2402a43818a62 0xe4e29783a480ab 0x3ba1cfc52d0a0d 0x14bc68c40ef8a6a)) (q (w 0xaf60c682bc8743 0xaaa065c0cb1d65 0x14ac0fa42ab8a62 0xe96299846283eb) (w 0x6820c0c2af0301 0x1fc34a41a18ba6 0x4544aa828a875b 0x21244e08a108517)))) (q (q (q (w 0xa146bc867b07af 0x131400086150516 0xeba145c9550266 0x14c14585d11412) (w 0xa2e20883670a66 0x201c3e8820b06bd 0x137c1afc849106a 0x15e430a8955062e)) (q (w 0x14cc26a841100d2 0xd9c2e88cb700e6 0xf6e07887be87b3 0x58c1f1c74905e1) (w 0x1b244ca87170dc6 0x13fc55243e7922e 0x1cc1ec8cfd06be 0x17445048069196e))) (q (q (w 0x18544aa80050af2 0x134426a8411085a 0x2a21ecc53306ce 0x1841a3805f1996) (w 0xd9c0428901043a 0x1346a182888153 0x174c1428d7902fe 0xf640008005196e)) (q (w 0x2a426884ff12aa 0x18541b384d50822 0xd7a054cb7f0a66 0x5fe30a895500e6) (w 0x35e469e8ccd0cf1 0x13540008615050a 0x61ec83670a66 0x1454000808502fd))))) (q (q (q (q (w 0x135420882ff0152 0x6299836709a2 0x22643e880a71109 0x14cc1b38073010a) (w 0x32dc4bb83aa814f 0x140008be5014e 0x14cc1b383d9085a 0x245c50889908003)) (q (w 0x51c1ec8615085a 0x427984a309ea 0x6299836709a2 0x20d2053c3170739) (w 0x255427989c10e8a 0x240998343022a 0x15840e182330c2a 0x14cc1b388b30ba6))) (q (q (w 0x2a6000828b00a6 0x2a428a860f0459 0x22cc2e885d30ac2 0xd9c00282ff0602) (w 0x24099834300a6 0x14cc30a80010516 0x214472288a48153 0x1bf438687a90ce2)) (q (w 0x187c1198835056e 0x15842e883850386 0x135c08a83831582 0x283c4e080090686) (w 0x255414583670152 0x409985330c2a 0xc142b084a8828f 0x4cc1a180a9028e)))) (q (q (q (w 0x1854000828b0012 0x391442241478a66 0x1bf44a4870d0a82 0x226441a82b70e02) (w 0x270453184d7022a 0x8cc1da8955141e 0xe0c1828445072a 0x14c0a385d3075e)) (q (w 0x4cc1a180a906ce 0xa2c29986150012 0x222442440538002 0x270402985790fa2) (w 0x4cc14580a9141e 0x14cc30a8001022a 0xf5a000c95506ce 0x14e285889912aa))) (q (q (w 0x14cc26a80190a51 0x41b38009000a 0xbfc18a82b48153 0x51e1b38533061e) (w 0x16020bfc1330151 0xc5c5e083a911ea 0x21445c41c38ba6 0x193c44e428b80e6)) (q (w 0xad61da88af1092 0xad436081551aed 0xc1c2bb844d0cb6 0x64414583b3075e) (w 0x1124144843d086e 0x2ec41fc8019083e 0x1c3c37181c3061e 0x28c44c89170d92))))))) (q (q (q (q (q (q (w 0x24299886b19f6 0x4cc000895506ce 0x142c029817f0ba6 0xb240c181588147) (w 0x12c21b897319f6 0x36c4b08147010a 0x174c0518a43017a 0xd9c029813302fe)) (q (w 0x12e285800112aa 0x374029c04d142d 0x28e00282c503a6 0xc5404b82310459) (w 0x1414280a3043a 0x298a051c0db0032 0x142c05140dd947a 0x2c5400c80dd0816))) (q (q (w 0x14cc09c836709a2 0x12e000804b05f2 0x8742348bbf00a5 0x17d406d84f301de) (w 0x21f42688019060a 0xbe409c8b1512d2 0x41b380050a66 0x36c054404b8096)) (q (w 0x24299863309a2 0x14dc025800106ce 0x12e2b080788003 0x201a029c98704f9) (w 0x295c44e40a3931a 0x227c40f8849106a 0x379206ec7170153 0x14cc26840ef86ce)))) (q (q (q (w 0x69c424414786ce 0x2a0402081731382 0x7540c481e90156 0x25c118838b00be) (w 0x174c5f28983043a 0xc3421c8bb1131e 0xd9c0028533028e 0x3bc26385790002)) (q (w 0x14cc53184d08083 0x2304508405f86ce 0x2af445e40ab83f6 0x226424a881f0d3a) (w 0x302c1618233136e 0xb140e580ab1092 0x1dac36486e309ae 0xeac04b82310f6a))) (q (q (w 0x137c5f28a43131e 0x17c02082f909a2 0xd9c002853301de 0x10626385790002) (w 0xc0410e83150c65 0xd9c00485330082 0x10b40764041898e 0x14cc26a8411043a)) (q (w 0x1061b384c70082 0x14cc531895d014d 0x299c038405f8ba6 0x17c042800106ce) (w 0x1c204bc041028e 0x4020805f010a 0xe9c1a285cd028e 0x13c44ae8a63012e))))) (q (q (q (q (w 0x17e020814709e6 0x11b41458d5d19bd 0x1b8c2e883a708d2 0xed432140978d92) (w 0x135c06d80970752 0x17c1b3801909a2 0x29e29980010082 0x21432180230515)) (q (w 0x1b24371805f0082 0x81432640238002 0x8c36486e31cc2 0x25c0538315060a) (w 0x14cc26884d701b6 0x17c02080730002 0x1354205801906ce 0x322011c3670a66))) (q (q (w 0x1c4034805f860e 0x21ac020808500e6 0x134421c83f90046 0x41b3853309aa) (w 0x402f80888003 0x18cc435804100e6 0x13441fc80230012 0x14dc1b3853309aa)) (q (w 0x8e11f827c8003 0x1c6a020c35b099d 0x17e13c89f5047e 0x28ba034c41700f1) (w 0x180c0a840858a5e 0xa6c4df89af122e 0xcbc1b988b68113 0x35740228017012f)))) (q (q (q (w 0x1d645918a8b04da 0x1c3c6d189950e22 0x180c13c40a7922e 0x2122055c2950caa) (w 0xa9434740c993c2 0x31cc3d78ae905be 0x10ca06dc7110e1a 0x236c19c800f09b6)) (q (w 0x252407c80f70a7e 0xa0c02286ef0d5e 0x192076c97f04f2 0x14fc46d800f024e) (w 0x252407c81611646 0x1462007c6af132a 0x90c09384db0c06 0x1aa437286870e42))) (q (q (w 0x2d421a80d10d4e 0x3e407b833f0022 0x17c37440b584c2 0x49c00a84db066e) (w 0x584591853f11b6 0x1aac35888b50eca 0x195c13d8261016a 0x3c3d086ef0e06)) (q (w 0x18fa007c48301da 0x135c527405f96da 0xcc434383f6816b 0x12dc1cb8399002e) (w 0xdb203ec07d0246 0x15400540ef8536 0xac1d18e1a828f 0xae0db849311fe)))))) (q (q (q (q (q (w 0x2f20a8c2e3138d 0x51a013c93b004e 0x158422f414781be 0x5fe0db8b7a82ab) (w 0x26ba0e1c1af0d8d 0x8ac05241d38466 0x18a475240a58316 0x1f4403b832283ab)) (q (w 0xbdc43c817306b6 0x216c44c83bf11d6 0x227c0db80bd178a 0x39f203bc4990bca) (w 0x186c2b8807900d2 0x7ee555880683d3 0x1d443a3842709c2 0x245c3d9833506ea))) (q (q (w 0x94c07a8ad711d6 0x1dc2b081e910f2 0x112c4aa85e5113e 0x187c24c86630c92) (w 0x5cc4854077932e 0xbd417b83c30bda 0xcd41ba8747084a 0x227c5198b7513ee)) (q (w 0x1c443d4861f01ea 0xbd439c860c82e7 0x201c34281731896 0x6dc22589551556) (w 0x126433189970c92 0x154403417380ee 0x2b7c06f898d0016 0x8f42a383f908ca)))) (q (q (q (w 0x245c4ca8173106a 0x12644cb861f00ee 0x1560db8955103e 0x6dc2328adf028d) (w 0x20d43e981fa80ef 0x194a0a3c6c9120e 0x19b45ac85950532 0x27dc275848108fe)) (q (w 0x1e6c3108a3316ea 0x11a20b9c7110f52 0x2e54005809f003a 0x50c02c81371a46) (w 0x227c34282c10586 0x207c119823702e6 0x15444e81b712aa 0x765558807028e))) (q (q (w 0x187c23283f90a8d 0xb0c02c8d23172a 0x119202cc1b70582 0x6dc38586110186) (w 0x184c0a782f4813f 0x27c33c867b0712 0x1660db895500b2 0x227c275815102e5)) (q (w 0x2aac403801d00b2 0x22744aa881f028e 0x267442d401d80aa 0x23bc1e0819880ab) (w 0x1660db8cdd10b6 0x1f4204fc01d08da 0x23bc1e680c39816 0x74236809f1132))))) (q (q (q (q (w 0x27e0db814a803b 0x30a0a1c0e314b9 0x22644aa881f0292 0x4ea04fc09f111e) (w 0x10402d807701be 0x24c43c835b0702 0x2f442d8a4b09ae 0x27c00e81b708da)) (q (w 0x30e3888759106a 0x235403983611405 0x174c05e802712c2 0x23bc4ce83b510b6) (w 0x265441a809f0186 0x1dc0514027922e 0x11b4049887906b6 0x2654013889900b2))) (q (q (w 0x9e41a801d122e 0x2c2e381390589 0x7401380e301be 0x2aec2368054804f) (w 0x22641ad80270702 0x27c00e81b71376 0x1cd403e88c8803b 0xefc48b869d132a)) (q (w 0x35b444c885b133a 0x27c4dd801d10f2 0x2aac59f401d836e 0x9e43c801d10d6) (w 0xe341cd85f10b95 0x19f433d80d703e6 0x5a409f815702b2 0x232408a811b100e)))) (q (q (q (w 0xb540e14055906a 0x287c110827d109a 0x22d437f86990eb2 0x1f4c56886bb0d7a) (w 0x135c27f88070236 0x21ac07a82eb00aa 0x20d411e8027003a 0x236a02ac955103e)) (q (w 0x39d43928451065e 0x3aac0fd405989ce 0x20d411e8055113e 0x51202ac955103e) (w 0x6bc156826504c6 0x1aec35b821504fa 0x1de54586bd0d32 0xf141e381991131))) (q (q (w 0x1dc11984bc80fb 0x11bc03e87230df2 0x95c27584750a3e 0x1d645558807145a) (w 0x3d41758a8b116a 0x227c4aa881f10d6 0x1de00e80550026 0x1bac65a801504f9)) (q (w 0xb94133409f916a 0x9e413e81af055a 0x1f434c87230147 0x1d6465a85410d7a) (w 0x2d8404f87a900fe 0x11d455588071bd6 0x207c175846f08ee 0x227c43580f512aa)))))))) (q (q (q (q (q (q (w 0x45400e80550026 0x1a5204fc6fb00ee 0x11440228403002e 0x241c3a08cb51b46) (w 0x27c29f87650eb2 0x27e03b801d10d6 0x7443584771ab9 0x1bcc5b080a28187)) (q (w 0x32d403f86870d26 0x1d6c48386f11326 0x1c9403e85410eca 0x201c08c81171aba) (w 0xbac04f80c31556 0x21ac07a8955103e 0x7402a8013113e 0x2fa04fc077022a))) (q (q (w 0x135c275880702d2 0x227c03b8115013e 0x744aa80550026 0x7ac02781d68027) (w 0x5a409a82c502b2 0x39d463888c8809f 0x2c182800d065a 0x134442d8367003e)) (q (w 0x34c01681e7099e 0x7429c815701ae 0x201c027883502d2 0x14dc01384d709d6) (w 0x232408a83b8803f 0x9c29c802d009f 0x4c2f0889d08ee 0x21ac26b801f113e)))) (q (q (q (w 0x2d344034013803a 0x45c03e84ae803f 0x232434e804500fe 0x744358013126a) (w 0xee202acaab100e 0x241c5458115005a 0x21ac29c853f0eca 0x1540098027003a)) (q (w 0x23bc5ee80ce8027 0x9e053873c803b 0x64230830706a5 0x105450d4019836e) (w 0x40db846508d2 0x21ac01387ec80ab 0x14e4009812d1b06 0x1c4607880680ef))) (q (q (w 0x255448b8995097e 0x1c603b85d30ba2 0x11b46c1801900a9 0xb0c71380788033) (w 0x9f408a886b0466 0x15843f688c9004e 0x1dac03888790032 0x66c36486f10f6a)) (q (w 0x14e440f8013111e 0x23fc4aa80770ba6 0x4a411e83508033 0x207c14d800f01da) (w 0x6444e848312aa 0x13b202ac0130fda 0x10c419b83730cd2 0x1d6438186570a7e))))) (q (q (q (q (w 0x1af445a82b9119a 0xa0c3c58161039e 0x1c6241829b1586 0x6444e8483137d) (w 0x4c3f68955103e 0x3dc38886aa80ef 0x1fc2ce86a701a2 0x6444e84830536)) (q (w 0x4c3f68955103e 0x44032407d8242 0x3e413d88db0a7e 0x22d435686990eb2) (w 0x46241829b0d7a 0x1dc314862700f9 0x4940088165113e 0x6444e805500e2))) (q (q (w 0x4c3f68955103e 0x338c060837080ef 0x14cc03b875309fe 0x444a682e910b6) (w 0x22740388115024a 0x15443c88070032 0x4c3f68955103e 0x265405986b28023)) (q (w 0x1bbc022807f0d5e 0x8cc16b827912fe 0xa6c0088835171a 0x22742418955103e) (w 0x201c00987ed0032 0xae2008c05510f2 0x73406889af016e 0x1c840ea86690d52)))) (q (q (q (w 0xdcc21881bb09da 0x14fc38186570672 0x1e6c07b80f911b6 0x120c14d86ab0eb2) (w 0x6444e84b10e22 0x255440f80130fda 0x21e202ac01104b2 0xfa038c0551d8e)) (q (w 0x1c0c32b833f0d4a 0x1e6c07c810b0a7e 0x21e403886ab0eb2 0x255440f829b00aa) (w 0x1fb400c889d0906 0x4600882590026 0x207c14d800f10f1 0x1fb400c889d12aa))) (q (q (w 0x74c5c6400f8026 0xa6c0088835001e 0x4c3f68019113a 0x3e4038955103e) (w 0x120c5198359113d 0x207c0078019113a 0x3e00987ed12aa 0x187c310867b113d)) (q (w 0x159c2af401189ae 0x136c3838407198e 0x1c9c3918769085e 0x9e2009c1870d2e) (w 0x6d425c8013046e 0x1c443cd80110ca6 0x1b2437888e50f1e 0x3c424847f0902)))))) (q (q (q (w 0x164a008c1e108ee 0xedc447819b089e 0x35bc2fe885b0b9e 0x194c2c585dd1132) (w 0xed4102800f1092 0x66c05e888e8027 0x6b413583b710b6 0x1a74009864b03b2)) (q (w 0x21ac59281e10022 0x11dc23f88490f06 0x1e6c3868275001e 0x192436486f10e22) (w 0x6dc435401188da 0xa3a01fcd810027 0x8cc4d78609052e 0x32d418c81150586))) (q (q (w 0x219c48b89951192 0x3cfa02ac1db036e 0x2a12038c70d116a 0xd3401f407788fa) (w 0x1f602e8876807f 0x2dba04fc2d10cfd 0x245c38786370112 0xa9c05a88728147)) (q (w 0x21944208ad71aba 0x29e0db887110ce 0xa9c54580450365 0x14842ef887f02ca) (w 0x255405381b7007e 0x1c3c4ca86af007e 0x29e388870d122e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(1,218254266155014),(7,1581153),(8,4464630033127146192951),(9,1826902),(12,16711688289),(13,136903090692231),(14,72846562074660554903584824),(15,1278011),(16,139104395567159),(17,1396179110094749715),(18,71939609680764216886608040),(19,53332220239897),(20,1121518917392867442),(21,1013428126611669145),(22,15034212505),(23,963884132261617799),(24,12483526800),(25,16174997711),(26,6752269527285920596103),(27,188591442939127396651307973301886851889700617858416754),(28,8486502173637977514081),(29,68007981018575742270840969),(30,9150621010532305518689),(31,14966521945),(32,8191345281056015335538),(36,2878034390303264333830),(37,8486488680434771607666),(38,74962256289212361784475745),(39,999919520309772375),(41,157783609983014),(42,554664542114155337816870412313),(43,614091105752682590642407858374),(44,123323421648819865892134999),(45,999920078253867147),(46,513466988409577551),(47,1139543210299138205),(49,1139534413333717165),(50,5679304972469131455714568605614086),(51,9187491972435921838224),(52,8338914727844826472562),(54,968389382498607239),(55,139104395944141),(56,21542658127),(59,9150566894212810760217),(60,8338914727845095194738),(62,8486484121303363805263),(66,1013430327178813600),(68,4464630028179209642009),(69,1581110),(70,139104931954777),(71,66528037314615),(72,103372308143979643743690822),(73,745531),(74,1085481323140030609),(75,28110587830386968389304326),(76,96723363809152957745594416),(77,74962256293718162583183475),(78,5839142982),(79,562985691509088281),(80,139103321661585),(81,614084153838743795547681513497),(82,4868253728561283468065326268252294),(83,614085967559676777792491380761),(84,11807051250632538669238),(85,931024605758256128664122433591),(86,106394770294026689950908432),(87,136901748514982),(90,1139477232420061240),(93,66526963753040),(94,127008090284239),(98,7748177509190992330807),(99,1121523315238363340),(100,12885827640),(101,9187564039927510597789),(102,950361788171845811),(103,66527433523256),(106,114857139904939015883202619),(108,544997683829014593),(109,1747465383017193520),(110,15976015411290897334454),(112,9298240000217968279617),(115,8523382168583600005267),(117,1040455223410811022),(119,4464621029226359218201),(120,17),(121,76472860125378538892402841),(125,10552573551335520911386),(126,67103500542403732950974602),(127,4401797928711388312316342732701834),(128,503638508511097501599067267999990800597032),(129,136904768676044),(130,9187564045975429071030),(131,1085485721588998279),(132,1121520014421336178),(135,1139543211977171104),(137,1008926175781421144),(142,75264524642103367407173777),(143,8043748803868984664179),(149,85232590958001442349342730),(151,8191345281052122964082),(158,6936814367895756473024914393219078),(161,968389382498361479),(164,62129319632913),(166,16106659889),(169,130870426222777471049449478),(170,9298276032315267891314),(173,127007486173272),(174,623996741539576004203577925746),(175,986406525491798130),(176,2342938),(177,19193348110),(178,2342926),(182,8302034752697594519697),(190,1139534415481421978),(191,972895730301067417),(192,119860593033275),(194,111234457600773039487164461),(195,222104838832168),(201,131947905556559),(202,3800263490556664102922),(203,1396182411850997801),(206,54407565547911714012545164),(208,69823657405504043890573454),(209,75264155671193098412023977),(210,9335174020763913224306),(211,9150666030035837132860),(217,792368073669318855703874707466),(219,1827031),(222,8892344075503846113422),(223,74962256181109477985599553),(226,1117024662809133121),(227,2891790),(228,72846267147486191104483442),(233,12012945463),(236,3758546982),(239,901317066687058527838989058091),(242,1035941176207327271),(243,79),(246,123709756219537),(247,1080990366620844088),(248,1949921),(250,8302021238599506788466),(255,647194),(256,170428060852273),(257,8781695141208057626801),(263,1117024661197946945),(264,123709487816849),(265,4206249497711379677239),(269,27181432923),(273,235859404849239),(274,9335174019114646208626),(275,16174817425),(276,2535600817008984088950525611352104),(279,138546048933947),(282,626471714886888568383459295347),(284,1139547609016713330),(285,132506252378321),(291,9335133488913398866065),(292,517963990765748253),(293,4243210557447610228814),(294,10552672619533012271118),(295,100617327632498),(296,102816350888050),(298,819754100241612915),(301,1004423125910388880),(302,34456636623030742931537938),(303,72846082666500015677177872),(308,71939388297313485944258702),(311,138554571759675),(312,8080281956762583310425),(313,8338914710249687531634),(319,119860593377424),(320,100615380688935),(321,30790016974874),(336,119859250954267),(337,4362412057),(340,9187491980682728808593),(341,8080642276072411545714),(344,33539064528951),(349,32438948806682),(350,66498742295524109997809816),(351,102815881158803),(361,65893319920804791843299345),(364,1117012566838542363),(365,9335052420824390131869),(366,15053047625036465766440),(368,1441220607819128861),(371,712718),(375,9298276029016866521177),(381,123708011577489),(382,56628540211214),(388,436897548205678607),(389,157244794028188),(396,745491),(398,8302021235300099137689),(401,67103463608325457410908174),(402,8523395679932774801543),(403,71939646596776410226475208),(404,1139531665829879979),(405,927847638191448079),(409,891425031574052344718489354278),(414,119857236893723),(416,71939646596776410226499790),(417,67103500542408130997485714),(420,4868347819558284376384506373529680),(421,1013431975841865881),(422,1843423),(426,1396182408629633049),(429,120410953375858),(430,1013431426891849943),(433,1139534414742790297),(434,139104932864213),(439,53332421484570),(444,1139543211977072800),(445,123709823721632),(446,138554572750913),(447,136905640812658),(451,4132561606655254863912),(455,9150512907648506642489),(457,8302025738900263403673),(463,1013428127551463581),(464,1013430876934668495),(466,616566985831266862540575596744),(469,936862535504150670),(470,224851335962634),(476,8191340741714340675671),(477,15054128499941815550031),(478,76171514199764860964839538),(485,842271545871089778),(487,12027736552154121953286),(488,33853797224876791600390188),(489,9335043359741347110937),(490,9187564043226246914162),(493,10470162460),(497,96725207695357269139218446),(498,123709286916241),(499,35738087718926),(500,41210895639958182262732954759022772376),(501,9187491980680044454033),(502,157244794192058),(509,1855545175393804336),(512,75264155662188648540119154),(514,1017933926738837618),(520,120410819158130),(523,1017931725836279922),(524,120410684416114),(532,136905641074802),(534,986406529451376754),(544,8892330556458223673479),(550,1540279456911474758),(552,188022394642502),(553,8338928240844812271730),(556,1121520016166199441),(559,9298276030116244635762),(563,1121511768218574962),(565,8117274542246364061835),(568,139103322153074),(573,1824024375511933004),(579,53332421566489),(584,1585390222257651799),(589,9187564043225643262066),(590,1085491220153868441),(591,1139534964968824946),(593,1499200),(596,124259646742642),(608,1121520566459342962),(613,67103500542411981167607923),(614,986407080079966322),(617,549711876443425437826919530611),(626,139104932307058),(628,106394622792125097779667036),(630,37480131907821365445066780),(638,9003029041347177382002),(640,1040455772629557383),(641,136903694655602),(642,3547153),(647,124259378307186),(649,8080646800015688802418),(654,1585333595798102089),(657,69823546729544850863652978),(658,1504258906229694538),(659,9298280541963484414134),(667,155),(671,193520556802136),(672,193520556802128),(673,1017933926738862194),(674,1121520564580032626),(676,76171514195260711850270835),(677,1139547610090455154),(678,8302021240799134081227),(679,1099002568590942322),(682,8265123247396108304464),(694,9335169525958097338483),(697,1116998272919207993),(698,9187564043225508741272),(701,8486340044054479569011),(702,990912328974811250),(703,9335169510015111487603),(705,1098993770350174322),(706,139104932921458),(708,1071983720074961031),(712,1121511768487010418),(717,8892344075504718160017),(718,213858971246598),(721,1085494518957400233),(730,68723839295536),(735,4132561606655254822952),(748,986406526230118514),(752,139104932823154),(754,139104932790386),(756,8302021239149329752179),(757,1139543209829310579),(762,76472638732920062094139546),(772,27179237391),(774,842273197957398643),(775,1139547610090717298),(778,12550856818),(779,4612231007314788229180),(780,9335038907277064642675),(785,8191300207120281772121),(789,56628540162062),(790,170436315242534),(792,1121520566325100658),(794,139102986346610),(802,136343804370992),(819,62129386946608),(821,1786042),(825,616566985867709923647262564412),(827,9298276029012705771609),(832,424),(835,213856219643910),(836,1116992773347090480),(837,216055242899462),(838,33853797224871843798065196),(839,213308745809960),(840,9150593986729276547159),(842,224851335921670),(843,224853617901608),(844,3449143),(845,1139547611030405301),(848,136904701649097),(849,8781650092015764512783),(850,63225878478903),(855,3514649),(858,3350811),(860,63228026224727),(864,1013431976445845649),(868,432),(870,1013430876330533009),(874,3186987),(881,3547439),(888,3547447),(891,1135026965348057115),(899,37478951172067865624117276),(903,3514711),(904,413),(905,68725584175163),(907,3547457),(910,8523395679382683443335),(911,3318087),(913,222656742391880),(914,1837521980254511180),(922,3514703),(925,289712425718690018831466881034),(926,5906292806),(927,282277532887434866873424109578),(936,3514715),(937,9335052420824926757018),(938,8892371099301170544844),(939,623996742093050392255105949896),(943,626472622171621152805172674760),(945,8302034751047320739985),(947,7627097208897392872371151748735037),(949,3449191),(950,3481959),(951,13825949852),(952,56630755123279),(955,1085494518957662409),(956,4132561611054912176177),(958,37783396497502685851615297),(961,1441288233086795824),(962,16980344949),(968,3449203),(969,1121528812259319953),(972,12550815916),(978,53330676514872),(979,71939572755750322387411149),(982,409875400350056477),(983,4362567728),(984,9150548914452743004175),(986,420),(1020,102265051111451),(1041,139104328523955),(1046,9150593984536695742522),(1052,9335052421375286984909),(1062,1585333595798208599),(1086,1139531116678127770),(1097,9298086840439994327101),(1110,188030850367570),(1111,131954281414705),(1112,14832836817),(1114,3383583),(1119,986407080079843475),(1120,138548934615101),(1124,26),(1126,3449209),(1127,1008908577555570715),(1128,36574175471421784959795225),(1129,12765849529276074516567),(1135,1035947773545725979),(1137,9187564043226314096808),(1139,3088695),(1140,66528238829624),(1141,68725987041360),(1142,1013431972486389905),(1143,6510280784),(1144,48384350666778),(1145,544999334170386520),(1147,1035927979517337616),(1149,123708950913169),(1151,206),(1154,8191345281055679725702),(1155,3547423),(1156,1360143716006101034),(1161,175929444278328),(1162,1008923428546789520),(1163,428),(1164,76473708761179823164465352),(1167,4169450602750603288641),(1168,53332488609809),(1171,157236270161934),(1173,124523824041332732282282032),(1175,71939388301816535211712654),(1176,11437526296992653131814),(1178,14),(1180,113262180384783),(1182,1013430325634900122),(1183,1121515067021893786),(1186,35738154827790),(1188,3514721),(1190,2342991),(1193,157244794028176),(1194,1581239),(1195,8892344074405139906772),(1196,1396146674501820431),(1203,139103322218696),(1204,1139531116141191322),(1206,3481903),(1207,517964540790104090),(1209,123709286916303),(1213,4464634540572849659942),(1214,176475374805042),(1215,30790016974862),(1216,3449175),(1220,563016481593032760),(1223,139103053766856),(1226,3514655),(1228,9150548933144977547322),(1229,9150593972441799458873),(1230,62128917250127),(1231,14631256220),(1235,14631420090),(1237,842273747645841542),(1238,15503990991),(1239,3758546994),(1240,3416411),(1241,66524144877593),(1244,9150422813657874776121),(1245,16175128798),(1247,544999332492271641),(1248,1135012671697158205),(1249,13208413754460270542886),(1251,563016481593065532),(1253,66524816007216),(1254,981897980947316763),(1255,68727060570171),(1256,14631256091),(1264,7583834168),(1265,767557280882864818791282458630),(1266,3221569574),(1268,986406530055766216),(1273,1918659564040838266886),(1276,105561236906039),(1277,136352327213111),(1279,13651153631026661179442),(1282,1116976274834137143),(1283,9150449853955188408377),(1284,132505379938511),(1288,7583834172),(1289,9150666030035837517881),(1290,37481165033591828967596120),(1294,139102986543307),(1297,8892330556458223648903),(1304,1085491220020134095),(1306,131951059542065),(1309,4464621025927824416824),(1317,1585329197751697487),(1319,1139531660124684344),(1320,114912791191690),(1321,74962293218737005958660296),(1323,11806479223652350386231),(1326,968389382498336903),(1329,123709890977992),(1330,75264524637605818181296335),(1334,16175194339),(1335,1013431976714641568),(1336,3547150),(1339,1842040971433844776),(1342,139104597319899),(1343,100065222246415),(1349,19193847834),(1352,131955220676623),(1353,19193782289),(1354,2342929),(1357,8191345281055680217292),(1359,12618036865563303231567),(1362,9298244511517265076432),(1364,1121528813870252205),(1366,123709622419609),(1367,7626978365444732941555844298317849),(1369,287),(1371,981863889644298289),(1380,8855365002463449587776),(1383,1540297598853333017),(1385,12765664862997775466522),(1387,68725987041368),(1389,139104932954226),(1390,1396179110363324454),(1393,3691397158),(1395,7600923335263932358715),(1396,4362534960),(1398,136905574064343),(1399,1020135438933372122259186524185),(1400,126456119574696),(1402,132504104468625),(1405,136904701575337),(1408,8043645190834743615543),(1417,136905573965977),(1419,1693481561117065304),(1426,4362567736),(1427,15503941839),(1433,118209782145162),(1437,712730),(1444,139104932987061),(1445,139102986608851),(1446,483357),(1451,8302025745497937526988),(1453,30830486416546749686562822),(1461,931039717331005828323848421448),(1472,1135039612752363721),(1473,1080983769819512859),(1479,1360149214235279398),(1482,118207768879242),(1484,8892344075504718610592),(1490,1085491220020125856),(1496,121510733349021),(1501,1540294300318351379),(1502,132505379938449),(1503,136903762043084),(1504,1121523315976560841),(1505,136903761952921),(1506,136905372786904),(1509,1441220604597854264),(1513,1612416766616059942),(1515,10469466139),(1526,1044962122311327951),(1529,139104932790485),(1532,1139547611365736648),(1533,1139547609688015048),(1541,12953264273),(1545,1071983718196101225),(1550,9298244511517264969931),(1551,9298280541962209190092),(1561,136905574113449),(1568,1040455773166624934),(1569,13577348635934461657136),(1585,11879669898),(1589,1116992773347090489),(1590,563016480385097753),(1592,224854087524358),(1593,1441220608355999797),(1594,213309618290737),(1595,222657211752454),(1597,1441187618846318617),(1598,222105711312945),(1599,120409073991837),(1601,981904030141407378),(1608,71939277558301698171216007),(1610,9335052420824927109274),(1616,130304208887976),(1619,747734221765796387574675292166),(1626,19193847822),(1630,8523413693780991590534),(1631,9335151502766045298844),(1635,11437499272096421175334),(1647,1035951071812124711),(1648,9298244502719494168718),(1653,8302034751047723122845),(1661,1859699),(1666,13825605647),(1674,113262583087119),(1695,67103352950441142543122578),(1703,13577348635934797389889),(1704,1085466478122467473),(1705,1135039612752502985),(1710,6510313560),(1711,8892344075504718643412),(1715,1121524415823773900),(1718,15503966415),(1721,9150422813659485626426),(1732,132506252353551),(1738,1013430323420307610),(1744,1008925627905581208),(1745,188022394642514),(1746,3506273),(1755,614086269754220192650973413528),(1768,139104395952301),(1800,11544125587),(1804,118209782268039),(1817,1179663),(1818,1117019163639873575),(1826,175929444278332),(1827,1441187618913443865),(1830,123159127523343),(1839,15435489319),(1848,1824026575072108616),(1850,1837537373954220104),(1865,1013428677307007121),(1876,8302034751048058667153),(1878,9335174019114981859481),(1879,1013430877135978650),(1882,8117544790660069171340),(1883,1013431976714248337),(1910,1441218405574606903),(1930,102816619585650),(1931,2398310943702107897862),(1950,9187564047073665196177),(1951,19193847887),(1957,8597191663976556691608),(1983,139104933027954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc05380a310d5 0x2d46ae40a3836e 0x2ce1848934814f 0x6ca05ac8611116) (w 0x245c4ca86af054e 0x11425187110e1a 0x26545458935016a 0xfc0098533122e)) (q (w 0x2cc40d40bf8146 0x21ac05a8089102a 0x14cc0db803f017e 0x1a5c1dd40898146) (w 0x824386875918f6 0x3cfc4a288b5040e 0x2c92051c2d10106 0xa9c6ae88e90cd2))) (q (q (w 0x2d4053889e816b 0x2274424803f054e 0x200a05ac88512aa 0x121c40c40bf89fe) (w 0x30e05a881e8183 0x31ac48b82230189 0x21ac061889d0112 0x22601f81b7016a)) (q (w 0x2214044800f1091 0x2ac6d14089869a 0x2ae46686991302 0x4f2044c0890fd9) (w 0xcbc00b804506e6 0x232449a8d5d0e1e 0x155443a89170e7a 0x25c47740b58d72)))) (q (q (q (w 0x24d402280171aba 0x245c3878da31192 0x2152061c73d012f 0x245c29789951e7e) (w 0x4c35c81b7016a 0x30c72640c5807e 0x314299852b126a 0xc12061c013007e)) (q (w 0x368432e8411069e 0x63c281837f08ce 0x3162958089036e 0x60c48a88b10579) (w 0x2aa42ba8bc504b6 0x14cc04481b7023a 0x28c41b40d18a56 0xfc068885b133a))) (q (q (w 0x28e44f80130a66 0x34444380711c89 0x28c42b883105a2 0x227c29585330026) (w 0x28e208863080e3 0x17842c184d70225 0x1a5402c40d19efe 0x44c37b84b510ea)) (q (w 0x368c05c80451292 0x1c3c22880171192 0xb0a02cc935122e 0xfe406880591e2a) (w 0x232438781151b46 0xd34044803f122e 0x215c04b84508173 0x25e48b87710e1e))))) (q (q (q (q (w 0x25c42c80b31105 0x6dc06281a3012f 0x14ac2998089007e 0x31606180130172) (w 0x25c25181a500e1 0x14cc044803f036e 0x30c00980b90a56 0x1c60618615018a)) (q (w 0x44c02c84d70c69 0x10dc7a5865c812f 0x164459d8115127e 0xdfc01f81b7012e) (w 0x4c061834d0112 0x16426b85e0812f 0x15440d40598226 0x2c04032405590ea))) (q (q (w 0x121c6ae88ef0182 0x114228801700aa 0x232449a86af0e1e 0x63c02c8071122e) (w 0x30c0098029012e 0xa61a6803f0112 0x14ac0f3802710ad 0xfc00980290a66)) (q (w 0x126c21f8eb48027 0x222013c06b1e7a 0xd3444280130032 0x6600c88848027) (w 0x4e01680130fd9 0x58a014c8cf10e9 0x26541b78ad30092 0x1f0a016c9170ea2)))) (q (q (q (w 0x239c663403f9526 0x1f2a024c58b0cae 0x4a02ac88105a6 0x92c0144013869a) (w 0x21ac48b89951516 0x1961da88ee80b3 0x1ae2f28ead0bc1 0x21aa038c0dd0d91)) (q (w 0x2134430408985ce 0x31cc63a40979496 0x30600989ba8173 0x1a32061c05f031d) (w 0x262432982df090a 0x1f7c4dc8b2515d2 0x20ec31087110f36 0x34605087c2818b))) (q (q (w 0x2fb423681910091 0x91a024c0bd1882 0xf3449540d382de 0x2f441640dd8432) (w 0x4c6b640e388da 0xedc273854081db 0x167405c85b481eb 0x24d4041807f10c6)) (q (w 0x20b205cc6c90e2e 0x7fa07bc46d117e 0x167446440b98172 0xa9403f82cd0d1e) (w 0x278449a8a11053e 0x3661df80d881f3 0x1c92085c4770165 0x2043ac8c7101ea)))))) (q (q (q (q (q (w 0x24d405987111192 0x39c419784508103 0x185c14f870f18fa 0x2ec3d28da50b6a) (w 0x3aba059c47705a2 0x20c12640f5822a 0x265444e89c710c6 0x2272089c9c1122e)) (q (w 0x21ac38887590922 0x5fa08cccfb0eee 0xc6c07084e9092e 0x213404b88a281c3) (w 0x1d64070886b110a 0x2ec408c80710e22 0x135c335876f09fe 0x2d2c3aa84d2812f))) (q (q (w 0x33ec335806f1536 0x1ddc26940e18026 0x1bc6e880c30602 0x2a061c01319f6) (w 0x3dc3e1832508d6 0x20c46ae892108da 0x46600988c9022a 0xfe4021812b13fd)) (q (w 0x3dc31183250016 0x1ad43b98b6b08da 0x39408c8e751ce2 0x20c40a084b10aca) (w 0x1c443cd88c90c42 0x4c41d87b50f22 0x20b458b83268087 0x31cc28e80c50086)))) (q (q (q (w 0x1c4438b89490f36 0x20f43648da50c42 0x1594415883b1062 0x168c06185cf0bae) (w 0x2e442d404399f6 0x168c3b780c3113a 0x10c335809719f6 0x10e33580970ede)) (q (w 0x1ddc2d083411701 0x168c3b780c30086 0x173c04b8cfb0cd6 0x1bc4f48a9a8087) (w 0x2a467d87770026 0x1c4438680970cd6 0x2d2c26940b98086 0x2a4009806f1536))) (q (q (w 0x10c388870d0172 0x20da021c0970cd6 0x25e415883101b2 0x20c054c14d07cd) (w 0x2e407c885c8173 0x10e021889d012e 0x25e40f899b0d49 0x67a021c0431091)) (q (w 0x1fc3048ca70da6 0x4073800a8173 0x2e43d740c38a02 0x182449a40b987ce) (w 0x2c05880b918fa 0x9d436486e30aca 0xa7c1528cfb0a02 0x2e626b8001149e))))) (q (q (q (q (w 0x194433783370ef1 0xb4431085b509c6 0x1c443d4879b113e 0x2ec42680b906e6) (w 0x1c443ac85d708ee 0x30c435889d106a 0x22143358cfb0086 0x78431283d08173)) (q (w 0x272c77688e9019e 0x38c4088a0711de 0x122061c5651062 0x207a024c81f052a) (w 0x12443584770156 0x30c04b87b519f6 0x227436487170172 0x1132024c0430bae))) (q (q (w 0xec4276830707fa 0x11dc1fd83b50792 0x1c443ac80bb109a 0x221400989170e1e) (w 0x273c1f382cf00e6 0x834508889d106a 0x19ac2e984b11132 0x10c024809b10d6)) (q (w 0x1a12021c84919f6 0x45402040498026 0x4c6ae88c909ae 0x4c0978904812f) (w 0x20c0c983228157 0x2e61ad885b0026 0x2e4435810b10b5 0x30444e80430cd6)))) (q (q (q (w 0x4c0274043910a 0x10c593866a809f 0x2f423680968087 0x13e23b804e812f) (w 0x79c43040c390d6 0x19ac27980e0818b 0x13d408940d98086 0x386335804309ae)) (q (w 0x154c232840b0475 0x38e009849301ca 0x4c2a98d8902c9 0x11b42a88aae81cf) (w 0x1fb42e78ba501ce 0x1c443cd870d01c6 0x24d2071c917132a 0x4c23685531b12))) (q (q (w 0x127408d880e81cf 0x188441e87f51192 0x39c0678651054e 0x4c2c587110f36) (w 0x354c07080e3064e 0x33ec2e780c501b2 0x24d206cc66b0086 0x84468240e19272)) (q (w 0x245c4ca81650ede 0x1dbc0b68d0481c7 0x4c48b899502ca 0x341475b87e281cf) (w 0xf4c009816503ce 0x13cc071886b01ef 0x10c0628917132a 0x273c43140e38cd6))))))) (q (q (q (q (q (q (w 0xf8a07cca910106 0x38c07c8163029a 0x265437180d901c2 0x1c4448b86c90e1a) (w 0xaac14340d99092 0xd6c41c8b568217 0x148a089c01309e6 0x46627784f106ba)) (q (w 0xd0c599824f0215 0x1c7408c805b0156 0x3da055c01306b6 0x13cc48b80c5132a) (w 0x44c43580430cd6 0x31633580d90086 0x357c256849d003d 0x354c0fa8a6301c2))) (q (q (w 0x2a2055c0130156 0x31405580e101f2 0x212433580d90086 0x13cc11a867a8087) (w 0x4cc52840a98026 0x15642ab8d950996 0x63a055c01309ea 0x35b40214035806a)) (q (w 0x38c03840438026 0x2ab2021c8490086 0x407e817b06c2 0x15342be40c58026) (w 0x4c6b6804281b3 0x2f408c80d88087 0xda4002803c81b3 0x4c0ff811509a2)))) (q (q (q (w 0x1dbc27f888510b6 0x207c021866b00de 0xfe43c2860a807b 0x4c3da87911536) (w 0x38427f801e81c3 0x19ac0378835047a 0x2ec435403d807a 0xebc1d983b50642)) (q (w 0x1744511891906d6 0xf9a002c013000a 0x1cc0438927156e 0xe448b8995000a) (w 0x20d401e8043113a 0x16442881f0026 0x272c10280110039 0xf42e8889d052a))) (q (q (w 0xd2002c885000a 0xd0c02f816701ae 0x171422687ed07f2 0x294c183847715de) (w 0xec43af886b131e 0xf8408380870882 0xe400380f10fa2 0x1c3c38885d1103e)) (q (w 0x29a003c013122e 0x10c00382950022 0x221401e8005113a 0xa540088a3a800b) (w 0x1e44e8899103e 0x1a1c0ef82410575 0x1a5c347877b0b3a 0xa9403d888f1a9e))))) (q (q (q (q (w 0xb2c16683e707f6 0x2264508820d13c2 0x1340068835113a 0x10c388877f0e1a) (w 0x221400280070026 0x1e1c3866e800b 0x1a008c005113d 0x1ea4273829f054a)) (q (w 0x1c442da8617164a 0x227431085d705a2 0x2262003c8350022 0x1884639866f0452) (w 0x16d45e581b1113a 0x1c343d4889f05a2 0x1441a80070e22 0x12743f54005910a))) (q (q (w 0xde2003c013100a 0x1f6c3f187bd02de 0x7605087be8023 0x362403a801106c6) (w 0xa9c17683e70106 0x166a008c2cf000a 0x14243e880358026 0x44574820b100e)) (q (w 0x20d444e8005059e 0xd4105825e8023 0x1ebc153801f0a12 0x1441a8011164a) (w 0x4644f8013113a 0x1ebc4dc821901a1 0x86400e401f964a 0x4a407d401d9012)))) (q (q (q (w 0x4c43b80a10696 0xd2c1a4896e807b 0x310c0098b8310f6 0x11b4249886b007a) (w 0xd8c0548557076a 0x1fb4403850902d6 0x1c443bf82a705da 0x4c1678917132a)) (q (w 0x201c0698a34807b 0xf601e8ae9059e 0x763d78b4d0039 0x74284816b01e5) (w 0xf459282a70fda 0x4444e8005106a 0x1644f80130086 0xe1a008c0130939))) (q (q (w 0x6c414f866f06ee 0x16d459289c70f52 0xb4431085d70e22 0x76002889d106a) (w 0xfe44e1828113fd 0x3940bf8465060e 0x16f40c3847b10d6 0x281c4dc82a50b76)) (q (w 0x1e44329877d18e6 0x11b4386879b0ed6 0x23cc38887b50b1a 0x4c3108833106e) (w 0x6c44e785be807b 0x271c1bb8b25053e 0x1c443d4866f03c6 0x16d444e862105a2)))))) (q (q (q (q (q (w 0x10c00e889d007a 0x2662002c849000a 0x26e4527846d0392 0x4c284883b093a) (w 0xf941bd8db6803b 0x1424050821102de 0x1744648403d8026 0x1494226882b060e)) (q (w 0x1041fc835710d6 0xed43e184cf09a2 0x14fc47780f109ae 0x1d64419803904e2) (w 0x245c38787350e22 0x1e4416405f8026 0x17c50380a70ac2 0x10c41d80050a72))) (q (q (w 0x284062882a80bf 0xf4c23687df153e 0xd6c208886b12ae 0x5f4279810f07f2) (w 0x1402f8831003a 0x245c38788331076 0x292c415401d8086 0x133443e84d70bea)) (q (w 0x2854236882d0082 0x4c41e883b0a72 0x19f43b38a7c80bf 0x17c41884f3003e) (w 0x1dfc3cd801d106e 0x20f441987110eb2 0x7600280431076 0xec200fc0950ebd)))) (q (q (q (w 0x22b202fc0131412 0x135c267804107f2 0x45401c82710a7e 0x245c38787110eb2) (w 0x11dc1dc406f8026 0x1bc025808790d6 0x200a025c013022a 0x1be009817d0ea6)) (q (w 0x2fa003c0071105 0x2841ed409589e6 0x1f32050c8030fb6 0x3c42e88a09003e) (w 0x1ef200fc857031e 0xd424e80a781e2 0x28431a8dd1003e 0x1c48b87350a4a))) (q (q (w 0x25426883570026 0xd6c208886b159e 0x10c025806f07f2 0x1c3c08d8115000a) (w 0x552003c013122e 0xd6c020801f89f2 0xbbc1dc40358026 0x45429c803510d6)) (q (w 0x2b3c43540358026 0x1fd4757804107f2 0xd4446849d09ea 0x1c3c08d8007101e) (w 0x45400e889d122e 0x4c021800513a2 0x11b428987fc800f 0x135c4048d5d1496))))) (q (q (q (q (w 0xd6c0208753192a 0x21c00987110eb2 0x45400e889d0236 0x4c003800513a2) (w 0xf40b580a6806b 0x10445eb88851b2a 0x141ad886b159e 0x45408d806f07f2)) (q (w 0x227401a89170e1e 0xd64e88115003a 0x2c0b38051006d 0x176421680df009a) (w 0x19dc13887d906b6 0x285406e846d05de 0x4c45288970a72 0xd841c98304806f))) (q (q (w 0x1fd40b5805d10c6 0xfe4208886b159e 0x13d475784d10082 0x225c4078037111a) (w 0x245c3878007006a 0x7408d889d0e22 0x1402189d10962 0x1e4648013022a)) (q (w 0x282402b83150ebd 0x4c2e88561093e 0x2e0c47d8054803b 0xd60598029093a) (w 0x4c2e887570379 0x2e0c01d8054806f 0x12740b5810d0222 0xee00982a10926)))) (q (q (q (w 0xa401c800d1e2d 0xa9c3f380e50076 0x21fc2da8b25053e 0x199409481250242) (w 0x20d4464801305a2 0xda006c0070086 0xde00983dd19c2 0x273201cc12900f9)) (q (w 0xa9c3f38039006a 0x2f2c150812910fe 0x4c33287110e1a 0x3443588351192) (w 0x1c400380050086 0x36a006c0070cca 0x1ec304868718fa 0xd6388870d18e6))) (q (q (w 0x2c9200fc01f1019 0x39400f87ed054e 0x4541ad85d90082 0x5c01a401f8026) (w 0x117c1fc8935013a 0x48408a856108a6 0x46c00f889d10d6 0x10c00982d10cca)) (q (w 0x1c41a800d000a 0x65c12e400d9192 0x26bc34c82df016e 0x1400387b5164a) (w 0x204402188331076 0x16464800d140e 0x1c3444e8a57103d 0x1c00680050e22)))))))) (q (q (q (q (q (q (q (w 0xdfc32e40059092 0xa4410b82f2800f 0x5e79e818e801b 0x7e50884e515cd) (w 0xe62ab876314c5 0x23243b781151279 0x4c0bc80388077 0xee01d89a68073)) (q (w 0x1dbc68284a10551 0x221201ec01301ce 0xee01d8043801e 0x11b41d880650051) (w 0x174c05e831f01d6 0x11dc05a404b8026 0x14643588c90052 0x254c0488307125d))) (q (q (w 0x12c43580510696 0x1c3c03982a105b2 0x245c49a88c9132a 0x146009803b0ba6) (w 0x3ac1d880651109 0xc7c2e9893500e6 0x15600980bd08da 0x4c49a86a311dd)) (q (w 0x15602a803a80af 0x1ec202bc15b00ad 0x11b401c808502ee 0x56c49787d08073) (w 0x1d4442803900bb 0xec2e9893500e6 0x3c009805100aa 0x19c0b883ea801f)))) (q (q (q (w 0xfec39240518026 0x2f14638887b03f2 0x20bc2368add002a 0x14402c80b50052) (w 0xc2c039804b10d6 0xe442b289351192 0x245c4ca87110076 0x5600787b50d32)) (q (w 0x4c05e848b0341 0x298c36680308053 0x5467d8bc100a2 0x15a00ac03b001e) (w 0x5400c40558ba6 0x2c4a007c08b001e 0x174c02e40158852 0x1cc03a80390026))) (q (q (w 0x2acc435803b196a 0x36402140398086 0xe601c803b001e 0x15e01d847700a9) (w 0x56c0c88c13019d 0x1f9c23e83550536 0x232434c82a10696 0x21fc02b88750f6a)) (q (w 0xe401d85d30126 0x166009808b10d6 0x16441d805710d5 0x26fc39d835480af) (w 0xd2c3ef8d731366 0x232434c80450ff2 0x15c41887b5126a 0x21ac02c883b105e))))) (q (q (q (q (w 0xe4045800f0076 0x1cc025400f8026 0xe400789351192 0x144403400f8076) (w 0x232441a811b0032 0xfa2007c00f0076 0x4c1ee849d02e2 0xe6009834a8033)) (q (w 0x1140cd807f13c5 0x241c378816102ca 0x1f9c03b80ee8077 0x24c5c188df05b2) (w 0x4540ab404b9192 0x29bc25684431192 0xc740288ceb073e 0x4c021817109ea))) (q (q (w 0x13c407f8a6280af 0x5e41ef8e930d9a 0x10c49a803100e6 0x1754018c0570002) (w 0x7d202bc00f0092 0x2e945378b990156 0x10c02b817109ea 0x1dba02bc0130062)) (q (w 0x20ea018c0570062 0x20cc41b87df01de 0x12e236886b0096 0x1441a58ceb073e) (w 0x10c4aa881f02e2 0x146009800f0062 0x1460288031133d 0x23b41f5804b0d81)))) (q (q (q (w 0x207c0b880310422 0x4c007804312aa 0x60401f89cc801f 0x144018800f02c2) (w 0xc44cf8917132a 0xfe0b88af4801f 0x32c2e8839f0031 0x9fc00cc01302e2)) (q (w 0x3c0188043007e 0x2672007c031133e 0x3343074031811a 0x4c2a9403f8a96) (w 0x14600983b08097 0xeba02bc0130ab1 0x4c69f40598026 0x136009804c80bb))) (q (q (w 0xee202dc01300b5 0x4c75440658026 0x1be009815c80cf 0xb6a038c0130379) (w 0x4c02040778026 0x12c2d48aa48027 0x17441ee8a65074a 0x16945fc865e8083)) (q (w 0x15e13480568097 0x139465f407d87be 0x66c57140859efe 0xf601e8934810f) (w 0x22e364890707da 0x1ea426e80d515ad 0xac4723408d8e22 0x1c4438687f50526)))))) (q (q (q (q (q (w 0x2f0c02586628123 0x3414681008097 0x21d2049c9e11422 0x3c42440958e26) (w 0x1600780048143 0x20d411e8087111d 0x2a630c8bfa814f 0x2ae44c820d0f05)) (q (w 0x2ce388870d04ea 0x1c4438680931131 0x19243da8791047a 0x28433285650166) (w 0x24e41a80a7001e 0x24c059c26f0141 0x2d2401f4093906a 0x247a01fc09304ea))) (q (q (w 0x178456d84d70b72 0xc6018883e816f 0x158205dc4990179 0x2fe002803f01da) (w 0x2fc42580311089 0xc60078093000a 0xb3c05b84e51005 0xc444c8a11003e)) (q (w 0x24c41a800f017e 0x7e050837d000a 0x1fb2018c22f1069 0x1612048c091013e) (w 0x7c401f85610ade 0xfe002801f0126 0x2d3440380390121 0x3c01f88490116)))) (q (q (q (w 0x7e00f8005106a 0xe6252801500cd 0x2bec0258bbf0ae9 0x41447182030b86) (w 0x161201fc59f0b9e 0x29c0248adb0bce 0x1612033c005003e 0x19c2cf803f19f6)) (q (w 0x19e002801f04ea 0x1641838bd31839 0x17e2e88a0900be 0x216a045c067113d) (w 0x21ac2e888850102 0x9d42b080790092 0x20d404580a7003e 0x254046887880f3))) (q (q (w 0x20d4045800500f2 0x10401e40798142 0x1e4033801f000a 0xcf40088b00807b) (w 0x7c00787131192 0xf4388870d1796 0x20d4050808b00f2 0x28243d38c1e8023)) (q (w 0x29dc16e403d8ba2 0x44060801e8083 0x7e27586728023 0x9ca008c011103d) (w 0x263c05440678002 0x31c17f802880f3 0x15e1ee80568053 0x1ebc3e184591381))))) (q (q (q (q (w 0x20610686c90a0a 0x140078829106e 0x1400780808117 0x6ac4f9400f906e) (w 0x1ec005857b0162 0xf9c16582cd00fe 0x6c44c820d1422 0x14008869b0002)) (q (w 0xc4040c0a1106a 0xc42018c8990142 0x199c43c802d065e 0x163c15988850ad6) (w 0x1dac0ca818713ca 0x182434587290f6a 0x2322016c07b00fe 0xb4447408d8242))) (q (q (w 0x27841f38263059a 0x22641c8820d1422 0xc40508835011a 0x1400d8066805b) (w 0x143c5f940318ac2 0x140188561010a 0xb4050883504de 0x1792016c0ed0022)) (q (w 0x106411c40319906 0x6c000800b049e 0x254c22c880680cf 0x2654167802d000a) (w 0x20441a89171422 0x287402c40818142 0x1cc4b98967060a 0x174c3508365126a)))) (q (q (q (w 0x20601680050102 0x226404080b30115 0x2bb427e4081805a 0x22e7bf84710ac2) (w 0x3a033c06701da 0xb4040806704de 0x1605080050022 0x14007c5d10091)) (q (w 0x174460e8058800b 0xb618380508023 0x20fa002c00511fd 0xabc002405983ce) (w 0x206162800480cf 0x12046c2450009 0x4dc00240918796 0x25609a80048127))) (q (q (w 0x1204fc1310009 0xb0c00240a1858e 0x2a603381d0814f 0x12058c2510009) (w 0x31fc00240b38a8a 0x2fe15f8004816f 0x1cfa062c0670e0d 0x183400240c780ce)) (q (w 0x3363cc80048197 0x12067c6150009 0x18c00240af815e 0x34620b800480c7) (w 0x12017c02f0009 0x1dc00240d39356 0x1de0338152800b 0xea06ac0670425))))))) (q (q (q (q (q (q (w 0x13fc194403b80ce 0x1bc0054005800a 0x1782033c35b00d2 0x12a402d4069898a) (w 0x153c1ad80670c8e 0xbc4424405b8a86 0x1be049800a80cf 0x15b2034c0690c1d)) (q (w 0xffc04e408d811a 0x1c3c43584510d22 0x318c17a4093922e 0x35e05382550012) (w 0x10c03ec17900f9 0x212406b80ca81b3 0x72c484888e8197 0x204106868112da))) (q (q (w 0x32e44c881f0196 0x9da06bc6d50151 0x95206dc237051a 0x20405385eb1c22) (w 0x24c411f860881bb 0x18ac484889d18fa 0x1a6406d868112da 0x7dc32240db8f6a)) (q (w 0x397c44780db126a 0x32c06e8849103e 0x63c3c9885a81b7 0x24d404180750fa2) (w 0x32c06d881f0042 0x195419d804081b7 0x1c343cd8eed0ca6 0xdc0214041852a)))) (q (q (q (w 0x24d4039808310b6 0xb61f0802c81bb 0x1ed434c89f904f5 0x10206fc89d0336) (w 0x211c31089cb0412 0x37406f8895112e 0x32c40f87110bae 0x6e413d404181b6)) (q (w 0x3760cd85690666 0xed46c483e10159 0x162c081886a815b 0x1a043b6856b013a) (w 0x21643c987ce81bf 0x37a070c08300ea 0x37430287d1005a 0x21c11f86090ee6))) (q (q (w 0x175c2e8805f0606 0x1a64340876d0c92 0x1d4039819b0f6a 0xb649a808310b6) (w 0x87c2fd8ca10101 0x1f3c0c785d107c2 0x20c03a80e110b2 0x10406d802d126a)) (q (w 0x1a3a016c81f0196 0x208c066404181ae 0x81417d405f831a 0x21e48487d10086) (w 0x21c0e5862d0141 0x1a64340896d0292 0x223c44c819b0f6a 0x77403d8040810f))))) (q (q (q (q (w 0x244c1488b8f126a 0x1c4438688491422 0x22640cd868112da 0x207c043888f04b2) (w 0x66c4f24041805a 0x89c0ee8066810f 0xc36b87d10152 0x66c011807f00ea)) (q (w 0x1c3404382fd008e 0x223c3da86990e22 0x3c5c42440038082 0x8c49a807f00f6) (w 0x66c3da869904b2 0xb4001820505ea 0x1f5a001c81f111e 0xa011c075006a))) (q (q (w 0xa404d40038a6e 0x1dcc0c281868053 0x20400287fc805b 0x182410d811710aa) (w 0x2844006828d005a 0x20fc42e8913011e 0x1c443bf870d0106 0x1608a86c9120e)) (q (w 0x21e4020cc770059 0x345e08079051a 0x2ac489808f1422 0x1401488991092) (w 0x33ec00185651192 0x1dfc386807f00e6 0x27ec4ac40058e22 0x1bc4002803f0f06)))) (q (q (q (w 0xc38886c90e1a 0xcac17a400599f6 0x1242e785d300be 0x32f2002c003000a) (w 0xa62e980290b12 0x1640f80051269 0x100c5dd83cf1b45 0x1dfc016871f0c12)) (q (w 0x1c44148828d0e1e 0x1fc4f08a11122e 0x1bc44ac4047811e 0x17e50286c90d12) (w 0x22641c880471091 0x24d467d802910d6 0xa600188ff0aca 0x1a44198831916b5))) (q (q (w 0x11e43580b50126 0x1cc03a80d90fa1 0x23fc2e98029126a 0x5bc3fd40298006) (w 0x210c3e283ff0f5a 0x2fb40e0802480cf 0x2212012c5d31882 0x94435889d009e)) (q (w 0x1e667d852719f6 0x11b421b80f511e1 0x298c18283071462 0xf746a985e900a2) (w 0x24d403985d300f2 0x14667d802510d6 0x1fc03d8391008d 0x17c0ba8e32808f)))))) (q (q (q (q (q (w 0x1c402b835700ce 0x1cc03a8051008e 0x149c2e98565126a 0x9443580050052) (w 0x11e00188ff19f6 0x1460018b2711fd 0x26c444f88d310f1 0x1f2a02bccb50d76)) (q (w 0x1f43df83570492 0x15c039807500e2 0x11c02880430032 0xa467d802510d6) (w 0xc47f85d3000a 0x162518003903e 0x232200cc07f0069 0x77465380c5022e))) (q (q (w 0x6440d48b8f0356 0x28441068263015e 0x226436486e313c2 0x174c002893500fe) (w 0x6c33280490ba2 0x42012c00311fe 0x3b447f4011815a 0x6a40c585488053)) (q (w 0xa4007801b015e 0x6e00188ff004a 0x1bc00080d3014d 0x23406640258002) (w 0xc643e5403580c6 0x62405f40238046 0x34c005828515e2 0x23ec052819c808f)))) (q (q (q (w 0x27c004816f00c2 0x8e03f80228013 0x201c0118009008d 0x24d4039889f05c2) (w 0x221401a80f10e2e 0x1b240128955009a 0x6c01480051132 0x2302002c00311fe)) (q (w 0x72c04080b70afe 0x3864142819103fa 0x1b243718a11041a 0xbc03680e9023e) (w 0x23fc00284a31132 0x23fc007801b0006 0x1601f85268007 0x2782004c003019d))) (q (q (w 0x278444c401b8526 0x337c14981d88047 0x332012c7e91036 0x7ba017c02103a6) (w 0x66c468403593c2 0x204c4258847109e 0xd62b980350fc2 0x211c01fc03b0d91)) (q (w 0x11e00180cf1026 0x3dfc2a7808b0109 0xc0148561093e 0x1242b980c88093) (w 0xcc00180cf1132 0x89433d403391fe 0x2c4018806912d2 0x15847bf854b0c1e))))) (q (q (q (q (w 0xcc00188ff0052 0xcc4358029006a 0x23fa018c003019e 0x8a007c031001e) (w 0x359a011c7ed0526 0xc32f86630852 0x33c011881e8063 0x304011c8490006)) (q (w 0xeac458857c8067 0x2efc190815f06c2 0x344202805d0122 0x400180cf06b6) (w 0x8c2b080a3007a 0xcc00788ff0006 0xd601980468047 0x6c01ec03f0fd5))) (q (q (w 0x654653401b8006 0x1fc03d829d05be 0x278450883190dc6 0x209c36489350546) (w 0x6c3ee881d1032 0x226400180cf041a 0x8c019800f006a 0x38400b87ce8037)) (q (w 0xc49a803b152a 0x2cc26086c9120e 0x8e2e880030ac2 0xc05984c1002d) (w 0x3c43e087930ac2 0x174400180cf0046 0x5e47f80330036 0x35200dc0030079)))) (q (q (q (w 0xc435801b0526 0xcc01a8017103e 0x35200bc003019e 0x6e435881f0006) (w 0x20644128c6d104d 0xdc13d80250fba 0x2ba449a807303f2 0x1b2437889e1041e)) (q (w 0x158402d8003019e 0xcc4248573001e 0xc47f80cf002e 0x5c42485730036) (w 0xfa007c003019e 0x6e44780178006 0x3c4aa881f0052 0x1c9409383ac801f))) (q (q (w 0x232418c8935078a 0x214442188eb15ae 0xb2011c8451096 0xfec23a846f0e46) (w 0x154148828d0efe 0x8344f08a110e22 0xa5471a40258aca 0x3c001806a8053)) (q (w 0xc20080128067 0x2ec05c4035812a 0xbca01bc00f0006 0x94449403d92fa) (w 0x1dc0fc87af0132 0x1b2449a870d00fe 0xdc43581e70e22 0x221401986490006))))))))) (q (q (q (q (q (w 0x201c460801e806f 0x30401b401f913e 0x29dc01688a4806f 0x7e4396871f0f5e) (w 0x1fc04e80770626 0xa3402280c70efe 0x24d423a846f0522 0x35446487110d92)) (q (w 0x192400181e700ca 0x2540a085650962 0xd443588850066 0x212400d80c1006e) (w 0x59c0138d50805b 0x1c0028a6d077a 0x1600780030b3e 0x12a013c02d103d))) (q (q (w 0x3c2f08adb0712 0x71c2a0402d8006 0x3c05d8ac91a2a 0xcc011886a8067) (w 0x2114421885109ba 0x2ec47f4023804e 0x944314033801e 0x21e201ac1e7114a)) (q (w 0xd416f81870436 0x1fc03b81f90f5e 0x24d4148828d132a 0x21ac06a89170d92) (w 0xb432480030066 0x9c0168023110a 0x84619818e8047 0xc2cf80071efe)))) (q (q (q (w 0x212400f8884800f 0x341200fc023000e 0x1d6403980750022 0x7c0028711126a) (w 0x9c011859f000e 0x162002c81f0036 0x213c0618003012e 0x25c0e24007908a)) (q (w 0x940df40118006 0x35402781e71426 0x46001801110d6 0x44443808f1115) (w 0x1044644007800e 0x3443f828d00fe 0x159404789e1126a 0x1c443bf870d034e))) (q (q (w 0x207c00388491132 0x272a003c0c1000a 0x24d4430838f12b2 0x21243da869903ce) (w 0x46029894c801b 0x2974005401f8466 0x7c41f8001172a 0xd6c00788470336)) (q (w 0xa44bf400b8006 0x17fa008c0830022 0x162c5de80130cea 0x25ec6828115040a) (w 0x21844bf8283007a 0x127c008838f03ca 0x1014119854f0c3e 0x2c0e285610006))))) (q (q (q (q (w 0x158400180d1080a 0x242005c007000a 0x101400580010286 0x1584007800306b6) (w 0x5c44a4001800e 0x5c441400b809e 0x1c000886b0016 0x2252000c81f000a)) (q (w 0x5c06a800b852a 0x21ac40f80031092 0x1584001800100b6 0xba000c005000e) (w 0x460e2889d052a 0xc008801d0155 0x2a008c7110e1a 0x4443580d50076))) (q (q (w 0x1c00188490d92 0x1e40f8001000a 0x227414a82011395 0x143da86991092) (w 0x48c00c8a708017 0x209441388191192 0x1c364800b1026 0x600480050002)) (q (w 0x5401884f10741 0x129400189351a0a 0x16000800f03da 0x3c00181750071) (w 0x86c0c340078002 0x1d4148828d0f96 0x22440f8ae9132a 0x76c1ea88af122e)))) (q (q (q (w 0x21240038033031e 0x12940848afb000a 0x160018001001e 0x207a003ce3305cd) (w 0x124c05e8005001a 0x32005c001001e 0x14000800f11f6 0x2c4358007103e)) (q (w 0x6004881f0036 0x2002c00f1816 0x26b447b40078086 0x29fc03f8d0500ee) (w 0x1b24435808900ea 0x25540bb80050056 0xc0008007001e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h11 h16 h31 h53 h55 h59 h61 h64 h79 h87 h92 h94 h95 h117 h123 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u23 := (R (R (R Z4029 u53 53) u87 87) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3951,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2077,Z2912⟩,⟨⟨(R u15 Z318 15),Z4132,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1388 u92 92) u95 95),Z2240,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z596,(R u98 Z1736 98),Z2367,Z3595⟩,⟨(R Z827 u79 79),(R u98 Z1938 98),(R Z2641 u123 123),Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1225,(R Z2115 u97 97),Z2966⟩,⟨⟨Z397,Z4162,Z397,Z397⟩,Z1410,Z2266,Z3341⟩,⟨(R u15 Z630 15),Z1790,(R u63 Z2394 63),Z3637⟩,⟨Z951,Z1987,Z2679,Z3863⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4068,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1254,(R u98 Z2157 98),(R Z3013 u114 114)⟩,⟨(R u65 Z441 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2306,Z3465⟩,⟨Z671,(R u98 Z1826 98),(R (R Z2459 u16 16) u64 64),Z3716⟩,⟨(R u82 Z1000 82),Z2020,(R (R Z2778 u50 50) u53 53),Z3901⟩⟩,⟨⟨⟨Z275,Z4112,Z275,Z275⟩,(R u18 Z1297 18),(R Z2217 u123 123),(R (R Z3121 u92 92) u123 123)⟩,⟨Z546,Z1516,Z2339,Z3542⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31),Z1880,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3762⟩,⟨(R u18 Z1087 18),Z2047,(R (R Z2881 u55 55) u64 64),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3957,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1187 23),(R Z2089 u33 33),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4138,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2250,Z3318⟩,⟨Z606,Z1751,Z2371,Z3603⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R Z2646 u123 123),Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1229 u87 87),(R u34 Z2122 34),Z2978⟩,⟨⟨Z402,Z4166,Z402,Z402⟩,Z1414,Z2270,Z3417⟩,⟨(R u15 Z634 15),(R Z1795 u97 97),(R u63 (R u15 Z2402 15) 63),Z3644⟩,⟨(R (R Z966 u81 81) u87 87),Z2005,Z2690,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4074 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1268,(R u98 Z2163 98),Z3071⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2320,Z3491⟩,⟨Z699,(R u98 Z1836 98),Z2466,Z3729⟩,⟨(R Z1021 u92 92),Z2028,Z2799,Z3907⟩⟩,⟨⟨⟨Z282,Z4118,Z282,Z282⟩,(R u18 Z1305 18),(R Z2221 u123 123),Z3196⟩,⟨Z558,Z1525,Z2344,Z3560⟩,⟨Z815,(R (R Z1901 u97 97) u117 117),(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u82 Z1103 82),Z2054,Z2888,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,Z2096,Z2948⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,Z1399,Z2255,Z3324⟩,⟨(R Z616 u92 92),(R Z1768 u33 33),Z2377,Z3616⟩,⟨Z917,Z1958,Z2655,Z3837⟩⟩,⟨⟨⟨Z173,Z4056,Z173,Z173⟩,(R Z1233 u87 87),(R u34 Z2134 34),Z2994⟩,⟨Z406,Z1453,Z2276,Z3439⟩,⟨Z652,(R u34 Z1801 34),(R u127 Z2420 127),Z3680⟩,⟨(R u18 Z981 18),Z2009,(R Z2695 u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1280,(R (R Z2195 u11 11) u59 59),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z484 u2 2),Z1504,(R Z2326 u125 125),Z3498⟩,⟨Z710,(R u98 Z1840 98),Z2479,Z3739⟩,⟨(R (R Z1048 u17 17) u53 53),Z2039,(R u127 Z2840 127),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4122,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1334 82),Z2226,(R (R Z3200 u61 61) u64 64)⟩,⟨(R Z563 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2357,Z3579⟩,⟨Z819,(R u34 Z1910 34),Z2623,Z3794⟩,⟨(R u82 Z1115 82),Z2058,Z2898,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1202,Z2109,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z388,(R (R Z4158 u53 53) u117 117),Z388,Z388⟩,Z1403,Z2259,Z3333⟩,⟨(R u15 Z620 15),Z1779,(R u63 Z2385 63),Z3620⟩,⟨(R u23 Z934 23),(R Z1982 u55 55),(R Z2670 u50 50),Z3854⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,Z1242,(R u98 Z2148 98),Z3003⟩,⟨(R u1 Z424 1),(R (R Z1471 u31 31) u61 61),(R Z2297 u61 61),Z3460⟩,⟨Z664,(R u34 Z1812 34),Z2435,Z3689⟩,⟨(R u18 Z985 18),Z2014,Z2753,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1288,Z2203,Z3111⟩,⟨(R Z509 u66 66),Z1512,Z2330,Z3525⟩,⟨(R Z721 u94 94),Z1854,(R Z2485 u128 128),Z3758⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),Z2043,Z2872,Z3917⟩⟩,⟨⟨⟨(R u23 Z310 23),(R (R Z4128 u53 53) u117 117),(R u23 Z310 23),(R u23 Z310 23)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2230,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R (R Z590 u11 11) u16 16),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2362,Z3586⟩,⟨Z823,(R u34 Z1923 34),Z2632,Z3816⟩,⟨(R u23 Z1135 23),Z2064,(R Z2907 u128 128),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3952,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2080,Z2922⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z4135,(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2242,(R u127 Z3260 127)⟩,⟨Z598,(R u98 Z1739 98),Z2368,Z3596⟩,⟨(R Z828 u79 79),(R u98 Z1942 98),(R Z2642 u123 123),Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1226,(R Z2116 u97 97),Z2968⟩,⟨⟨Z399,Z4163,Z399,Z399⟩,Z1411,Z2267,Z3355⟩,⟨(R u15 Z631 15),Z1791,(R u63 (R u15 Z2398 15) 63),Z3639⟩,⟨Z952,Z1990,Z2680,Z3864⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,(R Z1260 u17 17),(R u98 Z2158 98),(R Z3015 u114 114)⟩,⟨(R u65 Z443 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2307,Z3467⟩,⟨Z681,(R u98 Z1827 98),(R (R Z2460 u16 16) u64 64),Z3719⟩,⟨(R u82 Z1008 82),Z2021,Z2793,Z3902⟩⟩,⟨⟨⟨Z276,Z4113,Z276,Z276⟩,(R u18 Z1299 18),Z2218,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z547,Z1519,Z2341,Z3543⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1882,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3763⟩,⟨(R u18 Z1089 18),Z2051,(R (R Z2883 u55 55) u64 64),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3958,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u23 Z1190 23),Z2091,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4139,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R (R Z1393 u95 95) u123 123),Z2252,Z3319⟩,⟨(R Z612 u92 92),Z1754,Z2374,Z3613⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),Z2647,Z3832⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R Z1230 u87 87),(R u34 Z2125 34),(R Z2990 u50 50)⟩,⟨⟨Z403,Z4167,Z403,Z403⟩,Z1418,Z2271,Z3432⟩,⟨Z643,(R Z1796 u97 97),(R u127 Z2411 127),Z3649⟩,⟨Z970,Z2006,Z2691,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4075,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1273,Z2170,Z3085⟩,⟨(R u65 Z450 65),Z1501,(R Z2323 u125 125),Z3493⟩,⟨Z701,(R u98 Z1837 98),Z2470,Z3733⟩,⟨Z1023,Z2029,(R (R Z2802 u114 114) u117 117),Z3908⟩⟩,⟨⟨⟨Z287,(R (R Z4119 u53 53) u117 117),Z287,Z287⟩,(R u18 Z1306 18),(R Z2222 u123 123),Z3197⟩,⟨(R Z559 u79 79),Z1606,Z2345,Z3572⟩,⟨Z816,(R (R Z1903 u97 97) u117 117),(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨(R u82 Z1108 82),Z2055,Z2889,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1197,Z2102,Z2958⟩,⟨⟨(R Z377 u16 16),Z4155,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1400,Z2256,Z3325⟩,⟨(R Z617 u92 92),(R Z1769 u33 33),Z2380,Z3617⟩,⟨(R u23 Z922 23),Z1965,Z2656,Z3841⟩⟩,⟨⟨⟨Z174,Z4059,Z174,Z174⟩,Z1235,(R u34 Z2135 34),Z2995⟩,⟨(R u1 Z411 1),Z1455,Z2281,Z3445⟩,⟨Z653,(R u34 Z1802 34),(R u127 Z2422 127),Z3684⟩,⟨(R u18 Z982 18),Z2010,(R Z2696 u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1282 u81 81),(R (R Z2196 u11 11) u59 59),(R (R Z3093 u59 59) u64 64)⟩,⟨Z486,Z1506,(R Z2327 u125 125),Z3505⟩,⟨(R Z718 u94 94),(R u98 Z1841 98),(R Z2482 u128 128),Z3741⟩,⟨Z1057,Z2040,(R u127 Z2849 127),Z3914⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,(R (R Z1337 u92 92) u94 94),Z2227,(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z564 u79 79),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2358,Z3581⟩,⟨Z820,(R u34 Z1916 34),Z2626,Z3799⟩,⟨(R u82 Z1121 82),Z2059,Z2901,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,(R Z2111 u97 97),(R Z2962 u123 123)⟩,⟨⟨Z393,(R (R Z4159 u53 53) u117 117),Z393,Z393⟩,Z1404,Z2261,Z3335⟩,⟨(R u15 Z621 15),Z1780,(R u63 Z2388 63),Z3632⟩,⟨(R u23 Z935 23),(R Z1983 u55 55),(R Z2671 u50 50),Z3858⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1247,(R u98 Z2151 98),Z3004⟩,⟨(R u1 Z426 1),(R (R Z1473 u31 31) u61 61),(R Z2299 u61 61),Z3462⟩,⟨(R Z665 u79 79),(R u34 Z1813 34),Z2446,Z3690⟩,⟨(R u18 Z986 18),Z2016,Z2767,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4109 u53 53) u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1290 18),Z2205,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z510 u66 66),Z1513,Z2331,Z3536⟩,⟨(R Z722 u94 94),Z1867,(R Z2486 u128 128),Z3759⟩,⟨Z1076,Z2044,Z2875,Z3918⟩⟩,⟨⟨⟨(R u23 (R u15 Z314 15) 23),Z4129,(R u23 (R u15 Z314 15) 23),(R u23 (R u15 Z314 15) 23)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2231,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z592,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2363,Z3587⟩,⟨(R Z824 u79 79),(R u98 Z1932 98),Z2633,Z3817⟩,⟨(R u23 Z1141 23),Z2065,(R Z2909 u128 128),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2083,Z2932⟩,⟨⟨Z330,(R (R Z4136 u53 53) u117 117),Z330,Z330⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2243,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z600,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2369,Z3601⟩,⟨(R u18 Z890 18),(R u98 Z1943 98),(R Z2644 u123 123),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1227,Z2117,Z2969⟩,⟨⟨Z400,Z4164,Z400,Z400⟩,Z1412,Z2268,Z3395⟩,⟨(R u15 Z632 15),Z1792,(R u63 Z2399 63),Z3641⟩,⟨Z963,Z1996,Z2681,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1262,(R u98 Z2160 98),(R Z3016 u114 114)⟩,⟨(R u65 Z446 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2309,Z3488⟩,⟨(R Z694 u16 16),(R u98 Z1828 98),Z2463,Z3722⟩,⟨(R u82 Z1009 82),Z2025,Z2794,Z3903⟩⟩,⟨⟨⟨Z277,Z4114,Z277,Z277⟩,(R u18 Z1302 18),(R Z2219 u123 123),Z3177⟩,⟨Z548,Z1520,Z2342,Z3553⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31),Z1887,Z2594,Z3764⟩,⟨(R u18 Z1093 18),Z2052,(R (R Z2884 u55 55) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u23 Z1191 23),Z2093,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4140,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,Z1395,Z2253,Z3320⟩,⟨(R Z614 u92 92),Z1763,Z2375,Z3614⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z2652,Z3833⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4054,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1231 u87 87),(R u34 Z2126 34),(R Z2991 u50 50)⟩,⟨Z404,Z1420,Z2273,Z3434⟩,⟨Z650,Z1799,(R u127 Z2414 127),Z3651⟩,⟨(R u18 Z971 18),Z2007,Z2692,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4076,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1274,(R Z2191 u59 59),Z3087⟩,⟨(R u65 Z452 65),Z1502,Z2324,Z3495⟩,⟨Z702,(R u98 Z1838 98),Z2474,Z3735⟩,⟨(R u23 Z1025 23),Z2031,(R (R Z2804 u114 114) u117 117),Z3909⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,(R u82 Z1322 82),Z2223,(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z560 u79 79),Z1617,Z2354,Z3575⟩,⟨Z817,Z1905,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R u82 Z1109 82),Z2056,Z2892,(R (R Z3935 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4038,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1199,Z2103,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z378 u16 16),Z4156,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1401,Z2257,Z3327⟩,⟨Z618,Z1777,Z2381,Z3618⟩,⟨(R u23 Z924 23),Z1971,Z2664,Z3848⟩⟩,⟨⟨⟨Z175,(R (R Z4060 u53 53) u117 117),Z175,Z175⟩,Z1236,(R u34 Z2137 34),Z2997⟩,⟨(R u1 Z414 1),Z1464,Z2283,Z3449⟩,⟨Z654,(R u34 Z1810 34),(R u127 Z2425 127),Z3686⟩,⟨(R u18 Z983 18),Z2011,(R Z2697 u114 114),Z3883⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1285 u81 81),Z2198,(R (R Z3094 u59 59) u64 64)⟩,⟨Z497,Z1508,(R Z2328 u125 125),Z3517⟩,⟨Z719,Z1850,Z2483,Z3745⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),Z2041,(R (R Z2855 u87 87) u117 117),Z3915⟩⟩,⟨⟨⟨(R u23 (R u15 Z308 15) 23),Z4124,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,Z1341,Z2228,Z3220⟩,⟨Z565,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2359,Z3582⟩,⟨Z821,(R u34 Z1917 34),Z2627,Z3800⟩,⟨(R Z1126 u94 94),Z2060,Z2904,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R Z2112 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z394,(R (R Z4160 u53 53) u117 117),Z394,Z394⟩,Z1406,Z2262,Z3337⟩,⟨(R u15 Z622 15),Z1781,(R u63 Z2390 63),Z3633⟩,⟨(R u23 Z936 23),(R Z1984 u55 55),(R Z2673 u50 50),Z3860⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4064,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1248,(R u98 Z2152 98),Z3007⟩,⟨(R u65 Z437 65),Z1490,(R Z2300 u61 61),Z3463⟩,⟨(R Z666 u79 79),(R u34 Z1814 34),(R Z2456 u64 64),Z3704⟩,⟨(R u82 Z997 82),Z2017,Z2768,Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1293 18),Z2211,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z541,Z1514,Z2332,Z3539⟩,⟨(R Z723 u94 94),(R (R Z1875 u33 33) u53 53),(R Z2487 u128 128),Z3760⟩,⟨(R u18 Z1081 18),Z2045,Z2878,Z3923⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4130,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2233,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z593,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2364,Z3589⟩,⟨(R Z825 u79 79),(R u98 Z1936 98),Z2636,Z3823⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2067,(R Z2910 u128 128),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3956 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1184 23),(R Z2086 u33 33),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z333,Z4137,Z333,Z333⟩,(R (R Z1391 u92 92) u123 123),Z2247,Z3317⟩,⟨Z604,Z1746,Z2370,Z3602⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1944 98),(R Z2645 u123 123),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,(R u34 Z2119 34),Z2977⟩,⟨⟨Z401,Z4165,Z401,Z401⟩,Z1413,Z2269,Z3412⟩,⟨(R u15 Z633 15),(R Z1794 u97 97),(R u63 (R u15 Z2401 15) 63),Z3642⟩,⟨(R (R Z964 u81 81) u87 87),Z2003,Z2682,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4073,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1265,(R u98 Z2161 98),(R Z3017 u114 114)⟩,⟨(R u65 Z447 65),(R (R Z1498 u94 94) u125 125),Z2311,Z3489⟩,⟨Z698,(R u98 Z1829 98),Z2465,Z3726⟩,⟨(R u82 Z1012 82),Z2026,Z2795,Z3906⟩⟩,⟨⟨⟨Z281,Z4115,Z281,Z281⟩,(R u18 Z1303 18),(R Z2220 u123 123),Z3195⟩,⟨Z554,Z1522,Z2343,Z3559⟩,⟨Z814,Z1893,Z2598,Z3765⟩,⟨(R u18 Z1094 18),Z2053,Z2886,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3960,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1192 23),Z2094,Z2947⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4153 u53 53) u117 117),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,Z1397,Z2254,Z3321⟩,⟨(R Z615 u92 92),Z1764,Z2376,Z3615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1955,Z2654,Z3835⟩⟩,⟨⟨⟨Z172,Z4055,Z172,Z172⟩,(R Z1232 u87 87),(R u34 Z2128 34),Z2992⟩,⟨Z405,Z1447,Z2275,Z3437⟩,⟨Z651,(R u34 Z1800 34),(R u127 Z2416 127),Z3670⟩,⟨(R u18 Z972 18),Z2008,Z2693,Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1277,(R (R Z2193 u11 11) u59 59),Z3091⟩,⟨Z459,Z1503,(R Z2325 u125 125),Z3496⟩,⟨Z704,(R u98 Z1839 98),Z2476,Z3737⟩,⟨(R u23 Z1037 23),Z2034,(R u127 Z2837 127),Z3912⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4121,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1323 82),Z2224,(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z561 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2356,Z3578⟩,⟨Z818,(R u34 Z1906 34),Z2621,Z3793⟩,⟨(R u82 Z1114 82),Z2057,Z2897,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4039,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1200,Z2106,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z387,Z4157,Z387,Z387⟩,Z1402,Z2258,Z3328⟩,⟨(R u15 Z619 15),Z1778,Z2382,Z3619⟩,⟨Z926,(R Z1979 u55 55),Z2665,Z3849⟩⟩,⟨⟨⟨Z176,Z4061,Z176,Z176⟩,Z1239,(R u98 Z2145 98),Z2998⟩,⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),Z2285,Z3452⟩,⟨Z663,(R u34 Z1811 34),(R Z2430 u79 79),Z3688⟩,⟨(R u18 Z984 18),Z2013,(R Z2699 u114 114),Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1286 u81 81),Z2200,(R (R Z3096 u59 59) u64 64)⟩,⟨Z498,Z1510,Z2329,Z3521⟩,⟨(R Z720 u94 94),Z1852,(R Z2484 u128 128),Z3756⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2042,Z2859,Z3916⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4127,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1363 u31 31) u59 59),Z2229,(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z588 u11 11) u16 16),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2361,Z3585⟩,⟨Z822,(R u34 Z1922 34),Z2630,Z3813⟩,⟨(R u23 Z1132 23),Z2063,(R Z2906 u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4045 u53 53) u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1224,(R Z2114 u97 97),Z2965⟩,⟨⟨Z396,(R (R Z4161 u53 53) u117 117),Z396,Z396⟩,Z1407,Z2265,Z3339⟩,⟨Z628,Z1789,(R u63 (R u15 Z2392 15) 63),Z3635⟩,⟨(R Z941 u17 17),Z1985,Z2678,Z3861⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4067,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1251,(R u98 Z2154 98),Z3010⟩,⟨(R u65 Z440 65),(R (R Z1494 u94 94) u95 95),(R Z2302 u61 61),Z3464⟩,⟨(R Z670 u79 79),(R u34 Z1815 34),(R (R Z2458 u16 16) u64 64),Z3706⟩,⟨(R u82 Z999 82),Z2019,(R (R Z2776 u50 50) u53 53),Z3896⟩⟩,⟨⟨⟨Z244,Z4111,Z244,Z244⟩,(R u18 Z1296 18),Z2214,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z542,Z1515,Z2333,Z3540⟩,⟨(R (R (R u15 (R Z745 u11 11) 15) u16 16) u31 31),(R (R Z1877 u33 33) u53 53),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3761⟩,⟨(R u18 Z1083 18),Z2046,(R (R Z2880 u55 55) u64 64),Z3924⟩⟩,⟨⟨⟨(R u23 (R u15 Z317 15) 23),Z4131,(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,Z1381,Z2235,(R (R Z3229 u94 94) u128 128)⟩,⟨Z595,(R u98 Z1735 98),Z2365,Z3591⟩,⟨(R Z826 u79 79),(R u98 Z1937 98),Z2639,Z3826⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2076,(R Z2911 u128 128),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
