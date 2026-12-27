import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2087246 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 48934106603545) (lf 3178789)) (node (lf 95667109314694) (lf 136351858475160) (lf 12987084341976316444752) (lf 3473751)) (node (lf 119307280490633) (lf 126458200129735) (lf 1062978719843958954) (lf 3416479)) (node (lf 319523) (lf 7584096337) (lf 138555110105330) (lf 524323))) (node (node (node (lf 13355835527) (lf 16107044954) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 123709622509721) (lf 3522863)) (node (lf 3422773267) (lf 103366643761306) (lf 893029) (lf 3514795)) (node (lf 6107127819) (lf 15638077641) (lf 138554371817676) (lf 9664200720)) (node (lf 100617059360903) (lf 63228026200147) (lf 136905574121688) (lf 123156980039726))) (node (node (node (lf 2885902347) (lf 16912449637) (lf 2885902347) (lf 2885902347)) (lf 7852171315) (lf 51133398212635) (lf 3473723)) (node (lf 116558434312338) (lf 139100906021021) (lf 66528037642343) (lf 3391851)) (node (lf 103914386186381) (lf 15705137290) (lf 1085497268139327664) (lf 102264782405656)) (node (lf 32438747504683) (lf 7852466261) (lf 139104597409980) (lf 128655075131446))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 139103322218709) (lf 3342663)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 16712016073) (lf 3506547)) (node (lf 157231907782670) (lf 15906611405) (lf 133605831098546) (lf 102265050841116)) (node (lf 3288703019) (lf 1540279456911474758) (lf 3227907) (lf 548928)))) (node (node (node (node (lf 9799024774) (lf 123159664394326) (lf 9799024774) (lf 9799024774)) (lf 62126769446959) (lf 66526426882121) (lf 3309861)) (node (lf 97316511015053) (lf 33539064422427) (lf 123709823844560) (lf 3359067)) (node (lf 972861642219094152) (lf 1646665) (lf 62129722712141) (lf 3383707)) (node (lf 1315106070263595042) (lf 132506252353741) (lf 2039929) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 15033213024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878470707) (lf 136904298930389) (lf 3277107)) (node (lf 10403094675) (lf 35738222026797) (lf 57731273482279) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 15638012041) (lf 62129454063665) (lf 123154966773776)) (node (lf 1450151) (lf 63228026183699) (lf 2072701) (lf 131953073193006))) (node (node (node (lf 11476770955) (lf 136354877866086) (lf 11476770955) (lf 11476770955)) (lf 1499191) (lf 1558296054712582170) (lf 3350935)) (node (lf 5838675991) (lf 35738222010417) (lf 13282160193960349040712) (lf 3244397)) (node (lf 121508719730837) (lf 7315497035) (lf 64329148424243) (lf 10201284632)) (node (lf 58827026554891) (lf 16443416787) (lf 8658067577) (lf 138550679928886))) (node (node (lf 139279) (lf 1515577) (lf 139103322218653) (lf 3359055)) (node (lf 963853893275631750) (lf 14228750536) (lf 59930564976683) (lf 3342709)) (node (lf 794653) (lf 5436432455) (lf 66528306159669) (lf 10469720092)) (node (lf 7315267629) (lf 14564384979) (lf 3449251) (lf 827456)))) (node (node (node (node (lf 4764852231) (lf 131955757547606) (lf 4764852231) (lf 4764852231)) (lf 11215908654132681342992) (lf 66526963769417) (lf 3244331)) (node (lf 936828446616682632) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 972878684850651272) (lf 5973352521) (lf 68727060930605) (lf 3506559)) (node (lf 56628003266567) (lf 123709085524113) (lf 66527500640313) (lf 16643981347))) (node (node (node (lf 10268844169) (lf 133055940280416) (lf 10268844169) (lf 10268844169)) (lf 102816619585683) (lf 123709622395033) (lf 3424567)) (node (lf 12013723795) (lf 68723570860077) (lf 1612345298024710182) (lf 3457383)) (node (lf 102265051635858) (lf 7181279307) (lf 13577380161131920359472) (lf 131951059927056)) (node (lf 1515697) (lf 133605092909203) (lf 14020102025498824900700) (lf 102266795671606))) (node (node (node (lf 13624270987) (lf 136355146301546) (lf 13624270987) (lf 13624270987)) (lf 30239992635415) (lf 53332555817037) (lf 3547567)) (node (lf 5838659603) (lf 4362543153) (lf 132506789404873) (lf 3441009)) (node (lf 990895282651873428) (lf 100344827939109294114947084) (lf 1666395090623021106) (lf 128653061865496)) (node (lf 90068884532266470469812234) (lf 16443482325) (lf 8658034801) (lf 123157785346106))) (node (node (lf 3154239495) (lf 66524279136281) (lf 1008927826794610844) (lf 3490127)) (node (lf 1253401) (lf 56630687899719) (lf 1630362445917274154) (lf 3424633)) (node (lf 532497) (lf 183623811153934) (lf 68727597867061) (lf 128653330300956)) (node (lf 1360113478899417126) (lf 14564384919) (lf 3383707) (lf 16241279040)))) (node (node (node (node (lf 10134560903) (lf 15033172058) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 136903762043093) (lf 3408175)) (node (lf 1204243) (lf 103916399583387) (lf 16242229475) (lf 3318163)) (node (lf 50031738724379) (lf 14564270279) (lf 132507057873101) (lf 9663963152)) (node (lf 15503581351) (lf 1080978823225868432) (lf 13872528070709319761976) (lf 11677466670))) (node (node (node (lf 900803498022609030) (lf 15704342629) (lf 900803498022609030) (lf 900803498022609030)) (lf 102266796662930) (lf 8265118743802991411352) (lf 3211577)) (node (lf 14161436819) (lf 68723839311901) (lf 1044962122311188646) (lf 3260777)) (node (lf 6241624093) (lf 58829979607051) (lf 132506990739664) (lf 85772107743256)) (node (lf 1908921) (lf 5973385299) (lf 139104664527069) (lf 12214550582))) (node (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146124410372118) (lf 68725718605901) (lf 3260741)) (node (lf 100615582834835) (lf 614467) (lf 15638257865) (lf 3359091)) (node (lf 221207) (lf 13758980237) (lf 133605898215603) (lf 138548666662936)) (node (lf 129205167022219) (lf 1761367) (lf 8657969217) (lf 131953878499386))) (node (node (lf 96216999387271) (lf 12416639129) (lf 1843415) (lf 3342675)) (node (lf 84122774184073) (lf 98531217821732469624815622) (lf 130307900137643) (lf 3187075)) (node (lf 6509764625) (lf 6510223437) (lf 139104933028083) (lf 138548935098396)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3473695) (lf 737347))))) (node (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 53332287348809) (lf 3195173)) (node (lf 1187857) (lf 1531963) (lf 15101305049) (lf 3490135)) (node (lf 119309428007061) (lf 117661167575174) (lf 129207784521898) (lf 3473789)) (node (lf 352291) (lf 6510223377) (lf 136355885498580) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 16241279066) (lf 11208417415) (lf 11208417415)) (lf 63225610018867) (lf 136903762043081) (lf 3178801)) (node (lf 5570256915) (lf 102816283967642) (lf 958565) (lf 3162467)) (node (lf 6107389979) (lf 14027399305) (lf 138554573168844) (lf 9664225296)) (node (lf 127005875364007) (lf 63228026216531) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 5033385995) (lf 128658296356966) (lf 5033385995) (lf 5033385995)) (lf 4094107701) (lf 50033349713947) (lf 3506491)) (node (lf 116558702747794) (lf 12685099164) (lf 62129454243913) (lf 3441003)) (node (lf 121506572230797) (lf 1679437) (lf 1990771) (lf 10201071640)) (node (lf 58827831877675) (lf 7852499029) (lf 139104597278908) (lf 131953610063926))) (node (node (lf 112159850864778) (lf 828762948696850582) (lf 123709890928797) (lf 3293515)) (node (lf 118209782145171) (lf 1679561) (lf 1117024664621465800) (lf 3178869)) (node (lf 237593) (lf 14832738445) (lf 2007157) (lf 10469507100)) (node (lf 4094009387) (lf 1540279456911474710) (lf 3293443) (lf 14362001472)))) (node (node (node (node (lf 1105927) (lf 14362124374) (lf 1105927) (lf 1105927)) (lf 62125695688721) (lf 48934106505241) (lf 3326245)) (node (lf 114908697059465) (lf 32439015923739) (lf 1859683) (lf 3391835)) (node (lf 972878684850667668) (lf 5436416071) (lf 62129722712109) (lf 3408255)) (node (lf 1368103) (lf 123709085556881) (lf 66528306077785) (lf 15704342563))) (node (node (node (lf 84122371432583) (lf 126458870415456) (lf 84122371432583) (lf 84122371432583)) (lf 63225878437907) (lf 123709622493337) (lf 3309875)) (node (lf 12013707411) (lf 35738222026781) (lf 1612345848116297798) (lf 3359079)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 13577380161132188991568) (lf 9664503824)) (node (lf 1515687) (lf 102157552558725185994768402) (lf 68727329366109) (lf 133052584837166))) (node (node (node (lf 13624254603) (lf 138553901154406) (lf 13624254603) (lf 13624254603)) (lf 31339772796967) (lf 1558295504352788506) (lf 3375425)) (node (lf 47830433718279) (lf 4362575929) (lf 13282196222757368004680) (lf 3285391)) (node (lf 121508719730829) (lf 6241787981) (lf 1666395641519816786) (lf 123155503644696)) (node (lf 58827831861259) (lf 14295916693) (lf 8658067569) (lf 12482773050))) (node (node (lf 3154255887) (lf 35737953558581) (lf 139103053717661) (lf 3408207)) (node (lf 963870386017198226) (lf 1630279) (lf 58830516477995) (lf 3252619)) (node (lf 204817) (lf 5436432399) (lf 68727329415253) (lf 123155772080156)) (node (lf 1433647) (lf 119311441748167) (lf 3482023) (lf 15435874368)))) (node (node (node (node (lf 2617434119) (lf 133055269191766) (lf 2617434119) (lf 2617434119)) (lf 11216124835161333661712) (lf 66526963769369) (lf 3309867)) (node (lf 936845489248256140) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 1269787) (lf 7047094345) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 10846928735012479320070) (lf 132505178546321) (lf 13872528070710125199448) (lf 16912449571))) (node (node (node (lf 110511187435657) (lf 136354475212896) (lf 110511187435657) (lf 110511187435657)) (lf 133603213631667) (lf 136904298930329) (lf 3473719)) (node (lf 14161207443) (lf 68723570860061) (lf 128108608643239) (lf 3506535)) (node (lf 102265051635850) (lf 7181393995) (lf 132507057856721) (lf 133050571571216)) (node (lf 1450121) (lf 117661972979858) (lf 14020102025498824900668) (lf 12214337590))) (node (node (node (lf 11476885643) (lf 138554169589866) (lf 11476885643) (lf 11476885643)) (lf 1396146674501828646) (lf 68725987057755) (lf 3178821)) (node (lf 3691175943) (lf 8657575993) (lf 16175145191) (lf 3457393)) (node (lf 990895282651873420) (lf 14027432139) (lf 134706483716307) (lf 131951596797976)) (node (lf 102816082649227) (lf 14832803989) (lf 8658034785) (lf 12483076154))) (node (node (lf 122887) (lf 66524816023605) (lf 1135030266232471708) (lf 3539279)) (node (lf 3825410071) (lf 6912925767) (lf 1630361895557480490) (lf 3449251)) (node (lf 794641) (lf 183623811121166) (lf 112434528969722038816768052) (lf 131951865233436)) (node (lf 1360113478899417102) (lf 14430134471) (lf 3244301) (lf 16643981376)))) (node (node (node (node (lf 13355786375) (lf 827482) (lf 13355786375) (lf 13355786375)) (lf 16174686353) (lf 119311441764505) (lf 3440943)) (node (lf 1812127763) (lf 102816351084699) (lf 16242262243) (lf 3375457)) (node (lf 3959644179) (lf 15638012103) (lf 139104127639757) (lf 95667175669776)) (node (lf 12282290311) (lf 1728595) (lf 136905641238745) (lf 11677491246))) (node (node (node (lf 1138699) (lf 16107044965) (lf 1138699) (lf 1138699)) (lf 133053122240658) (lf 9150562459341049888920) (lf 3359035)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 127558852591782) (lf 3309929)) (node (lf 86322065875085) (lf 99740291233316286277107722) (lf 132506990739632) (lf 10200834072)) (node (lf 1908873) (lf 6241820755) (lf 139104664527037) (lf 123157516910646))) (node (node (node (lf 9887652997286160605194) (lf 136355683172466) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 101717107957911) (lf 68725718605853) (lf 3293509)) (node (lf 118207768879251) (lf 680003) (lf 136905372803273) (lf 3391859)) (node (lf 221199) (lf 14832771277) (lf 134156727894226) (lf 10469269532)) (node (lf 102266259726474) (lf 48934106587207) (lf 8657838145) (lf 133053390143546))) (node (node (lf 79174434898054) (lf 16711622839) (lf 1835222) (lf 3359063)) (node (lf 119307280507029) (lf 127008023060679) (lf 129758144512202) (lf 3219847)) (node (lf 6510092313) (lf 7583965261) (lf 136905641320661) (lf 11677319203)) (node (lf 96768768688294) (lf 1777753) (lf 3490079) (lf 15033172035))))) (node (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 35737416622125) (lf 66526963769431) (lf 3227941)) (node (lf 3288473615) (lf 33539064487979) (lf 15101305041) (lf 3539287)) (node (lf 119309428007049) (lf 126457260597382) (lf 1941613) (lf 3539325)) (node (lf 417827) (lf 7583965201) (lf 138554908754132) (lf 737315))) (node (node (node (lf 13355901063) (lf 16643981402) (lf 13355901063) (lf 13355901063)) (lf 63225878454323) (lf 119311441666201) (lf 3211569)) (node (lf 5570453523) (lf 1548349) (lf 1892455) (lf 3260771)) (node (lf 50031738707987) (lf 15638143177) (lf 1974385) (lf 117657408552976)) (node (lf 127005338427527) (lf 50033618214931) (lf 136905573990584) (lf 126455514972206))) (node (node (node (lf 9597722763) (lf 131956831289446) (lf 9597722763) (lf 9597722763)) (lf 7852204085) (lf 1558296054712647754) (lf 3522875)) (node (lf 1237015) (lf 16912982202) (lf 66527500755017) (lf 3457387)) (node (lf 121508719730843) (lf 5436448843) (lf 64329148555347) (lf 10201096216)) (node (lf 32438747488267) (lf 14564368595) (lf 139104060407996) (lf 133053121708086))) (node (node (lf 112160656171146) (lf 101167352037526) (lf 139103322218701) (lf 3342667)) (node (lf 118209782145159) (lf 1745097) (lf 1925227) (lf 3277173)) (node (lf 237585) (lf 15906480269) (lf 68727597867123) (lf 10469531676)) (node (lf 7315234859) (lf 1540279456911376406) (lf 3326211) (lf 737344)))) (node (node (node (node (lf 1543626759) (lf 126458199326806) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 66526426882073) (lf 3309863)) (node (lf 114908697043081) (lf 1414163272303001642) (lf 63229100089443) (lf 3440987)) (node (lf 7969822186296669536392) (lf 5973286983) (lf 68726792478797) (lf 3441023)) (node (lf 30239724199943) (lf 132505178579089) (lf 66528306077753) (lf 16107044899))) (node (node (node (lf 9731907719) (lf 128657893703776) (lf 9731907719) (lf 9731907719)) (lf 92484965266054652776169490) (lf 136903762026649) (lf 3359031)) (node (lf 14161191059) (lf 68723839311931) (lf 1612345848116297766) (lf 3408231)) (node (lf 102814874558603) (lf 1663051) (lf 13577380161132188991536) (lf 126453501706256)) (node (lf 1368201) (lf 102158438002440724053245970) (lf 68727329366077) (lf 136351119769646))) (node (node (node (lf 10403045515) (lf 131957099724906) (lf 10403045515) (lf 10403045515)) (lf 31339772796951) (lf 1810525) (lf 3473729)) (node (lf 47832447000599) (lf 4362575921) (lf 13282196226605860028488) (lf 3375473)) (node (lf 846763051944411276) (lf 7315529805) (lf 1666395641519816754) (lf 10201374744)) (node (lf 90067113590792198824411146) (lf 14832836821) (lf 8658067553) (lf 117660227125306))) (node (node (lf 3154239499) (lf 35737953558553) (lf 139103053652125) (lf 3440975)) (node (lf 963870386017198214) (lf 5839069255) (lf 1630362445917470794) (lf 3375481)) (node (lf 532505) (lf 5033746447) (lf 68727329415221) (lf 10469810204)) (node (lf 26941189349415) (lf 119311441748119) (lf 3514795) (lf 15704342592)))) (node (node (node (node (lf 4764917767) (lf 136353804124246) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 103972048137830297449857048) (lf 3326251)) (node (lf 936845489248256136) (lf 103916399648939) (lf 133606435250403) (lf 3178845)) (node (lf 3959660571) (lf 7047159881) (lf 110016824881924623227781164) (lf 83572547584016)) (node (lf 12282355879) (lf 132506252353681) (lf 13872528070710125199416) (lf 100067235512366))) (node (node (node (lf 13490069641) (lf 138553498501216) (lf 13490069641) (lf 13490069641)) (lf 133602945163411) (lf 136903761928345) (lf 3506487)) (node (lf 12013756563) (lf 68723839311925) (lf 127558852821190) (lf 3178857)) (node (lf 102264984453258) (lf 6107521035) (lf 132507057660081) (lf 136349106503696)) (node (lf 1908913) (lf 133055269986450) (lf 14020102025498824769596) (lf 12214362166))) (node (node (node (lf 13624369291) (lf 133057014022256) (lf 13624369291) (lf 13624369291)) (lf 1396146674501828630) (lf 53332555816989) (lf 3195205)) (node (lf 5838659591) (lf 11806492703664571351088) (lf 136904835915977) (lf 3482023)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 134706483716275) (lf 133051108442136)) (node (lf 129205167055019) (lf 16443416725) (lf 8658034753) (lf 126456320278586))) (node (node (lf 385039) (lf 66524816023577) (lf 1135030266232406172) (lf 3178833)) (node (lf 5972893719) (lf 5839052807) (lf 130307900334283) (lf 3473785)) (node (lf 794689) (lf 183623408467982) (lf 112434676543674628493180980) (lf 133051376877596)) (node (lf 1360113478899384334) (lf 14430134423) (lf 3244315) (lf 16912449600)))) (node (node (node (node (lf 10134610055) (lf 15435874394) (lf 10134610055) (lf 10134610055)) (lf 131953275027600) (lf 123709622509769) (lf 3457327)) (node (lf 3422740499) (lf 103366643826858) (lf 827491) (lf 3408225)) (node (lf 6107127827) (lf 13490512009) (lf 139104396091597) (lf 100065222246416)) (node (lf 15503646887) (lf 50033618231379) (lf 136905641238713) (lf 117659421818926))) (node (node (node (lf 2885804043) (lf 16241279077) (lf 2885804043) (lf 2885804043)) (lf 133053390676114) (lf 9150593986187708924056) (lf 3391803)) (node (lf 86321931657363) (lf 68723570745373) (lf 127008761233574) (lf 3342697)) (node (lf 103914386186389) (lf 129206375243915) (lf 132506990543024) (lf 95667712540696)) (node (lf 1044936280432230536) (lf 7852433491) (lf 139104664395965) (lf 12214640694))) (node (node (node (lf 86321394720907) (lf 138554706460786) (lf 86321394720907) (lf 86321394720907)) (lf 100617327796375) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 100615582834823) (lf 811075) (lf 16712081641) (lf 3424627)) (node (lf 188431) (lf 15906513101) (lf 134156727894194) (lf 95667980976156)) (node (lf 128654538793098) (lf 48934106587159) (lf 3162371) (lf 136351925076026))) (node (node (lf 95667176464522) (lf 136901614297241) (lf 1843297) (lf 3408215)) (node (lf 119307280507017) (lf 118210990497927) (lf 129758144512170) (lf 3375485)) (node (lf 6510092305) (lf 6510223433) (lf 139104664576213) (lf 12214255651)) (node (lf 96768768688270) (lf 53332287348821) (lf 3522847) (lf 15704342595))))) (node (node (node (node (node (lf 1204363) (lf 14362034262) (lf 1204363) (lf 1204363)) (lf 35737416622097) (lf 53332287348761) (lf 3260709)) (node (lf 79724190736521) (lf 33539064487963) (lf 15101272273) (lf 3178841)) (node (lf 828746454143238280) (lf 126458200121478) (lf 68727060930667) (lf 3359103)) (node (lf 811043) (lf 101553901350691461164236816) (lf 138555110105300) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 16912449626) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 136903762043033) (lf 3309873)) (node (lf 10134659219) (lf 35738222026805) (lf 57731273482311) (lf 3309923)) (node (lf 50031738707979) (lf 14564270217) (lf 62129722695761) (lf 9664413712)) (node (lf 127005875298439) (lf 63227757748243) (lf 136904768684216) (lf 128654538260526))) (node (node (node (lf 10403029131) (lf 133056342933606) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 1558296054712647706) (lf 3277117)) (node (lf 3691192343) (lf 16912982172) (lf 66528037642313) (lf 3506539)) (node (lf 121506572181645) (lf 6241755211) (lf 64329148555315) (lf 117657945423896)) (node (lf 58827831894059) (lf 14832804051) (lf 3129472) (lf 136351656640566))) (node (node (lf 1171471) (lf 100617260679318) (lf 123709890863261) (lf 3490125)) (node (lf 819738705199775878) (lf 1745101) (lf 59930565173291) (lf 3309941)) (node (lf 532509) (lf 8707854109071898132620) (lf 66528306159701) (lf 117658213859356)) (node (lf 4094042157) (lf 1540278906820018198) (lf 3350935) (lf 15033172032)))) (node (node (node (node (lf 2617368583) (lf 128657222615126) (lf 2617368583) (lf 2617368583)) (lf 62126769446929) (lf 66526963769429) (lf 3326247)) (node (lf 792713258540826760) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3473755)) (node (lf 972878684850667656) (lf 7047028807) (lf 68727060930637) (lf 3473791)) (node (lf 56628540203047) (lf 132506252353737) (lf 70926621024345) (lf 16241279011))) (node (node (node (lf 10268778631) (lf 131956428636256) (lf 10268778631) (lf 10268778631)) (lf 92487031319405306755432466) (lf 136904298930377) (lf 3408183)) (node (lf 10403111059) (lf 68723570860085) (lf 1612345848116068390) (lf 3424615)) (node (lf 85772310036618) (lf 6107537483) (lf 13577380161132188794928) (lf 128652524994576)) (node (lf 1908903) (lf 133605092925651) (lf 68726792364093) (lf 138550143057966))) (node (node (node (lf 11476787339) (lf 133056611369066) (lf 11476787339) (lf 11476787339)) (lf 31339772698647) (lf 53332555817045) (lf 3522881)) (node (lf 3691175955) (lf 8657575997) (lf 136905372803303) (lf 3408241)) (node (lf 990878240020267148) (lf 7315628109) (lf 1666395641519685682) (lf 126454038577176)) (node (lf 90068884478223274941366282) (lf 16443449557) (lf 8658067521) (lf 12482986042))) (node (node (lf 122891) (lf 66524816023607) (lf 1135030266232471756) (lf 3457359)) (node (lf 963870385950048390) (lf 6912811079) (lf 1630362445917470762) (lf 3408249)) (node (lf 794649) (lf 183623811153990) (lf 68727597867093) (lf 126454307012636)) (node (lf 26941189316623) (lf 14564384967) (lf 3547567) (lf 16107044928)))) (node (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 16174686383) (lf 123709622509781) (lf 3359023)) (node (lf 936845489248239752) (lf 103916399648923) (lf 15705358563) (lf 3244381)) (node (lf 6107144219) (lf 14027399367) (lf 139104396091627) (lf 85771570872336)) (node (lf 11745419399) (lf 1008921229187940496) (lf 13872528070710125068344) (lf 102266258800686))) (node (node (node (lf 13490135177) (lf 15435874405) (lf 13490135177) (lf 13490135177)) (lf 133603213598867) (lf 9150593986187843240136) (lf 3522871)) (node (lf 14161240211) (lf 68723839311917) (lf 127558852821158) (lf 3228009)) (node (lf 1286173) (lf 7181262859) (lf 132506789224625) (lf 138548129792016)) (node (lf 1515657) (lf 1744981) (lf 14020102025498287898684) (lf 117659958689846))) (node (node (node (lf 13624500363) (lf 136355548954736) (lf 13624500363) (lf 13624500363)) (lf 1396146674501730326) (lf 68725718605909) (lf 3227973)) (node (lf 5838921751) (lf 581699) (lf 16712016103) (lf 3506545)) (node (lf 990895282651824268) (lf 15906480331) (lf 134706483585203) (lf 136349643374616)) (node (lf 129204361715851) (lf 9003002018649834406036) (lf 8657969249) (lf 128655343566906))) (node (node (lf 96216999387275) (lf 11511056563710617616408) (lf 1135028616360984732) (lf 3162451)) (node (lf 5973155865) (lf 6912794631) (lf 130307900334251) (lf 3506553)) (node (lf 4362280977) (lf 1712209) (lf 112434676557187076642734132) (lf 136349911810076)) (node (lf 1360112928808026126) (lf 14430036119) (lf 3440927) (lf 14362001475)))) (node (node (node (node (lf 11208351879) (lf 15704342618) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 136904298930391) (lf 3506479)) (node (lf 5570224147) (lf 103366643826842) (lf 860261) (lf 3490145)) (node (lf 3959644171) (lf 14564335817) (lf 131957302051020) (lf 102264245534736)) (node (lf 15503515783) (lf 63227757764691) (lf 136905641107641) (lf 11677679662))) (node (node (node (lf 5033287691) (lf 16643981413) (lf 5033287691) (lf 5033287691)) (lf 3825639475) (lf 51133398278219) (lf 3440955)) (node (lf 117108525703317) (lf 95509714816837451367415836) (lf 1908841) (lf 3359083)) (node (lf 121506572230805) (lf 13691871370) (lf 132506722107568) (lf 100065759117336)) (node (lf 1400875) (lf 6241853525) (lf 139104597410012) (lf 126456051843126))) (node (node (node (lf 112710479093899) (lf 138555109113976) (lf 112710479093899) (lf 112710479093899)) (lf 101167352135846) (lf 105181121531399715324264476) (lf 3293511)) (node (lf 118207768879239) (lf 630857) (lf 16175145161) (lf 3473779)) (node (lf 1812127759) (lf 14027432077) (lf 134156727763122) (lf 100066027552796)) (node (lf 128655344099466) (lf 47834326425623) (lf 3187075) (lf 138550948364346))) (node (node (lf 95667176464518) (lf 16711622809) (lf 6510321753) (lf 3424599)) (node (lf 119309428007063) (lf 127008023044231) (lf 129758144315562) (lf 3391869)) (node (lf 10625756967207180632080) (lf 7583965257) (lf 139104933028053) (lf 12482723875)) (node (lf 96768768655502) (lf 66526426882133) (lf 3326241) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2186105820f0f31 0x218438d82090e41 0x218e1c0836e90c3 0x14c2432c31f05d1) (w 0x1c24355486790c2 0x21ae379861a90d3 0x21b641584c11065 0x193a437c7090c95)) (q (w 0x44c14f464f8bde 0x21ce37986f090e3 0x1b4637886f30da1 0xba2378c4950969) (w 0x1c2430b4425884a 0x21de260859290eb 0x21e62f887070b8d 0x1a6c43dc7090e0d))) (q (q (w 0x21a4376487d8b8e 0x21fe26088770956 0x1ac231dc7090c75 0x220e25888818bd6) (w 0x99c442c1ab04c1 0x21ee43d86ec910f 0x21bc30b48898b8e 0x21be38486cc8c2f)) (q (w 0x222e2e385310e0e 0x1b22446c5ef0bf9 0xb8428986570dd6 0x223e0ea82008a27) (w 0x224606e81a104c9 0x171a449c2330539 0x17ec2f688958e22 0x171c2f78712912f)))) (q (q (q (w 0x187436a85f89133 0x226e06282608bf3 0x7ca433c4c110cd 0x5c4394489d838e) (w 0x8dc004489f82ea 0x228e13782529143 0x1aaa452c2ad05a9 0xc5c18246ab90de)) (q (w 0x21c6152887090df 0x195a453c5170a71 0x117417086970dd6 0x22a60d184b688bb) (w 0x169a455c4270b4d 0xb043e548ad8866 0x17c437e48af8fea 0x22c6350869e8be3))) (q (q (w 0x1c3c459c6d50cdd 0x19c245ac5c706e6 0x22e630f88b78d42 0x222f4c5e90c61) (w 0x1a2245dc12b025a 0x22fe34d88bd8e12 0x18f2321c5ed0c85 0x190c34848c18e02)) (q (w 0x1f4416088348c87 0x23162e788349187 0x1972463c8bd0df9 0x232630582e10bce) (w 0x18da465c70d0b8d 0x118417448999132 0x106c21248cd88ca 0x233e2f5861c884b))))) (q (q (q (q (w 0x4c2468c64d03ea 0x18b2098c133000e 0x87c14741338e12 0x234e379867e8c5b) (w 0x1bb446ac7090cf5 0x17de2f485f691af 0x1c3a46cc0af01dd 0x18762e3861d0daa)) (q (w 0x17bc31048db83ea 0x1edc13788148c43 0x68c13348dd8fc6 0x238638086fe91bf) (w 0x20ca2f6c5ed0bf5 0x238e3dd87e704de 0x182a472c65305c1 0x8022f3c1890bce))) (q (q (w 0x15e42d2460b809a 0x169a474c43311cf 0x14c14e48eb835e 0x7540fd48ed853e) (w 0x23c60ea84fe91df 0xa3c317c8c10c5d 0x15e42ae48f384b2 0x23de24a84fc91eb)) (q (w 0x1a2a47cc7090cd1 0x23f633e88fb8e02 0x1fca47fc4950ac1 0x1682480c5cf0b92) (w 0x17643f949038af2 0x133c40649058ba2 0x172441949079022 0x175c41949098b9a)))) (q (q (q (w 0x174c3f9490b8ba2 0x1754419490d8fce 0x12ea486c90d0bb6 0x1a02487c19909a6) (w 0x21ac31849119102 0x12ea435c1f50c63 0x68c10049138346 0x211c1d1881c922b)) (q (w 0xab41558778922f 0x1fcc26087ee9233 0x1f941d187f09237 0x1d7415c87ae923b) (w 0x248626084ae923f 0x182e0e9860b0541 0x7f2491c48d1059 0x21bc29f492583a6))) (q (q (w 0x249e0d7853e90df 0x215a494c6a10e21 0x242e485882f0ba6 0x24ae06c823104c1) (w 0x24b618f83250a7d 0x126a497c5eb0da5 0x1eb2498c05509fe 0x148a499c79d080a)) (q (w 0x1c2435f493586ba 0x24de37986dc8d7f 0x13c04749398c7e 0x141429d493b8092) (w 0x14ec1ae8520927b 0x25060dc893f8a7e 0x250e0df821f0539 0x1bba2f8c5f10db1)))))) (q (q (q (q (q (w 0x18c40fb46d991c2 0x251637c85dc8ddf 0x251e0c480010c02 0x1b6a209c4130b2d) (w 0x71c0fb49498e02 0x1b6c38086ac9297 0x1b6e13787ec8d5b 0x1774000494d90a2)) (q (w 0x238436745dd8bbe 0x253e2b2854e8bbf 0x1d5a4a8c7010c31 0x1eb24a9c26d04de) (w 0x1e624aac7dd038e 0x7da4abc79504de 0x17bc3224959831e 0x191624584fa8bdf))) (q (q (w 0x12c2209c2710825 0x154281495b831e 0x144281495d80a6 0x145c27e495f809e) (w 0x258e2b1854c92c3 0x16fa2f5c5eb0c99 0x17ac369464d8ac6 0x158c15285c28bd7)) (q (w 0x259e317825292cb 0x160a4b4c5170b7d 0x18bc146496b879e 0x25b636a86c48c5f) (w 0x6a40fe496f8c82 0x25ce114828e92e3 0xa424bac1c709e1 0x16fa4b7c4f112de)))) (q (q (q (w 0x1c0436049778a0a 0x14d629a851e92f3 0x25ee15285050b89 0x13b436e86f30d85) (w 0xc9c0de46c38a96 0x25f62f7828c8dbb 0x1b024bfc4d10a71 0x63c12946c192a2)) (q (w 0x2606282853892a3 0x19de32986f90ced 0x6f24c1c4bf0955 0x1cc24c2c31d0636) (w 0x8244c3c7a9040e 0x21844c3498983d6 0x262e28385b6930f 0x1fca46ac8d50d99))) (q (q (w 0x141c297498d84e2 0x264637986ae931f 0x14f24c9c3cd05d1 0xba24cac539036a) (w 0xba24cbc3cf064e 0x7c24ccc417083a 0x10bc17446318c62 0x26762c285a09337)) (q (w 0x16924cfc40d0b2d 0x169a4d0c5a10372 0x13c24d1c1b1036a 0x233c0f949a592da) (w 0x251432946418c82 0x251a329c2e10002 0x161a4a2c221044e 0xe3c17449a78b7a))))) (q (q (q (q (w 0x26ae11982669353 0x6224d6c2330545 0xf3c2df48c99192 0x26c60c7880c935f) (w 0x1fd24d9c03505d1 0xc0a4dac5cd0bb6 0xb9c23a49b78632 0x1a8436b447388e6)) (q (w 0x1b5e1e8855a88eb 0x26e607180e50011 0x165a4ddc2330ac1 0x159443dc5c710f6) (w 0x26fe47d870a937b 0x114c4e0c5c7088a 0xcd432949c38b9a 0xc5c25d49c5865e))) (q (q (w 0x12542ad49c78642 0x272e1b085209393 0x15424e6c5d90b8d 0x164a4e7c4f30516) (w 0x141c27649d18ac6 0xe941ce865293a7 0x275e0c984b093ab 0x1b544ecc70f0b8d)) (q (w 0x275c4eec6b113b7 0x42f186990c1a 0x34419a82f301aa 0x3c26189d507ce) (w 0x19bc25884ab06e6 0x1bcc36a867f0d5e 0xcd4179870d0e1e 0x10ac174400f865e)))) (q (q (q (w 0x12fc29f49d78862 0x10a44cd49df8406 0x26a61c489a89337 0x278619981170891) (w 0x1a3a4f1c9cb0a71 0x1ce2362c6c50daa 0x11224f2c71502ca 0x25c410049e788a6)) (q (w 0x27a6134859692e3 0x157223ac4750d3d 0x16ec29149eb8466 0x8e40d482a10a7e) (w 0x12dc2ad8561033a 0xb9418d83170766 0x27b624a84fd0606 0x12d44f7c1af0979))) (q (q (w 0x1d724f9c49513e3 0x1a244f38117029e 0x114c2d886fd0e12 0xf443d687af0ba6) (w 0x158c2bd857d07aa 0xbec2ad87a105d2 0x27cc4f683f308f2 0x12c02a85050f3e)) (q (w 0x140c27e832d067a 0x8e2344c007092a 0x1254344856103b2 0x87c2af4689800e) (w 0x27d644c825493db 0x1e844fbc1750f31 0x27ee4ed866e93f3 0x5bc3d049fd86ea))))))) (q (q (q (q (q (q (w 0x158c4f649ff88f2 0x1bb431a859704aa 0x19ec34187090d42 0x1e74179840d07ca) (w 0x1a243d280c713fe 0x27b63ca873d04e2 0x1c6a4ffc47913f1 0x5c43cc4a0182e6)) (q (w 0x28160188a038e36 0x1d72503c5f704a9 0x42405f879902ce 0x282e28b87ae9413) (w 0x3bc2158a051411 0x27fc4f6800708f6 0x168c134825493db 0x18d435984ab097e))) (q (q (w 0x1e541f286830d42 0x33439e4635843e 0x1e741798635085a 0x122c4d083fb0832) (w 0x1e542bd855b0abe 0x282c3d446358f4a 0x28262e885c9140b 0x1a2431a87ad13da)) (q (w 0x1a2615187968c6b 0x27b62eb85cd1409 0x28162bd84191341 0x11ea505c3810a55) (w 0xd2c2244a0d88fa 0x283e4ea89c506de 0xf9c0398409074a 0x26b2508c16107ca)))) (q (q (q (w 0x106c1fc4a1383b2 0xc140b7873d01c2 0x285623c87a10c6a 0x67450bc4d3096d) (w 0x156c2be85231433 0x285450dc2e7092a 0x266c23d4a158c6a 0x2854173857b1342)) (q (w 0x271426284aa943b 0x178c34c86a70926 0x1a9c24984aa943f 0x450f83749443) (w 0xbcc06a80d102ba 0x1abc3378a11143f 0x1b542fe868b0cfe 0x1c3c32887010de6))) (q (q (w 0x48c389870b0e1a 0x28743d6879f0b8e 0x1e6c509879705e6 0x13942a187a30ef6) (w 0x28543ce803b076e 0x284631a8a1b0f4a 0x1e8450ec16f0e79 0x15ec4d0899b085a)) (q (w 0x15f41634a2385ce 0x22ec119855f053a 0x12241ca871a858f 0x5843d483fb00d2) (w 0x12ac50f84c107ca 0x19c434186f30d5e 0x118c350870d0bf6 0x1e7c09888950b8e))))) (q (q (q (q (w 0x1eb450687a1058e 0x140c24582f31446 0x1e74508811300a6 0x1e8c3bd879b142a) (w 0xec1db84e50a86 0xee31a8a1b0f4a 0x26844cd89ed0f41 0xb1e50487ad0af6)) (q (w 0x171a01dc2e70076 0x27b638086358e16 0x28462d98a0d8dfe 0x116c15281550eb9) (w 0x1bf40aac5b10b66 0x28242e387070e12 0xf541e887ad0f5e 0x156c2b1857b0afa))) (q (q (w 0x12c02a84f50f3e 0x1a0a01dc5050076 0xf9427ac5c71252 0x33450ac2f31253) (w 0x1e941fd842d0e7a 0x156c3ce84951342 0xa8a502c57b140a 0x286e450856109ee)) (q (w 0x287420d80db07f1 0x2423c83050f42 0x1024507441b8076 0xf941f3806f00e6) (w 0x1a2c33f866f02c2 0x1c0437986d50bfa 0x1c2c386870f0ca2 0x171c06b81230e26)))) (q (q (q (w 0x286c3cb82f30f3e 0xedc3d1877b0f36 0x1e943d680090132 0x11644ea40998f3a) (w 0x1bc03984090b62 0x5841f283e70dfa 0x1c1c2fd86830e12 0x35c44a85c70d42)) (q (w 0x15f43d782f30f3e 0x44c05a855f0ac6 0x1e9420d879d0132 0x14143d1877b0f36) (w 0x28143d6803b0012 0x140c45081da8133 0xb9c163441b8ac2 0x17ee18283f8858f))) (q (q (w 0x1a0c1f245fd9372 0x225439e86a1081a 0x8d405d80c501b2 0x2bc4434a058012) (w 0x17f43ce82f3140a 0xf3c2bd83d50f5a 0x2643ca82350abe 0x106c24a87a5058e)) (q (w 0xec19f803b0012 0xb043ae403b85ce 0x114c22a87af0133 0x17f613c82648837) (w 0x1c043854a058336 0x28342d84a0f8dfe 0xb8250fc4531437 0x35c494465d8cba)))))) (q (q (q (q (q (w 0x324502873c944b 0x1bcc33f83e5018a 0x2812513c5c70e1a 0x103439e8a0581ba) (w 0x118c0324a27944e 0x1c6c01580910912 0xdd41bb806700d2 0xe9439e89c506de)) (q (w 0xf9c1fd8409081a 0x1a84338868307ca 0x289c3ca80d7112a 0xbcc4fb87a10f3e) (w 0x288c3d689ff0f3a 0xb9c3d1877b0f36 0xec0058003076e 0x67c50b46718f4a))) (q (q (w 0x156c2be8a178a46 0x19c2511c2e7092a 0xee01d8a23058e 0x12aa163c48b0a05) (w 0x288e260867193ba 0x14cc2d04a278f52 0x14ac35584aa9453 0x1a0e35086828d57)) (q (w 0x354515c07302c1 0x171c50785b6945b 0x28be0ec88a0941f 0x28c611c800703b5) (w 0x1c4a519c37706dd 0x28d62e382930bde 0x18da368c6d10a55 0x9c44fa46378ca2)))) (q (q (q (w 0xddc2954651819a 0x28e6159828e946f 0x28ee1f286d50d01 0x11d629584750901) (w 0x26842eb899b0f41 0x27343cc4a3d8f52 0x80c049871a939b 0x169a042c067010a)) (q (w 0x158c50d4a3f84f6 0x29063d785cb0ab6 0x1a7c35087111399 0x1ea44d083fb0902) (w 0x1b4e4ed86d28e23 0x1eb426089cd8a56 0x15541c0871113b7 0x1e943d485cb1482))) (q (q (w 0x146428287af08a6 0x1c4601d82e90a36 0x169c0db809710c1 0x12fc26082030f5a) (w 0x1204295852f07f6 0x1c0434e86cf0702 0x157c2b185b10dfe 0xd7428284530e22)) (q (w 0x1e943d485cb06ca 0xba428d87af0a32 0x3241f246cf8076 0x171c38686f30cfe) (w 0x222443b47118e7a 0x290e1fd84889483 0x48c51a4a45944a 0x29143ca82330f2e))))) (q (q (q (q (w 0x291e10f8503037e 0x26841fd84330e21 0x1c4451187ac8e23 0x172c523848b0aaa) (w 0x1ac2388c7a50f52 0x31425883fb1476 0x97c130818b11d6 0x29143ca858704f6)) (q (w 0x1c442af85610916 0x1e8423c879d05e6 0xd741b083570d9e 0x146c3d787a90b96) (w 0xec17485190f4a 0x1aae25f86aa8d63 0x28c2358c6b10f3d 0x12dc013819d145e))) (q (q (w 0x140c2c384d7096a 0x1ac424a855b0ac2 0xec17483570a36 0x1ac61e489a08077) (w 0xbcc29588d507c1 0x24cc26085d70702 0xbcc1f046cf8f5a 0x14bc04283728e23)) (q (w 0x1c2437986cd0cda 0xe041f0867b0cfe 0x169c24986aa810b 0x196c34c827f0d4e) (w 0x101c1fe873d05c2 0x266c35843fd8806 0x22242cc440385d2 0x158c4d089da880f)))) (q (q (q (w 0x1ebc2298a0d0b62 0x1e7c17483810a36 0xec28283af07d2 0x19b63d485d70f4a) (w 0x2141fd83fd1265 0xd741b2838105e6 0x1e8c3bd879b0686 0xe6c28284e50a86)) (q (w 0x1ea42eb87a50076 0x1b3a042c66d0f3a 0xba41e283c91342 0x1414336879d010a) (w 0x1ea43d2803b0736 0xff626084aa810b 0x15743d6866d8916 0xf842b183fb1342))) (q (q (w 0x1bf433f86af02aa 0x1c1c38687090de6 0x2dc05c80ad0b8e 0xd841b283b30f5e) (w 0xe6c28282e70a36 0xbcc3cf87a90076 0x2143d084790f3a 0xddc24441558f4a)) (q (w 0x992358c52b0d57 0x1aac1b746cf8362 0x1ac436687090cd2 0x102406a80d1138a) (w 0x130427a83e107ce 0xedc1e283c70f5a 0x1e6c0aa82e90806 0xe6c28287a30ef6)))))))) (q (q (q (q (q (q (q (w 0xbcc3cf87a90076 0x2143d084790f3a 0x146c20141558f4a 0x28242e587ad0f5e) (w 0x1ea404287a102aa 0x122c33840858076 0x100e27a83e082ab 0x27141ba815f0895)) (q (w 0x19bc1f380d501a2 0x1bcc36a868b0cfe 0x1c2c386870f0e02 0x100c20485c70d63) (w 0x1e6c17989a10f5a 0xedc1cd87a30ef6 0x1e743cf83c9078a 0x21428c82e9075e))) (q (q (w 0x1e62201c7a50076 0x1ebc20188d58b9e 0x169a042c0850a2e 0x100e26b84b70356) (w 0x1202475c19d096d 0x195c17049338702 0x276e06b82548caf 0x1bfc380869d1265)) (q (w 0x14ac2ef85b08d3b 0x12dc01383028dff 0x12fc504c4b51267 0x28be09182909447) (w 0xa4431ec9ed0c79 0x28c61f9803a93db 0x170c51dc2950471 0xcfc50b855d0a06)))) (q (q (q (w 0xecc17383c9078e 0xc002802504ca 0x282418181af0372 0x12544f8803b1462) (w 0x133c2d0403b810a 0x28c62698a08810b 0x16fa43ec87d0901 0x9f41324a478af2)) (q (w 0x1e844668a469493 0x292e2e585d70f5e 0x178c26186991441 0xe94006800113aa) (w 0xdcc1f083e5066a 0x1acc334867b10c6 0x1a7c34d86a10e12 0x19a61c082f30902))) (q (q (w 0x53a33dc0690e35 0x19a43d048638182 0x113423283fb0f3e 0x1ebc2bc8a471342) (w 0x26842b185b08cd3 0x289425583fb0a4e 0x1abc38387090dfa 0x28862e3870d0de6)) (q (w 0xc54526c48b0955 0x1cc19689c509f6 0x2912527c37306de 0x1a9c2498a21089a) (w 0xdfc170865b0d32 0xe941ce8a4f06ee 0x19fc357866f07ce 0x1c3438786f30daa))))) (q (q (q (q (w 0x139406b8a250b8e 0x32439e4a2185e6 0x10cc527c3e5148b 0x48c2244a5187f6) (w 0x26ec196879714a7 0x3c1b74a5589f6 0x295424584ab0a4e 0x1e8c3bd879b0b62)) (q (w 0x1c2437e879505e6 0x1c2c380868b0e0e 0x19bc38686f30d5e 0x3a52ac70f0daa) (w 0x1aac1b7832d0c8a 0x26842b18a55089a 0x1b5433f866f14a2 0x171c386870f0de6))) (q (q (w 0x1e6c179847b1442 0xd0c2a187a30ef6 0x292c4ff879d05d2 0x1e7c3d2803b0f52) (w 0x292c4ff879d0cd2 0x150c3d1877b0f36 0xd0c3d2803b09ca 0xb82007c7a905d2)) (q (w 0x1a6417786458cb6 0x62424586090956 0x158c2b785710ab6 0x1a8437b86b310ee) (w 0x11d424085110d3e 0x11d61c084c10ba2 0x156a334c2750e79 0x12ac2b1866f8916)))) (q (q (q (w 0x1bcc37686af10ee 0x1744383870d0e12 0x161c2ad469f8982 0x174434f85c68dab) (w 0x1bde17986708d3f 0x120443b844d0c99 0x19362e8869b0dda 0x842387c8890b25)) (q (w 0x14c40ba81730a22 0x1c1c38486cd0a56 0x196c34c86270b8e 0x11d4208840f05c2) (w 0x1e8c3bd879b08a6 0xe043d684c10ba2 0x103c0f4851288eb 0x193429585310822))) (q (q (w 0x17443d1879b0d9a 0x171a313c7af0982 0x189c38487070ba2 0x1e941a187a90702) (w 0x1e843cf847509ca 0x1ea43d6834308f2 0x124c33844758f4a 0xb8432d86990d4e)) (q (w 0xbcc34f840907fe 0x150c3d1877b0f36 0x13042e8834309ca 0x1e743d287a90f5a) (w 0xec174800f08ea 0x11d61c6853c801f 0x2652313c4cd0955 0x137429c464d8712)))))) (q (q (q (q (q (w 0x45c04c87968cb7 0x28043d040998246 0xec4ca89a9071a 0xb82007c00f05d2) (w 0x1a8434846718cee 0x168425f86f68cef 0xb9c4fb87a11336 0x3c2bd855b0916)) (q (w 0x1a463d289ff0f3a 0x1a7e3d085db0f31 0x23543d78a4708c2 0x1a46007803b0d22) (w 0x1e9237bca410f51 0x1bdc3d24707944e 0x1c2602b833e8def 0xa3a500c4fd09f6))) (q (q (w 0xff43d4463d8c7a 0x11842df4a218f4a 0x1e84528c57d144f 0x29562e485d30f5e) (w 0x1c1a52bc5bf0f5d 0x22d2383c7a505e6 0xe541bb871b00d2 0xbcc2458707132a)) (q (w 0x27e43d287ad1402 0xb9c3d68a550f3a 0x3e348803b001e 0x1a4617580c507f1) (w 0x111a007c9ff001d 0x16fa4dfc5c7137e 0xbcc1b74a55919a 0x296e14a81da94b3)))) (q (q (q (w 0x1222384c2e70e11 0x1b5423c8a090b36 0xba41aa83530b8a 0x15c52d855b0e12) (w 0x23dc24a856109f6 0x164a007c03b001e 0x3c4fc4709897e 0x29762678538801f)) (q (w 0x1c043458117088d 0xf82345c5c70e16 0x8c12f470191ae 0x17443d6470b84c2) (w 0x15645004a4b9496 0x12aa52fc00f0076 0x19fc35783e1062a 0x171c358870d0de6))) (q (q (w 0x297c2ae848b05e6 0x1e6c17483b70792 0x3c1cd87a30ef6 0x19fe3cf87a50f3a) (w 0x269a357c0ab0185 0x60c0e746b187a2 0x1bce2e88876839f 0x15d2264c49f0991)) (q (w 0xb5c17c45758946 0xcee16c833a85f3 0x132a0e8c18303a1 0x127c26644cb893e) (w 0x15de2518576899b 0x8ba2b9c4a30ae5 0x614116422f830a 0x64e0c08192845b))))) (q (q (q (q (w 0xeaa28ac4a10a29 0xb6c1d643ab85b6 0x7360c181cc875b 0x123a248c1870921) (w 0x61c249448f830e 0x104e2e984128927 0x2712386c5d110fd 0xb6c4ea487785b2)) (q (w 0x178e2f1800090ff 0x22f2c5e50001 0x18040c440018bc2 0x180630181888bc3) (w 0x622301c6050311 0x18240c446058c0e 0x181e32a82e08313 0xd42170c65905c1))) (q (q (w 0x1c4c2e343518cce 0xd4635083508b8f 0x1802304c6f90d45 0x1bec30346018df6) (w 0x195637586b68c0f 0x180a000c6eb0001 0x1bac32b46038dd6 0x196636586a48caf)) (q (w 0x1812333c6cb0d71 0x1b2c17046058d96 0x197e34c865e85c3 0x178a331c6990cc5) (w 0x1a6432245e38d32 0x17fe32485fe8c8b 0x1852307c6490c1d 0x19242f246158c92)))) (q (q (q (w 0x124616e84908bcb 0x124a247c2dd091d 0x1274248449385ba 0x123e24e848e8923) (w 0x14d2249c49d0925 0x173c452453586ba 0x1a662e888668c93 0x12aa350c0531261)) (q (w 0x235433f46a39222 0xf2452a87af075e 0x19fe01d800f05d2 0x16843d6864d1441) (w 0xf8425583fb097e 0x122c46588d31322 0x19fc1cd803b0aba 0x1912352c7a5001e))) (q (q (w 0xf8435bc40907fe 0x98e13187948d73 0x112c1f3815f06e9 0x23ec46988b30d97) (w 0x1bae31a88cb13b2 0x1baa379c7010de5 0x1a942a984fb065a 0x2e43cf839b0076)) (q (w 0x3c33f82e70766 0x1e9423c879d05e6 0x292c32687a88d4b 0x193633f803b0d4a) (w 0x2e400482ff0765 0x1418189ee8cff 0x282419f82e70766 0x23dc27d805708f2))))))) (q (q (q (q (q (q (w 0xec007864d092a 0x1a961998a588c9b 0x28e237cc9d91166 0x96c11c46fb8232) (w 0x9c406389f48e03 0x219e199844a8e27 0x23ec31a48a58246 0x24c619989c09223)) (q (w 0x269e1d980b90ab9 0x16d2262c4c51191 0x14c0ee49c1941a 0x27560598886938b) (w 0xa8a4f7c1170eb9 0x1c05b8a2183ba 0x297e43c864a9473 0x23ec2da8871088d))) (q (q (w 0x21c643c86350dfa 0x13c2530c6d30a5d 0x23543d74a638512 0x18aa533c57914cb) (w 0x235c1f14a698bc6 0x292c3d448d78b2e 0x2652525c35d0712 0x29b63d48a6b8a3a)) (q (w 0x158236bc3c70dad 0x1aaa1e4c55d0792 0x22cc2ad86a5079e 0x1b5c37589d90736) (w 0x1d72537c2f30666 0x1e7c226846713c2 0x29ce51c83b294e3 0x62c3d68a490e79)))) (q (q (q (w 0x164c3ca80c50192 0xc4c51283e5095e 0x1bc039887f0622 0x156c35283750ac6) (w 0x1bb445988810d06 0x21e44ec88950736 0x29bc17483430dd6 0xccc24b877b0f46)) (q (w 0x1e9423c879d05e6 0x1a9632687a70f3e 0x15ec3d785c90f59 0x17543cc4a6f8afa) (w 0x28a45138a6494eb 0x1eb451e848914de 0x29bc2ad83c514ea 0x193424b82e90dae))) (q (q (w 0x29b436a4a3d8d4a 0x29b617385890ba2 0x156c5368a670f59 0x28f4525864d092e) (w 0x23f422546a58d4a 0x1e5c06b812307ce 0x2e44ea8a390f2a 0xb9c352839b0766)) (q (w 0x1e7c19982f3147a 0x1e9c3d284790f3a 0x19dc4f046a58c9a 0x4940e648fd912a) (w 0x27562908538824b 0x1ea44e9896d13b1 0x4942ee4a3d8f4e 0xd3c32288e50c26))))) (q (q (q (q (w 0xf417a82ed03ca 0x13b427984450896 0x25b433b837106de 0x1e8c4ec88951166) (w 0xf6199877b0f36 0x53a092c51f144d 0x21842974a678092 0x29de15b85e694db)) (q (w 0xdbc53cc2eb13e1 0x225451e88b70916 0x29f62bd808494f7 0x29fe17a82ed0ca5) (w 0xe5433dc67b06e1 0x1b144e94a8186ee 0x1b5c3ae848b13c2 0x1b16199844d08c6))) (q (q (w 0x1ea436286ab14f5 0x1e7c19982e90d4a 0x1d72362c64d0f4e 0x23f6226846311fa) (w 0x122253dc45b13c1 0x23f444a88b71502 0x1e7c19982e90d8a 0x19ba362c64d0f4e)) (q (w 0x112c276866f8736 0x141431a88fb12f2 0x15f42e18a270132 0xba436287af119a) (w 0x19343d3879f0666 0x1ebc2d784488d8b 0x1e5c5138123051e 0x1e5427682330a0a)))) (q (q (q (w 0x194446088fb12f2 0x1eb4245821f0c6a 0xf3c2ad855f0e7a 0x1b141e2842b1336) (w 0x11e43ce879f0666 0x194632687a705d2 0x288a362c91114e1 0x274c29588fd8916)) (q (w 0x19ac47c89790d9a 0xe2c244466b8a0e 0x19ac1b880690e36 0x194435286c50d56) (w 0x19343d3833308f2 0x289e05983b28cd7 0xe2424486c50f4d 0x1934328866b0f52))) (q (q (w 0x1b160d382648cd7 0xdc2538c5e50d51 0x13c0ee4a8393f6 0x177e2ef85b2950b) (w 0x10cc39e816d0f31 0x2a261cd855e950f 0xbac25f818b0975 0x35c512859904ae)) (q (w 0x21fa4abc79512ae 0x161c2af4a8b85da 0x29ce1198a73151b 0x112c10f839b1519) (w 0x1e5c09182ad051e 0x1bb42f4895714e6 0x21e446588c111f6 0x1e742d487ad0c6a)))))) (q (q (q (q (q (w 0x5b439e4a738f32 0x1e645398433151f 0x19ac1fd84790666 0x1e9c32882e70d4a) (w 0x1a41b8466b8c9a 0x2a461c2852e94e7 0x19ee1bb838b0cf5 0x13b20e1c1c31191)) (q (w 0x191424581890a16 0x12fc26383bb1412 0x164c224844b04e6 0x17142b1809910f6) (w 0x1dec3cd87a314aa 0xccc23283430d4a 0x18d44bc88fb0f5a 0x1ebc23c88790dda))) (q (q (w 0x19343d386510cd6 0x28144db450b8f32 0x1414276848b13e2 0xfec21d89570a16) (w 0xccc3ce82e70d4a 0x1bb431a89790f5a 0x11e446585e910f2 0x1ea432686510f4e)) (q (w 0x22dc33d84650912 0xccc33587af112a 0x29ac328864d0f4e 0xccc44a88b70cf6) (w 0x194433587af0f4e 0x2a1c244450b8c9a 0x11942858a4706ba 0x142e33587af0ca2)))) (q (q (q (w 0x1e9c3d48507141d 0x12ce259825e8ca3 0x2982335c4cf13c5 0x142c3cf467b8a0e) (w 0x255e2148a7c8a17 0x172c2e487a90f5a 0x29f653a87ac93c7 0x29bc326812512ae)) (q (w 0x142c17489e30f5e 0x29d4285464d8d4a 0x29be219848893c7 0x142c53ac5d90f31) (w 0x14e428e8a64950f 0x1eb454387a9099e 0x193452586a513c6 0x1414500450b8a16))) (q (q (w 0x278e1d488768c9b 0x1932525c5050b61 0x1bf42a585b10916 0x111c34688bd126e) (w 0x1a3606688d68c9b 0x11e43ce83a30d15 0x1e7c231875d089a 0x1a2e28587ab05d2)) (q (w 0x14f246bc4790f39 0x15242234a878a0a 0x153a37dc5b50df6 0x18d44388949043e) (w 0x1934091879710e3 0x142c3d585650746 0x2a562918a009527 0xbac35c4a978932))))) (q (q (q (q (w 0x122c24789f10d4e 0x22544a486830a96 0x116454b84a50c6a 0x1e8c3d785651526) (w 0xe8c27287ad0f36 0x26fa35cc50b0f56 0xf540a84a938746 0x26408b85c30eba)) (q (w 0x59c3cc40998226 0x102417683e0952f 0xcbc22f86970cae 0x23ec341844b152e) (w 0x2645498635112a 0xedc23e879b0f46 0xba435c85a90746 0x142c3d587ad0d16))) (q (q (w 0x1a5e28284fa8caf 0x2a5232bc65711ad 0x2a5e2a586b98916 0xbac54cc9f10f49) (w 0xccc01e86eb091a 0x11e41bb879d0746 0x1a2c17483b70912 0x142c24d87a70f56)) (q (w 0x23ec22546578cae 0x2a7600f80089537 0xf8a44dc21f1135 0x32444a8a9f8d06) (w 0x1cf4551c3fb1543 0x1e741d1842b154b 0x142c3d582e9082e 0x9c434646578cae)))) (q (q (q (w 0x2a9e17688768d1b 0x191435d4aa985ea 0x2aae2f286bc8d77 0x1a2c24483951405) (w 0x23f42c946578cae 0xe8c55148fd8a96 0x1cf428587ab0f3a 0xba432b84170856)) (q (w 0x195e06483e2882f 0x1a02501ca71091d 0x12341f084ed12da 0x29c61d1833305e6) (w 0x2a6617582f31531 0x2a0220bc4170f3d 0x2a62540c895116e 0x143c4644aa38916))) (q (q (w 0xbcc45a4aad8a22 0x56417683e6955f 0x16ac2f384470cba 0x14c429581e90a1e) (w 0x158c2b685a1097e 0x234c49b8677152e 0x21e446588950d9a 0x1dec3cd87a30f52)) (q (w 0x542558c5a90746 0x5c438d4ab38226 0xedc3cc8ab1072a 0x1e743cf848906ee) (w 0x1a2c28587ab08f2 0x2ac617484170852 0x1ea425f85051399 0x15fc4b485a10b7e))))))))) (q (q (q (q (q (q (q (q (w 0x12241bb8ab10f5e 0xba420b84290d16 0x2ad6283852a9563 0x12d404c84bf0f5e) (w 0x1ea417587a50896 0x1bac24686cd0cee 0xf443c88951502 0x2ac43d3849b0666)) (q (w 0xddc3ce879f0746 0x142c3d5848908f2 0x105c214868b076e 0x147c2df403d85d2) (w 0x1bea20bc57f0133 0x12aa345c45b0232 0x247c3cc46fb85e6 0x111c45e86fd0b6a))) (q (q (w 0x1d743d781170aca 0xf42268467119a 0x247e28587ab0746 0x2a0608b845b088d) (w 0x295e2b1856514ad 0x22dc2a58aa306e5 0x295c4658895126e 0xe2c1ae871b00d2)) (q (w 0xe8c48f848906ee 0x1eb401e84790f3a 0x247e3cf850b0f56 0x44c52bc21f053d) (w 0x54c05480c09547 0x21cc47e4ab182ae 0x1bde37b88cb126e 0x146429c84bf0e1d)))) (q (q (q (w 0x23f43d2470f8aca 0x1bac49b887305e6 0x1c3c3d383331196 0x121c3ce83a30dee) (w 0x15941fd803d08f2 0x1bde3d6850b0f56 0x232c4698a9907c1 0xf4285851b0936)) (q (w 0x23f62c185be8e1f 0x11e43ce83a30e1d 0xb9c47e850b0f56 0x1ebc01e84650a16) (w 0x247c1fd879f0dee 0xeb633883ac8def 0x106e226841b0b89 0x21f2338c0730ca5))) (q (q (w 0x13242c9470f8702 0x11ac23682e88993 0x24c248fc5c510fb 0x56c1b84a998736) (w 0x2ae61cd8444956f 0x2aee27d832d0889 0x2af600784950736 0x26ba55fc19d0bf9)) (q (w 0x112a4d7c8fd079a 0x159450d49cf939e 0x2b0e28385b09583 0x2b1617d84d10969) (w 0x2802563c2fb0969 0xc8429d4ac985c6 0x2b2455e4acb8a7a 0x125436a4abd892a))))) (q (q (q (q (w 0xf9400683749593 0x125427d4acd85ea 0x16641228574959f 0x15f41d7855a848b) (w 0x916122859295a3 0x2b4e1a5834706dd 0xdbc01f800d0bc9 0x12fc1224ad586e6)) (q (w 0x124430484b50dc6 0xcea371c48b0f4a 0xcee1b9836f007e 0x13b256bc3590121) (w 0x1b2256cc34f068e 0x179c35e46558caa 0x1b2602680908d7b 0x3e56482e5001d))) (q (q (w 0x148a56dc0310379 0xee567803b05c6 0x2b7625e831b096d 0x280256fc06f0ca5) (w 0x12545678ae186aa 0x2b9611d82a295c7 0x2b9e18f8325114d 0x764574c12d0541)) (q (w 0x10c4550873c95d7 0x3541f34aa187f6 0x123c115887705e6 0x23ec2a5854f0896) (w 0x232c31a88d3126e 0x116422b86450d4e 0xb8c18481230c9a 0x1dec3cd87a30dee)))) (q (q (q (w 0xe8c3d7856509ca 0x27dc3d0879d0f3e 0x2292115c7ab0f5a 0x18d447d879f0746) (w 0x1eac3ce822b0f4e 0x6a429f422b8f2e 0x193624a84d115ba 0x293e1fd8431149d)) (q (w 0x2bb64fb84890f41 0xcbc19a8a2d10fd 0x1134516c449088e 0x234c47d8a4f15da) (w 0x171c4658635111a 0x48c32687a505e6 0x1e5c3ce877b0f46 0xb944d4879f0612))) (q (q (w 0x27dc3d0822b0a16 0x2bbe24b86d495db 0x112c578c39b0da9 0x27542688123092e) (w 0x1e9c199863511f6 0xb8c3cb89a915da 0x1e84115850b05ca 0x2ae2576c79f13ee)) (q (w 0x2ae601d800f065a 0xf84222832f0d6d 0x124c35386d50736 0x1e9438382f30916) (w 0x1e6c3d184e51572 0xb942a1879d0f5a 0x27dc3d0822b0a16 0x23ec46588d30f3e)))))) (q (q (q (q (q (w 0x112235bcaed0c6a 0x1944199850714c6 0x1e5c3d786b70f4e 0x18d44bc88fb0f3e) (w 0xeca328caed0f52 0xec007833f000e 0x1eb427284930e0e 0xb9417185430f3a)) (q (w 0x115c32286a715da 0x194422c879b0f46 0x142c184879f0f5e 0x3e4fb87a10456) (w 0x112c01dc48b15e1 0x1e9c091833313a6 0x18d447d8979001e 0xb943cf8aed0f52))) (q (q (w 0x1e843cb822b0a16 0x21c2007c7af13ee 0x35443b422b889a 0x2a8411584888ca3) (w 0x1e7c1d186f7071e 0x1ebc3d687ab0aca 0x27dc3d0800f0f3a 0xe6c1198a8c8457)) (q (w 0x1e7451283e10f2a 0x111408e86508d6f 0x14e2328c44707ce 0x12ac25f858b1496) (w 0x19441cd86d50916 0x122422686b707fe 0x264447d88e1149e 0xbcc465863511a6)))) (q (q (q (w 0x1eb43bd87a30f4a 0xb94007879d0f5e 0x8ac285838f0612 0x1ade4fb87a10f3e) (w 0x1adc268864d13a9 0x8ac28582e3071e 0x28e2115c9f70f42 0x19a44de464d8172)) (q (w 0x29b2334c3fb0862 0x28e628386b78722 0x1e92525c5070f4d 0x1bc45254a638de2) (w 0x1a6443087a50a5e 0xddc1c88321062e 0x15bc55646998a16 0x16dc2da8a4b8ae2))) (q (q (w 0x24c401d89d294db 0xee31a89790666 0x1e9c55c86b90e0d 0xddc51c403b8076) (w 0x19a454b84890f4e 0x1ea43d785650746 0x276449788cb126e 0x2a3a334c79905c6)) (q (w 0x1eac34c84890862 0x1e743d787ad0cd2 0x8ac3d489d9125e 0x27dc3d0879f0dee) (w 0xe8c43846698f32 0xec3d546998aca 0x1eb4334844d0d32 0x23ec007879d0f5e))))) (q (q (q (q (w 0x1e7c11587a90c6a 0x1e8437b82e505c6 0x298c3d3400f93ee 0xdc41b9833305e6) (w 0xc8418b871b00d2 0x14aa01dc3770722 0x3a115c37b0a1e 0x3e4fb87a108f2)) (q (w 0x19a617184d113a9 0x21ea34cc51d11f9 0x134424c46b98ac6 0x1c6e28b88a71402) (w 0x12243d283250969 0x1bac22682eb05e6 0x1e9c24d83331262 0x1bdc171838f0e36))) (q (q (w 0x11e43ce83a3001e 0x1eac4fb87a10f3e 0x1ade1bb86b68e37 0xfec2188a4507c5) (w 0x122428286b690e3 0x111a35bc2e511fa 0x1adc226846913de 0x1a0c33b892f10e2)) (q (w 0x1c6c3d4889513b2 0x1e741d1800f0dee 0x27dc3d0879f08f2 0x183c0c946b78f56) (w 0xf9435482710196 0xbcc2498599095e 0x1bc43d287070982 0x1adc2a187ad09ca)))) (q (q (q (w 0x232c439899111a6 0x8cc12f40cb8f52 0x1e9417a8a4c84e3 0x2af443b84fb097e) (w 0xe941968517114e 0x111c22487a7073a 0x11a43ae811713c2 0xc243bd87a3089a)) (q (w 0xe3c3cf84790f3a 0x1b8c276460f8a16 0xe7417985050666 0x21c452785390f4e) (w 0xfec18c832515ce 0x23ec4bc860f0912 0x18d4469899110e6 0x150c2d487ad1196))) (q (q (w 0xe3c3cf84790f3a 0x27dc3d086b70a16 0xec285460f801e 0x48403781608077) (w 0x1e9c276850910fe 0xbd406586e310ee 0xe741d283df05e6 0xc944388a4f0e7a)) (q (w 0x1e8c1fd84310632 0x3c2d487ad0ef6 0x1adc28583090a86 0x21cc469879f0f3a) (w 0x17b431a89791196 0x11e430787a9112a 0x28b2065c9f70f42 0x1134234875d022e))))))) (q (q (q (q (q (q (w 0x17b401d80cb0912 0x276444a88fb1166 0x3c3bd87a30c6a 0x1e7435b850b0612) (w 0x27dc3d0879f08f2 0x44405380c2801f 0xd8429140a7821e 0x18440e740cb89f6)) (q (w 0x1ade11e82668c1f 0xf9a371c1b10a75 0xba237bc3a701a2 0x2b1a20cc4230832) (w 0xc64504470789aa 0x10b4174471b896a 0x1bc338442d886a 0x19c61e8899c886b))) (q (q (w 0x21923aec4cf010a 0x26723d6c3cd06b6 0x14e2432c2e509b6 0x13544ce48718a32) (w 0x64c2f1860c93ab 0xa8405a823a8327 0xc844ce460d853a 0x24dc2a549ef85ca)) (q (w 0x12344c149f79196 0x12fc25a4a2d85e6 0x291608e88769473 0x99a526c32d0d2d) (w 0x122c2014a4f8462 0x169a546c5630a96 0x137429d8a8f8362 0xc40874a978a2e)))) (q (q (q (w 0x2ae622684889543 0x126444a86771576 0x14641c4899d099e 0x27e4432803d05ce) (w 0x1e7c3d583a3001e 0xb94173803c9577 0xf9c04e8ad4958f 0x1a9c354864505da)) (q (w 0x94419a819295ab 0x12bc1b7809d0026 0x2b5424782f307ce 0x14ac2d5854b0a9e) (w 0x1e8c22684570d56 0x8ac1d1877b0f36 0xd841ae8488813b 0xdfc1b486508327))) (q (q (w 0xe8c222877b0f46 0xf9c00683728ca3 0x178455685dd05da 0x1944298852b041a) (w 0x15ac2b680a10f32 0x13ec245854b0aa2 0x10c3bd879b0f46 0xe8c222832d088e)) (q (w 0x19dc4ea803d0326 0x232c4c88937013a 0x1b3444a88b70d06 0x2b1c4ce84bf10f2) (w 0x3c3d78abb0f52 0x1eac3cf84e513f2 0x19461bf88768327 0x1a5c2d8852b0ad6))))) (q (q (q (q (w 0xf9c257809b0026 0x64c3d2849905e6 0x2742238445065a 0x1a0c33b8991126e) (w 0x232c36686fd116e 0x1ea425f8879112a 0x1dec3d18abb133a 0x27e4563800f09ca)) (q (w 0x1e7c3d583a30f5e 0x16fa009c9f911ae 0xf4466851b151a 0x2762458a00807b) (w 0xf426a8a8d0b41 0x3c4fc88cb126e 0x1e7c3d583a30026 0x1cf406687948027))) (q (q (w 0x87c1288262807b 0x3142b1859d0a9e 0x12bc1d189a10316 0x9fc01e4193897e) (w 0xf9c0c985a704f6 0x232c3418991126e 0x4c3d282f3112a 0x3c3d5879f0746)) (q (w 0xf64d488a68027 0x4e4fc801311ad 0xe0428385450dfd 0x24c419987a9147a) (w 0x1e9c3d5879f08a6 0x10428686528327 0x13cc27682f705de 0x133c3d2848d0956)))) (q (q (q (w 0x26444bc89e70326 0x18d41d083a90cee 0x1e8c49888951196 0x1eac007877b0f36) (w 0x1e7c22987a70666 0x1b8c3d44193897e 0x158c2d885050a0e 0x21e437e85a10b4e)) (q (w 0x1e7c22987a7001e 0x4c3d087af0326 0x98e26b800e8327 0x273c0e583a90bc9) (w 0x113c20d865d0f2e 0x1dec3cd87a308a2 0x113e276850509e6 0x178c30981230399))) (q (q (w 0x24c422483a90082 0xbdc17781e5089e 0x123425584f309da 0x24dc4bc82630f4a) (w 0x232c31a86771322 0x1eac3bd879b112a 0x1e7c00987a70666 0x98e25f81930f42)) (q (w 0x8a43ca827d1439 0x16842d385630a9a 0x13b4282841b0f2e 0x25e420187a5091a) (w 0x1eac4658635126e 0x4c3d383330936 0x3c0c987a10f3e 0x126c201419384c6)))))) (q (q (q (q (q (w 0x1a221d4c00f0026 0x158c2a6821f0516 0x13cc08981bf0b42 0x19dc49b89790892) (w 0x123444a88cb0c6a 0x98c0c983a90f4a 0x1e9c19987ab001e 0x1aaa0c9c79f0026)) (q (w 0x15142d84263889a 0x1bf429582631262 0x1eac43c8a3d0d9a 0x141c0c9879f0666) (w 0x133c00987a70f52 0x2b1c007899d097e 0x235a145c7af0326 0x12fc4ce441b85e6))) (q (q (w 0x232c4c8841b0956 0x1eac14587a5091a 0x2b1c00780130f4e 0x195428a428b8326) (w 0xd3429381e50c4e 0x12ac27684f30626 0x22dc4c8897906de 0x106c44a88cb0c6a)) (q (w 0x16a41d487a5091a 0x1e9c19981930516 0x3c2c487a30026 0x278a009c7ab0f3e) (w 0x22fc22441938742 0xa2e01289b683cb 0x21c21a6c3a30e21 0x10cc55243a19352)))) (q (q (q (w 0x27e420f879d0746 0x1e7c3d58013001e 0xd3627a834c8027 0x1b121d4c9371195) (w 0x8cc14f441b81ba 0x11461c08ab4889f 0x145617582f314c5 0x291a2a2c1b10a7d)) (q (w 0x156a313c2e90a3a 0x12ac2458655934e 0x264423c879d05e6 0x1e9425f8ac71196) (w 0x27e4285868989aa 0x1e9a34bc00f0026 0x1414283848b1402 0x1bf44c885b10956))) (q (q (w 0x1e7417988791196 0x12fc3d782e308f2 0x27e428584d50f4a 0x1a5c2b1800f0026) (w 0x1aae24a87068d2f 0x21fc1f3815f088d 0xdbc1b9833500e6 0x1e9c4ff879d0a2a)) (q (w 0x19dc2d8850f0a0e 0x225437e88b70d06 0x1dec3d1879f10f2 0x16842b187af0612) (w 0x27e4285842f0d2e 0x12aa0afc00f0026 0x145455e87a5013a 0x141428385270f4e))))) (q (q (q (q (w 0x1bf433b89910b62 0x1e7443c88951196 0x1ebc171879f08f2 0x10bc34b85a10ac6) (w 0x3c00989f90a16 0x15142d3409d82be 0x1ea44d484db02bf 0x142c2178ac7013a)) (q (w 0x27600789f90026 0x11e43ce803b0911 0x11343cf8895116e 0x27e4285842f013a) (w 0x168201dc00f0026 0x10bc01d85790d12 0x3c00989f90a16 0x4e159868a801f))) (q (q (w 0x268201dc51905d1 0x105c174409d8afe 0x14560918160882f 0x149e174851b11f9) (w 0x179a344c5650b69 0x152412a468b841a 0x191437385728a93 0x1b161aa89928d2f)) (q (w 0x1a5a371c5630ca9 0x156a37fc2470782 0x16c2383c3af0af6 0x10da37fc5b70dfe) (w 0xa8a21bc2e305ce 0x4307473d846e 0x1b9e32286e68c1f 0x169a34cc2e70d31)))) (q (q (q (w 0x1e5626b877b84fe 0xf8a3cbc2e70a3d 0xe8c1f0479b8746 0x21c626085308f47) (w 0xa4245fc8a1053d 0x233429346438c86 0x235e10f825e8a4f 0x3a4c9c51b0b7d)) (q (w 0x166c29c48d591aa 0x1ebc4d3c51d0b7e 0x266c53a87a911aa 0x3c34f84870906) (w 0x3a34fc00f14fa 0x299400747af94ea 0x1a0c33b86ca91ab 0x123425586b3116e))) (q (q (w 0x2a5c1d187a70666 0x1e9435282f30f56 0x1e7425f84cf09b6 0x176c3d0879f08f2) (w 0x1ebc3d488d50f32 0x1512352c00f0d3e 0x16842d3857f1352 0x176c3d086a50d67)) (q (w 0x1ebc3d488d50f32 0x3c53e869f001e 0x1a7e1e78584801f 0x1652352c35900c5) (w 0x2cc00446cb91c6 0x6fc0f9479f8046 0x1e9613a87c68f43 0x140a3d3c1d50545)))))))) (q (q (q (q (q (q (q (w 0x297c32447a9892a 0x235619984488f5f 0x17824e7c4c71559 0x4842f149d5840a) (w 0x118c17449e3823a 0x8140c449f988ce 0x28762458a3893ff 0x28e61e783c50ab5)) (q (w 0xa8251ec07903fd 0x7942404a6383aa 0x125451c41e58246 0x29d60ef820094cb) (w 0x29f621483a11335 0x12da546c21903fd 0xf145134aa58332 0x289e19984f2878b))) (q (q (w 0x140c27e8357067d 0x9163738244956b 0x55a373c237053d 0x25a55dc1530152) (w 0x148c5674abd8376 0x1c6c19282e8958f 0x16c256ac49514ca 0x19bc4e94aed8b16)) (q (w 0x2bc60cc81fa8cdf 0x2bce15080b50539 0x1d2a57ac063029d 0x2bde13688e3084e) (w 0x168257cc2a50521 0x16144d046718ce2 0x1ab6356854a95f7 0x20d257ec62103e5)))) (q (q (q (w 0x2c40044aff93a6 0x2c0e11c85609603 0x1eea582c1a304c9 0x259c1474af795ee) (w 0x1b0636084f092cf 0x1c7a57ccaf90b89 0x8a42a74b078416 0x158c2ef852c9613)) (q (w 0x177e2d385a5097e 0x7c2585c22904a5 0x4cc12946178c2e 0x16f42c24b0d8c96) (w 0x7c01084bc8b7b 0x235e0c588d6961f 0x20aa36cc6d90b65 0xabc1464b11831e))) (q (q (w 0x24b401d4b138442 0x2c562bc89ea8077 0x17041aa8a3b0a01 0x1952280c51b0b7e) (w 0x156c05c85010832 0x268451c85790aba 0xd5c28145018af2 0xfa432a435789fa)) (q (w 0x2c5e17983729477 0x14c258cc3010051 0x18740fb4b1b870a 0x236e0c788da963b) (w 0xf8a588cb110f75 0x5cc3904b1f81ae 0x25c590c89f0fce 0x2c9603a83709647))))) (q (q (q (q (w 0x1eca593c16f0eb1 0x1faa594c73f02f6 0x2cae415874f02f6 0x28ee51c8a3b0ab5) (w 0x2682596c1b10b45 0x176442c4a3b9476 0x2cc61c08370965f 0x2cce42282f306e9)) (q (w 0x13f259ac5d71415 0x171a59bc3570a46 0x2ce6156897d92fa 0x7f40fd804d1539) (w 0x2cee1508af3153b 0x17142e083d10b05 0x1b6636c8594967b 0x2cfe0d080dd04cd))) (q (q (w 0x2d062ae83c90b0d 0xc0a5a1c3330fc9 0xbcc3f14b4595ba 0x125425b4b478fd6) (w 0x6c40d581fa9693 0x2d3617584bc9697 0xe5a5a7c3c70765 0x26a429f4b5185ce)) (q (w 0x2d5628b853a96a7 0xdc25abc33306dd 0xbac1ba4b598666 0x2d760d0826696b7) (w 0x1925afc5790b81 0x2d86047809506be 0x2d8e19a832f10fd 0x2ad25b2c3610a3d)))) (q (q (q (w 0x158c5444b6783aa 0x1b7619286dc9513 0x2da617182e508ed 0x2d962e08b650b85) (w 0x2dae0fd81d5127d 0x28f25b6c4790765 0x1dc0044b6f832e 0x65c03c81f896e3)) (q (w 0x2c3416a41f9842a 0xe2c1c882e8961b 0x7401181fe96e7 0x97c5bbcb0116eb) (w 0x23342384b7984ca 0x11c61e8887d06b6 0x77a5a8c2e516a1 0x2d2c5bdc1ff009e))) (q (q (w 0x14b25bec1b10356 0x2e061048b7f8982 0x2e0e17289a90cd1 0x11c62e084710b89) (w 0x2a0a2e0c4cf0a75 0x25e42774b858666 0x23525c3c1c70c6a 0xba25c4c63511f6)) (q (w 0x1ab42554b8b8726 0x172c28389cc8d5b 0xc9418c86f0939b 0x2e3e26b84b6971b) (w 0x2e4618180050765 0x1a3245cc8b903e9 0x1344174468d881a 0x174c42f4b938a32)))))) (q (q (q (q (q (w 0x1f9a484c909106a 0x2762462c9b5118a 0x1d02441c48d1106 0x1cfa4dac7dd081a) (w 0x12ba5cac7c7081a 0xb9c1cc4b9785e6 0xccc4294b9985ca 0x2e76366852a9737)) (q (w 0x7ea2f8c5f10b65 0x2c411e4b9f809e 0x43a5d0c26504be 0x7fa5d1c02f01be) (w 0xd940314b9f973e 0x5440ab85c5008e 0x168c1e7803a974b 0x7fa01dc5a7127e))) (q (q (w 0x24fa5d3c1b5035e 0x66424b4ba989ba 0xa840e98b009757 0x1d40b04bad853e) (w 0xf161f683c4975f 0x1a921f6c3d10b79 0x172c4c745bd8096 0x1a262e486888d4b)) (q (w 0x2d724c5c5cb1315 0x17445c0498f81ca 0xeb616d83ac96bb 0x114234bc4a30d2d) (w 0x174452044518bae 0x26f62e489bc9483 0x2ab2387c5d70e1d 0x127c4e74aad8942)))) (q (q (q (w 0x292e2508a4a939f 0x177a262c49f0989 0xc03f45df8b96 0x14076407d80fa) (w 0x172c115407f81d6 0x3b62e78b3881d7 0xbcc1c1806b06e5 0x8ae0d584ba80d7)) (q (w 0x24ce37884951265 0x124a59ccb7b03f5 0xd4c19f4b818d52 0x2ece179884a9763) (w 0x15825dac01d04c9 0x14c54e4bb7816e 0x180431c82769773 0x212c260885e84ef))) (q (q (w 0x13ec02b81da8c03 0x1af4265463989fa 0x1af626785a28997 0x2eee366886907f9) (w 0x2ef642184c110a1 0x205a5a2cb450979 0x4ba5dfc8130aca 0xd940324bc1815e)) (q (w 0x2f16057829e9787 0x9824e2c9c5053d 0x13dc29d4bc781c2 0x2f2e1198b409793) (w 0x9c45a0819d092d 0xe8c2a54bcd8466 0x1b463688594979f 0x12ea4ccc4671331))))) (q (q (q (q (w 0xaf40c44bd1936e 0x2f560d4827097a7 0x194a5ebc3850e65 0x181432345098a12) (w 0x2f662b287c68c8f 0x3243cd4bdb8f8a 0x2e565ca87b697bb 0x2cea5efc4c10b29)) (q (w 0x67424c4be183aa 0x2f9634183e697c7 0x8cc138802304c1 0x2cf43cb858297cf) (w 0xbfc25d479796ca 0x7c5da4b3d892e 0xc8418f85a696cb 0x2fa621980e8976b))) (q (q (w 0x8025f5c2330b09 0x2bc1304bed8342 0x257c4474bef8546 0x2fce071826097e3) (w 0x9925fac1a304bd 0x6745a24bf7833a 0x1724506868897f3 0x111c54485b4941b)) (q (w 0x21e433b86fd1513 0x2a1c2d94bfb912a 0x2ff617984b0950f 0x2ffe2d1869f0b4d) (w 0x2ab44e784090b25 0x68c5a24c018b92 0x301611482549807 0xab411485f10a99)))) (q (q (q (w 0x238453645f18b9e 0x30262e48c078c6a 0x157a468c8d105a9 0xea42a7464d8c9a) (w 0x30360ca82649817 0x4543b44c0f84f2 0x71c360889c822b 0x30462bc85a28d83)) (q (w 0x13324b7c1c712dd 0x123440e46bb8d76 0x305619988189827 0x295208ac1230229) (w 0x26a42444c1789b6 0x62c0df81fa9833 0x35c06387469837 0x5440238062983b))) (q (q (w 0x77c0fe4c1f82ae 0x1eda610c003003e 0x307660e873f0192 0x308e0c780c70e9d) (w 0x1ca2612cb590f81 0xa42613c16b02de 0x8a442d46418c82 0x30ae2e589d89853)) (q (w 0xbcc616c07506e9 0x30c606b8256985f 0xb52619c1a90401 0x1d40fa46178c2e) (w 0xa3c02081ce986b 0xd942914c37851a 0x36c06f80089873 0x145603a85149877))))))) (q (q (q (q (q (q (w 0x178a61ec16d0e95 0xe8c584406d80da 0xbcc19988429613 0x1fba61fc37306e2) (w 0x1eba430c98910c2 0x175442b47af8b9e 0x119c4eb49898bb2 0x242620c4210ece)) (q (w 0x1d3a621c0930366 0x8cc2af4c4582da 0x190e3218448988f 0x1652624c333100d) (w 0xad453b48899112 0x312e2a18ba094ef 0x313625a83171411 0x22576caed0901))) (q (q (w 0x16342d94c4f8256 0x16b4296458d8a5a 0x2b741744c518b2a 0x27764ee84ac98a7) (w 0x14aa62ac123100d 0x292c536865d0696 0x15c42b7830d0d16 0x21cc1fe85950b32)) (q (w 0x232c497888111c2 0x13041568c2b0c6a 0x31660eb81fc98af 0x2b7425e8b0f0605) (w 0x249603b8924961f 0x27b262dc1a103fd 0x177262ec8070246 0x173c62e411f823e)))) (q (q (q (w 0x1f340df87e3055a 0x318621985a498bf 0x4dc0a78c410215 0x2e3e0cc8b8e98c7) (w 0xe5429e4c65892a 0x14fc101864898cf 0x1bc438283170c9e 0x158c1748b930b66)) (q (w 0x141428c855d0792 0xab42e788f7092a 0x115c26284ac9727 0x2fec0c5822108b2) (w 0x78409181fb0c7a 0x317440388810406 0x157424589d90f5e 0x203440a87830fee))) (q (q (w 0x2e4e2e782ad1726 0x16542d984bf1279 0x1bb437e8203127b 0x2e4c2b188790f5e) (w 0x2e4e40a82ad0b9e 0x20342e78c570f5d 0x204459b848b092a 0x1fdc40a88dd1726)) (q (w 0x16a43db87831016 0x10cc4d04b938fc6 0x5d4404816d0e8e 0x1bf41018a8698af) (w 0x15ec4d488790f5e 0x5d44048c570ac6 0x2022543c2ad0b9e 0x31a62198c5d82ea))))) (q (q (q (q (w 0x31a4635c4dd0b4d 0x2a1c134826d0e8e 0x11345b98a6e950f 0x5b42da87250e8e) (w 0x21e43d786fd041e 0x202462b85630af6 0x204415685cf02ea 0x12b41258c3694df)) (q (w 0x13f4301848b0c22 0x22042d985050a22 0x171c4ec86fd0bde 0x9ac15685cf10f2) (w 0x16942d38563097e 0x9a4136874718d2 0x2034543881114de 0x203c0f587831016))) (q (q (w 0x28ec2b18a1094df 0x29bc47b84950a0a 0xab42e787b71726 0x2c2a537c80f0fc6) (w 0x17c425487050c6e 0x23745df86d90b66 0xab42e785a9102a 0x12a63db88130fc6)) (q (w 0x26822f8c5cf10f1 0x17c437e85b30ac6 0x173c0ba88091336 0x14142548505055a) (w 0x203424c835709fa 0x5644fa44a98fc6 0xab42e785f18c7a 0x1edc40982290fc6)))) (q (q (q (w 0x153449c8c368db3 0x13f4301848b0c22 0x1bf42d985050a22 0x1694483856310f2) (w 0x1d1c62e84330b4e 0x9a446e826b04da 0x202c25484a50db2 0x1f8c15685cf0f06)) (q (w 0x1edc4098229101e 0x2ae2254c1eb14de 0xe6c452460387f6 0x18d447d8561100e) (w 0x1f8c27284970b9e 0x1b6618583ac8c23 0x112c1ba8371019e 0x294c22c845704ae))) (q (q (w 0x62c03381230666 0x80c0fd81fd100e 0x1ebc31b88b311f6 0x202c2e389d90c6a) (w 0x1c163db85430b9e 0x1afc2488c4913a5 0x16cc34586fd0d52 0x158c48385070bbe)) (q (w 0x317421985a50b4e 0x2374135826d0e8e 0x1844252870504d2 0x1edc3c1880b0a86) (w 0x12a43f182ad0b9e 0x177e62a863c8953 0x204c11482ad0b9e 0x317c25487b70fc6)))))) (q (q (q (w 0x48c31e44a98f9a 0x1c161078b1a8c23 0xeca537c0530011 0x29ba543c5610792) (w 0x29be05781fd16ea 0x13a62db84e90891 0x2a2647088fb1511 0x7ea55ccb7b15e1)) (q (w 0x5b43a34b7b8316 0x2efe06985dc9727 0x173c254821f0bbd 0x12a63e687e3055a) (w 0x3ba61bc4d316a9 0x31260878111017a 0x2df449680371842 0x147428b82e91672))) (w 0x205c2e185c50afa 0xc578952 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(7,1425454),(9,7708172398800220013494626989596701),(29,76171514199768163258138800),(30,9335137998015416770772),(53,12322888965331752443921),(54,122406174417886808991981574),(62,11678122127),(63,117659959230615),(66,1121530463808970968),(76,9335151511563212128460),(78,139104932790485),(83,7969948304129068834952),(101,9298240006267967611082),(117,1657393389933232205),(118,562985691509047338),(138,10469466139),(143,117570471193471488425607174),(146,76473561182725834091962572),(152,12483526811),(153,3383607),(170,1022387491137445958),(175,1121528813937426640),(196,1819509228529090594),(201,284756435538809090376894529542),(225,17780452892580513814275794922415415330),(230,10994520702001000833034),(231,10994736874783114616842),(232,10994736881380184383498),(242,316941969902793790644191576123),(252,96218677125255),(277,127558852591801),(278,11289668611578937106450),(279,11289920815357093109778),(290,4192714342501109059612010883309064809450373186),(305,123709554401361),(312,1094477526137757862),(315,247607352773361936419642425368),(325,119311374540951),(355,129206173646947),(368,14794739153262386675778),(380,12027736550504451858438),(413,100957481266341228285886534),(422,4722884453457749278807),(424,129661279064764051601571852),(427,129207784546474),(464,8892389116998885998797),(468,3039360),(469,12470404365078758055954),(470,282280555275775397087943393298),(482,14564352151),(484,133605831123122),(502,134706416558269),(510,13208413754460270772294),(513,136904701657304),(515,576527279736946744),(521,13872496542762679066649),(523,76473745650166570851860680),(524,136903762043084),(525,1040432681274515591),(530,119311441690777),(534,136903761952921),(538,247613398103517356855681761295),(539,1117015867454570701),(551,1094478076094898330),(552,13577366650333239771233),(558,2028478672963555933725056765018140),(568,1139540462124204220),(569,138553499295900),(570,1085497266327126161),(583,194620672491619),(584,194621209362531),(585,194621209395299),(596,7896044233145682206806),(601,8597223194669492920498),(610,2454431560583041301546289728946210),(612,7627077366491404415415201427030088),(613,297137347494842340577020051490),(614,1621361844068098120),(628,63145347830456800377835441619514777626),(634,2809984),(640,9335174031210683580598),(644,153825742750172195952898288657786420150278),(645,1094498417932353582),(649,2515288693821595292415957181939756),(650,1288079525166833686),(659,76473708765686172778922184),(666,130307833077937),(674,132506722107577),(676,93696068076206599713513494),(697,13724918087124272185396),(698,13724936101522781667380),(699,13724936103172250435636),(710,63145794043468081231188187460934246448),(734,13624279181),(736,1121528814205984944),(739,3539072),(750,14351864145614343323654),(751,7895782971583018524722),(752,1747451634491162658),(753,14942159955973048975366),(754,15089733908562725388294),(755,1842027226665943074),(756,3449143),(757,3023169),(758,3514655),(759,3547451),(760,4722636731286639009842),(763,2547999),(764,2482463),(765,69521204589670402100478086),(766,100616455266454),(767,3350817),(768,9298276032309361516649),(769,123709017530457),(770,1805998429646979106),(771,14499591248083033849922),(772,3187043),(773,846779546028261515),(774,1089974476467519658),(775,2150098839976533167854894153023494),(776,576510784109502514),(778,3350827),(779,316932297315487604913977245734),(782,2482304),(784,3547439),(787,76473745663681218024734920),(790,1414228693312036890),(791,1400652473420890154),(792,1400645875545751590),(794,3408000),(795,3547447),(796,1062978719843827886),(797,3383611),(798,576493741612089370),(800,18136064226218758803505166),(801,27808651491857247890653210),(802,14942313105852063088706),(803,1427696060947857442),(804,11806479192865622130736),(806,73753441168057331587858579),(807,3547457),(808,2292159900726657648031019934302214),(809,2028448957264014187361744988487686),(810,1099011914909532372),(811,1540279456911474713),(812,3285347),(813,136905372827856),(814,15052993570294320398402),(815,3318087),(817,3318091),(819,3285353),(820,9298244509318174605513),(821,76171514199766513923891408),(822,13208891140419489685574),(823,896342341883292443312474710090),(824,9298280542513307295960),(827,3514715),(829,4722929494952654798896),(831,8523350641186648252554),(833,3514711),(836,14020088512500852293692),(837,123616834470152191827386402),(838,38690090862199362336251929),(840,972895731105456151),(843,297140974714950986839901093940),(844,9335169527061703000269),(846,14056995507047899037784),(847,138554908754137),(848,1090000867430719627),(849,1544791853705740358),(850,13577366650333239574576),(853,9187573052624927908041),(854,35063091988392191936053318),(855,116560246309013),(856,136355885326525),(857,9335174030110970618072),(859,8929061901822569136274),(860,1103452285570842680),(861,297139463225707137219013705794),(862,1121530463808970936),(863,3383659),(864,32644945066125572801159182),(865,35063092006408789468790858),(866,121510599155912),(868,7674543672329405292680),(869,7626800096939074717809861051875424),(871,100617193570454),(872,316949224343254284145827381304),(873,3022976),(874,9298276039463033012434),(875,133605831188693),(876,2312442308819152052947181325836306),(877,1053908840372183095),(878,977391632407462054),(881,1094498968628002933),(883,1094478076094660755),(885,4722776358269995270214),(887,1400645325454360590),(888,1094503917638443206),(889,299616552525258930575983132742),(891,1540294300318351379),(892,4722848424660730306640),(893,1612345848116297815),(895,4237315833064303522959802078134545244209348674),(896,837771247530205330),(898,13577380161131920236561),(899,1121529913046393045),(900,13873000952519625441368),(901,101167352135815),(902,36574286196931022469922886),(903,62128917282904),(904,1540287703315832914),(905,576527276448301081),(909,1044962122311344342),(926,1094477525197996179),(942,76171514204273961841959128),(957,136904768684185),(970,136904701575321),(971,9335169527061636006076),(973,12618090910408166268950),(975,116009685147786),(976,1360181098931675150),(977,12618090910408166268998),(978,9150404751430072582169),(979,1058448728716075162),(980,1094503917571096746),(982,14832836817),(983,562985691509096496),(1072,1080959577744613423),(1073,66498742205441671552974988),(1074,9298280542513911234761),(1075,1558304301049856026),(1076,3383655),(1077,1400645875545718798),(1078,9150621011627119288416),(1079,8892375605098747134086),(1080,111225898316026437949849648),(1081,3449209),(1082,3383599),(1083,247615514018863101733507317766),(1084,3383424),(1085,576527280542253112),(1086,139103053611165),(1087,2028466291749516060052333485178886),(1088,3481959),(1089,4722884455657577693222),(1090,100617260687510),(1091,12282380438),(1092,576527280542384184),(1093,576522881690370096),(1094,3547423),(1095,1058448728514674830),(1096,828762948495417479),(1097,1094478076094898346),(1098,3506304),(1099,2351232),(1100,2547840),(1101,101167351095319),(1102,11142315338119512449038),(1103,15033565249),(1104,1094477525801844870),(1105,11437526296992653131814),(1106,1558304301049856059),(1107,1139543212648366288),(1108,1044962122311065775),(1109,1121523864993988761),(1110,1121523865665077401),(1111,851266649557827642),(1112,3514721),(1113,3481935),(1114,70374113460238),(1115,3514703),(1116,1508732266602610702),(1117,102814874558598),(1118,3383643),(1119,8965964399367460831366),(1120,3416379),(1121,8264992611671437213754),(1122,16913268865),(1123,3121499),(1124,247613398103517356856889933858),(1125,3440768),(1126,139103322218696),(1127,3481903),(1128,316932297315487604913977212942),(1129,3449175),(1130,1558304301117038618),(1131,101167351095335),(1132,963870386218524806),(1133,4722830383871055749134),(1134,1117010367546572857),(1135,1040432131183337622),(1136,3416445),(1137,1117015865104793657),(1138,14315123807345938333762),(1139,1139547611231617208),(1140,9335174031210012147865),(1141,127558852821175),(1142,103366643826827),(1143,1058448728581857446),(1144,1062978718233223343),(1145,18136064257745605194104854),(1146,1139547611231699122),(1147,1094504467595583658),(1148,3383631),(1149,3416411),(1150,9335169527061367455956),(1151,1094503917571162290),(1152,16644055165),(1153,1139547611231748312),(1154,16644055153),(1155,9187528005075795230806),(1156,138555109933185),(1157,136355549806721),(1158,16644833409),(1159,132506654916783),(1160,2842752),(1161,1044962120432017583),(1162,1040432130981970062),(1163,1089997560506671187),(1164,1134992872366907451),(1165,1117024656030490688),(1166,133046746112064),(1167,1139540461520126109),(1168,13208413754460270542886),(1169,8634085096041432768608),(1170,842269899086766219),(1171,132505111232679),(1172,576509136654090262),(1173,842274297670213779),(1174,132505715417264),(1175,3481969),(1176,576519582350270546),(1177,8966176093294126874824),(1178,138554573168849),(1179,3449203),(1180,3039547),(1181,792727552393306248),(1182,63145956582534773385556075066169983032),(1183,1135039612953886896),(1184,1135039612953501872),(1185,103366642786347),(1186,2028404386284037923462672724082694),(1187,247607957051759257103510880262),(1188,3416435),(1189,11142315338119445266446),(1190,1117021357562339383),(1191,13651153631026661179442),(1192,11437445227251558137903),(1193,1116976274834137143),(1194,9150422825756194070571),(1195,9187573055923462873301),(1196,11142297321521912561678),(1197,13208332681418425950255),(1198,129207784136843),(1199,129207784038539),(1200,1139543212648317098),(1201,1666466560019808306),(1202,139102985822269),(1203,18136064262251954405949466),(1204,1139544862318485724),(1205,136355885498585),(1206,3481963),(1207,32644945066126123295170586),(1208,11745443982),(1209,11585073225236054728730),(1210,13355929156954310008879),(1211,139104597278829),(1212,3416427),(1213,139102985756733),(1214,576493741612089386),(1215,1085497268072218825),(1216,132506722107501),(1217,1612416766616289350),(1218,905332938857906342),(1219,1080959577744744497),(1220,136355549028417),(1221,14020088508102268911676),(1222,1116927895785627673),(1223,968374537145409671),(1224,3449191),(1225,1139544861915709645),(1226,16175169744),(1227,134704738697353),(1228,1013431426757615773),(1229,136904298930380),(1230,9298280542513307254996),(1231,113643749955257344492765209),(1232,16712106200),(1233,16711876785),(1234,1914089222441615402),(1235,76473745654662473696542925),(1236,132506252378321),(1237,1094477526070509718),(1238,1094477526070542490),(1239,9335169527061367455961),(1240,8486466091509342396455),(1241,116561923940489),(1242,9150422813659485626426),(1243,119311374540934),(1244,118209782145162),(1245,1094498968359362743),(1246,563016481593032760),(1247,576511335945879578),(1248,576529479565541436),(1249,563003285842837578),(1250,8633923006042299809963),(1251,127007620407462),(1252,1099011915513651410),(1253,138554371817693),(1254,563012083009781840),(1255,2535600816102142132265419658395682),(1256,13873054995715153789016),(1257,13356005721448725102666),(1258,117269494144196338226946082),(1259,123709622419609),(1260,3473536),(1261,1396163716999209010),(1262,576517933821083686),(1263,132505110650929),(1264,1558304301117038621),(1265,14942272563556993163270),(1266,85772108693528),(1267,12765709902292852490266),(1268,13872784779737511657560),(1269,1099011914909311159),(1270,576493741612023834),(1271,9298280542512233455817),(1272,15503999174),(1273,133606435250374),(1274,576491542320398358),(1275,576524531696156754),(1276,123709890822301),(1277,2744448),(1278,70373710807054),(1279,122105197422654854925770786),(1280,129758144512204),(1281,262474119589653374185372729350),(1282,12282175623),(1283,1292563883072307222),(1284,1044962122311319752),(1285,13577380161132188991585),(1286,563016481593065532),(1287,576529479028670524),(1288,576529479565672508),(1289,8966176068551893532811),(1290,576517383058546710),(1291,9298226493270062104711),(1292,132506655146167),(1293,576529479565672540),(1294,127006881423459),(1295,4722929496601989488731),(1296,8633918497494601515146),(1297,1040455773099458665),(1298,576509136654090295),(1299,1630361895557619754),(1300,9187577559523492823249),(1301,157231907782663),(1302,13208918158718316372055),(1303,1414180314800414762),(1304,1085494518957654216),(1305,183632468197446),(1306,576493191252230170),(1307,13577744960948678787176),(1308,133605831155925),(1309,136905574211810),(1310,792729752825897095),(1311,136904768684215),(1312,544999334170386520),(1313,123709823778905),(1314,247615514018863101733507391494),(1315,1139547611231781084),(1316,1121496923670519958),(1317,309521584144435491191459954722),(1318,129207783759947),(1319,842273746773524627),(1320,1139544312227045589),(1321,1558296054712582203),(1322,1139544861982859464),(1323,103366643630131),(1324,1504258906229702730),(1325,851278747542053002),(1326,1121528814205984976),(1327,2629760),(1328,576522881958805552),(1329,1058449279075868826),(1330,1094503917571219669),(1331,8117337594290481823883),(1332,11326598117525976858630),(1333,139104395854029),(1334,517250467903359839220105896527952827875362),(1335,792729752087748750),(1336,34760602292582301121052759),(1337,183623811153937),(1338,8633913992245169733770),(1339,15089999657227778498594),(1340,15503999047),(1341,1558314197728321565),(1342,9187564045425740357849),(1343,2028456387322249135360833805762570),(1344,1558314196654506013),(1345,70374113493006),(1346,128654538793103),(1347,1094498968627724434),(1348,8458366497383761163934009743867930),(1349,2028466291749516060051783729364998),(1350,1085463728604979342),(1351,136904768684209),(1352,13577380161132188532753),(1353,4722884447410435317786),(1354,1135039063265132748),(1355,1139547611097555160),(1356,950329897300754523),(1357,1878051077896093722),(1358,792729753094414482),(1359,1932092624492707862),(1360,972878684850667665),(1361,103366642786331),(1362,127558852821167),(1363,2028466291749552949036331521163270),(1364,247615514129584100224161562642),(1365,13318846477486608433158),(1366,309519165997517732023196090402),(1367,576517382991380494),(1368,8117522258917835604108),(1369,990895282651824155),(1370,129207784259722),(1371,183623811153947),(1372,8634116660276386717862),(1373,990895282651816076),(1374,1049453074198962316),(1375,127005875183766),(1376,4722929499351238410332),(1377,114852675792886373922201692),(1378,1085494518957662409),(1379,76171292834334579537576138),(1380,76171477315286115515269330),(1381,132506990485680),(1382,12619077197077225750535),(1383,1094504467595583690),(1384,1139544311555875029),(1385,183624683593798),(1386,8966176092743431536844),(1387,7674768884196946591880),(1388,1630361895557636173),(1389,8560118009300832690321),(1390,127008761258150),(1391,2028448957264014187361744988528646),(1392,1062978719844114635),(1393,1094504467595583709),(1394,8929066404872709161106),(1395,1139543212648243401),(1396,846779545692643467),(1397,1058449279075721355),(1398,63145469524914422804438884659992690768),(1399,76171477315285565692346578),(1400,127005405601962),(1401,103366643761299),(1402,66498447057536491931697290),(1403,67707852753721205614714937),(1404,94910011955220149545811994),(1405,1135044011537137876),(1406,1950085030084952078),(1407,896344759033901351275193958474),(1408,98416425255046),(1409,8966135548799832473746),(1410,1040432681274695830),(1411,6862837375892594237487),(1412,111829918476942290041921591),(1413,11437499272096421175334),(1414,316932297315487608762469318694),(1415,1040455773099180175),(1416,8486511180284925698087),(1417,11585118260682304167978),(1418,9335174031210079281335),(1419,1504258906229702670),(1420,569517102982069618609310728327),(1421,13577380161131920097297),(1422,576486593645559822),(1423,1540279456911474743),(1424,1835152),(1425,1008920677552586888),(1426,183623811153967),(1427,138548666663009),(1428,100065759469622),(1429,126458870825062),(1430,136905574121649),(1431,1135039056150757441),(1432,1504264404458881038),(1433,100954161410866409458188302),(1434,1657386792527921249),(1435,1135039063265132714),(1436,1053944579198673062),(1437,846779546095444138),(1438,8634121186418619629703),(1439,824256600088977543),(1440,1135043461848514738),(1441,7181262912),(1442,1040455773099180166),(1443,126458199072832),(1444,1094503917638443174),(1445,12416573610),(1446,127008760971335),(1447,121510397894802),(1448,123159598211216),(1449,1085495068646342832),(1450,1139543212648366256),(1451,1504261105521393734),(1452,1504261105521393678),(1453,183631797108750),(1454,111225640025577860217970735),(1455,1139547611231781052),(1456,6493956555211755569288),(1457,247615514129579596624601300998),(1458,101167351849095),(1459,1058470169796796554),(1460,138553297805468),(1461,76171219011303095710113958),(1462,123709286932626),(1463,96768768483463),(1464,788210208870621318),(1465,123709286916241),(1466,96768768532615),(1467,806241102067851402),(1468,6789226074625692450954),(1469,96768768688167),(1470,128655344214191),(1471,111225898316026438285582384),(1472,224308023345251),(1473,9298244509318174744777),(1474,576519582283071502),(1475,4722852930459850465327),(1476,576519582350270490),(1477,1085484072456257681),(1478,1094503917571219657),(1479,136904701657263),(1480,963886882651439303),(1481,117657945423937),(1482,9150548930945954291766),(1483,1612345848116207654),(1484,131955691233424),(1485,1135035757280059467),(1486,15200693639618629533776),(1487,96768768655499),(1488,1089973376754573478),(1489,972895729361297543),(1490,9335043396579684941968),(1491,15637799054),(1492,1135044011470176432),(1493,128658095595687),(1494,6936818041062713122950),(1495,157233317101590),(1496,14027415690),(1497,1135033558256771143),(1498,136903225057464),(1499,1094498966211616915),(1500,792729752087707787),(1501,13614242124081880907846),(1502,9150639029324163661929),(1503,117570471175457089647689738),(1504,85772310077578),(1505,130302598029450),(1506,846779546229465235),(1507,968375087236792473),(1508,8892389116999019921579),(1509,9298276039463032807607),(1510,76171477315285562806436023),(1511,13651113095330339184727),(1512,8560329701026528804998),(1513,122106119917489475364864029),(1514,1094477526137757873),(1515,1089950282312196177),(1516,9150404784419448447030),(1517,9150675031733708955702),(1518,12618090910408166268953),(1519,113643749955257346237980728),(1520,1058449279075877039),(1521,133056142172327),(1522,1932092074401251350),(1523,1094477526137757831),(1524,75263934283242612441890950),(1525,9298262511619103187123),(1526,824254950485901447),(1527,6899911046516069187731),(1528,8670987630975357599883),(1529,968375087236792467),(1530,1040432681274720431),(1531,127005942538390),(1532,1040455773099319430),(1533,601692661014597148005957599258),(1534,1612345298024849446),(1535,1135044011537268920),(1536,511805451490984386646572047264784639754274),(1537,8523413693229625106566),(1538,11437499272096421175318),(1539,21270183533374755776493231665146462242),(1540,2535600816101810032318700660949026),(1541,576524531696025650),(1542,101167352111254),(1543,100617059246230),(1544,1139547611231748280),(1545,1035891143395270746),(1546,123152483745867),(1547,76473745668184818726019297),(1548,1085491220020134100),(1549,96768767647783),(1550,117659959230487),(1551,8117486230120816607376),(1552,8633913992795529732231),(1553,8486186851289478258711),(1554,100953939833753197487767566),(1555,15033565209),(1556,9150674997644418801715),(1557,28455182449),(1558,183623408468015),(1559,1504258906229653551),(1560,1396163716999208998),(1561,97318524502158),(1562,166029477404710),(1563,1139543212648358064),(1564,138554573168781),(1565,118207768879242),(1566,123155503644737),(1567,100953940049925980071526414),(1568,8302030247994227081244),(1569,114358941237388),(1570,126454038577217),(1571,1099011913835569335),(1572,534854781291855221996496420998),(1573,837770698042949747),(1574,1044962122311319761),(1575,842259452384067718),(1576,62481180045575623294736281731837919280),(1577,1040455772965273766),(1578,117653516017691),(1579,2709868610381293281637412962896395218210463830),(1580,1058442681200525451),(1581,824255500577259655),(1582,123159664312385),(1584,1121530462734844057),(1585,4563997770212103571511408359211094),(1586,1121529913650503855),(1587,1085497267669303441),(1589,136905372663992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087246,get4 s2087246 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087246 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b72444c4c11111 0x317e4068199092a 0x165437a892f1415 0x146c1748c5f0982) (w 0x43a37ac8090a0a 0x30840d6815311b2 0x2df459c8365086e 0x20542be86f50a3e)) (q (w 0x20442e285630af2 0x10de25488170b86 0x122426083770da1 0x146c17489d718be) (w 0x290c43d46d18a0a 0x10dc368851f06ba 0x158c2bc88150afa 0x205c2e188110b8a))) (q (q (w 0x170c2bc88dd0952 0x20442ec84a9102e 0xef42bb44378fc6 0x137421685a68aef) (w 0x1222368c27f0a3a 0x266c4d046f5872a 0x20542bc8a470a3a 0x282e26d8b5291b3)) (q (w 0x183e19983350c1d 0xdd41dd834b0db1 0x183c529844b06e2 0x19dc2f7829103c2) (w 0x57444a85c7116e 0x89c114812301a6 0x7f40df89ec8777 0xb541dd816100ce)))) (q (q (q (w 0x202c3fb88790c96 0x201c09181eb0f06 0x5c439287b7042a 0x9a447488dc8777) (w 0x22542f683ba8c1f 0x176446c88108777 0x204c30783bb0baa 0x1d1c3db87cd0452)) (q (w 0x59c3b3846902da 0x5d440484a9102e 0x17c43db43bb8fc6 0x12221ddc7cd0776) (w 0x10cc2bf86d996e6 0x9a446e8c6111b3 0x204421986f491d3 0x1bd62ea85d9102a))) (q (q (w 0xa9410a8c57086d 0x11a447486f50776 0x5c439281670ece 0x5d4404816d0e8e) (w 0xeee25488170fc6 0x10de0b882150e49 0x18dc0df8b7b1615 0x10dc2e38a3516f7)) (q (w 0x1bd41dd88130452 0x11a4403812311d2 0x20243a387250ece 0x5d40b6817102ce) (w 0x12a440b87b70f9a 0x15e42e143bb8fc6 0x12a6114863c886f 0x166237acc5d0fc5))))) (q (q (q (q (w 0x141425f85b70c06 0x1c941ca853d0a7e 0x80c10482071022 0x21e43d786ed0dfa) (w 0x1772301c2ad0b9e 0x9340b04809838a 0x1ebc44a85df0bda 0x201c09182ad0b9e)) (q (w 0x23a6199896e849b 0xa444ea80d31011 0x17bc110822702c2 0x171c2ef824d0bda) (w 0x1e0c40587f7112a 0x201c09182ad0b9e 0x205c3f187b700ea 0x9361dd87cd0f3a))) (q (q (w 0x14f4496836105d1 0x18be31782528bbf 0x47a404c1c7101d 0x33c5df411b8236) (w 0x7140c68944823f 0x10442404bbf8382 0x25f60e3897c9843 0x140447a880f043e)) (q (w 0x317e5aa881098af 0x80c10485c11021 0x71c27781f10a0a 0x315c2458495101e) (w 0x18d42e389790c42 0x15dc2a84c57901a 0x1824374848f0a9a 0x14022bbc5e10bce)))) (q (q (q (w 0x18c44514c69892a 0x49e09388068c63 0x80c25f84c118bd 0x3400a81f5095e) (w 0x317e10181f4802b 0x1b2636c00d1289 0x2e411c406d80e2 0x201c01f844a80e3)) (q (w 0x12542b0839b128a 0x19dc3c1880b0fee 0x95c006821f112a 0x1e740fb87b70c6e) (w 0x1f342e386210776 0x31c628b853c98df 0x81c4088725072a 0x95a639c2030412))) (q (q (w 0x4cc4348945002a 0x192c0e281c110ea 0x203c63982d50c2e 0x17543c1880b0fee) (w 0x1fdc0364015831e 0x56412b41338f06 0x186c46085e90522 0x27fc09989590c32)) (q (w 0x89c00a81c70c2e 0x17543c1880b0442 0x31cc4044015831e 0x175400a8b0d0c5e) (w 0x1b345ae4015831e 0x145c0f8881110ea 0x31b2099c50518e6 0x13c40fb8257007e)))))) (q (q (q (q (q (w 0x171c4bc86210c6e 0x1414099880f0c6a 0x202c3fb82850b8a 0xa940c785d50f06) (w 0xaac3b384690552 0x22644514015802a 0x17540c780150267 0x7c652f82d4802b)) (q (w 0xe5430bc4d30a7d 0x82410388110e4a 0x20342ea81f10406 0x20543f188dd002a) (w 0xeec3ce824d0dea 0x31ba0f8c7cd0f6e 0x146c1748add0316 0xa1c15485d5092a))) (q (q (w 0x237400a880d050a 0x17141dd879d102a 0x1d9c23485c30afa 0xa9437a87e30556) (w 0x1edc114881303e2 0x2e1a142c24d0f9a 0x203c2f086090922 0x8a42e28505050a)) (q (w 0x542ea87831016 0xeec3ce881511ba 0xa9c15482a50f6e 0x7c4155876708d2) (w 0x1bd412687e30f9a 0x12542be8c52850b 0x204c1d4854c850f 0x1784304848f050e)))) (q (q (q (w 0x1e0c40586310316 0x158c407880d0baa 0x186e08f85e08753 0xea40e2889904aa) (w 0x31cc2e285c30a36 0x1e0c40587f7101e 0x5623480150baa 0x178a099c5d50265)) (q (w 0x27d451a809b024e 0x6340c487830fee 0xa1400a81c70266 0xaa415582a70ece) (w 0x23742ea81f1054a 0x1f343c1880b0fc6 0x9341dd879d0f6e 0x7da00ac8150dea))) (q (q (w 0xf342ef409b80ea 0x4ce310809a824f 0x258a0f8c89702c1 0x70430d42858916) (w 0x28d40f881c50753 0x1d43c1880b0fee 0x12fc4ee8c568bbf 0x2e4c2bc84330b42)) (q (w 0x10dc23487668c37 0x27b2155c2a50556 0x202c3fb861b177e 0xaac62a87b70f06) (w 0x186e10f88f50916 0x10cc2d086d1182d 0x20445c9862f8af2 0x1d1a30dc61b0bb2))))) (q (q (q (q (w 0x1f8c3db826d0c1e 0x1d1c31788108c1f 0x18c616a816d0412 0x954408862f1839) (w 0x17a432586310bb2 0x186c147863f0c76 0x1edc62a82ab0c1e 0x8a42f842ab8fc6)) (q (w 0x201c09185de8be3 0x1edc2f882a70452 0x12dc14280848be3 0x63c49b880d120e) (w 0x25cc4b3863f0316 0x2044114843318aa 0x17c42ec8b93059e 0x8a42ef40858f6e))) (q (q (w 0xb4c62a87b71026 0xaac409808504d6 0xeec3ce87b70f9a 0x1f8c00a86f5049a) (w 0x2164358b0a802b 0x18b422981231511 0xccc529424d8246 0xaae1c68b8a850b)) (q (w 0x2dda167c1c70519 0x68c582825f173e 0x177e5cf8b788777 0xc0a2f8c48d0aa1) (w 0x6e4475460f804a 0x18b61c9897e8c37 0x14fa143c51b050d 0x222a268c4d10726)))) (q (q (q (w 0x18b448f462f8982 0x18d44bc84f28c5b 0x12aa31dc48d0c63 0x137c174463f85de) (w 0x21a62268a529013 0x2e82435c33312e9 0x2af429f4875832a 0x14644ca48998432)) (q (w 0x19060e3864091d7 0x1e7403a88eb101e 0xab44eb80611132 0x1d9c3e68c55102e) (w 0xe540b6874702ce 0x1bd43f181710e4a 0x2b2c2828a0e91eb 0x119c174821b120f))) (q (q (w 0x23d4244844d08c6 0x5c43b38725072a 0xab42e786f502ce 0x23d63f187cd102e) (w 0x226440788e90f39 0x1f344eb80610a32 0xe5429e8505100e 0x241c17448998dea)) (q (w 0x1224226846308ce 0x1c943a383951132 0x59c0b8816d0ece 0xab447a820318aa) (w 0x1bd43e688170b9e 0x29ac4eb48998fc6 0x11a41ca88e98912 0x5b43b387250e8e))))))) (q (q (q (q (q (q (w 0x1f8c44c816702e2 0x2d400448998dea 0x40403b826118c6 0x24c082802b01fa) (w 0x275c0308215012e 0x9a43d748f58912 0x29bc0a749078f9a 0x42c088808b011a)) (q (w 0x2fc10a8907123f 0x5447a848716e6 0x1c940b38767102e 0x1bd40b6874702e2) (w 0xb140a949078fc6 0x2d94040804d12c7 0x318a4b3c1b11886 0x3f40808081009a))) (q (q (w 0x25c04981050056 0x12244eb806112ce 0x20541348602820b 0x1bd43f187cd102e) (w 0x42c06281f08c07 0x121c5b980bf0c06 0x241c3ce8075020a 0x1f3462a85d9002a)) (q (w 0x59c3b388991022 0x5b43a381710e4a 0x2e82082c7e30dea 0x2dcc2bd8603835e) (w 0x9f42448c610b4e 0x1c9400a81050866 0x1bd40b6874702e2 0x9e448f41058fc6)))) (q (q (q (w 0x23d42438b73017e 0x41410182090f3a 0x1d9c44c8811002a 0x1d1c0b8872502ce) (w 0x4163f186f502da 0x202c3fb8c091029 0x1e0e40b82ad0f06 0x9f4483c4e10b4d)) (q (w 0x226440887cd0f06 0x118c1748309089a 0x1d1c082848308ce 0x1bd40b3876702da) (w 0x202082c0150fc6 0x310c1b38a05067a 0x2be219ec0610a36 0x186436088c10a0a))) (q (q (w 0x203c0e3889d0666 0x275c3ce8075067a 0x1bd400a848911ea 0x1c940b387670f9a) (w 0x1f8c0b6874702e2 0x18660188110867b 0x2dcc05f878384f2 0x82419e491f890e)) (q (w 0x1d1c48f88f50f3a 0x5c40b687670e4a 0x1f3462a880702ce 0x204437a87e3002a) (w 0x1d9a00ac1051132 0x54234833d82ce 0x5637a87e3020a 0x1d7a01dc03b0a75))))) (q (q (q (q (w 0x29a4117410584de 0x22660d085de845f 0x12ea47ac1d315d1 0x17d4094491f85d6) (w 0xb6c1f341298002 0x7fc00745f585ae 0x19c0c581ef12cf 0x2bf42e341ef8406)) (q (w 0xafe32382be92eb 0xea323c2f312b5 0x2dba01dc21b09ba 0xe04398495b842a) (w 0x6bc132497f8706 0xcb40df82c693bb 0xbcc61781f70962 0x135c25d42c7831e))) (q (q (w 0x29a62e5882e94bf 0x7ca4e0c4531381 0x1e9439f4a6f80ea 0x26343a147a592a6) (w 0x1e14094495392a6 0x26361ec8c1c8253 0x2a2610a819503fd 0x2ba60ca86cf03fd)) (q (w 0x43257cc5790ca9 0x214257ec03104fe 0x1cba586c8570a2e 0x9825aec7310a2e) (w 0x271414e4b6f84f2 0x137410d853a938b 0x1c725bcc6d116ef 0x14fa5c3c73504de)))) (q (q (q (w 0x1d41b94b8b89be 0x1cdc22987269727 0x305e1ea86ae9813 0xb6c3fc89310ff9) (w 0x22ac07089dc98a7 0x249c1324c5584fa 0x2c5a493c2790436 0x2c2245cc18f1172)) (q (w 0x251249cc9731272 0x87c31e4945838a 0x318e0ce8ba098af 0x31b6251849f0b25) (w 0x2e82637c1a90a75 0xccc3974be397c6 0xa9c2bb883098e7 0x2efc415828f18d2))) (q (q (w 0x1e1c41487bb031e 0x20d40e0882d0ff6 0x38452445778b12 0x1ee22bbc18b0aee) (w 0x194a524c80701ae 0x140974bbf823a 0x2bac4504c758006 0x305c0884c77853e)) (q (w 0xc002813498f3 0x31f609187b098f7 0xba263fc061029d 0xcc04b4c81817e) (w 0x169c47386029907 0x239e0d682648c07 0xbe24aac95510a1 0x250c0fb4c858616)))))) (q (q (q (q (q (w 0x9e4550494384a6 0x7444ac82f89543 0x278c2f286130cc2 0x74616b811d0242) (w 0x184e0c1818103ed 0xa8234bc3130d2d 0x1e8615282cd0f42 0x9624acc5171059)) (q (w 0x1b40c446ef8dde 0x704113822102c2 0x22544f6863d0bda 0x582036c2ad0b9e) (w 0x22542f6863d1136 0x25f446b81f68383 0x89e2e38621038e 0x2fe244dc11302c1))) (q (q (w 0x32141ba48d7892a 0x58408f833506e2 0x17840898661023f 0xad415b87a114ee) (w 0x14440c44bf980ea 0x158c41789e30b66 0x22ac2d284cf02c2 0x238c57b826b049e)) (q (w 0x6345fc82d504d2 0x193c31086fd03ea 0x171c43c85ed116e 0x1fec3c38829112a) (w 0x20ac41a881907b2 0x1eec462807511b6 0x2bde0ba800f08f6 0x6fc151813d15f9)))) (q (q (q (w 0x7dc4a180c5043e 0x20ac0c7825704a6 0x18dc31084270f2a 0x109257ec00f0b8e) (w 0x4245918bf9871a 0xa8c0a0813d0062 0x250c10f80c5037e 0x1d4451825703ee)) (q (w 0x2d3209ec1670ed6 0x305427983750916 0x197c4f1811e8283 0x47e03a89ff13aa) (w 0x63c08f85711279 0x2bf4419813d031a 0x59c16682d10ed6 0x188431b86ed0dfa))) (q (q (w 0x171c43c85ed116e 0x81c4178729112a 0x20d457b82030412 0x1fec3c38829118a) (w 0x11ec03a881907b2 0x47e0ba87bb001e 0xfe2238c9c708e1 0x16542ac8833084e)) (q (w 0x78c15f82470476 0x12ec25e82d5097e 0x58406f82ff049e 0x2bcc14e81131176) (w 0x7d40df818b0542 0x193c31086ed03e6 0x171c43c882b0bda 0x1e1c41488db112a))))) (q (q (q (q (w 0x230c3dd87d100ea 0x2de441741e38ed6 0x227c0f1890d0bb2 0x25620f1c5a902ce) (w 0x230c415862d0282 0x1dac0c5818f03da 0x18dc4b68167027a 0x171c4ec88b70c42)) (q (w 0x243441988e3112a 0x81c417872916f2 0x16a40f182030412 0x11ec03a87bb023e) (w 0x47e0ba87d1001e 0x9f445584dd105d 0x17f209ec90d0bb2 0x1d40fa81418316))) (q (q (w 0x38400781e38c3a 0x5d423d811f027a 0x9f426e88aa83db 0x2a845fc8926848f) (w 0x81c394824f81c2 0x3c0f68209105e 0x47e0ba811f08f6 0x7b60dc81ab096d)) (q (w 0x1eba15fc4270f29 0x59c3b5455991c6 0x20ac15f85588c3b 0x20d446287bb11b6) (w 0x3c23d811f00ea 0x9a40e0455982ea 0x1d441a82ad0f5e 0x156400788190246)))) (q (q (q (w 0x70608f8175118a 0x27b431e80d31289 0x1e1c414806d0ab3 0x1b610282ad0ff6) (w 0x1b4316c24f0f75 0x824103882f0e52 0x3c46288350382 0x11ec40c811f0246)) (q (w 0x3054360406d82ea 0x31a45af882d0a0a 0xa9c0e289468383 0x7cc06780d30552) (w 0x193c310816105aa 0x238c44a85c70bda 0x1eec3fd87871052 0x71c2bb81f4854f))) (q (q (w 0x28d431085ef126e 0x20c411485c71196 0x236c41582a70382 0x16a440c812300ea) (w 0xb4c04241c18f76 0x20ac2388a5c810b 0x20c4042818b031e 0x176441786d116be)) (q (w 0x1eec03a81c1121a 0x20ac6348830810b 0x1eec46d82a70952 0x20ba0e0c641105a) (w 0x24342ec8427152e 0xa94320882d0382 0x20640918075010a 0x4f407081e2810b)))))))) (q (q (q (q (q (q (q (w 0x11ec08f800f010a 0x1562042c06d02ea 0x22542f68161059a 0x20a4102812300ea) (w 0x243431687fb0f0e 0x824417881916f2 0x1b404282070e52 0x3c0ba847b023e)) (q (w 0x2161b1809080db 0x308208fc2f307f9 0x64c223413d86fa 0x9fc63541938892) (w 0x78e28c84748383 0x8161e683d30211 0x1542082c1050eed 0xa9e11482078746))) (q (q (w 0x206c3c287f91191 0x156c038855c8553 0xb4e50288d680e3 0x9e41b1c8e7021d) (w 0x11d6457876288e3 0x16a422684550b86 0x63c0e3809a8ab3 0x7da2bbc5c70c42)) (q (w 0x1d4617864709d6 0x188444a88b7031e 0x18b64ec88810b8e 0x12343f88ad11011) (w 0x14fc282851d09da 0x80c3f783770a7a 0xccc46d8b3106e2 0x18b43f180750fca)))) (q (q (q (w 0x27644b68895116e 0xa941de89c08c5b 0xde42ee82a111ca 0x6fc0e480a30226) (w 0x279c1b8830b05ee 0xccc1ba81f71386 0x18b43fa80750fca 0x19dc31085770f96)) (q (w 0x1fa444a85c7116e 0x1e640c787e10f02 0xde63f584970fda 0x225445b8075058d) (w 0x276444085c70c42 0x1fba163c7eb0f66 0x140c4b0832d1662 0x15de2138902877b))) (q (q (w 0x12fc2bb8b551235 0xef42458499095a 0xbdc0e845778fd6 0xdc41ba8a5306fa) (w 0x1bfa0e8c45313ce 0xc3c1b4848115da 0x141425684b10a86 0x140c27f848b0932)) (q (w 0x114c0e8832d065e 0x6fc0f085770fea 0x1f9446d81f70406 0x220416387e300ea) (w 0x19dc45886210dfa 0x171c43c89d9116e 0x1f843c087e9112a 0x1ecc3f5818f0fce))))) (q (q (q (q (w 0x1e643f3837909ca 0x7020e8c06d0f66 0x1fbc486847b084e 0x7443f382c78bae) (w 0x317c04a41d180da 0xde653c837485ef 0x74444a88b71686 0x18b6036879900ea)) (q (w 0xddc28284d30a71 0x2cc41b884ed0fde 0x22544ec88b712da 0x122c03a87e70666) (w 0x1fb40e8862d0fca 0x2cd2316c06d0f32 0x22dc3668379149a 0x11ea320c89510f2))) (q (q (w 0x1fba15fc1d1057e 0x12dc25f864109a6 0x140c0df81f70316 0x22dc3cc8379065a) (w 0xde62e38621112a 0x30dc320c21b1641 0x5842b483a88cbf 0x8a4091854d0526)) (q (w 0x15444578a568527 0x5a408984430ec6 0x17b43cc807502c2 0x1f2c4658937112a) (w 0xc3c4e885588753 0x198417c8411027a 0xea406780d30bca 0xcd423d83d90526)))) (q (q (q (w 0x1f9c3f087810fd2 0x22c42f6879900ea 0x1bb42e385ef112a 0x16a4465893710f2) (w 0xe0459883730fca 0x12943f3865f0fde 0x22dc3f9879900ea 0x64a067c7f1112a)) (q (w 0xa7c089816101a6 0x114c4e0813d054a 0x225445886770bda 0x8a43e587e50aca) (w 0x1fd42b2854d043e 0x122c24a87f1019e 0x1fa4465893706f2 0x1d43d987e70f02))) (q (q (w 0x1b415f87f30f32 0x1f9c163862d03a2 0x2aac26640cf80da 0x12ac19b837d0322) (w 0x30bc58b86f71106 0x2204459848d05e6 0x34e46588d313b2 0x34c0c9cc550fc5)) (q (w 0x1f9c3f087810a4a 0x1e6406780750b12 0x2d0c59840d380da 0x276445980d30fde) (w 0x1b43cc87e700ea 0x74603a879881a7 0x188c062811b02c1 0x62c0c8821304ca)))))) (q (q (q (q (q (w 0x89c44e81f703ce 0x17b44ec88cf038e 0x2c545d44213912a 0x1fbc10987cb17aa) (w 0x1e0458b806b0702 0x22cc24b87ed0fc2 0x1f8c3cc87eb13b2 0x34c3f881d118aa)) (q (w 0x1fac06787e704fa 0x194a069c06d0fda 0xcc41be8191073e 0x1bdc44183e1066e) (w 0xbcc2028c2f162e 0x232c46989d91166 0x1fbc1278720844f 0x2e14127cb310706))) (q (q (w 0x89c3f187e50666 0x1fa403a89d91166 0x89e3cc87e10f02 0x1f2c2b189e90425) (w 0xe041cd89bb0ab6 0x234c1b9806b07c2 0x276446586ed1166 0xbcc3f0878110f2)) (q (w 0x89c3f881d1080a 0x1fcc06784970fce 0x1fac3cc87ed01a6 0x93c1b840d380da) (w 0x1f9419989d91166 0x1f9c0e880d30fc6 0x34e03680cf0fda 0x13ec3f785170075)))) (q (q (q (w 0xdcc19687210702 0xee1798c2f00d6 0x1e6413e87e713f6 0x7440c9806d019e) (w 0x1b406987eb019e 0x249c3f741d18932 0x1c841bb8381018a 0x234c035837307ca)) (q (w 0x1e644ec88cb1166 0x101403a806b85e6 0x84e3f987eb0f32 0x1fd42828565143d) (w 0x225445b83bd09fa 0x6fc0a081f6844f 0x1f942e38621044e 0x84c3f180e100ea))) (q (q (w 0x1fc424c81d10fe6 0x34c3cc80cf0fce 0x15542d1414180da 0x12ac0c584bf04be) (w 0x220401d848b0962 0x2764179827d1166 0x1e6403a81930fce 0x1faa01dc0cf00da)) (q (w 0x1fcc3f3840500d6 0x34c0a0803b00ea 0x1b43cc80cf0fd6 0x14142b78a1a80d7) (w 0xcbc04f84ff075a 0x279c09e8447065a 0x5842bb87f508a6 0x7dc0918203037e))))) (q (q (q (q (w 0x8cc0c587cb03ea 0x150c3f48bc704ca 0x1a6c3f187e501c2 0x220445988cf10f2) (w 0x17b431a88fb13b2 0x1ac3cc8279112a 0x50401d87f300ea 0x1fac06787990fce)) (q (w 0x1d8a01dc0d300da 0x91c23d406b82d2 0x1b43f385d70fde 0x2fdc067803b121a) (w 0x278201dc0cf01c2 0x9e401d406d88aa 0x111a01dc0cf08f6 0x33e1d1879b02b2))) (q (q (w 0x34e09083390895 0x15420a0c0e1157d 0x5a43af41938886 0x175c2e6885882d3) (w 0x1f640e3884c83a3 0x89e58387d88427 0x91e59b85550545 0x22127c5f902c1)) (q (w 0xa4e130870b01b2 0xafe14f88ed025d 0xb1e3a9817b0fdd 0x5d417cc16f0e85) (w 0xce61798844866f 0x3021bcc03b066d 0x58c3bc437d8156 0x5cc0b787148753)))) (q (q (q (w 0x11f40f58378877b 0x54c1e980c0880b 0x744d543d3829a 0x1f7c09188268823) (w 0x13361ad846e88ab 0x15663ef81c710a5 0x140a2b4c2691379 0x1304203457783b2)) (q (w 0x21e42d58b9c8bf3 0xe042608a410e1e 0x18b6269893e8c47 0x194e3b081170f9d) (w 0x82c32fc6d31635 0x1b062838a1a8cc3 0x1b460ce81b5096d 0x2082369c1d90011))) (q (q (w 0x21ac3b847879316 0x7ac43047af8ed2 0x2186124898c9053 0x2f12382c5d90e09) (w 0x17445bf48838162 0x4f62e9813c9147 0x193224fc49f0995 0xb9450544cb846e)) (q (w 0x180e13d86028c9b 0x2702094c7f90251 0x31b412248c38b9a 0x23262ec8a6c848b) (w 0x27ba092c57d0249 0x172c33d431f863e 0x9362e6824c8cf7 0x20b246bc38306e1))))))) (q (q (q (q (q (q (w 0x82c39748e58a0e 0x1f32109c1c70426 0x103443d47cd936a 0x58c0b5871691cf) (w 0xbcc40e48ed93ca 0x2c5a481c3e50f36 0x1034203491b870a 0x203c2068750927b)) (q (w 0x251611880089287 0x251e406840d0e9d 0x1cca4acc0b301d1 0x6fc148496180d2) (w 0x15b62b6822c931b 0x47a4dac48d023d 0x8c45f949c19322 0x27560ca8b9e93a3))) (q (q (w 0x26aa4f0c07718b1 0x157a4f2c233110a 0x5d43f749e987a2 0x8c44428a4e93df) (w 0x27fe05e8106910b 0x1aa505c3af0abd 0x5d43f5406b82ea 0x1fb443387e4943f)) (q (w 0x6140c38550949b 0x17c61d185f0949f 0x295e17983331859 0x2752535ca6b05d1) (w 0x9d44cf49d5842e 0x2a5e0e5829094db 0x2aae10b819503f5 0xc6618c831d0219)))) (q (q (q (w 0xc7626f89b30655 0x1c52576c0b5176d 0x11ba0bec17d02f6 0xd142624af78dae) (w 0x15c42b7848113ce 0x21ec203869b11f6 0xd1622988790c6a 0x131646082ad0499)) (q (w 0x295234dc1b103fd 0x282a4f3c2e30a36 0x314416a4a0b8afa 0x2bf61d8856094ab) (w 0xc7c1cc4b07846a 0x2c6e30d8c62962b 0x242591c48d0d59 0x83c5484b4380ca))) (q (q (w 0x1c7438287c2841f 0x2d36267871a9523 0x23422f5c5eb05a9 0x30c0844b55854a) (w 0x2de628b8a0096bf 0x1eca501c2dd1405 0x172442c4b7f92a6 0x23544134b9d8ba2)) (q (w 0x1e1c40f4bb790a6 0x17242e588568f0f 0x5c40b38716978b 0x2f5609184468e2f) (w 0x2f525c4c1231711 0x2d442664bf39222 0xef4613874a899b 0x20b40ba87ec877b))))) (q (q (q (q (w 0x2fe60ba87e496a3 0x262a610cc3d0fcd 0x30541568a53118e 0x1f9c4178819105a) (w 0x309e45e88d4918f 0x31563b181630e85 0x1ce262cc1670ee1 0xa244c54c5f82da)) (q (w 0x19dc37e84f111aa 0x30ac44a887912da 0xa2619985070b96 0x1e1e3f282ad0f0d) (w 0x79234ec8210d3a 0xccc0ba87ef0702 0x79623e869d16a2 0x2fea142c2851041))) (q (q (w 0x1b5c23b469d98ae 0x315e571849506c2 0x31a617182e508dd 0x5f43a581770e51) (w 0x1ca623c8b2082fb 0x1134642c1230d39 0x321e23c82ad118a 0x1fb258ec18f1639)) (q (w 0x8d40044b899712 0xf1c2374c8980f2 0x141429e855f06b6 0x16dc10c821f0ac6) (w 0x1bf4007828f0b6a 0x1a4c45e81c70bde 0x48c19988d50c86 0x1ca4462844d16a2)))) (q (q (q (w 0x11345c482ad08f2 0x2062321c479118a 0x11e4321869397f2 0x12541b08af68c87) (w 0xf444d0472995c6 0x8640f1846f117b 0x18540e78a3495ef 0xedc1d6865d014a)) (q (w 0x7ac10c81e308de 0x4f419a832f0076 0x22c41588a5317aa 0x18d444a869d11f6) (w 0x13942a1844d07b2 0xea5c4c12308f2 0x2e243f9847915ee 0x1f843f38b21066e))) (q (q (w 0x190c4628c870fd2 0x190e23c869308f2 0x265257bc39b17e5 0x2fce1ad8b8986c2) (w 0x17ee00280b10bf5 0x1fd2643c4dd147d 0x11e4645c83502ea 0x1fb2321c643191b)) (q (w 0x23ec34e88d5055a 0x323e22681230c6a 0x46615981190d39 0x73a144c2890509) (w 0x185451a816100ea 0xeb432e80a5013e 0x103c19a832f0562 0x48c5298bd5049a)))))) (q (q (q (q (q (w 0x2134428870f027a 0x314c144882d1072 0x22342f788fb1162 0xf642e38635112a) (w 0x113423c8bc50a86 0x162c4e6409f8c86 0x73e1c0870f0d82 0x209440f84791032)) (q (w 0x113404f824d9042 0x2ab204fc643178a 0x1c3c09e8b35081e 0x1fbc3f587e70982) (w 0xab415787810fc2 0x21e445886cd190a 0x18d2144cbc5112a 0xa2441987f3098a))) (q (q (w 0x2f1422684790e52 0xcea144c09f0c86 0x62440e866305de 0x1414288857115c6) (w 0x16dc2da82df06fe 0x225447088b71192 0x1fe4272844d0c6a 0x2f1415687851036)) (q (w 0x1ca2157c8251042 0x90c2ca42b388f2 0x103c5258aad0b6a 0x20643118b35027a) (w 0x22c436686ed08f2 0x18d444a887911c2 0x13043c287f9089a 0x2f1404f82b3103a)))) (q (q (q (w 0xa2441286431042 0x315c4fc8728813f 0xa2604f8c8f0d56 0x2941d683150c7d) (w 0x2f543878a350772 0x1f9c24581bf0246 0x13ec27f87ef0fd6 0x1284156834306aa)) (q (w 0x286c2da846f0a0a 0x11e44d0856307a2 0x23ec4708991191e 0xf6414486351196) (w 0x27c3218543089a 0x11441758a1c813f 0x1afc4978b5709da 0xe0437e870311f2))) (q (q (w 0xa26199898b0a0e 0x1fba159c0b10e01 0x27c177c5cb0b9e 0x5cc397409f8c86) (w 0xee623c8692875b 0x5c439b409f813e 0x27e04f8c8c88a3 0x317a262cb9d10bd)) (q (w 0x794463462382ce 0x18fe0ba883283cb 0x239441746438fe6 0x1a764628c848cc7) (w 0xda43d9824b0961 0x87c5298481178e 0x9a447d88b11322 0x18d444a88cb146a))))) (q (q (q (q (w 0x1f9c3f58123068a 0xab415887810fc2 0x122c0df88c50d3a 0x92e32184fb09fe) (w 0x1d243f2817b1031 0xd1638782c68563 0x79409382191641 0x24243d683fb089a)) (q (w 0x120c634843d0076 0x1f92093c09f079a 0x1ca45f9824b055e 0xfec226843d024e) (w 0x11bc1b08c690d8a 0x49e04f83cd0906 0x14e424b859b0ab5 0x23140f2424b8cd6))) (q (q (w 0xa16142884c83cb 0x792157c33313a5 0xf3423783610496 0x11341fd83e90f5a) (w 0x79604f8483024e 0x87c19b80ed0fcd 0x120c29c859b0abe 0x92e27f81bf0f5a)) (q (w 0x113412583451841 0x794093842707f6 0xd8463483e90d8a 0x27c1e6848308de) (w 0x26641d48758824f 0x796093809f0842 0x2162125ca990da9 0xfec226870f132a)))) (q (q (q (w 0xd8409388350f5a 0x27c1e681e508de 0x20942ea87e4813f 0x24144c487ee824f) (w 0x1ac30e87e683cb 0x20b460a8a52868b 0x2c0c05885608753 0x12c60708c0e8903)) (q (w 0xea230ec4790076 0x86426843a99222 0x1dc10a808e89a3 0x36c06f800900ba) (w 0x23ec5ea839b07f2 0xec1a282fb0c6a 0x24341d483370066 0x2b2a335c4791642))) (q (q (w 0x36c084469d8432 0x38455046ab817a 0x2f541cd86ab1606 0x19ac24b863511f6) (w 0xea419b887d0066 0x2434141809f089a 0x1a4c23c83451642 0x2bdc4e4466b88f2)) (q (w 0x27c2268ae30b72 0x7a419785128d8b 0x103c59a853114a6 0x1c3c26086cd0cee) (w 0x1fbc43c88950702 0x5d43f487e10fe6 0x145c34e41e9943e 0x1e40c58028881f))))))))) (q (q (q (q (q (q (q (q (w 0x242568c3b05fa 0x280427f848b03ae 0xda433642fd8066 0x14142dc852b0ab6) (w 0x103c417886d05fa 0x2f54529839b065a 0x1aac36686771322 0x2254465803b0066)) (q (w 0x5b4415874b10f2 0x206441987e70d8a 0xba4590890d089a 0xd14236846b0cd6) (w 0x1c217ec09f08f2 0x2b8c24a861d0b72 0xcdc01d840f03d2 0xba418482fd17f2))) (q (q (w 0x2c841a2846d08d6 0x19ac2728479121a 0x27c2d48283089a 0x175c2ed87ee83d3) (w 0xda623c834485fb 0x7a4207c5791341 0x1d40f841e9813e 0xd1420e88cc88d7)) (q (w 0x20aa20ec09f03d2 0x2b9c5c6882f0bf2 0x1f9c3a582750752 0xcdc48683fb1066) (w 0x107443e846d084a 0x113404f81e90906 0x107423684250562 0xac60f4809f0906)))) (q (q (q (w 0xac4211887d0839 0x1fd204fc09f03d2 0x7a6480885f0baa 0x3152158c47908e5) (w 0x158c33743a98c46 0x18d4360893112f2 0x59c3fa441d8666 0x59c3f244238ef2)) (q (w 0x2f14262446d8ed2 0x209c2e787e488e7 0xccc5408770895b 0x59439044c5888a) (w 0x141c2e58a1a8a27 0x175e03a8b1c8b73 0x1d43f58b1d0f65 0x19ae47a88be8c47))) (q (q (w 0x1f42336c3c713d1 0x11e4337c7cb02ea 0x69451e469d813e 0x241d8855e8d83) (w 0x6645788b9f052a 0x19ac4e585c10d62 0x2c8410c86c11176 0x170615884790d3a)) (q (w 0x772362c8a11441 0x14c627470180ba 0x1d2a381c893089e 0x11e43f3816d0076) (w 0x170443ec47906f2 0x11e44988b508b83 0x11340f486d50736 0x22fe2e084970dae))))) (q (q (q (q (w 0x11bc1b08b771641 0x125c36b88bf08f2 0x19aa2e0c3b90b82 0x2c82335c8f5189e) (w 0x107441748bf80f2 0x1fba463c835105a 0x7a43fa87ed083a 0x7a422688c702ea)) (q (w 0x1a92463c5c108f2 0xe0435f86cd059a 0x10461386cc8d7f 0x185434581cd0d4a) (w 0x274c27884910d52 0xe0415b82b50d7e 0x1f4419982890a0e 0x1f4c3ef87cb0fb2))) (q (q (w 0x7ac252877f0fae 0xbfc0d28a5e839b 0x74c05d80088513 0x12ec2aa8b4b07ee) (w 0x66426b89a10b4e 0xa2433581450292 0x2ec2a989a08177 0x5160cc8a5e8177)) (q (w 0x11e40e680bb07de 0x12f205dc44d0a86 0x2e3a0d2c2ff034a 0x231c2e0809f0176) (w 0x198c41a40bb8562 0xa2619b8c20839b 0x11e405d85538076 0x18560b687488177)))) (q (q (q (w 0x209a05dc0bb0771 0x113423988c7049a 0x2cbc3fa424d8b82 0xb1c41743b985de) (w 0x11ce4f7882e858f 0xee46458b51083a 0x107622685c108f2 0x273447084c30dfd)) (q (w 0x206c3fc86350e1e 0xd0c1c085070b96 0x113423c846f1032 0x209c2c486d70a86) (w 0x20742e08821103e 0x2ec24b824d083a 0x144431282108177 0x5d43e542118c0e))) (q (q (w 0xd841aa88f0849b 0x1dc266853e883b 0x7f40cb8009035e 0x952261c21703f6) (w 0x1eec47183fd0d22 0x84429844cd9056 0x13040b980eb166a 0x1f843f5813d0702)) (q (w 0x13340ba87f50fd2 0x1b3444a88b103d6 0x232c4c885e910f2 0x130c239864303d2) (w 0x157c245821f046e 0xf4436b83cd188e 0x107423783b7078e 0x11340ea84790e52)))))) (q (q (q (q (q (w 0x1cb209ec69d0176 0x308c129421182e2 0x94e46585e913ea 0x94c3dd817b0e7d) (w 0x2dfc4a842538f4a 0x17a412987eb0f66 0x157c10f82539196 0x2fcc23783c707a2)) (q (w 0x242409e800f0076 0xe0605d84790e52 0xb6c0528335045d 0x22ec22384490016) (w 0xa9415a829f0226 0x29610f81850a86 0x29416a8209058d 0xbe43f340a58f4a))) (q (q (w 0x23ec3258c8b014a 0x242431a887904a6 0x27c226800f0076 0x1ca409e869d0562) (w 0x2961c080bb08f2 0x4f61e383d1188d 0x311c117c3f513c9 0x1a74052813d0b0e)) (q (w 0x94e0b8871e814b 0xac642285d70f85 0x188c163c1751841 0x744534883485f3) (w 0x11bc20c88bc83a3 0x6fc46282f88703 0x107427f803b001e 0x19bc1c0836106aa)))) (q (q (q (w 0x2ec39480a5013e 0x824537409f88f2 0x2f9c4e886d28703 0xd841aa84ff04f6) (w 0x29434e813d08de 0x1a4c04f80bb08f2 0x5c4393409f88f2 0x2ee0b387b2814b)) (q (w 0xf1e160895b0cd5 0x2c841e3803b058d 0x27c1b4869d08d2 0x107610a8b20858f) (w 0x5cc39083c706f1 0xda423482c70fce 0x224a04fc09f0d3a 0x1f2a163c44f00a6))) (q (q (w 0x2c821e3c76102ce 0x38c004444f811e 0x2e7a071c267131e 0x11be0ca8a3f036a) (w 0x974004801d0401 0x745f644c38462 0x17064d3899a899b 0x136e32684db151d)) (q (w 0x27417445d7885e 0x170432d86078a3a 0x1fc22ebc5d7119a 0x175e2eb885d0b9e) (w 0x21742bf86070b7d 0x26a421487f10b9e 0x3a303c38f13f2 0x7f400746258d36))))) (q (q (q (q (w 0xe540b287328c9b 0x5962eb86070eea 0x125c26785450d79 0x1a0c1f245458a32) (w 0x5de0bb87368baf 0x26a44cd85450cb5 0x173c3f145458ab6 0x1a8c1f04607902e)) (q (w 0x19be5d9884b0cc7 0x173c5a386630fd5 0x29f425f86070cde 0x122c20f83fb092e) (w 0x13b419984ac8cc7 0x3341f1868112da 0x1d0c3f687b3019b 0x1d6406687c8895b))) (q (q (w 0x181c25685cf10a6 0x1af424a850504f6 0x122c4d4866314ba 0x189c219841f07f6) (w 0x3362a2839b085e 0x12b63e485cf0f65 0x15163a185cf0eb1 0x198e42585cf0fd5)) (q (w 0x33620f80cd0ca9 0x173c3ac821b02ed 0x19be0b5872082ef 0x5dc10d86918e86) (w 0x10bc313843316a6 0x33660c80cd0b36 0x324256827d0a89 0x10a4244417781ae)))) (q (q (q (w 0x5b43374627819a 0x2ac11c827d0a8a 0x15ec2d283d70abe 0x1d40c589668a8b) (w 0x220458b84af00ce 0x1a4e17983771166 0x87c62389db0959 0xf9c1cd855f0a8a)) (q (w 0x5dc34986330d02 0x291c303866305e6 0x189c1ca8a290a6e 0x169425f826908f2) (w 0x15ec4ab84290b42 0x2682066c165019a 0x12b623b81778af6 0x27e425683610cb5))) (q (q (w 0x594242848309b6 0xbcc1f34165819a 0x8400b832a895b 0x23344cd84da802f) (w 0x336066816508ca 0x136e1c485331401 0x203a29bc1af03f5 0x201a2a2c333187e)) (q (w 0x246a303c81d162e 0x2ecc255462780d2 0x196e02e814e8c67 0x3a2331c1b110e9) (w 0x2b6a340c003000e 0x1a4e0ce84d304f2 0x25a34ec1750fe1 0xf92351c1090f5a))))))) (q (q (q (q (q (q (w 0x13404046a585d6 0x1afe0a580968d7b 0x301a369c35d09fd 0x53a37fc5cf055a) (w 0x1b2607d80fd0d92 0x25a387c0071771 0x1ca6030814f0202 0x25c23d6c50514c1)) (q (w 0x22f600788b183aa 0x231e0bd803b0ea9 0x30c2472c9d70911 0x79c2f348f98bd2) (w 0x231e46388308bcf 0x2fba482c79b0fc9 0x68c25e49518462 0x101620287e692af))) (q (q (w 0x25c650084650b89 0x1d0a4c4c8bb18ed 0x1c8410b803b02f2 0x243426e8b770a76) (w 0x5f20bcc7e705fa 0x2ddc29d82170076 0x176c2ec882f09ba 0x18920bcc90d02f2)) (q (w 0x259a0bec06700ea 0x14fa4b3c06700ea 0x7024ccc4dd165a 0x147461e89a7885a) (w 0x5e43f385d9105e 0x2d1a4e5c90d118a 0xcda4e8c2eb096a 0x269c3a189cb01e2)))) (q (q (q (w 0x272c17e85db0a3a 0x5e648688c502f2 0x170217ec4dd0d65 0xbf617e8483090e) (w 0x1706243869f1331 0x6c429f83950cdd 0x150c17e85c10b4e 0x17060bc80cd09ba)) (q (w 0x5ac2448b730e41 0x15fc0b1876308d2 0x17041dc81791342 0x30445be87988bb7) (w 0x48c26b833312de 0x22bc16084970fda 0x1954282851b054a 0x1f945238579086e))) (q (q (w 0x22bc0918a4c8cdf 0x1f942df85c30a36 0xa9451788ae8d67 0x146c1ab8971037e) (w 0x1c6c3f5848d0fda 0x158c2cd854b0916 0x17bc47d89490d66 0xe8c3cd86850cfa)) (q (w 0x58c3b1866f0fe2 0xfec241899b0852 0x17041dc82ef0bb6 0x1f9423c87e30192) (w 0xd4c244416382f2 0x12343f6851b09f6 0x233417483a30d5a 0x12fc27087f10932))))) (q (q (q (q (w 0x2d1c04e85630af2 0x26842d383b90fd6 0x10cc13f81c10f2a 0x11e43f181630e86) (w 0x29aa04ec1790fca 0x58e17182e70712 0x2e4a01ec8090079 0xddc45982ef85d6)) (q (w 0x229c36f84bb001e 0x134c2a581a9042e 0x1fc424c83a3186e 0x2804245803d14a2) (w 0x11e43f1851702c6 0x7940f481790fca 0x1a0c3d143b9813a 0x152c35686e10b1e))) (q (q (w 0x28244e887eb091a 0x1f9423c87e30746 0x2d1c591458f82f2 0x163c25f84d30fd6) (w 0x15f43f8849b0746 0x1f9423c87e305ca 0x7940f487f302f2 0x158c1dc87ed013a)) (q (w 0x5e404e81e51832 0x163e24481788773 0x11d6091811708e9 0x11e42c789d11465) (w 0x25b4276848b1166 0x1fb419985bf0a0a 0x7a40f283b912d2 0x17060bc87e5013a)))) (q (q (q (w 0x1fac0fd8c2f001d 0x170426981b5035e 0x22cc4b684f1037e 0x16fc28284790fc6) (w 0xee44b487ed0666 0x1f9404e81e903ca 0x29cc39045c182f2 0x163c45b8377072a)) (q (w 0x156c24584ed0d8e 0x112c1cd83a30fe2 0xccc23a85c10d1e 0x25a42e185050fda) (w 0x11e43f183b90b7e 0x24040f481790fca 0xea21dcc09d03ca 0x14fc0d981b1014e))) (q (q (w 0x1184466848509be 0x7a40bc83b908d2 0x1a421dcc09d03ca 0x14fc28e821b13ae) (w 0x2740f281e90a72 0x163e0bc83b9090e 0x125c5388a390fe1 0x29ac63885050fda)) (q (w 0x137c0da87eb132a 0xfec243858f09a6 0x2740f481e50772 0x5e43f284790fc6) (w 0xee61d1844a813b 0x2122289c5130ec5 0x1b0c172848d1462 0x150c1d1849b0b06)))))) (q (q (q (q (q (w 0x163e19988150ac6 0x86c2e0c1710e69 0x15f417484df16a6 0x2c34412858f10b6) (w 0x11e428e851705fa 0x171428285d90baa 0x135c504458f8b86 0xccc361848d108a)) (q (w 0x147c426849b05c6 0x204442a83a30a0a 0x19be0b687528bb7 0xba427085a704fe) (w 0x15fc2ed851b1336 0x163c0f28821086e 0x11e42e285c30ac6 0x5e4234809d0bb2))) (q (q (w 0x176e219866e8b1f 0x215449c87c30c06 0x1f6409185630af2 0x176c4d0467d9042) (w 0x2742ec81e50cfa 0x7960bc8479002a 0x26642edc4871341 0x35c61488f28cfb)) (q (w 0x6545d587c700e2 0x3c10b8b390316 0x19f4586833312de 0x1f7233ec5050246) (w 0xbf4093468f85fa 0x25a42df868f0cfa 0x79423c80150bb2 0x49e0bc809d0baa)))) (q (q (q (w 0x2a3a33ec4330381 0x137429c853b090e 0x14f41ca85c08d1f 0x1f1a2e0c5d5036a) (w 0x15f442d8ba11272 0x14ec4d481a90362 0x1f7409185c10a72 0x158c2dd82fd104a)) (q (w 0xb0400a81e5024e 0x175423c858f054a 0x49e0bc8469013a 0x17540f2c1670eed) (w 0x49c04e817905fa 0x17060b387728b1f 0x2742ec81270b1e 0x173c0b38778824f))) (q (q (w 0x11422c7c127013a 0x173c2ec8859072a 0x150c43289f90912 0x7a42ec885902ca) (w 0x2742e78179024e 0x5b43ac41658b1e 0x7a40b284330b1f 0x5e404e85cf024e)) (q (w 0x49e100800e813b 0x2dfa0b2c2c10689 0x5b43f741798f4a 0x1c02b8ae483d3) (w 0x133e2678a088bab 0x176619b816d0fcd 0xf9a356c3a3088d 0xd4c50046b38746))))) (q (q (q (q (w 0x87c4ed46c389f6 0x9ec0ca85de8d8f 0xbc617884aa8dbf 0x1222370c0d9157d) (w 0x103432b471b93f2 0x46622d81188caf 0x1e965878ba7096d 0x169424189931335)) (q (w 0x23ce0c5809a918b 0x22dc0b083df06e9 0x243604e86349203 0xe8c49cc44b11f6) (w 0x15141b849698666 0x25be1d18c0a8a8b 0x115c22580d3177d 0xbd417688fb08b2))) (q (q (w 0xccc37586351262 0x128c24e89f681a7 0x60c0c384f292e3 0x25c416b80d289e7) (w 0x25e427983a30dd6 0x3a069c3330c6a 0xdb41f344f3975e 0x264e225897182c2)) (q (w 0x2d9c45d873d0931 0x2bc44f081f90012 0x7e600a81d5042a 0xa2e132828b0b4d) (w 0x266603c802b0129 0x2401881b913fd 0x22ec29f88f5175a 0x1f8c19e82191332)))) (q (q (q (w 0xd940ea8520867b 0xc40d7809703f6 0x1f8c0b387670582 0x86429f853d067a) (w 0xcf41ca86f4867b 0x5b43f1433d802a 0xcf619e87470deb 0xec1ca81b90a7d)) (q (w 0x272e37a8747067a 0x25a4f4c1670fc5 0x23924f7c05d0062 0x2541b2803313f2) (w 0x27bc0404a1d8126 0x275a514c03b143a 0x7404b810f06ca 0x14f450e8a290056))) (q (q (w 0x27a43b3803b072a 0xcf437a87471396 0x21c084433d8436 0x2762043cbad029a) (w 0x2d2c0df86f5934a 0x205c01885070222 0xcf440880870582 0x27a43b38015013a)) (q (w 0x120c63f89d6810f 0x203c1998086934b 0x2f4403808103f2 0x1d9c0b687470012) (w 0x31fa043c7e313d2 0x85464141f988ce 0x272e0a789f9090a 0x52c0198bad0211)))))))) (q (q (q (q (q (q (w 0x6ac0884a1d93f2 0x239410a808d03fe 0x21c00a89cb143a 0x2405e81f9134a) (w 0x1d9c3f1816d0e8e 0x26c43db49cb93d2 0x6ac13c88d10976 0xc0c08882690372)) (q (w 0x23941528391011a 0x7e605e81f902a2 0x52c01988830211 0x5404e81f913f2) (w 0x1d1c00480bd134a 0x8244f4876702da 0x272c3ce80751022 0x310a0fcc33d0fc6))) (q (q (w 0x21c0fc814f090a 0x1d9c00480bd134a 0x1f8c0b6874713d2 0x27bc0d88110810f) (w 0x53c4fc84850066 0x1740b68747134a 0x7e63f189e90ece 0x237425d85f91019)) (q (w 0x10cc4db8265102a 0x52424483fb0d92 0x6c4048804f0542 0x27bc0d481b50366) (w 0x1740fc80bf16e6 0x27419e8811010e 0x1d1c4f48767002a 0x2032027c7e302da)))) (q (q (q (w 0x2d9425d87b711b6 0x12240818087836a 0x7c0108067013a 0x1e43ce80970406) (w 0x2fc5b9802b0122 0x1d9c3f1816d0e8e 0x43a0a4c04f13d2 0x740a48c410362)) (q (w 0x13c0158091012e 0x5b43a380bf16e6 0x5264f487670fc6 0x524030814711c9) (w 0x27a43b380bf16e6 0x5263f1816d0e8e 0x20340a8818f16a9 0x25425d8209090a))) (q (q (w 0x1edc0d881b90f3a 0x7406e869b02fa 0x4241348023004a 0xac0a489a50222) (w 0x20440b68747009e 0x1d9c3f1809d067a 0x11ac312404f93d2 0x4240628023003a)) (q (w 0x44c04e84870222 0x1f8c0b687470056 0x27a43b3804f1176 0x6c40834149802a) (w 0x1840488097003a 0x1d1c015814911ca 0x13c45d87e302da 0x52600a89e90ece))))) (q (q (q (q (w 0x50c084801d0121 0xac0a48c41090a 0x22ec3f1816d0e8e 0x544f48767009e) (w 0x40c043879c8293 0x1e4010801f0406 0x24404b848900ce 0x2fc09d813f16e6)) (q (w 0x5b43a3802b0292 0x5404e804f1176 0x31744f487670fc6 0x5c43f140158fc6) (w 0x225200ac0150e4a 0xe3404b404f813a 0x84181408780c2 0x4fe01d84388277))) (q (q (w 0x52628385cb1421 0x27320fcc09d10f1 0xc5c09d433d8982 0x66430b81ff0972) (w 0xccc37a446b89a6 0x1896155853e8973 0x2932364ca910f65 0x29240b046f5923a)) (q (w 0x1f041d188668ecf 0x89a3cec7c50f72 0x84e0fa81f70426 0x1972113c3fd0fd5) (w 0x283a3dbc37f06f6 0x12ac4224815855a 0x234624a8ab490cf 0x23763b981670fdd)))) (q (q (q (w 0x247639881710fdd 0x74c10089a580ee 0x5c439849b1832a 0x8c4004869b00f2) (w 0x65460687ef1362 0x7a60f487529363 0x26c60ca89b104cd 0x97c4e5c27903d1)) (q (w 0x68445d88dc93d3 0x130a4f4c2a313d2 0x27a412e8201134a 0x13426149a59362) (w 0x26ea261c25d0402 0x9c40d1879f092e 0x7a24f4c1d303aa 0x7a24f7c00901b2))) (q (q (w 0x74c12f8b0101ba 0x272e4d289b11396 0x74c4e581a113dd 0x20824d2c9a51362) (w 0x252448649b181a6 0x1dc40b387ec9397 0x1e8c52483e493df 0x634187887e941f)) (q (w 0x1d7c2038a25163e 0x59c3b08271020a 0x6040c588950d06 0x636465887318da) (w 0x9c40b080d70f65 0x28463b187cb022e 0x28440b3818d0eed 0x7cc44e818b0392)))))) (q (q (q (q (q (w 0x171c310888d03ea 0x7943f9418d813a 0x6360c689ee8393 0x1f620f2c46d002a) (w 0x153244ec8210246 0x8a451a4a118aca 0x28a610b8af0943b 0x1cbc2a8848b17e1)) (q (w 0x1cdc1d180d31396 0x11e416087270e4a 0x274305889f0e2e 0x9c4399821f0e42) (w 0x1c52518c19504be 0x244488a3382da 0x1c8412f82311462 0x9e45194a31832a))) (q (q (w 0x15ca518ca310e42 0xab440a85b30786 0x216a2b9c8790dfa 0x172c2e48855019a) (w 0x172e0d6808e819b 0x229a51ec35315ad 0x2d9a453cc71036a 0x85403b8af10932)) (q (w 0x2ec252ec8b103aa 0x4ac0a64a6180a2 0x10ac218852694d3 0x2fe4234881894e3) (w 0x23643934a7388da 0x20d2539c17114e6 0x31840744a8f9662 0x6d436f4a91883e)))) (q (q (q (w 0x2a6612d823317fe 0x4fe1f88be9027d 0x272e1d189cb0a9d 0x23342e283850f59) (w 0x10bc1de44398872 0x2ffc4d283cf0872 0x85c51885a70b46 0x27414a8a89036a)) (q (w 0x8cc44c84cd0406 0x251407280dd16ca 0x39423d443984b6 0x266c48344cd928a) (w 0x133612d82e3099a 0xea40b082c11565 0x225400785ed00ea 0x105c17380c1013a))) (q (q (w 0x13f452f8498882f 0xba428d85c5052a 0xbf420b88c50afe 0x9740628231119a) (w 0x8cc12d802501ba 0x1eb64148a6e882f 0x25444cc9350d85 0x171c0df86210f5a)) (q (w 0x135c26e8499156a 0x2741198bff036a 0x105c5b28019001e 0x251412d8439099a) (w 0x153c58b8916882f 0x1694244856306ee 0x208a2a7c90307f6 0x153c423884f14ae))))) (q (w 0x1d41d4801513f2 0x3c4a488d3116e 0x27448688cb112a 0x87c20b849b097a) (w 0x37412e80c50466 0x96c4a2802501ca 0x72c4cd0872 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(7,1425454),(9,7708172398800220013494626989596701),(10,1753174),(11,8560262142083443318919),(29,15033811097),(30,9335137998014946902220),(39,428),(53,1278049),(54,1558304301452582941),(56,1099011914909302966),(62,11678122127),(63,117659959230615),(66,8154397742011788673160),(67,8892253978219175354504),(76,9335151511563212128460),(77,166029410254886),(78,129),(79,16309264599),(82,9664413761),(83,7969948304129068834952),(93,12214255645),(101,9298240006267967611082),(102,1089994813539852402),(103,104584701487576381735501911),(105,4722929496052166516823),(113,7932924208295196278922),(114,75263934148117583069634698),(117,1657393389933232205),(118,562985691509047338),(130,9150404801458388541468),(138,10469466139),(140,8965694149300729634845),(141,14351864159359312551942),(143,13208413754460270772311),(146,76473524289237686672859340),(147,93469629595694),(148,27202970889757340920266758),(152,12483526811),(153,238047421874214),(157,117661167575183),(158,1094496219781619895),(159,616559731612153773378461909126),(160,127008022913177),(162,136904701427887),(164,563013732679901244),(170,1022387491137445958),(175,1121528813937426640),(177,139104395993293),(178,139103254847675),(180,100066027905078),(187,136905506881749),(188,136351656902713),(190,12416499727),(196,1819509228529090594),(198,2765623197962095648077575222174873820256919566),(201,111829881506892948152139803),(210,1040455773166362759),(224,136905372663961),(225,17780452892580513814275794922415415330),(228,16644276344),(230,9298240005718076661856),(231,38690238458684245478744156),(232,138554573062273),(241,1085496716571312273),(242,337600488032556663782955568455574995984398),(244,16107372656),(246,15503999161),(247,3288653839),(248,70370489188366),(252,413),(258,995412625906122888),(259,13651108582384393183282),(263,13577380161132188672017),(264,126453501706305),(265,747788327911460538984306098190),(275,108207346902780901425987648),(277,127558852591801),(278,11289668611578937106450),(279,1094492921112518839),(290,511805950012342414503419243233543486767170),(291,623995835472481667524687380634),(293,5111781311830288920194593298546779),(294,12483043386),(295,166577756618766),(297,102264245592122),(305,123709554401361),(312,1094477526137757862),(315,247607352773361936419642425368),(322,12766227891567956033595),(323,76473598089726430331855014),(324,1835160),(325,75264192524140601371189414),(329,828762948696744074),(339,111829881506892948957519927),(340,3320792277422692532268),(341,132505379938449),(343,13356005721448725102683),(344,72544035498877165318299690),(345,102266997989527),(351,846779546229506194),(355,1094478076094898315),(359,11585037196439035723823),(361,8966176092743229956249),(368,14794739153262386675778),(375,183631797157935),(376,13208337187768711700553),(379,747778653221185014048957448206),(380,69521499588924903080189994),(382,139104932995297),(396,7416487435122425118868),(398,596752388752168830615831494801),(399,1135044011537080521),(411,1245281),(412,1080990361923018823),(413,100957481266341228285886534),(414,4612231016111888195664),(418,1835164),(422,4722884453457749278807),(424,129661279064764051601571852),(427,129207784546474),(433,972878686863958166),(436,1761436),(444,15033811041),(446,116560246276245),(448,1360149214235320362),(464,8892389116998885998797),(468,1278104),(469,12470404365078758055954),(470,128652524994657),(476,12765664862997775466522),(477,1040432681274704047),(478,15033630864),(482,14564352151),(483,12483526714),(484,133605831123122),(489,6936682921528885657740),(502,134706416558269),(510,13208413754460270772294),(513,136904701657304),(514,15032909871),(515,576527279736946744),(519,139104933011672),(520,8965959893569615552647),(521,13872496542762679066649),(524,136903762043084),(525,1040432681274515591),(526,15033835695),(529,16912711804),(530,119311441690777),(534,136903761952921),(538,247613398103517356855681761295),(539,1139547611231649980),(551,1008903083084841096),(552,138548129792065),(554,138550948364315),(558,2028478672963555933725056765018140),(565,8892371099301103141039),(566,1278042),(567,1121515066753409163),(568,118759537975446),(569,16107962480),(570,851248505401376795),(576,8966135548799832473751),(583,194620672491619),(584,194621209362531),(585,194621209395299),(591,36271648864101102147436578),(596,4722884429816101527578),(598,1540287703248683030),(600,118209782341785),(601,8597223194669492920498),(604,576520133112717354),(609,56524034381555443589931159),(610,104580717175522187203534930),(612,7627077366491404415415201427030088),(613,9003105611335123452051),(615,9187564043226314358984),(616,1085494517279613073),(621,8892389117548709028049),(628,63145347830456800377835441619514777626),(633,157241839927318),(634,2809984),(640,9335174031210683580598),(644,153825742750172195952898288657786420150278),(645,1094498417932353582),(649,10470162496),(650,1288079525166833686),(659,76473708765686172778922184),(666,130307833077937),(667,128104917229738),(674,100953940049993600305070094),(676,93696068076206599713513494),(681,1835182),(684,9298212957725321977899),(692,833234658661392472),(694,757657087291571744494617780242),(697,7545373322991838050063339166851124),(698,13724936101522781667380),(699,1058470170803527819),(710,63145794043468081231188187460934246448),(711,138548666662977),(732,563013732679901276),(734,13624279181),(736,131951865233473),(739,3539072),(741,792725353370075276),(746,8929138465216331464843),(747,1932092624492609558),(748,15033630745),(749,136905574064337),(750,14351864145614343323654),(751,828762948562706598),(752,1747451634491162658),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887045795744981026),(756,3449143),(757,13614273622888107409456),(758,3514655),(759,3547451),(760,111829881547431942942285874),(762,188022327369750),(763,2547999),(764,4722911480553876947000),(765,69521204589670402100715667),(766,100616455266454),(767,3350817),(768,9298276032309361516649),(769,1139547609419432119),(770,1805998429646979106),(771,12323460986806060318734),(772,3187043),(773,846779546028261515),(774,1089974476467519658),(775,117661167575191),(776,576510784109502514),(777,166029410197518),(778,10201284673),(779,132506654998704),(780,972878684850651281),(781,127008761127095),(782,14429905049),(784,3547439),(785,8486321999411614703658),(786,1085495067773632657),(787,1504264404861640721),(790,1135039612953878704),(791,4722911480553876881456),(792,576519582752784426),(793,886441238941028775907484778583),(794,3408000),(795,3547447),(796,1062978719843827886),(797,4722884455657577725994),(798,576493741612089370),(799,136354475212865),(800,16175071409),(801,16644833400),(802,14942313105852063088706),(803,13208332681419566800943),(804,11806479192865622130736),(806,96768432914478),(807,3547457),(808,2292159900726657648031019934302214),(809,102265050841115),(810,1099011914909532372),(811,1540297598853333017),(812,3285347),(813,8117274542246028517515),(814,15052993570294320398402),(815,576522881690107921),(816,576522881690099729),(817,1089973376687415471),(819,3285353),(820,9298244509318174605513),(821,8965964399368870273158),(822,133605495578802),(823,131951596798017),(824,9298280542513307295960),(827,3514715),(829,563012083009585200),(830,136905372737689),(831,8523350641186648252554),(832,117657945956491),(833,3514711),(836,14020088512500852293692),(837,123616834470152191827386402),(838,38690090862199362336251929),(839,136905372827873),(840,10201727040),(841,8892371075659052818577),(843,2434178864865653283477311055216692),(844,9335169527061703000269),(845,101716570980494),(846,16241279073),(847,138554908754137),(848,1090000867430719627),(849,547222695745580433061920735368),(850,1540340479873966102),(853,7969961800084342595720),(854,12765664863547799822362),(855,116560246309013),(856,136355885326525),(857,12618090910408099020822),(859,8929061901822569136274),(860,1103452285570842680),(861,297139463225707137219013705794),(862,95667914662022),(863,66800826230520022209536136),(864,1040428282691068039),(865,129758144512209),(866,73450877460084016599351430),(867,1396214296614469687),(868,13577884602226021564470),(869,7626800096939074717809861051875424),(871,100617193570454),(872,127008761110705),(873,1058460825156141226),(874,9298276039463033012434),(875,133605831188693),(876,1013430876934668433),(877,1053908840372183095),(878,977391632407462054),(879,136901480022191),(880,127005875183763),(881,1094498968628002933),(883,1094478076094660755),(885,4722776358269995270214),(887,16624574905800796888285198),(888,1094503917638443206),(889,299616552525258930575983132742),(890,12766236898765532823578),(891,1540294300318351379),(892,4722848424660730306640),(893,1612345848116297815),(895,20771641885506027784754795814830170146),(896,8633859946850014077069),(897,8965964399369407144070),(898,1657386792259166225),(899,1121529913046393045),(900,13873000952519625441368),(901,101167352135815),(902,36574286196931022469922886),(903,96768768565387),(904,1540287703315832914),(905,576527276448301081),(907,10470162497),(909,1013428677374443677),(916,4462667441652123926058495919726737),(926,1094477525197996179),(942,76171514204273961841959128),(947,10552501480543718948878),(957,136904768684185),(961,972878135094837393),(963,114856808354456190638047291),(970,136904701575321),(971,9335169527061636006076),(973,12618090910408166268950),(974,104581012674739473236803610),(975,116009685147786),(976,91280799156778150899605518),(977,12618090910408166268998),(978,1040455773099253926),(979,1058448728716075162),(980,1094503917571096746),(982,1360219038525284394),(983,109416420453971355838570524),(987,15053052125886106181698),(998,9150548933144977547322),(1028,132506789249228),(1034,4722929492202868973627),(1044,131951059410991),(1072,83568722632727),(1073,66498742205441671552974988),(1074,9298280542513911234761),(1075,108207716328554185647472710),(1076,1558366973212573755),(1077,13355929156955450859567),(1078,9150621011627119288416),(1079,8892375605098747134086),(1080,111225898316026437949849648),(1081,3449209),(1082,1089973376754573487),(1083,247615514018863101733507317766),(1084,3383424),(1085,576527280542253112),(1086,1761454),(1087,2028466291749516060052333485178886),(1088,3481959),(1089,103366643605651),(1090,102816619348115),(1091,12282380438),(1092,4722911482203815600184),(1093,576522881690370096),(1094,3547423),(1095,1058448728514674830),(1096,828762948495417479),(1097,1094478076094898346),(1098,3506304),(1099,2351232),(1100,1135039063265132753),(1101,157240564826126),(1102,131953878499355),(1103,15033565249),(1104,1094477525801844870),(1105,13577348635934797389872),(1106,1558304301049856059),(1107,139104396075216),(1108,1044962122311065775),(1109,1121523864993988761),(1110,1121523865665077401),(1111,851266649557827642),(1112,129205167054990),(1113,3481935),(1114,70374113460238),(1115,3514703),(1116,31133049948863736691679246),(1117,102814874558598),(1118,129205166784558),(1119,123157047533703),(1120,3416379),(1121,563013731606028348),(1122,9335174031760439386296),(1123,1089994266803847233),(1124,517249969361711970492114158092102511591458),(1125,3440768),(1126,139103322218696),(1127,3481903),(1128,1094503917570834570),(1129,3449175),(1130,1558304301117038618),(1131,1504255606821888014),(1132,76473745672679621185970321),(1133,4722830383871055749134),(1134,16107405424),(1135,1040432131183337622),(1136,3416445),(1137,1117015865104793657),(1138,1013430876397731993),(1139,4722911482202070384665),(1140,9335137992517053186201),(1141,132506923434189),(1142,10470228112),(1143,1058448728581857446),(1144,1062978718233223343),(1145,166037463359530),(1146,846779546028187787),(1147,1094504467595583658),(1148,1896063275637334054),(1149,3416411),(1150,9335169527061367455956),(1151,1094503917571162290),(1152,129667846083137943130816526),(1153,12618608837559453409302),(1154,12618090908758831530006),(1156,138555109933185),(1157,136355549806721),(1158,416),(1159,132506654916783),(1160,2842752),(1161,1044962120432017583),(1162,1040432130981970062),(1163,1089997560506671187),(1164,1134992872366907451),(1165,12322934004626560786446),(1166,16107307120),(1167,127558852329543),(1168,13208413754460270542886),(1169,8634085096041432768608),(1170,842269899086766219),(1171,8892267492866079768721),(1172,576509136654090262),(1173,842274297670213779),(1174,132505715417264),(1175,3481969),(1176,576519582350270546),(1177,8966176093294126874824),(1178,138554573168849),(1179,3449203),(1180,50033282596890),(1181,792727552393306248),(1182,4722911475605000618009),(1183,1135039612953886896),(1184,1135039612953501872),(1185,8634040080387332194393),(1186,842273747645841542),(1187,8486466127797655748697),(1188,3416435),(1189,11142315338119445266446),(1190,1117021357562339383),(1191,13651153631026661179442),(1192,842274297670353043),(1193,136349642858551),(1194,9150639005139001606187),(1195,1040455772025577647),(1196,963886328935800966),(1197,11745239175),(1198,129207784136843),(1199,129207784038539),(1200,133050571571215),(1201,9298149907332754260108),(1202,139102985822269),(1203,11812519951),(1204,517972787127312410),(1205,136355885498585),(1206,3481963),(1207,4722888963654446407730),(1208,103373709506519208892252182),(1209,11585073225236054728730),(1210,576487143736950798),(1211,139104597278829),(1212,3416427),(1213,139102985756733),(1214,4722848401019082522671),(1215,131951059804241),(1216,132506722107501),(1217,1612416766616289350),(1218,905332938857906342),(1219,1080959577744744497),(1220,8966176069101917806726),(1221,14020088508102268911676),(1222,1414224295265525786),(1223,968374537145409671),(1224,3449191),(1225,856757880895007686586844528662),(1226,16175169744),(1227,134704738697353),(1228,7674638264415126954119),(1229,136904298930380),(1230,9298280542513307254996),(1231,113643749955257344492765209),(1232,16712106200),(1233,16711876785),(1234,1080966727188471920),(1235,136905372565657),(1236,132506252378321),(1237,1094477526070509718),(1238,1094477526070542490),(1239,9335169527061367455961),(1240,72540272106373802984562775),(1241,116561923940489),(1242,108203325485551235583762519),(1243,119311374540934),(1244,118209782145162),(1245,1094498968359362743),(1246,563016481593032760),(1247,576511335945879578),(1248,15532703507747674275927),(1249,563003285842837578),(1250,1053945679448522926),(1251,127007620407462),(1252,1099011915513651410),(1253,522480784801194034),(1254,563012083009781840),(1255,2535600816102142132265419658395682),(1256,1044959372725772352),(1257,13356005721448725102666),(1258,132503433502859),(1259,123709622419609),(1260,3473536),(1261,1396163716999209010),(1262,128105454166166),(1263,132505110650929),(1264,1058442681200550027),(1265,14942272563556993163270),(1266,133603213631638),(1267,1139544861915750605),(1268,73449143452635238231269527),(1269,1099011914909311159),(1270,576493741612023834),(1271,15704752234),(1272,15503999174),(1273,133606435250374),(1274,576491542320398358),(1275,576524531696156754),(1276,123709890822301),(1277,2744448),(1278,70373710807054),(1279,6789108968389319221384),(1280,129758144512204),(1281,32040297801453765893636102),(1282,12282175623),(1283,1292563883072307222),(1284,1044962122311319752),(1285,1139544310817661106),(1286,563016481593065532),(1287,103371053603232702131789894),(1288,13651153631026661310514),(1289,8966176068551893532811),(1290,576517383058546710),(1291,9298226493270062104711),(1292,132506655146167),(1293,576529479565672540),(1294,4722884429266077171738),(1295,15435874401),(1296,8633918497494601515146),(1297,1040455773099458665),(1298,576509136654090295),(1299,1630361895557619754),(1300,132506654728362),(1301,157231907782663),(1302,13208918158718316372055),(1303,1414180314800414762),(1304,842273747377455120),(1305,83572547919888),(1306,576493191252230170),(1307,13577744960948678787176),(1308,133605831155925),(1309,136905574211810),(1310,923349533773119624),(1311,136904768684215),(1312,544999334170386520),(1313,123709823778905),(1314,247615514018863101733507391494),(1315,1139547611231781084),(1316,117659958722583),(1317,309521584144435491191459954722),(1318,1558374119434092570),(1319,203417369329699),(1320,1139544312227045589),(1321,1558296054712582203),(1322,511845830827585578781057061702583154311216),(1324,1504258906229702730),(1325,851278747542053002),(1326,1090000314990715025),(1328,14027415695),(1329,1058449279075868826),(1330,1094503917571219669),(1331,8117337594290481823883),(1332,6936818031166705787020),(1333,1139543211104665800),(1334,113643749955257344492838937),(1336,76473708765686172778963097),(1337,76473745672679616689160257),(1338,8633913992245169733770),(1339,15089999657227778498594),(1340,15503999047),(1341,1558314197728321565),(1342,9187564045425740357849),(1343,2028456387322249135360833805762570),(1344,1558314196654506013),(1345,70374113493006),(1346,128654538793103),(1347,1094498968627724434),(1348,100617059180686),(1349,2028466291749516060051783729364998),(1350,1085463728604979342),(1351,100954604105709179537801230),(1352,616567892341128084733062955142),(1353,4722884447410435317786),(1354,1135039063265132748),(1355,11585037196439035527179),(1356,76171513956544093009338519),(1357,1878051077896093722),(1358,792729753094414482),(1359,1932092624492707862),(1360,972878135094853777),(1361,103366642786331),(1362,127558852821167),(1363,2028466291749552949036331521163270),(1364,247615514129584100224161562642),(1365,132503433502890),(1366,309519165997517732023196090402),(1367,576517382991380494),(1368,8117522258917835604108),(1370,129207784259722),(1371,183623811153947),(1372,8634116660276386717862),(1373,990895282651816076),(1374,1049453074198962316),(1375,127005875183766),(1376,4722929499351238410332),(1377,114852675792886373922201692),(1378,1085494518957662409),(1379,76171292834334579537576138),(1380,76171477315286115515269330),(1382,12619077197077225750535),(1383,1094504467595583690),(1384,1139544311555875029),(1385,183624683593798),(1386,8966176092743431536844),(1388,1630361895557636173),(1390,127008761258150),(1391,2028448957264014187361744988528646),(1392,1062978719844114635),(1393,1094504467595583709),(1394,8929066404872709161106),(1396,100617059221646),(1397,1058449279075721355),(1398,133605830647955),(1399,76171477315285565692346578),(1400,127005405601962),(1401,103366643761299),(1402,66498447057536491931697290),(1404,9335174031210079502548),(1405,1135044011537137876),(1406,1094498968694833299),(1407,896344759033901351275193958474),(1409,8966135548799832473746),(1410,1040432681274695830),(1411,1094498968694874259),(1412,111829918476942290041921591),(1413,11437499272096421175334),(1415,1040455773099180175),(1416,8486511180284925698087),(1417,11585118260682304167978),(1418,76171514204273410609610896),(1419,1504258906229702670),(1420,569517102982069618609310728327),(1421,1089998118584795319),(1423,1540279456911474743),(1424,1835152),(1426,183623811153967),(1427,138548666663009),(1428,100065759469622),(1429,126458870825062),(1432,1504264404458881038),(1433,100954161410866409458188302),(1435,1135039063265132714),(1436,1053944579198673062),(1437,846779546095444138),(1438,8634121186418619629703),(1439,824256600088977543),(1440,1135043461848514738),(1441,62871669594184056575180936),(1442,1040455773099180166),(1443,126458199072832),(1444,1094503917638443174),(1445,12416573610),(1446,9187564043226314383574),(1447,121510397894802),(1448,15705309290),(1449,1085495068646342832),(1451,1504261105521393734),(1452,1504261105521393678),(1453,183631797108750),(1454,9335119933581074186256),(1455,65289816381322892860866696),(1456,6493956555211755569288),(1457,247615514129579596624601300998),(1458,101167351849095),(1459,1058470169796796554),(1460,138553297805468),(1461,76171219011303095710113958),(1462,123709286932626),(1463,100617260572822),(1464,788210208870621318),(1465,123709286916241),(1466,96768768532615),(1468,1139543212648317132),(1469,1072109273214080733941170888747),(1470,128655344214191),(1472,224308023345251),(1473,9298244509318174744777),(1474,576519582283071502),(1475,9150404794861318774800),(1476,132505983910093),(1477,132505111437488),(1478,1094503917571219657),(1479,136904701657263),(1480,963886882651439303),(1481,183623811121199),(1482,9150548930945954291766),(1483,1612345848116207654),(1484,131955691233424),(1485,1135035757280059467),(1487,96768768655499),(1488,1089973376754573478),(1489,972895729361297543),(1490,9335043396579684941968),(1491,15637799054),(1492,1135044011470176432),(1493,128658095595687),(1494,6936818041062713122950),(1495,157233317101590),(1496,14027415690),(1497,1135033558256771143),(1498,136903225057464),(1499,12766281934764289785882),(1501,13614242124081880907846),(1502,9150639029324163661929),(1504,85772310077578),(1505,130302598029450),(1506,136355549028477),(1508,8892389116999019921579),(1509,9298276039463032807607),(1510,76171477315285562806436023),(1511,13651113095330339184727),(1512,8560329701026528804998),(1513,122106119917489475364864029),(1514,1558296054712647739),(1515,1089950282312196177),(1516,9150404784419448447030),(1517,9150675031733708955702),(1518,12618090910408166268953),(1519,113643749955257346237980728),(1520,1058449279075877039),(1521,1089995916877168823),(1522,1932092074401251350),(1523,1094477526137757831),(1525,9298262511619103187123),(1530,1040432681274720431),(1531,127005942538390),(1532,794714),(1533,601692661014597148005957599258),(1534,1612345298024849446),(1535,1135044011537268920),(1536,511805451490984386646572047264784639754274),(1537,8523413693229625106566),(1538,11437499272096421175318),(1540,1134986277444886544),(1541,576524531696025650),(1543,100617059246230),(1544,1139547611231748280),(1545,1035891143395270746),(1547,134702188167317),(1549,96768767647783),(1550,117659959230487),(1551,8117486230120816607376),(1552,15033630816),(1554,100953939833753197487767566),(1557,28455182449),(1558,183623408468015),(1559,1504258906229653551),(1560,1396163716999208998),(1561,97318524502158),(1562,166029477404710),(1564,138554573168781),(1565,118207768879242),(1569,114358941237388),(1570,126454038577217),(1571,1099011913835569335),(1572,534854781291855221996496420998),(1573,837770698042949747),(1574,1044962122311319761),(1576,62481180045575623294736281731837919280),(1580,128653330300993),(1581,824255500577259655),(1584,1121530462734844057),(1585,1089998115900424375),(1586,1121529913650503855),(1587,1085497267669303441),(1589,136905372663992),(1590,1693423836756484184),(1591,132506990739623),(1593,1053921483749416976),(1594,10470252679),(1596,74054676273596627674144904),(1597,12483518599),(1598,837769592356388891),(1600,918844285683703957),(1603,136905372663991),(1604,73448995856160250357997706),(1606,16913195132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087246 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2220bc9231055 0x3964a280dd01ca 0x1aca21cc16d0ea1 0x5b43fa44cd85e6) (w 0x1ace48287e28a9f 0xb041d4482b8fe2 0x1b4a483c5c5120b 0xbf459046d386a6)) (q (w 0xe342a042fd8436 0x3f44cb80390a3a 0x168c17e81bd064e 0xc12e84dd190e) (w 0x3a201cc25b01ca 0x2ffa07ec419085a 0x96c119803909ba 0x285448b83e28073))) (q (q (w 0x234c193c01505fb 0x13a1c6c09d1196 0x11e4144442d8bae 0x39400180e90a83) (w 0x23d41a245d78462 0x59400780e5122f 0x392491c00f1532 0x248c219800f08de)) (q (w 0x6ec053446f8bae 0x3184219857f0b4e 0xd9428f45d78752 0x11a409685c502a6) (w 0xe407285d715d6 0x2c54244492384b6 0x54c02f805d01fa 0x17e001812d13f2)))) (q (q (q (w 0xea4630843318f1 0x2ffc27081bb00be 0x39411882331246 0x7ac2a9825b0072) (w 0xfdc25e405f88de 0x1a7e34f8a9081fb 0x248e42c82090fe9 0x168c1e68325027d)) (q (w 0x4fe00183ed0b4a 0x11bc192c1eb0aa5 0x22dc1968b24879b 0x22c046804f00b2) (w 0x2c5423c80e90222 0xa5c09f848906ee 0x11bc0f5805f052a 0x2fac1ea82e70072))) (q (q (w 0xc1e6869f0b4a 0x96c119823101ca 0xe416085d68073 0xe612d805f079a) (w 0xd14590812d0cb5 0x17e10887ea80b3 0x1952045c1d9166d 0xe141b940e58dae)) (q (w 0xa5e034871c827f 0x14aa1e6c27d1159 0x2ce2185c30b061e 0x44c0a7446f832a) (w 0x336066885c8b47 0x26aa2ebc03904c9 0x104232dc027004a 0x85c2354411803e))))) (q (q (q (q (w 0x1a7e4048b5288d7 0x14fa2ebc5d704bd 0x9ec2eb480989ba 0x22340b048ad8336) (w 0x144a342c685128b 0xb9c1d045138e2e 0x1c5e2bc855a8743 0x3922ecc0f10bb1)) (q (w 0xb9c09240e5813e 0x1a4e10d8692824b 0x17ea2eac0550ba9 0xa6c26145fb8172) (w 0x265e2198a708987 0xc72317c5d10c5d 0xf64507431d85ca 0x283e2e88c5087b3))) (q (q (w 0x1f920e7c5d3039d 0x7540fe4a5794e6 0x17462e885f894bf 0x20522e4c5c91581) (w 0xe4c18e45cf8b9e 0xe4e04e8622863b 0x12b22fcc2e309c5 0x8ac60844ad81ae)) (q (w 0x15162a286068457 0x246a303c40d0ba1 0x27ec2a2462393f6 0x21145578810902b) (w 0x29be45b8b169237 0x257c4584a71809e 0x134c5524a7396ce 0x228450582e89523)))) (q (q (q (w 0xbfc59c8b9f0a3a 0x66429d862d05f6 0x18b62698217121e 0x2652505c08b16cd) (w 0x23a54cc5190d86 0x1ea44688a610096 0x19cc31081f7037e 0xddc1cb807506e6)) (q (w 0x6b40d482eb0c2e 0x134c5a486f10316 0x11e41728a91001e 0x2804568852305ce) (w 0x2b4429148d185ce 0xc92530c2e71402 0x841fc432588f2 0x7fc2ef800904b6))) (q (q (w 0x3c10b819513aa 0x23442fd83af064a 0x298451c82e50792 0x29860a883a8864b) (w 0x25741504a918536 0x2a465488ab3956a 0xfe2560ca730076 0x2ad4001830501ce)) (q (w 0x29cc01d8ac1052a 0x23442fd83251606 0x28e4172809f08f2 0xebc2ad83d50792) (w 0x1d2c3898832864b 0x432468c7bb0e27 0x6c01080270d36 0x2cea560c0df07f2)))))) (q (q (q (q (q (w 0x2b2e0e9860b0352 0xec56080590011 0x234256bc4790bf6 0x2c0c56b88d1866e) (w 0x1c1c484821f013e 0xebc2ad83d508f2 0xb941e485fb15a2 0xab430845fb9472)) (q (w 0x20643e887e70c23 0x2b6e4848ad7906a 0x84013800314e9 0xec07083f9060a) (w 0x17ec1198adb066e 0x1c1c51c82e508f2 0xc941d783c9043e 0x5060a0802795a2))) (q (q (w 0x17ee25b81b90215 0x2c42fd81ab0215 0xf2451c81411606 0x9c1d7855b07aa) (w 0x11545db4141866e 0x4c402381568bf7 0xb140a84131826a 0x1d0413a87dc95cf)) (q (w 0x87c0a08ad695d7 0x11e438389090792 0x524417414195a2 0x1dac33582a50c5a) (w 0xec33b81a514f6 0x20643dd8713112a 0x242410f8835105a 0x156c2b184790e0e)))) (q (q (q (w 0x8cc0138325075e 0x1c4e56883c90282 0x230c152866b0689 0x19ac0ba88ae8ed7) (w 0x1dac429806d0ef2 0xa0c48488950cee 0x664305406d88f2 0x52431688208ed7)) (q (w 0x207c413876b054a 0x1c1c0d288a100da 0xc941d7855b0ac6 0x2b441e48141004e) (w 0x11e438983790e26 0x1b6160866a804f 0x50655281b515e1 0x11e4004803b03a6))) (q (q (w 0x11e402c41a5846e 0x240d280c1013e 0x12f202cc237004e 0x16602c82ff033e) (w 0x27c20d2c34106cd 0x16417fc56107e6 0x8e40ce84bc80b3 0xbfc02c83b107e6)) (q (w 0x67407e8264864b 0x242c46840fd83da 0x134c0dd810d0683 0x6e425b8579043e) (w 0x11e425b84bd07de 0x3f458180b10156 0xc942ad82ff00b2 0x14742698c6e821b))))) (q (q (q (q (w 0xd021bccac505d2 0x4341bc81990076 0x87c01384790af2 0xbfc19280fd0ab6) (w 0x11e45738344821b 0x2bb4055810d013e 0xbfc19280fd1606 0x2bf4061405980b2)) (q (w 0x30ec08740c3982e 0x6bc0dd8b9f0a82 0x166c2ce887d036a 0xd6427d40fd9476) (w 0x22ac144410d86ca 0xa22192c47905ff 0x11e4192834184fe 0x6fc17c40fd81fa))) (q (q (w 0x282c55a803b001e 0x3f42c380710116 0x11e40e88059004e 0x244568586864b) (w 0x22e045835993d6 0x76c162895d14c1 0x11e401d80c1013e 0x9c1928b070116)) (q (w 0x257409a408b966e 0x27c0608a6086f3 0xb145838379004e 0x12c4192808b1416) (w 0x2982045c3250116 0x2c1c1ac4325858a 0x16404e82f886b3 0x6fc00784790076)))) (q (q (q (w 0x9c55a81db06b2 0xec411b856085f3 0x27c5098324846f 0xec00380c112ba) (w 0xc9617c802708f2 0xfa41f9831d0779 0xba423c803b06b3 0xebe0458a99004e)) (q (w 0x169c1fc81b110dd 0x39c1d786d50832 0x1c17484df064a 0x11e401d82f90006) (w 0x22c54c8059004e 0x161c4d3828885f3 0x29cc013847900e2 0xc960458a9905f2))) (q (q (w 0x2413c80790779 0x275458384790bbe 0x85c192819503fe 0x1b3a045c08b05f2) (w 0x38414442f98352 0x2b6a192c47904ca 0x2f2c5a0821f066e 0x29821d7c27904f6)) (q (w 0x27c16284198262 0x26ea258c4790076 0xec06084b1045e 0x9c5838479032a) (w 0x158412d8324845f 0x99212dc22f07ea 0x11e4117825b075e 0x96e0268134845f))))))) (q (q (q (q (q (q (w 0x114c40e833d1041 0x14003807a864b 0x2bf21d7c0c1067b 0x209a258c0c10156) (w 0x6cc087462d9736 0x1b541f483f50362 0x6c445546cf804e 0x2e8a367c6cf036a)) (q (w 0x12e2383c42704fe 0x74440c882d039a 0x21643168a8e839b 0x208419281ce8e27) (w 0xeb41b88333104a 0x22dc0e6897f0e26 0x6fc03d8707112a 0x7fc0fd8b9f00ce))) (q (q (w 0x22c02c81d10d9e 0x2ada0e8c4790076 0x1c9c192c8d50666 0x18d447d81731812) (w 0xeb42e68895116e 0x22cc48489d882e7 0x1a410b88d71752 0x92a367c62d0e6e)) (q (w 0x302439382171012 0x17340b983770706 0x16520b9c3ad0d9e 0x238c49888730b56) (w 0x20cc25c839b1196 0x12fc0df86d51212 0x85c49f81fb1752 0x5cc40c8835105a)))) (q (q (q (w 0x8bc045802703a2 0x220b9c4790076 0x8540ff8b9f00f2 0x5cc23c803b03a3) (w 0x2ea436a4173846e 0x270c598839b0ea6 0x22dc3a487510666 0x80c0b785cd112a)) (q (w 0x2cac03a85cd11b6 0x3c5948479164e 0x5cc11b802703a2 0xef402c808b045e) (w 0x5cc610817308f2 0x2dc40fe416f88f2 0x2c843a5803b032e 0x7340df81a90bb2))) (q (q (w 0x11e40d781a9127e 0x6bc0d4893e82e7 0x114c0e787f2839b 0x2d445fc87f51156) (w 0x11e40d781ab066e 0x5cc0e6847302ea 0x22c23c823702de 0x6bc0d582fe82df)) (q (w 0x2e8c5b8417388f2 0x9fc21381ff0d56 0x2c841a2803b0062 0xcda0e6c4790512) (w 0x7340da81b11156 0xab43f3417382e6 0x20b43e8882f0292 0x5ce23c8173106a))))) (q (q (q (q (w 0x161c0b986411751 0x8bc0b780710ac6 0x22e01384790116 0x9320b7c8fb1149) (w 0x18d447d844b0246 0xcf20b9c09d0666 0x85c0fe85370c4a 0xb3c4bd886a839b)) (q (w 0x1ec420987dc839f 0xec00781cf0e82 0x23044bc8873039a 0x77c04e86351196) (w 0x1584581821f000e 0x7320b9c1730736 0x2d420e6c00703be 0x6b4087417382e6))) (q (q (w 0x2df40ef8b9f039f 0x73c0fd41d1842e 0x2c0c1f483f503a2 0xec5be8217039a) (w 0x232c43984130e92 0x5cc3dc88250ba6 0x24e20b9c09f08f2 0x7360e68b030736)) (q (w 0x1d4063824f03ed 0x3c3a58b11038e 0x48c19981cd0076 0x206441687bb0fa2) (w 0x15e4013847902e6 0x31e02c808b00e2 0x14f401d82ab0779 0x156c1ac82e882e7)))) (q (q (q (w 0x5cc28e803b0b76 0x22c23c802708de 0xba41558b8a838f 0x27c60f8368839b) (w 0x5cc28e81c7039a 0x9c237803b0962 0x5ce06384790116 0xbe410d80e10779)) (q (w 0x31e063817308f2 0x170c1fa82f9038d 0x31c2b1855b00e2 0x1d2a063c08b013e) (w 0xcdc31f82d504ea 0x5ec3a940e18412 0x171c32780e1105e 0xef2070c09d080a))) (q (q (w 0x3c2378173842a 0xa9420c40e181c2 0x11e4063809f01c2 0x9c30e84b1160e) (w 0x5ee1f4860281c3 0x38604580e10e2e 0x12020e3c1530689 0x21b436541cd87ea)) (q (w 0x73e485882f1066 0xccc520847f14a5 0x5d45a887ef0f96 0x23ec50f8bf90c86) (w 0x232c43981cf0c6a 0x9bc42b41d19216 0x7420efc7c30fde 0x1c42bc80590ac6)))))) (q (q (q (q (q (w 0x31c23c808b01c2 0xfec134810e818f 0x21cc520803117be 0x287c0ba88cb0fde) (w 0x73459083370c86 0x242c038856300b2 0x21cc0e740e188f2 0x11e448580e11196)) (q (w 0x386038856300b2 0xa220e6ca9916f1 0x3840e7c4790c3a 0x38604580c7039a) (w 0x38438b817b0a01 0x170a063c08b018e 0x22c063809f02ca 0xb041b440e188f2))) (q (q (w 0x1346198a9c82cb 0x4220bdc2a3025e 0x5ec0e98009005e 0x31c11b80270186) (w 0xec070855707ea 0x1e444f417b88f2 0xbc0898029149a 0xb04335829f032e)) (q (w 0x22c48688fb02f6 0x29cc1f983f50736 0x155c06384790076 0xc7460f40e181c2) (w 0xa220bdc51d05d2 0xe5a070c47901c2 0x14fc28e82ab062e 0x2d2c01d41d18a76)))) (q (q (q (w 0x7de2e282950502 0xb8c28f81d91565 0xa020fec003060a 0x2284010869b0076) (w 0x9c23c81d103fa 0x26ec2b080fd00b2 0x156c04585bb018e 0x26ec06f8280845f)) (q (w 0x8bc1fc80fd018e 0x92e06382370012 0xc305803b01cd 0x16ec11783f90496) (w 0x6c40d581b903ee 0x8dc045809f08f2 0x26ec2ad856101fa 0x29a0fbc0c701c2))) (q (q (w 0x182c5cf82c10366 0x2284063422f8076 0xb04053424b8ac2 0x92c1178acb035a) (w 0x9c23c803b01be 0x7dc06380e10116 0x5ec2fc851e81bf 0x2a440ee82a11782)) (q (w 0x7fc0de81650b8a 0x3f42b0808b013e 0x12c41fb81f700b2 0x740118003004e) (w 0x26ec06f80e70032 0x5ee063823701c2 0x9c2588a91018d 0x310c10e422f813e))))) (q (q (q (q (w 0xcac1748a6b06ca 0x1714013822f0a6a 0x741fb809f0116 0x26ec06f80e70032) (w 0x5ec0da80c7046e 0x22c0b280e10ac2 0x37c0bd8173018e 0x137c0e840df88f2)) (q (w 0x39e28e821705d2 0x11e40b9c09d11a1 0x31c4dd8561043e 0x22820bdc0e101fa) (w 0x171407381fd1746 0x5ec01d8059013e 0x7dc06f83f908f2 0x22c06380e10ac2))) (q (q (w 0x2b0418240e7804e 0x39c16080c30632 0x37c1fc817b0076 0x11e4070855b03ee) (w 0x31c0458059004e 0x31c0b2808a80b3 0x37e1f4824a8187 0xbc0cb88bf0051)) (q (w 0x11e41b488f501be 0x30c02c83ef07e2 0x85c496402f818e 0xbc21e82e30a3e) (w 0x31c013847914e6 0x30c2e2805901fa 0x5ca013c09f0116 0x26ec10f80270076)))) (q (q (q (w 0x11e402c83e90ac2 0x161a013c0fd018e 0xccc276402f879e 0x26e4644826680b3) (w 0xc12045c1951512 0x1b7421e40c3930a 0x11e414080c307f2 0x27443d86428187)) (q (w 0x27fc355826907f6 0x256c23c80c30062 0x30e2df8563042a 0x15f406180db0511) (w 0x171452385bf0586 0x11e40fd81d509ee 0xec40458495013e 0x2784013895b0012))) (q (q (w 0x36c4ff408b842a 0x11e414483450187 0x6ac0d6895b0012 0x22e10a89e10116) (w 0x31e0ea88bb0e79 0x37e35580610849 0xb142a080311576 0x27c23c8345018e)) (q (w 0x8544f0895b0012 0x13dc29b408b8116 0x1aaa04fc53d0a7e 0x22c59040c7884a) (w 0x22e23c855308f2 0x135c0a283ef0b4d 0x2e7c061800881c3 0xa2410a86c10062)))))))) (q (q (q (q (q (q (q (w 0x66423c8b21068a 0x39e013808b092e 0xfbc00486ab0689 0xa045cf84bb167a) (w 0x39c0d881b9036e 0x125c0cc81cf08f2 0xd02073c0270116 0x125c07380e108f2)) (q (w 0x11e42a980270116 0x125c5d58ab8804f 0x1d8415c87de8117 0x4c40a840e19232) (w 0x3f61218bd281cf 0x4c62448ae109f5 0x12642a8821f11bd 0x1efa0b2c5430916))) (q (q (w 0xf84179817381ae 0x2eec451417b87c6 0x1fcc3f587ef168e 0x27450a87ea832f) (w 0xb1c0ee8892839f 0xb045f3870283a3 0xa7c1ea837c83ef 0x6fc25c41fd82a2)) (q (w 0x8de1a7845c845f 0x6961c580610349 0x1a7a125c5630b71 0xe5404388e508c6) (w 0x9f463040878062 0xa060df8502849f 0x82e10580751171 0xaae2178bb50911)))) (q (q (q (w 0xae638e88b90e59 0x1fbc3f588710fe5 0x27454942c7813a 0xbfe04e89d8859f) (w 0xb1a182c4790029 0xc663f78721070a 0xafa18eca571341 0x11403242bf9106)) (q (w 0x25a022c46508d2 0x11624280450362 0x121402281b10129 0x120c2308469014e) (w 0x2332022c4690a26 0x11423485130066 0x29e08a8652808b 0x11623480450751))) (q (q (w 0x1d7c08ac27910e9 0xd063b487751612 0x1fc458481150f65 0x24dc1a081670fca) (w 0x11c208ac09d1196 0x1bd43d98341932e 0x1ebc1a0875e869f 0x31406b834f02ce)) (q (w 0x454007807502c2 0x17b42e28505014e 0x27644b688950cee 0x170c2b183c7013a) (w 0x11423c80150752 0x244437a41158586 0x17b44804341813a 0x207408f8824869f))))) (q (q (q (q (w 0xda60b3810486b3 0xdf603380750c99 0x144c1c1cb7311c9 0x8540c6800e872f) (w 0x25c1fd82030362 0xd0c28d83650912 0x144c1cb838b0062 0xea423c801508da)) (q (w 0x170c2be84370b8a 0x63608a80450586 0xe2c1b280310121 0x19c0228513072e) (w 0x17142e1857d031a 0xea408a80450586 0x6361ca88e4822b 0x147434f42c38a26))) (q (q (w 0x1cd4520872c875b 0x6643d243b18e62 0x103a1dec4950c72 0x259458443c79336) (w 0xf3e4a488c112e6 0x1f921f4c5ed009d 0x3a1f7c12302da 0x1d439083f19512)) (q (w 0x5840b580670f66 0xfa40b5c3ef02da 0x1d41f8871487d3 0x48c0b0817100ce) (w 0x225c1f7c7430e92 0xfa61f4873f013a 0xd341f8c48f13ed 0x1a9c22f83c3077e)))) (q (q (q (w 0xcd42ee85e30d2a 0x22942258bd5065e 0x48c1d1804f0cee 0x1cec3a28755013a) (w 0x35406480d10e92 0x4dc23e85a907d2 0xfa623c8015022a 0x11e400a80c902d5)) (q (w 0x10642be80c082d7 0x8d414782a50b86 0xfbc0628887043e 0x5ac3a4873f0246) (w 0x22542e385ed0bde 0x5ae04e804507d2 0xfa63a8899f10a1 0x1bc0398ad310fd))) (q (q (w 0x58446a831507b6 0x48c452859510f6 0x17b43a4874d0eae 0x232c4398895116e) (w 0x267c0b687f287df 0x243447d83e907de 0x27d40c288cb10e6 0xfa604e886112a6)) (q (w 0x1b9404c834305c1 0xf0425d857509a6 0xf9c1f182eb061a 0x1c42af84970736) (w 0x62c1f484a30ac6 0x27d412b821f0442 0x150c12485a912a6 0x1a0c2fa85c70c6e)))))) (q (q (q (q (q (w 0xb86430809d112a 0xf9426b82eb0455 0x268403883fb092e 0x225434182e10af2) (w 0x8ae04e88610492 0x114523851b078d 0x285443d884885c3 0xfa60b68756878f)) (q (w 0x2f7c3a943ef8fe6 0xf1c1f7840d128e 0x254c04e88cb10e6 0x279c28d8563077a) (w 0xb8400a886102c6 0x22243a743c788f2 0x541f788e70ea6 0xf21f9c09d08f2))) (q (q (w 0x1faa01ec51714a2 0x10340b687ef0ba2 0xfde4e088ca87eb 0x122c1fa87530e9e) (w 0x2741f9856300e2 0xfbc1e3803d12a6 0x114124822b05c2 0xb8623c801502d6)) (q (w 0xa1c0d78c4d0911 0x125456a83bd00e2 0x11411583c705c2 0x11e400a816b0492) (w 0x1d540b687f080e3 0x2744fa82290457 0x5ac4308953050f 0xb860388479002a)))) (q (q (q (w 0xa1a1e3c5350911 0xfce00a886104d2 0x1f921fac26d0ea9 0x8aa136c74904da) (w 0xa1c4a4826d1612 0x542b18861121a 0xfe6038816b08f2 0x9b4415879b07e9)) (q (w 0xfec44a82870d06 0x2741fc83f30b4a 0x5ac430807105c2 0x1f2a038c479002a) (w 0x1c6038874102da 0x2bc03180310211 0x39c0a88157000e 0x160c4b582e7017e))) (q (q (w 0x2e94030838282a3 0x454038804502ae 0x5ae0b882b882af 0xdf40078829032e) (w 0x147c4e384f71696 0xd745b9848b05d2 0x2db4244856106ee 0x55c05e81030472)) (q (w 0x6c40dc81ab16a6 0x1c423c801504f2 0x15f42e28505022a 0x1c40a880450b86) (w 0x55e02285c3022a 0x62c4aa87090975 0x188443981f50f5a 0x31ec18185c71196))))) (q (q (q (q (w 0xd94244815307f6 0x147c41482e306ba 0x7ac2b1809d08f2 0x26a4472419780ea) (w 0x15f42e281970a3a 0x45402280710b86 0xd9463d8152832f 0x12ec28f84310606)) (q (w 0x14d40da82170912 0x65c00781991672 0x171408a807108f2 0xb4c5814197808a) (w 0x2db423c8197092a 0x4540388ba5017a 0x65e02285c30afa 0x303c23780fb078d))) (q (q (w 0x9940c5821284db 0x1c44eb80fb0a3a 0xddc40a421380ea 0x1d410982878912) (w 0x125c581826d001e 0x15f45d280bd16da 0x2740cb85c70c42 0x170c0a8847902ae)) (q (w 0x11408a80710b8a 0x18c0248502832f 0x1261bc81530b7a 0x3c1be882903e9) (w 0x97c0c581950352 0x31ec0318152832b 0x65408780ef0006 0x13dc4eb82e9006e)))) (q (q (q (w 0x145c28d80490aaa 0x2742e38621032e 0x55c5d280bd0afa 0x1c42e285c302a2) (w 0x12623c8045022a 0x55e0a98abb04b5 0xe0c1ae83650122 0x5442be80490062)) (q (w 0x1c402285c50b86 0x4ec25d4049822a 0x125c0da81a90277 0xd9432a8091012e) (w 0x54617182e706ba 0x16ec0a8818d0a3d 0x1c4018804508f2 0x244028836682a3))) (q (q (w 0xe0c5b98061034a 0x454022815114a2 0x21fa0a8c0710062 0x1f5441b8789038a) (w 0x5ec0f982ed06b2 0x26441ba8b33185e 0x232c45b86830c42 0x2c50288950b8e)) (q (w 0x3c31c80810916 0x80c10a83fb00ce 0x1224048832d00a2 0xe2c1de8367012e) (w 0xd0c0b1851b00c2 0x45423c8015008a 0x6560388031013a 0x14bc0b0820908e9))))))) (q (q (q (q (q (q (w 0x246c2f6899106b2 0x21e436688951196 0xddc0848505018a 0x23944eb8a51017e) (w 0x5402285a90706 0x27408a807108f2 0x122c007803d00ea 0x15740778b751266)) (q (w 0x2cc13c81b10372 0x4241eb81110566 0x275c172857d017e 0xc40a881950706) (w 0x11e408a8071008a 0x1cd4317873082a3 0x1b3418c81710e5a 0x656414809d10f2))) (q (q (w 0xe1439683f70e69 0xec424586e2832f 0x10ac48e8385032e 0x6541bb848907f6) (w 0x1faa0cac09d002a 0x1a404e862302e2 0x80419e8a86832f 0x87c1fe818b0916)) (q (w 0x18f44c884af037e 0x232c17984c113da 0x1cb439a87270246 0x27400a81970e3e) (w 0x6560ca800f123a 0x31406b8abf0f65 0x22540b885ed02c2 0x1f2a0d2c09d0246)))) (q (q (q (w 0x5c43f241c582e2 0x1a40e281a50427 0x2afc38e41c5802a 0x3a136c0c501ae) (w 0x19c03a837d1866 0x27b40df826d02c2 0x1c9c44a81230bda 0x27400a81c50e3e)) (q (w 0x1c40228479032a 0x1c402288e8832b 0x9b60b887ec838b 0x84c03488b716b2) (w 0x84e1bb809d112a 0x1c9c5ae816f1219 0xe6c29282130e3e 0x294405f803d07ae))) (q (q (w 0x121c4d483890afa 0x1140a88195038a 0x45402482a500e2 0x1ecc0b8871c807b) (w 0xf3c4b0816082a3 0x1f920b7c0d70246 0xdf440a40a5814a 0x2f8c63181a9039a)) (q (w 0x5440df82791742 0x294091816f13da 0x27444a85ed054a 0x94c3e5416f802a) (w 0x1c4022816f032b 0x11e401e890d0092 0x185c033881482df 0xe5410d88a7012a))))) (q (q (q (q (w 0x1c423c816f0062 0xddc0e2416f813a 0x183c25d416f82de 0x44408481b90356) (w 0x31220e2c2e5017e 0x271c0d5819d033e 0x122423c81c50a4e 0x4540388045132e)) (q (w 0xc45cc8526833f 0x2cc1da42138646 0x94e05f810907ae 0x65c39a84c10e59) (w 0x94c5b9891d0a56 0x126436185050b76 0x12241bb8213033e 0x4540388045132e))) (q (q (w 0x2764497816f0092 0x11e400a803d013a 0x35c443879c8093 0x2ac0a7419f818a) (w 0x24a2109c23d016a 0x225434182fd14f2 0x67c63e87b8847b 0x8f4062888701ae)) (q (w 0xd9424483fb0426 0x160c47e809906ba 0x5bc04e8115008a 0x11e400a890d11f6) (w 0x67e01e80490936 0x7b400780751029 0xe64018811116fa 0x10ac05f848906ee)))) (q (q (q (w 0x126c0cf82e505ce 0x1c402284790092 0x5bc01e809d022a 0xba413f82aa807b) (w 0x10cc24485c506ba 0x1142e1857f00e2 0x16ec4d04049807a 0x1b0c3ca8498822b)) (q (w 0x67e5d3800e82df 0x169c2a2806700ea 0x12241bb827f0f2a 0x5bc44a88b70866) (w 0x10cc244809d022a 0x1240388045007a 0xf4219840f08f2 0xe8c256403d80e2))) (q (q (w 0xce4382872c8093 0x1cca038c2f3168e 0x4563f888550e0a 0xf9c12884af02e5) (w 0x1c408a83a31816 0x24bc00a88d90d92 0x27642eb86831322 0x12fc0d788951196)) (q (w 0x26842d38563013a 0x11e413f87950382 0x456022831d007a 0xe413d89dd0b4d) (w 0x7f201cc29d0c1a 0x2e920b7c9a10536 0x1b6401e82c1008a 0x5bc14f812b0182)))))) (q (q (q (q (q (w 0x103c08a82c10072 0x11401e89a10afe 0x5be033819e8073 0xe420781150751) (w 0x167c48285c28073 0x456219803d008a 0x304446284d7092d 0x5ce23c857915f2)) (q (w 0x5460e868305f9 0x135c0d785d7112a 0x1d541a6874e833f 0xc9c00a80c90e92) (w 0x10a40b988950d06 0x11e404e83fb0866 0x146c24d41ed822a 0x10bc0f68a091336))) (q (q (w 0x4542148173033e 0xf404e83fb0866 0xf4022890708f2 0x28c201cc0390866) (w 0x13457289a5027e 0x22dc17580210012 0x2740da88950976 0x19c19e819915e2)) (q (w 0x297453988b10932 0x2414150411583aa 0x6e425d4173809a 0x2045b28021033f) (w 0x1264472819d02e6 0xcb427f85030a36 0x1141b9837506ee 0x454033804f116e)))) (q (q (q (w 0x12ec24c41ed807a 0x2d940cd8ab50372 0x28dc47241fd8006 0x67425d8173097e) (w 0x13fc24c85050a36 0x7f4040805112be 0x45402281ed05d6 0x27443c86cd007a)) (q (w 0x14ac60b897682e7 0x23941bb8111038a 0x10ac173804508f2 0x2fdc12f85270d02) (w 0x12fc0dc84d90376 0x67423c8039013a 0x26dc18b848883db 0x7f623c80450606))) (q (q (w 0x6e40f689510011 0x7b601e819d0976 0xd61c880350121 0x14bc1b78209168d) (w 0xb042898c4306ee 0x2574196804b0542 0x13f455a85030a0a 0x22dc0fe81ed0932)) (q (w 0x1b3408a800f009e 0x5cc23c809d10f2 0xbbc25d404b807a 0x7b604e852b097e) (w 0x2f5c39282070e4d 0x221c17c821f012a 0xddc23c801b004a 0x14b404a882883fb))))) (q (q (q (q (w 0x12ec25f81b50376 0x7b41bb838503fa 0x27419f84ff0a0a 0x13c45b890d1292) (w 0x2ad424c848b0336 0xb9c29341fd8006 0x5cc02581fd05c6 0x1b3401e8115001e)) (q (w 0x12e01c809d10f2 0x5ce0028c7515c9 0x14bc0f682030b95 0x14142898c4306ee) (w 0x1344ae86a10932 0x22dc572812f008e 0x27443c86cd009e 0x3c025860d0582))) (q (q (w 0x310a023c03d022a 0x13fc2dd83d7090e 0x114173833f00ca 0xd2026c03d0582) (w 0x13447e85271786 0x2a405b8513006b 0xf41608039008a 0x11401a404d800e)) (q (w 0x144c01e82c10072 0x13415180b90156 0x5cc02380070102 0x454025860d0582) (w 0x7142e04035807a 0x12241bb8b731236 0x1d4c4cb891d0062 0xd43f7807502da)))) (q (q (q (w 0x11408a800f013a 0x165201ac03d08f2 0x215c0ef82b11446 0xddc04a4047813a) (w 0x2d140f6801b036a 0x1b344f88a09161e 0x27444a88b710f2 0xe041c9401b88f2)) (q (w 0x11c04d818b0036 0x18843d688790dda 0x11e23c809d0b8e 0x30b41b981910ca1) (w 0x1d44e887eb0dee 0x1f8c3f887e50fd2 0x6c27183810302 0x1a0c45b809b0316))) (q (q (w 0x171c31087ad112a 0x1d4a00dc479013a 0x6c3f7816d0f06 0xf5417283b7008e) (w 0x13dc2b1858312d6 0x1eb42e285c30a0a 0xf40228115001e 0x171c3108035037e)) (q (w 0x1eca00dc039013a 0x31406b83a916de 0x1f9403a847502c2 0xa5446e80150702) (w 0x17b4310801b0582 0x27444a85c7001e 0xf423c81150b52 0x1d4a00dc035037e))))))))) (q (q (q (q (q (q (q (q (w 0x12e442640358706 0x304c40f40479042 0x12e403882306b2 0x27423684b913dd) (w 0x2d640d5817c809b 0x122401883770222 0x225445b83a90a26 0x19623689ef013a)) (q (w 0x2dcc1c583d50131 0x144c02280650912 0xa8a032c03d0582 0x6fc10a81730d7a) (w 0x134048809716de 0x8f42828365018a 0xfec24389af13ae 0xea4289803100ca))) (q (q (w 0x1e5c160849b002a 0x6c04e8045007a 0xe32026c4790072 0x6d40838a09018a) (w 0x126c01880970362 0xd9421d86af0a26 0x26bc28f82e305ce 0x1e5c16083fb090e)) (q (w 0xe400d8045007a 0x8ea032c04d08f2 0x42408880b104f2 0x2641ea89050062) (w 0x144c2448b730716 0x1e5c160804d00ca 0x11401c801b007a 0x29425c872e8037)))) (q (q (q (w 0xd04032c171009b 0x44c0df818d002a 0x1a6401e829f053a 0x27402285c50a0a) (w 0x26623c80390036 0x12e4407896f109d 0x144a04dc09d014a 0xa845028009025a)) (q (w 0x26c0df860d15e6 0xf404c821f031a 0x158c2e285050d32 0xe400d80450b86) (w 0x1d4143409988f2 0x25ac5558a19001e 0x170c24d803d0c1a 0xe400d809d008a))) (q (q (w 0x29b43a4409b88f2 0x27440387e5104a 0x250c5ee87508153 0x2c6428880f109e) (w 0x1714282822f0135 0x21e437680a90162 0x26402285c30ac6 0xe404e88950d06)) (q (w 0xb0c1d4409988f2 0x264058c2c10137 0x11400d8699007a 0x2c42e240998072) (w 0x6c34c80990a2e 0x6e01c803d008a 0x58c01e80450161 0x2c632d83028133))))) (q (q (q (q (w 0x2de0ce819f04e1 0x12540d78b0f1479 0x2e61718933159e 0x82408ac26903c9) (w 0x59c0e4877310f6 0xd0c04e80b900ea 0x4be1d485130062 0x1dcc3bb8a410edd)) (q (w 0x142c097816702c7 0x412097c47905c6 0x240b1887b0dc2 0x24944ad81670392) (w 0x12241fd812f042a 0xe41d4851316e6 0xf404e82c10036 0x16fc2b182e70132))) (q (q (w 0x1bc43f4105808a 0x29342c9834f098e 0x1a0c33b8873159a 0xccc44a88cb116e) (w 0x1fa43f2809d0fda 0xa542b0412f8f02 0x1c341cd848b09fa 0x2e45a387eb0de6)) (q (w 0x2dcc24483fb025e 0xb9c1d485130062 0x2e623c87e30686 0x4be17589f3168d) (w 0x58e03380751179 0x1fcc3f784750171 0x16fc2b181050fca 0xb0400d80390b52)))) (q (q (q (w 0x2e604c803d008a 0xccc4ec896d09d9 0x41604e87e50fda 0x27644b6805918b1) (w 0x122c082846d00b3 0x141428d85bb0caa 0x6c23c82e70172 0x2e601e809d0582)) (q (w 0x9e413881ad0221 0x2db463a83cb01d2 0x13dc1e280b3135a 0x8cc4f58887188e) (w 0x1e7c2af40e988f2 0x2d2c0fd88a1021e 0xc40ea892512b6 0x5ce2f5852e820b))) (q (q (w 0x80c1048105001d 0xddc2e0836902e6 0xea428989d711ca 0x14142dd851f01d2) (w 0xb04152801b0072 0x26401e809d008a 0xe5c1d440e98172 0x6c0748a51020b)) (q (w 0x2e401e80450582 0x2d1c26c86f081d3 0x114082417385d6 0x1eca0c8c03d0582) (w 0x58406280d708e2 0xddc1b98673111a 0x58c1d4842b11ca 0x11d40c88125025e)))))) (q (q (q (q (q (w 0x2e407487e30fca 0x11e42d482c10132 0x26600d803d008a 0x2e644984f71375) (w 0xddc34688e50e85 0x27ec1ba837316c6 0x2c5b680b90f66 0x11e43f1809d000a)) (q (w 0xc243c087e90fca 0x262408240b985d2 0x58c17481730172 0x15f42b185c50a36) (w 0x6c01e80990b86 0xe43f98479008a 0x19c03a81268173 0x35c12c81f10316))) (q (q (w 0xa843d9821f0226 0x6fc31b8893053a 0x2e43f684b90b8e 0x11e404e87e30fca) (w 0x1714282801b007a 0x221a05cc0450132 0x1cc2074c233057e 0x8244ba4035806a)) (q (w 0x1d40b8816d006a 0x6fc0ea800f013a 0x15f405c85170a36 0x6c04c85c50b86) (w 0x2aca01ac045007a 0xf401a829d0aaa 0x6c02280990b86 0x13c1a78a9a806b)))) (q (q (q (w 0x41603a8333121a 0x29243b3826f140d 0x1d408288250f72 0x17dc0b04125802a) (w 0x1d413780d713b6 0x5409288510f82 0x54406b81f0824b 0x8040338015013a)) (q (w 0x3c59d82150352 0xa7410f8479024a 0x26405c82a10226 0xe601e8039006a) (w 0x11c29783850099 0x1712092c203042e 0x2642e1857d075a 0x132093c01b008a))) (q (q (w 0x4940938047041e 0x6fc05c85c50a0a 0x276449789c50072 0x11401e8099006a) (w 0x16440f4047813a 0x24576848b09de 0x25e4023895b00da 0xa6c02989c5121a)) (q (w 0x2e404e85c50a0a 0x6c01a80450132 0x11e01c81bf007a 0x74c026c95b0011) (w 0x147c1b28c4280b3 0x1b410d812680db 0x17145b98059150a 0xd402285c30afa))))) (q (q (q (q (w 0x11c00d86e70072 0x192023c03d0132 0xe40df8047013a 0x26405c85c50a0a) (w 0x2dd201cc035008a 0x3a40fb87030362 0xe4119888703a2 0xf400d8099006a)) (q (w 0x201c4da881c8037 0x302a01ac825103e 0xe61d18a931546 0x208442680d31021) (w 0x274491820910aa 0x11613e841a807b 0x27f2023c54310c9 0x13d202cc09d168e))) (q (q (w 0x22843d34065813a 0x1fb4199805880db 0xddc44540598fca 0x27433040998912) (w 0x2e625f87ef0e42 0x1fac3d983850415 0x1c72074c7210fde 0x4960b8872d11b6)) (q (w 0x5406e807501d2 0xca426a8479021e 0x49e5908829013a 0x10cc25f89f90131) (w 0x9f403a81248133 0x26426a81270172 0x2c84289809d0866 0xba204cc91d1052)))) (q (q (q (w 0x212a05cca65171a 0x496278863b0a0e 0x20bc416841715fd 0x20f45e7880a824f) (w 0x5ce251849d1036 0x27920c8c1b904c9 0x8cc4dd8a870166 0x2be0578884833f)) (q (w 0x11720e2cc010b65 0x122c56182af15b2 0x1dbc5a484b70ee2 0x2f7c20483ff097e) (w 0x1d943b6887b0b2a 0x29520e8c8cb10e6 0x162c075865d0d16 0x157c1cd8b1f0812))) (q (q (w 0x7442b185710ade 0x21cc46982570316 0x232c470864f0c6e 0x1d8c04e890d0b8e) (w 0x35c3b2875b0eda 0x24344bc89db043e 0x171c31b89d9125e 0xefc2d840eb813a)) (q (w 0x29dc32e856f10f6 0x21e437e864b05aa 0x21e4366852d098e 0x14bc12185e683a3) (w 0x116432e41d38b66 0x79613789da83bf 0xfc20afc4dd02bd 0x178c43b86a70ad6))))))) (q (q (q (q (q (q (w 0x1e2a0f6c3350666 0x7de0c18187144e 0x151c0fec6e90ae5 0x2c4c27780ed0d16) (w 0x17bc615896d0a0e 0x81e15681490b8e 0x9520fec68b03f9 0x9ac110863d02b2)) (q (w 0x82e15685c70c6e 0x81c2a386970a59 0x24bc58984ef01da 0x171c2f78c2b12da) (w 0xd2c15681490786 0x70a076c5070b9e 0x14b41a580ed0626 0xf0c615892f0cf6))) (q (q (w 0x141c2e782ad0292 0x22dc275836e81db 0xdcc00683e48387 0x10fc05183ab0bc6) (w 0xc540e1855113a6 0x200c3c8865d061e 0x225434188b7107e 0x18d44a48c2b12da)) (q (w 0x5241e18525178a 0x72c28385cf055a 0x127a006c6790fba 0x3416f8ad9091a) (w 0x173c615896d0a52 0x2f1428381fd0d16 0x8340c487dd0a4a 0x2732006c83f0f22)))) (q (q (q (w 0x8a44b9800d0f6e 0x3b4103868b03fa 0x17bc41f88030f22 0xf0c2928bc50b8e) (w 0x141c2e782ad0292 0x2f1410587dd10a2 0xdf2006c7dd0a4a 0x3b633d8b590406)) (q (w 0x19144f1845711a9 0xbd417984910d4e 0x62641e88010f1e 0xdd41ce83a50869) (w 0xdec1bf81890dd6 0x12e415781bf01da 0x1e3c23c88130666 0x22dc283883d1002))) (q (q (w 0x27644b688950cee 0x33642e8855019a 0x62622b839d1261 0xfec219859910b5) (w 0x12fc2db844d0912 0xe54633853f0a0a 0x80c10482cd10aa 0x238446588730f56)) (q (w 0x6c42e809d0c6a 0x1fc411581710e66 0x276c50287c48387 0x2bcc096821f0012) (w 0x1f6c0df87a1053a 0xb5432481f3054a 0x59c03a87750386 0x6c23c885d1026))))) (q (q (q (q (w 0x17a411587f10f56 0x192c4ec88cf1196 0x12ea0e1c09d10f2 0x72e25f85910d4a) (w 0xdfc55684571191 0x12640e5888b0a5a 0x1f1413280c5166e 0x20043c7827304de)) (q (w 0x225434187f1107a 0x9a431a88e1125e 0x62c0f981bf10ba 0x233c3d5807503ea) (w 0x72e42a809d13b2 0x12fc2da82631115 0x10cc63085a70ac6 0x33442781cb10b6))) (q (q (w 0x27431a88e110aa 0x70c16882cb04d2 0x217411588230fe2 0x70e23c88130036) (w 0x70c0e5c21b010d 0x59c0b887750e66 0x4420e1c22b0fe2 0x70c46341fd828e)) (q (w 0x164435d41c38fe2 0xd0c2904207862a 0xbb429e85e50cba 0xdd41ca821905ea) (w 0x213c19980cd0312 0x70c41e88010f1e 0x11e4409882310ba 0x6c04e89d91166)))) (q (q (q (w 0x4840ad87db14ba 0x208c0e18123023a 0x211a066c1710e66 0x216c24984ab0f2a) (w 0xc541fd84090d52 0x1cc43f89290bca 0xe9401f832f06da 0x111c224816111aa)) (q (w 0x1e3c0b68755019a 0x204c411883d1002 0x23ec465899108f2 0x27444a85ed0c6a) (w 0xc4421f836e8313 0x1974176892907ce 0x1fc40c4845708b2 0x574039806f0bca))) (q (q (w 0x217441e88010f1e 0x234c23c88131046 0x2744ec88b31196 0x303c0e141898036) (w 0x32406b87550f8a 0x204c0c48161018a 0x27444a85ed08f2 0xe9406889928313)) (q (w 0x204c41181890387 0x23ec46588d308f2 0x27444a85ed0c6a 0x62406687f08313) (w 0x33434e8830819b 0x28a42698bc8819b 0x2fd20c4c21708d6 0x2d2c2eb420b9696)))))) (q (q (q (q (q (w 0x25242a685650fe6 0x122c105821f0c6a 0x68c04e85a91416 0x7ea106c1d51452) (w 0x83e0ea81a30362 0x1dc3fa82c10a25 0x130c004820d14c6 0x3341078b0516ca)) (q (w 0x68c44782310466 0x1a12106c1d50416 0x83e3f2882b0246 0x1f8c206827b0fe5) (w 0x84c47f820e8427 0x3145fa820d0f96 0x1d0c05981a301c6 0x82c0eb800901b2))) (q (q (w 0x68c34d806711be 0x24f43f9420b97ea 0x1d0c3f184bf04f6 0x9406e898f0976) (w 0x237c5fa82690416 0x4fa012c1a3013a 0x834331420b93f6 0x6d40dc83ba841f)) (q (w 0x83c109c1a31692 0x27f44a48192841f 0xbac3f28635146a 0x186c0dc848b1226) (w 0x7ec0ff81bf00ce 0x84c066820f0776 0x8343e58025043e 0x963cc81a3013a)))) (q (q (q (w 0x64e012849b1635 0x6445d686d116e9 0x68c0c982950536 0x1e64012849b1152) (w 0x64c30d8bf48327 0x5043cc80250936 0x50601287990936 0x244c01089d500f5)) (q (w 0xeea03dc7990372 0x1ee3cc807b042e 0x2e7c004841108dd 0x50401287990346) (w 0x27425f865e8327 0x82a106c7210fde 0x80c106891305d6 0x1ec3f78799013a))) (q (q (w 0x1ee19e81930e42 0x244c175809d0415 0x7fc39087ef036a 0x85c3cc81a300f6) (w 0x1e640d1807b03fe 0x1ec034872080f7 0x1ec10a879880f7 0x311c20686b88327)) (q (w 0x1d0c13d8b7d0fe6 0x38c05980d90fc6 0x9a4004823511be 0x64c1dd8b9f0d82) (w 0x68c012814100f6 0x10b2012c09d0f32 0x55436a407b881a 0x15940a440e38b52))))) (q (q (q (q (w 0x5564fd8b568283 0x64e39f88db0e9d 0x1d2a105c48d055d 0x1034412420d82ea) (w 0xf941f383a30e92 0x84e5a080cc841f 0x2852110c39b153d 0x5c43f9422b813a)) (q (w 0x2e14412422f8e6a 0x332118c09d10a2 0x4643f24027804e 0x1d8c1a2801b0fea) (w 0x4c2364119813a 0x18d437e88c111f6 0x6c3fa80cd10f2 0x46404e8763068a))) (q (q (w 0x4660d785d68027 0x7c211ec27d079a 0x8f43d980d702c6 0x18d447d8a7b0fda) (w 0x1f2c211846d022e 0xea43b180130036 0x58e04e8015068a 0x1224226824b01c9)) (q (w 0x122c0df80ed06ee 0x22cc28382af0972 0x3b604e89d912da 0x125425f86fb0edd) (w 0x10cc51d85a10916 0x3c323875e8487 0x23c411e876f0916 0xd540708ae30262)))) (q (q (q (w 0x113423b85b506c2 0x158c2bd8b730912 0x1bf407687710486 0x11b446588791322) (w 0x59c2e0801b0846 0x144c1d4843302c6 0x11e404e8015068a 0x745a14163868a)) (q (w 0x81601582e7040a 0x2d7c23b801d0109 0x2160158485040a 0x17041b480eb0ebd) (w 0x58c0e4806b02ce 0x3ae1a2801b0846 0x28941b7840916c5 0x1fa43d98b471502))) (q (q (w 0x5407587630f02 0x276445981630392 0x6c211863511f6 0x11b4502809d068a) (w 0x1dc2102c3a90016 0x8f60b385c101da 0x8f43b18a7b0fd9 0x6c211863511f6)) (q (w 0x8f604e834508da 0x2ec411e8ac70409 0x21424483770716 0x144c00d84790012) (w 0x144a042c3450752 0x14c2102c3a91542 0x2484224836b03de 0x116c06b81f10982)))))))) (q (q (q (q (q (w 0x1ecc3f58b47022e 0x5407587630fde 0x232c4c881630392 0x18d447d88790d9a) (w 0x2741a2801b0846 0x75c05384f28487 0xd8424441d783b2 0x75c27f8523126a)) (q (w 0x17b411e8205018a 0x11b4121801b112a 0x75e04e834508f2 0x12243b7837714b1) (w 0x29c224844d08b6 0x75c19680551426 0x18d445988fb0486 0x108c23c801513b2))) (q (q (w 0x8f41a2846d0036 0xc0c4f94055813a 0x15424a8a9505c6 0xd1400d8479047a) (w 0x6e408840558006 0x2bc12140a78376 0x15841528495053e 0x23ec53d87ed17f6)) (q (w 0x26fc45086350736 0x4c08b845b0f96 0x6c21184790ec6 0x214002834508da) (w 0x1dba057c09d00aa 0x2d042458495023e 0x3ac46582351322 0x2bc0b385c1047a)))) (q (q (q (w 0x72400d8055010a 0xd1423c801502c6 0xb442034055813a 0x1b34263837f0a62) (w 0x742042c09d10f2 0xb34165887b0b5a 0x2ab42c640af813a 0x3ae04e82d504e6)) (q (w 0xb44345857110f5 0x232422b865d01d6 0x1b3437e8085015e 0x1d943b688790c96) (w 0x2740b385c10eb6 0x4bc51287b2810b 0x262c2b187ed188e 0x2be04e87ef0b6a))) (q (q (w 0xc2c008803f10fd 0x1ecc06b8a2503e2 0x1e042b185ad188e 0x4604e839b0fd2) (w 0x4450d89cf0b25 0x23ec22480af0576 0xe7443986cd0dfa 0x232c43c86350736)) (q (w 0x45c22d87cb137e 0x1e043f080130fde 0xd0c23680850ec6 0x72400d89d70846) (w 0x1541fd8421002a 0x2740b183450752 0x87c4ed875e8023 0x384165866d027a))))) (q (w 0x14141b085b705d2 0x11340b38779132a 0x21e437e8b69013a 0x11e400a88cb0bd2) (w 0xd1428983950036 0x2ac09d0022 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(6,614088988508747883508341940279),(7,1425454),(8,16309420188),(9,10469507131),(10,1753174),(11,8560262142083443318919),(13,2072801),(18,127005874454574),(19,1761394),(23,138555110105305),(26,886440030163260555902432714842),(28,465521976776258930930501771351),(29,15033811097),(30,623994928667409458959724453935),(34,1121523313090437255),(35,9298280541962477576307),(36,12618090917005437362231),(37,886440030458426484283031822426),(38,96217066512522),(39,428),(42,133605495111745),(44,1053968771003711502),(47,15436218470),(50,343),(53,1278049),(54,73450914353572713774268550),(56,911196412949682883474706063431),(61,544983388365463574),(62,11678122127),(63,117659959230615),(67,8892344050211722829969),(69,1053967119858139311),(76,75264487757588882191867951),(77,1085491220020035740),(78,129),(79,8892389114248965783727),(82,1179738),(83,128107601404052),(84,13873068553795116367962),(88,8966081500107618345143),(91,1094501716333125815),(92,1094503917571219660),(93,12214255645),(97,7932928700348475007112),(99,7933018772341022417032),(101,9298240006267967611082),(102,1982578),(103,104584701487576381735501911),(105,4722929496052166516823),(111,64985555771057029763932296),(113,5030639284645523608568302324736070),(114,134156727894237),(115,8117414171427267051666),(116,72544035498885959733739567),(118,73450545549268138234568795),(126,122106119917489475700408349),(130,481935193746563098),(134,129207784546445),(138,337600488032556655317966019905505385111566),(140,1121524412870754487),(141,14351864159359312551942),(143,13208413754460270772311),(146,7342856267819662037427588050796586),(147,7342856270845887814182767992504394),(148,27202970889757340920266758),(152,8707921672963255632080),(153,238047421874214),(157,8560329699376321839247),(158,1094496219781619895),(159,1504264402646474766),(160,4612231017211802509372),(162,136904701427887),(164,563013732679901244),(168,12214992950),(170,576519582283071558),(171,8117414171427267010700),(175,136905372664016),(178,111834013960417611940257874),(180,100066027905078),(181,4665404862538723675847114367557646),(183,15636742159),(185,203425893236837),(187,136905506881749),(188,136351656902713),(189,12618608874393092939858),(190,12416499727),(196,1085496718316454063),(198,8892344074404132757649),(200,128105386918038),(201,569507429804454077632486768654),(202,12483428410),(203,126451421208593),(207,1094498968627798199),(210,69821111196306788768161806),(224,136905372663961),(225,104584702257691367991099411),(226,34714856600951611569901554382139746041323986518050),(227,1008927275427774604),(228,16644276344),(229,1085491215791759505),(230,139104396075234),(231,1035876298645831702),(233,4561019683444316522963989123113773606627647522),(239,1010196854678500961020067512386),(241,1085496716571312273),(242,11437526309087952166962),(244,16107372656),(246,11693407051768969978620065752717767249644155453446),(247,3288653839),(248,70370489188366),(251,199027308847139),(252,413),(254,66801121355896757796577416),(259,277330306792439746886575341625),(261,109412398879118454434881627),(262,123155503390744),(263,103372307846721725492936726),(264,126453501706305),(265,1135043460707270770),(272,1932160244524965910),(275,108207346902780901425987648),(277,56630755123222),(278,11289668611578937106450),(279,16644178040),(280,1117021358502051854),(283,2211030263823540322784191168659484),(290,511805950012342414503419243233543486767170),(291,623995835472481667524687380634),(294,12483043386),(295,1121530462734835865),(301,102264984453263),(310,15704342545),(312,1094477526137757862),(315,247607352773361936419642425368),(320,129207784521771),(322,12766227891567956033595),(324,1835160),(325,75264192524140601371189414),(329,828762948696744074),(331,100065222246415),(339,111829881506892948957519927),(340,3320792277422692532268),(343,13356005721448725102683),(355,111230326070596803785916464),(359,517964540790104090),(376,13208337187768711700553),(379,747778653221185014048957448206),(380,12282372246),(383,424),(386,1843286),(399,1135044011537080521),(402,12766651160112598310992),(411,1245281),(413,100957481266341228285886534),(414,9866182799),(416,1089999758523105306),(418,1835164),(422,4722884453457749278807),(423,15827698274045075341326),(424,129661279064764051601571852),(427,129207784546474),(428,108208011476459914353393751),(433,972878686863958166),(446,11812552719),(464,1085496718383653069),(468,1278104),(471,954846693886656655),(476,12765664862997775466522),(484,133605831123122),(486,1121523865665069209),(489,6936682921528885657740),(492,12618392664777339625542),(500,136349643374657),(502,134706416558269),(503,16644243576),(510,13208413754460270772294),(513,136904701657304),(515,576527279736946744),(520,1094477526070321287),(523,8634112177563386011744),(525,1040432681274515591),(526,15033835695),(529,16912711804),(534,48384350666774),(540,128653061865537),(551,1008903083084841096),(552,138548129792065),(554,138550948364315),(558,2028478672963555933725056765018140),(566,1278042),(568,118759537975446),(583,194620672491619),(584,194621209362531),(585,194621209395299),(596,4722884429816101527578),(601,8597223194669492920498),(604,576520133112717354),(610,104580717175522187203534930),(612,7627077366491404415415201427030088),(613,9003105611335123452051),(614,12618090917005437362198),(615,9187564043226314358984),(616,1085494517279613073),(621,8892389117548709028049),(628,63145347830456800377835441619514777626),(633,157241839927318),(644,153825742750172195952898288657786420150278),(649,1278096),(650,1288079525166833686),(672,1761432),(674,12323479010008984322062),(676,93696068076206599713513494),(679,16912449561),(684,9298212957725321977899),(692,833234658661392472),(694,757657087291571744494617780242),(699,1058470170803527819),(711,138548666662977),(721,990878239617548315),(732,563013732679901276),(739,3539072),(740,563016481593196636),(743,563009333223759931),(744,544997684231733304),(746,1089982722804727947),(747,1121499123901980838),(749,136905574064337),(750,14351864145614343323654),(751,828762948562706598),(752,1747451634491162658),(753,14942159955973048975366),(754,15089733908562725388294),(756,3449143),(758,3514655),(759,3547451),(760,111829881547431942942285874),(765,12766281934768450797660),(766,100616455266454),(767,3350817),(768,9298276032309361516649),(770,1805998429646979106),(771,4464621029226292117529),(772,3187043),(776,4722929482855208149042),(777,166029410197518),(778,10201284673),(780,972878684850651281),(782,14429905049),(784,3547439),(787,1504264404861640721),(790,138554169589835),(792,576519582752784426),(793,886441238941028775907484778583),(794,3408000),(795,3547447),(798,576493741612089370),(801,16644833400),(802,14942313105852063088706),(803,13208332681419566800943),(804,11806479192865622130736),(807,3547457),(810,1099011914909532372),(811,1540297598853333017),(812,3285347),(814,15052993570294320398402),(819,3285353),(820,9298244509318174605513),(821,8965964399368870273158),(823,131951596798017),(824,9298280542513307295960),(827,3514715),(829,563012083009585200),(830,136905372737689),(831,8523350641186648252554),(833,3514711),(836,14020088512500852293692),(839,136905372827873),(840,10201727040),(841,1085494516071473297),(845,101716570980494),(848,1090000867430719627),(849,547222695745580433061920735368),(854,12765664863547799822362),(856,136355885326525),(857,12618536779965415292950),(859,8929061901822569136274),(863,66800826230520022209536136),(864,1040428282691068039),(865,129758144512209),(866,73450877460084016599351430),(867,1396214296614469687),(873,129206643695786),(874,9298276039463033012434),(875,133605831188693),(876,1013430876934668433),(877,1053908840372183095),(879,136901480022191),(880,127005875183763),(885,4722776358269995270214),(887,16624574905800796888285198),(892,4722848424660730306640),(895,20771641885506027784754795814830170146),(896,8633859946850014077069),(897,8965964399369407144070),(901,101167352135815),(903,96768768565387),(904,1540287703315832914),(909,1013428677374443677),(916,4462667441652123926058495919726737),(942,76171514204273961841959128),(957,136904768684185),(963,114856808354456190638047291),(973,12618090910408166268950),(977,12618090910408166268998),(978,1040455773099253926),(980,1094503917571096746),(982,1360219038525284394),(998,9150548933144977547322),(1034,8634112172066700132366),(1044,131951059410991),(1073,66498742205441671552974988),(1075,108207716328554185647472710),(1076,1558366973212573755),(1081,3449209),(1082,1089973376754573487),(1083,247615514018863101733507317766),(1084,3383424),(1085,576527280542253112),(1087,2028466291749516060052333485178886),(1088,3481959),(1093,576522881690370096),(1094,3547423),(1095,1058448728514674830),(1096,828762948495417479),(1098,3506304),(1100,1135039063265132753),(1101,157240564826126),(1102,131953878499355),(1105,13577348635934797389872),(1110,136901748514951),(1112,129205167054990),(1113,3481935),(1114,70374113460238),(1115,3514703),(1117,102814874558598),(1120,3416379),(1124,517249969361711970492114158092102511591458),(1125,3440768),(1127,3481903),(1129,3449175),(1130,1558304301117038618),(1133,4722830383871055749134),(1135,1040432131183337622),(1136,3416445),(1138,1013430876397731993),(1141,132506923434189),(1142,10470228112),(1143,1058448728581857446),(1144,1062978718233223343),(1145,166037463359530),(1147,1094504467595583658),(1148,1896063275637334054),(1149,3416411),(1153,12618608837559453409302),(1158,416),(1159,132506654916783),(1161,1044962120432017583),(1162,1040432130981970062),(1163,1008909683174793355),(1166,16107307120),(1167,127558852329543),(1168,13208413754460270542886),(1169,1135039055814598703),(1170,842269899086766219),(1171,8892267492866079768721),(1173,842274297670213779),(1177,8966176093294126874824),(1178,138554573168849),(1179,3449203),(1181,792727552393306248),(1183,1135039612953886896),(1184,1135039612953501872),(1185,8634040080387332194393),(1186,238046012424206),(1187,8486466127797655748697),(1188,3416435),(1189,11142315338119445266446),(1190,1117021357562339383),(1191,13651153631026661179442),(1195,1040455772025577647),(1196,963886328935800966),(1197,11745239175),(1201,9298149907332754260108),(1203,11812519951),(1204,517972787127312410),(1206,3481963),(1208,103373709506519208892252182),(1212,3416427),(1214,4722848401019082522671),(1216,132506722107501),(1217,1612416766616289350),(1219,1080959577744744497),(1222,1414224295265525786),(1224,3449191),(1226,16175169744),(1228,7674638264415126954119),(1229,136904298930380),(1230,9298280542513307254996),(1231,113643749955257344492765209),(1232,16712106200),(1233,16711876785),(1234,1080966727188471920),(1236,132506252378321),(1237,1094477526070509718),(1238,1094477526070542490),(1240,72540272106373802984562775),(1241,116561923940489),(1243,119311374540934),(1246,563016481593032760),(1247,576511335945879578),(1251,127007620407462),(1252,1099011915513651410),(1253,522480784801194034),(1254,563012083009781840),(1255,2535600816102142132265419658395682),(1256,1044959372725772352),(1258,132503433502859),(1259,123709622419609),(1260,3473536),(1261,1396163716999209010),(1263,132505110650929),(1265,14942272563556993163270),(1266,133603213631638),(1268,73449143452635238231269527),(1270,576493741612023834),(1271,15704752234),(1272,15503999174),(1273,133606435250374),(1274,576491542320398358),(1275,576524531696156754),(1276,123709890822301),(1277,2744448),(1278,70373710807054),(1279,6789108968389319221384),(1280,129758144512204),(1281,32040297801453765893636102),(1282,12282175623),(1284,1044962122311319752),(1285,9298240006267967332527),(1286,563016481593065532),(1287,7627097172625338603273428251639856),(1288,13651153631026661310514),(1291,9298226493270062104711),(1293,576529479565672540),(1294,4722884429266077171738),(1296,8633918497494601515146),(1298,576509136654090295),(1299,1630361895557619754),(1301,157231907782663),(1302,13208918158718316372055),(1303,1414180314800414762),(1305,83572547919888),(1306,576493191252230170),(1308,133605831155925),(1311,136904768684215),(1313,123709823778905),(1314,247615514018863101733507391494),(1316,117659958722583),(1317,309521584144435491191459954722),(1319,203417369329699),(1321,1558296054712582203),(1325,851278747542053002),(1326,1090000314990715025),(1327,1058448728581857422),(1331,8117337594290481823883),(1332,6936818031166705787020),(1335,1932100870829899790),(1336,56630687957006),(1337,129207784399023),(1338,8633913992245169733770),(1339,15089999657227778498594),(1341,1558314197728321565),(1342,9187564045425740357849),(1343,2028456387322249135360833805762570),(1344,1558314196654506013),(1345,70374113493006),(1348,100617059180686),(1349,2028466291749516060051783729364998),(1350,1085463728604979342),(1353,4722884447410435317786),(1354,1135039063265132748),(1355,11585037196439035527179),(1356,132506923581645),(1363,2028466291749552949036331521163270),(1364,247615514129584100224161562642),(1367,576517382991380494),(1368,8117522258917835604108),(1370,129207784259722),(1373,990895282651816076),(1374,1049453074198962316),(1375,127005875183766),(1379,76171292834334579537576138),(1380,76171477315286115515269330),(1382,12619077197077225750535),(1383,1094504467595583690),(1385,183624683593798),(1390,127008761258150),(1391,2028448957264014187361744988528646),(1395,9298149907332754260116),(1396,100617059221646),(1397,9150422813657874776121),(1399,76171477315285565692346578),(1402,66498447057536491931697290),(1405,1135044011537137876),(1413,11437499272096421175334),(1415,1040455773099180175),(1419,1504258906229702670),(1420,569517102982069618609310728327),(1423,1540279456911474743),(1424,1835152),(1437,846779546095444138),(1439,824256600088977543),(1442,1040455773099180166),(1443,126458199072832),(1444,1094503917638443174),(1445,12416573610),(1446,9187564043226314383574),(1447,121510397894802),(1448,15705309290),(1449,1085495068646342832),(1452,1504261105521393678),(1453,183631797108750),(1456,6493956555211755569288),(1457,247615514129579596624601300998),(1458,101167351849095),(1459,1058470169796796554),(1461,76171219011303095710113958),(1462,123709286932626),(1464,788210208870621318),(1465,123709286916241),(1466,96768768532615),(1469,1072109273214080733941170888747),(1472,224308023345251),(1473,9298244509318174744777),(1475,9150404794861318774800),(1476,132505983910093),(1479,136904701657263),(1480,963886882651439303),(1481,183623811121199),(1482,9150548930945954291766),(1483,1612345848116207654),(1484,131955691233424),(1492,1135044011470176432),(1494,6936818041062713122950),(1495,157233317101590),(1496,14027415690),(1497,1135033558256771143),(1502,9150639029324163661929),(1510,76171477315285562806436023),(1512,8560329701026528804998),(1514,1558296054712647739),(1516,9150404784419448447030),(1517,9150675031733708955702),(1520,1058449279075877039),(1522,1932092074401251350),(1523,1094477526137757831),(1530,1040432681274720431),(1532,794714),(1534,1612345298024849446),(1536,511805451490984386646572047264784639754274),(1537,8523413693229625106566),(1538,11437499272096421175318),(1541,576524531696025650),(1549,96768767647783),(1550,117659959230487),(1551,8117486230120816607376),(1554,100953939833753197487767566),(1557,28455182449),(1559,1504258906229653551),(1560,1396163716999208998),(1562,166029477404710),(1564,138554573168781),(1569,114358941237388),(1570,126454038577217),(1571,1099011913835569335),(1573,837770698042949747),(1574,1044962122311319761),(1581,824255500577259655),(1584,1121530462734844057),(1586,1121529913650503855),(1587,1085497267669303441),(1589,136905372663992),(1590,1693423836756484184),(1593,1053921483749416976),(1597,12483518599),(1600,918844285683703957),(1606,16913195132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087246 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4845668a8b06e9 0x131446a833302b6 0x22cc46588d313de 0x27431a88fb13b2) (w 0x2be24a8a98810b 0x3c20380750229 0x14e41018219097e 0x19f40e4847918ce)) (q (w 0xfec04d83430752 0x144c1ca80550912 0x38604e83450022 0x1a9c1cd89e30895) (w 0x13b424584910daa 0xccc56680e10a0a 0x150c25280af13de 0x234c33e87650eb6))) (q (q (w 0x27644b688b31196 0x6c236863511f6 0xfec04d82e702ce 0x541ca80550912) (w 0xea41a2801108f2 0x2bba057c09d0a26 0x265438885190736 0xb9c1fd80af0ede)) (q (w 0x234c02a809b0912 0x11e400a83951196 0x440b3867d0036 0x27428983a9068a) (w 0x26e1ca8b8880ab 0x2141d081b503c5 0x108c22d87e90f02 0x12241fd83430036)))) (q (q (q (w 0x11b400a87630136 0x144c1ca805508f2 0x276a042c3450022 0x87c51284ab040e) (w 0x122c3d987eb168e 0x1fb419789c90abe 0x11241e886d7027a 0xe740c6847714f6)) (q (w 0x17a44c888fb0736 0x232c31a89bf010a 0x11b400a811708b6 0x6c23c87cb0846) (w 0x1d8c3f087e90026 0xd14008852500aa 0x4604e85130752 0x286a009c20d0e85))) (q (q (w 0x15604e84a30942 0x2e62042c57b16e5 0xa5a04dc4870382 0x121c3bd40af9862) (w 0x155425940e1836a 0x158412e84bc81d7 0xd8c06c8b6d01d6 0x121c23c841b0606)) (q (w 0x251433940eb8642 0x54c36185450226 0x314162855500ea 0x11c4138825f001e) (w 0x4407581af0dbe 0xddc00d84790b0a 0x38404d8487090a 0xd7c1ae827d049e))))) (q (q (q (q (w 0x26a41e683210732 0x26400740eb8136 0x43c05e80ef16ea 0x2bec00881bb0222) (w 0x169c4d480e10036 0x26c23c80eb090e 0x20a4445891c8133 0x23e4465409b813a)) (q (w 0x1d445a40e1813a 0x840ff80eb801e 0x44604e84bb05d6 0x1d4414816b01d1) (w 0x9fc04c40e9801e 0xf5413f86188133 0x121c00d8afb1342 0x21463041158132))) (q (q (w 0x26613f81150132 0x5da08ac09d1115 0x302097cb73090e 0xd7c60f8063000e) (w 0x223c074413d9562 0x6c41bb833d16a6 0x11e400a81ab1692 0x13fc4d4893481d3)) (q (w 0x6c5d88af50532 0x2d4c1234163890a 0x5ae00d81d9025a 0x28fc07480c102c5) (w 0x26409e82c502d6 0x6c4008801b090a 0x176c2bd859d025e 0x29bc30f40c1890e)))) (q (q (q (w 0x3c3d6807500be 0xd7427f88f1037e 0x5ac5d880c10712 0x2d2400a813d058a) (w 0x16740d581b10022 0x6c23c85db0af6 0x4bc04c848506ee 0x7fc1d7814e8183)) (q (w 0x121409e81dd0532 0x11e40888b1881d3 0x2409586c48223 0x3a45a5807d0222) (w 0x440db81ab06ee 0x11e403f81b10372 0x218a074c35f05c6 0xd7c0748007025a))) (q (q (w 0x1512074c011090a 0x271c44a88b702fa 0x24fc2bd80e90732 0x6ac0d889a1147e) (w 0x121c1bb84790372 0x6c060812f0132 0x9b439740c1813a 0xb142bd813c81d3)) (q (w 0x4bc06089a10022 0x26424384850036 0x121c0dc899c8183 0x23b2088c0c10036) (w 0xb144d083d5183e 0x121c242811105ce 0xa8a088c01b0132 0x22542f684f71136)))))) (q (q (q (q (q (w 0x17542bb412b813a 0x100c18080290012 0x307403f823b0256 0xea2014c68f08f2) (w 0x1c03181610b46 0x1d444a85ed0052 0x2dac5d4807d001e 0xf5460e82e71732)) (q (w 0x6dc4d08a3f133a 0x11e40dc81ab0362 0xc7c04c8487090a 0x274088801b0182) (w 0xc0c36080ea8053 0x11e424c84bb05d6 0x259c2a24063813a 0x2a542018895116e))) (q (q (w 0x6e40d581b100c6 0xc7c01483950716 0xddc00d84790182 0x2162014c09d090e) (w 0x18e04e884d1362 0x1f6014848718d5 0x226203fc1190b4d 0x34c4fb87ed0916)) (q (w 0x6c3fa87e50746 0x121c01485a50ac6 0x11e400a80cd00fa 0x2c3c2a240c1813a) (w 0x6bc23c81ff00ce 0x824282800f0d86 0xddc08a852b0406 0x121c01485a7097e)))) (q (q (q (w 0x22dc43c86cd0182 0x264337809d112a 0x1852075c0c100fa 0x3ac24589f70746) (w 0x26423c80150182 0x121c01485a50ac6 0xee204cc09d019a 0x32409183a312e2)) (q (w 0x3343a187cb0fca 0x232c469890d11f6 0x30604e88950bda 0x1c41b98b9302dd) (w 0x21e444a86cd116e 0x135c25f837708f2 0x1f424380290b4e 0x1c623c8015013a))) (q (q (w 0xa42d280850131 0x2472014c071090e 0x26c0074071822a 0x8e427f8497122a) (w 0x96c09a855f00a6 0xd7c55d815316da 0x12141bb82e906a6 0x161c32a89a90022)) (q (w 0x14e23c80290036 0x9740de820300e1 0x2f45b6855f0472 0xc8401b8c1f021e) (w 0x121c1bb805305c6 0x121400882c5027a 0xa42c389a9126a 0x184438f40538036))))) (q (q (q (q (w 0x1c604e81710e6e 0x2940388025058d 0x8740f588790d9a 0x87c12e81bd0406) (w 0x39c5b680f90abe 0x12141bb847101b2 0x12fc008801b090e 0x1c604e89a90052)) (q (w 0x1c8403481a5032d 0x1f623c80150f96 0x192409181ef02c1 0x2e1c39b871f1862) (w 0x5400d80d702e2 0x29403e808588f2 0x17a443c864b02a2 0xa444a85ed1196))) (q (q (w 0x24740388099813a 0x44162813d00a6 0x6c2c389a9090a 0x26448e40538052) (w 0x4f44d4805304f2 0x44242801b058a 0x1c60b88a3280a7 0x1bf411284570389)) (q (w 0x21e46058a930dda 0x1c8c2b282ad0246 0x1cc438c87370e3e 0x2741d187350e42) (w 0x11e400a80a502e2 0x30204cc01b0052 0x29404c87ef00fa 0x26a423c8015019a)))) (q (q (q (w 0xa5c612405380a6 0x24ca03ec0d71492 0x1fd204cc49509b6 0x30639b809b82e2) (w 0xdcc1b880d5154d 0x22dc33b81610386 0x232c44a88d30bda 0x5c409187810fd2)) (q (w 0x27400a8069014a 0x244ea800e81cf 0x31406e80d90a2a 0x1c545cc848708e2) (w 0x1c9c44a85ed02da 0x14c1db80e70e42 0x65404e847906ee 0x1df43de887681cf))) (q (q (w 0x48c0b081c301ae 0x35c52281f081d7 0x3ac3d887d30efe 0xbb417a81710fca) (w 0x54034837306e2 0x17b446588d308f2 0x27444a8677116e 0x39c02983b706ee)) (q (w 0x1c74042872080a7 0x17a42f680530e4e 0x21e446588950c96 0x14e04e802901ce) (w 0x1cbc25c85af0649 0x80444782d5037e 0x9bc057818b03de 0x1c9c39b8479002a))))))) (q (q (q (q (q (q (w 0x17a443c864b0e3a 0x225433b88b71196 0x6c03a800f00ce 0x3b40664085813a) (w 0x5424380d3015f 0x1c82073c09d08f2 0x1cd40298377010a 0xffc1f140858052)) (q (w 0x110c075c11d10ee 0xdc40f882ed05ea 0x234c45b808506e6 0x1cd41bb88cb112a) (w 0x1c9c38c872b0052 0x11e400a871d01ae 0x3843df4085813a 0x3bc0878179155e))) (q (q (w 0xcf40c581ad003e 0x6245a588b103f6 0x121c1bb81d5042e 0xa423c801500a6) (w 0x38604e808500d2 0x22dc1b98aa706e1 0x1ef44d48895076e 0x34406b80d50efa)) (q (w 0x58207cc09d06ee 0x17b443b8c0b0142 0x22541db80cd17b6 0x1efc43f89a90132) (w 0x29c43be87bd0f92 0xbb407c838f06ee 0xcbc19a801505ea 0x6043774099813a)))) (q (q (q (w 0x26a2050c183030a 0x1544204111876e 0x474220811110ee 0x27417a82ed03e2) (w 0xdc407c80990142 0xddc00a8895116e 0xdc422183e7013a 0x234c2f688b702c2)) (q (w 0x3c07c88cb112a 0xa4042806901c2 0x6c1bb8479002a 0x27445a4055813a) (w 0x3c0df87ac8133 0x6c49a88f109fe 0xcb42e3862100a6 0x1a4541809d00aa))) (q (q (w 0x15604e8377010a 0x3aa070c9f30199 0xcbc0b0883910fe 0x7dc17682f5066a) (w 0xdcc1b8807d16b2 0x234c2f688b712da 0x8c4465889513b2 0x11e400a837700aa)) (q (w 0x27404280690052 0x3641da4055814a 0x2fc2c083d708e2 0x121c24284790036) (w 0x144c4d480550052 0x2160b8872e80fb 0x1a84151825d138d 0x240ec86d30732))))) (q (q (q (q (w 0x12643708abf01ba 0x1f449a80851132 0x154029801b01a6 0x6c228809d019a) (w 0x22ec53389ac80fb 0x11c406e80d90012 0x121c24289a9017e 0x3ae02a80530022)) (q (w 0x3642c38b6d188d 0x3ac5cc801b13ca 0x14e02a80530052 0x54029807d0149) (w 0x14cc1cc405588f2 0x1b0c4e8835d0642 0x27dc45b848b06e6 0x1f941d18377112a))) (q (q (w 0x1fcc2b284790fc6 0x27400d87f50052 0x1fd403480d30fda 0x1543f187210fca) (w 0x6c23c8053019a 0x1c43484053813a 0x70a029c05300ab 0x124c35385e313c6)) (q (w 0x1cc1be81bf0972 0x27416e818700de 0x11e444c881480d3 0x14c1ca83770036) (w 0x1be44264071813a 0x80c2978899108a 0x21e4366837700d2 0x19dc2f688cb11a6)))) (q (q (q (w 0x14c1ca889500e2 0x2112034c09d0036 0x6c37c884b01da 0x14c1ca848706ee) (w 0x2ef4426407d813a 0x1b0c282806881b3 0x313403e80d900d3 0xe540148479097e)) (q (w 0x1a2075c54300a6 0x7bc25740698a86 0x232c08a82f31322 0x1a440a884d1086) (w 0xe541bb847900fa 0x1a604e80eb00a6 0x1e9400780750131 0x31344f881af05d6))) (q (q (w 0x1a61bb847900d2 0x1f64e68899103d 0x6c4138377097e 0x26602983951042) (w 0x313440e84c100f9 0x209441388210132 0xddc00d847900d2 0x1a602983950052)) (q (w 0x14c1ca801b1131 0x3645cb884280fb 0x274199812481d7 0x3ac0f7811481f3) (w 0x1c402580f901b2 0x2644014837708f2 0x18c4ec896d1196 0x14c1ca80cd00fa)))))) (q (q (q (q (q (w 0x1c02025c09d0036 0x23c49d8b610f4a 0x6bc1818021036a 0x12c62689f10376) (w 0x14c1c88479037e 0xdf41b9408f80fa 0x31344f882eb036a 0x2ef206cc37708f2)) (q (w 0x80c297811509ce 0x364038804b06fa 0x22dc03e8063011e 0x33443c88950d9a) (w 0xa41bb801b00d2 0x5404e8053072a 0x15944fb404b88f2 0xa3a034c09d0746))) (q (q (w 0x1f02038c123055a 0x1c43eb819f03ca 0xf2410f87ed103e 0x214c5b98069019a) (w 0xa423c881f10a2 0x17a4182804b00a6 0x6c2e385ef1196 0x8541be408f813a)) (q (w 0x289c03a81bf001e 0x12c029837716b2 0x1f404789d912da 0x31341ac407d813a) (w 0x264403e88210132 0xe5401484791196 0x274182804b00a6 0x201a025c09d13f6)))) (q (q (q (w 0xd2450d407d86b2 0x1794332833b15a6 0xdbc1b9803f00e6 0xfe04e8895116e) (w 0x14bc2d982c90fc9 0xf6c4de823f1802 0x27dc2a683a7007e 0x1f424a80cd0aca)) (q (w 0x1bb437e8991126e 0x208443c88cb0d9a 0x20943fc8785104e 0x2dcc1db848b100e) (w 0xa402983950096 0x139400d847906ee 0xcd4225403f813a 0x4740e140738242))) (q (q (w 0x45c0f3805a80fb 0x11242db83510a5e 0x19742f984590a1e 0xdc403785e50002) (w 0x1e2441b807d10ee 0x19dc0668495108a 0x1bf446985ed116e 0x232c44a80690d9a)) (q (w 0xbcc16b848b10f2 0x604e82f505da 0x21dc2f281df0889 0x17b433b807d00e6) (w 0xe8c465889511a6 0x1e444248495019a 0xbb417a8001107e 0x604e82d705e6))))) (q (q (q (q (w 0x48c14882ad0fe5 0x1fba02dc0290fba 0xff43ea408f844e 0xab404740998fb2) (w 0x12c2458053072a 0x33424a8099145e 0x26442f7805b00d2 0x23c424588cb0b8e)) (q (w 0x3c49a84ff037e 0x41b7832d1726 0x12c5b983b7007e 0xa40298083072a) (w 0x604e801b06ee 0x154410f827917e9 0x12c24a80cd0916 0x3c5548b9280b7))) (q (q (w 0xa9c1dc87c900b6 0xedc24587df08aa 0x21041bb805316e6 0x3341d1801b0f26) (w 0xdc202dc04b092a 0x23e03a8b931552 0x195c3ac8a5d00b5 0x24dc24a80cd0746)) (q (w 0x1e4c047800f10be 0x19dc03e80011082 0x22dc46588d30bda 0xedc01f8029112a) (w 0xddc029804b16e6 0x212a01fc09d0036 0x216401f86010c66 0x232c4c8848b0002)))) (q (q (q (w 0xe540258895116e 0x27400d802900a6 0x2da000c479002a 0x14c1c884790162) (w 0xfe02584970936 0x2894005840910ed 0x274175830306de 0x101c2048a4a80b7)) (q (w 0x12ec25f852b0b2a 0x1b6c618818b00b6 0x17b445b867700fa 0x1b3437685e911a6) (w 0x21443c588390ffa 0x1f0443c88cb112a 0x2dcc1db839101ce 0x11e41bb802900a6))) (q (q (w 0xc140258001092e 0x2cfc181405b813a 0x23c053800f1226 0x87c21c807d017e) (w 0x22cc46985ed0cee 0x30ac46588950c7a 0x1fb43eb82ad0246 0x2741db878b1072)) (q (w 0x16c01f801101da 0x14c5b98391090e 0x125c24d847906ee 0xfe182804b0002) (w 0x267c09c82b502fd 0x17fc0e981490b72 0xcc4154865d0ae2 0x131c27684ef03c2)))))))) (q (q (q (q (q (q (q (w 0x1b3437686fd12da 0x27644e685070cf6 0x1fe43c2881f10f2 0x11f401f88251036) (w 0x2dcc1db848b0106 0xddc01480530096 0xa604e83050002 0xdc403e850d15bd)) (q (w 0x25b417682f509da 0x234c2f688b70cee 0x22544ec81550666 0x1e3441d884d1196) (w 0xc1401488210ffe 0x12c5b983b70916 0x41bb8053072a 0x1bc2844029813a))) (q (q (w 0xbd45ac807d09da 0x22dc33b896d05da 0x27640aa88d30bda 0x214c31688cb112a) (w 0x1e4c402882710b2 0x401488171082 0x12c5b983b70916 0x11e41bb8053072a)) (q (w 0x332000c09d0036 0x156c066402991ee 0x12e2af80cc807f 0x126a029c4950199) (w 0x27416a405b8a86 0x23e04e85968107 0x165204cc09d0b25 0x2742db40a7813a)))) (q (q (q (w 0x36604e85b28163 0x332073c2330199 0x150c24c40eb8af6 0x3e62a1899c81db) (w 0x27d2088c6d50199 0x26ac0664115813a 0x46604e8a24822f 0x1baa092cac90199)) (q (w 0x27443d412b813a 0x4be04e84c8825b 0x232a09cc09d0b8d 0x27451a413d813a) (w 0x55636b80cc829f 0x3320b0c5430eb9 0x19540664163959e 0x5be04e834c82d7))) (q (q (w 0x1ada0bbca390199 0x2b1c066417d8a86 0x60e04e824482ff 0xfb20c6c5430ce1) (w 0x2744fb41958a86 0x69649980cc832f 0x3320d5cbe70199 0x2f3406641af84e2)) (q (w 0x6f662380cc8377 0x3320e0c09d0c79 0x2744fe41c38996 0x72604e84e8838b) (w 0x3320e8c09d12f9 0x319406641d38f52 0x75e04e8c6c83ab 0x27b20efc09d11b5))))) (q (q (q (q (w 0x27425441e1813a 0x79e2a1887483cb 0x3320f7c66b0199 0x2744df42058e06) (w 0x8764d680cc840f 0x332112c54314b9 0x27450e422793d2 0x34e04e80d28463)) (q (w 0x7c2119c09d0c61 0x39406641f1813a 0x8d64f280cc81cb 0x33211dc4110199) (w 0x150c1a040b7816e 0xf62a1803c847b 0x33201cc09d0071 0x150c0b940b98172))) (q (q (w 0x1b603680cc82e7 0x3320f6c09d03d9 0x274071419f833e 0x2740c940e3819a) (w 0x4600880cc813b 0x192a066cb870e41 0x4d40a9419383f2 0x11e43dd41359576)) (q (w 0x10cc60e423f82d2 0x1eea121c1690f76 0x1ee2122c1690036 0x91e02786830f36) (w 0x90c11f801507f6 0x116c3dc4243847e 0xaf413b424b8d12 0x3240b3824b0576)))) (q (q (q (w 0x1bf43af877d0f7a 0x26f411f801503f2 0x9143e482430f8e 0x5e44de425187f6) (w 0x9143e482430f8e 0x3f4125425387f6 0x94c4eb83430c8a 0x10b41f1830f073e)) (q (w 0x2640b487bb04a2 0x90c3e38bd9137a 0x13c37686fd0d06 0x5412287c903f2) (w 0x1df43de875f047e 0x123a07ec3fb0f6a 0x18242ee811b152e 0x1784288812e8237))) (q (q (w 0xab406c811b0d6a 0x4bc15b81408237 0x19643338605091e 0x129c08d822d0c52) (w 0xf7c187894f032e 0x1bf43da877d0f7a 0x4e42f7813d126e 0x15940fc86ed0132)) (q (w 0x3541fd89bd04e6 0xf6400a411b81a2 0x117453b8a0c825f 0x1e6c1f1839f0cba) (w 0x1ecc097830f0236 0x10844eb80150686 0x4dc3da877d0f7a 0x13c341847d01fa)))))) (q (q (q (q (q (w 0x15940fc86ed0132 0x8dc06c40fd87f6 0x5e208dc5650d12 0xfec2c489bd01fa) (w 0x5460e824681fb 0x3f43e3841f0866 0x5b43d940fd87f6 0x6c3e4412f8e7e)) (q (w 0x1943cd40fd81fa 0x1eec0ba87b280cb 0x23920b4c01b0283 0x64c04141978002) (w 0x2ee05d875e8107 0x64e4eb81fd0911 0x5a43e483b301c5 0x2fc0a386d881c7))) (q (q (w 0x18404688e4828f 0x7c2046c03313f2 0x6c40c941fd80ea 0xc4048809500c2) (w 0x1b3445187be846f 0x7e43e384bb0a0a 0x275c21989b706ce 0x144077810f0906)) (q (w 0x6a43e18081000e 0x22410d81b5042a 0x11e400082030362 0x1bfc3d840518062) (w 0x1f1c0848309175a 0x11340a189f90296 0x65c040827f028e 0x1740c987c313ae)))) (q (q (q (w 0x14404b808700c2 0x1f243da877d0f7a 0x8dc3d9803102d2 0x14605d81410002) (w 0x1844eb81470211 0xbcc26080e28113 0x3f421987bf0f8e 0x43c3e184bb017e)) (q (w 0x6c410d81b5020e 0x7c0028089012e 0x8dc028801d0042 0x5400080bb0062) (w 0x4bc0a8814108f2 0x158c10f804a80a3 0x2fe18982f08177 0x2664049805d0011))) (q (q (w 0x3f6553844481c7 0x8a45858c1b0519 0x4261fd8064820f 0x4be2678b4d008d) (w 0x3e617284d501f1 0x4620a0c3fb0131 0x2f94027414387f6 0x1d406281f0828f)) (q (w 0xb2c363829e82a3 0x5d43f04169854a 0x4ac3fc41758ff6 0xb5c0ba84790fee) (w 0x5aa095c2db05b2 0x100c092417582ee 0xcfc00383b30036 0x2e40e982e905f6))))) (q (q (q (q (w 0x2e6070805306ae 0xa450b80270605 0x2e417280e106ae 0x2e42014c01b00a6) (w 0x166c0d240b987d6 0x2e401f812508f2 0xfe00d80e100a6 0xfe01f80530805)) (q (w 0xfc092867f0425 0x3840298a0105c6 0xa40b180570036 0x15c1738a0080af) (w 0x134c0d2405780a6 0xb9c0bf82e5004e 0xa402b84f90036 0x4940138b908173))) (q (q (w 0x2e400d80e1007e 0x5fc0d48b52807f 0x14c1718add0636 0x15c27c801b01c2) (w 0xa601f80b90052 0x12d408584d502f1 0x51c61882eb04d2 0x14409c80d70c6e)) (q (w 0x62c008819d13f2 0x2cc00280ad168a 0x120c0aa839b0766 0x44201fc027002a) (w 0x120c0aa803f0806 0x14e013847a807f 0x66c0078151022d 0x44c45d81ab1696)))) (q (q (q (w 0x2b611e87e280af 0x5b43a889690e91 0x1f62056c0ad002a 0x66c00440b3934a) (w 0x29f40af40b983b2 0x1f92070c4dd0002 0x13844fc410b8c2a 0x4421985a70912)) (q (w 0xec092c00104fe 0x24409d87ea82a3 0x266c06480610456 0x10bc1fd8001002a) (w 0x6cc0d4805502da 0x311209dc9a3036a 0x4640ef82eb0976 0x2ac416285d700a2))) (q (q (w 0x1d0c4cd807500c2 0xfec24184290276 0x6a40d889a3036a 0x15400d80150406) (w 0x12ec104809c8277 0xb144db87530bae 0x6b401681b70a7e 0x18404b8abd1562)) (q (w 0x6c24184291336 0x20204ec7430002 0x25404b802100ba 0x27e44d984e10656) (w 0x268424480eb08ce 0x9c03a809d0103 0x20204ec0110002 0xb45e840818002))))))) (q (q (q (q (q (q (w 0x1fac04b8abd035a 0xfec4cd822b00c2 0x54064816d0102 0x15401380110002) (w 0x3c02a813b013a 0xb614480270022 0x164040c22b1889 0x6b403382c511de)) (q (w 0x307404b80931562 0x5144cd86df00c2 0x15410a895b136e 0x400884830852) (w 0x541fd82890036 0x22a049c02d004e 0x52c0ea8b8f03de 0x13841958097060e))) (q (q (w 0x119c4fc895b1366 0x4424489a300aa 0x268407580270002 0xb601680930512) (w 0xb4013812508f5 0x67414584ba805b 0x5d2049c4d704f6 0x2ff43c44027804e)) (q (w 0x212a04ec181030e 0x203423d801b01a6 0x1fa075c843103a 0x4ac53f407f84f6) (w 0x49452183e0824b 0x1e24226845708b2 0x17b4341807d106e 0x4ee027867700e6)))) (q (q (q (w 0x141407085c91091 0x4ec222832d09f6 0x20341d1804f0cee 0x212c40e800108f2) (w 0x54a070c0ed039a 0x30e428280b1054a 0x3b407084fb0196 0x23404440cb8b52)) (q (w 0x122409281428113 0x236226845708b2 0xa408c831510cd 0xa141b68b630926) (w 0x2345ea844911aa 0x28ac03785e50d52 0x1e343ec889d03e2 0x223406b88211076))) (q (q (w 0x220402786770272 0xb3a037c12b05fe 0x4ac2f1408d889a 0x50e09585e48277) (w 0x23220a2c12b0bb9 0x4ac4e7414b8256 0x556095818282a7 0x46a0afc12b03d9)) (q (w 0x15c10e411b8256 0x4b405d811480af 0x27e04f84968177 0x6ea095c1a702f9) (w 0x24ac11380b902a2 0x15c07381af04c2 0x5b4008875904f2 0x152404740b98fea))))) (q (q (q (q (w 0x314493408f84de 0x1d6402785ed175e 0x2e422a87f502da 0x2e604d8737072a) (w 0x440b680870eb1 0x1cdc05c800f0432 0x1f72043c7f50136 0x1b3437682ad141e)) (q (w 0x41204dc1f90106 0x1f2c3f287ed0246 0x130404d85588173 0x8241f48c4503e6) (w 0x30e419f84ff00b2 0x3c0ed83d300c2 0x233c0f4805512b6 0xb425d853f05fe))) (q (q (w 0xb140d881b9140a 0x2d940be82690022 0x19c00f8021003a 0x6c00080050006) (w 0x1d6200fc47918f6 0x174420687cd00e2 0x541f4810b188a 0x8648688c103d2)) (q (w 0x1d6202cc0890121 0x31140b684c1141e 0x1bb4366808307d2 0x316c007408383f2) (w 0x20e04182030412 0x1fac3a186070fe5 0x1c82041c1e90106 0x2263f587ef0c4e)))) (q (q (q (w 0x541348a050105 0x20e00d801f08f2 0x7d41018095130d 0x9940c581ad00ea) (w 0x444880dd001e 0x1d6403887488137 0x84575810582da 0x233c00f84790136)) (q (w 0x6c48688c105fe 0x86041870b043e 0x6fc062820109e5 0x48c0c5814f04ca) (w 0x1fbc3f987e51242 0x845a387cb0fd6 0x2204041870b043e 0x11e402782ff0bda))) (q (q (w 0x31428a4021803e 0x13c01485ed0256 0x943f280838172 0x11e400a80050f96) (w 0x1564007409b8042 0x87c53a814f00e2 0xc09582670052 0x48c0d3801f000a)) (q (w 0x53e00d890d1182 0x3c156898d0401 0x31406e8baf0eb2 0x17b4460816d029e) (w 0x7c00d804f121a 0x840a7c123034e 0x28143a040218136 0x26c010815182da)))))) (q (q (q (q (q (w 0x84502810a8043 0x1404180248043 0x20e0a78479002a 0x20e04181510f95) (w 0xa410f81d1103d 0x1d2406e812b04ce 0xab40d3800502da 0x1f3c00d88270fca)) (q (w 0x4ae54680a48137 0x69c041809b001e 0x4aa041c021003e 0x277c257409b8342) (w 0x3742fe818b03ea 0x3c03a816d0e92 0xbfc46788810136 0x26e3f2881d05e6))) (q (q (w 0x25425f8b970421 0x80c61a412b8a7e 0x40c581ad0256 0x1c610f80708257) (w 0x3140be8267010e 0x26c002812b0a2a 0x11e400a801f0042 0x233c02785ed0002)) (q (w 0x243446082ff1102 0x1d0a043c01b0106 0x21c28a80c9140a 0x20c04d804f0bda) (w 0x11e400a801f0042 0x85c0ff40838002 0x20c00780878342 0x162010c021003e)))) (q (q (q (w 0x5c43b0871f0056 0x5b43a080dd02ce 0x7c00080210f96 0x37421983628043) (w 0xbda015c02104fa 0xbfc467805500ea 0xac0c5801f0002 0x20e0b6874080b3)) (q (w 0x16600781ad00b1 0x164133821f0209 0x6c48688c10106 0x7e00f8ae90056) (w 0x84016827b1895 0x21a200fc01f0046 0x102c33b848916c6 0x8ac027814707f6))) (q (q (w 0x11e40008b470fd6 0x3243f287e90f02 0x840fe80248043 0x1f943a181230192) (w 0x54015801f0f96 0x288200fc4790016 0x1112010c0e70052 0x1004553812508b2)) (q (w 0x841d186b3028e 0x3245d781130242 0x1e0400f800b0006 0x19dc03e81eb0fd2) (w 0x17b423c87e30d06 0x6c3fa87e5009e 0x87c4e54021804a 0x1fcc13381170aca))))) (q (q (q (q (w 0x843a1804501ba 0x6c3fa87e30fca 0x860d3801f08f2 0x15443c880d31405) (w 0x24dc2b2807d00e6 0x272c2f686830cee 0xae1d1804f027a 0x154202cc0dd157d)) (q (w 0x18ac247854b0ada 0x1cec0a1813b0d52 0x5b4069807d00e6 0x19dc34185ed0746) (w 0x92409e8937009e 0x129400f82830016 0x6c01080590b1e 0x12da005c479002a))) (q (q (w 0x1534053848b097e 0x99c1348565043e 0x11406e841b104a 0x1bb449b816d0e92) (w 0x2c41381f9027a 0x2e01081a70036 0x69c0d7823b0d35 0x15c0ee800b003e)) (q (w 0xc00580110052 0x1334085400b803e 0x13c3418021802a 0x11624b819f01d6) (w 0x1a0c0108c450fd5 0x8606280dd009e 0x6bc0d8809500a9 0x8c00e80dd0042)))) (q (q (q (w 0x7c23c80010032 0x4cc09c40198016 0x4402b818b037e 0x7600c801f022e) (w 0x9940d881b7012d 0x4344ca87ad0336 0x188400c80011402 0x3b455a81bf0272)) (q (w 0x86001800b003a 0x14fc1d48c3907a5 0x296c14d82f9140a 0x1400182670322) (w 0x7ac00f80010036 0x6fc01088f30032 0x18840768003156a 0x16005801d0272))) (q (q (w 0x281402281590159 0x2c23c801f000a 0x17c40744005803a 0x13340628267043e) (w 0x82c40740198342 0x1e4544401d902e 0x2cc01a801d0032 0x3ac002800f0506)) (q (w 0x25b4440804f0d06 0x67c09e893705fe 0x6c0058479092e 0x250200cc01f115a) (w 0x640438b65042e 0x66002800f0036 0x2d9c44780ed0475 0x1400781a10032))))))))) (q (q (q (q (q (q (q (q (w 0xe001801f0016 0xcda002c07916e1 0x2c84002806b01c6 0x11342e4400588fa) (w 0x66077810e8017 0x1f2a00ec2f30389 0x105a00fc7e50246 0x20b419982330332)) (q (w 0xdf40ff8a5f037e 0x2d6a010c81900ce 0x16c41684bd0666 0x8c2011c19911de) (w 0x794165813916f6 0xa243f3803b0246 0x11623c80531032 0x8cc45b8023082d))) (q (q (w 0x2d44199804f0042 0xec59d8be1037e 0x15602988190512 0x27fc0118941024d) (w 0x22dc4b6833301b6 0xbfc0108b510012 0x894018895b009e 0x1f4449280550582)) (q (w 0xec1a28b21008a 0x11e402988190512 0x8430e87ba8043 0xec20e84790512) (w 0x29a2010c4790512 0x2c8401880bd01be 0x2c82011c479068a 0x11e4022c03b009a)))) (q (q (q (w 0x11e401d89170046 0x11e420e803a8047 0x18401880c6809b 0x11e40228b21068a) (w 0x4d401886a280ab 0x11406d80bd00aa 0x8c23c8b21068a 0xcc6404023809a)) (q (w 0x113c0a681c706b6 0x17403b870f000a 0x2c840268023000e 0x11e401d8021068a) (w 0x1dc018844e800b 0x8541a28b2100ba 0x1e23c803b1642 0x1c02280310185))) (q (q (w 0x1e23c8b21068a 0x934083861d00a1 0xd14152803b0582 0x13423c80530042) (w 0x18dc002800704d2 0x114c34440238bde 0x7e437e8023191a 0x145fc82a50272)) (q (w 0x1623c802100a6 0x1c002827f0c85 0x258a002c54108f2 0x31cc1ba400780ba) (w 0x96c0034021827e 0x5e2003c05d0122 0x332011c275004a 0x6d425d403182e2))))) (q (q (q (q (w 0x10c119403b8352 0x1423d40418082 0x1f417a80fc8087 0x20943c8820f0746) (w 0x116206840101ea 0x159415280390f99 0x1d6450683a317aa 0x6c02287570e92)) (q (w 0xfec0008489089a 0x13c33b86830bda 0xa24486894902e6 0x1f9201cc005002a) (w 0x54226801f059e 0xfec03f4045800a 0x6544d0404d8072 0xb3c0854053853e))) (q (q (w 0x45410f80530226 0x5b4022804d00a2 0x12242268005002a 0xe41fd82890002) (w 0x32a022c0f701ea 0xcb426689f901f2 0x44c0ac87390ea2 0x1ab454080d3088a)) (q (w 0x1143a487590746 0x1a0c33b86fd0072 0x5400d804f03f2 0x4244844d000a) (w 0x1f5a01cc3fb0512 0x1f7c3ec8045815e 0x10341f7404d8036 0xb2029c005002a)))) (q (q (q (w 0x28aa029c0530072 0x294c5ea8b6307ba 0x25640de40558246 0x4410286b1046a) (w 0x1543e680390006 0x102402785ed0cee 0x1d3439d87490eae 0x4244844d00a6)) (q (w 0x1400a83fb0512 0x1ce45c189f880b3 0x122c1578a7b0ea6 0xe4014803f1286) (w 0x1d241fd80010912 0x25e402786770eb2 0x6c0298005121a 0x161c025403f8512))) (q (q (w 0x5e42318115043e 0x424480390022 0x51c1cd8b9507f6 0x1d5c01f894705e6) (w 0x1402c8c1d002a 0xb4144801b00a6 0x1e6c41240398072 0x13c11080ba807f)) (q (w 0x1bb42b280a880a7 0x16603281f9104e 0x153c02c80f31379 0x1400a801b0072) (w 0x73a02cc3ef0512 0xa4064805d8102 0xa24002801500b2 0x1400a40678072)))))) (q (q (q (q (q (w 0x8c0dd80b880d7 0xfbc134827502f2 0x19c035805d00b2 0x8e01c82890036) (w 0x1ec05c82eb016d 0x1e6035816d004a 0x8c03c805300a1 0x1ac1f7805900ba)) (q (w 0x1ac064803900ce 0x1d3c03280288047 0xaa02cc7490456 0x5bc2b48261043e) (w 0x143a387570072 0x2fa015c0230eb2 0xcd45b181431702 0x1c440ae801d162e))) (q (q (w 0x4f445b86831322 0xac014874f009e 0x31460e80d101aa 0x1d24021801b00b2) (w 0x1d1c39d874d0072 0xae01184e5000a 0x17a4469808f07c5 0x6c106405990e6)) (q (w 0x17601187430046 0x143a380d30e91 0x1d64011802b0ea2 0x1d02033c02300ba) (w 0x1ae0de804b00e2 0x52406c89810ea5 0x4b404c82cb097e 0x43ac87430072)))) (q (q (q (w 0x4c0fc86fd0dda 0x8c02e87570ea2 0x5e408a40138056 0x12c035821f0e7e) (w 0x1d0c01c83e30736 0x1a0c3a4875900ce 0x1d1c48688c1009e 0x158c011805d000a)) (q (w 0xd3c22540138026 0x19dc009815902ba 0x1d1c3a48333009e 0x8c0158751000a) (w 0xe406480648027 0xb40858005002a 0x115c55340238026 0x19dc067844b0f46))) (q (q (w 0x34406a81590d06 0xe41d18065009e 0x143a3873b0e9a 0xa2400d87590e92) (w 0x4e009802d0046 0xfa011c1690235 0x234c35988d300b2 0x4c13c81e68057)) (q (w 0xfe00d8a0b0073 0x1f8c3f280d30fd9 0x1d40fa803d1246 0x3c09c8621007b) (w 0x1665a2818b0346 0x12641380490f91 0xfec0ac808d0911 0x13c34187a3028e))))) (q (q (q (q (w 0xd1c22f405d8746 0x48c5ea85670772 0x904127822d10be 0x123c2a8854b0ac6) (w 0x4ec34a86a70c56 0x17417982f5028a 0xe8c03e813700e6 0x11f441384230f26)) (q (w 0x13c33b86830bda 0x19e124890d1292 0xe1a035c0050311 0x19d4222837108b2) (w 0x19dc45b814502be 0x115c0924071809e 0x184c0af844508b2 0x1ac03cc00f00ea))) (q (q (w 0x17403982f505da 0x17b400083a300fa 0x188402786770d06 0x24344a481730272) (w 0x1ae2528005002a 0x19c03586930149 0x6c002801509ca 0x1ae00980430002)) (q (w 0x2c201cca730071 0x65c0f9844d059a 0x140c2828519037e 0x1d4617832d09f6) (w 0x1743f28039001e 0x1ac07680e105e6 0x13c45b81f90dfa 0x139403381390c42)))) (q (q (q (w 0x400d8005002a 0x105201cc0130086 0x15ac03281450d0e 0x15442a580c5030a) (w 0xfc245816500d2 0x252423e801301e2 0xbb403c83a3121a 0x1f402e807305ea)) (q (w 0x1a0c2f680010746 0x4e4310804f0cee 0x54486894902e6 0x8542ef4069800a) (w 0x1ae00981a304f2 0x1f3c32482691895 0x87c508882480f3 0x1e445d82a30126))) (q (q (w 0x62c0df8b450916 0x1d410481f503e6 0x294410806b001e 0x129403487e508da) (w 0x24344a481f90c96 0x19c00181390c42 0x6c002801509ca 0x10c01c80130002)) (q (w 0x174179806880d7 0x1a600280150002 0x824196828103e5 0x1f9440e8821185e) (w 0xfc007807500d2 0x19c01c806b01da 0x6c000801309ca 0x4e4310804f116e))))))) (q (q (q (q (q (q (w 0xe60218005002a 0x11340ac81090911 0x18b41d184450772 0xfe0278677104e) (w 0x5c41dc815b00e1 0xbd417687ed02be 0x34c03e807305e6 0x19dc34185ed03ee)) (q (w 0xe8c4868979009e 0x25240b9847d0a4a 0x6c01c803f121a 0x4002801500ba) (w 0xf400740678086 0x210c5a289570316 0xbac03380d305e6 0xc09c862100ba))) (q (q (w 0x5401c803f00b6 0x10c000801b000a 0x12242b28140807b 0x28244fc8825097e) (w 0x40028b83025e 0x14fa033c05b0036 0x123425584bf0436 0x403380eb05e6)) (q (w 0x4f44c881f90dda 0x162033c81f000a 0x294033805b0006 0x6c01f803d08da) (w 0x1400a80390002 0x260c1e640598086 0x3ac01a82f3091a 0x207c033806300b2)))) (q (q (q (w 0xfc01e846d014a 0x6c00080130072 0x1400a813d1322 0xf0455340358086) (w 0x113424784450a96 0xfec09d84890d4e 0x19403e807305ea 0x1e4c02483a300ba)) (q (w 0x19dc34185ed104e 0x35c4868949009e 0xbd40af403980a2 0xc340278683099a) (w 0x25241d18a4f00ca 0xb3c222811d121a 0x1941fd8489089a 0x13c33b83a300ba))) (q (q (w 0xe402880d7007b 0x25240b9803509ca 0x6c0028015121a 0x65a024c0430002) (w 0x86426881e313f2 0x58424440598026 0x1024011405b8866 0x9bc1ff8c050f9e)) (q (w 0x44c02d88250056 0x4c02c800f175e 0x7e437e813d08fa 0x4e431b804f0bda) (w 0x139401c805101ae 0x24344a48173006a 0x400d8005002a 0x1f940b380a508da))))) (q (q (q (q (w 0x2092011c0430092 0x27e428280470b92 0xfec2448131089a 0x1a0c01180ed1206) (w 0xe402880d7009e 0x25240b9803509ca 0x6c0028015121a 0x10c024846d0002)) (q (w 0x10cc07c871a8047 0x11e00d80010026 0x122411181530015 0xffc1fd89db014e) (w 0x2094015826f0aca 0x18dc0fc86ed027a 0x1e143f280d70272 0x3b42338a948017))) (q (q (w 0x2c21980470912 0x12423680231042 0x400984e50072 0x24344a481730036) (w 0x14400280150086 0x5cc01e4023806a 0x5401f890d1292 0xae000801b000a)) (q (w 0x12240758a2d0319 0x18c0058433008e 0x11b4052881f00ce 0x35c011803f0056) (w 0x4009803500a2 0x5409e89910036 0x300a005c043000a 0x1b2011c0050006)))) (q (q (q (w 0x854045402b9176 0x1405c8014806b 0xb413c81ba8073 0x10c014801b0026) (w 0x9e4149403d8016 0x39c02b849703b2 0x2c0098005033e 0x410b809e807f)) (q (w 0xf401f40478086 0x2c0148034807b 0x1222011c0430046 0x11345fa88df01fe) (w 0x23ec47081c9043e 0xab448681e10382 0x30438f80850246 0x40098023014a))) (q (q (w 0x2c02180290036 0x8e0f5802502e2 0x173c00684a10295 0x1f4026806f055a) (w 0x17b4000800b03ee 0x1400a804f0d06 0x36021801b0bf6 0x1fb2012c7870f9d)) (q (w 0x1f4006806f015e 0x17ec1848669004a 0x4226848313f2 0x25e447d80290022) (w 0x1a0c2f6890d11c2 0x540058051009e 0x36021801b000a 0x8e405580b515cd)))))) (q (q (q (q (q (w 0xbc1f1839b0096 0x6c000848907f6 0x54021800b0022 0x1a0c06b800d000a) (w 0x1400a8051009e 0x212006c00b005a 0x1c0c5871f1296 0x3ec080800904ca)) (q (w 0x44c57380bd0206 0x5c40018013175e 0x4e431085ed00ea 0x8c0078039009e) (w 0x2c008800d0052 0x10c00084890036 0x1c0628abe800f 0x4c33489f9000f))) (q (q (w 0xa400680110002 0x26021801b0016 0x2ebc28a80451139 0x2d8a01ac0430016) (w 0x235422482071072 0xd40ac80d50073 0x27e42fd8309004a 0x1400a844d0906)) (q (w 0x23ec00580290022 0x13c2f6890d11c2 0x6c09c86210c26 0x8c00780750086) (w 0x4c0048007001a 0xff442c4007801a 0x6c5d9885f1096 0x2600280150086)))) (q (q (q (w 0x10c4eb800111d5 0x137c195400d8026 0x10c0008013006e 0x1cb408f87348047) (w 0x54044891d02e2 0x64c04b4025800a 0xcc19581b504f2 0x5ac2458023004a)) (q (w 0x118c23389f90b0e 0x4400080130906 0x264402788b70016 0xc183801b027a) (w 0xe0038043000a 0x18416281571885 0xbc013848b004a 0xc24489d7001a))) (q (q (w 0x2c00880010026 0x4f44c8804f116e 0xe021801b000e 0x2c231858701c9) (w 0x9a006c0430036 0x8e0068489005e 0x10c00d80010016 0x9c0018496804f)) (q (w 0xe003800b0022 0x5c401886490e3d 0x1f2c02a81ce8063 0x29406080310fd2) (w 0x243447d82030432 0x4e4327804f0bda 0x274001805101ae 0x1400a813d1322))))) (q (q (q (q (w 0x27e4184844d000e 0x10c00580110036 0x1c0218001013e 0xcac0dc81928063) (w 0x256c10a8307012e 0x122c01880250066 0x22dc0008013001a 0x1409e8991009e)) (q (w 0x27e42338483000e 0x36021800b0022 0xc640e85150fa9 0x63c0ef82d11861) (w 0x1d45d7801f0062 0x7e002801501ae 0xe6c424826f0175 0xfec0bd81cf0456))) (q (q (w 0x7c007800d0912 0x13c34185ed0002 0x35c00381390c6e 0x10c005800300a2) (w 0xb2001c005002a 0x243a001c0030016 0x12241fd811905d6 0xa4000866913f2)) (q (w 0xc01e80510036 0x54021800b0022 0x28ac01c4007800a 0x7e26c891e801b) (w 0x340ad80210332 0x35c052891d03ee 0x24344bc88fb0052 0x14402788b70bda)))) (q (q (q (w 0x2c0088003007a 0xc2400280150086 0x85435f81ee801b 0x27e4006803312b6) (w 0x440008013089a 0x3600580430006 0x14c0aa82af1299 0x29448e839d045e)) (q (w 0x24344bc802901ae 0x1a0c58f81f90dda 0xbb44eb8343009e 0x12fc00989f10916) (w 0x46417581990976 0x1c006848907f6 0xc01e80510002 0x10c00280150022))) (q (q (w 0x12c14d87290016 0x66401d802f03f6 0x46458f82eb0736 0x3424483fb13ae) (w 0x1a0c0008013000e 0xf4028801b009e 0x10c00580110006 0x20fa003c005002a)) (q (w 0x48443f400d83ae 0x207c0208128805f 0x444245800d005e 0xbb417a839b0146) (w 0x10ac08c8b1f0686 0xa400983fb13ae 0x7e4376804f0d06 0x5400580430036)))))))) (q (q (q (w 0x62c00f400d800a 0x20a448e81f50042 0x188402788b7014a 0x6c00086690272) (w 0x7e00580430052 0x45400b82690031 0x12c10f84d9046e 0xcc2c381c3169e)) (q (w 0x122423189f9003e 0x1d40508baf001a 0x40098007001e 0xa406b8283026e) (w 0x14400d804f0bda 0x2c0088003007a 0x1e00280150086 0x4f445b89910049))) (w 0xaa006c007009e 0x34458895b00ee 0x44539848b008e 0x3600380030016))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1843409),(1,186),(2,215),(3,2031847),(4,13208985781440458227810),(5,115),(6,16644923567),(7,1425454),(8,1278066),(9,152),(10,1753174),(13,2072801),(14,56630687907854),(17,76171477238719422747877490),(19,16644849821),(22,2039922),(23,2028466291749516060052333485318150),(30,12550856861),(33,224),(39,428),(40,1490998),(47,15436218470),(80,247723820377620494),(82,1179738),(140,48384350666807),(156,432),(158,420),(163,47834259308566),(165,63140865400599605772963154063910207522),(180,93698650796019504145473591),(189,12618608874393092939858),(229,1085491215791759505),(248,1745010702),(277,56630755123222),(795,3547447),(803,13208332681419566800943),(833,3514711),(1136,3416445),(1158,416),(1224,3449191),(1259,123709622419609),(1276,123709890822301),(1354,1135039063265132748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2087246 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x400684970045 0x2c02180110036 0x110c00e400d800e 0x17c179814703e2) (w 0xf402880d7014a 0x5400580110006 0x4a00bc075000a 0x52a00cc0430396)) (q (w 0x20dc3f5884502d2 0x44c00486471092 0x7c447086371322 0x1c4868139027a) (w 0x3400780750142 0x144002801501ae 0x2c0088003007a 0x27e454a83090916))) (q (q (w 0x4244844d08ce 0x3c00b80190036 0x10c0088007001a 0xbc0bd40018016) (w 0xbb417a8837103a 0x7c408c822b0d06 0x1400a80d7009e 0x41fd89d70686)) (q (w 0x35c03a80a10026 0xf40288005002a 0x10c00580110006 0x125c003800d001e) (w 0x2c0088007004e 0xb005a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h95 h96 h97 h109 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2087246 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2227,Z3488⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1443 u90 90) u96 96),(R Z2456 u47 47),Z3721⟩,⟨Z606,(R (R Z1793 u97 97) u103 103),(R Z2751 u125 125),Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2019 39),(R (R Z3013 u90 90) u114 114),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4129 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,Z2256,Z3543⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R u15 Z633 15),(R u98 Z1837 98),(R (R Z2804 u86 86) u114 114),(R Z3903 u96 96)⟩,⟨Z960,Z2070,(R (R Z3118 u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4151,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1297 18),Z2285,Z3594⟩,⟨(R (R Z509 u66 66) u90 90),Z1536,Z2652,Z3803⟩,⟨Z705,(R (R (R Z1904 u97 97) u103 103) u109 109),(R Z2911 u128 128),Z3924⟩,⟨Z1025,(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128),Z4045⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),Z2367,Z3651⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R u84 Z2693 84),Z3840⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3945⟩,⟨(R u18 Z1077 18),(R (R Z2191 u47 47) u59 59),Z3321,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4115,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1191,Z2231,Z3495⟩,⟨Z382,Z1455,(R (R Z2487 u80 80) u128 128),Z3733⟩,⟨(R Z613 u80 80),Z1799,Z2756,Z3881⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2051,Z3071,Z4005⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,Z1248,Z2261,Z3559⟩,⟨(R u65 Z437 65),Z1502,Z2598,Z3774⟩,⟨Z643,(R u98 Z1841 98),Z2878,Z3909⟩,⟨(R u84 (R u82 Z997 82) 84),Z2083,Z3177,Z4030⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4156,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1341,(R (R Z2300 u47 47) u61 61),Z3613⟩,⟨(R u15 Z519 15),Z1617,(R Z2670 u20 20),Z3813⟩,⟨Z716,(R u34 Z1911 34),Z2922,(R Z3930 u109 109)⟩,⟨Z1039,(R u98 Z2151 98),(R u63 Z3265 63),Z4049⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1394,Z2371,Z3680⟩,⟨(R Z560 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3849⟩,⟨(R u16 (R u15 Z781 15) 16),(R u39 Z1959 39),Z2969,(R Z3951 u109 109)⟩,⟨(R u18 Z1089 18),(R u111 Z2197 111),Z3333,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4120,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1203 u20 20),Z2240,Z3521⟩,⟨(R Z401 u80 80),(R (R Z1471 u31 31) u61 61),Z2512,Z3739⟩,⟨(R Z617 u80 80),(R u34 Z1810 34),Z2768,Z3885⟩,⟨Z936,Z2055,Z3091,Z4013⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4138,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1273,Z2267,Z3575⟩,⟨(R u65 Z446 65),Z1509,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R (R Z667 u79 79) u109 109),(R u39 Z1855 39),(R Z2884 u55 55),Z3914⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2106,(R Z3198 u61 61),Z4034⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1355,Z2331,Z3620⟩,⟨(R u15 Z525 15),(R u16 Z1623 16),Z2679,Z3828⟩,⟨(R Z720 u80 80),Z1929,(R (R Z2938 u59 59) u61 61),Z3935⟩,⟨Z1048,(R u98 Z2160 98),(R u63 Z3269 63),Z4056⟩⟩,⟨⟨(R u15 Z317 15),Z1404,(R Z2377 u109 109),Z3686⟩,⟨Z565,Z1754,(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2978,Z3956⟩,⟨(R (R Z1151 u31 31) u55 55),(R u111 Z2203 111),Z3341,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4124 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,Z2252,Z3538⟩,⟨Z406,Z1481,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨Z628,(R u98 Z1827 98),Z2782,Z3898⟩,⟨(R u84 Z950 84),(R Z2060 u103 103),(R Z3096 u59 59),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4143,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1282 u81 81) u90 90),Z2271,Z3582⟩,⟨(R u65 Z452 65),Z1516,(R Z2643 u119 119),Z3797⟩,⟨(R u16 Z687 16),Z1872,(R (R Z2906 u119 119) u128 128),Z3918⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u34 Z2119 34),Z3220,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z244,Z4164,Z244,Z244⟩,(R (R Z1367 u31 31) u59 59),Z2337,Z3637⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),(R u84 Z2683 84),Z3833⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1938 98),Z2958,Z3939⟩,⟨Z1069,Z2170,(R u63 Z3273 63),Z4061⟩⟩,⟨⟨Z332,(R u84 Z1428 84),(R u127 (R u111 Z2414 111) 127),Z3706⟩,⟨Z593,Z1770,Z2736,Z3866⟩,⟨(R u16 Z795 16),(R u39 Z2013 39),Z2992,Z3960⟩,⟨(R Z1176 u95 95),(R Z2220 u123 123),Z3464,(R Z4083 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2228,Z3489⟩,⟨Z353,Z1447,(R u111 Z2462 111),Z3722⟩,⟨Z607,(R (R Z1794 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z3877⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2020 39),(R (R Z3015 u90 90) u114 114),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1239,Z2257,Z3545⟩,⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u15 Z634 15),(R u98 Z1838 98),(R (R Z2805 u86 86) u114 114),Z3904⟩,⟨Z961,Z2076,(R (R Z3119 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1299 18),Z2294,Z3595⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2653,Z3805⟩,⟨Z706,Z1905,Z2912,(R Z3925 u96 96)⟩,⟨Z1032,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128),Z4046⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1391 u123 123),Z2368,Z3668⟩,⟨Z554,(R u98 Z1735 98),(R Z2694 u114 114),Z3842⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z1949 98),Z2965,(R Z3946 u96 96)⟩,⟨(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3325,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4116,Z88,Z88⟩,Z1192,Z2232,Z3496⟩,⟨Z386,Z1464,Z2488,Z3735⟩,⟨(R Z614 u80 80),(R u34 Z1800 34),Z2757,Z3882⟩,⟨Z917,Z2052,Z3085,Z4007⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,Z1254,Z2262,Z3560⟩,⟨(R u65 Z440 65),Z1503,(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨Z650,Z1850,(R Z2880 u55 55),Z3910⟩,⟨(R u84 (R u82 Z998 82) 84),Z2086,Z3194,Z4031⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4157,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1343,(R (R Z2302 u47 47) u61 61),Z3614⟩,⟨Z521,(R u16 Z1618 16),(R Z2671 u20 20),Z3823⟩,⟨Z717,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3931⟩,⟨Z1043,(R u98 Z2152 98),(R u63 Z3266 63),(R Z4050 u96 96)⟩⟩,⟨⟨(R u39 Z310 39),Z1395,Z2374,Z3682⟩,⟨(R Z561 u79 79),Z1746,Z2719,Z3854⟩,⟨(R u16 (R u15 Z782 15) 16),(R u39 Z1962 39),Z2971,Z3952⟩,⟨Z1129,Z2198,Z3335,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1208 u20 20),Z2242,Z3524⟩,⟨(R Z403 u80 80),(R (R Z1473 u31 31) u61 61),Z2513,Z3741⟩,⟨Z618,(R u34 Z1811 34),Z2778,Z3886⟩,⟨(R Z938 u20 20),Z2056,(R Z3092 u59 59),Z4015⟩⟩,⟨⟨⟨Z185,Z4139,Z185,Z185⟩,Z1274,Z2268,Z3577⟩,⟨(R u65 Z447 65),Z1510,Z2624,Z3791⟩,⟨(R (R Z668 u79 79) u109 109),(R u39 Z1866 39),Z2897,Z3915⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2112 u97 97) u109 109),(R Z3199 u61 61),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4161,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1363 u31 31) u59 59),Z2332,Z3632⟩,⟨(R u15 Z529 15),(R u16 Z1625 16),(R u84 Z2680 84),Z3829⟩,⟨(R Z721 u80 80),(R u98 Z1932 98),Z2946,Z3936⟩,⟨Z1063,(R u98 Z2161 98),(R u63 Z3270 63),Z4057⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1407,(R Z2378 u109 109),Z3688⟩,⟨(R u16 Z571 16),(R u39 Z1763 39),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2989,Z3957⟩,⟨(R (R Z1153 u31 31) u55 55),(R u111 Z2207 111),Z3375,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4125 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1227 84),Z2253,Z3539⟩,⟨(R u1 Z417 1),Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨(R u15 Z630 15),(R u98 Z1828 98),Z2787,Z3900⟩,⟨(R u84 Z951 84),Z2064,Z3111,Z4020⟩⟩,⟨⟨⟨Z194,Z4145,Z194,Z194⟩,(R (R Z1285 u81 81) u90 90),Z2273,Z3589⟩,⟨Z455,Z1519,(R (R Z2645 u119 119) u123 123),Z3799⟩,⟨Z702,Z1877,(R (R Z2907 u119 119) u128 128),Z3920⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u34 Z2122 34),Z3221,Z4041⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4165,(R Z268 u2 2),(R Z268 u2 2)⟩,Z1370,Z2339,Z3639⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),Z2690,Z3835⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z3941⟩,⟨(R (R Z1070 u81 81) u86 86),Z2172,(R u63 Z3274 63),Z4062⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u84 Z1429 84),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3716⟩,⟨Z595,Z1780,(R (R Z2747 u119 119) u125 125),Z3868⟩,⟨(R u16 Z796 16),(R u39 Z2014 39),Z2994,Z3981⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3465,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1184,Z2229,Z3491⟩,⟨(R u16 Z361 16),Z1452,(R u111 Z2463 111),Z3724⟩,⟨Z611,(R (R Z1795 u97 97) u103 103),Z2753,Z3879⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2021 39),(R (R Z3016 u90 90) u114 114),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4131 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1242,Z2258,Z3546⟩,⟨(R u1 Z426 1),Z1500,Z2594,Z3771⟩,⟨Z637,(R u98 Z1839 98),Z2859,Z3907⟩,⟨Z962,Z2077,(R (R Z3120 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4154,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3596⟩,⟨Z512,(R (R (R Z1548 u86 86) u90 90) u96 96),Z2655,Z3806⟩,⟨Z707,(R u34 Z1906 34),Z2920,Z3926⟩,⟨Z1037,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128),Z4047⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1392 u95 95) u123 123),Z2369,Z3670⟩,⟨Z558,(R u98 Z1736 98),Z2700,Z3847⟩,⟨(R u16 (R u15 Z779 15) 16),(R u98 Z1950 98),Z2966,Z3947⟩,⟨(R u18 Z1083 18),(R (R Z2195 u47 47) u59 59),Z3327,(R (R Z4069 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,Z2233,Z3505⟩,⟨Z392,(R (R Z1469 u31 31) u61 61),Z2499,Z3737⟩,⟨Z615,(R u34 Z1801 34),Z2761,Z3883⟩,⟨Z934,Z2053,Z3086,Z4009⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4136,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1256,Z2265,Z3572⟩,⟨(R u65 Z441 65),Z1504,(R (R Z2616 u55 55) u59 59),Z3786⟩,⟨Z652,Z1852,(R Z2881 u55 55),Z3912⟩,⟨(R u84 (R u82 Z999 82) 84),Z2088,Z3195,Z4032⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4158,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1344,Z2329,Z3617⟩,⟨Z522,(R u16 Z1620 16),(R Z2673 u20 20),Z3826⟩,⟨(R Z718 u80 80),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3932⟩,⟨Z1044,(R u98 Z2154 98),(R u63 Z3267 63),Z4054⟩⟩,⟨⟨(R u15 Z314 15),Z1400,Z2375,Z3683⟩,⟨(R Z563 u79 79),(R u39 Z1751 39),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u16 (R u15 Z783 15) 16),(R u39 Z1971 39),Z2972,Z3953⟩,⟨Z1130,Z2200,Z3337,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1214 84),Z2249,Z3525⟩,⟨(R Z404 u80 80),Z1478,Z2525,Z3742⟩,⟨(R u15 Z621 15),(R u34 Z1813 34),Z2779,Z3895⟩,⟨(R u84 Z948 84),Z2057,(R Z3093 u59 59),Z4017⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4140,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1277,Z2269,Z3578⟩,⟨(R u65 Z449 65),Z1513,(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨(R (R Z670 u79 79) u109 109),(R u39 Z1867 39),Z2901,Z3916⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2116 u97 97) u109 109),(R Z3200 u61 61),Z4036⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4162,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1364 u31 31) u59 59),Z2333,Z3633⟩,⟨(R u15 Z530 15),(R Z1628 u31 31),Z2681,Z3830⟩,⟨Z722,(R u98 Z1936 98),Z2947,Z3937⟩,⟨Z1064,(R u98 Z2163 98),(R u63 Z3271 63),Z4059⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1413,(R Z2379 u109 109),Z3689⟩,⟨(R u16 Z572 16),(R u39 Z1764 39),Z2732,Z3862⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2990,Z3958⟩,⟨(R (R Z1154 u31 31) u55 55),(R u111 Z2209 111),Z3445,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4127 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1232 u86 86) u96 96),Z2254,Z3540⟩,⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u15 Z631 15),(R u98 Z1829 98),Z2793,Z3901⟩,⟨(R u84 Z952 84),Z2065,Z3112,Z4023⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4147,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1286 u81 81) u90 90),Z2275,Z3591⟩,⟨Z486,Z1520,(R (R Z2646 u119 119) u123 123),Z3800⟩,⟨Z703,Z1888,(R (R Z2909 u119 119) u128 128),Z3922⟩,⟨(R u84 Z1021 84),(R u34 Z2125 34),Z3222,Z4042⟩⟩,⟨⟨⟨Z275,Z4166,Z275,Z275⟩,Z1381,Z2351,Z3641⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),(R u84 Z2691 84),Z3837⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z3943⟩,⟨(R (R Z1072 u81 81) u86 86),Z2174,Z3317,Z4063⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1430,Z2435,Z3718⟩,⟨Z600,Z1781,(R (R Z2748 u119 119) u125 125),Z3873⟩,⟨(R u16 Z797 16),(R u39 Z2016 39),Z2997,Z3983⟩,⟨(R (R Z1179 u95 95) u119 119),Z2224,Z3467,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4114 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1190,Z2230,Z3493⟩,⟨Z380,Z1453,(R u111 Z2466 111),Z3725⟩,⟨(R Z612 u80 80),(R (R Z1798 u97 97) u103 103),Z2755,Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),Z2037,(R (R Z3017 u90 90) u114 114),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,Z2259,Z3550⟩,⟨(R u65 Z434 65),Z1501,Z2597,Z3773⟩,⟨Z638,(R u98 Z1840 98),Z2871,(R Z3908 u109 109)⟩,⟨Z963,Z2080,(R (R Z3122 u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4155,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),(R (R Z2299 u47 47) u61 61),Z3602⟩,⟨(R u15 Z518 15),(R (R (R Z1552 u86 86) u90 90) u96 96),Z2664,Z3808⟩,⟨Z715,(R u34 Z1910 34),Z2921,Z3929⟩,⟨Z1038,(R u98 Z2148 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4048⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),Z2370,Z3677⟩,⟨(R Z559 u79 79),(R u98 Z1739 98),Z2707,Z3848⟩,⟨(R u16 (R u15 Z780 15) 16),Z1955,Z2968,Z3950⟩,⟨(R u18 Z1087 18),(R (R Z2196 u47 47) u59 59),Z3328,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4119,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1202,Z2235,Z3506⟩,⟨(R Z400 u80 80),(R (R Z1470 u31 31) u61 61),Z2511,Z3738⟩,⟨(R Z616 u80 80),(R u34 Z1802 34),Z2767,Z3884⟩,⟨Z935,Z2054,Z3088,Z4011⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4137,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1260,Z2266,Z3574⟩,⟨(R u65 Z443 65),Z1507,(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨(R (R Z666 u79 79) u109 109),(R u39 Z1854 39),(R Z2883 u55 55),Z3913⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2093,Z3197,Z4033⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4159,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1349,Z2330,Z3619⟩,⟨(R u15 Z524 15),(R u16 Z1622 16),Z2678,Z3827⟩,⟨(R Z719 u80 80),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3934⟩,⟨Z1046,(R u98 Z2157 98),(R u63 Z3268 63),(R Z4055 u109 109)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1401,(R Z2376 u109 109),Z3684⟩,⟨(R Z564 u79 79),(R u39 Z1752 39),(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2977,Z3955⟩,⟨Z1135,(R u111 Z2201 111),Z3339,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u84 Z1215 84),Z2250,Z3536⟩,⟨(R Z405 u80 80),Z1479,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨(R u15 Z622 15),(R u98 Z1826 98),Z2781,Z3896⟩,⟨(R u84 Z949 84),(R Z2059 u103 103),(R Z3094 u59 59),Z4018⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4141,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1280,Z2270,Z3579⟩,⟨(R u65 Z450 65),Z1515,(R (R Z2642 u119 119) u123 123),Z3795⟩,⟨Z671,(R u39 Z1868 39),Z2904,Z3917⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2117,(R Z3201 u61 61),Z4039⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1366 u31 31) u59 59),Z2335,Z3635⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1663 1) 34),(R u84 Z2682 84),Z3831⟩,⟨(R Z723 u80 80),(R u98 Z1937 98),Z2948,Z3938⟩,⟨Z1065,Z2166,(R u63 Z3272 63),Z4060⟩⟩,⟨⟨Z329,(R Z1415 u20 20),(R Z2380 u109 109),Z3697⟩,⟨(R u16 Z584 16),(R u39 Z1765 39),Z2733,Z3863⟩,⟨(R u16 Z794 16),Z2011,Z2991,Z3959⟩,⟨(R (R Z1155 u31 31) u55 55),(R u111 Z2214 111),Z3463,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4128 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2255,Z3542⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨(R u15 Z632 15),(R u98 Z1836 98),(R (R Z2802 u86 86) u114 114),Z3902⟩,⟨(R u84 Z953 84),Z2067,Z3113,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4149,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1290 18),Z2281,Z3593⟩,⟨Z498,Z1525,Z2647,Z3801⟩,⟨Z704,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2910 u119 119) u128 128),Z3923⟩,⟨Z1023,(R u34 Z2128 34),(R (R Z3224 u125 125) u128 128),Z4044⟩⟩,⟨⟨⟨Z282,Z4167,Z282,Z282⟩,(R (R Z1389 u95 95) u123 123),Z2355,Z3649⟩,⟨Z547,(R u34 Z1719 34),(R u84 Z2692 84),Z3839⟩,⟨(R u15 Z735 15),(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z3944⟩,⟨(R (R Z1074 u81 81) u86 86),Z2185,Z3318,Z4064⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u84 Z1440 84),(R u16 Z2448 16),Z3719⟩,⟨Z601,Z1792,(R (R Z2750 u119 119) u125 125),Z3874⟩,⟨(R u16 Z803 16),(R u39 Z2017 39),Z3003,Z3985⟩,⟨(R (R Z1180 u95 95) u119 119),Z2226,Z3475,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
