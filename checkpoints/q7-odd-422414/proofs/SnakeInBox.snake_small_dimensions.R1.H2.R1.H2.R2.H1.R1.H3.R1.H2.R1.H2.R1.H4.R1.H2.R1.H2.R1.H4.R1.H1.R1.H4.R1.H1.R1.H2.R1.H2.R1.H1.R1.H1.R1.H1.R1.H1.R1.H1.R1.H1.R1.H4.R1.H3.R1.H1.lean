import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2082397 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362001438) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 7181393995) (lf 16712114419)) (node (node (lf 918828892453707914) (lf 12885450816) (lf 918828892453707914) (lf 918828892453707914)) (lf 11142049619144025096206) (lf 7852499029) (lf 3490077)) (node (lf 47830836371475) (lf 11437233557518980268054) (lf 14698569883) (lf 3457359)) (node (lf 51131384569869) (lf 33539064438813) (lf 13282196222757233557544) (lf 3416479))) (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (lf 3288670217) (lf 7315628109) (lf 136905641238745)) (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 1540279456911474710) (lf 3162411)) (node (lf 963870385950048390) (lf 35737953558553) (lf 995415378645057692) (lf 3359067)) (node (lf 157232243359758) (lf 581699) (lf 13355929156955920744490) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 102266258800686) (lf 92918464454791) (lf 92918464454791)) (lf 58827026554891) (lf 1712209) (lf 1056833)) (node (node (lf 936836693155217544) (lf 16242221170) (lf 936836693155217544) (lf 936836693155217544)) (lf 133602945179827) (lf 66526426882121) (lf 3309875)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 133606435250403) (lf 3424615)) (node (lf 1400995) (lf 5839052807) (lf 15906726061) (lf 102264782405656))) (node (node (node (lf 5033517067) (lf 12214640694) (lf 5033517067) (lf 5033517067)) (lf 8633913990596238000266) (lf 102158438002440724053245970) (lf 3293449)) (node (lf 14161436819) (lf 7852171315) (lf 977398781112287384) (lf 3408193)) (node (lf 50031738707987) (lf 33539064487963) (lf 1612345848116297766) (lf 3391859)) (node (lf 1876149) (lf 5973286921) (lf 1666395641519816754) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 15435874334) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 99740291233316286277107722) (lf 16443662517)) (node (node (lf 1140973575) (lf 15369502784) (lf 1140973575) (lf 1140973575)) (lf 1360112928808026126) (lf 14295916693) (lf 3473695)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 6241869901) (lf 3277139)) (node (lf 86322065875085) (lf 11658630518499183001628) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (lf 11342766217) (lf 15906480331) (lf 136905574121656)) (node (node (lf 10035389073414974177288) (lf 136353804124246) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 32439284441139) (lf 14564384967) (lf 3359023)) (node (lf 10330573028832560988180) (lf 35737953542169) (lf 8657805393) (lf 3539291)) (node (lf 106113677893785) (lf 11953940565911115726914) (lf 130307900137643) (lf 9664503824))) (node (node (node (lf 110512261177481) (lf 119858445107246) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 14027432081) (lf 3227907)) (node (node (lf 3422740499) (lf 133056342933606) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 8120901705) (lf 3473719)) (node (lf 17044376608779) (lf 136902151184565) (lf 827491) (lf 3211625)) (node (lf 827433) (lf 127007083520135) (lf 15906480301) (lf 10201374744))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 3020251149) (lf 133605361377491) (lf 3457297)) (node (lf 86321931657363) (lf 7852236853) (lf 51133398278171) (lf 3547567)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 128108608643239) (lf 3277173)) (node (lf 56628003282983) (lf 13490512009) (lf 134706483716275) (lf 10469810204)))) (node (node (node (node (lf 89070240874630) (lf 11677319203) (lf 89070240874630) (lf 89070240874630)) (lf 8486285992611741450374) (lf 119860459298954) (lf 16443416757)) (node (node (lf 25840603750411) (lf 136352327729216) (lf 25840603750411) (lf 25840603750411)) (lf 11745411214) (lf 16443482325) (lf 3195173)) (node (lf 100615582834835) (lf 101167352135846) (lf 12839352759550854397980) (lf 3424599)) (node (lf 720662262378037388) (lf 1441222253865304120) (lf 16712016041) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 14832738445) (lf 16376496348)) (node (node (lf 114908697059469) (lf 128657491050586) (lf 114908697059469) (lf 114908697059469)) (lf 63225878470707) (lf 14430036119) (lf 3506479)) (node (lf 101715631349911) (lf 66524816023577) (lf 193522637176920) (lf 3375457)) (node (lf 105563922071696) (lf 1745101) (lf 129758144315562) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 128654538260526) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167038635) (lf 50033618231379) (lf 3350935)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 136903762043093) (lf 3359035)) (node (lf 50029725442067) (lf 136902151184537) (lf 1876195) (lf 3457387)) (node (lf 1384611) (lf 1646665) (lf 1933520) (lf 133051108442136))) (node (node (node (lf 13624500363) (lf 117660227125306) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 1089988771796639890) (lf 3162391)) (node (lf 954862087519248530) (lf 12416622741) (lf 1558296054712647706) (lf 3260741)) (node (lf 120409073885339) (lf 12550815914) (lf 127558852821158) (lf 3375481)) (node (lf 56628003266567) (lf 15638143177) (lf 134156727763122) (lf 136349911810076)))) (node (node (node (node (lf 2617319431) (lf 12482723875) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 7315497035) (lf 13872528070710125199448)) (node (node (lf 2080497671) (lf 16241279043) (lf 2080497671) (lf 2080497671)) (lf 35737416622121) (lf 1761367) (lf 3326245)) (node (lf 118209782161559) (lf 1515577) (lf 121510733389981) (lf 3178841)) (node (lf 990878240020267148) (lf 12953518240) (lf 1925227) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 16241680498) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026571307) (lf 183623811153990) (lf 16376496348)) (node (node (lf 7674566190327676371080) (lf 15436914790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031301390908245950482) (lf 66526426882133) (lf 3244337)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 63229100089443) (lf 3539297)) (node (lf 352291) (lf 1630279) (lf 1941739) (lf 10200834072))) (node (node (node (lf 2885804043) (lf 105565330604086) (lf 2885804043) (lf 2885804043)) (lf 129204361715851) (lf 50033618214931) (lf 3547567)) (node (lf 12013723795) (lf 8929061901273685835922) (lf 136903762043033) (lf 3522875)) (node (lf 50029859659795) (lf 9150418326558640242840) (lf 1892455) (lf 3244397)) (node (lf 1482921) (lf 5973352521) (lf 64329148555347) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 6241820755) (lf 3375385)) (node (lf 30238650343447) (lf 31339772796967) (lf 14832853195) (lf 3342663)) (node (lf 981870491076804746) (lf 35738222026805) (lf 1908841) (lf 3506553)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 66528306159701) (lf 12214255646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469662) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 6107521035) (lf 136905641320661)) (node (node (lf 1171471) (lf 117660629778496) (lf 1171471) (lf 1171471)) (lf 1360113478899417126) (lf 14564368595) (lf 3359007)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 990912328639266970) (lf 3490127)) (node (lf 10478164998020038606868) (lf 35738221977629) (lf 16712016103) (lf 3359103))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 6241755149) (lf 136905641238713)) (node (node (lf 79174434898054) (lf 126458199326806) (lf 79174434898054) (lf 79174434898054)) (lf 11215841098488869093392) (lf 1540279456911376406) (lf 3244331)) (node (lf 1253401) (lf 66524816023607) (lf 1794263) (lf 3391835)) (node (lf 157232243326990) (lf 614467) (lf 1630362445917274154) (lf 9664225296))) (node (node (node (lf 92919001325703) (lf 105564793733166) (lf 92919001325703) (lf 92919001325703)) (lf 90067113590792198824411146) (lf 663629) (lf 3162371)) (node (node (lf 1204243) (lf 16643981413) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 66526426882073) (lf 3359031)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 1053968771944571042) (lf 3457383)) (node (lf 1466531) (lf 6912794631) (lf 1941709) (lf 105563317338136))) (node (node (node (lf 10403029131) (lf 15369420854) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 102158438020455122562727954) (lf 3326217)) (node (lf 15944596496403) (lf 4094107701) (lf 1117012018828214424) (lf 3440961)) (node (lf 50031738707979) (lf 33539064422427) (lf 1612345848116068390) (lf 3424627)) (node (lf 1026919682631073954) (lf 14027399367) (lf 1666395641519685682) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 15704342558) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 129207314784459) (lf 16712114389)) (node (node (lf 25840603766799) (lf 126456722931776) (lf 25840603766799) (lf 25840603766799)) (lf 96218744414351) (lf 14832836821) (lf 3490079)) (node (lf 47832446984199) (lf 101717107957927) (lf 6241869853) (lf 3293523)) (node (lf 121506572230805) (lf 1581121) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 11208302727) (lf 827427) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 14832771277) (lf 136905573990584)) (node (node (lf 10035389090457605750796) (lf 14630559834) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225610018867) (lf 14564384919) (lf 3408175)) (node (lf 10330573028832560988168) (lf 66524816023605) (lf 8657772625) (lf 3244381)) (node (lf 106113677893777) (lf 1679561) (lf 129207851638955) (lf 15369109520))) (node (node (node (lf 110512261243017) (lf 11677769774) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664843) (lf 14027399313) (lf 3260675)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 5973286937) (lf 3506487)) (node (lf 32437673631771) (lf 136901614280857) (lf 860261) (lf 3309929)) (node (lf 827437) (lf 127008023044231) (lf 15906709713) (lf 15369175064))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 133605092909203) (lf 3490065)) (node (lf 99516339658901) (lf 12416622771) (lf 51133398212635) (lf 3178821)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 128108608413863) (lf 3309941)) (node (lf 56628540153895) (lf 14564335817) (lf 134706483585203) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 128656552321162) (lf 9150688575524852891828)) (node (node (lf 2080497675) (lf 14362001475) (lf 2080497675) (lf 2080497675)) (lf 96218677297294) (lf 14832803989) (lf 3227941)) (node (lf 118207768879251) (lf 101167352135830) (lf 14832853205) (lf 3473751)) (node (lf 8117288054694580748428) (lf 1441222253865304112) (lf 15638012073) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 1044936279962468488) (lf 15906480269) (lf 1999084)) (node (node (lf 88520417992841) (lf 133055537627226) (lf 88520417992841) (lf 88520417992841)) (lf 63225610002451) (lf 972895731106496662) (lf 3522863)) (node (lf 119307817394327) (lf 94300641405253634983526424) (lf 193522637176912) (lf 3440993)) (node (lf 105563922038928) (lf 1876173) (lf 129207784521898) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 133052584837166) (lf 1138699) (lf 1138699)) (lf 129204227498123) (lf 63227757764691) (lf 3449251)) (node (lf 12013707411) (lf 8929061901273753084066) (lf 119311441764505) (lf 3391803)) (node (lf 32437539397643) (lf 136901614182553) (lf 1908965) (lf 3506539)) (node (lf 1417379) (lf 5436416071) (lf 1900752) (lf 136349643374616))) (node (node (node (lf 9887797121271134789642) (lf 119859250413626) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11611234445) (lf 1089990970819895442) (lf 3211543)) (node (lf 1237015) (lf 16443187381) (lf 1558296054712582170) (lf 3293509)) (node (lf 120409073868947) (lf 12550815898) (lf 1044962122311188646) (lf 3424633)) (node (lf 56628540137479) (lf 14564270217) (lf 1099011914909499570) (lf 286750)))) (node (node (node (node (lf 4764803079) (lf 12483584058) (lf 4764803079) (lf 4764803079)) (lf 2751782921) (lf 6241787981) (lf 13872528070710125199416)) (node (node (lf 3154239495) (lf 16643981379) (lf 3154239495) (lf 3154239495)) (lf 26941189333009) (lf 48934106587159) (lf 3162407)) (node (lf 118209782145171) (lf 35737953558581) (lf 14832853149) (lf 3211609)) (node (lf 990879889489035404) (lf 1581216) (lf 58830516477995) (lf 95667175669776))) (node (node (node (lf 22541129293831) (lf 16643981347) (lf 22541129293831) (lf 22541129293831)) (lf 58827831877675) (lf 183623811153934) (lf 3129472)) (node (node (lf 936828446616682632) (lf 15704342629) (lf 936828446616682632) (lf 936828446616682632)) (lf 92487031319405306755432466) (lf 5973401673) (lf 3309873)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 417827) (lf 5839069255) (lf 15906726093) (lf 10939990040))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (lf 129205167022219) (lf 63227757748243) (lf 3383707)) (node (lf 14161207443) (lf 1482805) (lf 136903762026649) (lf 3277117)) (node (lf 32437673615371) (lf 9150449853405299277976) (lf 57731273482311) (lf 3342701)) (node (lf 1876137) (lf 7047094345) (lf 64329148555315) (lf 95667980976156))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349415) (lf 7852433491) (lf 3424537)) (node (lf 47830836387863) (lf 31339772796951) (lf 14832853147) (lf 3162443)) (node (lf 1286173) (lf 35738222026797) (lf 66527500755017) (lf 3539321)) (node (lf 100617059377319) (lf 6107537483) (lf 66528306159669) (lf 12482723870))))) (node (node (node (node (node (lf 1138823) (lf 827422) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 7181262859) (lf 136905641320629)) (node (node (lf 1140973579) (lf 119859653066816) (lf 1140973579) (lf 1140973579)) (lf 1360113478899417102) (lf 14832804051) (lf 3408159)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 1810525) (lf 3539279)) (node (lf 10478164998020038606860) (lf 35738221912093) (lf 15638257865) (lf 3383707))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 14027432139) (lf 136905641107641)) (node (node (lf 95667109314694) (lf 128657222615126) (lf 95667109314694) (lf 95667109314694)) (lf 11215908654132547092496) (lf 1540278906820018198) (lf 3309867)) (node (lf 48932092846103) (lf 66524279136297) (lf 1786070) (lf 3473755)) (node (lf 1288046537603203086) (lf 680003) (lf 1630361895557480490) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 11677491246) (lf 92919001391241) (lf 92919001391241)) (lf 90068884478223274941366282) (lf 663625) (lf 3187075)) (node (node (lf 1812111379) (lf 16644874360) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 8120901717) (lf 3408183)) (node (lf 1269787) (lf 136901614297241) (lf 1089997568963535010) (lf 3506535)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 1941677) (lf 117657945423896))) (node (node (node (lf 11476770955) (lf 126456051843126) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 133605092925651) (lf 3244301)) (node (lf 46731190542357) (lf 7852204085) (lf 1794139) (lf 3506497)) (node (lf 85231410240267290920763402) (lf 32439015923739) (lf 1612345298024710182) (lf 3539315)) (node (lf 1368103) (lf 14564270279) (lf 1666395090623021106) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 16241279006) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 120410282221707) (lf 16712114357)) (node (node (lf 2080514063) (lf 128655746220096) (lf 2080514063) (lf 2080514063)) (lf 11745444006) (lf 16443449557) (lf 3522847)) (node (lf 84023517438318590189256710) (lf 101717107957911) (lf 6241820701) (lf 3342675)) (node (lf 121506572230797) (lf 35738222010417) (lf 128108608430249) (lf 3506559))) (node (node (node (lf 10134610055) (lf 1335397) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 15906513101) (lf 136904768684216)) (node (node (lf 10035389090457605750792) (lf 15369715802) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225878454323) (lf 14430134471) (lf 3440943)) (node (lf 84122774184073) (lf 35737953443865) (lf 1585337443753328720) (lf 3293533)) (node (lf 106113677861009) (lf 1745097) (lf 129758144512202) (lf 126453501706256))) (node (node (node (lf 900803498022609030) (lf 15369355310) (lf 900803498022609030) (lf 900803498022609030)) (lf 129204361732267) (lf 114912656949392) (lf 3293443)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 8120901657) (lf 3522871)) (node (lf 50029859676187) (lf 106115288604825) (lf 893029) (lf 3342697)) (node (lf 827445) (lf 117661167575174) (lf 15839592656) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 105565599039546) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 133605361344659) (lf 3522833)) (node (lf 117108525703317) (lf 12148170901) (lf 50033349713947) (lf 3195205)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 127008828350631) (lf 3342709)) (node (lf 30239724199943) (lf 15638077641) (lf 134156727894226) (lf 128653330300956)))) (node (node (node (node (lf 1006706695) (lf 12214255651) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 5436448843) (lf 2039929)) (node (node (lf 3154239499) (lf 14630469699) (lf 3154239499) (lf 3154239499)) (lf 35737416622125) (lf 16443416725) (lf 3260709)) (node (lf 100615582834823) (lf 101167352037526) (lf 121510733455517) (lf 3490135)) (node (lf 990879889489084564) (lf 1441222253865271344) (lf 136904835670185) (lf 9663922192))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 5436432399) (lf 1999068)) (node (node (lf 114909770817679) (lf 136354072559706) (lf 114909770817679) (lf 114909770817679)) (lf 63225878437907) (lf 1777753) (lf 3178801)) (node (lf 119307280507017) (lf 106115288719541) (lf 193522637144144) (lf 3490145)) (node (lf 1335331) (lf 1876181) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 1006739467) (lf 136351119769646) (lf 1006739467) (lf 1006739467)) (lf 102816082649227) (lf 63228026200147) (lf 3482023)) (node (lf 14161191059) (lf 8929043885775664726162) (lf 136903762043081) (lf 3473723)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 1941733) (lf 3539307)) (node (lf 1482915) (lf 5973286983) (lf 15839592656) (lf 10469228572))) (node (node (node (lf 86321394720907) (lf 12483076154) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 1744981) (lf 3277079)) (node (lf 17044108140563) (lf 1098979476296319124) (lf 1558295504352788506) (lf 3342661)) (node (lf 120409073868939) (lf 12550750362) (lf 127558852591782) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 133605831098546) (lf 1335326)))) (node (node (node (node (lf 1543626759) (lf 12885426211) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 7315529805) (lf 13872528070710125068344)) (node (node (lf 3154370575) (lf 119861129461846) (lf 3154370575) (lf 3154370575)) (lf 35737416622097) (lf 48934106488855) (lf 3211559)) (node (lf 118209782145159) (lf 66524279136309) (lf 14832803997) (lf 3277145)) (node (lf 17044242358287) (lf 12953518240) (lf 1630362445917470794) (lf 100065222246416))) (node (node (node (lf 9740205152083657170950) (lf 16644333688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 32438747488267) (lf 183623811121166) (lf 1056889)) (node (node (lf 936836693155233932) (lf 15705350250) (lf 936836693155233932) (lf 936836693155233932)) (lf 102816619602099) (lf 8120901719) (lf 3162419)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 811043) (lf 6912811079) (lf 15906726061) (lf 95667712540696))) (node (node (node (lf 2885902347) (lf 117659958689846) (lf 2885902347) (lf 2885902347)) (lf 6862972516324592599178) (lf 63228026183699) (lf 3211529)) (node (lf 12013756563) (lf 3825639475) (lf 136903761928345) (lf 3350935)) (node (lf 50029859659787) (lf 1531963) (lf 57731273482279) (lf 3285391)) (node (lf 1482925) (lf 5436416009) (lf 64329148424243) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 133053390143546) (lf 112711552966797) (lf 112711552966797)) (lf 26941189316623) (lf 6241853525) (lf 3244315)) (node (lf 47832447000599) (lf 31339772698647) (lf 121510733439131) (lf 3359055)) (node (lf 51129237069837) (lf 35738222026781) (lf 66527500754985) (lf 3187075)) (node (lf 96218610196615) (lf 7181279307) (lf 13724904574675183108148) (lf 12885426206))))) (node (node (node (node (node (lf 1204359) (lf 1875998) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 58829979607051) (lf 16443662549)) (node (node (lf 17043571204103) (lf 12885729344) (lf 17043571204103) (lf 17043571204103)) (lf 1360113478899384334) (lf 16443416787) (lf 3440927)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 6241869909) (lf 3162451)) (node (lf 121506840682651) (lf 11658617006051033448476) (lf 15638257833) (lf 3408255))) (node (node (node (lf 4765048839) (lf 14630469667) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 14832738507) (lf 136905574121688)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 119311441748119) (lf 3326251)) (node (lf 10330428896601853558792) (lf 66524279136281) (lf 6241853521) (lf 3490139)) (node (lf 88521223381137) (lf 811075) (lf 130307900334251) (lf 119856431841296))) (node (node (node (lf 110511187435657) (lf 117659421818926) (lf 110511187435657) (lf 110511187435657)) (lf 90068884532266470469812234) (lf 663569) (lf 3195139)) (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 133602810945683) (lf 5973385241) (lf 3424567)) (node (lf 17044376608787) (lf 106115288703129) (lf 1089999767986790562) (lf 3539303)) (node (lf 434211) (lf 127008023060679) (lf 15906480301) (lf 119856968712216))) (node (node (node (lf 10403045515) (lf 128655075131446) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 133605361361107) (lf 3375377)) (node (lf 10182981059645553156114) (lf 4094074901) (lf 51133398278219) (lf 3522881)) (node (lf 85232590957988797898440714) (lf 1414163272303001642) (lf 128108608643271) (lf 3195253)) (node (lf 30239724216359) (lf 15638012103) (lf 134706483716307) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 16643981342) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 129207314768011) (lf 136905641074869)) (node (node (lf 3154255887) (lf 133053792796736) (lf 3154255887) (lf 3154255887)) (lf 11745443982) (lf 14564368533) (lf 3178789)) (node (lf 84023517546404981246148614) (lf 100617327796375) (lf 6241755165) (lf 3359063)) (node (lf 121506840682645) (lf 11806492703664571351088) (lf 16712016073) (lf 3539327))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 15906611405) (lf 16443613405)) (node (node (lf 79724190736521) (lf 126458467762266) (lf 79724190736521) (lf 79724190736521)) (lf 32439284424723) (lf 14430134423) (lf 3457327)) (node (lf 119307280507029) (lf 66524816023593) (lf 193520221225040) (lf 3318163)) (node (lf 88521156264080) (lf 1876169) (lf 129758144512170) (lf 128652524994576))) (node (node (node (lf 900812294115631238) (lf 126455514972206) (lf 900812294115631238) (lf 900812294115631238)) (lf 102815948431499) (lf 1728595) (lf 3326211)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 103972048106303450790821912) (lf 3211577)) (node (lf 32437539397651) (lf 136902151184553) (lf 958565) (lf 3391851)) (node (lf 10773348927599370633250) (lf 126457260597382) (lf 1933544) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (lf 3288702989) (lf 981902380739747986) (lf 3178773)) (node (lf 954862087250813074) (lf 16443154611) (lf 1558296054712647754) (lf 3227973)) (node (lf 120407060603019) (lf 102816351084699) (lf 127558852821190) (lf 3252619)) (node (lf 56628540203047) (lf 14027399305) (lf 134156727894194) (lf 133051376877596)))) (node (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (lf 3288670247) (lf 6241755211) (lf 66528305946681)) (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 26941189365777) (lf 9003002018649834406036) (lf 3309861)) (node (lf 118207768879239) (lf 100617260679318) (lf 14832853197) (lf 3539287)) (node (lf 990879889489084556) (lf 1581240) (lf 9150634525732254580904) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 16241279011) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 5436399631) (lf 1933532)) (node (node (lf 720655664502898824) (lf 15435874405) (lf 720655664502898824) (lf 720655664502898824)) (lf 92484965266054652776169490) (lf 5973401685) (lf 3211569)) (node (lf 119309428072601) (lf 101717107974297) (lf 1859683) (lf 3514795)) (node (lf 319523) (lf 125358554317000) (lf 1639370194458083372) (lf 10200793112))) (node (node (node (lf 1812062219) (lf 102266795671606) (lf 1812062219) (lf 1812062219)) (lf 129205167055019) (lf 63228026216531) (lf 3514795)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 119311441666201) (lf 3506491)) (node (lf 32437673615379) (lf 9150449853405433594024) (lf 2007269) (lf 3178861)) (node (lf 1417385) (lf 7047028807) (lf 1990771) (lf 10469269532))) (node (node (node (lf 112710479093899) (lf 15369453626) (lf 112710479093899) (lf 112710479093899)) (lf 15906218125) (lf 5973385299) (lf 3293463)) (node (lf 17044108140551) (lf 1499191) (lf 14832853203) (lf 3211591)) (node (lf 837755303000948874) (lf 102816283967642) (lf 127008761233574) (lf 3473785)) (node (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 2007157) (lf 11677319198)))) (node (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 5436448781) (lf 13872528070709319761976)) (node (node (lf 96216999387275) (lf 14362124374) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 1540279456911474758) (lf 3309863)) (node (lf 819738705199775878) (lf 35737953558569) (lf 14832738461) (lf 3293529)) (node (lf 157232243359766) (lf 12953518240) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (lf 58827831894059) (lf 183623408467982) (lf 8658034753)) (node (node (lf 936836693155233928) (lf 16241279077) (lf 936836693155233928) (lf 936836693155233928)) (lf 100617462112403) (lf 5973401625) (lf 3277107)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 1368227) (lf 6912925767) (lf 15906726093) (lf 100065759117336))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 3227913)) (node (lf 14161240211) (lf 4094074931) (lf 1117012018962530504) (lf 3375425)) (node (lf 50031738740763) (lf 33539064487979) (lf 1612345848116297798) (lf 3482023)) (node (lf 1876141) (lf 7047159881) (lf 1666395641519816786) (lf 102265050841116))) (node (node (node (lf 918828891648401546) (lf 136351925076026) (lf 918828891648401546) (lf 918828891648401546)) (lf 25841409253391) (lf 7852466261) (lf 3391773)) (node (lf 30238650327059) (lf 30239992635415) (lf 14698569931) (lf 3440975)) (node (lf 51131384569883) (lf 33539064504349) (lf 13282128667113555558440) (lf 3219847)) (node (lf 127005338443943) (lf 58829979623499) (lf 13724918087123332661300) (lf 548894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0a469c3eb076d 0x235e36f88d58f0a 0x1b7a46cc7750d59 0x57c0cf48db8f0a) (w 0x22d4407887f11bb 0x238606b837291bf 0x1b92373c6590dcd 0x238e34583950cae)) (q (w 0x1dca472c14506e5 0x23a637188e78eea 0xeda475c5410add 0x1e1435448ed89ae) (w 0x23c646a877091df 0x23ce3b987750e65 0x1cc247ac61d0a6a 0x23e60d188f791aa))) (q (q (w 0x23ee32d87830c75 0x1dce32987730c39 0x1cc447ec7850f05 0x240629a88ff8c76) (w 0x1a5a368c7850da1 0xea40e786f30e5e 0x1d0e32a87429207 0x23f43b849058aca)) (q (w 0x1aa2483c63b11fb 0xc64189490991b6 0x243632c868c9217 0x18ec3c7815f0342) (w 0x19ae39b866a921f 0x514488c23506e9 0x1aa4489c1a1050a 0xc5232dc65b0d06)))) (q (q (q (w 0xdd2341c115040e 0xb2c1b846a9828a 0x245e3c6863a922b 0x246631d86590f1d) (w 0x1d7c344491b8d1a 0x444189491d8d5e 0x24860af81a0923f 0x1fec491c23f0509)) (q (w 0xb3c00849258fee 0x1df435e49278386 0xae60e782b90d1e 0x84235ec3230605) (w 0xf3a494c037078e 0x1ac2d8492b87c6 0x9342de892d851e 0x1a2447281a0925f))) (q (q (w 0x68a498c6af0caa 0xbac168493381f2 0x24de13a8632926b 0xd9c49cc6d10dbd) (w 0x16e42e6493b8722 0x24fe1048570927b 0x17c24a0c4d90c59 0x16e42d649438c02)) (q (w 0xe4c46b81a2928b 0x251e1a381e291af 0x424a4c58f0c4d 0x1cdc39a494b904a) (w 0x1c024a6c6e50e6b 0x253e3c587018ebe 0x1ac4381c7370e05 0x194e32986c692a3))))) (q (q (q (q (w 0x1c824a9c8f70a65 0x255639887218f0a 0x1b4a4abc6570dad 0x255c39346d38f02) (w 0x2566320886c92af 0x424adc6411109 0x207c00848299052 0x206e40d8010903f)) (q (w 0x1b323c4c7890c75 0xd344a349199232 0x134e26988ec928f 0xe4a476c2090519) (w 0x1954357495d929a 0x257e2ab86328cab 0x1e1436149618aaa 0x23a6474861c8d87))) (q (q (w 0xc1c4b1c6570d95 0x155c31849658d16 0x1dd438849678aaa 0x128c4b4c6870e23) (w 0x1c3e3c2870e92d7 0x4824b6c6530d0d 0x205c008496f81ae 0x1abc3af878a902f)) (q (w 0x196435946af8c76 0x128c38886fe8d67 0x92c14746ff887a 0x217419188a892e3) (w 0x82418b49739106 0x25de28b83b692eb 0x21aa4bcc4bd101d 0x1cc24bdc85d097a)))) (q (q (q (w 0x195c345470f8e1e 0x25f626c862a8caf 0x73c367877f0d21 0x25fe1a283128d9f) (w 0x2096450882503c5 0xdc24c0c6eb0751 0x251a4c1c1c10386 0x1a624a3c98312c2)) (q (w 0xa4a328c1cf0ca2 0xc2c008869980ce 0x9241ba837101ba 0x260e300862a8617) (w 0xdc24c2c17506e9 0xa324c3c37300da 0x95c2d8498984ae 0x263630085ee9317))) (q (q (w 0x1bf24c7c5410b5d 0x1e1639886fd8f0a 0x1e043914991887a 0x26562a085f49327) (w 0x1a224cbc6010c4d 0x266e21e89998e02 0x203a4cec5831145 0x170c2e8499f8c7a)) (q (w 0x268e22b88029343 0x2696320863d1121 0x269e0ff85870ae9 0x1b1a4d4c63d10d5) (w 0x266c0d146c791b2 0x26ae4b581a291b3 0x15d24d6c6ff1001 0x82414949af8412)))))) (q (q (q (q (q (w 0xe4c46d87829363 0xdf443e47838c76 0x238c0d148db8fde 0x236646c89ac91c7) (w 0x230c199c6cf0665 0x95434c83748d9f 0x204e40980108d33 0x202a37fc6ff1105)) (q (w 0x3c24d6c80d0a72 0x18f446549b385da 0x15442ab85ec936b 0x26e612a828e936f) (w 0x26ee143891d0345 0x842495c92b0ba5 0x8ac2e94211837e 0x173c1f68596937b))) (q (q (w 0x1cdc3c649bf8ba2 0x68a345c68b0f1b 0x155c31449c19236 0xb2418949c38aa6) (w 0xfc42e949c58222 0x12f442a49c787d6 0x7741ac49c9908e 0xa741ca49cb83ae)) (q (w 0x1d8e3ba8762939b 0x273e0328069016d 0xda24e8c2eb06e5 0x1b1c14449399272) (w 0x27563be864293a7 0x275e0e780030d1e 0x186a4ecc2390482 0x17e430e49db8af2)))) (q (q (q (w 0x277e266861c93bb 0xa223b0c7810ec1 0x24241c949e1847e 0x190c0014909850a) (w 0x1e0435546438c8a 0xc8419187d28c8b 0x21fc11f88548d57 0x20fc191884293c7)) (q (w 0x196632c86d893cb 0x159236cc32713bd 0x15442a249df83de 0xfb42264545838a) (w 0x16ca4f3c5cf0ba2 0xe524f4c06900d6 0x16e42d749eb8646 0x27be2fb85e093db))) (q (q (w 0x18d24f8c4910a41 0xc8c3fe49f38bee 0x25de289897693eb 0x18d24fbc48d0c25) (w 0x14144f949f985de 0x27f63af875093f7 0xac41b446d58daa 0x280611f85a293ff)) (q (w 0x1b14501c7810e9d 0x281e2fb8632940b 0xe5a504c48708e1 0x16d431b4a0b8676) (w 0x283e32c8366941b 0x1d3a508c5850b99 0x7bc18146458c8a 0x284e24886368e9f))))) (q (q (q (q (w 0x1c1e375877d0e0d 0x1bea50ac5790abd 0x182c31a46fb8efa 0x28661938890942f) (w 0xeda3a0c7750e81 0x14e42b24a1b8916 0xfcc1db4a1d9116 0x75c1ad4a1f891a)) (q (w 0x288e24283b69443 0xdda512c37310d9 0x15e43164a27854e 0x28ae2fb861a9453) (w 0xa12516c9fd0b45 0x89c1084a2f8caa 0x28ce18b8a318626 0x1baa3ddc7bb0021))) (q (q (w 0x1bae1d4800313aa 0x275615482af13ad 0xc5a0e8c1d10021 0xb2c1bb4a358596) (w 0x28e62468630946f 0x150a51dc1ef1145 0x1241db45438aa2 0x2574298404983b6)) (q (w 0x28f6165837292bb 0x189a51fc4910bd9 0x18aa520c59509aa 0x67a521c627045e) (w 0xb2c2fa4a4581f6 0x292615f8312948f 0x1872525c7810d09 0x14c247ec63b11fa)))) (q (q (q (w 0x264c3c34a4d91fe 0x294631d84ef149f 0xfee1fd84030dd5 0x294e1f683e30ae9) (w 0x68a52ac5410bd9 0x184a52bc30512da 0xe4252cc2ef0bd6 0x174a474c63f11d2)) (q (w 0x1c3c29a4a5b8b06 0x6a41cc470f8946 0x1c8e525872294bb 0x292e0af84f311ba) (w 0x116622c84510dd5 0x187c52fc5790ba5 0x5342794a618662 0x1d7c3924a638802))) (q (q (w 0xbbc1b847258ea2 0x23de47b85348ea3 0x299604684470342 0x25aa533c14b033d) (w 0x29a652280fb097e 0x14c2535c3190c39 0x6824aac4f112aa 0x274345c63b0d16)) (q (w 0x29be16585ee94db 0x10e2538c9190609 0x1c52539c5350f0a 0x29d6182896392c6) (w 0x270253bc91b033d 0x25b41824a79811a 0x29ee1bb884092db 0x67a47bc8f7033d))))))) (q (q (q (q (q (q (w 0x15c24b5c10912d6 0x29fe1018a7d8b0e 0x14d2540c6070bd9 0x1e3438a4a83888a) (w 0xefc3c6c4a30c76 0x2a1e48d88dc950b 0xc523c3c7870c75 0x2a2e1008a898682)) (q (w 0xea2546c5050c69 0x2a3e22186f58dea 0x1ef2548c5370b65 0x3f43874a938232) (w 0x1c5639b8714952b 0x1e3a54bc1090f19 0x18ec1b68a998cb2 0x1b3637486cc9537))) (q (q (w 0xc2254eca611085 0x12d42984a9f8d9a 0xc4c01982109543 0x57c54d4aa38622) (w 0x2a9e1a287bc954b 0xc4a554c109033d 0x89c3164aab81b6 0x2abe2c58571155b)) (q (w 0x162c558c2030ae1 0x181416085ee9567 0x2a9e553883e956b 0xf32377c6ef0751) (w 0x2ade2b78571006e 0x17b255cc5830c4d 0x18043184abb8c02 0x2afe0af836c957b)))) (q (q (q (w 0x2932560c3b90965 0x57c2794ac3896a 0x2b1e3008632958b 0x1bcc1d44ac98b72) (w 0x2b2e29b85ec8de7 0x68a566c5050c61 0x1a3637480f30d1a 0x23421d87850a65)) (q (w 0x2b3e21586368f0b 0x21341db85b90ba2 0x1c1e38383a895a3 0x18ea393c7370e4d) (w 0x4241824a999532 0x125e076849695a7 0x104256ac5130c61 0x2b5e2d785ad00e2))) (q (q (w 0x2a4a54cca9906d1 0x279642189e50662 0x14ca549c5051499 0x2b6e2828ad991fe) (w 0x16e456886070c65 0x2b76381843c95a3 0x293e31d8a4f09e1 0x186256fc5790b9d)) (q (w 0x215455b89c90af2 0x2b8e213863695c3 0x18ea572c5830b99 0x2340d0494f929e) (w 0xc4c019831095cf 0x2344cd81a095d3 0x2bae19f862a9337 0x150a4d9c0d31365))))) (q (q (q (q (w 0x70c16b4543838a 0x83e0df820e85af 0x151a309c5570c25 0x70c16a4547838a) (w 0x9760e0825c85ab 0x97a130c1c104c1 0x6fc109425f8382 0xb660e182d88427)) (q (w 0xb42169c1c305a5 0x154c2cb42d18386 0x24d60e189348b2f 0x27da50fc557143d) (w 0x155c52c49f78aae 0x9160dc824494b3 0x15fa494c1bf1251 0x153c2fe457f8a96))) (q (q (w 0x2bb632085348bfb 0x10221e2c3a10789 0x6e412344098746 0x16062a58580848f) (w 0xaea2ffc54f0bfd 0x6ec15b42bb8376 0x7d60db81f4856f 0x118a2dbc54d0b6d)) (q (w 0xe9422f4463874a 0x11861d2846088bf 0x7e2121c1b90485 0x6dc0fb41f9836e) (w 0x14f60de853c83ef 0x14fa29dc1bd0a75 0x18f436c453f837a 0x2a2e08a8a8a8db3)))) (q (q (q (w 0x1b3a15cc1bb0571 0x6e44ec46cf9076 0xfee1d183fa93b3 0x11624aec64112b9) (w 0x74c1854459874a 0x2a5625f8a948617 0xa326c64d0005 0x191c001464f8c9e)) (q (w 0x192632480028c8f 0x73a001c64b0005 0x1a440e7464b8d1e 0x1a4634981ce8d1f) (w 0x73a349c695039d 0x1bb41d441cf8d2e 0xea637883a88d2b 0x18ea34bc78f0c75))) (q (q (w 0x1e0433f463b8f16 0x19ee3ba867a8cff 0x1a02334c75f0cd1 0x1ba433646818e6e) (w 0x1ba63be873a8cdb 0x1a6a338c77d0ce1 0x1df4350469b8efa 0x1bb63bf87668d43)) (q (w 0x1a3a323c77f0c8d 0x1dfc34a468f8efe 0x197e3b7865e8d2b 0x1a42324c76f0c91) (w 0x1dbc37746918ede 0xe3ae80028ddf 0xea2349c75d0d25 0x1cbc33043a98eba)))))) (q (q (q (q (q (w 0x19de39786768cc3 0x1c7a378c72f0e15 0x1cbc396470b8e5e 0x1936397864c8e3f) (w 0x198a379c72f0de5 0x1b7435346638dba 0x193e36e864e8d4f 0x420dfc1bf0021)) (q (w 0x71400841d583aa 0x6d60da8010838b 0x420e0c1c10021 0x74c00841c38386) (w 0x1b76410801083a7 0x42396c82d0021 0x20c4008472f8fea 0x1cee41c80108e6f))) (q (q (w 0x423aec7d90021 0x20d4008475f907a 0x463cc80108ecf 0x78a004c00903c5) (w 0x3c0f1400d801a 0x78e1d3853c801f 0x14fa29dc3a70a75 0x15240f1453d874e)) (q (w 0x14ee2a4853a83c7 0x151a29ec5490a79 0x121c52c453f8aa2 0x1dbe36983688a8f) (w 0x70a3bac30d1269 0x17423bec00d0012 0x15f4481477f885e 0x1b412f457b8af6)))) (q (q (q (w 0x1e2e47d86de8f03 0x1a12360c64d0d81 0x121451f476f8ede 0x17bc24385f48f1f) (w 0x1f664cc81a08f33 0x40432747f5887e 0x1e1a410c1a3020e 0x113c565482d9326)) (q (w 0x20d629b859c9063 0x11ba41cc0db08dd 0x193c39f483d81c2 0x1e2c1ca4a3f83c6) (w 0x2b2e327870c94b3 0x3400780091025 0x1f663ec843a9027 0xe5a485c2a71215))) (q (q (w 0x11741fd4aef8632 0x2bc627884f307f7 0x21341a4834f1025 0x2bd63c5839095e7) (w 0x18d43ed84950329 0x13d257bc145029a 0xbc0df4af99326 0x1d2e379874a95f7)) (q (w 0x1e1a57ec64f0e99 0x1d242bf4af995f2 0x29dc3fb4aff8d1e 0x4fc101804e9603) (w 0x2a9e5548aa69607 0x2972582c5bd0b9d 0x141431b4b07867a 0x2934585c5c31613))))) (q (q (q (q (w 0x150c2ac857e961b 0x113c34a85ed0e92 0x14b427783db0886 0xedc23a8607151a) (w 0x1cd430c8225161a 0x245c47e88e71326 0x214420087890f0e 0x2124422884b109a)) (q (w 0x214c42a8ad110a6 0x167413585b6844b 0x1d64587c5a5161b 0x110c2f686ef0a6e) (w 0x14b42278451088a 0x280c39a89fb09de 0x10043c389171326 0x11462fb88451096))) (q (q (w 0x1144588cad110a1 0x214c4248847044a 0x2c4e2e18636844b 0x2b342f685b51069) (w 0x2c2c1db860708ca 0x14dc5404835909a 0x16d42e1859d076e 0x14b422784410b9a)) (q (w 0x18642bc883509de 0x239c4c98a030e6a 0x21343c48787122e 0x213440948358802) (w 0xedc30386349027 0x21342828b0b159b 0x2c5e2e18632962b 0x110c383c70708c1)))) (q (q (q (w 0x13cc29680cf088a 0x1d4c393873509de 0x214a58cc5b50b3a 0x214c42a8b11106a) (w 0x2c4620084ee906b 0x14dc2008b190c65 0x119456885ed10a2 0x2c5458b83b708ea)) (q (w 0x89424c88350bee 0x2124422884b109a 0x31c327422590a6 0x10042d184f500ba) (w 0x29462008a50906b 0x1baa1e2c0210789 0x111402c8ad18132 0x15bc1dc8439087e))) (q (q (w 0x11742ec86190af2 0x213c3fb8af709ea 0x16742d183b70a72 0x212c42685b50b86) (w 0x14fc2008811108a 0x16e442885d70b32 0x280c3818b091633 0x1e1c48b88e71326)) (q (w 0x142428288550f12 0x167258dca4d0a0e 0x16e442884010a72 0x2c6c1124b1d8b6a) (w 0x14e41e242259092 0x10042ce843b0872 0x2c242da85b910a2 0x1e1c48b8a030e06)))))))) (q (q (q (q (q (q (q (w 0x142429386950dee 0x12f426488451096 0xeda58dc855098a 0x18dc58fc51d0a3e) (w 0x2bdc28e87da9643 0x13cc3fb8af794c6 0x16e41db88510802 0x1742591c84d0b86)) (q (w 0x2c9e2998b258882 0x2c9a594c44f14a1 0x1cd43c389931646 0x2c843ed4b23922e) (w 0x13cc3fb884d029a 0x212458d8b229657 0x1c9c57b84f29647 0x14dc3fb859d0ea6))) (q (q (w 0x100430384650bda 0x16e42e18851076e 0x2c9a57bc84d0b6a 0x2bdc596c9170e6a) (w 0x2c8c42989c91092 0x181c232849695ef 0x125c58583b6892f 0x2bdc282850b0fb6)) (q (w 0x13343de8b2310a6 0x215442682251392 0x19443ad42259092 0x2a261018a88892f) (w 0x89251cc48b1471 0x280c58c4af79586 0x1e1c381872711ce 0x215431b89170f12)))) (q (q (q (w 0x170c5664b0b896a 0x18dc429884d1633 0x141428485071616 0x896424822515ee) (w 0x10ec21c86f70789 0x1bde26485270d2a 0x2c9a57bc217039d 0x2bc2585c8510b72)) (q (w 0x53453b81a1003a 0x1e6c0d387db0fee 0x20444258533088e 0xf1c2c2856e95e3) (w 0x213c29c8b0e9647 0x1e1c50182251646 0x2c3e2eb85990a7e 0x2c3a593c0990c9d))) (q (q (w 0x1bbc3ac840109ca 0x2bc45858ad90886 0x132426284cd0f7a 0x195c422884b1392) (w 0x215448b87350e4e 0xbbc1b94af1949a 0x2c3e22784f09617 0x1ef258dcb1b15e1)) (q (w 0x1e6c0d381ab153a 0x89429a8441088e 0x2c7429f884f1646 0x1cd42eb84e50b72) (w 0x89631b8855122e 0x16d42dc883510a1 0x1bd431b8811108a 0x128424f83c10776))))) (q (q (q (q (w 0x280c112884708ae 0x1e1c38a872711ce 0x211442589170f12 0x1f6c28385090a0a) (w 0x89658d8af10a16 0x118241ac3c70add 0xea43fb81590e12 0x2b644c9844309e6)) (q (w 0x212c2008a510f0e 0x16e44284709908a 0x132425e84c50e12 0xf9c1f185cc8e13) (w 0x8943848b2c953b 0xfb42e7470990aa 0xf1421c4af18ba2 0x1c2452643c58876))) (q (q (w 0x128c00e843e8e13 0x32c5804b1b8782 0x5643fb4b0189d2 0x1643278b0109ea) (w 0x1bdc21c843b0786 0x264c50187030b46 0x21442008787122e 0x12f440885b50b72)) (q (w 0x212c26486f50a4e 0x1bde2838509108a 0x18da580c5410b59 0x1c2442a85050dee) (w 0x187c17285fc8def 0x2c7623285ec85cb 0x167429b8b231629 0x16d42dc88510802)))) (q (q (q (w 0x14143c38a030c6e 0x2c56384822510a6 0x186258ec6071639 0x27cc47e42e585ca) (w 0x69c0238140965b 0x279419887bd09ae 0xe7a3dec3191086 0xc643de89e58356)) (q (w 0x10e4223879b165a 0xea43b482e50ab6 0x167458e83b707a2 0x170c42885430802) (w 0x212c42685b50b72 0x14242828853108a 0x239c28587db0a0e 0x1c0c3c38a030f12))) (q (q (w 0x2c5431b884f122e 0x894384850510aa 0x114457042e58dee 0x78c39e86f307a2) (w 0x2144200859d0a6e 0x211442585b50b72 0x213c42985070a12 0x1c2437b82e5108e)) (q (w 0x280c3c488e7044a 0x1c2428286370f0e 0x16e42d18850844b 0x116402c86370b6a) (w 0x2c6c21c843f088a 0x280c381849f09ce 0x1e243c389170e22 0xb944238225077e)))))) (q (q (q (q (q (w 0x142428288111096 0x15d2112c6f70e12 0x18242f742e5878e 0x10e237bc2c108a3) (w 0x193a384c41b082e 0x10f421c805b003a 0x15e44f986188ed3 0x1e2447385050ba6)) (q (w 0x24044e488550882 0x10a4209479b9392 0x1f6e22286f28f7b 0x1cae377872b0a21) (w 0x16b2570c44f0bd9 0x18da2ddc5bb0816 0x148c3cd4b158b72 0x2c523cdc2251092))) (q (q (w 0x1e6c5264b2f8a0a 0x212429189c88f37 0x10ea112c79b044a 0xf9c2b8479b87f2) (w 0x17ac1b949c98aee 0x285449e4b318c6a 0x2cce04986ea942b 0x1504580842715ad)) (q (w 0x2cde2f48632966b 0x24f259cc953033d 0x17ba59dc3eb07e2 0xdd259ec609058a) (w 0x2d0612d8b3f82da 0xdd25a1c3bf093d 0x17dc47e4b4584a2 0x2d261658310968f)))) (q (q (q (w 0xeda5a5c3190721 0x83a28cc5190a2a 0x2d362b8856f006e 0xc5c18a82eb05ad) (w 0x189c31785d4969f 0x2d4e18c839496a3 0x110425a858f16a1 0x8942828533149a)) (q (w 0x12925a8c9170e6a 0xeda5aac45b0202 0x110c5994b578b1e 0x10fc22984451667) (w 0x2c6c5aa849f0872 0x13441db4b1b877e 0x162441a44d589aa 0x15bc1f28ab6906b))) (q (q (w 0x2d4e3738b5296b3 0x2d6e26e84db076d 0x2b425aec3510739 0x2c6c21f84b70126) (w 0x110c22283bf16aa 0x122c21588d295a3 0x2d7e2e086369637 0x2c545a8cb5112ed)) (q (w 0x2ada5b0c849109a 0x204c2e2852315e2 0x160c55c8aaf0c1a 0x1c0c568843896c7) (w 0x2a9a568c3bf0e2a 0xfe42818145148a 0x17dc2ef844f15a2 0x157c2bc862d0c4e))))) (q (q (q (q (w 0x2044422884b077e 0x148c4234aa78cae 0x245c1128aa716cb 0x14e43c487630e82) (w 0x2a9e1128b63109e 0x2a9a5b1c5c90c6d 0x1fdc5b088510a7e 0x2d62553c8531092)) (q (w 0x18a25b3c5830a46 0x8925b4c60d0672 0x193434f4b6796ce 0x101410e802303ea) (w 0x15945aa8a970946 0x212c1df8ad10abe 0x1c5429c8811108a 0x245c3c4874116ca))) (q (q (w 0x2a9c25a8b67109e 0x14fc3fb884910a6 0x21345a88b6110a2 0x183431a41f59092) (w 0x212e2df86368d3f 0x2a9e1ba80dd05a9 0x1d8c2ef4ad186e2 0xb2418b4b518f12)) (q (w 0x2d962208a5a96c3 0xc54243856b0965 0xd1408c862d0c56 0x2dae15e837296cf) (w 0x173a5b6caaf1025 0x2dc62dc8b6f8b06 0xd0c3164b73844a 0x2dde2c885ce96eb)))) (q (q (q (w 0x1140a04b798b72 0x16b45718ad696f7 0x15145bec5b915c7 0x2dce0fa84e516e6) (w 0x2c225bfc5830449 0x2e0e2ce8b818b6a 0x1a943fb815f0485 0x13cc22e805d0c9a)) (q (w 0xf0c1358b8314a2 0x14e42af85a50b3a 0x1d045018b7f109e 0x245c3c487870e4e) (w 0x10044298811108a 0x15e40fa8b7310a2 0x20462e28b6c84d7 0x2116313860d1612))) (q (q (w 0x211442785391705 0x14fc42987871406 0x7d45b988510802 0x2caa422c26b044a) (w 0x115c42388351022 0x214c48b8a510e4e 0x2dcc42884010a7e 0x189c306884503ea)) (q (w 0x29ea408c22504d6 0x17dc2f082a706ca 0x16940a282350c4e 0x1c9c3b18a0309e6) (w 0x14e448b87890f0e 0x9ac4228811109e 0x21442008853044a 0xfea135c1f516e6))))))) (q (q (q (q (q (q (w 0x2c6c58a43fb88aa 0x2dfc135884d127a 0x211622085d29023 0x14fc5ac84a90add) (w 0x12a61358b7f1022 0x14e45c18ac304d5 0x280c5b988510802 0x7d4254884f0f0e)) (q (w 0x1d8c3c441f590a6 0x12a65578b4c84d7 0x2af2408c46d0be9 0x3e40cf484f92ee) (w 0x2c2621583b694f7 0x17c2595c3450c55 0x2b0a5b6c605058a 0x8940fa8601151a))) (q (q (w 0x2dce2e286329587 0x2b862a18ae114a1 0x1804313858310a2 0x214611281f51586) (w 0x2af25bfc5b90c65 0x25dc5c1c3b70b86 0x21444244b8588ce 0x2dfc2a185ed170a)) (q (w 0x189c42685830b1e 0x8940fa8ac30c02 0x8940fa8601151a 0x17b441e85ee83eb) (w 0x20f6063864c844b 0x972424c5c316b5 0x85c481485184ea 0xa8c34786b69587)))) (q (q (q (w 0x16442c182108d6f 0x179417085fe970f 0x182c1db42e18bbe 0x2e2e2e086329713) (w 0x12a631683450951 0xdca5c6c62f0c4d 0x5244104b8f81b2 0x3cc0d14b918342)) (q (w 0x23ce47985309727 0x15825cac3ad0a41 0x68a0f5c57d03d6 0xb7415c4b978212) (w 0x286e2138a1a9733 0x2e6e48b872709e5 0x2e7632580cd0c85 0x16e459d8a39076d))) (q (q (w 0x2e7e2c385ce9473 0x187a5d0c7230349 0x1afc15b4ba3920e 0x12a62c184a8856f) (w 0x14d235fc5890c4d 0xf6c2af4ba5897a 0x2ea62418472974f 0x2a345d5c5f70bc5)) (q (w 0x162c1a9862c975b 0x2ec62208900975f 0x19425d9c42d076d 0x180431a4bb58656) (w 0x2ee622b84a0976f 0xdca5ddc457093d 0x255c1b54bbd924e 0x2f061538310977f))))) (q (q (q (q (w 0x18d25e1c60d0c55 0x170c5c44bc58c42 0x163c31b8bc78c6a 0x2bcc1cb4bc9909a) (w 0x2f362e88bcb8b8a 0x10ac3198491076d 0x21341f685cb1792 0x2f263068632909b)) (q (w 0x21364268bcb0b9d 0x295a5e5cb1b0c4d 0x182431a4bcf81f2 0x2f4e381875297a3) (w 0x21525eac65906d5 0x18842e648558c7a 0x2f325ebc5c30c62 0x1904421484d909a))) (q (q (w 0x7d442a81f5109a 0x21360aa84f083eb 0x21aa42ac25506e9 0x1ce42994bcd8662) (w 0x2f6e2a085b297b3 0x21aa5eec235051d 0x56c3274bdf899a 0xa643254be182ae)) (q (w 0x5743264be3852a 0x10742db4be582b2 0xde41948390883b 0x2fa622489a097cf) (w 0x2fae14a8299039d 0x218c007800d102d 0x2fbe223879c97db 0x2fb25f8c17106e9)))) (q (q (q (w 0x120c2f64bed8012 0x2841484bf3891a 0x2fde12b837497eb 0x15c24d5c0fb1355) (w 0x120c41c4bf983fe 0x16bc21484108907 0x2fb25fdc5b31073 0xd341ce4bed90c6)) (q (w 0x2ff61a38398873b 0x245a5ffc2cf06e5 0x8ac1094c018c82 0x205c49388109807) (w 0xb1430285ee980b 0x30260ff828c980f 0x302e1ba80dd06e1 0x682606c7310a61))) (q (q (w 0x7942bb4c0f829a 0x304e0f282869823 0x304a60ac5b50b3d 0x75c4df4c138d66) (w 0x30663598284982f 0x70a60dc4250899 0xbbc1684c1d81b2 0x17d260fc5f50bda)) (q (w 0x99c4eb446988d2 0x308e10483149843 0xa4e0e081bf0525 0x83a612c2750b9d) (w 0x309e2b785770456 0xe4a614c23f0505 0x21442d64c2b86fa 0x146c3f248518b66)))))) (q (q (q (q (q (w 0x18cc2178520985b 0x8d45134c2f8c6a 0x1acc1414a278612 0x30ce15883029863) (w 0x275a61ac2ef0c65 0x15da61bc3a70a92 0x18c261cc02f0062 0x7945e04c3b8c42)) (q (w 0x30f62c185709783 0x84261fc44114bd 0x38c0c14c418ad6 0x180453740e382a2) (w 0x29be2df863282a3 0x135411284f70c69 0x2fcc30085ed14de 0x310c2aa8ac69887))) (q (q (w 0x154c5c5877c9887 0x18ac521862705d6 0x17bc2f680e11886 0x10a42d94c438c02) (w 0x2743ca44298b5e 0xefc21e4c45811e 0x312604e89c0988f 0x295a625c5bd0b5d)) (q (w 0x283c34b4c4d8212 0x313e04e87fc941f 0x3146121864d0d49 0x230400680090e75) (w 0x34004881a98a7 0x6fc146481b90ee 0x315600680090382 0x2262bc8070019)))) (q (q (q (w 0x315c3974c59900e 0x19c57d4c5798b2 0x206a57dc28f051a 0x302c57d481b801e) (w 0x31560078c5498b3 0x92462ccc5906e9 0x13f4242847298b7 0x201c0078c5698bb)) (q (w 0x18cc248861298af 0x207a630c63718bf 0x2224004800d001e 0x81c08a831698c7) (w 0x319e223853298cb 0xf32479c8f30c39 0xefc4414c699392 0x15042b84c6b9116))) (q (q (w 0x31be06f85f098db 0x2d7a638c2270519 0x15da62fc5c118be 0x12142374c738772) (w 0x284e509861298eb 0x18c263bc93704ea 0xecc1da85550a42 0x171460b43b58aae)) (q (w 0x31ee1268c4a98f3 0xdc263ec24906e9 0x6fc18b4c7f85d6 0x1fc426687b49903) (w 0x22d426687c69907 0x321e1758316990b 0x173a644c50b0fbd 0x1cfc0f14c8b8b72))))) (q (q (q (q (w 0x323e2008438991b 0x10fa648c4010875 0x81c18b4c938772 0xd241a78008992b) (w 0x326616a8372992f 0x326264dc24f06e9 0x1a41ba4c9993a2 0x327e2dc825e993b)) (q (w 0x2ada650c25717f5 0x2ffa1d7c3af0aa6 0x13f463a4c6f98de 0x30e410582909947) (w 0x329e0fe8bf4994b 0x32a601680330521 0xc541888cab983a 0x2c262488b08995b))) (q (q (w 0x32be13a8637126e 0x32c61f080190079 0x9a46588661039d 0x11ca134c0ab015a) (w 0x139429284b30c02 0xefc54a4661875a 0x198440185231002 0x1a40518007005a)) (q (w 0x1edc3fc82911012 0x31c41a18227134e 0xa743fb864106a6 0x315a330c6250f2a) (w 0x11341f186610b8a 0x110431185cf085a 0x51457c466185e6 0x200c2278b310802)))) (q (q (q (w 0x12f440085230966 0x984051802d11ea 0x31c4113829100d2 0x18bc2e2880b18ae) (w 0xa745788c8b0fee 0x184c2fb86410f2a 0x2a5630a82f3075a 0x113257cc64114b1)) (q (w 0x32bc1464cb38762 0xd5c2cb8c570412 0x11342e185cf045e 0xfb454a4cb5900e) (w 0xa743fb8cb507d6 0x1e541c5844115f2 0x2b3a54ac61505e6 0x2a541f1844d0b86))) (q (q (w 0x203c3308af8952b 0x1b41b94661952a 0xa3254ac2ef0ea2 0x1a41304acf84ea) (w 0x75c6388cb58522 0x11c09d4cb7844e 0xf8400d803c9973 0x111c0568535087a)) (q (w 0xf8621585208037 0x2c263198b090c6d 0x10ea65dc5c515e1 0x100465ec9170e06) (w 0x201c65d8b08997f 0x10545614cbb8b8a 0x14cc2b0859d04da 0x1d0c4fe83950722))))))))) (q (q (q (q (q (q (q (q (w 0x18ec26586e70e62 0x1904526869711f6 0xd241a587fd0f6e 0x301c31589ad0632) (w 0xb6c40287ff0fe6 0x150c31385791016 0x11d42458ab91012 0x330628284e50a42)) (q (w 0x200a661c78113a1 0x163c4bb8b1f1982 0x10bc30688070ba6 0x2f242dc85b50d3e) (w 0x201c2e58bca9983 0x33163208a4c9797 0x1a7c5e48bcb1981 0x110456c4bcb8c1a))) (q (q (w 0x1ff42ea86411983 0x290c316862f069e 0x174a663c5050b22 0x332e58d8cc98b22) (w 0xe5a663ccc7100e 0x271c1db4ccd869e 0x9ac2f04ccf900e 0x170c6674cd1935a)) (q (w 0x331c31a860b0c6e 0xedc2258660999f 0x1ff42e785d30b86 0x18b43058319069e) (w 0x315c2c88ccf1486 0x3342330c8071796 0x15c43fc88090562 0x18b429f82270686)))) (q (q (q (w 0x20342fb859116f2 0x2f2e33087fb0c02 0x2f2c3208ccd0ff9 0x18343134bcb9486) (w 0xf6425f8706999b 0x14c4158841f01ca 0x38c0c281830a66 0x19fc39a8369109a)) (q (w 0x1b8437286d10e42 0xdf40aa83910dbe 0x25dc58f88030faa 0x1fe432086350a0a) (w 0xd2c19c87fd0f6e 0x1ffc40383190692 0x18ac2c7860d100a 0x2f2c62b860d199a))) (q (q (w 0xeda071c6610ff6 0x18845e2848b162e 0x39607188070b1e 0x1ff428284b51989) (w 0x60e30686290692 0x38c0c18cc718ad 0x2f1c2e7418381ca 0x38c2e983eb100e)) (q (w 0x200a071c18301ca 0x26b440440e58802 0x107e20084f28307 0x167a310c44b076d) (w 0x162c2b84661847e 0x9740ff8a7c8cff 0x1b86038854118ae 0x148c53ecb350c6d))))) (q (q (q (q (w 0x9345a683e7079a 0xb1c16686e103ae 0xb1e2d48541000e 0x2a02370c5a914f9) (w 0x1b8420583b708ce 0x201c163872f0792 0x2ada163c0710a82 0xf2c1e48c570b0e)) (q (w 0xb1c162892704a2 0x11ba163c0710a82 0x1cba370c3cd000e 0x1b8253ec3cb08d6) (w 0x1cba370c3b70816 0xeac1e48ad708da 0x17d43cc8a7d0dc2 0x201c2d48071058e))) (q (q (w 0xb1e2a089ed0a82 0xb1e16385b91601 0x94c61386f718ad 0x15dc115800504b2) (w 0x94e16388eb0a82 0xb14397820b04b9 0x18242f685ef01c2 0x8ac13a8c5704bb)) (q (w 0xb1c47585410aee 0x77412e43c984a6 0x94c16385410aee 0x97665d85d084a7) (w 0x8ac1e4825318ae 0xb1c47585410aee 0x203a129c54113da 0xb1e25a84bd0c5a)))) (q (q (q (w 0x29621e4cb1f0c71 0x18ea370c6410642 0x2e6a482c539120a 0x130c3df4a7d82aa) (w 0x12fc3e94a8190d6 0x13343e24b01897a 0x2f1e26687b69737 0xb5a5e5c4bf1105)) (q (w 0x331e17785eb01c2 0x22a2666c44f0be9 0xc42580cb011736 0x12fc3e84ccf85de) (w 0x334e034828c99a3 0xc5418880d905ad 0x335e25e880099ab 0x336618e82a914e1))) (q (q (w 0xa42496c2591259 0x10cc03f4cd399a6 0x66c31b806319b7 0x8ac1484cdd832a) (w 0x34007876699bf 0xd3c1a488bd192e 0xb0e1618372992f 0x338625a862d1601)) (q (w 0x15442a181ff18a9 0xdd412a8c1c99c7 0x123431a4ce586e6 0x33a630783b699cf) (w 0x193a675c0eb0285 0xeda676c6f50122 0xd2c6754cef8c22 0x129c2414cf196b6)))))) (q (q (q (q (q (w 0x129e06f8c5c8907 0xe725fec1a917f9 0x12f45cd439d835a 0x86e10d8cb09737) (w 0x1df256ac60715a9 0x77c63c477d801e 0x325608e8c9498bb 0x317a61bc1bd186d)) (q (w 0x19041c84c5f83ba 0x1c1e1d287069963 0xf22628c1b918a1 0x78467843c983be) (w 0x2d9e2688b6699e3 0x29822bdc54b0af5 0xb3c6374a618c7e 0x33ce28b884a98df))) (q (q (w 0x1e0a60bc1df182d 0x23c21e4cf586fa 0x206a67bc3bf088e 0x29b4420481b90ee) (w 0x81c5a748418ff6 0x14003817699f3 0x33ee216844c82ef 0x158267ec5d30b9e)) (q (w 0x1cd42984cff8a72 0x340e19a83969a03 0x982682c4470f25 0x341e1468cd304ea) (w 0xa42684c3bf0ac5 0x34360418d0b83ca 0x1042687c73f0a79 0x155456b4425884a)))) (q (q (q (w 0x15441d9c3b315af 0xcec19a88129a23 0xb5c00382109a27 0x8240fd89be9a2b) (w 0x346630086289a2f 0xb34631824b03a5 0x9cc05e424b8582 0x18a417783129a37)) (q (w 0xa4e00782929a3b 0x24006800f0ebd 0x15da690c8c51a3f 0x100427a4c6998d2) (w 0x349620085a49a47 0x972693c5f711e9 0x35c0bc425d8b8a 0x34ae0c381ae9a53))) (q (q (w 0xdca696c4330101 0x4641894d2f8f02 0x34ce2d385ce9a63 0xf862e8860707c1) (w 0x173a69ac5c50ba1 0x169269bc5790b8a 0x17dc5b947258e4a 0x34ee2e286369a73)) (q (w 0x34f62e28a1316e5 0x71269fc27506e1 0x1544004800d001e 0x350e15e877c9a83) (w 0x1b6a6a2c00f037d 0x51c3274d478d26 0x3dc3274d498292 0x353638a84a49a97))))) (q (q (q (q (w 0xb2c5a480330625 0x8046a183129693 0xf2c2ba4d4f8066 0x60c2f04d518a86) (w 0xfb41f5862c8307 0x354e08c87b687db 0xc426aac11b0625 0x80c6a14d578412)) (q (w 0x10f26acc313062a 0x5cc57d4d5b8882 0x94e129880a9abb 0xc12550caa10c59) (w 0xd0c6a04d5f8562 0x1c0c21f4d618672 0xd543154d63922e 0x3400787ba9acb))) (q (q (w 0x1eee3e580090f96 0x1d9a135c26b0bc5 0x22f4007800d0012 0xd040fd83148ecf) (w 0x3c00481c08f97 0x35a658485d09acf 0x35ae30583b70b86 0x24846b6c14b0fcd)) (q (w 0x160c5a64d6f8342 0x35ce22483b69ae3 0x18d26b6c15f1ad9 0xc0a6bac3970c46) (w 0x28160f78661140a 0xdb26bbc4011495 0x2bcc11f86610daa 0x20a43ae815518aa)))) (q (q (q (w 0xac46ba8977163e 0x1cdc29c83711036 0x2fb42da858f0b06 0x16e43b381c1067e) (w 0x3400780090e76 0x35042aa877d131a 0xe5c1a4834f0b8a 0x6fc14688128dab)) (q (w 0x3c00680090382 0xd3c1a485550b8a 0x14e45024af3872e 0xdc440d4a058562) (w 0x9e45a68737140a 0x1cec0e086d515e6 0x3c0048767131a 0x2fb46a0800d0efa))) (q (q (w 0x15542da85b90b8a 0xd3c19f83490632 0x11ec3a546d5872e 0xf5c11185810832) (w 0x15942d285e50bc2 0x8fc50282830ac2 0x27f43a186550a72 0xc0c36287610d92)) (q (w 0x325a1ebc1ef0562 0xdc440d83d713da 0x1b7439b898d18a6 0x18540e181c10e5a) (w 0x350419f8bed0632 0x1b161cb8349069e 0xd24362895f0011 0x1b1636a8397069e))))))) (q (q (q (q (q (q (w 0x1b54362895f0019 0x1b161cb8349069e 0x1b54362895f001d 0x35c41cb834f0692) (w 0xd3c6a0833f04f2 0x3152362c3970692 0x1b1440986c992c2 0x1b161cb834f0692)) (q (w 0x2dca36ec21319a5 0xe5c2e7874b8c46 0x1f12362c6d50d8a 0x2b6236ac10901f2) (w 0x133452648138c7a 0x1f04502c63d12bf 0x325e50287d095e7 0x243ae850b1051))) (q (q (w 0x1fa6bac00d001e 0x18e0cd819500c6 0xa3a6bcc63d1201 0x35ee002802f04c2) (w 0x35f60aa815f0fa9 0x21c26bfcd7b0425 0x36063e087fb01f6 0x1b543df80fb10b9)) (q (w 0x7bc07c87cc8dab 0x361664888669b07 0x22d26c3c99314c5 0x24744904d899026) (w 0x340084d8b850a 0x3c00487369b1b 0x30ca45cc8b9001a 0x3c6294d8f83de)))) (q (q (q (w 0x36460458d8a98a7 0x7bc618cc310d2d 0x21ac0f788ca9b27 0x364611f8d909b2b) (w 0xefc6cbc09d087d 0x366e08483069b33 0x312a6cec14b14f5 0x94448a4c4b84a2)) (q (w 0x368619083909b3f 0x368e06382af0611 0x369608981170381 0x6fa6d3c60d1349) (w 0xc4c0198a9511c2 0x2a5617782f30622 0x68a6d4c09d1375 0x15746194dab813a))) (q (q (w 0x1a5c3b886cd0c36 0x146c31a4dad91f6 0x189a6d7c89d0fca 0x29626d8c5570aa6) (w 0xb2c2f84db38646 0x28860ee8a209b6b 0x13ca6dbc5b90ba1 0x8245674bbf977e)) (q (w 0x36ee0fe82909b73 0x36f60af808b0341 0x186a6dfc08b1001 0xcc46584907920e) (w 0x370e11a85a29b83 0x2a0a6e2c40f0b65 0x45418a4a838992 0x175c66a4dc7841a))))) (q (q (q (q (w 0xa1400f81f89b93 0xc743284dcb8506 0x103c4a54dcd864a 0x37460fd88249b9f) (w 0x1c1a6e9c1691295 0x1d40c84dd5819e 0x192c34d8dca9baf 0x376612d89849b97)) (q (w 0x7da6edc15f08bd 0xa3a0fbc64b0d36 0x37764f4869b84b2 0x167a4dcc09f1371) (w 0x30e46344ddf93fa 0x2a0c0f7857e9bc3 0x239c39a83030c36 0x1b7c37186e50d86))) (q (q (w 0x37960ad86429bc7 0x19fa6f3c5830c51 0x52c3f2467f83fe 0x2f565ea86969bd3) (w 0x29da6f5c0791049 0xc2217dca9905f6 0x20c5ee4ded83ca 0xa425eec1a106d6)) (q (w 0x6a41cd4def8106 0x37ce65a8c089be3 0x37d64548b011af1 0xe5a6fbc1050c85) (w 0x1c1c2784df985d6 0x37f62c38c8a9bf7 0x18043158849158d 0x22841c8831912e6)))) (q (q (q (w 0x2bc458f4dff9106 0x380e2e28e018c6e 0x37fa4edc5f713b5 0x37fe44186410f16) (w 0x79435e836115cd 0x243436688a91a0e 0x18dc34b86010b72 0x381642e88710c6a)) (q (w 0x3814703c51b0a49 0x200444186411bfe 0x17c26ffc1a70f4a 0x25cc57a4b0f961e) (w 0x50c07481209c0b 0x271c0258d7b0282 0xedc4128d07196e 0x181c30485c30b72))) (q (q (w 0x228470186350c6e 0x382e66085d29c13 0x1bd2703ce071c11 0x264c5874e09898a) (w 0x37fc7034b0f8d0a 0x381e3208cf49bff 0x2f72706c72314c5 0x2f7636f88d50da2)) (q (w 0x300a707caf112ed 0x29bc5ad4c03805e 0x26342c1862b0a86 0xc644b98d190c02) (w 0x2f741c84a6f9142 0x1f940a5837d14de 0x37fc441864110e2 0x2c0447e4a6f9002)))))) (q (q (q (q (q (w 0x2f762fb86011152 0x22740af8b0f11b9 0x2f7431a85050a36 0xc8436a88710c82) (w 0x2c3e42e88830f8a 0x20025eec36114e1 0xa32587ca6f161e 0xdac183823503ca)) (q (w 0x1a1434386d30ca6 0xdf40a58a7b0642 0x1f1436a8b0f0fca 0x220c42e887114de) (w 0x11c05f4a6f9002 0x2d6c2df8542961f 0x3846111861a9bff 0x17fa709c6410f05))) (q (q (w 0x85c0fb447b88f6 0xac435e8d5f0046 0xc220fbc37906f6 0x228c32181f3020a) (w 0x8d41328c090c96 0xc6c0ab815b06ce 0x2bd454c86d30d9a 0x224c3c386970f06)) (q (w 0x229c1588823113e 0x4146f641f3842a 0x9944128c37159e 0xd9c2f0860d0c6e) (w 0xc7c18d815702b6 0x1b4c3b086cd12e6 0x1e0c57a8a9903e6 0x200444187870d2e)))) (q (q (q (w 0x17dc42e88a70562 0x21c444186350c82 0x36cc6d681f683e7 0x208c44f88a912e6) (w 0x178434b86cd1106 0x229c15887870ec2 0x2d6c31641f790ba 0xd4c2e18591186f)) (q (w 0x22842e288251b5b 0x18dc13c81f70c1a 0x220c32086350bee 0x7de53781f310e2) (w 0x220a6f6c5c51049 0x19040f98bb71c0a 0x69c66d41f39106 0xbbc0ca81990c72))) (q (q (w 0x2c06e80d303ba 0x336a16cc2d905a6 0x6540cc81a704ee 0x307c00580dd01a6) (w 0x18d431b85e9198e 0xdf43f282d985b2 0x220c43881f703e6 0xac453788a683e7)) (q (w 0x7de42e8871054e 0x1b54190864114e1 0x220c42e81f30f8a 0x1baa0f9c1f71002) (w 0x16c31cc477082a 0x14c429980ff020a 0x23744908ac509e2 0x1b5c32b87270e6a))))) (q (q (q (q (w 0xf440af864106d2 0x224c28d8b1f113a 0x200441188a1113e 0x52c49c4a6f8a0a) (w 0x41402a86429273 0x52c53381a101fe 0x195c0c2826f0c96 0xc6c1b486d70d02)) (q (w 0x224c1c98391063e 0x220c42e8823113e 0x24e4320814b0a0a 0x220c42e8a6f0fca) (w 0x16431c40559002 0x14c429980ff020a 0x6841b68ac509e2 0x1b443908735033e))) (q (q (w 0x57c36f86e511aa 0xdb44ab8ac4830b 0x414321805900b6 0x57c0cf81a101fe) (w 0x14c422a84ce84df 0x23544c9873109e2 0x260c453826f0d0a 0x137432581cf0e16)) (q (w 0xc644b98323063e 0x2174411889f1126 0x19040af83d10246 0x112c58744559106) (w 0x192c15087a5034e 0x224c0d0826f0106 0x9be0af8823113e 0x1bcc35284010489)))) (q (q (q (w 0x14cc0308477082a 0xdb456284f10a62 0x235436989930e62 0x11541ca826f0d0a) (w 0xf440af8641030a 0x1f9428d8b1f113a 0x1541bd837d06f2 0x208c450889f1126)) (q (w 0x2004441827910ba 0x11dc56140558a0a 0x13c4180853106f6 0x36845f38395082a) (w 0x2ce44c986530e62 0x1a1434388d5030a 0x57c46e8a4b0c82 0x146c58f889d07a2))) (q (q (w 0x208c450889f1126 0x3672030c3210a0a 0x1f941be814b0ede 0x1543e286d500c2) (w 0x217443881f703e6 0x65202ac8011106 0x58c54d406181d2 0x271c5c68af0830b)) (q (w 0xbcc31a41f38b1e 0x8bc6458cb683ef 0xc060fb839684df 0x18dc1e8c26f1bd9) (w 0xc0602a83970602 0x23746ce8c2d1139 0x2c042988739121a 0x141442e87c50daa)))))))) (q (q (q (q (q (q (q (w 0x35a222ac8a90c7a 0x1a062e2863995e2 0xd1c1a688251142 0x2b9a22ac39708aa) (w 0x115418046a59236 0xc06400887100aa 0xc0222ac69f1049 0x2b6202ac0550d8a)) (q (w 0x4140d143018a16 0x55c0ad8643012e 0x300417d8be30cae 0x2bd217dcaf50f06) (w 0x14f217dc2fb0636 0x941448565047e 0x1ba4338810d003a 0x30cc15482af17c6))) (q (q (w 0x19c60f78303060e 0x1b341578da31531 0x10bc1db46d18d2e 0x68a385c5d1138e) (w 0x79c18142fd85fa 0xbfc0d24325864a 0x55c6f242ff8512 0x37da49cc64b0edf)) (q (w 0x79c4ea495781fe 0x29be11b823d03da 0x283a296c4c90a59 0x343c0f54a0f847e) (w 0x7ae15789d50c9e 0xe3a561c64105f5 0x1b343a08dc10ce2 0x1a5c3c486e70d66)))) (q (q (q (w 0x22a44b98ac30c82 0x220c411889f1126 0xa9c5074ac390ba 0x2c3e621898d114a) (w 0x18a42bc85610a6e 0x1e243a081ef0c02 0x15e46454b8d90ba 0x336e0128563185b)) (q (w 0x8dc687c1cf0c9a 0xd9c18488a5047a 0x2e3445382b1141e 0x32c418c831f0636) (w 0x1b4c37386cd0e82 0x1e1c34b87890da2 0x1904411889f1126 0x213a5c6c85d03de))) (q (q (w 0x367626e8b5b0b7e 0x211c4388b8d1585 0x2bd2561c88300aa 0x9ec1c74b8d8c82) (w 0x220c4b98b8c871f 0x167c2da8b6e9b47 0x14dc2a088a5047e 0x228c3c38a03161e)) (q (w 0x21c402a88470c82 0x178423d85e4961f 0x1ba43b6853b08f7 0xc7c18d864b0ca2) (w 0x37941c783029bcb 0x1b9c3668367046e 0x1e1c34b86d30ec2 0x2c3c45382b1141e))))) (q (q (q (q (w 0x21744388823113e 0x18543208055108e 0x2c3e2a08c42871f 0x220c561838f1b45) (w 0x331424085fc871f 0x1db433884cd0db2 0xa644ea86510122 0xd7c1448283003a)) (q (w 0x1d0435e83071866 0x1e2435986cd11ce 0xdec32081ef0d2e 0x2544ea467186f2) (w 0xa0c00e82991587 0x1af4183835f0512 0xdec411889f1126 0x17bc4ed85709b47))) (q (q (w 0x10642db49db8a82 0x22942d2859f1bdb 0x1d6c153835f13b6 0x208c1bd889f0ca2) (w 0xb645804df786f2 0x27242bc8b1f0c3e 0x22842a089db0ae2 0xe3c1be87e50c82)) (q (w 0x25cc454888310e2 0x2a6c02f883c85b3 0xb64452823f0b4a 0x1ba40f18df714e2) (w 0x7b40f381cf0c96 0x1b344738da303ca 0x1a5c3c48a030d66 0xdec32085d70f0e)))) (q (q (q (w 0x25cc33888a306f2 0x211c441838f1152 0x208c438885d00aa 0x61216cc893113e) (w 0x32c22f864d047a 0x1d842f085e50bf2 0x168a0c2c6f10f0e 0x48c02f8df5083a)) (q (w 0x1dbc063810d0c9a 0x61429d823f1536 0x194433b86e90eb6 0xc940f681cf0c96) (w 0x29c450186cd1866 0x229c15887870d2e 0x227c449867105b2 0x154423885d1046))) (q (q (w 0xe3c1bc837b0c82 0x25cc454888310e2 0x8942dc854285b3 0x2b1c5db851d0a36) (w 0x2552338c5590c02 0x17fc6d7847f0902 0x193406585e30bee 0x1db411e8363003a)) (q (w 0x73c3288283050e 0x30cc184831f071a 0x1b3433888a70562 0x1e1c34b87610d66) (w 0x208c44f889303de 0x1f941bc837b0c82 0x1d4a338c61506fa 0x12d445286611a02)))))) (q (q (q (q (q (w 0x89431385370a82 0x147458f851b0b12 0x2b1c5db85b50a0a 0x228c32088a10c02) (w 0xe346148de4907b 0x2556158837b0606 0x22742d1851b1419 0x36ba614c16300be)) (q (w 0x19340b080cf1756 0x14ec11f8a9b1852 0x1944374876d08f6 0x7b40f381cf0c96) (w 0x1d8435986cd12aa 0xac43c386971406 0x224c338883d114e 0xdec3208823113e))) (q (q (w 0x18541be87e506f2 0x21c4441838f05b2 0xb6602a884710ba 0x20021c7c19d1001) (w 0xc1a338c7e50296 0xdac144838f15de 0x15825d5c1ef12ab 0x14f629e8c2d985a)) (q (w 0x336c1838dcd0e7e 0x2eac11e823703d6 0x208c44f8893114a 0x8fc4aa41eb83de) (w 0x8dc18e8d0e9757 0xc941818309047a 0x208c44f889306ce 0xac40f54cdb83de)))) (q (q (q (w 0x1d045d588a519b6 0x1b4436986b30d9a 0x7bc3c386970f12 0x8142368dce83d7) (w 0x209427a89c9113a 0x10a42e083f9076e 0x8d41b2898f17b6 0x17d43cc844f12aa)) (q (w 0x1c9c45082a708a2 0x2eac4528541122e 0x1b343c386d30d66 0x18f40f588a30d2e) (w 0x8145778302840b 0x81631e86970d9a 0x18dc58f8a531421 0x1cf40f186610b6a))) (q (q (w 0x22943388c290c9a 0xbe453789db06d6 0x227c44982a7055e 0x228c2eb88231142) (w 0x27b21b2c1ed03ca 0x229411a84298a82 0x8141b28a0f06ce 0x280c36981eb1146)) (q (w 0x18f43c488e70f0e 0xd965778c32840b 0x73c29d85fb0bc1 0x55c40046d18e7a) (w 0xd940f686d10c9a 0xd9c192823d046e 0x229c15889ff141e 0x1b4c3b086cd040a))))) (q (q (q (q (w 0x224c0f587870d2e 0x21744388823113e 0x18f416c8055108e 0x2b546b941eb9152) (w 0x1e942dc85d115e2 0x2002102c8a1052e 0x744ea43658122 0x227c449830706ca)) (q (w 0x26c42347999046 0xa2414182051586 0x21c4411889f1126 0x81602a884710ba) (w 0x7ae16c86c503d5 0x255604b80910c99 0x263e13682370505 0x187c3b584c50bf9))) (q (q (w 0xd94111864d0c36 0x2bbc183801d0f32 0xabc1af82890506 0x175c41188930552) (w 0x263c47388a90c7a 0x166429e436583de 0xe3c144453d8bae 0x229411f87999536)) (q (w 0xc246e6873f0a7a 0x1d044c783650606 0x1a5c3c486b30d9a 0x208c44f88a90c7a) (w 0x384168436583de 0x21c436283648a7b 0x211c42e81eb05b2 0x1acc3cc436580aa)))) (q (q (q (w 0x255c40047998d2e 0xc743258799047a 0x30cc192c309064a 0x1a5c35986cd131e) (w 0x227c44988a90c7a 0x1b143ccc2b11046 0x21c40f78365114e 0xb6402a884710ba)) (q (w 0x16c27a436583d6 0x88c10289d5113a 0x17d42fb844f0c36 0x227c44985410bde) (w 0x239c48b87271046 0x7414182a70f12 0xa2442e86cd060e 0x1a5c3598055108e))) (q (q (w 0x17dc708420590e2 0x16d402d863313aa 0x432537c6610b4a 0x17dc33b89550db2) (w 0x14dc0f185ef0e7a 0x7410288a514de 0xa241418aef060e 0xa9c157836106be)) (q (w 0x280c411889f1126 0x1e2447386cd0f0e 0x18f434b86b3131e 0x228c3cc88a71152) (w 0x211c16c81eb06ca 0x816438885d00aa 0x263c10283250605 0x2174411889f1126))))))) (q (q (q (q (q (q (w 0x1acc0f58055108e 0x22a431e86970d9a 0x16c51f420590e2 0x9c449185a30cc2) (w 0x37b42d2427184da 0x1d6c0f183258cc2 0x9c432586510dd2 0xd7c17c89db114a)) (q (w 0x224c15382a9055e 0x7944518823113e 0xaa62eb81e703da 0x22742dd89771599) (w 0x15044e4880102be 0x1d6c2db42af9142 0x106402f864f05f3 0x1f921afc6610b4a))) (q (q (w 0xd7a39ec1531852 0x31c138864f191a 0x1cf44118893060a 0xe0452e87e484e3) (w 0x1b6c0a7838886bf 0xd7c32586930c86 0xc64193831d0f8a 0x229439e8271063b)) (q (w 0x227c4498a9b055e 0x280c451838b1046 0x1a5c36686b30f0e 0x10a445242718bae) (w 0xaa41388235047e 0x1acc3c38a031146 0x7943c488e70d2e 0x1b62138c1e703da)))) (q (q (q (w 0x1cfc086865105d2 0x614326853b02b6 0xa1413686d10cee 0x227c449838f018e) (w 0x1acc3c387611046 0x2a6c3c488e70d2e 0x117a154c63d0562 0x17940aa814f0bf2)) (q (w 0x1b6c29d83890bc2 0x373434986f10e7e 0xc9c3e2835f0da2 0xaa45ee8cd90632) (w 0xe2c411889f0b32 0xac454d87870ec2 0x376c08641558c7a 0x23f42f186d9098a))) (q (q (w 0x1c3433a864b05d2 0x193c001864304da 0x357c1c780c71246 0x1d84411889f1126) (w 0x1a5c36686b30f0e 0xac431e878911ce 0x554452873d063a 0x208c44f88931536)) (q (w 0x18f43c38a030716 0x1942086c8a70562 0x14ec2f1873f0bf6 0x1d8436881850196) (w 0x69440041558f0e 0x9fc368864d02aa 0x8fc11e823706c6 0x9c445382b1021a))))) (q (q (q (q (w 0x1d8410281ed03ce 0x18f448b87870cae 0x208c44f88931152 0x154423885d10e2) (w 0x1b141b281eb05b2 0x1b54400405585b2 0x556245870a821b 0x27b4319853713dd)) (q (w 0x8d411f88a50b72 0x616369876106da 0x20920f5c54118d1 0x20920f6c3390686) (w 0x1c6c26742058b22 0x171c5ab42718d2a 0x188213fc5d10ba6 0xabe13f82a98892))) (q (q (w 0xdac1b380cd1731 0xc76654894a85b3 0x308c1888cd31955 0x24b4656435f8412) (w 0x1cd463343659a2e 0xbcc31943898dca 0x2c045d88a60871f 0x23ec3b888a90f8a)) (q (w 0x28ac1e444298c82 0xf442e78af10af2 0x1f942148337104a 0x23ec57a877106fa) (w 0x1904438831904de 0xd922e3c8a900aa 0xd9602a88a10b72 0xb042288d570a85)))) (q (q (q (w 0x18866698cac88a3 0x3174412867583f6 0x1792228c45106be 0x943b746778a72) (w 0x20c32581a30342 0x24142b0828f0afa 0x167c0f282350476 0xb6c4df85b51a0e)) (q (w 0x280c34b890d03b2 0x14e43c487410f0e 0x8ec6e88cd48477 0x229c1af88a318ba) (w 0x171c1b288a508a2 0x208c450889f1126 0x22a402a864110e2 0x2bc4584423b9002))) (q (q (w 0x8ee11d888286cb 0x1b9439a8a8d0a65 0xf243f2837d0722 0x174457886230882) (w 0xce40f683d10b9e 0x15432088710632 0x16e41b28db687a3 0x341a2e3c8a108a3)) (q (w 0x18c42b0862383ca 0x29343c485050e82 0x18ac45384b50a72 0x2da43068ab50af2) (w 0x1541af88a30a86 0x2e142374693914a 0x17b45f982cd138e 0x228430085ef1306)))))) (q (q (q (q (q (w 0x209469b85608da3 0x1e240f281fb0e82 0x1b444538cd50a72 0xd7c45185430d26) (w 0x19042e388a500aa 0x8ee441823b07a2 0xf4619b83411049 0x2b1a349c1111295)) (q (w 0xfc458f46db8b82 0x1bc64c18d19176e 0x2ac211dc23b108d 0x150437b470b845e) (w 0x1e662258a108e7b 0xfda496c1e50ac5 0x164c0258441096a 0x20944098531153a))) (q (q (w 0x18dc3048505163e 0x23ec39888a10c66 0x8cc2e580be92ab 0x36fc3d281a7008a) (w 0x1f9404181e512aa 0x8fc67a89230506 0x21c432086970d66 0xe424c7c0550682)) (q (w 0x11fc2fe42d985b2 0x144223fc61b0c3e 0x35e420083fd098a 0x15e42e984411026) (w 0x1db42da85a308fe 0x2fac32889550e3e 0xdf41bc838d0fca 0x8544c7829505b2)))) (q (q (q (w 0xbdc411889f104a 0x1dc436f823f00aa 0x280c34b865911f6 0x175c43886410f0e) (w 0x14464508c7885b3 0xb6602a86f705b1 0xcbc24bc4970b6d 0x1e0c1ca837b06f2)) (q (w 0x1bba38fc8fb0dbe 0x1d642af8475077a 0x16dc2bc8449076e 0x173c2e88af10f4a) (w 0x106438f829d052a 0x14e433085a50b6a 0x10a428882d9114e 0x208c450889f1126))) (q (q (w 0x280c451823f1152 0x21c43c487410f0e 0xb6645285430c82 0x372a192ca030649) (w 0xdec1bc8395065e 0x1a5c3c186df0d66 0xbdc411889f11f6 0x8fc454864100aa)) (q (w 0x2d2a288c55910e2 0x1043aa82330dce 0x294c1e685370cc2 0x174c2b885750b6a) (w 0x1062c382030b9e 0x16de2c2844b0ba5 0x18cc31a85c31445 0x209416086090be2))))) (q (q (q (w 0x15443888a10082 0x2c6431b471f8b6e 0x22841be87e5163e 0x1c7c2e28d688eb3) (w 0x16dc43888a10eb2 0x19c633888708e3f 0x2c7c0d380eb0329 0xdac41281450ce2)) (q (w 0x8fc02a88a10082 0xbd23acc5b710e2 0x6141db82a70c22 0x6540cd814500f6) (w 0x154438833701d6 0x6160d388a1163e 0x1e458f81a7032d 0xdac3ac81450ce2))) (q (q (w 0x16dc438823f1142 0x66c24a861285eb 0x20942e280790792 0x1f9458f81a7030a) (w 0x196453f82f506fa 0x14fc34b87870852 0x1e942db871f114e 0x1544508511053a)) (w 0xb6443888a50c82 0x61611d88830b8e 0x18043788b7303d9 0x2d99142))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,58492806812863093263613221748521181198),(32,314456467595933811769576269655154727804975),(36,954875282531164297),(42,117660227911766),(48,8117288054694580789395),(49,66498447125093785481150608),(113,16711516190),(114,119853948690462),(134,963870386016665623),(168,1121529913046163639),(170,125359158403280),(187,102265051635847),(193,916148777717380206680179359774),(194,1117010368218480726),(218,80273610948643),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194621209362531),(245,8966176092743229816966),(246,9187442420744721891414),(249,16711917769),(250,1425454),(251,14765465781),(252,10847144912192706764806),(258,9187528005080359206998),(263,819750800968704134),(264,1035923583082487942),(265,1035927981128999046),(269,1188999232510689289),(274,9003105606939157643476),(285,963875885856505902),(289,10994520702001000833034),(290,10994736874783114616842),(291,10994736881380184383498),(293,4929100957977402469016370397888576),(297,133606165790750),(302,1417246),(303,1053937981860438154),(304,1053944578930204810),(308,24846642993039092099235815724867576662424989868046),(309,576524531696025650),(311,102266997956777),(312,2434136767347830231678982132613144),(319,1121521665769603245),(329,564555066033151200969620537478),(340,125358554357905),(343,1121521665769316497),(347,14757656497436332810258),(348,282280554095039643588122443794),(349,11289920815357093109778),(353,102816485163155),(355,1044936274593112094),(360,837769598330101906),(361,1089973376620331187),(362,1089971177462849682),(363,1089973376486105234),(364,9187573041076834115670),(368,112443752355270242096283730),(370,1044962121573015718),(380,224307687555116),(381,21269676336946751577617273163272699935),(382,10551794345579810906126),(383,6125995818629887504838256025092110),(384,70374851739677),(389,6899915550115495256198),(398,7895994676505404850262),(402,1032552008961636697496841715754),(409,2434136757675242939008448914014232),(431,127005942538415),(434,15839559889),(452,176480206946321),(455,15839207605),(462,106114214731921),(468,14794739153262386675778),(471,127008962789590),(473,129207986045146),(474,15369715868),(482,100957333674372041076719688),(488,7896039730095609552982),(491,19940752678828459972228400124432670767),(496,9039999100584336244892),(502,136903225057464),(509,284756435538809090376894529542),(516,12175328519691929477130),(526,200118431785004),(527,1558304301117038618),(530,119860794843274),(552,1925348),(554,9187469458284666486870),(556,2028466291749516060052333485178886),(559,12470404365078758055954),(560,12470512451469814947858),(561,12470512453668838203410),(564,1094498968963571890),(573,112443752355270242096021554),(575,931043344366741608341088698420),(577,119861331779735),(587,32946918275615548856664098),(595,133055739748507),(596,9187519004480590168217),(617,1026940026482163865),(618,1121521666105204940),(652,1026942225773822109),(662,12987084355170455912521),(669,194620672491619),(670,950361788171845811),(671,16242262243),(673,15705358563),(674,16242229475),(675,136355885244595),(701,2454431560583041301546289728946210),(703,1621353597059530792),(704,1621361843598065704),(715,1117020816129196200),(731,15503794321),(733,129207784661197),(739,15772336214),(766,1675403390463148084),(767,1675405039931916340),(777,1117027414004367540),(784,101167352111270),(785,1067481767030939687),(796,1933540),(797,3473536),(801,14351864145614343323654),(802,2973999),(803,14499438098204019736582),(804,14647012050793696149510),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3481903),(811,3514655),(812,3547451),(813,15237852804405841354766),(815,3252489),(816,13355929156955920621615),(817,3350793),(820,3481873),(821,3514641),(822,3547409),(826,101167352111273),(827,13651108587333000773682),(829,3449113),(831,1121523315976298665),(832,1867949),(833,828762948495417479),(837,70370824765454),(838,238054401105934),(839,14499591230488700059682),(840,14647165183078376472610),(841,64684283546847403920375894),(842,14499591248083033849922),(843,3539072),(844,102816082608267),(845,129204361478283),(847,16711909557),(848,3186987),(850,70370824765457),(851,3350827),(852,12550750235),(853,1116976274834137143),(855,2482304),(857,3547439),(859,247603725700719154157431570448),(862,11437526296992653131814),(863,1121530463137759433),(864,11326598117525976858630),(865,3383607),(866,2040001),(867,2548015),(868,98967791960232),(870,3547447),(871,614054529363309102598229131288),(872,75264598406561664846979158),(873,3416379),(874,963870386016215063),(876,1693419988129865753),(877,136905507037357),(878,8486322025257118032006),(880,35737819283481),(883,3547457),(884,3187043),(885,2028448957264014187361744988487686),(886,3219829),(887,14647165200672710262850),(888,1121529913180356765),(889,14942313105852063088706),(890,15052993570294320398402),(891,133605830877365),(893,3187019),(894,3383631),(895,529896368500471543287483908110),(896,3481935),(897,3514703),(899,282280555275775397087943393298),(900,183624683593798),(901,1040455771153162409),(903,4722762847470978908182),(904,3449175),(906,3514711),(912,3383643),(913,2842911),(914,1562807901146923050),(915,3514715),(917,247616118703174372530829410332),(918,80273610948709),(919,80273610948638),(922,3514721),(923,1035908187906162790),(925,1089951383434608754),(926,1094503917570941109),(928,3449191),(929,3481959),(933,136904835539117),(935,11437445227251558137903),(936,134702725243050),(942,702641815480746012),(943,1116972981198831736),(944,3416435),(945,3449203),(947,1053941280395296874),(948,1012735900393173226457181380626),(951,117570471193471488694116358),(953,15532735037343984713784),(954,837771247530205330),(958,1026919683100868776),(959,14832763085),(960,1053937981860438171),(961,70373106745392),(962,4722780858020794720273),(963,3408000),(964,3440768),(965,2629760),(966,576509136654090262),(967,133605831188693),(972,129757875871889),(973,183632065593358),(989,810742502202212376),(990,130307833028746),(997,824254950418882710),(1004,360328654200455182),(1005,14942313105852398665794),(1018,333304857412976654),(1032,1094498968963268755),(1033,8120926288),(1035,819735405792378934),(1037,837768498281513018),(1039,864771402066083904),(1040,1012721393541574235948121702410),(1042,963869287847886934),(1044,981864992377716826),(1046,2842752),(1048,134156726853715),(1050,1121523315976626377),(1052,8670987648019666911370),(1054,5050921694851682716812717544923183),(1056,837765196792938522),(1058,1900625),(1060,1121526614645743769),(1061,15772385485),(1062,12765561280206010277917),(1063,9187573053174482428104),(1064,8670987639222433071242),(1066,102816082509963),(1116,1035926881885814886),(1129,1026940026280878284),(1130,3383583),(1131,38688024574640083834159118),(1132,7895602824300059607054),(1133,8929061886975671803965),(1134,1288079525166702614),(1135,10552654622728702066710),(1136,102816283811987),(1137,38688024556625685324677134),(1138,12550815771),(1139,3449209),(1140,4464634531777360658488),(1141,1094503917638443206),(1142,127005875364010),(1143,3383599),(1144,3088671),(1145,4722911482202406191160),(1146,4722911482202137690168),(1147,4722762843619399516182),(1148,194065882857486),(1149,3383424),(1150,576527280542253112),(1151,2891904),(1152,8590655568),(1153,2028448957264014187371642338213922),(1154,4722884455657577693222),(1155,576527280542384184),(1156,38688024574640084908064782),(1157,100615380738099),(1158,3547423),(1159,576510784042164238),(1160,12550619179),(1161,91284451760714186305560590),(1162,133603213631658),(1163,3506304),(1164,2547840),(1165,2351232),(1166,2482463),(1167,828762948696744083),(1168,1288079525166702606),(1169,11142315338119512449038),(1170,91280762353385084899541006),(1171,1094477525801844870),(1172,7933005284633293947047),(1173,127558785491078),(1174,1612380482799722566),(1175,129204361732235),(1176,1364693503376089102),(1177,1288059732078305294),(1178,837771247731761298),(1179,16375980203),(1180,16616688732437931716369072554770653190),(1181,38688024574646132826062890),(1182,15772483792),(1183,1044962122311065775),(1184,1121523864993988761),(1185,136905506832562),(1186,15772434634),(1187,869297544836251801),(1188,136905573990601),(1189,963850593868234838),(1190,2892097),(1191,2744448),(1192,2744623),(1193,157788509274192),(1195,117570471175457090184601610),(1196,105565599572026),(1197,119859653386330),(1198,414379548592275504),(1199,70376865103897),(1200,229),(1201,2810167),(1202,1292563883072208918),(1203,1876188),(1204,2810143),(1205,3247018808627060531226),(1206,1292563883072307222),(1207,963870386218524806),(1208,96218878427275),(1209,9150548936445525671993),(1210,1040432131183337622),(1211,125359158419656),(1212,136345415245854),(1213,1117010367546597430),(1214,1121530462063755417),(1215,1121496924475826326),(1216,14315123807345938333762),(1217,136905506881720),(1218,120409073991819),(1219,12550815883),(1220,129205167055014),(1221,1062978718233223343),(1222,136905506963634),(1224,194069171585038),(1225,3416411),(1226,1094503917571162290),(1227,136905507012824),(1228,2744607),(1229,360326455177199633),(1230,1121524414682021974),(1231,16644055070),(1232,1704141),(1233,981847946524516382),(1234,16644571265),(1235,127006881996969),(1236,136351656714294),(1237,3247018808625449869326),(1238,1089999759597133854),(1239,1044962120432017583),(1240,1040432130981970062),(1241,116560246309013),(1242,136354877939814),(1243,16309330130),(1244,102816082436235),(1245,1771099121151404851214),(1246,13960028327),(1247,1117022465396867240),(1248,70370824732686),(1249,16711983288),(1250,842274297670213779),(1251,1777865),(1252,127008761258150),(1253,1116994424628682904),(1254,11806492703664302841873),(1255,770203506942501000),(1256,102816753819802),(1257,1400645325454360590),(1258,16616688732438838669006218255830958086),(1259,2028404384168011861222355525255174),(1260,2170465435547780508135207559380998),(1262,113643749955256794804297784),(1263,13208332681418425950255),(1264,11142315338119445266446),(1265,9150422825756194070571),(1266,106115221397649),(1267,15839363216),(1268,129207784038539),(1269,11806492734451232464944),(1270,15772434602),(1272,1103503419372044444),(1273,1802357),(1274,864757652734271518),(1275,1117027414004408500),(1276,14765433011),(1277,958557),(1278,3481963),(1279,11585073225236054728730),(1280,13355929156954310008879),(1281,3416427),(1282,8120926233),(1283,1933429),(1284,1103514963975757970),(1285,12953510057),(1286,1802349),(1287,4722848401019082522671),(1289,1117027414004564148),(1290,13208927217044593328198),(1291,16711909589),(1292,9150449786876590481433),(1293,1026942225639629000),(1294,886434588447027815095504207910),(1295,134704738697353),(1296,1116998273120706712),(1298,864788995325296698),(1299,93698650796001910482845718),(1300,136903694680169),(1302,1914089222441615402),(1303,1914056233065988110),(1304,69519986937908557633470598),(1305,8486326530506415587462),(1306,1094477526070509718),(1307,1094477526070542490),(1308,129207918862540),(1309,8486466091509342396455),(1310,133603213631642),(1312,1121530462063894697),(1313,136905573990569),(1314,1288077324264357913),(1315,1094498968359362743),(1316,828762948898046099),(1317,3394610777814538117142),(1318,8590688344),(1319,576511335945879578),(1320,576519582350270546),(1321,127007620407462),(1322,1099011915513651410),(1323,2066283061724846407694),(1324,70373106712624),(1325,16711999696),(1326,106115221397657),(1327,1704041),(1328,13872888358678435471385),(1329,12765628834750780399645),(1330,576509132895633425),(1331,1288061931101593622),(1332,391851652568793113),(1333,13872784779737511657560),(1334,70371898548250),(1336,576491542320398358),(1337,576509136184361030),(1338,1544765462205054998),(1339,70370824765462),(1340,70370824732689),(1341,1288059732078313497),(1342,4722780864068108902429),(1343,127008761110697),(1344,9150404799260976144438),(1345,193522637414473),(1346,576517383058546710),(1347,576510784042164246),(1348,1040432130579177622),(1349,100616656593031),(1350,1998941),(1351,15052993570294655942722),(1352,129206173646947),(1353,14832107608),(1354,134702725259445),(1355,4722762847470307696671),(1356,576493741612089370),(1357,576493191252230170),(1358,15839338695),(1359,1950088878576943126),(1360,12987629351754437492828),(1361,8486331036855090659496),(1362,4722776342874684735519),(1363,8929066404873380454570),(1364,1288077325875011610),(1365,950360688727310483),(1366,1121523865060974759),(1367,1121523315976634537),(1369,1121523315976364201),(1370,1121529913046130869),(1371,1044962122311319752),(1372,136905574113496),(1373,136905506963666),(1374,136905507045596),(1375,11584965138294637936671),(1376,972895731106103367),(1378,12765561280205473407007),(1379,16712098028),(1380,16712098027),(1381,12507189738243388162054),(1383,130303873360038),(1384,1089973926376145066),(1385,11437373169657520209951),(1386,133606502260949),(1387,1058471821681836236),(1388,8590688336),(1389,14832107600),(1390,235850613440526),(1391,1933417),(1392,604188190048919287659426971739),(1393,129758144512218),(1394,136905037242576),(1395,157232243359761),(1396,101167352135815),(1397,1121530462130938039),(1398,193519952724033),(1399,1581113),(1400,1933513),(1401,837753101695549498),(1402,70373106745400),(1403,122105197364106410166902818),(1404,4362534960),(1405,96218677207186),(1406,13318846477486608433158),(1407,259998239548003133278107533346),(1408,136353804386393),(1409,314456800247770870948035793811314557714566),(1410,15772483757),(1411,106115154288793),(1412,129757674610888),(1413,134702725243034),(1414,110025605509579661912916011),(1415,136905507037415),(1416,1558304301117038674),(1417,1802445),(1418,1925340),(1419,1999053),(1421,125359158403281),(1422,133605831139541),(1423,125359158263965),(1424,129757674537117),(1425,127008761372873),(1426,1933393),(1427,123615100178952993743429642),(1428,950329897300754523),(1429,1121530462130856089),(1430,990862294886580280),(1431,1925213),(1432,1094495669891588250),(1433,16617053870286204615721224842044891142),(1434,8966180598543021744346),(1435,133606502326451),(1436,4722780858017908998166),(1437,15772360905),(1438,133605830910133),(1439,102815746990219),(1440,129205166907531),(1441,1540287703315832914),(1442,129205167038618),(1443,1103452285570842680),(1444,1094477526137757831),(1446,8560329705972183711912),(1447,8929061901822569136274),(1448,576524531696156754),(1449,1950160352067461168),(1450,12618090908207934595091),(1452,1044962122311344342),(1453,1121521666105114777),(1454,136902150979737),(1455,15772385453),(1456,842273746773524627),(1457,14765629613),(1458,16711999569),(1459,9187518998433074962585),(1460,136904768413877),(1461,102816619602074),(1462,1121529911972421813),(1463,16712040679),(1464,16712032487),(1465,1999021),(1466,1121523865061089449),(1467,16712040617),(1468,16712032425),(1469,65288783422205408773849233),(1470,15772434650),(1471,1999083),(1472,893021),(1473,9187573048775898988744),(1474,9187573048775831871688),(1475,1121524411998199942),(1476,1121531012692148424),(1477,16376488109),(1478,4362567736),(1479,102814673199251),(1480,1012721393541574235948121825294),(1481,157240296464398),(1482,995415378108162204),(1483,1288077325875011598),(1485,117657945710681),(1486,16616688715106468934918845048620662790),(1487,15839584425),(1488,1562766114872803342),(1489,576527279736946744),(1490,1585337445699477584),(1491,13208332681419164295238),(1492,1089990971155439762),(1494,1666395090287476786),(1495,1121523315305160857),(1497,1067478470241165512),(1498,1012671525831125987456742391842),(1499,16712098012),(1500,12618090910408166268950),(1501,12618090910408166268998),(1502,1094477524124123270),(1503,27808651491857247890653210),(1504,101167351095335),(1505,136903694680245),(1506,136904835825881),(1507,83571004612638),(1508,16712040629),(1509,963875879346765849),(1510,9150404751430072582169),(1511,2066283061724846432270),(1512,16309256373),(1513,2974031),(1514,576493741612023834),(1515,1121517268058636493),(1516,237503102287952),(1517,1094503917571096746),(1519,1116992769119141913),(1520,123615100291544634567647238),(1521,117269494144196338226946082),(1522,122407096840658888262115334),(1523,11806492703664504217625),(1524,1679505),(1525,122105197422654854925770786),(1526,819754099772031030),(1527,100065222467638),(1528,120409073991837),(1530,96218408689799),(1531,129205167055002),(1532,1044962122311000233),(1533,1058470171877130378),(1534,106115020071065),(1535,133603213394067),(1536,3506241),(1537,1049465169229701263),(1538,601707171482019217629267410998),(1539,1121529913046163637),(1540,127005338452137),(1541,12550750355),(1542,226507986010200),(1543,1288079523287638030),(1544,127008761233447),(1545,1950150451093954574),(1546,1630433364417462314),(1547,136355281420461),(1548,1950085030084952078),(1549,114912589840528),(1550,98416425255046),(1551,8966135548799832473746),(1552,16616688737389691836617105506075492358),(1553,1040432681274695830),(1554,15570673835),(1555,8523413684433464967302),(1557,11806492703664504176669),(1558,1612417866127917094),(1559,134155050057884),(1560,576487143736950822),(1561,11437499272096421175334),(1562,15839174835),(1563,9187523509178923942041),(1564,127008760782983),(1565,1121526065225498841),(1566,136904701657254),(1567,860241),(1568,8597079050343285055622),(1569,136905507037410),(1570,9664061455),(1571,1504258906229702670),(1572,70371898548246),(1573,129207784399021),(1574,3209985700644520189966),(1575,105557411618831),(1576,163425616307353245215308726278),(1577,8929251051358054056050),(1578,1026919682832433320),(1579,98967590600734),(1580,12550791338),(1581,12550791341),(1582,16644882605),(1583,136355684114605),(1584,136355684122804),(1585,864790096045736000),(1586,824256600088977543),(1587,193522637176849),(1588,1040455773099180166),(1589,1035945574924869696),(1590,1094503917638443174),(1591,134156727574675),(1592,101716571013289),(1593,127008760971335),(1594,995415378779332754),(1595,1117025760575856811),(1597,129207784300717),(1598,102816082665626),(1599,102816753819818),(1600,6752310054184538947718),(1601,1116978479696125980),(1602,1117012564556595289),(1603,833266548525547670),(1604,837755298839748666),(1605,1925352),(1607,1504261105521393734),(1608,1504261105521393678),(1609,183631797108750),(1610,968374537145409671),(1611,1089954680828477532),(1612,8929066406522781909138),(1613,102815948292235),(1614,102814673133707),(1615,1067448780742549642),(1616,8670987648018593210506),(1617,995413179554291858),(1618,127008761045127),(1619,96218610016391),(1620,11745288327),(1623,1026935627428765867),(1624,175926223011896),(1625,117112015749264),(1626,8633913992245572624550),(1627,1053944579802652841),(1628,65289410570967669760229521),(1629,14027169822),(1630,70374113493006),(1631,576519582283071502),(1632,14026801244),(1633,70729060363004822636822699),(1634,6174736449),(1635,134704335896755),(1636,16711811241),(1637,1121521666373656745),(1638,133605830836307),(1639,1103483076057931942),(1640,1089954680358510679),(1641,11745411211),(1642,8929061902373466046630),(1643,117655865073694),(1646,8117342099539577962640),(1647,128104850071694),(1648,1044952773643403353),(1649,8634098642579275219111),(1650,842269347921715334),(1651,14765727957),(1652,9187582055974079889589),(1653,65288783476248604570755208),(1654,136126905203972540194209550650157849239558),(1655,1103507266723184821),(1656,75263159357832243644145800),(1657,15772377293),(1658,576496490391142429),(1659,1504258906229432337),(1660,73146875099735434166681735),(1661,130306155282576),(1662,15570894992),(1663,13208386729564038815782),(1665,12953510069),(1666,85771571306524),(1667,1067481767030939814),(1668,1612345848116207654),(1669,11745214503),(1670,11744370703),(1672,15772459226),(1673,7121276478999942758446),(1674,599232499111751435999570624679),(1676,136905507012792),(1677,7674624751417691349134),(1678,9187523484988258820246),(1679,9150611980242568675448),(1680,1116991675178483832),(1681,1558304301049856026),(1682,1630361895557619754),(1683,9039481123396343431224),(1684,981870491076845706),(1685,995384038738034832),(1686,1067447680156934282),(1687,8633918497494601662635),(1688,968375087236792473),(1689,129208187379883),(1690,1704109),(1692,1417333),(1693,1802413),(1694,136355683664045),(1695,130304678707373),(1696,124806650757288),(1697,8412557571359201657000),(1698,68915413320611904489603206),(1699,11695686131284848214050),(1700,123615100178952994481725446),(1701,1012654900665982928595003260938),(1702,1932092074401251350),(1703,68915671629080378624761991),(1704,8634121186418619629703),(1705,968374535332282392),(1706,968375087236792467),(1707,1040432681274720431),(1708,69823878640316744065187990),(1709,183632468164622),(1710,986391134476779675),(1711,11437499272096421175318),(1712,1121521114201645228),(1713,70373710807054),(1714,616567892008974100318041473176),(1715,8412526040113959207050),(1716,15839559880),(1717,136905641197768),(1718,981870484633411611),(1719,10552519480646496935950),(1720,9187519004478308466856),(1721,1026937277300408465),(1722,68916815309192502525001821),(1723,3948017612971300872214),(1724,8120893520),(1725,8633913992245572591751),(1726,85768014356507),(1727,579425458483194356601281904807),(1728,963872585039691799),(1729,69518842685763405895426071),(1730,100953939833753197487767566),(1731,15385066493217536729117),(1732,1117012560530063440),(1733,27505239328232134907518990),(1734,564555065922452710034360025104),(1735,93695994235173915207327791),(1736,32342123247851515010080785),(1737,4722830383871055749162),(1738,9150620988537844391975),(1739,1504242962169978911),(1740,12322888959833321889823),(1741,11437373169657520111647),(1742,75264598447101760423796889),(1743,1094503914618151085),(1744,11806492703664571342873),(1746,968367938397724810),(1747,134703060787329),(1748,216198623187427350),(1749,157233317142550),(1750,1121526614645350553),(1752,16711983320),(1753,576527277119430704),(1754,1099011913835569335),(1755,1925328),(1756,1067480117562171565),(1757,96218609991815),(1758,10551947470166701629457),(1760,1441218405574606873),(1761,1630397080600928330),(1762,1058470171944239243),(1763,1040432681274515591),(1764,6863017558368784269427),(1769,64684431138816591129526358),(1770,282280555275775397087943393307),(1771,5903665253400882323595),(1772,129207314636939),(1774,129207784300683),(1775,1914089222441812010),(1776,1040455773099180175),(1777,59821770780753210809874954606663295016),(1779,136905574113464),(1780,7895909072372517560347),(1781,64684172933940255078326358),(1783,11745411087),(1784,12953297049),(1785,70730683680983610035609766),(1788,12953493683),(1789,470969739345987537323130502859129507495954),(1790,15772475561),(1791,75264377063654878309195929),(1792,15839559837),(1793,15302238365),(1795,35738087718941),(1796,123314898163166909636870210),(1797,15570305116),(1798,10588913034053053308957),(1799,129757674709211),(1801,4362567728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c20c81e9092d 0x280c32a86610b4a 0x229c29c87870c76 0xdf41bc87e505b2) (w 0x208c44f878306f6 0xbd6438823f00aa 0x1b4415383191275 0xf2602a8871131a)) (q (w 0x1694328841905f1 0x283c50182ad0cc2 0xf2445385390f0e 0x21c411f8823113e) (w 0xbe617a82950532 0x229c29c83250f0d 0x1f9432882d90eb6 0xa5417c837d06f2))) (q (q (w 0x150c11f82f50532 0x227c45185c7114a 0x190402a88711046 0x209217acb7105b3) (w 0x2dbc3d285c50082 0x2da44388783053a 0x10645280550b06 0x20942e28a9d156d)) (q (w 0x20f429f8ab30ade 0xbd4020837d0fca 0xb642ac858316d2 0x61402a864110e2) (w 0x2c82020c8830476 0x137431641858f32 0x169211dc3450b12 0x1dba16cc7871406)))) (q (q (q (w 0xa240d089c10046 0x195448b8657013a 0x1e6c2d842f58c76 0xc9604e892085f3) (w 0x20421e4c593076d 0x10045004419859a 0x14460fd8cd48853 0xaea338c3230721)) (q (w 0xa744f542bb8d82 0x1b4648882848d83 0xc5411a81e50501 0x68c0a280f306ea) (w 0xa06359890d0342 0x2cfa310c2070c41 0x34640471f84aa 0x1d666a1800f0012))) (q (q (w 0x41c08081490c99 0x59a3adc1a30342 0x2e5a0b3c6490cfa 0x2474144479b813a) (w 0x3cc11a88118346 0xc44189837703ca 0x247613a8374907b 0xeec54184451321)) (q (w 0x25562c88bec9277 0x263e1d083a50949 0x9f44c8c29103e9 0xaea4edc08303ca) (w 0x140a15dc1bb019a 0x12d4606447188e2 0x306434b49eb91aa 0xc7c150839493df))))) (q (q (q (q (w 0x4244b68aa89403 0xe1e6a3838692db 0x22c46b4a1185be 0x277e1df89de9447) (w 0x2a7a515c31b0c95 0x14c44ae873913b6 0xa9c177862b096a 0x1a241c68a2e92bb)) (q (w 0x42404e8a57172e 0x18ac4f58b96945f 0x257608482ef12ba 0xeec25d84450e1d) (w 0x79402e82888777 0x7d462789c08e1f 0xa7451149eb8ffa 0x28fe14086969447))) (q (q (w 0x319c29884bd0f65 0x1fc46828ba494df 0x2ac61fa804e953f 0x1c0c559c49d0879) (w 0x2b0e48b89011382 0x15941fc82351521 0x7bc1df8d990512 0x2b3648d8c0e9523)) (q (w 0x138258cc18706e5 0x18ac314848b07e2 0x2cfe124828e9643 0x31325a5c07b076d) (w 0x2f343df4b57813a 0x28643e14b698d56 0x209c0b346ab8d56 0x1b5407e87b69433)))) (q (q (q (w 0x3ec6d54b998932 0x2ec60fd82909757 0xb525e6c00d1acd 0x5a40c3869f176e) (w 0x18341a5862a97bb 0x6642df807e97e7 0x9d400580e904be 0x1fe5db863705aa)) (q (w 0xb544d980d9027d 0xd4c52189830c16 0x1caa606cbf3008a 0x2a4c31b4c1988f2) (w 0x2fcc606877c9853 0x16541db4c679b62 0x1141a9813e98f3 0x1c9c24d84f09903))) (q (q (w 0x32365218d408937 0x32ae007800d02f1 0x200c406845704d5 0x702656c62b0bee) (w 0x33665748371130e 0xeda66dc5bf16b5 0x163c58f8d019626 0x343e315862d0c16)) (q (w 0x24468bc9571301 0x13cc6078477082a 0x264c1ec890d09e2 0x1e1c56c8697149a) (w 0x2460a6850b14ee 0x11dc20a809719d9 0x13c42798c0f08ba 0x29344c983d9121a)))))) (q (q (q (q (q (w 0x142c3c38ad90d2e 0x191c3394097829a 0x27ec2984ced821e 0x1b9447387350c3a) (w 0xc644e64d378dc6 0xa7437382811a8f 0x368e2dc88ce9acf 0x25a6d7c5b90f5d)) (q (w 0x1fb445d88971066 0xee45dd4097919a 0xd0419b87589777 0x245c24d8a769b7f) (w 0x2a54319449b949a 0x36fe6df83129b97 0x18dc2fb850511e5 0x2eb42784dcd8c66))) (q (q (w 0x1fe03f8372975b 0x2fc428d81710d3e 0x13ec1ba4dcf8362 0x31226e8c2750c6a) (w 0x9d45534ddb8212 0x97c6054aa783ba 0x37b616a8de58016 0x170c2e28b5b18cd)) (q (w 0x2ea6fac555034e 0x25dc13980471982 0x77c31b83750a0a 0x140c2058de484e7) (w 0x4dc4e18b5b12ee 0x2941398c6709ba 0x1c005817301c2 0x37d45e48ac705aa)))) (q (q (q (w 0x12642928dcf034e 0x9ce6978370826f 0x172c05d440b9a7e 0x3204316896f005a) (w 0x3c45ad8353008a 0x1a7c31a8bcd0c16 0x261c27d81731a5a 0x1264292837106e6)) (q (w 0x102c2df8d3f0aaa 0x14946e781a70b97 0xdca4b7c1370932 0x314a660c63709f6) (w 0x4244e04c539182 0x35045e685ae9a5b 0x4dc4b78cc08b5f 0x216209bc4990a4a))) (q (q (w 0x34fc071496f9bb6 0x162c6ff82249a5f 0xd4c5218d1909b6 0x155430082c50efa) (w 0x182c1b2827e9bcb 0x14926fac91d16e6 0x36b45bb4df78932 0x37fe27d8d3a96ef)) (q (w 0x13744bb4e059bea 0x318c708c69f17e6 0x19044448b771c0a 0x36ca09bc1371bee) (w 0xc8c3ce4e15853a 0x111c4804e178f66 0x16a412f4e19897a 0x151c48e850300e2))))) (q (q (q (q (w 0x5c431a83730c6e 0x203a70dcbf10a36 0x2bd23cdc86b0f36 0x376c4074e1d8646) (w 0x293270fc1f510d6 0x388e47e8e2193f6 0xedc712c5930ba5 0xb5447a86070882)) (q (w 0x18d43a88c570bee 0x13ec0b9836f12da 0x389e15384bd028a 0x38a631a85470a05) (w 0x11c715c44b0175 0x1940348e2912ee 0x38b61ba825f00e2 0x389e13983231c4e))) (q (q (w 0x1cc430c8c3f0a69 0x1a1c46a85f711ce 0x51427d81a10c6a 0x1fe404e8e2d0ff2) (w 0x12f40fa82731c4e 0x38b632b8c009c4f 0x38c60a28e2f8342 0x110c2868b910de9)) (q (w 0x1a5c4808a4d121a 0x170c7138e1e9c67 0x387e2aa85c50b72 0x25dc18487991b29) (w 0x23146608637054e 0x424343865310d6 0x1e66435880f0f36 0x373625e83231b99)))) (q (q (q (w 0x1ccc4738adf0c31 0x18cc28285f70a62 0x1e6425e8adf8c6e 0x1ff2713c1f51c3e) (w 0x6c40fa8e2712de 0x4dc4d28df71c36 0x1c42d487bc826f 0x2edc31b8a090a06)) (q (w 0x2fc428d81710c6a 0xaf45bb877c8b53 0x16e42e282730f7b 0x30724b7c3451386) (w 0x4fc6a18115049e 0xedc31680470b2a 0x3c41a289c316b6 0x13ec28b849106ea))) (q (q (w 0x16a431b86331982 0x2f2424c8345138a 0x30760df831097e3 0x2fc2660c009001a) (w 0x27142d481b112de 0x12642928137068a 0xb2c48e8c6092df 0x389e4b083730efa)) (q (w 0x74271ac341066e 0xc5415e877d1a9e 0x29dc3974e378626 0x34ec71b80f3022a) (w 0x27140a284fb02ea 0x38ac4bb4e3792c2 0x1c4714806500d2 0x247402285b904be))))))) (q (q (q (q (q (q (w 0xb2c15e8c611c4e 0x258471b837506e6 0x20f604e883c80cb 0x386c0d889a500c9) (w 0x38ae09b8df712de 0x388a71bc0f31891 0x37fc3ac4e39897a 0xcdc71dc9611c4e)) (q (w 0x37dc71581310682 0x389a098c13712de 0x12544d9413783ae 0x1744215844c92df) (w 0xbf41434df795e2 0x1b9c359890d139a 0xf5413842fd853a 0x38f61e784b29c57))) (q (q (w 0x149271fc6f317d5 0xbf45ec4dcf9b9e 0x296c3d64bd9888e 0xdd411a828903de) (w 0x195c35981a1028a 0x2b6460086970882 0x8641c34e4197b2 0xa1414382e304ce)) (q (w 0x1b9c35989cd0726 0x111c14e85330e72 0x390e43088150f3a 0xe1a720ce4103e9) (w 0xa1418d8e4584ce 0x1acc4e68a010726 0xa7429987390dce 0x1fcc4028795088e)))) (q (q (q (w 0x31141ae8e431c82 0x2de46314e4183ea 0x5142008df5111a 0x243437e81a10876) (w 0x111c29987390e62 0x39043fe88850f42 0x39060fa8c451b62 0x22fc45584e705c1)) (q (w 0x1c6c1d486ed0a92 0x11f41ea84cf0e3a 0x10f429a83a3082e 0x1c1439c87650876) (w 0xdd21d4c44705fa 0x31e44a0407f80fe 0x9cc5e685bf06a6 0x1fc5ee8d3f06e2))) (q (q (w 0x141431a86370c16 0x36c40d8817b1c82 0x373c26c852317e6 0x161c1728cfc8ddb) (w 0x7bc3d68e030efa 0xb6c16f86bd03ca 0xa640a2838706e6 0xe541c881a1052a)) (q (w 0x1a5c373890d0d9a 0x1e5c3d487b30646 0x5ec1ae8e4317b2 0x111c40942e592c2) (w 0x7d417288910f42 0x1e541c486c085cb 0xb943fe87f9101e 0x7d470d8525188a))))) (q (q (q (q (w 0xe26455872a85cb 0xe242008db31b45 0xe8c20b847d07aa 0x1ce421d843d0a6a) (w 0x111c14e82fd0e0a 0x1c0c293843a8e37 0x100448b871d9c46 0x1ecc3d383231b5e)) (q (w 0x1c6e28286370e36 0x1d9638285b91b09 0xa14197832b1c89 0x1b9c35989cd0726) (w 0x111c14e876517bb 0x20543ce885f10d6 0x141431b871b10c2 0x6842758cbc8e37))) (q (q (w 0x1e842238697121a 0x1e5238dc71b110a 0x1ff43fc880f1c2a 0x5ec70d82e50e36) (w 0x7d41ae81b1188a 0x94463142e58dda 0x22342dc8b790b62 0x4fa376c3f90802)) (q (w 0x63c58f83530096 0x3cc6fa807f18c6 0x24340d081a3028a 0x256c376843b0e0a) (w 0x23c5f981b10ffa 0x1e8426c8523088e 0x269432088891106 0x1fe0fa813105ca)))) (q (q (q (w 0x20920c7c65b0dbd 0x22847088b771c0a 0x34464042e58a4a 0xdcc0bc8bcd0226) (w 0x148c633898706e2 0x1482068c4d917e6 0x182c32dc5d10892 0x1bb669d8b730b8a)) (q (w 0x142c38dce0d181d 0xed437680d092b7 0x32ac1bb40d18a46 0x34417246ed979a) (w 0x383c69d4c67834e 0x63c1ca4c798b8a 0x11fc2ad81e2831f 0x280c47385d70b42))) (q (q (w 0x302c342868705aa 0x101412f81a10fea 0x255c3b680530292 0x276432586510dd2) (w 0xa9c52b810501fe 0x78e0fa809d04e6 0x35242adc4431c11 0x68454185330a62)) (q (w 0x1b7c37288d50e6a 0x78c1c183910b43 0x9cc1538a57020a 0x21742da85b9114a) (w 0xa5444f88931046 0x8540fa809d031e 0x383c31b46e9904a 0x1d2426486948feb)))))) (q (q (q (q (q (w 0x17dc1c88de311d2 0x78c15386350706 0x9cc282850f0a1a 0x16d42dc86e9114a) (w 0x31e441282150fea 0x227c449882310ba 0x2740c782951142 0x97c1ba41e383ea)) (q (w 0x18d44ab84fb00a6 0x9cc15382ef14ae 0xb6c3fa864b0b72 0x63c14a81e30532) (w 0x228444f889318f2 0x7d404e885d1046 0x143c28686f483c7 0x14cc2ad85308dd3))) (q (q (w 0x20040f187e48ab7 0x220c45489730a4a 0x124432d41e3934a 0x196e5b985c51a76) (w 0x1c0c25a8c930965 0x3004711844f01e6 0xa9c2008a5114ae 0x7d404e82730fda)) (q (w 0x23a619185230fce 0x18dc319844913e1 0x30024f8c5b91b6e 0x1fb447484010e3a) (w 0x1f9c191865b13e2 0x7d404e85230fe2 0x298c4f888ce8e3b 0x142c60786851326)))) (q (q (q (w 0x5e2474c09d116a 0x302e12f83751816 0x168432583830721 0x186c4788c0e9903) (w 0x23c62a7854b1156 0x225a640c6431901 0x324e1d2889514a2 0x6dc14486c70d79)) (q (w 0x132469346c78372 0x14143748635088a 0x324a640cc810c9e 0x1b1c64088950a16) (w 0x414605805311e2 0x9cc1538a5701fe 0x63c14a829913e2 0x27438e88e90646))) (q (q (w 0x1c76291865b03ea 0x264c53189f110cd 0x1f742858c0f0d0a 0x148c04e871d10be) (w 0xe0c328471d83ea 0x110c1c886f511d3 0xa6437384c50992 0x1a5c7118813052a)) (q (w 0x1f54191850b1b66 0x1ffc402880f1006 0x148c38e87f90fe6 0x244442471d83ea) (w 0x220442c87e10ffa 0x269438e8887103a 0x203a048c1f50a46 0x78a38ec7f91c3a))))) (q (q (q (q (w 0x1fc0d38c670122 0x16a4292407f8262 0x23c61a289c50362 0x23c426c8d0f0361) (w 0x23c603f83451386 0x12ca4f8c13105c9 0x2d9c605c56b08e6 0x25bc09f803f0422)) (q (w 0xb2c31583150456 0x34c426c81191282 0x23c40d389f10a46 0x23c603f8345138a) (w 0xc524f8ce1b0a49 0x27c40d84c139826 0x2a0c2ad49f191e2 0xcbc14086510e72))) (q (q (w 0xe0c1c2818f0632 0x8c1434281813a 0x235c36f85a111de 0xa0604e82810726) (w 0x131426484430de5 0xe0c5f58a4d1026 0x7d4411889f1126 0x110c1958e3e8ab7)) (q (w 0x204c57a84c50992 0x208c44f8893149a 0x224c140855b03ea 0x69c3f28823113e) (w 0x1ba22adc1f51002 0x235432887311506 0x5fc0c781a1065e 0x168604e8383070a)))) (q (q (q (w 0x524011864f0dd1 0x6841438a83018e 0x1b9446a88ef0e6a 0x16841c988d70dbe) (w 0x1cc454145a1813a 0x2fac0d086f311aa 0x143c04e838302fe 0x38dc09f4c678a1a)) (q (w 0x25bc022834113ee 0x2a5413988250596 0x7d431b86350b72 0x20042ad850518f2) (w 0x22a44f881a70a4a 0x4c403f88a11106 0xa222adc8f1134a 0x28d4498823503ca))) (q (q (w 0x9c2498c2cb122a 0x14d41ea84170a0e 0x1ce421e843b0a66 0x22d42238d670e0a) (w 0x226c46187b3101e 0x63c18c8a3e84e3 0x24c608c893093e3 0x15e419585fb0c35)) (q (w 0x110c37a85d30ca2 0x1dc426284c90882 0x1ec447d8a4d1026 0xa643d187970f52) (w 0x24c44f88295053a 0xf3a2fdc1f5188a 0xeb407680371606 0x151c4fb86130966)))))))) (q (q (q (q (q (q (q (w 0x4646988315057a 0xcdc2e2875893e3 0x18dc31a89f10682 0x46449885fb0a0a) (w 0x17ee0fa8961188a 0x1a5c498c29d17b9 0x1fcc402879513e3 0x5ec622835d0bf6)) (q (w 0x1fc091827103ea 0x6c429188f1134a 0x4c40fa855b188a 0x9c669f8dbe8263) (w 0x245c2fdc3b915b9 0x18d413885470966 0x14d428284b50c6e 0x1e8422388ff0a66))) (q (q (w 0x7d462281311112 0x156c08c88f1134a 0x368c2e8413180fe 0x298c29984410a8f) (w 0x1a1446a89930e62 0x22d43f8850b181e 0x211247fc1f5013a 0xd0418a8d890456)) (q (w 0xed432d8dbf1a86 0x8d40118288947f 0x31c0ae83750c9e 0x110c0d086f5028a) (w 0x1acc48684c50992 0x1a5c52688131382 0x2743f187e90fae 0x28fe51f809d159a)))) (q (q (q (w 0xedc1e784890965 0x174c269844b027e 0x2a2c18a8d590456 0x36fc6a180450682) (w 0x28fc2828d3b1626 0x23fc2918119076a 0x36fa47fc1f50a46 0xed408c82cb0cb6)) (q (w 0x26f418a4a3f8a46 0x350c6df49bd8682 0x2b760ee8d3c952b 0x204c22089bd152a) (w 0x200c3ea850b147e 0x26941da88ff101e 0x156c08c852311e2 0x1fe09881a700fe))) (q (q (w 0x126a098c1091445 0x22c4e0449b82be 0x3114696455b8212 0x23c45f78ac291e3) (w 0x104478c641188a 0xa14134828691ff 0x1b9c35983791402 0x1a5c3c189010cd6)) (q (w 0x111c134c29d122e 0x1fe43f988050f2a 0x23fc3fd8123188a 0x23fe320807f03ea) (w 0x21e437485831541 0x79c0f783190ca2 0x21bc40c89bb11c6 0x2d9443c41e790ea))))) (q (q (q (q (w 0x366c37481ef0a66 0x79c14c838d0ca2 0x21bc40c8383070a 0x194c08483bb10ea) (w 0x2e5c46a87310d0e 0x12dc54741e7813a 0x194437485310a66 0xe4414a82990636)) (q (w 0x1b7c39881e711ae 0x4245cb83bb11aa 0x21bc43a87df013a 0x79e42b87fb1032) (w 0x376c4ddc25d01c5 0x2740a58e2e9447 0x79c51187f90fba 0x23fc32081a703ea))) (q (q (w 0x376a51fc07f0082 0x19443744a8f934a 0xcbc19582951543 0x1cc41c883930a62) (w 0x24ec0d088d50dbe 0x1f7404e837d0296 0x216c42b886b12f6 0x1045478861102a)) (q (w 0xdf470e4a8f934a 0x1f5440787f90ff6 0x269447f81a7151e 0x23fe03f81f5147e) (w 0x7d442c855b0ff9 0x28fe11e89d48ab7 0xc2414482970536 0x160c2ba81e51b52)))) (q (q (q (w 0x10f444583b90782 0x194c32a870119ee 0x4245cb86870d12 0x111c440881d110e) (w 0x2fcc6314297811e 0x2dcc2178dad16b6 0x2a3e44486350c66 0x156c4d282970ff9)) (q (w 0x216402081f50f42 0xa5e03f88ff10da 0x21642adc10913d5 0x17145b74b038ffa) (w 0x10f46318c6b17bb 0x2ddc25a852b17e6 0x87c51f4c819112 0x366c184828904ca))) (q (q (w 0x160c2ba81e51b52 0x25ac1dc83c118d6 0x2c0c4d28c4f1902 0x1a2432986550e02) (w 0x52c0848aa90d0e 0xa5c0d387e10ffa 0x2074440885910da 0x1040fa88ff110e)) (q (w 0x3cc609421f80fe 0xd1414bc9c10d2e 0x1e7c14e87fb0116 0xf0603f81f5043e) (w 0x208471984b70de9 0x52422284430cae 0x20644208ac3122e 0x1fec04e887510de)))))) (q (q (q (q (q (w 0x1114374482183ea 0x1cd45c88aed0a62 0x86419948ff8cae 0xe541438383070a) (w 0xcce35886e50726 0xf040d388210fbd 0x35aa1e0c07f0082 0x270c316862b0b1e)) (q (w 0x270c3784a3f868a 0x2c0e1538a988de3 0x33f2609ccfb16dd 0x146c51f84dd178a) (w 0x2f1610f85250362 0x52c0f289e10fd9 0x11040d083151b6e 0x2b0c32b86b301e6))) (q (q (w 0x7d448b86971382 0x2f140d3809d068a 0x87c03f804103ea 0x33d43ea43c18782) (w 0xf044dd4bc5834e 0x1a2e0a5868a8783 0x23f4640c319052d 0x1d6e486875a9957)) (q (w 0x5ec57689310e71 0x20643cf81b1088e 0x14c2498c09d10ea 0xc5437480f311f2) (w 0xc6419781e50ca2 0xe541438383070a 0x1bf46ad4cbd8726 0x15fc39885d3077e)))) (q (q (q (w 0x187c29887490af2 0xe0c1c68c670d1e 0x27447f87791276 0x1de614c8295097a) (w 0x1ba4298875b0e71 0xe441958beb0ca2 0x32f414a82990ef2 0x1f7c47f86e50d62)) (q (w 0x27449d8931034e 0x20644378875097a 0x2b0a3adc04110fe 0x319e3d98931888e) (w 0x17dc63384bd1955 0x319e28d8c450c6a 0x2f8a655c38d1c45 0xcac65ec1a10ede))) (q (q (w 0x1a5c57a8107121a 0x33ee6558cf59892 0x1e5c3d487b3097a 0x3114633829d0f46) (w 0x1d6c29280410362 0x1fc0fa821f0782 0x6841b189ee8f47 0x1e0c04e89ef9c5a)) (q (w 0xe3471c87f098cf 0xb741b44d0f86fa 0x1b7c693c3910d9e 0x68434288d50da6) (w 0x33d2696c7f10296 0x52c3f187e90fae 0x1f8e34b890d0342 0x35262a7854b0c31))))) (q (q (q (q (w 0x343c04e87e31a59 0x69c63382950532 0x7d4091875b0f46 0x87c17b807f0082) (w 0x1b7c6a3475b8782 0x1e523d1c8fb052e 0xf043ad880f1c32 0x1fec5e2807f0082)) (q (w 0xe423f1c07f0eb6 0x111436f86e9176a 0x12f448088fb149a 0x1fcc3ff880506fa) (w 0x1e540d387d5101e 0x1f8c14a829d0532 0x1fc02081f50ff6 0x18b21e0c75b0782))) (q (q (w 0xc445748133170e 0xf023adc3450626 0x24c43d043c18c82 0x24c66ce89828fc7) (w 0x1f8c0d3868b0fc1 0x21b402081f5189e 0xf043fe807f0782 0x33f42e18c3a8fc7)) (q (w 0x146c51f84dd16b6 0x1f8c4d288890362 0x28fe29283c1043e 0x8fc44685b90fe9) (w 0x68434286d306da 0x28fc0d387e10296 0x22240fa8c4f0a4a 0x1d6c153807f10da)))) (q (q (q (w 0x87c3f189a50782 0x36dc5788c1a843f 0x1ff23adc5b90b62 0xea210fc3c1043e) (w 0xea65ec8505176e 0xf0630a86410246 0xa1c25985fb0d61 0xc4c31581e5198e)) (q (w 0x215c08c8345062a 0x148c24c84d90782 0x21fa1e0c447053a 0x21d43cf83c113e2) (w 0x6c40bd8c451032 0x19041d443c18c82 0x1d9417c43a98c2a 0x243443382350e02))) (q (q (w 0xc946c88d8b0d12 0xa7422383a910be 0x38b419242f98246 0xbe42fdc7a70753) (w 0xbe662285230932 0x8ac25980371881 0x25043158315198e 0xbe408c83451a62)) (q (w 0xe2217cc1f509b2 0x2bb420b8765898a 0x1c1439c843b1506 0x217c44a8bd905fa) (w 0x1f8e2238641116a 0x1cc10d865f0cc9 0x2ac14385330846 0x19a432a8731015a))))))) (q (q (q (q (q (q (w 0x1a2446a823d046e 0x57c1928d8b14ca 0x190414e84470fc6 0x1ce62285230bf6) (w 0x2b60f283190629 0x195436f8287139a 0x1d9210dc68911aa 0x2a0c2998aed0846)) (q (w 0x19a439882378156 0x111c320868911aa 0x1cd411b423d912a 0x225422386410cd6) (w 0xe4c1b18284846f 0x68411b86e50d62 0xa7432088b5047a 0x8dc10d8324846f))) (q (q (w 0xe5210dc641053a 0x17ea056c287015a 0xbe403981190436 0x311429181230782) (w 0x6c40bd807f03ea 0x11046db4073843e 0x298c299887b0437 0x1a1446a89930e62)) (q (w 0x1f7c04e8c89181e 0x35ba11bc64110e6 0xf3a11ec09d1c5a 0x8f411b42f98ad6) (w 0x87c291807f03ea 0x9a2039c073034e 0x190440287f30246 0x24a417c423d888e)))) (q (q (q (w 0x331c16b84b3000e 0x18ac69889830456 0x4641a283151282 0x13645f9823d0ff2) (w 0x2b211ec7fb03ea 0x1a2446a86550dbe 0x1cd432e801a84d3 0x1ac4347866b0e06)) (q (w 0x2b4171832f06f6 0xa7432089cd0726 0x36cc3fc81190f16 0x311414e823d101e) (w 0x20143f981230f2a 0x1cc3fd81f50c82 0x34c2056c21f00fe 0x8f657a83191606))) (q (q (w 0x35f41be89bb0e3a 0x190405681a70faa 0x1fc03987fb1006 0x318a039c21f0a46) (w 0x13645f98b791c06 0x10044468917134a 0x1e840d884470876 0x2b629188851112)) (q (w 0x142c53184511119 0x1c0405681a70fc2 0x1a1434486571326 0x1ff462788851242) (w 0x148c039888910da 0x1ce03f81f5043e 0x14c203fc5830c59 0x2b64bd8867165e))))) (q (q (q (q (w 0x87e25e83231c45 0x2f3217cc3191c45 0x1df21e0c3711a7e 0x15ae4b083c1154e) (w 0x2b422fdc34b1a81 0x2c3c2b585af04a2 0x18dc5db856a8b5f 0x2c2c315465f8d3e)) (q (w 0x2ebc5f985ae8ccb 0x24742e845af92c2 0x264c20a84f28cd3 0x1d96284878715b2) (w 0x16a23f1cbe50341 0x1860b8851b00c2 0x65a494c16d1ba5 0x1c0bc49cd80f2))) (q (q (w 0x123c4d949f1800a 0xdca247c1410272 0x1df43764a3f9a86 0x10f47158aec8ddb) (w 0x21ac09887b29617 0xc8c62641318c82 0x7942c88232961f 0x2ed45138288976b)) (q (w 0x1a1c34486530caa 0x386a513c109172e 0x186292807300c2 0x14ca5dac4fb0cbd) (w 0x1e745f780ab0302 0x28bc33587350fba 0x190414289090d62 0x19a43be466b813a)))) (q (q (q (w 0x145c0f9895d089a 0x1e74517865f0a0a 0xa9c11a866b053a 0x7d4320837306ea) (w 0x3c6c641f39386 0x2ed40f946698012 0xb542dc840a83e7 0x13ec0b98bb70c6e)) (q (w 0xfcc67e440b83b2 0x1e742c88a270c5a 0x8d43354909853a 0x19ae1b98375054e) (w 0x2740f9840b1212 0x31343ce41f383ea 0xdcc0c782a7053a 0xc641a98bb50c82))) (q (q (w 0x7ce0fa809d03e6 0x1ce4287850d1615 0x111c17e8bd90e0a 0x227c3d2885d0fca) (w 0x190409181f31126 0x18429281f5013a 0xb542e541f38c2a 0x5cc27d8bb70c6e)) (q (w 0x1842928bb503b2 0xabc3be42fd83e6 0x144c708840b86e6 0x8ca286c9c30cbe) (w 0x1ac414481e512aa 0x1f7460684b511fe 0x289c430881510b6 0x19040ec81d7008a)))))) (q (q (q (q (q (w 0xdd411a8373013a 0x14940fa82fd0a1a 0x102a17ec1f300c2 0x3134431865f0a26) (w 0x2ed404e8373054e 0xbf418c834b06a6 0xb940f9852503ea 0xb96177877c83e7)) (q (w 0x18d42dc8d3b04e6 0x4c217ec9670c6e 0x2a82098c6410ce2 0xa9c58788c31076) (w 0x16e40eb821504e6 0xe0c1c2863705fa 0x4241dd898f0262 0x1b7c343871109f6))) (q (q (w 0x1cc43208a9f14de 0x2740a281a111aa 0x25ec53242fd83ea 0x149432082fd0f3a) (w 0x37343cc42fd828a 0xeee32081f51c3e 0x2bb42208e1f0ba1 0x1cc417e83bb12f6)) (q (w 0x19040a281a111aa 0x18429281f5013a 0x1de43d942fd83e6 0x2a7c14e87970f52) (w 0x1cc44c786d10262 0x235438886550dbe 0x4245cb86870d12 0x4c60fa809d0c82)))) (q (q (q (w 0x4c43ce829d0cd5 0x387c56f413183ea 0x4c41dd897b10d6 0x184292864105fa) (w 0x1840f981e303e6 0x1cb414e83328263 0x6d63ae8011036a 0x2ba418a802b091d)) (q (w 0x195c0da41e3822a 0x19040a281750342 0x4414e87a2836b 0x1ef44e286411936) (w 0x270c0fa883d013a 0x27409181b5068a 0x185417b852503ea 0x4c41a281e3138a))) (q (q (w 0x1ef20dac07300c2 0x20f44e18bf1123a 0x6d471881f5068a 0x4c429281f5013a) (w 0x12f45328010836b 0x19040f1875f00ca 0x460b98175028a 0x18dc71d830d0781)) (q (w 0x259c0088341066e 0x4e2008c07309f6 0x26cc02587390d1a 0x1414289897714de) (w 0x16e412f80711c52 0xdd4713896118c2 0x4dc165809d0c82 0x1940fa883d057a))))) (q (q (q (q (w 0x6d40088e350c82 0x4c4030852500e6 0x326c5bb88248023 0x252c0ba883d057a) (w 0x22841a289c503c6 0x2a2c69d8a948097 0x5d40b9894b022a 0xa02032c8a109f6)) (q (w 0xdd20dac6410b42 0x326c4128045139e 0x78c41e894b057a 0xa743d28065138a) (w 0x1f9402588a9036a 0x12e449889f1046 0x22840258c7907a1 0x149403081310022))) (q (q (w 0x1cda008c1f500e6 0x3c6a0800d1ae2 0x33a4315404b8012 0x1866788b5b008e) (w 0x1834030851f0c69 0x2409040618696 0xedc02385950282 0x2d6c316862b0c16)) (q (w 0x4c62c7862c80cb 0x38c20dac5910c59 0x65a0f9c1f5013a 0x259c030806500f6) (w 0x196292851b139a 0x11403d8b5b0285 0x194074800f0326 0x146c4e6896700c2)))) (q (q (q (w 0xac439d40658a4a 0x240848a57131a 0x3504007877d001a 0xc641a9881b17da) (w 0x1840f989cd00ca 0x149428d896711e2 0x1040fa8073013a 0x37448f40658022)) (q (w 0x16543be8aa2832f 0x7ce1a289c30476 0xa0628a80ed0325 0x50217ec0eb0271) (w 0x8ec1fa8aa3061e 0x18b4315860b076e 0xcce1a289c316b6 0x33521ddc51f16c5))) (q (q (w 0x75c1dd86f10666 0x2e221e0c34503ba 0x2fcc316862b03e6 0x7ce1a289c316b6) (w 0x18b44c1822b19a9 0x102e0758cdc87a3 0x33540068009037d 0x123e4e1898307a2)) (q (w 0x3462286c77d1981 0xc4c18a82d70456 0x74403b8193025e 0x270c247850d1516) (w 0x4e203bc51f068a 0x44400783150452 0xbf203bc07701d2 0x2a2c18a80090056))))))))) (q (q (q (q (q (q (q (q (w 0x70c60e412f822a 0x123e0b7816b05fb 0x1de1a289c300ed 0x123c03b80610815) (w 0x270c1e081f3025e 0x1494030c51b068a 0x196008807300ca 0x79c511868b0fb9)) (q (w 0x10432081f5013a 0x335203bc0650022 0x2bc45b7884f0422 0x270c0ee81d70b8a) (w 0x7cc28b8b12825f 0x1494097c345025e 0x19403b834503c6 0x215a032c01100e6))) (q (q (w 0x312203bc6411bb6 0xf0608481e78c82 0x1cd435989230159 0x2743208c010d2e) (w 0x2743208cfa815b 0x216c4bd886b015a 0x1dc1e08861102a 0xe5203bc04103ea)) (q (w 0x18d2056c6411a6e 0x278c46743c185ca 0x190464080ac8817 0x26f2247c4bd013a) (w 0x110440d890d1726 0x187447a85c50ef6 0x146c16d82e90c6e 0x1de41c687df070e)))) (q (q (q (w 0x21d443788190c82 0xa6414a84bd013a 0xc54387864c8a2b 0x68c07981070202) (w 0x1656359890d0342 0x1bcc2bc84810c31 0x2bb422084430ba6 0x165439c877b0a62)) (q (w 0x12f418c832b17d6 0x1656320809d1276 0x1cd430f8c3f15d9 0xe4437186e511ce) (w 0x12f424785150b2a 0x2064437887510fe 0x1904633448f8c82 0x278c17a451583ea))) (q (q (w 0xde45f187f51b46 0x230c462889b0c82 0x1df22cac1f51076 0x174418982db0b8a) (w 0x110418c86cf137a 0x31245618af501e6 0xbdc32081230b2a 0xa6414a809d118a)) (q (w 0x7d4247851503ea 0x168632089ee8b2b 0x172e25e86411955 0x33d41d083a3087d) (w 0x352415383670372 0x19643b883190626 0x23ec57a80f30e06 0x19046248c010d2e))))) (q (q (q (q (w 0x14542e5809d097a 0x1dc292848f0b2a 0x7d4008804100ca 0x195c35989128023) (w 0x2743208c010d2e 0x10ea03bc1f500cb 0x7bc02f88af16ca 0x8d40bd82891432)) (q (w 0x22541ae837501a2 0x6840a2852310be 0x1c0c35980ff020a 0x300434b89c10cae) (w 0x148c320885f0f4e 0x3460fa809d0022 0x24742c88bf30095 0x12e6d885d10ba6))) (q (q (w 0x2b64247c4eb0875 0x12e0a2804a8a2b 0x12c0f7885b19d9 0x8d414481b70046) (w 0x136424c812306ea 0x56428a8441028a 0x1c0c35981a102ba 0x300434b89c10cae)) (q (w 0x3440fa809d0c82 0x7d40088077053a 0x125460582108097 0x4f4115802b0596) (w 0x27144a0862b0282 0x4641a283150626 0x148c03984d90096 0x195c3f1404b8022)))) (q (q (q (w 0x3460f38c01020a 0x365424ac5870ba5 0x68428a83030882 0x1a5c32b87030d9a) (w 0x21ac04e86411802 0xc6c68f8af505be 0x380c0688beb05b6 0x19414e87b30122)) (q (w 0x230c462889b0c82 0x27429188b51076 0x12c43581f50022 0x174448e8d4280cb) (w 0x5142208373137a 0x195c38181a10a2a 0x22d446286411802 0x19404e85230232))) (q (q (w 0x12e02581f50022 0x196a032c02319d9 0xd045bd45959c06 0x274320818e8b97) (w 0x327c0c2418f8646 0x7bc50c88af00a6 0x1654048828902f6 0x6840a28375046a)) (q (w 0x3fc08286570d66 0x19040f38c010d2e 0x22b40fa809d06ba 0x1e9c291885f112a) (w 0x148c42f818f053a 0x44025861503ea 0x153c1748386830b 0x1b1c52f86410c36)))))) (q (q (q (q (q (w 0x14541b98441054e 0x1dc460781a1028a 0x300447d86570e06 0x63e04e835d0c82) (w 0x63a0f3cc3f0c35 0x1dc14a8299071a 0x63e02581f5030a 0x1dc40d081e70a29)) (q (w 0x300447d891b0e06 0xe1c0f3c2e90c82 0xd74048817b0cbf 0xa6414a809d0c2a) (w 0x1e7440a8861071a 0x61403b829d031e 0x1de0fa804b0022 0x43a048c6411c39))) (q (q (w 0x564032410f8ce6 0x23bc0d0828702ba 0xe4c46b86df11aa 0x8d4357828880cb) (w 0x5145f283750046 0x2fac71681a10346 0x2bd404e86410656 0x205442d806510c2)) (q (w 0x2440918641013a 0x1264025818500ee 0x389a03bc1f50022 0xa240f283150682) (w 0xdd41b98235057a 0x195c35981a1028a 0x2743208c010d2e 0x1dc0fa81190c2a)))) (q (q (q (w 0x36fa025c0110096 0x41465e40778596 0x300462485a10cae 0x2461bc809d0c82) (w 0x209c455887303ea 0x7d417d8523112a 0x209c45588730c82 0x148c42f8523112a)) (q (w 0xac62084b2830b 0xc540a08cc70456 0xd144a08d310c56 0x13640c28119031f) (w 0x21ea0c2c523116a 0x293423b8a511b6e 0x11144ab89810a0e 0x215c0ae84410886))) (q (q (w 0x145440c886f10ea 0x195c38183250342 0x2743208c011892 0x1cc008804b030a) (w 0x255c5f142fb83ea 0x21d442b815d0636 0xc940d0881910de 0x31243c18af50cae)) (q (w 0x145604e86411802 0x63e08c84d9031d 0x19ae19b82c11a61 0x347c19b80eb0279) (w 0x134a338c8c50b96 0x1fc4701867117d2 0x349c462811906fa 0xa5414e82990f66))))) (q (q (q (q (w 0x235413486d30dbe 0x57c192809d0d0a 0xbdc08c818f10fe 0x1cc091818505f6) (w 0x12c008864103ea 0xc8c0488af4830b 0x22ac413889510be 0x246291864110e6)) (q (w 0x36cc06881e717d5 0x21bc43a88570646 0xea404e86411032 0x7d404885150122) (w 0x6841b182f48123 0x30042d0865717c6 0x22ac1bc809d0c82 0x3462918895104e))) (q (q (w 0x10fc21e84150811 0x1dbc0ad823f004a 0x2f8c0d086fb05ea 0x1e0c19586570e06) (w 0x190457a8c491802 0x209c44a80d1013a 0x34629188731156 0x27434b8b53052d)) (q (w 0x206432f41e78c82 0xa6414a809d10ea 0x5ec0f381f5071a 0x2440688523046e) (w 0x61406883a903ea 0x79e0fa80110096 0xa2421f8401048d 0x190c0f286a1004a)))) (q (q (q (w 0x5740ac831517c6 0xc6419587030d66 0x312460086971082 0x21bc40c864115ea) (w 0x7d414a809d10ea 0x2064437809d00ca 0xbdc24c86410246 0x7d404880d10232)) (q (w 0x57c320823c80cb 0x7d406881e700ca 0x4402581850122 0xaf419b8aa28023) (w 0x274c184404b83b2 0x24622b8bac80cb 0x8fc5078bc10511 0x134a068c6970d66))) (q (q (w 0x14dc63941858892 0xc540158b8683cf 0x6144de42378282 0x2920c2c1190b96) (w 0x2f448e802902da 0x29603c85d10182 0x9442e084110b61 0x15c211ec5230776)) (q (w 0x2762123c22f044e 0x40e18f831b0206 0x40a134cb590951 0xa9c18483030216) (w 0x1b34618823506e2 0x19f40b241038d2e 0x34ba085c0cf0c92 0x5cc5db863705aa))))))) (q (q (q (q (q (q (w 0x3412f416589f6 0x18045638dd11b5a 0x31a214bc9611c22 0xa5c29f82d5000e) (w 0x38440b2837306ea 0x20240f2880312c2 0x36cc407429783de 0x1904081829705eb)) (q (w 0x202c40287ff1002 0x12f419180ac852f 0x2d1407140ad901e 0xa5c0568e1102ca) (w 0x1fe44b088011006 0x169c6f2837082cb 0xa5e5638c430b82 0xbee5e48cdb17e5))) (q (q (w 0x59600881650fed 0xd8e0f2853f1879 0x2edc2178b5b1571 0x20241b18601158e) (w 0x2584405810303de 0x15d2081c8050ffe 0x16bc2c584b51776 0x2f340f281ef1012)) (q (w 0x2b4411a82511862 0xbec40689170e2a 0x13944b08103052e 0x190440080ad1002) (w 0x40e61a8c60815b 0x59400880ad0fed 0x2942056c0110ff2 0x16d4282859d1062)))) (q (q (q (w 0x10043008ac7176e 0x2d6c5f98c8c82cb 0x2b1c62185c10b7e 0x2b43fd42978c02) (w 0x17dc58b40ad8022 0x32b422b8b5b0bc6 0x203415389611006 0xd144e28cd90596)) (q (w 0xd8c70280e286c7 0x258432087890ec6 0x34fc61443a99002 0x102632082cb04e6) (w 0xa9c28282710c6d 0x115c4b0809109e2 0x10560f28c308123 0xdd471a8235062a))) (q (q (w 0x2ee40798091028a 0x1d8c48b87270e2a 0xe1455040918f12 0x2934541832b065e) (w 0x386c3ea8e230f06 0x23ec39880911006 0x203c25e8409101a 0x1fcc40086410752)) (q (w 0xd8a048c8050ffe 0x1cba1b1c7890ec6 0xd8c2d481e31bb2 0xd8e4008345138a) (w 0x36fc08a81110e5d 0x24546cf82cb04b6 0x10266e58c608753 0x16861d485158b72))))) (q (q (q (q (w 0x2584320809106c6 0x1de6cf80768123 0x1cc00880910fed 0x24600880ad0ff6) (w 0x20d462b8caf1a35 0x20c6228809175e 0x8d4618828503de 0x5945f9853f15a2)) (q (w 0x1acc3fc880709b2 0x202c31d89fd0d2e 0x190417a85231006 0x364a056c7f90ff6) (w 0x16bc5688809046a 0x201c26c829705f6 0x111429641658ff2 0x13cc1fd84f085eb))) (q (q (w 0xd8e3208db285f7 0x1fe40568165101e 0x315a056c7fb0c82 0x25bc11483330776) (w 0x4f46988141062a 0x13641a28bf30c56 0x8d420a41658232 0x1d62114c915146a)) (q (w 0x26b469e880914fe 0x16d4138859d057a 0x27f4114853f0812 0x202c40386410c76) (w 0x1fec405840102ca 0x8a608c85231006 0x8a41d481650a29 0x2443fd8807015a)))) (q (q (q (w 0x24603980110fee 0x19044dd821f101d 0x6d2056c7f91002 0x1814315416586a6) (w 0x4405641b58696 0x87e0f78d08815b 0x268a114c3bf0ac9 0x26b41ba85e502ea)) (q (w 0x1e2440489cf0ec6 0x2a2c0228a7f0e5e 0xb246a1880d0a7e 0x201c13982a70596) (w 0x1e544dd825d0b42 0xa7440087fb100e 0x443fb8641015a 0x2022056c09100e6))) (q (q (w 0x7bc2d2843f03ce 0xc0c0f2827b04fa 0x18ec38186cd13fa 0x100415389170d2e) (w 0xc8c228880b04e6 0x1fe44dd8595101e 0xa743ca88070c82 0x2a520f3c5231006)) (q (w 0x79c08c818504ba 0x2b43fd88070f2a 0x443fb8091053a 0x164326409180e6) (w 0x2b658d819280b3 0x34004800f0eb9 0x9c611f8d2483cf 0x17dc2208a5f0c31)))))) (q (q (q (q (q (w 0x331428286351af2 0x12f432088fb0ee2 0x10400889bb101e 0x24d2199c09106ba) (w 0xea62f685ef01c2 0xfee2f6853d0bdd 0x2bc42488b1f0a41 0x202a204c6330c6e)) (q (w 0x10242da85b90852 0x201c14e879517d2 0x131430c44099006 0x1c345638461101e) (w 0x193c4d685390aba 0x13cc4e480cf1012 0x17dc2828b1f14a2 0x79431986370a6e))) (q (q (w 0x25404d85b50b4a 0x249421484011862 0x1fcc1ae880b047e 0x245c39388070ffe) (w 0x23ec3b886970d66 0x380204ac63b13fa 0x1f5404a88070b72 0x27f424c84091c0e)) (q (w 0x190429188030c76 0x24400887f70666 0x2462c182688023 0x8d42da8b3706e1) (w 0x14dc29f85a50b3a 0x26e3008a8e812b 0x7bc11f8c4f0511 0xa22134c6970d66)))) (q (q (q (w 0x313c6cc89df0b36 0x245c38181ef0ffa 0x18ec3a186970d66 0x2c741e48c628667) (w 0x167429c888f167a 0x174c2da85c30b8a 0x100421d84410ba2 0x220c2918c4f110a)) (q (w 0x245c38188890666 0x9a4436863b13fa 0x1b2a134c88d1086 0x17b4184844f1a9a) (w 0xcce4c68601054e 0x9a6445854304d1 0xf263fe8c4f1521 0x222c4f685371859))) (q (q (w 0x313c204c289046a 0x1a5c31d86b30e86 0x105642c888b03de 0x1acc38087430791) (w 0x9a21e4c7170e26 0x4442c8843082a 0x5943408c6284d3 0x222429284d917e6)) (q (w 0x1d1c4868b96882b 0xccc447853913be 0x148c4418c6b0212 0x7bc3fe8c4f082a) (w 0x150c44689a51116 0xa5c2a2433390b2 0x16e444484e515c6 0x311c4cc8b96852f))))) (q (q (q (q (w 0x4241e484a30a56 0x2214291888318d6 0x222c3fe8c4f052e 0x9a419989a510b2) (w 0x220a134c0111086 0x148c42c87fd0ab6 0x30e401580be852f 0x68a015cc270aee)) (q (w 0x90420e875712ae 0x14dc2d2859d0472 0x111c1dc87a10056 0x27f421d843f0882) (w 0x245c31d86570e06 0x2164440881d0802 0x1e8211cc843111a 0xee422084470056))) (q (q (w 0x8e414b88848057 0x313c13487fd00e6 0x10ea11cc0111086 0xc22015c43f0056) (w 0x12a2120c371054e 0x2dc4134429789b2 0x113c28143338472 0x10761fc89448793)) (q (w 0xae48b87030056 0x11861588a070bc1 0x51411a82ff0bc1 0x18cc1b983710bee) (w 0x1ff4230886d0206 0x1a5c35989170cae 0x16e444787890ec6 0x14dc2a08843189e)))) (q (q (q (w 0x210c62788590056 0x9a400880730666 0xa5c048402b8472 0x35c46d68b6e8123) (w 0x8e45b8853e8473 0x9a401589a50136 0x1602015c0111112 0x11140f8821d15fa)) (q (w 0x2d54482855f080a 0x14e41df8d99188e 0x1c4431d87430e02 0x148c20a421d8f12) (w 0x207410e88830473 0x313c3fe86151102 0x210a10ec0111086 0x1dbc0d24269989e))) (q (q (w 0xa9418a86b501e6 0x9b40f281f103d2 0x8fc06889230512 0x245c32b863b0caa) (w 0x3440a8886c81a3 0x2234440881d19ee 0x222c31d87010a86 0x13644c141e99086)) (q (w 0x220a152c345052f 0x9a43fe82a503d2 0xac1a2821d111e 0x7a6008888d1116) (w 0x7c410ec4530dd5 0x127c20283fd088a 0x36646238b55120a 0x18ec38083bf097a)))))))) (q (q (q (q (q (w 0x2c920f8c7890e22 0x32fc2ce82a58b6a 0x220c29188850802 0x313c31d89fd03e2) (w 0x207444385390ffa 0x34217fc8431102 0x17b443685f714d6 0x33dc24f844f148e)) (q (w 0x1e243b887010e22 0x220440e88fb0c76 0x9a425e83bf0ffa 0xac2a182ff111e) (w 0x210c44681e91122 0x21b2068c0111116 0x16d413a8429122a 0x1e840c28c63164a))) (q (q (w 0x1c044fe843b088e 0x19ac44284010c76 0x222406888830a46 0xbfc44782691086) (w 0x222c44681e91122 0x34603980110056 0x1ff44a7841d1b31 0x14320c2c0111086)) (q (w 0x12c4e282311896 0x4640c789410282 0xd140c2888309b2 0x222c015888900e6) (w 0x12e2a2801101a2 0x193c54a805310a1 0x16b437a85bd137a 0x1114079810708a6)))) (q (q (q (w 0x127c1fc84410886 0x366421e8b550946 0x18ec3c487010e22 0x220440e88871112) (w 0x313c3fe83bf1086 0x223c4458843097a 0x21b20c2c8910a8a 0xcdc3be8251154a)) (q (w 0xc5c18a82a70682 0x27b411a828903ca 0x313c44286970d66 0x220c29181190ffa) (w 0x22242a2804b030a 0x4406888430056 0x126449885248097 0x220a0c2c3451112))) (q (q (w 0x441a28185052e 0x103c4a241858056 0x7a608a8111103e 0x1954144823513d9) (w 0x24f41f7814084a3 0x18641db85791676 0x113c2f685f70c0e 0x9443bb8713093e)) (q (w 0x16ec0f4831503ca 0x12f444583bf1112 0x11043a18a1483d3 0x126425186ff0e26) (w 0x311a134c88b077e 0x15943a287030436 0x9a4079831503ca 0x222c1df81e90a6e))))) (q (q (w 0x13e431b41e9897a 0x2c94623421b8b5a 0x13e42d842698e02 0x18742fb89370c62) (w 0x222c2e082690eee 0x367c4364269897a 0xcdc1348c62852f 0x14940f483190682)) (q (w 0x313c44880730932 0xac068804b030a 0x10220c2c0111086 0x220c08c831503ca) (w 0x7a631d87430caa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,105564794462273),(13,58492806812863093263613221748521181198),(21,105565331505305),(32,117660630597718),(36,954875282531164297),(37,8929260065154512658560),(42,117660227911766),(44,122406174399872410482499590),(48,616560335115756327667091349657),(49,66498447125093785481150608),(50,16624574905800796888285198),(57,105564794527897),(59,73450914538226897512505494),(63,136904701575352),(72,1121523315976290457),(74,13356496676485640052810),(75,599233706930532178887803527199),(77,1121529910764183616),(82,62871042485965738113998993),(86,564566249851307184059699069068),(104,8634112159975159832704),(113,16711516190),(114,119853948690462),(129,136355684122803),(133,1683603422718953213516427619811334),(134,963870386016665623),(135,118477903405421912725274630),(151,75263712782685098592116870),(152,136903694819512),(155,9150427334307650838682),(168,1121529913046163639),(170,125359158403280),(178,136903694557337),(179,1825580289944514897476308764278790),(187,102265051635847),(193,916148777717380206680179359774),(194,8486367060702629199959),(199,75263565208732508915761305),(203,828762947153240211),(218,1121529912375025817),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,6789226065828324253831),(243,8412526040113757782044),(244,319903644105239233136497384341755767676942),(245,8966176092743229816966),(246,9187442420744721891414),(248,1427412408481372527556233092796515559875534862),(249,9187397383648332578969),(250,1425454),(251,14765465781),(252,10847144912192706764806),(258,9187528005080359206998),(263,819750800968704134),(264,1035923583082487942),(265,1035927981128999046),(269,129758144512219),(270,156546505898354161178027518096747805097990),(271,13208337187767973240879),(274,9003105606939157643476),(276,1612345298024849446),(283,5050896936656356408034469170323606),(284,1121514517601394752),(285,1121523314298642585),(286,8670938091379322232970),(288,11437823592292419944470),(289,10994520702001000833034),(290,10994736874783114616842),(291,127008761127081),(293,4929100957977402469016370397888576),(296,15680790932813519306766),(297,133606165790750),(302,1417246),(303,1053937981860438154),(304,1053944578930204810),(309,576524531696025650),(311,102266997956777),(312,13355924648408021164079),(313,1053945129088696492),(319,1121521665769603245),(320,66196547657538609962229900),(329,564555066033151200969620537478),(331,73450914376095111232094266),(338,893009),(340,125358554357905),(343,1121521665769316497),(347,14757656497436332810258),(348,282280554095039643588122443794),(349,282270278373146871828672757766),(353,102816485163155),(355,1044936274593112094),(360,837769598330101906),(361,1089973376620331187),(362,1089971177462849682),(363,1089973376486105234),(364,576519582752784426),(368,112443752355270242096283730),(370,1103507265045233832),(378,1585337445699518537),(380,101713416495192),(381,7017998479299053705291418459914246),(382,828762946549137542),(384,70374851739677),(389,6899915550115495256198),(398,7895994676505404850262),(402,1288079525166833695),(431,127005942538415),(433,66524816007216),(434,15839559889),(451,247606446115881701997610811420),(452,539769967974524117407022727196),(455,15839207605),(462,106114214731921),(468,9003105606937009922230),(471,127008962789590),(473,129207986045146),(474,15369715868),(477,13758734493),(480,1026941673333424296),(482,100957333674372041076719688),(484,990912328102002771),(488,75263602102221206694822057),(491,19940752678828459972228400124432670767),(496,9039999100584336244892),(502,136903225057464),(509,9003105606937009897652),(517,9150639005139001606187),(524,1094498968963309715),(527,1558304301117038618),(530,119860794843274),(532,13355929156955450859567),(552,1925348),(554,9187469458284666486870),(556,2028466291749516060052333485178886),(559,12470404365078758055954),(561,12470512453668838203410),(564,1094498968963571890),(568,599229478014840648822615654546),(573,112443752355270242096021554),(575,931043344366741608341088698420),(577,119861331779735),(583,12322843926036473929742),(586,15503851689),(587,32946918275615548856664098),(589,4722780864068981317663),(595,133055739748507),(617,1026940026482163865),(618,1121521666105204940),(646,68915560944110687472648338),(648,73146875104243433854066857),(652,1026942225773822109),(669,194620672491619),(671,16242262243),(673,15705358563),(674,16242229475),(675,136353401471082),(693,8929291587603662274728),(701,2454431560583041301546289728946210),(703,1621353597059530792),(704,1621361843598065704),(715,1117020816129196200),(724,9187464954686045659282),(731,15503794321),(733,129207784661197),(739,15772336214),(765,9187500967539139477657),(766,1675403390463148084),(767,1675405039931916340),(777,1117027414004367540),(784,101167352111239),(785,1067481767030939687),(796,1933540),(797,3473536),(801,14351864145614343323654),(802,2973999),(803,14499438098204019736582),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3481903),(811,3514655),(812,3547451),(813,119858378539153),(816,13355929156955920621615),(817,3350793),(818,9187451429043555442842),(820,8412526040113757683728),(821,1094492919233421465),(822,3547409),(826,101167352111273),(827,13651108587333000773682),(829,3449113),(831,1121523315976298665),(832,1867949),(833,828762948495417479),(839,14499591230488700059682),(840,14647165183078376472610),(841,64684283546847403920375894),(842,14499591248083033849922),(843,3539072),(844,102816082608267),(845,129204361478283),(847,16711909557),(850,70370824765457),(851,3350827),(852,12550750235),(853,1116998270905163831),(857,3547439),(859,247603725700719154157431570448),(862,11437526296992653131814),(863,1121530463137759433),(864,96718788480624496352813073),(865,3383607),(866,2040001),(868,98967791960232),(870,3547447),(873,3416379),(874,963870386016215063),(876,1693419988129865753),(877,136905507037357),(878,8486322025257118032006),(880,35737819283481),(883,3547457),(884,15052993575241854238749),(885,2028448957264014187361744988487686),(886,68916815340722098231640220),(887,14647165200672710262850),(889,14942313105852063088706),(890,15052993570294320398402),(891,133605830877365),(894,3383631),(896,3481935),(897,3514703),(899,282280555275775397087943393298),(900,183624683593798),(901,1040455771153162409),(904,3449175),(906,3514711),(909,3948017612969421807630),(910,9150404786065225777182),(911,102816082534539),(912,3383643),(913,2842911),(914,1562807901146923050),(915,3514715),(917,247616118703174372530829410332),(919,80273610948638),(922,3514721),(923,1035908187906162790),(925,1089951383434608754),(926,1094503917570941109),(928,3449191),(929,3481959),(933,136904835539117),(935,11437445227251558137903),(936,134702725243050),(941,15771975824),(943,1116972981198831736),(944,3416435),(945,3449203),(946,70374851715098),(947,1053941280395296874),(948,1012735900393173226457181380626),(951,117570471193471488694116358),(953,15532735037343984713784),(954,837771247530205330),(958,1026919683100868776),(959,14832763085),(960,1053937981860438171),(961,70373106745392),(962,4722780858020794720273),(963,3408000),(964,3440768),(965,2629760),(966,576509136654090262),(967,133605831188693),(973,10552654602933063311407),(989,810742502202212376),(997,824254950418882710),(1004,360328654200455182),(1005,14942313105852398665794),(1032,1734183115005848895502),(1033,8120926288),(1035,819735405792378934),(1037,837768498281513018),(1039,864771402066083904),(1040,6862972492129698791453),(1042,963869287847886934),(1044,981864992377716826),(1046,2842752),(1052,8670987648019666911370),(1058,1900625),(1060,1121526614645743769),(1061,15772385485),(1062,12765561280206010277917),(1063,9187573053174482428104),(1066,102816082509963),(1116,1035926881885814886),(1129,1026940026280878284),(1130,3383583),(1132,7895602824300059607054),(1133,8929061886975671803965),(1134,1288079525166702614),(1135,10552654622728702066710),(1136,102816283811987),(1137,38688024556625685324677134),(1138,12550815771),(1139,3449209),(1140,1012665177679282903948303024157),(1141,1094503917638443206),(1142,127005875364010),(1145,4722911482202406191160),(1146,4722911482202137690168),(1147,4722762843619399516182),(1148,194065882857486),(1149,3383424),(1150,576527280542253112),(1152,8590655568),(1153,2028448957264014187371642338213922),(1154,4722884455657577693222),(1155,576527280542384184),(1157,100615380738099),(1158,3547423),(1159,576510784042164238),(1160,12550619179),(1162,133603213631658),(1163,3506304),(1164,2547840),(1165,2351232),(1166,130304678666394),(1168,1288079525166702606),(1169,11142315338119512449038),(1171,1094477525801844870),(1172,7896048723000072126550),(1173,127558785491078),(1174,1612380482799722566),(1175,129204361732235),(1176,75264598447101760423526553),(1177,1288059732078305294),(1180,16616688732437931716369072554770653190),(1183,1044962122311065775),(1184,1121523864993988761),(1185,136905506832562),(1186,15772434634),(1187,869297544836251801),(1188,136905573990601),(1189,963850593868234838),(1190,2892097),(1191,2744448),(1192,2744623),(1193,157788509274192),(1195,117570471175457090184601610),(1196,105565599572026),(1197,481935189988319246),(1199,70376865103897),(1200,229),(1201,2810167),(1202,1292563883072208918),(1203,1876188),(1204,2810143),(1205,3247018808627060531226),(1206,3209985700644520189978),(1207,134702188167317),(1208,96218878427275),(1209,9150548936445525671993),(1210,1040432131183337622),(1211,125359158419656),(1212,136345415245854),(1213,1117010367546597430),(1214,1121530462063755417),(1215,1121496924475826326),(1216,14315123807345938333762),(1217,136905506881720),(1218,120409073991819),(1219,12550815883),(1220,129205167055014),(1221,1062978718233223343),(1222,136905506963634),(1224,11141234734),(1225,3416411),(1226,1094503917571162290),(1227,136905507012824),(1229,360326455177199633),(1230,1121524414682021974),(1231,16644055070),(1232,1704141),(1234,16644571265),(1235,127006881996969),(1236,136351656714294),(1237,3247018808625449869326),(1239,1044962120432017583),(1240,1040432130981970062),(1241,116560246309013),(1242,136354877939814),(1243,16309330130),(1244,102816082436235),(1245,2039838),(1246,936849339149656214),(1247,1117022465396867240),(1248,70370824732686),(1249,16711983288),(1250,842274297670213779),(1251,1777865),(1252,127008761258150),(1253,1116994424628682904),(1255,770203506942501000),(1256,102816753819802),(1258,16616688732438838669006218255830958086),(1259,2028404384168011861222355525255174),(1260,2170465435547780508135207559380998),(1261,3288653839),(1262,113643749955256794804297784),(1264,11142315338119445266446),(1265,9150422825756194070571),(1266,106115221397649),(1267,15839363216),(1268,129207784038539),(1269,864786794557210646),(1270,15772434602),(1272,119857237680263),(1273,1802357),(1274,864757652734271518),(1275,1117027414004408500),(1276,14765433011),(1277,958557),(1278,3481963),(1279,11585073225236054728730),(1280,11806492703664235683857),(1281,3416427),(1282,8120926233),(1284,1103514963975757970),(1285,12953510057),(1286,1802349),(1288,247606446115877198397983440924),(1289,1117027414004564148),(1291,16711909589),(1293,1026942225639629000),(1294,886434588447027815095504207910),(1295,134704738697353),(1296,1116998273120706712),(1298,864788995325296698),(1300,136903694680169),(1301,960671696029278924051612762146),(1302,1914089222441615402),(1304,69519986937908557633470598),(1305,8486326530506415587462),(1306,1094477526070509718),(1307,1094477526070542490),(1308,129207918862540),(1309,8486466091509342396455),(1310,133603213631642),(1311,8412557571358731862170),(1312,1121530462063894697),(1313,136905573990569),(1314,1288077324264357913),(1315,1094498968359362743),(1316,828762948898046099),(1317,3394610777814538117142),(1318,8590688344),(1319,576511335945879578),(1320,576519582350270546),(1321,127007620407462),(1322,1099011915513651410),(1323,2066283061724846407694),(1324,70373106712624),(1325,16711999696),(1326,106115221397657),(1328,13872888358678435471385),(1329,12765628834750780399645),(1331,1288061931101593622),(1332,391851652568793113),(1334,70371898548250),(1336,576491542320398358),(1337,576509136184361030),(1338,1544765462205054998),(1339,70370824765462),(1340,70370824732689),(1341,1288059732078313497),(1342,4722780864068108902429),(1343,127008761110697),(1344,9150404799260976144438),(1345,193522637414473),(1346,576517383058546710),(1347,576510784042164246),(1348,1040432130579177622),(1350,1998941),(1353,14832107608),(1354,68915671624570731414888598),(1355,4722762847470307696671),(1356,576493741612089370),(1357,576493191252230170),(1358,15839338695),(1361,8486331036855090659496),(1363,8929291587603662266541),(1364,1288077325875011610),(1365,950360688727310483),(1366,1121523865060974759),(1367,1121523315976634537),(1368,1049431081818857606),(1369,12322825909438941159438),(1370,1121529913046130869),(1371,1044962122311319752),(1372,136905574113496),(1373,136905506963666),(1374,136905507045596),(1375,11584965138294637936671),(1376,972895731106103367),(1378,12765561280205473407007),(1379,16712098028),(1380,16712098027),(1381,12507189738243388162054),(1382,576510782163099662),(1383,130303873360038),(1384,1089973926376145066),(1385,11437373169657520209951),(1386,133606502260949),(1387,1058471821681836236),(1388,8590688336),(1389,14832107600),(1390,16644980909),(1392,604188190048919287659426971739),(1393,129758144512218),(1394,136905037242576),(1395,157232243359761),(1396,101167352135815),(1397,1121530462130938039),(1398,193519952724033),(1399,1581113),(1400,1933513),(1401,837753101695549498),(1402,70373106745400),(1403,122105197364106410166902818),(1404,4362534960),(1405,96218677207186),(1407,259998239548003133278107533346),(1408,136353804386393),(1409,806214706070511642),(1410,15772483757),(1411,106115154288793),(1412,129757674610888),(1414,110025605509579661912916011),(1416,1558304301117038674),(1417,1802445),(1418,1925340),(1420,995398333932773533),(1421,125359158403281),(1422,133605831139541),(1423,125359158263965),(1424,9187577548526832779416),(1425,127008761372873),(1426,1933393),(1427,123615100178952993743429642),(1428,950329897300754523),(1429,1121530462130856089),(1430,990862294886580280),(1431,1925213),(1432,1094495669891588250),(1433,16617053870286204615721224842044891142),(1434,8966180598543021744346),(1436,4722780858017908998166),(1437,15772360905),(1438,133605830910133),(1439,102816082665614),(1440,129205166907531),(1441,1540287703315832914),(1442,129205167038618),(1443,1103452285570842680),(1444,1094477526137757831),(1445,8412670170694258139277),(1446,8560329705972183711912),(1447,8929061901822569136274),(1448,576524531696156754),(1451,3209985700644520321055),(1453,1121521666105114777),(1454,136902150979737),(1455,15772385453),(1456,842273746773524627),(1458,16711999569),(1459,9187518998433074962585),(1460,1116992773347090489),(1461,102816619602074),(1462,1121529911972421813),(1463,16712040679),(1465,1999021),(1466,1121523865061089449),(1468,16712032425),(1470,15772434650),(1471,1999083),(1472,893021),(1473,9187573048775898988744),(1474,9187573048775831871688),(1477,16376488109),(1478,4362567736),(1479,102814673199251),(1480,1012721393541574235948121825294),(1482,995415378108162204),(1483,1288077325875011598),(1484,819738700904062999),(1485,117657945710681),(1486,16616688715106468934918845048620662790),(1487,15839584425),(1488,1562766114872803342),(1489,576527279736946744),(1490,1585337445699477584),(1491,13208332681419164295238),(1492,1089990971155439762),(1493,1288077325338140697),(1495,1121523315305160857),(1496,100617059377294),(1497,1067478470241165512),(1499,16712098012),(1500,12618090910408166268950),(1502,1094477524124123270),(1503,27808651491857247890653210),(1505,136903694680245),(1507,83571004612638),(1508,16712040629),(1509,963875879346765849),(1510,1026919682631098536),(1511,2066283061724846432270),(1512,16309256373),(1513,2974031),(1514,576493741612023834),(1515,1121517268058636493),(1517,1094503917571096746),(1518,16711999661),(1519,1116992769119141913),(1520,123615100291544634567647238),(1522,122407096840658888262115334),(1523,11806492703664504217625),(1525,122105197422654854925770786),(1526,819754099772031030),(1527,100065222467638),(1529,136903694655641),(1530,96218408689799),(1531,129205167055002),(1532,1044962122311000233),(1533,1058470171877130378),(1534,106115020071065),(1535,133603213394067),(1536,3506241),(1537,1049465169229701263),(1538,601707171482019217629267410998),(1539,1121529913046163637),(1540,127005338452137),(1543,1288079523287638030),(1544,127008761233447),(1545,1121523314835652752),(1546,1630433364417462314),(1547,136355281420461),(1548,247616118703169868931202039836),(1551,8966135548799832473746),(1552,16616688737389691836617105506075492358),(1553,1040432681274695830),(1554,15570673835),(1557,11806492703664504176669),(1559,134155050057884),(1561,11437499272096421175334),(1563,9187523509178923942041),(1567,860241),(1570,9664061455),(1571,1504258906229702670),(1572,70371898548246),(1573,129207784399021),(1574,3209985700644520189966),(1575,105557411618831),(1576,163425616307353245215308726278),(1577,1089970077414260850),(1578,1026919682832433320),(1579,98967590600734),(1580,12550791338),(1581,12550791341),(1582,16644882605),(1583,136355684114605),(1584,136355684122804),(1585,864790096045736000),(1586,824256600088977543),(1588,1040455773099180166),(1589,1035945574924869696),(1590,1094503917638443174),(1591,134156727574675),(1592,101716571013289),(1593,127008760971335),(1594,995415378779332754),(1595,1117025760575856811),(1596,15302615213),(1597,129207784300717),(1598,102816082665626),(1599,102816753819818),(1601,1116978479696125980),(1602,1117012564556595289),(1603,833266548525547670),(1604,837755298839748666),(1605,1925352),(1607,1504261105521393734),(1608,1504261105521393678),(1609,1053962168162811971),(1610,968374537145409671),(1611,1089954680828477532),(1612,8929066406522781909138),(1613,102815948292235),(1614,102814673133707),(1616,8670987648018593210506),(1617,995413179554291858),(1618,127008761045127),(1619,96218610016391),(1620,11745288327),(1623,1026935627428765867),(1624,175926223011896),(1625,117112015749264),(1626,8633913992245572624550),(1627,1053944579802652841),(1628,65289410570967669760229521),(1629,14027169822),(1631,576519582283071502),(1633,70729060363004822636822699),(1634,6174736449),(1636,16711811241),(1637,1121521666373656745),(1638,133605830836307),(1639,1103483076057931942),(1640,1089954680358510679),(1641,11745411211),(1642,8929061902373466046630),(1643,117655865073694),(1646,8117342099539577962640),(1647,128104850071694),(1648,1044952773643403353),(1649,8634098642579275219111),(1650,842269347921715334),(1651,14765727957),(1653,65288783476248604570755208),(1655,1103507266723184821),(1656,75263159357832243644145800),(1657,15772377293),(1660,73146875099735434166681735),(1663,13208386729564038815782),(1664,125359091253448),(1665,12953510069),(1666,85771571306524),(1667,1067481767030939814),(1668,1612345848116207654),(1669,11745214503),(1670,11744370703),(1672,15772459226),(1673,7121276478999942758446),(1674,599232499111751435999570624679),(1675,16617053857906804222961999335368351754),(1676,136905507012792),(1678,9187523484988258820246),(1680,1116991675178483832),(1681,1558304301049856026),(1682,1630361895557619754),(1684,981870491076845706),(1685,995384038738034832),(1688,968375087236792473),(1689,129208187379883),(1690,1704109),(1692,1417333),(1693,1802413),(1694,136355683664045),(1695,130304678707373),(1696,124806650757288),(1697,8412557571359201657000),(1698,68915413320611904489603206),(1700,1693423836756484184),(1701,1012654900665982928595003260938),(1702,1932092074401251350),(1703,68915671629080378624761991),(1704,8634121186418619629703),(1705,968374535332282392),(1706,968375087236792467),(1707,1040432681274720431),(1708,69823878640316744065187990),(1710,986391134476779675),(1711,11437499272096421175318),(1712,1121521114201645228),(1713,70373710807054),(1714,616567892008974100318041473176),(1716,15839559880),(1718,981870484633411611),(1719,10552519480646496935950),(1721,1026937277300408465),(1722,68916815309192502525001821),(1723,3948017612971300872214),(1724,8120893520),(1725,8633913992245572591751),(1726,85768014356507),(1727,579425458483194356601281904807),(1728,963872585039691799),(1729,69518842685763405895426071),(1731,15385066493217536729117),(1735,93695994235173915207327791),(1738,9150620988537844391975),(1739,1504242962169978911),(1741,11437373169657520111647),(1743,1094503914618151085),(1744,11806492703664571342873),(1745,136355347628138),(1746,968367938397724810),(1747,134703060787329),(1749,157233317142550),(1751,130301792436240),(1752,16711983320),(1754,1099011913835569335),(1755,1925328),(1756,1067480117562171565),(1757,96218609991815),(1758,10551947470166701629457),(1760,1441218405574606873),(1761,1630397080600928330),(1762,1058470171944239243),(1763,1040432681274515591),(1764,6863017558368784269427),(1765,129754922934453),(1768,1099008615904665773),(1770,282280555275775397087943393307),(1771,5903665253400882323595),(1773,576508584750604319),(1774,129207784300683),(1775,1914089222441812010),(1776,1040455773099180175),(1779,136905574113464),(1780,7895909072372517560347),(1781,64684172933940255078326358),(1782,599233708074473546525510582444),(1783,11745411087),(1784,12953297049),(1785,70730683680983610035609766),(1786,1121521664091594906),(1787,15839502480),(1788,12953493683),(1789,470969739345987537323130502859129507495954),(1790,15772475561),(1791,14698258587),(1793,15302238365),(1794,1121521666239193261),(1795,35738087718941),(1797,15570305116),(1801,4362567728),(1803,9150404794861318774800),(1808,8590893144),(1809,70376865071160),(1810,13960290473),(1822,69521204589670402100478086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22143fe83251085 0x220c48b86570a46 0x7a41a08c63052e 0x614441866b1086) (w 0xac421804b189e 0x4ba025c0d10022 0xd141ae806103c6 0x10340ba847080c3)) (q (w 0x7cc40f83b10a2e 0x27142d48e0503c6 0x1cc292806110da 0xac4d283451112) (w 0x892030c0110096 0x137426d85ed170a 0x222403089830c02 0x12c01589a5068a))) (q (q (w 0x269411c85430022 0x86a030c0110096 0x16e41a289310a8a 0x46411b894081a3) (w 0x1492097c34509b2 0x4bc444806101a2 0xac02589a50022 0x8fc55f404b80e6)) (q (w 0x27141dd80f080c3 0xedc5f9813d1ab2 0x2d9c26c8119031e 0x1cc292823b068a) (w 0xac02580111112 0x26c29f809081a3 0x7ca048c0110096 0x8ec4bb8b5f1096)))) (q (q (q (w 0x4404880d11112 0x207a048c02b0096 0x8fc43689c5130a 0x1a5c3598289046a) (w 0x31a40f28525189e 0x210c44689a50a7e 0x12c6e380110122 0x12f46bc409b8056)) (q (w 0x318c2e28b2501a3 0xc4c18a82c10406 0x61607989ea825f 0x12c015809b025e) (w 0x2444488883134a 0x34e447e409b8022 0xc641a0833718c6 0x220c25e809b025f))) (q (q (w 0x24444889a50056 0x29432d409b8022 0x1e84030886d1ab2 0x1a5c22084470cb2) (w 0x313c3fe8889197e 0x34c415388851086 0x2444d2804b00e6 0x44291802b0232)) (q (w 0x2962e28b2480e7 0x32fa0c7c50b14c5 0xd0419b8c63014a 0x148c627888500e6) (w 0x2444d2802b0136 0x1ce0088843111a 0x26e11f87251589 0x78e0ae840709e9))))) (q (q (q (q (w 0x79412885691915 0x313c0398185062a 0x18ec015804b1086 0x4bc0488011134a) (w 0x26940158883097a 0x4be04880111122 0x16fc31b8a1b0b61 0x113c25984d309ae)) (q (w 0x27b429b856d0bca 0xa9c0f28289046a 0x4644448d31062a 0x1e243b186970d66) (w 0x317c6314185911e 0x313c0c28341066e 0x12c0158843025e 0x440398091134a))) (q (q (w 0x61610d8ae28123 0x150439e8c630b82 0x24409781191512 0x44039804b0056) (w 0xae15880608023 0x233404e81ef13c1 0x21f440688691192 0x1ce1cb80108097)) (q (w 0x231a048c1ef19fd 0x4be43d88671b1e 0x15f420089d90b49 0xaac43a887f004a) (w 0xc1c2b083a10566 0x7bc48283031866 0x280c3c487410ca6 0x215a0f4c5390f0e)))) (q (q (q (w 0x280c29c81e904e2 0xac43241e98f0e 0x4bc0f488791012 0x1b4c3c486530096) (w 0x7a634b86b30f0e 0x7ce084852300a9 0x30cc18388730ff6 0x7c402a421b83de)) (q (w 0x216c435809d0a46 0x1fe442f8861102a 0x7cc6af41f18436 0x21e44048865115e) (w 0x7a4025812f03e2 0x1e2434b86530d66 0x4be2b58c608097 0x233c46883d710fd))) (q (q (w 0x26d431e889b1186 0xd1c097804b1352 0x1cc18c8351069a 0x1792025c1f50022) (w 0xc94405412f89da 0x7a634b890d10f6 0x148c02a8ddb1015 0x7a643381e91162)) (q (w 0x1f543fd850b14f9 0x63c01587de83e3 0x442008df103e2 0x1e1c4c986d303ea) (w 0x1f72015c1f503d2 0xac3fc8df1031e 0x7d40f487871326 0x208402a402b8022)))))) (q (q (q (q (q (w 0x7ce3ef88730a46 0x34f462b814b03cd 0xd341a38b4d0aa6 0xac41cb8a9b06a2) (w 0x14fc6f881f3047e 0xac00881e90096 0x52c0d0402b83ea 0x2746f887dd03cf)) (q (w 0x4401588570ff2 0xae0fa8697121a 0xd441a38d3d128d 0x25c40541e98732) (w 0x34140c78794812f 0x25c200843b088e 0x1e1c31d89930e02 0x335c6bc4097988a))) (q (q (w 0x1e544078523088e 0x251c1cb41f39006 0xdcc0818aa70437 0x5140d081f28207) (w 0x1a5c48686c50206 0x6a40d68097188a 0xac0fa801103d2 0x25e6ed880c8057)) (q (w 0x1e1c4c9818f1019 0x8de6f887ef119a 0x229a11ccc110511 0x8dc4598523012e) (w 0x44015886903ea 0x25e36288ce8057 0xac4394865906d9 0x1fc44f1815f031e)))) (q (q (q (w 0x1b144cf886b10fe 0x4431e80971be2 0x34f400442378056 0x282431a423b97fa) (w 0x104c11d81770a06 0x25dc00280071626 0x15c44e48c690b0e 0x154084806503ca)) (q (w 0x278c04e82b10a46 0x21ac43f88b5118a 0x25c0fa86c5133e 0x12c01582370c7a) (w 0x2342025c0110a7e 0x18f402580658d8a 0x86a025c02b0022 0x22d408184fb1a76))) (q (q (w 0x1b143f8899f12b6 0x25c0f481ad188a 0x37c401581f50c7a 0x23f2015c0110096) (w 0x36f43d7404b897a 0x3412081c87b1016 0x10040f8843b12b6 0x6b4081c103188a)) (q (w 0x24343808df10736 0x35ba0bbc6970c76 0x203a0f4c803013a 0x12c6ca886b1b36) (w 0x21ca025c7890ca6 0x15429181e983d2 0xc641d485f70096 0x150c34b890d0732))))) (q (q (q (q (w 0x7ca025c6c51be2 0x12f46bc8bef172e 0x7a429180550f36 0x7c66228697121a) (w 0x5dc6f8804b035a 0x440fa802b0d8a 0x37c40f387f08057 0x27414486b10cae)) (q (w 0x21fc46789e3133e 0x26d431e89a903de 0x7d400886c50056 0x12e1cd80108057) (w 0x7c448687010205 0x12c0d686970c76 0x4436281f51be2 0x142c4a98c0e8097))) (q (q (w 0xee432a82388207 0x52c0d0899b0d12 0x278c3d9899f088e 0x311431e887f0fe2) (w 0x18f404b86c503ea 0xff414d849682ef 0x1694142837f0702 0x280c32a836b0cc2)) (q (w 0x68434286890da6 0x278c3d9899f0296 0x21fc461883b0fe2 0x14dc36281f5188a) (w 0xe6c0d481ad02ee 0xac025863d012e 0x37dc69d402b8022 0x12e1cb89470b8a)))) (q (q (q (w 0x12a0bbcdd10c65 0xac025c39b035a 0x303c0f4402b8022 0x1bb4291882483e3) (w 0x8de25a84b283e7 0xe5a11cc00f0a19 0xac008823b867a 0x9460d6839e8057)) (q (w 0x7c66b781f10fbd 0x1d6c6db8af1195d 0x6140d685511a82 0xd1c1a685b90736) (w 0x4600880730056 0x2f32015c1ad0735 0x1ce6a08bfb0766 0xc445748111037d))) (q (q (w 0x37a443841858626 0x9c64b08d4284d3 0xa5e1b9898702f1 0x20a214dcb210c69) (w 0xaae007800d0012 0x80c2c58d1919a9 0xcce07d87d285ff 0xcca1a8c9610471)) (q (w 0x4404e89c11c46 0x44580831904f2 0xcce1cb833f04f2 0x20944548b4702ed) (w 0x14c42828d3a82ef 0x9a40d088d50e62 0xccc412809d02ee 0xcd419f833b1602))))))) (q (q (q (q (q (q (w 0x4429283970632 0x196c0d7417784f2 0x9e400886ed0736 0xcd40bb8523076a) (w 0x34ec6ba42698676 0x235439885310a0a 0x148c1da809d03e2 0x13346db87ce8667)) (q (w 0x63c08184410a8e 0x7c43428993190a 0x9a41998c83013a 0x5dc29182790022) (w 0x5de1cb833b066a 0x5dc0f8c33f072d 0x203c26682f882ef 0x5dc1cb87b7067e))) (q (q (w 0xdc20bbc2790022 0xe6a134c77d179a 0x57c43f42f98356 0x22b41554333916a) (w 0xbe42e289e68557 0x388c69043818776 0x133443f439f8702 0x1eec2668d208753)) (q (w 0xcfc19d839f0702 0x9e40088319066a 0x13343c8417782ee 0x14c429984470f66) (w 0x5de0bb8396867f 0x10044368b451119 0x51429188851242 0x2eac0d0843b1106)))) (q (q (q (w 0x1ce4398890d0dfa 0x148c65f88848703 0x12fc5af8883111a 0xe0429985350a0a) (w 0x443e18c63014a 0x211448040a584f2 0xd0c1178891099a 0xe0613c80110f86)) (q (w 0x18d4448850512bd 0xe0405282f30672 0x5dc3fe8c4f0f86 0x21b2052c2790022) (w 0x79449082891222 0x5142918315110a 0x68c0d0888301e6 0x1a5c359890d1756))) (q (q (w 0x1ff462787c3014a 0x29613c801102ee 0x18da1c0c3391785 0x1eac334439f87c2) (w 0xea61d487c08763 0xece58085231909 0x31221ddc77d1319 0x4740e243d781f6)) (q (w 0x111c3d843e18236 0x10264b0877c880b 0x10363be80091465 0x103e00680091a89) (w 0x21ca177c2ef05ad 0xcec20644159912 0x10764b08b1e881b 0x1f7c229c14d10e5))))) (q (q (q (q (w 0x11c60888a4888c3 0x12a65518d1519a9 0x136e3e084bf10e1 0x13b63f384290fd9) (w 0x326a27cc2f71731 0x1b1456e416d82da 0x145619c8d1c8a1b 0x4da28bc0d911c1)) (q (w 0x18f417a413783ba 0x8f60b6823c85eb 0x37d2295c961137d 0xd0c1e8452d83be) (w 0xe2644a838887a3 0x125a17fc34305fd 0x18f447a44978a9a 0x151e0dd89d48a7b))) (q (q (w 0xaba13fc1df04fd 0x77c70142af83be 0x2562cc809483bf 0xf422adc63d1505) (w 0x18fc36043d183b2 0xbfe0ec82fe8abb 0x10ea0aac96102a9 0x111c6234561888e)) (q (w 0x15ae1d68cb28acb 0x33ba2bec2751799 0x25dc2cac6351626 0xcd41cc459b83c2) (w 0x258420683968b43 0x16a61df8808881b 0x303a2d7c0fb14cd 0x1ec445987ef0116)))) (q (q (q (w 0xb240e145c1901a 0x172e25e88708387 0x1442001c003056d 0xcec1af42b783b2) (w 0x1a7400081f88a23 0x60dd868f0572 0x42a4854d0cc1 0xa2413682df042e)) (q (w 0x8fc491806106d6 0x1a243698a030caa 0x7d2000c15f0d0a 0xa9c03041f982ee) (w 0xae665a828c80c3 0x200a2f1c5cb10fd 0xc92302cd7d1ada 0x186604e80018002))) (q (q (w 0x334a324c2c91aa9 0x27c34d465b83f6 0xb2c5188a348cbf 0xc5c0708b4e8cc3) (w 0xdd41278a3e8cd3 0x19c616483728cd7 0xdd41b982c90381 0x19f608c86928ce7)) (q (w 0x1a2e07481a70271 0x17c2346c2591b89 0x7402c446588ca 0xcbc13281a1039e) (w 0x2e345ea86570656 0xdf448b8a771c0e 0x2a64079890a80b3 0x1bd2195ca77171a)))))) (q (q (q (q (q (w 0x27c147432f8a12 0x1a4e528880a8d1f 0x305a34dc9a1076d 0x2154339469d8b7a) (w 0x1abe0708aaa8d43 0xfa61f283e9027d 0x1262c9804907ed 0x3062031c1b300c5)) (q (w 0x1b448a41b3874a 0x2f40238d728d63 0x1d404f89cf0502 0x116c10e40bd8d1e) (w 0xa061538ccc843b 0x1b5c1c8890b06d1 0x9541bb445b8dca 0x119630384648d83))) (q (q (w 0xb34363c46b0be9 0x154c2aa85cc8d9f 0x1b461f383ce8b9b 0x43236bc6b30511) (w 0x1aac42c410d89f2 0x1aae68385d089f3 0x2a1c4e0808d0f4d 0x1a4e34988028dc7)) (q (w 0x24ca378c15f09e1 0x154456b46fb811a 0x1c3e57387b28dff 0x2b9a391c723083d) (w 0x1c1a392c44712a6 0x10ac3bf43bd877a 0x1c06c8e3c8e5b 0x1d162c88b748e7b)))) (q (q (q (w 0xb42349c6f10d25 0x3643ba474788d6 0x189c2b385ec8eb3 0x196403085ee8eb7) (w 0x107c04d87290a6e 0x1d1a030c15f0802 0x18ac2f685ef0692 0x2c44405409b95d6)) (q (w 0x1d7641687478de2 0x107c21a8d6f1015 0x195c39a84f30a66 0x35f43c389171326) (w 0x1dde4d285050eeb 0x174a3bcc965033d 0x173458f877f8b0a 0x26943bb8ad90882))) (q (q (w 0x18bc57847998a0a 0x17342f6879b963e 0x264c2208693089e 0x1e642a1878715b2) (w 0x1dde3bb89a50a0a 0x154c4db84ad0add 0x44c09d47998aa2 0x32454c411381d2)) (q (w 0x35b41be805914ee 0x209c45588950fce 0x20a202cc803116a 0x1aac0608d7b00ea) (w 0x11c0d3811303be 0x111c64287a70022 0xd744098a4d0882 0x16458f8113916a))))) (q (q (q (q (w 0x26943bb88ad110a 0x16e457840598a0a 0x10bc58e85208eef 0x2e523d1cb350a82) (w 0x16e46b447ab8756 0x1f8e1da87ab0f7b 0x1bfc28e8777076d 0x1643f187f58a3e)) (q (w 0x1fde2428c2e80b3 0x201e2a18b1d185d 0x250a410c58f163d 0x12ca3acc4af0eb2) (w 0x1d6430087f70eb6 0x1804403835d1306 0x18043138db11042 0x16602c8ac900b2))) (q (q (w 0x22d40f4863d1235 0x25a0f4c77506ba 0x22d431e899f00c2 0x18f469040618c7a) (w 0x102e31e840a8eb7 0x18f445a477586ba 0x1d1c0af8ba08fef 0x15b468385ce900f)) (q (w 0xb4406c84b30ace 0x14843c784651bf2 0x1cb429042d18e5a 0x7a2414c6071043) (w 0xb440fa882900c2 0x17d20f4c35d0a0a 0x7a42a18c1f0e7a 0x20820f4c7ab06ba)))) (q (q (q (w 0x1ef402c81e9090a 0x1a4a0f4c7ab076a 0x17c4398844f0e42 0x6a43048df9067e) (w 0xe6c1378c550356 0x14141cb896103be 0xb461ae805903d2 0x3645cf862f0be1)) (q (w 0x15d4019811f041e 0x442c283c70966 0x36454e84b2841f 0x17b460f85f50c5e) (w 0x26dc58f820f0a86 0x364227875c81b3 0xd740f4850505a2 0x1f4c07c8778841f))) (q (q (w 0x2bc4683863d03ca 0xe6c18c8b1f0352 0x26a41ae839712c2 0x1b5a168c99f02be) (w 0x2c7c59187291b06 0x155c2f38747100e 0x1dd4030809d089e 0xb440fa801101b2)) (q (w 0x141410789a9133e 0x3661ae81e900b2 0x22d458f863d0225 0x7a428280d9115a) (w 0x44e3bb8b1e81b3 0x3660f487f501b1 0x1df45678b090d55 0x11942a185110412)))))))) (q (q (q (q (q (q (q (w 0x340c39685210f1e 0x35a20f4c7ab076a 0x5da107c7ab0c5e 0x7a40fa820f00c2) (w 0x7a61da835d0a0a 0x7a2107c63d02ed 0x1643d583b50f7a 0x77c62a41e981b2)) (q (w 0xb465058d0312c2 0x1640f480d903f2 0x1842ab879a83f3 0xb440fa850503f2) (w 0x1fd402c81e901b2 0x1d64259406183d2 0x16242b383b7090a 0x2e2c5638543085e))) (q (q (w 0x290c04d83491a82 0x18044c18db10c4e 0x1661ae805900c2 0x1864db8b291179) (w 0x208204dc5c50ba9 0x2c7a06cc0590916 0x16406c8961138e 0x3662458c2e80b3)) (q (w 0x1ff40f4cd870f0d 0x1df20fcc88d0fc2 0x1e12168c2c50492 0x1c7c5de433f888e) (w 0x15c044810a8a23 0x1c8421d84ef083e 0x111c29987310dfa 0x1ffc3f987950802)))) (q (q (q (w 0xb441b9410b9016 0x82c5fa42d186ea 0x159e39181a089df 0x294421f844f1581) (w 0x131438345e78802 0x83408e8a348d27 0x1b40b481c0841b 0x1eba36bc915147a)) (q (w 0x12d422380f30bce 0x42c5268ad91892 0x15da085c63b0e02 0xdc2383c3cb0416) (w 0x144449381690382 0x83436b41698e3e 0x5b60b6800c8a23 0x70238fc0f91b55))) (q (q (w 0x24cc3e0472384aa 0x10bc213898a8e7b 0x7bc6c188088e8f 0x1e243298a710606) (w 0x1efc5ef8cc48eb3 0x1d3a3accb690eb2 0x1d64445885909f2 0x36d23a7c7890ca6)) (q (w 0x35923acc4850922 0x12142488b6d1486 0x1c9c53187fa8ebb 0x110c3494775922e) (w 0x107c06785330a62 0x245c398872705ea 0x126443f8a5111f6 0x256443d88750a0a))))) (q (q (q (q (w 0x1e6e570887a8f0b 0x36630080d91571 0x147c58f84d50d7d 0x1e14300879b01b2) (w 0x21dc2eb850512b2 0x63a06cc05910e6 0x1f7c3fd89170e4e 0x21fc31e887b10e6)) (q (w 0xbe43cf46bf80b2 0x18f435f87fb067e 0x21ec200850510fe 0x1b1406c805910e6) (w 0x1e163f186bf81b2 0x16435f88770226 0x1eac43b87bc8d7f 0x1e163fa87848f37))) (q (q (w 0x1ef658f84d51291 0x2314444863f00c1 0x25946d54061915a 0x233c0f4880e900f) (w 0x3fc6fd41e98fe2 0x1d941ec84c51326 0x204c526878714ee 0x8c02b8c509053)) (q (w 0x349420f838504fa 0x32c1c886bd0bce 0x1c044fe899301e6 0xd8c53886e70d9a) (w 0x294434b863b0f0e 0x3fc599427d8646 0x303c17a8533020a 0x1b9446a8735033e)))) (q (q (q (w 0x40a17ac14d0dbe 0x1ae422082a3013a 0x8542c386910ba6 0xe141c18b730ece) (w 0x1c9417a83950722 0x20cc45d880b029a 0x14dc15382c504fa 0x12443c784650916)) (q (w 0x324c396852108ea 0x1a4a081c3230a0a 0x29340ac8443088a 0x1f5452888291026) (w 0x126408187e90fda 0x14140f485d70a0a 0x249c23285208207 0xa3c27782550e5a))) (q (q (w 0x16408181f883d3 0x40e35f8505134a 0x441e58cd3124d 0x7940798c850966) (w 0x1cd435e83050a62 0xc8c36f86e50d86 0x11fa0fcc2a7116a 0x1ccc26488e70afe)) (q (w 0x11042fe85330a7a 0x19442e9874d0eda 0x2dcc15582150b0e 0x7e41c883850706) (w 0x1244232848b058a 0x1cb42908475090a 0x1f9c45a88850646 0x141408188ab104e)))))) (q (q (q (q (q (w 0x15644d286bf0bae 0x1e740f4883e8207 0x256c19f8083013a 0x10043ee85050ff2) (w 0x1afc081886710be 0x1eac34d4103934a 0x1484215850500c2 0x1860818543163a)) (q (w 0x182081c0f9100d 0x16146a840618fc6 0x7a60b4820b0e0e 0x16dc622810b0f4d) (w 0x42e5b48a59053a 0x42a0fcc90d0ea9 0x5ec0f481f50022 0x164c705410b934a))) (q (q (w 0x2cf42828c5d0012 0x42c0b489a50a86 0x1844b08b1f00b2 0x40a13ec5050d7e) (w 0x231c3e782f583de 0xa043a743859016 0x1f1a140c9a514a2 0xa04457880305ea)) (q (w 0x219a17ac543070a 0x2da417a885f0502 0x150c13e81f50022 0x2c7c02c85050216) (w 0x42e03086bf12c2 0x2cfc59e8dbb0011 0x5a40f480a10a86 0x16e44c5427d92c2)))) (q (q (q (w 0x2cf42c6807285eb 0xe161e3854111d6 0x258458f87770215 0x2c8c140410b80c2) (w 0x9f404a81f50022 0xcfc31d87a113fa 0x1ff44d2888d0802 0x13e408187c2812b)) (q (w 0xbd40fa801103de 0x8f420883851116 0x21643fe80951682 0x258458f810b110a) (w 0x1afc030851f0a0a 0x11ac2f5829680c3 0x2f3c31e87d2812b 0x8f64cf89a90217))) (q (q (w 0x274072c0e51015 0x42a13ec43d0872 0x14cc4cf89a9013a 0x7d413e86fd0e62) (w 0x110405a83b90522 0x161c11385d30aea 0x119415382c50efa 0x14140d7872d0a42)) (q (w 0xe5c4e5831912c2 0x42e35f80610736 0x2c74290842b0d35 0x1eac4b0810b0a86) (w 0xe5c62d89468217 0x184025810a84fb 0x8f456d404b8d7e 0xa9c2e980830882))))) (q (q (q (q (w 0x315458c85931b76 0x317418c839b167a 0x5a40f483970a86 0x1844b0804b163e) (w 0x8f456c410b8d7e 0xd642c985d30882 0xa9c16283970632 0xe6c0d58b19188a)) (q (w 0x2c7c282810b03ea 0x1afc03089610096 0x12e030804b1be2 0x1484213842f0b59) (w 0x1f8c0254061963a 0x2cf42d3838e8217 0x12c3fa810a8357 0x30bc245875c8097))) (q (q (w 0x7a66a083ba8217 0x1bb2085c6010215 0x2fcc0088a4318b6 0x1afc1da810b09b2) (w 0x12c362804b0c02 0x147c4b087bc8217 0x12e02586010216 0x21ec43f863f0ee9)) (q (w 0x21cc282886d0fbe 0x317440d410b80b2 0x2bcc37b8119137a 0x1e7c22585b70a86) (w 0x21b431f87fb067e 0x2c7c43d840110fe 0x141443b88730216 0x28f2085c04b00b2)))) (q (q (q (w 0x1d64410423d8d62 0x2882140c04b0216 0x32545a4825f0022 0xa0436b8915047a) (w 0x42e025810b0596 0x21dc08980590f36 0x1982089c10b00b2 0x7cc1f08a350402)) (q (w 0x1d1c2d88dcb04b6 0x1e8c290842f084e 0x1d6424c83b500c2 0xd6a030c04b1b3e) (w 0x28d403b82010356 0x1b5c48a811d1692 0x44c030851f0dfe 0x1f7a03bc04b0216))) (q (q (w 0x1cc4390818f05f2 0x1e7c11d83a90a62 0x10043fd863d067e 0x21ea085c87f0a0a) (w 0x164439810b0f0a 0x12ca085c04b00ee 0xcf42a1856d09c6 0x192408d86cf16c2)) (q (w 0x30bc3d58297012a 0xe6a04ac7590596 0xb2c03b80951632 0x103204ac04b0216) (w 0x144436b85a1023a 0x367c12b80611632 0x42c1658371012a 0x2b24030c04b00ee))))))) (q (q (q (q (q (q (w 0x8f40e2407781b2 0x36d42358151041a 0x120c18940958c02 0x150c6cf8d611306) (w 0x5441658db5012a 0x10bc56340958c02 0x21dc03b8aeb09aa 0x12c0308601012a)) (q (w 0x3cc11b404b80b2 0x70202cca7111fa 0x18618b8c950236 0x2e0a03bc28f03e9) (w 0x4343fc409592ce 0x29d425040d98daa 0x43604c82ba8217 0x2192089c6031485))) (q (q (w 0x46e4518809189a 0x5463db8c4d0f7d 0x21cc43d871b0fbd 0xbe01782128357) (w 0x7ce1a7834918a9 0x8361468c03051d 0x1bd211bc08d0345 0x2dba11dc4c70996)) (q (w 0x333c315423d8b86 0xafc6aa425b8672 0x110c28485328503 0xcfe07a864e85eb) (w 0xd3e19c8ccf1bcd 0x4cc219842f0335 0x1baa099c4e1076e 0x30821c2c479019e)))) (q (q (q (w 0x31c02e80230432 0x68c0d08287050a 0x8e171890d0d66 0xe4a02ec5bd16dd) (w 0x8e37383950046 0x3d409480c5033d 0x86615480b8818b 0x314a096c12d01da)) (q (w 0x302142c34d068e 0x692143c13b1636 0xcdc62942e3828a 0xeee48681a2876b) (w 0x1921f0c4cd0a61 0x2ee444240658c7a 0x104604f8b3e881b 0xd6a213c2090aed))) (q (q (w 0x115c527442b93a2 0x11d619b83128867 0x305223cc1730a49 0x19fc44585cf0a72) (w 0x223c446853f04be 0xd9223fc591046a 0xd9632085d11112 0x120e041809d1321)) (q (w 0x52c4b645119356 0xf7422c45218562 0x4ac29783ff080e 0x19ec39884f309e2) (w 0x1a1c46a80271326 0x29143bc8a690d0a 0x2892013c4bf01f2 0x221c013814502be))))) (q (q (q (q (w 0xd942dc888d103a 0x148444740278c82 0x1f841b985f110da 0x221428d84fb09ee) (w 0x18d42828641004e 0x27c46948e3c804f 0x2c7c1b98987090a 0x35dc2c7886d076e)) (q (w 0x13544428ab90c4e 0x3e401388830a46 0x16e444685c30aaa 0x1f0c175831906ca) (w 0x269419c88590696 0x369c31a85050c82 0xa6a013c6410ffa 0x9c31584d516b6))) (q (q (w 0x170c2aa89a51b4e 0x15bc635402786ca 0x79450e429b8772 0x26940fa8d070cfe) (w 0x9c63185b9111a 0xf7632083650b8a 0x210c147885508fd 0x1c4c3a189fd07ba)) (q (w 0x128c0a28083189e 0x14fc14d8a691356 0x318c2c885b9111e 0x26941b285c5004e) (w 0x220c3fe80fb097e 0x15d4635429b8c82 0x346411385110772 0x318c2c887fd0536)))) (q (q (q (w 0x26941b285c5004e 0xa6e3208883097e 0xee418289630945 0x5921eec575054e) (w 0x7e42ce43ff96b6 0x222c3d08539046e 0x14fc2e985710896 0x89c07c83b7111e)) (q (w 0x100442c860b0c02 0x1ff45ba86270c5a 0xa6c29184d5110a 0x318c2c883ff0f86) (w 0x170c2dc888d004e 0x15542da86410b8a 0x203a013c9a506ca 0x2414941f981c6))) (q (q (w 0x30941474293801a 0xd4c1a58bcc8537 0x101e1be8bbe86cb 0xa2222ccc7f15a1) (w 0x2da427c447f92a2 0x42e158810a89e3 0x4ea27cc2b10611 0x2de429f451181e2)) (q (w 0x14862c88997155e 0x14ca297c0831381 0x14bc148456d929a 0x16361a186748aff) (w 0x168655b83e30add 0x16922d3c24d1799 0x8da2d2c1b9037a 0x29ea2f3c7b501f6)))))) (q (q (q (q (q (w 0x2c1441245fd829a 0x95c1468c090ad2 0x28401f80be8c07 0x252c49482c28c83) (w 0x1986516863a8c93 0x1a460208b0700a9 0x110428280bf19b9 0x50c25a88f70a62)) (q (w 0x24a4016804303ae 0x3cc0cf88d50e62 0x297401381451002 0x164c11946938d22) (w 0x24a401989290086 0x229420085608d37 0x2e43d2808d0b7e 0x1a6c1db8637085a))) (q (q (w 0x1a4c07681890316 0x10c0b8889d1142 0x1a243808929005a 0x200434880f3033e) (w 0x9b4508442d828a 0xe441ca83050d27 0xc641a680271106 0x235432986df085a)) (q (w 0x227c079819f0d0e 0xd74400817b1046 0x854348885d028a 0x1a6e0138916885b) (w 0xd3452e46b18cae 0x2c7c67384de8d67 0x2b9c3d246bf87ca 0x62409d46cf9002)))) (q (q (q (w 0xe436780b70d7e 0x200445081a10106 0x1a444948043028a 0x10b43588353044e) (w 0x228442446b18d66 0x22a44b9861c8d7f 0x1a1c473861d8d7e 0x51440080830342)) (q (w 0x17dc0a084b5004e 0x4e40c586370c6a 0x24a4021842d0d62 0x187235fc6910d66) (w 0x187625a80270ee2 0x1e9430e88d515cd 0x18dc0a081451002 0x4e40c586350bee))) (q (q (w 0x24a4021842d0d62 0x2eca30ec6910d66 0x1afc30e80b907d6 0x3b40c4818b0c6e) (w 0x10b435881390282 0x1a4449488a10086 0x10b60c480b68317 0xd5e31282f306ad)) (q (w 0x20942e488d30181 0x187645080eb0312 0x1a1c45489730ee5 0x3cc099819f09ba) (w 0x12341ab861d0272 0x9c0a288a10bee 0x6340604133896a 0x228409986351636))))) (q (q (q (q (w 0x62c4008929007e 0x10b409d41338d22 0x6840cf808301e6 0xb409d442d828a) (w 0xfc06080bf0312 0x187607682a8891b 0xbcc6f546259142 0x18d431281430336)) (q (w 0x123422085330a0a 0x23543988027007e 0x62c4008133085a 0x4ce3488929007e) (w 0x18da0cdc3570c65 0x110405c818d831a 0x2004079802d11ee 0x1a44494803f028a))) (q (q (w 0x2e625a8133004e 0x6241abc2a90181 0x24a401f88a101da 0x2e40cd81388313) (w 0x4cc0c48929007e 0x2da05cc6910316 0x2e409d802d031a 0x24a401f81330312)) (q (w 0x69c05bc2f90d22 0x2b605880ac8173 0x235436f86930721 0x3cc0d18a5711c6) (w 0x227c0a1813b0632 0x5ec1ae885d1046 0x1acc4418027042a 0x2c6041880100aa)))) (q (q (q (w 0x22840e8807506ad 0x11405880e901da 0xfdc5a54133834e 0x50411782a90182) (w 0x3b4099802d0062 0x1140d388a10162 0x4e407684de8163 0x302099c22f07e2)) (q (w 0x2b203dc07b0892 0x1dea056c1a70c3a 0x4cc30f80f30776 0x25cc05685d30af2) (w 0x228403d8b5b1152 0x1acc0138045034e 0x2c425a80830172 0x2c6c0ca407b9002))) (q (q (w 0x36ac4c840ad9142 0x50c09d822701e6 0x3b439c890d015a 0x2fc22082a915da) (w 0x220c02281a71142 0x1ec40080b90d66 0x15c16f8b9c815b 0x68c1828307003e)) (q (w 0x2ce439c890d0d9a 0x9b40ca85050a66 0xcba058c3950722 0x15c06681670c9e) (w 0xc141838533003e 0x1b0c39a81a3033e 0x2c436f86e511aa 0x2fc26484c50882))))))))) (q (q (q (q (q (q (q (q (w 0xc641a980f31152 0x208c44f81430276 0x5ec1ae885d1126 0x9c0228215034e) (w 0x2e402a86b31106 0x2b425a807b1002 0x69c03d80bf0c4a 0x326c4a5407b808a)) (q (w 0x15403c819101d2 0x2fa056c1a7016e 0x1d432440b19636 0x2dc41280eb0322) (w 0x2b402a807b034e 0x1e44e88824815b 0x1ec0d380b70322 0x2c467540bf80aa))) (q (q (w 0x64403c8825017e 0x2dc03d88a1032a 0x2fe056803f034e 0x3ac41280790259) (w 0x69c03d88a1017e 0x209403c8218817f 0x69c45080ed01d6 0x654058813a8183)) (q (w 0x2b401f80bf0182 0x69c05b807b1142 0x24a45c78120815b 0x2c60568055005a) (w 0x187c1368223070d 0x1b9c47383950722 0x220c29887390e66 0x12d418c88a9004e)))) (q (q (q (w 0x4e416d8cf1068e 0x1e405788250276 0x6540c885050862 0x5ec1ae8823113e) (w 0x2b402a807b034e 0xfc1ab40b18162 0x32744a540b79142 0x3ac4128079016e)) (q (w 0x2e405880ed01d2 0x1540d3807b015a 0x2b624980f080f7 0x2c61d683eb0a21) (w 0x67a05bc4150355 0xc41e640b9828a 0x3061a48396817f 0x3364c18b5b1641))) (q (q (w 0xa32076c9db060d 0xb52017c28f005e 0x31dc22c40e181c2 0x4ce12b8c58825b) (w 0x217209cc7510c65 0x95c4f6414386c6 0x9f45cd8e2282cf 0x220c0c4c3970632)) (q (w 0x1520a1c0550286 0x2bfa0c4c63d0312 0x2bdc35e418b8446 0x167c22185db0de6) (w 0x18cc28285b515b2 0x186c26285f70c6a 0xb6c2ad818b1746 0x15644498823113e))))) (q (q (q (q (w 0x1a5c36687710e62 0xe44136863b13fa 0x2fa0c6c8fb0dbe 0x1254148857307c6) (w 0x209205fc58703fe 0x8d412480bf031a 0x2294453885d18b2 0x18f40a1805502ce)) (q (w 0x18540c489731106 0x167c2da86388287 0x18ec4fe8c59046a 0x18f40a188a30a72) (w 0x59c45288a71142 0x8142e7414380aa 0x9242cf85b51792 0x27f402a8c59046a))) (q (q (w 0x14e436280270c76 0x13820c4c8a51146 0x2ae41a583e50916 0x1154412860d0c52) (w 0x19fc2c18c5b0ade 0x59c0a188a90312 0x241a0a1c055114e 0x4e20c4c61512e6)) (q (w 0x151430182570b72 0x50e02a81430a7e 0x1ec3f288e90dd1 0x25cc580855b0722) (w 0xa6414a8a171152 0x211c4498823113e 0xe2c28288a10552 0xd8c50b88a880f7)))) (q (q (q (w 0x1cc436f885d00f6 0x141445082a911f6 0x50c220890115b2 0x14344a38b0080f7) (w 0x220c0c6c3970d8a 0x110402a890100f6 0x2804370801a80f7 0x1bd44418663053a)) (q (w 0x11f420b83d5031a 0x10ec21e8ad91202 0x1c0c03d87a5011e 0x245c36f86670e62) (w 0x224c44f805511f6 0x11040a1884710ba 0xd6203dcdb70037 0x251c22c822f1986))) (q (q (w 0x143436285d3072e 0x50c03d801b00aa 0x29442ec859c811f 0x18d444e85050802) (w 0xedc0c486110b36 0x12542c288a9104a 0x171404888a3133a 0x17442bc85b50b86)) (q (w 0x229c450885d0ba6 0x27f43a188a50036 0x50c423807b0c76 0x16e43c0401b811e) (w 0x1ee1c78c7f13a2 0x9c362863d1151 0x24cc400401b8036 0x18f429a8739121a)))))) (q (q (q (q (q (w 0x20c3e288a91602 0x24631e8e22811f 0xe5c18c834d1602 0x50e36288a9104a) (w 0x316c1cb80111395 0x328a0c4c6c500aa 0xdcc31a85f118de 0xb140c8c609031b)) (q (w 0x15400d81890286 0xb4465185f08287 0x62663781d9058a 0x23a0cdc4010cc1) (w 0x6c44e384470276 0x227428d8977015a 0x28401487a50336 0x9544a58ca91b76))) (q (q (w 0x6244128c59046a 0x31bc2da85b9114a 0x9c45086350c66 0xfbc0d880b08053) (w 0x2b65988502811f 0x5c40b9831d011d 0x2c040cd889d015a 0x1104154853d0826)) (q (w 0x18bc1db85930ba6 0x9c45085b50b86 0x8d430385f71152 0x316412b88a504aa) (w 0x182441286390c12 0x228442e89730052 0xa60a180550036 0x2db2047cccb1485)))) (q (q (q (w 0x23c41282d11946 0xa43008bb718de 0xa602a801b1142 0xaa43d2856d0ab9) (w 0x18dc2e885050882 0xaa42e940ad9142 0x1e2c2ae87a50163 0x170c0c4c3b70b26)) (q (w 0x180430388a9015a 0x9c00d88a110ba 0xa442381431106 0x10bc45081888357) (w 0x62642386330c6a 0x110418184951475 0xa9c34b8ad90d9a 0x14140c484850be2))) (q (q (w 0x22a20c4c8470c6a 0x622047c8a1011e 0x9c31a808f0646 0x50c441885d0036) (w 0x23e01488250356 0x23c16285c704e5 0xa601480550036 0x22a2047c9190605)) (q (w 0x2b1c3038847015a 0xa42e28b7318b6 0x9c02a801b10ba 0x11ba00dc1431106) (w 0xa624284fd01be 0x1baa02ac347072d 0x2b14065847700b6 0x743938765109a))))) (q (q (q (q (w 0x29dc48b86570342 0x2b6452683d90296 0x12dc25d86f4803b 0x2b63b88a6080b7) (w 0x5413682e713ad 0xe5406281290442 0x3161c881a30256 0x157a06fc02714ed)) (q (w 0x2a143a084b51452 0x4a61df85390f12 0x9a0a1c0270f0d 0xac454d41898a1a) (w 0x81628d81ae8357 0xc7c1bd89390341 0x1e0c48681050636 0x9c34b89c114b2))) (q (q (w 0xde432542198716 0x9f60ce895706d2 0x29dc538876f1455 0x1a5c32c854704fa) (w 0x24c04c838b004e 0xe5410c837b063e 0x9c47d86df0726 0x3e454342198716)) (q (w 0xb160d38cb884fb 0x19f216ac257051d 0x2cc09e42e7822a 0x2c6c0aa431d827e) (w 0xc3431081c282ab 0x29dc12f86a8863f 0x185401381f91676 0x1492197c1d70d8a)))) (q (q (q (w 0x1d840c1434789f6 0x50e013814314ee 0x3cc197827f0011 0xc341f6831f1386) (w 0x4c415e81c3075a 0x4a44054131861a 0x9c40688011012 0x60e36280268253)) (q (w 0x9fe3db84bf150a 0x3124197c397004d 0xc3408a80f304fe 0x60e0c18c4884ff) (w 0x60c40043499012 0x474079834904fe 0x4760e1831f03ea 0x2d144bb8b1f02f1))) (q (q (w 0x162c29f8d4116be 0x4c408e85770aea 0xaf416482cb1386 0x70c01a830f061a) (w 0x47625f8790806b 0x220a098c64f00b5 0x50a0bcc88f081a 0x51403785f70b62)) (q (w 0x93c3358ae50c66 0x38c0eb85c51976 0xb2c153880d0d8a 0xc344e1803501e6) (w 0x51436280de80df 0x37e4e181d70cd6 0x1342e184490ba9 0x8cc1f98135143e))))))) (q (q (q (q (q (q (w 0x1df42c887450c52 0xc3c07982bd01be 0xc344e18035000a 0x121c239403580de) (w 0x292026cba90c56 0x83c689406f804e 0x29619d83351a42 0x12a06fc38f072d)) (q (w 0x18f447941358a46 0x2c041cb83190bee 0x284c1cb833d026a 0x18cc31b850501be) (w 0x17b427b822481bf 0x340c62a41438f1e 0x60e06f8a0b0aaa 0xecc48689210f6d))) (q (q (w 0x35e434b84cd0752 0x17140c141c38c7a 0x231434040df81be 0x340c690418381be) (w 0x37e06f81831416 0x37a0c1c2c108e9 0xe7c5b940df83e2 0x6260c481df0b8a)) (q (w 0xc4a0f8ca0b0471 0x622107c0f31606 0x2940f8418998f2 0x5dc31e88c50312) (w 0x340c06f81f50d8a 0x89c4e88bcc814b 0x31540fd82b881bf 0x6261078a7682ef)))) (q (q (q (w 0x2b420f8c0350629 0x12f4298420f83ba 0x7c60f88310844b 0x15f2100c2010686) (w 0x119c2f8424f8aaa 0x24340d2427f8c0e 0x19401341a58e2e 0xb06052802680cb)) (q (w 0x11c20a1c1350285 0x76c1ff42c9866e 0x5564b08154861b 0x62a187c9611611) (w 0x77403d418b8a96 0x1261d6804880f7 0x87218fc3a50709 0x69c05e421d874a))) (q (q (w 0xcd631f8b2c817b 0x2f2024c44b0091 0x77409640bd82de 0x5d60ba86c0825b) (w 0xaea19dc9f50ff1 0x2b4c1c18057003e 0xe445cb8aa91b36 0x7e373890d0d9a)) (q (w 0xa2219ec24f0c6d 0x18c21a4c5a30c8a 0x155c2aa88c10096 0xe0e4b0826886af) (w 0x1ce0398d110019 0x7c21c2cd6d08a5 0xcc43e7438f83ca 0x8fc18c8983119e))))) (q (q (q (q (w 0x116c1b583910956 0xb06052806f0582 0x101a1b5c5b509d9 0x35f411f84010a16) (w 0x200c40587d50ff6 0xdf41b586368727 0x1b4c50186df0582 0x35bc34288d50cae)) (q (w 0x1bc1c980b71ada 0x29409a852303ea 0x267c1f0880e816f 0xdae05287f88583) (w 0xb5665089e905a9 0x24bc2e884250b61 0xeda1c9c5bd049a 0x334c2e1892708ca))) (q (q (w 0x173c1e383cb1a0e 0xe7e2c389a703fe 0xea63e380f910bd 0x31621ddc0f914e1) (w 0xc9c47e43c784aa 0xc9c5db880e8797 0xf3634b86cd0606 0x348a1f0cd3f0c6d)) (q (w 0x2c8c68043e582be 0xfae3cc8b1d026a 0x3c21f6c24d005d 0x682078c96f0d8e) (w 0x17d21f7cd6f08c2 0x2dd2167c46b059e 0x2c05143f189aa 0x34c36343f3800e)))) (q (q (q (w 0x111c56c40ef81de 0xb7616e82ba87ef 0xf921ffc309060e 0x18f422787871326) (w 0x315c40d8d21183e 0x3e3b3800f0556 0x323c21d80210c85 0x23f41ef85271302)) (q (w 0x32dc52e833b0c36 0x1fe436c87b70022 0x58c3ff880503f2 0x1c0c0af8d7d02c2) (w 0x141c3c488e7122e 0x1e1c50185a50a12 0x26421d41618802 0xcd44c085270c86))) (q (q (w 0x297443683230ab6 0x1b643e08011196e 0x21fc20a81e302b2 0x1fec437887510ae) (w 0x142427a85a502c2 0x1c0c39a88e70a0e 0x1e2452889931406 0x5862008787122e)) (q (w 0x1f4a0b1c39d0e1d 0x1ca4486816314f6 0x26a443f815f07ca 0x584013899f0c7a) (w 0x1c041de8c8e82c3 0x1a2429485070a12 0x58e07c88dd1aee 0x441ce83f3051d)))))) (q (q (q (q (q (w 0x21fc46181630fa6 0x267c4da863d1352 0xfca0b1c0c3004e 0x2c6147820d0162) (w 0x21fa0f1ca0d0851 0x78c3e088570db2 0x239c058801103ea 0x58c3c387891406)) (q (w 0x113c60f800b04c2 0x345a0b0c5d702c2 0x14242018a870ab6 0x225c37884f50a0e) (w 0x18f40af88331176 0x2c13080b082c7 0x58c2278c1f0163 0x239c36c87cf0022))) (q (q (w 0x245c3c489930e6a 0x21ec467863d0f0e 0x5860b0880b10ce 0x11f44ab83fd1301) (w 0x1b8c2d181638ab6 0xaa42da8ad91202 0x8ac2e985cf0882 0x8d4130805319a6)) (q (w 0x245c39a87871406 0x58c21d41e38c7a 0x11043718ad91202 0x20c2e98053013e) (w 0xa3c10681fd037e 0x4405881e3051a 0x1cd447386d90f8e 0x18f448b87890e06)))) (q (q (q (w 0x200c42f8873116a 0x209c44a88ab1162 0xd5c09a849902c2 0x2c7400785230bae) (w 0x180429185d706ae 0x4d469d83eb07f6 0x171455e852a801f 0x2c61f5813503ae)) (q (w 0xaa462281c311bd 0x7d4008869b0cae 0xc540798441014a 0x173c295822b045e) (w 0xaa471241618ba2 0xd6c11c4163876e 0x18c05b41c3814a 0x440528135188a))) (q (q (w 0x5842e181c302c6 0x5dc00881f501de 0x175c1ab83eb163a 0x3e00780b10a46) (w 0x180404a8a410ef9 0x4d4058800f131a 0x148c2eb8357163a 0x18d2007c13513e6)) (q (w 0x4643e540b1826a 0xcec40740b78022 0x148c5be800e82c3 0x58e09a8bb6801f) (w 0x6c20f1cafb06ed 0x10c01c813b0142 0x78c12a81d103fa 0x3c1678b1d01e2))))) (q (q (q (q (w 0x2c42f584ad095e 0x66c40540f18022 0x20c0d088030363 0x10c0a282350072) (w 0xdcc1b885b503fa 0x195c078863702d2 0x12bc09a8027122e 0x3c00882d5095a)) (q (w 0x10e05885eb0a46 0x148c02186b3052d 0x2c42f5800f059e 0xb3c29182968087) (w 0x12403140f1801e 0x1260eb85c3076e 0x10046d140638c6e 0x245c31e87d9116a))) (q (q (w 0x6c20b4c1a10cae 0x11040b48803133e 0xe404185d31916 0xe5c113822f045a) (w 0x5140e8823500c6 0xdcc4c383710b6a 0x10c07780f10c6e 0x175c1ab8b1d026a)) (q (w 0x58c00782cf0a46 0x2c42f584ad095e 0xaa41f1844c8073 0x10e2e785d30b86) (w 0x148c2eb8357163a 0x267c02c880e80c7 0x31140a281690ff2 0x97c22082a906ea)))) (q (q (q (w 0x32a40fa8b7d0ba6 0x148c2eb8357163a 0x291c2fb85f5054e 0x17b418c8163001e) (w 0x295a02cc0630966 0x16439788170906 0x291c2fa82a7059e 0x12cc0798319001e)) (q (w 0x4408f405980c6 0x12cc02c80050d32 0x89c117863700c6 0x291c0eb82cf026a) (w 0x3a02cc00f0072 0x45c1e385f5124e 0x18e00780390022 0x97c1ba80491a51))) (q (q (w 0xa4431b8b7d03ae 0x175c1ab8135072e 0x3bc25880590a46 0xb40198005163a) (w 0xe45238063023e 0x10a019c00f059e 0x18dc2e183b70b26 0x148c2eb8357026a)) (q (w 0x2c7401c80330966 0x1efc0f7808e8067 0x133447e40398f9a 0x7bc1e6404990d6) (w 0xe402483bb1012 0x134a01cc02709e2 0x18dc2eb83570b86 0x1262918033026a)))))))) (q (q (q (q (q (q (w 0x138a02cc1d70435 0x58c58e8049138e 0x17dc01c40338066 0xd640fa83970c6a) (w 0xf2a01cc2a70596 0x1eec5f6863d099a 0xf842fb8d210386 0xe600880390bde)) (q (w 0xf8412482cb005d 0x58c019803904d2 0x175c1f58357001e 0x18d2007c1350a46) (w 0x1cf442b40338bd2 0xe648b890f0cae 0x4d40078d3b1a81 0x18e5e9843a8093))) (q (q (w 0x23e0fa80f91891 0x27404780390f8d 0x4433403983ea 0x27401c885f10ae) (w 0x133419a400183ea 0x1ff43db880f011f 0x134408940b189e2 0x3c609a8b1481df)) (q (w 0x80c09a8033062d 0x12400780f10a86 0x8bc01983108227 0x80c08984b10aea) (w 0x3c42a18049026a 0x186442b4033801e 0x44e3fc885f10ce 0x1fec200823f05b1)))) (q (q (q (w 0x9ca08fc80304a6 0x4d40b1c6350bd2 0x150c2a8839f03ae 0x6c602480f1001e) (w 0xe601380390161 0x3bc29089c70129 0x6c408981350072 0x15441cf81f50022)) (q (w 0x150c2ac80330092 0x175c29180f1001e 0x18f419981688067 0x2940fa809d0002) (w 0x44cf811e8003 0x440fa844102c6 0x15645cf839f092a 0x4d429185d70a86))) (q (q (w 0x1b140eb85510a6e 0x6019800f0092 0x4007855108a1 0x150c6718df28003) (w 0x4d45e8400f83ae 0x57408640018002 0x9f453b8a711382 0x15ec0c5403381f2)) (q (w 0x16b412785b28073 0xb2434182fc8093 0x4244044095866e 0x29400d40b190ca) (w 0xbc00840418082 0x3c62bc892c81df 0x128424f83bf0161 0x1edc198880e821b))))) (q (q (q (q (w 0x47e18c8d310227 0x4d60a082f10275 0x290a09dcd6d08c1 0xcc3e841638c02) (w 0xce43488b31132 0x1de041809d00ed 0x357a0d8c4c30159 0x70e343865315de)) (q (w 0x7463e383211109 0x64a0f1cda1111d 0x7f616b80dd01a6 0x7a210dccdf03e9) (w 0x20c10d416382c6 0x245c32b89c11b56 0x86e24189c083d3 0x1e9a101c20303e1))) (q (q (w 0xcaa116c7af0336 0xdf40528891004e 0x21fc0a580a51122 0xac01342398fe2) (w 0x2b9c28587b3003a 0x1f4c0208523116a 0x8e44358a7b1552 0x52c461883b1136)) (q (w 0x2a5200ec7f110fe 0x35c4ba42398f96 0x14e443c4253859a 0x1804066425f90f6) (w 0x9a61188ab0819b 0x20343d8808b0045 0x29143e840239132 0xf0214bc80d114e)))) (q (q (q (w 0x2e9446542cf92ce 0x258411c42f19146 0xc5c1178d428623 0xdd218bc553062a) (w 0x1c5425040b98172 0xcce0038cf88657 0x25e013863d012d 0x42a1abc1150665)) (q (w 0x8d41b6410b88ae 0xe7e07c88dc86ef 0x6e40de8d251065 0xeee5f389388373) (w 0x2944348aef14ad 0x1702045c7b10116 0x6a448b86570a46 0x42407c88a70fa2))) (q (q (w 0x29443480650116 0xe6c42982a7101a 0x19462488528117 0x29443487d101f2) (w 0x22e406808b0056 0x29da0d4c2850731 0x203407c806511ca 0x1f4404580a510d2)) (q (w 0x3e44e0408b8022 0x27403280a510d2 0x79c6f887ee8733 0xe643e889170cae) (w 0x21f4032880d013a 0xe2045c8530116 0x9b424083db0886 0x23f45d1890105d2)))))) (q (q (q (q (w 0x20dc57a8c9714b2 0x223c19880271132 0x229a01cc7d1099a 0x214c291880d07ae) (w 0xe663e8808b004e 0xb7c181827b0335 0x2bd414a8299070e 0x233434b86cd0dc2)) (q (w 0xd7431b85b50b72 0x142c28288bf106e 0x9c44788530642 0x9f440643bd8116) (w 0xef443e808b004e 0x7bc16f830284fb 0x296c37a88c90ca2 0x110422182950532))) (q (q (w 0x234426384cb0ca6 0x1e2456c86e115ea 0x226441b8039149a 0x1f444298321117e) (w 0x9f40458027111e 0x9f61cc87d11166 0xb7e2e2874b0ba9 0xaa456c860b1519)) (q (w 0xd0c62982df0882 0x22c01388c10672 0x33442658dd485bf 0x14c4528841f098e) (w 0x18dc6258505119a 0x2f742e285450952 0xb7c39388bf18a6 0x1cd417a803911a2)))) (q (q (q (w 0x21a40458027122e 0x1f441cc88b304fa 0x160413d8d08877b 0xfc43a4819b114e) (w 0x175458986950b6a 0x141428384451192 0x29344808a7f0552 0x12d429f88cd0c16)) (q (w 0x16443a28c8b0c52 0x1d0446088bf1132 0x245c39a82f50f12 0x214c14c88d1004e) (w 0xe1a13dc08b111e 0x2934466850b0852 0x183424b84b516fe 0x9ec1de82db0702))) (q (w 0x18ec4fe88bf106e 0xbd401c88d105be 0x21a401389170e6a 0xa541cc88b304fa) (w 0x22c44788530532 0x4f7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1990871),(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,8634098645878145671337),(8,1425561),(13,14362787926),(14,10552654605134502756383),(15,589390329467408093705331727093138150645789),(17,71949373971548076471886384182887571490),(19,1572993),(20,121510397894811),(21,12953264273),(23,1035927981598785704),(25,4908882920952565847582554206928927),(26,1121499123834839191),(28,1089976673141465202),(32,14362820694),(33,127558651379911),(36,1058470170803470504),(37,133605495619799),(38,9187568539678109270162),(42,12953493657),(44,106115422822553),(45,15052993573043837698114),(46,136904970133677),(48,64986515114354248252702858),(49,199566729756686),(50,16241401970),(55,105565397712943),(57,1058465771280498856),(59,11408760847),(61,102816753819822),(63,136904701575352),(69,133053860397170),(71,990858442837524505),(72,8120893496),(74,824258249356419210),(75,15704531050),(77,15570960557),(82,1581239),(86,15201053931985523187737),(88,1035927976699158551),(91,118209782292633),(92,1288132309173919766),(94,68916852180154404463321227),(95,1040455773099253929),(96,16711688373),(98,239478555724340992991440336951216474191485323096277002),(102,75264598415572714405855416),(104,8120885328),(108,117659959230487),(111,68915671633577930871070874),(112,1089987120515678387),(113,16711516190),(114,128657490796574),(118,11437233557518913028111),(119,1035927981263224985),(120,1612416770911297606),(129,2066283060076048801817),(133,284753715345052498620337020950),(134,12618608874393092939858),(135,118477903405421912725274630),(137,1116976274834137118),(141,69521130654015936266649614),(142,684626314170916880),(143,74961333740315296645193758),(148,5050919225018926973221515582226454),(150,9150675034486515089581),(151,111829881506892948152139803),(152,2028461339989100619057313886584838),(153,15772115119),(154,7969808679346279465096),(155,1116995524207419546),(156,129754922918058),(157,981886983817388059),(161,134156727894237),(168,55011732994507992415272974),(170,1810649),(176,1116998272918429726),(177,9187573048775630291116),(178,136903694557337),(179,129207784399023),(180,74962145554626648471715854),(182,8412557569709195894923),(186,986391134678147211),(187,70730573000523566361731244),(188,846824134927031085112714854422),(193,1094475326912929942),(194,828762948696744074),(196,55617339787097661344309274),(197,31738066224962816346259490),(198,1099011914104004786),(199,1558304301049438237),(200,1094492369746043058),(203,828762947153240211),(205,576520133112717354),(210,1544751716363321358),(212,8929093420972244148338),(213,4722884429266077171738),(216,15201053931985456078873),(217,30226576990133040641015836),(218,1121529912375025817),(220,199027308847139),(223,91819019944070),(224,94018043199622),(225,10589300356263243603990),(226,124804368777350),(231,14905419600110310195234),(232,8043645190834743615543),(233,95117554827398),(234,99515601338502),(239,1417373),(241,792354772238856308733470236697),(243,1288061931101593614),(244,1049431630500061206),(245,8966176092743229816966),(246,9187442420744721891414),(248,1121499123901980838),(249,9187505475537685831852),(250,1425454),(251,14765465781),(252,11543707678),(254,599229476797202399425694245004),(256,1121499123834757255),(257,9187518983037966016681),(258,995415924977893520),(262,1049465169229766826),(263,1089973926376087722),(264,1035923583082487942),(265,1035927981128999046),(268,247607957531442168561255333919),(269,91268055293974),(270,2332724718724998253256490438705158),(271,13208337187767973240879),(274,1585337445699518551),(276,1612345298024849446),(278,70730203876460666418446352),(283,157232243326993),(284,68915671624572380950765718),(285,15052993573043099418649),(286,16711999693),(288,11437823592292419944470),(289,10994520702001000833034),(290,10994736874783114616842),(291,127008761127081),(293,4929100957977402469016370397888576),(295,130304208887976),(296,106115221364881),(297,8966158051953823932563),(301,1121515066753458342),(302,1417246),(303,8634112156672665083962),(304,1053944578930204810),(308,128102769434758),(309,576524531696025650),(311,102266997956777),(312,842273747646120104),(313,1053945129088696492),(317,73146432238249581597925425),(318,1089966777536757815),(319,133605361361074),(320,968375087236817043),(322,8929093428119875035250),(323,4624936607492623158634518515122312),(329,8412526041763293757582),(331,10552627598929632837658),(333,127555094290574),(338,893009),(340,125358554357905),(341,981883686357368922),(343,136903426154641),(347,8929061902373466005673),(348,1053944579131539622),(349,282270278373146871828672757766),(352,1585403414450520089),(353,102816485163155),(354,65289410557456870878118033),(355,1044936274593112094),(356,100617461899411),(359,120958292951208),(360,8966144543353965183130),(361,1089973376620331187),(362,1058470171877269679),(363,1089973376486105234),(364,576519582752784426),(366,282270278373169389826809610246),(367,75264561328408889604055154),(368,112443752355270242096283730),(369,1288114707659669518),(370,1103507265045233832),(371,824242854582894678),(375,1103514962096447634),(376,106394622747093497941901392),(378,193522637168717),(380,12953297041),(381,7017998479299053705291418459914246),(382,828762946549137542),(383,1121523313292009641),(384,70374851739677),(389,6899915550115495256198),(390,136902889250969),(391,15839404232),(392,6899906538517992513686),(395,8597025012095827361942),(398,65288783350142316842197135),(399,2028471242300489109506482273075206),(402,1288079525166833695),(405,1932092624492707862),(407,1507457),(409,8929061901823173116039),(410,990858444381102136),(413,864791192133902366),(414,120958360051880),(415,1012654900665982928595003195398),(419,14832812187),(420,32644945066118975328665614),(423,1121523313090666662),(424,828762948831117480),(427,8929061901823173140615),(431,127005942538415),(433,66524816007216),(434,9187505471138766872729),(437,12952453150),(443,1414224295198343194),(448,136903694672053),(449,102816418201768),(450,8043618171432042995739),(452,65889888668765151050661916),(455,1121499123901980711),(457,129207247429805),(460,1089991518025089138),(462,106114214731921),(463,10551947470167238500377),(468,8043600154838469697559),(471,127008962789590),(472,810742502202146832),(473,136349643128921),(474,73146838206245638688153714),(477,29231460130434678541798080343250570124468320149510),(482,100957333674372041076719688),(484,990912328102002771),(485,4722911482202137485337),(488,1121515066954801321),(494,4706091010450892527194492555943958),(500,7416487435122425118868),(502,8671005642625088069800),(503,10552519497145680912398),(505,9866182799),(507,8590688273),(511,51509897194785923004818461721001803782),(514,133050571571281),(516,98968060395688),(517,9150639005139001679915),(519,1026919682631073959),(520,842269349196734603),(522,981886983817895994),(524,1094498968963309715),(526,14832697501),(527,1558304301117038618),(531,1040455772025577647),(533,74960485208106159719006360),(537,4722884447410435317786),(552,1925348),(554,9187469458284666486870),(556,1089973926577488042),(559,12470404365078758055954),(561,12470512453668838203410),(564,1094498968963571890),(570,824258249557745814),(572,117660294799507),(573,112443752355270242096021554),(575,1508731716511252494),(583,12322843926036473929742),(586,15503851689),(589,4722780864068981317663),(595,133055739748507),(618,1121521666105204940),(621,963872585039945786),(631,127005338247303),(636,11437499272096353927190),(646,16241926317),(650,1121523862846480534),(651,12550594707),(652,1026942225773822109),(661,136355281420456),(662,136901748433050),(663,78623671574550),(669,194620672491619),(671,16242262243),(673,15705358563),(674,16242229475),(685,23623311433),(688,183623408033806),(690,1504258906229186574),(691,3948017612969421783054),(693,14295900304),(703,788221202845130774),(710,136901480013993),(714,125359091155125),(715,1117020816129196200),(720,1044962122311319761),(723,8670996634326321684648),(724,126449676247070),(727,10551929455767118389273),(731,15503794321),(733,129207784661197),(741,963872582959571002),(742,1876176),(753,1117010367815032890),(755,86443952171191957568323601),(765,9187500967539139477657),(766,10551947467966604615705),(767,1675405039931916340),(770,119857236893723),(777,1117027414004367540),(784,101167352111239),(785,1067481767030939687),(797,3473536),(800,7674633752569162375303),(801,14351864145614343323654),(802,2973999),(803,14499438098204019736582),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3481903),(811,3514655),(812,3547451),(813,100617059377291),(815,129204361502859),(818,9187451429043555442842),(820,8929174493463661822102),(822,3547409),(824,102816619380883),(825,842273745968119942),(826,101167352111273),(827,13651108587333000773682),(829,3449113),(833,828762948495417479),(837,55616380669045303061651592),(838,1058470171944280203),(839,96218677125259),(843,3539072),(845,3506368),(846,136355214311597),(847,16711909557),(848,842273747377537158),(850,70370824765457),(851,3350827),(853,1053956674497667238),(855,116010826260627),(859,247603725700719154157431570448),(862,11437526296992653131814),(866,2040001),(868,98967791960232),(870,3547447),(872,128108541304966),(876,1693419988129865753),(877,136905507037357),(878,8486322025257118032006),(880,35737819283481),(883,3547457),(887,14647165200672710262850),(888,12765561280206010277919),(889,14942313105852063088706),(890,15052993570294320398402),(893,1288059732078305297),(894,3383631),(896,3481935),(897,3514703),(900,183624683593798),(901,1040455771153162409),(904,3449175),(906,3514711),(910,9150404786065225777182),(911,1288059733152096281),(913,842269349062525062),(915,3514715),(917,247616118703174372530829410332),(919,80273610948638),(922,3514721),(923,1035908187906162790),(925,1089951383434608754),(928,3449191),(930,136903694672041),(936,134702725243050),(941,1116991675178483841),(943,1116972981198831736),(944,3416435),(945,3449203),(948,1012735900393173226457181380626),(951,117570471193471488694116358),(956,2066283055127776673814),(958,1026919683100868776),(959,15503851721),(961,70373106745392),(963,3408000),(964,3440768),(966,576509136654090262),(981,121510666248348),(989,810742502202212376),(997,824254950418882710),(1005,14942313105852398665794),(1019,136354072633434),(1032,1734183115005848895502),(1033,8120926288),(1035,819735405792378934),(1039,864771402066083904),(1042,963869287847886934),(1052,8670987648019666911370),(1063,9187573053174482428104),(1066,102816082509963),(1116,1035926881885814886),(1130,3383583),(1132,7895602824300059607054),(1133,8929061886975671803965),(1139,3449209),(1142,127005875364010),(1148,194065882857486),(1149,3383424),(1150,576527280542253112),(1152,8590655568),(1153,2028448957264014187371642338213922),(1154,4722884455657577693222),(1158,3547423),(1159,576510784042164238),(1162,133603213631658),(1163,3506304),(1165,2351232),(1166,130304678666394),(1171,1094477525801844870),(1173,127558785491078),(1177,1288059732078305294),(1183,1044962122311065775),(1184,1121523864993988761),(1185,136905506832562),(1186,15772434634),(1187,869297544836251801),(1191,2744448),(1195,117570471175457090184601610),(1200,229),(1203,1876188),(1204,2810143),(1205,3247018808627060531226),(1208,96218878427275),(1210,1040432131183337622),(1211,125359158419656),(1212,136345415245854),(1213,1117010367546597430),(1214,1121530462063755417),(1215,1121496924475826326),(1216,14315123807345938333762),(1217,136905506881720),(1218,120409073991819),(1219,12550815883),(1220,129205167055014),(1225,3416411),(1226,1094503917571162290),(1227,136905507012824),(1231,16644055070),(1235,127006881996969),(1236,136351656714294),(1237,3247018808625449869326),(1239,1044962120432017583),(1240,1040432130981970062),(1241,116560246309013),(1242,136354877939814),(1244,102816082436235),(1245,2039838),(1248,70370824732686),(1250,842274297670213779),(1251,1777865),(1255,770203506942501000),(1256,102816753819802),(1261,3288653839),(1262,113643749955256794804297784),(1266,106115221397649),(1267,15839363216),(1270,15772434602),(1273,1802357),(1275,1117027414004408500),(1276,14765433011),(1277,958557),(1278,3481963),(1279,11585073225236054728730),(1282,8120926233),(1284,1103514963975757970),(1296,1116998273120706712),(1306,1094477526070509718),(1307,1094477526070542490),(1308,129207918862540),(1310,133603213631642),(1313,136905573990569),(1315,1094498968359362743),(1317,3394610777814538117142),(1318,8590688344),(1320,576519582350270546),(1321,127007620407462),(1322,1099011915513651410),(1324,70373106712624),(1325,16711999696),(1331,1288061931101593622),(1334,70371898548250),(1336,576491542320398358),(1337,576509136184361030),(1339,70370824765462),(1340,70370824732689),(1344,9150404799260976144438),(1346,576517383058546710),(1347,576510784042164246),(1348,1040432130579177622),(1350,1998941),(1353,14832107608),(1354,68915671624570731414888598),(1355,4722762847470307696671),(1357,576493191252230170),(1364,1288077325875011610),(1366,1121523865060974759),(1369,12322825909438941159438),(1370,1121529913046130869),(1373,136905506963666),(1379,16712098028),(1381,12507189738243388162054),(1382,576510782163099662),(1384,1089973926376145066),(1386,133606502260949),(1388,8590688336),(1395,157232243359761),(1399,1581113),(1400,1933513),(1402,70373106745400),(1404,4362534960),(1408,136353804386393),(1414,110025605509579661912916011),(1418,1925340),(1423,125359158263965),(1425,127008761372873),(1426,1933393),(1427,123615100178952993743429642),(1429,1121530462130856089),(1431,1925213),(1438,133605830910133),(1439,102816082665614),(1441,1540287703315832914),(1443,1103452285570842680),(1448,576524531696156754),(1451,3209985700644520321055),(1453,1121521666105114777),(1454,136902150979737),(1455,15772385453),(1458,16711999569),(1461,102816619602074),(1462,1121529911972421813),(1466,1121523865061089449),(1470,15772434650),(1471,1999083),(1472,893021),(1478,4362567736),(1480,1012721393541574235948121825294),(1483,1288077325875011598),(1487,15839584425),(1489,576527279736946744),(1491,13208332681419164295238),(1495,1121523315305160857),(1496,100617059377294),(1499,16712098012),(1502,1094477524124123270),(1505,136903694680245),(1507,83571004612638),(1509,963875879346765849),(1511,2066283061724846432270),(1512,16309256373),(1514,576493741612023834),(1515,1121517268058636493),(1517,1094503917571096746),(1518,16711999661),(1520,123615100291544634567647238),(1522,122407096840658888262115334),(1523,11806492703664504217625),(1525,122105197422654854925770786),(1526,819754099772031030),(1529,136903694655641),(1531,129205167055002),(1532,1044962122311000233),(1535,133603213394067),(1536,3506241),(1538,601707171482019217629267410998),(1539,1121529913046163637),(1540,127005338452137),(1545,1121523314835652752),(1553,1040432681274695830),(1557,11806492703664504176669),(1563,9187523509178923942041),(1567,860241),(1571,1504258906229702670),(1572,70371898548246),(1576,163425616307353245215308726278),(1577,1089970077414260850),(1578,1026919682832433320),(1579,98967590600734),(1580,12550791338),(1581,12550791341),(1582,16644882605),(1584,136355684122804),(1585,864790096045736000),(1586,824256600088977543),(1588,1040455773099180166),(1589,1035945574924869696),(1590,1094503917638443174),(1592,101716571013289),(1593,127008760971335),(1594,995415378779332754),(1597,129207784300717),(1598,102816082665626),(1599,102816753819818),(1603,833266548525547670),(1607,1504261105521393734),(1608,1504261105521393678),(1609,1053962168162811971),(1611,1089954680828477532),(1612,8929066406522781909138),(1618,127008761045127),(1619,96218610016391),(1620,11745288327),(1624,175926223011896),(1627,1053944579802652841),(1631,576519582283071502),(1636,16711811241),(1640,1089954680358510679),(1641,11745411211),(1642,8929061902373466046630),(1647,128104850071694),(1648,1044952773643403353),(1650,842269347921715334),(1657,15772377293),(1666,85771571306524),(1667,1067481767030939814),(1669,11745214503),(1670,11744370703),(1682,1630361895557619754),(1685,995384038738034832),(1688,968375087236792473),(1689,129208187379883),(1690,1704109),(1693,1802413),(1696,124806650757288),(1700,1693423836756484184),(1701,1012654900665982928595003260938),(1702,1932092074401251350),(1703,68915671629080378624761991),(1705,968374535332282392),(1707,1040432681274720431),(1710,986391134476779675),(1712,1121521114201645228),(1713,70373710807054),(1724,8120893520),(1725,8633913992245572591751),(1727,579425458483194356601281904807),(1728,963872585039691799),(1739,1504242962169978911),(1741,11437373169657520111647),(1746,968367938397724810),(1749,157233317142550),(1751,130301792436240),(1754,1099011913835569335),(1755,1925328),(1756,1067480117562171565),(1760,1441218405574606873),(1761,1630397080600928330),(1764,6863017558368784269427),(1771,5903665253400882323595),(1774,129207784300683),(1775,1914089222441812010),(1776,1040455773099180175),(1782,599233708074473546525510582444),(1783,11745411087),(1784,12953297049),(1788,12953493683),(1790,15772475561),(1791,14698258587),(1801,4362567728),(1803,9150404794861318774800),(1808,8590893144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293448085070fb5 0xca45f586510476 0xa5414c827b0722 0x1b7c45f8899106e) (w 0x245c39a82f511f6 0x22cc44787d110a6 0x9ee04580270732 0x99c43e838f0505)) (q (w 0x22c447885306f6 0x141c22286f48507 0xbd411d8a4d1202 0x1e0a1c3c9170e6a) (w 0x223c42982950506 0x22c013863b0caa 0xca413d83948507 0x23ec36f88370ca2))) (q (q (w 0xa0c44c88bf070e 0x2344459802705be 0xe6413e88690072 0xe6045888f0fa2) (w 0x9ee14c832d14b1 0x1f4401388530072 0x1a5a01cc08b111e 0x9c45f88370046)) (q (w 0x22c44787b1053a 0x13d2011c03910a6 0x1c9c0ac8a770196 0x440114039922e) (w 0x22e08488108047 0x32e1df84bd0945 0xba400a83610575 0x67c095830500ae)))) (q (q (q (w 0x3e419389330db2 0x203200ac4cd1132 0x8c4dc87b1046e 0x9f61a58c368257) (w 0x5ae0b5816f0e75 0x36dc2208b2f0a65 0xa6630886348507 0x2bc414ec30f0ba1)) (q (w 0x1ec44e382c485bf 0x2b9c1db80e901b6 0x203414b84871412 0x5ac29186350a06) (w 0x23040cd88b30a36 0x35ec2e189170cae 0xfe401185c51a0e 0x16d42dc88cd0b46))) (q (q (w 0x2f541ae88db05be 0x325a0b5c63b13fa 0x314c17986350a0a 0x2344137850d050a) (w 0x5ac44786c5072e 0xae20b5c35d0046 0x5aa142c1d70456 0x66a0b5c87d00ca)) (q (w 0x148c459841f1702 0x8e4434429780ca 0x229c07d81090fa2 0x29dc4c980f3052e) (w 0x95c12488cd0f0e 0x8c460823502d6 0x31c4629416b80ca 0xa3a14bc02318fe))))) (q (q (q (q (w 0x245c32b81a10106 0x5ae0b580650046 0x2bc25a8a930325 0x194079868b063a) (w 0x3a40d3816b028a 0x8c050809f0e76 0xa3c04189c1015f 0x14ba162c0650046)) (q (w 0xa0c130438f80ca 0x21f40af88b3017a 0x23ec39880231182 0xa9c1b9816b00ca) (w 0xa440f281450612 0xe3c3c486530046 0xa0e032816b058a 0x64c02385191165))) (q (q (w 0x21f403a89cf02be 0x314c0758b6b012a 0xe3c14188691762 0x5ac0a280231182) (w 0x25203ac2c5034e 0xc4c62982ed1bae 0x64e0d380231762 0x233464882a50335)) (q (w 0x22cc487887d04ae 0x21a408488a70a46 0x2bc31d87010326 0x8d403a80f3033a) (w 0x5140328023058a 0x854151407582d6 0x21f435d89d118a6 0x148c459890f17ca)))) (q (q (q (w 0x20dc0848105114e 0x51401182791132 0x2be032816b033a 0x2bc43487cb0769) (w 0x3cc57a8a5904da 0x6a444780650046 0x1ec403a8319034e 0x64e1a083b4815f)) (q (w 0x21f40af851b1165 0x51407589d1032a 0x314c113857e832b 0x69c03a80af032a) (w 0x1ec40b580650046 0x37c084821a80eb 0x23040c9829710d2 0x52c43e814500ca))) (q (q (w 0x5344598523114e 0xaec18440af82d6 0x8cc18d819583ca 0x7a4329801f0132) (w 0x4243c486971382 0x11439d89c510d2 0x5240328899194e 0x148c45380231372)) (q (w 0xac447814d1166 0x7e0b5814b10fa 0x20c04c81950521 0x4243c489c10ca6) (w 0x314c16d809510d2 0x26e445380af003e 0x524459887d0a46 0x1d43f7814d0296)))))) (q (q (q (q (q (w 0x19401188990f62 0x7941ff401f82d6 0x20c02b80870522 0x194c01188991382) (w 0x13ac1fb40458f12 0x229c29188b30ac2 0x5ac022819d0212 0x116032863b0e02)) (q (w 0x188417e80f30255 0x21a40c989c50472 0x8c460835d008a 0x19448b8657003e) (w 0x8dc5598534808b 0x148c20288a7011a 0x11443e815f1166 0x245c39887010cae))) (q (q (w 0x5ac03288fb0c76 0x1a7a00fc01f014e 0x21a4468838102aa 0x19452c86e10662) (w 0x12d41c088d0808b 0x1d60328a4d192e 0x21e34f808f11a1 0x334445385230065)) (q (w 0x21c2828a4d00ea 0x7c3e88045071a 0x2342019c06505b6 0x2940608869002a) (w 0x194c32b8033111e 0x1e2448b88e70cf6 0x5600f87d100ca 0x23441cb8dc1111d)))) (q (q (q (w 0x78a019c69f03ee 0x1d446888690182 0x1b7c0198505192e 0x1f44032801511f6) (w 0x37bc4994015803e 0x2941cb8869044e 0x141419a40338046 0x325c19884cd008b)) (q (w 0xc8407640758fa2 0x21a407c89330dc2 0x223c03a88d10b1a 0x245c32986570066) (w 0x1f4403280230f12 0x5600a8c53003e 0x21f40a581df0fdd 0x5ac011801518b6))) (q (q (w 0x30242c38d32802b 0xbac4ba401f817e 0x5600a880c8047 0x240a019c33f0475) (w 0x9b41ec84c505d2 0x239c1c88ba30c36 0x19647d86df0f12 0x69203ac25711d9)) (q (w 0x21e442817902be 0x23e04189c10ff9 0x3cc05280271362 0x23e411240a792ea) (w 0x16ac44885030a0a 0x355c0138c691ac2 0x184441824d01e6 0x207c06b80db0412))))) (q (q (q (q (w 0x25d405382590ffa 0x2945e540af814a 0x3044ca80868183 0x3cc03a886d015e) (w 0x1ff406d820900c2 0x96440f81110f86 0x20c0528975014e 0xa42043c2090522)) (q (w 0x8244ba8087005a 0x21c1778b7e810f 0xee44d540a780ea 0x8bc14889af0106) (w 0x29415f8cd506b6 0x48c04380750412 0x18540528883014e 0xa32053c0a50ffa))) (q (q (w 0x33541a18c63049a 0x1d40438209057e 0x2be05280a71122 0x2244057834f05ad) (w 0x1d40438209014e 0x29444184bf014a 0xbac1a085a6814f 0x29c3e1835f051a)) (q (w 0x210c04382091112 0x8bc12540a7814a 0x2941af828d194a 0x31b42a080af8412) (w 0x4ba060c0870412 0x1e1c54d8d630ec2 0x26bc29183b9110a 0x1df4385822f0a6e)))) (q (q (q (w 0xbac11a824d0106 0x29c1af828d0522 0x21c15380c1002a 0x2224013807510da) (w 0x1d605288430412 0x18ec3808b250879 0x20c21383b9004e 0x29442180750a7e)) (q (w 0x210c03a82091a0e 0x210c1048291014a 0x32a46724087814a 0x21c124836f062e) (w 0x1d429f893f0412 0x2882043c0a51086 0x29413081d30222 0x9c0478290814f))) (q (q (w 0x21c4ba80f30412 0x82414680a51086 0x2b1a043c0a51086 0x334c051408f849e) (w 0x1bd2016c02d0147 0x2f8426084b907fa 0x220c54d8ba305b2 0x92c29b80130002)) (q (w 0xa9c14680af046a 0xb451a897510da 0x20740138579045e 0x1d444688871102) (w 0x210c10480870ffa 0x4e18c80a51122 0x4c4d780310145 0x4e05288430412))))))) (q (q (q (q (q (q (w 0x4c52d8a531825 0x294421820906be 0x29442182090522 0x29421580a68027) (w 0xb419c808e805b 0x44403a825306be 0x21c40f82cd12ea 0x13bc104828d19a6)) (q (w 0xb605288430026 0x22446da84c3168d 0x1f0c0168343196e 0x18406d81111106) (w 0xc6440f82cd12ea 0xd7c1468cd309de 0x82403a80870026 0x4e05280271086))) (q (q (w 0x17c2016c2850ba5 0x323a03ac491090a 0x14244c04087929e 0x1b143e9408f8a0e) (w 0x91c1ac40a38c7a 0x5a42d440a78a7e 0x10c0b889a711b2 0x110405a81af1602)) (q (w 0xd6411785cf0ba6 0x3640c682f30c0e 0xe6c05280010036 0xe5c4b08c5b03e6) (w 0x31641b781450106 0x26ac1df811a815f 0x7cc5e78a81134e 0x6c153815112c2)))) (q (q (q (w 0x2941cb83190002 0x128c2ba85a88183 0x130c18286cb0e2a 0x544060880f0ff2) (w 0xa9c493822f0062 0xa2c057837305a2 0x316412a83190106 0x258462d81f30036)) (q (w 0x405280d9072e 0xdbc0c88382815f 0x3064b080df044e 0x406080af0521) (w 0x2be1cb8c5b18b2 0x1eca060c08d0f39 0x251c05740d7811a 0x203a057c39718b6))) (q (q (w 0xd1c0fb40db9af2 0x5c464c40df93a2 0x2d429281af07e6 0x8bc11385d30522) (w 0xe6c4a380df18aa 0x2bc4b080a5072e 0x37c124820e81bf 0x44057c0a5015e)) (q (w 0x774362835881bf 0x29406f839703ae 0x8d4329824081bf 0x7bc0d188110d0e) (w 0x46e05280d881db 0x7d440489b51891 0xc1c19381f88257 0x1c5c48686cd0e3e))))) (q (q (q (q (w 0x4ac0f783bf0946 0x1b1458081f501be 0x46c05780a50036 0x1edc04e80ec8257) (w 0x2bc0fa812b0f9a 0x2c0454240ed8236 0x1b144d4811b0036 0x3b605280ed10ca)) (q (w 0xe0a08dc63d0a69 0xe5c220807b092a 0x36ac46a87310a6a 0x20fc4d480d90ff2) (w 0x2bc052801b1502 0x4ae07686c501be 0x8bc6fe83dd04e5 0x4be1cb8319044e))) (q (q (w 0x1b2c3db87350581 0xe5a0a4c3070ef2 0x364097838300f6 0x37c057801b1602) (w 0x4ac07680a50d8a 0x37e0d0899e80f7 0x1ee057801100f5 0x9e401386c50815)) (q (w 0x194c577830481db 0xa9c0a2819f0d0e 0x3b4013837106ea 0x1b144d4412b846a) (w 0x1162097c027014a 0x42400d832f0002 0x29411a812f0256 0x3b64cf80ed004e)))) (q (q (q (w 0x3b2051c0a3004d 0x267a076c0270d8a 0x9c05289a90212 0x4be2ab82e48257) (w 0x5461d585c30539 0x294169812d1bd9 0x267a096c2eb004e 0x2d5c4cf4169813a)) (q (w 0x26a409680010036 0xa9c13c80a50d8a 0x4b601383970632 0x520b5c63d10fd) (w 0xa641db41718bea 0x1b142e285c30eb6 0x18dc0bcc967004e 0x6463048014831b))) (q (q (w 0x64e013800100f5 0x267a0cac5d718c1 0xc641a680a30206 0x26d4081c1ef072e) (w 0x29436289a9173e 0x40c4d441a5804e 0x40e01380a50d8a 0x2042031c0630b45)) (q (w 0x148c0f2801b0256 0x9fc4cf83b714a6 0x5a403184010fee 0x25c09680ed014a) (w 0x6942e185b503b6 0x40c4da84950882 0x140a081c0270d8a 0x267c24380f905c6)))))) (q (q (q (q (q (w 0xe7431a890d0146 0x10f42b585130e0a 0x1b144d483b90086 0x10e01381db014a) (w 0x14e414486450b3d 0x10c3fb41a983de 0x1b1403183f90802 0x12542b78441004e)) (q (w 0x5a40d489b50b0e 0x16d408180150a7e 0x26a404b80ed034a 0x10e01380a50d8a) (w 0x2584187897702f1 0x794045899e8207 0x148c00d89a914a6 0x311a045c027014a))) (q (q (w 0x22c4da81ef08fe 0x2944d485230036 0x18c20087f70206 0x1b1404b80ed0882) (w 0x1292031c043004e 0x18242f9844f0256 0x87c2bc809b0eb6 0x1fdc234801b077e)) (q (w 0x1ab420087110e82 0x6a41448349002a 0x3b42a189b503de 0x2944d48097025a) (w 0x18c01386c50086 0x22c031877e8117 0x1c0c639843e8137 0x168c1a4875303ca)))) (q (q (q (w 0x25dc0c641038802 0x175c29f81030fee 0x9c362809701da 0x22c2e6809b0086) (w 0x1d41db408b80c6 0x542e8815102f2 0x18c04d85cd0116 0xb7a021c043025a)) (q (w 0x1b140b480430b6a 0x70c1cf4043804e 0xda2031c02701f2 0xcaa03ac37f055a) (w 0x250c00a408b889e 0x3b64b084508137 0x42c00a40438086 0x2c042f880fd02d6))) (q (q (w 0x2944d4801b00f6 0x159a081c0a3004e 0x2ee04b80bb0106 0x52405d80b51a15) (w 0xdcc4c381450102 0x3e4277816b00a2 0x267c0d7801500c6 0x12143fb81030002)) (q (w 0x26a41db8977163e 0xc644b08451014a 0xbcc6fc85c30736 0x1d6c02a80a3072e) (w 0x10c0fa80270b8a 0x5aa028c2df0a0a 0x267c1b980f91496 0x1fdc3d58401030e))))) (q (q (q (q (w 0x25c1cd80a51352 0x28c6fc896108a2 0x814282802700aa 0x1541cd80510b6e) (w 0x9c16f85c50eb6 0x1d6c1cb82f30c6a 0x14601382df0b8a 0x7d40528d7f1a0d)) (q (w 0x12ca02ac0270086 0x2941098ca9006e 0xde02181f5004e 0xdc148808301bd) (w 0x14e42cf8755121a 0x540a284a702aa 0x2bc0c983730c6a 0x26d4017823500aa))) (q (q (w 0x1d6c6fc82f300a2 0x114404b8397014a 0x10c0fa802712c2 0xde16f85c50b6a) (w 0x145c070892b0965 0x34ac64c8373000e 0x2bc1cb80a502aa 0xe6c2e980b50326)) (q (w 0x1e013804303ea 0x1c31a856b0c25 0x174c14880a7016a 0x16411782270326) (w 0x114401b81d904de 0x2941cb89610736 0x1b14013804303ea 0x13545e14007804e)))) (q (q (q (w 0xde003891a804f 0x22d2021c0070d2d 0x14600388cf197e 0xf0c3778ba7010d) (w 0xb641218c510d46 0x1c3c487410802 0x2fdc0a286a480ab 0x28400387b3101e)) (q (w 0x2fdc03380dd0ebe 0x14202cc25706e2 0x19c44354063888e 0x148c45489c10212) (w 0x1c041880f02e6 0x28404f875e80cf 0x51409b82388103 0x3ec573886b0fa6))) (q (q (w 0x29e432b80f30212 0x1ecc40788c5122e 0x148c45480670102 0x20c0314067800e) (w 0x2932031c06700b2 0x23c4c08a5108ee 0x684012815d0c86 0x110c3808657087e)) (q (w 0x18ec48b89c1088a 0x230c44d808300a2 0x22d4200880f1076 0x30c02c88cf00ce) (w 0x1c03187b30102 0x14659f8a94804b 0xd5202cc00714d9 0x172462d80cd0022)))))))) (q (q (q (q (q (q (q (w 0x15446a086350c66 0x19d2031c0010d8a 0x38841e540678682 0x203a040c007099a) (w 0x175c16b4097978e 0x29e2f880148147 0x14fa057c5410029 0x1c1ca40b58bae)) (q (w 0x3362eb84728177 0x5206ec0070a69 0x1c30d40df8c02 0x40e233801481c3) (w 0x14ca085c46d0029 0xb2c00a412b800e 0x4de00389c0825b 0x27da0a4c5d70a89))) (q (q (w 0x1c4ee41518bae 0x5a60038a4c82ab 0x29ca0b5ca470029 0x1c5384173800e) (w 0x61e0038a9682f3 0x23f20c6c00711f5 0x1c3c44193800e 0x6a60038916834b)) (q (w 0x29420d7c0070c75 0x2b5400a41c3800e 0x76e0038a7683a7 0x24020f1c00717cd) (w 0x301c00a41ef800e 0x8160038c2a83e7 0x2412107cc050029 0x2ffc00a421b800e)))) (q (q (q (w 0x8960038b50843f 0x52119c00715b1 0x2db400a4239922a 0x90642780148477) (w 0x358a121cb3d0029 0x2edc00a424b800e 0x9664c1801484a7 0xc02139cab50029)) (q (w 0x2f6c00a427f800e 0xa16003871c8507 0x126a144c0071925 0x1c6a4428b800e) (w 0xa660038c48852f 0x29e214ec00717a9 0x175c56842a5800e 0xafe52a80148577))) (q (q (w 0x2e8a162c5d70a19 0x175c15b42cb800e 0xb3620c8014856f 0x19a2168c007150d) (w 0x12c00a42d38bae 0xb5e36d80148097 0xbd2171cbbd0029 0x1c21942e5800e)) (q (w 0xbd651b801485df 0x52180cabb0029 0x1c0d5430f932e 0x31600380c48357) (w 0x2b3218dc0071509 0x1c16c432f800e 0x66e003819a85b3 0x1e32094c5d70251))))) (q (q (q (q (w 0x50c00a433f800e 0x1362eb804c8287 0x520c4c0070311 0x1c1354347947a) (w 0x8b6003822c84d7 0x520b1c1630029 0x1c0f4434997a2 0xd3600383ca83d3)) (q (w 0x521a7c007121d 0x175c0fe40018002 0x9ee003827a83fb 0xe1a178c00705e1) (w 0x175c1994355800e 0xd5e2eb83568667 0xe21acc0070775 0x1c0324039800e))) (q (q (w 0x7ae0f5801480cb 0x52003c007010d 0x60c00a4087836a 0x5603180148307) (w 0x15c2031ce170f41 0x6d63be8d410aa6 0x377a0f0c1e10b29 0x219a1b7c1af0a72)) (q (w 0x63439843718336 0xe0e39880dc86ff 0x8ca1c3c2a7014d 0x9a409f438d8a0a) (w 0x75c124802e84d3 0xb5e16b8542871f 0x7ba1c3c5f7070d 0x337c14943918882)))) (q (q (q (w 0x378412680b4872b 0x82462a8291051a 0x302412b80b48733 0x2d405f4247848e) (w 0x15441d7401f803e 0xfe01f8140873f 0xe62009c06f0025 0x2d46f0406f873e)) (q (w 0x506146829104ae 0x622146c3231961 0x35340d441898632 0x12e066804a8733) (w 0x1f603e827713cd 0x25da13bc961076d 0x2584006439f92c2 0x264b08008801b))) (q (q (w 0x28e21d5c96109a9 0x258428c43af92c2 0xede4b08b5a876b 0x9021dcc9611a9d) (w 0x258454a424192c2 0x2f64b080bc8777 0xd920b6c96102d9 0x2584154436592c2)) (q (w 0xa1e4b082868553 0x5da149c9610525 0x2584207417792c2 0x58e4b08162877b) (w 0x14213ec96104f9 0x2584013405192c2 0xe564b08394804f 0x11dc0678acb08c5)))))) (q (q (q (q (q (w 0x2641df831b0732 0x33e09b81db00ae 0x7c21ccc1dd01c5 0xee60ee83390772) (w 0x8921e0c00100f5 0x1ec291828913f6 0x16641e083a5074e 0x7d411f82d88513)) (q (w 0x8fe43783a70746 0x8d41478083087d 0xe840d482d90e06 0x8fc16cc3a70746) (w 0x365c3ff423f8512 0xe8c1d0869b0e06 0x8fe11f82d903ea 0x161c6048d3317f1))) (q (q (w 0x8fc07688968513 0x1ce6048072847f 0x68e4868def0345 0x576049815d0341) (w 0xb6611f80f51a95 0x67c09b8159164d 0x1f0c1aa815d05b2 0x24343fe881d110e)) (q (w 0x17421d0c23f0086 0x80400443a38552 0xe9600085248403 0x1eda13bc60f04ed) (w 0x25c0b443a78582 0x75c1f643c18a0a 0x37c5468168878f 0x366c02b82dc81bf)))) (q (q (q (w 0x1b345548b970612 0xa4216ec23f121a 0x9ec32843cb955a 0x80213dc23f06aa) (w 0x64415f42018772 0x6f4114882e857f 0x13dc1804229836e 0xe941e3854304a6)) (q (w 0x21c0b143b98022 0x46a043c4b50772 0xdc00e411b897a 0x1040688163901e) (w 0x36e40da43b98a46 0x308c4ba83370ba2 0x4243ce82091512 0x10400881db01e6))) (q (q (w 0x2e320dac7950a46 0x1e841be81898312 0xefc4b5879d014a 0x1e540a581b50f5a) (w 0x110468284470f3e 0x1040b184bd0772 0x34d41d841638a46 0xf20dac16517e6)) (q (w 0x2a432382210cba 0x31c0ad81070156 0x23457382370846 0x1f7c3eb87930e56) (w 0x48c27287d50fd2 0x4ac021866d121a 0x10406e84b70976 0x4c201ec23f0a46))))) (q (q (q (q (w 0x40404987970f52 0x299c0f38ae7020e 0x2e42098c23f0296 0x1e7c40c805b011a) (w 0x4c611f813110ea 0x1944052829f0ff9 0x1fcc15882ad0ff2 0x1664094429f900a)) (q (w 0x2941a283d100de 0xd9c3fc8265048a 0xec00c829f0612 0x193c05580a9002e) (w 0x53c0a9817d02fe 0x94c5f9801104f2 0x1fcc3fd85230a0a 0xdb200bc23f0d4e))) (q (q (w 0xa7c328836904ce 0x1ff200cc8050fe6 0x8541508c57058a 0x27fc1b540198032) (w 0x2ac10281810ffa 0x2fcc00b80750032 0x5e3fd850504a6 0xad403a85ff04d5)) (q (w 0x224327821d029e 0x1bcc3b58017010a 0x1fcc402879500b6 0xf428781310ff6) (w 0x12ec25b850504a6 0x10406e812b096a 0x1b9c0b186150a46 0x1964366866d121a)))) (q (q (q (w 0x2f5a00bc23f0086 0x6d426e83b7073e 0x58c00b8441088e 0x179c3ea401786fe) (w 0x8dc0f38d808033 0x12fc0f7403b811a 0x6401d87b7088e 0x6600b85230082)) (q (w 0x6201dc4bf01b9 0xdc2d74019806e 0x1e443cf87950f26 0x148c02080170032) (w 0xde0d68b5c8033 0xf61be814b0311 0x195c11a807703cd 0xdf40a581a9053a))) (q (q (w 0x5744ab808e80eb 0x5a432b8445010b 0x22611f81a903de 0x149c04783d5000d) (w 0x11dc4c04007847e 0x1c09581c3088a 0x195c172815d12ae 0x6340d480890e62)) (q (w 0x22bc0a482d5118e 0x6c29180010022 0x20bc43288090162 0x7c2000c23f116e) (w 0x2261a18b750456 0x2a619f843703dd 0x7f414380470769 0x3492023c079034e))))))) (q (q (q (q (q (q (w 0x21203cc401161a 0x8fc3264085847e 0x4a611f864e8157 0x1bba095c23f0e55) (w 0x8fc3794131847e 0x53e11f89808297 0x190a0a9c23f0de9 0x8fc3234163847e)) (q (w 0x5fe11f876882fb 0x1dba0c0c23f12ad 0x8fc0624189847e 0x6d611f8218818b) (w 0xd5202dc23f00b5 0x8fc1ac41c3847e 0xe11f800283cf 0x152032c23f00c9))) (q (q (w 0x8fc0474055847e 0xce11f8032811f 0x5e2067c23f019d 0xe120fec193070e) (w 0x294009417b82f6 0x12e0258c748027 0xdca007c1d9001d 0x9b40c5412f825e)) (q (w 0x2e3457c844505d2 0x34606881930596 0xcaa0b9c44102e5 0xd340bc81a90bba) (w 0xc7a0bcc32701fa 0x15c01083d30836 0x24cc554803b02d2 0x128432b818d0e62)))) (q (q (q (w 0xee0d4871501fa 0x15e047809302c5 0x86a07ecd410091 0xefc125418b83ca) (w 0x354c1888010840b 0x38c16083a70676 0x63457c873103f2 0x142c709837d0ff6)) (q (w 0x148c1c588030faa 0xfa402584b2842b 0xb3c20e851d09ae 0x44c08f811901d6) (w 0xc6414081d90a46 0x1a7c28f80268097 0x9c0258160804f 0x85457c838b0632))) (q (q (w 0x25c1e083348097 0x2dc071880f0226 0x1fe41b181f88227 0x9740258c570226) (w 0x25c6f887d48097 0x25e11981ef0a16 0xe6c0d680810f6d 0x200c04b84470f2a)) (q (w 0x38c0fc80a50ff2 0x12c04bc7fd04ba 0x1314098404b8a46 0xa8c17486b90326) (w 0x9b4172855b0d6e 0x20140d482850e6a 0x47e1c5833b0fe6 0x3942da85db0b39))))) (q (q (q (q (w 0x38416f86bd1016 0x27f4111821701da 0x6bc08f86cd0ee2 0x38c4018043031a) (w 0xe2c19d87f9074a 0x38612e81f9012e 0xa3c07080830ac1 0x66c008823504f2)) (q (w 0x202c07285b50f6e 0x1c0c07682df0102 0x7e440187f90352 0x23b4404408184ba) (w 0x66c2ce82350a72 0x202c07281af13fa 0x200c16f85b50b72 0xa5413d87b681c3))) (q (q (w 0xb6c07081f50022 0x2014401811318ae 0xe9412e80970fe6 0x12e291804b0102) (w 0x2622030c2eb00c1 0x1fa040c2d50ad2 0xb5204bc23d0756 0xc72070c2890292)) (q (w 0x8c61140e59b4a 0x52409c80728047 0xe4c12b89ed0b72 0x44e20e81e080e7) (w 0x281208fcb6b02d9 0x70a098c331008a 0x205443081398252 0xa6438f80f701ea)))) (q (q (q (w 0x3d60d4865702ba 0x76c04c81590251 0x21840e182d9026e 0x6a432b815d102a) (w 0x1ea43cb81388327 0x2641d0815913ca 0x1bec499832103b6 0x48c0ae819301f2)) (q (w 0x6b618c81a90cae 0x8dc0e882f90f4d 0x48c0d683a910be 0x7420d6c1a90cae) (w 0xc64091885f072e 0x1f5c0ac813883a3 0x17f40ed80990fd2 0x5740c980f91266))) (q (q (w 0x6a432b81ad03a2 0x24cc68683068273 0x3d40c981f501f2 0x10c36681a90cae) (w 0xc1c68681f481eb 0xea442f8299026e 0x1b34091813901ea 0x39c09340f58086)) (q (w 0x6240f3866f0442 0x21cc0bd81e302ae 0x131c13682070d42 0x31405d8cb10346) (w 0x29444288271156 0x9c3f340c5828a 0x21540bd40e78a46 0xd4414081bf01ce)))))) (q (q (q (q (q (w 0x22ac05581cf04c6 0x20c5d88145104e 0x22d419683290632 0x24c04c80c50662) (w 0x6a432b81db026e 0x10c0c686df0cf2 0x7d410380a5110a 0x148c02580f50532)) (q (w 0x1f9c08f88728157 0x30c0a38157037e 0x76c0a282070156 0x7d409b80831762) (w 0x148c02580f50532 0x3724255825a8157 0x2ac0f8831501cf 0x31418c8331116a))) (q (q (w 0x76c0fa80930132 0x1b7c0218299026e 0x6a432b818d0cf2 0x12c07a80a5110a) (w 0xc52055c523074a 0x110c1c440c5990e 0x28146bc855b02aa 0x274445a83b302f6)) (q (w 0x1cc409183190672 0x3e60a2818d0ee2 0x156c0aa84430255 0xecc1988a051af2) (w 0x1dc43988123116a 0x5ec01388ab031a 0x3e418982bd0276 0xe9407a80a5110a)))) (q (q (q (w 0x12c05580f30a46 0x10ec20b8232804f 0x3e60d487030886 0x11042e8891d0401) (w 0x17c439843b0ce6 0xecc019805302b6 0x3dc41388ab0246 0xaaa029c19d028a)) (q (w 0x17442e985910b8a 0x37422080ad116a 0x67401380f900a6 0x6a4381818d0e62) (w 0x148c07a80a5110a 0x22ba013c04b0156 0x16d4029c8b106de 0x17446db8209046a))) (q (q (w 0x3742208291051e 0x1dc1c0833c815b 0xcc22182330a0a 0x2ec405684b50766) (w 0x164041809303ea 0x2ac07b80270342 0x1cc409188ab104e 0x3d40d48657031a)) (q (w 0x9e29183a50096 0x76c04c815902c5 0x195c0ae82d9026e 0x71c23d40338352) (w 0x1dac01981bb037a 0x1d8c0e1814b029e 0x63439882e5034a 0x2ae26584c7099a))))) (q (q (q (q (w 0x4dc16880990005 0x2b60d4865702ba 0x57c1928ae70545 0x58c00180bb0d6a) (w 0x117405680f7024a 0x73441585e1044a 0x153c2a481cb0392 0x1d8c0c686df0156)) (q (w 0x195c0ae82f7034a 0x10dc2af40038352 0x296c27488b70342 0x152414b82251186) (w 0x6343b8854f0a96 0x6943a081a90cae 0x2c540dc40ab8882 0x2ac0e1814f0066))) (q (q (w 0x3742828507088a 0xb941d0800302d2 0x27f407a80a5004e 0xe940c681af0e62) (w 0xe091804b0a46 0x2c5408980b51645 0x80a013c523074a 0xbea019c2ff0686)) (q (w 0x39a055c1a10132 0xe941048c2303e2 0x2b600883450a46 0xd0c19c8bdd0f75) (w 0x25e0568003012e 0x58c04c83c3087d 0x14e403c80390eae 0x1ee45be87cf0802)))) (q (q (q (w 0x5740d789fd0e06 0xe63e381a90cae 0x1f340c6873105ca 0x13203cc1490f8e) (w 0x136436884b30d5e 0x4641a286831282 0xe9404b80790022 0x136001804b0a46)) (q (w 0x197c09d837704bd 0x2cc0d38051051e 0x122409e813f009e 0x179406682fd075a) (w 0x13e341844f0d5e 0xbb417e816d0145 0xeb41f480d31366 0xa9c02784b3079e))) (q (q (w 0x148c1d28d310d06 0x13e05b81190022 0x24aa028c30b0775 0xc414840978da2) (w 0xc60088097040e 0x441998c5b0011 0x148c1d280b70232 0x22140af886c812f)) (q (w 0x177c2fc80548147 0x21e412f887b10fe 0x195c0ae815f10ea 0x1560d287630352) (w 0x21cc45883610ced 0x28c5c68055115e 0x4dc07c81a1018e 0x6943b181a90cae))))))))) (q (q (q (q (q (q (q (q (w 0x1dc127819480ab 0x98c227827900aa 0x441d282d3077a 0x377441c4055814a) (w 0xef402a8049049a 0x12cc04b805105a6 0x13c18c83370062 0x10c0d286590ec6)) (q (w 0x12c29183a50292 0x2dc08c8011009a 0x148c0ca83a48063 0x2dc4ba84091b72) (w 0xc400881190046 0x5445464031809a 0x1244fc84748093 0xc425a81690a0a))) (q (q (w 0x13429183a50232 0x1f340a480388063 0x19d4123826e8073 0x1ed469d80270f76) (w 0x1e4409827f0a0a 0x12c02687c70fa6 0xc40018523074a 0x334c030835a804f)) (q (w 0x11041af849511da 0xe9403c8209004e 0xc405285230096 0x204a013c003009a) (w 0x8ac18b4049891e 0x174c2e8891d0f76 0x1f045b580490882 0x16419280f3028a)))) (q (q (q (w 0x9c0fa809d0532 0x1f4c0d486570e06 0x148c02680310f8e 0x192013c0030096) (w 0xa9c2bc8303042e 0xc8c1b183730ba6 0xc622080430d9a 0x1cc41728a5b0071)) (q (w 0x1f4c22087c7031a 0x1ed417c87c30062 0x5140af814d0f82 0x1cc417287b90f92) (w 0x1e443e387bf031a 0x2140554039888e 0x1f24222803903b6 0x6a439386570f72))) (q (q (w 0xf2a01cc7c70f7e 0x2d7c34f87bb072a 0x1c2ad87cf0fa6 0x6040fa8083029e) (w 0x1f240ed80590342 0x63439882e50f72 0x14140d4865702ba 0x23a024c4b508fa)) (q (w 0x10ec01083d502c6 0x860ac84eb0872 0xe411981ef0092 0x6a432b870302ba) (w 0x1efc3e387c90f72 0x860ae80208073 0x22140f28323060d 0x143c3f38df10522))))) (q (q (q (q (w 0x11f438c814f099e 0x69c6d2803e8093 0x1f9c42a87230632 0x51c4398375060a) (w 0x58c0c480c30566 0x2640ce87a70092 0x44041808d0126 0x12c00180270072)) (q (w 0x10c3668499074a 0xfe2918145096a 0x3fc0a9805f0251 0x4dc07c843b020a) (w 0x1c0c010847d007e 0x8cc0f781a90cae 0x276c184403f8096 0x10c36682b1036a))) (q (q (w 0x25f466f812e8093 0x31f41ba83651282 0xdc442804910e6 0x20c046819d0f4e) (w 0x156c1ea88b5087a 0x440a28021007e 0x12c00180270072 0x7bc1198523074a)) (q (w 0x1c0c32b818d0e62 0x2fcc1ca40378352 0x316201fc0111282 0x4459f803f06ca) (w 0x22c41b783c4807f 0x4cc20b8421046a 0x22d42ad815318b2 0x9c01c8011007e)))) (q (q (q (w 0x12641d2804b0006 0x6a4381818d0e62 0x7bc25a823308fa 0x9aa01fc5230df2) (w 0x21cc158804d93e6 0xe9424c845f007e 0x8cc23e85050a46 0x20c0ed80ff03de)) (q (w 0x12c0d486570342 0x342c2b1403f8e1a 0x10e427382e10a76 0x1c2ad83d507be) (w 0x1cfc3b6803f011e 0x20c049812902c6 0x76c0d0810501fe 0x9c01c8011006e))) (q (q (w 0x148c1d2804b0006 0x1c0c32b818d0e62 0x6943b187410352 0x1e0f7823308fa) (w 0x13201bc17d021d 0x26401b80c908ba 0x57401081db0342 0xc013800710be)) (q (w 0x126429183a50096 0x6a4381865703de 0x20ea003c2330a0a 0xc6430b85f712fa) (w 0x6f440a83030bc2 0x148c1d281bb036e 0x21d403988ba8043 0x178427382b10b3a)))))) (q (q (q (q (q (w 0x153443088ab0bbe 0x84003854f0a92 0x7bc366876313fa 0x10c0d281af0466) (w 0xc01380390022 0x1e29183a50096 0x30242db811317d9 0x63c11a87dd041a)) (q (w 0x1c9c6db886706e2 0x16d42e9885f0352 0xc01c80110ba2 0x1e7429183a50096) (w 0x9c0038441088e 0x1dc1a788568043 0x840ee82750576 0x12c013885f0ba2))) (q (q (w 0x1c2208523074a 0x1dc0ef83ee8043 0x195c0ee82750576 0x125436440378352) (w 0x1362208011007f 0x1f5c3f480310fc1 0x70434587df0fe2 0x8c4117839d194e)) (q (w 0x1e7a027c4410ba6 0x514027822d01c2 0x8d4197834f0342 0x834041806901e6) (w 0x11042e9839503d2 0x6a432b84470886 0x16d4008804d0d92 0x7dc09f4037806e)))) (q (q (q (w 0x69c06680d50f56 0x148c1d281350966 0x1b746d2404d875a 0xf9c1fa804d022e) (w 0x7640178597138e 0x16dc089404d8022 0xdc22085d3009a 0x9c01c8021000e)) (q (w 0x148c1d2804b0006 0x8d40d58414809f 0xfbc21a807709e6 0x6a439386570276) (w 0xe940108007009e 0xb0a027c04b0a46 0x6a432b81a1028a 0x53c262816880a3))) (q (q (w 0x66c46788bb00ae 0x26403b8163046a 0x6e40ea80c300a2 0x13bc02780811372) (w 0x110400885d3009a 0x6bc4fe8443088a 0x16d40d4865702ba 0xe40038021006e)) (q (w 0xe9402580270006 0x2c8c3d6404d8a46 0x16743c985390226 0x36bc05a8401031e) (w 0x1c9c223804d0b72 0x16d40d789fd0352 0xe40038021006e 0xe9402580270006))))) (q (q (q (q (w 0x1c22085d10a46 0x8345f9824e806f 0x5942e885d314b6 0x136400384410022) (w 0xc0138039006e 0xde29183a50096 0x83416a823500a5 0x2212026c5b50292)) (q (w 0xfc4e8803104a2 0x174441388ab123a 0x11043d38a5b116a 0x10d46e180768063) (w 0x22c401881450342 0x195c221804d0102 0x174c0d789fd0352 0x110422385d10b6a))) (q (q (w 0x6ac11a80768063 0xfe0d486570342 0xde41bd82170d6d 0x13614683630d7a) (w 0xa4466980eb01c9 0x84c127827506ca 0x13640b28a5b041a 0x22140268641116a)) (q (w 0xfc3028df1034e 0x174c01888730562 0x22ac41387a70ba2 0x10c36f86cd006e) (w 0x11042238021031a 0xe40088279000e 0x148c1d28003004e 0xbac05340038096)))) (q (q (q (w 0xec0c3400785e6 0x40424e817e8043 0xc6223838c804f 0x1f1430582af023a) (w 0x171431b80031602 0x33841138290806f 0x4dc0f481f50106 0x1edc06c80030532)) (q (w 0x183401b87bb0e8a 0xde0018b01096a 0x1f1422b86f10f6d 0x93c1ba40398006) (w 0xe426d89d10c66 0xbbc0d481450e4e 0x2c0401b8a430c56 0xc3e287c7096a))) (q (q (w 0xe42c7839e8073 0xdc31a85050c4e 0xe625a80031602 0x18d4282828b0f6d) (w 0xc3e287c1006e 0xce412782388077 0x2744014823a807f 0xc319803f002a)) (q (w 0xec3e340158286 0x290c31a8039002a 0x2c0401b84b50c56 0xb5c20440158006) (w 0xe7c04d80070b12 0xe40a1801509ee 0x189c3158a430c6a 0xc58084b5006e))))))) (q (q (q (q (q (q (w 0x564e88664800f 0x6a014c4411991 0x149201bc0030702 0x37fc29640398006) (w 0xe401b88250077 0x12fc00d80410112 0x12d40018b01000e 0x2f0c27d89d0800f)) (q (w 0x16241cf40378d3e 0x7d201fc253061e 0x76c14c814518fa 0x22a409888828097) (w 0x1140b4404d8006 0x136052804c808b 0x203c027c0a9026d 0x1ff422081b080a3))) (q (q (w 0x14e0c680db101e 0x144098801318d5 0xc02980fb067e 0x4e003804d014a) (w 0x5e4026c04f0ff1 0x4c00d80d900a2 0x232a028c003000e 0x22c0fe4053819e)) (q (w 0x1c02640558352 0x4c00180d90036 0x1561938054809b 0x230c41d8021101d) (w 0x144003804d00aa 0x4c00180d90036 0x171411582ce8027 0xc5418985d10ba6)))) (q (q (q (w 0x36418c84410a0a 0x1140f7816901e6 0x1f143e98007009e 0x1f0c00987b70006) (w 0x1c02740218026 0x4c06c87b70f8a 0x4e01080a50006 0x5a4025850508a9)) (q (w 0x6c00980070066 0x842010c0030082 0x33cc0b383af0112 0x4dc21b821a8067) (w 0x79401988a503de 0xec0f6820103e2 0x10400d8013000e 0x52400188a30072))) (q (q (w 0xa413840218042 0xec0f6831303de 0x10400d8013000e 0x8400180f30072) (w 0x8407d804e8043 0x1c06f4021800e 0x8601080338026 0xee0f881fb06a1)) (q (w 0x8601089bb0025 0xcfa025c0f10a29 0x296a026c04f0b52 0x4e00980070722) (w 0x24c0d0805f0409 0x1c242228b43043a 0x41c48687110e02 0x6940d7816903de))))) (q (q (q (q (w 0x1461df831b0086 0x1c3db80130f9a 0xc3e287b90f92 0x502003c0330042) (w 0xc00d80410412 0x8610481a28027 0x3cc544802300dd 0xc00380110042)) (q (w 0x82c16181be8043 0xc00f82910526 0x21540a2808318fa 0x20ec44880490bc6) (w 0x2e5c08484bd1186 0x844bd8aa9028a 0x4c0d486570086 0x25e400380110006))) (q (q (w 0x8e00380110026 0x2fb2010c0210085 0x16dc2e885c503c2 0x141400f84470f3a) (w 0x7bc0b481090882 0x840038011009e 0x4400980230006 0xd7c0b04013800e)) (q (w 0x4c40780910632 0x4e01180070022 0x296a00fc2570171 0x8600185830b42) (w 0x31f41494023816a 0x1742fd4015802a 0x1c5d7807f0042 0x37400984b50046)))) (q (q (q (w 0x634398801316ca 0x10417383108027 0xc00d80070006 0x25ec43080508043) (w 0x4dc5cb80b10047 0x1d0411481a90cae 0xfe40b94033834a 0x172c1df89451b6e)) (q (w 0x1a74010887910fe 0x52400185250d1a 0x1b2202ac0070022 0x15e003809500ce) (w 0x42427c40598d1a 0x174011886480bb 0x1d04148822903ca 0x10c0d280830d9a))) (q (q (w 0xc00380110066 0x1a3401080238026 0x1a740b3805900aa 0x4c0a480030a4a) (w 0x142019c0070022 0x21fc2e588751032 0x16663d805880ab 0x9f4315858f04ed)) (q (w 0x1e74060856480bb 0x2c40248b9680bf 0x195c44588b710ca 0x6943a082290352) (w 0x1b241b2805c8093 0x4418683b701de 0x31ec2dd8059000e 0x149400380110066)))))) (q (q (q (q (q (w 0xce00981490006 0x164009814916f9 0x4c0a480070022 0x58425e809080b3) (w 0xcc02c805d901e 0xcc07180030082 0x44009814918f6 0x1c0088167000e)) (q (w 0xada019c0130292 0x1eb202cc0070682 0x111c04a87eb017a 0x21e417888b9007a) (w 0x4400188091116 0x1543fd4061800e 0x15943d940558082 0x203c00e80bd01ae))) (q (q (w 0xc020800700ae 0x315c0c580c4803b 0x32c02880f31016 0xefc00e84bd052e) (w 0x1dc402c80410452 0x1c543818657031a 0xc0d287410352 0x1c008805900c2)) (q (w 0xcc01c818d0e62 0x2acc0f7401d8026 0x1eb4223808d054a 0x1cdc01e87eb017a) (w 0x1c404888b10f2 0x6a438180030082 0x18b4078825a80af 0x312030c007068a)))) (q (q (q (w 0x12d402680f30096 0xefc0d2874100c2 0xd141a882c900ae 0x1641ab8041003a) (w 0xe400180070022 0x30fc2b1401d8026 0x3172025c3bf188e 0x66202cc01d0026)) (q (w 0x11c03e87ad0062 0x65c3f5818501d2 0x15c01e800b0222 0xd5c404888b10f2) (w 0x440ee80130072 0x7402c8007068a 0x20c2bc829a8063 0xf61df804b0ac6))) (q (q (w 0xd146e481e50062 0x4400e81dd00b2 0x6a43818041000e 0x7600181a50e82) (w 0x196c13881750a49 0x1c00880030042 0x86003801118b6 0xc63af82551309)) (q (w 0xec0ba81c10ea1 0xc41a280351656 0x13429284b5097a 0xc440798111022a) (w 0x316c00180070022 0x7400380110042 0x12443c401d8026 0x86001801b1012))))) (q (q (q (q (w 0x6c02a8023101d 0x4c00e80210006 0x59410982908043 0x4425a84bd0042) (w 0x7400d8013000e 0x8e0348003000a 0x5a408685050791 0x6c03680710046)) (q (w 0x4c0d48715003a 0x18b2011c0390006 0x341a580eb04d2 0x12d425e802102ca) (w 0x7400581210036 0x1a3c00c8003000a 0xe400380110046 0x140c035828e800b))) (q (q (w 0x5a40868505089e 0x1a3c00c816f000a 0x6c00380110046 0x4c0d48715003a) (w 0xba002c0390006 0x12d425e802102ca 0x6c00980070022 0x141308003003a)) (q (w 0xb4017400b8066 0x98400581ef0882 0x740038011000a 0xb7a002c0330026) (w 0x140eb80ef04ea 0x1600e8013000e 0x233c1df8d0b0435 0x1c00888cb004a)))) (q (q (q (w 0x52005c0030036 0x67c09b81450106 0x2fb2006c1a90cae 0x6c0068109006e) (w 0x315a006c4b50006 0x59400680158732 0x4425a84bd0016 0xc292801b000e)) (q (w 0x42440a8050801b 0x640b080908033 0x6343b8800b052e 0xc00d804d0002) (w 0x7400980070066 0x218400c400b800a 0x2c66480150212 0x1340f780010882))) (q (q (w 0xcc0098007001a 0xc002801d0036 0x740038011071e 0x5a000c013000a) (w 0x4002c0070056 0x241de8c688017 0x366f880068013 0x2e006807b0015)) (q (w 0xe2004c0030011 0x600080030016 0x2fa005c067000d 0x18d2007c003001e) (w 0x4e00081910286 0x42c1418ca50381 0x2bc15f868d09fe 0xe400380110002)))))))) (q (q (q (q (q (w 0xb3c08180a6802b 0x174c1cf81910552 0x4a00cc1dd0002 0x16dc15c80190ad2) (w 0x5c00a801103ba 0xe8a009c039000e 0x42e2801583a6 0x1c00886c90072)) (q (w 0x266a080088033 0xe40038019002d 0x7ac15c40138026 0xc0eb81ff194e) (w 0x4c00380110002 0x4e01c8007002e 0x4c000851b0691 0x77c00440178072))) (q (q (w 0x3a004c013002e 0x2400380111bfa 0x3f427f81708013 0x3e0008d410812) (w 0xe400085b90029 0x1c1e380108027 0xedc2df8240802b 0x4003825909ba)) (q (w 0xd4c1a5800e802f 0xe40038015002e 0x12f441d8052801f 0x13940008015809e) (w 0xc01c8041002f 0x1aac1038056803b 0x1c00882f10882 0x1cd40008543059a)))) (q (q (q (w 0xc01c80ed0352 0x188c01e40218012 0xc02081770a56 0x6943a081a90e06) (w 0x1f2c00081830042 0x24076801d01e6 0x6200ec0070022 0x3cc00587950306)) (q (w 0x12f406d831b088e 0x400e880f1012 0xc02080070022 0x110c0d9400b8012) (w 0x7bc0b4810d0ab6 0x215c4bd886b00ea 0x1cd4084885910c2 0x40d480150e2a))) (q (q (w 0xc01c804109ca 0x11200ac00b0012 0x5402e4019897a 0x2e00580030082) (w 0x27c5d889710525 0x150c1668056802b 0xe4000800901da 0x4400583450d06)) (q (w 0x79401e401d800e 0x1f2c4bf83150812 0x8a400e80cf01e6 0xc02084e50022) (w 0x150c1398007068a 0x1d040d487030002 0x2401c80ed034a 0x25c41ca401d8016))))) (q (q (q (q (w 0x7bc62382c70106 0x543818795088e 0x74404872f0352 0xb3413980030082) (w 0x400480ed0a86 0x2c1a286830072 0xc0200ac0070022 0x1c043810d089e)) (q (w 0x1c542a180410002 0x3b400180150352 0xbd2004c00b0012 0x7140e0816b0a02) (w 0x11e41a3400b8002 0x4b40ba8c650016 0x1c00880010006 0x342c16e400b8072))) (q (q (w 0x13c041809912f6 0x1c0088001026e 0xc00d804306ba 0x87a00ac0090016) (w 0x26e4277881708f2 0x7bc068844700c6 0x216440a897b10d6 0x4400080150212)) (q (w 0xc00d8559000e 0x203a00ac0090016 0x584001801b0032 0x2c00a80198ffa) (w 0x357417140158012 0x9242088b3f0142 0xe400380110002 0x1c0c013805a803b)))) (q (w 0x111c60080f903de 0x2054430879d0182 0x12d401f40218212 0x401c8b6503de) (w 0x25a400f4015802a 0x6c00380110196 0xfc0030016 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,215),(2,120409476776092),(3,152),(4,1573050),(5,1532087),(6,1581213),(7,136904970125494),(8,1425561),(9,1925265),(10,1892544),(11,9150621008876594782230),(12,136352328237086),(13,14362787926),(14,12550774929),(15,8670811954301173489686),(16,6715263409009736278039),(20,16711491665),(28,218),(39,48384350347286),(47,100952021201239343393849375),(61,14362878139),(67,9187514476687478636633),(141,193522167373904),(247,720976),(249,1121520564580032626),(263,559615093345517799776568885302),(289,124257364779122),(449,27649572944),(673,15705358563),(894,3383631),(1244,102816082436235),(1245,2039838),(1526,819754099772031030),(1619,96218610016391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082397 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0xc00d80130041 0x111c398811a8027 0x8602f879d0dfa 0x21ac4328013003d) (w 0x26e410740138016 0x150c1218bed194e 0x2194010801d0026 0x44000885910d6)) (q (w 0x2c00d8039000e 0x4600a80030012 0x42400a80170071 0x24005801b0022) (w 0x2400580190006 0x1bf422383828023 0x3a009c05f0f3a 0xa45f6400f8016))) (q (q (w 0x742a181f303de 0x21940438013001e 0x5400d8001000e 0x44004800b0006) (w 0x424043804e801f 0x6c0008007001e 0x240058003002a 0x600889bb0022)) (w 0x1ec00080050071 0x8003001a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h16 h31 h39 h48 h55 h59 h61 h79 h88 h94 h95 h97 h112 h119 h120 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3970 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z951,(R u39 Z1866 39),(R u126 Z2992 126)⟩,⟨⟨(R Z298 u66 66),Z4065,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1150 u31 31),(R u34 Z2134 34),Z3456⟩,⟨Z525,(R Z1362 u31 31),(R u111 Z2315 111),Z3684⟩,⟨Z691,Z1508,(R Z2673 u56 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3991,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z982 18),(R u34 Z1922 34),Z3111⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,Z1199,(R (R Z2193 u47 47) u59 59),Z3517⟩,⟨(R Z564 u79 79),Z1400,(R Z2377 u112 112),Z3733⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2723 u55 55),Z3903⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,Z1039,Z2011,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R Z405 u88 88),Z4148,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1265,Z2231,Z3560⟩,⟨Z616,Z1428,Z2525,Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1764 39),(R u126 Z2788 126),Z3924⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4042,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1074,Z2088,Z3357⟩,⟨(R u65 Z452 65),(R u18 Z1297 18),(R Z2271 u112 112),Z3615⟩,⟨Z637,Z1453,(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R u82 Z914 82),(R u34 Z1814 34),(R (R Z2934 u59 59) u61 61),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,Z1877,(R u126 Z2998 126)⟩,⟨⟨(R u39 Z307 39),Z4072,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3464⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),(R u48 Z2331 48),Z3703⟩,⟨Z702,(R Z1526 u62 62),Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4122,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1236,(R u111 Z2201 111),Z3536⟩,⟨(R Z588 u16 16),Z1406,(R u48 Z2449 48),Z3741⟩,⟨Z815,(R u34 (R Z1729 u2 2) 34),Z2736,Z3910⟩⟩,⟨⟨⟨Z186,Z4024,Z186,Z186⟩,Z1051,(R u120 Z2053 120),Z3321⟩,⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R u48 Z2240 48),Z3577⟩,⟨Z620,Z1433,(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u18 Z893 18),Z1782,(R u126 Z2799 126),Z3932⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1082 18),Z2102,Z3395⟩,⟨Z486,(R u18 Z1306 18),Z2283,Z3620⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),Z2624,Z3847⟩,⟨Z924,(R u98 Z1829 98),Z2947,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3981,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z966,(R (R Z1900 u97 97) u103 103),(R u126 Z3010 126)⟩,⟨⟨Z314,Z4077,Z314,Z314⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2160 98),Z3489⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),(R Z2354 u62 62),Z3719⟩,⟨(R Z718 u94 94),(R (R Z1629 u16 16) u31 31),(R u120 Z2691 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z383,Z4128,Z383,Z383⟩,Z1248,(R u111 Z2214 111),Z3542⟩,⟨Z597,Z1413,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3758⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4029,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1058,Z2065,Z3328⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,Z2252,Z3589⟩,⟨Z625,Z1439,(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨(R u82 Z901 82),Z1799,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4054,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R Z2114 u97 97),Z3422⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),(R (R Z2299 u47 47) u61 61),Z3637⟩,⟨Z654,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z936,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3985,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),(R u34 Z1911 34),(R Z3092 u59 59)⟩,⟨⟨(R u39 Z318 39),Z4097,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1187,Z2170,Z3496⟩,⟨Z548,Z1394,Z2364,Z3725⟩,⟨(R Z722 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2700,Z3899⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,Z1027,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,Z1259,Z2226,Z3547⟩,⟨Z612,Z1424,Z2499,Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R u126 (R u120 Z2781 120) 126),Z3920⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4035,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1065,Z2077,Z3339⟩,⟨(R u65 Z446 65),Z1287,Z2259,Z3596⟩,⟨Z631,Z1444,Z2594,Z3813⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2920,Z3942⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,Z1129,(R u34 Z2122 34),Z3432⟩,⟨Z518,Z1343,(R u111 Z2304 111),Z3651⟩,⟨(R Z666 u79 79),Z1501,Z2647,Z3863⟩,⟨Z941,Z1852,Z2968,(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3971 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u39 Z1867 39),Z2994⟩,⟨⟨Z300,Z4068,Z300,Z300⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3460⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),(R Z2327 u125 125),Z3686⟩,⟨(R Z694 u16 16),Z1512,(R u120 Z2678 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),(R u34 Z1923 34),Z3112⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4118,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R Z1205 u56 56),(R (R Z2195 u47 47) u59 59),Z3521⟩,⟨Z565,Z1401,(R u127 (R u111 Z2420 111) 127),Z3735⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z175,Z4019,Z175,Z175⟩,Z1044,(R u48 (R u39 Z2013 39) 48),Z3317⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,Z1267,Z2233,Z3572⟩,⟨Z617,Z1429,(R Z2537 u97 97),Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1765 39),(R u126 (R u120 Z2793 120) 126),Z3925⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4043,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,Z2089,Z3359⟩,⟨Z460,(R u18 Z1299 18),(R Z2275 u112 112),Z3616⟩,⟨Z638,Z1455,(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3976 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,Z1886,(R u126 Z3003 126)⟩,⟨⟨Z308,Z4073,Z308,Z308⟩,Z1167,(R u98 Z2154 98),Z3465⟩,⟨Z532,Z1369,(R u48 Z2333 48),Z3704⟩,⟨Z704,Z1606,Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4125,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1239,(R u111 Z2203 111),Z3538⟩,⟨(R Z590 u16 16),Z1407,(R u48 Z2452 48),Z3745⟩,⟨Z817,(R u98 Z1735 98),Z2745,Z3911⟩⟩,⟨⟨⟨Z187,Z4026,Z187,Z187⟩,Z1052,(R u120 Z2056 120),Z3323⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R u48 Z2241 48),Z3578⟩,⟨Z621,Z1436,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R u18 Z896 18),Z1792,(R u120 Z2897 120),Z3933⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),Z2106,Z3397⟩,⟨Z497,(R u82 Z1316 82),Z2285,Z3632⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),Z2630,Z3848⟩,⟨Z926,(R u98 Z1836 98),Z2948,Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z967,(R (R Z1901 u97 97) u103 103),Z3015⟩,⟨⟨(R u39 Z315 39),Z4081,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3491⟩,⟨Z542,(R (R Z1390 u95 95) u123 123),(R u126 Z2361 126),Z3721⟩,⟨Z719,(R (R Z1630 u16 16) u31 31),(R u120 Z2692 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1021 u88 88),(R u98 Z1950 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z384,Z4130,Z384,Z384⟩,Z1251,(R Z2220 u123 123),Z3543⟩,⟨Z598,Z1418,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3760⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,Z1059,Z2067,Z3333⟩,⟨(R u65 Z440 65),Z1283,Z2253,Z3591⟩,⟨Z626,Z1440,(R u98 (R u82 Z2583 82) 98),Z3808⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3938⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4055,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1108 82),(R Z2115 u97 97),Z3424⟩,⟨Z512,(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨Z663,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2643 u119 119),Z3860⟩,⟨Z937,(R u98 Z1840 98),(R Z2963 u125 125),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z973 18),(R u34 Z1916 34),(R Z3093 u59 59)⟩,⟨⟨(R u39 Z319 39),Z4099,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1188,Z2174,Z3498⟩,⟨Z554,Z1395,(R u126 Z2365 126),Z3726⟩,⟨(R Z723 u94 94),(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),Z2719,Z3900⟩⟩,⟨⟨⟨Z147,Z4013,Z147,Z147⟩,Z1032,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z402 u88 88),Z4143,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1260,(R u48 Z2228 48),Z3550⟩,⟨Z613,Z1425,Z2511,Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1751 39),(R u120 Z2782 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1069,Z2080,Z3341⟩,⟨(R u65 Z447 65),Z1288,Z2265,Z3602⟩,⟨Z632,Z1446,Z2597,Z3817⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),Z2921,Z3943⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,Z1130,(R u34 Z2125 34),Z3434⟩,⟨Z519,Z1344,(R u111 Z2306 111),Z3661⟩,⟨Z671,Z1502,Z2655,Z3864⟩,⟨Z948,(R u39 Z1854 39),Z2969,(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3973 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,(R u39 Z1868 39),Z2995⟩,⟨⟨(R u39 Z304 39),Z4069,(R u39 Z304 39),(R u39 Z304 39)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3462⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),Z2329,Z3688⟩,⟨(R Z695 u16 16),Z1514,(R u120 Z2679 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),(R u98 Z1932 98),Z3113⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4119,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1208 u56 56),(R (R Z2196 u47 47) u59 59),Z3524⟩,⟨Z575,Z1403,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3738⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,Z1046,(R u48 (R u39 Z2016 39) 48),Z3318⟩,⟨⟨(R u1 Z411 1),Z4150,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,(R u48 Z2235 48),Z3574⟩,⟨Z618,Z1430,(R Z2538 u97 97),Z3791⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,(R u126 (R u120 Z2794 120) 126),Z3929⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),Z2093,Z3375⟩,⟨Z472,(R u18 Z1303 18),Z2276,Z3618⟩,⟨Z639,Z1464,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z917,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3978 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,Z1887,(R u126 Z3004 126)⟩,⟨⟨(R u39 Z309 39),Z4074,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2157 98),Z3467⟩,⟨Z534,Z1370,(R u48 Z2342 48),Z3706⟩,⟨Z706,Z1617,Z2683,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z378 u16 16),Z4126,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1242,(R u111 Z2207 111),Z3539⟩,⟨Z593,Z1411,(R u48 (R Z2456 u47 47) 48),Z3747⟩,⟨Z820,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4027,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1053,(R (R Z2059 u103 103) u112 112),Z3325⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,(R u48 Z2242 48),Z3579⟩,⟨Z622,Z1437,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R u18 Z898 18),(R (R Z1794 u97 97) u103 103),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4050,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),Z2109,Z3399⟩,⟨Z498,(R u82 Z1322 82),Z2294,Z3633⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),Z2636,Z3849⟩,⟨Z934,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3983,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u34 Z1906 34),Z3071⟩,⟨⟨(R u39 Z316 39),Z4083,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1184,(R u98 Z2163 98),Z3493⟩,⟨Z546,(R (R Z1392 u95 95) u123 123),Z2362,Z3722⟩,⟨(R Z720 u94 94),(R (R Z1631 u16 16) u31 31),Z2693,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u39 Z1962 39),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z388,Z4131,Z388,Z388⟩,Z1254,Z2223,Z3545⟩,⟨Z600,Z1421,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3762⟩,⟨Z830,(R u98 Z1742 98),Z2753,Z3918⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1063,Z2070,Z3335⟩,⟨(R u65 Z441 65),Z1285,Z2257,Z3594⟩,⟨Z628,Z1441,(R u98 (R u82 Z2586 82) 98),Z3809⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z275,Z4057,Z275,Z275⟩,(R u82 Z1109 82),Z2117,Z3427⟩,⟨Z513,(R Z1337 u94 94),(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨Z664,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨Z938,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3987,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),(R u34 Z1917 34),(R Z3094 u59 59)⟩,⟨⟨(R u39 Z320 39),Z4114,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1190,Z2179,Z3500⟩,⟨Z558,Z1398,(R u126 Z2374 126),Z3729⟩,⟨Z735,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4014,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1037,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R Z403 u88 88),Z4144,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1262,(R u48 Z2229 48),Z3553⟩,⟨Z614,Z1426,Z2512,Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1752 39),(R u120 Z2783 120),Z3922⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4039,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1070,Z2083,Z3352⟩,⟨(R u65 Z449 65),(R u18 Z1290 18),Z2269,Z3613⟩,⟨Z633,Z1447,Z2598,Z3823⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),Z2922,Z3944⟩⟩,⟨⟨⟨Z293,Z4062,Z293,Z293⟩,Z1135,(R u34 Z2128 34),Z3445⟩,⟨Z522,Z1349,Z2309,Z3680⟩,⟨Z680,Z1503,Z2656,Z3866⟩,⟨Z949,(R u39 Z1855 39),(R Z2990 u62 62),(R Z3966 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z1872,(R u126 Z2997 126)⟩,⟨⟨Z305,Z4071,Z305,Z305⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3463⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),(R u48 Z2330 48),Z3697⟩,⟨Z701,(R Z1525 u62 62),(R u120 Z2680 120),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,Z1235,Z2200,Z3525⟩,⟨(R Z586 u16 16),Z1404,(R u48 Z2446 48),Z3739⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),Z2733,Z3908⟩⟩,⟨⟨⟨Z185,Z4023,Z185,Z185⟩,Z1048,(R u48 (R u39 Z2020 39) 48),Z3319⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1271,(R u48 Z2236 48),Z3575⟩,⟨Z619,Z1432,(R Z2539 u97 97),Z3792⟩,⟨(R u18 Z887 18),Z1780,(R u120 Z2795 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4045,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),Z2096,Z3392⟩,⟨(R Z484 u2 2),(R u18 Z1305 18),Z2281,Z3619⟩,⟨Z643,(R (R Z1469 u31 31) u61 61),Z2623,Z3843⟩,⟨Z922,(R u98 Z1828 98),Z2946,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3979 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,Z1898,Z3007⟩,⟨⟨(R u39 Z310 39),Z4076,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2158 98),Z3488⟩,⟨Z536,Z1381,(R u48 Z2344 48),Z3716⟩,⟨Z710,(R Z1628 u31 31),(R u120 Z2690 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R u126 Z3220 126)⟩,⟨⟨Z380,Z4127,Z380,Z380⟩,Z1247,(R u111 Z2209 111),Z3540⟩,⟨Z595,Z1412,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3756⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4028,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1057,Z2064,Z3327⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2247,Z3582⟩,⟨Z624,Z1438,(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1795 u97 97) u103 103),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4051,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1088 18),(R Z2112 u97 97),Z3412⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3635⟩,⟨Z653,Z1490,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨Z935,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3984,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z971 18),(R u34 Z1910 34),Z3087⟩,⟨⟨Z317,Z4093,Z317,Z317⟩,Z1185,Z2166,Z3495⟩,⟨Z547,(R (R Z1393 u95 95) u123 123),(R u126 Z2363 126),Z3724⟩,⟨(R Z721 u94 94),(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z2697,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,(R u39 Z1965 39),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z400 u88 88),Z4141,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1256,(R u48 Z2224 48),Z3546⟩,⟨Z610,Z1423,Z2488,Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2779 u56 56) u62 62),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4034,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1064,Z2076,Z3337⟩,⟨(R u65 Z443 65),Z1286,Z2258,Z3595⟩,⟨Z630,Z1442,(R u98 (R u82 Z2587 82) 98),Z3810⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2912,Z3941⟩⟩,⟨⟨⟨Z282,Z4058,Z282,Z282⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3428⟩,⟨Z517,Z1341,(R u111 Z2303 111),Z3644⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨Z940,Z1850,Z2965,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3988,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),(R u34 Z1918 34),(R Z3096 u59 59)⟩,⟨⟨Z329,Z4116,Z329,Z329⟩,Z1196,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨(R Z559 u79 79),Z1399,(R u126 Z2375 126),Z3730⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,Z1038,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 Z3271 63)⟩,⟨⟨(R Z404 u88 88),Z4147,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1264,(R u48 Z2230 48),Z3559⟩,⟨Z615,Z1427,Z2513,Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1763 39),(R u126 Z2787 126),Z3923⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1072,Z2086,Z3353⟩,⟨(R u65 Z450 65),(R u18 Z1293 18),(R Z2270 u112 112),Z3614⟩,⟨Z634,Z1452,(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4063,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1141,(R u34 Z2131 34),Z3452⟩,⟨Z524,Z1355,(R u111 Z2313 111),Z3683⟩,⟨Z681,Z1506,(R Z2670 u56 56),Z3868⟩,⟨Z950,Z1860,(R Z2991 u62 62),(R Z3967 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
