import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2075695 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 25841342136334) (lf 50583642390554) (lf 133051376877596)) (node (lf 44532435656719) (lf 12416622741) (lf 132506789159081) (lf 16107044931)) (node (lf 6936696433977169445004) (lf 12685107373) (lf 16443662549) (lf 6936696433977169445004)) (node (lf 3288670247) (lf 15906480331) (lf 3293533) (lf 3288670247))) (node (node (lf 9597689991) (lf 7583703081) (lf 6174670880) (lf 15704809578)) (node (lf 3422773267) (lf 12349530278) (lf 62129722712141) (lf 15704342614)) (node (lf 270361) (lf 811075) (lf 136905574121656) (lf 270361)) (node (lf 8560118009301034123400) (lf 7583965261) (lf 3219847) (lf 8560118009301034123400))) (node (node (lf 1812062219) (lf 63225878454323) (lf 1908965) (lf 128654538260526)) (node (lf 30238247673863) (lf 101717107875993) (lf 62129655578704) (lf 16241279077)) (node (lf 1417379) (lf 15436677319) (lf 3244301) (lf 1417379)) (node (lf 129205167055019) (lf 14228807826) (lf 133050571571216) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 6863008549520194945170) (lf 127558852591782) (lf 12482797626)) (node (lf 50031738724379) (lf 103916399648939) (lf 63779392602162) (lf 50031738724379)) (node (lf 88858040197222780681601030) (lf 50033081294923) (lf 3277107) (lf 88858040197222780681601030)) (node (lf 11611234445) (lf 47834259308566) (lf 131951596797976) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 96218744414351) (lf 6241869901) (lf 12215148598)) (node (lf 97317584773257) (lf 16443154581) (lf 9150666052578913616040) (lf 737358)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 136905641074869) (lf 8117414155484147122316)) (node (lf 7046832169) (lf 14832738445) (lf 3342691) (lf 7046832169))) (node (node (lf 13355835527) (lf 97318524493969) (lf 106994141352965631956762658) (lf 16241680498)) (node (lf 12013756563) (lf 3825655849) (lf 16175177963) (lf 827482)) (node (lf 10805780625) (lf 1876169) (lf 16376496316) (lf 10805780625)) (node (lf 58827831877675) (lf 132505178546321) (lf 95667175669776) (lf 58827831877675))) (node (node (lf 11476770955) (lf 92487031301390908245950482) (lf 57731273482311) (lf 102266795671606)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 132507057856721) (lf 128658296356966)) (node (lf 1876137) (lf 7047028807) (lf 3326231) (lf 1876137)) (node (lf 8633859947400709554314) (lf 761941) (lf 10939990040) (lf 8633859947400709554314))) (node (node (lf 43433863536651) (lf 8929061901273685835922) (lf 62129454243913) (lf 12483076154)) (node (lf 10537361555) (lf 103366643826842) (lf 133605898215603) (lf 10537361555)) (node (lf 96218610196615) (lf 99740291233316286277107722) (lf 3178821) (lf 96218610196615)) (node (lf 15906250925) (lf 712729) (lf 10940022812) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 12839352759550854397980) (lf 1335374)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 59380809154602) (lf 15704342606)) (node (lf 1269903) (lf 3825606689) (lf 8121131113) (lf 1269903)) (node (lf 11342766217) (lf 43985767317518) (lf 3178861) (lf 11342766217))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 1089997568963535010) (lf 102266258800686)) (node (lf 86321931657363) (lf 3825639449) (lf 15906726061) (lf 16107044954)) (node (lf 417827) (lf 125358554317000) (lf 3162371) (lf 417827)) (node (lf 58827831861259) (lf 50033618231379) (lf 9664315408) (lf 58827831861259))) (node (node (lf 11476885643) (lf 133602945179827) (lf 57181517430822) (lf 12214550582)) (node (lf 828750302635262088) (lf 1531963) (lf 132506990543024) (lf 131957099724906)) (node (lf 1026919682631073954) (lf 14027399367) (lf 3227941) (lf 1026919682631073954)) (node (lf 4094009387) (lf 16443416787) (lf 10201096216) (lf 4094009387))) (node (node (lf 96216999387275) (lf 7852171315) (lf 108807751488355205353373736) (lf 131953878499386)) (node (lf 12550627467) (lf 4094124085) (lf 133605831098546) (lf 12550627467)) (node (lf 100617059360903) (lf 6241755211) (lf 3293509) (lf 100617059360903)) (node (lf 8707709976289488486540) (lf 598041) (lf 10469531676) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 3288719377) (lf 761937) (lf 1335386)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 129758144512170) (lf 737366)) (node (lf 2214830097) (lf 3758489632) (lf 16712106216) (lf 2214830097)) (node (lf 15637815465) (lf 5436465229) (lf 3277173) (lf 15637815465))) (node (node (lf 110512261243017) (lf 1080961228892078224) (lf 860261) (lf 11677679662)) (node (lf 117108525703317) (lf 8120639513) (lf 15906480301) (lf 15704342629)) (node (lf 1466531) (lf 56630687948871) (lf 3326211) (lf 1466531)) (node (lf 129204361732267) (lf 63228026183699) (lf 15369109520) (lf 129204361732267))) (node (node (lf 86321394720907) (lf 102816619585683) (lf 127558852821190) (lf 128655075131446)) (node (lf 101165808427144) (lf 32989308665898) (lf 64329148555347) (lf 136355548954736)) (node (lf 30239724199943) (lf 14027399305) (lf 3162407) (lf 30239724199943)) (node (lf 7315267629) (lf 5839151175) (lf 10201374744) (lf 7315267629))) (node (node (lf 11745222795) (lf 12685058227) (lf 136904835915977) (lf 704579)) (node (lf 3394471143134332141580) (lf 11658617006051033448476) (lf 13724918087123332661300) (lf 3394471143134332141580)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 3162443) (lf 6715398561535624495238)) (node (lf 26941189316623) (lf 51133398212635) (lf 10469810204) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 97318524510375) (lf 50033282596890) (lf 136349911810076)) (node (lf 2951695242168969052168) (lf 16443187381) (lf 136904835670185) (lf 16241279043)) (node (lf 8117288054694580748428) (lf 12685107357) (lf 16443662517) (lf 8117288054694580748428)) (node (lf 3825541159) (lf 14832771277) (lf 3318163) (lf 3825541159))) (node (node (lf 11208302727) (lf 7583703057) (lf 1859683) (lf 16107044899)) (node (lf 5570256915) (lf 12282380454) (lf 13429734148749317144620) (lf 16107044950)) (node (lf 270353) (lf 11953940565911115726914) (lf 16443613405) (lf 270353)) (node (lf 1400875) (lf 7583965257) (lf 83572547584016) (lf 1400875))) (node (node (lf 5033287691) (lf 32439284424723) (lf 1941733) (lf 131953073193006)) (node (lf 47832447000599) (lf 136901614297257) (lf 62129655578672) (lf 16242221170)) (node (lf 1482915) (lf 13423403142) (lf 3162383) (lf 1482915)) (node (lf 129204361715851) (lf 1744981) (lf 136349106503696) (lf 129204361715851))) (node (node (lf 1171471) (lf 8929061901273753084066) (lf 127008761233574) (lf 12482887738)) (node (lf 50031738707987) (lf 103916399583387) (lf 63228495937586) (lf 50031738707987)) (node (lf 88859811084653856798556166) (lf 58829174317131) (lf 3309881) (lf 88859811084653856798556166)) (node (lf 15906218155) (lf 712789) (lf 133051108442136) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 96768768688294) (lf 6241869853) (lf 12482723875)) (node (lf 114909770817673) (lf 9002857885867424759956) (lf 1925227) (lf 827470)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 16443416757) (lf 8117414157133615890572)) (node (lf 7046897705) (lf 15906480269) (lf 3211625) (lf 7046897705))) (node (node (lf 13356032135) (lf 132503030849705) (lf 106994141370980030466244642) (lf 16643981347)) (node (lf 14161240211) (lf 3825655833) (lf 132507057873101) (lf 1876058)) (node (lf 88521223381137) (lf 1745101) (lf 16376365244) (lf 88521223381137)) (node (lf 32438747488267) (lf 131955422757064) (lf 100065222246416) (lf 32438747488267))) (node (node (lf 10403045515) (lf 92487031319405306755432466) (lf 57731273482279) (lf 12214362166)) (node (lf 10256777027746147745798) (lf 833265998702641304) (lf 132507057856689) (lf 131956831289446)) (node (lf 1482925) (lf 663625) (lf 3326235) (lf 1482925)) (node (lf 8633913990596238000266) (lf 958549) (lf 95667712540696) (lf 8633913990596238000266))) (node (node (lf 43433863536647) (lf 1482805) (lf 62129454243881) (lf 15369453626)) (node (lf 10537361547) (lf 103366643761306) (lf 134156727894226) (lf 10537361547)) (node (lf 127005338443943) (lf 13691871370) (lf 3195205) (lf 127005338443943)) (node (lf 12684992653) (lf 991317) (lf 95667980976156) (lf 12684992653)))) (node (node (node (lf 4764803079) (lf 1450033) (lf 14832803997) (lf 704547)) (node (lf 7674638247921714299016) (lf 30790016974886) (lf 58830449360938) (lf 16107044942)) (node (lf 10738679950) (lf 4026990640) (lf 8121032761) (lf 10738679950)) (node (lf 15637749927) (lf 43985767284750) (lf 3244397) (lf 15637749927))) (node (node (lf 92919001325703) (lf 797232803100295312) (lf 1089999767986790562) (lf 11677491246)) (node (lf 99516071190675) (lf 8120639541) (lf 16175177933) (lf 16241279066)) (node (lf 811043) (lf 1630279) (lf 3187075) (lf 811043)) (node (lf 90068884478223274941366282) (lf 63228026200147) (lf 9664380944) (lf 90068884478223274941366282))) (node (node (lf 13624369291) (lf 102816485367955) (lf 56631426072614) (lf 12214640694)) (node (lf 87971199090824) (lf 33539064487979) (lf 132506722107568) (lf 133056611369066)) (node (lf 1368103) (lf 15638012103) (lf 3260709) (lf 1368103)) (node (lf 7315234859) (lf 16443482325) (lf 10201186328) (lf 7315234859))) (node (node (lf 9731956871) (lf 4094107701) (lf 136905372803303) (lf 133053390143546)) (node (lf 837755303000948874) (lf 4094124077) (lf 2007157) (lf 837755303000948874)) (node (lf 127005875364007) (lf 7315497035) (lf 3342661) (lf 127005875364007)) (node (lf 1433647) (lf 991257) (lf 10469621788) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 7583703087) (lf 761889) (lf 15435874339)) (node (lf 1812127763) (lf 101717107957927) (lf 129758144315562) (lf 827478)) (node (lf 270365) (lf 581699) (lf 136905574121656) (lf 270365)) (node (lf 12416524425) (lf 7583965263) (lf 3342709) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 1466419) (lf 893029) (lf 11677769774)) (node (lf 117110136316053) (lf 94300641405253634983526424) (lf 8855504637150434525356) (lf 15705350250)) (node (lf 1859747) (lf 47834057990151) (lf 3350935) (lf 1859747)) (node (lf 102815948431499) (lf 102157552558725185994768402) (lf 126453501706256) (lf 102815948431499))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 127558852821158) (lf 131953610063926)) (node (lf 828750302635262088) (lf 32989308665882) (lf 64329148555315) (lf 136355683172466)) (node (lf 56628540203047) (lf 15638012041) (lf 3326247) (lf 56628540203047)) (node (lf 7315365933) (lf 5839151127) (lf 15369175064) (lf 7315365933))) (node (node (lf 11745222791) (lf 12148170901) (lf 136904835915945) (lf 737347)) (node (lf 103914386186389) (lf 103916399665309) (lf 16712114419) (lf 103914386186389)) (node (lf 8486285992611741450374) (lf 3984911095072614334476) (lf 3162451) (lf 8486285992611741450374)) (node (lf 26391433527334) (lf 50583642456138) (lf 126454307012636) (lf 26391433527334))))) (node (node (node (node (lf 1204359) (lf 97318524510351) (lf 1810525) (lf 11677319203)) (node (lf 88520417992841) (lf 12685058197) (lf 8855486620552901755048) (lf 16643981379)) (node (lf 8117414157133615939732) (lf 12685058205) (lf 16712114389) (lf 8117414157133615939732)) (node (lf 7046766631) (lf 15906513101) (lf 3162467) (lf 7046766631))) (node (node (lf 13355786375) (lf 97318524526737) (lf 63229100089443) (lf 16107462768)) (node (lf 10403094675) (lf 1515577) (lf 13429720636300764741676) (lf 16241279062)) (node (lf 10805813401) (lf 1679561) (lf 16443613373) (lf 10805813401)) (node (lf 32438747504683) (lf 7583965201) (lf 85771570872336) (lf 32438747504683))) (node (node (lf 5033385995) (lf 63225878470707) (lf 2007269) (lf 133052584837166)) (node (lf 47832446984211) (lf 136901614297241) (lf 62129655382064) (lf 16643981413)) (node (lf 1417385) (lf 1646665) (lf 3162391) (lf 1417385)) (node (lf 129205167022219) (lf 696403) (lf 85772107743256) (lf 129205167022219))) (node (node (lf 43431850270727) (lf 8929043885775664726162) (lf 1908841) (lf 12482953274)) (node (lf 50031738707979) (lf 102816351084699) (lf 134706483716275) (lf 50031738707979)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 3277117) (lf 88859811120682653817520134)) (node (lf 12685025453) (lf 712777) (lf 136349643374616) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 96768768688270) (lf 6241820701) (lf 12483584058)) (node (lf 114910844559497) (lf 1499191) (lf 59380809351242) (lf 1876046)) (node (lf 1319067) (lf 4094107681) (lf 9150688575524852891828) (lf 1319067)) (node (lf 11879653543) (lf 44535523139599) (lf 3309929) (lf 11879653543))) (node (node (lf 891803995215036551) (lf 132503030849681) (lf 133606435250403) (lf 16644333688)) (node (lf 14161436819) (lf 8120639543) (lf 132507057873069) (lf 15435874394)) (node (lf 319523) (lf 1876173) (lf 15839494332) (lf 319523)) (node (lf 58827831894059) (lf 114912656949392) (lf 102264245534736) (lf 58827831894059))) (node (node (lf 11476787339) (lf 102816619602099) (lf 57181517660230) (lf 12214452278)) (node (lf 1253401) (lf 1116994424628740264) (lf 132506990739664) (lf 133056342933606)) (node (lf 1876141) (lf 860233) (lf 3178789) (lf 1876141)) (node (lf 1417261) (lf 696341) (lf 100065759117336) (lf 1417261))) (node (node (lf 9961448974183116652550) (lf 3825639475) (lf 108807456308923179341512744) (lf 126456320278586)) (node (lf 12550643867) (lf 102816283967642) (lf 134156727894194) (lf 12550643867)) (node (lf 100616656707719) (lf 1679437) (lf 3227973) (lf 100616656707719)) (node (lf 15906349229) (lf 696345) (lf 100066027552796) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 3288719405) (lf 14832738461) (lf 1335382)) (node (lf 7674638256168252850316) (lf 30790016974870) (lf 130307900334251) (lf 16241279054)) (node (lf 1318945) (lf 4026990624) (lf 66528238960696) (lf 1318945)) (node (lf 12416589993) (lf 43435675926542) (lf 3342701) (lf 12416589993))) (node (node (lf 92919001391241) (lf 1080961229026328720) (lf 1876069) (lf 11677581358)) (node (lf 99516339626131) (lf 3825541145) (lf 16175177901) (lf 16643981402)) (node (lf 1368227) (lf 47834058006599) (lf 3285391) (lf 1368227)) (node (lf 102816082665643) (lf 63228026216531) (lf 9664413712) (lf 102816082665643))) (node (node (lf 13624500363) (lf 133603213615283) (lf 128108608643239) (lf 15369420854)) (node (lf 101165808427156) (lf 33539064422427) (lf 1085497268139327664) (lf 136355146301546)) (node (lf 30239724216359) (lf 13490512009) (lf 3309861) (lf 30239724216359)) (node (lf 4094042157) (lf 14832803989) (lf 10201251864) (lf 4094042157))) (node (node (lf 96216999387271) (lf 7852236853) (lf 132506789404873) (lf 136351925076026)) (node (lf 1286173) (lf 4094124061) (lf 66528306159701) (lf 1286173)) (node (lf 127005338427527) (lf 6241787981) (lf 3162439) (lf 127005338427527)) (node (lf 26941189349415) (lf 12691900401952093700120) (lf 10469687324) (lf 26941189349415)))) (node (node (node (lf 4764917767) (lf 7583703085) (lf 6241787937) (lf 15436374118)) (node (lf 3422740499) (lf 101167352135846) (lf 129207784521898) (lf 1876054)) (node (lf 2214797329) (lf 614467) (lf 16712106168) (lf 2214797329)) (node (lf 15637881001) (lf 5436465169) (lf 3252619) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 958565) (lf 15369355310)) (node (lf 954862087519248530) (lf 101717107974297) (lf 1974385) (lf 16107044965)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 3293449) (lf 10773348927599370633250)) (node (lf 129205167038635) (lf 102158438002440724053245970) (lf 128652524994576) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 133602945163411) (lf 1044962122311188646) (lf 133053121708086)) (node (lf 1269787) (lf 32989308600346) (lf 63779392733266) (lf 1269787)) (node (lf 56628003266567) (lf 1044949476249747592) (lf 3162411) (lf 56628003266567)) (node (lf 11879686315) (lf 5839052823) (lf 126454038577176) (lf 11879686315))) (node (node (lf 783705509597364358) (lf 16443154611) (lf 136905372803273) (lf 15435874371)) (node (lf 121506572230805) (lf 12685107381) (lf 136905641320661) (lf 121506572230805)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 3293523) (lf 8486322021408760414342)) (node (lf 26391433527310) (lf 414381199000682522) (lf 128653330300956) (lf 26391433527310))))) (node (node (node (node (lf 1335431) (lf 97318524477583) (lf 6241869909) (lf 11678277678)) (node (lf 97316510998665) (lf 16443220149) (lf 9150634525732254580904) (lf 704590)) (node (lf 8117414157133615939724) (lf 12684992669) (lf 16712114357) (lf 8117414157133615939724)) (node (lf 3825606697) (lf 15906611405) (lf 3309923) (lf 3825606697))) (node (node (lf 11208351879) (lf 132503030849709) (lf 106993846205060452603936802) (lf 16241279011)) (node (lf 12013707411) (lf 3825655861) (lf 13429734148748914294828) (lf 16643981398)) (node (lf 10805813393) (lf 1745097) (lf 16376496348) (lf 10805813393)) (node (lf 58827026571307) (lf 132505178579089) (lf 10939924496) (lf 58827026571307))) (node (node (lf 9597722763) (lf 63225878437907) (lf 1892455) (lf 136351119769646)) (node (lf 47832446984199) (lf 136901614280857) (lf 62129386946608) (lf 16644874360)) (node (lf 1482921) (lf 598087) (lf 3293463) (lf 1482921)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 10200834072) (lf 6862972516324592599178))) (node (node (lf 43433863553039) (lf 8929061900174174208146) (lf 66528037642343) (lf 12482986042)) (node (lf 10404224881745549475850) (lf 103366643826858) (lf 134706483585203) (lf 10404224881745549475850)) (node (lf 100617059377319) (lf 50033081278475) (lf 3350935) (lf 100617059377319)) (node (lf 11879686285) (lf 991319) (lf 10469269532) (lf 11879686285)))) (node (node (node (lf 89070240874630) (lf 96768768655502) (lf 6241755165) (lf 639011)) (node (lf 6493974569610265067656) (lf 31339772796967) (lf 59380809351210) (lf 15435874382)) (node (lf 1319055) (lf 4094042145) (lf 2039929) (lf 1319055)) (node (lf 12416524455) (lf 43985767317574) (lf 3342697) (lf 12416524455))) (node (node (lf 9740205152083657170950) (lf 132503030833297) (lf 1053968771944571042) (lf 100067235512366)) (node (lf 945853788618653843) (lf 66524279136297) (lf 15906726093) (lf 15704342618)) (node (lf 352291) (lf 1876181) (lf 134156258083004) (lf 352291)) (node (lf 58827026554891) (lf 1728595) (lf 9664225296) (lf 58827026554891))) (node (node (lf 13624270987) (lf 100617462112403) (lf 57181517660198) (lf 12214517814)) (node (lf 3825410057) (lf 1116994424494424216) (lf 132506990739632) (lf 136354877866086)) (node (lf 1876149) (lf 598025) (lf 3195173) (lf 1876149)) (node (lf 3288703019) (lf 14832804051) (lf 102264782405656) (lf 3288703019))) (node (node (lf 9731956875) (lf 4094074931) (lf 108807751456828358694338600) (lf 128655343566906)) (node (lf 12550627475) (lf 1548349) (lf 134156727763122) (lf 12550627475)) (node (lf 127005875314855) (lf 5436448843) (lf 3260741) (lf 127005875314855)) (node (lf 15906218125) (lf 991305) (lf 102265050841116) (lf 15906218125)))) (node (node (node (lf 2617368583) (lf 3288719401) (lf 121510263619740) (lf 737315)) (node (lf 7674638256168252850312) (lf 30790016876566) (lf 129758144512202) (lf 16643981390)) (node (lf 2214830105) (lf 4026925088) (lf 136905641238713) (lf 2214830105)) (node (lf 11879653513) (lf 1712209) (lf 3285391) (lf 11879653513))) (node (node (lf 110511187435657) (lf 1080961229026295952) (lf 827491) (lf 11677646894)) (node (lf 99516339658901) (lf 8120639529) (lf 132507057627309) (lf 15435874405)) (node (lf 1400995) (lf 56630151028807) (lf 3293443) (lf 1400995)) (node (lf 96218878664843) (lf 50033618214931) (lf 9664503824) (lf 96218878664843))) (node (node (lf 9887652997286160605194) (lf 133602810945683) (lf 128108608413863) (lf 126456051843126)) (node (lf 101165338624136) (lf 32439015923739) (lf 1990771) (lf 133057014022256)) (node (lf 56628003282983) (lf 15638077641) (lf 3326245) (lf 56628003282983)) (node (lf 3288702989) (lf 16443416725) (lf 10201284632) (lf 3288702989))) (node (node (lf 11745239183) (lf 12416622771) (lf 132506789404841) (lf 639043)) (node (lf 3394471143134332141588) (lf 4094074909) (lf 13724904574675183108148) (lf 3394471143134332141588)) (node (lf 127005875298439) (lf 5436448781) (lf 3342663) (lf 127005875298439)) (node (lf 26941189349391) (lf 51133398278219) (lf 10469720092) (lf 26941189349391)))) (node (node (node (lf 4765048839) (lf 3288670225) (lf 663585) (lf 15704342563)) (node (lf 5570224147) (lf 12349530290) (lf 1941613) (lf 15435874390)) (node (lf 2214797329) (lf 680003) (lf 16712007864) (lf 2214797329)) (node (lf 15637749897) (lf 62127843434513) (lf 3187075) (lf 15637749897))) (node (node (lf 1812045835) (lf 63225610018867) (lf 1876195) (lf 126455514972206)) (node (lf 30238247673875) (lf 136901614297269) (lf 62129722499121) (lf 16108003440)) (node (lf 1384611) (lf 98531217821732469624815622) (lf 3326217) (lf 1384611)) (node (lf 102816082649227) (lf 16242082003) (lf 131951059927056) (lf 102816082649227))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 1044962122311188646) (lf 136351656640566)) (node (lf 32437539397651) (lf 32438948806682) (lf 63779392733234) (lf 32437539397651)) (node (lf 56628540137479) (lf 1663051) (lf 3162419) (lf 56628540137479)) (node (lf 12684992683) (lf 47834326425623) (lf 128653061865496) (lf 12684992683))) (node (node (lf 1187857) (lf 12685090997) (lf 136905372803241) (lf 15704342595)) (node (lf 121506572230797) (lf 103916399599773) (lf 136905641320629) (lf 121506572230797)) (node (lf 1384489) (lf 14832738507) (lf 3211609) (lf 1384489)) (node (lf 26391433494542) (lf 50583642456090) (lf 131951865233436) (lf 26391433494542))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a236ec43b0949 0xe3a36fc2230436 0x1b6434b86e18736 0x1b9621684588dc7) (w 0x4f42b885830aa9 0xa9414f46e78646 0x1bae0c984888dd3 0x12942b6859d0b25)) (q (w 0x70410844a58646 0x1bbe0ad81fa8ddb 0xb9a378c1a305d5 0x86c18c46f384b6) (w 0x1ac420585fe8deb 0x1be617a85fe8def 0x17d237dc1ad03f9 0x1a642ea840b024a))) (q (q (w 0x45421083e707e6 0xc6428984c68dfb 0x4e412f800e8dff 0x157e2cf855e8e03) (w 0x92609e82490a9a 0xf2381c2ad0525 0x13c24d47058046 0x89c2568707841a)) (q (w 0x9dc13047098372 0x77c0f185288e17 0x1c3e25484cc8e1b 0x3a388c615001d) (w 0x183400746198c32 0x1c4e0b9820a8c1b 0x1a9a304c609001d 0xa8a38ac64f055a)))) (q (q (q (w 0xf9c32f471782e6 0xb1414f47198c9e 0x92c29a85608e37 0x18540a845358aa6) (w 0x15a419145618d3a 0x110c22285288c2b 0x4f429d85568e3b 0x3c02582108a77)) (q (w 0xbac17380a90536 0x13ec28e4557836a 0x1c8622284ec8e3f 0x1c8e174805105cd) (w 0x1c9621c85150d89 0x1c9e07880ef0c31 0x13b2394c1c10415 0x10b424c472b89f6))) (q (q (w 0x1cbe27d85188e5b 0x1cc635184730d3d 0x1182399c4b309a1 0x842230c16b08ee) (w 0xed4356473582e6 0x19ca39cc6cd0e6f 0x3a39dc60105ea 0x3f405e46078c0e)) (q (w 0x3a39ec0a507aa 0x4d40bd46118c22 0x133c1ab848682f7 0x111428d473f89a2) (w 0x96414f47418882 0x18dc1f386468e87 0x77c0f6849a8e8b 0x1d2610c83188e8f))))) (q (q (q (q (w 0x126024804d011d 0xb323a5c19d0e7d 0xba23a6c1450296 0x14c23a7c27704fe) (w 0x42a687518b3e 0x69c0d78753827a 0x6be2328514834f 0x23aac15308a5)) (q (w 0x72a298c5330a62 0x6b4323453383ba 0x56c22946478cea 0x4ec21f84308eaf) (w 0x144029849c8863 0x1d66225829280a7 0x133c26883570759 0x134027849c8eb7))) (q (q (w 0x1d7e15683188ebb 0x137a3b0c4a90931 0xbd418a476389e6 0x13cc177852a8ecb) (w 0x1da625485268ecf 0x14aa3b5c24509c5 0x1dbe202876d89e6 0x1dc60ef81e50419)) (q (w 0xb6a3b9c18d0419 0x6b42484775848a 0x1de624f852c8eef 0x13323bdc4750999) (w 0xf4c296477d893e 0x15a42cf857a8eff 0x15e62cf85788af7 0x16fa3c0c5050a55)))) (q (q (q (w 0x86c3c1c6430432 0x1b7c3c1478583e6 0x1e0e0a582388dbf 0x13342688199090d) (w 0x1e1e0f28308890f 0xcc23c4c23b0545 0x51411a478b879e 0x119428f4235846e)) (q (w 0x1e3613b82ca846f 0x146428e819d0909 0x1e460e182108f1f 0xa8c14f818f02f5) (w 0x17262e4800e8f27 0xc8c00087510ad1 0x8f412187528ad3 0x4fe09f800e8ea3))) (q (q (w 0x146a3cac25b0545 0x96c176479788ca 0x1e6e177852c8f33 0x17d23cec15b0d3d) (w 0x10ba3cfc69901c2 0xf4c275442f887e 0x14640ce851c8f43 0x14d629a813c8f47)) (q (w 0xa7a3d2c25b09e1 0xd9c2b447a7849e 0xed432747a986c2 0x11cc26947ab8ca2) (w 0xedc1d885688f5b 0x15a623284d28763 0x5ac00781b702a1 0xa1c17347af82ea)))))) (q (q (q (q (q (w 0x1dcc10847b184fa 0x11a41d184c08ee7 0x1ece280833088d3 0x1bc3dac1290225) (w 0x1ee61cd84c08f6f 0x116a3ddc11b0bd5 0x17aa3dec16f08ee 0xa823dfc40b0606)) (q (w 0x1f0e0b687c18582 0xe642b9c5730645 0x1f1e1cd84c48f8b 0xa823e4c4670899) (w 0x63c28f47cb832a 0x116a3e6c47b08b6 0x13b23e7c47b02de 0xc8a3e8c4ff04a2))) (q (q (w 0xac1a1456d8ada 0x1f5622c87d388b6 0x1bae22c86eb08c5 0x13aa3ebc4730a31) (w 0x13ec29347d989f6 0x12160c984848fb7 0x13aa2b8c5710645 0x76425247dd8846)) (q (w 0x1f861d384d08fbf 0x1134229818508e1 0x15ee2bd8322830b 0x126424b805506d5) (w 0x108c1af84968fc7 0x1f9e20284208fcb 0xe3a3f4c465099d 0xce437047eb8672)))) (q (q (q (w 0x1fbe23984cc8fdb 0x1c123f8c2ab0631 0x4ec21747058322 0x99e09c8266885f) (w 0x14320bcc13502f1 0x4ec219450d888a 0x99609c82648867 0x72a0e3c137038d)) (q (w 0x4dc0e441cb826e 0x5f609a817c8393 0x98a134c13904d1 0x4e413042638272) (w 0x12ee22184ba84c3 0x1c2a244c4410911 0x4dc299470b8272 0x6ce09781b28a67))) (q (q (w 0x13da236c43908d9 0xc6c19f44f7887a 0xda618e8368867f 0x11c2237c43908dd) (w 0x10f427c44718872 0x92e098824a89f3 0x128a0b0c12d02c1 0x10ec25344a38876)) (q (w 0xeee18f83ba894f 0x5921dec31f0779 0x4b40b14165825a 0x10a6099842882c7) (w 0x10aa213c133084d 0x1e43c8442b8266 0x92609882488f23 0x69a3d7c1370f5d))))) (q (q (q (q (w 0xc743d441a7825e 0xec618f83b08f53 0x22abc1410aad 0x14e400045378a6e) (w 0x14e62a6813c8003 0x4f22a6c54f0279 0x154c09e454f8aa2 0x4f62aa813c8aa3)) (q (w 0xc8a2a9c56b0645 0x167c2c243238ade 0x15ae2cf85748aab 0x15122a1c59f0a85) (w 0x167c2ac45458b3e 0x15762cf855c8ab3 0x154a2a6c5a10a99 0x16742a745538b42))) (q (q (w 0x15b62ce856c8a9f 0xc8a2a8c5970aa1 0x160c29e43238b2e 0x151e2c185468a7b) (w 0x16022b7c5830af9 0x160c29b45758b06 0x15c62c185708a6f 0x152229fc5670a7d)) (q (w 0x159c2a545498ace 0x156e2b3855a8a97 0x3a000c5670001 0x50c0074135826a) (w 0x4ee09d800e8287 0x3a09bc137001d 0x50400741398272 0x159e30e800e8283)))) (q (q (q (w 0x3a2bec629001d 0x17a400745818c4a 0x1616316800e8b07 0x3a2cbc621001d) (w 0x1c0a8400f8b4e 0x2e0058150800f 0x10a2006c00d02a1 0xc8421341518642)) (q (w 0x10a6190842a884f 0x109a0a8c43702a1 0x10dc2144427886e 0x10ae21f84328853) (w 0x4e2219c3650fd5 0x134209cc00b000e 0xd2c373459d870e 0x167e02881c88697))) (q (q (w 0x7222d0c0050f25 0x169e17682e903be 0x13c22f4c3cf0f41 0x12ea1e8c4ed07a2) (w 0xba230ec52b03da 0xebc3ee462181da 0x18a605683c08c4b 0x2c00680070c0d)) (q (w 0x18b612e829e8c0f 0x196032833d0725 0x138219ec333071d 0x2e408247938476) (w 0x1f7601381348f43 0x1ea23f5c02702f5 0x16323f9c33b066a 0x12a43f147f58ae2))))))) (q (q (q (q (q (q (w 0x15342c5846c8fef 0x141430e852688db 0x1fe625684ce8c3b 0x11323fdc4f30a39) (w 0x2b42d047fd8672 0x1ffe143852c8b43 0x200606e823b05d1 0x129a401c37f092d)) (q (w 0x181a0e9c48d03a6 0x15ec1de46078c7a 0x10143df852c877b 0x18f61b283fa8af7) (w 0x1b8419fc019067d 0x15da3dfc39b0722 0xee402080190002 0x100437083910f7e))) (q (q (w 0xcc200cc39b07f6 0x14b41dcc413082a 0x1efe29d85948aef 0x172a3e0c16f0f81) (w 0x48418a48058242 0x20260c0813c900f 0xba23bec4650ef9 0x108c26f480b84fa)) (q (w 0xd4c1a884cc901b 0x13441ab84ce901f 0xe4419f838e9023 0x204e2598330867f) (w 0xc5a40ac42d092d 0x140c27648178426 0xe3a40dc2511033 0x21bac37506e2)))) (q (q (q (w 0xe4c1c78043002a 0x207e1828606903b 0xda2410c3af09d5 0xda61c9838f0086) (w 0x130426383790fbd 0x163a411c4670fbf 0xd4c22d48258a76 0xdfc3f1435388c6)) (q (w 0x992413c42d102a 0x20a617682eb04f2 0x20ae281825509d9 0x1372416c1bd05d5) (w 0x11d4218482f8846 0x20c6254870f0fc6 0x11ba419c25b0539 0xa9418a48358312))) (q (q (w 0xda42bc8614906f 0x15e61cd842086d3 0x5e241cc7f508dd 0x20ee22d84590056) (w 0xa8c150827704cd 0xc54152851c907b 0x2106152851a907f 0x181a421c47d0661)) (q (w 0x141c28f81e5032a 0x1da4239852d099e 0x9fc30348458952 0x12c43a3852c908f) (w 0x141c16486069093 0x1f7c23285190a3e 0xf241f483e50b96 0x212e319863b0842))))) (q (q (q (q (w 0x146a41cc1891071 0x14b2426c507057e 0x14aa427c4b10602 0x992428c50705fa) (w 0xb9c429c2eb0152 0xe6c40e83e090ab 0x1f5c3d486430676 0x137427184f30142)) (q (w 0xed43028447084e 0xd842b885870ae6 0x147242bc6330c76 0x9341744859857e) (w 0x1f34303485b85f6 0x12c4183852c90bb 0x126c1af83fa90bf 0x141c0ca860703ba))) (q (q (w 0x1f5c26784050a3e 0xed4254884508e6 0x217c20d884a908b 0x122c202840b0bd6) (w 0x211642286430736 0xfec1f283e310ad 0x1d141da884507fe 0x211624586450c72)) (q (w 0x207e29587a3103d 0x181a422c8450c6d 0x119428f884d0586 0x212e24f84b10982) (w 0x11ec42bc2c30a3d 0x133c0ca851e90c3 0x137a431c4a908fe 0xc5409e826f0eb2)))) (q (q (q (w 0xb242e58121043a 0x15c4232851f054a 0x11a426284c10c5e 0x18cc31d849f1096) (w 0x218c321817f0c0a 0x15740d982dc88d3 0x1b842c8836707f2 0x1f7c26083370dba)) (q (w 0xa9410e851f08ca 0x18cc31d8315062e 0xfe61cd84070812 0xb242c8c03501b1) (w 0x48409185cb0b52 0x18c417783f9022a 0xe6c234857b0a5a 0x141c30388630c86))) (q (q (w 0x17ac42f881f09e6 0x101420484070816 0x191431c87450916 0x1c3a1fcc8450c7e) (w 0xe6c228864308ca 0x1ea440e801b072e 0xf8c04d83610ae6 0xffc1fd83e107ca)) (q (w 0x18cc31d83b50672 0x18dc32286390c0a 0xfe6422863f07f2 0x11a618283070c0d) (w 0x101420585eb0a5a 0xed41a380188bd7 0x130424f85eb0c7a 0x11ec321839b0dc2)))))) (q (q (q (q (q (w 0x1814319844708e6 0x190423283650e8a 0x66322863907f2 0x109422683390c6d) (w 0x190432280190c7e 0x217200cc46507f2 0xd2441c4605896a 0xe6c37084c50982)) (q (w 0x18ec24f86050c86 0x1816223850f0c66 0x133422c83970679 0x17ac0c7845e867b) (w 0xcf432186e10666 0x146428f85070c0a 0x172a19ec4070812 0x91431782c5100e))) (q (q (w 0x13cc15284df05a6 0x15ec31885190a3e 0x10942468493093e 0x10ac322833d0c7e) (w 0x18e41fc864106ca 0x14b200cc0190e8a 0xed431b433d8972 0xfe432086450c7a)) (q (w 0xa8200cc0190c72 0x37408943f988aa 0x1ea225cc06308bf 0x13fc42c457b818a) (w 0x134411785a88bd7 0x13522d4c397073a 0x7b42954605845e 0x18c624f85288c5f)))) (q (q (q (w 0xcc2234c4690f75 0xb1428e463b8706 0x1d6612d82e88c7f 0x1eee27f825509dd) (w 0x181e30382c71009 0x18c23efc05b011d 0xe6c21084c108d2 0x13ec28c84650f46)) (q (w 0x14a2318c7450032 0x181c2348805896a 0x10bc410863c88d3 0x18c432184730c82) (w 0x1d1400c84fb0a32 0x14a42d488468c0f 0x181c31c45a98952 0x190c23484210b52))) (q (q (w 0x13ec28e87a30c62 0x211a234c7450032 0x10143ed852b03da 0x13ec3d1851d08d2) (w 0x13b200cc7450032 0x14da234c4eb0c52 0x78c0e345a98136 0xc9c282878e8c0f)) (q (w 0x11fc239817a8c53 0x138c13884f88c63 0x1414198427189ba 0x9c621382708c73) (w 0x146230ec61d0661 0xc9c20b45238a46 0x874110853a8c83 0x1d1613682488c87))))) (q (q (q (q (w 0x14c227ec4fd09d5 0x97c176478f8142 0x207e23c8518903b 0x1e3a410c23b09c5) (w 0xb2428f478f8082 0x6340bc483988f6 0x211e19584ba908b 0x92a00cc0190c69)) (q (w 0x141c28e424b8abe 0x212e283852a8abf 0x14a242cc5030a55 0xa0c294485d83d2) (w 0x219e211844e90cb 0x1822434c0e107fd 0x68c0fe486b81d2 0x21be0e082ec90db))) (q (q (w 0x14e2435c0eb10d5 0xc52438c215042e 0x1cca439c2f10562 0x85c09e4733874e) (w 0x9e41764875842a 0x2c304487785d6 0x14ea43cc655001a 0x81c422487b856e)) (q (w 0x1c43c4845804e 0x21f603a820e90f3 0x83243fc1c105d5 0x14cc1084881844e) (w 0x8b41074883841e 0xbf412a82e6910b 0x2226202852a910f 0x127424c838106d5)))) (q (q (q (w 0x21e632a88789117 0x42a446c25f05d1 0x5f2447c107014a 0x13fc27648918326) (w 0x5ac105489384aa 0xbac05482e6912b 0x22660f284d0912f 0x131244dc49f091d)) (q (w 0x227e24d889d893e 0x22860a282270e7d 0x982451c37d0759 0x229627884eb04fa) (w 0x229e10880511105 0xa82454c1bf1051 0x4d410848ab82e6 0x4842eb48ad826e))) (q (q (w 0x22c60d681fa915f 0x125a459c0b101a9 0x1d4a303c49d0c0e 0x105a0aec15d02ae) (w 0x22d62958529070e 0x1b1a45bc24509c1 0x91414948b98e82 0x22f613e85289177)) (q (w 0x22fe19084370ea5 0x230614981f505b1 0x118a461c1df0a59 0x1242462c0270052) (w 0x11cc22d48c78ef2 0x232e0a981fa9193 0x1aba2b4c3970ad1 0x109426f48cd884a)))))))) (q (q (q (q (q (q (q (w 0x12c41808528919f 0x9dc220813911a3 0x14743d185190e16 0x13ec27684eb015a) (w 0x12641c0849c91a7 0x235619c83928703 0x12621cfc39f098d 0x1c2be48d7895a)) (q (w 0x183246cc6c30016 0x236e335800b000e 0x1c09b81350415 0x12c3ee48dd8016) (w 0x236a3eec20d0416 0x3c417548db801a 0x238644b87dc91bf 0xbaa46ec00d11b9))) (q (q (w 0x238e0da88e191c2 0x239629483d30a19 0x5c415148e78a5a 0x1e403d814291d3) (w 0x6dc03d813691d7 0x23b6113820b041e 0x23be17681df05d1 0x116a478c3530685)) (q (w 0x9fc17348f3885a 0x23de05584ee91eb 0x23e60ca818f0415 0xc0425888e5109d) (w 0x23ee199846291cb 0xf0247ec30110a9 0x14ac47fc4ef079e 0x1dfe3bf850c9203)))) (q (q (q (w 0x220a317c62f0a4d 0x149a481c2110372 0xcb41978443082e 0x12d44504905888a) (w 0x24262588498920f 0x1dc4175490b8372 0x9dc47a4771836a 0xe741d2869291eb)) (q (w 0x243e09a82a2921b 0x17ba488c2770545 0x12a426749138816 0x1ec0c7817c922b) (w 0xe3a48bc20d0416 0x1e4007491986ca 0x3248dc07b00ee 0x1254294491d85fe))) (q (q (w 0x248627d885c923f 0x362491c4fb0a51 0xd841d849258066 0xe1c25d492786ce) (w 0x65e0cb80d09253 0x17a495c0ef0225 0xe2608081050712 0x222a496c0ed0225)) (q (w 0x11043ea492f8382 0x23dc44643298652 0x14a4494852a91ef 0x83a498c2831253) (w 0x21f2499c8c502ea 0x13241d5493582d2 0x18ea49bc38506ae 0x6e446b463b87a6))))) (q (q (q (q (w 0x78c0f4820a9273 0x83c02681ca9277 0x63c0a288f9127b 0x1394218493f832a) (w 0x250e01b80d29283 0xe4c1a78013005d 0x1da2009c39d0106 0x14b2017c4a90ffe)) (q (w 0x133a1a7c5290c76 0xd941c8463b88e6 0x141c17e85288fff 0x251e1cb8420928b) (w 0x149a4a4c4a90a51 0xd94200494b8992 0x253e1d48330929b 0x116a4a8c1ad091d))) (q (q (w 0xc1c297495388f6 0x4843f849558772 0x255e21284528fe3 0xa824acc0e10801) (w 0xfa42f2495b826a 0xfcc2ea45e587ce 0x139c056826692bb 0x257435344e784fa)) (q (w 0xfa4343495f8bca 0xd6c04949618ba6 0x258e1f485de8127 0x82a4b2c3e90bc5) (w 0x70c383404d809a 0x136026820e8e0f 0x83a02fc38b00bd 0x257a4b3c1990326)))) (q (q (q (w 0x5ac46e49698a3e 0x13124b5c43f085e 0x10023bcc4050ef2 0x1424198496d8816) (w 0x36e05b80da8a13 0xbd44b7c11b062d 0x25ce16380da92e3 0x2572242c4410909)) (q (w 0x3409c495d87ce 0x241e0a689068273 0x22fa4bac1b91101 0x52c47248bf8266) (w 0xef618f83bc91cb 0x2552197c32f0c51 0x4b40ae4629829a 0x97e12f88f682bb))) (q (q (w 0x22a2450c14d1141 0xc9441848a98012 0x23de17a83169063 0x20f246dc66b11b5) (w 0x12a432d483d82e2 0x1b9421687d292ab 0x133c1c283ac8dcb 0x76c37347d389a6)) (q (w 0x25e6212844e92ef 0xae01584571121 0x17ca00fc01f02c1 0x72a22bc5a5073a) (w 0x25ee105804d03c6 0xdaa4bec33908a1 0x110c3f1497f86fa 0x260e21f8981865a)))))) (q (q (q (q (q (w 0x5ee133800502f5 0x26162208443099d 0x7b40ef87131141 0x5cc0b3873e9143) (w 0x262627d851a930f 0x25b212ec25d0545 0x1443ee496d86ca 0x116c1a984889317)) (q (w 0x263e3d3800c931b 0x1e410680510225 0x125c02a81c69323 0x71a4cac4991327) (w 0x1cb440a805503ba 0x11be412846e932f 0x4d2412c18d0541 0x263c4ccc2a102e2))) (q (q (w 0x267600688ac9337 0x1c005800d0b09 0x118a4d0c6c7133f 0xd9424948f191e2) (w 0x2696128829e9347 0x18201ec35b0079 0x167c17440618716 0x26a624a84ce934f)) (q (w 0x26ae23284b5099d 0x13724d6c4b50a59 0x1dfc40249af876a 0x78c17349b1896a) (w 0x2c006813a9367 0x4e24dac43f000e 0x3409a49b7849a 0x15962a885649373)))) (q (q (q (w 0x26da4ddc22d0419 0x26f617682eb05fe 0xa7a4dfc0750421 0x15ca0b6c16d136e) (w 0x52c49849c18c86 0x239c423850c9263 0x141428e48479252 0x27161ab851e9387)) (q (w 0x26da14ec1730539 0x271e14f82a102de 0x26d24e4c2450529 0xba24e5c2bf0586) (w 0x342e449cd85fa 0x176c00385db0016 0x2c0038596939f 0xa8235dc6bb001a))) (q (q (w 0x274e16089d182ce 0x4da4eac1b5112d 0x18424ebc00d000e 0x1a34006800b000e) (w 0x1a3c0ad864c93b3 0x146c29284ce93b7 0x277e1a784d093bb 0x11c241dc4731075)) (q (w 0x5f402647f58fea 0x68c10549e18282 0x145c40249e382a6 0x279e28b84ce93cb) (w 0x8324f4c3f30bc5 0xc01389eb8396 0x3e005800e93db 0x242246cc00d11b1))))) (q (q (q (q (w 0x6f43794909837a 0x27c610d831693df 0x26c4f9c2430531 0x22de1da88b693eb) (w 0x112e28a844b1175 0x27de22284410a31 0xe4419c83650d91 0xa6c10549f98726)) (q (w 0xb1c16489d893f7 0x27fe3a1899893fb 0x24ea500c0771375 0x7a404a4a0382e6) (w 0x5a41074a0583de 0xae615c8806940f 0x131c26183a112ed 0xfac1f7857092ef))) (q (q (w 0x13dc321859a9413 0xc5428a83eb04ea 0x13042508a0884eb 0x89411485609413) (w 0x7f400b81649417 0xbc443d416583f6 0x86c18b86f505e6 0x116c4b3898c90f7)) (q (w 0x28e05183bc941b 0x59629c855902c9 0x1a1a1dec3eb0ae5 0x7c2274a0f8736) (w 0x58a00fc4670f92 0x6c3e4c5390ab2 0xa5418a88bb05e2 0xde42524a11848a)))) (q (q (q (w 0x284e0e1820c894b 0x23144784a158eba 0x2866239851a942f 0x15824a9c16b12a5) (w 0xe7a50dc22b044e 0x3a4089439f8446 0x13c41e883c0943b 0x28861a88342943f)) (q (w 0x288e18283070ac1 0xee2512c4771229 0x289e25a852d1022 0x134a0d7c4f3035d) (w 0x13121acc35b06b2 0xa1406a4a29874a 0x12c42b0428584fe 0x224601388909457))) (q (q (w 0x216651188590ac1 0x13e2434c40b10d1 0x156429c43c7878e 0x28be2838560945b) (w 0x1082518c47f099d 0x6043e44a338812 0x91438189c90036 0x8323e4c2f105e6)) (q (w 0x112c3e44a3580c6 0x1a6c35387150ebe 0x1a9412284df0c26 0x11fc28f444b8c9e) (w 0x12d42b047c98592 0x17a51cc7c9146f 0x414084852f0256 0x2a4053814b04fa))))))) (q (q (q (q (q (q (w 0x9a613482630012 0x42409581ef00bd 0x2405480a7020a 0x14b427284e7114a) (w 0x216202fc2690a56 0x288a084c2250452 0x9a627d852b0f46 0x91435283150e2a)) (q (w 0xe52273c6650c9e 0x54c1b28299003a 0x834105868700c6 0x14e42ae85310366) (w 0xaa415381a3039e 0x394071831505b2 0x1a6440b831705b6 0x1994309869b0cf2))) (q (q (w 0x6ce27381f30c9e 0x2dc08280dd05b5 0x139e09085d4839f 0x288c2b08245039e) (w 0x42411282290d4a 0x42608a81230b66 0x68c0e7c45f05b9 0x16cc03b8115041a)) (q (w 0x193c0d981090246 0xe6451941098cca 0x62429d85730367 0x1d7c1f783eb0a2a) (w 0x19e413486a70e2a 0xbcc32786130d36 0x13cc34c866505e2 0x1a1c08482ef0a56)))) (q (q (q (w 0x11241858a1084d3 0xfdc1c784c50312 0x1a8c2bc839b0f72 0x141c51c84df09c2) (w 0x9a4352844b048a 0x14ac29684f3093e 0x184c34d86990d0e 0xbcc17781f30c9e)) (q (w 0xc62134c6650212 0x175415584498426 0x14ac27d895e8897 0x157607282de8a5f) (w 0x14c410586990346 0x22ec0a981810a72 0xa543f880bf0182 0xaac309869b0cf2))) (q (q (w 0x112c29786a5048a 0xbbc32782690baa 0x199408482f105e6 0x21c14180d0817f) (w 0x158405b810b0a56 0x45427382250452 0x25aa060c1230b66 0x78c50f8503092a)) (q (w 0x9a645d86a48303 0x83c10681530302 0x17c50e852b0a5a 0x30427386650c9e) (w 0x48c18685b300ee 0x42417780bf022a 0x30647b85f4817f 0x46c1098665017e))))) (q (q (q (q (w 0xc52084c0bf0bea 0x13ec29541818e2a 0x46c17a81808897 0x9fc50c817c89cf) (w 0x25ec18489ed028e 0x13ec3ed876903da 0x14c63ba86a48a5f 0xbd432784e70a5e)) (q (w 0x2fc3cf81090bea 0x112c29841098cca 0x15e435184e70212 0x1a643cf840b0236) (w 0x2fc2fa82f50d0e 0xc6205fc64f0cca 0x127c43241098246 0x257c01b84c501b6))) (q (q (w 0x288c2b086a30736 0x49c1128229045a 0x14be10981090b66 0x1c0c20082d70921) (w 0x25ec350815306ca 0x1994408849f0952 0x23c07f81128a63 0x48c2d98077006e)) (q (w 0xe6c4af8421024a 0xee429785310d46 0x3fe35384050d3a 0x1c5407f84e70be9) (w 0x1a6434380bf0c9e 0x210408440ff8cca 0x8b42b085b30a0e 0x84c23e82270456)))) (q (q (q (w 0x141c44e852889cf 0x8941148a230ac2 0x1082297c6a30426 0xe6c29785b30246) (w 0x1a741dc84e70d46 0x25c42fa44e7880a 0x2042273c21309ce 0x1582297c47d0a46)) (q (w 0x25cc4e2805b0592 0x1dc01b8097011e 0x48c09085b30baa 0x1a8c1cd8421022a) (w 0x101434e83b90a5e 0xddc0eb834a811f 0x108415482a7079a 0xc5418b80f701f2))) (q (q (w 0x17d43cf82f50236 0x1a1c07f84e7011e 0x1a6c33c80bf080a 0x23e32786650c26) (w 0x2fe0ce8915127d 0x20444ef40f7946e 0x3fe205842081f3 0x80422981ad0851)) (q (w 0x15140658015003a 0x8f412188710aaa 0x56c14982971176 0x114c1a4847083af) (w 0x27d416d4349889e 0x55414942438486 0x18c08942af855e 0xdde0d682d88697)))))) (q (q (q (q (q (w 0xc4a1e6c49f0c75 0x1a9c38a82b903ae 0x139e32786130d36 0x14c6189880703ad) (w 0x1cac350823b06ed 0x113c211854591a6 0x56c27d851b08ca 0x2454351451b8c9e)) (q (w 0x1144109821b08ca 0x14dc00a801d03fe 0x1a840d581a5027a 0x9141bb82d90532) (w 0xaa4153851b0d4a 0x19e41218531054a 0x193c0ad86130d36 0x23c31b866509ce))) (q (q (w 0x1a84254872c89cf 0x5410081a3035a 0x1a8c09e85470196 0x86c10b8215047a) (w 0xae41898703052e 0x1994309869b0486 0x9a404786370c9e 0x1a62121c64f0cca)) (q (w 0xb743a8826981ca 0xc4c10a81f505b2 0x1994309869b0cf2 0x18dc327815502b2) (w 0x7d418942b9811e 0x1a7c15c82428a37 0x90e27386a70e2a 0x84c10d863b0d45)))) (q (q (q (w 0x6b424781fb093e 0x1514211842d0d42 0xa9438f45318d3e 0x23c31b85310572) (w 0xf1c27142b98cca 0x166c21383c789be 0xa9c29c853b0aaa 0x146c14945318552)) (q (w 0xddc16c81a50a62 0x1a6c15c86a5048a 0x18dc32786650c26 0x234a15cc50f011e) (w 0xae4121451b885a 0xfcc0eb424389ce 0x56c38182d303f6 0x1d44034868683af))) (q (q (w 0x8040fd8015042e 0x19e4381829705a6 0xae617986130d36 0x10b427681af08b5) (w 0x129c10d86fa835f 0x124c24783730086 0xb4c3a881af0d42 0x14ec2ca86790476)) (q (w 0xbc430982f30d36 0xee402f895e89cf 0x1a7421681af06a6 0x90c17a85f505de) (w 0x17e38a86a70cca 0x124c16f80450b51 0xa5402f86a1035a 0x14e42aa815109ce))))) (q (q (q (q (w 0x54c0ac8155027a 0xbc417984d70572 0x1a9c38a81d70d3e 0x193c04786370486) (w 0x19e434d86130cca 0x14dc0d5855c808b 0x138c27a809f0776 0x257a02fc56f09be)) (q (w 0xb7c04d80cb019a 0x155402f8427035a 0x56409e85390a8e 0x91414a88bb055e) (w 0x19e40eb80450d4a 0x18dc32786130d36 0x90c17882f3011e 0x11638a86a70cca))) (q (q (w 0x108c22784650a31 0x13ec225841308d2 0xf2c27c405f82b6 0x5429b809f09c2) (w 0x7ec0ff859b0356 0xaa4185813d0a76 0x1a9412288bb0532 0x1a6c33c815b00be)) (q (w 0xbc417982ef0c26 0x5628782f50bea 0x13ec225881f0771 0x14c202fc69f0d3a) (w 0xbcc149830b1162 0x38c34c409f848a 0x6b416f82690a6e 0x15542cd83c7084e)))) (q (q (q (w 0x55409e85390a76 0x1a94122809f02b2 0x1a6c33c801500be 0xbc417982ef0c26) (w 0x11428782f50bea 0x18dc32786650486 0x17a430e4015811e 0x982022c3270656)) (q (w 0x1404295408f815a 0x32e25484d0813f 0x1d8429484230ec5 0x68c0d686a10952) (w 0x1cc388415985be 0x23c20d5c1130f6e 0xb0c2b041af885a 0x11fc2b041d7857e))) (q (q (w 0x154c2bf83f48487 0x7740f4849a84d3 0x134c25b8842855f 0xe9c4a742b989a2) (w 0x15821fac2b90777 0x1d1225bc231045e 0x139e16e82d90142 0x126a27ac0eb1331)) (q (w 0x280426888111146 0x44a298c1b9095a 0x13d603b8a1d09ea 0x15844d882271141) (w 0xa8229cc2bd0582 0x9fc2944545930e 0x2fa2a9c5030a8f 0x261c10540bf8456))))))))) (q (q (q (q (q (q (q (q (w 0x151a2aec2270372 0x15742b085478506 0x10ba2b7c69d0952 0xa761288819053a) (w 0x22ac48389d10ac1 0x1094271429d853a 0x286c15e895e8aff 0x5cc21745a9802a)) (q (w 0x9dc2a9881912f6 0x1d16408834e8aa7 0x158407b88a101f1 0x2fc2b7869d0aa6) (w 0x14e44af4553802a 0x14e600a85a90aa6 0x70c0b984310ec1 0x263c4cc89a50f22))) (q (q (w 0x15142ae822b1436 0x137a2a2c69d0952 0x1a7c212844f0a22 0xa84455823b02a6) (w 0x1a8414e86a5053e 0x14e435380150a8a 0x1d942fa429d8d46 0x133c40885170c52)) (q (w 0xafc0eb8a1b01ee 0x3de00a8665054a 0xc5a288c55f1435 0x141c294853985de) (w 0x84c50d884d0996 0x113a2a2c0150d46 0x54c0b385611356 0x1c7c35282a1084a)))) (q (q (q (w 0x54455869f0abe 0x266a2a2c5450d42 0x133c383853108fe 0x5434e84a90a22) (w 0x1a8c14e80f70a8a 0xa76152844881ef 0x208a13ac2750631 0x1a7c210840707de)) (q (w 0x1446353869b0cf2 0x1dc2d982230dfd 0xe6c2888173041e 0x122c00a86870d32) (w 0xa8a298c6a7053a 0x10ac0ef852909ca 0x82c4bd898d0396 0x5449f8173009a))) (q (q (w 0xbc4516801e8a8b 0xc542128221043a 0x1a7c23382750632 0x5414686130d36) (w 0x151200fc6650d4e 0x14c4350801f053a 0x18dc07b84bd054a 0x1a641cd851084eb)) (q (w 0x18dc455848b0d0e 0xfac4bb4511802a 0x119c18b86ff0746 0x4f45078a088a63) (w 0x184c34d8679043a 0x14c415982b708ce 0x1a7c00f82b70566 0x1a9c309869b0cf2))))) (q (q (q (q (w 0x7c4558014803f 0x3dc13a85110d42 0x1c1c1b5401f8c6e 0x248c3ed81e506fe) (w 0x9d625881b90936 0x10c40b984490415 0x12c40dc849904ea 0x9d600a82a503ae)) (q (w 0xbbc50787790841 0x28ba159c213062e 0x8340b3851d0372 0x28ac24c4511841e) (w 0x59c28e82090a0e 0x10c2288c5110542 0x5415985110e3e 0x5413a88ab04ea))) (q (q (w 0x1cac38689fa84eb 0x1f9c29642b389f6 0x123c24f84bf0a23 0xbbc2cd83c705a6) (w 0xc6418a88730c86 0x1a6c15986a5084a 0xb142ea850f0c26 0xa9400a81d70892)) (q (w 0x1a8434f842f0cca 0x248c2158a168567 0x83c105897b03be 0x75c15981730892) (w 0x113a159c015054a 0x541508153046e 0x1c7c35284250d3e 0x1a8415988ab0d3e)))) (q (q (q (w 0x18dc07b801f04ea 0x1d2c48a401f802a 0x3de254869d053a 0x9d62b081e51361) (w 0x12a42a38195132e 0xace1778314853b 0xa740658811069e 0x7cc34e84a901ee)) (q (w 0x1bd435140f7854a 0x5207bc2a501ee 0x264c3b0429d934a 0x7cc0a5829d0862) (w 0xa7600f84a901ee 0x1c3c1cb85390a21 0x84c25485610332 0x2014272829e8a63))) (q (q (w 0x14c40ee81e50ec2 0x86429c4531802a 0x140419883a70b66 0xd3c18483b90ed2) (w 0x32c39f8811028a 0x12a407b869d0a62 0x26c2298c29d003e 0x125c02a81c703be)) (q (w 0xa7429884310ec2 0xa76254801f03e6 0x30634e83b90181 0x304298c3a90ef5) (w 0x151625482130466 0x10142a289470195 0x19940a3814b005e 0xd3a2a2c01f03e6)))))) (q (q (q (q (q (w 0x2894408856103be 0x1a744cb872d0196 0x3dc41245538952 0x7cc2a98275002a) (w 0x77c1fc876084eb 0x28944088561069e 0x151413a80cb122a 0x5434e84a9053a)) (q (w 0x131a07bc01f01ee 0xe8c1de42758736 0x86c37f887b0742 0x19e407b829d8d46) (w 0x7c33286130d36 0xe5c1ae40f78d4e 0x108440784810072 0x140c20283b90ac2))) (q (q (w 0xe634e85290a5a 0x25a1aec0670d0d 0x4ac01a81a10992 0xe41ae85b30462) (w 0x17d4177806302a6 0x23dc18b86fb03f6 0x541608665035a 0xef627383148343)) (q (w 0xf2e28a83cb09ed 0xd941b183eb0821 0x134c1cb86870842 0x127c24883cb08ca) (w 0x14ec01c85750b36 0xbc418585f510ea 0x8541de82ef05ea 0x15840bf81a10426)))) (q (q (q (w 0x5414686130d36 0xe626b8665035a 0x8bc37d835d0b65 0x51425a873f0426) (w 0xe20bfc6650d3a 0x129a01cc0151036 0xbc415b81a18f7e 0xc2e18b831905e6)) (q (w 0x1a1c1e183370ad9 0xe9c1988593089a 0x20442d984a708ca 0x86410a84cf09a2) (w 0x127c1b9830b0426 0x1a9421289510926 0x12f44af817f0072 0x184c34e869b0cf2))) (q (q (w 0x199434f81ad0d4e 0x1a6c33c842f053a 0x1a8433286a70c26 0x124c1b984a68073) (w 0xadc0b2417f92a2 0xc5c17982f10632 0x5414686130d36 0x111c33281ad0d4e)) (q (w 0xb7406f824882cb 0x9ac18285f505b2 0x6b400a828d0d36 0x254206fc4d70cca) (w 0x133c22d849f0846 0x134a124c47702de 0x1e2a15bc4750752 0x13bc294852b0966))))) (q (q (q (q (w 0x1584128850301be 0x54332869d0492 0x12cc3d940df856e 0x17d41dc852d0a56) (w 0xc2e34e82ef05ea 0x1a643cf84051299 0x1a1c19885010a4e 0x13441a783a7060e)) (q (w 0x1a7418580df096a 0x199206fc2b70cca 0x2dc082430b8f3e 0xc2c51183b90256) (w 0x92416e856101ba 0x19940d680150d3a 0x142c1454337856e 0x1740ac83310476))) (q (q (w 0x2dc082810b01ba 0xee400a8665057a 0xb720acc12b0d3a 0x19941778a230616) (w 0xee4095810686bb 0xcdc06e830b00b6 0x19940d6869d05ba 0xf5c286430b856e)) (q (w 0x12d402d86290216 0xee409581590ac2 0xd7418582f50bea 0x1a94215895f0f7a) (w 0x8542d982b701be 0x5941098219042e 0x1a840d680150d3a 0x3dc14e80390cca)))) (q (q (q (w 0x184c34d86790d4e 0x248a01cc01f0cca 0x289a06fc4a90a72 0xbd40e385f503ba) (w 0x125c18b805505de 0x1a7406f84310ec2 0x17d206fc4a90cca 0x288c07bc69901fe)) (q (w 0x20441cb847f069e 0x37c10980cb122a 0x37e0f9869d0952 0x13ec38f880503ad) (w 0xdcc0ab81a08217 0x10944a8849303f6 0xbcc178810b0d4a 0x184c34d831705de))) (q (q (w 0x19940d684bd002a 0x59641b871e82b3 0x14ec1b98595094d 0xddc12089510926) (w 0x1a6c0b286a5084a 0x19940d684bd0c26 0x5960ac8215042e 0x1654352842502fd)) (q (w 0xbbc178853b0216 0x56410b821502ca 0x1a7c06f86a1035a 0x5433286130d36) (w 0x75c28f40df897a 0xe5c28881e50217 0x11cc254870f122a 0x15820acc01501be))))))) (q (q (q (q (q (q (w 0x84c31d84b50492 0x11cc4268665062e 0x1f520b2c6a1002a 0x11642b084b5101e) (w 0x17d402f842b0f9e 0x5640b282ef05ea 0x37c2238473109a 0x14e206fc0150cca)) (q (w 0x37c35181598436 0x13120b2c01f0072 0x10c44ca849f141e 0x5fe00a81d70e3e) (w 0xa9403180930a3d 0xe9418c81fd0b66 0x68c0ee81e1072e 0x101406084990842))) (q (q (w 0x12c4491852d0862 0x86c0f9866502fe 0x1582049c0df0d46 0x54294850710c2) (w 0xcc41dc878082ff 0x5fc257810b08f2 0x1a7418b82f50bea 0xc62085c0150cca)) (q (w 0x147c10d817f854a 0x12c429680c108f2 0x19940b280930216 0xe406f86a30436) (w 0x166c1e34093803e 0x10c0ae853b048e 0x124c37d81fb0306 0x19e435284250632)))) (q (q (q (w 0x3060d686130d36 0x30427d804508d1 0x10bc18b82f305e2 0x86c287869d0d3e) (w 0x24a2022c6a10d46 0x232c22d40c18a0e 0x42e06f86a30436 0x1a7408584790aed)) (q (w 0x116c23284c28217 0x42c24f81fb02a6 0xbd42fa805f0856 0x564022844713e2) (w 0x86c04986a1035a 0x7c01c80df0d46 0x3ec0d5401f8cca 0xb0401a80d10162))) (q (q (w 0x282c10740399446 0x13d438882bd02e2 0x1dc50e811301d6 0x8c42818560808b) (w 0x20441d48831045e 0x12a4294852d0772 0x119c263405f8d3a 0x34a049c6a70d3e)) (q (w 0xee42868037016e 0x14a4296882707a6 0x1a8c1cd889d0d3a 0xe6c049868700be) (w 0xe402f86a30436 0x1a1c00a80450c6e 0x3743c482de80bf 0x7ec03181530226))))) (q (q (q (q (w 0x2ba049c1ad0df6 0x3740d580b10b42 0xc3c1bb82dd0476 0x46c2fa81150126) (w 0x4842ea81230b66 0x18dc33281ad002a 0x3ee298857681bf 0x12cc1dc87a10661)) (q (w 0xb7407d82b701ba 0x84c10d830f0d46 0x1a840d680df0126 0xe4332869d00be) (w 0x48c2d980450c6e 0x46c2fa81210baa 0x99a01cc015022a 0x1c7c28e85071166))) (q (q (w 0x124a022c015058a 0x11414f405f884a 0x17d42ea8039058a 0x7c08a811b0242) (w 0x11fc42b401f802a 0x14ec2c783488073 0xe6c11b84c6808b 0x42e46582a081bf)) (q (w 0xa820acc3650eed 0xab42f6415d82a6 0x71e10c875e82cb 0x34003800b121d) (w 0xe7434b41d7936e 0xbaa0f0c42107ce 0x138211bc1ed03c6 0xc7c1f0424787b6)))) (q (q (q (w 0x83c00c42498636 0x84c031815303f2 0xaa410f8318853b 0xbe62b282f8843f) (w 0x26fa185c3390ead 0x13a446943378382 0x7b40f2863a86bb 0xa943fd84e086c7)) (q (w 0x86418b43bd852a 0x7841f385c28787 0xf2e1f3860283c3 0x16fa1fcc35b0075) (w 0x104648685b10736 0x235a253c2250419 0x1f2c10744af837a 0x2c4eb44c382ce))) (q (q (w 0x141c163851c8993 0x13a63d189b489cf 0x35a27ac4fb0e56 0x12cc29644f7817a) (w 0x11f4286c3b90662 0x144628e851f0a0a 0x1582298c15b03fd 0x12a436a45458602)) (q (w 0x1db427045538db2 0xf9c35a455d880a 0xb0415e81d68acb 0x15d618089b28adf) (w 0x214a2b7c56f053d 0x255a2bbc14b03c6 0x16a60ad85a18672 0x133a383c9a705cd)))))) (q (q (q (q (q (w 0x23623a5c47f0462 0x132424c47518d86 0xc044164763936a 0x1dde3d181388edb) (w 0x1e0622184fb04aa 0x72400484e704c9 0x1dda3c4c23705d6 0x1dde22182fd0a4a)) (q (w 0x17fa3c5c4c50d61 0x1e143c584c501fe 0x1ddc3c484a90822 0x1e0400c8237093e) (w 0x10442104777846e 0x105c1c184d10f17 0xbac20283d303ba 0x1e46180852d0a52))) (q (q (w 0x1e7e27d84e911a5 0x13ec49182ef107d 0x1ece1e185b48f43 0x84c36f8a310271) (w 0xbbc1e183170b72 0x2400c81c9112e 0x20e421847bd84ca 0xf4c20b837f092e)) (q (w 0x1c7429685290272 0x20e44da47bf928a 0x1efc17084990862 0x25143c887a10f7a) (w 0x19c0fe47778eee 0x1a242da87918432 0x1ef61e185b08f43 0x102c3dfc3b50c79)))) (q (q (q (w 0xf0c2d285c10b7a 0x1b7c1cb80ca8787 0x1f3e18b84210426 0xf0c3c885a50816) (w 0x13d400c87a10f7a 0xbb417783010346 0x4543bb82e9139a 0x13d6094810d024a)) (q (w 0x77428287450571 0xc0411b82eb100a 0x1dde18089ac8e8b 0x7843d0c40b0795) (w 0x16aa407c56503c3 0x86440dc5c3055a 0x203a40fc317062a 0x13d408a81250252))) (q (q (w 0x1e6e202879a89eb 0x7ea3e3c21b0f8d 0x147a411c5b10432 0x20b616288258326) (w 0x14b420287450f15 0x1d0441689b7046e 0x209409c4745858a 0xb143a087450602)) (q (w 0x19c0ff4745849a 0xa7c3a282a08f17 0x454162810d0252 0x1f1c2c0474589ea) (w 0x127c00c8847038a 0xc9c27b482591ce 0x6340c988250fa6 0x208c09c816d0322))))) (q (q (q (q (w 0xbac47381a3046e 0x96c3a180190e3a 0xa840a9829f049a 0x643c2831682db) (w 0xf0e1e187b289ef 0x10c227bc4a909ed 0x13dc24c843f138e 0xc0417087bd0786)) (q (w 0xa7c12d816d05de 0x8dc473416d8032 0x1c74174813904b6 0xb0415e81d70602) (w 0x434094890502da 0x1d1427a8115024a 0x159c2d0859682db 0xf5c05e44f58afa))) (q (q (w 0xbec40540bd814a 0x643c2831889ef 0x4e426482ec8b43 0x1e162b888748e8b) (w 0x16cc1ce812501ed 0x3de0b681150d0e 0x5b626883a7082d 0x1ece207840d0ae5)) (q (w 0x12d43bb83d302d9 0x14ea0b6c22f100a 0xe6437347bd85ee 0x3de09480f68fa7) (w 0x15ba405c5750add 0x3fc3334823936e 0x16b41ce81250bde 0x4a412c1150cc6)))) (q (q (q (w 0x17cc09e80670a7a 0xbcc10f85f90bce 0x86418b82f505e2 0x1f3c27d83c28a7b) (w 0x16c417a840b107e 0x6429e85a50b6a 0x17b410c89708787 0x33409283c30b56)) (q (w 0x7c4128019022a 0xf8c3e243c381ee 0xf0e09483c28a7b 0x7c08a8125101d) (w 0xf0e09483c301ee 0x25f23e2c0f71049 0x11cc150866d02a6 0x1f3e162851f08ca))) (q (q (w 0x24523e2c1290f89 0x12a42fe480f8c62 0xbbc17a873b1246 0x20b618389ac904b) (w 0xbd42d2878b0be5 0x1a2407085f28f17 0x1e2e3c583169063 0x16d417a80e105b5)) (q (w 0x8ec3c582190b4a 0x494150829f02a6 0xf0c3e282c5022a 0x1a5a1e1c1290032) (w 0x784333478b87ce 0x1f1608a81250252 0x4941f389710c05 0x3dc00f83c30f8a)))))))) (q (q (q (q (q (q (q (w 0x4940f085b48f8b 0x1f1410c8129022a 0xf0c07b801f0032 0x54c15282a081ef) (w 0x147a1e1c1ff0632 0x15d426447c588e6 0x15dc09c484185ce 0x21522bbc71d1082)) (q (w 0x146c2bb8763037a 0x15de38e883909ce 0x1024210836f0801 0x1d8e205860086df) (w 0x2732420c05b020d 0x3a421c00b136e 0x1d12007c007001a 0x4e23a2c2fd0602))) (q (q (w 0x8c06c484d84fa 0x7c242bc2a110a7 0x20ec2b341f185de 0x1c00689b50016) (w 0xdc284851c8acf 0x250c1dc450992e6 0xc1c0a680b1111e 0x1054295485980b6)) (q (w 0xb1c28383050a12 0x210618388408a13 0x2196198847d0a3d 0x1d042418139053d) (w 0xd6c06c4483858a 0x147c28e85050662 0xcf2438c2c50e82 0x21c419ec307082a)))) (q (q (q (w 0x1474241863890e3 0xb143a084e70a3e 0x147c0c982a08907 0x2c00381348c73) (w 0x1d0431c88738542 0x99c0c9898890f7 0x1d04439829f0542 0x6440684873858a)) (q (w 0x2c400682a1111f 0xc14082487390e6 0x8c06d4105816e 0x22763e182a1000e) (w 0x21ce162874110e5 0x1322323c6470da9 0x289c0b648a18592 0x1646160859082db))) (q (q (w 0x204e15b881301f5 0x1b2a451c25b0add 0xc1c49148b18a36 0x2dc06a48cb8962) (w 0x1b1c2c8899f057a 0x236610d875e91af 0xffa47bc2bd053d 0x1dbe1da84e10ede)) (q (w 0xcc247dc42311f5 0x63c22d490d867a 0x3140d3490f833a 0x3420d3c2a9054e) (w 0x31c0d3494f806a 0xb9c11d82990526 0xdaa0d3c1fb0346 0xbac24e838101e2))))) (q (q (q (q (w 0x7ec22981a30846 0xff224ec15b0672 0xf941cc838d0762 0x1f1c358438d8842) (w 0x240424f8781096a 0x1ac21fec4fb1246 0x116c232847304ea 0x56c35683fd0856)) (q (w 0x1aa434c81a702a6 0x14621fec6af0cf6 0x24043c08a05126e 0x24de49584fb1246) (w 0xff424e85770d59 0x159434c80631256 0x1a2407b80190d32 0xff44368896893b))) (q (q (w 0x12543c082e687fb 0x21b649188d30962 0x249626482c91249 0xb9c17481bd0e4e) (w 0x1f24b9c92b04ca 0x1405382c9129e 0x1db413281c50992 0x25cc08882e905d6)) (q (w 0x1c741fe886d09ce 0x194424e86990aca 0x1f607b80190d12 0xff608d81230b49) (w 0x1c7c15289370b42 0x1e04402823701da 0x13ec07b892b1202 0x8dc3c0449d9246)))) (q (q (q (w 0x248c24e811105d2 0xa4406e876e846f 0x118c19983e10226 0xed40a9815b0d1e) (w 0x1a2c3488695034e 0xba20d3c42b0cee 0x101406e852d0f12 0x1ce41b2863d0806)) (q (w 0x102c1c642918d92 0x1ae430f85fd0236 0x10041da8762871b 0x3b41c683650806) (w 0x2514132449d81ba 0x1ac24e82e90f12 0x18c49581a700d2 0x16862738854834f))) (q (q (w 0xd9419986e10e61 0x1a7c350846308b6 0x56c0fe81a70d0e 0x69e21581fb02a6) (w 0x7142738925026d 0x1d8e495871d037a 0x1db60de84e71249 0x1d8c3c0c06303f9)) (q (w 0x8dc2d081a3034e 0x69e07b801900fa 0x17cc3b1c11b0ebd 0x1e8420047898d2e) (w 0x17d21c6c38d06ca 0x1ac1c686a70ec6 0x1b521c6c78900d2 0x1e86350876387ce)))))) (q (q (q (q (q (w 0x1074205875f0c05 0xe341b283910802 0x37407687a10f12 0x68c1a581fc871b) (w 0xe361c6841d85d6 0x1c3c4c03301a5 0x14a429584b10e7a 0x3c4445813b09ca)) (q (w 0xb9c175889704aa 0x1e2426447a18e3a 0x287c28180bd0276 0x71438e82e51202) (w 0x24b408987a1037a 0x1f40d3838d1256 0x68c3c080f70032 0x6403e838d0f42))) (q (q (w 0x3521c6c1a701ee 0xb9c42a827b11ea 0x1e261da83fe84f7 0x1a9c30186db0816) (w 0x46c1f385f48f43 0x37407687a10ebe 0x22f447347a18226 0x68c3c087a0917b)) (q (w 0x640d3838d04f6 0x9920d3c07d01ee 0x18f4174840510a2 0x1eac3268659093a) (w 0x1db4304427b8cba 0x1ac495827b038a 0x68c0fe806300d2 0x1f438e82370b42)))) (q (q (q (w 0x640d3864d0c9e 0x1f60d3871901ee 0x101424686250c79 0x13ec491844b093e) (w 0x1f2425d41a786ca 0x141c0f7838b11b6 0x374295852d020e 0x18f420184051226)) (q (w 0xd940d38673076a 0x13a2083c6670cde 0x248c46984b109ce 0x1f1c33841ef89f6) (w 0xfea0fec49f0952 0x13cc20284dd0fca 0xed40fe85290a5a 0x199c08381ef0ce6))) (q (q (w 0x9ee1f3867483fb 0x1f400f866303fa 0x222a03ec0f70032 0x14b21c5c8570276) (w 0xffc11d84051016 0xe361da871d0ede 0x215c393857d0e22 0x1d0c20e80dd01e2)) (q (w 0x3dc00c82c5046e 0x10bc0bb813a893b 0xba439180ef143e 0x18020bbc25b0f2a) (w 0xe3434a86d312da 0x25b42fa44bb8aca 0x12ec34c86870d42 0x5dc20e80dd01da))))) (q (q (q (q (w 0x12ee07b8019093a 0x1d0c07882e50715 0x27bc451438b853e 0xb041c5841c89d3) (w 0x127427488e51046 0x3dc00c871d0976 0x41e083827a8717 0xb1406f87cf0ce1)) (q (w 0xe2c00f866304f6 0x13fc28e407d80fa 0x12ac3f0438b858e 0x12760ad897c883b) (w 0x12ee24e85690865 0x15a631e8405118d 0x1ac436b8365076a 0x182636886a30d26))) (q (q (w 0x1ccc4fe89c310c9 0x189638e85b102da 0x1f242d4883b0d59 0x16a621586af0d66) (w 0x1f240b684e70d75 0xa42391c71d0b7a 0xd9425d8491079a 0x17c34f42918b52)) (q (w 0x1a943e483651076 0x1eac2b4405f8d32 0xa44328865d06ca 0x1824312872300be) (w 0x8dc2d0842b0346 0x6410c821b0426 0x7c0fe866280bf 0x3dc00c807d00be)))) (q (q (q (w 0x1b641f386a280bf 0xd41ea80d283fb 0x954280899f0a56 0x1bc424842378e3a) (w 0x22f43b7849f01ba 0x8ec19882370db6 0x1ccc3678707056e 0x170c1b284bb02da)) (q (w 0xf9c34b86b50daa 0x23ec34f42378e3a 0x7e40ad8493072a 0x8ec381815303ea) (w 0x1a9c0b683650e0e 0x1a6434385b30d42 0x84c0fe8719046e 0x6438e82190436))) (q (q (w 0x9ec00f41f981ee 0x1f402f81f9046f 0x7e624e86ac80bf 0xf4425682550271) (w 0x1b9421684770fc6 0x12741f386ce8523 0xadc1488330879b 0x147a148c41d130a)) (q (w 0x127423284e71142 0xf442bb86ca87a3 0x1c7432d86a30d26 0x251426443d1837a) (w 0xf4448a84a908fe 0x1c7443685a1037a 0x12ee039811287a3 0x84c10d83d103f9))))))) (q (q (q (q (q (q (w 0x12a41ab834e87a3 0xf441abc9150196 0x1f410980190e3a 0xd5c33843d180be) (w 0x84c02f83d10cd6 0x17e00c807d0436 0x1b440bb87bf0dad 0xf4635886930d46)) (q (w 0x3522b4c0630401 0xb14432851d07ae 0x13cc3c9880a87af 0x10141da852b0a5a) (w 0x1afc0bb83d10dae 0x16021e8c6b10d46 0x44c3db825900e6 0x1b5c1c680dd05d2))) (q (q (w 0x1a8c35883d109d2 0x86c35f86710dbe 0x5b4399848287a3 0x18f2241c9850b6a) (w 0x17042d883b50aba 0xf5e39983d689d3 0xa7c11d848309d2 0x120e4c282c50e46)) (q (w 0x16f427488010719 0xf9c36d44e98b82 0x9344d881c88abb 0x37417482eb0f6e) (w 0x1594274855d071a 0x72610c82130906 0xa8409a80f10355 0x15bc16087c304b2)))) (q (q (q (w 0x26142d9816d1046 0x86410981770392 0x7c083866282db 0x1f402f83d102da) (w 0x26141ab80f70032 0x3dc00c805f07a2 0x222a02fc07d0426 0x48c18b407d936a)) (q (w 0x1324005807c820f 0x5960b2860280fb 0x5b632882ad0d69 0x5de32682ad0d2d) (w 0x6ae43c82ad1341 0x17fc2f982a501bd 0x72618b811b0626 0x2362126c30305de))) (q (q (w 0x1ac42fb86b50236 0x25bc1e542598ca2 0xf462058578871b 0x1a1c35185f50236) (w 0xbbc1268259071a 0x1cac27a424d8606 0x1c006844702b6 0x1f44da81390016)) (q (w 0x21e44ec82598ace 0x120e18082fd0f92 0x241424187c90ac1 0x120e181830105fa) (w 0xbbc4b781650625 0x6412684830606 0x15cc153853a849b 0xf8c2108399062a))))) (q (q (q (q (w 0x1af4311865b07ca 0x1bdc2ff811b0d02 0x85410d86a30d26 0x1f244ec4483842e) (w 0x96612c887889d3 0x13d623f82c913b9 0x13a427a82590ac1 0x182274c213130a)) (q (w 0x134404c8097008e 0x289423283cc808f 0x251c0234061922a 0xf9c4cf85c3006a) (w 0xab403086d4808f 0x46c205804680c3 0x261418085650796 0xbf418182130432))) (q (q (w 0x1c5408d8314808f 0x120c27480470bea 0xbf41818301049a 0x11e17780f70032) (w 0xc4a04cc2c901bd 0x264126c675055a 0xbbc183830511b6 0x7241c640998c92)) (q (w 0x198c17786710132 0xc1c4b785ee8133 0x139c12c438d85de 0xe34331866b0f92) (w 0x19241778099049a 0x134408d89468133 0xc1c0f685ef1226 0x9ec27a84e711b6)))) (q (q (q (w 0x264109821b0ce2 0x64023801f0cce 0x64406c404780be 0x24140eb82c10542) (w 0x3dc17e83030602 0xc2204cc04700be 0x9e407b838d10e6 0x11c04c82c5053e)) (q (w 0xf5c2d6405f80be 0x84c10d82190ce2 0x64023866b00be 0x236a023c09901ee) (w 0x9ea02fc307060a 0x11e04c801f008e 0x35204cc0eb0f6d 0x6b44d141d78172))) (q (q (w 0x24641ec863c849b 0x8bc0eb83f4871b 0xc40a043cb8e82 0x40407580e901a6) (w 0x160205cc3f50172 0x120e0058007001a 0x16e4c2805b0171 0x138a05cc11b0be5)) (q (w 0x22da27ac245076a 0x1a542cc83e309f2 0xa94154871f0aa2 0xbcc345860f0a1e) (w 0x22dc34a44f985e2 0x1464491856789e6 0x131c2628465093e 0x1a2427c86f5083e)))))) (q (q (q (q (w 0x13cc45b456f8d26 0x112c2b3852a8aef 0x27f411785b08b43 0xc6429788650246) (w 0x105420984f90ade 0x1a3434485a10772 0x1c7c2b3851c89f3 0x1a2427c8313054a)) (q (w 0x13e64b8864d0be6 0x1acc12282471391 0x127c294892309e6 0x91e06f87c7054a) (w 0x14ec21083e50a79 0x16a186c2a9061a 0x142412c805b845e 0xc6409185b50f92))) (q (q (w 0xbcc12386b1061a 0x19ec30b86a905e2 0x1f2412c42478d56 0x1f1c35884b50a7b) (w 0x14ac2968507093e 0x91e3558247080a 0x188c35e86810619 0xa4a2b3c2a501be)) (q (w 0x11ba2b7c1fb05a6 0x1f1c263843b07ca 0xfc02b45a98736 0x128c1b0837b0802) (w 0xf941f1838d0ae6 0x15042c9803f883e 0x1af4340854f0a76 0x4b40ad81550b52)))) (w 0x159c18c81230ade 0xbc417989710a1e 0xaf 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,8412526040113757683728),(9,653656218798685766727946608654),(10,12483739734),(12,1425454),(15,1523798),(21,128106460790951),(23,132506923532469),(28,136905372393641),(30,1049431082355728518),(31,305335098182577893763166316368831359846997760722305040),(34,19940691821695221934719340174572306466),(35,11678195770),(36,6494024117452704669832),(38,96768768655499),(41,129207784136843),(43,338961116159335272005863278360875520884783),(45,616566984281506140729333981329),(47,851282595429982266),(48,41210956365852846968024365231914803247),(50,463914747386011655),(62,1058471268838637736),(71,950361788171845811),(73,6752228965745907073071),(76,86321931624587),(79,133605428469948),(81,282280555275775397087943393307),(92,10469621793),(94,1103480875222524053),(95,1085469777194246313),(96,9187559541273404022956),(101,132506923434160),(109,6789217058629136621704),(111,1121497469868957744),(123,11678261401),(124,1085497267870728368),(125,72846488535441069550313617),(127,50033148035101),(130,8117382631936224346265),(131,4026925073),(132,3758489617),(133,828762939971723306),(154,91819019944070),(155,94018043199622),(156,1026919683100868776),(157,124804368777350),(158,14905419600110310195234),(159,92918531571846),(160,95117554827398),(161,99515601338502),(168,194621209362531),(172,3984978655114472939567),(174,12349530151),(176,10846928735012546469894),(177,10847144907794660253702),(178,1116992773615460380),(182,136351656394809),(187,136351656296505),(188,819750800968704134),(189,599232499111751435999570624679),(190,1035927981128999046),(191,12415533088),(192,1116992768917864480),(194,891353100192596835057327996998),(203,6789199049178630791316),(208,277331515718200797126260490274),(211,9187573026778082140239),(213,9150404814659709632569),(215,1094503917570801798),(217,50033081294880),(227,544965794635972625),(228,1121528259080060976),(229,1053944578930204810),(231,720654009731866666),(233,110016382137542807137108011),(235,959367886438375577),(240,9150287701272752218144),(247,9187573052622041956505),(248,8707655931444491026493),(252,69517071955980309653545007),(254,16644964464),(271,30239321489425),(282,131953275027600),(283,16644522042),(289,9187564044322738634838),(291,1526506253630549733594305143958614918453910140323136667695),(292,5839020054),(293,14352080331592878678034),(294,3948044634570407501871),(300,338961285071467784415155195577233167736879),(302,133602945056915),(303,1099011912359174291),(304,837769598330101906),(305,1089973376620331187),(306,1089971177462849682),(307,1089973376486105234),(308,297135835747199956538173702168),(312,921134383591095369135311978578),(314,62129386938416),(317,136351924805690),(322,103915996840089),(328,73451135930705168943153297),(334,3288653839),(343,129206173704365),(345,12684034080),(347,1085494517279621265),(348,75264524628591471362441389),(380,247606446115881701997610811420),(389,3800470679781707800623),(390,136128234655092161911317436874538199908386),(401,14794739153262386675778),(404,15504023778),(407,136905305669845),(411,8670811983992216232071),(414,13758734493),(415,98531217821736868208263240),(420,108807751488354105707266086),(421,10738679823),(423,1062974870412394684),(425,127008761258150),(427,1085496718114914480),(428,132504641470601),(430,9187573052623585460403),(433,1121528813870096557),(436,17614299407965097948433072918719152194),(439,50032946708506),(442,51132592922694),(443,481918149437308975),(448,129207784546474),(452,465517444485211665817465389194),(453,136905506594969),(454,3948017612973180321871),(463,62129386938385),(472,2028466291749516060052333485178886),(476,125359158263965),(477,1085492868750647441),(478,9186996507748172447766),(481,824185123242246158),(483,13724918086023686553650),(485,616566984133932188139657568401),(486,74961886786803110529916975),(488,508956790973792285),(491,616566985757290711418666164369),(506,75264524628591469214933137),(508,1049431081818857606),(510,10470162465),(520,16107307089),(526,1085496716571312273),(531,194620672491619),(532,194621209395299),(533,16242262243),(535,15705358563),(536,16242229475),(537,3948067152569081397327),(548,11878727712),(549,136905506914492),(555,85771571306524),(559,10738581531),(560,1085494517078286505),(564,134156727894228),(566,2271889873848535090615370251567138),(567,2434149150677748454006948261855266),(568,13282196226605859799080),(577,8855464075063215849584),(578,1080992019110232231),(579,74962293209726508034818248),(580,1117024664621220008),(590,3837386685927263756335),(594,269902968788200383292715319340),(595,788225053955334286),(599,1085496717980688557),(603,1085466478122246230),(604,10737639439),(605,87971266175111),(609,100617059377294),(612,1026919682631098536),(627,16711590041),(628,41377109897516334212980963016972836911),(634,4243192539750297198647),(635,1103484725190959258),(636,5050785511775807126554462707384367),(638,1121529913046376658),(644,75264044801547781702623377),(646,8892357580804700209309),(648,9187564041574496534685),(653,1121529913650503862),(657,136905104359645),(663,1121528813199106224),(664,463901001410535438),(665,1053944579265749130),(666,2312442300355490579888528234397714),(667,14942159955973048975366),(668,12683968544),(669,15089887040847405711394),(670,338961285071467784415155195568986830528559),(671,3350793),(673,3186959),(674,851283145991192662),(675,15839207605),(676,3350807),(677,3350811),(678,14499591230488700059682),(679,14647165183078376472610),(680,14794739135668052885538),(681,1117023007769755754),(682,3187043),(683,56826413437437686706446470),(684,3186983),(685,3350823),(686,136355683123287),(687,16711614645),(688,98967590600790),(690,16643735639),(692,78618235846694),(693,3187015),(694,14647165200672710262850),(695,18438295717155611565482022),(696,14942313105852063088706),(697,15052993570294320398402),(698,130304678707373),(699,9039422560108445917239),(700,62128581632032),(701,136128068501605072126751667837006543773702),(702,1089951383434608754),(703,517972787932577842),(704,1080944184179867760),(705,702641815480746012),(706,1116972981198831736),(712,824251651280019601),(715,1053922586415644778),(718,1085489020191482032),(719,1053937981860438171),(720,616560637420583828619245609015),(723,8633918497494601515146),(740,684627416971264024),(754,16644243543),(756,133605831188693),(757,136905506611381),(770,8892393620597372199057),(771,8670987639222433071242),(774,837749804301860922),(776,80273610948686),(778,14315123807345938333762),(780,80273610948698),(782,75264487762133718606119112),(784,103366643826845),(788,1099008064873668765),(790,133603012305043),(791,16376365229),(792,9187564044322335940742),(796,136901547188393),(797,1121528814205984944),(798,481935743771099215),(799,136905573720217),(800,121509726724252),(801,15089945614031377539106),(803,9150639005139001606187),(861,1053941280395296874),(878,1639370194860736556),(879,131953073455153),(880,62127709175878),(881,1117024657036886086),(882,1094503917638443208),(883,2028448957264014187371642338213922),(884,12282380345),(885,74962256293719262832951494),(886,1058448728514674830),(887,463901001410535466),(889,1094478076094898346),(890,62126165450784),(891,131951865233501),(892,1080949679992578107),(893,481917598943272974),(894,10805518416),(895,544997682687901728),(896,1094477525801844870),(897,66524144877606),(898,109962371203209),(900,1085496714558021771),(901,837771247731761298),(902,16375980203),(903,132506923630800),(904,80273610948694),(905,1040432131049119914),(906,136351656362041),(907,127005875388591),(908,16644489270),(909,136901480038553),(910,1876156),(911,16712097976),(912,133606032556210),(914,136347227299896),(915,102814740168794),(916,1058448728581857446),(917,136905506963634),(918,1094504467595583658),(919,16712098024),(920,1121524407836917846),(921,132504909906065),(922,1040432130981970062),(923,1035891143059628115),(924,1089997560506671187),(925,1089973374874959933),(926,121508115734677),(927,74962293209726508034556072),(928,16711983288),(930,1026924631440031898),(931,129206173802669),(932,30789479956497),(933,1121528814205477009),(934,136351858475181),(935,102816753819802),(936,1089970077414260850),(937,2028404384168011861222355525255174),(938,91816133935174),(939,463924642386993199),(940,1094478076094898330),(941,1085497266260017296),(942,129207784038539),(943,66524144861216),(944,132506923581610),(945,136355146186839),(946,32439351377949),(947,14764908605),(948,134156593750236),(949,517967838720778295),(951,6936493735705556959258),(952,842269349196808334),(953,96218677321870),(954,517946946456313882),(955,132505916629165),(956,846738858594402352),(957,1085497268072218825),(958,132505110683753),(959,9150688575525389566132),(961,1080963428250878096),(962,2028448957264014187371642673815586),(963,851282596235452572),(964,517964540790104090),(965,16643711054),(966,833265998635532440),(967,117570471157442691406618630),(968,43433863757841),(971,136905573728361),(972,1094477526070542490),(973,15838453821),(974,1035875196986581031),(975,9187573052621639286956),(977,16712106153),(978,1094498968359362743),(979,101167352160403),(980,2028466290842674116885172300431366),(981,100063276326966),(982,1121528813870252208),(983,69823878608786598065922194),(984,134702725243050),(985,15052993575241854238749),(986,84672664182926),(987,84672664182923),(988,62129655578703),(989,1121529911972421813),(990,123616354679154344234074141),(991,4243233072696968011855),(992,127005875314841),(994,136905372786872),(995,62129655373871),(996,136905372278937),(997,100617193595046),(998,136904701657257),(1000,1121529913046130869),(1001,16617053870288320457410606062308229154),(1002,127558852821192),(1003,136905574195431),(1004,136905506963666),(1005,136905507045596),(1006,792729753094414482),(1007,53199119357155448965939336),(1009,129758144512204),(1011,14831714336),(1012,132506990280809),(1013,1035923583082487951),(1014,508963388580814922),(1015,1121528814205984976),(1016,3691380761),(1017,2028466291749552967052931537059858),(1018,2434166482744992868098160277864488),(1019,132506923581644),(1020,1085496718383251629),(1021,16711614581),(1022,468430992672743503),(1023,481935193277063182),(1025,1062978719844114637),(1026,134156593365165),(1027,4026990617),(1028,122105197364106410166902818),(1030,124802355322930),(1031,75264524660096875262959750),(1032,132506990485680),(1033,596756922814306201434680696977),(1034,1094504467595583690),(1035,11878760480),(1036,133605830860978),(1037,1116992772810154000),(1038,1094477525197996179),(1039,9150404794860983148576),(1040,98414009008210),(1041,8412557571358731862169),(1042,616566984207642577948639731771),(1043,1094504467595583709),(1044,8929066404872709161106),(1045,133605830910133),(1046,132505916514461),(1047,124802355322962),(1048,85767141941275),(1049,1094477526137757862),(1050,13282196222757367775281),(1051,12415631392),(1052,136904701190297),(1053,75264524642109965081100456),(1054,8929061901823173083271),(1055,136905572712480),(1056,8117346603139205382289),(1057,68915671624570731414896779),(1058,100067437764751),(1059,74962330121231250302075052),(1060,129207381868717),(1061,136903963148469),(1062,1103507265045233832),(1063,129207381745837),(1064,136903963140277),(1065,828754151395762311),(1066,8929070911221921120426),(1068,6383294111765815779473),(1069,842273747780214938),(1070,134153036505261),(1071,129207381631133),(1072,136904701305001),(1073,136905372819625),(1074,9187564041576107311288),(1075,124801549918246),(1076,50033282474013),(1077,819741454247182390),(1079,1058448728716075162),(1080,9187302802557660012697),(1082,14905419600110645796898),(1083,102816485294234),(1084,819754099772031030),(1085,9187307311656187822226),(1086,792729752825897095),(1087,1058449279075868826),(1088,1085463729074946190),(1089,8633913992245169733770),(1090,1085463728604979342),(1091,133603213615274),(1092,16376103005),(1093,129207784259722),(1094,1094478076094660755),(1095,6789163019282100199572),(1096,1049465169229701263),(1097,1121529913046163637),(1098,1040428282691272873),(1099,103366643761299),(1100,1085497266528559277),(1101,130299309342762),(1102,564556275254118716381108314247),(1103,8670879535234290417712),(1106,8966135548799832473746),(1107,8633913992245169840270),(1108,8929066404873044705419),(1109,127005942538415),(1110,788210208669253766),(1111,10201284641),(1112,75264598469623604367458406),(1113,828750302903738515),(1114,134154647208092),(1115,4280162589091381600311),(1116,15369437304),(1117,517946396499173414),(1119,29922832695026112912244742),(1120,18136064262251954406039599),(1121,129757137445035),(1122,127008760782983),(1124,1121528813870399654),(1125,1121529913650028701),(1126,1053905541636317274),(1127,522480785875066930),(1128,134156190703789),(1129,1121529913650462902),(1130,463918595744325646),(1131,614073574188196609253105082488),(1132,544997681010171936),(1133,837768498281513018),(1134,8412526042313250930856),(1135,103366643761291),(1136,846779546095444138),(1137,846779546095444141),(1139,1117025764334076084),(1140,100617260753031),(1141,99517547561103),(1142,1085463729074913426),(1143,102816283992218),(1144,127008760971398),(1145,1094503917638443174),(1146,102816753819818),(1147,100617462104217),(1148,101716571013289),(1150,8929066404873380405418),(1151,1099011914573693074),(1153,6862977020473640075402),(1154,1876124),(1155,1117025214175502509),(1156,129207784399021),(1157,129207784300717),(1158,1026937276696207517),(1159,127008761127081),(1160,101717107974310),(1161,837755298839748666),(1162,132506923630768),(1163,8486335539904828006570),(1164,481935193277063238),(1165,96217066496016),(1166,68915745429565822809120915),(1167,1099007516929917099),(1168,1121529910495944877),(1169,136905507045564),(1171,2028466291749516073564784185065478),(1172,1099010266178748588),(1173,102815075819662),(1175,1058470169796796554),(1176,1080992566047350965),(1177,1040455770549117063),(1178,792729753027223687),(1180,1085496717980590253),(1181,130303873360038),(1182,70729023428980979902275750),(1183,1053944579802652841),(1184,134705611301043),(1185,905311496300560529),(1186,136905036882101),(1187,14026506272),(1188,134156593750204),(1189,1099010815867715793),(1190,481935743771074586),(1192,486447590205251631),(1193,1121523315976298665),(1194,1067482316517802038),(1195,517972787932479526),(1196,414381198463688733),(1197,828762946549137542),(1198,1245305),(1199,2031768),(1200,1245262),(1201,128653061865559),(1202,133051108442199),(1203,128104850071694),(1204,15570763928),(1205,70730536080009972552138919),(1208,3959816221),(1210,1085496714558021774),(1212,517972787999858726),(1213,8744810635517526139046),(1215,14027415690),(1216,15772459234),(1217,1925349),(1218,16175112368),(1220,136905507012792),(1221,792729752087707787),(1222,9150666051479267508390),(1224,96768768606347),(1226,8707921672960638042284),(1228,828762948495360138),(1230,564555066033151200969620537478),(1232,1116991675178483832),(1233,481939042305957930),(1236,8892389116999019921579),(1239,522480785270988887),(1240,9150675064173530349741),(1242,124806650757288),(1244,68915413320611904489603206),(1245,1085463728873414798),(1246,68915671624569631903293594),(1248,2292159898610742275262896285294626),(1249,16711852216),(1252,517946396499173398),(1253,1121521114201645228),(1254,102816485359770),(1255,810742502202212376),(1257,100617059377305),(1258,846779546028318867),(1260,98967590600782),(1261,1035927975088218151),(1262,9187564043773586899120),(1264,569507430690109531080629567622),(1265,96768767647783),(1266,9187564044323275612333),(1267,9187582063123052830896),(1268,133051108499570),(1269,70729023428980979902038154),(1272,62126433886240),(1273,265742617134940179),(1275,2040037),(1276,70730646359605113329934350),(1278,1121498023584800846),(1279,842274297670393994),(1280,132502896590993),(1281,1067480117562171565),(1283,792729753027199111),(1285,810745251450986582),(1286,74962256293718159898493070),(1289,1058442681200525451),(1290,1058470169058599051),(1291,127008760971407),(1292,1121530463808970936),(1293,1085466478122491990),(1294,87971467518094),(1295,133605830836370),(1296,14027382918),(1298,1085496718316142761),(1299,8892357567608949940381),(1300,62129655119889),(1306,96768768688143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075695,get4 s2075695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x964282833d10c9 0x1d0427387c90a3a 0xc741c7437b854a 0x164c20f803f0636) (w 0xfe2a7853b0a82 0x3ec35c84b104b1 0x1adc4a887c90a12 0x10d421b843b0b6e)) (q (w 0x4b40ad8155007e 0xdec18c856f0246 0xbcc4b88057097a 0x1b4a07dc24705e2) (w 0x1f1c36b84358952 0x13cc24f88b702b2 0x1014225852b0a5a 0x96207dc24701f6))) (q (q (w 0x91e3e485090796 0xf2e3a085b50d62 0x38c0d280c7117d 0xb641de84e301ca) (w 0x128e12283b50ede 0x128c36b82470b81 0x91e3a0871f0796 0xa9415482a701be)) (q (w 0x3ec18b83130246 0x48c0aa803e81f7 0xc3425e83190ade 0xbc4179897100ae) (w 0x14ac2bb860080af 0x128c30043cb8896 0xa9415482a70e3e 0xf2c20280570626)))) (q (q (q (w 0x17dc2fc85e70be2 0x196a02bc97101f6 0x3ee152837b01be 0x19743f187ab105d) (w 0x248c32c833d09e6 0x127c1c688790a52 0x37c1cd87c70592 0x1f2402d887886f7)) (q (w 0x16ac284837b0cb6 0x195407d83190246 0x1f1c4aa865880b7 0x16a07dc49f02b2) (w 0x17b407d852d080a 0x25c427c80570ca2 0x15e07b8019008e 0x141408d82f5107d))) (q (q (w 0x1ccc1dc84170be6 0x1a4c2d885a10a5e 0x16e344868d0c9a 0x188c35e86810dcd) (w 0x134425a825886f7 0x27dc273837b0f92 0xf941f183970732 0x84c178830f0842)) (q (w 0xdee10b82150436 0x964402850507e9 0x16d435887c909ce 0x69c36843cb8d56) (w 0xa9c45d44f983de 0x91425182d903ea 0x13e436b44a3842e 0xb1c164825889f3))))) (q (q (q (q (w 0x91c135853c84b3 0x13e44c28a2704b2 0xf8c3e942478796 0xf9431386830d82) (w 0xa94188871f0842 0x7bc0d385fc8a13 0xa9c28441a78c02 0x91c0d3811b062a)) (q (w 0x85c10a837b0946 0x86c10c805b0796 0x10d427c41a78426 0x13cc24f88b702b2) (w 0x1014225852b0a5a 0x86402d83cb034e 0x196a0d3c2130436 0x69c07d865501f2))) (q (q (w 0x86c10c805b0796 0x3dc00c80570426 0x11c168801f008e 0x108c18586ce80af) (w 0x1b5436d87e3104e 0x10141c68415116e 0x14b435a860309e6 0x1f1c24f83e70a52)) (q (w 0xc3202dc9710736 0xab434286c50c56 0xfc21e8724834f 0x15bc091812d02aa) (w 0xbcc4b881a70632 0xf9c2a9415585e2 0x69e296849f02b2 0xaa418b8971007d)))) (q (q (q (w 0x41c31586c5054e 0x10140aa8313055a 0xa3c16c403f834e 0xfc0d281ef83f6) (w 0x69c20281550626 0x1c643c5805b0aca 0x1b143158784807f 0x16e1f183990d0a)) (q (w 0xc3c21083e507ce 0xf9402d415585e2 0xc4415682a70842 0xd1423883cc80b7) (w 0x104c1dc858b1026 0x1b642e186030a9a 0xf9c36386c50c56 0x86410a821b0426))) (q (q (w 0x8f446041a5842e 0x16c18a811b034a 0x15940d3840502aa 0x1e2c01f87190436) (w 0xb4400f801900ae 0x12e416d403f808e 0xa7c0a9823b03fe 0x15e18982a50542)) (q (w 0x21c450e84e710f5 0x25c40ff85f300c6 0x16e16282a102a6 0x86434983d70b61) (w 0x22e402d82130436 0x1b5a02dc2c50a1e 0x696358876f0e3e 0x143c45c85110bed)))))) (q (q (q (q (q (w 0x52c44e41a7858a 0x1c7c075857d04ce 0x6940d3876f104a 0x44c06e80a905b6) (w 0x24c0ff80df00c6 0x143c45c82d112e2 0xa7c11d82a102a6 0x15a408941a7858a)) (q (w 0x6960d280dd05aa 0x1e9c42c816f0019 0x222c38f85810862 0x44c3db85ff004e) (w 0x1b4406e80e10346 0x6941bb82db05b2 0x143c45c86b10dbe 0xa7c11d82a102a6))) (q (q (w 0x16d20b7c21b058a 0xb1428788b907ae 0x22e41eb85bc834b 0x1f9a11ec2c50a1e) (w 0x12a4065852d072e 0x38c03588be848f 0xb7c100849301ca 0x91c11e81ad06ca)) (q (w 0xa840a982f1061e 0x84c162829f0476 0x80610b8219042a 0x245408980270c61) (w 0xddc16d823d01ba 0x8640b781a50402 0xa8402d81a70426 0x16e162829f0476)))) (q (q (q (w 0x209c08987eb0545 0x34c3bf873d09ca 0x235c2c880370296 0xee409187e30b86) (w 0x14a42968579082a 0x1b1c30186d5094a 0xf8c24f843b0d0a 0xde3e383e707ca)) (q (w 0x1b6a0b7c3e70db1 0x13cc11d84e509be 0x8bc2e141a58846 0xaf418c807d0246) (w 0x69414f82a50582 0x10541dc87e31022 0xf9c22284a90c06 0x1d8c25485290a5a))) (q (q (w 0xbcc3c5803702de 0xde4b8809300ae 0x1e9c058888f0019 0x17fc013888b0276) (w 0x3840d181130f6e 0x8ec16d82d901ba 0x1afc35882a1053e 0xb0415e807c8127)) (q (w 0x5ba049c6bf0126 0x56436a41a58436 0x14b424f83e70d6a 0xc3c0aa8247080a) (w 0x54c2b441558426 0x37415181a78226 0x6b41bb82dd0476 0x8041ab87628403))))) (q (q (q (q (w 0x1e2c0d2898502aa 0xfc02d80370426 0xb4400f80f70032 0x14dc2b14037808e) (w 0xa3c0c182bb0c96 0x1ac098826d0142 0xddc16e81fb00d2 0x7ea01fc1ad0df6)) (q (w 0x16e0d68377051e 0x1a52034c5250a39 0x265421184f50f3e 0xc1c182869100d2) (w 0x1a2432685f300b6 0x55615282ef05a2 0x1aec3e480df0da1 0xa942fe8307060a))) (q (q (w 0x1ac20d2c2ef0626 0x13d436b424781be 0x91c3cf80df0cb6 0x37e16889950846) (w 0x16ac4c484f50b81 0x37c3a5847f0b6a 0xc144ca807d0846 0xb440348741060e)) (q (w 0x7944e183f481bf 0xc2c2fd42478e82 0x265428384231432 0x16940e482470612) (w 0x69403480df0bda 0xc4c1528155007e 0x3344b883170246 0x143c17782d10032)))) (q (q (q (w 0xfe177801900ae 0x139c418830713b1 0x1a443e481ad05ba 0x1ac206fc2ef0d26) (w 0x14720aac6d102b2 0x7b4292815504b2 0x1caa0aac443093e 0x91424986d70846)) (q (w 0x6b41bb83650476 0x69636886b10cb6 0x73a0e4c1f90ca1 0x7244fc806303ee) (w 0x134431d8465072e 0x37c0aa81a5099e 0x256206fc21305de 0x1d1c20285fb06be))) (q (q (w 0x10c427487db060e 0x16ec20e87e309ce 0x12a4109863b0432 0x235414e845082ab) (w 0xe5c0e481550672 0x2454065863b08ca 0x1b5a0d2c2130952 0x196c27a830b1162)) (q (w 0x12640ef89948393 0xa940fa88ba839f 0x73c122806905b2 0x72421188d30dae) (w 0xb440d286b10cb6 0x219a034c21b05de 0x24540ad87e308ca 0x1a4c0aa841d0952))))))) (q (q (q (q (q (q (w 0x1a4344864d0b62 0x86410d821301be 0x37e11e86d080d3 0x24c07088710bfd) (w 0x37c40786df0d62 0xb6c06e8113004e 0x86410d82130402 0xb1414f823b0542)) (q (w 0xb4400f803f00d2 0x54201fc01905de 0x445f85890482 0x124c18d833b01ca) (w 0x246416e81310142 0x6b41bb83650866 0x84c26883970ec6 0x1c2a034c217042a))) (q (q (w 0x24e27584ed015a 0x1a424f81590ec5 0x5bc2b2878b05de 0x10b436d40698436) (w 0x108c1f383cd09ea 0x1c641f386b50d2e 0x12a448a81cf08ca 0x13b206fc21305a2)) (q (w 0x5ba047c4eb011e 0x1a610d806901be 0x1b6c15183b51041 0x164439f842d08aa) (w 0x1ad421189850b86 0x12a448a81cf07ce 0x8040b782130ec6 0x86c17782d100d2)))) (q (q (q (w 0x64168801f0432 0x3dc0238037007e 0xf34219865680d3 0x119423b83970ec6) (w 0x18206fc4cf09a2 0x37c24f80fb02b2 0x37c118881a81bf 0x59418383050356)) (q (w 0x195a06fc16d02ee 0x18451284650ffa 0x73a030c48b122a 0x8c425480610846) (w 0x6ac0bb82d101be 0x206c0b28307060a 0xab402d86d480c3 0x1b3a02dc7190626))) (q (q (w 0x13d418586db0e5a 0x1f1c24f81cf0846 0x37e16882ad0db2 0xc4c06f81a303dd) (w 0x18402d871905de 0xc4c02b816d02ee 0xbbc4b883170246 0x7c01b803f00d2)) (q (w 0x11c16880f70032 0xfe23f8988806f 0x664023c1dd0991 0x16e0ad897880af) (w 0x18609c800d143d 0x1a613c828709d9 0x2602030c9b500c1 0x24a206fc07d136a))))) (q (q (q (q (w 0x186207bc14b0a06 0x3ee006800b000e 0x3ea0aac6bf0905 0xafc2af40fb8d56) (w 0x3e2dc800e82b3 0x177208fc11f0b49 0x3b442d416d87d2 0x5de09c872a82df)) (q (w 0xe841d183ed0ae5 0x2c00389b8834b 0x72642e89288357 0xa820e7c39b0ba5) (w 0x116a0bdc29f02f6 0xfa435141ef8332 0x258c35041f98bc2 0x173c1f486648403))) (q (q (w 0x17141f485f4847b 0x9661f485d6848f 0x2f201ec19f0079 0xc0c02f40bd8512) (w 0xaee13f893080bf 0x1cfa185c1251439 0x10e4237430d930a 0xd160a589b08623)) (q (w 0x6821bbc2c30c71 0x53415c41a18876 0xdee0a683f48573 0x289a1c6c14513c1) (w 0x8bc1bd43cb829a 0xf2e18383ca86f7 0x24a21e6c1e30991 0xce435643d789e6)))) (q (q (q (w 0x926124867887eb 0x10562fd80e10d59 0xea20ec1670e51 0x24f4105435986b2) (w 0x15841f389a0886b 0x11be20586b48877 0x284a238c1b50991 0x48c48d407180e2)) (q (w 0x126609085ce8907 0x210a251c39b1231 0x210a252c2eb0602 0x20da0ddc4a50376) (w 0x9b44e044a585de 0xdbc16d83a3078a 0x38407f8869062a 0x138a1e2c2f512e2))) (q (q (w 0x226a25cc1310266 0xed42bf44e98346 0x14263aa82a089f3 0x144609181210b45) (w 0x268a292c11b0b05 0x654238452f884a 0x47a238c20f0422 0x57c3a9411f822e)) (q (w 0x1e8c3c684ec8a7b 0x48c2d845418a3a 0x153e09185b48a9b 0x177a2a9c1230b79) (w 0xe7421045638242 0x15a627f87d68acf 0x121a2b7c3830b39 0x15ba243c383070e)))))) (q (q (q (q (q (w 0x1ac22bbc37f055e 0x34a2bfc6890736 0x12a440845818162 0x162619286408b07) (w 0x4e22c5c97b099d 0xbac1748255036a 0x16760ba887c8b23 0x1b422d0c7010b4d)) (q (w 0xe541c983650736 0x169e0df81368b4b 0xc5410982ef11c1 0x16de0d189a28b53) (w 0x5da2d4c5a90631 0x11fc2664177936a 0x16ee25a863a8b73 0x18c033820d0031))) (q (q (w 0x9e013817c8be3 0x17fe10588910419 0x18261b289f90d41 0xc4230bc1530691) (w 0xc4626384c503b6 0x15ca30cc5050fad 0xb2a311c3ed07e2 0x6e421546258506)) (q (w 0x8942ce820b11e2 0x10841bc84c48c63 0x12d444c43798742 0x1fbc0f487ac8c73) (w 0x1996004898a8c83 0xf1233dc1ad05bd 0x139c36d43c58236 0x2a355c96507ce)))) (q (q (q (w 0x1ae60df87710ee6 0x14aa35dc3b50805 0x141c28e86bf84fe 0x7c42885608d8f) (w 0xdfe1bf836a8db3 0x2e00580071339 0xb1c26446df92ea 0x241b546e78592)) (q (w 0x148e29184d48de3 0x1cbc3e688630855 0x252c29046fb88fe 0x89c3a486348e0f) (w 0xdec31d85b10a9a 0x1bec30c89d9096a 0x1f1415287d70a0e 0x6ee07881ba8c33))) (q (q (w 0xd3a385c3b507c1 0x4743a447238952 0x125c1be87e2823b 0x45c159880486fb) (w 0xb1431485d30be6 0x146428e847d054a 0xe40ac89d9096a 0x18d408e85b08e4b)) (q (w 0x7ea394c93906f6 0xdcc0d0821702ae 0x55e0d689510926 0xf2c2f9811f0ec9) (w 0x55c31a822706f6 0x1a4421284df0482 0x73430784bd0e52 0x55e11388e2823f))))) (q (q (q (q (w 0x148c11d8517053d 0x16c411783bb09be 0x1ca43488425023a 0x18d425a852d0d1a) (w 0x47c331830102ae 0x141427d84310d2a 0x2764347872509e6 0x230a08ec03902b2)) (q (w 0x47e25a87610aee 0x1a4421286170541 0x11f42c78331023e 0xad4158851f0a76) (w 0x12f4287811d054a 0x1a3c346860f0d16 0x10c434a8505039a 0x5644ec872509f6))) (q (q (w 0x113a08ec6190072 0x1a4434a842502ba 0x119423e8331023e 0x4742e982c50a3e) (w 0x5644ec868f0d1a 0x13ec21885050072 0x1a1a08ec6190e4a 0xa94226829507be)) (q (w 0x13cc28c851d08ca 0x1a3c12284df09c6 0x68630c811d0c9a 0x27f418a81170ba5) (w 0x17cc23f8521054a 0xbbc180830313b2 0x1a1a08bc52b10a2 0x13cc26e8689076a)))) (q (q (q (w 0x13a429442418d2a 0x18d418a82ef0b52 0x113c1dc89db0172 0x1474232847d054a) (w 0x198c12081170a32 0x1a3c34686950342 0x98208bc619023a 0x27f405688050602)) (q (w 0x150427584ed09ce 0x2b608e871f09f6 0x2b434a8425022d 0x1864347848b085e) (w 0x1541bf8768815b 0x1a443b084a9092e 0x153418b4117815a 0x16e448a83bb0426))) (q (q (w 0xbbc0ef89d908fe 0x141c282837f0a5a 0x1d8424b8055022e 0x2b434884a90d1a) (w 0x26d431480b880ab 0x151c23e82ef062a 0x1cbc27d8923054a 0x15421888630e3e)) (q (w 0x186405686910952 0x1f541a8845880ab 0x285c4b3845a815b 0x121428f4117931a) (w 0x9060dc84a68343 0x13821b9c6090721 0x9e427743cb876a 0x1fe42b04279850e)))))))) (q (q (q (q (q (q (q (w 0x286c105889508aa 0x1dc08942878382 0x121601b80ed07bf 0x46c2fa81210baa) (w 0x16ca24bc115003e 0x134a24bc4970246 0x4ac24244a788ee 0x5fc28e4485802a)) (q (w 0x24843ee44e9892e 0xd0a291c1b513aa 0x189428f40298052 0xd8c0ab43438a32) (w 0x52c25e89288a83 0x54449842d09fe 0x1cba27fc01505fa 0x13fc00a854508f6))) (q (q (w 0x15de27d89288a8b 0x12f42bb842d0f99 0x13a22bbc545028a 0x13a631b821b09f6) (w 0x158427485230b21 0x1a7427f85450aee 0x29406944e9802a 0x167401a8137111a)) (q (w 0x6fc2d980f70ac2 0x641098223036a 0x12f424b88d90ebe 0x13fe46c863681ef) (w 0x16a437e82ef01ed 0x1a1c1cd895f062a 0x1c5427f86a7092e 0x1a9c00a864f092e)))) (q (q (q (w 0xdc4af40f789d2 0x148e05583c089ff 0x2252274c4e909fd 0x15840f7c16b03de) (w 0x20ac27481c11212 0x3de00a80f7085a 0x234c274c7150b51 0x13fe00a84970382)) (q (w 0x151624b87150631 0x24a417088f90e3d 0xb860a284fb0e56 0xf5a2a2c2230a89) (w 0x119c18a851505de 0x13fc17086a70e2a 0x1a7c25e8497028a 0x13a2170c01501ee))) (q (q (w 0xb842b081b5092e 0x82a1ebc0151056 0x2482013c20d004e 0x6d41eb802703ca) (w 0x5441582e10ac2 0x250446842e181ee 0x10bc0e081e505ce 0x70444343d7802a)) (q (w 0xf5c2b04467802a 0x6644c4854487af 0x282c2d983d711f2 0xb8421781c108ce) (w 0x13a21ebc01501ee 0x82c0c784970e3e 0x10bc0e083d7004e 0xb8607b801505c2))))) (q (q (q (q (w 0x17520d2c1a50841 0x18dc10d87f1006e 0xe9421043d78c9e 0x9bc04e853488cf) (w 0x87418a8293052e 0xa94274c3190442 0x193c24b86130d36 0x13a227fc01505a2)) (q (w 0x1a6c309849705a2 0x13a438f871489d3 0x5432786a509fe 0x255c41c869e89d3) (w 0x165418086dd0db2 0x127c0ec86430a5a 0xd341a387b9098e 0x103c343839b04d2))) (q (q (w 0x1a6c00a8405081a 0xa9c15686790c26 0x193c15585d509d2 0x15e434341d98e2a) (w 0x7662fa849703b2 0xc5c17c81db1451 0x3d424285b30446 0xaa415385d503b2)) (q (w 0x125c309869b0556 0x76600a82d10c9e 0xbe40edc26f0525 0xc5418c81d50442) (w 0x125c309869b01ea 0xecc2b8440d85a2 0xdbc21083ff0746 0xba406e86990816)))) (q (q (q (w 0x88409e82930476 0xc6417781d505ee 0x19e4309869b062a 0x76420685f5092e) (w 0x76600a864f09d2 0x125c34383d10d31 0x1a7c21283c685d3 0x158438f88390d4a)) (q (w 0x17542cd830105fa 0xab4153828f0c86 0xc5c15287150556 0x1a6c00a82ef062a) (w 0x76432784970c26 0x1a7c27988ce86df 0x122c0a288391252 0x282c014820e8747))) (q (q (w 0x1a7c273835308c6 0x122c21586a5084a 0xc6425f84208767 0xe8c296828f080a) (w 0x6d42478561093e 0x193c24b88550346 0x540ec83d7097a 0x52c06043a38d4a)) (q (w 0xf5c1d983a28183 0x122c06081d902a6 0x97c1e043a3897a 0x13ec21784eb065e) (w 0x122c25e83a301ee 0xe8421040f7802a 0x4f429d85710f66 0x8741f583ef05ee)))))) (q (q (q (q (q (w 0x1c543af83150442 0x19e4309869b0d4e 0x1eca197c64f092e 0xbdc29d81a507e2) (w 0x1fc418a8221043a 0xcbc07b85d50556 0x125c33c86130d36 0xf7a07bc36f0c9e)) (q (w 0x3dc2fa80ed024e 0x119a07bc01507ae 0x69611183a50ef2 0xdbc24b80f70b66) (w 0x84c24b853881ef 0x54c00a81c10416 0xf5c07b86a103b2 0x52c19b8238843b))) (q (q (w 0x21540258711028e 0x1bb425e887f112e 0x54c00a81c10416 0xf5c07b86a103b2) (w 0x12e1eb82e1043a 0x1d7a07bc4cb08b5 0x1ec429441d9892e 0x764327421d85fa)) (q (w 0x8860e0876083b3 0x1c0a0c4c18908d9 0xe6426d85711012 0x101424f8421091e) (w 0xfac279852b0a52 0x9ac1f781890a2a 0x111c33c86130d36 0x125c18a81d505de)))) (q (q (q (w 0x11741a880288313 0x11dc0b584a7041e 0xa40c485608053 0x1a1c2d481a3036a) (w 0x1a84352864f092e 0x5402586a30442 0x143c38a81d90426 0x123c24f80f88313)) (q (w 0xc542d482ef0346 0x1c540c4869f084a 0x125c28781d90426 0x88435086a50d3a) (w 0x62600a804b0d46 0x127c4a28243099d 0x7560d181b5091e 0x9c2ff88f913b9))) (q (q (w 0x1a8c00a81d511c2 0x132c29041d58096 0x141c4a282a503b3 0x7541098a1b0632) (w 0x125c00a869f084a 0x75602586a30d42 0x15042b085070fad 0x62435381d512a6)) (q (w 0x1a8c00a86a50442 0x1c5428a41898096 0xa3c1a441d58a1e 0x704254821c8487) (w 0x6242158431050e 0x62602586a3002a 0x215451282ef102d 0x125c10e88fd0ac2))))) (q (q (q (q (w 0x10ac25480150862 0x160a10ec04b0d46 0x8ce1a783bb0466 0x8cc135c44909a1) (w 0x125c2b085070e2a 0x14a429683d30d3a 0x8ce02586a30952 0x8c42d987910d0d)) (q (w 0x158417e8232850f 0xa1c5124233802a 0x1a8c0c486370466 0x6f40d184310096) (w 0x8762158015043a 0x141429584a50e0d 0x17d43de87b2850f 0x257c1f78315090a))) (q (q (w 0x85414386a70e2a 0x19e4309869b042e 0x1a741dd8637092e 0xb86202804b0d46) (w 0xb843af82870d4d 0x101434e83bb0c9e 0x125c02586a30842 0x4a143c189072e)) (q (w 0x14fc10c821f0fe2 0xf241b883470ae6 0x19c1c883930842 0x1a6c34382870b66) (w 0x18dc32784970cf2 0x8ca009c3970312 0x32c38781bd0332 0x12c35180150ec2)))) (q (q (q (w 0x6660098189043a 0x76628381d91289 0x54c34f873108b5 0x16cc03381ff0a62) (w 0x1a9c15281d9096e 0x125c109875f0632 0x136424641d98d46 0x1a6420283650c7a)) (q (w 0x75417e850b0a56 0x11d435385610662 0x16c34f8731094e 0x119424f84b3096a) (w 0x540ec84d309a2 0x12c351869d0c9e 0x1a84009821d0d4a 0x62431b86870332))) (q (q (w 0x97c12a88fe8027 0x6261b2849080b7 0x6fc388807b140d 0x16c2b08a1b11c2) (w 0x1a6202dc52b04be 0x68c24f86870312 0x286c47081c10d42 0x140c50d80f90a06)) (q (w 0x54009869d00b6 0x1cba02dc04b0d46 0x1a8c009818108fe 0x158424b82ef0096) (w 0x16e00a805b05fa 0x9ac1dd81c70b65 0x134a07cc69d092e 0xc642d982130776))))))) (q (q (q (q (q (q (w 0xcc42408181838e 0x1a9c38a80f90966 0x193c24b84fb0a02 0x4c02586a30d3a) (w 0x6020ccc05b0c6e 0xcc4240869d092e 0x14a429583870d3a 0x129c3ce41818c6e)) (q (w 0x1d7c1cb82130526 0xf3c277823b0842 0x14ac20284970302 0x1e8c35341818c6e) (w 0x6fc1568180837f 0x12c35180130566 0x1c520c0c4970c9e 0x6640c082a5007e))) (q (q (w 0x4c02586a30ac2 0x167c173403f80b6 0x95417e8233139a 0x54009803f028e) (w 0x1c5407c403f80b6 0x248c28086370d4e 0xc0425a880502ae 0x12c351864f007e)) (q (w 0x148a009c0150026 0xbec46e4015879e 0xf942b9403f85fe 0x1dcc0be404b87c6) (w 0x10b4445405b8422 0x5f615d884681f3 0xd120c0c2ad0ce9 0x12d4186419989ae)))) (q (q (q (w 0x91416f41bf828a 0x75610d81fa838f 0x19fa0ecc22b1129 0x7fe18e8321091a) (w 0x1bb2095c12b1285 0x8760e0820d031a 0x8ce18180ed05d5 0x21606b808501a9)) (q (w 0x237a12fc3030c41 0x2ec45a41c5838a 0xaf407d40bb817a 0xe9c3f1426b8582) (w 0x4e2065c4a90196 0x13e43434287844e 0x1a2434a86910d1e 0xb861f485a28577))) (q (q (w 0x1aba17bc3390e15 0x17f2197c6b3119e 0xed41974331919e 0x4840e7432f89c2) (w 0xcde2f48468839f 0x25821a2c25111ed 0xd260fc83478736 0xdbe0c7874f0991)) (q (w 0x77c1b789b50e41 0x9fc0c7825b0f32 0x96c14f82a30eb2 0xdc60a588fc86df) (w 0xf321c3c47f09a5 0xaf43d343a18886 0xd3e38e834e8747 0x1ae21d2c325090d))))) (q (q (q (q (w 0x8ac01443a781e2 0xece0e0820c8053 0xe9a196c32d0749 0xbf44da43a580f2) (w 0x10e422743a78602 0x78e0f1830c8793 0xdcc1c983f50d31 0xc0438f817a861b)) (q (w 0xdce1b181450296 0x2354336841505b5 0xeb42b78103023a 0xbbc500801f021e) (w 0x18c40881eb06c6 0x13441cb81df1102 0x8ec0f681e506e6 0x52c13380a70152))) (q (q (w 0x2a638f829f0602 0x40e270832f0e71 0x476497875d0439 0x7ae216890b01bd) (w 0x89c268897f0935 0x87625681b90e12 0xdf426880570999 0x15e3fb83810956)) (q (w 0xa7e18085750a59 0x37c16dc1b9004d 0x6360c687ca865f 0x6de44181b70421) (w 0x1f6a0c0c1810c91 0x24d20f6c44b03da 0x65441943738452 0x83a0b3c167083a)))) (q (q (q (w 0x1afa010c0230042 0x8ac143437d8506 0xad615a8318850f 0x15c42b9813d0c86) (w 0x1d1c491426984d2 0x8ac1c343818962 0xeb63e888d2870f 0x1f7a1adc35b01ad)) (q (w 0x34a03ac0750062 0xdfa069c0d90502 0xdfc24d404f809e 0xf3627d87a286ff) (w 0xf463ba8767116d 0x17021ebc2ab0bad 0x1a521f5c6d7073e 0xfbe34386890796))) (q (q (w 0xfd607082f505b9 0x44c03b81230b85 0x274c411440d822a 0x107606289f2881f) (w 0xf344fb827f02ed 0x27a0bbc44b0e3e 0x24c28e409f8826 0x110e08d85c48127)) (q (w 0x1094336444b8242 0x6b4377444f8cde 0x119e1ce839288bb 0x1fda0bbc1ed02ed) (w 0xfe2236c4a91006 0x1c8c387419f833e 0x1b044d7869a87f3 0x10f621e84370d52)))))) (q (q (q (q (q (w 0x7c223ac0051079 0x7c618c83150426 0x1e9450f80ab06dd 0x89c10540ab84b6) (w 0x1e0a1b7c171036a 0x12b424d447f828e 0x23140ba8a0c8903 0x116c0ce898c890b)) (q (w 0x3ac0748584833b 0x6ac4da88c8890f 0x124613b8046891f 0x129609d807b1105) (w 0x2664151818d0921 0x12463cb8450831b 0x1df2255c251143d 0x80c0c644ad872e))) (q (q (w 0x4a42b385ac831b 0x268c30f44b3822a 0x17fa099c12f0266 0x1dc10641e383c6) (w 0x255c19c801e896f 0xc54152862d0db6 0x5c403c86cf0b0a 0x82c106815302e6)) (q (w 0x1a5c33a82d50daa 0x12fe32381a30426 0x4f429b801d08cd 0x1b14342862b054e) (w 0xa640c3809b0cbe 0x82c2f881530526 0x7632f82130d2e 0xc5a09ec1a3096d)))) (q (q (q (w 0x4f41098113022a 0xb5406e85c300ee 0x12fa09ec6470cea 0x4f4083801d081a) (w 0x6a432381b10346 0xb5416b80dd0daa 0x7d40c4401d8cea 0xbe413782930d2a)) (q (w 0x1fc418a8215042e 0x14b424f84a90da6 0x1b0431382d10606 0x1b5c2058601080a) (w 0x48432282ab0dea 0x4f629d8622820f 0xc5410a821705e2 0x19cc15581210fe2))) (q (q (w 0x1a0c3138409020e 0x76a083c6450d82 0x15cc366853b02b6 0x84c10a82170f5a) (w 0xfb41f883970732 0x10843f883150db6 0x1b04341862713d2 0x191415586f50dae)) (q (w 0x1b6a0c3c5e30242 0x1bd436b89e900aa 0x61c09086450556 0x41e2f186b3020e) (w 0x9a40e8815d03a9 0x27c415282b106f2 0x1a0c313821b0dea 0xfb409086450d82))))) (q (q (q (q (w 0x13520aec3f307e2 0x22220c3c4b513ca 0xe5c1dd84210a0a 0x1d4410982ef030e) (w 0xafc1618319100e 0x61e09086c3054a 0xfb44b283f10145 0x1014369863d129a)) (q (w 0x10c40bd852d095e 0x1b043a885bb096a 0x6cc4f486db030e 0x41c32e86950242) (w 0x1b6a051c5e30d66 0x56405140398072 0x27a436d82ef0072 0xe610981070cba))) (q (q (w 0xe418a82b10279 0x1a0c3138215042e 0x48432281b30d82 0xe634a86b30bc6) (w 0x28e32281d10215 0xc5a085c1b30c45 0x28e32282150146 0x14ec15880390631)) (q (w 0x1a0c360810b0c4e 0x1b6c35981870146 0x41c32e869513d2 0xad201cc5e30242) (w 0x25940ae40a3842e 0x197405180390dae 0x178c0908645020e 0x1d2406780828073)))) (q (q (q (w 0x19c1ce82190242 0x1a542e086450107 0x1fd201cc5e30072 0x28e0c5834d0a26) (w 0x147a01cc0370071 0xb1c14540cf858e 0x1b6c2f18507016e 0x1972083c2ad0556)) (q (w 0x1cec18c81070dd2 0x84c113822b0ea2 0x8ec177803905a2 0x20441a784d0820f) (w 0x1a540c486b28217 0x42c24f84a90da6 0xb7c16e82ef020e 0x5140c98434820f))) (q (q (w 0x1a0c31383c4827b 0x57633986b30d82 0x147a0bdc3dd0725 0x10141be417f82fe) (w 0x5ee1cd817a830f 0xa40ec84771351 0x89411487508317 0xc1c0d241938072)) (q (w 0x1acc210840b0c02 0x2b20d2c695073a 0x1b320d4c64108e6 0x10ac36981a90866) (w 0x1acc34a8039043a 0x48c0d241b18d4a 0x1b5c0d8855c834b 0x1a541ce86a5034a))))))))) (q (q (q (q (q (q (q (q (w 0x1f243558750834b 0x1a944b283e70db6 0x8ac0c541a5834a 0x11940bf86da8317) (w 0xfac11181230dfe 0x69436b839d00fe 0x2594352407f8d2a 0x44c06e810682ff)) (q (w 0x4a403b83b30ce6 0x28040d1822d02fe 0x41e03f85c10072 0xf9c366863b0db5) (w 0x127c26883970866 0x41c0d2c6d30312 0x8b435286b30d2a 0x170401c8a010346))) (q (q (w 0x69434a410780fe 0x68c11686a50d66 0x1fc2e080391402 0x5d421880ca834b) (w 0xc2c0d280710afa 0x2214083811b0c02 0x5fc01c8077045a 0x1f2065c07f0b82)) (q (w 0x3a42be89350d56 0xecc0ae81130c02 0x4a435286c300e2 0x90406586d702fe) (w 0x1fc2e0803900ee 0x1a94067855c80e3 0x1fc2e0819302fe 0xe6c10984c708ca)))) (q (q (q (w 0x1c434a80cb0dae 0x1f608d80fe80e3 0x5442c383e30ae1 0x84c10681a31346) (w 0x11943dc84c70942 0x1b34199833508b2 0x10ac36984331232 0x32c36b839b00e2)) (q (w 0x1a9403f85c100ee 0x1b0434186950d66 0x3b443f40398072 0x94c4e6407185f6) (w 0x32e09e84d280ff 0x33e1e983cf09dd 0x8c4209802f139d 0x1c3c48a83bb045e))) (q (q (w 0x28742e440ff8bb6 0x1c14024859d020f 0x8b403b88850752 0x10cc2ef413d9402) (w 0x114423280fe82bb 0x4f42ee833902ba 0x22bc08a8443072e 0x22140a985d30baa)) (q (w 0xf207fc51100ee 0x3fc26980970046 0x1dc08a822d110a 0x164083403d8a22) (w 0x83c04b80950046 0x144403b81150886 0x2d41828100812b 0x3ac089409781d2))))) (q (q (q (q (w 0x8c04b85c9016b 0x8a44e78077010e 0x41c2214023844a 0x21e2888077022a) (w 0x1774219889f0bbd 0x1641b5808702ea 0x80c011809100ba 0x175445781150886)) (q (w 0x73c28880770ba6 0x254109803d0bc2 0x2064281891e8047 0xb7416f82ef0476) (w 0x14cc2e681c70072 0x374076818d0932 0x8a44e784430bb6 0x8440d18095044a))) (q (q (w 0xc28880770046 0x1dc08a8113000a 0xd0c2f240598a22 0x3ac074813680bb) (w 0x8c10880590226 0x144403b81150886 0x3ac07485c88047 0x1dc22181150226)) (q (w 0xe1440a40598a22 0x71c1d583410072 0x63401685cd06a2 0x83c44181a3011a) (w 0x1403b85db0422 0x12a016c00312fe 0x1fb402183610002 0x17342ee841d11aa)))) (q (q (q (w 0xb40a9817102ea 0x44c06e80ed0932 0x110c2ec85d10b8e 0x174c2ea88af022a) (w 0x17840e7851100ee 0x1640088023007a 0x107c493838e8003 0x8e19c83e107ca)) (q (w 0xb7c2ef81a301f1 0x9342ef402d8cf6 0x287c211842d007b 0xb62e9802d0476) (w 0xe4021c41b0f11 0x22bc2ee802d00b3 0x45408980dd0baa 0x106c1ed83fe805b))) (q (q (w 0x171c0168023010f 0x174c2ea88af0bb2 0x1400180010b96 0x3b424c80dd0022) (w 0x144403981150226 0x1bc08940118886 0x1be2e480eb005b 0x68c0d680f90bbd)) (q (w 0xb7418781fa811b 0x24404680588123 0x22bc08a806f0012 0x1c0202cc1530baa) (w 0x1682037c2ed005a 0xadc14887050092 0x7540fd85e10426 0x10c01c806f0346)))))) (q (q (q (q (q (w 0x54c02c849901da 0x172c2ea88af022a 0x1bc2db85de8093 0x97a02cc5d3035e) (w 0xe41da84e30476 0x2362ea80ed00b2 0x10c01c81af0079 0x23c4211808d0932)) (q (w 0x174c2ea88af0092 0x110c00080110b96 0x16201ec1150a22 0x68c0d388f10846) (w 0x10e06e85cb00de 0x39c21380a109c5 0x12c30a854b0aaa 0x18f41fd836106ce))) (q (q (w 0x46c1f283e30836 0x10c01c8049876a 0x14442ec85d105a2 0x174c2ea88af022a) (w 0x177401e80110002 0x1ac19d83928023 0xf8c20d83fb0f52 0xed4021c3e5083e)) (q (w 0x17542ec85c70072 0x185202cc0e30ba6 0x181a037c4070812 0xd942ef842d005a) (w 0xfea016c5d306be 0x107c20d838f07b2 0x4424c8059005a 0x14442ee803d01ba)))) (q (q (q (w 0x174c2ea88af022a 0x21a008c0010b96 0xce402183e10136 0x23540358022805b) (w 0x44016841f07b6 0x17542e980010b96 0x62ec85c7115e 0x196a008c8d30071)) (q (w 0x2132016c5e10186 0x13c401c403d888a 0x16628180388087 0xe2035c4d711cd) (w 0x1ffc35a4087811e 0x207401c408d8daa 0x19042b4848e811f 0xcac26587e28123))) (q (q (w 0x23cc1ae83c1090a 0x24cc0ba8a1f114a 0x83204ac42d000a 0x1d7437587e30996) (w 0x50c193832b0386 0x7ac13e825708d2 0xac0b5842d1306 0xdc165402b835e)) (q (w 0x14a40f488e30e3e 0x204bc9b5074e 0x894005409b8186 0x1fcc1c840e78452) (w 0x3fe17d89b481f3 0x99a080c45f038d 0x94401c410789ae 0x57612a8038827b))))) (q (q (q (q (w 0xe20bfc4ed0071 0x10b401c418d89d6 0x69626b842a8327 0x9920d3c4e50071) (w 0x13ec01c41ad89ae 0x6c62808038835f 0xe20e7c4d7077d 0x135c13141d184b6)) (q (w 0x76626b843083ab 0xe20edc4690071 0x135c45441f58bd6 0x856372803883f7) (w 0xe2118c6f30071 0x1eec01c42419246 0x9464158038849b 0xe212ac71f0071))) (q (q (w 0x146c01c4257943e 0x98e26b885484b7 0xe2034c0690071 0x164401c406180c2) (w 0x99e465803884cb 0xe2134c7990071 0x1cbc01c426f8fb2 0xa4e26b86308523)) (q (w 0xe213cc2790071 0x135c15d42ab866e 0xad626b88288563 0xe215bc4d706e1) (w 0x7b401c42bb89fa 0xb0e1c0803883db 0xe216ec3ad0071 0x135c1f741eb83d6)))) (q (q (q (w 0xcce1e680388657 0xe20b3c1670071 0x12ac01c409f813e 0x40e26b8102866b) (w 0x11d219bc4d70879 0x5dc01c434189ae 0x24e049803882ef 0xe2055c0ab0071)) (q (w 0x33c01c425d84ba 0x5f626b817c819f 0xe2048c0910071 0xd1401c434d8716) (w 0x25604a8038868b 0xe2015c02b0071 0x110422d4039812e 0x19c204bc139136a))) (q (q (w 0x13440d041398df2 0x5cc14d824f0742 0x93c4dd81a0849f 0x224045808502e6) (w 0x35c00281910076 0xdc14d80a701aa 0x214053835a810b 0xb140ac851f020e)) (q (w 0x2261118318810b 0x16a045c46f0c05 0x35e00180790386 0x95a083c7af0419) (w 0x1fa0c8c26112d6 0x624326407f81de 0x48400041898cb2 0x196c251864c8343))))))) (q (q (q (q (q (q (w 0x3843c4424f8cb2 0xa6e0da82b684af 0x5ac1148077041d 0x48609085cc8453) (w 0xdc1ef80fd0255 0x48c2d586550772 0x454090811b0bda 0x2104082887881fb)) (q (w 0xd6018803510d6 0x195407387df10f1 0x4ac1be80da8257 0x1dc1ef886b06e6) (w 0x3f408a8035006e 0xd408d85ec806b 0x48c2d540358242 0x1ebc1c64035806a))) (q (q (w 0xc5c10f87bc81b7 0x18ac30185c30096 0xff41f386850d8a 0x4861f3801281fb) (w 0x79c28f82a503e1 0x10841cb84d5008e 0x11f40a681450296 0x6403385308257)) (q (w 0x18120f3c213044e 0xc1c0cc41f18752 0x52c180806a856f 0x280401b844a869f) (w 0xd4618381df07fa 0xd6e25a822f0215 0x1d6c11380370a21 0xd441ad83fd067a)))) (q (q (q (w 0x89c41d4351896a 0x4aa1adc1450c76 0xd440a683b9096a 0xadc095c82d080a) (w 0x4861468120856f 0x1a5c232849d0025 0xbe20f8c28d03e2 0x86410f82a708ba)) (q (w 0x7c440f85c30e92 0x18ac36a86cf0a1a 0x241c00c81210d8a 0xd440e6814d051a) (w 0xadc04f812b01ea 0x1dea07ac307096a 0x27c0a6850d128e 0xc1c25a852d080a))) (q (q (w 0x27e15b835101ea 0x1d7c2e185670d2d 0x27c1ab8213045e 0x10140958351029a) (w 0x27e25a83070a5a 0x22e21083e70115 0x3d62f987650cc5 0x4862fe87650cdd)) (q (w 0x16642c78243078d 0xa9c15485510a76 0xc54177810a8257 0x19a4305812b0892) (w 0xd4425a81cd097a 0x56c10b804483e3 0x5140da8026808b 0x56c1e48044842f))))) (q (q (q (q (w 0xc6422482170032 0x1160e6828d097a 0x114095828f0791 0x13cc26f8131047e) (w 0x12f40f883010a52 0x1161a884b5039a 0x16f208fc11f0fed 0x12d4085837b03ce)) (q (w 0xc0429485050d22 0x12d40228425089e 0x1160ec811f0a1e 0x6641a781810565) (w 0x1cdc009410b896a 0x101434786ad0c7a 0x19b436483010a5a 0xa34085811f008a))) (q (q (w 0x1160ec8351096a 0x10542fd82f50ee9 0x1d84466812a8217 0x38409781a30d52) (w 0x1d943ba82d9055a 0xd440e684bd05ea 0x114085824503b2 0x10942fe40e1813e)) (q (w 0x13cc08f8330825f 0x4aa08fc4b50a52 0xc543b082ad025e 0x17e408f82ef03be) (w 0x91408580e10bce 0x73425e81d9008a 0x18ea022c09f06a2 0xc5418b81650426)))) (q (q (q (w 0x13cc406835a81c3 0x42e25a85290332 0x137c27987e70a4d 0x145208fc3970846) (w 0x18bc279812b855a 0x47c3b0801d0fce 0xb64267839708ca 0x7940ef86390eea)) (q (w 0x91408582ef06c6 0xd4425a828d05a2 0x1624296401d808a 0x11cc1b181a507f2) (w 0x42e25a814d06b6 0xbbc00e81810629 0x1140858199069e 0x27c1a884b5051a))) (q (q (w 0x10144a384d0803b 0x42e25a81ed008b 0x1084095846f01c1 0x119404f8351051a) (w 0x6fc2688397099e 0x18e412040e1896a 0x1bc4130411f896a 0x105c21780cf0586)) (q (w 0x6bc08f83830126 0xa34070863b03da 0x7404f84b50296 0x24e1a8881705a2) (w 0x19d40f287e90255 0x33e25a87770a5a 0x60409584490fd1 0x15ba070c28d0cea)))))) (q (q (q (q (q (w 0x14a41e98417102e 0xd4425a80e10602 0x24e04980cf013e 0x42a067c0fd0025) (w 0x12d4049824103ca 0x112049c01d06a2 0x201425a852703ca 0x1161a8809309e6)) (q (w 0x84c1b681cd019d 0xe0c268822f051a 0x14b429483d3082e 0x1141778241013e) (w 0x284a022c01d096a 0x50c0a3817911d6 0x27e01b80008127 0xda205ec0bd01a9))) (q (q (w 0xc9c10a40cf86ea 0x22dc09185ac81c3 0x1241ff40fd8a9e 0x1984333841b076a) (w 0x83c03a80da8093 0x157c00580e7041a 0x147c03b89670616 0x2f43da4075806e)) (q (w 0x147401b80770252 0x42e1a48420817b 0x17dc2da81190acd 0x102c12b41198d12) (w 0x17142eb85cf023f 0x19a402483188257 0xc2c06d820c8093 0x16b403b859d0526)))) (q (q (q (w 0x17bc02482130446 0x74338839b00fa 0x19ac00f844711b6 0x192401b86630cce) (w 0x36e164827a8093 0x8da097c2c7046d 0x36c0978049058a 0x1262e7801f054a)) (q (w 0xc2c1498225020d 0x2b206dc03700ee 0x11cc1ab87ad034a 0x1784321804a815b) (w 0xbc410981b3015a 0x176418a831905de 0x176c2eb85d10b8e 0x12e00f82a50002))) (q (q (w 0x138445b82d30311 0x14b4279849f0962 0x41e1da82ef0a56 0x10141cd830f0841) (w 0xa740bd412f820e 0x4bc32888bb1392 0x54c2118352825f 0x41c45d84f50772)) (q (w 0x4bc358865b0272 0x41e177871d003e 0xc6406d81230b7d 0x3f401a412f8272) (w 0x14b427984050af2 0x1314232849f0a32 0x1c7406d8411098e 0x6e40d240fd803e))))) (q (q (q (q (w 0x4c6107820b142e 0x19443d588690bd9 0x3f409881531176 0xdc46e8107025e) (w 0x15e207ec2ef0e3a 0x1c7409788bb006a 0xabc0d2410785de 0x54c108845b009e)) (q (w 0x14b428b8405020e 0x84c01b81e90a52 0xa9416280fd008e 0xbbc38e82c9058e) (w 0x2c03b8238809f 0xbbc38e80fd009e 0xb1c1628037054a 0x84c189404f8592))) (q (q (w 0x22ec4f182d881fb 0xd418a4107848a 0xa9402780fd020e 0x123a027c2c5006e) (w 0x2b64c280ad06c6 0x89c24789b50651 0xb1c164804f015a 0x12e024804b006e)) (q (w 0x34a007c109001d 0x1f542c48355024a 0x252426581a508b2 0x9fc1be82830a8e) (w 0xa94113822d001e 0x3e0ca8213006e 0x1e2416a81010e31 0x4a403b83130aca)))) (q (q (q (w 0xaf41be847f080a 0x13e1098037054a 0x25c50181e500d5 0x13c16681730e2e) (w 0x3e01b8195001e 0xb040b9813111b9 0x24fc24a806a809f 0x13c166890f112a)) (q (w 0x160409b404f8e3a 0x494107804d00f6 0xc240c7819b112a 0x1ae01b874d059a) (w 0x5cc38b8131012d 0x13c03582c101a7 0x125408b404f806e 0xf3c0e7406b8416))) (q (q (w 0x125424487d481fb 0x444074820d0b12 0x1ac0ba8093015e 0x52c0a380371252) (w 0x72c088820c80d7 0x2601b8009015e 0x24e088866513d5 0x49408c87bf0241)) (q (w 0x8243db8113022a 0x40601b801f0396 0x101408088eb0419 0x2401b814b0126) (w 0x3f4035835712f6 0xa0c13b85470502 0x53c15e827f06fa 0xdc007804f0296)))))))) (q (q (q (q (q (q (w 0x12c4af801f054a 0x1dc3da40098092 0x1e2c00f400f806e 0x153404485b08093) (w 0x74349868d01b6 0x12c05c80f48097 0x27f416282c70c9a 0xa9400485d30092)) (q (w 0x22540e081a48013 0x1cd2024c195121e 0xc0413182eb0222 0x1e2a025c9d9036a) (w 0xdc024804b058e 0x12e00486870ba6 0x1f542d384cb1265 0x5f41be85470b12))) (q (q (w 0x1d3c077827f0296 0x3b447a81c1034a 0x13e01b82c70e9e 0x1ae38b82e50e69) (w 0x1ac482829b0015 0xdc02480ed0222 0x24143a2406b809e 0x1ac01b804905d6)) (q (w 0x26d4194800c8113 0x1240d6808905fe 0xbac176804f006e 0x79404b408980d6) (w 0xbac04481730e26 0x13c01b804905da 0xca4264406b80d6 0x13c03581b5136a)))) (q (q (q (w 0x42a027c0370092 0xa0c0c3895f0fae 0x1bd451285e080d7 0x243c02481a50b96) (w 0x1202044c2a5032a 0x6940e281bd12fe 0x24e32081a906c6 0xc542108a030f35)) (q (w 0x17841cd86f50032 0xb2c4e782cf0126 0x13c000806b0112 0x2615280090096) (w 0x11e4427833d0c39 0x257c4b484050b8a 0xe6c2ed842100fa 0xc040cc404b8bc2))) (q (q (w 0x4004804b0126 0x273a025c5d70ba6 0x13e4b4855f08f6 0x12e004804b12be) (w 0x1d0409480750179 0x16d411184c680d7 0xa6c0aa40758d62 0xa7c46e40898a0e)) (q (w 0x84c202823b0a0e 0x224263842109c2 0x104403a83b509e6 0x20e4035801308ca) (w 0x1d04455851d0a3e 0xa2044c0370f8a 0x352014c18b034a 0xf414489cd021a))))) (q (q (q (q (w 0xf5445a40938296 0xbf4295825f0516 0x2f607881fa812f 0x50c0ba80f71265) (w 0x24c294809704a6 0xa445580bd05fa 0x23b2049c1a5006e 0x16002800702ea)) (q (w 0x23bc15a80a701a1 0x22041ac8111021e 0x6ac0da82271402 0xca4049800511e2) (w 0xdc01488ab034a 0x22b40ba86ec800f 0x37c43b811101de 0xa4003821d0382))) (q (q (w 0x1e01b88ab017a 0x12140ba86ed0349 0x65c11c409380f6 0x82c03b810f03ca) (w 0x25e01b81c10dda 0x6ac3b8810f01a9 0xbb4053809702d6 0x4ec077889710ee)) (q (w 0xdc4c181c1125e 0x29e3a28896812f 0x36e07780370412 0x36c3b8807f0015) (w 0x45c0b5813501de 0x24c04b81a50652 0x22ac05e8089000e 0x24ac09a4007806e)))) (q (q (q (w 0x1fe08a8037017a 0x120c1fe803f112d 0x1fc03b8209108a 0xca401b816b02ea) (w 0xb8c05d403f834a 0x44c02380d101da 0x83c1088839004a 0x285c08b846311e2)) (q (w 0x22ac0d28329007e 0x960038115006e 0x94376807b012d 0xfe01b88ab017a) (w 0x5d409a80ef014d 0x260c0e0803f02d6 0xdc45580bd004a 0x280403883fc804b))) (q (q (w 0xfe10e81c101be 0xad443b891d05d5 0x1c650083fd01da 0xa2c12984830225) (w 0x3b427b80b705f6 0x149203fc115006e 0x1dc116892b1266 0x6d4264807f07fa)) (q (w 0xfc0d2832900e2 0x1c08a80250052 0x12c01b88ab017a 0x119403a40078012) (w 0xf9c35a851f0f8a 0x1ad2012c5b5073a 0x1c00f83e700d6 0x33400480371156)))))) (q (q (q (q (w 0x7c0048689004a 0x17ca012c0cd000e 0x12ca014c66307ea 0x22da01fc40b10d2) (w 0x17b430180718ff6 0xa41f3803f0bde 0x2401b88ab0346 0x1c00f8025076a)) (q (w 0x1bda014c125019a 0xa9c15483110f8a 0xc5c210808b07ca 0xfe223875f0632) (w 0x7c2f385ed08ae 0x12cc331407f8426 0x22ac03f840b04ae 0x334003801f0012))) (q (q (w 0x8340928115004a 0xa601b810f0052 0xc2c0ba80b50269 0x22601480370422) (w 0x75413e8a1908fd 0x2bc0eb81ce8127 0x4ec47840978162 0x29e03d8079040e)) (q (w 0x24c01480970226 0x2400380371156 0x4440444093819a 0x47c03f40898126) (w 0x2401b88ab003e 0xff401280cd000e 0xdc45980a680ff 0x44c1f384868127)))) (q (q (q (w 0x224049821102ea 0x7c004803700fe 0x1fe01480cd000e 0x19243058213007d) (w 0x16b40918663073a 0x48c2b38662807f 0x7a40d540898b5a 0x101402f81050a5a)) (q (w 0x5d409a80eb0112 0x24c10887730616 0x7c03f866b007e 0x1c00480371156) (w 0x69201fc029019a 0x17e45688f10386 0x36405b8033008d 0x294079805f01aa))) (w 0x1440e5898301aa 0x33400380090226 0x77401b82050406 0x19c029007e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10200817688),(2,72846304054463144421294215),(3,127006143307800),(4,127006009090072),(5,8412526041763293757582),(6,1026919682631073939),(7,10336018577),(8,1121525514999611506),(9,1491030),(10,14832787611),(12,1425454),(14,132502761922615),(15,1523798),(16,96768768417927),(17,2089335804690251615226250368565254),(18,127003861606490),(19,8486322025807343861928),(20,1040420034877456499),(21,5030619483952530601935874364063858),(22,8855256894083166822423),(23,132506923532469),(25,1040428830970478707),(26,12214255649),(27,1425561),(28,616567892414779951941514756210),(30,134702188298408),(33,124258908258418),(34,16174653495),(35,1026919682966642856),(36,8523238036900702134387),(37,1040434328461271064),(38,96768768655499),(39,9187518981387893014552),(41,129207784136843),(42,16712081486),(43,1085496718115225780),(44,16443154546),(45,8486322025257252274310),(46,1044935180383617111),(48,1026919682631073906),(50,463914747386011655),(52,124257498996850),(53,1121497474500075665),(55,14315123812294747291714),(56,75262421190793782006079543),(58,1080943082386178128),(62,6107562013),(65,43433863618577),(66,75262495284063235386581107),(67,9003029023752843591794),(69,1116978475333976096),(70,9150638968848809320462),(71,842266599142613106),(72,75264524642111066337509490),(74,71032915135891115821031538),(76,86321931624587),(77,684594975807381527),(79,11677212696),(81,33853797215871243223842873),(83,1040428832446890127),(84,9187564020133751349421),(85,124257364795506),(86,75264524642084675910959219),(92,10469621793),(94,842273197621600371),(95,1085469777194246313),(96,1121528264315601077),(101,72846414644858892733243561),(103,17614299415394551720453234350447181890),(105,69822218401820514230534259),(107,1058472368484507787),(111,129204697268392),(112,1058473471284781170),(115,8412526042863006523534),(124,16617195862012337943009117697522941966),(125,98967590600794),(127,8375673092609590755485),(129,8634112118189758013490),(133,131951596634144),(139,9150666051479267565734),(142,1058470169796796585),(149,6862891440532424941592),(153,128648968003619),(154,91819019944070),(155,94018043199622),(157,124804368777350),(158,100617462112370),(159,92918531571846),(160,95117554827398),(168,194621209362531),(171,1085470876840091821),(172,16711606453),(174,102816485367922),(176,10846928735012546469894),(177,10847144907794660253702),(179,8670811988390866919538),(182,126454038577239),(183,102816619602077),(187,16711909490),(191,134155586650226),(194,891353100192596835057327996998),(197,1085496718316134569),(198,134155586912370),(200,38883691855559650948938427527842644082),(201,129208120270962),(206,9150666051479267647654),(207,128102769434758),(208,1245217),(210,15705333875),(211,134705409581170),(213,1026919682631073959),(215,16712114290),(216,16443416690),(217,50033081294880),(219,8633913992245639692430),(221,1026923531659968651),(227,517946396431958042),(228,1099010266178748593),(232,102816619585650),(233,110016382137542807137108011),(236,15436898419),(237,134155586928754),(240,9150287701272752218144),(241,5030634339232965133009376467329192),(245,8671010145125203771506),(246,136903963025522),(247,1040455770481967273),(250,136901480063090),(252,16107372656),(254,16644964464),(255,15704358979),(256,15704719466),(270,132506923163821),(271,30239321489425),(272,1085496717980688559),(276,127005338443921),(280,846779546565165170),(281,12550750365),(282,131953275027600),(283,16644522042),(286,12483493946),(288,136905036890226),(291,10470227996),(292,548886),(293,14352080331592878678034),(294,1121511768487010418),(295,8855491097755055079478),(296,124257364779122),(298,16711614578),(300,10201284695),(301,1121525515335155826),(302,100616455217266),(303,12550815901),(306,68915708536074926610923634),(307,1121525511442636914),(308,842273747041992818),(309,833266547921461338),(311,136904365981810),(312,921134383591095369135311978578),(314,62129386938416),(316,115461405974642),(322,103915996840089),(323,8892357563211104788655),(328,16712007794),(334,3288653839),(341,134155587002482),(344,1053968764360048690),(348,9187564032779745624237),(349,1121520566325100658),(365,71032878224385271357874344),(366,1121525514999603314),(368,83572548100112),(372,7584006173),(379,4243215057748434214934),(389,86321931640974),(390,1053968762011246606),(401,14794739153262386675778),(404,15504023778),(405,63779392569394),(406,1117025214175879373),(407,71032878224387470448255144),(409,16711491698),(410,1017914133247574130),(411,942181),(415,98531217821736868208263240),(416,837770147750010995),(417,1121523862779265176),(418,100617461899378),(419,10201473105),(420,16107372625),(421,10738679823),(422,136901345615986),(425,127008761258150),(427,1085496718114914480),(428,8892123369431062618246),(439,8892172917275381571719),(443,16711606441),(445,1121528812594897041),(447,1062978719508152458),(451,1121528812326477993),(452,465517444485211665817465389194),(463,62129386938385),(464,130304208887976),(465,100617461899411),(466,1026923531458699403),(467,124807254859944),(472,2028466291749516060052333485178886),(476,125359158263965),(477,1085492868750647441),(478,9186996507748172447766),(481,824185123242246158),(482,34155844162791870029905949),(485,522480784801194034),(488,66495163239816956612108314),(491,83568923975735),(510,10470162465),(519,8412557571358933221529),(520,16107307089),(532,194621209395299),(535,15705358563),(537,3948067152569081397327),(541,136351522848936),(560,1085494517078286505),(566,132506923581661),(568,68915671633582329186009230),(575,131953543487632),(577,96217066496033),(583,75264524642111064458494120),(584,9187577528178417647654),(587,704545),(590,3837386685927263756335),(594,70730536107031019956355210),(595,1085494517749383337),(598,132498466873425),(604,7718191139),(605,87971266175111),(609,100617059377294),(627,16711590041),(636,4243233078744281964594),(644,828762943663128646),(648,10201727009),(663,4243233078744281899050),(670,140212951860149181358312424294993061101578),(673,3186959),(676,3350807),(678,9664315425),(679,9664413729),(681,128652524994593),(682,3187043),(683,56826413437437686706446470),(684,3186983),(685,3350823),(688,98967590600790),(689,128653061865505),(690,16643735639),(691,50582836740113),(693,3187015),(694,14647165200672710262850),(696,14942313105852063088706),(697,15052993570294320398402),(701,136128068501605072126751667837006543773702),(703,16106864721),(708,14832705692),(709,72846414752945283790135462),(715,1053922586415644778),(718,1040428282691068039),(722,8855491047726470709262),(723,842269349062525062),(724,842269348994678816),(731,770174366729855055),(774,837749804301860922),(776,80273610948686),(778,14315123807345938333762),(788,1099008064873668765),(791,16376365229),(798,481935743771099215),(799,136905573720217),(800,1121528813870252205),(861,517963990765748250),(867,16711909557),(879,72846451628415734097707150),(880,62127709175878),(881,1117024657036886086),(883,9187505471138766872729),(890,62126165450784),(893,136905372786857),(902,16375980203),(905,1040432131049119914),(908,16644489270),(909,136901480038553),(915,102814740168794),(930,1026924631440031898),(932,30789479956497),(935,102816753819802),(939,463924642386993199),(943,66524144861216),(949,517967838720778295),(953,96218677321870),(955,132505916629165),(963,851282596235452572),(964,517964540790104090),(967,117570471157442691406618630),(977,16712106153),(980,2028466290842674116885172300431366),(986,84672664182926),(987,84672664182923),(992,127005875314841),(994,136905372786872),(1003,136905574195431),(1011,14831714336),(1014,508963388580814922),(1015,1121528814205984976),(1016,3691380761),(1022,468430992672743503),(1023,481935193277063182),(1040,98414009008210),(1046,132505916514461),(1050,13282196222757367775281),(1060,129207381868717),(1061,136903963148469),(1063,129207381745837),(1065,828754151395762311),(1071,129207381631133),(1072,136904701305001),(1077,819741454247182390),(1079,1058448728716075162),(1082,14905419600110645796898),(1088,1085463729074946190),(1090,1085463728604979342),(1093,129207784259722),(1098,1040428282691272873),(1107,8633913992245169840270),(1109,127005942538415),(1110,788210208669253766),(1113,828750302903738515),(1134,8412526042313250930856),(1140,100617260753031),(1142,1085463729074913426),(1144,127008760971398),(1147,100617462104217),(1153,6862977020473640075402),(1155,1117025214175502509),(1156,129207784399021),(1157,129207784300717),(1158,1026937276696207517),(1160,101717107974310),(1161,837755298839748666),(1163,8486335539904828006570),(1164,481935193277063238),(1172,1099010266178748588),(1173,102815075819662),(1175,1058470169796796554),(1180,1085496717980590253),(1181,130303873360038),(1188,134156593750204),(1195,517972787932479526),(1197,828762946549137542),(1198,1245305),(1199,2031768),(1200,1245262),(1201,128653061865559),(1203,128104850071694),(1204,15570763928),(1222,9150666051479267508390),(1224,96768768606347),(1233,481939042305957930),(1242,124806650757288),(1246,68915671624569631903293594),(1253,1121521114201645228),(1255,810742502202212376),(1257,100617059377305),(1260,98967590600782),(1267,9187582063123052830896),(1275,2040037),(1278,1121498023584800846),(1279,842274297670393994),(1280,132502896590993),(1290,1058470169058599051),(1296,14027382918),(1306,96768768688143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075695 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x67a01fc43f0651 0xa401980d90042 0xdc455806b0a3e 0x782010c0cd0012) (w 0x264409b80b107fa 0xdc014803301aa 0x1c00f80250012 0x362010c021019a)) (q (w 0x83c01981290062 0x2401b807b02ea 0x860108029819a 0x35402880a5026d) (w 0x8409480770f6a 0x33400480370052 0xa60e3860c8043 0xc603d81750421))) (q (q (w 0x14618580eb0269 0x244c20583d10bd9 0x3740288789080a 0x84410680330f6a) (w 0x7c01280091156 0x8401880cd000e 0x2dc1c44025806e 0x502028c14b050a)) (q (w 0x1e402888dd0162 0x1dc08780d50222 0x21240d24051806e 0xdac22c80b3001a) (w 0xc942c48355026a 0x14406c819f0076 0xcc44a820b01aa 0x9403c8077021e)))) (q (q (q (w 0xdc00480210062 0x42a006c03f019a 0x4c12c82470816 0x11cc37d805c8043) (w 0x84012c01312be 0xfa402540338a22 0xce00680328077 0x21843e282bf0159)) (q (w 0x119415289688097 0xb84111839f0632 0x1760fc896100a3 0x12e288895f0096) (w 0x17e0b989111155 0xce019800d0095 0x16cc343840b0acd 0x144401985f50d32))) (q (q (w 0x1240694033801a 0x8641e140499156 0x5bc024863700ce 0x144400f85b30d0e) (w 0x340258033001a 0x1444012805c8067 0x96019800d0026 0x17542d980830d0d)) (q (w 0xa943a44033801a 0xcc4af82e10f8a 0x3428881f3046a 0xa0c2474033804a) (w 0x8ac11387c50fae 0x12e28880508093 0xa840f280310aad 0x21840b98239008e))))) (q (q (q (q (w 0x7e40258013003e 0x257c4b0804908fe 0x64012800d007e 0x49c01040258066) (w 0x6840104033822a 0x126006895e8043 0x12e09d84950061 0x222c10183530771)) (q (w 0x141c42585290096 0x3ac07480490182 0xcc0898021060a 0x1dc01f80e7001a) (w 0x21aa019c025045a 0x37407680e90052 0x68c09381131322 0xd0a014c077041a))) (q (q (w 0xa4010895f08e6 0x8a400680330b3a 0xfa42e64021804a 0xa9403883d6804b) (w 0x3411e8013004a 0x26c37a802c8053 0x8f41228029052a 0x4c01080250032)) (q (w 0x4c006803b001a 0x11cc37d83428043 0x344af800d0042 0x1f1415f848e8043) (w 0x961cb83490c82 0xcfc1fb836504e1 0x15542b580250842 0x218419186150b32)))) (q (q (q (w 0x111c0d983f107da 0x1a6c33c850f007e 0x213a012c687092e 0x15840de84b106fe) (w 0xa600f81590376 0x844af80250d31 0x13a010c3e9001a 0x147423c8505121a)) (q (w 0x1754095895f12d2 0xfc0108009000e 0xd943084007801a 0x3bc39386bb0b2e) (w 0x27dc21d400981ba 0x360a68149029e 0x92a010c4b10935 0x284037826d05ae))) (q (q (w 0x100c1fd82970532 0x10140bb40258926 0xce00683b8805b 0x26f201dc00d11b9) (w 0x343a2403f801a 0x12e00680608093 0x992027c00d08e1 0x3436f4051801a)) (q (w 0x18600686e680bb 0x2a033c00d0775 0x341d2400b801a 0x11e006804680ff) (w 0x103a041c00d0355 0x341434089801a 0x15e00680568127 0x24204bc00d06ad)))))) (q (q (q (q (q (w 0x340024091801a 0x360068028800b 0xe52014c0f90725 0xc6c24981a3146a) (w 0x1a1204dc321063a 0x20424f875f0fde 0xe541c781ff072e 0x16bc245831d0636)) (q (w 0x20604d8213045a 0x7dc01b87f10ba1 0xc7418d8493072a 0x19dc04080190642) (w 0xc7c190876a8103 0xb741f386848137 0x19fc0c9867900ae 0x172040c0070102))) (q (q (w 0xf9c342834d070e 0x174031839480bb 0xe3a02ec31b063a 0x30c2e8805d072e) (w 0xc6c33c86770492 0x26e04d805d863a 0x76404d82210cc1 0x18ca02ec08100ba)) (q (w 0xc8418d805d0eae 0x123202ec0810cfa 0xc6c226838f095a 0x20433e8321063a) (w 0x17633b805d0cfe 0x19dc18e831b0dc1 0x263202ec05d0d02 0x94448481ef0106)))) (q (q (q (w 0x2060c981c104b6 0x83a041c42f04dd 0x18fc2e8409b8456 0x6bc02e864b07d2) (w 0x28633c83e70d0a 0x1a142e888210e35 0xc7c19083e707d2 0x28433c805d0c96)) (q (w 0xf601e871a80bb 0x14204dc16b0135 0x51416d40a181fe 0x22b40e18190814b) (w 0x1dcc18581690b4e 0x2b60a28147041e 0x944484811d0095 0x2c6236802e815f))) (q (q (w 0x1ba042c0850541 0x100c3ff83bd0f1e 0x195c35b861b0d9e 0x2464219833b07ba) (w 0xf9c31e83650832 0x2ce02e83b507ca 0x6e4336806100e1 0x1b3c06b888b125e)) (q (w 0x1c0ec85dd0d92 0x10641c740718026 0x12e43d440b587f6 0x3140638337016a) (w 0xf9c038833907c2 0xed41f183e907ca 0x1c600980070166 0xe74032809d0191))))) (q (q (q (q (w 0x13cc2d585490796 0x6cc28e806b0ae6 0x222c1f081b900c2 0x195c32c833901ae) (w 0x194c01a87190b9a 0x1c0ec80b300e2 0xf8c1f483e5076a 0x58201ac05d0026)) (q (w 0x11ac096801b0af6 0x10a42268453030a 0x15c42ad85870b1a 0xd841b283390ae6) (w 0x10dc226406180ba 0xf8405a80610872 0xce41f183e507ce 0x18601a801303e6))) (q (q (w 0x84420880630051 0xcbc0238227044a 0x146428f8283136a 0x10e42328153025a) (w 0x111c211844d08a6 0xccc00880130672 0xea008c4470106 0x24c269896703c6)) (q (w 0x1b8c1cb827d00c6 0x10cc021818d072a 0x111c36a842f06ca 0x14f2014c0130672) (w 0x9cc17980e50306 0xb6416f82950532 0x222c11b823b0346 0xee02e80af0086)))) (q (q (q (w 0x6cc051829d0631 0x1ea401186e1072a 0x108c226845302be 0x18ac01480d70076) (w 0xf6c008865f0d8a 0xce403083af076e 0xf8c1f283e7088e 0x4602e80350026)) (q (w 0x5fc0ed802b01c1 0x23c40b581eb00b2 0x8e0c980af012a 0x1b4012821f02c5) (w 0x150c2ac804102a2 0xcec1ee808d0aaa 0x100c20d841900de 0x1b141f2863d016a))) (q (q (w 0x1741f386d506ca 0x28040a885b6804b 0xe742b885c30b0e 0xf6448c86e30732) (w 0x8c36a8365004a 0x7cc32f86cf0d8a 0x4c1f183e507ce 0x8e02e8011006a)) (q (w 0xec41528017052d 0x10440fc804100d6 0xe6420c80910802 0x1b841c78395072e) (w 0xf641ed833307ca 0x24436840178026 0xca012c3970736 0x17f4148817708f2))))))) (q (q (q (q (q (q (w 0xd94012c02500fa 0x1af400b824e8053 0x1b841c783970122 0xf6419981330052) (w 0xb431e40178026 0xccc00b80250053 0xae200bc0350046 0x1b841cb86cb044e)) (q (w 0xebc1ec82bb1232 0xd341b2804b0052 0x5c2ee86c9085e 0xccc008801307d2) (w 0x90200bc0350046 0xcbc012c1e503d2 0x96c2ee834d0096 0x440118333002e))) (q (q (w 0x4600983e9006a 0x5b200bc21b04e9 0x5c0fc8473093a 0xfa42e6895f08ca) (w 0x6cc2b840178026 0xf2c11f831910ea 0xd0c27982a50666 0x171c00b85190a3e)) (q (w 0xf8c04f85cd0bb2 0xdc4af83e507d2 0x17400980110032 0x5e05e892e8023) (w 0x91421286630d22 0x764347832b09ba 0x4c32683b5000e 0x146427982910047)))) (q (q (q (w 0x11e42174029806e 0xf142f982670066 0xaac34980390cc6 0x1a2c28b8177008a) (w 0xccc4ec864d0c1e 0xd34014825500ba 0x7940e4402b8d2e 0x74386890b122e)) (q (w 0x145c4fe800703b2 0x1a5c4b080370c9a 0x8a016c01307ce 0xac016851d09e6) (w 0xdc1f386970052 0x46009801112c2 0xe7421280cf0841 0x11942a785b5089a))) (q (q (w 0xce4354851f00d6 0x1a2400386ad0026 0x13c0db402380ba 0x1abc031895702a6) (w 0x74485857f061a 0x1ab40ec84e701f6 0xce401182c90d12 0x1a2400980070d5a)) (q (w 0x29200ec0370ca2 0x6da011c25b004a 0xe403a845500ee 0x1194155857f085e) (w 0xa440bb81af008a 0xccc07d86510046 0x175c01b801d069a 0xf941f483e30d6a))))) (q (q (q (q (w 0x46009801107ce 0x1ffa00ec16d0d3d 0x7420c81250696 0x1aec06e840b0bf6) (w 0xd9434f83b50c7a 0x8e364868f0d5a 0x960ec80b100ad 0x268a014c17304b9)) (q (w 0x15b2015c36503a6 0x1742b8402d80ba 0xa8c09e800a8067 0x5c448184c30682) (w 0x1dc2d840038006 0x7740f282ea8017 0x1c4c1808786806b 0x24ec38686290a52))) (q (q (w 0x15fc1c9403b82e6 0x65402340418b4a 0x1eda021c20f0422 0x1dc01b404781da) (w 0x12ec02385971256 0x3a42cb404781da 0x42007c00f01d6 0x3c03980370006)) (q (w 0x154c08d85fd008e 0x1082001c1150ac6 0x3e1a384050342 0x109426288350981) (w 0x258c296849f09ba 0xcc42f83070b1a 0x108420584090b8a 0x17644ae85d7076a)))) (q (q (q (w 0xd1c2ea83e507c6 0x4279895f035e 0x43f3400f801e 0x14141bd82e1073a) (w 0xce4af80550baa 0x1ddc3c389e70151 0x1734019852d105a 0x3c0fc8045096a)) (q (w 0x42007c95f0a0e 0x3c4e7895f06ee 0xbda007c95f0a0e 0x1ea419c84510036) (w 0x38c00385d3003a 0xf941f185c70bb2 0xbaa00dc5d50f12 0x1243a785290742))) (q (q (w 0x3741fd801b047a 0x11943d1851d0f12 0xed44af800f0a32 0x273a00dc5d50bae) (w 0xce3d186c70c5e 0x3c01984050035 0x1bd400c401b92be 0x1f5c23c803b03f2)) (q (w 0x272c15f82a50a32 0x1474019801b0556 0x6000895f001e 0x174c00087fd0039) (w 0x108c28c84650baa 0x3c019801b0556 0x8c2000c01112be 0x932007c2bf0742)))))) (q (q (q (q (q (w 0x3c01c874f002a 0x3e15583a70a52 0xac11982e9048d 0x109429785930346) (w 0x6cc00e8201005a 0x257c3438007001a 0x7c00983ed07e2 0x41f486990d36)) (q (w 0x41f4801306ee 0x3a006c1a112be 0x7b4007c255035e 0x7c1bb81f50ac2) (w 0x257c00083e90026 0x3c0bb4001801a 0xa419a81ea801b 0x64c08b818b0326))) (q (q (w 0xbfc028400f82e6 0x22400f40158142 0x92009c0130002 0x22400b4019800e) (w 0x8e200bc001006e 0x274c50a80530f6e 0x4dc445401b8002 0x274c06f83a30036)) (q (w 0x76448583410002 0x6e0008037000e 0x5a00cc0190022 0x76400c80179212) (w 0x274c0004019800e 0x23dc11d84f8803b 0x7c1f3843b0daa 0x960008037003a)))) (q (q (q (w 0x74012803d0c7d 0x1422012c001006e 0x1abc1358339084a 0x400f80250d12) (w 0x44838036804b 0xce427984908057 0x8ec0a982b10206 0xac162871b0542)) (q (w 0x400f8023004a 0xda012c0070032 0x55a015c0010112 0x401b802b0602) (w 0xb616289fe8057 0x96008802b0049 0x1fb2015c22b0195 0x159434b86d506ca))) (q (q (w 0x1c6a019c3e703fa 0x401982c5010a 0x16a201cc01f0046 0x2240da89ff054a) (w 0xb4019403b8002 0xea016c001006e 0xe4044814b00fe 0x1c0128001006e)) (q (w 0x256a00cc0110032 0xe8c241811300a6 0xd0449c80df057a 0x45400381d90036) (w 0x401b89d30032 0x5e00381d9002e 0x153a00dc22d0b15 0xa8c00d823b09f2))))) (q (q (q (q (w 0x255c226815308ca 0x10940008497006e 0x6400180070046 0xc2c09a88848037) (w 0x2e42a6800b0132 0x125c00d83390246 0xd0400380230032 0x44a005c001006e)) (q (w 0x255c0318153114e 0x184200dc3390082 0x153404c80770616 0xd04005801b0172) (w 0xc24b8115006e 0x1c01180010032 0xfc1fe4003802e 0x6d41b78a010012))) (q (q (w 0x2240a5807f005a 0xdc01189d30006 0x6424b80070002 0x12a001c011002e) (w 0x17c00e802911da 0x44003c00302e6 0x14aa004c001006e 0xc03480590556)) (q (w 0xdc02f80108017 0x29c02140178002 0xa40ce84a5009a 0xc00781731156) (w 0xdc00480170022 0xd1400040098002 0xf3c13c400f8006 0xbc4a4832d082e)))) (q (q (q (w 0x5e004800300b2 0x5c02c83051291 0x10bc00540178006 0x25a005c009002e) (w 0x87406f83090456 0x5e0058001006e 0xc00e89070095 0x19c1fe808a8033)) (q (w 0x6c4025802b072e 0x64043801f120e 0x5c2178001006e 0x5e00580030012) (w 0x1ec03c88b3027d 0x7411580bf015a 0xdc00189070096 0x2c00b8001024a))) (q (q (w 0x3c008400b8012 0xd7c0dc8020801f 0x1a5c36787ed0066 0x401b83e703fa) (w 0x12c0058009003e 0x401b800313a6 0x42004c011001e 0x240008255058a)) (q (w 0x43c06c40098006 0x89c500888106b2 0xb340258005036a 0xdc00380090006) (w 0x1ec51040058002 0x26c1158461094e 0xdc0078005800a 0x3bc04740078002)))))))) (q (q (q (w 0x12c0da80310282 0x2005c07f0006 0x104404540178f82 0x514114801307fa) (w 0xdc003800f0016 0x942003c0090002 0x3e0018147002a 0x160008005006d)) (q (w 0x97c18181a71251 0x5c08b80810006 0x14005814502d6 0xc00380ed001e) (w 0x160048001006e 0x1e00183330019 0x10ba002c009000a 0x2e00180ab02ce))) (q (q (w 0x704086828505cd 0x9440ae842f10de 0x4ea006c0030002 0x744474826901de) (w 0x842007c0030156 0x444086805b10a6 0x3c1668027006a 0xc000804b036a)) (q (w 0x42001c00d00fe 0x2400280030016 0x240038001006e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h44 h48 h55 h59 h61 h75 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2075695 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3958⟩,⟨Z362,(R u82 Z1328 82),Z2692,Z4095⟩,⟨Z718,(R u126 Z1535 126),(R u126 Z2997 126),Z718⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z3747,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1200 32),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z4008⟩,⟨(R u1 Z423 1),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2756,(R Z4119 u107 107)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 (R u1 Z1669 1) 34),(R (R Z3123 u108 108) u128 128),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1021,(R u48 Z2025 48),Z3868,Z1021⟩⟩,⟨⟨(R u1 Z205 1),Z1242,(R u98 (R u82 Z2583 82) 98),Z4029⟩,⟨Z520,Z1428,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4147⟩,⟨(R u82 Z902 82),(R (R (R Z1793 u97 97) u103 103) u107 107),Z3375,(R u82 Z902 82)⟩,⟨Z1064,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3915,Z1064⟩⟩,⟨⟨(R Z298 u66 66),Z1282,(R (R Z2645 u119 119) u123 123),Z4051⟩,⟨Z628,Z1478,(R (R (R Z2935 u59 59) u61 61) u185 185),Z628⟩,⟨Z938,Z1854,Z3559,Z938⟩,⟨(R u82 Z1108 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3936,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1167,(R u48 Z2331 48),Z3984⟩,⟨Z396,(R u82 Z1334 82),Z2699,(R (R Z4104 u103 103) u109 109)⟩,⟨Z722,(R Z1547 u96 96),Z3007,Z722⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z3774,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1214,Z2512,Z4012⟩,⟨(R u65 Z449 65),(R u32 Z1399 32),(R u126 Z2781 126),(R Z4125 u109 109)⟩,⟨(R u79 Z808 79),(R u98 Z1737 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u79 Z808 79)⟩,⟨Z1032,Z2056,Z3900,Z1032⟩⟩,⟨⟨(R u65 Z226 65),Z1259,Z2597,Z4034⟩,⟨(R Z533 u15 15),Z1440,Z2897,Z4153⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z3430,(R u82 Z909 82)⟩,⟨Z1072,(R u44 (R u34 Z2128 34) 44),Z3921,Z1072⟩⟩,⟨⟨Z316,Z1287,Z2653,Z4057⟩,⟨(R u79 Z645 79),(R (R Z1496 u95 95) u125 125),Z2958,(R u79 Z645 79)⟩,⟨Z949,Z1877,Z3632,Z949⟩,⟨(R u82 Z1115 82),(R u48 (R u44 Z2230 44) 48),Z3942,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1181 u95 95) u119 119),(R Z2354 u62 62),(R Z3994 u103 103)⟩,⟨Z401,Z1355,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4109 u103 103)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u32 Z1623 32),(R u44 Z3085 44),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u82 Z999 82),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3810,(R u82 Z999 82)⟩⟩,⟨⟨Z172,Z1227,(R Z2538 u97 97),Z4018⟩,⟨Z486,(R u32 Z1406 32),(R u126 Z2788 126),(R Z4129 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3317,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1043,Z2065,(R Z3906 u103 103),Z1043⟩⟩,⟨⟨(R u65 Z237 65),Z1265,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4040 u109 109)⟩,⟨(R Z612 u75 75),Z1447,(R (R Z2909 u119 119) u128 128),Z4158⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z3491,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3926,(R u18 Z1081 18)⟩⟩,⟨⟨Z329,(R u18 Z1297 18),Z2673,Z4061⟩,⟨(R u79 Z658 79),(R u32 Z1501 32),(R (R Z2964 u123 123) u125 125),(R u79 Z658 79)⟩,⟨Z960,(R u34 Z1910 34),Z3639,Z960⟩,⟨Z1126,(R u48 (R u44 Z2241 44) 48),Z3947,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1190 32),(R u48 (R u44 Z2446 44) 48),(R Z3998 u109 109)⟩,⟨Z405,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2748 u119 119) u125 125),(R (R Z4114 u107 107) u109 109)⟩,⟨(R u48 Z792 48),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u48 Z792 48)⟩,⟨(R u82 Z1009 82),(R u48 Z2013 48),Z3847,(R u82 Z1009 82)⟩⟩,⟨⟨Z187,(R Z1234 u96 96),(R u34 (R u18 Z2557 18) 34),(R Z4024 u109 109)⟩,⟨Z498,(R u32 Z1413 32),(R u126 Z2799 126),Z4143⟩,⟨(R u82 (R u65 Z864 65) 82),Z1763,Z3327,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1053,Z2083,Z3911,Z1053⟩⟩,⟨⟨Z275,Z1273,(R (R Z2641 u119 119) u123 123),Z4045⟩,⟨(R (R Z616 u75 75) u108 108),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2920,Z4163⟩,⟨Z934,(R u98 Z1838 98),Z3498,Z934⟩,⟨(R u18 Z1089 18),(R u44 Z2172 44),Z3932,(R u18 Z1089 18)⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1319 82),Z2681,(R Z4081 u107 107)⟩,⟨(R Z695 u142 142),(R Z1525 u62 62),(R Z2991 u62 62),(R Z695 u142 142)⟩,⟨Z964,(R u34 Z1922 34),Z3661,Z964⟩,⟨Z1135,Z2285,Z3953,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1156,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3959⟩,⟨(R Z378 u136 136),(R u82 Z1329 82),Z2693,Z4097⟩,⟨Z719,(R u126 Z1536 126),(R u126 Z2998 126),Z719⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3756,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1202 32),Z2488,Z4009⟩,⟨(R u1 Z424 1),(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2775 u62 62),(R Z4120 u107 107)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 (R Z1729 u2 2) 34),(R u126 Z3220 126),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1023,(R u48 Z2028 48),Z3895,Z1023⟩⟩,⟨⟨(R u1 Z207 1),Z1247,(R u98 (R u82 Z2586 82) 98),Z4030⟩,⟨Z522,Z1429,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4148⟩,⟨(R u82 Z903 82),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3382,(R u82 Z903 82)⟩,⟨Z1065,Z2117,Z3916,Z1065⟩⟩,⟨⟨Z300,Z1283,(R (R Z2646 u119 119) u123 123),(R Z4053 u103 103)⟩,⟨Z637,Z1481,(R (R (R Z2938 u59 59) u61 61) u185 185),Z637⟩,⟨Z940,Z1855,Z3586,Z940⟩,⟨(R u82 Z1109 82),(R u48 (R u44 Z2224 44) 48),Z3937,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1177 u95 95) u119 119),(R u48 Z2333 48),Z3985⟩,⟨Z397,Z1337,Z2700,(R Z4106 u103 103)⟩,⟨Z723,(R u32 Z1617 32),(R u126 Z3010 126),Z723⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3794,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2513,Z4013⟩,⟨(R u65 Z450 65),(R u32 Z1400 32),Z2782,(R Z4126 u109 109)⟩,⟨Z814,(R u98 Z1739 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z814⟩,⟨Z1037,(R (R Z2058 u103 103) u112 112),Z3901,Z1037⟩⟩,⟨⟨(R u65 Z231 65),Z1260,Z2598,Z4036⟩,⟨(R Z534 u15 15),(R Z1441 u96 96),Z2898,Z4154⟩,⟨(R u82 Z910 82),(R u44 (R u34 Z1810 34) 44),Z3449,(R u82 Z910 82)⟩,⟨Z1074,(R u44 (R u34 Z2131 34) 44),Z3922,Z1074⟩⟩,⟨⟨Z319,Z1288,Z2654,Z4058⟩,⟨(R u79 Z646 79),(R (R Z1497 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R u79 Z646 79)⟩,⟨Z950,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3633,Z950⟩,⟨(R u82 Z1119 82),(R u48 (R u44 Z2235 44) 48),Z3943,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1182,(R u126 Z2374 126),(R Z3995 u107 107)⟩,⟨Z402,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4110 u103 103)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u44 Z3091 44),(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,⟨(R u82 Z1000 82),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3813,(R u82 Z1000 82)⟩⟩,⟨⟨Z175,(R Z1229 u96 96),(R Z2539 u97 97),Z4020⟩,⟨Z488,(R u32 Z1407 32),(R u126 Z2793 126),(R Z4130 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z3318,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1046,Z2070,(R Z3907 u107 107),Z1046⟩⟩,⟨⟨(R u65 Z238 65),Z1267,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4042⟩,⟨(R (R Z613 u75 75) u108 108),Z1452,(R (R Z2910 u119 119) u128 128),Z4159⟩,⟨Z917,(R u98 Z1828 98),Z3493,Z917⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),(R Z3928 u103 103),(R u18 Z1083 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1299 18),Z2678,Z4062⟩,⟨(R Z669 u109 109),(R u32 Z1502 32),Z2965,(R Z669 u109 109)⟩,⟨Z961,(R u34 Z1911 34),Z3641,Z961⟩,⟨Z1129,(R u48 (R u44 Z2242 44) 48),(R Z3949 u103 103),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1191 32),(R u48 (R u44 Z2448 44) 48),Z4005⟩,⟨(R u1 Z417 1),Z1369,(R (R Z2750 u119 119) u125 125),(R Z4116 u107 107)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1010 82),(R u48 Z2019 48),Z3849,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R u34 (R u18 Z2560 18) 34),Z4026⟩,⟨Z501,Z1418,Z2802,Z4144⟩,⟨(R u82 (R u65 Z866 65) 82),Z1764,Z3328,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1057,Z2086,Z3912,Z1057⟩⟩,⟨⟨Z287,Z1274,(R (R Z2642 u119 119) u123 123),Z4046⟩,⟨(R Z617 u108 108),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2921,Z4165⟩,⟨Z935,(R u98 Z1841 98),Z3506,Z935⟩,⟨(R u18 Z1094 18),(R u44 Z2174 44),Z3933,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1322 82),Z2682,(R Z4083 u109 109)⟩,⟨Z703,Z1532,(R u126 Z2992 126),Z703⟩,⟨Z966,(R Z1929 u166 166),Z3697,Z966⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3955,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1158,Z2329,Z3981⟩,⟨Z384,(R u82 Z1331 82),Z2696,Z4099⟩,⟨Z720,(R u126 Z1545 126),(R u126 Z3003 126),Z720⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),Z3765,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1211,Z2499,Z4010⟩,⟨(R u65 Z437 65),Z1394,(R Z2778 u62 62),(R Z4121 u107 107)⟩,⟨(R u79 Z804 79),(R u98 Z1735 98),(R u126 Z3221 126),(R u79 Z804 79)⟩,⟨Z1025,(R u48 Z2031 48),Z3896,Z1025⟩⟩,⟨⟨(R u1 Z212 1),Z1248,(R u98 (R u82 Z2587 82) 98),Z4031⟩,⟨Z528,Z1430,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4149⟩,⟨(R u82 Z906 82),Z1799,Z3422,(R u82 Z906 82)⟩,⟨Z1069,(R u44 (R u34 Z2119 34) 44),Z3918,Z1069⟩⟩,⟨⟨Z307,Z1285,Z2647,(R Z4054 u107 107)⟩,⟨Z638,Z1490,Z2947,Z638⟩,⟨Z941,Z1866,Z3602,Z941⟩,⟨(R u82 Z1113 82),(R u48 (R u44 Z2228 44) 48),Z3938,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1179 u95 95) u119 119),(R u48 Z2342 48),Z3986⟩,⟨Z398,Z1341,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4107 u103 103)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u32 Z1618 32),Z3015,(R u111 (R u79 Z754 79) 111)⟩,⟨(R u82 Z997 82),Z1962,Z3799,(R u82 Z997 82)⟩⟩,⟨⟨(R Z139 u75 75),Z1218,Z2525,Z4014⟩,⟨(R u65 Z452 65),(R u32 Z1401 32),Z2783,(R Z4127 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1038,(R (R Z2059 u103 103) u112 112),Z3902,Z1038⟩⟩,⟨⟨(R u65 Z232 65),Z1262,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4038 u103 103)⟩,⟨Z565,(R Z1442 u96 96),(R (R Z2906 u119 119) u128 128),Z4155⟩,⟨(R u82 Z912 82),(R u44 (R u34 Z1813 34) 44),Z3488,(R u82 Z912 82)⟩,⟨Z1076,(R u44 (R u34 Z2132 34) 44),Z3923,Z1076⟩⟩,⟨⟨(R Z321 u15 15),(R u18 Z1290 18),Z2670,Z4059⟩,⟨(R u79 Z647 79),(R (R Z1499 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R u79 Z647 79)⟩,⟨Z951,Z1905,Z3635,Z951⟩,⟨(R u82 Z1120 82),(R u48 (R u44 Z2236 44) 48),Z3944,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1184 32),(R u126 Z2375 126),(R Z3996 u107 107)⟩,⟨Z403,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2733,(R Z4111 u103 103)⟩,⟨Z777,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R Z3093 u59 59) u64 64) u188 188),Z777⟩,⟨(R u82 Z1007 82),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3817,(R u82 Z1007 82)⟩⟩,⟨⟨Z184,(R Z1232 u96 96),Z2541,(R Z4022 u103 103)⟩,⟨Z491,(R u32 Z1411 32),(R u126 Z2794 126),(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z3324,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1051,Z2076,(R Z3908 u109 109),Z1051⟩⟩,⟨⟨(R u65 Z239 65),Z1268,Z2624,Z4043⟩,⟨(R (R Z614 u75 75) u108 108),Z1455,(R Z2911 u128 128),Z4160⟩,⟨Z922,(R u98 Z1829 98),Z3495,Z922⟩,⟨(R u18 Z1087 18),(R u98 Z2161 98),(R Z3929 u107 107),(R u18 Z1087 18)⟩⟩,⟨⟨Z332,(R u18 Z1306 18),Z2679,Z4063⟩,⟨Z671,(R u32 Z1503 32),Z2968,Z671⟩,⟨Z962,(R u34 Z1916 34),Z3642,Z962⟩,⟨Z1130,(R u44 Z2247 44),(R Z3950 u107 107),Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1197 32),(R u48 Z2450 48),Z4006⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R Z4117 u107 107)⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1666 1) 34),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u32 Z794 32)⟩,⟨(R u82 Z1011 82),(R u48 Z2020 48),Z3854,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1236,(R u34 (R u18 Z2561 18) 34),Z4027⟩,⟨(R Z510 u66 66),Z1423,Z2859,Z4145⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,Z3357,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1058,Z2088,Z3913,Z1058⟩⟩,⟨⟨Z288,Z1277,(R Z2643 u119 119),Z4047⟩,⟨Z618,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2933 u59 59) u61 61) u185 185),Z618⟩,⟨Z936,(R Z1850 u108 108),Z3517,Z936⟩,⟨(R u82 Z1103 82),(R u44 Z2179 44),Z3934,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1323 82),Z2690,Z4091⟩,⟨Z704,(R u126 Z1533 126),Z2994,Z704⟩,⟨Z967,(R u98 Z1932 98),Z3704,Z967⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2298 u47 47) u173 173),Z3956,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1161,(R u48 Z2330 48),Z3982⟩,⟨Z391,(R u82 Z1332 82),Z2697,(R (R Z4103 u103 103) u107 107)⟩,⟨Z721,(R u126 Z1546 126),(R u126 Z3004 126),Z721⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z3773,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1212,Z2511,Z4011⟩,⟨(R u65 Z440 65),(R u32 Z1395 32),(R Z2779 u62 62),(R Z4122 u107 107)⟩,⟨(R u79 Z805 79),(R u98 Z1736 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u79 Z805 79)⟩,⟨Z1027,Z2053,Z3899,Z1027⟩⟩,⟨⟨(R u65 Z221 65),Z1254,Z2594,Z4032⟩,⟨Z532,Z1436,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4150⟩,⟨(R u82 Z907 82),(R u44 (R u34 Z1801 34) 44),Z3428,(R u82 Z907 82)⟩,⟨Z1070,(R u34 Z2125 34),Z3920,Z1070⟩⟩,⟨⟨Z310,Z1286,Z2652,(R Z4055 u109 109)⟩,⟨(R Z639 u15 15),(R (R Z1495 u95 95) u125 125),Z2948,(R Z639 u15 15)⟩,⟨Z948,Z1867,Z3613,Z948⟩,⟨(R u82 Z1114 82),(R u48 (R u44 Z2229 44) 48),Z3941,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1180 u95 95) u119 119),(R u48 Z2344 48),(R Z3993 u103 103)⟩,⟨Z400,Z1343,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4108 u103 103)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u32 Z1620 32),Z3071,(R u111 (R u79 Z759 79) 111)⟩,⟨(R u82 Z998 82),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3800,(R u82 Z998 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1224,(R Z2537 u97 97),Z4017⟩,⟨(R Z455 u75 75),Z1403,(R u126 Z2787 126),(R Z4128 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R (R u126 Z3229 126) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1039,Z2064,Z3904,Z1039⟩⟩,⟨⟨(R u65 Z233 65),Z1264,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4039 u107 107)⟩,⟨(R u44 Z585 44),(R Z1446 u96 96),(R (R Z2907 u119 119) u128 128),Z4156⟩,⟨(R u82 Z914 82),(R u44 (R u34 Z1814 34) 44),Z3489,(R u82 Z914 82)⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3924,(R u18 Z1077 18)⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1293 18),Z2671,Z4060⟩,⟨(R u79 Z656 79),Z1500,(R (R Z2961 u123 123) u125 125),(R u79 Z656 79)⟩,⟨Z952,(R u34 Z1906 34),Z3637,Z952⟩,⟨(R u82 Z1121 82),(R u48 (R u44 Z2240 44) 48),Z3945,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1187 32),(R (R Z2377 u109 109) u112 112),(R Z3997 u109 109)⟩,⟨Z404,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2747 u119 119) u125 125),(R Z4112 u103 103)⟩,⟨(R u32 Z789 32),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z3112,(R u32 Z789 32)⟩,⟨(R u82 Z1008 82),Z2011,Z3823,(R u82 Z1008 82)⟩⟩,⟨⟨Z185,(R Z1233 u96 96),(R u34 (R u18 Z2551 18) 34),(R Z4023 u107 107)⟩,⟨Z497,(R u32 Z1412 32),Z2795,Z4141⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,Z3325,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1052,Z2077,Z3910,Z1052⟩⟩,⟨⟨(R Z268 u2 2),Z1271,Z2630,Z4044⟩,⟨(R (R Z615 u75 75) u108 108),Z1464,Z2912,Z4162⟩,⟨Z924,(R u98 Z1837 98),Z3496,Z924⟩,⟨(R u18 Z1088 18),(R u98 Z2163 98),(R Z3930 u109 109),(R u18 Z1088 18)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1316 82),Z2680,(R Z4079 u103 103)⟩,⟨(R Z694 u142 142),(R u32 Z1512 32),(R Z2990 u62 62),(R Z694 u142 142)⟩,⟨Z963,(R u34 Z1918 34),Z3651,Z963⟩,⟨Z1132,Z2281,(R Z3951 u109 109),Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1199 32),(R u48 (R u44 Z2453 44) 48),Z4007⟩,⟨(R u1 Z421 1),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2753,(R Z4118 u107 107)⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1668 1) 34),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u48 Z795 48)⟩,⟨(R u82 Z1012 82),Z2021,Z3866,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z199 1),Z1239,(R u98 (R u82 Z2577 82) 98),Z4028⟩,⟨Z515,Z1424,Z2875,Z4146⟩,⟨(R u82 Z901 82),Z1770,Z3359,(R u82 Z901 82)⟩,⟨Z1063,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3914,Z1063⟩⟩,⟨⟨(R Z296 u66 66),Z1280,(R Z2644 u123 123),Z4048⟩,⟨Z624,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2934 u59 59) u61 61) u185 185),Z624⟩,⟨Z937,Z1852,Z3553,Z937⟩,⟨(R u82 Z1107 82),Z2185,Z3935,(R u82 Z1107 82)⟩⟩,⟨⟨Z353,(R u82 Z1325 82),Z2691,Z4093⟩,⟨Z706,Z1534,Z2995,Z706⟩,⟨Z970,(R u98 Z1936 98),Z3726,Z970⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3957,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
