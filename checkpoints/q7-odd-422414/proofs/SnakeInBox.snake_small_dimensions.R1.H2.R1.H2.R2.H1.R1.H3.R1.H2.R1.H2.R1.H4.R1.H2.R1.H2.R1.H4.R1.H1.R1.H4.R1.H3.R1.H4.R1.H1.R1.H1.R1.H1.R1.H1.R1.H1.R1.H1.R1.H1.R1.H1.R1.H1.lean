import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783081) (lf 5973286937) (lf 8658034753)) (node (lf 5570453523) (lf 66524816023607) (lf 1013431976714764496) (lf 3490127)) (node (lf 990879889489084564) (lf 5436416071) (lf 1071986469458493610) (lf 3383707)) (node (lf 15637749897) (lf 8781650092016033906830) (lf 133605898215603) (lf 131953878499386))) (node (node (lf 11208417415) (lf 63225610002451) (lf 6241738779) (lf 3383707)) (node (lf 99516339658901) (lf 102816283967642) (lf 1612345848116297798) (lf 3318163)) (node (lf 6510092321) (lf 1663051) (lf 139104396091597) (lf 1966192)) (node (lf 129205167055019) (lf 132506252353737) (lf 136905641320661) (lf 133054732320846))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 68725987057741) (lf 3309867)) (node (lf 119307817394327) (lf 35738222010401) (lf 66527500755017) (lf 3342697)) (node (lf 1482925) (lf 6241755211) (lf 16040911023) (lf 100066027552796)) (node (lf 11879686285) (lf 1744981) (lf 13872528070710125068344) (lf 136355146301546))) (node (node (lf 3154239499) (lf 1396146674501828646) (lf 1843297) (lf 3391803)) (node (lf 221195) (lf 1630279) (lf 1117024664621465768) (lf 3473779)) (node (lf 127005875298439) (lf 44535523139599) (lf 132507057856689) (lf 136351119769646)) (node (lf 131403519221927) (lf 14832803989) (lf 14020102025498287898684) (lf 131403519221927)))) (node (node (node (lf 9799024774) (lf 132504104607913) (lf 136903762026649) (lf 3162371)) (node (lf 14161191059) (lf 35737953542169) (lf 1013430876934635680) (lf 3408215)) (node (lf 2214813711) (lf 7047094345) (lf 68727060930667) (lf 3506559)) (node (lf 58827831877675) (lf 62127843434569) (lf 1099011914909499570) (lf 113262583201856))) (node (node (lf 92919001325703) (lf 100617462112403) (lf 190221686226970) (lf 3359007)) (node (lf 954862087519248530) (lf 102816283967642) (lf 128108608643271) (lf 3490145)) (node (lf 106113677893785) (lf 5302214667) (lf 1135039063399416012) (lf 85772107743256)) (node (lf 1053937981860438154) (lf 696403) (lf 134706483601589) (lf 128657893703776))) (node (node (lf 11476787339) (lf 7852171315) (lf 123709890928797) (lf 3457327)) (node (lf 972865490711134356) (lf 11806492703664571351072) (lf 13282196222757367775272) (lf 3244397)) (node (lf 56628540153895) (lf 7315628109) (lf 70926084186217) (lf 123155772080156)) (node (lf 1433647) (lf 6241853525) (lf 16712106216) (lf 138554572243056))) (node (node (lf 5301985295) (lf 100617327796375) (lf 12987084341976316444704) (lf 3350935)) (node (lf 102814874558603) (lf 5302181895) (lf 1925227) (lf 3309941)) (node (lf 1035927981128999046) (lf 1504246261309063182) (lf 1085498367919587504) (lf 123157516910646)) (node (lf 1071953480082866318) (lf 188022394601542) (lf 16980541660) (lf 1071953480082866318)))) (node (node (node (lf 2617368583) (lf 1080969475564863656) (lf 136903761928345) (lf 3285391)) (node (lf 12013756563) (lf 66524816023577) (lf 194621209362531) (lf 3539287)) (node (lf 19193397262) (lf 15638012103) (lf 68727060930605) (lf 1425454)) (node (lf 10994736874783114616842) (lf 12396644407632502292552) (lf 68727329415253) (lf 131954281152576))) (node (node (lf 1138699) (lf 133602810945683) (lf 6510321741) (lf 3490079)) (node (lf 100065759912082) (lf 68723839311931) (lf 127008828350631) (lf 3309923)) (node (lf 105563922071704) (lf 113813212455051) (lf 16175194347) (lf 113259898847256)) (node (lf 4094009387) (lf 942163) (lf 1135043461982863540) (lf 138553498501216))) (node (node (lf 13624500363) (lf 7852236853) (lf 139103053717661) (lf 3309875)) (node (lf 1269787) (lf 1581216) (lf 132506789404841) (lf 3408241)) (node (lf 96218610196615) (lf 13758980237) (lf 13577380161132188991568) (lf 133051376877596)) (node (lf 1360113478899417126) (lf 14564368595) (lf 2072701) (lf 1360113478899417126))) (node (node (lf 95667109314694) (lf 100617260679318) (lf 123710025212113) (lf 3522881)) (node (lf 102264984453258) (lf 127007486189767) (lf 1630361895557480490) (lf 3424633)) (node (lf 3288670217) (lf 113813078204559) (lf 1990771) (lf 133053121708086)) (node (lf 35737416622125) (lf 1777753) (lf 1958111) (lf 35737416622125)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 1117012018828214424) (lf 3449251)) (node (lf 10182981059645553156114) (lf 1414163272303001626) (lf 16242229475) (lf 3473755)) (node (lf 4362346525) (lf 15638143177) (lf 132507057873069) (lf 1687630)) (node (lf 129204361732267) (lf 123709085573321) (lf 13724918087124272185396) (lf 123159127523406))) (node (node (lf 2885902347) (lf 133603213598867) (lf 8389369933) (lf 3260709)) (node (lf 10330573028833030774804) (lf 68723839311901) (lf 1071984270166769830) (lf 3457383)) (node (lf 368681) (lf 128656552321162) (lf 16040943847) (lf 131951596797976)) (node (lf 7315365933) (lf 133604958691475) (lf 2039929) (lf 136354877866086))) (node (node (lf 112711552966797) (lf 16443154581) (lf 1135030266232406172) (lf 3424567)) (node (lf 3959660571) (lf 1679561) (lf 136905372803273) (lf 3506545)) (node (lf 127004935774343) (lf 15906611405) (lf 132507192107185) (lf 123156980039726)) (node (lf 97318524510375) (lf 14832836821) (lf 68726792364093) (lf 97318524510375))) (node (node (lf 1204243) (lf 31339772813337) (lf 123710025113761) (lf 3293509)) (node (lf 121506572230805) (lf 113263121064070) (lf 130307900137643) (lf 3375485)) (node (lf 11342766217) (lf 8191291231262545068174) (lf 1666395641519685682) (lf 113262180548666)) (node (lf 62126769446957) (lf 6510288969) (lf 8658067553) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 8120901657) (lf 8657969249)) (node (lf 10134659219) (lf 31339772715033) (lf 1013431976714764448) (lf 3539279)) (node (lf 990879889489084556) (lf 5973286983) (lf 1062978719843958954) (lf 3408255)) (node (lf 1044931881915957384) (lf 1712209) (lf 134156727894226) (lf 133053390143546))) (node (node (lf 13355901063) (lf 11289668611578937106450) (lf 5570650139) (lf 3244303)) (node (lf 117108525703317) (lf 12550815914) (lf 1612345848116297766) (lf 3375457)) (node (lf 35736342732825) (lf 5302231115) (lf 139104396091565) (lf 1982578)) (node (lf 129204361715851) (lf 1080978823360118984) (lf 136905641320629) (lf 136353267253326))) (node (node (lf 11476770955) (lf 1482805) (lf 68725987057693) (lf 3326251)) (node (lf 119307817394325) (lf 35738221944865) (lf 66527500754985) (lf 3391851)) (node (lf 12081004712) (lf 7315497035) (lf 16040714415) (lf 102265050841116)) (node (lf 15906250925) (lf 5973385299) (lf 13872528070709319761976) (lf 138554169589866))) (node (node (lf 5301723147) (lf 170428060852274) (lf 53332555800657) (lf 3506491)) (node (lf 483355) (lf 5302198343) (lf 1080992019110232232) (lf 3506547)) (node (lf 819750800968704134) (lf 44535523106831) (lf 132507057660081) (lf 102266795671606)) (node (lf 131403384971431) (lf 16443416725) (lf 139104664527069) (lf 131403384971431)))) (node (node (node (lf 1105927) (lf 1080961229026328744) (lf 136904298930377) (lf 3187075)) (node (lf 10403111059) (lf 66524816023605) (lf 1859683) (lf 3424599)) (node (lf 157232310468622) (lf 7047159881) (lf 62129722712141) (lf 3539327)) (node (lf 58827831894059) (lf 62128917192783) (lf 133605831098546) (lf 123158187999296))) (node (node (lf 110512261243017) (lf 133602945179827) (lf 190221015138330) (lf 3408159)) (node (lf 100615582834835) (lf 102816283967642) (lf 128108608643239) (lf 3514795)) (node (lf 123705863938201) (lf 58829174300683) (lf 1080994218401956012) (lf 100065759117336)) (node (lf 1053944578930204810) (lf 7718215763) (lf 139104933028053) (lf 131956428636256))) (node (node (lf 13624270987) (lf 4094107701) (lf 139103322218701) (lf 3506479)) (node (lf 972861642219094152) (lf 11806492703664571285536) (lf 13282196226605859799080) (lf 3342701)) (node (lf 56628540203047) (lf 14027432139) (lf 62129722695729) (lf 126454307012636)) (node (lf 26941189349391) (lf 7852466261) (lf 16712106200) (lf 136355683172466))) (node (node (lf 9961593105863866925062) (lf 100617260679318) (lf 12987084341976316379168) (lf 3375425)) (node (lf 85772310036618) (lf 56630151012359) (lf 1630362445917470794) (lf 3342709)) (node (lf 1384489) (lf 1504246261309030414) (lf 1085498367919390896) (lf 126456051843126)) (node (lf 1071953480082833550) (lf 22951952466) (lf 16980476124) (lf 1071953480082833550)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 1117015867454554312) (lf 3293443)) (node (lf 14161240211) (lf 1531963) (lf 194621209395299) (lf 3359067)) (node (lf 19193348110) (lf 14564335817) (lf 13429788193594314162220) (lf 1490998)) (node (lf 10994736881380184383498) (lf 12396716473473078755400) (lf 68727329415221) (lf 133053792796736))) (node (node (lf 1812062219) (lf 102816619585683) (lf 8389402717) (lf 3522847)) (node (lf 100065759912070) (lf 68723570860061) (lf 1071984270166999238) (lf 3342691)) (node (lf 123156108116120) (lf 129206375243915) (lf 16175194343) (lf 123155503644696)) (node (lf 7315234859) (lf 679955) (lf 1117027414004367540) (lf 128658296356966))) (node (node (lf 7453250302387237781643) (lf 7852171285) (lf 139103053652125) (lf 3326259)) (node (lf 1946378259) (lf 12953452704) (lf 136904835915977) (lf 3441009)) (node (lf 127005338443943) (lf 14832771277) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 1360113478899417102) (lf 14832804051) (lf 68727329366109) (lf 1360113478899417102))) (node (node (lf 113259295359110) (lf 12282282134) (lf 123710025212065) (lf 3547567)) (node (lf 1286173) (lf 113812943986823) (lf 131407546245291) (lf 3449251)) (node (lf 7046832169) (lf 122609439694991) (lf 63228563054643) (lf 136351656640566)) (node (lf 62125695688749) (lf 6510288981) (lf 1949918) (lf 62125695688749)))) (node (node (node (lf 10134610055) (lf 63225475784723) (lf 1117015867454455960) (lf 3482023)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 16242262243) (lf 3490139)) (node (lf 6509830173) (lf 14564270217) (lf 139104127639757) (lf 1835104)) (node (lf 102815948431499) (lf 132505178595529) (lf 13724936101522781667380) (lf 126457662455886))) (node (node (lf 5033385995) (lf 837769598330101906) (lf 6241755165) (lf 3309861)) (node (lf 10330573028833030774792) (lf 95509714816837451367415836) (lf 1071983720075411622) (lf 3506535)) (node (lf 160532187676712) (lf 128656686538890) (lf 16040943823) (lf 133051108442136)) (node (lf 11879686315) (lf 16242082003) (lf 66528306077753) (lf 138553901154406))) (node (node (lf 112160656171146) (lf 134152566751380) (lf 1135028616360984732) (lf 3506487)) (node (lf 3959644179) (lf 1745097) (lf 136905372803241) (lf 3359091)) (node (lf 100617059360903) (lf 15906480269) (lf 132507192074449) (lf 126455514972206)) (node (lf 97318524510351) (lf 16443449557) (lf 14020102025498824900700) (lf 97318524510351))) (node (node (lf 1812111379) (lf 66524279136309) (lf 123709890961569) (lf 3342661)) (node (lf 121506840682645) (lf 126457260597382) (lf 129207851638955) (lf 3391869)) (node (lf 15637749927) (lf 8781587041621250719886) (lf 1666395090623021106) (lf 123157785346106)) (node (lf 62126769446953) (lf 8120967257) (lf 8658067521) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 132504104607919) (lf 136904298930389) (lf 8657969217)) (node (lf 10403094675) (lf 66524279136297) (lf 1013431976714698912) (lf 3244369)) (node (lf 990878240020267148) (lf 7047028807) (lf 1071985919098699946) (lf 3441023)) (node (lf 1400875) (lf 62127843434573) (lf 134156727894194) (lf 136351925076026))) (node (node (lf 13356032135) (lf 11289920815357093109778) (lf 190221686292554) (lf 3277077)) (node (lf 117110136348821) (lf 12550815898) (lf 1612345848116068390) (lf 3408225)) (node (lf 53330676293661) (lf 58829174317131) (lf 132507057627309) (lf 2031736)) (node (lf 129205167022219) (lf 1080987069898653896) (lf 139104664576213) (lf 138552290541646))) (node (node (lf 13624254603) (lf 3825639475) (lf 105181121531399715324264476) (lf 3359023)) (node (lf 720660063086346376) (lf 35737953509409) (lf 66528037642313) (lf 3457387)) (node (lf 1368103) (lf 6241787981) (lf 8855513644349823500462) (lf 105563585773596)) (node (lf 15906218125) (lf 6241820755) (lf 136905641238745) (lf 133057014022256))) (node (node (lf 3154239495) (lf 170428060852262) (lf 53332555735073) (lf 3522875)) (node (lf 3959644179) (lf 6912811079) (lf 1117020816129196200) (lf 3539315)) (node (lf 1035927981531660455) (lf 43435743043599) (lf 132506789224625) (lf 105565330604086)) (node (lf 792729753094504590) (lf 9003002018649834406036) (lf 139104597410012) (lf 792729753094504590)))) (node (node (node (lf 1006706695) (lf 1080969475564880044) (lf 123709622395033) (lf 3227907)) (node (lf 12013723795) (lf 35737953443865) (lf 63229100089443) (lf 3473751)) (node (lf 19193397274) (lf 14027399367) (lf 62129722712109) (lf 1245208)) (node (lf 58827026554891) (lf 62128917192781) (lf 2007157) (lf 126456722931776))) (node (node (lf 109962438189190) (lf 102816485367955) (lf 1810525) (lf 3440927)) (node (lf 100615582834823) (lf 35738222026805) (lf 131407277777063) (lf 3539297)) (node (lf 123708011454621) (lf 7181262859) (lf 1135037413930401964) (lf 102264782405656)) (node (lf 1053944579064422538) (lf 7718215763) (lf 139104933028021) (lf 133055940280416))) (node (node (lf 11476885643) (lf 7852204085) (lf 123709890863261) (lf 3522863)) (node (lf 972865490711134344) (lf 11806492703664302850080) (lf 136905372803303) (lf 3285391)) (node (lf 56628003266567) (lf 14832738507) (lf 70926084153425) (lf 128653330300956)) (node (lf 26941189316623) (lf 7852499029) (lf 16712007896) (lf 138554706460786))) (node (node (lf 113811198697611) (lf 12282380454) (lf 12987084341976047943712) (lf 3440961)) (node (lf 102265051635858) (lf 6912794631) (lf 1630362445917470762) (lf 3252619)) (node (lf 3825541159) (lf 1504245711217672206) (lf 1085498367650955440) (lf 128655075131446)) (node (lf 1071952929991475342) (lf 22951952454) (lf 139104597410012) (lf 1071952929991475342)))) (node (node (node (lf 9597689991) (lf 32439284441139) (lf 1008925627771322520) (lf 3326211)) (node (lf 14161436819) (lf 33539064487963) (lf 133606435250403) (lf 3391835)) (node (lf 1318945) (lf 15638077641) (lf 139104396091627) (lf 1523770)) (node (lf 102816082665643) (lf 123709085573325) (lf 68727597867093) (lf 136352327729216))) (node (node (lf 2885804043) (lf 133603213631667) (lf 6510321693) (lf 3178789)) (node (lf 100065692762246) (lf 68723839311925) (lf 1071984270166999206) (lf 3408231)) (node (lf 123158188531868) (lf 129206509461643) (lf 16175194319) (lf 126454038577176)) (node (lf 4094042157) (lf 7718199315) (lf 1135041812513849524) (lf 131956831289446))) (node (node (lf 112710479093899) (lf 12148170901) (lf 1008927826794610844) (lf 3359031)) (node (lf 3959660571) (lf 12953452704) (lf 136904835915945) (lf 3457393)) (node (lf 100616656707719) (lf 15906513101) (lf 13577380161132188794928) (lf 138548935098396)) (node (lf 1360113478899384334) (lf 16443416787) (lf 68727329366077) (lf 1360113478899384334))) (node (node (lf 113261375774858) (lf 100617260679318) (lf 123710025179345) (lf 3178821)) (node (lf 88521223397525) (lf 127007486173319) (lf 130307900334283) (lf 3539321)) (node (lf 7046897705) (lf 122609439662223) (lf 1666395641519816786) (lf 138550679928886)) (node (lf 35737416622121) (lf 8120901717) (lf 8658067577) (lf 35737416622121)))) (node (node (node (lf 11208351879) (lf 32439284424723) (lf 6241804363) (lf 3514795)) (node (lf 99516071190675) (lf 1414162721943142426) (lf 1892455) (lf 3539291)) (node (lf 4362346521) (lf 15638012041) (lf 139104127639725) (lf 1884262)) (node (lf 129205167038635) (lf 132506252353743) (lf 13724936103172250435636) (lf 128656685744206))) (node (node (lf 5033517067) (lf 1089973376620331187) (lf 8389369885) (lf 3326245)) (node (lf 88520954929301) (lf 1581121) (lf 1908841) (lf 3539303)) (node (lf 1417385) (lf 1679437) (lf 16040943791) (lf 136349643374616)) (node (lf 11611234445) (lf 14228807826) (lf 13872528070710125199448) (lf 131957099724906))) (node (node (lf 112161729912970) (lf 1499191) (lf 15101321423) (lf 3522871)) (node (lf 221203) (lf 1745101) (lf 132506789159081) (lf 3391859)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 132507192074417) (lf 131953073193006)) (node (lf 131403519221931) (lf 14564368533) (lf 14020102025498824900668) (lf 131403519221931))) (node (node (lf 3422773267) (lf 35737953558569) (lf 123709890896033) (lf 3342663)) (node (lf 121506840682637) (lf 126457663250566) (lf 1071986469458690250) (lf 3416479)) (node (lf 11879653513) (lf 8781650092566125297806) (lf 134706483716275) (lf 126456320278586)) (node (lf 106114751783085) (lf 6510288921) (lf 8658034801) (lf 106114751783085))))) (node (node (node (node (lf 1204363) (lf 132504104607917) (lf 123709622493337) (lf 8657838145)) (node (lf 12013707411) (lf 66524279136281) (lf 1013431976446263456) (lf 3359063)) (node (lf 990879889489035404) (lf 5973352521) (lf 1941613) (lf 3473791)) (node (lf 58827026571307) (lf 53331750412361) (lf 134156727763122) (lf 138550948364346))) (node (node (lf 7305658333200028598407) (lf 102816619602099) (lf 190221686292506) (lf 3490073)) (node (lf 954862087250813074) (lf 12550750362) (lf 1612345298024710182) (lf 3440993)) (node (lf 53330676293657) (lf 7181295691) (lf 139104127393965) (lf 2064508)) (node (lf 837765199746654346) (lf 1728595) (lf 139104664576181) (lf 126458870415456))) (node (node (lf 10403045515) (lf 4094074931) (lf 139103322218709) (lf 3440943)) (node (lf 7969714099905612644488) (lf 11806492703664571351088) (lf 66528037642281) (lf 3178861)) (node (lf 30239724216359) (lf 7315529805) (lf 1974385) (lf 113260167282716)) (node (lf 1062946280693907596) (lf 7852433491) (lf 136905574121688) (lf 136355548954736))) (node (node (lf 5301723143) (lf 170427993702438) (lf 12987084341976316444752) (lf 3277117)) (node (lf 102814874558611) (lf 6912860231) (lf 1117024664621220008) (lf 3277173)) (node (lf 1035923583082487942) (lf 1504246261309063238) (lf 1085498367919587536) (lf 113261912113206)) (node (lf 1071953480082866342) (lf 5973368903) (lf 16980541676) (lf 1071953480082866342)))) (node (node (node (lf 4764803079) (lf 1080969475564880040) (lf 136904298930329) (lf 3260675)) (node (lf 14161207443) (lf 66524816023593) (lf 194620672491619) (lf 3490135)) (node (lf 157232310468622) (lf 14564270279) (lf 68727060930637) (lf 1277980)) (node (lf 10994520702001000833034) (lf 62128917192777) (lf 68727597867123) (lf 128655746220096))) (node (node (lf 109962438312073) (lf 133603213615283) (lf 6510321749) (lf 3473695)) (node (lf 83573018345606) (lf 35738222026781) (lf 128108608413863) (lf 3260771)) (node (lf 123708011454617) (lf 129206509478091) (lf 1135039063399170220) (lf 105563317338136)) (node (lf 1417261) (lf 63227623530515) (lf 136905641074869) (lf 136354475212896))) (node (node (lf 13624369291) (lf 4094074901) (lf 139103322218653) (lf 3277107)) (node (lf 972865490711117960) (lf 1581232) (lf 132506789404873) (lf 3375473)) (node (lf 100617059377319) (lf 15906480331) (lf 62129454063665) (lf 131951865233436)) (node (lf 25841409253391) (lf 7852433429) (lf 136905574121688) (lf 138555109113976))) (node (node (lf 113811198697607) (lf 12282380438) (lf 123710025212121) (lf 3506497)) (node (lf 102265051635850) (lf 12027736546106405347334) (lf 1630362445917274154) (lf 3375481)) (node (lf 3825606697) (lf 114912858300615) (lf 1085497268139327664) (lf 131953610063926)) (node (lf 1450033) (lf 22951903302) (lf 3129472) (lf 1450033)))) (node (node (node (lf 10134560903) (lf 63225610018867) (lf 1117015867454554264) (lf 3350935)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 15705358563) (lf 3440987)) (node (lf 2214830105) (lf 14027399305) (lf 132507057873101) (lf 1572928)) (node (lf 96218878664843) (lf 132505178595533) (lf 68727597867061) (lf 138551351017536))) (node (node (lf 5033287691) (lf 133602945163411) (lf 8389369941) (lf 3227941)) (node (lf 48932092911641) (lf 68723839311917) (lf 1044962122311188646) (lf 3424615)) (node (lf 123158188531864) (lf 113263389532298) (lf 16175194287) (lf 128653061865496)) (node (lf 7315267629) (lf 7718199315) (lf 1135043461982617780) (lf 133056342933606))) (node (node (lf 112711552835723) (lf 16443154611) (lf 1135030266232471708) (lf 3408183)) (node (lf 237595) (lf 178126521466952) (lf 128108608430249) (lf 3482023)) (node (lf 127005875314855) (lf 14027432077) (lf 13577380161131920359472) (lf 105564793733166)) (node (lf 1360112928808026126) (lf 14295916693) (lf 68727329235005) (lf 1360112928808026126))) (node (node (lf 113261375774854) (lf 35737953558581) (lf 123710025179297) (lf 3227973)) (node (lf 121506840682651) (lf 126457663258823) (lf 130307900334251) (lf 3187075)) (node (lf 11879653543) (lf 8781650092566125297862) (lf 1666395641519816754) (lf 105565599039546)) (node (lf 62126769446959) (lf 5973385241) (lf 8658067569) (lf 62126769446959)))) (node (node (node (lf 13355835527) (lf 63225878470707) (lf 6241804315) (lf 3547567)) (node (lf 99516339626131) (lf 102816351084699) (lf 56631493189671) (lf 3244381)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 130307900154029) (lf 1917034)) (node (lf 102816082649227) (lf 132506252353741) (lf 139104933028083) (lf 131955220676686))) (node (node (lf 9597722763) (lf 1089971177462849682) (lf 68725987057749) (lf 3244331)) (node (lf 119307280507029) (lf 35738222010417) (lf 66528037642343) (lf 3309929)) (node (lf 1482921) (lf 5436448843) (lf 16040911055) (lf 138548666662936)) (node (lf 15906218155) (lf 16242073746) (lf 13872528070710125199416) (lf 133056611369066))) (node (node (lf 1171471) (lf 31339772796967) (lf 15034212558) (lf 3359035)) (node (lf 3959644171) (lf 14228750536) (lf 136904835670185) (lf 3424627)) (node (lf 127005338427527) (lf 1695823) (lf 132507057856721) (lf 133052584837166)) (node (lf 97318524477583) (lf 16443482325) (lf 14020102025498824769596) (lf 97318524477583))) (node (node (lf 5570256915) (lf 35737953558553) (lf 123709622460577) (lf 3457359)) (node (lf 720662262378037388) (lf 1646665) (lf 1071986469458690218) (lf 3359103)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 134706483585203) (lf 128655343566906)) (node (lf 132503030849709) (lf 8120901705) (lf 8658034785) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4638881f70e2d 0xdf23e9c31305bd 0x18a23eac381061a 0x1bcc32346298e02) (w 0x1eba3ecc6b70faf 0x19aa3edc7a7097e 0x38c08647dd8e02 0x1e143f0c1210fbf)) (q (w 0x19c630f86708fc7 0x1bc23f2c0d10549 0x19b633687e78de6 0x1b4e37886f30da5) (w 0x19123f4c4950965 0x1bcc35346458e02 0x16f2378c6f10d4f 0x18a435147eb897e))) (q (q (w 0x17ba3f7c1110fdb 0x1bbc310c6210dfe 0x1fce38086ee8fe3 0x1bfa3fac7010d45) (w 0x17bc3fbc6a30e02 0x197a3fdc46d0ff3 0x186c35c465f8e02 0x1faa3fec4a70d73)) (q (w 0x1fcc32a47ff8fe2 0x200618a84e68fe7 0x1b3a401c17b09cd 0xce2402c6ff0e02) (w 0x187c319480785b2 0x202e0d081ec9013 0x9ca406c14b03a1 0x2046056880f82b6)))) (q (q (q (w 0x1d3a409c0d1054d 0x1fc42e04815886a 0x206638485ee902f 0x18ba40dc6310c3a) (w 0xdfa40ec6490dae 0x51413a481f85c2 0x208e071810e9043 0x1b401f820f038d)) (q (w 0x74a01fc1430092 0x48438d48258316 0x20a61fd87fa904f 0x22415c15f0971) (w 0xa04130482d8472 0x20c615882c6905f 0x20ce0f4804b0a01 0x20d60cc81ff0a32))) (q (q (w 0x179a41bc81d021d 0x197c3354839837e 0x20ee28a85668cbf 0x1a7c41ec6ed0ced) (w 0x145427e469f85ae 0x210626c85c6907f 0x19bc421c6ab0d51 0x19fe36b867e8cdf)) (q (w 0x82416a48458e0e 0x21261d08486908f 0x192c340c6ab0d01 0x186630c86589097) (w 0x22426c7ed08d5 0x1a4a427c0e701d2 0x1bf433046938e02 0x1ec2428c62b0cc3))))) (q (q (q (q (w 0x1a4c37c48538bf6 0xb5c30b867a90ab 0xe6416f48578c7a 0x121c225844710b3) (w 0x1c142f7485b8906 0x112c1ca84848e0b 0x216c206840705be 0x111c16f485d88ba)) (q (w 0x70c169485f8896 0x186c32448618bd6 0x3bc00380ec90c7 0x1e242a1875681db) (w 0x1d5e1ca82de81df 0x196a32ac7010ca9 0x219631882650c3a 0x18b4433c6f30d15))) (q (q (w 0x1a1a435c3ed10d3 0x21b637786878e02 0x1c1a437c6190c59 0x21c62f786490dae) (w 0x187c326487383aa 0x21d60fe82d28c9b 0x21de3b483fb0ee5 0x1bea43cc6870d45)) (q (w 0x1874318487b8dfa 0x18c60bd81428c3b 0x1da43c582810f5d 0x21fe100814290fb) (w 0x193a440c1fd0285 0x184631c82250c22 0x18f2441c67505ad 0x7b230bc13b0c2e)))) (q (q (q (w 0x167c2e5463d808e 0x22061008880910b 0x221e16781bb0545 0x172c2e685a30c61) (w 0xa9402682a28c63 0x19be33782ca9113 0x79a445c19f0011 0x814167488d8342)) (q (w 0x224624a84fe911f 0x217a449c45d0be5 0x1bf434a48958742 0xb7c1cf8480912f) (w 0x17342d584d910be 0x13343e448998b96 0x167c2e3489b8f76 0x17f43028794913b))) (q (q (w 0x228633f862e913f 0x228e2fc85f50f5d 0x22962fe86030f5d 0x229e0a984d10971) (w 0x1962454c6b90d19 0x81c16946598fae 0x22ae09782d08faf 0x192430d862f0221)) (q (w 0xddc02580708c93 0xd3416f48ad86fe 0x442457c48506ee 0xe5445748b190d6) (w 0x5742a084b8915f 0x22d60ae81ec9167 0x1d5245bc3b10f6d 0x1bfa45cc2b1055e)))))) (q (q (q (q (q (w 0x1f762f782cb0fba 0x1e4a45dc19f03d9 0x12fc25248bd8762 0x67c31e82a6917f) (w 0x3e4054463d8be2 0x1ea207cc08507c2 0x95405448c1891a 0x231606b87489187)) (q (w 0x1392463c64903a9 0x23262b58569062a 0x442384c6ab0e11 0x17fc3e348cb9036) (w 0xa8a452c8a50f56 0x8cc13748cd844e 0xc642b648cf8156 0x186c36a48d18626))) (q (q (w 0x13c280849a8c37 0x234e1fd87608dab 0x23563a4843d0f61 0xe9246bc3550a5d) (w 0xdfa46cc2db05ba 0x24411f48db85ea 0x237e15188dd854e 0xce236fc6f30dbd)) (q (w 0x1c0436d48e18696 0x15a41aa852c8db7 0x13942b647018ada 0x14b416c835511c7) (w 0x8cc15248e59192 0x23a637785c291cf 0x50a475c38306fd 0x1bdc30448ed8376)))) (q (q (q (w 0x4ec00086350def 0x6360c3818d11df 0x1ad2478c6fd0db9 0x2235ac6dd0dfa) (w 0xf7405446dd80da 0xc6e18d802c91e7 0x23d63e082810f1d 0x182630586090001)) (q (w 0xb3a305c30d05f5 0x23e60d488f78376 0xdfa368c87b0da1 0x163c2bc48fb8046) (w 0x9943f985c291fb 0xe04305837c8fe7 0x23fe0dd81aa8c17 0x7aa480c2030285))) (q (q (w 0x1cf247fc1ed11fe 0xa6a481c27f0502 0x824167465f8cbe 0x1e140c58760920b) (w 0x24261cd82de920f 0x177a30fc61f0cc9 0x52c25346658b1e 0x13402785049217)) (q (w 0x1240258504921b 0x244614082cc921f 0x1152489c51509fd 0x16342f4491587be) (w 0x246628a85e4922f 0x16ca48dc17702cd 0x10b448b491d87b6 0x248636b86c4923f))))) (q (q (q (q (w 0xa62491c17703d1 0x62c2774925843e 0x1b0e37e86c2924f 0x14aa494c257047d) (w 0xf7c2f545638ac6 0x24b62c787a49257 0x1c82497c39d0901 0x1f44390493183ee)) (q (w 0x24d628485e09267 0x1e5249bc5b70b09 0x14242aa4939850e 0x1ade37986b69277) (w 0x1d12379c24104dd 0x941bc493d8566 0x504108493f803a 0x15ac0bf84e49283))) (q (q (w 0x19640e849438ace 0x251620582de8cb3 0x251e28185390931 0x8324a4c4030b81) (w 0x1e3a106c20f027a 0x1732107c78d091a 0x5fc2e6494b897a 0x253e0d181ec929b)) (q (w 0x1d5a4a8c92109dd 0x218c0e949538732 0x14d41ce837692ab 0x437b867492af) (w 0x14f424b467585ae 0xe8416f46f78a82 0x256e245858492b3 0x120a4aec23504e9)))) (q (q (q (w 0xaaa4afc48706a6 0x215c09d4961846a 0x1214189848290af 0x25961ed85e492c7) (w 0x1c624b3c17f0415 0x99a4b4c9330a6a 0x181c3cb46598cb2 0xc3c17c496b8bf2)) (q (w 0x19be337846892db 0x115e22b82dd08b1 0x160a22cc6ab0db1 0x7400446d987be) (w 0x184409d496f808e 0x224629c88908c23 0x11a24b8c3db0b6d 0x162a4b9c10d0fda))) (q (q (w 0x8a41374975846a 0x25e637e862a92ef 0x1c0a4bdc7f908d1 0x17bc212897d912e) (w 0xc8c194867492ff 0xc5418684b89303 0xb6c1d184809307 0x1424275498585ba)) (q (w 0x255e22e8956930f 0x11b24c4c4cd0ad9 0xb424c5c3ed10f2 0x25e434a498d8252) (w 0x38c21487df0d2b 0xb5c41e868492f3 0xea433a43918722 0x101c16f483d8766))))))) (q (q (q (q (q (q (w 0x12f42b6498f881a 0x251620289449323 0x10a24acc39f12b1 0x1a624c9c32701ae) (w 0x13c421286c50dae 0x1b1612b82a28d33 0x43236bc7ed08d9 0x10cc214499581aa)) (q (w 0x150c49181ec932f 0xdfc00e88ac9247 0x13c023837c9333 0x116622c86a89337) (w 0x11a2354c86f04c5 0x442345c68b0d4e 0x432353c3eb10d2 0x21ac08646d78dae))) (q (q (w 0x21be26884b490d7 0x1c24347499d82ae 0x17ba384c3ed0bde 0x6fc0d3499f8e06) (w 0x268e0aa82729343 0x1c0a4d2c43312f5 0x17bc37dc6fb0dfa 0xb5a381c5db0dfb)) (q (w 0x564437467b8cf6 0x33a0acc1430a5e 0x157c2e3486f805a 0x14bc0df8504934f) (w 0x1bfc3fa84669353 0x1a3e355868e8dff 0x1fd62f786fb0bc1 0x1c2a4d5c007034d)))) (q (q (q (w 0x17bc14e89ad8c3e 0x1976339865c935f 0x26c62f782630e16 0x26ce1be801f06ed) (w 0x1bee2f786fb0bb9 0x26d61bb89b305f5 0xdea3f6c7ed021d 0x26e62f889b785f6)) (q (w 0x9b4137802102cd 0x26f607189ae9377 0x12024dfc53b1369 0x17ba4e0c35906aa) (w 0x12fc2504805900a 0x271643383ea9387 0x17324e3c08f04dd 0xc17c49c989aa))) (q (q (w 0x19dc16b49cb866e 0x12d401282f88cef 0x12ea4e7c4b3139b 0x200c25d49d185ea) (w 0x13342e348038966 0x275600e837e93a7 0x138a4ebc59f0bc9 0xcbc4da49d982fe)) (q (w 0x276e16f853b12a6 0x10a24eec17b09c5 0x19e416b49df81c6 0x162c12b85b685af) (w 0x1ba42cc46798b06 0x1bfe37f85ee8b33 0x4424f0c4db0285 0xb42319c6730c66))))) (q (q (q (q (w 0xea44c0467388ee 0x1aac34d49e38766 0x26b64d685ee8d37 0x250a4f2c4bd0941) (w 0xb741d149e78a62 0x27ae05183e493d3 0x13fc27e8051066d 0x26b64d6829893db)) (q (w 0x27be2d284470bc9 0x11aa4f8c2070285 0x10cc3fbc5ef0fee 0x17bc4be842693e7) (w 0x12141ec848692fb 0x27de173836693eb 0x16f2497c45d125d 0x23400449f9897a))) (q (q (w 0x27f6266856693f7 0x9b2422c8450bdd 0x230a4ffc26f0042 0xaf449948c3810e) (w 0x1fae2fe87ea9267 0x268a4b4c2bd12d1 0x14dc41a4a01815a 0x216e22e885a906b)) (q (w 0x19ba4c2c4491309 0xb64457466f8c0e 0x184e3098000915f 0x230ac6150001) (w 0x183c000460d8c1a 0x183e31a813a8003 0x4ea31ac6370275 0x18ec09d46378c72)))) (q (q (q (w 0x18e638585ee8277 0x189a2f7c7070bdd 0x1bb430646278d56 0x18d637686348c1b) (w 0x1aba31dc6ed0ced 0x1b3400046778d9a 0x18de36686368003 0xb5a309c6a10c25)) (q (w 0x19a432142d78d42 0x194e33486528c87 0x158a30ac6690c29 0x17ec418456386aa) (w 0x1a8602686d48cd3 0x27ca355c5f91349 0x22a425046af8bf2 0xffc1fa82d68d9b))) (q (q (w 0x1c1443383ee8dab 0x1c1e2d181428ddb 0x238a385c32713ed 0x20c629681c3027a) (w 0x154c2ee82bf0b7d 0x188430d887b0dde 0x59a471c5ef133e 0xd642b549a58032)) (q (w 0x27de02681a893e7 0x1552501c6210cd5 0x8240a14a05900a 0x28263098650940f) (w 0x432503c207140d 0xf4c36c4a0b81ae 0x16141ea858a8db3 0x283e2918142941b)))))) (q (q (q (q (q (w 0x28461b688a1021d 0xce2509c5330be5 0x28561bf83770096 0x159c2b681c30a59) (w 0x285e15b86168a5b 0x19d250cc5a113a5 0x267a50dc2e905c6 0x10f44c94a1d912e)) (q (w 0x288630d8554943f 0xef2511c08f0779 0x1b442ee4a25812a 0x289e50182cc8da3) (w 0x12f4166866d0b85 0x19b62b5856703de 0x20f2514c3a70b0d 0xfb4033806305c6))) (q (q (w 0x256a515c11107d6 0x12ac136495b8426 0x28be2848a04945b 0x9b2518c3a707d5) (w 0x8d41524a3382ee 0x28de40d810c946b 0x50a50cc4051431 0x18740864a3989a2)) (q (w 0x28f637c85de9477 0x1284212869b0d75 0xb2251fc32705ce 0xbec1bf4a039406) (w 0xce4025c04b0006 0xb8c4c04a41936a 0x15d2522c2e91487 0x27b2523c48b0b1a)))) (q (q (q (w 0x245c2e04a498a2a 0x1a32525c6870dde 0x12341f484eb1242 0x29361d8832705ce) (w 0x207e1f6805f103d 0x31a527c0ad0011 0x1b543584a51815a 0x1444287885694a7)) (q (w 0x2956068810090af 0x17ca52bc8050aa1 0x296e22e8a598a76 0xbbe30a867d05dd) (w 0x273a33ec5ab0bd1 0x16342e54a5d899a 0x35c21e842694bf 0x34410982a494c3))) (q (q (w 0x1a5e36f869694c7 0x41c0818085014d 0x299e2d3814294cb 0x1bfa4bfc32712fd) (w 0x114c16f4a698716 0x185c365445188a2 0x25961ec89648d97 0x159a535c5090bb5)) (q (w 0x15a2536c311061a 0x1fa2537c56b062a 0x125433c47e98a72 0x29ce17483ec94e3) (w 0x14e453ac49509f9 0x170c126859a94ef 0x169c2c24a798b7a 0xd141a0836694f7))))) (q (q (q (q (w 0x29f6358848e8683 0x1b0241dc5311075 0x95c0a14a7f8c2e 0x12ec18884b49503) (w 0x29d41a689ec9507 0x21340864a85892a 0xc4c18c883a950f 0x2a2e07482a69513)) (q (w 0x25642424a8d834a 0x7ec1478668951f 0x2a4e15887dc9523 0xb1a54ac2e707d1) (w 0x165442b828f03f6 0x2a5e2f085df0b2e 0x141427e819d0a5d 0x2a6e0ce82a69533))) (q (q (w 0xe1454ec50f0aa1 0x14cc267852c953f 0x133c24c4aa185b2 0x1454298883b13da) (w 0x2a9611a826c9547 0x33406780830151 0x2aa648b8816954f 0x1722555c8a106d1)) (q (w 0x18fc0c84aad8b1a 0x940b141918c6a 0x172a31ac4b50966 0x2ac64bd8aaf87e2) (w 0xfba559c5390be5 0x145c27e43b5876a 0x2ade26c82de956b 0x273a55cc4d30965)))) (q (q (q (w 0xb7a55dc4b3061e 0x17ca55ec4110812 0xd4c3e94abf8a62 0x13642e647d387b2) (w 0x2b0e28b85669583 0x17aa562c5b50b95 0x146c16f4ac78a3a 0x2b2e15882c89593)) (q (w 0x1722566c2b10595 0x16b42f44acf8b5a 0x2b4e28d85ea95a3 0x2b5638286df0ae9) (w 0x9d2473c8e70011 0x136c2e64ad78466 0x2b6e2d6814295b3 0x2b76271813f0b69))) (q (q (w 0x20ea56fc4df0285 0x8cc0044ae192b2 0x2b96113814295c7 0xe0c2b64ae782ae) (w 0x2bae011896c95d3 0x2b0a576c3b11529 0x168c2e54ac392b2 0x2bc628385e695df)) (q (w 0x2bce2d1822f0b0d 0x275a57ac5230bcd 0x161257bc2df0a42 0x26ea512c583144a) (w 0x145c16f4af9846a 0xddc18789b495f7 0x2bfe19782de95fb 0x172a580c5af0b95)))))))) (q (q (q (q (q (q (q (w 0x16ac16f4b038b56 0x2c1e28e85e6960b 0xa92584c67d05bd 0x11642aa4b0b84ae) (w 0x2c3e024837c961b 0x2ad629d832f1569 0x1152378c6f108d1 0x7ec30b4b1185b6)) (q (w 0x52425141f983f2 0xb8425044c38986 0xf2c16b85989627 0x16842c1459984a2) (w 0x17842cc85da962b 0x2c5e1a785668b33 0x242258cc32f06ed 0xcbc4df4397872e))) (q (q (w 0x259416f490985b2 0x104a4b2c5151512 0xb24dfc2d905ba 0xd3c4184b1b8032) (w 0x2c5e58b852c9063 0xaaa418c8311285 0x1a540894b1d8472 0x193e3278222963f)) (q (w 0x1aa590c4cd0b99 0x172a035c60d0c46 0x84c2bd460d960a 0x2c8e16b86e88c47) (w 0x1282592c45908d9 0x5844e84b278612 0x58417a84b893a3 0x2cae34786e29653)))) (q (q (q (w 0x2ae2596c5210bd5 0x172255cc53f05e2 0xb742954b2f89aa 0x170c2a782cc9663) (w 0x210c3f3866b08da 0x153e40c87050c42 0xfaa22cc4590aad 0xec41f44b338762)) (q (w 0x2cde41682a4966b 0x19ea353c3b10d4d 0x194e12482230ca6 0x217a59cc5ad0b95) (w 0x2cee24384850816 0x17a259ec51b0bc9 0x169c2f34b3f8b4e 0x2d0e30f829a9683))) (q (q (w 0x159a5a2c3951289 0x2d1e29085e50b8a 0xb3a5a4c1c30bcd 0xf6c2da4b4b83de) (w 0x82a5a7c5c9169b 0x215a5a8c13f0282 0x1725a9c5970b2a 0x15f42814b5586a2)) (q (w 0x2d6624a880296af 0xa9a5adc87d0b7d 0x110c3374b5d833e 0xa443b94b5f8572) (w 0x2d8e0d082aa96c3 0x215a5b2c4950a09 0xb225b3c4c5098e 0x177a5b4c28b056a))))) (q (q (q (q (w 0x93615a82c9049a 0x197e158865f1599 0x2dae06e80e10c25 0x2db6226844905bd) (w 0xa241644b6f8902 0x7d409d4289855a 0x111c2f542ad83e2 0xf6c1e8858296e3)) (q (w 0x2dd60d082a696e7 0x7a25bbc49516e5 0xf441de4b7983fe 0x248c0b481ec96f7) (w 0x1014561894496fb 0x2dfe0a984b49587 0xa8a511c3d11445 0xd3c19b4b81845e))) (q (q (w 0x106a5c1c50509fe 0x29e220bc41705b6 0x8e4152441b9646 0x27c07381009647) (w 0x40c0428106813f 0x2e1e0e185ea970b 0x26a25c4c17b02d1 0xb7a4d4ca75092a)) (q (w 0x2aee55d8a758632 0x2e2e24a853916ee 0xa8a5c6c15303cd 0x43a5c7c2a70122) (w 0x5140ea4b9181ae 0x2e5635b84a29727 0x2b762e68add0b95 0x2e4a35ac6b50ae9)))) (q (q (q (w 0x7fc4644b978c9a 0x19340e948c9827a 0x160c12b823a9733 0x23841bf4b9b8b16) (w 0x2e760df814291c3 0x9ca5cfc1b111dd 0x6fc2b44ba182ba 0x12ec0bd81629747)) (q (w 0x14fc46d4ba58966 0x2e9e0e2805c91b7 0x268628289a109f9 0x99a5d4c3190971) (w 0x4fc3794bab8c32 0x1152379c27302ce 0x17a42f38bad86b2 0x2ec610f8578975f))) (q (q (w 0x12f42c686d10aa5 0x15e2368c5cd0b96 0x19340e84bb391e2 0x2ede12b85e6976b) (w 0x12ea5dcc207059d 0x1c525ddc01d003e 0x14d42f948b99172 0x2efe0a587a6977b)) (q (w 0xe6c296831106fd 0x133425a452d8a6a 0x26461c189909783 0x120c243844912a5) (w 0x2f1629385ea9787 0x2bea5e3c2f110bd 0xc4417d4afb91a2 0x2f2e24685769793)))))) (q (q (q (q (q (w 0x14d45e6c4d90acd 0x29d653a85c8979f 0x167c53a851b0bcd 0x29d62cf85cb16e6) (w 0x2f4627f834f0a09 0xdaa5e9c0690e31 0x21c40eb4bd585ce 0x2f5e03488ca90e3)) (q (w 0x18b25dfcbbf0ed1 0xae43a449c5938a 0x209e413871697b3 0x2f6e3bc80d50e8d) (w 0x2f763c080d50e9d 0x13fa5efcb731449 0xda25f0c5310a32 0x7dc3c44be38716))) (q (q (w 0x2f9e404810e97cb 0x1e225efcbdf0b95 0x14f44a74be980d2 0x63c3098640929f) (w 0x7942a081688c83 0x25bc0f34beb83d2 0x6540a1496f83d2 0x2fbe44582a697db)) (q (w 0x2fc61538b8f12dd 0xf7c2d94bf3832a 0x2fde2f58bf58bce 0x2fe629b81ff12dd) (w 0x2fee0ad80ad04e9 0x17025fec53703cd 0x2a0c17c46f18de2 0x300624a84ba97ff)))) (q (q (q (w 0x12d2601c2e70f19 0x2fd45634c05892a 0xb8425d4bf58a3a 0x30261e983bc980f) (w 0x14aa495c92b0b65 0x179c0d483590a6e 0x23fa605c8390bd2 0x2322606c1ed0332)) (q (w 0x303e29188c98a6e 0x664608c51d09fd 0x6541534c138a7a 0x17260bc143182b) (w 0x24ac2d84c1986b6 0x10cc21a87549257 0x30760ca87109837 0x1d0a60fc9590ad9))) (q (q (w 0x1242610c77b086a 0xd9a611c6170d66 0x14f45c14c25864e 0x30a629c84b8984f) (w 0x1e82615c3270e3d 0x163c391492d925a 0x14cc24b4c2d8e4e 0x167c2f34c2f8a62)) (q (w 0x1a2e3458b329863 0x312619c48d0ed5 0x14aa479c0cd11e6 0x179c0d08c3586b2) (w 0x6846134c378bd2 0x202e29e880a984f 0x28a261cc1a10a09 0x306c46a4a298b1a))))) (q (q (q (q (w 0x2c8c049858691ab 0x179c61a85e89877 0x30f60af81ea986b 0x840f54c3f9776) (w 0x310e2f88c418036 0x3116139826d13f6 0x80c623c1ff0285 0xd4c42f84549893)) (q (w 0x2fca625c3df08a2 0x2f82626c1c30a7a 0xc644ee4c4f8332 0x314e2e485cb18a3) (w 0xf6c16d89dd0b99 0x9b262acc530b6a 0x1341524c5783b2 0x79a62cc2570d8a))) (q (q (w 0x316e2f881bf0386 0x6aa62ec38b08d5 0x154a62fc1eb0092 0x15f424c4c61897e) (w 0xb6c4ac8aa098c7 0x319e28a85ea98cb 0x17aa634c35308a9 0x15a2625c5e71896)) (q (w 0x1392635c4cd0a66 0x31b62b5856f0a66 0x179a637c9590901 0xc9c2144c718a2a) (w 0x1ad635a84a098e7 0x295e2fb850914ad 0x13b263ac31909cd 0xc3c3f44c778316)))) (q (q (q (w 0x135425a4c798632 0x31f6273863498f7 0x31fe17c80050779 0xb7a425c84b03a9) (w 0xb7a640c517099e 0x13c0784c8389a6 0x321e29f85f2990b 0xde61bc85f106f5)) (q (w 0x1f3a1bdc5350ad9 0x228e45187b10bfe 0x214e4b588530f15 0x25ae29a853f09c5) (w 0x1ff624687fd0bdd 0x1cb2469c8d30eb1 0x1caa644c7850806 0x1cca645c7730806))) (q (q (w 0x1eba646c3fb0806 0x3236646873d07fa 0x902647c20105a9 0x324612b857f012a) (w 0x1f0a649c2db13d1 0xff43984c95864e 0x326612b826c992f 0x154245ac5411169)) (q (w 0x56c0574c9b8d9e 0x1ea41fe8736993b 0x1cec1fe87ac993f 0x328e0fe82ce9943) (w 0x902652c04903cd 0x329e139826d011a 0x17ca654c14f0285 0xc5c0164cab8a7a))))))) (q (q (q (q (q (q (w 0x20ce0d18832995b 0x3062652cca503d5 0x40408385eb0082 0xb644c78848995f) (w 0x32c61ce8bd29093 0x1c042e483db15f5 0x2cac2bd4afb8b9a 0x7aa595c3b11666)) (q (w 0x14b2659c17f02f6 0xce43ea452d85b2 0x136c38047d585b2 0x32de08b810c996b) (w 0x32324c5c2e71315 0x27ea65cc3f10b9a 0x32ee15282a7033e 0xb7a65ec5410be5))) (q (q (w 0xb265fc4d90b5e 0x33a660c0c9002e 0x1a43b34cc38142 0x19ec0308614998b) (w 0x41c020805c998f 0xc740674cc98202 0x1052665c4e50632 0x158a666c2d905ba)) (q (w 0x1145aa45638386 0x27f629989fc96ab 0x229a566c5fb1599 0x14ec58c48a78a66) (w 0x24ee2fb893a9633 0x19921cdc39b179d 0x17dc49a46658bea 0x2e362a08b8c926b)))) (q (q (q (w 0x2da25e7c1171415 0x180c62e4b698bea 0x2fd60a08bf498bb 0x22ba419c53d1065) (w 0x14c456148af85ba 0x2df62a18b7c9587 0x32d2092c12516bd 0x17f43ff4b5f827a)) (q (w 0x276e22e89da8fff 0x932534c60314d1 0x17d4471424d8bf6 0x19b6300866c91c7) (w 0x1b42525c6011495 0xc03b46d18bee 0x14059407580ea 0x17dc54f40778162))) (q (q (w 0x2ce11c8c3a8163 0x197a457c45d115d 0x14e44d4465f8bf6 0x2a1629c8a849353) (w 0x2d6254fc2d91545 0x17ec5494aa38a72 0x2d660df852a9527 0x24da61dc04f0671)) (q (w 0x12544e64937941a 0x32cc0a149cd8fd2 0x333e24684a2996b 0x12be01284af1711) (w 0x6aa668c5370e21 0x13e40288cd3837e 0x79c6528cd299ab 0x335e17384a499a7))))) (q (q (q (q (w 0x59a66cc34b066d 0x1eea66dc241000a 0x9ca66ec7a505ce 0x5746294cdf8036) (w 0x1e5c28484ec99c3 0x33960f4871099c7 0x139a673cce104e5 0x1c72674c4b51506)) (q (w 0x1440d34ceb897e 0x1322676c4ff09fa 0xf8c0534a7f94fe 0x33c6172883c99df) (w 0x33ce2a1806f11f5 0x14ba67ac22b04d9 0x1f0267bc4ff17a2 0x12ea67cc7b3097e))) (q (q (w 0x2ccc3d64bff97fe 0x33f6193842a99f7 0x3aa67fc32709e1 0xc9c5554d018116) (w 0x21542ef410b8216 0x39c004485594c2 0x340e04582a49557 0x23344fbc9f70549)) (q (w 0x59c1354d058282 0x31a2683c0050116 0x17aa634c56b0b4a 0x55c24b4d098a46) (w 0x24ac57a4d0b926e 0x6fc1514d0d8a46 0x2be40bb8aa49a1f 0x344e2c787249a23)))) (q (q (q (w 0x50a68ac5431125 0x7641674d17919a 0x18dc3334d19919a 0x346e2c787728ccf) (w 0x3aa68ec201059d 0x347e5c782a7009e 0x16fa690c3df15b9 0x14f45f84d23897e)) (q (w 0x190c33d4d258342 0x251e4a385008c87 0x9ca693c2350545 0x841374d298046) (w 0x9ba695c235154a 0x840aa8d2d95ca 0x105e23d84169a5f 0x3aa698c4031665))) (q (q (w 0x2cc42d94d33889e 0x172a598cc3517ee 0x337a69ac5ab07b2 0xc4c2e64cdf803a) (w 0xbcc1bc4d37862a 0x34e620780ae85e7 0x34ee11a82270b69 0x9ba69ec15b03d9)) (q (w 0x8cc1508d3f8116 0x350e29e85049a83 0x351659881c317ed 0x351e67b81c309fd) (w 0x9b251fc3b1147d 0x2b9c1394d4982ba 0x55c5ff4ae784de 0x17d437e86649a97)))))) (q (q (q (q (q (w 0x109c51485de8ccb 0x2064310869b0df2 0x2d3e5a785cc9453 0x188451e4d4d89b6) (w 0x2d9c1ff85bc947b 0xb525b3c5f510ae 0x100c3f94d4f825e 0x14fc44947f3850e)) (q (w 0x354e10f82629aa3 0x355640c868106d9 0x2e3a6abc14f04e5 0x52c3b34d59832a) (w 0x1f640ea4d5b8f36 0x35760a5871c8fb3 0x8a41364d5f8e26 0x9cc05681329ac3))) (q (q (w 0x28fe2468a3e9ac7 0xb3c2f385610b91 0x359e26686349acb 0x81c4828adb1ac9) (w 0x167c2e44d65859e 0x35ae0c5871e9ad3 0x18d26b6c32712f1 0x14c44894d6f8a66)) (q (w 0x35c62ff87fa9227 0x208a6b9c11f0e35 0x35ac0e84d758c3a 0x2ed65da86389aef) (w 0x35e63b9814b0f71 0x1fc1e283450ce9 0x17dc2f743c58602 0x35f6034836c9af7)))) (q (q (q (w 0xd45cf4d7f85ce 0x32da01ac1d503a2 0x52c3884b9f81aa 0x128c2c6895a9b03) (w 0x186435b85bf105e 0x8bc53d495b8fce 0x30460ce8c109b07 0xb226c2c1f70595)) (q (w 0x1e626c3c27f023a 0x1a44634d8980d2 0x363608a82d09b17 0x2aba5d8c3b11761) (w 0x177c2348aaf8b1a 0xb9c19387b29b1f 0x1e426c8c36b06d2 0x1eca6c9c9310fa2))) (q (q (w 0x754412876d0296 0x181430087c69b2b 0x3666226898e9b2f 0x1cd26cdc0070475) (w 0xa045134d9d823a 0x2b9468c826c9b3f 0xb3c65182010286 0x10f42fd88549b43)) (q (w 0x8d42c348558572 0x36960a881ea9b47 0x2a7250bc2b5142d 0x10fc33d4a9d871a) (w 0x2b4139443f8882 0x329a6d3c1610883 0x165c6114da98ae2 0x5d453f4c238b1e))))) (q (q (q (q (w 0x36ae11682a494ff 0x277a6d6c19f0545 0x16ec2ee4daf8642 0x17542a945bb8aa6) (w 0x2a0c16f4db18b7e 0x36d646780089b67 0x271e11b89c70b15 0x7a26dbc92109d9)) (q (w 0x2eec5ff4db980da 0x36f603788fe9b77 0x18226dfc15b03d5 0x13342e440df81be) (w 0x370e20785ca9b83 0x15aa63dc15318f5 0x2d0c31c4c819902 0x145c19785009687))) (q (q (w 0x162c50683bc9b8b 0x372650c89589b8f 0x17ca6e5c05f03d5 0x5140f24dcd8a6e) (w 0x37461ca898e9b9f 0x35414c8a3b0cc5 0x114251dc2b30cc7 0x374e29185eb14de)) (q (w 0x334067809b0169 0x375e34a89929bab 0x125a5c4c01d1711 0x12026eccabd0a36) (w 0xf1c2ce4ddb92a6 0x377655e85cc8b3b 0x10142414ddf89b6 0x167c2f44de1951e)))) (q (q (q (w 0x37962fe8d229bc7 0x128c25383050995 0x36e06d80de894f 0x183a06fc5090aa5) (w 0x1a4c4cb40db81b6 0x254c4a284868997 0x2512349c449089a 0x379e2428487089a)) (q (w 0x15ea6f4c5ab072d 0x29d22cec5770b3a 0x1843094a75892a 0x25411d4deb80ca) (w 0x1242548378812b 0xc242644049834e 0x6d40dc85550aa6 0x12a6298856a834f))) (q (q (w 0x16946d944c98a2a 0x12da6d9c539092a 0x2ffa6f6cc290936 0xc9c4ef4def892a) (w 0x37ce0cc85009be3 0x37d60dd81c30a01 0x15ac2b68525156d 0x314c12b8c54956f)) (q (w 0x31166528c449bef 0x312a6fcc48d0af5 0x37f62b58dfb94de 0x27626ffc0ab0011) (w 0x27664428d690632 0x16b427183190b95 0xfc44a54acf959e 0x29ee1158a7a9297))))))))) (q (q (q (q (q (q (q (q (w 0x36ca700c1450949 0x1b2c2894db38a36 0x380e19083788d97 0x13c64cf86c309e1) (w 0x381630b86c1094d 0xb7a703c1f71525 0xc9c4934e0989ba 0x382e0a78ca6924f)) (q (w 0x26ea57dcafb0ad1 0x1d52706c4cd040a 0x1e5a707c7510b1e 0x28241124e118d56) (w 0x282621987ce844b 0x412709c0190195 0xec42bc4c199832 0x1fbe3f7846c9c2b))) (q (q (w 0xadc70bcb6b0275 0xb2c086824d04fa 0x19c4404887b059a 0x3112126c6ad0d4a) (w 0x67c54546a582b6 0x386617084b88d5b 0x170416485d708d1 0x1f9c33586a30b83)) (q (w 0x170270dc62d0c52 0x1954421866b0dde 0x298c13145c18cb6 0xa0470d85c1021a) (w 0x1c9c42981150e26 0x232a2e0c3fb0e2e 0x454355465597a6 0x1c9c39283fb1c37)))) (q (q (q (w 0x17062e087249c3b 0x387e15381bd0209 0x3886088881d03ad 0x7aa711c1bf054d) (w 0x387438d4e2580de 0x189600086249c4f 0x38a62ef858d1561 0x38ae31086f90866)) (q (w 0x1a8c315887b1b1d 0x1bf47144d8f8c52 0x38a60d087108dfb 0x734716c1eb0e21) (w 0x38be0f7805f028a 0x99a112c07d0449 0x18e432e88cb1c5e 0x38ae08a8e2a9c63))) (q (q (w 0x389a61ec06f1879 0x26c2715c8531c56 0x360438e42bf857e 0x99c2e689c91966) (w 0x18e4355865d07e2 0x38ce17083789b03 0x50c465805f1b01 0x84c7138853022a)) (q (w 0x38d621984689b03 0x4443148e378d46 0xfb43438e369c73 0x38e402f837905c2) (w 0x1741f8835708be 0x4142e58b550086 0x4546c080a104ae 0x1a1e1538e2710a6))))) (q (q (q (q (w 0x360613e80651c2d 0x1c444d88a371196 0xa941098687032a 0xad415b811510a6) (w 0x18e2343ce2b054e 0x1a1c3894b999732 0x11ac1a385da8d0f 0xfe41f9843f0cf6)) (q (w 0x38ae0688a369c2f 0x1a1e4298687022a 0x1c9a15dc6670575 0x384c13946678d0e) (w 0x2470d80ad07e2 0x1a1e07480f5119e 0x2b92491c06d1245 0x30c139817b1c3e))) (q (q (w 0x384e2e585c90182 0x386e5008e1f0285 0x387e15380430209 0x34ec0518e1b0012) (w 0xa9446782271c26 0x1c9c3338e270d0e 0x1a1e404810c8ccf 0x242a709c2b90e8d)) (q (w 0x136c57d4e1b85ce 0xadc30b8e169c4f 0x1634315887b1b1e 0x1a8c23483f10b96) (w 0x9f450b4d8f8c52 0x1be413185df1c2e 0x1b8c36d865d1086 0x1c4236dc5790dca)))) (q (q (q (w 0x16045ef4e17982a 0x199c09a4e378afe 0x38e626f85cc8ccf 0x38ee3888be91195) (w 0x7b2333c6670e2d 0x2abc2bc4e3d80de 0x1a3c36f83eb1c7f 0x1c6a720c8190e0a)) (q (w 0x35c38746678cce 0xa9c068810c9c87 0xb3c0bf81430376 0xfc42e685cb04ae) (w 0x235440c897b0c3a 0x391e68e81429c8b 0x3912724c05f0221 0x1c9a722c129022a))) (q (q (w 0x39167228e4b8bf2 0x1c92726ca0b0e1d 0x39462348e4f87f6 0x3942729c3fb12f5) (w 0x4543fcc7f91836 0x391672288a30252 0x206c08a87e50219 0x8247134e459c8a)) (q (w 0x39167258e449c4f 0x394638c838b0e41 0xb3c72ac1bb054d 0x2462c81429caf) (w 0x3966440871098b3 0x1fe2333ce450ccd 0x2ecc31547f99146 0x1c6a722cb910762)))))) (q (q (q (q (q (w 0xafc12646678cce 0x9361f884690e26 0x360215fc4d50971 0x28dc4d888cb056a) (w 0x6bc0ca87110dfa 0x9326c0c7130426 0x32cc00485cd0016 0x2daa126c6fd033e)) (q (w 0x9343888e5b80ca 0x4ec6c7805f021a 0x5ac46582b7056a 0x8bc11c81430dfa) (w 0x1b6a126cd810426 0x1a2c1d883f114be 0x1bf602f88ca8db7 0x84c12686db0e45))) (q (q (w 0x1c8a126c42d0e26 0x93439346db845e 0xa9c42981150e2e 0x1704333813501ee) (w 0x4d407b82a4849b 0x936333824d0b83 0x2ac26c0c3df1a75 0x3604429842d022a)) (q (w 0x170470e8667049a 0x222c388424d8cce 0x93409484568b83 0x1eaa126c71b0cce) (w 0xc6420a44578bee 0x172c2e483d90ccf 0x214e2198a3c87b3 0x222e4818b610e55)))) (q (q (q (w 0x240e48189390e5d 0x1c3249cc19d17c1 0x1a40884a3d87fa 0x2d860fb87dc9563) (w 0x221439183b11c81 0x20f42bc4d8f8426 0x39062cf8a249c3b 0x2eb66f18bad1861)) (q (w 0x2cca72ecaff09f9 0x20142ab4e5f90d2 0x398e44480089cc3 0x67428e8d1f0a01) (w 0x181c38b4e658be2 0x52c4394e678e36 0x39ae06b8a369cd3 0xcfc663c065198d))) (q (q (w 0x10a45c883b70786 0x225c1838809084e 0x267c3fb863912f6 0x1c8a1e1c0d7086a) (w 0x232c03280611c3a 0x17a42c685bd0612 0x1f9c36f842d0862 0xfec382897b0ff6)) (q (w 0x1efc1e1874c9c3b 0x39be3478b329cdb 0x28dc347841f07d5 0x2372738c81912f6) (w 0x2e3a46ec141037e 0x16b411f80070352 0xa8a46ec8dd186a 0x376451249f793ee))))) (q (q (q (q (w 0x172c6b4840909aa 0x37662cf822f0286 0x1c55e8b39047d 0xa9c46e81a90a42) (w 0x37ec55b48dd9c46 0xa9c57a81bb0b56 0x23726fdc5f11c46 0x23766fd8dd90a2a)) (q (w 0x376639282810e25 0x25ea6fdca0b0ea5 0xb7a48fc817123e 0x7dc5f44adf95be) (w 0x2141f180a89ce7 0xe2c22c8c5c9ceb 0x39de219872688b3 0x11aa461c3e31185))) (q (q (w 0xae43e447ed8fda 0x11c0754e798e9e 0x39f606b874e9cf7 0x9ca6ebcdd71721) (w 0x20245c84b97972e 0x3a060718a369cff 0x1c52741cac70285 0x181c38d4e859d02)) (q (w 0x3a2673587429d0f 0x212e0a5884b17a9 0x11a2745c61d0221 0x84c4d64e8d9cee) (w 0x3a4608a86549d1f 0x62c5a14e938e22 0x18740e588229d2b 0xac440c8a931686)))) (q (q (q (w 0x34ac7314e9781c6 0x312c2b34e99846a 0x363c26688dd0822 0xadc0d387270e42) (w 0x52c165860f0e3a 0x99c718827d04ee 0x182435f821304c6 0x19c432e86cf054a)) (q (w 0x188406880dd16d6 0x181c2f88a370c72 0x19438985b90242 0x181c465871100c2) (w 0x37433a44118242 0x2ccc1098e3e91bb 0xec451b80d1054a 0x363e38286df10ce))) (q (q (w 0x10444678e990e46 0x1c9a208c1210c0e 0xfec14086ab123e 0x48430387130e4a) (w 0x28dc5318e1c923f 0x1aac39388cf1d32 0x104448f872507f6 0x104609086070e22)) (q (w 0x2eb248fc22f13ed 0x10a2204c8850812 0x34ac0044bad867e 0x38c673587509c3b) (w 0x26ea71fc19b054d 0x140754e9995ca 0x2b941524e9b8006 0xa9c0de80fe9d3b))))))) (q (q (q (q (q (q (w 0xa94546882c9d3f 0x192632481d29d43 0x3c2751c8c3019d 0x1dd2752c003000a) (w 0x38c38a4ea78d56 0x4843038e849d53 0x2e1464244118822 0x11c4dc4c8586ba)) (q (w 0x3ab62298bc49d57 0x1f02757c17904e5 0x104438d4907920e 0x18040fb8d9e8823) (w 0x3a5e2fd8e969d63 0x3ace13780ab1b8d 0x44a5b0c60516c1 0xe4a75ac8190c3a))) (q (q (w 0x352a1c9c63b0d0a 0x172a342c5f1092a 0x32140814eb79a76 0x3ae610f89ac990b) (w 0x2e0a6ddc5f11b75 0x2edc5fb4b838be2 0x3aee5e981d2976f 0x335a75ec0ad1bfd)) (q (w 0x8bc1524cd78296 0x27964f285cc9d7f 0x3b063ce85090f3d 0x3b0e3b382810f45) (w 0x1fea762c2e70ef9 0x15ea763c3f9070e 0x3b2e10f8ec98762 0x1f0a0bcc1791349)))) (q (q (q (w 0x35a439149a58866 0x160c04a85849d9b 0x16165008684812b 0x1c5a342ceaf0199) (w 0x146c72e44118822 0x1f642514e5d85be 0x3abe10982668fb3 0xa8a767c5a30b91)) (q (w 0xb645514eaf9d5e 0x301e0a28c069da3 0xe1c0a683ab0ce9 0x1ff41f4832b064a) (w 0xfec6bf8bd5076a 0x219c2f7867f05ce 0x33c41f6414d8e0a 0x194030832587d6))) (q (q (w 0xcae382886707f6 0x25ec23381091759 0x1a8c44b832b0862 0xcae1fd8621133e) (w 0x10aa1c3c11b0e89 0x23b2196c0e1065a 0x3a4416843ab82fe 0x333a1dac7110822)) (q (w 0x6ec46f44678296 0x536034814c975b 0x17c4126c24d05a1 0x3a46173870899e3) (w 0xb4a769c2d10821 0x281c1694ed593e2 0x3b6608d8e6a9daf 0x213621a884d1721))))) (q (q (q (q (w 0x74c76dcd6b0e29 0x3b7e08d870e9dbb 0x30d2770c5ff0e49 0x247c5034ee38282) (w 0xed248fc2cf040e 0x17e43e443b59c96 0x20943ce4ee58c06 0x208c3c348258ef2)) (q (w 0x3ba60bb82729dcf 0x3bae5728d050285 0x3bb675c8a290f59 0x1952426c38b1099) (w 0x1c4408a8d651dc2 0xed62088ed3076a 0x3a4c777c6030e41 0xed638d8ed3076a))) (q (q (w 0xb4a749c0d50e1d 0x20dc0e94ed38252 0x3bce5ed8a369de3 0x20760ea881d0225) (w 0x37fe13789ff1bfd 0x179a749ce930e29 0x231a77ac5151502 0x45474248c7828a)) (q (w 0x1d2c2468c769def 0x1c7c6108723086a 0x15842d3849b1ade 0x50c2f585e90a0e) (w 0x37ec1fd897b085a 0x20642f7861d1242 0x26347708edf0e22 0x10446b282cf040e)))) (q (q (q (w 0x3a047444c218e36 0x392c6b7cedf18ef 0x308438d898d1d13 0x3b643874c218822) (w 0x10444c68eef1db3 0x308638d8c211df3 0x126419780491b89 0x50c4c685a708aa)) (q (w 0x132441d820719da 0x17ac2f383df072e 0x1042024c5f10a2a 0x1247448dc5931a) (w 0x12620883b51842 0x1c6a744ce8f1dd9 0xcbc48a40498092 0x70c6fa85eb0bce))) (q (q (w 0x37142f882cf0416 0x12420883b51842 0x3b9477b82d0865f 0x17dc1598e88876b) (w 0x1eac3d888c50e92 0x23541da87690ef6 0x1044024832f1b8a 0xcbe76f897a8093)) (q (w 0x14547328a670bcd 0xfec216832e876b 0x27dc12b8dfb0bd2 0x18741038a071dbe) (w 0x26346b28819059e 0x3b7c71582a4865f 0x26341978e651dea 0x1042197c4110092)))))) (q (q (q (q (q (w 0x1f2c1da8049123e 0x18ac44b84270762 0x45406b84351416 0xcbc2ff82d10ea6) (w 0x1044024898d1aca 0x2d445d6432f8e36 0xed620482cf0416 0xed4462c8a51db1)) (q (w 0xcbc2088049131a 0x17c4024824d0e36 0x397c72640498822 0x3b7c76c86030f8a) (w 0x263420485cd07e2 0xb3c104817f118a 0x1c6c2088049131a 0x26347728ed8849b))) (q (q (w 0x9342088049120a 0x26346b740498e36 0x2b4731424d8822 0x9344678d2d15ca) (w 0x104402482cf040e 0x9362088d651dc2 0xcbe152888901d5 0x10247188d8f1d09)) (q (w 0x24ac6938c76876b 0x179c1688115076a 0x6ec5a88eef131a 0x934167820b0386) (w 0x104448284110092 0x3b7a024c71b1df2 0x33c46b7424d931a 0x392c0248411131a)))) (q (q (q (w 0x17a2024c71b0092 0xff473843b587b2 0x724024870d0813 0x47c386441188c2) (w 0x7240248411118b 0x35a4653441188c2 0x28da48fc15709aa 0x2f7451b40d581aa)) (q (w 0x299e17387b49257 0x17aa426c0691099 0x10d43874bad98d2 0x31a63ef87149843) (w 0x33c63a384430f49 0x110e3e484430e9d 0x1a726c7c3fd0e7d 0x1aac39346878d0e))) (q (q (w 0x3716646897a8d3b 0x2d3a718cbd30221 0x4fc0bb817f154a 0x399676087a49c9b) (w 0x3fc08183e1014d 0x232c433881e87c3 0x39443f7481f8e0a 0xc644b547ef97a6)) (q (w 0x3bca738cd69110a 0x47c2044e8997ae 0x1f9c1e6841a9db3 0x12fc3ff838f068a) (w 0xd166b8897b0e0a 0x33b2686c1411a19 0x1f7a776c5310a2a 0x2572434cb3310d2))))) (q (q (q (q (w 0x1a45ed4ef38036 0x1fea5edc111021a 0x10b43f64ef58716 0x70c16747ed81a2) (w 0x3bee07187869df3 0x342e09f8d0b04d9 0x3b7277ec23504dd 0x28ec3a94edd90c6)) (q (w 0x33c277fc7850f9e 0x33c6234846d0716 0x383e70787eb0e95 0x3c063c3818b0f85) (w 0x341274ccbb91d31 0xc645624d05844e 0x89c5a784e305b6 0x30b43f54ac59376))) (q (q (w 0x1bbc392871d0e42 0x4fc6a64f038c42 0x38403286149e0b 0x3c260d285049e0f) (w 0x1c92474c62111d1 0x2d2461a4f0b9aca 0x221451185829693 0x21343a94f0d8b3e)) (q (w 0x23a2426c7a30f8e 0x5dc1674f0f897e 0x3c4e13689bb1e23 0x2b9278ac2570481) (w 0xb3c137827302ee 0x18842e98c9a9e2f 0xe2c25f87ff14d2 0x7ce0f9813a94d3)))) (q (q (q (w 0x1c3264dcf051d31 0x70c1054f199db2 0x3c7651d870e9e37 0xb3a4bbc0ab12ed) (w 0x3543a94f1f96a2 0x3a4c0874f218f0a 0x3c960bf82ce9e47 0x3c62793cc55194d)) (q (w 0x940b34f29931a 0x3cb625f8e609e57 0x336e4dd8cdb194d 0x1c7c390850918c1) (w 0x35ba797c71d0e4e 0x110c4bd4d6f9e52 0x110e31086a319e2 0x1952678c5090e05))) (q (q (w 0x2132794c411190e 0x17346858a590a62 0x9bc0bd82d50182 0x2a9457c8d110be6) (w 0x3ca420881c9046a 0x21366b78f19131a 0x326c5628e4d059d 0x21343928d6f0392)) (q (w 0x110a426cd8d1e52 0x26345098c8707f6 0x110e208884d1e32 0x296429883fb0fdd) (w 0x8d457c85f31a16 0x21342dc84110392 0x50a3f7cd6f0886 0x218c5c94af99772)))))))) (q (q (q (q (q (q (q (w 0x43c004862f1ac6 0x251c0688bd3009e 0x67454d81ef0386 0x29640a182d1059e) (w 0x89c467898d08c2 0x1fbc22181c91376 0x233e2088d6f1e32 0x1b3c16781ef1e5d)) (q (w 0x89c57c88cf0c42 0x110c6b781c91376 0x3c0a467c905109a 0x213457cc5b907f6) (w 0x93446784430fde 0x1fb4153424d9e32 0x39445e981bb0bd6 0x284c643820b1e36))) (q (q (w 0x45416784110392 0x110e6b7824d05a2 0xa9a3f6cd371895 0x3a6410581bb1c56) (w 0x45416781c90886 0x2052221cd6f05a2 0x2a1c087862f1442 0xa9c7288bd301a2)) (q (w 0x351428384f314b2 0x3c5c06085cd17ee 0xb4408a81ef0be6 0x5fc09e813f131a) (w 0x104478c8177154a 0x35bc16784430412 0x30478b424d849a 0x1ce2221c2d10b9a)))) (q (q (q (w 0xff439647ef87fa 0x21361fe8728902b 0x233e06686850059 0x30ea510c2e70e39) (w 0x546564b93869a 0x326e12c8e749877 0x2672685c1c91b25 0x14e45b2499d8a66)) (q (w 0x358e0748e3e96cb 0x1a926b7c5431c79 0x359468646a58be2 0x273629c89cc9b27) (w 0x2a72046c08d1a05 0x136c7064a9d8bee 0x31862fe8c609c1b 0x3c12622c5f11889))) (q (q (w 0x111c2f44e3d9aca 0x341e0488d069c7f 0x69a349c45d0d25 0x17e442941398272) (w 0x214e6b28e26834f 0x160a54bc605152d 0x169471f4e27892a 0x359e2998d669c7f)) (q (w 0x247a22cc60308b1 0x18046cf491f827e 0x28be2fb8a2e9b3f 0x1c7a1e1c11b0785) (w 0x25ea726c5530a12 0x6ec0d44e759842 0x3c1628487a89e07 0x1c3278cc24d0e35))))) (q (q (q (q (w 0x3cc63928f298806 0x432799c4030e7d 0xc0574f359d26 0x6a41198f171e6f) (w 0x38ac15382a51cae 0x296c32a4f398392 0x3c6445581151e72 0x3c64096811518ee)) (q (w 0x13fc29d833698ef 0x31dc1684f39928e 0x3cf64c784869e77 0x3cfe38681170e1d) (w 0x101e2418407151d 0x2a3e09f817f169d 0x1cda7a0c50918c1 0x3643a54f438806))) (q (q (w 0x3d1e10087109e8b 0xb3a7a4cbd50e39 0x3d3679d8f4b9e8e 0x1b4e63086d30fd5) (w 0x22360a7853d1119 0x35041368c9d04dd 0x1b4a62bcae518ae 0x3d0264ec5090b1e)) (q (w 0x1eac3d487a70d9e 0x7bc57c86210f62 0x33a257cc725059e 0x2be46a0c15d0a82) (w 0x3cec3888f4d0936 0x345e0d08d1695f3 0x2be27a0c3fb0ef5 0x2be679d87111956)))) (q (q (q (w 0x67c075808b04d5 0x3d3e15182a503b2 0x315a000c0010c9d 0x100c39a464f83fa) (w 0x3d3432782ce98af 0x3cec57c812f0e22 0x1df42018c9c8c9f 0x1cb43c387830f02)) (q (w 0x26547074c9d8efe 0x31842848f329c1f 0x383e7078f4318ae 0x18747078bdd0219) (w 0x188440c86cf0dde 0x193c7908b4b193a 0x2be4097812d022a 0x3cec65587108c9f))) (q (q (w 0x3504388464f8c9e 0x3cec3278ab30936 0x223c388464f9e9a 0x3cec6e6871095f3) (w 0x1c6a327c64f17bb 0x14f427f4c9d9dbe 0x3b7e79d87109c1f 0x33a327c64f05a1)) (q (w 0xb52656c487195a 0x3d363888f33840a 0x9b47a8c1e10be5 0x193c3888e590456) (w 0x26543a5464f9e76 0x26543a94f3b8efa 0x193c1674f538f0a 0x3d561fd87b08c9f)))))) (q (q (q (q (q (w 0x1d427abc5430be5 0x89c6544f59822e 0x42a654c26f04e6 0x61414d410b81ae) (w 0x3d760ed837c9eb7 0x1cea705c13f1c15 0x3c643884f599eb2 0x3d86246871e9ebf)) (q (w 0xb7a111c5930445 0x29343cf459398ca 0x1b4c3924c658f7a 0x3d8c63287c49ec7) (w 0x141c2b18cf30e3a 0x323409980f70bd6 0x2d242c681ef015e 0x23340cf8a4f0116))) (q (q (w 0xa9468c826b0116 0x8040fe8ae51a8a 0x3d3a135c64f1dbe 0x804572826b025a) (w 0x9ae1678edf03fa 0x2fd468b82011119 0x223413582d0911b 0x9b2135c64f1dbe)) (q (w 0x17cc11a8d2703c6 0x78e76f888f04d6 0x1cca135ca331375 0x2bc4630488d9ae6) (w 0x317c0f34a3383de 0x78464c8c34949f 0x382c0a182cf0be6 0x207c7284af19946)))) (q (q (q (w 0x1eac40fc7fb0706 0x3b7c578864e97eb 0x16345194af183c6 0x207c3d387af0ffe) (w 0x17bc30d8c8d022a 0xb3c646811517ea 0x193c76f8af10a7a 0x163451982ce903f)) (q (w 0x1ebc3d387ff1467 0x17bc30d81291cea 0x2bc608a881f0c9e 0x4a45788e750f55) (w 0x1c6a094c115103e 0xfec3d5481f9c9e 0x207c0944af18f8e 0x3cec51987ea8253))) (q (q (w 0x18743f3861b1ea6 0x45440c87050bde 0x4b408a892b025a 0x207e094864f03c6) (w 0x207c08a8f291e41 0x78c094812d025e 0x78e7a087848253 0x29ec40fcca31c8d)) (q (w 0x3b7c0948cab092e 0x4a65ee82d10c9e 0x121416985630bd5 0x32f476f464f889e) (w 0x22c65d41298252 0x764151492b815e 0x186c7974a3384da 0x2f760a78ca494f7))))) (q (q (q (q (w 0x2fd60e88e7303ad 0x209a62fc3831c65 0x66c74e4c6588c2 0xf0c3db4c8d854e) (w 0x2c942ab43c38e96 0x1f740dc8c60964b 0xf3433d81f90c2e 0x3c3c3ff828f0516)) (q (w 0xe341c786210d9e 0x6e61fd8d7112f6 0x1c7265dc5430701 0x6e609487170372) (w 0x1e221c3c121070d 0x4843c64cf38242 0x1e3c67e87889a2f 0x32418d80c49a8b))) (q (q (w 0xc6e0948c64818b 0x6e639287210372 0x412632c2550209 0x95c2d9804307c6) (w 0x10b42f482a7054a 0x1884351897b1d1a 0xb8429a8a149ae7 0x53459a8b2d0e8e)) (q (w 0x10d460d83830ea2 0x25ec3478d71085a 0x20641e18e6d07f6 0xf0e0d282a6829b) (w 0xf0c5ae814d0e21 0xfec6b9414d946a 0x53651a81b9029a 0x37e21e1c051161d)))) (q (q (q (w 0x5344734b0f8762 0x306e29a8380829b 0x20f2195c32b1045 0xfb41f582ed0602) (w 0x6e2411cb330f6e 0x10c44114d73957e 0x20644bd8d710d1e 0x402411c3fb0062)) (q (w 0xcac38a4d71826e 0x37e638888190c3a 0x3b1c53980e50ce9 0x14d4109879b135e) (w 0x1ecc0c585f31b8e 0xc40038df90efa 0x10bc40c868f092e 0x1c441fd897b0862))) (q (q (w 0x37340a681b91046 0x2f72072cd730372 0xc0432948238406 0xec459a857b15aa) (w 0x1c1436f88190d1e 0x11a4236842f0862 0x1e431086a304ba 0x78c3be877f091a)) (q (w 0x1e63c1800908c2 0x1c4440c861d0655 0x1e60a680e500f2 0x1e40a6cb330f6d) (w 0x1e61fd88190d1e 0x125c195c9c70011 0x3bb203cc0e500f2 0x35cc03c40e59a1a))))))) (q (q (q (q (q (q (w 0x194e355878680f3 0x1e603c8dcd0371 0x14dc101814f03cd 0x239e5ae88e6938f) (w 0x17a259ac0691d15 0x35ce1208bdd84ae 0xfaa6fccc030f11 0x38ac03c4e338d1e)) (q (w 0x13c023860a80f3 0x39b604983bc8c17 0x39ce04880930b15 0x1e2093c1270e19) (w 0x35fa03cc7250636 0x6c47f431b864e 0x193e096864e9ceb 0x3a2e037854311fd))) (q (q (w 0x4743984e8d82b6 0x3b1e69b83a29d3b 0x1c5a76fc1f70aa5 0x354c38a4eed8502) (w 0x3c8668f85049aa7 0x1cc2690cd210b95 0x48c3874f298806 0x39615280e48247)) (q (w 0xf4e1e983df0b11 0x1c322c4c19f16f9 0x240c3b241238246 0x1f0c63987a49e5f) (w 0x3d0608c870e9e77 0x1a547a7c0e3084d 0x23144464f538fbe 0x23166798798911b)))) (q (q (q (w 0x33ce3d481210f1d 0x2b360f78acd0e2d 0x1d163a281170e5d 0x13bc63982971269) (w 0x1884490869b0df2 0x14242fb8d7b1032 0x28a67478a28852f 0x1c6a6bdc5a313a5)) (q (w 0x1a546394127824e 0x21c60a588709d1f 0x1c6a4f9c35313e5 0x37d44f94f638bf2) (w 0x2bbc0a14f65869a 0xc9c14b4f67840e 0xacc06c8a28852f 0xa140a482648567))) (q (q (w 0x28a603487108293 0x1c424a6c94d05a9 0x3c143d54f698a7a 0x37c66f887bc9e0b) (w 0x1e8a4c3c327130d 0x1e427b5c7890c02 0x1d2244fc89f1b2e 0xe1e1c3878b0232)) (q (w 0x29ba6cbc8650219 0x2c42537c5150a62 0x49c38b4b1185b2 0x3db60fb82c6824f) (w 0x3dbe30186070f21 0x1e7a14ec8510539 0x1ef2428c7a30bfa 0x1e8a7b8c7c10bfa))))) (q (q (q (q (w 0x1c927b9c7990bfe 0x15ba7bac7210bfa 0x38c58f4f77840e 0x17f43da4b1f9e9e) (w 0xb327bdc7b91ef3 0x48c3a24f7d9116 0x1d1670987a48247 0x1c5c709c5fb0e4d)) (q (w 0x3e0653087469eff 0x164a7c1c5f70e41 0x2fb22c9c449089a 0x1ab459b4bed845e) (w 0xa9c5f682a4966f 0x3a3e747810e97db 0x349c51a804d1555 0x1e642fc87a49f0b))) (q (q (w 0x1ab45558b369f0f 0x15040a982be966f 0x31ee2a08c7a857f 0x50a782cf050f61) (w 0x1a940044f899ac6 0x3e360f78bf09f17 0x1dba4adc28112b5 0x1ec27c7c7b50296)) (q (w 0x3d9222bcee508ae 0x21945584ee58a62 0x3d96300872490cb 0x3d0438b4f918e2e) (w 0x3e367c682cc9f27 0xb3a7cac1210f5d 0x3a6c1524f979692 0x2fc4117887e9f33)))) (q (q (q (w 0x349a43fc1a10546 0x1e8a7cdca35009a 0x6c0f6492d925a 0x3e7611982690012) (w 0x287a69ec01b1a79 0x25127cfc5fb143a 0x27f44da4b47968e 0x145c6e084969f43)) (q (w 0x3e9634783ec9f47 0x37e43c684a10d76 0x102c57b83f11c26 0x10c28046bb8916) (w 0x9c004833306ba 0x8c40b2807500ee 0x81c01781430456 0x276c17b86bb040a))) (q (q (w 0x159c24b84bd09b6 0x30bc7d1856b13fa 0x161c2c18959128a 0xdb2017c40f0816) (w 0x356c28083211442 0x19fc0e981d5030a 0xfac348868d0c9a 0x814706871117a6)) (q (w 0xfa203ac1ef07e2 0x33743dd81658d9a 0x37e40b2878c87d3 0x15ac03a83e90bf6) (w 0x2b0c4ed8517097a 0x122c20583f1092e 0x37044a28959185e 0xe9c2058af70b02)))))) (q (q (q (q (q (w 0x17ec3b2402f805e 0x17ec3c640758eea 0xb9c3ce41658f76 0xbe0178a2487d3) (w 0x34a22c0c2050e21 0x14947bb468d804a 0x1b3648281428d77 0x25147bf86bb0b46)) (q (w 0x17142058af712b2 0x3d9c2b5402f805e 0x256456082df0a2e 0x2ada35dcad90a62) (w 0x1c1c5124d29840e 0x356e6bd81428e0f 0x25646948707092e 0x1aee01786bb15b2))) (q (q (w 0xbc35d85f118dd 0x167c4208af68d77 0x1d40a587d89083 0x7fc388826b17a6) (w 0x50c2be8ab703de 0x5942d185f10916 0x3b9c566871480eb 0x192c322861d0cd6)) (q (w 0x22846bf464597a6 0x4ac322882517b6 0xef45cd8273015e 0xc00382a71236) (w 0x2f4c190833b009e 0x7045e8871106ba 0x2adc0f781bb03fe 0x59403a87070a4a)))) (q (q (q (w 0x173425e84db099a 0x21042448115125e 0x12042f88ac105be 0x172c01786bb12b2) (w 0x37d42b5402f805e 0x19c112404f8a32 0x168420285ca80eb 0x172a017c723005e)) (q (w 0xb9c1f741658b42 0x217c4a28ac08677 0x594391435d8896 0x50c10389f305be) (w 0x3dfc5778ac115b2 0x596391802f06ba 0x1de43bf8dd70e85 0x1b645dc87068c8b))) (q (q (w 0x3dfc56c8165185e 0x596391802f06ba 0x11ec1ae82d11efd 0x5a2017c02f02ca) (w 0x157c4f64165803a 0x11dc2e5435d873e 0x2ff45c481e8873f 0xd7624c835c8d77)) (q (w 0x1c1e3d283b11f01 0xb844e98a470965 0x219c59983ef07e2 0x3cd4315862d11e2) (w 0x4540968533099a 0x1d2a3ecc02f0762 0x1c1c66e82e714c2 0xc8421248258762))))) (q (q (q (q (w 0x20944978957085a 0x2ccc1f783f105c2 0x18ac316889710ce 0x35941d887d91e6a) (w 0x1f6608a812d005e 0x9b4697808d015d 0x2ee471e8ae504de 0xa8c0c28ef0904b)) (q (w 0xdfa420c71117a6 0x25c068884108ba 0x15742b282590776 0x17342e58b0105f6) (w 0x209403b81151582 0x50c16781ef025e 0x2ee401785711c7a 0x1c600380710fb2))) (q (q (w 0x1b1204bc55d0be5 0x25c2e48ac30352 0x50c167807108ee 0x2ee401785711c7a) (w 0x126a038c0070fb2 0x13346b385cd1586 0x4bc3ec882500e2 0x398c01785711c7a)) (q (w 0x1f640968f990fb2 0x25e4338b3280e3 0xdfc1708e4310d5 0x1574353805f17a6) (w 0x172c2e483f108fe 0x1c40a18257073e 0x1c440968115059e 0xbc2b88e3d1772)))) (q (q (q (w 0x3e0c3934071911e 0x1a9e2fb87268777 0x350a24fc49f07dd 0x172a3ecc1a11a3e) (w 0x8c17c48419932 0x272415f840b1742 0x27244b684b69143 0x126c25d495789aa)) (q (w 0x11ac1a4855492db 0xd261c686a30d9e 0x2de24f9c06906d5 0x1c0574a478a6e) (w 0x5b40e84ab78006 0x2626299898882db 0x2622561c5ab13a5 0x432566c9fd0386))) (q (q (w 0x1bfa03dc0b900f6 0x10a237fc5ff07f6 0xd544a34af793c6 0x19c437c8a969603) (w 0x17ec15886390c42 0x2e2607189ac96f3 0xf7412a80c3014d 0xa9402181050206)) (q (w 0x30e0748007054e 0x36121eec98f0911 0x180c2044bdb8572 0x9b47ce827298df) (w 0x34a629e81a1029e 0x2caa6bdcd1f128d 0xe9c6d14dd78426 0x1b766b786dc9c1b)))))))))) (q (q (q (q (q (q (q (w 0x2522470c8e11975 0x21b6698858f10da 0x383220cc4191381 0x57425d4e0d8b1a) (w 0x255e0ab89569c27 0x2e4a721c4110f15 0x398e1bf83790a76 0xec44be4ee788fa)) (q (w 0x309c35687d89ecf 0x213c75047d988ba 0x99c60383ee9d43 0x301e2f8861910ce) (w 0x31ac2b4835d0ad5 0x2d1a1aec45d0be2 0x17c456c846f08ea 0x2d1e7048ae08ad3))) (q (q (w 0x109a704c3b10855 0x20245e74af795ee 0x3e0623a85cc9eef 0x10aa7ccc48d0f81) (w 0x251459c4f9d8d2a 0x2ce40a14fa38286 0x11c45e6885e9f4f 0x3e8a5e6c5f10bd6)) (q (w 0x2f3429085230ad2 0x1c8438b8e671eca 0x15a67bf87170c0a 0x22c27b2c8c30191) (w 0x3e8e1be82e100be 0x291a7d4c34d066d 0x1e2a5d1c1ff1746 0x3dbe7b787ab0c0a)))) (q (q (q (w 0x6a27d5c5e71efd 0x6ec1e183391eba 0x150c29a820c9ebb 0x112c42c8f5c9f5b) (w 0x21667bf8569088e 0x15941cb85ab0b8d 0x14841a68fa09f5f 0x3dbc7d78f5d05b2)) (q (w 0x21667bf856910b2 0xf0c7b78dcd0351 0x3d760dd85690902 0x173a7d0cfaf1efd) (w 0xe540ed8cb3160a 0x3dbc10682110732 0x3eb442c8f5d1f42 0x76e7c88f7f0376))) (q (q (w 0x3dbc1cc83950c19 0x269c7d543959efe 0xe547bf83970b56 0xce44da43959f22) (w 0xdec1e1852109b2 0x216629a89890ad6 0x2c163e286050f25 0xfba7aec5c71f21)) (q (w 0x12342ba86e30d1e 0x36da7d0c7bd0f6a 0x15d435a86e10a92 0x18143c7878d091a) (w 0x3d742c683b11f42 0x26cc5e4889d160a 0xf0c50a833905c2 0x3dbc240844b030a))))) (q (q (q (q (w 0x3e440ed839510b2 0xde21e1cf7f0ad2 0x13b402f85491626 0x193435c892103a6) (w 0x15d2276c6e50dc2 0xc84276854994be 0x1e443c6848d0d32 0x120421681850f1e)) (q (w 0x150c38885691ede 0xde41708fa089db 0x1b9432681d300be 0xc842e5858d0aea) (w 0x1ef43da848d0d32 0x6141d884ed0c0a 0x3dbc2b48481085a 0x2c12276c5430e22))) (q (q (w 0x1c4468584ed1c82 0x111c24b83c30a86 0xe5442c8f6f0902 0x3dfc2b48f9103b6) (w 0x14fc5e38a148787 0x3dbc240844b0786 0x15a40ed839510b2 0x296c0edcf911efe)) (q (w 0x27f448443959ede 0x172c2d5839705be 0x3dfc28a839b0ad2 0x76e0ed83951f22) (w 0xe5638b839d1d0d 0xdec29084d91481 0x14d4264856b1312 0xf0e2b085cc86f7)))) (q (q (q (w 0xce41a685eb1efd 0x26d424c804b1226 0x22141e1839b13fa 0x15a429a839506f6) (w 0x12e0ed8f911efe 0x1c820edc69f0889 0x1c5c025837b8c0a 0x35c7ce8a0a8097)) (q (w 0xe6e09f8210872b 0x2ef444f840b1edd 0x1e3a1e1c04b0ad2 0x1c42222c7c10c02) (w 0x15a45de44ed92de 0x1a7e2b485f28d33 0xfaa35ac7571edd 0x1b860a584a31152))) (q (q (w 0x1b843b28dd704d9 0x227c62985c9097a 0x1b8a370c3b10f1a 0x1b842c685751cde) (w 0x390458283b1091a 0x1e34077878f092e 0xfc41af8afd13b6 0x10142b48f7f0d6a)) (q (w 0x12c7b786050786 0xdda077c699113e 0xfc4077853f1f46 0x3dfc35a8b3b022a) (w 0x227c02584050ad2 0x1c8434c8f6f0786 0xd342f540ef8d32 0x3dbc20282df069e)))))) (q (q (q (q (q (w 0x12c7bf8535113e 0x12e34f80ef0786 0x1e3430089450f71 0x10147c840ef9cce) (w 0x367c39243779cce 0x222c79743c38e2e 0x17ac21684248d33 0xec43448507112e)) (q (w 0x3bc1938aed149a 0x12c7b583f11efe 0x112c59640ef888a 0x126c2998aba888b) (w 0x3dfc222896501de 0x399c39183770096 0x3dfc2228e67128a 0xbc7c8404b9cce))) (q (q (w 0xbe733804b0ae2 0xbc025c37b0e2d 0x3be08e8ab0805f 0x1c421bbc6971761) (w 0x1a5c213437b9892 0x399c44c8f90888b 0x15a47bf802f0096 0x12041c18368805f)) (q (w 0x3a3c317842d0cfe 0x50a025c327021e 0x16b438c8397159a 0xe5e4e98ac31392) (w 0x15a62e684db141d 0x3b72344c9e10b99 0x14c02f85ef0552 0x3aac4cd40538662)))) (q (q (q (w 0xa9c12080528d3f 0x16ac16f83310d3e 0x7bc2e58c31005e 0x244c0ff87110382) (w 0x15ac0dd8c310932 0x13642b486890012 0x329a029c5350b9a 0x15ac48d8b8f1862)) (q (w 0x39a43b141c18a6a 0x26da34fcd950efa 0x17ac2d582df069a 0x218c34f805f0bce) (w 0x7bc26c802f0bde 0x173402981c10e22 0x30c424c891303fe 0x15a42b586890376))) (q (q (w 0x14c0e088df0a6a 0x30c42b581ff0376 0x14e2b485350d12 0x26cc024888d18d1) (w 0x16ac42f82df069a 0x187429a85e70bd6 0x136401788df1032 0x15ac0dd81ff0b9a)) (q (w 0x14d43448c3100a6 0x114474d41c18ad2 0x27fc12082a70bd6 0x30c402980050382) (w 0x15a42b586890376 0x14e2e684d90a6a 0x14a0e0c3b1084d 0xec41f740539672))))) (q (q (q (q (w 0x14e1cb80528483 0x1c6a1cbc3b115a9 0xbc1ce83830fee 0x109e029839d104e) (w 0x10b46f489a70bc9 0x312a029c053084e 0xd2c4f644278a2a 0x7fc5f9456989fa)) (q (w 0x3b942f546898a6e 0x14c38c469f8a46 0x15dc36f870480a7 0x1b8622e87188d6b) (w 0x12ca371c14f1889 0x2f92372c9cf061a 0x14ac2aa852910c2 0xe0c3cf850706aa))) (q (q (w 0x1d5e0558ae68a53 0x1e22270c17f09c1 0x100c1f548599d86 0xace21e82b290c3) (w 0x12d221ec4950fb1 0x17c46748dbb1966 0x222e08e810c8fb3 0x222a44ec6730b99)) (q (w 0x122244fc8090fca 0x2cf44a248a9822a 0x3872484c5cb08de 0x44a4c4c2351a7e) (w 0x22244c4499b9012 0x289a4d3c235054a 0x34fc15249b583ee 0x267c443802e936f)))) (q (q (q (w 0xc9c1d8842b112e 0x34437087c30f9a 0x34cc2f547cd854a 0x1f344448d0f13a7) (w 0x1f3615289a7136e 0xb442398ef90bd5 0x26de26985cc9113 0x1c440348d0b03a5)) (q (w 0x3ac1538185032a 0x31cc7b387be93b7 0x19344ed8c8d01a2 0x113c4cf8639112e) (w 0x8cc01786e1085a 0x4f42e889a70f9a 0x12241c18d908f9b 0x1874340810f022a))) (q (q (w 0x26dc034881913b7 0x2fc42d98711128a 0x50401785f105b6 0x20644e789da93c3) (w 0xf6c38884e700d2 0x17c416f8b0917e2 0x17a424d845d0dc2 0x4f45ce81c30a4e)) (q (w 0x17ac71180d10282 0x276e5d9899e87b7 0xbc1ed4a0f8762 0xcb446e43db9112) (w 0x225c21c84370856 0x267c4bf82e905c6 0x237a46ec3270dda 0x2b1c0d086c510fe))))))) (q (q (q (q (w 0x237243fc5e90be2 0x4b416848dd8762 0x293603481129483 0xd941f74a5f8e22) (w 0x2b0e2158abb8226 0x101a4a8c9510bdd 0x2fc2203c84916da 0x1052424c19503fa)) (q (w 0x17dc37d4aed8092 0x4bc02446fb8a12 0x162c5068e6c95fb 0x79a582c22f054a) (w 0x18420b2c1e902ca 0x14f47c641e7848e 0xe2c23646118342 0x2cf60af8d6e9627))) (q (q (w 0x2ece0a085ad1869 0x7b24a0c13f1281 0x1b142f346dd8dba 0x101e0958406978f) (w 0x2c8212fc25f094d 0x161a5e4cdc1169a 0x3126059822f1812 0xef24a8c32712a1)) (q (w 0x343e152858b1ce6 0x34ce15181a1092d 0x33f245ec8bd1a89 0x1d9c3b68d3f8762) (w 0x3a6c0724d458ee2 0x75a072c8ad0932 0xfe433d48ad9db6 0x21143854d9587e6)))) (q (q (q (w 0xe241c2867a9baf 0x11b443c8b329bd3 0x11ec18f4e1d87fa 0x23ba23ec47d10be) (w 0x5c400681b5049e 0x2ec166807b0172 0xac43fa400d8222 0x5c625087b480f7)) (q (w 0x2e0a127c2d1005d 0x2d5c58347f5892a 0x11c0f24b078a3a 0x2d5e056826913f6) (w 0x28da006c00d0591 0x399e01787910232 0x3a4435b83f113c9 0x2796173848d0e0a))) (q (q (w 0x1dda736c02f133d 0x1e02737c7850502 0x364c4524e8781c6 0x742755c02f1146) (w 0xa1c39241d183ee 0x32947c54ec38e1a 0x53c31e4ca58be2 0x15dc55687249dbb)) (q (w 0x39b451388f10522 0x1c7c08e871d091a 0x8c694870d1166 0x5fc76e80091022) (w 0x8cc3918ca503de 0x9b455282730426 0x36840a78717005e 0x1167)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,53174921293828390166853875139315179530),(23,1572993),(26,6125438744705404038538038238920710),(31,594282553118156631684418756747),(36,123160269013145),(37,557140121030885104059314028558),(39,8892402629445894619309),(41,9335174030109896605774),(53,2877899250978160459782),(56,9187564039925564448897),(58,282274207382060619373490593802),(59,12215058583),(60,74961887318280646809354337),(61,4722929492202868973627),(70,12550594707),(74,9003105606937009897652),(75,28253773912),(79,8117409665079062012051),(88,13577366650333038239821),(89,134156727574675),(97,990911227583766667),(98,6198826668829495689350),(106,70372703862813),(109,2176950012070290743302),(111,111225898334040836727963696),(114,189339732067392710180881670787870634212286181443747996),(118,12483526811),(119,1288072928499720217),(124,121508115734677),(133,3947963563176890703886),(145,105563586494497),(146,4612122915974116933661),(147,123158188458017),(148,1117014766332076160),(156,911232676960712175905661231149),(157,222104838832168),(164,1396182411850997801),(166,1540364128903544920),(172,5111756551216299013700069774164103),(178,71939572589096243238879400),(182,11142090152090762821673),(184,108207716328554185647472710),(188,126455515504777),(198,32340684347767820887670790),(200,32038452888361113923944458),(211,68727262158908),(220,74962256289212361784426593),(224,190223229878298),(232,11142342363015744405542),(237,37480242601796606584487964),(241,1117015865373171770),(243,34456636623030742931537938),(249,14905478146905801613352),(252,1842034374364004401),(262,131954281685166),(263,8634112159971199967296),(273,757657087291571744494617780242),(274,34456525915544701768908806),(288,22952173638),(294,869295341987176495),(295,1310849),(303,59822521210098784730594229708680224808),(309,1035928531555983534),(324,96718788228419618550841369),(331,4612194984015327518779),(334,1292565532004139034),(342,1819489987075645487),(345,1094445086584299549),(349,37478951172067865624117276),(351,1121523314097250473),(363,222656742391880),(375,30830486416546749686562822),(377,7674777890850203615367),(397,1504261106326691887),(402,12618036865562564444166),(405,1094498966547021958),(406,190222692925451),(407,102816283852946),(413,188023401234511),(416,1504253408134668358),(418,2596455474971368998528150712025120),(420,124524082295749764014538784),(430,616567288468599684212614488240),(443,1562812850089975863),(444,936862535504150670),(445,132503232192558),(451,123158188490785),(456,3542153209056389070920),(457,4132503064260091936840),(458,45084943056925),(459,70376529748066),(461,1080969475833340076),(463,1121530462735163553),(469,128105185681579),(474,1139547611298791576),(477,16913399937),(481,1116998264395530272),(482,28110587830386968389304326),(489,1094498969097773234),(492,1121530462668038296),(493,42041744304103997504294738120381259949),(494,8302025739450220544153),(496,54407565547911714012545164),(500,1053955569616740423),(515,1085491220153868441),(516,70375253999641),(520,122604137226287),(523,1117014218186694808),(524,614089896642395531977132933272),(525,62476312257366017395436919340032163912),(531,1139543212648177864),(542,73450914551758589800177839),(543,1837537373954220104),(544,100616455266439),(545,75264192429558412059443353),(546,203965581639706),(552,139103053611165),(555,138554573062273),(556,34155991763780352463994912),(563,108203104088588605979025455),(574,76473118393306922014220424),(591,1540287704053989415),(595,891425031574052344718489354278),(596,1085497268340654256),(599,128106460790951),(609,13208413748962376736809),(612,1139543212648169648),(613,1860055372090916890),(624,1117024664621465777),(630,8781442906089055207470),(632,576519582752784426),(660,500935525755005464196737730452430523056175),(662,76171219020329538498928782),(676,13651712129607257571410),(679,316949224232501751111798423584),(689,130307833077937),(692,8781713157805590585550),(704,132504104607790),(706,601709892007997351097684795545),(708,569514986882342018429739950214),(713,76171219020334487509377181),(716,63140926257734053179022696360545189960),(718,921139219441970303187357696050),(733,63145794043468081231188187460934246448),(736,842267148361449518),(759,3473536),(772,213856219643910),(773,71939572769257269421498502),(774,1139547609419579592),(775,213308745809960),(776,792352656434416219274722344992),(777,222652312666118),(778,224851335921670),(779,224853617901608),(780,3449143),(781,3481969),(782,3514655),(783,3547451),(784,3383424),(785,1666430276136091730),(786,152283568488454),(787,3514649),(788,3383583),(792,1121529912374952103),(793,29058400270),(794,71939646596776408078729384),(795,220455571390504),(796,3539072),(797,218258695880776),(798,1004405532986228875),(800,17531121683048928624328710),(801,164382626119752),(802,579418204928159529598537957390),(804,216198623455870990),(806,3547439),(807,9335106467319795687581),(809,9297996736012524929056),(810,113258287980576),(812,2029367054480852729894),(814,3547447),(815,37781330205425513064038426),(816,3416379),(817,270248416590954525),(818,563016481593065532),(819,1049461873043996824),(820,11806479192865622130736),(822,4888650045273050160963861810184224),(823,29319845722916825407553568),(824,3547457),(825,123710025179329),(826,3099395317538511470598),(827,3285347),(828,9298276039463033012434),(829,224306009833544),(830,139104932823253),(831,3481935),(832,3514703),(834,7969817691493806317718),(835,23287037978),(836,132503701938349),(837,4722884450159281504288),(838,13356163207),(839,3514711),(841,9187491980133442781341),(842,2842911),(843,3039579),(844,1116998272919207993),(845,3514715),(846,138544975380512),(847,1139543212648145069),(848,8929296118144344219787),(850,1004403334030155911),(851,16912490609),(852,157783677132850),(853,68725987016736),(854,102816082534539),(855,68725986951200),(858,576524531696156722),(859,3449191),(860,3481959),(861,596759038619039029267589882026),(865,3416427),(866,134702725243050),(869,37480832969660159670714408),(870,132504104632492),(872,75263601827462591728287792),(873,36574286196933771584536624),(874,222659225526348),(875,4722803380417380745242),(876,133605831188693),(877,102816485367922),(878,8781582520427289559186),(879,3449203),(880,15101321294),(881,1004403334030155945),(882,8781695141208057848014),(886,8590606406),(888,316949224343182217754622492704),(889,599232499111764944048062873734),(891,16040878255),(893,563013732679901244),(894,9597616160),(895,66526963794000),(896,76171219038350535755694252),(897,576529479565672540),(898,3440768),(899,12766281919373274669134),(900,8590655558),(901,1504261106326700111),(930,9298086840439994327101),(939,8523238035800989048979),(998,42041703724426789572639195123317924013),(1000,105564794134577),(1001,14832836817),(1002,71939720343209862184943754),(1003,132504104575136),(1004,614090803558139192279418921126),(1005,9150621011627119288416),(1006,576496490458251296),(1007,19193618464),(1008,157236672864315),(1009,10552654605132086648897),(1010,12550815771),(1011,3449209),(1012,1094503917638443206),(1013,13872496542763753201752),(1014,139104932954321),(1015,1080947480969617497),(1016,3088512),(1017,4722911475602852986905),(1018,73450914551757489147560074),(1019,576514084792041504),(1020,9298276029012973985824),(1021,576514084523606048),(1022,4722884455657577693222),(1023,544999334170386520),(1024,1117024664621293736),(1025,74962256325246109491986630),(1026,3022976),(1027,128656485195914),(1028,3547423),(1029,1058448728514674830),(1030,11142297321521979711530),(1031,100617059221639),(1032,100617059246215),(1033,12550750235),(1034,837753100084912186),(1035,576527280542253112),(1036,3506304),(1037,2351232),(1038,216198623187386382),(1039,12953485487),(1040,100617260548135),(1041,8892402600856377434251),(1042,75264561580615967167668376),(1043,15033958433),(1044,576527279267119136),(1045,8781695141206178521223),(1046,1094477525801844870),(1047,11437526296992653131814),(1048,5111781311226268831380321414504648),(1049,1062978716488294539),(1050,1085496714558021771),(1051,166578159304718),(1052,139104596893867),(1053,1139543212648366288),(1054,373840555345526790),(1055,9335137999664885547210),(1056,1121515066753458342),(1057,3514721),(1058,2744448),(1059,132504104542368),(1060,1071962826737049773),(1061,31132791689943105130586126),(1062,702645111263797276),(1063,102814874558598),(1064,1117024662808698958),(1065,9187564047072390119593),(1066,563013730599182365),(1067,37783101318056363772248104),(1068,9150512907648506642489),(1069,1139534415280070816),(1070,1139534414675706009),(1071,139103322218696),(1072,188024609194009),(1073,3481903),(1074,2914837795464966094880),(1075,3449175),(1076,63227824660512),(1077,48383209504794),(1078,4722929499351237984281),(1079,65289373713512167852114054),(1080,4722830383870988599310),(1081,576487143736918030),(1082,106114617548960),(1083,1117015865104736310),(1084,2892119),(1085,3416445),(1086,9150593972441799458873),(1087,626468692498543533470875304111),(1088,106114953126063),(1089,213310893555784),(1090,139104933011672),(1091,106115422896301),(1092,1139534415749718189),(1093,157234525061145),(1094,15033630753),(1095,16174817455),(1096,1094504467595583658),(1097,15973753039),(1098,1139543211977187537),(1099,3416411),(1100,9335174030110500831448),(1101,9298280537558256320614),(1102,1121523865665396929),(1103,1950161454934532121),(1104,75264155680195898076684457),(1105,138555109933185),(1106,136355549806721),(1107,1085494517078286505),(1108,1013430876934635553),(1109,15101075609),(1110,11142887365091109683214),(1111,8781663602815117344928),(1112,48383209504782),(1113,1004405533523173545),(1114,1040432130981970062),(1115,133056342835283),(1116,1135009371148263485),(1117,8781492448434473517195),(1118,104581012674752674422849562),(1119,13208413754460270542886),(1120,8634085096041432768608),(1121,134702188167317),(1122,1008919579114192929),(1123,752127529204318222),(1124,9150670557827942441133),(1125,8590196750),(1126,102816619602090),(1127,65289373781066162262687878),(1128,1085498366644265136),(1129,1117015864567865390),(1130,138553498763357),(1131,1135039063399211180),(1132,131956429463761),(1133,8523395675534191083655),(1134,576529479498555471),(1135,1089973926376145066),(1136,589330189051575189372006416522),(1137,37783396497502685851615297),(1138,5111781311226268831380319266767016),(1139,842273747377537158),(1140,576527279736946744),(1141,8781650092015765012561),(1142,98967926169768),(1143,1918659564040838266886),(1144,3416435),(1145,54407565543407564495143048),(1146,9150639008432972570679),(1147,12953428139),(1148,1053948427355119754),(1149,71939277558301695017074823),(1150,13651153631026661179442),(1151,71939720181062681064751242),(1152,1085466478122492076),(1153,1116998270905163831),(1154,16174817449),(1155,9150639005139001606187),(1156,9335174031760439386335),(1157,13208332681418425950255),(1158,1071985919098314891),(1159,1071985919098216587),(1160,96718788480624496352821280),(1161,1139543212648317098),(1162,1103505068840812700),(1163,16980344949),(1164,1139544862318485724),(1165,1035925232752582790),(1166,1117027414004408500),(1167,9335174024610325127337),(1168,3481963),(1169,932341341543014539),(1170,11585073225236054728730),(1171,13355929156954645553199),(1172,1103514961828012178),(1173,842269347787497606),(1174,9298276038911934242894),(1175,1085491220020134095),(1176,131945757810735),(1177,131953072807985),(1178,14020088508102268911676),(1179,9298276039463032750258),(1180,1085496717980688557),(1181,13577366650333239574576),(1182,7084252354570109820987),(1183,8191291231262544814215),(1184,131954281717937),(1185,74962293218737005958660296),(1186,136904298930380),(1187,1090000867967975594),(1188,13872528070710124806169),(1189,16710967385),(1190,1121515067424448672),(1191,1058442130840731787),(1192,576520133112619050),(1193,123709286916303),(1194,1914056233065988110),(1195,75264155684699497704005766),(1196,132506252378321),(1197,8539496120686536751460355525763110),(1198,1094477526070509718),(1199,1013431976446238880),(1200,1094477526070542490),(1201,1013431976714641568),(1202,1139543212648243404),(1203,1080992015553249452),(1204,1076455973688188977),(1205,1076488417939357864),(1206,8929296117045101379750),(1207,8781442908838840983698),(1208,1135043461982658740),(1209,4722803382616940871706),(1210,1094498968359362743),(1211,100617461899411),(1212,50582501416992),(1213,576514084792107040),(1214,70374918864922),(1215,576519582350196815),(1216,3099408829990284967942),(1217,1071983718934585510),(1218,72543851211628798608523421),(1219,13356005721448725102671),(1220,1094477526070419594),(1221,38689426693844865494147104),(1222,12953297049),(1223,123709622419609),(1224,1085498363892015185),(1225,1558304301116940317),(1226,157234122457117),(1227,1558314197057093658),(1228,71939277558301698171453607),(1229,29058351118),(1230,1085494518957400233),(1231,3408000),(1232,71939757254709658328088714),(1233,100616656568455),(1234,1135035756072149085),(1235,16308986039),(1236,76171292834334579537576138),(1237,837765199746654355),(1238,576493741612089370),(1239,576493191252230170),(1240,70372502724658),(1241,8781650092566125297799),(1242,4722875425365424463904),(1243,136904701575369),(1244,569519823360496332880223518854),(1245,1035928531555958952),(1246,70372704010282),(1247,136354476007629),(1248,1067476821644869837),(1249,13208413754460270772294),(1250,19260964946),(1251,1085468127255675049),(1252,136904701575337),(1253,927853687049093319),(1254,8966176093294126809288),(1255,8781695141208057823432),(1256,8781690634858376126599),(1257,9335115474514553749642),(1258,71939277558301698171396231),(1259,1139547611231781084),(1260,9335174031211019157681),(1261,576524531696025650),(1262,1080992019110232231),(1263,190221686227003),(1264,1502026737324413512754076271275592996966654285008176013338),(1265,373842204814802950),(1266,9187055072688760217679),(1267,74962293209729256948105416),(1268,1080981022584717512),(1269,73752592536779443454320793),(1270,8781713157805590560972),(1271,1139544312227045589),(1272,1085473625149415592),(1273,1504246261309030447),(1274,1013431976244936864),(1275,1053945129088696492),(1276,13873000952519625441368),(1277,98416425255046),(1278,1121528814205984976),(1279,12282380423),(1280,100616656593031),(1281,576496490458316832),(1282,576522881958805552),(1283,132504104632497),(1284,1135043453593067613),(1285,19193397277),(1286,133605831123122),(1287,70376529748018),(1288,2914918868503589240846),(1289,16175128798),(1290,71939720343210412343918790),(1291,1842040971433844776),(1292,9187573055923462873301),(1293,3099408830539973672970),(1294,2842752),(1295,1558314197728223261),(1296,15435685959),(1297,14564352151),(1298,134156727894228),(1299,576496490189815840),(1300,11677589519),(1301,12618861024294575112224),(1302,1049465722005545138),(1303,563012083009585200),(1304,22952960088),(1305,842273747579052207),(1306,133603213631642),(1307,8590196762),(1308,1085495618804547756),(1309,562982392370036765),(1310,10201342041),(1311,4243233079294843125839),(1312,15101075613),(1313,3099408829990217859078),(1314,378345804442165266),(1315,1085463729074946190),(1316,76473450493254742402777292),(1317,103674724075314193145274424),(1318,157235464757274),(1319,71939720181063231424790694),(1320,65288746488181016082055303),(1321,195171434831948),(1322,990879889489035291),(1323,563012083009781840),(1324,15772401871),(1325,15772426447),(1326,75264524673637914204815560),(1327,157241840361498),(1328,190223900885021),(1329,12549775387),(1330,66498742309027761852973196),(1331,1080990361922953287),(1332,316950433453541336762848837711),(1333,114852675792886373922201692),(1334,1085498367919333575),(1335,1139543212648112304),(1336,76171477315286115515269330),(1337,188022394576903),(1338,1139547611231772903),(1339,1094504467595583690),(1340,7627107077052457967525339046019156),(1341,1052325204574700079448079671344),(1342,222108463186019),(1343,36271648864101102483046444),(1344,134702188298408),(1345,1071983720075436198),(1346,8966180598543021744334),(1347,4722803382616404000794),(1348,1139543212648243401),(1349,102815746990219),(1350,129205166907531),(1351,1135044011536818345),(1352,96718677800186443045756969),(1353,562985691509030944),(1354,1540287703315791951),(1355,7708107968796173888456230609363004),(1356,623994324130717185556325417147),(1357,129205167038618),(1358,13577366650333038387277),(1359,76473487400253687496032457),(1360,9298244509318174605513),(1361,74962367014719950362837190),(1362,133603213631654),(1363,65289816489413132611166344),(1364,9335043363591919697976),(1365,842259452384067718),(1367,16711065689),(1368,157235464757280),(1369,15772475614),(1370,1085496717980852429),(1371,10201784459),(1372,1121523315976560841),(1373,12618861020996040220698),(1374,136903761952921),(1375,16175161566),(1376,136905372664009),(1377,12766687287315236773914),(1378,5111783787408652625982783657197736),(1379,139103993299117),(1380,1139541013624946888),(1381,96718788498638895130804256),(1382,1121528813870252205),(1383,9335174029561080225960),(1384,139104932823221),(1385,139103993299149),(1386,576524531696156754),(1387,842273746773524627),(1388,136905372663977),(1389,1139547611365474472),(1390,623997044361407791259610415304),(1391,9187528003982458257580),(1392,9335137998015416770772),(1393,842273747645841542),(1394,842273747646120104),(1395,1040434330542112918),(1396,1085498367650693201),(1397,119310837670039),(1398,8265145767050023076014),(1399,136905506881717),(1400,1117024664016519257),(1401,1121529911972421813),(1402,139104597450925),(1403,12765561273608269152262),(1404,16174817326),(1405,76171514199768713013887148),(1406,1004408831453962393),(1407,1058462474557808840),(1408,8929282592500579123370),(1409,139104932790485),(1410,133605830910133),(1411,76473524266702093262626986),(1412,1139547609688015048),(1413,134702725243034),(1414,13023977838920902246448),(1415,1666395091227172914),(1416,123160135016604),(1417,106390195001530327132397600),(1418,1121529913046376658),(1419,76171219038350535755956427),(1420,8670969628123868012742),(1421,109962438434953),(1422,1094477525197996179),(1423,50583038287886),(1424,136905372786904),(1425,133603213394067),(1426,316946806048821128527683649568),(1427,13208332681419164295238),(1428,8781695141206782566535),(1429,63228495986738),(1430,139104395952333),(1431,136905574113449),(1432,76473708765688922161709228),(1433,22952173656),(1434,235850546143264),(1435,1094477525533565062),(1436,139104932790453),(1437,9335174021314206367904),(1438,1040445325121503367),(1439,139104530170037),(1440,139104530301109),(1441,576493741612023834),(1442,1121520016837714127),(1443,76473450479738445022986409),(1444,1139544862251368625),(1445,1581105),(1446,1135041812513890484),(1447,1135044011537268916),(1448,131953543487662),(1449,37783396502006285545832488),(1450,13624508557),(1451,453140160302919072618091061399),(1452,1080994218401956011),(1453,62478746394127924395127306217507848288),(1454,102816082509963),(1455,76171514199768713148104873),(1456,508942496047685664),(1457,1058448728716075162),(1458,1094503917571096746),(1459,7626495532557135621407211329585192),(1460,11806479223652350337056),(1461,27179311110),(1462,123709890822301),(1463,8302034751047790559389),(1464,139104060448981),(1465,133605831155925),(1466,129205167055002),(1467,1094503917571219669),(1468,37783396483980339681173563),(1469,14564352146),(1470,69520872399639044158505094),(1471,8781695141208057569449),(1472,133603213615274),(1473,8670987650768647307402),(1474,990879889489027212),(1475,139102986313901),(1476,70372771192882),(1477,8966176092743431471308),(1478,1040428282691272873),(1479,12550750355),(1480,157232310493198),(1481,128657693171867),(1482,1896072624640639014),(1483,15975704609030874193934),(1484,576487143736950798),(1485,8966135548799832473746),(1486,130304208887976),(1487,157234122432537),(1488,127005875363990),(1489,8892402627794412347534),(1490,71939609680754869359984774),(1491,130305819254922),(1492,8781690629910171271334),(1493,231450889044006),(1494,5132056293794258397812074233594012),(1495,1139544861177446556),(1496,1666395641519497271),(1497,1139547611030438069),(1498,576487143736950822),(1499,1139547061408858291),(1500,16174817453),(1501,1071983720074961031),(1502,16175055055),(1503,8486511180284925698087),(1504,9187564047074940698790),(1505,8302034751047723122845),(1506,139102986543277),(1507,1139540460647653546),(1508,9298280542513911357620),(1509,13651113095330943262770),(1510,9335174030111239053535),(1511,19193372697),(1512,1071985919098724522),(1513,13824811023),(1514,1504258905759932430),(1515,70374046162976),(1516,8264843975289668640829),(1517,792320315381066004991593152541),(1518,139102986346675),(1519,136905574211810),(1520,1085496717980573866),(1521,12322934001327489499150),(1522,7600923311624432263215),(1523,238046415110158),(1524,927847080649941007),(1525,55012618834602977764950150),(1526,1094477525533655194),(1527,842269347921674374),(1528,1071959527463968938),(1529,1071959527463968941),(1530,91281500304216125042147366),(1531,1139547061408858292),(1532,8892118868581959295122),(1533,824256600088977543),(1534,1085464278964977830),(1535,8781690634858308878470),(1536,8966189605742276296870),(1537,1035933472713662528),(1538,8966189605742343676070),(1539,127247965928137891286278194),(1540,14832787602),(1541,9335151511013455913098),(1542,71937949244090909535092874),(1543,9335169526511208620205),(1544,9335124487216131694765),(1545,1139539913509036205),(1546,102816082665626),(1547,842272098110210202),(1548,71636972154264668710535306),(1549,8892330556458291216526),(1550,102815948431406),(1551,8892402627797768110256),(1552,10469777501),(1553,37783396502000237560561704),(1554,1504261104783188038),(1555,8670987641421523443850),(1556,1058473471284658342),(1557,15704121419),(1558,138554706436213),(1559,16175194339),(1560,139104933011692),(1561,8486321992267675230262),(1562,1139544862251368620),(1563,76473561182699992212930731),(1564,8781708649256550097071),(1565,114910240563337),(1566,8781690624410935222407),(1567,8781690634856295686279),(1568,1071953480082710663),(1569,1004399485672153223),(1570,1004403334030155942),(1571,1085466478122492072),(1572,1099011914573766837),(1573,139104060317896),(1574,1067482316853862573),(1575,1085496717980590253),(1576,1080992019110371495),(1577,1121530463741853863),(1578,76171514204273412018700455),(1579,1035911485299933273),(1580,9039746863817274048646),(1581,1067475718978773158),(1582,12987016787981905813536),(1583,932356183070220359),(1584,13577348635934797389872),(1585,134705611301043),(1586,8117382642381584810124),(1587,139104396075228),(1588,19194658848),(1589,1121528814205984944),(1590,74962293209714411527602344),(1591,62128916791321),(1592,139104597450987),(1593,1558304301116940314),(1594,1117024664621359272),(1595,869295344202022959),(1596,1094503917571219657),(1597,1121523315976298665),(1598,5030631864864080928426838770172072),(1599,954879133305340103),(1600,596759038692839543301761269936),(1601,1121524415823773900),(1602,584374197137547169209099985036),(1603,15503966415),(1604,1116994972370542650),(1605,1116992773347287094),(1606,842273746907775115),(1607,106114617516192),(1608,134704335896755),(1609,131955691233486),(1610,1135035757279961163),(1611,927825092632322126),(1612,134702456807590),(1613,134700644655253),(1614,15033663521),(1615,1053965468308422745),(1616,1089994265327452249),(1617,12953444525),(1619,1089973376687440038),(1620,842273747377684630),(1621,15772401839),(1622,557140121031159868174925725830),(1623,9335043387783793320084),(1624,1085491219280551951),(1625,1071984816164249742),(1626,8781699616766715854990),(1627,157232109142041),(1628,127558382452825),(1629,8191286724913870004366),(1630,15503966383),(1631,9187582063122851659957),(1632,65289373713512167852114057),(1633,7969808679346547925128),(1634,927841582420713487),(1635,3099395317540457693199),(1636,8117486221324924985492),(1637,74961998034765641493454996),(1638,123159866613912),(1639,13208386729564038815782),(1640,16175194158),(1641,71939831077705953421156518),(1642,130305752514731),(1643,13208337187767436369967),(1644,114912791191690),(1645,73148498426729119549341864),(1646,1135033563760001095),(1647,12282093703),(1648,9187577558970112794791),(1649,896344757853309730557782392874),(1650,1071953479747092526),(1651,9187577558970112794774),(1652,74962256325246109491724454),(1653,126451958292585),(1654,71939794188743396533059756),(1655,1103480874954039442),(1656,4722929496602325114972),(1657,1053965470992777249),(1658,133602945179814),(1659,76171182144862937689718954),(1660,9150639029324163661929),(1661,1540364128500842584),(1662,1558304300445851674),(1663,1630361895557521450),(1664,85772310077578),(1665,102816283811987),(1666,1053945129424298158),(1667,8486326528306989719699),(1668,139104395952301),(1669,131954280636463),(1670,1139547061408899245),(1671,1094498968493580466),(1672,8966153550553756868782),(1673,136347831410803),(1674,15101190319),(1675,1035933474257379361),(1676,7121285486199667286183),(1677,9150404784419448447030),(1678,12953444521),(1679,111612980969628),(1680,623997044361407791259945992392),(1681,113643749955257346237980728),(1682,129205167063215),(1683,133603213631658),(1685,133603213631623),(1686,842273747176325270),(1687,842273747176317063),(1688,188024609464345),(1689,1035952721415782575),(1690,139104932831445),(1691,16711819465),(1692,9187491977930661314694),(1693,9298262511619103187123),(1694,8781474434036232544391),(1695,1558308700170084378),(1696,74962256293718160435437736),(1697,1058470170803429546),(1698,104581012674752673751679002),(1699,76171182144862937689759914),(1700,127005875388591),(1701,71939609680759267473563782),(1702,9298280542513910939817),(1703,123708011577497),(1704,15503990991),(1705,1396218146784215095),(1706,576504187979350030),(1707,100617059377302),(1708,102816082665619),(1709,75264598474125007253766312),(1710,126447528566823),(1711,126456051392551),(1712,100617462005907),(1713,102815948316811),(1714,139104932995265),(1715,75264524642109965081100456),(1716,139104933011688),(1717,128646820257835),(1718,481935742965604384),(1719,932341341542989959),(1720,67707963330589116440182932),(1721,9335142493365619548306),(1722,235849203843086),(1723,11142887295272188502054),(1724,9150620988537844391975),(1725,8929287110392649433244),(1726,1504245711217672239),(1727,1504258905692782639),(1728,9298262516566905512115),(1729,1139544311555645621),(1730,96718788444595699669393440),(1731,11806492703664571342873),(1732,1008919572671488015),(1733,355810761995763744),(1734,1581089),(1735,1134990677303369817),(1736,12323479009999991726094),(1737,1139543762806513837),(1738,224306882355276),(1739,252231818252910618),(1740,1013431426757140633),(1741,837769598330101899),(1742,1035911484024561697),(1743,544971292731113504),(1744,106115422937263),(1745,1099011913835569335),(1746,8781442908838773768327),(1747,127005875183751),(1748,837770148085809267),(1749,102816485163155),(1750,102816284008587),(1751,190229135458363),(1752,62481180045575623294736281731837919280),(1753,76473598089726430331855014),(1754,842273745901011078),(1755,1914089222441812010),(1756,8781582520977380950155),(1757,8523413698178970861711),(1758,589330188498078278923557355655),(1759,8781474434586323828871),(1760,136905574195431),(1761,136905574064281),(1762,74961665642069549325713440),(1763,133605830836370),(1764,9187573055923462873297),(1765,1071953480082833423),(1766,16175055023),(1767,792729753094307879),(1768,1013429227197423769),(1769,9335137999660925690013),(1770,65288709594695068021751942),(1771,576519583088377935),(1772,136351656190009),(1773,8302034753247350784207),(1774,136904768585881),(1775,1121528812057993369),(1776,9187564039927511089312),(1777,139104933011676),(1778,13872496542763753201720),(1779,9187491980683265704093),(1780,1837530776011939919),(1781,222654258888719),(1782,1089998668676251814),(1783,73451025250240727960830086),(1784,104580938887724695827374139),(1785,8781713157803979694253),(1786,1071985917487882413),(1787,76171514204273412018692263),(1788,1035941176878358592),(1789,1288165843339771936),(1790,1139543212849725616),(1791,100617260572810),(1792,1612380482799722566),(1793,936862535235256395),(1794,7261399777570449922909246547361830),(1795,4612194960923368480800),(1796,190223229730842),(1797,1089973376687399081),(1798,1094477526070108243),(1799,1062978719843737770),(1800,9298023757610289201184),(1801,8781690634857772146863),(1802,203417436708914),(1803,102815948292142),(1804,1071984270166507591),(1805,13208332681419029930031),(1806,4722884450158475739161),(1807,8117409651884519751819),(1808,211692274780995598),(1809,130304678666394),(1810,8781582520977380917383),(1811,1099011915513651410),(1812,129205167022126),(1813,10402922528),(1814,1071953479478657070),(1815,130845172359183),(1816,157243987583008),(1817,28790423634),(1818,12987084357369814777888),(1819,136905506840755),(1820,136903694819497),(1821,7600923345162892476448),(1822,1121529364297031849),(1823,139104530211029),(1824,1139547611231699156),(1825,8265145753300489469999),(1826,4280162566547701997582),(1827,106114953109676),(1828,19194306592),(1829,16912490593),(1830,111229809057301859507437616),(1831,16643792985),(1832,131955220553809),(1833,576527279267217440),(1834,102816216883354),(1835,106115422855322),(1836,106114953125934),(1837,222654258962447),(1838,76473339799274552521515208),(1839,19261186136),(1840,576522881690370096),(1841,67103537386355034053369998),(1842,9298240005716868702286),(1843,1080969471201615898),(1844,4722830383871055749134),(1845,8590196765),(1846,3408064),(1847,9150449853946866901047),(1848,9335174031210951860392),(1849,133605830647955),(1850,589330187723265483283046154375),(1851,16912228445),(1852,9298239962829606625341),(1853,85772310036623),(1854,131951865233435),(1855,238046415134734),(1856,8590417952),(1857,1139539913106423976),(1858,12483297312),(1859,131953878499355),(1860,7600896313669523464224),(1861,70729798237268071574225031),(1862,70729798237272470224715911),(1863,3948017606372419125262),(1864,70375657111631),(1865,12483526683),(1866,4722848401019082498074),(1867,562985691509022752),(1868,72846267003352858871840936),(1869,10470252679),(1870,927825091357057057),(1871,6899861494274374975636),(1872,1094503914617938054),(1873,74054676251068184176828552),(1874,12483518599),(1875,9297978721614015414304),(1876,1523739),(1877,1117025763528646785),(1878,139101979648157),(1879,1396218700231008294),(1880,4464621008333423632416),(1881,1094498966547349657),(1882,8590147598),(1883,76171514087164425658622131),(1884,4722884429816101527578),(1885,1360200340385161258),(1886,100615582834826),(1887,133603213615258),(1888,8855491110951476633678),(1889,136349642858551),(1890,1035930174178779194),(1891,1121528262638026956),(1892,203417369460786),(1893,1666395090622832695),(1894,139104932921458),(1895,136905507012789),(1896,74962367014719950362878150),(1897,106114684526745),(1898,1085473625149341856),(1899,132504104632480),(1900,8590729241),(1901,128655343083563),(1903,111225898279994892218802223),(1904,16644055137),(1905,1139544862251368629),(1907,557140121215802970188746547342),(1908,100617193595030),(1909,8633918500243380732072),(1910,105561236906039),(1911,16107184225),(1912,1771099123350495248398),(1913,8965959893569615552647),(1914,4722875442959758254112),(1915,12483567744),(1917,138550948364315),(1918,133603213631638),(1919,76171477058537498595442720),(1920,9298212957725321977899),(1921,1053939631262097546),(1922,9298240005718076661856),(1923,1841998087929872399),(1924,8781708649256550097035),(1925,139104395731064),(1926,1139547611231699095),(1927,4722911480553876947000),(1928,12953395367),(1929,1035934029449674926),(1930,1103514962096447634),(1931,869297544702034070),(1932,1008912431685042223),(1933,1080994214576505000),(1934,702630265306365984),(1935,131954348826798),(1936,8781708649255543324828),(1937,1288131758478589966),(1938,15637946537),(1939,623997044361407791257596911796),(1940,927825094242934862),(1941,1035937327380496551),(1942,4722911480553876881456),(1944,16644243545),(1945,132504104591520),(1946,157242646298656),(1947,83573018345611),(1948,73148720008358026915692682),(1949,104581381609634144050708506),(1950,8302034746649475285145),(1951,10470228001),(1952,10469515297),(1953,1053925883809448025),(1954,1035913683047768091),(1955,106114751733806),(1956,1504328724748296206),(1957,12953395246),(1958,132504104468526),(1959,190221686292539),(1960,122057670385831),(1961,50583038287904),(1962,1135030259722166361),(1963,14899863727),(1964,1089956881932107809),(1965,1414224295265525786),(1967,1008912431685419136),(1968,128650578813027),(1969,15033442429),(1970,74054676251068184176828566),(1971,70376462450714),(1972,16040943662),(1974,96718788444595699669467183),(1976,1117024664687747178),(1977,1117015866715676750),(1978,16644964481),(1979,29058375705),(1980,1080990363064148070),(1981,1117024664419311718),(1982,792356585258758943291015036960),(1984,1121523865665396945),(1985,16107184253),(1986,1094477526070435974),(1987,1135030265225158734),(1988,842272097640358027),(1991,8855473083357954695207),(1993,12886179873),(1994,1117015860943790113),(1995,1139544862251368641),(1996,9150638968851158327395),(1997,133603213631627),(1998,157785422118938),(1999,563008782595530781),(2002,28790423622),(2003,1139547609419317416),(2004,121509860958346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe92556c96500a5 0xc6427143138626 0xcd40d18d42994b 0x350e47c82a69a53) (w 0x12121ebc3d70209 0x202a76ec44f0256 0x68429e81e902ee 0x3be636288de9dcb)) (q (w 0x24473d4f2f8bd2 0x2c36586846a9cf7 0x3ea27aec20b059d 0x2b1c0e38947008a) (w 0x39727b5c19d0a3a 0x2e543824e5d8a76 0x3dbe6e180ae972b 0x239a7bfc047054d))) (q (q (w 0x1c6a7c5c01b008e 0xc6475b4f8d9ca2 0x8d45a784e305b6 0x311c5fe4eb7844e) (w 0x30e2623c227138e 0x34e45764c398a7a 0x3a6671e8e989f23 0x1a9469e88b311d9)) (q (w 0x1a962f88ae3044e 0x2a2451b81a91025 0x1c82544c02f041a 0x2234386871b18de) (w 0x2a247d0cd651a7b 0xc6409e8183111a 0x4cc07b85ea9513 0x395c16782d11e36)))) (q (q (q (w 0xbcc22f4fa39aca 0x3a7c5884b939726 0xbc51b4b939726 0x17ac71180d11d3f) (w 0x22347d181371726 0x2a240a18b939822 0xc646f68b4f0932 0x5c66f8269046a)) (q (w 0x34dc35285f10046 0x2b8c05682db014e 0x2e4a544c2270466 0x137c26981430932) (w 0x2a242e585cd1a76 0x1a942f88cdf046a 0x2b416d80a71a6e 0x2a26113823315c6))) (q (q (w 0x1224388811517ad 0x304444487cd005e 0x134c0a186e10932 0x173469d84df09b2) (w 0x34dc54489450b96 0x89c11a82d905b6 0xf6a544c6a50be2 0x44a1edcac71a12)) (q (w 0x1a408a812314aa 0x2064388861d17ae 0x5fc44e4a55805e 0x29c52a4b93859e) (w 0x1b845c98b0905ba 0x8cc42f83db0286 0xf6e11a80ad044e 0x15a252acd0b1d75))))) (q (q (q (q (w 0x295275dc5f111ae 0x18e40c28fa38c9a 0x135426d84991706 0x89c11a8b4f08ba) (w 0x44a7d5c711005e 0xbc5e9881b1026 0x1c447d58143033a 0x1a9454483db08ba)) (q (w 0x2a627d5c22715c6 0x50c19b84d50932 0x3ac69d8e5705ba 0x2094168812d073e) (w 0x17c405682331f56 0x2a241ed8b4f08ba 0x89c11a8ae30d4a 0x1634722870e87b7))) (q (q (w 0xe7c3888bd30e46 0x11741688115025a 0x39160178bd69533 0x16347228e150f41) (w 0x39b44788115073e 0x2c3c3cd4e1588ba 0x3eb63d08fab8f3a 0xe0c2bc8bd5116d)) (q (w 0xfc42e584890b1a 0xc6c3df4faf9666 0x48c5b68faf0f6e 0x38547d68e4500d2) (w 0x1c4447888670d02 0xbc73687051032 0xf6c24d84bb1532 0x9a411a821308ba)))) (q (q (q (w 0x17c45718023015a 0x1cd218dca890d4a 0x33ea1edc7a7023e 0x1c14433831b0822) (w 0x23043d34a99846a 0x16342bb84111183 0x1b7c54c83f10b96 0x2a6618d82130e0a)) (q (w 0xbc4128fa108ad 0x8d418d8ae3015a 0x33ec54c872299f7 0x32843554a99846a) (w 0x34d433e4ca18f5a 0x19f622f84991cba 0x10243e48825005d 0x19f43d8873f18de))) (q (q (w 0x2a64056888d1512 0x19f618d8ae3046a 0x33ee26d89390285 0x34d63d384090e69) (w 0xec40e8849f0af5 0x34d420887ab0f16 0x193467b8185059e 0x4f40bf88670dbe)) (q (w 0x115c75b87050c72 0x17445a78ca119f6 0x89c1098a990cfa 0x2b418d888d0be2) (w 0x1c4411a8ae30932 0x114407544118d4a 0x1eb224fcac71536 0x2cac391467d9656)))))) (q (q (q (q (q (w 0x39b254cc2350426 0xde41908997112e 0x1884351846b0706 0x363c12684331026) (w 0x2a6c1cb87ac9537 0x2a641f885cb0b1a 0x8c66f823508be 0x115c0568711111a)) (q (w 0x50c266819d093e 0x37b426a848b0936 0x2a2418d84110976 0x8cc11a85f10d4a) (w 0x2b8c0118269044e 0x10460fb893a8637 0x7dc3c98e1d0e5d 0x32e43f784bd0aae))) (q (q (w 0x2b7224fc02f08da 0xd341a784150bd6 0xde419c82d905ba 0x3eb429a849f0706) (w 0x1b7c2f7861b1c8a 0xbc40c88430e0a 0x1841c683248d4b 0x2f5c465879f192e)) (q (w 0x1a9455f8a59093e 0x206430d88671086 0xbc69a85ef0e0a 0x1e8470e8730864b) (w 0x284c29f8e5117ae 0x17cc017800b064a 0x8c18d80ad111a 0x84c11a8ae319be)))) (q (q (q (w 0x14ec64388c0864b 0x2f5c36f87990af6 0xc943d683b10e0a 0x8d418d82130be6) (w 0x2b8c056888d005e 0x1eb44f287a8864b 0x363c52b89a4893f 0x12f42a885070bd6)) (q (w 0x317477a842d1972 0x210c7d6849f0716 0x1c1440c861b0dbe 0x15043908d350bde) (w 0x202c2f985370a86 0xbc44683250e22 0x2b466f82690426 0xc9611a831b15c6))) (q (q (w 0x1c6c352ceef0499 0x8d4412893b8e22 0x2b8c192881f015a 0x5fc23e4325844e) (w 0x350c27988ed0bd6 0x50a23ec5f3054e 0x3ac23e8a8f1cae 0x207c16782d1025a)) (q (w 0x5c1138233046a 0xc9418d8ae30046 0x23b445a820c88fb 0x11f466f817f1d6e) (w 0x89c11a8b4f15c6 0x15e403f8612904b 0xa3447880330276 0x28dc46582b50baa))))) (q (q (q (q (w 0x4743ee8a271cda 0x14443df878f0e6e 0x201203fc02f0a12 0x1fc2a9428d805e) (w 0xec43df407f805e 0xd841b184ef07de 0x15040f281851f5a 0x380c27742b59a2a)) (q (w 0x7dc0e5878f1c76 0x1b0c46582b50e22 0x1c144338e6d11e2 0x48a15ac383005e) (w 0xad4277c1151bce 0xad601785510706 0x1ecc288c2e70481 0x34542a08ec10af3))) (q (q (w 0x1efc3c781f70e22 0x1c1443382b50a12 0x1c9c146802f00fe 0x2c13482130e42) (w 0xc6c01180ad19be 0x2d3c25e8ae308fa 0x20941138325046a 0x2cea03fc31b0be6)) (q (w 0x2c0a146c85b168a 0xce215ac953168a 0x2ccc3c945d58896 0x25141a785ea900b) (w 0xad41bc85d50902 0x2f1458442b58a8a 0x1354269814310be 0x112c5e245d59bda)))) (q (q (q (w 0x28dc0ee8812904b 0x2cec2e281150306 0x30d42f583551382 0x20940a188250896) (w 0x3ac1534183805e 0x12040a1844f032a 0x2c0c16f8d3709be 0xad40c189450b9a)) (q (w 0x8d403f85f30baa 0x337c13482270466 0xc9418d8023002e 0x251a00bcae308fa) (w 0x50c2f18fa9033a 0xb7c69b84df0902 0x25142e585cd1606 0x60e2258ad280ff))) (q (q (w 0x454718407f80fe 0xd2c58041dd890a 0x38c45b68122856b 0x29520eec2b503ba) (w 0x193440481dd030a 0x137c388802f0c72 0x296403f8b4f1d6e 0x5c134880b1566)) (q (w 0x337c056831b08fa 0x89c192823515c6 0xbc4988e3a83bb 0x25144c281230e22) (w 0x3adc26f81dd05be 0x202c559807f169e 0x89c11a8cdf04d2 0xc9418d801714b2))))))) (q (q (q (q (q (q (w 0x175657180ad08fa 0x1754409ce610e41 0x251469084810706 0x3adc25e84df03ba) (w 0x2acc52c807f169e 0xc6c1138235002e 0x5e23e802f064a 0x39b44788e451f59)) (q (w 0x14d42ad871109de 0x2d3c5e485f30a6e 0x2b411382350426 0x5c55f8ae308fa) (w 0x2cb203fc3250636 0x2264205894510be 0xc6c192801700fe 0x2f342078cac802f))) (q (q (w 0x28dc08a83870246 0x3a464d8d65005e 0x148c64685e701a2 0x1ad203fc003027a) (w 0x1c7c391871d091a 0x16346b281dd805e 0x1fc0a184db0b92 0x5c11382350426)) (q (w 0xc6e0cf8c4680ff 0x126c03f85331781 0x2c8203fc269046a 0x251c24c833312ca) (w 0x1fc0d289130a2a 0x2ba03fc017046a 0xbc32a4325957a 0x157429281c68667)))) (q (q (q (w 0xb7402b8f910be6 0xc6c0018233064a 0x50c0cd84d904d2 0x8d403f8b4f09b6) (w 0x77202bc017044e 0x163424c8be11d32 0x66c10980570b96 0x2f245a784db0286)) (q (w 0xc6c11a822700fe 0x1d3202bc269002e 0x35c3a8807f9796 0x77406b874a83bb) (w 0xbc7368a3711e2 0x11f6748871c83bb 0x1f0a0a6ce910299 0x2062277c89b0e16))) (q (q (w 0x3c1476f4525805e 0x156e017878b0f56 0x7722aec7ef0f55 0x3cdc00b45d58b1a) (w 0x207c388470b8466 0x2d2242dc2270fdf 0x17cc5ab85410baa 0xc11a821311ce)) (q (w 0x18f4655819f0e16 0x216c388801704d2 0x5fc75b45d580ae 0x2d3c7c588b503ca) (w 0x15c1348227046a 0x17520f2c017033e 0x79400b86ad070e 0x32b242dc85b0e22))))) (q (q (q (q (w 0x326c2ea817f022a 0x18f447386ad16ae 0x216c6e1840f0b9a 0x1c2c388819f03ca) (w 0x175600b800304d2 0xb7c65685e313c1 0x16ac64d8f6b038e 0x48c2e5820d0e32)) (q (w 0x34402080e9064a 0x50c646819b104a 0xc1138233046a 0x15c2ea81c9002e) (w 0x2a9a385c11505a2 0x103c2d585cd0302 0x216e08a81231b86 0x40c153835b16b1))) (q (q (w 0x2a3422780e90bd6 0x5c113870b10b6 0x1c2e08a82d100ae 0x1541928ec70911) (w 0xc0748b6d0206 0x370c2078ea280ab 0x137c0c080550246 0x27a42444899822a)) (q (w 0x370c2078d3b1b02 0x3adc26980550246 0x8d43858b4f1132 0x15c00b82270466) (w 0xb44413811505a2 0x38e42284055822a 0x3fc08183e1017e 0x41402480a681ff)))) (q (q (q (w 0x137c2a284510be6 0x30a385c5cd1392 0x1c2c19280c388a6 0x4f40218c350b56) (w 0x2a340748c8d054e 0x6944a344538006 0x2ebc2e28ded0a8a 0x1c2e16e834d06b2)) (q (w 0x171428d8ded0a89 0x17cc38585e90bd6 0x2bac16c82dd1f22 0x2ba385c003064a) (w 0x15142f988998092 0x8cc29381431392 0x72400b8003044e 0x772293c0570baa))) (q (q (w 0x70c26988e7859e 0x84c293852b05be 0x172c2d5858d00aa 0x89c229870b0b9a) (w 0x5c02b85d50392 0x149e11a823304d2 0x149c563851b15bd 0x172c2d585cd0bd6)) (q (w 0x72411384530e16 0x9a400b80570baa 0x35ea293c2350466 0x5fc4734913834a) (w 0x172c2c685cd1392 0x24c674787bc91cf 0x24c422c8e8f0f51 0x180c126445980d2)))))) (q (q (q (q (q (w 0x11643cf8799041a 0x239c0a181c703de 0x84c15380d10082 0x10b42e684bd00aa) (w 0x1c2c2e585e31226 0x724229852704d2 0x8cc11380570baa 0xcca22cc235002e)) (q (w 0xa7c646817f059e 0x114c38585cd08b2 0x9a41138233046a 0x15c2ea81c9002e) (w 0x19542ea433380aa 0xccc02b845700aa 0x114e5a68f6e8667 0xb2e3c88e790595))) (q (q (w 0x18a430d866b0aa6 0x1d1436844598c5e 0x2ac43cf87a50f12 0x35c3a3445988b2) (w 0x1e22293c10d1562 0x1e7c3a387a517b6 0xe2432181928da3 0x6cc2ab85090a1e)) (q (w 0x1a432482cb0e4e 0x18a430d866b0da2 0xa4c22c85270c5e 0x7dc3cb40318062) (w 0x2f943cf41938f92 0x12f468580308597 0xc60018453169e 0xccc22cc8ab015d)))) (q (q (q (w 0x149e11980170006 0x15402b80310ba9 0x114c2e58d3b0782 0x89c00b80030666) (w 0x149c01782350466 0xf0602182a68063 0xc41f180e91c3d 0x114c2e58d3b1b02)) (q (w 0xc1138233046a 0x29a018c333002e 0x10c08281030256 0x772229c0e9054e) (w 0x126c05789571156 0x8d410981a5173a 0x16342f580550006 0xc42f485ab08a6))) (q (q (w 0x8cc11380170666 0x154c733874e80ab 0xbc25e86210d9e 0x103c45585cd1a16) (w 0x15415380d1015e 0x17ac2d5850708a6 0xc11382330bd2 0xccc02b85d5002e)) (q (w 0x22243e640558062 0x244c2a281430be6 0x17342f184d309be 0x113c42f840b0b96) (w 0x8d4199803100aa 0x72402b8017044e 0x101458140318baa 0xcce5ec878a80ab))))) (q (q (q (q (w 0x3dbc69c8d810905 0x8cc413845388ba 0x5c08a80310006 0x3fc42d83868a4f) (w 0x66c02181430a4e 0x5c1138233053e 0xa3207fc11505a2 0x3a41c3852788ba)) (q (w 0x114a2eac115054e 0xc400b80030466 0xb4407f85d5104e 0x3fe08a8031002e) (w 0x3adc0578afd190d 0x2d3c16882cf02fe 0xc402b8003046a 0x8cc1138017103e))) (q (q (w 0x17344b585f288a7 0x17ac0608afd1622 0x23b45458f1b0266 0x4ca2eac2d1059e) (w 0x173422183250186 0xc2ea813d02fe 0x114c22c82d1059e 0xc1138233103e)) (q (w 0x30e0188057002e 0xc44646803f1dcd 0x12042f1885f09be 0x15414685cd12a6) (w 0xc22e8f6f1a72 0xc447318c8c807f 0x77202acd3709be 0x2964643805508a2)))) (q (q (q (w 0x1562e5858d0b9a 0xa36001863d1131 0xa9c021810503b9 0x110e0178a3701a2) (w 0xf040814453814e 0x110c0ee80bd01d2 0x16342d5805508a6 0x296407f82130b96)) (q (w 0x30c01f828d190e 0xc411a822700ae 0x1561198269002e 0xbec1bc83551895) (w 0x15419282d90662 0xc134828d190e 0x15c01880c3007e 0xfe1198227002e))) (q (q (w 0xfa02ac35706f1 0x30c01780ff0dfa 0x1c9c7268720807f 0xbc31086cf1a16) (w 0x1c441138b4f097a 0xc452c82350186 0x15e02b803f03ca 0x79402b86e11131)) (q (w 0xc018835f007e 0x37a00bc233002e 0x1ce439b873f03ee 0x117422b855b0812) (w 0xfe48682a68063 0x3e2202bc5f1034a 0xb44139813302f6 0x1884367803081bf)))))))) (q (q (q (q (q (q (q (w 0x9cc62a84ab00ae 0x1c44721888d097a 0x117402480df08ae 0x2d3c00b8227046a) (w 0x3ada018c227046a 0x67c0368923116a 0x291c0a140318062 0x89c0cf806d1046)) (q (w 0x9cc5e4816681bf 0xc00b8227046a 0xc406f80ff9a9a 0xc62f88227046a) (w 0x37e11a822701fd 0x23c43408d911f59 0x15ac1c18e6d1032 0x291c0178e2300be))) (q (q (w 0x2ee45fc81ff106a 0x67c18d8ca902ba 0x8cc11a821301be 0x37e01885f1002e) (w 0x8d431e815d18a9 0x5c13940ff844e 0x7745738df683bb 0xa3600b823503cb)) (q (w 0x2e5c08781f71cf9 0xc6e404871100d2 0x1e4c3cb88dd0f1d 0x18e433586d10636) (w 0xc6e388802f0c42 0x48c6e1840f1ec9 0x5c18d8115070e 0x3e0c31c431b846a)))) (q (q (q (w 0x1c445e98be70e4e 0xb44153811501a2 0x2d3c25580570636 0xc113823502ce) (w 0x358c0cd813d0062 0x9cc06f80ff051a 0x35340f24031802e 0x5c11382350286)) (q (w 0x3fe7b387ac81bf 0x328c0248bb91a79 0x1d74369875a8337 0x32e46f68f190ec2) (w 0x1242c689fb0046 0x234c34541e5914a 0x10b478c87590ebe 0x141c54681e50bd2))) (q (q (w 0x4cc5db8b31114a 0x7bc0bb817f0186 0x223416882cf1e2e 0x50c68e89050092) (w 0x30e0cd8227046a 0x79606188a31e31 0x7960f28da10e21 0x792146c1a11c1d)) (q (w 0x30e0cd80c301be 0x34140d2808d0011 0x66e6d08143119a 0x27fc0cd81571e25) (w 0x9b44438da104de 0x45472940c38186 0x17ac21685ff05a2 0xc6e2ff86f083cb))))) (q (q (q (q (w 0x1b8a198c6d91449 0x37121e0c1430402 0x9cc08a85ff015a 0x9b45ee842d05a2) (w 0x110e7288b0c8813 0x1024004894f00da 0x7bc08a85070bfe 0x3b8c1688d61059e)) (q (w 0x10b40f2888f04ae 0x1a2a204c26d17ba 0x17fc20487c515e2 0x223c11582d1022a) (w 0x10261368bdd085a 0x20c12d85e31831 0x25dc13781330116 0x2812041c0090452))) (q (q (w 0xd541a789b91ca2 0x56c0f785ff05b2 0xb3c20481df02ba 0x141c68e8143111e) (w 0x34a422f422983ca 0x114e2f485a70932 0x96c07d80bd0265 0x2f613784530bc6)) (q (w 0x12642168d290885 0x14ac05e822b17ba 0x7bc08a85ff0452 0x56c447808302ba) (w 0x50c16882cf0812 0x1c840f285071a3a 0x20e3928ca3111e 0x228c07183fb12e5)))) (q (q (q (w 0x1c446c680830e4a 0x1c5438880831cee 0x35d440c40bd8186 0x148c5d68af481f7) (w 0x17c44518eab1ba6 0x33dc53d85ee83cb 0x1c9445281ef03b2 0x339c16784990106)) (q (w 0x2e8444782570456 0x328c2f8827304de 0x72405e40838e36 0x10cc7a940bd8e36) (w 0x3a0212dc3b10453 0x814061871508ae 0x3041da4409822a 0x2f42048b390b5a))) (q (q (w 0x20e16882cf0106 0x20e0418ca30781 0x17c442984571e31 0x2f604181430e22) (w 0x3060bb89d9194d 0x198c3a443c1923e 0xf0416744098ef6 0x30c0a183c19aca)) (q (w 0x1a9438840bd817a 0x2f438d8bb90106 0x2f44528f18817b 0x792221c0830e22) (w 0x1c6c12686cd040e 0x110c05e80830e22 0x1c44770824c817b 0x9320f2cd650e36)))))) (q (q (q (q (q (w 0x1c440f2871b1c96 0x35947c341e58106 0x20c78f44439ee6 0x1e3a229c1e5017a) (w 0x15440c981f70a12 0x2b3222cc02f0aae 0xc2453f455b9b92 0x175620785cc8613)) (q (w 0x182a321c9450b99 0x182e2a1804d116a 0x53c6518d190285 0x345404185f28cc7) (w 0x3dc68f46a58a86 0x1b3615182a717ba 0x3b9a368c6e10185 0x246c79585eb19be))) (q (q (w 0xb4464382a7158a 0xb3a369c2cf027a 0x32f427146f19ea2 0x210412b85c90632) (w 0x4a413682011102 0x293a378c6f1059e 0xdfa37ec143029e 0x31a2385c3810696)) (q (w 0x3bdc16a47458c3a 0x17cc010853f1236 0x1d3e2cf8b488e93 0x4323acc1151e39) (w 0x1c547498d6b053a 0x296409681150426 0x1d24136824d0e36 0x1c3a14ec2d10e22)))) (q (q (q (w 0x35dc325861d132a 0x7bc08a812d0e2a 0x51438882cf05a2 0x1c6c52c829d04e6) (w 0x1bc438c8711049a 0xf0609f83c0853b 0x1c9c2fb87590f01 0x3c441368213025a)) (q (w 0xb441e0829d08ae 0xa721e0c29d1eea 0x39c466d46f19eea 0x3c7c2f987498a7e) (w 0x1d6637883c10e32 0x328c3adcbb30285 0xf043ac8cab0ebb 0x314413643c18de2))) (q (q (w 0x1bc61158aef1d9e 0x1c842fb83c10e4d 0x3d8c393429d853a 0x1d662fa87248783) (w 0x2ef414e475f8e4e 0x59c79589d4853b 0x1f3645181288ec3 0x1c94411c5ff0e35)) (q (w 0xa7614e871890a7 0x794168847318cd 0x2206370845290b7 0x2acc135429d853a) (w 0xb3c11380c31a0a 0x4a468e875c9133 0x32ac35287990c06 0x1a9614e80c30e42))))) (q (q (q (q (w 0x84c2c688c10d69 0x34441358b490f5a 0xb3c3cc8c870a76 0xa7406185f3049a) (w 0x398a35ac6a50e22 0x395c66f85eb0fda 0x5dc79581670386 0x9ac00b82731e2e)) (q (w 0x30c3cc826b990e 0x1e7a3aec29d059e 0xb3c3ae860304d6 0x30c35286b5114a) (w 0x2a3c75b426b853a 0x1a961678f131a22 0x1e6406187cd190e 0x9ac22b8711049a))) (q (q (w 0x38ac15046b5853a 0x37c13682cf03b2 0xb4408a86b51946 0x30c13587cd08ae) (w 0x368414e426b853a 0x1b847ba81288543 0x774136445784d6 0x6ec369871883bb)) (q (w 0x5c78b82cf0386 0x77413582a10dc2 0x27da35ac29d08ae 0x1ad4443871914b2) (w 0xa7413582a10dc2 0x18c46818d388543 0x8d4695888704de 0x9ac22b81dd0542)))) (q (q (q (w 0x288c4ba426b853a 0x359406f826f185e 0x9ac5dc81dd0c62 0x11dc06142a1853a) (w 0xb4431882a10be6 0xa741358bb903ba 0xa8471e819a8543 0x2ee406f8d2f04de)) (q (w 0x9ac14e8d6503ba 0x31c407b891481bf 0x223c47c8c67156a 0x2b9415182a5009a) (w 0x284c6c989050932 0x9ac14e84430f9a 0x3aa0cdc0df0252 0x244c57282a51a0e))) (q (q (w 0xa865dc8515120a 0x1c9c06f87590251 0xa740cd812d0542 0x3baa06fc26b1426) (w 0xa745dc80df120a 0xb44135888f04d6 0x3c4a06fc29d0da2 0x8d44408a131b9a)) (q (w 0x37e14e826b01be 0x3bf20cdc01d1de5 0xff4092426b811a 0x1c5c38687270e1e) (w 0x50446f41258e36 0xa861fd8468853b 0x160a221c453005d 0x359402944538b3e))))))) (q (q (q (q (q (q (w 0x1c6038802e80a7 0x2b2a22bc5391809 0x18146c246318bf6 0x1ad62fc8e348c0b) (w 0x390a368c53f1879 0x180c58946d38886 0x1d762a08b7e8eb3 0xd22027c531009d)) (q (w 0x313414643498c06 0x1f363018b24851b 0x21b235dc5370d75 0x150c47045f58bea) (w 0x21b66b28aac8fdb 0x33c2305c0470c15 0x17f479648818bee 0xf4e1e98d0e910f))) (q (q (w 0x153a466c60314d1 0x2a34489454f8c0e 0x234e2fe8db08c0f 0x2aa2470c60112b5) (w 0x17f478746018c02 0x23e62988a4891cf 0x182a03dc5fb00f5 0x180c77a45fb8006)) (q (w 0x47e08f8c6e8c17 0x244e2a1806f1b49 0x1e743d98c9f1315 0x248e52583ea922b) (w 0xc6a498c4bf0fe5 0xd64618431b87f6 0x167c26982df0bd2 0x255e7178264929f)))) (q (q (q (w 0x3d7a4adc1ef1b95 0x1c9441181290106 0x2596096870e8253 0x1c343878f770c71) (w 0x4545c8896492e7 0x4b40978972930b 0x262e3af89738252 0x264c085843b0725)) (q (w 0xb8c38f862b112e 0x100c43088b10752 0x219c2fe811501be 0x2614230870d0c5a) (w 0x4b43878129025e 0x216c55f410b8252 0x1c94085898b1eea 0x42c40d89848217))) (q (q (w 0x454088410b8252 0x25cc4478f748253 0x37c08580690e22 0x51440e410b85a2) (w 0x1e042fe87848727 0x93c08a8e7e903b 0x329c786872690b7 0x122c0a281dd04e6)) (q (w 0x2f542a684a1094a 0x17dc42d86830d7a 0x42c0a080df05ce 0x173479281428a9b) (w 0x45445883f11672 0x24ac105485b8216 0xb3c78b8d2f02ee 0x42a458c10b03ba))))) (q (q (q (q (w 0x216a060c13f0182 0x82a42dc0df05ce 0xb3c2f9817703c2 0x1c6a495c10b03ba) (w 0x216c16849738c06 0x1c422a6c54d0d4e 0x247c085485b829e 0x22c6458871d123f)) (q (w 0x110c3d3892b123d 0x50c30188b11156 0x19f44848ab28887 0x8ac25d848b0936) (w 0x15046a48aeb0426 0xfc478f8ce719c2 0x4fc2d68b39159e 0x42c06f835f0886))) (q (q (w 0x247c06044438c06 0x153422186a68183 0x34441b81d48887 0x42c0ee82a7028a) (w 0x231c653454d822a 0x7bc0dd8c310a9a 0x328c16787111e36 0x93c08a813d0282)) (q (w 0x17dc393810b0886 0x37c6518a288887 0x19f606082ce8a9b 0x2b3c6a4847b17b9) (w 0x2f4c0a187111672 0x42c06f835f0cfa 0xb44393854d0e36 0x226233ec5f70c06)))) (q (q (q (w 0x2345198b391a72 0x3c5c5728d2f0286 0x1c9c167854d02ee 0x17dc221867d03ba) (w 0xb444b287210216 0x110e39086030e36 0x329c1678f1b1861 0x7740a0813d1946)) (q (w 0x15044b6454d8216 0x2ce4567822b15d6 0x9b406f835f027e 0x1c3a2fbc10b04e6) (w 0xb4408a812d01aa 0x232a06ac7150886 0x1c445e981150886 0x42c06a81dd02ba))) (q (q (w 0x180e06f835f05a2 0x15c33ec19d1705 0x42c6d086a480af 0x336a06ac60301aa) (w 0x30456781431946 0x246a301c10b13b2 0x23b465182a71d36 0x314c0bb85ad0286)) (q (w 0x2904167860303ba 0x1732352c10b01aa 0x11cc23d85f3095a 0x5dc0ae8f1b0bd6) (w 0x35408581dd05a2 0x2f4c43944ad8d4a 0x1c440f7844306be 0x82a353c14501be)))))) (q (q (q (q (q (w 0x12b406086a70a9a 0xe7c559454d81aa 0xb440a185ad0bee 0x3042a68ca302ba) (w 0x1a9406a810b095a 0x12b649d80d5859e 0x20c65585f70285 0x30406a8ca302ba)) (q (w 0x110c7af82cf0c06 0x93407f40c181aa 0x10b40688d270886 0xa9c0a181c30bd6) (w 0x17cc0f0889911da 0x7740bb80d50186 0x1c4406082cf0216 0x35406185f303c2))) (q (q (w 0x30408582cf03ba 0x210465285c88183 0x3047938e0b04ae 0x12b406a8083197a) (w 0x30e08581dd04da 0x32f406186f1103d 0x42c25680d50106 0x30c0ad832a8187)) (q (w 0x3540418cbd092e 0x28bc39340ff895a 0xd7c728891503c3 0xcac24f87a68657) (w 0x7bc00489770e42 0x315416882cf022a 0x37c060844301fe 0x42c06a8083197a)))) (q (q (q (w 0x32ac25680c302b6 0x30e25680d50106 0x1fea07fc0d50e35 0x1c7c0858a571296) (w 0x3fc06f835f1ca2 0x30439387210886 0x3fc12687111956 0x2adc37940c18886)) (q (w 0x2f404180490de2 0xc06a810b0182 0x12b205ec0c3000e 0x42c05e81dd0cc6) (w 0x20c65e40bd9b1a 0x20e05e80d5095a 0x42c0418d650e4d 0x1c6c2fc824c817b))) (q (q (w 0x7946e640bd817a 0x2f604180bd0e22 0x1c44085807118ed 0x20c05e82d1040a) (w 0x23045ca4083859e 0x1c6205ec7a70f5a 0x1d1429240c19b22 0x3065e980c08187)) (q (w 0xff435540d58d02 0x3fe2a18db881bf 0x50a085c90f1dc9 0x42c61341e597ba) (w 0x50c268875c8217 0x366c49b424d989e 0x6641468c130fea 0x125412681431a82))))) (q (q (q (q (w 0x15ac66c8500849b 0x14640cc883503fe 0xff629789ec8657 0x127e4878d4703d1) (w 0x15a42b583ab0acd 0x48a1d5cbd10a2e 0x2e0a256c1150202 0x13462f8803f807e)) (q (w 0x3cea2a6c2b11711 0x10408345f79df6 0x1e12020c0f101da 0x2e32076c72d0522) (w 0x1de2301c75d02fe 0x38c67e466381c6 0x1a9e0cc87f48d4b 0x592378ce810ef5))) (q (q (w 0x17c40a186f38332 0xd6c1a884fc8e8b 0x2434078475d8be2 0x17c424f8b828f5b) (w 0x11e02380f0893f 0x1fd647f819703d9 0x1fd240fc5f11745 0x1c03947f58be2)) (q (w 0x6540f64835800a 0x20de02f8bd30e22 0x31cc193810906d1 0x916122822490e7) (w 0x182244cc26704ca 0x1f7c3bb48b18026 0x231e40c87dd0c3a 0x2d6a40dc81b1e45)))) (q (q (q (w 0x22943d587af0fb6 0x246e7ca8794922b 0x1f1a48fce6f0ec5 0x24ae3b787910502) (w 0x1e8c3d7860b0f8d 0x15b427b86ba9277 0x348a254c5f10952 0x4d447946bb8fe2)) (q (w 0x23ce21987a48fe3 0x27da4a5c0690f3d 0x3b924b2c5e90afa 0x25b6088871100be) (w 0x206a4c2c61d1e45 0x38403a481b80d2 0x3a0451b89b11196 0x8bc059832e80eb))) (q (q (w 0x6400a81ea8167 0x10408040158be2 0x8be2a187108083 0xcbe446898d1939) (w 0x13f627e8b9d0a09 0x196e32d82e11f49 0x262e4bb88110011 0x1e224c9ca670f3d)) (q (w 0x209a4cac7910716 0x2f7a4d2c115191e 0x12f470049d58b46 0x27964ea84fc93c3) (w 0x1dbc3b58c610ee5 0x27ee10186e293d3 0x1222502c18512a1 0x2f3a511c40b1a6e))))))))) (q (q (q (q (q (q (q (q (w 0x212c38c4a298d2a 0x138a425c7130e3a 0x1f02519c3150aca 0x24463c7876d1222) (w 0x1e443c68d230f29 0xbc31086ef144e 0x35606a85249493 0x2e1c22584471905)) (q (w 0x2b542c685e6888f 0x3d4c38a4a4b8762 0xbc221829d14cf 0xec40dd81c31496) (w 0x123438e4443822a 0x10b437084870886 0x28fc38e4443970e 0x136451984bd0886))) (q (q (w 0x4f4216844710be 0x1c7c0e18c31170e 0x111e61887228887 0x2ec2221c4430386) (w 0x1d9c1d880d9088a 0x752222c7790e8e 0x335c35e864d00d2 0xddc21246bd8296)) (q (w 0x1c4c35e88b70efa 0x1af43b84377888a 0x1c441bb87b70f42 0x3ce429d860719b6) (w 0x134c24c8c1309fe 0x179c190858d10be 0x7bc25e8443128e 0x10b40dd813d0282)))) (q (q (q (w 0x70c618844b089e 0xda21bbc5cd170e 0x12344e14443864e 0x39ec151444585ce) (w 0x35c74f444b854e 0x1c3c22784ff9f26 0x11cc1684607889e 0x2ac44b646078c0e)) (q (w 0x1ede03a87708d7b 0x206430e8f931e69 0x287445e4947805e 0xb9c4e148bd805e) (w 0x28760178eb492db 0x17c402f806919c9 0xbc7c98a369467 0x20744938f70947f))) (q (q (w 0x207668e8a370e22 0x3dea525c2cf128d 0x36cc4f4881b0296 0x1b0c30d8d8b103a) (w 0x4a408a862b0c5e 0x1c4437082d100d2 0x7bc100820902ee 0x141c44481431496)) (q (w 0x181c59f8ea90bd6 0x206e4a380830b3e 0x125467681530fb1 0x251444247d98be2) (w 0x181c40d85e8903b 0x27a679f8f349037 0x3cfc744889d1ee9 0xe0c244489d88ba))))) (q (q (q (q (w 0x5fc455889c94d3 0x292c10482010e22 0x1a5c352489d928e 0x251a34bc3b1161e) (w 0x1a5c3704a4b9156 0x1a543524697843e 0x1cd445b874b196e 0x18c033883c916f)) (q (w 0x28441ca843b0802 0x3d641938d6d10d6 0xb9c34b873b0ea2 0x292c370881b1d52) (w 0x19fc1938d7c8877 0x1c4403481130c5e 0x12ec00182e111fe 0x10ec45b8dbb17fe))) (q (q (w 0x1b84754845d0be2 0x10ee40d849b1496 0x301c1f782e70f65 0x87c1d8862d10ce) (w 0x1cdc3df874d196e 0x292c3708ea90876 0x351221dc81b0936 0x10ec39587411452)) (q (w 0x3aa44a3808308ba 0x3e9a21dca4b1036 0xfac1f88c8b158e 0x2f3c1d8862d10ce) (w 0x1a5e39587710e82 0x1d4647889171761 0x16b440c85fd0f95 0x145428e87c50286)))) (q (q (q (w 0x18743a885eb0bd2 0x181c21d86970c56 0x20c4f4889d1036 0x1dfa21dc9471496) (w 0x2ce41938143158e 0xec43c283f1072a 0x1d0c08b8d311666 0x219c21d872d0f06)) (q (w 0x206c30389e90c5a 0x10ee52586e1113a 0x1dfc4848ac715b5 0xe5414383270f0a) (w 0x1d8c08b83b11b2e 0x181c39687830e86 0x20c44e881b1d52 0x51452586e1128e))) (q (q (w 0x195c13341178876 0x181c391821f0ea2 0x45c21d81451036 0x2e7c34a8d44872b) (w 0xe5439587410d2e 0x206c44e8a4b022e 0x11744a380831d52 0x290401741178c0e)) (q (w 0xe5630e81171032 0x1c5c21dc0830e25 0x1c341ca80e31116 0x17f62478ad4872b) (w 0x18ae39b89490f81 0x51462d8711124e 0x1b0c32e87e704ca 0x39b431c87050a0e)))))) (q (q (q (q (q (w 0x163448186e10bd6 0x181c2f48de3158e 0x45c520802f072a 0x19c1a0883c8caf) (w 0x31cc18583e700c6 0x1a942df88170226 0x1874398873d01c6 0x1c143f388190d02)) (q (w 0x1e8c08e80748d2b 0x18ac34a89490f2a 0x1c143f38e6d112e 0xbc48189b1042a) (w 0x35a203ac571122e 0x167c04a849709aa 0x207203ac25d00ea 0x18ae30389d70a36))) (q (q (w 0x205a34ac60715a5 0x1aec39a46978806 0x3a0234bc6970e72 0x1a963ca873d023a) (w 0x2d1a34bc02f0d2e 0x1a9235dc51513de 0x239c3c646a5805e 0x1d0620186010f22)) (q (w 0x1c1417386b71385 0x122c3a087390e6a 0xbc34b858d012a 0x1a5435d86e11206) (w 0x117403a862b0d4a 0x2cfc32b814304ba 0xe5408b8a410c0e 0x1b9445488648d2f)))) (q (q (q (w 0x5140a9817b0e22 0x2e2c3ec80951b66 0x1aec3708697092a 0x1d431589030d2a) (w 0x2cfc52086570286 0x45c303845d0be2 0x1eda03ac39504ba 0x1cec3d08793023a)) (q (w 0x9744d8821f042a 0x11744818095805e 0x45c5208075072a 0x18ae2b18488842b) (w 0x17ac10a85ab1591 0x9fc39d46578c0e 0x38c5d888bd0d2b 0x1a5e736809511e2))) (q (q (w 0x1d41ca845d0cae 0x195e2c681171482 0x190c26f8e830d2d 0x181c22e865705b2) (w 0x45c5208075072a 0x195e10a85ad0b1a 0x1a3c4028b330d29 0x172c1f88819012a)) (q (w 0x854520802f0cae 0x45c22e839500ea 0x45c4c680758e2a 0x41c0038ba6812b) (w 0x16cc16e80a30082 0x4ac3038cae842b 0x36421cac11700ea 0xe4c25c4657908a))))) (q (q (q (q (w 0x342c1c183150cae 0x1c44244830d17a6 0x3444b7898f05be 0x6fc3708103170a) (w 0x3ab456381c3038a 0x4ac22e85f11a12 0x254017811700ea 0x181c2f485a50bd6)) (q (w 0x241c4fc84b8838b 0x1f9c0ea8a55028a 0xbe431c87050c9a 0x122408183f11d4a) (w 0x342c16c835506b6 0xbc09585f10a56 0x11745e981c90b1a 0x14844ac83dc8727))) (q (q (w 0x16942f580950726 0x181c03a812b0bd2 0x3a940814393822e 0x14ac20682f906b6) (w 0x5fc10184890972 0x1c440a98cd30ac6 0x4ac22e85f10726 0x181c2f5811700ea)) (q (w 0x12542c28b9a86b7 0x26c1de845d06b6 0x45c03a812b195e 0xd6e30385e90b4a) (w 0x355c37e80bf0c55 0x51445643938be2 0x1d41eec0bf04e6 0x14a22c2c45d17a6)))) (q (q (q (w 0x12241c189590cae 0xe4c3888bd30b0a 0xef422e84971736 0x19342d28caf0136) (w 0xd6c2f7861b0c72 0x7140a18095005e 0x4ac2f585e9042a 0xd6e303811700ea)) (q (w 0x2d5402e80430a09 0x752021c7ad0206 0x5dc3888a331a16 0xe4e1368145029e) (w 0xc752805d0205 0xac1c980cd016a 0x15f427b898f05be 0x145428d86e10086))) (q (q (w 0x17c431c864d06b6 0x26c2d28095005e 0x8540e28143195e 0x1d409585eb0bd2) (w 0xe52021c607022e 0x45c03a81410142 0xd5451182de812b 0x4ac20784890bd6)) (q (w 0x17a42d5811700ea 0x10e04a80430c0e 0x1c8a03accb30e21 0x20643478a210482) (w 0x27245c986e1005e 0x181c5688143110a 0x45e02f8074812b 0x18742f888cb1562))))))) (q (q (q (q (q (q (w 0x253c24b41c59032 0x167c7208d691212 0x2064347814c842b 0x5321adc4d5029b) (w 0xbc1f88405042a 0x146c24d414d9726 0x17c40a689cf128a 0x8541ad840b08ba)) (q (w 0x2e4c01783f1080a 0x25437086070bd6 0x2563038ad10286 0x37b400f8f7f0011) (w 0x20d40a98b8d02fe 0x6840858ee50932 0x3b24391401f8be2 0x23c4136814d8426))) (q (q (w 0x352c24581571cda 0x154a10ac45d0be2 0xfa1adc4bd1a16 0x11742f882150932) (w 0x9ba01fc0430286 0x30a20a6c023029a 0x1404283814d06b6 0x23c401785f1066e)) (q (w 0x126424581551cda 0x60c22e80031706 0x50c00f8711007e 0x1884367845d0086) (w 0x3a6c153403f805e 0x60e7c9810e829b 0x10c303803f1e5d 0x20c797403f8e42)))) (q (q (q (w 0xfe0218607007e 0x50c00f8a550e21 0x193401f81850086 0xfe22e802f0c72) (w 0x2f4c3198f750c71 0xfc1688711022a 0x10c22e8143003e 0x3e8c388401f812a)) (q (w 0x6847ae802f0c72 0x4fc5ee82a3030a 0x10c303845d003e 0x25442bc87be803f) (w 0x273c01788190d1e 0x4fc16c818509ce 0x2cc4283852b0d8a 0x126c2f885eb0bd2))) (q (q (w 0x7c370804308ba 0x28da01fc607012a 0xd6e08a82159eea 0x2f7415282d101a2) (w 0x181c00f803f1662 0x79200fc0950086 0x27da01fc607120a 0x7c021803f111e)) (q (w 0xe4e4a8871e807f 0x117415181850e32 0x181c2f585070086 0x1efa1cac03f005e) (w 0x102e0178951141e 0x60a294ca0f0f41 0x1c440048bd301d2 0xa9c4e38a0101a2))))) (q (q (q (q (w 0x102c0c288df171e 0x84c0f28bdd0a52 0x141c021845d072a 0x181c2f4858d0bd6) (w 0xfc01788190c3a 0x4545344183803e 0x1c44034810f0cae 0x24744e3899d01a2)) (q (w 0x1b1446f82a70286 0x181c2f4849b0086 0xfc01788190c3a 0x2cca0f2c095003e) (w 0xe563e087bf1e86 0x17ac2838a0503c9 0x1a3c0c18607072a 0x25401f802f1032))) (q (q (w 0x1e8c698873083cb 0x1a3c0c181e50f42 0x117401f802f1032 0x181c00f8c67012a) (w 0xb24302892a803f 0x1a47a5403f805e 0x17a42d38e468307 0x20620f2c607003e)) (q (w 0x18746bc814b1ef2 0x12d408a81291b16 0x5fc104817705a2 0xb3c04185f103de) (w 0x60c0f289650e22 0x17a42d38143012a 0x1b843038043003e 0x3c8204ac0830e26)))) (q (q (q (w 0x1922094c2a30afa 0xb4408a81839696 0x1c445e98129030a 0x20c520809510fe) (w 0x7c2f4845d0be2 0x2e6204ac6070086 0xbc034872103ee 0x6140d087110dc2)) (q (w 0x17ac04a87170a2a 0x1342094c6070086 0x4a40f2c2a30afa 0x181c2f4804308ba) (w 0x1a450e4129803e 0x7b402f8a1c8593 0xb243888bf102ee 0xa9c06885f10dc2))) (q (q (w 0x181c2f485a70286 0x7e021801f012a 0x17ac28383930dc1 0x181c094801f030a) (w 0x2fca00fc095005e 0x10c2f581c30be2 0xb2204ac01f0c0e 0x34437087111112)) (q (w 0x7c30385eb1c46 0x120200fc0950086 0x7c58489451a6e 0x2c3c3da4043904a) (w 0x324a04ac7c50f7a 0x155404a41299a2a 0x1c5c2a2835f12d2 0x324a04ac383005e)))))) (q (q (q (q (q (w 0x1b7c30d80951aa2 0xbc09487050bde 0x84c28385f30106 0x148c56381bf0546) (w 0x247424085b30bd6 0x7c0a085e90086 0x3d9c53189da8087 0xbc21680958762)) (q (w 0x4a6021858d0106 0x20e415380d11ecd 0x20c017842d0252 0x274a021c7230086) (w 0x3e6c51a826b037e 0x1ef2021c0431a4e 0x7dc3cf87c511ba 0x1e22094c02f0326))) (q (q (w 0x47438641939d3a 0xe4e6d187228387 0xcfe19f834709d5 0xd1e08e840f0e19) (w 0xe563bf848d0ef9 0x122205cc330ed9 0x300225ac5f102ca 0x1bc38844d18a72)) (q (w 0x15e64168b628a53 0x33fc01c82eb0ce9 0xcfc18083b7075a 0x25fc2468c7306da) (w 0x248433f83270886 0xc0640c869b0bde 0xb3a19fc39d1a15 0x39a438943ad93b2)))) (q (q (q (w 0x11740568bd30e3a 0xc742698de7019a 0x342c7c9802f062a 0xe0c730431d904e) (w 0x12f408a8b6d0912 0xbc207831d081e 0x342c4138f93022a 0x33ac469431d8e42)) (q (w 0x1be454b8cbd0586 0x188433586cf0dde 0x16163928dd90e4e 0x1c5c08e84070e19) (w 0x10b417f85848b67 0x234a2c2cb6d089e 0x1bbc37c8a970586 0x12fc310866b0d9e))) (q (q (w 0x28544cc84d08c0b 0x181e4a9853f05e2 0x75438f814508ad 0x181c38c8bd3130e) (w 0x131c50b86b30922 0x248416388d3097a 0x19ac36786ef10c6 0x1c443e886210bde)) (q (w 0xbfc302871d0b0a 0x1c946ec872716da 0x10b42d98721005e 0x209c224844f089a) (w 0x220222bc5711f26 0x115c38b44c78b1a 0x2ddc63c82de88af 0x1816213883a8b0b))))) (q (q (q (q (w 0x2ca2303c4330dfd 0x20c38b461b8a7e 0x9b41ec8d728c57 0x20c093463383ba) (w 0x1a5629f89d08ceb 0x9ca34bc88b0e6d 0xae43a546a5927e 0x8c35242b98f76)) (q (w 0x296424d46bb86f2 0x289a372c9a70d2a 0x20c41346fd83de 0x1a4c5a284828e77) (w 0x6c35246939bce 0x2c3c38f46bb8d76 0xbc4cf88f10e3a 0x269c39186e50106))) (q (q (w 0x1b9410989fe8dcb 0x3b6438d46e594b2 0x20c01787418e1a 0xbc02487408e87) (w 0x1d46372845d0106 0x6543a180ad1951 0x11743a8815b1ade 0x47439e46e58dca)) (q (w 0x1b9460681428ea3 0x150c037815b0006 0x22e433784088ec7 0x15402e466f91aa) (w 0x3a9409283e116aa 0x382c3468d69026e 0x14041876302fe 0x7bc00186e5181a)))) (q (q (q (w 0x150c037815b03d6 0x20c1ec8d7080ab 0x3a94136825504ae 0x496372805502b6) (w 0x363c4268a3b1029 0x49445c866f0812 0x19d40f581ef0c56 0x150c372826d0426)) (q (w 0x95c319806f02b6 0x1402a826d0456 0x1560ad844102b6 0x1ec2092c34d1365) (w 0x26f209bc77b1526 0x4dc3298a931e02 0x4961a98124826f 0x34dc2e583e305bd))) (q (q (w 0x1d843858abd0196 0x7402a8049015a 0x64012815502c2 0xd540e343d98882) (w 0x34dc16f820d06ae 0x14ec0d685350106 0x24cc09b41ad8006 0x1c443158083005e)) (q (w 0x173439d83f10dca 0x1d2429d82d912d6 0x58429a8c5304ae 0xf64056826f0426) (w 0x154372844102aa 0x16840d686bb0672 0x95c3a4814318aa 0x14ec29a826f18a6)))))))) (q (q (q (q (q (q (w 0x11040b0815507b2 0x1b9400180ad0092 0x381c3d8413780aa 0x1ce20aac77b0f56) (w 0x1d0a0d6ce871116 0x133430d43d9826e 0xb7457685ca87c3 0xde44ff83390afa)) (q (w 0x12f43e6838311b6 0x186c34a84d309a2 0x18ac0fb816105ea 0x118402a87110006) (w 0x11061f087208813 0x2852319c6d70f55 0x4dc20a82dd074a 0x186c26982f50a7e))) (q (q (w 0x29c082465387c2 0x1b9475282710456 0x22bc0988125080a 0x17146e180050106) (w 0x14fc5a289b306a2 0x5842688653128a 0x236c00d861b05ea 0x5842688653168a)) (q (w 0x1024220412585ea 0x11746d3867507e2 0x117438d812519be 0x3a1c3194125824a) (w 0x15f42e542718aba 0x49434a816104da 0x12f44998812824b 0x664420814286a3)))) (q (q (q (w 0x186c26a81611ade 0xd4434a81250936 0x186c041802f168a 0xd461c183e10c56) (w 0x1c4413881f71cc1 0xd4402a8137024e 0x12f4041802f0706 0xf84372862b0c36)) (q (w 0xf7c6e1813080ab 0x25144fa848116de 0xf6422e8b1905be 0x134c092849b00aa) (w 0x20c17a861b0d2a 0x496056826e80ab 0x1204095834d08b5 0x2c544a986a5090e))) (q (q (w 0x318c6488f1508a6 0x2b46e1840f024a 0x15622e8055000a 0x432061c0830185) (w 0x1a4c09141259df6 0x117404180c3022a 0x23ea02ac6e500aa 0x1541ec40c38036)) (q (w 0x48e51e871a80ab 0x3bf2098c0031d19 0x8d44ba8dc7011e 0xc0368588826f) (w 0x6540ff8bfc84e3 0x2a445b3435182b6 0xf242ed43d98bba 0x285c33d8595102e))))) (q (q (q (q (w 0x188437c866b058e 0x18843678553098a 0xb1c2a585dc8793 0x10261f883ea87c3) (w 0x120a220c28d19ed 0x8ea229c4851ba2 0x16442fe445b98ca 0xc9c30989810d62)) (q (w 0x1504709455d8652 0x16461158dc68b13 0x28ca0c4c1891845 0x176e517844303de) (w 0x110206dc28901b5 0x1aa2144c1a10a7a 0x4ea220ccb7050e 0x37451b45fd84f2))) (q (q (w 0xb9c1fd83ec8c37 0x237c36682d08c67 0x194e04181a11872 0x202a14ac29504c5) (w 0x1b12337c0210036 0x4bc22946758342 0x29bc213469388ba 0x654021829c884f)) (q (w 0xece1d98ac28d2b 0x17c40f483730a09 0x32ec02887ec8a0b 0x285c1408a028d4b) (w 0x1aee009806a8d53 0x3cf2213c4270991 0x38c08944c9825e 0x1b5e29c8dee8d9b)))) (q (q (q (w 0x15ea385c185054d 0x182431d821b075e 0x144c36586c70d92 0x4c0db81730a96) (w 0x75c5da8305006e 0x1ae431c864d199e 0xd0c4cf88f10bde 0x309201bc48d09e2)) (q (w 0x113c241421b908a 0x16fc1628556860b 0xebe24689868687 0x1c8a289c15d03b9) (w 0x10c444144d189a2 0xb6420c442f885e 0x169c61b44198a56 0x8040fe81431702))) (q (q (w 0xe92218c2cf040a 0x12c41bc8a5b1622 0x68429e86dd03be 0x7c22f41df8932) (w 0x194c27a81df1956 0x2dd40d080f7171e 0x179c2f48c350a36 0x77e10282d10862)) (q (w 0xb42258c4030e49 0x3442d6820506b6 0x50c0ef8257054a 0xa720efc2cf0402) (w 0x20c21881df032a 0x8064b9872083bf 0xa7604188f70539 0x3447cb859f0429)))))) (q (q (q (w 0x85614e88f7054e 0x17ac1adcf1b059d 0x45410a4431827a 0x347c583421585a2) (w 0xb4421880f7042a 0x77c47b82a70546 0xeb207bcbb9053a 0x3dc2cf8c3514ea)) (q (w 0x8044bd42159aca 0x17341f8847b0e36 0xb3c0bf842d1aca 0xb4408a80f70286) (w 0xd6a1d6c5ad053b 0x179c0ef829d027e 0x1c8214ecd65075a 0x17ca1adc70d023e))) (w 0xd6c38d83ad803e 0x77c4fb84f31aca 0x85404188df0bd6 0xd6e07b829d15a2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,53174921293828390166853875139315179530),(10,1004399485672038535),(11,1121499123834839191),(15,16980386015),(23,1572993),(24,76171514118675878886400139),(26,6125438744705404038538038238920710),(27,21270163236108662985882585866734747686),(31,6490985163970653630572395663581216),(32,8117405149934361149586),(33,1139534413333717165),(35,102264984453263),(36,123160269013145),(37,557140121030885104059314028558),(39,1085496716772851885),(41,1139547611097399374),(42,136903090692231),(43,8670987650768647446701),(53,2877899250978160459782),(56,1121528813467213953),(58,1071984815761375278),(59,12215058583),(60,74961887318280646809354337),(61,563009333223759931),(63,916146356987535491015058538524),(65,1581239),(70,12550594707),(74,842243506848030812),(75,28253773912),(79,8117409665079062012051),(88,13577366650333038239821),(89,1099011912292016284),(94,599233709661082659456545456166),(96,12323479010008447451183),(97,8781650092566124880007),(98,6198826668829495689350),(106,8634112167672948588591),(109,53171716140775940716398939242125008902),(111,68725986557977),(114,189339732067392710180881670787870634212286181443747996),(118,9150422813657874776121),(119,1288072928499720217),(123,139101174456493),(124,121508115734677),(125,70372703862798),(127,932341891634380939),(133,71939757254711857418461353),(139,1071984815760588815),(143,7584096281),(145,15033630809),(146,1288168044376326176),(147,123158188458017),(148,5111766455643418251839085769793583),(152,8634008573885799587975),(155,133605830910135),(156,911232676960712175905661231149),(157,222104838832168),(164,1396182411850997801),(166,102815746982023),(170,623994323613987603633131610144),(172,5111756551216299013700069774164103),(178,71939572589096243238879400),(182,11142090152090762821673),(184,108207716328554185647472710),(188,126455515504777),(193,869220569424592910),(196,2535600817310994151401200980156456),(198,32340684347767820887670790),(200,32038452888361113923944458),(201,927847086555775009),(205,1094477526070321287),(211,68727262158908),(214,10552618576337215291457),(220,74962256289212361784426593),(224,190223229878298),(225,10201079841),(226,8597187133982877802528),(232,11142342363015744405542),(237,37480242601796606584487964),(238,136901748514982),(239,139101174456495),(240,1134969235685638192),(241,1117015865373171770),(242,74055672627484381597360298),(243,34456636623030742931537938),(249,14905478146905801613352),(252,1842034374364004401),(256,16107962497),(262,131954281685166),(263,8634112159971199967296),(266,1139547611231428795),(269,576519581544865862),(273,757657087291571744494617780242),(274,34456525915544701768908806),(276,563003285238669344),(279,16040714286),(288,22952173638),(290,34456525938062699905761286),(294,5030639291597622262490015802450088),(295,1310849),(301,563013181849952288),(303,59822521210098784730594229708680224808),(309,133603213631635),(312,8486434621845811880075),(324,9298240006267967332527),(326,1058470169796796589),(330,11437256077716543168539),(331,4612194984015327518779),(334,1139547609755033787),(336,12987084355170791555104),(342,1819489987075645487),(345,1094445086584299549),(346,1090000316467355818),(348,9298194926832661831741),(349,37478951172067865624117276),(351,1121523314097250473),(356,105558418251802),(357,8855365002462174257199),(363,222656742391880),(375,30830486416546749686562822),(377,7674777890850203615367),(384,38689869460746877939605518),(386,9335065933273478987933),(388,36271648864106050285371436),(393,1080987070435565772),(397,4464634536726974890016),(398,616566683710343768249052028961),(402,9187455941986816770182),(405,8892402629445760180397),(406,190222692925451),(407,15033966625),(408,134156727894237),(409,8265006121920630620221),(413,188023401234511),(415,8301976199303757439023),(416,1504253408134668358),(417,62481180045574414184449226366842839073),(418,2596455474971368998528150712025120),(419,1121520016836534305),(420,15200626076826045120544),(424,8892172917275381571719),(429,9335174003719671267480),(430,616567288468599684212614488240),(443,9335174021313803460781),(444,936862535504150670),(445,132503232192558),(451,123158188490785),(456,3542153209056389070920),(457,1098993770350174322),(458,8634112156672665083962),(459,70376529748066),(461,1080969475833340076),(463,1121530462735163553),(469,72846562340430664594727092),(470,16980492513),(471,109412398879118454434881615),(473,12766687287315035013139),(474,1139547611298791576),(477,16913399937),(480,16913268865),(481,1116998264395530272),(482,28110587830386968389304326),(484,21270183533374756071569075401499476008),(489,1094498969097560242),(491,8117526775161846710412),(492,34714856862288967906822732388116914377362596388916),(493,1035951069798907937),(494,6125867121832278753132629807456270),(496,63144820487807105766540395606845128760),(500,1053955569616740423),(510,623994324130717185556459651244),(515,1085491220153868441),(516,22953009234),(517,8634112154473641828406),(520,111225787599529898595065903),(523,1117014218186694808),(524,5030631864561960149496120747589784),(525,62476312257366017395436919340032163912),(531,139104396075184),(535,213311766110280),(541,1581110),(542,73450914551758589800177839),(543,1837537373954220104),(544,4464359791306953932825),(545,1504261104783187982),(546,108203325485551235583762511),(547,139104932954226),(549,102815746982031),(552,139103053611165),(553,8302034753246746378393),(555,74962366933647457871380513),(556,7464550728467797665528642026471471),(557,544749839051600474697813344396),(563,108203104088588605979025455),(574,126452427849807),(591,623994324019996187068288327850),(595,891425031574052344718489354278),(596,4888642615820127154968210158518447),(598,8117432168233254944801),(599,128106460790951),(600,16643727385),(602,569520126145240954462455267481),(609,13208413748962376736809),(611,1103450635766685788),(612,8302034746649475555481),(613,1860055372090916890),(616,1058472919313989746),(624,1117024664621465777),(630,8781442906089055207470),(631,6774948804663724149900983698849871),(632,576519582752784426),(638,8781708649256550039720),(639,12886179869),(642,71032730835097308901007530),(648,188024206712911),(649,1121523313359118511),(658,3506368),(659,1139547610023583904),(660,113809051148334),(662,76171219020329538498928782),(676,13651712129607257571410),(678,576529476142719026),(679,36574175444400737622622240),(685,9187573055923462873261),(686,21270183518516150094923396337096605702),(689,130307833077937),(692,8781713157805590585550),(700,73450914353572713774268550),(704,132504104607790),(706,1094503917571219660),(708,1040455772025577647),(712,1094498966547374226),(713,76171219020334487509377181),(716,63140926257734053179022696360545189960),(718,921139219441970303187357696050),(729,8892344075502839111713),(733,63145794043468081231188187460934246448),(736,842267148361449518),(746,136904768757913),(749,827011350129533536353361985615),(759,3473536),(762,563016481592770585),(763,104581381609634148211720284),(765,8191286714466965872779),(766,14905225946975600705561),(768,9335043359741414219832),(769,1040455770481967273),(770,1139543212648366280),(771,68727597703248),(772,213856219643910),(773,508960090113040416),(774,1139547609419579592),(775,213308745809960),(776,792352656434416219274722344992),(777,222652312666118),(778,224851335921670),(779,224853617901608),(780,3449143),(781,8590196755),(782,3514655),(783,3547451),(784,3383424),(785,1666430276136091730),(786,152283568488454),(787,3514649),(788,3383583),(789,1499200),(792,11806479192865622130720),(793,1540297599927197775),(794,71939646596776408078729384),(795,220455571390504),(796,3539072),(797,218258695880776),(798,1004405532986228875),(800,17531121683048928624328710),(801,136904768757964),(802,579418204928159529598537957390),(804,216198623455870990),(806,3547439),(807,9335106467319795687581),(810,113258287980576),(811,8634112124784478904334),(812,2029367054480852729894),(813,20872487000),(814,3547447),(815,37781330205425513064038426),(816,3416379),(817,113262180548635),(818,563016481593065532),(819,1049461873043996824),(820,11806479192865622130736),(822,4888650045273050160963861810184224),(823,1058448728514551943),(824,3547457),(825,123710025179329),(826,1103511113872875695),(827,3285347),(828,9298276039463033012434),(829,224306009833544),(830,71032730835096759883374730),(831,3481935),(832,3514703),(834,7969817691493806317718),(835,23287037978),(836,132503701938349),(837,4722884450159281504288),(838,13356163207),(839,3514711),(841,1013430876330533017),(842,9335142496114465693869),(843,10552591536044666003482),(844,1116998272919207993),(845,3514715),(846,138544975380512),(847,1139543212648145069),(848,8929296118144344219787),(850,70730351734178520023523470),(851,601709892007997351097147957386),(852,1012673642373899722721193164832),(853,68725987016736),(854,102816082534539),(855,68725986951200),(858,1585335794821431328),(859,3449191),(860,3481959),(861,2878011856362208878602),(862,10552596058889974833184),(865,3416427),(866,134702725243050),(870,19193618446),(872,1040445325188653191),(873,8265145753304180457519),(874,222659225526348),(875,8966176092742692946054),(876,133605831188693),(877,102816485367922),(879,3449203),(880,15101321294),(881,1004403334030155945),(882,113812004331655),(886,8590606406),(888,1008908579703095328),(889,589330491578065396123341004968),(891,16040878255),(893,563013732679901244),(894,797207507151290400),(895,66526963794000),(896,76171219038350535755694252),(897,576529479565672540),(898,3440768),(899,12766281919373274669134),(900,8590655558),(901,12550619179),(925,15033884705),(928,15033630848),(930,581901339926824181354634535080),(935,9335174031211019190449),(936,1116976278525190177),(939,8523238035800989048979),(940,12987016787981637378080),(941,9335174029561348587688),(942,1058470172212961421),(943,16913465473),(1001,14832836817),(1002,71939720343209862184943754),(1003,132504104575136),(1005,9150621011627119288416),(1006,576496490458251296),(1007,19193618464),(1008,157236672864315),(1009,10552654605132086648897),(1010,12550815771),(1011,3449209),(1012,1094503917638443206),(1013,13872496542763753201752),(1014,70730351734178520023285898),(1015,12953485358),(1016,554655172680722377555208978568),(1017,4722911475602852986905),(1018,70730388533078430749868174),(1019,576514084792041504),(1020,9298276029012973985824),(1021,576514084523606048),(1022,4722884455657577693222),(1023,544999334170386520),(1024,1117024664621293736),(1025,74962256325246109491986630),(1027,128656485195914),(1028,3547423),(1029,1058448728514674830),(1030,11142297321521979711530),(1031,100617059221639),(1032,100617059246215),(1035,576527280542253112),(1036,3506304),(1039,8892375601248845799566),(1040,100617260548135),(1041,15033442425),(1043,15033958433),(1044,576527279267119136),(1045,8781695141206178521223),(1046,1094477525801844870),(1047,11437526296992653131814),(1048,5111781311226268831380321414504648),(1049,1062978716488294539),(1050,13825630351),(1051,8781578023424933281807),(1054,373840555345526790),(1055,9335137999664885547210),(1056,1121515066753458342),(1057,3514721),(1059,132504104542368),(1060,1071962826737049773),(1061,69520835506098661749022734),(1063,102814874558598),(1064,1117024662808698958),(1065,16644833409),(1066,563013730599182365),(1067,37783101318056363772248104),(1068,9150512907648506642489),(1069,100616656707630),(1070,1139534414675706009),(1071,139103322218696),(1072,188024609194009),(1073,3481903),(1075,3449175),(1076,63227824660512),(1077,48383209504794),(1078,9335174030111171772494),(1079,65289373713512167852114054),(1080,4722830383870988599310),(1081,104584406303642404625440801),(1082,106114617548960),(1083,1117015865104736310),(1084,2892119),(1085,3416445),(1086,9150593972441799458873),(1088,563013732679901276),(1090,139104933011672),(1091,544997684231667760),(1093,157234525061145),(1094,15033630753),(1096,1094504467595583658),(1097,15973753039),(1098,1139543211977187537),(1099,3416411),(1100,767557280882864818791282458630),(1101,9298280537558256320614),(1103,1950161454934532121),(1104,75264155680195898076684457),(1105,138555109933185),(1106,136355549806721),(1107,1085494517078286505),(1109,15101075609),(1112,1751939288917991434),(1113,1004405533523173545),(1114,1040432130981970062),(1116,1135009371148263485),(1117,8781492448434473517195),(1118,8929278087250810765338),(1119,13208413754460270542886),(1120,8634112177563386011744),(1121,134702188167317),(1122,1008919579114192929),(1123,7084387464207929835552),(1124,9150670557827942441133),(1125,8590196750),(1126,37783396483986388673036367),(1127,65289373781066162262687878),(1128,1085498366644265136),(1130,138553498763357),(1131,1135039063399211180),(1132,131956429463761),(1134,576529479498555471),(1135,1089973926376145066),(1136,1042418959786412277015595376678),(1137,37783396497502685851615297),(1138,5111781311226268831380319266767016),(1139,544997684231733304),(1140,576527279736946744),(1141,8781650092015765012561),(1142,98967926169768),(1143,1918659564040838266886),(1144,3416435),(1145,1135020362305347662),(1146,9150639008432972570679),(1148,9335137998015013961932),(1150,13651153631026661179442),(1152,1085466478122492076),(1157,13208332681418425950255),(1158,1071985919098314891),(1159,1071985919098216587),(1160,6490985162157264901185089604812832),(1161,932341891634372743),(1162,7626800101776549316084055187292256),(1164,1139544862318485724),(1165,1117015865776078881),(1167,9150449853955188408377),(1168,3481963),(1169,76472675203001666429788216),(1170,11585073225236054728730),(1172,1103514961828012178),(1173,9150666030035837517881),(1174,9298276038911934242894),(1175,1085491220020134095),(1176,38690090848697357735084057),(1177,131953072807985),(1178,14020088508102268911676),(1179,9298276039463032750258),(1180,1085496717980688557),(1181,74962256262181963698995232),(1182,7084252354570109820987),(1184,131954281717937),(1185,74962293218737005958660296),(1186,136904298930380),(1188,13872528070710124806169),(1189,1080977167783157775),(1190,1121515067424448672),(1192,576520133112619050),(1193,123709286916303),(1194,1914056233065988110),(1195,11438053213201253146639),(1196,132506252378321),(1197,1071952929722081295),(1198,1094477526070509718),(1199,1013431976446238880),(1200,1094477526070542490),(1201,1013431976714641568),(1203,1080992015553249452),(1206,13208413754460270772303),(1208,1135043461982658740),(1211,100617461899411),(1212,50582501416992),(1213,576514084792107040),(1214,70374918864922),(1216,3099408829990284967942),(1217,1071983718934585510),(1218,1932146505192570894),(1219,13356005721448725102671),(1220,1094477526070419594),(1221,824258249356419210),(1222,12953297049),(1223,123709622419609),(1224,1085498363892015185),(1225,1080990368231456839),(1226,8855365002463449587776),(1227,1558314197057093658),(1229,29058351118),(1231,3408000),(1232,71939757254709658328088714),(1233,100616656568455),(1234,123157047746593),(1235,16308986039),(1236,76171292834334579537576138),(1237,837765199746654355),(1238,576493741612089370),(1239,576493191252230170),(1240,70372502724658),(1242,4722875425365424463904),(1243,136904701575369),(1244,569519823360496332880223518854),(1245,1035928531555958952),(1247,136354476007629),(1248,1067476821644869837),(1249,13208413754460270772294),(1250,19260964946),(1252,136904701575337),(1253,927853687049093319),(1254,8966176093294126809288),(1258,136905506963637),(1260,9335174031211019157681),(1261,576524531696025650),(1262,1080992019110232231),(1263,190221686227003),(1264,1612416770911297606),(1265,373842204814802950),(1266,75264598460616408066244776),(1267,74962293209729256948105416),(1269,73752592536779443454320793),(1270,8781713157805590560972),(1272,1085473625149415592),(1273,1504246261309030447),(1275,1053945129088696492),(1277,1085490118025142441),(1278,1121528814205984976),(1279,12282380423),(1281,576496490458316832),(1283,132504104632497),(1284,1135043453593067613),(1285,19193397277),(1286,133605831123122),(1287,70376529748018),(1289,16175128798),(1291,1842040971433844776),(1292,9187573055923462873301),(1293,3099408830539973672970),(1295,1558314197728223261),(1296,15435685959),(1298,134156727894228),(1299,576496490189815840),(1301,12618861024294575112224),(1302,1049465722005545138),(1303,563012083009585200),(1304,22952960088),(1306,133603213631642),(1307,8590196762),(1308,1085495618804547756),(1311,12886179866),(1313,3099408829990217859078),(1314,378345804442165266),(1315,1085463729074946190),(1316,614090803521092522910729764896),(1318,157235464757274),(1319,71939720181063231424790694),(1320,65288746488181016082055303),(1321,195171434831948),(1322,11142914397693721042986),(1323,563012083009781840),(1324,15772401871),(1325,15772426447),(1326,75264524673637914204815560),(1327,157241840361498),(1328,190223900885021),(1330,66498742309027761852973196),(1331,102260756070432),(1332,1013430876934242385),(1333,114852675792886373922201692),(1334,1085498367919333575),(1336,76171477315286115515269330),(1337,188022394576903),(1338,1139547611231772903),(1339,1094504467595583690),(1340,7627107077052457967525339046019156),(1342,222108463186019),(1344,134702188298408),(1345,1071983720075436198),(1346,8966180598543021744334),(1347,4722803382616404000794),(1352,96718677800186443045756969),(1354,1540287703315791951),(1355,7708107968796173888456230609363004),(1358,13577366650333038387277),(1359,76473487400253687496032457),(1360,9298244509318174605513),(1361,74962367014719950362837190),(1362,133603213631654),(1365,842259452384067718),(1367,16711065689),(1368,157235464757280),(1369,15772475614),(1370,1085496717980852429),(1372,1121523315976560841),(1373,12618861020996040220698),(1374,136903761952921),(1375,16175161566),(1376,136905372664009),(1382,1121528813870252205),(1383,9335174029561080225960),(1384,139104932823221),(1386,576524531696156754),(1387,842273746773524627),(1388,136905372663977),(1392,9335137998015416770772),(1393,842273747645841542),(1394,842273747646120104),(1395,1040434330542112918),(1396,1085498367650693201),(1399,136905506881717),(1401,1121529911972421813),(1403,12765561273608269152262),(1404,16174817326),(1405,76171514199768713013887148),(1406,1004408831453962393),(1407,1058462474557808840),(1410,133605830910133),(1413,134702725243034),(1415,1666395091227172914),(1416,123160135016604),(1418,1121529913046376658),(1419,76171219038350535755956427),(1421,109962438434953),(1422,1094477525197996179),(1423,50583038287886),(1424,136905372786904),(1425,133603213394067),(1427,13208332681419164295238),(1431,136905574113449),(1432,76473708765688922161709228),(1433,22952173656),(1434,235850546143264),(1435,1094477525533565062),(1436,139104932790453),(1437,9335174021314206367904),(1438,1040445325121503367),(1439,139104530170037),(1440,139104530301109),(1441,576493741612023834),(1444,1139544862251368625),(1445,1581105),(1448,131953543487662),(1449,37783396502006285545832488),(1454,102816082509963),(1455,76171514199768713148104873),(1456,508942496047685664),(1457,1058448728716075162),(1458,1094503917571096746),(1460,11806479223652350337056),(1461,27179311110),(1462,123709890822301),(1463,8302034751047790559389),(1464,139104060448981),(1465,133605831155925),(1466,129205167055002),(1468,37783396483980339681173563),(1469,14564352146),(1470,69520872399639044158505094),(1472,133603213615274),(1473,8670987650768647307402),(1474,990879889489027212),(1479,12550750355),(1485,8966135548799832473746),(1488,127005875363990),(1490,71939609680754869359984774),(1492,8781690629910171271334),(1493,231450889044006),(1498,576487143736950822),(1500,16174817453),(1501,1071983720074961031),(1502,16175055055),(1503,8486511180284925698087),(1505,8302034751047723122845),(1507,1139540460647653546),(1512,1071985919098724522),(1513,13824811023),(1514,1504258905759932430),(1515,70374046162976),(1519,136905574211810),(1520,1085496717980573866),(1521,12322934001327489499150),(1524,927847080649941007),(1525,55012618834602977764950150),(1526,1094477525533655194),(1527,842269347921674374),(1530,91281500304216125042147366),(1531,1139547061408858292),(1533,824256600088977543),(1535,8781690634858308878470),(1537,1035933472713662528),(1540,14832787602),(1541,9335151511013455913098),(1542,71937949244090909535092874),(1543,9335169526511208620205),(1544,9335124487216131694765),(1545,1139539913509036205),(1546,102816082665626),(1547,842272098110210202),(1549,8892330556458291216526),(1550,102815948431406),(1551,8892402627797768110256),(1552,10469777501),(1555,8670987641421523443850),(1557,15704121419),(1558,138554706436213),(1562,1139544862251368620),(1564,1058470170803527855),(1565,114910240563337),(1567,8781690634856295686279),(1568,1071953480082710663),(1569,1004399485672153223),(1570,1004403334030155942),(1572,1099011914573766837),(1575,1085496717980590253),(1577,1121530463741853863),(1578,76171514204273412018700455),(1579,1035911485299933273),(1580,9039746863817274048646),(1581,1067475718978773158),(1582,12987016787981905813536),(1583,932356183070220359),(1584,13577348635934797389872),(1587,139104396075228),(1589,1121528814205984944),(1590,74962293209714411527602344),(1592,139104597450987),(1593,1558304301116940314),(1594,1117024664621359272),(1597,1121523315976298665),(1598,5030631864864080928426838770172072),(1599,954879133305340103),(1600,596759038692839543301761269936),(1602,584374197137547169209099985036),(1603,15503966415),(1604,1116994972370542650),(1605,1116992773347287094),(1607,106114617516192),(1609,131955691233486),(1610,1135035757279961163),(1612,134702456807590),(1620,842273747377684630),(1621,15772401839),(1624,1085491219280551951),(1625,1071984816164249742),(1626,8781699616766715854990),(1628,127558382452825),(1630,15503966383),(1631,9187582063122851659957),(1632,65289373713512167852114057),(1633,7969808679346547925128),(1634,927841582420713487),(1635,3099395317540457693199),(1636,8117486221324924985492),(1637,74961998034765641493454996),(1638,123159866613912),(1639,13208386729564038815782),(1640,16175194158),(1642,130305752514731),(1646,1135033563760001095),(1649,896344757853309730557782392874),(1652,74962256325246109491724454),(1655,1103480874954039442),(1657,1053965470992777249),(1658,133602945179814),(1660,9150639029324163661929),(1663,1630361895557521450),(1664,85772310077578),(1668,139104395952301),(1669,131954280636463),(1670,1139547061408899245),(1673,136347831410803),(1674,15101190319),(1675,1035933474257379361),(1677,9150404784419448447030),(1678,12953444521),(1679,111612980969628),(1680,623997044361407791259945992392),(1682,129205167063215),(1683,133603213631658),(1684,1058470171138973835),(1685,133603213631623),(1686,842273747176325270),(1687,842273747176317063),(1689,1035952721415782575),(1691,16711819465),(1695,1558308700170084378),(1699,76171182144862937689759914),(1700,127005875388591),(1703,123708011577497),(1704,15503990991),(1705,1396218146784215095),(1706,576504187979350030),(1707,100617059377302),(1708,102816082665619),(1709,75264598474125007253766312),(1710,126447528566823),(1711,126456051392551),(1713,102815948316811),(1714,139104932995265),(1715,75264524642109965081100456),(1719,932341341542989959),(1727,1504258905692782639),(1729,1139544311555645621),(1731,11806492703664571342873),(1732,1008919572671488015),(1734,1581089),(1736,12323479009999991726094),(1737,1139543762806513837),(1738,224306882355276),(1740,1013431426757140633),(1742,1035911484024561697),(1743,544971292731113504),(1747,127005875183751),(1748,837770148085809267),(1749,102816485163155),(1750,102816284008587),(1751,190229135458363),(1754,842273745901011078),(1755,1914089222441812010),(1757,8523413698178970861711),(1758,589330188498078278923557355655),(1759,8781474434586323828871),(1760,136905574195431),(1761,136905574064281),(1763,133605830836370),(1766,16175055023),(1767,792729753094307879),(1770,65288709594695068021751942),(1771,576519583088377935),(1772,136351656190009),(1773,8302034753247350784207),(1774,136904768585881),(1775,1121528812057993369),(1776,9187564039927511089312),(1777,139104933011676),(1778,13872496542763753201720),(1779,9187491980683265704093),(1780,1837530776011939919),(1781,222654258888719),(1784,104580938887724695827374139),(1785,8781713157803979694253),(1786,1071985917487882413),(1787,76171514204273412018692263),(1788,1035941176878358592),(1789,1288165843339771936),(1790,1139543212849725616),(1791,100617260572810),(1793,936862535235256395),(1794,7261399777570449922909246547361830),(1796,190223229730842),(1797,1089973376687399081),(1798,1094477526070108243),(1800,9298023757610289201184),(1803,102815948292142),(1804,1071984270166507591),(1805,13208332681419029930031),(1808,211692274780995598),(1809,130304678666394),(1810,8781582520977380917383),(1811,1099011915513651410),(1812,129205167022126),(1814,1071953479478657070),(1815,130845172359183),(1817,28790423634),(1819,136905506840755),(1820,136903694819497),(1823,139104530211029),(1824,1139547611231699156),(1827,106114953109676),(1828,19194306592),(1831,16643792985),(1834,102816216883354),(1836,106114953125934),(1837,222654258962447),(1839,19261186136),(1840,576522881690370096),(1841,67103537386355034053369998),(1842,9298240005716868702286),(1844,4722830383871055749134),(1845,8590196765),(1846,3408064),(1849,133605830647955),(1850,589330187723265483283046154375),(1851,16912228445),(1854,131951865233435),(1856,8590417952),(1858,12483297312),(1859,131953878499355),(1861,70729798237268071574225031),(1864,70375657111631),(1866,4722848401019082498074),(1867,562985691509022752),(1869,10470252679),(1872,1094503914617938054),(1874,12483518599),(1875,9297978721614015414304),(1876,1523739),(1879,1396218700231008294),(1880,4464621008333423632416),(1881,1094498966547349657),(1882,8590147598),(1884,4722884429816101527578),(1885,623994324019996187068489908396),(1886,100615582834826),(1887,133603213615258),(1888,8855491110951476633678),(1889,136349642858551),(1890,1035930174178779194),(1891,1121528262638026956),(1893,1666395090622832695),(1894,139104932921458),(1895,136905507012789),(1896,74962367014719950362878150),(1897,106114684526745),(1898,1085473625149341856),(1899,132504104632480),(1900,8590729241),(1901,128655343083563),(1902,9335065933272942092441),(1904,16644055137),(1906,1058448728514699406),(1908,100617193595030),(1910,105561236906039),(1912,1771099123350495248398),(1916,1103514962163581098),(1919,76171477058537498595442720),(1921,1053939631262097546),(1922,9298240005718076661856),(1923,1841998087929872399),(1924,8781708649256550097035),(1925,139104395731064),(1933,1080994214576505000),(1940,927825094242934862),(1944,16644243545),(1945,132504104591520),(1946,157242646298656),(1951,10470228001),(1952,10469515297),(1953,1053925883809448025),(1954,1035913683047768091),(1955,106114751733806),(1956,1504328724748296206),(1958,132504104468526),(1959,190221686292539),(1962,1135030259722166361),(1963,14899863727),(1965,1414224295265525786),(1968,128650578813027),(1971,70376462450714),(1972,16040943662),(1974,96718788444595699669467183),(1976,1117024664687747178),(1978,16644964481),(1982,792356585258758943291015036960),(1984,1121523865665396945),(1986,1094477526070435974),(1988,842272097640358027),(1990,131956429406289),(1991,8855473083357954695207),(1993,12886179873),(1994,1117015860943790113),(1996,9150638968851158327395),(1998,157785422118938),(1999,563008782595530781),(2004,121509860958346),(2005,111834272426520866441510962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25146ed8bd30c91 0x414099801f0e22 0x21c0d4851b00ba 0xd6c494829f000e) (w 0xb3c0c2811503de 0x2b442d588df05a2 0x85414e85e90bd6 0x4ce07b81df0106)) (q (w 0x3dd46af89310e39 0x20c390870d0e4a 0x4cc0ef87110e26 0x1864757429d8106) (w 0x444710862d030a 0x196c132435b8296 0x2f4c29a8ec306fe 0xd6c02f8f311962))) (q (q (w 0x4cc21d871d0296 0x1c4408a829d003e 0x1c6c14ec2d103be 0xd6c2ff874086b7) (w 0xa760998725053a 0x27dc59882571869 0xdfe2ff846c86b7 0x1c6c3868ee11db1)) (q (w 0x7c50944318266 0x60a236c29d0862 0x35445e98115030a 0x60e0ef8711053a) (w 0x28dc428804b1ee1 0x105c0c182a701a2 0x354420c8bd30bd6 0x3dc61a835b0b4a)))) (q (q (q (w 0x11b408a829d0266 0x12e0ef8711003e 0x1c3c39280d70881 0x2acc02541338e1a) (w 0xb44218801f053a 0x5dc74d81628097 0x77c1678083131a 0x2bf42f941638096)) (q (w 0x60e02581df05a2 0x14ec7c68bd31095 0x2d214ec7110a72 0x230c4df80cb1d36) (w 0xa7614e8c350a56 0x18b43b48bbf1755 0x398c1c1810d150e 0x10b406880b50036))) (q (q (w 0x7542348bbe86b7 0x18bc31488630d46 0x1f4c731805f021e 0x15141ad80cb07e2) (w 0x347c2be84b70a06 0x17ac2f3842d01f2 0x7bc388898d053a 0x58c0688afd022a)) (q (w 0x82c0be817f0306 0x22941518213171e 0x2d4404188df042a 0xb4409782cf03be) (w 0x21aa07cc04b01ee 0xb4408a871b1c9e 0x237c10a80f905c2 0x2d44068812f0106))))) (q (q (q (q (w 0x12c16781df05a2 0x14ec5e98ef081f3 0x3e40c2804d1e06 0xb3c0f781df0e22) (w 0x60c06882d1022a 0x27dc14f8bc6809b 0x82429885590286 0x3dc1678183009a)) (q (w 0x357c32c404d83be 0x1c4c3248bd30a7e 0x7bc38885f30106 0xa9410982a7030a) (w 0xb4408a8afd009a 0x12e0ef804b059e 0x13611082170319 0x1c541dd804b005d))) (q (q (w 0x1eea07bc71f0316 0x208a07cc7a70bf2 0x98c7618725025e 0x344086862d0c32) (w 0xa8c1538d650426 0xf040b1c115005e 0x61412780f71db6 0x60e038875e82fb)) (q (w 0x61476d816302fa 0xba07bc0f7049e 0xf0207bc0f70876 0x17e43ba41639aca) (w 0x5f601780830ed2 0x20340a58bab0c8d 0x95c6e080f902fa 0x7bc10988a30286)))) (q (q (q (w 0x3e601782070412 0x3e44118f0b005d 0x4cc38940f981ee 0x4b40978d650106) (w 0x3e41688213005e 0x60c168412d805e 0x3e601780f9025a 0x2d4411e412d8776)) (q (w 0x3dd401780830e9e 0x12c09680f90392 0x214a07cc12d005e 0xb3c017412d9aca) (w 0xdf207cc0f9025f 0x93a099c535073a 0x1c8a0bec3c10306 0x7c5de41838b16))) (q (q (w 0x5f20c5c71902fa 0x62c096c02f025a 0x6366c989f68317 0xbc5a089f1025d) (w 0x2f4c79f864883bf 0x50c59f844f0992 0x7c01781ef0ac6 0x4b40ef85210a46)) (q (w 0x5f407b818b06be 0x1a458f8644842b 0x161c1d382d3022a 0x2cfc216844f0096) (w 0xd7c01780f90b4e 0x50c0be812d0316 0x5f40ef8523042a 0x74c4c2864a83bf)))))) (q (q (q (q (q (w 0xb3c08a81ef17a6 0xd7c07b864f05a2 0x634096801f0316 0xbc0e480f902fa) (w 0x2cd4325418d83be 0xba0efc11503ae 0xeb40be4215908e 0x20c6af412d825a)) (q (w 0x63410a802f03be 0x5f607b818b00d2 0x4b60be85330259 0x18740178d8d0221) (w 0x3dc0f781d30c96 0x4b47ba40f7825e 0x62e09683ba82fb 0xe9c24585730305))) (q (q (w 0x74e6af81d6831b 0xde417080e310d5 0x1c542f5852b069e 0x17341f8847f08f6) (w 0x4540c5817f17a6 0x7244fb82d1059e 0x3dc02f812d01f2 0xeea07cc17d005e)) (q (w 0xeea0c5cbd30a4e 0x3e40be812d0eb6 0xddc23d85ea81f3 0xeec0c5812f1e36) (w 0x4b40e480f9027a 0x4b4100817d01ee 0x82c0bf864281ef 0x17ac28e851b059e)))) (q (q (q (w 0x3e607b81c9005e 0xb3c2e6837712cd 0xeec0e480f908f6 0x3e6017824f00e2) (w 0x4b607c801f0ebd 0x3dd2097c0f90ebd 0x5f607c80f7084e 0x2a7c2678a6d01c9)) (q (w 0x217c540895915c2 0x31c45a08b71089e 0x724298851518ce 0x3dc0a0812d01f2) (w 0xe9c71940e5825e 0x7240728b50825b 0x1c8a072c12f02fa 0x3e47ba417d950a))) (q (q (w 0x50c10384268317 0x39407b802f0316 0x109a072c0f90ebe 0x394097818b0412) (w 0x804072c0f7005e 0x3de01780e502c6 0x276207cc0690d99 0x3dc429412f94ea)) (q (w 0xeb442940e581ca 0x3dc29b8f7481ef 0x1d6a07bc0e50e22 0x3dc6b281fd1a3a) (w 0xb3c01780e50e22 0x34543884163805e 0x77e72387108317 0x299a100c02f01ca))))) (q (q (q (q (w 0x1c8c16881150762 0x3dc6b282cf025e 0xbc025802f02c6 0x8042d685e9085a) (w 0xd3402d40f781ee 0x20cc28085eb01fa 0x7f40cc851d038e 0x58c29e80f710ea)) (q (w 0x16e01780e50e22 0x16c1dd40f78ebe 0x1c44799802e81fb 0x1c41e0402f81ca) (w 0x3dc02d80fd005e 0x18ec593821a805f 0x63c320863f05d6 0x1c1435b832709e2))) (q (q (w 0x2c74391405b805e 0x3965668d5a80e3 0x122421684c70661 0x122c0c285db0706) (w 0x19fc284898712a2 0x3de01785ef1242 0xe242ab82c511d1 0xbc31086cf098a)) (q (w 0xa3c42b85ba81fb 0x7e401782c70516 0x32cc2e6412f8cf6 0x63e0178e6a82c7) (w 0x3e7c39341c78e9a 0x1c5c0e3870f003e 0x63c3a341c79f26 0x63e22e8f93038e)))) (q (q (q (w 0x22d40f58cf511d9 0x1a438888a102ba 0x71e22e85f100be 0x2faa0fcc4ff0e1d) (w 0x243c40189ed0ac2 0x2416d82dd0346 0x93412b8231144a 0x12bc0a984950be2)) (q (w 0x66424f42018dae 0x17c476883fc840f 0x24e451c4209892a 0x22ea105c495160a) (w 0x17c442442158be2 0x9361978826847b 0x1c3a127c5af1b85 0x13bc38b871f1f3e))) (q (q (w 0x32c40a18711103e 0xe0c3838d9100be 0x1a0473688970a8e 0xbc00f845d1032) (w 0x7a40de8106853b 0x30ec06741bd8be2 0x6f60de8142853f 0xa7c0de80c10e21)) (q (w 0x2064340829d0146 0x17c4391849b14ba 0x93c16d84710706 0x11d422e8c9315b2) (w 0x306017847905aa 0xa7c0de80d50e21 0x30450c818f0146 0x2b6412784710706))))))) (q (q (q (q (q (q (w 0xb5423a845d1926 0x1a047a440c188f2 0x1b8406ac02f1032 0x14643888c6b17a6) (w 0x17c406081430656 0x324c56c824f0706 0x1732060c47508ba 0x117464980c10aca)) (q (w 0x99438940c188ea 0x2e6c25587f4849f 0x2eec0f64047808e 0xa8c59b857d02be) (w 0x2e1408183bd008e 0x23b42da8df503f2 0x17c410689410422 0x138c23c8471003e))) (q (q (w 0xe8c1ab834b02fe 0x370c455845d062a 0x11e7c080c112b2 0x35242da857d0b11) (w 0x369c106894105f2 0x138c02380831b86 0x25647c0817f062a 0x11e060801f08ba)) (q (w 0x12ea106c57d1459 0xef4106858b04d2 0x369c17c88cf0156 0x11e423a845d0be2) (w 0x266c341420d862a 0x40c2b48d9101a2 0x9b4388857d17a6 0x83427189dd0dc6)))) (q (q (q (w 0x7c2f885b503f2 0xb5406084710706 0x1b846e18479008e 0xc541d1835706aa) (w 0x21ba106c45d0baa 0x4fc12b825913fe 0xa744ac820c853b 0x11e42ea8dc3062a)) (q (w 0x352106c0c108ea 0x2d4620871117a6 0x60406780cd0136 0x11742f884e303f2) (w 0x11e402382d50706 0x17344ac86e11a6e 0x356060820d08ea 0xa76388831d0ca9))) (q (q (w 0xbc22e85f11882 0x33400a829c853f 0x11e402382d5053e 0x30423a85cd12b2) (w 0x375200ac02f08ba 0xb540fc8015005a 0x34dc1068479008e 0x5623a80d51392)) (q (w 0x3db2023c1ad0f21 0x6740f240c1805e 0x1c05340d588ba 0x29941ab8cc900ba) (w 0x6b60178bd6833b 0x1c444fb8459008d 0x206430e86210d9e 0x1f220f2c02f003e))))) (q (q (q (q (w 0x83601787bd11ba 0x9943ba88dd0ed9 0x7bc61f8bff028a 0x18640f2820d0aae) (w 0x126c31087050d9e 0x7c37085f10e46 0x39820f2c02f08ba 0xbc465429d805e)) (q (w 0x32c40de8710853f 0x195c23c847100be 0x16bc2d083e306ba 0xe0c22e871912b2) (w 0x136c2af8b210b96 0xbc23a85cd0aca 0x17342b282d503f2 0x13f20dec47508f2))) (q (q (w 0x61419081290d8a 0x17c40eb836903aa 0x1a4370801f08ba 0x193440c86810dc2) (w 0x15a2094c02f0c72 0x1e442a884590a0e 0x1c4431086cf0252 0x5ec4ee815d0956)) (q (w 0x11742f881dd028a 0x34dc2e58383003e 0x6f423a85cd097a 0x15c75d4129805e) (w 0x237456a878f0916 0x7c22e87970762 0x1b8423a85cb0b1a 0x15e0178723037a)))) (q (q (q (w 0x79406882c50219 0x5ec4ee8a81054a 0x36ec6c841e5897a 0x11742f881eb00be) (w 0x3be40ca81e4862b 0xc5401788190c3a 0x7dc28387110ad2 0x17c414e855103de)) (q (w 0x172c00a838308ba 0x11d42e684bd1a6e 0x15c09481bd0dc2 0x206434086210d9e) (w 0xa343884129805e 0x1ce410680ef1d76 0x117440c861d0252 0x6f43708015003e))) (q (q (w 0x15e01780570e46 0x163402b848b072d 0xbc39184750b96 0x7dc07c877680af) (w 0x206430e8047053a 0x4a601784bd0e22 0x38c1d88abb1c11 0x39b444b87230eee)) (q (w 0x206430e870510ce 0x36c3bf41e5805e 0x295c0f584ab0ad2 0x494271805f00ce) (w 0x47444581c51196 0x19ac69b845d0be2 0x141c0f788190c3a 0x18843678551036e)))))) (q (q (q (q (q (w 0x6f4370829d03f6 0xe0c23a85cd097a 0x64206dc02f003e 0x26b4704803d0432) (w 0xac452b80e30536 0x1c8c06d872d0e7e 0x225c33081290392 0x1b3c2a881b71cda)) (q (w 0xa740f281fb0c42 0x11d42e684bd0dc2 0x206430e80470706 0x540de8057003e) (w 0xf623c82d1005e 0xe8a02bc47905a1 0x50c53280db80b2 0x5423c847108ba))) (q (q (w 0x16842d181bd1a6e 0x15c0fc84750b96 0x27cc08b4015807a 0x20643408a2106d6) (w 0x135437083830be2 0xbc23a85cd002a 0x1c9c2a68714802b 0x84c315803d805e)) (q (w 0x1a1405583bd0b0e 0x15e00f847908ea 0x19a40718e2f0225 0x3764393871504ca) (w 0x1c5c08bc01f0be2 0x1864310866b0e26 0x5440c861d0e0a 0x7e40ce8057005e)))) (q (q (q (w 0x16dc0a1847108f2 0x3a1202bc015003e 0xc5c6604129805e 0x70c09f8cc30142) (w 0x11d402b81290e2e 0x1c7202bc1f908f2 0x1c7c35b849512da 0x1c8439380f70e0a)) (q (w 0x2894370848b0e4a 0x15c0a085b712b2 0x7c00a847908ea 0x10dc1ec4057805e) (w 0x19ac37786f90432 0x38c31089db1ece 0x1c9c38a858f0562 0xec439287170e42))) (q (q (w 0x7c00a8723005e 0x11e4168805712b2 0x5040528cc880af 0x2c6c13a40a585ba) (w 0x102063c685018e 0x11c405180c70156 0x84c16d847908ea 0x222c38682b1135a)) (q (w 0x1c5c07188190c3a 0x7c02b80830e4e 0x1c5404181f9005e 0x1c447998716818f) (w 0x1c5438980f9022e 0x19ac30c861d0e32 0x31c31087051032 0x11e422e80571926))))) (q (q (q (q (w 0x21ca02bc02f002a 0x1c7c6cf89510bb2 0x7b440582c7030a 0xa0412781451c5e) (w 0x1c4c39387190be2 0x1c1430c86210cd6 0x17c40c869b0d02 0x7c22e8bd30e22)) (q (w 0x3dc39140c7805e 0x45e168871681ef 0x15c23c8383018e 0xfaa063c0150e4a) (w 0x108c06e898107ea 0xda475a82e305d2 0x219c34080c706d6 0x1c941c187051032))) (q (q (w 0xbc22e8719002a 0x64642a870e818f 0x1bd44308e0d1291 0x1c8c11a889f0d22) (w 0x67601782910bea 0x36c004831714a1 0x36e080810701ce 0x24cc0c281451769)) (q (w 0x2fec15182750e22 0x276a083c02f015a 0x26c00481070426 0x11d4238845d01b6) (w 0x15c6b180c708f2 0x24c1df409b805e 0x36e05189eb0202 0x36c4ac8d130135)))) (q (q (q (w 0x1c8c23c847508e2 0x7c00a81410b62 0x1c942c781908137 0xec400a809b01b7) (w 0x5406d409b8e46 0xefa06dc7230762 0x16c41f286850156 0x7c05280a30286)) (q (w 0x5423c847508e2 0x26c06d8959018e 0xaac13489828147 0x69415a83a30d42) (w 0x1d5c57380ad0012 0x235c38f8ebb0932 0x17c446e809b0146 0x31c02b801f08ba))) (q (q (w 0x1c9c01787230dc2 0x3a44c4409b803e 0x20c02b81f9146a 0x20c38b809b018e) (w 0x674386409b818e 0x15c00f87250e4e 0x26c00a80c70c56 0x15e67c87bc802b)) (q (w 0xbc1d8858f15a9 0x38c15882988137 0x10e428787028147 0x18c1b440a5805e) (w 0xba417189e3107a 0x384194842a81b7 0x41e06e83b281d3 0x389a0c8ca4506d1)))))))) (q (q (q (q (q (q (q (w 0x50a0ceca710b52 0x1c8a0dbc98b13f6 0x12544ea41bd9122 0x836115872283cb) (w 0x1c8a10cc2310e45 0x169c391422b8b46 0x93e2c187228463 0x1c8a134c5870e45)) (q (w 0x20b43914299892a 0xa762b8849a8537 0xb32155c57d0e45 0x15c411f42b5805e) (w 0xb1e2cf8722847f 0x170a166c5a50e45 0xbc2de4315805e 0xc7601785be862f))) (q (q (w 0xefa1a7c3b90e45 0x15fc39143578ae2 0xd76017855486b7 0x17821bbc02f0aa1) (w 0xbc2a94389805e 0xeb601785dc872f 0x177a1d9c02f08d5 0x8d439143b9805e)) (q (w 0xeee2d08722846b 0x1c8a11cc2390e45 0xbc2ab4237846e 0xf062b88498877f) (w 0x1c8a1ecc02f12f5 0xbc4d843e58cf2 0x10664ae8722882f 0x1c8a218c02f0e11)))) (q (q (q (w 0x29c4391443b9c7e 0x11663f487228883 0x1882234c02f0dd9 0xbc40b446b805e) (w 0x11c6017863888db 0x267a23ac02f0e09 0xbc40c4479805e 0x11fe01785ee88f7)) (q (w 0x26ba24ac02f14f1 0x1b643914499805e 0x12be50687228937 0x1c8a25bc02f146d) (w 0xbc2cc44c594ee 0x13265128722898f 0x1c8a267caef0e45 0x2dcc39144db9546))) (q (q (w 0x13ce5ef872289df 0x1c8a27ac02f0ff5 0xbc20d44ff9352 0x140e01787fc8837) (w 0x1c8a28dc57118a9 0xbc56a45219646 0x14ce2b88c2c8a4f 0x1c8a2a2c9370e45)) (q (w 0xbc3fb454b939a 0x15462b88d0c8a9b 0x1c8a2a9cd2b0e45 0x2a9439145559a4e) (w 0x156601787f28aaf 0x2cc22afc57117ed 0xbc4a445638ae2 0x15f601787028ae7))))) (q (q (q (q (w 0x1c8a2bfcaf30e45 0xbc4d645839736 0x16260178d868b0f 0x35522c5cd830e45) (w 0xbc3ee4599805e 0x16866f187228b3f 0x1c8a2d1c8850e45 0x15c46fb45a59b8e)) (q (w 0x4e601781388b4f 0x2ed22d4cb650e45 0xbc74045ab805e 0x16be0178e688b5b) (w 0x1a2a2d8c02f1685 0xbc76c45b5805e 0x16f62b888de8b77 0x3ae22dfceb30e45))) (q (q (w 0xbc1a245c3805e 0x17662b88d92868b 0x382a2edc02f11d1 0xbc0dc45dd8ae2) (w 0x1e601780788373 0x1c8a2efce730e45 0xbc43845e1966e 0x17d60178f7c8bdf)) (q (w 0x1c8a2fccf850e45 0x238439145ff97da 0x18be017897c8c43 0xace391802f0565) (w 0x1c8a31cc5711a41 0x15c4496463b9c6e 0x19160178f668c7f 0x1c8a323c9610e45)))) (q (q (q (w 0xbc51346499d42 0x193e72087228c97 0x1c8a329c5711251 0x10f43914655960a) (w 0x36017800c887b 0x237232bc02f1d21 0x3b3c3914659805e 0x13c601784f08cb7)) (q (w 0x1c8a33ccc490e45 0x28d439143d387a6 0x1a0e01789508cf7 0x375a308c02f0c21) (w 0xbc1504685805e 0x1a2e0178eb48543 0x1c8a23ec02f08f9 0xcc439146a1934e))) (q (q (w 0x156e2ad87228663 0x2f601785710179 0x276a135c26b0e45 0x66c39146c5805e) (w 0x1b1e58a87228337 0x22f2353c6a70e45 0x275439146c98ae2 0x1b360178a028d97)) (q (w 0x29aa0e2c02f0389 0xbc07d46d7805e 0x2ce059872281f7 0x1bc236cc02f118d) (w 0xbc04a46dd805e 0x1b8e0178910812b 0x1bf2376c9e50e45 0x3afc39146f1805e)))))) (q (q (q (q (q (w 0x1c0e5c087228dfb 0x3a522c8c5910e45 0x16143914705805e 0x1c2601789b48b0b) (w 0x283a180c02f0601 0xbc1f04741805e 0x15e62bc872287c3 0x15721e4c02f0791)) (q (w 0x115c391455d805e 0x4de09b872288af 0x1a5230dc02f0c35 0xbc35445718ae2) (w 0x1aa601788288d2b 0x86a01bc02f006d 0xbc1a1421b805e 0x3960728722805f))) (q (q (w 0x1c8a0e3c1c70e45 0x82439142018402 0x82e10587228413 0x1c8a06ac0d50e45) (w 0x794391419d833a 0xd0e6ec871683cb 0x31e24180c70911 0x33fa21ac4350f5d)) (q (w 0x1e343c48723891a 0x1d1e2908bee8e87 0xc723a4c46b0df1 0x12346db474f8b1e) (w 0x1e6c3ce875788fe 0xeb615883ac8eb7 0x333a3afc46b0cd5 0xc241cb4761897e)))) (q (q (q (w 0x4fc567430986ba 0x1d8e02f88ea86bb 0x1e343c784670ec9 0x1dc6033811288cf) (w 0x1e0e599886708e9 0x9a23c9c40f099d 0xe9c12747a18426 0x3b741aa85ea8f5b)) (q (w 0xa2431a47b7803e 0x1f1614c82888f7f 0x11841c38e4f07b1 0x1dec48f831a870f) (w 0x1f5c413431b8f0a 0x11823e5c11508c3 0x11b2230c115003e 0x1c944ac848707e2))) (q (q (w 0x179c2c682cd0f96 0x154423081150a46 0x4543eb8342859b 0x2cea166c2cd04ba) (w 0x118608a8de1112a 0x1f2e1668d65104d 0xb343e5801f08c1 0x31ac0ff8d66859b)) (q (w 0x2b042284461827a 0xfc43c144519a12 0x148c22384510f97 0x1a8c150878a88a3) (w 0x17ac216844f08d6 0x1c6a3e6c2cd0a46 0x12f42b783830766 0x1f34140831d0de2))))) (q (q (q (q (w 0x11d423587e70d46 0x17ac227842d059a 0x1c9429185e70b1a 0x7bc1e1445188a2) (w 0x11465dc84508787 0xe1e32583870f15 0x1d4a3e6c25d0685 0x10d62a686a9086a)) (q (w 0x170a07fc19701fd 0x97c2ce4197855e 0x18dc30b86e70d82 0xc0212fc27704fa) (w 0x1de43888cff0396 0x37f421685350a6e 0x97c378864b0bd6 0x6bc2e885470efe))) (q (q (w 0x1b7c35b82cd0a46 0xc0623f892108ea 0x170e0a581f51c09 0x4f429b819502c9) (w 0x18dc2e187108c6f 0x9742a3864b0de2 0x97c23a86b7035e 0x179c2c68577042e)) (q (w 0x6bc2e885470602 0x1b7c35b82cd0a46 0xd7c436430188ea 0xc022e1c69f11f2) (w 0xf042e185b91ec2 0x33fc0c285bc8603 0x14d42b3469f8f1e 0x1a7c02987890fa6)))) (q (q (q (w 0x1a243888467097a 0x1ddc3c785eb091a 0x50412e85c30602 0x11d435b83c10a46) (w 0x1c745dc847f1242 0x65c3c640538aa2 0x24920cbcf450e96 0x11c430f82af01b2)) (q (w 0x3665dc871700a6 0x15442c685c300fd 0x65c06c85230bce 0x14c10f84750dbe) (w 0x14e5dc84510782 0x18142f583a11621 0x118426689fd053a 0x97402985510a46))) (q (q (w 0x1bc438b405388a2 0x1c9418e84bd0ade 0x163416684750fce 0x17ac2f383df12b2) (w 0x2ee40298523088e 0x111c5dc825d0686 0x1f3203fc52300a6 0x14c29184471772)) (q (w 0xd4c63681ef070e 0xf7c03f8b1108aa 0x17ac2f38447085a 0xb342288bb900a6) (w 0x2ea2029c13d0a46 0x2240c1407f861e 0x96446180a901b3 0x16343d0419787c6))))))) (q (q (q (q (q (q (w 0xb365218424855f 0xa72180c87906fd 0xc3e0048bff0346 0x1fe269807f0b99) (w 0x1e5a1bfca090f5d 0x24d21c3c8b9127a 0x14243ab43a18e92 0xa041fd854e87c7)) (q (w 0x11561ab86a088a3 0x1c5a230c0e31f39 0x11843ef44678386 0x454241873a88c3) (w 0x148c22e88268a47 0x148e0418b7b1812 0x4a2230c4610ef5 0x1156047852308aa))) (q (q (w 0x1c82291c1210f21 0x3d543e741e183c2 0xe1c45c87768aa3 0xfec18083ea870f) (w 0x4540f086e28603 0x1a4c063833f0cd6 0xde41c188d908d6 0x172c38883390bd2)) (q (w 0x78616e85430a76 0xde41c0845d11b1 0xc0f08892867f 0xf5405a80230036) (w 0x23c5bd8c09077a 0x27121c0c45500ee 0x3bfc79a846107f6 0x1794126821308b6)))) (q (q (q (w 0x3354078805d095e 0x35bc33781bb09f6 0x30c02485cb1882 0xc8419c8381074a) (w 0x1dc1d381e1067e 0x6c01180210006 0x30245bd8455016a 0xf5416e82db06ae)) (q (w 0x279a02ec08f077a 0x6c1bc8cd50b96 0x30e011802109a2 0xfac1d983fb1411) (w 0x18b431488670d46 0x6ee3f1879481e3 0x197a078c0f10602 0x1e2c3d8877b01c6))) (q (q (w 0xe0c2b285c701e2 0x8140c288270186 0x846208d6f03de 0x17ca061c66f0a6a) (w 0x2dec604892f0092 0x39dc1d940f18a6a 0x30c07841e18e36 0x24bc16d8077074e)) (q (w 0xf5402e891916f6 0x2d41ab8c09077a 0x1952061c455011e 0x159447684b9092e) (w 0x310c6b78dbd0406 0xce460d83790092 0x6c01180210006 0x17449780c30a6a))))) (q (q (q (q (w 0x2dec22a80b500ee 0xef416e83571812 0x39dc2a6405d811e 0x13ac0d986408187) (w 0x6ce16e83bc81e3 0xeaa102cbd30d15 0x98a180c531156a 0x6441b5433f90fa)) (q (w 0xd5e69781dc8323 0x9fc2c482951115 0xdae35b8474852b 0x162c60886030285) (w 0xa642a087c50342 0xe9600f8cbc8703 0x7aa1d5c5191be5 0x13bc26443b38406))) (q (q (w 0xad44ad811087ab 0xe8a22ac6711012 0x21743db8485080e 0xe8e227801f12c6) (w 0x95c54080d50475 0xcdc10589a088b7 0x132416d82dd09b6 0x296c2f985a508b6)) (q (w 0x11640bd82990a72 0x14268815f02c2 0x116c2d244618006 0xb7c1a5834d0902) (w 0x134c37683bb0b8a 0xa6429c846109e6 0x584002845902f6 0x7c559434b89a2)))) (q (q (q (w 0xa6465e8ba4869b 0x80222dc34b0a72 0xa642c185a50c76 0x12bc64082088403) (w 0x50c0ec821903ca 0x80400386a71706 0x5422e801f087a 0xa6429c8ba508b6)) (q (w 0xd2c268845902f6 0x177c06c810483cb 0x3ea4004875d046e 0x36609b89a1066e) (w 0x8061de8c0907ad 0x40c082812b19dd 0x2db426985b68207 0x80412781030936))) (q (q (w 0x24342c884fd008a 0x7c0fc80d9000e 0x5ec14c853908ba 0x574041834b08b2) (w 0x11655984d103ca 0x2a04321851d0881 0xb7c54181bd02ae 0x36614c853917a2)) (q (w 0x40e00f85e30901 0x11044e480e50f7d 0xef406c85830206 0xcdc26480070b4a) (w 0xb7c178830d0622 0x2f442c285a9037a 0x36602282990a72 0x364257863b0d8d)))))) (q (q (q (q (q (w 0xcd42a541038532 0x33a427380250012 0xa6429c852f027a 0x41449789ca820b) (w 0x16142d481bd069e 0xb6c022853917a2 0x40c14c80d90936 0x24bc0ac82f882af)) (q (w 0x2f442c281bd17c2 0x126c16d80450a72 0x55c0ce829901b2 0x16a40de81050206) (w 0xb6c022853917a2 0x416081829901b2 0x351c0f4813d18f9 0xcdc1b8892f0a5e))) (q (q (w 0x6f40828007046e 0x14e45e885850b52 0x126c25782db008a 0xd34081829901b2) (w 0x40e4a9856881b3 0x152a082c2f115fd 0x31fc12784410b8a 0x55e1a680450532)) (q (w 0x9401182730475 0xbe406a8183000a 0x12040a184c918fe 0x11414c86cb1392) (w 0x31fc220402382ae 0x5f416c80238046 0x14e4081810513da 0x13141a680450532)))) (q (q (q (w 0x11741b7848081ab 0xb74277849b13da 0xa6429c84c501aa 0x7ac4d040d5808a) (w 0x2eec01285610416 0x14e417c854b0006 0x13fc49782db008a 0x35427c834d05ba)) (q (w 0xa64277849b01b2 0xd641aa80228207 0x3541a6804505be 0x4dc4d540238206) (w 0x76454086350b4a 0x13fc60f84c902ee 0x14e416c8a830622 0x13e41a680450532))) (q (q (w 0x40c06c80d5037e 0x1144498022808b 0x177c07540238a72 0x3564db82de808b) (w 0x366226846f07ca 0xb4406484d30d31 0x11a413282e10966 0x2db438984710cba)) (q (w 0x11cc16881f88207 0x4141378102820b 0x140448bff028a 0xe9c1de835b011e) (w 0x11cc22e85f10936 0x412044c33108de 0x22624d808901b2 0x36603180e1021d))))) (q (q (q (q (w 0x40e3628aaf0f05 0x4162a081530765 0x2a405380f50199 0x2a62a9884e814f) (w 0x3d64058ee502d1 0x1bca0abc3d90db9 0xcc1224159827a 0x434088826704ca)) (q (w 0x2db20bec8090cba 0x6762e6848909be 0x11f20dec1f9081e 0x219c1f682e10972) (w 0x5fc44686e108ea 0x253416a83f102ee 0x76623381150be2 0x253441380150379))) (q (q (w 0x1220f2c1d9022a 0x7640f2840f134a 0x1ec42f0833283b3 0x7a634e871a83cb) (w 0x17c0b1420187e2 0x1734766820082c7 0x1240ec85f11966 0x17c0ec829e8403)) (q (w 0x4ac0de42018402 0x17340bf8d4f03f2 0x6f61008015081e 0x71637081c50b99) (w 0x1eec1b180a501b5 0xa7c1f583ed0f6a 0x19fc23a88670cae 0x13bc264858d08fe)))) (q (q (q (w 0x76424b81c507e2 0x28aa06dc6e1003e 0x11d423d88670c3a 0x71432183f1067a) (w 0x76406d84d50dc2 0x36e00f85f116be 0x5fc2e683f108f9 0x10c2100c6e101b6)) (q (w 0x80425c820985c2 0x17341f881770be2 0x67206dc0db02fe 0x6b4370419d802a) (w 0x17c772877c8403 0x1b8414f85ad0cae 0x6741f882010e22 0x76406d802303f2))) (q (q (w 0x36c23b81c481b7 0x80438840db83b2 0x76406d8d1d033b 0x5fc65c81e881b7) (w 0x6f406d81d9059e 0x7a616383b4838b 0x7160de80db038a 0x1dba100c4ef0c9d)) (q (w 0x1c2430c8f8f04ca 0x6f40f4420b88ea 0x3a9c3b441e981b6 0x7641f886aa8433) (w 0x11c4109889e848b 0x1ccc13f84170dba 0x71438982450f16 0x9160ec81bd01b6))))))))) (q (q (q (q (q (q (q (q (w 0x9143d885bb0e7d 0x9160f480db037a 0x552167c1e90e4d 0x105446881558d56) (w 0x172438883bb0da6 0x3ba4139817b029e 0x17c411a8237015e 0xfc40f481c503b2)) (q (w 0x117c02a81bd059e 0x552057c24501b6 0x2bec04586d3054a 0x5dc0a783250e22) (w 0x2bc136826f02f6 0x4f42f8845f00aa 0xfc40f481c503b2 0x36c6668245059e))) (q (q (w 0x2946ca40af837a 0x1ce41ec81a7142e 0x16340b580df0e5e 0x2bc56c84330b96) (w 0xb3c0ec81bd038a 0x1e5a057c0db0e36 0x37e3d885510a9e 0x38420aac75f0c21)) (q (w 0x5520d3c78b07f6 0x3a9a0aac1a70502 0x1c940aa876910ee 0xa0406f87c882ab) (w 0xfec70886b50432 0x1e6206fc47b1086 0x5140f281ef1c4a 0x192c52b85951bd2)))) (q (q (q (w 0x245434a86210d9a 0x1eac3d387db0f52 0x1ec43b4878b10fa 0x1f9c0b585f101be) (w 0x37e057815508ea 0x1424183838d098d 0x1f043e386af0d56 0x37c3e787af06fe)) (q (w 0x2bc0aa847910f6 0x3b941b9810a81bf 0x17c461c828d0286 0x19ac01f41558caa) (w 0x7340be403f88d6 0xa7c238864b00ca 0x44472d810c834f 0x71600982ee837b))) (q (q (w 0x11a41fc803301ba 0xec43c1829f096e 0x1284181831683b3 0x12fc18a41e58982) (w 0x3561dd80d483d3 0xcac1d58373148d 0x128a11bc1990be2 0x2024238424586d6)) (q (w 0x10bc181821a851b 0x19643dd42cf88c6 0x117c16cc01f05ab 0x77216ec7b30f36) (w 0x2dd216fc5cd02f6 0x13d2177c10d01a2 0x1ef2178c43106c6 0x107454a42f9891a))))) (q (q (q (q (w 0x11ec3408190861b 0x2f0c6cc84528623 0x286c1f88430862b 0x10b421b84390912) (w 0x10c41858170864b 0xd944f184930046 0x3d3c2148c731be2 0x18c30a86b3064a)) (q (w 0x1f7c3458771022a 0x11c440487811d0e 0x11fc35c847b0d36 0xc2e095831482e3) (w 0x105a054c0a90c8d 0x10aa157c46d055e 0x11b41d38249044a 0x389218ac417055e))) (q (q (w 0x117422943338a86 0x56629e8158866f 0x125a085c53d0215 0x14dc195434b8952) (w 0xd360b082728657 0xd3e41385b31f25 0xa7a1aac5330e49 0x34425b435b80be)) (q (w 0xc9c0788cfe86c7 0xdae1b58cce81e3 0xdbe3bb80e30591 0x84c00f803d0e2d) (w 0x20c00d801d04ea 0x76051873e8037 0x367447384031912 0x7bc6df403d8ea2)))) (q (q (q (w 0xf4384864b0e22 0x18742f88083008e 0xf623c866108f6 0x514034893303a9) (w 0x2044056871104e6 0x4742d640478dc2 0x11c01e80ed003a 0x198423f88630036)) (q (w 0x27fc109801f08f2 0x6140f68a5e803b 0x22fc07181450932 0x1ddc3c687910f2a) (w 0x27fc109801d1806 0x11ec23f861d0d72 0x1b8400d85f10106 0xac47ad81ec803b))) (q (q (w 0x2b4526873f0e22 0x1874330888b069a 0x7c2f8847b08f2 0x1b8407181610036) (w 0x7638a862b003a 0x7bc01ecbd303a9 0x187407c86e0808f 0x1e22051c0830a4a)) (q (w 0x197c39340ed86de 0x23b44c584670e2e 0x7ac0c281ef0406 0x28c388815b03da) (w 0x17c4001808301c6 0x7600e801b003e 0x192c15b828f0c1d 0x11ac3358b690b3e)))))) (q (q (q (q (q (w 0x7600e87148147 0x5e40fc812b0199 0x2b420782731022 0x7b600e80831b4e) (w 0x149430e8e970249 0x7c04184670106 0x3bc396428f83da 0x1874147834d8ef2)) (q (w 0x11740f680830a4a 0x1b62147c80f0e22 0x95402084ad070e 0x21041cf89ff08de) (w 0x7c00280831932 0x9560f6801d1d4a 0x9540a185dd01b5 0xc6068c4303de))) (q (q (w 0x8400e801b0be2 0xd3423385ac8037 0x6c388847b0c3a 0x7b422e8083051e) (w 0x10e4212401b8c56 0xa34077401d9436 0x15ea077c7a50e7e 0x194424785750446)) (q (w 0x3a430a86130d66 0x18741d88659020e 0x1b7c23d869b0d1e 0xa4c005825d08ea) (w 0x369c077849d0036 0x1b8400f845d0c56 0x19bc14e84ba8017 0x1c440b08ba10d1a)))) (q (q (q (w 0x155c00d85f10016 0xa7a005c01b02c2 0x20c0568bd308ce 0x15ac4a540ef88ba) (w 0x19340f78bf503ae 0x61427b84710b56 0x7e40548145092e 0x17c40418419026e)) (q (w 0x1174005801b002a 0x3bc139416181de 0x6c4d18d2c83af 0xd543a041ed81de) (w 0x3bc13a8213003e 0x1934023422382c2 0xf2023c45d08e2 0xf622e84710c9a))) (q (q (w 0x1b2434b80a70195 0x3441b582db0632 0x15b471184bd09ca 0x11c01e8d0b0ad6) (w 0xb74111814502f2 0x542f880050106 0x202407781c90036 0x1174005816108e2)) (q (w 0x19f40f6813d0282 0x6c22e800303da 0x29e00581610782 0x12f41b583e90949) (w 0x11c01e8d0b0ada 0x19f416e81d7028a 0x11fc35c80a706ae 0xc04181610782))))) (q (q (q (q (w 0x6c22e80150be2 0x1444370403d8016 0x4dc23d868f05ba 0x6c005845d092e) (w 0x202c1e0819a808f 0x1c440ad8047184e 0x117400d800b007a 0x20c233400b8006)) (q (w 0x2a542c687ac8037 0xa1c398403d8fd6 0x22c06240478f46 0x29e09087968117) (w 0x1912077c4330b69 0xdc3ab415b885a 0x5862118622806f 0x81a0bcc2e70b31))) (q (q (w 0x10b4300419b9826 0x7b65e9829e83af 0x81e03382eb06d9 0x10ba111c0e30eed) (w 0xda400983030c12 0x36406e842106ce 0x9ce0a2826684ab 0x1ec2146cd170f4d)) (q (w 0x1dc44c040a7814e 0xb6e3a88794851f 0x1a62175cc2b06d9 0xc7218cc2910c56) (w 0x1b94098431d87c2 0x11940da83888263 0xb5c1bb83970276 0xd362ca8a9d16a6)))) (q (q (q (w 0xe3c37f85d306ed 0xa1413d8317069a 0x176c43d86cf0dde 0x9ee1fd847908d6) (w 0x5de0bb817f0971 0xe601c803b09e1 0x2b8a0b6c16f02d9 0x2aac15240318062)) (q (w 0xa0c2fe416f9f12 0x84c38884171bd6 0x186c06882a5182a 0x11ec30e84b70222) (w 0x34470b4283835e 0x1092142c4b7035a 0x196453e4325864a 0x1cc45b5809b0a22))) (q (q (w 0x4c39284030e7e 0x1a3c14f84b70482 0x48c22e801f08f6 0xd561428142869b) (w 0x41c23489810039 0xcc34d868f0762 0x19c23d861d021a 0x11740868663053e)) (q (w 0x7c092847b0c3a 0x1004091847b0c3a 0x2c2c2e5401d87ee 0xd5415f871086cf) (w 0x7c3d28cdd035a 0x1eca1b5c2e108ba 0x196438886bd057e 0x187455883550a22))))))) (q (q (q (q (q (q (w 0x11a4170847b0d1e 0x11a41b586e10762 0x12dc06883670762 0x48c1a683f1003a) (w 0x1c445ba8736803b 0x2ac432c872d01a2 0x1cfc39887df096e 0x7c23d861d003a)) (q (w 0xb3200ec12308ba 0x9041d8810705d2 0xafe20183f70f46 0x3d3c2c780951911) (w 0xafc39e873f0762 0x1224216845d003e 0x18741f88015022a 0x48c23d869b0d1e))) (q (q (w 0x88c3224095803a 0x20c6a98712857f 0x11c432e842d057e 0xc43f281c0857f) (w 0x1224216801f0016 0x1a6c1f88015022a 0x254091801d08f6 0xa9406886448063)) (q (w 0xc438984170426 0x1224216811d057e 0xfc40918015022a 0x1c72018c01d016e) (w 0x1ca42888b6d136e 0x1cfc39883b114c2 0x1a3c34d80950062 0x122422e801f08f6)))) (q (q (q (w 0x48c00a801d022a 0x3dc3bf401d87e2 0x7c3c387810063 0x8d40b781f8812b) (w 0x36c041800b099e 0x50c068836682df 0x36c3708285096e 0x636109818c857f)) (q (w 0xb360a58e1b04ce 0xfc425882bf0251 0xd36386801d0246 0x100c08a82d105b5) (w 0x6c1a642db869a 0x3d3c3b889e28037 0x2541aac0e313be 0x10b401180e506d7))) (q (q (w 0x187406d80150912 0x277a1b7c47b0d36 0x122421680e3051e 0x1a6c30e83f1002a) (w 0x1c54370821d08f6 0x45400d8713082e 0xd341fb8401016e 0x1fc5b6401b8246)) (q (w 0xd3408a848903f2 0xfc409182db002a 0x634234407f8be2 0x12f43c68df90942) (w 0x51416885cd00fe 0x11d432e86b704ca 0x117408e841708e2 0x5bc38980b7022a))))) (q (q (q (q (w 0x48c00e82db0036 0x7e200dc34d07e2 0x74041800b0bf2 0x187434d83551912) (w 0x1cc439e83ff08f6 0x1224216801b08ba 0xfc40918015022a 0x164c394407f869a)) (q (w 0x122c4c38a1f0e72 0x7401180891e86 0xfc400a81150912 0x1a6c22e87310e7e) (w 0xd3423c86c308f6 0x2de091801f0036 0x9a438886750b6d 0xf94109814b092e))) (q (q (w 0x1a64224841704ca 0x11c432e801d03f2 0x187434d83551912 0x122421683ff08f6) (w 0x322c1f88015022a 0x315c1738469074e 0x1cf422e8731016e 0x7c00d807f069a)) (q (w 0xd3408a82d10246 0x1ca417f8b6c80ff 0x10b400e82b306aa 0x541a681150912) (w 0x1174398873f07e2 0x6c23d869b0c3a 0x1ce205bc123003e 0x39439b848b130e)))) (q (q (q (w 0x45424480230112 0x1cfc1f88015069a 0x1fc06d845d0e62 0x6c23c86c3003a) (w 0x119a072c123003e 0x15fc38881431092 0xb9c23483a7059a 0x5bc38980e50e6a)) (q (w 0x197435b80b70e5a 0x1fc06d847108ea 0x741a6801b0e62 0x17c41f8812308ba) (w 0x11ec3478b330037 0x36019800c803b 0xa7a03fc1d707b1 0x10b449140b785e2))) (q (q (w 0xe4a072c3b10b6a 0x21842b9858d074e 0x8d444f86910dea 0x175c39341238522) (w 0x1fc1ec846d0d9a 0x1c9400d862b0522 0x166c1d483ea80ff 0x1dea0b7c2510562)) (q (w 0x185c375816f0246 0x1a3c0b981b504a2 0x176c236864b0d9a 0xa4400e801b08f6) (w 0x20c03f878b0f5e 0xaba03fc083024e 0xa1c091c47b025a 0x7400d8725024f)))))) (q (q (q (q (q (w 0x1fe03f812d8e26 0x5be3d186570f71 0x5ce3c486570f19 0x11743b386570ed5) (w 0x18c476286e0836b 0x1a3c335812507da 0x6c23d846b0c3a 0x2c3248291003e)) (q (w 0x8c041817303f2 0x6c0da801b08ba 0x74011816f0046 0x6d600d807f08ba) (w 0x74011812702dd 0x1fc22e801b036a 0x5cc32b8d9c836b 0x7401180830326))) (q (q (w 0x6c03f845d036a 0x64c09387128327 0x6c00e802302de 0x1e8a093c07f08ba) (w 0x5be3e087cf0cb2 0x94c1e786250131 0x2ec05c83ed001e 0x186c313868f0066)) (q (w 0x11ec25b829f08da 0x1c4a007c18f01e6 0xc6400740998246 0x49c03f801b0e4a) (w 0x1fe18c8724801f 0x1fc04c811d0c55 0x6c392801d001e 0x3c041812c801f)))) (q (q (q (w 0x1244078400f8e1a 0x1b0c30d86570b5a 0x29cc30e80d908f2 0x13d203fc47b0d1e) (w 0xcc00983d9078a 0x1a3c1f584b7053e 0x266218801388f6 0x12dc1f5841f02ad)) (q (w 0x19ec05cc47b0d1e 0x2ee00d84b701a2 0xa7c33181c708f9 0x3c22e801b096e) (w 0x2ec0fc800b0bf2 0x1e6400983ec8177 0x4e23d86570d1e 0x4c3cd80b70f4d))) (q (q (w 0x2de00e80ba8027 0xd9c1e886670b91 0x2e42bf84b701a2 0x2ee007822b0036) (w 0xa5413f8225082d 0x1974111803300ce 0xa7c370861d0cd6 0x11ec2358471096e)) (q (w 0x27c5bd40f38e26 0xafc2bf846f08ee 0x90c05d81f901e6 0x27e05b801d001e) (w 0x2dc2dd82830ed1 0x2bc04f81430172 0x2e600d800f003a 0x1874335800d0445))))) (q (q (q (q (w 0x12dc14f82790c4e 0x6c079847b08d6 0x7405b80b90e26 0x299402c8944801b) (w 0xafc2378477080a 0x50c05c81f9001a 0x7400780af013e 0x27e0778786801b)) (q (w 0x30e41b98ee50285 0x18f414d82a2816f 0x119c00640b9832a 0x1c6c00d8098801b) (w 0x2ee33984ce8133 0x2dac3bf86b100fd 0x16b40d684b7050a 0x11d443383ed05d2))) (q (q (w 0x63413984ba80ff 0x1b82077c5f10916 0x8c05d814300fe 0x7406d800d0036) (w 0x1df203fc00f0132 0x1b8417382850b5a 0x36c21880bb0286 0x1fc00d800f003a)) (q (w 0x1dea03fc099001a 0x7f40ac4099813e 0x2ee446807e813f 0x2bc266865b1da9) (w 0x27e041809e81b7 0x1c7c39389870e41 0xfb41f582e101de 0x11d4361865d10ce)))) (q (q (q (w 0x36c370847908e2 0x1c4c08a801b0046 0x7c006808300fe 0x3600780bb003a) (w 0x2ec006847d0dc1 0x36d2006c70d0036 0x34088805f042a 0x6e31e8008801f)) (q (w 0x186c01983030389 0x1274088810d08d2 0xec423d861d06be 0x2ac187401d88be) (w 0x17c45a8da71742 0x57400685f10222 0x1e2c4ab864a80ff 0x11c432e85f110fa))) (q (q (w 0x1da423d861d0222 0x7600e87828177 0x305a06dc22111dd 0x209c00e40ef86ce) (w 0x3ce72f82ee803b 0x1ddc48f80e50131 0x141204cc1e30f0a 0x36aa072cc131a8e)) (q (w 0x53c6d440e781ce 0xfec009411d8286 0x32093c01d0e4a 0x32fc2e5412d836e) (w 0x377c55e81431bba 0xfec3c14157801a 0x6364c5811c82b3 0x313c22f8d290259)))))))) (q (q (q (q (q (q (w 0x34024801d0782 0x16344bc831a825b 0x21b4633842d18e2 0xd7c2f8883f0642) (w 0x741e0845f156a 0x96c2a8418f825a 0x63c096809910d2 0x1dd410f8102831f)) (q (w 0x63a0c9c25b0762 0x313c22f8ab502ae 0x34024801d0782 0xfc407941578dba) (w 0x19bc00c80a10196 0xdcc07a880b029a 0x55c0d08c39016e 0x12422f8c4f025a))) (q (q (w 0x3ce00e83c1001a 0x3962f8819901c9 0x344c580b70239 0x16b404c40f59a52) (w 0x117c07980e501ea 0x34024801d0782 0xbb4070806a823b 0xfbc25b861b053e)) (q (w 0x7243be847b0d1e 0x1ae1d8800d0092 0x3ec2e6805f1969 0x3d40c98b390be2) (w 0xf0422f80f301ca 0x3d60068049003a 0x1ac07a83f110d1 0x47400e845f06be)))) (q (q (q (w 0xe6c28240f58dba 0x39407a81a1016e 0x34024845f01e6 0x195a05bc01d0782) (w 0x195a072c77903c6 0x278442040f387f6 0xfc400940f58b9a 0x3ee23a86b701ea)) (q (w 0x4761f883e70a91 0xb9c3ce848d0026 0x49c0a1871d01f6 0x23c400680490bba) (w 0x3ee00e80b708f2 0x1292093c01d0e39 0x17c41738bd51322 0x1e2431f83ac825b))) (q (q (w 0x17c09380e5025a 0x316c0df8145148e 0x303c46487270a0e 0x11ec340846b0df2) (w 0x7fc00e84750d6e 0x396006804901f6 0x129402f84bd103d 0x4b60ff82e7025a)) (q (w 0x47425e8ae909e9 0x1e742468503199e 0x36a40a28127025a 0x3ec0a081ff01ca) (w 0x1a0400680490be2 0x1adc23c88f108f6 0x39638d80b708ea 0x173459c82291135))))) (q (q (q (q (w 0x21a41f883fb0f72 0x3ee1d8877d0286 0x1874093c3fb0375 0x5363c1812d88f6) (w 0x4740abc5ad0729 0x11e447883f101ea 0x1e0c07ac4750d6e 0x177407d8143029a)) (q (w 0x2dc2a3800d0092 0xd7c0ec40fb803a 0x84c6ff411d81ca 0x16b4006877f161e) (w 0x3fc05b847911e2 0x12407280fb03fe 0x39636e811d001a 0x1c9456c8c590b95))) (q (q (w 0x32a405583f107f6 0x117c0988783001a 0x124344800d0092 0x2b400740fb801a) (w 0x6a007c00d0092 0x3c6548ad706a2 0x200dc00d0092 0xcb429382490c36)) (q (w 0x140c17683b1161e 0x1a6c478801b028a 0x230423d84790c3a 0xa4c07d87a90f4e) (w 0x2dc00e825d01ca 0x17c40108e748037 0x2643f087948043 0x15944dc409987f6)))) (q (q (q (w 0x5a42e68ac1149e 0x17c41f8809915b2 0x14405b847b0c3a 0x12400e806d16fa) (w 0x6c22f8003001a 0x13d462f83ec815b 0x1b45be8051015a 0x6c00680490006)) (q (w 0x117c00e847b0d1e 0x1241ad8b7c8007 0x2dc0d5801d001a 0x32c050813480a3) (w 0x50c0108019019a 0x26456c80511d16 0x6c006804907e2 0xc22f847b0c3a))) (q (q (w 0x30a001c783016e 0xe0c2a6842d0bd6 0x7fc25a81bf0ad6 0x1242f88003027a) (w 0xe00d801d001a 0x230423c88f11d95 0x74001877b0ed2 0x3ba001c01b016e)) (q (w 0x11ec30e810d01a2 0x860ff86368033 0x1243928ad90031 0xfec028c3f1001a) (w 0x142036c0030f06 0xec405d83eb0b72 0x6c23d868f00da 0x3d409640038006)))))) (q (q (q (q (w 0x740a1835f03b2 0x2dc00680490bba 0x91200dc78308be 0x36a425e814502ae) (w 0x18741f881270b9a 0x117c1af81d908f6 0x6c0a0801d016e 0x163410987408037)) (q (w 0x6e00d878280a3 0xfec39282df0031 0x34024878307e2 0x3c13a401b8036) (w 0x2f462987da801f 0x84c2c6800f028a 0x1b741d88b0f0a4e 0x1ea43d387ab1182))) (q (q (w 0x23c423d861d0036 0x2dc00e800308f2 0xd7c2d6806a8007 0x62007c01d08be) (w 0x18742f8811102c6 0x124392801b88f6 0xfec00ec3f1001a 0x6a035c783001e)) (q (w 0x1ac1d880bb0812 0x11ec3478003001e 0xe413800d0092 0x11ec30e845d00fd) (w 0x6b4388400f8006 0x117438c800f00d7 0xec4234400f8006 0x2d8a03fc2e700db)))) (q (q (q (w 0x309c0858ae5121a 0x1c7204cc45d0be2 0x2de00780ad80fe 0x26405b8663096d) (w 0xf04001845d189e 0x117438c806b001e 0x68c0c640998006 0x3424f82890336)) (q (w 0x1b84035845d003e 0xc00783c10132 0x3c03f82dc80d7 0x1ac00186e108ba) (w 0x367c1408956801f 0x17c43ba87970222 0x11c432e847b0c3a 0x4341778ea880d7))) (q (q (w 0x18743708ab10e22 0x6204cc00308f6 0x1ac0b7840f18f6 0x117400f800d024a) (w 0x18743708ab10e22 0xa74001800f08f6 0x4ac192400f8132 0x41c234874d06ca)) (w 0x341d88a0b0cb2 0x18c34d868f002a 0x26423d861d0222 0xcc0030dc2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,123160269160563),(5,123710024900743),(6,1826968),(7,8523400170332155174944),(9,1035951073422671904),(10,15101321425),(11,1121499123834839191),(12,1004408278409437216),(13,9187482970184066916384),(14,8265145750551173734432),(15,16980386015),(16,8892366574258851537069),(17,129208120254578),(23,7627097171416228316218063256559649),(24,318541684498892040492891974145175737458746),(26,6125438744705404038538038238920710),(27,307043890308155370335036063782),(28,58830448975883),(30,7627032830268672713277070407041103),(31,614090802119094909275252056096),(32,8117405149934361149586),(33,1139534413333717165),(34,1017899288095703154),(35,9150512885651294593079),(36,123160269013145),(37,16980123835),(38,284758549830683712087677796358),(39,1085496716772851885),(40,16443138163),(41,139104395567159),(42,136903090692231),(43,9150666053128802877545),(45,145657968840491532117740717651911742996490),(46,14161666199),(54,942150),(56,842266599142613106),(58,1071984815761375278),(59,12215058583),(60,9150621010532305518689),(61,563009333223759931),(63,7718363215),(65,1581239),(68,76170850049420917630279794),(69,50780788080060077209444486),(70,12550594707),(74,39881586514535153940689252088105525306),(75,28253773912),(76,1058468520864407584),(77,68727597850722),(79,1058472369222705325),(81,14315236417676849315872),(82,68727262289997),(83,1135030264285593633),(84,842273747042017394),(86,15435980879),(87,136904164319346),(88,13577366650333038239821),(89,1098981125563580530),(92,67404514314024197548982386),(96,11806425149670160793647),(98,6198826668829495689350),(99,1013430876934422688),(106,9187582057624152670322),(108,157235464634379),(109,284742833684348255816680292358),(111,2810220604306951307505267522659384938143301664),(115,102816485187731),(116,190221015179275),(118,927847088837361711),(120,7342497225311909192203862630547462),(121,66527366488143),(123,4564094347367044905296932207681615),(124,157235464855599),(126,36574175403863393710907425),(129,136896915849266),(130,1085494515534733454),(131,1558433506752323603),(139,1310784),(143,7584096281),(145,544998232980652087),(148,1523744),(151,4237642536536581450522740695042061408007585844),(153,8892344075503846113422),(155,124257364795506),(156,111234457600773039487164461),(157,222104838832168),(164,1396182411850997801),(170,8670987650767372279922),(172,8121114721),(173,14832001050),(176,13651396822106863394843),(178,71939572589096243238879400),(182,1360118426701742121),(183,9298276034513887756403),(184,4868335440765084694639815053402130),(185,1035941176878497856),(187,1071983718196191401),(188,56630151036942),(190,130870426092171431447363590),(193,124258908258418),(196,2535600817310994151401200980156456),(197,15101190190),(200,12322803387592446459918),(203,1103506163989913714),(205,72544220164528519129718957),(206,123710024826912),(211,34456784196986082125275168),(214,5301985312),(217,14161649810),(220,9150666050929243381857),(222,222670298144800),(224,190223229878298),(225,10201079841),(232,11142342363015744405542),(233,11142869348493576978446),(237,37480242601796606584487964),(238,136901748514982),(239,106114953084974),(240,1585405622332555296),(242,113652235457531251960594505),(243,34456636623030742931537938),(244,13872496541113814548536),(246,13824811040),(249,14905478146905801613352),(252,1573020),(256,1139547610090774642),(258,13824811034),(259,1504258905692782599),(260,1630296),(261,72544035498842526943928352),(262,100617462112370),(263,8634112159971199967296),(268,9298167919527609155616),(269,58829241442374),(273,105565599039515),(277,136905640812658),(279,16040714286),(280,139104664068210),(282,102816619585650),(283,1085496717779263661),(284,102816350888050),(286,1004408832326492333),(287,819754100241612915),(288,22952173638),(290,57181517660198),(294,1835041),(295,134155586912370),(298,6775032938642011780032444294758427),(303,4126125166683064173642484422395012804478689324),(308,134154512908402),(309,102816619323506),(312,8486434621845811880075),(317,37783396483986938428579873),(324,9298240006267967332527),(326,1035951072483262497),(331,4612194984015327518779),(332,129208120270962),(335,262158),(336,1585333595798208544),(341,134705409581170),(342,1819489987075645487),(343,7748177509190992330807),(346,1441187618644951072),(348,9298194926832661831741),(349,37478951172067865624117276),(355,139104933027954),(356,105558418251802),(357,8855365002462174257199),(359,14315155339691296497743),(362,9298194904293009309775),(363,222656742391880),(364,69521536667040292847534159),(373,1504330923704369166),(375,1288158698595016736),(377,7674777890850203615367),(380,8855491060922825105507),(384,1085496717980836020),(386,9335065933273478987933),(388,7464223873909382567510261274902572),(389,1013431975841865881),(390,12618036868312149385291),(392,378346354465980430),(393,1080987070435565772),(394,57491565271536581410688539970792144902),(395,1693419988130267224),(398,63145956778113885530151118148204986424),(405,1085496716638412973),(407,15033966625),(408,134155587002482),(409,932341891634348167),(411,1013430876330262681),(413,188023401234511),(415,767597786022758013658624090162),(416,1504253408134668358),(417,136352328237113),(418,307045703955184262902547415072),(419,1121520016836534305),(420,15200626076826045120544),(421,596756620546007360221388079279),(423,132506050887713),(426,12766434979083274747963),(427,1121499123834781831),(429,1171488),(430,1139547611030405301),(433,1269792),(437,31608162240554122212335905197328962121516232335432),(439,41376907162564373342694763189167054920),(443,1657386792527921232),(444,936862535504150670),(445,132503232192558),(447,1135043460572577885),(448,8855495628299160641650),(456,3542153209056389070920),(464,563012083009683516),(465,1139534411521564825),(466,139103724904623),(471,109412398879118454434881615),(476,1711436585662906428),(479,1657386792259289136),(480,15436898419),(481,1116998272582869024),(484,2535600816102105108162437013962792),(489,1017935024371417202),(490,134155586969714),(492,53332488683552),(493,1035951069798907937),(494,6125867121832278753132629807456270),(497,4612203994514123972650),(498,9298276030116244635762),(510,623994324130717185556459651244),(515,1085491220153868441),(516,22953009234),(517,8634112154473641828406),(520,111225787599529898595065903),(523,3758546994),(525,7626493056676983223126425174900808),(531,139104396075184),(536,720966),(538,9150593952644885774368),(541,139103322153074),(543,1837537373954220104),(545,1504261104783187982),(546,108203325485551235583762511),(547,139104932954226),(549,102815746982031),(552,4464621025926280831008),(554,130875001411683892525989920),(555,74961592165876818852593697),(563,12886147105),(564,671814),(565,413),(568,432),(570,420),(572,416),(573,428),(575,424),(586,931043344219167655751412547668),(589,124259646742642),(595,891425031574052344718489354278),(603,262170),(609,13208413748962376736809),(611,7707625170669437038695704552898632),(612,134155586928754),(613,1860055372090916890),(615,136903694655602),(624,1117024664621465777),(630,8781442906089055207470),(631,124259378307186),(632,58830449360938),(634,53332220182560),(641,517972787932479526),(648,188024206712911),(649,1121523313359118511),(653,76171514195260711850270835),(656,102814673166450),(657,1080969471202172961),(658,3506368),(659,63779392733266),(660,113809051148334),(662,76171219020329538498928782),(674,9298276030114096889970),(681,102816619225202),(682,102816619511922),(683,102816619479154),(684,544992733207773209),(685,9187564043226246914162),(686,2535585957496128462483372611092486),(687,1139547061005746291),(689,76473708756678420748140659),(696,9335065914029274144883),(700,71031291772857637833588850),(702,68727262249052),(703,1121511768487010418),(704,132504104607790),(707,32989308665882),(718,921139219441970303187357696050),(719,35738154827808),(720,139104932823154),(721,139104932790386),(722,124256760512626),(723,76171514195260711783161971),(725,26391433527334),(727,463901001410535438),(728,32989308600346),(734,842273197957398643),(735,1017914133046304882),(736,842267148361449518),(746,136904768757913),(748,1139543209829310579),(751,124255217016946),(752,842269348122902642),(759,463901001343385614),(762,96723215973969593341706272),(763,104581381609634148211720284),(764,842273746169413746),(765,8191286714466965872779),(767,842269348861263986),(771,68727597703248),(772,213856219643910),(773,508960090113040416),(774,1139547609419579592),(777,222652312666118),(778,224851335921670),(780,3449143),(781,262163),(782,3514655),(789,1499200),(791,6174687258),(793,1540297599927197775),(796,623997044287575774020696080499),(799,9298276019114752237646),(802,7718273050),(803,842273747041992818),(805,35737886392352),(806,3547439),(807,1139547610090733682),(809,1103481976277581939),(810,124257364779122),(811,6912933967),(812,68727195131983),(813,136904768397426),(814,3547447),(817,113262180548635),(818,563016481593065532),(820,11806479192865622130736),(822,4888650045273050160963861810184224),(824,3547457),(826,1103511113872875695),(827,3285347),(828,1098999817664110706),(829,102816619380850),(832,3514703),(833,59380809195562),(834,58830784954447),(835,23287037978),(836,132503701938349),(837,213006),(839,3514711),(844,1116998272919207993),(845,3514715),(848,12550856818),(850,70730351734178520023523470),(853,68725987016736),(854,102816082534539),(855,68725986951200),(858,1585335794821431328),(859,3449191),(860,3481959),(861,2878011856362208878602),(865,3416427),(868,8634004073580142788634),(869,136904365744242),(870,35738154893344),(872,1040445325188653191),(874,222659225526348),(875,14020088509751939129436),(877,102816485367922),(879,3449203),(880,15101321294),(881,792356587177400500631468638240),(882,113812004331655),(886,75264413979659922675400818),(891,16040878255),(893,563013732679901244),(894,102816485163122),(896,76171219038350535755694252),(897,102816485294194),(898,481918149437284378),(899,12766281919373274669134),(900,508942495779250208),(901,12550619179),(913,13355960682153647923242),(928,7785570354),(929,896338109278166472930401714218),(930,581901339926824181354634535080),(931,842269347921576050),(935,13872514559911175979064),(940,12987016787981637378080),(941,70730646877534465519370282),(944,108203325485551235583762470),(945,8781650092015764512783),(952,157235464585223),(961,942168),(969,1121520014421336178),(997,1777779),(1002,71939720343209862184943754),(1010,12550815771),(1013,13872496542763753201752),(1014,70730351734178520023285898),(1015,12953485358),(1016,554655172680722377555208978568),(1020,9298276029012973985824),(1023,544999334170386520),(1024,1117024664621293736),(1025,74962256325246109491986630),(1027,128656485195914),(1028,3547423),(1030,11142297321521979711530),(1040,100617260548135),(1043,15033958433),(1045,8781695141206178521223),(1047,11437526296992653131814),(1048,5111781311226268831380321414504648),(1049,1062978716488294539),(1050,13825630351),(1051,8781578023424933281807),(1054,373840555345526790),(1061,69520835506098661749022734),(1063,102814874558598),(1068,9150512907648506642489),(1069,100616656707630),(1072,188024609194009),(1073,3481903),(1078,9335174030111171772494),(1085,3416445),(1086,9150593972441799458873),(1088,563013732679901276),(1091,544997684231667760),(1099,3416411),(1100,767557280882864818791282458630),(1107,1085494517078286505),(1109,15101075609),(1112,1751939288917991434),(1113,1004405533523173545),(1119,13208413754460270542886),(1120,8634112177563386011744),(1122,1008919579114192929),(1126,37783396483986388673036367),(1130,138553498763357),(1137,37783396497502685851615297),(1138,5111781311226268831380319266767016),(1139,544997684231733304),(1144,3416435),(1145,1135020362305347662),(1146,9150639008432972570679),(1150,13651153631026661179442),(1152,1085466478122492076),(1157,13208332681418425950255),(1158,1071985919098314891),(1161,932341891634372743),(1165,1117015865776078881),(1168,3481963),(1173,9150666030035837517881),(1181,74962256262181963698995232),(1185,74962293218737005958660296),(1193,123709286916303),(1194,1914056233065988110),(1195,11438053213201253146639),(1199,1013431976446238880),(1206,13208413754460270772303),(1208,1135043461982658740),(1211,100617461899411),(1219,13356005721448725102671),(1221,824258249356419210),(1222,12953297049),(1223,123709622419609),(1225,1080990368231456839),(1226,8855365002463449587776),(1227,1558314197057093658),(1245,1035928531555958952),(1247,136354476007629),(1248,1067476821644869837),(1249,13208413754460270772294),(1252,136904701575337),(1263,190221686227003),(1275,1053945129088696492),(1277,1085490118025142441),(1283,132504104632497),(1285,19193397277),(1289,16175128798),(1293,3099408830539973672970),(1303,563012083009585200),(1304,22952960088),(1311,12886179866),(1313,3099408829990217859078),(1316,614090803521092522910729764896),(1318,157235464757274),(1321,195171434831948),(1322,11142914397693721042986),(1324,15772401871),(1325,15772426447),(1332,1013430876934242385),(1352,96718677800186443045756969),(1355,7708107968796173888456230609363004),(1360,9298244509318174605513),(1369,15772475614),(1372,1121523315976560841),(1374,136903761952921),(1375,16175161566),(1393,842273747645841542),(1394,842273747646120104),(1403,12765561273608269152262),(1404,16174817326),(1419,76171219038350535755956427),(1431,136905574113449),(1433,22952173656),(1438,1040445325121503367),(1444,1139544862251368625),(1445,1581105),(1454,102816082509963),(1456,508942496047685664),(1457,1058448728716075162),(1460,11806479223652350337056),(1461,27179311110),(1462,123709890822301),(1463,8302034751047790559389),(1468,37783396483980339681173563),(1469,14564352146),(1502,16175055055),(1513,13824811023),(1521,12322934001327489499150),(1524,927847080649941007),(1540,14832787602),(1541,9335151511013455913098),(1546,102816082665626),(1550,102815948431406),(1552,10469777501),(1555,8670987641421523443850),(1562,1139544862251368620),(1570,1004403334030155942),(1577,1121530463741853863),(1582,12987016787981905813536),(1584,13577348635934797389872),(1593,1558304301116940314),(1594,1117024664621359272),(1602,584374197137547169209099985036),(1603,15503966415),(1607,106114617516192),(1610,1135035757279961163),(1621,15772401839),(1624,1085491219280551951),(1630,15503966383),(1634,927841582420713487),(1635,3099395317540457693199),(1637,74961998034765641493454996),(1640,16175194158),(1646,1135033563760001095),(1649,896344757853309730557782392874),(1657,1053965470992777249),(1664,85772310077578),(1669,131954280636463),(1677,9150404784419448447030),(1682,129205167063215),(1686,842273747176325270),(1689,1035952721415782575),(1691,16711819465),(1695,1558308700170084378),(1700,127005875388591),(1707,100617059377302),(1708,102816082665619),(1710,126447528566823),(1711,126456051392551),(1727,1504258905692782639),(1732,1008919572671488015),(1734,1581089),(1738,224306882355276),(1743,544971292731113504),(1750,102816284008587),(1751,190229135458363),(1761,136905574064281),(1766,16175055023),(1767,792729753094307879),(1772,136351656190009),(1778,13872496542763753201720),(1779,9187491980683265704093),(1781,222654258888719),(1786,1071985917487882413),(1789,1288165843339771936),(1791,100617260572810),(1793,936862535235256395),(1796,190223229730842),(1800,9298023757610289201184),(1804,1071984270166507591),(1812,129205167022126),(1814,1071953479478657070),(1820,136903694819497),(1828,19194306592),(1834,102816216883354),(1836,106114953125934),(1842,9298240005716868702286),(1846,3408064),(1854,131951865233435),(1859,131953878499355),(1874,12483518599),(1876,1523739),(1880,4464621008333423632416),(1886,100615582834826),(1888,8855491110951476633678),(1891,1121528262638026956),(1897,106114684526745),(1899,132504104632480),(1906,1058448728514699406),(1910,105561236906039),(1922,9298240005718076661856),(1923,1841998087929872399),(1924,8781708649256550097035),(1940,927825094242934862),(1952,10469515297),(1955,106114751733806),(1958,132504104468526),(1963,14899863727),(1968,128650578813027),(1972,16040943662),(1988,842272097640358027),(1993,12886179873),(1994,1117015860943790113),(1996,9150638968851158327395),(2004,121509860958346),(2005,111834272426520866441510962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c288800f05b1 0x1a3c00f80990032 0x3e00186e108f6 0x109421687cb0911) (w 0x4543d28c950762 0x290a00cc47b0d36 0x123c21285750796 0x184c24486b1085a)) (q (w 0x41c07482e907e2 0x14441d8806d0f06 0x1a3c30e81150f4a 0x11e4478847b0d36) (w 0x1444174855c80d7 0x1e0c181847b0d1e 0x37438c80998762 0x12242168645084a))) (q (q (w 0xec4036878307e2 0x1ac23d869b022a 0x7c22e800f09d2 0x1b82035c003002a) (w 0x191421280dd0132 0x1e0c1f88489085a 0x1a6c08a83b100da 0x7c22e801908f6)) (q (w 0xc007806b002a 0x3e4c6800c8007 0xc00cc8ab0019 0xf64150801c80d7) (w 0x4a423586a30e36 0x263446a401d849a 0x934094804b003a 0xe035800d0006)))) (q (q (q (w 0x229a00ec1ff0ad5 0x9ea035c10506ea 0x209c0944099897e 0x2ee1268128816f) (w 0x1f0405ec38b0d09 0x30e3d187c70f72 0x32e001815d0aad 0xc11886790bd1)) (q (w 0xfec4048dfa819b 0x1fe2072c3d908e2 0x312077c0bb019a 0x308407240c5826a) (w 0x1a1c21440f59f26 0x1bbc265877481f7 0xfec33683170502 0x9a42c680fb06fe))) (q (q (w 0xde419083390366 0x15842b284bd104e 0x1bc368815f0972 0x1ab42f080d105ea) (w 0x33438b82990bfe 0x17c432a86db01ce 0x1ac07a80bb0196 0x34024800308be)) (q (w 0x3343448142819b 0x12405d845f00d6 0x201c1bc406b801a 0x57c25c880109ce) (w 0x1ab42f082f500de 0xc1c085f1027e 0x3ee59e85e0819b 0x3340018143032a))))) (q (q (q (q (w 0xbd40bb8912819b 0x1ac06685e10be2 0x124001845f01ea 0x17fa035c0bb001a) (w 0x312066c003027e 0x1745bd8005013a 0x2bc05d857f099e 0x34035800308be)) (q (w 0x3ac04280c4813b 0xaac1528dad1a02 0x2cf405c84ab0b92 0x117c0578143032a) (w 0x34024809d0006 0x1c2042c0bb00d6 0x1fc2038c0030bbe 0x65403880b5005a))) (q (q (w 0x12400180af0286 0x21455c80bb001a 0x2740a18195167a 0x2ec024851308be) (w 0xc03580af001a 0x39c5bd84ce805b 0x117a038c0030afe 0x34024819501f6)) (q (w 0x2ec01680710286 0xb6001806b015e 0x1740758d2d04e1 0x19d45b182690126) (w 0x50432a86db092e 0x1552035c003027e 0x3aa042c1950006 0x9c40b28e551ab2)))) (q (q (q (w 0x17c40a18195010a 0x112c772408580d6 0x24e04284970342 0x80c48985210011) (w 0x27600188b304e2 0x104c19c831305e5 0x65c06789bf09de 0x4d43f8805d049e)) (q (w 0x117c004806f0052 0x12400180bb02aa 0x118c5184029801a 0x10d407281830d1e) (w 0x274014823908f6 0x22cc1388093008a 0x117c7c9806b010a 0x2ec00680490006))) (q (q (w 0x21422f4029805a 0x2bc05d800d0092 0xa601680030052 0xc32a86db1a65) (w 0x34441384b6808b 0x3402480bb0bfe 0x213c2bc405d8006 0x1ae24b8ee500de)) (q (w 0x2d242c683431491 0x244c10180df03de 0x55405788270012 0x174459827100d6) (w 0x2ec016802908be 0xb600680490006 0xc01680050bc1 0x3402480bb0052)))))) (q (q (q (q (q (w 0x8ac07740298e36 0x93405d80030166 0x50c05780e4805b 0x34024823d005a) (w 0x12c46a824d0006 0x3c38d80bb0052 0xa843d1400f8052 0x1174076402998ba)) (q (w 0x294c01e402d801e 0x270c058848b0926 0x1e1c39082e7097e 0x7c00187850efa) (w 0x3201ec00f0dc2 0x7aa024c0030b7e 0x50c05781530786 0x17c0688c15019a))) (q (q (w 0x32c389829f096e 0x17600181290be2 0xc007800b0bf1 0x3c02e819c80d7) (w 0x125c0d28dfe80bb 0x3409b82350152 0xd0c20b406f8006 0xbbc24b85450426)) (q (w 0x1bc389847b0c3a 0x17409481f9008a 0x176001800f003e 0x5401089010695) (w 0x103c00d4021801e 0x4a4007800d00ba 0x3a00dc00f033a 0x352200dc01b0032)))) (q (q (q (w 0x38c15885870426 0x3c00f87270e2a 0x3a94045405d8c56 0x6c08a81010082) (w 0x1be00680a1027e 0x5c41588a970e49 0x540018107012a 0x11ec347861d022a)) (q (w 0x17dc00d84710ce2 0x216007845d003e 0x2140b880f70f1d 0x17dc17f8aa1020e) (w 0x54216846f16da 0x8c0fc811508ba 0x1874736887b112e 0x6c001847b0d1e))) (q (q (w 0x402042c00f003e 0x9a411d80870122 0xfc44b883eb074e 0x7c00a848900de) (w 0x3c00181f9022a 0x21437040878036 0x3c23d868f010e 0x1b8417f836e810b)) (q (w 0x214207848916da 0x6c08a8015001a 0x216001800f03f2 0x293406883dd0201) (w 0x193430e8069001a 0x174388847b08e2 0xc0fc80850046 0x45400780150912))))) (q (q (q (q (w 0x2a845b6808b8036 0xc01181f9002a 0x3a1a048c00f003e 0xc52680f90062) (w 0x17dc00d8115001e 0x8c22e842d08de 0x187473688970006 0x1c44007801f08f6)) (q (w 0x244045808500ba 0x1e7415887048063 0xc43bc86630f4a 0x8c00f845d005a) (w 0x1743888003001e 0x141c2be402d810a 0x332c13485670b1a 0x25dc10680a11812))) (q (q (w 0x27ec39382370286 0x54001800d0be2 0x6c08a800f003e 0x8444194031885a) (w 0x4fc0a0898b0a5e 0x176007801f001a 0x1f3c3dd89c30f91 0x3c22e801f19ba)) (q (w 0x6646d78500810b 0xc7a045c5f10286 0x53c0158c4509c2 0x2c17e8015001a) (w 0x1c5a048c00f08ba 0x244045850700f6 0x16dc264848b010a 0x2db4018803d00ba)))) (q (q (q (w 0x10b42378449089a 0x39b444b800303f2 0x1bbc367847b0d1e 0x7c23a86b708d6) (w 0xc6274800f005a 0x542f885171285 0x34007840d131e 0x147c02c8c84807b)) (q (w 0x45400a8489131e 0x166006800f0036 0x355c05580bf0081 0x122403780590286) (w 0x45400a800d0062 0xc600781f90036 0xc09f820d1375 0x35fc4ef877c8083))) (q (q (w 0x3c00a804f0642 0xac26e831e809f 0x54006804f0286 0x25b4392402b801e) (w 0xac027c7210e3a 0x2db42db84c90916 0x7e4216846f0892 0x1a0473688970006)) (q (w 0x7c23a86b708f6 0x3c22e800b05fa 0xb401880410e22 0xae245804e8017) (w 0x122401e897107aa 0x5401880410016 0x1adc001801b022a 0x3c00f802d08ea))))))) (q (q (q (q (q (q (w 0x11242db83308017 0xc6007801f0006 0xc4244897107a9 0xc024820d007b) (w 0x454007801f002a 0x2c37040418036 0xb40fc8041092e 0x19a438a400b801e)) (q (w 0xd543bb40418686 0x225c0f787270082 0x19c423d861d1cda 0xbfc216800b08e2) (w 0x3c0fc801f16da 0x104665856c8083 0x6c08a80150be2 0x34050813f005a))) (q (q (w 0xff2024c00f03f2 0x17c40a080490056 0xb423a86b708ba 0x3c0fc801f089a) (w 0x54020834a8057 0x13c005802d001e 0x1adc01580310916 0xae0fc802d08ea)) (q (w 0x992020c0f90ef9 0x1040a585af058a 0x6c0348a4d0446 0x1ee414082ae8083) (w 0xfac0b98657074e 0x1c44015848907e2 0x45422e80150082 0x197423d868f0c3a)))) (q (q (q (w 0x2c389802d08e2 0xae00d800f0006 0x216434589570cd1 0x1e243bc86630f4a) (w 0x1974338845d0be2 0x2c389801f08e2 0x23c0644049801e 0x95c12c83e50b4a)) (q (w 0xcc4018846f0892 0x1240158497010e 0x3423d868f0016 0xc0fc801b022a) (w 0x2e016800f003e 0x9b40a282450e39 0xcac0cd848b0556 0xae007845d0006))) (q (q (w 0x1bb419081790e39 0x1c444dd80690556 0x2bc0a185f10056 0x12f46e180030f26) (w 0xae006800f0baa 0x103c24484d916d9 0x175400d8115002a 0x1c52018c00f001a)) (q (w 0x1c8438f8727052e 0x122421681f90062 0x6c08a8015081e 0x3c016801f0056) (w 0x3c370800b001a 0xc844ef87148057 0x50c2f887451bea 0x12242168793015e))))) (q (q (q (q (w 0x54006800b081e 0x39b444b801b022a 0xc38980410e22 0x11ec30e84710cba) (w 0xc6016800f0056 0x15f4283801d06d5 0x125c2fb83310b1a 0x17c402087110062)) (q (w 0x1e4c057814308ba 0x2db417f8713085a 0x34005840f0912 0x7e400d8115002a) (w 0x187473688970006 0xac238865d08f6 0x1b84007801f005a 0xc54392400b801e))) (q (q (w 0x1a2c03183650686 0xba445385ff01a2 0x12241f8843105c2 0x45400a8aa116da) (w 0x39b444b80230526 0x2c0358713003e 0x6c007800303f2 0xae3b88af6803b)) (q (w 0xbac0a984d71c31 0xac06881090bfe 0x39b444b80230be2 0x2c23d86810c3a) (w 0xbfc00d800f0006 0x3c0fc842d16da 0x31d4415884e8057 0xb62f880030bfe)))) (q (q (q (w 0x48c20d898711e9 0x8c39083a90e4a 0x11ac3778e6d0d86 0xcf423d868f07d6) (w 0x200c24582e3131e 0x12e425e800d081a 0x10c4170802d02a6 0x74015848907e2)) (q (w 0x1ac3898115002a 0x3c00d81f90016 0x20f200ec5f10006 0xcf417182e901c2) (w 0xfc44c7843107d6 0x3c23d868f001a 0x11743858a54805b 0x5455084710c9a))) (q (q (w 0xc0078023003e 0x344016848916da 0x5400e8711149a 0x2c23d861d022a) (w 0x1b8400d800f03f2 0x1adc027401d801e 0x122c010801d08ea 0x7e4022806b02aa)) (q (w 0x8600e800b0006 0x11401084970079 0x6c08a801f002a 0x2c001800f03f2) (w 0x108c0bc4021803a 0x1c7417384690d16 0x84016c71100d2 0x7600786e1003a)))))) (q (q (q (q (q (w 0x171c52682ab0fc9 0x2db401584d30e22 0x7c044847b0c3a 0x54006840f0912) (w 0x7e400e801b022a 0x86001800f0016 0x17c46fa8d250059 0x2bc7c48fa90286)) (q (w 0xc0fc800b00e2 0x74207848908ba 0x6c08a8015001a 0xdb2015c021001e) (w 0xb041dc8cdd192a 0x99c0a288370e2e 0x21ec340865d082e 0x11ec238858d0426))) (q (q (w 0x125c19883d31cda 0x7c2f880210056 0x10b4035871308ba 0x54006840f0912) (w 0x2bc0a1801b022a 0x2c0fc801d00e2 0x3c3708003001e 0x284c001c00f0032)) (q (w 0x360018caa8017 0xd3a007c0031b99 0xd8430340158006 0xc55f4019932e) (w 0x7618584668037 0x1bea00fc0031565 0x261c54885b10312 0x38c38c87270562)))) (q (q (q (w 0x39b436184710ce2 0x1c9424e83a50e3e 0x1c5400f8721104e 0x1c62010c00b0252) (w 0x38c01087110592 0x747c940218e2a 0x4a405b802b8006 0x17ca010c7170042)) (q (w 0x34388402d8006 0xa8401487c6801b 0x1c440018cbc8053 0x76001801c8063) (w 0x1d6a01ec00300f1 0x373c38840418d06 0x1260018406808b 0xe2c027c25518b9))) (q (q (w 0x1760018bbc80b3 0xc29a88310265 0x1ae001839d0a5a 0x37ac30482ad0145) (w 0x11ac3358b6900c2 0x1f40a481e680df 0x1b3420b8619056e 0x14443d1407188ea)) (q (w 0x1e623d868f0f72 0x1fc03dc0210e39 0xcdc233407d8e32 0x3aa4322842d022a) (w 0x1f605b812900fa 0x20f2042c0150e41 0x19c031865707fe 0x11a2043c42b02f2))))) (q (q (q (q (w 0x1a6c21c8087083a 0x1252044c2e708f6 0x10a41d483230daa 0x1a6c23586ef0c5e) (w 0x19dc37386b108f6 0x21c36a830c8117 0x1a04358808b0682 0xb9c23d869b0d1e)) (q (w 0xc9c1a080868117 0x22fa043c2e718e6 0xf9c089883d0022 0xb14630401187fe) (w 0x23e3f588e70ba6 0xc72048c3ff01f9 0xefa049c28b0b2e 0xfc41c188e7058a))) (q (q (w 0x4542278305090a 0x124a04ac003097e 0x1a6c34080870116 0x1e9466e89c308f6) (w 0x3e4c39084bf012a 0x11d435b846b0d9e 0x2160428128810f 0x2c419480110cad)) (q (w 0x12fc30e846b0d9e 0x10a431784750d6e 0x21c38c847b0d36 0x1ec3928ea9002a) (w 0x84094807d016e 0x24c0974011810a 0x23c3bc83ff0562 0x4421c84370112)))) (q (q (q (w 0x1be437786cf0cd6 0x3aa400a808708d6 0x1c94042807d016e 0x46010812900f6) (w 0x3e4c39080950e4d 0x1c9400a846b0d9e 0x8609480b700f6 0x2de417283ff0861)) (q (w 0x174c017407d8e2a 0x23c1ff839106ee 0x48403e8439086e 0xd7c23586ef0d9e) (w 0x440108721097e 0x4a403d8725002a 0x7ec15a40118e2e 0x19c088402184fa))) (q (q (w 0x19e10085a2805f 0x13d203dc0590219 0x824001829f0ec6 0x3ca43d1407d8a7e) (w 0x21e6c68128810b 0xa7c13380650099 0x2262026c4750c32 0xce019814b00ca)) (q (w 0x18c087803b17c5 0x43401981108077 0x7a2019c8090cba 0x1e6c3d18047010a) (w 0xc52c40478f3e 0x2160018c8680c7 0xfec35a860b0f91 0xa601488f306fe)))))))) (q (q (q (q (q (q (q (w 0x2260018f570e21 0x1202045c003090d 0xc241408f8006 0x256001837c8127) (w 0x270204ec00312bd 0xc5b740a18006 0x2ae00187d48147 0x6e2057c0031bcd)) (q (w 0xc3f640b18006 0x2d600185fa8167 0x1a9205bc00308ad 0xc18240b98006) (w 0x2fe25f85588007 0x1c42062c3f10cad 0x7240d440c982a2 0x3360cf87108197))) (q (q (w 0x1c42067c1c902cd 0x2d7438840df8dee 0x396613871081c7 0x1c42073cd590e21) (w 0x17fc388400f801e 0x2ce059871081d7 0x27da076cc8f0e21 0x2d438840ef8392)) (q (w 0x3d61388710816b 0x1c4207bc2890e21 0x15c438840f98666 0x2e605c871081f7) (w 0x1c4207ec7470e21 0x27c38840ff88aa 0x4061d88102813f 0x42081c4d30c19)))) (q (q (q (w 0x21c38b4011810e 0x4540018f92820b 0x4260a582668007 0x42e001840f08cd) (w 0xaa087cd370c71 0x44e05d8129010e 0x10b45b682ff06a9 0x70c38c840f0126)) (q (w 0x4540438f930e2a 0x11ec34d84711012 0x2ec0948113020a 0x1247c940118022) (w 0x2af408185cc810f 0x40e17c87b48177 0xe4639842d0bd9 0xf1c1db858d00b6))) (q (q (w 0x11ec34d857b0aee 0x143428384750dbe 0x1b0c19384eb0a16 0xebc3c7403988f2) (w 0x1e343cb87910f12 0x142415b830880b7 0xadc3678308820b 0x1c245b0846b04ee)) (q (w 0x2032089ceb103ee 0x42208ec18703e2 0x97a084c4710cba 0x2ac17d411d823a) (w 0x742055c22f0166 0xf438d41239042 0x4374859c807b 0x49603280611bd6))))) (q (q (q (q (w 0x252082c24b0209 0x238a04ac535162e 0x111431f87a51d82 0x49e23f86b9097e) (w 0x22094c43b0c9d 0xa4c008412d8bbe 0x4c63298c34825f 0x1f0c02b88f50e9d)) (q (w 0x11ac377876d0f82 0x12e025801080af 0x42099c2a70021 0x8b40084135844e) (w 0x5060d28010827b 0x420a4ce290021 0xaa4008414d8546 0x5461528010829f))) (q (q (w 0x420a9c2350021 0x3340084155983a 0x55e11c8010819b 0x420aec2330021) (w 0x39400840e381c6 0x57e572801081cb 0x420b1c5550021 0x4bc15d40e781ce)) (q (w 0x59e2a9801082cb 0x42075c0eb0021 0x191c00841699e12 0x5de2de801082e3) (w 0x42077c0ef0021 0x23400841798cf6 0x61e3508010811b 0x420c4c1dd0021)))) (q (q (q (w 0x10c0084017802e 0x63637e80108087 0x420c7c7030021 0x4bc00040f581ea) (w 0x3de07b80108003 0x4209bc1370021 0x3ec00841938dca 0x6562e0801081f7)) (q (w 0x4207ec0fd0021 0xd5c008419795c6 0x2a605480108333 0x69a0bec12f02f9) (w 0x9ac008419b825e 0x3c609780f08023 0xca038c12f00e1 0x4bc01c4033825e))) (q (q (w 0x49609781248073 0x1f2449580710219 0x1dbc3c887b50f8e 0x2162038c4711012) (w 0x1e6c3d18de50fde 0x4be35186ef0eb2 0x444133805f0089 0x29a022c65d1012)) (q (w 0x246c14687210132 0x67e42d8188833b 0xfec3dc833b0f45 0x346c2ba41a187d6) (w 0x23920d1c40b0eea 0x1ee20d2ccd10b02 0x64c01e41a79f32 0x4f609e8562807b)))))) (q (q (q (q (q (w 0x14a407c80250165 0x2ce6ec82b4804b 0x1c6a07cc213029d 0xd120d4c72502b2) (w 0x20243c4878d00f6 0x1a0423586a308e2 0x376407f41ab88f6 0x4ba064c0c908e2)) (q (w 0x324605858d07f6 0x3f4075813f0356 0x12c0a480cd0ba2 0x2240d4872108d6) (w 0x24ec03d87a28193 0x1a8c34080c90f8e 0x11c4235847b1012 0x2f4291407b8112))) (q (q (w 0x1ec38f88c5051a 0x1c6c0a480890096 0x3924055407b8266 0x50c7a380250157) (w 0x5240aa80f5031a 0x38442288218817b 0x2f4038872507f6 0x1ec23888090352)) (q (w 0x3d1c01280fc80e3 0x5540a4818d0286 0x6a40388713033a 0x4cc38d80f500f6) (w 0x11ac3518028804b 0x1c3a014c02500f6 0x11a038cf471da6 0x11e38983db0c66)))) (q (q (q (w 0x5540c680710285 0xa3446688c4817b 0x11c05e80a70e42 0xa408d80c307f6) (w 0x11ac23d86ef0d1e 0x9403d81a90292 0x1e7a012c71b0266 0x392014c7b50e46)) (q (w 0x9203dcf69121a 0x1c402340bd86c6 0x27c0c787250286 0x1bbc413811b0292) (w 0x1a3c0d083b108d6 0x643cd404788f6 0x10c43458cdd0132 0x661fd847b0d36))) (q (q (w 0x643da80f30f3d 0x12c06880470186 0x22405e8713104e 0x39200cc71b004a) (w 0x13c2012c07b01c6 0x1e74246815102c2 0x182a023c4750dbe 0x11c4404838b009e)) (q (w 0x11ec340846b0d46 0x1e6c0c28046809f 0x14443da40478266 0x4c086804700b2) (w 0x202435186810d1e 0x34238846b08f6 0x3424b80670112 0x3c2009c3630032))))) (q (q (q (q (w 0xec01780478c36 0x1eec3e187a5091a 0x20241e080f70f92 0x248423d868108e2) (w 0x39943ad403b88fe 0xfbc1b086ba80b3 0x44406e80e1084a 0x1abc219810d0762)) (q (w 0x2024347869b0076 0xb3a01dc47108f6 0xbc62e861b0c12 0x1f0c3d2860b01b2) (w 0x11ac35184711012 0xe3473284c680e3 0x1abc21983070716 0x16e439080710d6a))) (q (q (w 0x3423586f90d46 0x6400980890076 0x4e007871b049a 0x11a00cc3c10049) (w 0x24843dd87c3091a 0x11c440480d908fe 0xee01e8012804b 0x1e6201ec1590e49)) (q (w 0xec01e87a700fe 0x4c0068497026e 0xf6068814e8077 0x6640ca4047830a) (w 0xf425b407182aa 0x39c0a14017802e 0x1ecc288879c807b 0x3eaa03dc47b0d1e)))) (q (q (q (w 0x1b7c0a682130072 0xf4038848d08ea 0xe6006807b033e 0xe43cd804f1a7d) (w 0x1a6c1ae872100f6 0x70201cc00d08f6 0x23cc02c8213008e 0x186c458403d9f56)) (q (w 0x36462e8443059e 0xf41c5860b0436 0x1a8c340869b0dbe 0x11ec23a807b1012) (w 0x1c8401c847108d6 0x4c01d800d0112 0x123410380f08073 0x3c01c403b864e))) (q (q (w 0xa3403f88c48073 0x248406c803a807b 0x186c23f861d0d02 0x1e9c3d4879908f6) (w 0x34044803d0072 0x4da01cc0130106 0x4c01c800d092e 0x6201cc18b0027)) (q (w 0x1d0c3c7403b94b6 0x3c09e8150807b 0x554009803b032a 0x3c0988150808f) (w 0x4c01d8047000a 0x1874055404782aa 0x4c01d80cd08f6 0x2e41708240809f))))))) (q (q (q (q (q (q (w 0x11ec347804f0a52 0x1c72027c0130076 0xbc38f8025075e 0x11fc490847b0c3a) (w 0x1c840278059004b 0x4c01d8185008e 0x1c040398074805f 0x1ce6688581034a)) (q (w 0x1c04472817b1c59 0x1ee41a807599a2 0xf403d81ef0165 0x6140ca802f00e6) (w 0x19ac02380cd02aa 0x13c23f892108d6 0xa2017c0130076 0x11fc490871f004a))) (q (q (w 0x9601d818500b2 0xa62c0835b00e9 0x12442c87230571 0x17d415a859f0dc6) (w 0x248401e846b0cd6 0x8fc0a8403d88fe 0xf40f788e5027e 0x140128cd10052)) (q (w 0x554023804f005e 0x4cc009803b030a 0x940c681de804b 0x3bb4131402982aa) (w 0x11c432e87130e4a 0x3f400285a50426 0x940a484970052 0x1c4c0228470800b)))) (q (q (q (w 0x160028132804b 0x1c8438f83e30e39 0xd8c00240298e4e 0x4541d18466800b) (w 0x49c16a879a805f 0x248402b872100b6 0x21c233403b88fe 0x1166c68004807b)) (q (w 0xfac1f880030075 0x11401e83b100f2 0x14009847b0d1e 0x31a01dc00d0072) (w 0x1c6405b871d018a 0x140098d8d022a 0xb4a002c03b0072 0x2be4014403b9cb2))) (q (q (w 0x4cc00681850096 0x6340aa81de808b 0x84c72c8024808f 0x1140c68047029e) (w 0x14461a404586c6 0x4c07d800d02a2 0x144416a87b2808f 0x614099404f80b2)) (q (w 0x11c23d868f009e 0x3c1b1800d0072 0x940138194808f 0x4ac17b817f00ee) (w 0x1c3c69b84e30302 0x55c13381450b9a 0x24c04781510426 0x282c238865d00be))))) (q (q (q (q (w 0xa7c389847b0c3a 0x14023800f0316 0xd4c76340258026 0x1d5436b874c804f) (w 0x38e407540519cfa 0x163401380510146 0x94216849b0992 0x11ec43d861d1416)) (q (w 0x3c02284b71cda 0xb47b480df0316 0x4c00280470b46 0x220413f8736804b) (w 0x1c4c109841f04c6 0x264c66e8183096e 0x197420483ed074e 0x11c42c681730d1e))) (q (q (w 0x103c09484c908f6 0x92013c3f1080a 0x3da406f802706c6 0x11c007802d0316) (w 0x960098005008a 0x3b41ef84e30b9d 0xac1ce89530732 0x9408a80930116)) (q (w 0x43a013c013000a 0xb0c1d040458096 0x16c38f8727145e 0x11fc490810b0e42) (w 0x10b40458383008a 0xf2022c1150126 0x9c00c804515f2 0x660098005004a)))) (q (q (q (w 0x4540098f4d0079 0x1f2c00c4027804a 0x1c9c440871e8033 0x126c264858d0e42) (w 0x4a408a8093085a 0x4c0168f6901be 0x103c01d8466807b 0xb406f86cb007a)) (q (w 0x9408a80270032 0x53a002c013000a 0x158c0a9401982be 0x340028151026a) (w 0x34014402582aa 0x5e40128027830a 0x1a3c0274025800a 0x9601281328077))) (q (q (w 0x441ae803b08f5 0x6140aa80710286 0x46002819f001a 0x11200cc0430031) (w 0xee0068013068e 0x53c01ec5a70311 0x67c00881710032 0xe40028013004a)) (q (w 0xfc43ff4019801e 0x10405087c10f66 0x17aa012c5070a56 0x34401c802502b6) (w 0x30d42c68721030a 0x4c00c8155001a 0x3424b8005026e 0x59c0964025804e)))))) (q (q (q (q (q (w 0x3424b8005004a 0x960078019019a 0x534013c1350ac5 0x14021800d004a) (w 0x2a451f40398026 0x6406880830072 0x53201cc005004a 0x2d40cb4041804a)) (q (w 0x1402080190326 0x1e447e8c94808b 0x1147d583b11c12 0x1a6c36f80410426) (w 0x64068847b08ea 0x140b18039001a 0xdec2764039804a 0x3344020813502ba))) (q (q (w 0x6400280250072 0x4c0c58010804b 0x5c1374011804a 0x5e00280250022) (w 0x5c015803b0d91 0x3400280830026 0x58c012801901a2 0xf2006c011000a)) (q (w 0x340a9815f0086 0x14012819f0026 0x1e3a002c031001e 0x196438f400d99c6) (w 0x4619f8768801f 0x1e5c3c786590f11 0x218c5e981d28027 0x614002806308fe)))) (q (q (q (w 0x12c0c28028802f 0x98200bc177002e 0x7ca00cc21704ee 0x17bc2d5816d1bd6) (w 0x960a5847f10c6 0x94014c185029d 0x99c1098221042e 0x18643c6814b04ca)) (q (w 0x357c002402588ea 0xa610980288063 0x94018826703a2 0x186423f88630e26) (w 0x96390800508ea 0x1c0654017802e 0x1764503823f084e 0x157a003c13302a2))) (q (q (w 0x12018c0170a2a 0x8846f540399aba 0xee3e082ad105e 0xec01ec0370a05) (w 0x11fc43185ef101a 0x6623a86190032 0x367c0d881a704bd 0xa7c0e5864b0b3e)) (q (w 0x11fc35c85470032 0x99200cc4750dbe 0xe400c87b90502 0x1423a86190ba2) (w 0x1c01887170e26 0x21b200cc005002e 0xc60028301035a 0x50c01b816b0099))))) (q (q (q (q (w 0x83c0a580531216 0x17443c687650f1e 0x1c7a01cc47f0d72 0x47201dc14b007a) (w 0x72c38f864b091a 0x16e42a3803b053e 0x1b7c23f86b910c6 0x1c4c2e8871d08ea)) (q (w 0x1c00c80310072 0x1e00b83c1000a 0x99200cc01b002d 0x13401b401b8686) (w 0x1f0c24685030986 0xc60a5847f0d72 0x12342bb821302a1 0x163c23a86df0e3e))) (q (q (w 0x1c7439280050062 0x91c21f86648063 0x1ac00086150ed2 0x17c0328061198a) (w 0x15dc0f28081053e 0x1dd420587731a36 0x1b7c018876b0346 0x11fc23a86ef0d72)) (q (w 0x5c002801908d6 0x4240024001800e 0x129c0ba8264800f 0x782018c14b0946) (w 0xc201bc3831962 0x8846f586bf1ec2 0x1ae42dc8547000e 0x1423a861908fe)))) (q (q (q (w 0x400c871d053e 0x52000c713002e 0x400b81151dae 0x218c5a5880c8003) (w 0x4cc0c2871d08fe 0x380c2784017800a 0x221c0e782e10706 0x11fc35c87611386)) (q (w 0x52c2d5401980be 0xe64aa847e8063 0xc40c280f9000d 0x36c0034031800a) (w 0x18403280010486 0xa7c38b81f103ea 0x1400b871d0062 0x363400a40018e26))) (q (q (w 0xb4401240078002 0x60038001022a 0x2003c06f0e49 0x4e409d401786c6) (w 0xc65b580258d7e 0x14016853f17a5 0x18ac00bc29f002e 0x1060f680048077)) (q (w 0xf60e581cd0079 0x12da022c0630081 0x6c401a816501a6 0x51406781d102d6) (w 0x2d840fb824b0312 0xd6238864d0e12 0x4942bb80810a4d 0x624629824b0b1a))))))))) (q (q (q (q (q (q (w 0x40c01e859f0c96 0x19401a87b50f7a 0x14d429f803b053e 0x97400285d1005a) (w 0x1b7c02280550b72 0xb600b804108ea 0x2d840fb81050e3d 0x11ac36785b90e12)) (q (w 0xdc04a4035800a 0xee0428040806f 0x624067813f0a35 0xec02e8055000a) (w 0xb600b8041005a 0x11e29d833502d1 0x614004808d0245 0x1c840cb8005029a))) (q (q (w 0x11c238864d0c56 0x62004c1930782 0x1e542e8829f007a 0xf604187910f1e) (w 0xf400681cf053d 0x1e343c8820f0ec2 0x1adc04187950f1e 0x3623c86c308ea)) (q (w 0x230414f81f70031 0x1e9c3d587a90f5e 0x10c01380ee807b 0x1f0c2468018804f) (w 0x186c00340198f9e 0x194013871d0032 0x3401e829f03ee 0x1c8400480050162)))) (q (q (q (w 0x5c020802d0076 0xa2003c04100ba 0x2934080803901a2 0x187408588c51b12) (w 0x29450d400988f6 0x286c1c28310801b 0x1a423480e907ea 0x1e941d88783020e)) (q (w 0x1a3c30e87c90f9e 0x59200bc47b0d36 0x85c0a380390362 0x4413281f70182) (w 0xc43e87ab1b12 0x48415e87130ba2 0x11c432e86710232 0x41c070800c8023))) (q (q (w 0x1c842c783f5149a 0xaf47ca806d118a 0x11ec34d868f0c3a 0x25c1f88011002e) (w 0x10b4534400d88ea 0xba42ae842506d2 0xec408384690606 0x1a0430e811500d2)) (q (w 0x1423d869b0d1e 0x4623a809707e2 0x660038115022d 0x1d32013c0d70ea9) (w 0x293401380d70cb2 0x11ec34d861d0e0e 0x2bc32c88c4804f 0x9c39384110706))))) (q (q (q (q (w 0x1c8438f81f70012 0x1423586cf022a 0x260038121057a 0x1e7c73280a50791) (w 0x9940a380110596 0x5bc00b82810b1e 0x25c00683f10006 0x197400c82bd0012)) (q (w 0x1400f847108ea 0x5424e80070e26 0x1c08a82d1000e 0x34410280048007) (w 0x33ca000c0030002 0xfcc5994003803e 0x263c489950322 0x20c085801f0025))) (q (q (w 0x1ac436a8782801b 0x163c04d848f014a 0x1cbc1d187970cb2 0x3e4c006879510c2) (w 0xec408380090f16 0x4543c48be90f22 0x1a3c340861d093a 0x4041847b0d36)) (q (w 0x76a004c007000a 0x18bc3a08323079a 0x53406882130856 0x11ec34d85d10266) (w 0x1964001400d8762 0x3e54048800d014e 0x7540c281450312 0x1eac6c481f70072)))) (q (q (q (w 0x11c43268083118a 0x1a001c1190242 0x20c017400d9e82 0x7c00787268023) (w 0x24001800d0022 0x1c640038001000a 0x40418007002a 0xe7c980068003)) (q (w 0x638c80010159 0xa004c827000d 0x240008007003a 0x61c000c0071b1a) (w 0x1e23380408007 0x52c05f400980c6 0x1d943c8878d0f2a 0x3634c820b0e5e))) (q (q (w 0x11c2007c085000d 0x1d943c680118066 0x4e0008187000a 0x3c004849700cd) (w 0x14007800d0002 0x1a004c001030e 0x12003c00900ba 0x2638980010336)) (q (w 0x66a003c467000d 0x36002800104fe 0x3e00080d50b95 0x1cdc39c85090225) (w 0x56002800d0e7e 0xc1c1f9850f198d 0x44c14f86af0c36 0x1ccc39f87390d56)))))) (q (q (q (q (q (w 0x1da200bc005001a 0x5c395876f023e 0x1c24e80230e2e 0x1dd200bc001030e) (w 0x1c5c00a876f006a 0x1c0008187002e 0x4c003c00b093a 0x3400887348027)) (q (w 0x1c72006c001000a 0x11c400080050066 0x61c00687128023 0x1e00380130002) (w 0x61c00386990011 0x1e23387170002 0x20c389803b0021 0x1e0038d8d000e))) (q (q (w 0xa7c1c68f071b29 0x1abc35584b70c36 0x263c587910f2e 0xfe41f982d70049) (w 0x9f413b86cf0692 0x1c245b0846b00fa 0x12006c49d03ee 0x209c02240098012)) (q (w 0x9bc75e80068027 0x40a980a90282 0x342c1c1884a802b 0x7c057871900d2) (w 0x12408a80050056 0x3e4c00380150026 0x8c38e4017808a 0x186400d40198002)))) (q (q (q (w 0x1400c814b08ea 0x3e4c00a80130e26 0x1eaa009c017008a 0x5678287b10226) (w 0x168422383590175 0x1e9200bc001000e 0x360d687c9001a 0xadc00cc1bd0275)) (q (w 0x5f40e6859f001a 0x9f413b861d00ca 0x66c2928471053e 0x5c00285b90002) (w 0x1400b8009002a 0x50a004c49d0026 0x196c1638053165e 0x2f4a006c001099a))) (q (q (w 0xa7c351805f006e 0x24266800d08d6 0x1c4c0088013000a 0x19401884b68013) (w 0x1c2414f802104ee 0x19ac01f849d1d62 0x14390846b0d9e 0x2c38980090e2e)) (q (w 0x141a1819a8017 0xa043dc400d8002 0x1c5c238819b0066 0x2400580050002) (w 0x2641380030e26 0x2e38b800d0e25 0x187413e82770031 0x342c29287130c96))))) (q (q (q (w 0x1c5c0a181af0ab6 0x1420787931392 0x2c0008009000e 0x3600887128017) (w 0x1c4c0328d5f02f9 0x2c0008471053e 0x274007400b800a 0x240038115081e)) (q (w 0xcf44c7400f8016 0x51c1c183c90912 0x1c9c13284110a12 0x342c1a1871f0e4a) (w 0x186438b8721016e 0x3c23584750d9e 0x3e4c02481150746 0x1400480070002))) (q (q (w 0x600587130026 0x2f4c38e8d0b0b5d 0x12438980050056 0x24003800b1f26) (w 0xa7a000c0030002 0x40028bd3065e 0x20c0064003810a 0x419780030002)) (w 0x380011156 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h11 h31 h55 h59 h61 h72 h79 h92 h94 h95 h107 h109 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1213,(R u43 Z2232 43),(R u63 Z3271 63)⟩,⟨(R u1 Z426 1),Z1401,(R Z2482 u128 128),Z3686⟩,⟨(R Z720 u94 94),(R u34 Z1800 34),(R Z2750 u125 125),Z3881⟩,⟨(R u82 Z1012 82),Z2010,Z2958,Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1251,(R u45 Z2285 45),Z3341⟩,⟨Z497,(R (R Z1494 u94 94) u95 95),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u15 Z787 15),Z1852,Z2793,(R (R Z3914 u8 8) u72 72)⟩,⟨Z1064,Z2054,Z2994,Z4111⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),Z2343,Z3524⟩,⟨Z598,Z1618,Z2655,Z3800⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u127 Z2850 127),Z3944⟩,⟨(R u82 Z1114 82),Z2117,(R Z3094 u59 59),Z4160⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1363 u31 31) u59 59),Z2435,Z3591⟩,⟨(R u45 (R u15 Z633 15) 45),Z1746,(R Z2695 u114 114),Z3839⟩,⟨Z963,Z1962,Z2898,Z4032⟩,⟨Z1162,(R u98 Z2161 98),(R Z3201 u61 61),Z1162⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1226,Z2265,Z3317⟩,⟨(R u65 Z441 65),Z1406,(R Z2487 u128 128),Z3718⟩,⟨(R u15 Z726 15),(R u34 Z1811 34),Z2755,Z3885⟩,⟨Z1032,Z2017,(R Z2962 u123 123),Z4067⟩⟩,⟨⟨Z175,Z1264,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3460⟩,⟨(R Z510 u66 66),(R (R Z1498 u94 94) u125 125),Z2623,Z3762⟩,⟨Z815,(R u45 Z1867 45),(R Z2800 u114 114),Z3918⟩,⟨(R Z1072 u81 81),(R u45 (R u43 Z2065 43) 45),Z3001,Z4136⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2368,Z3540⟩,⟨(R Z614 u92 92),(R Z1629 u31 31),(R Z2671 u50 50),Z3813⟩,⟨Z926,(R u34 Z1922 34),Z2870,Z3952⟩,⟨Z1129,(R u34 Z2128 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4164⟩⟩,⟨⟨(R u15 Z320 15),Z1381,(R Z2458 u47 47),Z3613⟩,⟨Z652,(R u43 Z1764 43),Z2700,Z3848⟩,⟨(R Z967 u81 81),(R (R Z1982 u47 47) u55 55),(R Z2907 u128 128),Z4041⟩,⟨(R Z1179 u95 95),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1234 u72 72),Z2269,Z3324⟩,⟨(R u65 Z449 65),Z1413,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3724⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R u98 Z1828 98),Z2768,(R (R Z3900 u8 8) u72 72)⟩,⟨(R Z1046 u17 17),(R Z2033 u8 8),Z2971,Z4075⟩⟩,⟨⟨Z194,Z1271,(R u45 Z2331 45),Z3465⟩,⟨(R (R Z561 u79 79) u107 107),Z1504,Z2636,Z3773⟩,⟨(R (R Z824 u72 72) u79 79),Z1882,(R u127 Z2834 127),Z3928⟩,⟨(R u18 Z1081 18),(R u45 (R u43 Z2076 43) 45),(R Z3013 u114 114),Z4140⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),Z2374,Z3560⟩,⟨Z618,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2680,Z3827⟩,⟨Z949,(R u98 Z1938 98),(R Z2880 u55 55),Z3958⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3177,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z1391 u92 92) u123 123),Z2463,Z3619⟩,⟨(R (R Z670 u79 79) u109 109),Z1778,(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u18 Z982 18),Z1997,Z2912,Z4047⟩,⟨Z1184,Z2223,(R u127 Z3260 127),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,(R Z2273 u107 107),Z3333⟩,⟨(R Z484 u2 2),(R (R Z1470 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3738⟩,⟨(R u15 Z780 15),(R u98 Z1839 98),Z2783,(R (R Z3906 u8 8) u72 72)⟩,⟨Z1053,Z2042,(R Z2989 u50 50),Z4105⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R u45 Z2337 45),Z3493⟩,⟨(R Z588 u11 11),Z1516,(R Z2645 u123 123),Z3789⟩,⟨(R u18 Z890 18),(R (R Z1903 u97 97) u109 109),(R u127 Z2843 127),Z3936⟩,⟨(R u18 Z1094 18),Z2100,Z3071,Z4156⟩⟩,⟨⟨Z293,(R u82 Z1334 82),(R Z2379 u109 109),Z3575⟩,⟨(R u45 Z628 45),(R u98 Z1735 98),Z2690,Z3831⟩,⟨Z953,(R u98 Z1948 98),Z2889,Z4025⟩,⟨Z1156,(R u98 Z2154 98),Z3197,Z1156⟩⟩,⟨⟨Z406,Z1397,Z2470,Z3639⟩,⟨Z704,(R (R Z1794 u97 97) u107 107),Z2736,Z3873⟩,⟨(R u82 Z999 82),Z2006,(R (R Z2935 u59 59) u61 61),Z4053⟩,⟨Z1197,(R u43 Z2228 43),(R u63 Z3267 63),Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,(R u43 Z2233 43),(R u63 Z3272 63)⟩,⟨(R u65 Z434 65),Z1402,(R Z2484 u128 128),Z3688⟩,⟨(R Z721 u94 94),(R u34 Z1801 34),(R Z2751 u125 125),Z3882⟩,⟨(R Z1021 u92 92),Z2011,(R (R Z2959 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R u65 Z129 65),(R Z1256 u17 17),(R u45 Z2294 45),Z3385⟩,⟨Z498,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨Z789,(R u45 Z1854 45),Z2794,(R (R Z3915 u8 8) u72 72)⟩,⟨Z1065,(R Z2060 u72 72),Z2995,Z4112⟩⟩,⟨⟨(R u65 Z226 65),Z1288,Z2345,Z3525⟩,⟨Z604,Z1620,Z2656,Z3803⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),(R u127 Z2852 127),Z3945⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),(R Z3096 u59 59),Z4161⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z1364 u11 11) u31 31) u59 59),Z2446,Z3595⟩,⟨(R u45 (R u15 Z634 15) 45),(R u43 Z1751 43),(R Z2696 u114 114),Z3840⟩,⟨(R Z964 u81 81),Z1965,Z2901,Z4034⟩,⟨Z1168,(R u98 Z2163 98),Z3220,Z1168⟩⟩⟩,⟨⟨⟨Z88,(R Z1231 u72 72),Z2266,Z3318⟩,⟨(R u65 Z443 65),Z1407,Z2488,Z3719⟩,⟨(R (R u15 (R Z746 u11 11) 15) u47 47),(R u34 Z1813 34),Z2756,Z3886⟩,⟨Z1038,Z2019,(R (R Z2964 u123 123) u125 125),Z4070⟩⟩,⟨⟨Z187,Z1265,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3462⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2624,Z3763⟩,⟨Z816,Z1868,(R Z2802 u114 114),Z3923⟩,⟨(R Z1074 u81 81),(R u43 Z2067 43),Z3003,Z4137⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2369,Z3542⟩,⟨(R Z615 u92 92),(R Z1630 u31 31),(R Z2673 u50 50),Z3817⟩,⟨Z935,(R u98 Z1932 98),Z2872,Z3955⟩,⟨Z1132,(R u34 Z2131 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4165⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z1388 u92 92) u95 95),(R Z2459 u47 47),Z3614⟩,⟨(R (R Z666 u79 79) u109 109),Z1765,(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨Z970,(R (R Z1983 u47 47) u55 55),(R Z2909 u128 128),Z4044⟩,⟨(R Z1180 u95 95),(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,(R Z2270 u107 107),Z3325⟩,⟨(R u65 Z450 65),Z1447,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3733⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u98 Z1836 98),(R Z2779 u50 50),(R (R Z3901 u8 8) u72 72)⟩,⟨(R Z1048 u17 17),(R Z2037 u8 8),Z2972,Z4076⟩⟩,⟨⟨(R u1 Z205 1),Z1273,(R u45 Z2332 45),Z3467⟩,⟨(R (R Z563 u79 79) u107 107),Z1510,(R Z2641 u123 123),Z3774⟩,⟨(R (R Z825 u72 72) u79 79),Z1888,(R u127 Z2837 127),Z3931⟩,⟨(R u18 Z1083 18),(R u45 (R u43 Z2077 43) 45),(R Z3015 u114 114),Z4153⟩⟩,⟨⟨Z244,(R u18 Z1308 18),Z2375,Z3561⟩,⟨(R u15 Z619 15),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2681,Z3828⟩,⟨Z950,(R u98 Z1942 98),(R Z2881 u55 55),Z3959⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3194,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2465,Z3620⟩,⟨Z671,Z1779,Z2730,Z3861⟩,⟨(R u18 Z983 18),Z1999,Z2932,Z4048⟩,⟨Z1186,(R u43 Z2224 43),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1245,(R Z2274 u107 107),Z3335⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u15 Z781 15),(R u98 Z1840 98),Z2787,(R (R Z3909 u8 8) u72 72)⟩,⟨Z1057,Z2043,(R Z2990 u50 50),Z4108⟩⟩,⟨⟨(R u1 Z212 1),(R Z1282 u81 81),(R u45 Z2338 45),Z3495⟩,⟨(R Z590 u11 11),Z1525,(R Z2646 u123 123),Z3791⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1904 u97 97) u109 109),(R u127 Z2846 127),Z3937⟩,⟨(R u82 Z1103 82),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3086,Z4157⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z1337 u92 92) u94 94),(R Z2380 u109 109),Z3578⟩,⟨(R u15 Z630 15),(R u98 Z1736 98),Z2691,Z3833⟩,⟨Z960,(R u98 Z1950 98),Z2891,Z4028⟩,⟨Z1158,(R u98 Z2157 98),(R Z3198 u61 61),Z1158⟩⟩,⟨⟨(R u1 Z411 1),Z1398,Z2474,Z3641⟩,⟨Z710,(R (R Z1796 u97 97) u107 107),Z2745,Z3874⟩,⟨(R u82 Z1000 82),Z2007,(R (R Z2938 u59 59) u61 61),Z4056⟩,⟨Z1200,(R u43 Z2229 43),(R u63 Z3268 63),Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1217,Z2261,(R u63 Z3273 63)⟩,⟨(R u65 Z437 65),Z1403,(R Z2485 u128 128),Z3691⟩,⟨(R Z722 u94 94),(R u34 Z1802 34),(R Z2752 u125 125),Z3883⟩,⟨Z1023,Z2014,(R (R Z2960 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R Z1260 u17 17),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3417⟩,⟨Z504,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3759⟩,⟨Z793,Z1855,Z2795,(R (R Z3916 u8 8) u72 72)⟩,⟨Z1069,(R Z2063 u72 72),Z2997,Z4113⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1290 18),Z2355,Z3536⟩,⟨(R Z612 u92 92),Z1623,Z2664,Z3806⟩,⟨Z917,(R u34 Z1916 34),Z2855,Z3946⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),Z3111,Z4162⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2450,Z3596⟩,⟨(R u45 Z637 45),(R u43 Z1754 43),(R Z2697 u114 114),Z3841⟩,⟨(R Z965 u81 81),Z1971,Z2904,Z4035⟩,⟨(R Z1176 u95 95),Z2166,(R (R Z3224 u125 125) u128 128),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1232 u72 72),Z2267,Z3321⟩,⟨(R u65 Z446 65),Z1411,Z2499,Z3721⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),(R u98 Z1826 98),Z2757,(R (R Z3895 u8 8) u72 72)⟩,⟨Z1039,Z2025,Z2965,Z4073⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1267,Z2329,Z3463⟩,⟨Z546,Z1501,Z2627,Z3764⟩,⟨Z819,(R u45 Z1872 45),(R Z2804 u114 114),Z3924⟩,⟨(R Z1075 u81 81),(R u45 Z2070 45),Z3004,Z4138⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),Z2370,Z3543⟩,⟨(R Z616 u92 92),(R Z1631 u31 31),Z2678,Z3823⟩,⟨Z936,(R u98 Z1936 98),Z2876,Z3956⟩,⟨Z1135,(R u34 Z2134 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4166⟩⟩,⟨⟨Z342,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2460 u47 47),Z3616⟩,⟨(R (R Z667 u79 79) u109 109),(R u43 Z1766 43),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u18 Z972 18),(R (R Z1984 u47 47) u55 55),(R Z2910 u128 128),Z4045⟩,⟨(R Z1181 u95 95),(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),(R (R Z3229 u94 94) u128 128),(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1236,(R Z2271 u107 107),Z3327⟩,⟨(R u65 Z452 65),Z1453,Z2525,Z3735⟩,⟨Z777,(R u98 Z1837 98),Z2781,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1051,Z2039,Z2977,Z4077⟩⟩,⟨⟨(R u1 Z206 1),Z1274,(R u45 Z2333 45),Z3488⟩,⟨(R (R Z564 u79 79) u107 107),Z1513,(R Z2642 u123 123),Z3786⟩,⟨(R (R Z827 u72 72) u79 79),Z1894,(R u127 Z2840 127),Z3934⟩,⟨(R u18 Z1087 18),(R u43 Z2080 43),(R Z3016 u114 114),Z4154⟩⟩,⟨⟨Z282,(R u82 Z1322 82),(R Z2377 u109 109),Z3572⟩,⟨(R u15 Z621 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2682,Z3829⟩,⟨Z951,(R u98 Z1943 98),(R Z2883 u55 55),Z3960⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3195,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R (R Z1393 u95 95) u123 123),Z2466,Z3632⟩,⟨Z698,Z1791,Z2732,Z3864⟩,⟨(R u18 Z985 18),Z2002,(R (R Z2933 u59 59) u61 61),Z4049⟩,⟨Z1187,(R u43 Z2226 43),(R u63 Z3265 63),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1247,(R u45 Z2281 45),Z3337⟩,⟨Z488,(R (R Z1473 u31 31) u61 61),Z2594,Z3741⟩,⟨(R u15 Z783 15),(R u98 Z1841 98),Z2788,(R (R Z3912 u8 8) u72 72)⟩,⟨Z1058,Z2045,(R Z2991 u50 50),Z4109⟩⟩,⟨⟨(R u1 Z213 1),(R Z1283 u81 81),(R u45 Z2339 45),Z3496⟩,⟨Z592,Z1606,Z2647,Z3792⟩,⟨(R u82 Z906 82),Z1905,(R u127 Z2847 127),Z3938⟩,⟨(R u82 Z1108 82),(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z3092 u59 59),Z4158⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1341,(R u127 Z2416 127),Z3579⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1739 98),Z2692,Z3835⟩,⟨Z961,Z1955,Z2892,Z4030⟩,⟨Z1159,(R u98 Z2158 98),(R Z3199 u61 61),Z1159⟩⟩,⟨⟨(R u1 Z423 1),Z1399,Z2476,Z3651⟩,⟨Z712,(R (R Z1798 u97 97) u107 107),(R Z2747 u125 125),Z3875⟩,⟨(R u82 Z1008 82),Z2008,Z2947,Z4059⟩,⟨Z1210,(R u43 Z2230 43),(R u63 Z3269 63),Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1223,Z2262,(R u63 Z3274 63)⟩,⟨(R u65 Z440 65),Z1404,(R Z2486 u128 128),Z3716⟩,⟨(R Z723 u94 94),(R u34 Z1810 34),Z2753,Z3884⟩,⟨Z1027,Z2016,(R (R Z2961 u123 123) u125 125),Z4064⟩⟩,⟨⟨Z139,Z1262,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3437⟩,⟨(R Z509 u66 66),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨Z796,(R u45 Z1866 45),Z2799,(R (R Z3917 u8 8) u72 72)⟩,⟨(R Z1070 u81 81),Z2064,Z2998,Z4135⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),Z2367,Z3539⟩,⟨Z613,(R Z1628 u31 31),Z2665,Z3810⟩,⟨Z922,(R u34 Z1917 34),Z2859,Z3949⟩,⟨(R Z1126 u94 94),(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128),Z4163⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z1367 u11 11) u31 31) u59 59),(R Z2456 u47 47),Z3602⟩,⟨Z650,(R u43 Z1763 43),(R Z2699 u114 114),Z3847⟩,⟨(R Z966 u81 81),(R (R Z1979 u47 47) u55 55),(R Z2906 u128 128),Z4038⟩,⟨(R Z1177 u95 95),(R u43 Z2172 43),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1233 u72 72),Z2268,Z3323⟩,⟨(R u65 Z447 65),Z1412,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3722⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1827 98),Z2767,(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z1044 u17 17),Z2028,Z2966,Z4074⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1268,(R u45 Z2330 45),Z3464⟩,⟨(R (R Z560 u79 79) u107 107),Z1503,Z2630,Z3771⟩,⟨Z822,Z1881,(R Z2805 u114 114),Z3925⟩,⟨Z1076,Z2074,Z3007,Z4139⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1305 18),Z2371,Z3559⟩,⟨(R Z617 u92 92),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2679,Z3826⟩,⟨Z948,(R u98 Z1937 98),Z2878,Z3957⟩,⟨Z1141,(R u34 Z2137 34),(R (R Z3123 u92 92) u128 128),Z4167⟩⟩,⟨⟨Z345,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2462,Z3618⟩,⟨(R (R Z668 u79 79) u109 109),(R Z1769 u33 33),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨(R u18 Z981 18),Z1985,(R Z2911 u128 128),Z4046⟩,⟨Z1182,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1239,(R Z2272 u107 107),Z3328⟩,⟨Z455,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3737⟩,⟨(R u15 Z778 15),(R u98 Z1838 98),Z2782,(R (R Z3903 u8 8) u72 72)⟩,⟨Z1052,Z2040,Z2978,Z4078⟩⟩,⟨⟨(R u1 Z207 1),Z1277,(R u45 Z2335 45),Z3491⟩,⟨Z584,Z1515,(R Z2644 u123 123),Z3787⟩,⟨(R (R Z828 u72 72) u79 79),(R (R Z1900 u97 97) u109 109),(R u127 Z2841 127),Z3935⟩,⟨(R u18 Z1089 18),(R u45 Z2083 45),(R Z3017 u114 114),Z4155⟩⟩,⟨⟨Z283,(R u82 Z1323 82),(R Z2378 u109 109),Z3574⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2683,Z3830⟩,⟨Z952,(R u98 Z1944 98),(R Z2884 u55 55),Z4019⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3196,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1395,Z2468,Z3635⟩,⟨Z701,(R (R Z1793 u97 97) u107 107),Z2733,Z3866⟩,⟨(R u82 Z997 82),Z2005,(R (R Z2934 u59 59) u61 61),Z4050⟩,⟨Z1191,(R u43 Z2227 43),(R u63 Z3266 63),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1248,(R u45 Z2283 45),Z3339⟩,⟨Z491,Z1490,Z2610,Z3745⟩,⟨(R u15 Z784 15),Z1850,Z2789,(R (R Z3913 u8 8) u72 72)⟩,⟨Z1063,Z2051,Z2992,Z4110⟩⟩,⟨⟨(R u65 Z221 65),(R Z1285 u81 81),Z2341,Z3521⟩,⟨Z595,Z1617,Z2652,Z3799⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R u127 Z2849 127),Z3939⟩,⟨(R u82 Z1109 82),(R (R (R Z2116 u97 97) u107 107) u109 109),(R Z3093 u59 59),Z4159⟩⟩,⟨⟨Z300,Z1343,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3589⟩,⟨(R u15 Z632 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3837⟩,⟨Z962,Z1958,Z2897,Z4031⟩,⟨Z1161,(R u98 Z2160 98),(R Z3200 u61 61),Z1161⟩⟩,⟨⟨(R u1 Z424 1),Z1400,Z2479,Z3684⟩,⟨(R Z718 u94 94),Z1799,(R Z2748 u125 125),Z3880⟩,⟨(R u82 Z1009 82),Z2009,Z2948,Z4060⟩,⟨Z1212,(R u43 Z2231 43),(R u63 Z3270 63),Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
