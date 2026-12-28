import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2524254 : Store4 := (node (node (node (node (node (lf 90119) (lf 63225878437907) (lf 68725718556701) (lf 100066027552796)) (node (lf 1812127763) (lf 32438948806682) (lf 59380809351242) (lf 12885450816)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 139104933028021) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 14027423888) (lf 3195205) (lf 58827026554891))) (node (node (lf 10134560903) (lf 4094074931) (lf 1859683) (lf 12482723875)) (node (lf 99516339658901) (lf 33539064438813) (lf 110016824868412175078228012) (lf 1876064)) (node (lf 1368227) (lf 13490512009) (lf 16712106216) (lf 1368227)) (node (lf 7315234859) (lf 7852499029) (lf 3342685) (lf 7315234859))) (node (node (lf 2885902347) (lf 30790016974886) (lf 2007269) (lf 16912769148)) (node (lf 819738705199775878) (lf 103916399599773) (lf 7248412720) (lf 128658296356966)) (node (lf 30239724199943) (lf 1679437) (lf 1139544861982818492) (lf 30239724199943)) (node (lf 97318524510375) (lf 14497136790) (lf 83572547584016) (lf 97318524510375))) (node (node (lf 139279) (lf 35737953542169) (lf 7047274569) (lf 12214640694)) (node (lf 10537361555) (lf 4362534960) (lf 68727597867123) (lf 10537361555)) (node (lf 3825541159) (lf 5033746447) (lf 3326245) (lf 3825541159)) (node (lf 106114751783085) (lf 136903762026649) (lf 95667712540696) (lf 106114751783085)))) (node (node (node (lf 1335431) (lf 100617462112403) (lf 14832803997) (lf 10469769244)) (node (lf 5570256915) (lf 846779546229620890) (lf 130307900334283) (lf 126456722931776)) (node (lf 180238) (lf 12027736542807803314182) (lf 9298262528114529304756) (lf 180238)) (node (lf 90068884532266470469812234) (lf 1745107) (lf 3211591) (lf 90068884532266470469812234))) (node (node (lf 13355835527) (lf 7852236853) (lf 133606435250403) (lf 786467)) (node (lf 1237015) (lf 68723839311925) (lf 1135037413930598604) (lf 16643981408)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 2072701) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 14832836821) (lf 3342691) (lf 11879686315))) (node (node (lf 11476885643) (lf 100617260679318) (lf 56631493189671) (lf 11677491246)) (node (lf 720660063086346376) (lf 139101174472885) (lf 63779392733266) (lf 133056611369066)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 3227907) (lf 88859811120682653817520134)) (node (lf 11745452175) (lf 53332287332377) (lf 100065222246416) (lf 11745452175))) (node (node (lf 3154239495) (lf 66524816023577) (lf 8121032777) (lf 133053121708086)) (node (lf 12550627475) (lf 106115489988768) (lf 68727329415221) (lf 12550627475)) (node (lf 7046897705) (lf 4966629390) (lf 3326247) (lf 7046897705)) (node (lf 106114751783057) (lf 14832722075) (lf 10201096216) (lf 106114751783057)))) (node (node (node (lf 89070240874630) (lf 133603213631667) (lf 139103053717661) (lf 128653330300956)) (node (lf 14161191059) (lf 102816283967642) (lf 1062978719843958954) (lf 138551351017536)) (node (lf 106113677893777) (lf 126457260597382) (lf 66528305946681) (lf 106113677893777)) (node (lf 129205167038635) (lf 1728659) (lf 3244363) (lf 129205167038635))) (node (node (lf 92918464454791) (lf 16443154611) (lf 1876069) (lf 15436374118)) (node (lf 3691175955) (lf 68723570810909) (lf 1892527) (lf 15704342629)) (node (lf 1876137) (lf 1663051) (lf 68727262249020) (lf 1876137)) (node (lf 15906250925) (lf 16443416725) (lf 3244397) (lf 15906250925))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 56631426072614) (lf 126455514972206)) (node (lf 1269787) (lf 139100905971869) (lf 134706483716307) (lf 138554706460786)) (node (lf 127005875314855) (lf 14832738507) (lf 3350935) (lf 127005875314855)) (node (lf 3288719405) (lf 66526963769369) (lf 126453501706256) (lf 3288719405))) (node (node (lf 96216999387271) (lf 1531963) (lf 136904835915945) (lf 12483035194)) (node (lf 51131384569883) (lf 680003) (lf 112434676543674628493180980) (lf 51131384569883)) (node (lf 15637815465) (lf 6510223433) (lf 3309867) (lf 15637815465)) (node (lf 1466419) (lf 120960373571738) (lf 126454038577176) (lf 1466419)))) (node (node (node (lf 4764852231) (lf 8929043885775664726162) (lf 53332488683600) (lf 11677319203)) (node (lf 12013756563) (lf 35738222026781) (lf 7315742765) (lf 15704342595)) (node (lf 319523) (lf 7047094345) (lf 66528238829624) (lf 319523)) (node (lf 8633859947400709554314) (lf 6241820755) (lf 3293523) (lf 8633859947400709554314))) (node (node (lf 1138699) (lf 1499191) (lf 958565) (lf 16241680498)) (node (lf 10268893319) (lf 106115557187757) (lf 7315529777) (lf 16643981413)) (node (lf 1026919682631073954) (lf 15772262603) (lf 139104597410012) (lf 1026919682631073954)) (node (lf 26391433527334) (lf 14161600663) (lf 3342709) (lf 26391433527334))) (node (node (lf 95118293082253) (lf 35737953558553) (lf 15504007335) (lf 138550143057966)) (node (lf 32437539397651) (lf 1581121) (lf 134156727894194) (lf 32437539397651)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 3195173) (lf 8486285992611741450374)) (node (lf 3288719377) (lf 14564368537) (lf 138548129792016) (lf 3288719377))) (node (node (lf 7674566190327676371080) (lf 32439015923739) (lf 1925227) (lf 128655343566906)) (node (lf 121508719730837) (lf 1745097) (lf 136905641320629) (lf 121508719730837)) (node (lf 32438747504683) (lf 663569) (lf 3277117) (lf 32438747504683)) (node (lf 63225878454323) (lf 53332555767837) (lf 138548666662936) (lf 63225878454323))))) (node (node (node (node (lf 9518817198302440800262) (lf 92484965266054652776169490) (lf 12839366271999003951132) (lf 102265050841116)) (node (lf 3422740499) (lf 103916399648923) (lf 59380809351210) (lf 12885688384)) (node (lf 1812127759) (lf 1630279) (lf 139104664330421) (lf 1812127759)) (node (lf 58827831861259) (lf 14027391120) (lf 3227973) (lf 58827831861259))) (node (node (lf 13355786375) (lf 7852171315) (lf 63229100089443) (lf 12483584058)) (node (lf 117108525703317) (lf 68723570860077) (lf 139104127639757) (lf 15435874400)) (node (lf 1400995) (lf 14564335817) (lf 16712106200) (lf 1400995)) (node (lf 4094042157) (lf 14564368595) (lf 3318163) (lf 4094042157))) (node (node (lf 5033385995) (lf 30790016974870) (lf 1892455) (lf 100067235512366)) (node (lf 48932092846103) (lf 139100906021037) (lf 6979977264) (lf 133056342933606)) (node (lf 56628540203047) (lf 5436448843) (lf 3162371) (lf 56628540203047)) (node (lf 11879702699) (lf 14094483606) (lf 85771570872336) (lf 11879702699))) (node (node (lf 3154255887) (lf 66524816023605) (lf 7047274537) (lf 15369420854)) (node (lf 102814874558603) (lf 106115489988768) (lf 66528306159701) (lf 102814874558603)) (node (lf 7046766631) (lf 5369315398) (lf 3162407) (lf 7046766631)) (node (lf 97318524526737) (lf 136903761928345) (lf 100065759117336) (lf 97318524526737)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 16980353229) (lf 10469810204)) (node (lf 5570453523) (lf 103366643826858) (lf 15772442827) (lf 128655746220096)) (node (lf 1745010702) (lf 15503794375) (lf 9298276040562678857908) (lf 1745010702)) (node (lf 102816082665643) (lf 16309199059) (lf 3293511) (lf 102816082665643))) (node (node (lf 11208417415) (lf 4279914871868140961812) (lf 1053968771944571042) (lf 1335392)) (node (lf 1677910035) (lf 35738221912093) (lf 1067481769849749676) (lf 16912449632)) (node (lf 1417379) (lf 14564270217) (lf 68727329366109) (lf 1417379)) (node (lf 12684992683) (lf 16443449557) (lf 3309929) (lf 12684992683))) (node (node (lf 13624369291) (lf 12282380454) (lf 57181517660230) (lf 11677728814)) (node (lf 972861642219094152) (lf 106115557073053) (lf 63779392733234) (lf 136355146301546)) (node (lf 100617059377319) (lf 7315529805) (lf 3260675) (lf 100617059377319)) (node (lf 792729753094504590) (lf 66526426865689) (lf 102264245534736) (lf 792729753094504590))) (node (node (lf 122887) (lf 66524279021593) (lf 8121032745) (lf 136351656640566)) (node (lf 12550627467) (lf 12953452704) (lf 68727597867061) (lf 12550627467)) (node (lf 11879653543) (lf 1712209) (lf 3162411) (lf 11879653543)) (node (lf 106114751766673) (lf 14765670602) (lf 10201333784) (lf 106114751766673)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 1135028616360984732) (lf 133051376877596)) (node (lf 10403111059) (lf 1548349) (lf 1941613) (lf 786499)) (node (lf 106113677861009) (lf 1646665) (lf 66527500640313) (lf 106113677861009)) (node (lf 102816082649227) (lf 16309182611) (lf 3342667) (lf 102816082649227))) (node (node (lf 92919001391241) (lf 12685058197) (lf 827491) (lf 15704342563)) (node (lf 3691175943) (lf 95507501207548606221221916) (lf 15705358510) (lf 15705350250)) (node (lf 1482925) (lf 7181279307) (lf 68727262117948) (lf 1482925)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3285391) (lf 15906349229))) (node (node (lf 95117487743115) (lf 35737953558581) (lf 128108608643271) (lf 128654538260526)) (node (lf 1946378259) (lf 139100905906333) (lf 134706483716275) (lf 138555109113976)) (node (lf 100617059360903) (lf 15906480331) (lf 3211543) (lf 100617059360903)) (node (lf 35737416622121) (lf 66526426767385) (lf 128652524994576) (lf 35737416622121))) (node (node (lf 95667176464522) (lf 33539064487979) (lf 128108608430249) (lf 12483076154)) (node (lf 103914654638235) (lf 811075) (lf 112434676557187076642734132) (lf 103914654638235)) (node (lf 15637749897) (lf 663625) (lf 3326251) (lf 15637749897)) (node (lf 32439284441139) (lf 14094516378) (lf 128653061865496) (lf 32439284441139)))) (node (node (node (lf 2617434119) (lf 8929061900174174208146) (lf 6510313560) (lf 11678277678)) (node (lf 14161240211) (lf 68723839311931) (lf 68726792478765) (lf 16241279043)) (node (lf 352291) (lf 7047159881) (lf 66527433523256) (lf 352291)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 3342675) (lf 8633913990596238000266))) (node (node (lf 1812062219) (lf 31339772796951) (lf 1876195) (lf 16643981347)) (node (lf 12282175639) (lf 106115557187741) (lf 7047094321) (lf 16644874360)) (node (lf 1368103) (lf 13758980235) (lf 139104597409980) (lf 1368103)) (node (lf 26391433527310) (lf 14497235142) (lf 3252619) (lf 26391433527310))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 3959644179) (lf 35738222010417) (lf 134156727763122) (lf 3959644179)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 3227941) (lf 8486322024707295297670)) (node (lf 4362477613) (lf 16711885001) (lf 85772107743256) (lf 4362477613))) (node (node (lf 7674638247921714299016) (lf 32989308665898) (lf 59930565173323) (lf 133053390143546)) (node (lf 6936696433977169445004) (lf 1876169) (lf 139104664576213) (lf 6936696433977169445004)) (node (lf 58827026571307) (lf 6510223437) (lf 3326269) (lf 58827026571307)) (node (lf 32439284424723) (lf 68725987057741) (lf 10469269532) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 92487031301390908245950482) (lf 12839492372788570325020) (lf 105563585773596)) (node (lf 5570224147) (lf 103916399583387) (lf 59380809154602) (lf 12885729344)) (node (lf 213014) (lf 6912811079) (lf 9298276040563618513076) (lf 213014)) (node (lf 90067113590792198824411146) (lf 1728595) (lf 3293509) (lf 90067113590792198824411146))) (node (node (lf 10134610055) (lf 4094107701) (lf 106993846205060452603936802) (lf 12885426211)) (node (lf 954862087250813074) (lf 68723570860061) (lf 139104127639725) (lf 15704342624)) (node (lf 1466531) (lf 15638077641) (lf 136905574121688) (lf 1466531)) (node (lf 7315267629) (lf 14832804051) (lf 3162467) (lf 7315267629))) (node (node (lf 13624254603) (lf 30239925518358) (lf 57731273482311) (lf 102266258800686)) (node (lf 84122774184073) (lf 139100906021021) (lf 1990771) (lf 136354877866086)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 3187075) (lf 88858040197222780681601030)) (node (lf 11879702695) (lf 1777753) (lf 10939924496) (lf 11879702695))) (node (node (lf 3154239499) (lf 66524279119897) (lf 66527500755017) (lf 126456051843126)) (node (lf 10537361547) (lf 12953551024) (lf 66528306159669) (lf 10537361547)) (node (lf 3825606697) (lf 5369315342) (lf 3211559) (lf 3825606697)) (node (lf 106114751783081) (lf 1117012018828214424) (lf 102264782405656) (lf 106114751783081)))) (node (node (node (lf 1335435) (lf 102816485367955) (lf 14832738461) (lf 15369207836)) (node (lf 10403094675) (lf 103366643826842) (lf 15772442795) (lf 133053792796736)) (node (lf 88521223381137) (lf 13490512007) (lf 2039929) (lf 88521223381137)) (node (lf 96218878664843) (lf 16309199059) (lf 3162443) (lf 96218878664843))) (node (node (lf 13355901063) (lf 12685058227) (lf 1089997568963535010) (lf 1876003)) (node (lf 1677910023) (lf 68723839311917) (lf 1925351) (lf 15435874405)) (node (lf 1417385) (lf 15638012041) (lf 68726792364093) (lf 1417385)) (node (lf 15906218155) (lf 16443482325) (lf 3342697) (lf 15906218155))) (node (node (lf 13624500363) (lf 12282380438) (lf 57181517660198) (lf 11677769774)) (node (lf 972865490711134344) (lf 139101174472877) (lf 63779392602162) (lf 138554169589866)) (node (lf 96218610196615) (lf 7315628109) (lf 3293443) (lf 96218610196615)) (node (lf 1450033) (lf 66526963769417) (lf 105562780467216) (lf 1450033))) (node (node (lf 385039) (lf 94298575369917379513745432) (lf 108807751456828358694338600) (lf 138550679928886)) (node (lf 837755303000948874) (lf 581699) (lf 66528305913909) (lf 837755303000948874)) (node (lf 15637749927) (lf 6510223437) (lf 3195179) (lf 15637749927)) (node (lf 106114751733905) (lf 14765670554) (lf 10201374744) (lf 106114751733905)))) (node (node (node (lf 1543626759) (lf 133603213598867) (lf 53332555800657) (lf 136349911810076)) (node (lf 12013723795) (lf 35738222026805) (lf 8389501035) (lf 1876035)) (node (lf 88521156264080) (lf 5973286983) (lf 66528238960728) (lf 88521156264080)) (node (lf 129205167022219) (lf 16309182611) (lf 3162451) (lf 129205167022219))) (node (node (lf 900812294115631238) (lf 16443220149) (lf 860261) (lf 15704809578)) (node (lf 10256632912558071889926) (lf 95509714816837451367415836) (lf 7315726417) (lf 16241279077)) (node (lf 1876141) (lf 7181262859) (lf 68726725247036) (lf 1876141)) (node (lf 1433647) (lf 14564352151) (lf 3178869) (lf 1433647))) (node (node (lf 95118293049483) (lf 66524279136309) (lf 128108608413863) (lf 133052584837166)) (node (lf 1946378251) (lf 9298010295745849426076) (lf 134706483585203) (lf 1946378251)) (node (lf 127005875364007) (lf 13758980237) (lf 3244315) (lf 127005875364007)) (node (lf 3288719401) (lf 12691900403601361141784) (lf 133050571571216) (lf 3288719401))) (node (node (lf 95667176464518) (lf 33539064487963) (lf 136904835670185) (lf 15369453626)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 139104933028083) (lf 121508719763613)) (node (lf 1044931881915957384) (lf 794705) (lf 3326259) (lf 1044931881915957384)) (node (lf 63225610018867) (lf 1810525) (lf 133051108442136) (lf 63225610018867)))) (node (node (node (lf 4764917767) (lf 1482805) (lf 6510313552) (lf 12214255651)) (node (lf 14161436819) (lf 33539064504349) (lf 8389501005) (lf 16643981379)) (node (lf 417827) (lf 14564270279) (lf 136905641238745) (lf 417827)) (node (lf 3288703019) (lf 6241853525) (lf 3211609) (lf 3288703019))) (node (node (lf 2885804043) (lf 31339772698647) (lf 1908965) (lf 16644333688)) (node (lf 12282159251) (lf 139101174472891) (lf 7248609360) (lf 16912449637)) (node (lf 30239724216359) (lf 15772246155) (lf 139104597278908) (lf 30239724216359)) (node (lf 26391433494542) (lf 14497235094) (lf 3187075) (lf 26391433494542))) (node (node (lf 1171471) (lf 66524279136297) (lf 1908841) (lf 105565330604086)) (node (lf 3959644171) (lf 4362567736) (lf 133605831098546) (lf 3959644171)) (node (lf 1384489) (lf 14832738445) (lf 3260709) (lf 1384489)) (node (lf 4362477609) (lf 14564270233) (lf 10200834072) (lf 4362477609))) (node (node (lf 7674638256168252850316) (lf 32989308665882) (lf 59930565173291) (lf 136351925076026)) (node (lf 8117288054694580748428) (lf 1745101) (lf 139104664576181) (lf 8117288054694580748428)) (node (lf 58827831877675) (lf 6510223433) (lf 3350935) (lf 58827831877675)) (node (lf 63225878470707) (lf 53332555702301) (lf 10940022812) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 102816619602099) (lf 16980353237) (lf 10469531676)) (node (lf 3422773267) (lf 102816351084699) (lf 58830449360938) (lf 15369502784)) (node (lf 213006) (lf 6912794631) (lf 9150688575524852891828) (lf 213006)) (node (lf 90068884478223274941366282) (lf 1522262859110170642) (lf 3342661) (lf 90068884478223274941366282))) (node (node (lf 11208351879) (lf 7852204085) (lf 106994141352965631956762658) (lf 12886237248)) (node (lf 954862087519248530) (lf 35738221977629) (lf 139104127393965) (lf 16241279072)) (node (lf 1859747) (lf 14027399305) (lf 16712007896) (lf 1859747)) (node (lf 7315365933) (lf 16443416787) (lf 3309923) (lf 7315365933))) (node (node (lf 10403045515) (lf 100617327796375) (lf 57731273482279) (lf 105564793733166)) (node (lf 119307280507029) (lf 106115557138589) (lf 64329148555315) (lf 138553901154406)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 3195139) (lf 88859811084653856798556166)) (node (lf 11745452199) (lf 66526963769429) (lf 95667175669776) (lf 11745452199))) (node (node (lf 122891) (lf 66524816023593) (lf 66527500754985) (lf 128655075131446)) (node (lf 12550643867) (lf 12953551008) (lf 68727329415253) (lf 12550643867)) (node (lf 7046832169) (lf 5369282574) (lf 3309863) (lf 7046832169)) (node (lf 97318524493969) (lf 14832787611) (lf 105563317338136) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 102816619585683) (lf 16980353181) (lf 126454307012636)) (node (lf 12013707411) (lf 103366643761306) (lf 15772246187) (lf 136352327729216)) (node (lf 106113677893785) (lf 15503777927) (lf 66528306077785) (lf 106113677893785)) (node (lf 102815948431499) (lf 1990867) (lf 3195211) (lf 102815948431499))) (node (node (lf 13356032135) (lf 12148170901) (lf 1089999767986790562) (lf 15435874339)) (node (lf 3691192343) (lf 68723839311901) (lf 1925295) (lf 15436914790)) (node (lf 1482921) (lf 8560262142083443769480) (lf 68727262249052) (lf 1482921)) (node (lf 12685025453) (lf 14832803989) (lf 3178861) (lf 12685025453))) (node (node (lf 7453250302387237781643) (lf 12282282134) (lf 57181517430822) (lf 15369355310)) (node (lf 972865490711117960) (lf 139101174472861) (lf 63228495937586) (lf 136355683172466)) (node (lf 100616656707719) (lf 14027432139) (lf 3326211) (lf 100616656707719)) (node (lf 26941189365777) (lf 53332287234073) (lf 9664462864) (lf 26941189365777))) (node (node (lf 96216999387275) (lf 94300641405253634983526424) (lf 136904835915977) (lf 105565599039546)) (node (lf 1286173) (lf 614467) (lf 112434528969722038816768052) (lf 1286173)) (node (lf 11879653513) (lf 663629) (lf 3244331) (lf 11879653513)) (node (lf 797232803100295312) (lf 14765605018) (lf 15369175064) (lf 797232803100295312)))) (node (node (node (lf 2617368583) (lf 6863008549520194945170) (lf 53332488683600) (lf 138548935098396)) (node (lf 14161207443) (lf 35738222026797) (lf 7315742797) (lf 15435874371)) (node (lf 105563922071704) (lf 5973352521) (lf 66528238960696) (lf 105563922071704)) (node (lf 8633913991695816810658) (lf 5973385299) (lf 3277139) (lf 8633913991695816810658))) (node (node (lf 900812294652502150) (lf 16443154581) (lf 893029) (lf 16241279011)) (node (lf 10268893331) (lf 106115557187765) (lf 7315726385) (lf 16242221170)) (node (lf 1876149) (lf 12175328511995280900106) (lf 139104664395965) (lf 1876149)) (node (lf 26941189349415) (lf 14564253847) (lf 3309941) (lf 26941189349415))) (node (node (lf 112710479093899) (lf 35737953558569) (lf 15504007367) (lf 136351119769646)) (node (lf 3959660571) (lf 9298023808193998979228) (lf 134156727894226) (lf 3959660571)) (node (lf 127005875298439) (lf 14832771277) (lf 3178789) (lf 127005875298439)) (node (lf 4362477615) (lf 16711885013) (lf 136349106503696) (lf 4362477615))) (node (node (lf 6493974569610265067656) (lf 33539064422427) (lf 1049465172316979368) (lf 126456320278586)) (node (lf 103914386137229) (lf 1679561) (lf 136905641320661) (lf 103914386137229)) (node (lf 1400875) (lf 6510223377) (lf 3211577) (lf 1400875)) (node (lf 32439150206995) (lf 68725987057749) (lf 136349643374616) (lf 32439150206995)))) (node (node (node (lf 4765048839) (lf 3825639475) (lf 6510280784) (lf 12215148598)) (node (lf 46732801122323) (lf 68723570860085) (lf 8389500973) (lf 827488)) (node (lf 811043) (lf 15638012103) (lf 136905574121688) (lf 811043)) (node (lf 4094009387) (lf 7852466261) (lf 3244381) (lf 4094009387))) (node (node (lf 5033287691) (lf 30239992635415) (lf 1941733) (lf 16912449571)) (node (lf 12282159239) (lf 139100906021045) (lf 7248609328) (lf 16913309820)) (node (lf 56628540153895) (lf 128656552321162) (lf 139104060407996) (lf 56628540153895)) (node (lf 25841342136334) (lf 118761350283414) (lf 3219847) (lf 25841342136334))) (node (node (lf 3154255887) (lf 66524279136281) (lf 8121032807) (lf 12214599734)) (node (lf 10404224881745549475850) (lf 4362567728) (lf 2007157) (lf 10404224881745549475850)) (node (lf 3288670247) (lf 5436399631) (lf 3309861) (lf 3288670247)) (node (lf 4362477585) (lf 16711884953) (lf 10939990040) (lf 4362477585))) (node (node (lf 7674638256168252850312) (lf 32989308600346) (lf 58830516477995) (lf 138550948364346)) (node (lf 8117414157133615939724) (lf 1876181) (lf 139104933028053) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 6510223377) (lf 3178821) (lf 58827831894059)) (node (lf 63225610002451) (lf 68725987057693) (lf 95667980976156) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x192a36ac38f0775 0x128236bc5cf03b2 0x77c32346d9886e 0x75c2e646db83b2) (w 0x128236dc6db0b8e 0x1b7625e84c3034a 0x1b7236fc37506c5 0xbcc22546dd886e)) (q (w 0x47c22646e185da 0xc8c18046e38232 0x1b960ef85d68647 0x1aa2373c05f0375) (w 0x17c2374c6a308be 0x1bb622f86eb87a2 0x1bae36286eb0d45 0x14521eec3dd0601))) (q (q (w 0xdfc2e846ef88be 0x1bce1a783228de3 0x12842c185bb0b61 0x50c0dc44a185ea) (w 0x1bde108828a8deb 0x93237cc1d705c1 0x2e41e046fb8152 0x1bfe0bf81ba8dfb)) (q (w 0xb8420f85130985 0x49410a80108e03 0x1c1612d82408e07 0x13ae275829f0a61) (w 0x1c1e0ea846b097d 0x14ea384c0af0211 0x1a0a385c1ab035a 0xf7c293470d821e)))) (q (q (q (w 0x1c4632080108e1f 0x42313c6270021 0x188c00847138c56 0xbd42a885868c47) (w 0xf641ee47158ac2 0x10fc220853887bb 0x187e30f80108e2f 0xb3438cc1e105d1)) (q (w 0x1c7620583008e37 0x1aa238fc3df0a45 0x1c8632f868304b6 0x1964391c1e10271) (w 0x1962392c6bf0c82 0xbd2392c72503ca 0x110429d47278afe 0x190409c4729887e))) (q (q (w 0xb3417446418d7e 0x4a42a885608e57 0x158627a85228aa3 0x1c8a396c0eb051d) (w 0x110426c472383ca 0xaf4146472f8876 0x1cce1c883bc8e63 0x1cd6090812504a1)) (q (w 0x1caa39bc4f509b1 0x1aac32581390e46 0x29a315c62b0d42 0x8ce11983af01f2) (w 0x185a391c22d0495 0xb7a395c29b0532 0xa643074739855e 0x117c227473b8cee))))) (q (q (q (q (w 0x186e30d80108e7b 0x1a9239ac7350021 0x103407e473f8846 0x10ec22084d681fb) (w 0x56609081588e83 0x1d0e33b80d70c1d 0x1d1615b82070515 0x1d1e21e84410a41)) (q (w 0x1d26152817f04fd 0x150a3a5c3890601 0xc2ab874d8b7a 0x5ec0c0874f8252) (w 0x1d460bf81be82f7 0x1d4e365825b0d15 0xa124c1f10491 0x14c22a1c5450a86))) (q (q (w 0x1384266454589be 0x1d5e1d284128eab 0x1d6612c825b0bed 0x1d6e33e817f0cad) (w 0x10b23aec14308a1 0x14ba216c1270876 0x96c170475f87fe 0x1d8e26f85388ec3)) (q (w 0x1c723b2c29905b9 0x1c761f58407880e 0x1d9e074839107e5 0x1d8e26484930ec5) (w 0xfb23b4c4df0a79 0x7f413e476b81d2 0x1dbe1d6853e8edb 0x16322cac5bd0b29)))) (q (q (q (w 0xaf429e458d8b7a 0x1dce0e684c08ee3 0x1dd6190831f02e9 0x1a3a3bbc4950a69) (w 0xe3c1f9477984be 0x1df624a84c08ef7 0xcfa3bfc3a90601 0x108c34547818096)) (q (w 0x1d8c24047838d12 0x117426f851e8ec7 0x177e2ef80108f0b 0xbd4001874d0afd) (w 0x12c4257842a8aff 0x7cc0fd874e8e9b 0x14dc11a850a8f0f 0x1e2e10882508f13))) (q (q (w 0x4a23c6c2110521 0x6bc17347158e2a 0x11d428f478f85d6 0x10ae21d842a8f23) (w 0xef23c9c37f083d 0xf7437e4795871e 0x1e661d684d68f2f 0x1e6e1e1831d0779)) (q (w 0xd761ab835d00f5 0x1e761f9835107d9 0x14623cfc21109b9 0x1e041f5451989c2) (w 0x1354283478187da 0x9e426747a18462 0x125424047a3890e 0x1e9e08782e68f4b)))))) (q (q (q (q (q (w 0x1ea611882350515 0x4123d5c061020d 0x1b408347ad81ae 0x1ec610884d88f5f) (w 0x1ece230837d0979 0x1e323dac3750979 0xdc420f47b7832a 0x1eee0f682ea8f73)) (q (w 0x5623dec375083d 0xb3c17347bf82d6 0x1f0e1ff841a8f83 0xbd23e2c2bb0f4d) (w 0xc441dd45878b0e 0xeec01683bc8f8f 0x1f261e28526805b 0x13023e3c02d0f8d))) (q (q (w 0xac0ac47cb86ea 0xfaa3e6c24b049a 0x112a1a9c35b06a6 0x25c12647cf88be) (w 0x1f4e23885268fa3 0x1f5627c820b09b1 0x14e22c1c58305e9 0xf1420b47d789ea)) (q (w 0xfd43e3841786ea 0x193c180833907d6 0xdd420e47d98c96 0x11da3eec3f50fb7) (w 0x161417a416d82da 0x1f7e19c83ea8b0b 0x135c26e82310a15 0x12860d284a08fc3)))) (q (q (q (w 0x1f1a3f1c0eb07e5 0xeac3e347e587ae 0x127425e47e78fb2 0x135c24583ea8fd3) (w 0x1f1c3f387d90752 0xece05183b28fb3 0xa323f3c3750fd1 0x12b43ec47eb8576)) (q (w 0x1fb609d844c8fb3 0xb823f7c30306cd 0x49c21547f184b2 0x86e092821a8857) (w 0x141a0adc12102b5 0x110428445078882 0x10be093842e8a13 0x65a10cc1250431))) (q (q (w 0x48c0cd41978246 0x66609181988337 0x85a282c4410a09 0x11042854217824a) (w 0x12ae21f84aa8a17 0x12a223bc43d08ed 0x49c3a644a9887e 0x1e8622087a08e9b)) (q (w 0x61a3c4c3ad0f11 0x10e427841878236 0xc26176830889e3 0x62219bc2ef066d) (w 0x10d423641898236 0x13ce21c84f288db 0x812277c43909dd 0x4741014205823a))))) (q (q (q (q (w 0x51608c81448407 0x6121c3c2f1070d 0x4640a441858236 0x51e08c81468293) (w 0x1092213c11f084d 0x46c0bd4425823e 0x15362a6800282f7 0xa2a7c54f0005)) (q (w 0x152400145478a8e 0xe2a580028a93 0x4a22a5c5570251 0x156c09445578ab2) (w 0x156e2ae81288ab3 0xbd2094c55f0251 0x16f42d242f58b02 0x157e2de85628abb))) (q (q (w 0x15b22b1c5bd0ad5 0x16fc2c7456b8b7e 0x151e2df85468adb 0xbd22abc5bf0aad) (w 0x16ec2a442f58b7e 0x15662dd85588a93 0xa2c0c5bb0b05 0x16cc2ad40038b66)) (q (w 0x160e2d1858a8ab7 0x15322c5c5a30b31 0x168c2c2454d8b46 0x15a62be85688b0b) (w 0x15d22b9c57d0ae5 0x15f42bd45758afa 0x153e2be854e8af7 0x42090c1210021)))) (q (q (q (w 0x48c0084127824e 0x49609280108247 0x42095c12b0021 0x18e4008457d8c62) (w 0x16662fe80108b1f 0x422d1c63d0021 0x171400845a58c6a 0x2600481388023)) (q (w 0x4e2006c00d0271 0xbcc213400f801e 0x109617984248273 0x109209cc4330271) (w 0x10ec21744258866 0x10be21d874c884f 0x1e2221dc3a70f41 0xb6c28b45b38882))) (q (q (w 0x4922ddc4bf0a62 0x1c522dec00d0012 0x119c38a4317862e 0x1240cc45bf88ca) (w 0xa340d581988b8b 0x17f6005809b0522 0x1372318c3a50f31 0x194a31ac4d9074e)) (q (w 0x6cc25546398f4a 0xab42a8463d8a7a 0x3c004861a8e9b 0x7c41264789801a) (w 0x1e8615e853e8f33 0x92a3f9c0e70c89 0xe141f647f582d6 0x1dca3fcc0d10fef))))))) (q (q (q (q (q (q (w 0x124c25e47738926 0x7c437d47fb8a72 0x1ff626f84c88df7 0x186a2d5c5850b55) (w 0x1ffe1de802d0126 0xfb4049804b0c35 0x20061de802d07d6 0x127438a48038712)) (q (w 0x125425e4805893e 0x202627f8522900f 0xfaa31ec63d0a71 0xe141de480b8662) (w 0x203e26f8522901b 0x141a408c09d0fa1 0xc0c1e14813846a 0x14e4409853e902b))) (q (q (w 0x205e2c483089027 0xc223c4c64f0f11 0xe2c1d948198032 0x162440c43b389f6) (w 0x105417a836506c6 0x59428b44fb879a 0x14ba40dc46b0986 0x57c094481d892a)) (q (w 0xd9440c8362903f 0x1bf618786fc9033 0x145428d822709e1 0x208605d83c089e3) (w 0xd8a27ec4fd09b1 0x153a411c349068a 0xd9c1b1803f002a 0x16042cf8404904b)))) (q (q (q (w 0x132404583868b3f 0xf743ff48278996 0xfac1f6833d0672 0x39430d48298c9e) (w 0x20ae1f583ef0722 0xcda416c2c70019 0x20be1b38363007e 0x4341ee835500f1)) (q (w 0xf0c05580230bc2 0x17403380a90a9e 0xdc42c38107020a 0x1924326864f06d6) (w 0x17fc1fb83fb0c32 0x171c20f801307fe 0x38430d87ff0f56 0xfac1f680d10096))) (q (q (w 0xffc2ff83f5071e 0x186c185879680f3 0x193c19c833d0602 0xcc437e882a81c3) (w 0x1924326865109f6 0xf141e885e1078e 0xe4430d436b87ea 0xce432788290f2e)) (q (w 0x2e441545c7867a 0x20bc18183c10b8e 0x10541b584230ca6 0x192432685810b22) (w 0xf442f083cd078e 0x17fc1fd83f5078a 0x1c9c2ca882707fe 0x192432683fb09c2))))) (q (q (q (q (w 0xc221b5c3c7079a 0x164419b882f0002 0xbd42c084fb0b12 0x620a83c7079a) (w 0x17fc18187971055 0x41a083fd1046 0x11e4414839101c2 0x1784324864d0c9e)) (q (w 0xf14328880307a2 0x2a4082400187ea 0x133c23f828081c3 0x191408288250402) (w 0xc0c187861b01d6 0xe4406880e10782 0xcc41f583ef070a 0x1924326858709f6))) (q (q (w 0xf341e283f50c32 0x8063288415078e 0x15ac09481f90309 0x160c01e819d099a) (w 0xe14287846b0b12 0x13041b28819090a 0xd341a28781097a 0x432982010682)) (q (w 0x10541e686190c9a 0x61fa86570f7a 0x12f4261834d0941 0x11e4184c45f0403) (w 0xc3e32b86490c9a 0x112c1a0c3030781 0xd341a284808943 0x130c24c881e89f7)))) (q (q (q (w 0x1394287844d097a 0x16143938595104e 0xc3c329842309f6 0x1924326836b0002) (w 0x10541e383cd0c32 0x2002000c6570f7a 0x432a430f871e 0xfd43de83c5061e)) (q (w 0xc3e2a885ac8003 0x202a1b5c4e11039 0xc0c18586df080e 0x3943bd456b8776) (w 0x600087da8b07 0xfba2c4c0bb0f29 0xd922d6c0eb067a 0xaf414746fd8662))) (q (q (w 0x2006073828c8fff 0xa3c401c22d0431 0x38c147480b8522 0xa6c16f40e3832a) (w 0x207e28885329033 0x1fa22fec09d0bf9 0x2a440647e986de 0x20961c284cc901b)) (q (w 0xcc41f7482983e2 0x20c6108824a9057 0x192a419c5510b71 0xffc20e40018002) (w 0x10342048300906b 0x15642b78186906f 0xfec2d5846c8adf 0x107c0b3831b07ee)))))) (q (q (q (q (q (w 0x16ae25e84c1083a 0xfbc1c283310ec5 0xf14291476387da 0xf6c1eb83009073) (w 0x13340ff854287af 0xf2429586430e4e 0x186c20f841d017e 0xf042f083850722)) (q (w 0xc1403385c70776 0x107a183c303060e 0x203c264452b878a 0xf841804643870a) (w 0xf143de43e187c6 0xd94183836287c7 0x19243268331067a 0x9fc3f943078c32))) (q (q (w 0x3441ff852d0bfe 0xfbc2488177083a 0x12f43f48493060e 0x195432c852708ba) (w 0xdd4295800106ea 0x12b4328842d0c96 0x14ae1fd841c860f 0xc8e1d483570645)) (q (w 0x192a1abc0d704fd 0xc1e18383f50fb6 0x117422287fd0a3d 0x107c20e83c90402) (w 0x171c1dd85e1070a 0xcc41b18303060a 0xdd423c86490c9a 0xc6c36e87b28403)))) (q (q (q (w 0x16442c685810b5e 0xf041818823105e 0x41420e80a9073a 0xfbc0688375083e) (w 0x11e4324864d0402 0x19441f180010a52 0xc1c3258655095a 0xb72100c64b0fba)) (q (w 0x12542d543078536 0x1924326844306ea 0x196432980010a1a 0x13a40fc84ca8b03) (w 0x19342b98551030a 0x139c297458d8c32 0x118c2c6858707ee 0x120c25e84c1033a))) (q (q (w 0x125419a83330f66 0x1924326863906ea 0x160432886530846 0x80432586550cb2) (w 0x13243c2844a8b03 0xef41e083850606 0x1d8c06881050152 0x163632884230002)) (q (w 0xb0c2ff83570c89 0x13243c4847d05a6 0x14fc26f85010526 0x11c425e84930a72) (w 0x15ac1c2852708ba 0x194c2c083750c9e 0x432586550402 0x80432986550b1a))))) (q (q (q (q (w 0xb3c29f42018b02 0x117428e87fa86af 0x160628085208ad7 0x1f7432583e30401) (w 0xb0c29f42018c96 0xafc29e458d894a 0x26410c45918a02 0x10b22d5c28b051e)) (q (w 0x158c0c245af895a 0x8d428445c78a96 0x17fe06881048bc3 0x142230cc0330199) (w 0xeea31cc477025e 0x148a322c7d9063e 0xe3c322464989f2 0x19361ca84dc8c8b))) (q (q (w 0x4120d9c1b30a79 0x102c3eb464f815e 0xe3c1a983d68ca3 0x15ae1ba856a8dbb) (w 0x11743c4c375100d 0x106a329c6590ca6 0x8041e2864b00f2 0x1f5e20d864a80f3)) (q (w 0x194203cc0790cb1 0x1f5a328c3d70dba 0x15ac2904659878a 0x13d4325865907ea) (w 0x1e6000820100f2 0x429386450ca5 0x15ae10080790c96 0x15aa322c2a905b9)))) (q (q (q (w 0x410080790ac2 0x1e615c82e48003 0x11da100c0050181 0x88c279456b82e2) (w 0x14ea329c4c9099e 0x8d41464659894a 0x1f5e41b83ee8dbb 0x14ca3ecc11505d5)) (q (w 0x7742a847e989c2 0x4fc22647f383b6 0xd443bf413f88ce 0x1fee07587b688cf) (w 0x1ff61c980bd0779 0xe2c407c4f709ad 0x20ee11682168717 0x121a2dbc5850b6d))) (q (q (w 0x98c2a8483d8306 0x210617e84aa907f 0x107c28d84bb05c1 0x211622f84c29087) (w 0x148a423c1f10495 0x2bc12148498a02 0x14841d585089097 0x213e3908516909b)) (q (w 0x21462a585630311 0x19aa429c193051d 0x1fbc1e0485584d2 0x11a423588048fdf) (w 0x36c06e854e90af 0x1916131864490b3 0x216e14a826105b9 0x2176147822d0521)))))))) (q (q (q (q (q (q (q (w 0x135a42fc0e7051d 0x14f21d1c3ab0746 0x16dc2784861845a 0x16de16382e689e3) (w 0x193630f87030c99 0x218e14780990515 0x96439083df0bd5 0x219620383ec8e43)) (q (w 0x148a433c13b0379 0x86231cc5270c72 0x1e9435548698462 0x21b6123829090d7) (w 0x14c2437c0950249 0xc74188449b8936 0xe44438c3c3077a 0x21d61c784dc90e7))) (q (q (w 0xe3c26b823109b9 0x21e60cf874e90ef 0xe3c43b821709b9 0x21f60c9880a90f7) (w 0x197a43fc155049d 0xadc10c47218e42 0xc02440c28f0522 0x86c12648838616)) (q (w 0x22161278159025e 0x172a443c6ef0d51 0x1d1c35d488983b2 0x22360fe82409117) (w 0x1d3a3f8c1d70fe1 0xf02179c2f30866 0x6f2447c329063e 0x14dc2f0406380c6)))) (q (q (q (w 0x22461ad84908bc3 0xd02449c33907de 0x138428b4341878a 0x9ec09d8846912b) (w 0x50c35148478372 0x7cc14f827a912f 0x92609d82489133 0x1ec244dc4950a61)) (q (w 0xde4261489d89ea 0x22860368108913f 0xb7a44bc8970cbd 0xe3c26b48a383ae) (w 0x229e1ba8364914b 0x15c2454c29b04f5 0x163a455c1850a9a 0x22b635b800d0012))) (q (q (w 0x22be0f281e10011 0x22c60f281e10b79 0x141a0cdc1ab0335 0x6ae29f853b075a) (w 0x24006800f0c4d 0xb0c2d546878d0e 0x1dbe3b785069167 0x14f429d835b0955)) (q (w 0x14e2385c70b116b 0x1dbc28241b38366 0x1dbe21784d88a0b 0x22de30a83d10bb5) (w 0x22e62a885a90271 0xcfa45dc39310e1 0x94245ec3f30f3a 0x1384364425182a6))))) (q (q (q (q (w 0x23062118664917f 0x1dc03f835900b5 0x1fe15b82e680b7 0x1e4a1acc2bf0515) (w 0x1c40e5479387a2 0x5b20a6c1e7029a 0x230e29085230652 0xeac17c816d0a4d)) (q (w 0xc5a462c8c30a12 0x68c0b282250692 0x12fc298852f097a 0xcf407283ee862f) (w 0xe0417b8382918f 0xe0e22f84be8703 0x217a269c4d30859 0xaf417248c9858a))) (q (q (w 0x233602580ec9197 0x233e28082bf0a75 0x120a468c4070a79 0x108c22848d382fe) (w 0x235e0f282ea91ab 0x135446cc09d0435 0xc9423b44d58462 0x236e118824a864b)) (q (w 0x23761dd831f0f8d 0x237e0f082cd05c9 0x93c12580950435 0xeec18f852691c3) (w 0x238e05080ce8777 0x1782472c29905bd 0x10f40b643ad875a 0x16de08785b682db)))) (q (q (q (w 0x16f22f0c1130f75 0x2fc12845bd801e 0xece1ec83b284a3 0xbca1ecc2d90e41) (w 0xf6c1dd42f3823e 0x1c863a087e08777 0x230a3f0c11b1155 0x10dc40248ab8e8e)) (q (w 0x215e21a8856900b 0x1d22dfc4350b7d 0xeca039c073000a 0x2c43e40758822) (w 0x21f60d684aa8767 0x136631a850b09b1 0x18d6002800701d9 0x11320cdc19b0395))) (q (q (w 0xddc2e148c38846 0x86c00381588b87 0x23a6012824e91cf 0x482475c1551155) (w 0xdd41b348ed801a 0x155c2bb826c91df 0x1b1c22f86d284db 0x23ce2b2814491e3)) (q (w 0x173a187c30f08d9 0x8c4126446d86f2 0x117c36748f58a42 0x117c36548f78d86) (w 0x3c2be48f98d82 0x7940f088af001a 0x3400785a291f7 0xda47ec6bb0012)))))) (q (q (q (q (q (w 0x24c14648ff865a 0x17162e2828c9203 0x240e15b81330e8a 0x932135c26b0e29) (w 0x138435f49058176 0x22b2483c6bb0d6e 0x3c2d1871109c2 0x24264838009001a)) (q (w 0x1e2485c2070b79 0xe9c284490d83c2 0x1d140e082e4874f 0x156c2bc490f856e) (w 0x15e6270866a8ab7 0x145a488c1e505c9 0xaec42f491388be 0x24561c7802c90bf))) (q (q (w 0x245e06a80d30a9d 0xfba056c0ad0a9d 0x3ac148491981ce 0x242c160828e9237) (w 0x16bc24842c18522 0x7ac0f6890a8923 0x20c4015824c8b5f 0x242c126491d8422)) (q (w 0x161a015c02b029e 0xc743bf491f8fe6 0xf923bfc3bd0786 0xde43be4921863a) (w 0x6ac42085069247 0x9c4744507916a 0x84410385089083 0x141c0d881aa8a13)))) (q (q (q (w 0x23ca492c8cb11d3 0xcc41f948f38aae 0x24a605e824c924f 0x93a426c84d0a4d) (w 0xffc3ed492b817e 0x24be238884c925b 0xa32498c1fd0485 0x1b743d84933857e)) (q (w 0x124026877a8dbb 0x3400785de8f63 0x24d62f780090bde 0x3c00680090b49) (w 0x2409149378d66 0x8241254939801e 0x24f627a85209277 0x14ea49fc2bd0515))) (q (q (w 0x5fc3334941857a 0x2438949438cb6 0x2516350800d001e 0x3400780090af9) (w 0xb2417349478d5e 0x22b600788ac9293 0x252e24983310909 0xe3c3ce877f07d9)) (q (w 0xc7c19486d4929b 0x1b5422988dc929f 0x253c18084670c62 0xe3c1f6879d0ef6) (w 0x2546036836888cf 0xb724a9c06d0379 0x89c094425984b2 0x48a4aac43902c2))))) (q (q (q (q (w 0x22824abc0b70172 0x256e12689598152 0x15324aec0af0bd5 0x15d42dc495f80ca) (w 0x816111820509de 0x147a111c0d704f9 0x1b024b0c441087a 0x6f437f86670286)) (q (w 0x259624a88d292c7 0xba24b3c1e905d1 0x17c08341eb83d6 0x25a61fb858485d3) (w 0x16e23a6c2a90e99 0xfdc2c3496b8fe6 0x25ac277496d87f6 0xf343dc496b844e))) (q (q (w 0x25a61fd89688f73 0x51a4b7c4c511c1 0xdd438049718036 0x97412a855092e7) (w 0x25de03681ba92eb 0x1cb24bcc2671009 0x157c0a3497b832a 0x1f4426e497d8a96)) (q (w 0xf3440247d18426 0x207c20d497f878e 0x3742a1481f85ba 0x260e05481089303) (w 0x4124c2c4950905 0xbaa4c3c27d0476 0x25a409449898222 0x263605985429317)))) (q (q (q (w 0x36c06e806b0a85 0x26461528222931f 0x247a4c9c1e91311 0xe6c279499586f6) (w 0x157e2af854a89e7 0x107a3fcc7f90999 0x88a3e4c45d0f92 0x137c412499783fa)) (q (w 0x266e1bf84c09333 0x4224cec0d70f55 0x75c40c499f8166 0x97409e82409343) (w 0x6fc08182449347 0x260606d8980934b 0x50409e89a78a96 0x9ec44c89a50546))) (q (q (w 0x2c44c641418502 0x26360bf827a9133 0x13ce26584f3099d 0xe1a4d4c1d70dfd) (w 0x139426549ab810a 0x26b62d38129084a 0x26be164846f11a1 0x85a4afc06912bd)) (q (w 0xdd426149b1813a 0x4e44af85a69367 0x12b4213845a936b 0xbd42ce83d4884f) (w 0x12543e484bc88b7 0xc141b883628f93 0x26de2c98587066e 0x26e645582311189))))))) (q (q (q (q (q (q (w 0x15aa4ddc29305bd 0x15ae2b0893d0652 0x140423b83290a45 0x26fe09789bd8b02) (w 0x1eba27ec20b09f9 0xe6420d49c181ae 0x3ce07983ec9387 0x20aa4e2c14b11c1)) (q (w 0x2a412749c787ea 0x27260df81090276 0x19b44e5c25b05b9 0x273e12d8600939b) (w 0x4224e8c0e70581 0x155406f49d380ba 0x3443d740df8a92 0x155645080008a93))) (q (q (w 0x215ac55b0569 0xcc065455b8f5e 0x275e129854a93ab 0x2766033806b01bd) (w 0x4224e4c06d1391 0x2a42ff49db80c2 0xd6196803493bb 0x178a196c4750601)) (q (w 0x179a2f1c75910aa 0x24e23acc7590ef2 0x50c0de4779801a 0x1da63b484cc90ab) (w 0xa2a49cc7410d6d 0x1adc45645c58b8a 0x22b606881068d6f 0x344efc1210495)))) (q (q (q (w 0xec405349e18012 0xfe42c3408d811a 0x219c12743b187fa 0x278e4ac824e87f3) (w 0xfe24f2c0d7020d 0x1b41fcc1090152 0x14524f4c1d713cf 0xb724f5c439086a)) (q (w 0x241241fc3b1107e 0x242c49949ed83e2 0x10c4534933801a 0x27c63a6896c93df) (w 0x130a4f9c2310b79 0x16f44f049f583ae 0x27de09289de93c3 0x25b23adc75b0d95))) (q (q (w 0x154c05a49f990b2 0x154e0eb8760816b 0x148a4fdc9a10d55 0xdd43be45098a12) (w 0xce01980c893fb 0x1852064c13b0371 0x3c2cc49cf939e 0xfc24ffc00d0012)) (q (w 0x13e429043f187ea 0x6a60d4877889f3 0x22d2500c1431185 0x28160998a038592) (w 0x1df2503c0d70e91 0x5fc4234a0988da 0x278600789e09417 0x7be097813303dd))))) (q (q (q (q (w 0x18224a9c13b12a5 0x1ed24cec10f133a 0x5ac4f14a0d886e 0x284615c81ea941f) (w 0x2382509c0a90f59 0x24f60a88471127a 0x7aa50ac3d10f79 0xf4433e41eb8222)) (q (w 0xb940e689e6942f 0x286e3bc893e9433 0x28762fc83d10da5 0x185250bca170bc9) (w 0x106a50fc6d307fe 0x2622510c3ff07a2 0x20c4426498983da 0x288e097816b02e2))) (q (q (w 0x16f2512c72311c1 0xe842784a279116 0x1e2e012878a89e3 0xfca2d7c5af0f99) (w 0xbc4384a298126 0x1c82515c24f0786 0xb2c0f543a38746 0x285c3d688b683d7)) (q (w 0xb9c16388ec945b 0xf92476c1eb0222 0x2fc09342fd85fa 0xb2c41643e5817a) (w 0x28be1bb85d4905b 0x19f436989910c29 0x240e10389029463 0x22843f7c0a90fdd)))) (q (q (q (w 0x1ef41e2806d06ea 0x28d61f387a09467 0xf0a32cc2cd0cb1 0x146a490c3bd1242) (w 0x8c410d4a3788be 0x129428286589473 0x247409142cd859a 0x12cc246879f1022)) (q (w 0x1bdc108828d0092 0x7b42d7448d857a 0x93c0b5890a894b 0xaf439488cb049a) (w 0xdec1be84f08a0b 0x117c20f841b0dde 0xa340d68a3489e3 0xaf410886f70f3e))) (q (q (w 0x196600789de8b5f 0xb92064c17f0191 0x2314470479f85aa 0x27444249df8e8e) (w 0xf041de824f005e 0x2382017c0bb120a 0x2612442c7cd11ce 0x12541c148e78846)) (q (w 0x28ee2ec85d3146b 0x226a45fc495117d 0x1b0c3608a3d89c2 0x7b44ff4a3f8d8e) (w 0x290e21187629483 0xfe2522ca1f0fb5 0x116426c43f980be 0x12b410888311206)))))) (q (q (q (q (q (w 0x16941ff836a88b3 0x291e388858f0b32 0x29024ffc60d13fd 0xb9c17582b70572) (w 0x12ca520c7c50c1a 0x175a1f4c3e90922 0x138437744919336 0x1f419380369337)) (q (w 0x5cc47f407780ee 0x23611b808c80fb 0x119a11bc1b50db5 0x4644aa4327887a) (w 0x119e35788fa887b 0x2402166c1330599 0x4bc49746db812a 0x1b7610386dc91f7))) (q (q (w 0x171a187c435061d 0x44c52045c78236 0x1e1e08e878691ff 0x26e2462c7471189) (w 0x4bc49e49018e8e 0x27fc24a875e925f 0x242649b86411212 0x12fc1bf84950ba5)) (q (w 0x1e4c2d1493d8986 0x286a008c5df0022 0x236451549558b7a 0x125435248d9849a) (w 0x173c36b83f89373 0x27fe07387ea87f3 0x41c10880d70ce1 0x286e08480a9049a)))) (q (q (q (w 0x249615e89031249 0x290635284ad0d45 0x29260bf81d90ba5 0x292e28d851911e1) (w 0x293615c82b711f9 0x293e15c82b70d6d 0x23f2528c2c71289 0x3432c4a53858e)) (q (w 0xadc5118a270012 0x260d787470a1a 0x22e232cca090d49 0x259438384eb0866) (w 0x25c45e4707892a 0x22e61078124812f 0x1aac353899b0d45 0x288e51a84669413))) (q (q (w 0x146e28d8a4b11ed 0x292e36382a5147d 0x251252ac3170a2d 0x1eb43384a579212) (w 0x4443074a598c12 0x296e20f87c30de2 0x1a8a52ec4f10d55 0x24da52dc6c714b6)) (q (w 0x7845294a239446 0x294e17582e703ca 0x1a9238cc2cb0e31 0x1a8c35486ab146a) (w 0x1fb41254a359466 0x73451a80008fdb 0x1aac51e86a4946b 0x1aa45198a5f8d4e))))) (q (q (q (q (w 0x298651982e50526 0x228437780c30a2d 0x1aac2f584e10dd2 0x28cc35386a30d52) (w 0x1384374851694c7 0x299635386a90d56 0x1362531ca630001 0x299e108842b1206)) (q (w 0x20c449487fb0241 0x298c1088a67123a 0x81c0a58a56923b 0x295e486824d049e) (w 0x288e0f281cd1445 0x70415b85ff0511 0x81c126824b0152 0x298e4868a230383))) (q (q (w 0x291c0c9806f0395 0x242405f80bd0296 0x243408a8a5f14ae 0xaec15b829305d6) (w 0x72a484ca6305ca 0x4940c989d393a6 0x81c45880a9017e 0x4ec125824f041e)) (q (w 0x1b1c4788423089a 0x291e36886bf0d9a 0x293412689dd0511 0xa2635d81e51216) (w 0xfd4125828307dd 0xa4c52687770296 0xcc40bb828905ca 0x108c24a87a50906)))) (q (q (q (w 0x242436786c50d96 0xa2648e890d148e 0x1362484c1e11445 0x84441881c70e8a) (w 0x2474257842b0512 0x28d453080008513 0xa2448282110e8b 0x277622f88c2923b)) (q (w 0x24dc35b890b0d5e 0x2474486814b11fa 0x2ec127813b040e 0x247614489050422) (w 0x279e0e689e70001 0x44c0008a3307f1 0x247425789e705d6 0x242439242898512))) (q (q (w 0x1bac52d4725836a 0xe0c49e89b89213 0x183a484c90908be 0x176248ec6771496) (w 0x73448488f1113e 0x227a484c74503d2 0x28fc49eca3b08be 0x73448482e70526)) (q (w 0x175a484c74503d2 0x242436986cb1246 0x24263a281cd03d2 0x91c04e8815089d) (w 0x8b4470821b0276 0x1eb41658610902b 0x201a49bc679126e 0xb1c3084a2386be))))))))) (q (q (q (q (q (q (q (q (w 0x288c33c89370f5a 0x4ec0a5844f0212 0x2054126824b0152 0x24de1498a3f08be) (w 0x23c421188150fd9 0x1fb636886cd0d8e 0x113423184610e29 0x13ec0be8a250276)) (q (w 0x14d424184e909ce 0x1b2c24a84230a62 0x1a7435c86c50cfa 0x1fb449b86cf0c76) (w 0xa243a282e50526 0x16dc49e891c89cf 0x24240f481cd0e4a 0x13a614484e70e8a))) (q (q (w 0x13a447e85b71461 0x784484890503e2 0xa243a284e703ca 0x14c426f88a489cf) (w 0x1c56172829309d3 0x1d1624a8383039a 0x1aac3a28a330d49 0x1c923f6c42b1466)) (q (w 0x88a392c42b10ee 0x2972111c90503e2 0x205635e86ab143a 0x88e22f86e10446) (w 0x88c30b810f1029 0x1c9417582e50526 0x117c37084c50cfe 0x205651086a48447)))) (q (q (q (w 0x17cc48281f11321 0x1e4c3524815902a 0x43c08885f30ba6 0x1c9417588150c22) (w 0x411187450cf2 0x139c144842b0fda 0x1c1c15188468447 0x21dc233470782fe)) (q (w 0x13140e687070002 0x1b0424a87150c5e 0x10ac11186c70cee 0x13a2111c4e70512) (w 0x282c0004467854a 0x1c1e45b860889d3 0x185238aca1d0d55 0xfd4079446788ce))) (q (q (w 0x73420e82e5071e 0x1aa42eb849106fe 0x73427440f38222 0xb9c1758a530526) (w 0x119c33e849501e6 0x1b4c36584950cfa 0x451986a881e7 0x139c11180f288cf)) (q (w 0x2282079c2890856 0xf1401785eb0186 0x45198a0914ca 0xbe07984af0512) (w 0x28cc304806d1435 0x3cc01784af0002 0x30e09789c4805f 0x88e16581e105c9))))) (q (q (q (q (w 0xfe2144c805062d 0x11b21fcca330222 0x117c261894503da 0x73417382c71466) (w 0x283c4a3449185d6 0xb9c16380010922 0x41fc878f05d6 0xbe07984af005e)) (q (w 0xbc07984af08cd 0x297c1498a18805f 0x40178a33095a 0x248a079c02f0962) (w 0x12c422c42c783b2 0x11661c783ea87f3 0x18243388a070d49 0x12b41fc80011466))) (q (q (w 0x28cc355802f01e6 0x3ce01784b10002 0x1aac36b84ad0cb1 0x28cc079802f0222) (w 0x196435543f98002 0x28cc25682eb039a 0xb9a248c02f0002 0x12443dd81eb14a2)) (q (w 0x3cc0008a3307f2 0x12c4233802f0962 0x44389402f805e 0x2f4252811501c6) (w 0x1ca428280bb017e 0xbc49282cd057a 0xaf4173802f1196 0x46017848d005e)))) (q (q (q (w 0x232c15e81c111d1 0x3ce0178011095e 0x84437b81c70495 0xbc15e801101e6) (w 0x3ce4f382e48023 0x44000895911b1 0x3ce01780f30592 0x28aa08ac7f50f99)) (q (w 0x4036838f1306 0xb2417240f381e6 0x71446d88b48383 0x1ef446f8944859b) (w 0xb2416681c087f3 0x4406183f90266 0x3cc257802f01e6 0x119e3d68608859b))) (q (q (w 0xb3c05487bd14b1 0x7940a582e5049e 0xb3421584fd07f2 0xbc00880f3095e) (w 0x7c41c284ce859b 0x108c05d8905077a 0x19dc33c85e507f3 0x2a4250448d8cf6)) (q (w 0x17d42f987ad0846 0x1cf2248c3c50e0e 0xf0412783030276 0x276a273c0bb094b) (w 0x170418183c10152 0x124421181110896 0x117c27385f50be6 0x251a248c3d1078a)))))) (q (q (q (q (q (w 0xef446f843b1406 0x124437580bb120a 0xb341e283d1091a 0xbc07984af0186) (w 0x103c3b1448d8022 0x414304849181a2 0xc0c1e080a90f5a 0x1ba435384230896)) (q (w 0x123433886a30d4a 0x3cc25782cd078a 0x1142246c011005e 0xe1418184cf0492) (w 0x28b2124c3bd0782 0x2a405d81050922 0x1b2c35484230492 0x4424686c50d9e))) (q (q (w 0xf1401780f3095e 0x5d42de4011859a 0x237c4a783211162 0x1d041de82470622) (w 0xe3c43a89150daa 0x10ac00887fd09fa 0xf1401780f3095e 0x139c49a4011859a)) (q (w 0x18ac4a388fd07a2 0x444a4871b11ae 0x6d429482cd078a 0x2492008c02f01e6) (w 0x3ce008802f095a 0x115c1f284d10785 0x1240cc870b0b5e 0x3cc10886f7051a)))) (q (q (q (w 0xbc00884ad057a 0x19c40bf89c8805f 0x28cc52080011466 0x44221802f0002) (w 0x24a2008c0110962 0x117c44a402f841e 0xf443758a1d0bea 0xeac49040f38a36)) (q (w 0x1ff410980bd09b6 0x2f443942498726 0x177c13486f8859b 0x266c34643e58c4e) (w 0x17d2228c6890d22 0x9a42fc85f11336 0x71c3d4445188a2 0x10bc3b784d91062))) (q (q (w 0x1b7426c41c78422 0x123610887b70856 0x25e2228c45101e5 0x228c07985bb044a) (w 0x17a42fa85e709c2 0xf3450e86ed0bba 0x422883d1078e 0x125418b44918022)) (q (w 0x1b8437185ed0be6 0xf441e386eb143a 0x3cc22885130a22 0x3cc257849081e7) (w 0x3ac24640f38022 0x71c124800107ca 0x1fca079c01101e6 0x1f9c2c388190c8a))))) (q (q (q (q (w 0x17b42ee85e90bce 0xf3450b8a1d0dda 0x3cc3de83d1078e 0x20a412640f38022) (w 0x1a3427080bb077a 0x1a6440241c78d22 0x75c4b942498c66 0x41e281c707cb)) (q (w 0x114605d8734838f 0x1ef40798011038d 0x138424a8a54838f 0x1a44346868b08be) (w 0x1a0434286250d12 0x1b0c48f8382891b 0x22fc3f386370d36 0xf1c21c850f09c2))) (q (q (w 0x12542dd4491879a 0x1332268c8f70d92 0xef41c284d113da 0xf1432284910176) (w 0x1b441fc86cc8923 0x12bc24684910d8e 0x71c1e383c50022 0x112a0e3c0f30f7a)) (q (w 0xf142c443f988f6 0x3ce07981c70f7a 0x71e14782c31265 0x179a246c1931235) (w 0x63c4994491942a 0x1b41b341c7838e 0x139e181837509a3 0x83c09144e98782)))) (q (q (q (w 0x124227ec28f051a 0x2ec000801107ca 0x1ef41e284e88923 0x1cca248c0010922) (w 0x13a61e286eb0176 0x10741fa87f7099d 0x1a2c282c3750846 0x7c4344868d095e)) (q (w 0x14460c982910422 0x146e054824713a5 0x4ec0a5873d128d 0xf141e0824f0606) (w 0xb7c0e6851b0f7a 0xafc16185110326 0x64c14782910526 0x69c1c145118022))) (q (q (w 0x161c3f9855105be 0x1bbc13382630742 0x117c37086e3146e 0x2ec516451b93d6) (w 0x108c3d145898152 0xe141c785f30bea 0xfbc1f68331067a 0x162450b840f020a)) (q (w 0xf1425280a90176 0x271c36f458987a2 0x2ec1e083030fb6 0x1ef41e285890dd6) (w 0x3ce24880f30a22 0x106c1bd837d0a35 0xf142524491883e 0x1a2408280a90f7a))))))) (q (q (q (q (q (q (w 0xf1407084a48a23 0x1cec41f40e18922 0x3940ee81db0c1e 0x1a5c317841d0e02) (w 0x34428880e10d5a 0xdd420f83cd0022 0x1292070c0f301d6 0x1ef41e280f3817a)) (q (w 0x11442ef44a58c4e 0x12441e283d101e6 0x13a43de40f3894a 0x38400880f30afa) (w 0x3ce20783ec81c3 0x185407189fd0d95 0x1b4c45187390526 0x126441940e383ae))) (q (q (w 0x1b2c211848309e6 0x8440bb81950d9e 0xa34147822503e2 0x18ec45182930df2) (w 0x14a40e3815d0d72 0x195c36286bb01c6 0x228c14984fc81c7 0x1b4a071c65701c6)) (q (w 0x11240dc415d9342 0x1b2c3ad86df090e 0x103c1f78331067a 0x195c0eb88e50c2a) (w 0x57433e80110d1e 0x38c33e86570d8a 0x57607080110d1e 0x1b4c207839107d9)))) (q (q (q (w 0x75c47289a10c2a 0x19f4008868f0cae 0x114605e894c8893 0x38c0ae84490b45) (w 0x38e00880e10d1e 0x52c0e382c1143d 0x175c03787db0396 0xa4c16f81cd03be)) (q (w 0x4434786bb051e 0x38e071819301c2 0x384071802f0b45 0xc0c50983c0805f) (w 0x18541f7833106c6 0x38e1fa83750cfa 0x130c1a684610b3d 0x27e20aec8190982))) (q (q (w 0x4142fb806b079e 0x18ec05480bb0212 0x402160c6b90d3a 0x93446c822d045e) (w 0x19f435d82c1129a 0x290c367422f87ea 0xfb419e838f0d96 0x14411786d307de)) (q (w 0x3bc0ae81df0bae 0xf141fa839d01c6 0x1a741ba87bd0fb6 0x1b14008868f0d72) (w 0xbe070802f0cfa 0x168a071c11700ed 0xbe070802f059a 0x1bec13e415d81d6))))) (q (q (q (q (w 0x185414c822f820a 0x394008868f0cfa 0xbc06880e102ba 0x24c04d887082bb) (w 0xbc070815d0b46 0x47408f84ce805f 0x1a3446a868a81c3 0x214c27e415d8d12)) (q (w 0x112611888608583 0x26604c809b09b9 0xfaa04dc3a90f8d 0x3ac1f743a98676) (w 0xe443b544618676 0xea61d487808923 0x1b52124c4950491 0x24405244a59106))) (q (q (w 0x13a63ac865c8123 0x9601480250781 0xa633180af0bdd 0x1c22279c0610bb1) (w 0x50c0df44fd80c2 0x207428788068a23 0x1e5a287c3750836 0x238c10b451b861a)) (q (w 0x16be08889668b13 0x16ee2e881430b91 0x1b434485110cb9 0x14402c81988b83) (w 0x6664dc86aa80b3 0x26a2eec1930245 0x82c513409b874a 0x183c1528676874b)))) (q (q (q (w 0xf241e785868bbf 0x17a646d85228793 0xdec20e834d0981 0x3ac43681ca869b) (w 0xfd43bb45ed8326 0x18ae44784768c4f 0x153a32bc0ab0a9d 0x10741b2896d0086)) (q (w 0xe64044857e8cb3 0x15fe0b081b88113 0x10400d816110f1 0x41c0de81bb0102) (w 0xc3a340c2250212 0x1a0416f469782d2 0xcc35b468185c2 0xde19580368067))) (q (q (w 0xa02195c5a10805 0x764373440382fe 0x1a760d185508d33 0x72a04bc0e9012d) (w 0xa4c31346b791d6 0x54c10781208c4f 0x1582090c24f049a 0x178c27446d18ca2)) (q (w 0x147e46e851e89d3 0x196a2f1c80d0999 0x1b764b1867710aa 0x1a02370c2bb0b5d) (w 0x137c45a46e780da 0x75c0de46eb8526 0x1bee04e82188ddb 0x1c1e09985011169)))))) (q (q (q (q (q (w 0x14ea1bdc37b0839 0x245a29dc2bf0f52 0x1c6e08381090166 0x6f40df8a491111) (w 0x1cce3e786888e4b 0xf400a817d0e9d 0x1cd6082810704fe 0xdbe1b9836f0b0d)) (q (w 0xdce1c8838f0431 0x14ba29ac29b0a69 0x23341f6452f89c2 0x12c4017473987d6) (w 0x11e02381ca8e77 0x1cf633e825b0cdd 0xa023a0c5b307d9 0x75c0dc474583fa))) (q (q (w 0xb9c00482ea8e9f 0x1d6619484768013 0x95c14b89a7020d 0xb8416f80b304a6) (w 0xa542a5475b8212 0x1d8e081889904fa 0x414121898113ad 0x1ac3b1c7870ec6)) (q (w 0x1d6c14b825700ce 0x22f23adc2df05c2 0x17f600580e90bfa 0x146a3b5c4af0001) (w 0x11cc197451b85ee 0xfbc3ab83f288e7 0x1f4192807a8eaf 0xc9602e898280fb)))) (q (q (q (w 0x11dc17c83290a11 0x11de1038211109a 0x12ca284c73f0d45 0x75c3be473f836a) (w 0x1e1e05f88b88edf 0x14841eb83ad08c1 0x6bc2de81710a4e 0x3ac16083250bda)) (q (w 0x1e1c00282070422 0x3ac3ff43258e8e 0xc9619280008bdb 0x147425184270965) (w 0xedc205853d0a7e 0x1f4c25943b787ae 0x1d1c10384a70b7a 0x1cb2213c325036a))) (q (q (w 0x6d41db842710fa 0x91c3c38747064a 0xcb42de44278422 0x14fc213858d0946) (w 0xedc29184ff0a4e 0x1d1c19281b5040e 0x1e1a196c211048e 0x11d420344278e5a)) (q (w 0xcb42138287038e 0x91c10883b70a4e 0xc940da87470f0e 0xed61da87e2865b) (w 0xc940da84710965 0x8441968207109a 0x16f40c7872c865b 0x1d1c3c38207065a))))) (q (q (q (q (w 0xed20c7c78712f6 0xeb429183d706a2 0x71c1d3432d8e8e 0x12cc1eb87d30a46) (w 0x1d1c23085ad07da 0x63c141832d040e 0x8443c38325036a 0x71e1ba846c831f)) (q (w 0x1de002805300ed 0x186a141c18f049d 0x119a192c7131466 0x1d1c4f0432d8222) (w 0x5ac2b588e086a3 0x173c36b8062875b 0xde61bc836680c7 0x4121dac3190d2d))) (q (q (w 0x221dbc109131e 0xb92004c2e7057a 0xe92213c235038a 0xb9c1758a25035e) (w 0x1186125850d0f76 0x5b2233c5011409 0x192427c824b0652 0x12b408a420b8416)) (q (w 0x4560e082071206 0x92a0b6c45502d9 0x9c3c542078506 0xa0e09988b2804f) (w 0x12aa194c0eb0b1d 0xca222ac87d0506 0x13fc468432981d2 0xe24432447185f2)))) (q (q (q (w 0x53c103447585f2 0x12ae0a98000894f 0x200227fc0eb0b49 0x13d426b451d858a) (w 0xb3600382cc89af 0x25a238c2ff08e1 0x4b403b40978016 0x26004846080ef)) (q (w 0x26a17fc2ff08e9 0x46c2b7409b85f2 0x115622a84a885f3 0xba044c2f10111) (w 0xbec28d42f18a1a 0x11861ef891485f7 0x126a23ac4b10001 0x219c125449b8546))) (q (q (w 0xaf439489548953 0x4bc1d680108a37 0x15be0a58000875b 0x422c6c92f0021) (w 0x16341d6435186a2 0x5b618f816c875b 0x237c1a886d10185 0xc7e008850d1116)) (q (w 0x143444586d111c1 0x163600882070022 0x4409784b11379 0xb9415b83508b5b) (w 0x237c442407980f2 0x15ac1d689bd06a2 0x2704338456b8022 0xb3c0008a330c12)))))))) (q (q (q (q (q (q (q (w 0x232c18f88cb05ca 0x16b41a841c18382 0xc7e0e083ad11be 0x222c28089af0b01) (w 0x7042b580110a1a 0x163406486a4875b 0x28cc33883ad095a 0x7342b5831f0002)) (q (w 0x6a42f640c98382 0x143444581c5022a 0x440e0820702d6 0x218c0ab83250192) (w 0x222c0e281150352 0x44103816b0a1a 0xfa406482bd0382 0x1ffc37b81b10f42))) (q (q (w 0x71408a81a906a2 0x32410382bd02d6 0x44286888b0382 0x1f341d289008193) (w 0x45606480110a1a 0x934215848b1451 0x1c4c10988110fa2 0x324097814f118a)) (q (w 0x2644304414f8022 0x5ae3c780630222 0x4540f884770ce2 0x4409d814f0f9a) (w 0x3240008a330d56 0x2208ac00113c6 0x1a9416385cf0222 0x19c44c88609095a)))) (q (q (q (w 0x44125820703e2 0x3240008a330d56 0x3a0d8c115029f 0x83c104867102d6) (w 0x1aac286888b03e2 0x4ec06480011466 0x55c389895b0022 0x28cc08a81b102a2)) (q (w 0x456257800f8002 0x8c42f487590a41 0x12c406489df0186 0x44103824b001e) (w 0x22bc0cd82e482af 0x14344458841022a 0x12c40ab820b040e 0x2544fb8011001e))) (q (q (w 0x166208ac24b049e 0x1f443898711125a 0x4410583510446 0x4540a9814b0192) (w 0x55e00784b10856 0x55c46284271155 0x32408a800f0962 0x3e00784af0022)) (q (w 0x1ec41eb84d31121 0x149c19e84590952 0x1b5c44f845d0a42 0x143444584af0002) (w 0x173c030800f0022 0x2a431588f4822b 0x444ef812f0212 0x34419341578192))))) (q (q (q (q (w 0x22c4023416b8f56 0x21d4438879d048e 0x149c1eb838f0f62 0x1a94163864b02d6) (w 0x55c10581150856 0x222c35585cf00c2 0x1406480110a1a 0x1f62023c00f0016)) (q (w 0x22c405d8301081a 0xe2c43883bb0752 0x222c105838f10ea 0x2c00280110a1a) (w 0x40ab842b001e 0x12bc03080471466 0x4560238a330002 0xdd42e987c90021))) (q (q (w 0x12bc06485d9008e 0x4540238a330002 0x45198062808f 0x11c10380638276) (w 0x243c1a841158022 0x81c08a890d0296 0x12ca023c011008e 0x56409788c50ff6)) (q (w 0x81c00780050192 0x7a403c41158022 0x4410381150296 0x1bcc22c4115808e) (w 0x149c01b807b0646 0xd4427b805300fa 0x22ac0a5823513be 0x14064850d1116)))) (q (q (q (w 0xb94007806f022a 0x440f482eb0226 0x63416a4037808e 0x44401b87230396) (w 0x7a403782e505d6 0x454023800f0192 0x24054832c806f 0x263388011049e)) (q (w 0x4bc09689890f3d 0x28cc00481590f7e 0x11c08a80370002 0x2600780050192) (w 0xde00484b1029e 0x2401b815500c5 0x18e2568008808f 0x36420084c70409))) (q (q (w 0x26344b287770a62 0x26e435282a50e92 0x11c476860900c6 0x143444582390ce2) (w 0x3c00580050022 0x451986ab02a2 0x324004803702aa 0x5544a98000801f)) (q (w 0xdc0a88079039a 0x212a004c00f0012 0x3e2f586a904be 0x197a008c10f0e31) (w 0x85426e400f801e 0x193c2f540378726 0x213a031c65f008f 0x196a037c6a90dd2)))))) (q (q (q (q (q (w 0x1dcc17240798e7a 0x96c183407d8a7e 0xd94453846c8193 0x180c157867e81b3) (w 0x99413541158e56 0x160a096c3cb07a6 0x49c26e412f867a 0xef41f6886f0126)) (q (w 0x11641c7802d067a 0x107c1b8896c829f 0xc6c4b641518836 0x1040ce82f882ab) (w 0x24520abc27d04f6 0x1d843654159878a 0x1a3a0b5c68b0cce 0x13020c6c689108a))) (q (q (w 0x24302419b83ae 0x6c612f82690c02 0x7062e682371245 0x22ea0e2c7bd0d51) (w 0x6c42ed4205800e 0xd0c1a584808363 0x19e421186768413 0x83e46086668417)) (q (w 0x622109c17f0de9 0x117c50042158ae2 0xd60b980348447 0x5ce20f88870d45) (w 0x8de352850910d5 0x91e36382af0c1d 0x14d2125c9fb0ce1 0x99640c841d0972)))) (q (q (q (w 0x9ae1fb83c70835 0xa2213dc3a30059 0x99e13182670a26 0x14ba144c3850ea9) (w 0x180a152c419096a 0x18142a888ff0546 0x12d4298874d044a 0x5a42fd860b0b86)) (q (w 0x1304112869c858f 0x87c4d642d58a62 0xb5424a849f10ae 0x11a44b68969058e) (w 0x182c377851502d2 0xfdc27086070bf6 0x25d430041b18362 0x181424f821f8012))) (q (q (w 0x25b4133881b05aa 0x182c0d883cd082a 0xfdc27086070bf6 0xa8c10f86048363) (w 0x17ec3058603022a 0x146430a41158a52 0x1d544d58242843f 0x154400482210c02)) (q (w 0x1df43a681a30c0a 0x11ac41384251136 0x169c2ca85171226 0x10544b689690e4e) (w 0xfec0d8821f079a 0x181c2fd860b07ee 0x6c6304861509c2 0x11ac42b82211359))))) (q (q (q (q (w 0x127c27085171226 0x45413882b2843f 0x15ec10f8267044a 0x127c24e85870b0a) (w 0x17ec30587e90a5e 0xf34270881d0c0e 0x6c43048615078e 0x4541528514822b)) (q (w 0x185427086090362 0x1bfc37a89b4822b 0x144409c41b182fe 0x152c094855d12be) (w 0x25940d881d103aa 0x16cc26d413982fe 0x54c49541b19076 0x12e44bf841e843f))) (q (q (w 0x10741fa84908443 0xca152c6a7145e 0x1952019c1131422 0x17d4159c0af1142) (w 0xa9401980090cd2 0xce04a820d011e 0x19a2047c0af1141 0x152a152c0090566)) (q (w 0x6fc0dd813d039e 0x354440889902ee 0x1a6c31b88a1020e 0x184c00486690d6a) (w 0x44c08785d500be 0x195415285f505ce 0xcc10c821d1006 0x152432a40338012)))) (q (q (q (w 0x178452740338066 0x175406ac11305ce 0x175209ec65505d2 0x35414881770d32) (w 0xcc09e80d10caa 0x2438486688067 0x195403680330bea 0xd1418a87268067)) (q (w 0x229c3ed84d1073a 0x260403683750f7a 0x1b408480b3020e 0x19a435a869b0c6e) (w 0x1954019867b0012 0x20ac45340338d4e 0x75c37340d587ea 0x195435a869b0c6e))) (q (q (w 0xfca019c0330d1a 0xca09ec8ad0dfa 0x63c01741cf895e 0xa96258880b0522) (w 0x64c15280050651 0xa9601980050016 0x21bc04a80bf1005 0x4140688291051e)) (q (w 0x25c2c742b38152 0xd541a7807a812f 0x841f7807b867e 0x276c2ea810501a2) (w 0x1f6c04b83f50152 0xcc15981c30392 0x1a9c01984af054a 0x72632b83c8812f))))))) (q (q (q (q (q (q (w 0x116c18d83f90f65 0x34403581050392 0x208c198833507de 0x18dc18186df06ce) (w 0xe741fa86b50d36 0x1b0c286841f083a 0x13ec22287b4854b 0x1c9a159c4971046)) (q (w 0x1a6c31b8315076e 0x19ec054839d0d6a 0x17fc1f742c7812e 0x2a416386df0662) (w 0x107c1e282a50782 0x12c436182b307ea 0xa9620e86c90066 0xc0c1b089830781))) (q (q (w 0x19ea163c47b0896 0xf040548097076e 0x1c9c16386df0606 0x1b0c47b82b30f6a) (w 0xf1435a869b0c6e 0x1b3c1e6841d073a 0x1b2401984b1083e 0x89c16e4033854a)) (q (w 0x25e3f9874d1136 0x1a9c1ba81cf0065 0x2425886468067 0xfbc19887a2839f) (w 0xa96079840f070a 0x5dc1f78627051d 0x12543d284830662 0x230c25b81b88567)))) (q (q (q (w 0x1843f789da8373 0xb5604384ce858f 0x4e20a0c17f0281 0x5040fe81f303f6) (w 0x7ce43a80328273 0x7ee0fe87f90e89 0x27ca174c0610b91 0x137401942f98882)) (q (w 0xc8e15e85c4863f 0x6fc0dd81d90b75 0xa740fc827c864b 0xca61eb8848853b) (w 0x10bc45283730e81 0xa3c3c6885d0522 0x72c03886e4865b 0x1a3c0a989bb039a))) (q (q (w 0x1c19688030012 0x27445e4153851e 0x27625781530b46 0x2741d9873b0d51) (w 0x276148832d02a6 0x1a2a0a9c2050065 0xbaa102c691147a 0x94c0ab432d83d2)) (q (w 0xca219fc16503fa 0x4dc23388cf0946 0xd0e1c780328653 0xca10dc4c50435) (w 0x10a4019434f89b6 0xd56381803286a3 0xca10cc4c50431 0xe34019437389ea))))) (q (q (q (q (w 0xe361ca80328717 0xca108c2110065 0x1dec019438f89ee 0xe56262842c8727) (w 0x204a1d1c7210065 0x1d401943a5898a 0xeb6318803280eb 0xca1dbc6d50065)) (q (w 0x21ec01943bb8ca2 0xf4e43b80328797 0x18e21f4c89d0065 0x131444043f9898a) (w 0xece26283b28803 0xca20ac64d0065 0x136401944198e6e 0x10a648a8032884f))) (q (q (w 0x241a216c8a50065 0x1bdc0194445898a 0x6ae26281aa88cf 0x23ea236c4c50a0d) (w 0x1ec40194477898a 0xc9e193803288f7 0xca245c94d0065 0x1f5401944a38ac2)) (q (w 0x12ce26289008953 0x236225ac4c50b55 0x131406144b9898a 0x576262815c8187) (w 0xca263c7d10065 0x264019445188a2 0x116622c80328133 0xca269c4c51005)))) (q (q (q (w 0x135c01944a5894a 0x1366262886889af 0xca1d3c4c5074d 0x131422a44db89f2) (w 0x1376262880a88ab 0xca230c4610065 0x1cbc0194027804e 0xa0e262828289eb)) (q (w 0xca27bc80f0065 0x564019414f829e 0x4be097803282b3 0xca01bc0370065) (w 0x1e5401941b18362 0x14062628a3889f3 0xca262c4c50df5 0x92c341403384f6))) (q (q (w 0x141e036872484f7 0x32290c3431179 0x120a0f1c1e703c6 0xed425f41e78846) (w 0x280432d43b58982 0x2652241c6790cee 0x280432e455d86fa 0x19c22b0c6890d16)) (q (w 0x7f4201456b8f7a 0x15ee1f1865e8807 0x197a17bc2f705f9 0xc1c33642fd8f7a) (w 0xce422c45818cb6 0xc640b489f08b07 0x17e02f885482d3 0x1f218cc25b0a2d)))))) (q (q (q (q (q (w 0x9022c6c41d07ea 0x25122c7c24312e2 0x25424542c98592 0x2661e581f30132) (w 0xf2e1fa87db0cbd 0x10a22cac34307da 0x16540758415082e 0x197c1fa86630132)) (q (w 0x16562bd8428882f 0x105c1f680eb082a 0x10561a186630132 0x13e418e84570621) (w 0x165430f80930786 0xd0c22c83ed0096 0x804290404b882a 0x12e1e5804a8403))) (q (q (w 0xd8a188c2050d1d 0xfd438b431d8662 0x13d44d8893886c7 0x87c01743cb826e) (w 0x105e2ae841c882b 0x1e240ee809702a9 0x10c44fe87bd0fb6 0x4c434386950c5a)) (q (w 0x5563508135026e 0xd8c22bc7db0d41 0xd8c0aa864086c7 0x4dc09884af0d66) (w 0x5a425f4155826a 0x18b4218852d0336 0x228c0eb86a10d2a 0x4dc09886870df2)))) (q (q (q (w 0x115c0aa8001026a 0x5a42a086be82d3 0x228c149845707ea 0x10fc22081550002) (w 0x4d409b81310d0e 0x222a0b4c7c502ab 0x17bc014824304be 0x18344ff81f102d2)) (q (w 0x2433187db07fe 0x4c41b1864102aa 0x262a014c137026a 0x143c27584690936) (w 0x18b421886bb088a 0x1ed44fe81670d2a 0x2401483cb0cea 0xd8c320849502aa))) (q (q (w 0x1d1c09b81350262 0x66e1f1896082d3 0x95428988050f69 0x9ac33186950c5a) (w 0x4c409b81350c82 0xf2c1b184451036 0xdd40aa80090052 0x66c35d87bd079a)) (q (w 0x244c25686ae8263 0x66c35d84450262 0xa41e581690d66 0xa61b181550012) (w 0x1a8202fc1d900bd 0x1be433740298052 0x174450085d28263 0x16241a741358b92))))) (q (q (q (q (w 0xebc06280a10a16 0x3f2050c0ff01f6 0xa41ee8057021e 0x1406080c701ca) (w 0x5bc17540578012 0x2400280c1021e 0x3f6014882c818f 0x3ec02a85b70019)) (q (w 0x30408780c701fa 0x33c0148009000a 0x2400280c1021e 0x1e9c060405580ae) (w 0xfb2063c009000a 0x3ee0b8832f0772 0x1b7409a81b70d31 0x1b446383b70a0e))) (q (q (w 0x3ec3ba817508ba 0x3f4002800902b6 0x3ee1c082bb0002 0x3f407d830b08e5) (w 0x65c02740fb8702 0x3ec18088c70676 0xa415d82cb00e6 0x31402b810f11ae)) (q (w 0x2400280c10146 0x31c07b80f901fa 0x31c07e898900aa 0xa4180404f81ca) (w 0x15e01483dc80ab 0x1d2a039c029080d 0xa400640a38052 0x31601483d6801b)))) (q (q (q (w 0x20da063c0290775 0xa41f040f78052 0x3ee014871c81f3 0x242a07ec02910c9) (w 0xa401541358052 0x4de014877e8057 0x1de20aac0290915 0xa43eb415b8052)) (q (w 0x5be014845082d3 0x27420bac0290949 0xa40d441978052 0x6a601481e28337) (w 0xb22014c0290131 0x237c17582e703ca 0xb9c0f28a508133 0x18a0dbc71905d6))) (q (q (w 0x265c33841d981ae 0x251422e82b709b6 0x7841498609097e 0xb9c0db81cd03ca) (w 0x2432f819905d6 0x12c435141b78132 0xbac35481cd0706 0x2660db80990332)) (q (w 0x3662e7806101b1 0x44408981d90c11 0x26744ae41b78012 0x19c40db85cf13b6) (w 0x17aa0ecc0090cbe 0x184004865f0e12 0x138c35441e18b9e 0xf141ef858702e6)))))))))) (q (q (q (q (q (w 0xb1c0aa8333060a 0x34448b80d906f2 0x276c3d580a90166 0x1840f0870d0c12) (w 0x1a4c31485cf038e 0x26432f82d90d3e 0x2425886a30d4a 0x133c0f8873081b3)) (q (w 0x22f415983850d56 0x2640ec83b30a12 0x5ce35280090962 0x5cc01b820102a9) (w 0x764217806301a2 0x26406c81130012 0xb7c1d0896a80c7 0x26644d877705ba))) (q (q (w 0xae099802b040d 0x214206cc23d05c1 0x1b7c3494173833e 0xfb20ecc2ef05da) (w 0x56a051c3390146 0x1e02015c02b094e 0x2ac05641e18826 0x1e0c24340ab83b2)) (q (w 0x10442a040ad88f2 0x1eac2e841e38756 0xc0c1c283be8403 0xfb212ac44b099e) (w 0x86204dc3890136 0x76420b425f8892 0x364330868084d7 0x228403681bd0232)))) (q (q (q (w 0x1452159c1d703b2 0xb26232844b062a 0xcb2161c2c3051d 0xdc440b42cb8226) (w 0x2cc1b283690a8e 0x25ba175c1d90212 0x24c0a942ed9276 0x5ee0ec817a8127)) (q (w 0x1532001c1d90005 0x7642a742ef83b2 0xc260ec83088603 0x1612196c1d90b3d) (w 0x764393432f83b2 0xd3e0ec85868677 0x150a17ac1d905e9 0x7642a3436383b2))) (q (q (w 0xdc60ec885686d3 0x1f821bcc1d910b1 0x7642df438183b2 0xc5e0ec83168707) (w 0x25a21d0c1d9122d 0x7644b643ab83b2 0xee60ec89b6875f 0x26021ddc1d91131)) (q (w 0x7641d843cb83b2 0x37e0ec80de8763 0x13c21ebc1d913b1 0x76434043dd83b2) (w 0xf260ec83c887c3 0x1cd2203c1d90cb1 0x7643b1441183b2 0x10be0ec871a882f))))) (q (q (w 0x116a218c1d90eb5 0x7641b7443f83b2 0x4b60ec812c86df 0x99a0a8c1d902a1) (w 0x764110426783b2 0x4e60ec81388443 0x722220c1d913e1 0x7640a041c983b2)) (q (w 0x2e005804e8283 0xc02027c0090801 0x9dc0dd41d980d2 0x1b2a200c10705be) (w 0x199c34586790192 0x4458d9a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,1805962143481282566),(4,1581239),(5,106113409409163),(6,98967590600843),(7,1116992773347344434),(8,869290946961055897),(18,14496686215),(19,842273745229897842),(20,124257297678450),(21,9187320822454533054599),(22,14497235079),(23,1117019163707097185),(25,9298276030116109803634),(26,128102769434758),(27,124257364500594),(35,83569326612506),(37,12214747190),(39,7121285479051029528691),(42,14228750536),(43,14564294809),(44,8633859946850014077069),(45,435806883542358030672054009992),(47,56628540203025),(49,128655813894240),(55,9150620994039563845728),(57,16980353224),(58,1139527814250438770),(59,53199119357152700186869899),(60,9150449853955188408377),(61,70729650618262991339077768),(62,1139531664957341776),(63,106115422920864),(68,2028471242300489109506482273075206),(70,134700644655253),(71,3691372569),(72,954879131560116373),(73,126454240272498),(75,1012672735015357649503190843426),(76,309521281802273096545872609314),(77,15436783770),(78,9150427329908933083256),(80,1544941100557331636090438912874897083627605042037095759986),(81,1058466872335859866),(85,1841990940970115082),(86,69520318695538267999698986),(90,14462490561363849658374),(97,837770147750289523),(98,16711885004),(99,139104932798578),(100,563016478237351991),(106,84668905660430),(108,292764215570391063),(111,17530678889124769464139782),(112,7718191139),(113,3894658449575589667846926940340358),(121,139102315061402),(123,14832697501),(124,136903761952921),(125,139102315430088),(126,139102315413658),(138,1116978477884399644),(144,842273747377504394),(145,94018043199622),(146,98416089710726),(147,124804368777350),(148,14905419600110310195234),(149,95117554827398),(150,299611715936415142285970522137),(151,129203153494130),(152,864793386929291311),(154,842273747646120104),(155,121510129402006),(156,37782879916581337575055394),(158,14093516814),(159,544992186337779753),(160,309517352276634317415055220770),(162,10846928735012546469894),(163,10847144907794660253702),(164,10847144912192706764806),(166,788223404620783751),(167,129207381983346),(168,1837537374155579480),(169,126453904728178),(170,10335993970),(171,2150183024130998385228195511517224),(172,9060630617),(173,98967590625448),(174,70730646814484068185931814),(180,111064097464474),(181,9150639008438073245744),(182,15637995687),(183,100615649910898),(185,2150183024433192946639856491315210),(186,1040450275407134834),(189,264949393471234821048244518918),(194,10994520702001000833034),(195,10994736874783114616842),(196,10994736881380184383498),(198,9150620994032718315568),(199,1121499123834839191),(203,842273747042107549),(204,138554169466976),(205,98967926169768),(212,810745251450986635),(213,9335169523759611019379),(216,614085060385566118166249226354),(217,139104597278893),(219,869283248500113467),(220,34760639186070445586989094),(224,7084198311377467080751),(226,16643981400),(227,1179729),(228,2028481147634191950828891317288966),(231,127005874454574),(236,15089648340169805389834),(240,9298212972024745787548),(241,9335115470120399896733),(243,517973337956999210),(245,106114483200145),(247,99517682008208),(249,15168061554),(253,8117089873214856159274),(256,126453501706266),(257,11289668611578937106450),(258,76170960576705790703304764),(259,136901748514982),(260,58830449418317),(261,8634112156672665083962),(263,8634112154473641828406),(264,102816619585650),(265,3948067134974747607087),(266,14905446625006609326090),(267,837769598330101906),(268,819754100241612915),(269,837768498751094899),(271,12282355847),(272,309521583849215497080444092450),(273,4464630038625643847727),(279,100609340956698),(281,121508719665298),(283,9298212981913974210634),(291,9298194926832661831741),(292,70726772624412777812230184),(293,1135009367121731631),(296,100617260753031),(298,65287528800383226964885554),(300,35738154885145),(303,9335043393282626437235),(306,563003285909807163),(307,20771641892933667909840659516030918690),(309,247617327702780957406186053666),(310,2028399433919380983149711151349784),(317,1135012671696666671),(321,9334894774494520754291),(324,950328248973025330),(334,517946396297633818),(338,626445115898937440784202817563),(345,12214345775),(346,2515266397298923014271456770277404),(352,6936818045462168944774),(353,1139513521673158810),(355,14496170001),(356,544999333499256905),(357,106114617385105),(358,15436538003),(362,517967838720516115),(372,100065222246415),(373,252569087195709070418332729354),(374,837770147146129523),(375,1823976541990764550),(376,1035928528602734689),(377,29922832695026112912244742),(378,1769969634775760968),(379,136354006147224),(380,134702188298408),(381,13490135175),(382,12214534198),(383,16980287642),(384,1841990940500246534),(387,68723839295544),(388,2515318404382648894073937710415944),(391,297137347494716228791800496162),(392,76171477274730071583096892),(395,2535588435190407513988398953472034),(396,544999333566095415),(398,13623754822),(399,124258908258418),(401,76473192036149335736828076),(402,8486322008206566834190),(403,15637626994),(404,1139547607875936437),(405,15052975560844150145052),(406,37480390175749196260900892),(407,1824012830304206920),(411,1486246156249423882),(413,1747451636638908488),(415,19109802622433807865576990167013924910),(416,10067058759),(417,1728626),(422,6510190640),(423,1837523629186318408),(424,129208120270962),(425,15906521293),(426,842271545871089778),(427,1139540462862344349),(428,1139513522210095274),(430,8154384215269987958920),(433,1751918947952836614),(436,1769933346462318598),(437,563016481593188444),(439,224307083640913),(440,37783396465973088802471970),(441,139104933027954),(444,1842004685469474822),(445,6510313549),(448,17531121683048928624328710),(449,299613227610234533879222730786),(451,185823102918674),(453,14295916658),(454,14161174642),(455,136905641074802),(457,13557252210),(458,15436898419),(464,1841990941238583302),(465,9298276030116244635762),(466,9335169523761758765171),(467,1135041810433212531),(468,128657626120331),(469,14942425704640249831496),(470,124259646742642),(471,15053106169082507141192),(472,15052993577442286829597),(473,6899902034917157068915),(474,297138254189013385769539436578),(475,14497136754),(476,1010191112391569784469671477258),(477,1751930493898776586),(484,15052993577442018426905),(485,1751932692922064902),(489,15168086130),(491,2139975450332613459983),(492,977381181140508729),(494,37481165033586331208130648),(496,3689641575109122867214),(497,1777761),(498,66526963572783),(500,9335174021861613166706),(504,115462278168669),(508,76171514150217021142925427),(512,292766414593712142),(513,4243233054552609906714),(515,20771215915284224475404729802054287366),(520,2170465433734650055646644197867538),(522,1117019163707433057),(523,16616668450029234759063359578326515718),(524,1139547610090455154),(530,194620672491619),(531,9298276030114096889970),(532,14496620658),(533,15705358563),(534,16376414322),(535,1842002486446235662),(536,3689641581156973805602),(541,136355885244595),(542,1819518574713471015),(543,36271464338120168576712728),(544,2535548817784198423395765091368994),(546,76171477274730076348792938),(548,139102986346675),(554,8744810645413869043827),(556,14765604978),(560,136899466420338),(563,846779546565165170),(566,76473708729631534216478835),(568,139104932765884),(570,1892398),(571,1135044010798555251),(573,11476754546),(577,579425458483194323611368767535),(582,102816284008587),(584,14765482131),(589,563013732276854829),(592,972859989864276066),(593,139104932790386),(596,1121520564311597170),(597,100616522227758),(601,9298280535912680317043),(602,6936818044912748806259),(604,8486340044054479421555),(610,950359589014364275),(611,124257096065138),(616,5369282607),(617,851280397144834163),(618,134704335896755),(619,1139547610090717298),(620,1103481976277581939),(622,6899902032168378056819),(627,13355458607),(628,1116998272919207993),(629,563016481123033141),(631,13724918087124272185396),(633,138548129792015),(635,1121520566325100658),(636,14496743538),(637,58830449516621),(638,3691192337),(639,8633918484848338583658),(640,1103484175300837491),(642,5682115147490474598450),(644,1053968764360220768),(645,1135043461982617780),(648,463901001343385614),(652,563016481593032760),(653,9334921798841533825192),(654,139100771729565),(655,1121530463070650578),(656,128653196345458),(661,68725986951245),(663,563016481593196636),(666,563009333223759931),(669,1139540460647653546),(674,134698563895356),(676,1269807),(677,14315123789751604543522),(680,15089887040847405711394),(681,66524816007215),(682,1425430),(683,14499591230488700059682),(684,14647165183078376472610),(685,1425434),(687,10884029392041627942946),(688,579425458704555252495883436079),(689,3186987),(692,3350823),(693,12482969658),(694,3219787),(695,100616656707630),(697,3350827),(698,3350835),(700,9150404784419448447030),(701,14564114486),(702,1035908187906162790),(703,256731570193645609),(704,9297996782740225589302),(705,129207381893234),(709,3318099),(710,1139516821214077008),(711,88859811129698100147765288),(712,1139547609687875765),(721,1116972981198831736),(722,1053922586415644778),(727,869298093920854161),(731,106115020071065),(736,8486367065094702358570),(739,247605539200129040543652315146),(750,842269349062525062),(751,8486340029207381065789),(752,106114214731921),(753,972841298904367127),(766,128655411232915),(767,1269782),(780,7969754636150751019153),(783,819735405792378934),(785,837749804301860922),(789,128108541051030),(794,102265051635847),(798,1139544861848600780),(801,1121515068631965794),(802,68727597441077),(807,3691200537),(809,112434676557185976996888658),(843,297137347494716231541116469282),(844,3154460689),(859,75264635106374136964137102),(876,13429788191944845393964),(877,103366643605651),(879,6510166086),(880,869297544165040273),(881,6980165667),(884,136354877743200),(885,1139539360128868413),(886,35737282330638),(887,66528238952536),(888,1035907085978312785),(890,463901001410535466),(892,4362534959),(895,481917598943272974),(896,544988886595018800),(898,544971292731129894),(899,1139547610627408053),(900,3691192334),(901,1139544861848338603),(903,16712007833),(904,1134987379708313724),(905,80273610948704),(906,1135043455740772441),(911,16712106137),(920,1139516821147631770),(921,8486367031561879601216),(924,990907379225952402),(927,15705358383),(929,1035930179346415643),(930,517946396431958042),(934,123617277192009961460531234),(935,35737282363430),(936,481917598876090382),(937,9150639008432972570679),(938,563016481592983602),(939,1135019269840666778),(942,463924642386993199),(943,563013732344274973),(944,66524816007216),(946,35738087784477),(947,13557522579),(948,9335043396576865828914),(949,1925166),(950,517946946456313882),(951,563008782662639663),(952,1139544860908855483),(955,68726658138172),(961,8634112159971199967296),(962,136903694131305),(964,68726658236513),(968,1121530462131003561),(972,12282150963),(973,14094508182),(974,14094540954),(978,68726658187338),(981,213009),(982,3959660566),(983,385050),(985,59380540907593),(986,7248609377),(988,8120967241),(990,794712),(992,139101174235293),(993,68725987016733),(994,106115422724249),(995,126458334429384),(997,7248551984),(999,66527366496326),(1005,794716),(1006,1810529),(1007,129207381934285),(1010,1121522765348356296),(1011,68726456852557),(1012,563016481593065532),(1013,869297544366366874),(1016,35737819275289),(1017,15089887047994768236578),(1023,1139516821147566234),(1027,68726658236496),(1028,139104932790485),(1036,68723839295536),(1038,68727262240860),(1039,4612231007314788229180),(1040,118760544854169),(1042,116006262300722),(1043,1522280453443960916),(1045,14765211723),(1047,1486246156517867590),(1050,68725986951197),(1052,16712106073),(1054,481939041164943371),(1057,544988887131889720),(1060,139104932790453),(1066,463901001410535438),(1069,35738087759897),(1070,102816485294234),(1071,106115422830749),(1080,126457931284614),(1087,127005875363990),(1094,517946396499173414),(1097,1058470171004715162),(1098,563016481593163832),(1099,1035927976296177703),(1101,68727262240828),(1104,385046),(1105,4362567727),(1107,6510166030),(1108,562985691509047338),(1109,136905574105255),(1114,1139544861848338604),(1118,128656954572938),(1121,517972787999858726),(1124,139100771664029),(1125,139101174456496),(1127,1139547610761617589),(1129,486447590205251631),(1130,517972787932479526),(1131,106114617516192),(1134,128108541444306),(1139,563013182521401386),(1143,6510133262),(1145,2028374673607142817089751238328326),(1148,1117021365884239977),(1150,1116991675178483832),(1154,12282380441),(1160,106115489980585),(1161,66528238952504),(1164,120959836577949),(1171,14094123083),(1174,8389402653),(1176,517946396499173398),(1181,100617462005907),(1183,1139516821147631786),(1184,1139544861982597307),(1185,8633913996085943459883),(1186,98967590600800),(1187,1035926881885814886),(1189,130305751867434),(1192,4966629423),(1195,94018513068170),(1210,123617129618052973334986786),(1211,3221610538),(1214,2069053383298060412922936460328966),(1218,68726658187306),(1219,270248417060904986),(1222,481918149437308975),(1224,68723436568605),(1225,106114617417873),(1228,134704335314994),(1231,3691102215),(1232,68723839295535),(1233,544965794837422121),(1234,2029367053930761338907),(1236,481920898216353806),(1241,6980116528),(1247,139104932905141),(1249,53332220223571),(1253,66524816048183),(1254,9297978736459637071932),(1255,9150404801458388541468),(1258,7969754632302258978961),(1262,544998784011919398),(1266,3959660558),(1268,12281454639),(1270,12282175539),(1271,53328126001163),(1274,57179973885999),(1275,100615112966278),(1279,106115422896285),(1280,4243233079294842822703),(1282,1139544861848379573),(1286,6980149345),(1301,126457931554966),(1305,794671),(1307,66527366414392),(1310,563016481593188412),(1314,1135043456009175137),(1320,7121294487350735511648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2524254,get4 s2524254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2524254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb422e813b1185 0x76c20b42ed8a4e 0x11461a183ec8897 0xd9a01bc0370051) (w 0x6841c044578682 0x116e19a883c8343 0x13b404f81f70455 0xbd42ab829504c6)) (q (w 0x27e0a2856506d2 0x33a0a2c3630a95 0xdd409e40cf81f2 0x6e60dc81e681f3) (w 0x1ef4112831b0d2d 0x10720fbc2df05c2 0x8ae1b68365068a 0x130c26081a703ed))) (q (q (w 0x2d61b480b4868b 0x7ae17181eb14a1 0x185a232c8970489 0xac43f44469822a) (w 0x11ce1ef88488563 0xd2245c30b00a9 0xd606683c10046 0x109a066c0f70b05)) (q (w 0xe8a093c127024a 0x1e6c02a43a38856 0xb4c168800c884f 0xb4e0e5800085a3) (w 0x93a252c551069d 0x2ec410852702da 0xf143de83d882db 0x75c1f0424f8a4e)))) (q (q (q (w 0x4f61a1813c87b3 0xdd4258800100da 0xa401b84fe894f 0x129c2158461064e) (w 0xc9e1ef85270012 0xa4c17281cd1365 0x137c36683ff0a66 0x5c40cd44c188ba)) (q (w 0x212415e88cb096a 0x243e286110982 0xc9c1ef85270e3e 0x1694005861082e3) (w 0xb405480b70f5a 0x7f42668385077a 0x137c19381710cf2 0x2433383df0e3e))) (q (q (w 0x2dc00585a482e3 0x1b320cdc3bd005a 0x66c1c287550f82 0x199c33c81fd021e) (w 0x268c0c343278012 0xeec177854b0ae2 0x1db414e803d0542 0x35c05980b10e8a)) (q (w 0x61e0fe87ad13ca 0x19e40c383270c21 0x2433386b10c66 0x1f140c3c1710d96) (w 0xc9e12e85168543 0xf341e3824906e2 0x18cc27087c30ebe 0xf0401180ca8493))))) (q (q (q (q (w 0x1c2c4ab85a5011a 0x24fc398804901d2 0x7d412486cd057a 0x1b2c004866703e2) (w 0xa84308818702e2 0x137c41283bc8047 0x1243858957011b 0x12615e893f0e62)) (q (w 0x10ec26c86db0779 0x1dc41ad84548197 0xaf402480cb1282 0xac412440498012) (w 0x8c02486cd07fe 0x199c0c382a10c22 0xf8c0b886cb0012 0x66c05b80ec8047))) (q (q (w 0xd0c27c84510752 0x8c1e287db07ea 0x24b436640498f7a 0x2c07586110ffe) (w 0x2e405b85a508f6 0x13e2005c0230092 0x2e011800b07c6 0xb8a011c2cb0001)) (q (w 0x8403d404983ca 0xc0c1e080c1000a 0xfb419883910dbe 0x174c06881e907de) (w 0x1c2427e810500ba 0xdd420e83f5015e 0x17cc1e280090cce 0x1ac1bc40218016)))) (q (q (q (w 0x8601087bc80f7 0x199a065c3430065 0x2c2f98009011e 0x1b32005c0210002) (w 0xfd426f84e10a7a 0x223422384248043 0x16a41d882b5104e 0x3b609485510b16)) (q (w 0x3b40fa85e30485 0x8428b81670882 0xf341e286b10c66 0xa4c005868b078e) (w 0x12ec28b40218346 0x3b4272826a81db 0x5ac16e8021083a 0x18cc00583c70d16))) (q (q (w 0x8628682390d62 0x6600b801911a9 0x3b60208043090d 0x20b3c1650afd) (w 0xa5c16f416b8316 0x61e207860882e3 0x9620c5c38b09ed 0x2c352419b8882)) (q (w 0x68e054887e8017 0x51c0f2c2ef0acd 0x96616d833e8493 0xda403380dd0215) (w 0x91412e81470aca 0x272085c1fd1262 0x51e2d1819301d6 0x9ae40c8259060d)))))) (q (q (q (q (q (w 0x4640df42a19342 0xa6c04c42b18236 0x18a434f86ab0d4a 0xb8e4968600856b) (w 0x41219fc55f0b1d 0x146433f41a38346 0x21adc67d00f2 0x152a0d1c7af0346)) (q (w 0xdfc38043698776 0x7dc261437183be 0x10dc25f41f786ea 0xdb4295437f886a) (w 0x15441e4815086db 0xb1a130c36d04c2 0x5a2163c41f078a 0x77419f40a38146))) (q (q (w 0x105a0b4c297052a 0x76c0ee806700d6 0x7da19fc4310212 0x1f6c338417182e2) (w 0x6c0f2814883ef 0xddc163401b82be 0x1aa40eb81708293 0x796000863b0cfa)) (q (w 0x1002163c3e50ce1 0xf621bbc06d03ae 0x18a434f838b80da 0x7941bb82c68723) (w 0x79622184b10002 0xb1e1d882a70fe5 0x272a1f1c4351419 0x6c3a8416982d2)))) (q (q (q (w 0x228406e80db0dfe 0x8e40e781a300da 0x54200dc6250886 0xdb43dc834f078e) (w 0x22340b1858e82a3 0x5442b489750a2e 0x7f4270849b0282 0x1eb403383ba82c7)) (q (w 0x68e196833b13ca 0x68c115806d08e9 0x58c3de87db078e 0x110c3dc801b0cba) (w 0x1a3c33786850c4a 0x12b40f286830d16 0x58e0a080008037 0x35c14c89870ec9))) (q (q (w 0xffe00d84a683cb 0xffc200c39108e9 0x10ee08c874e87ff 0x1a0c00d83750279) (w 0x4f61ff81cf00da 0x1ee084807b0209 0x1ec05980b10601 0xf1c27d81a2888f)) (q (w 0x111c0a887bd0fb6 0x1894014842108b6 0x1974345866f0d0a 0x12b4347801b0f72) (w 0x6e1ff813d0d06 0x4f635c863b0715 0xffe33986210715 0x154419783b106f5))))) (q (q (q (q (w 0x72a153c2a70252 0xa94304432f82ee 0xbc21bdc0d101ae 0x19c0834421843e) (w 0xa542a583bb0796 0x76c0ee80b305ba 0x19ac218833f04b2 0x1ae409e8001082a)) (q (w 0x1aa412cc67d0c76 0xf34184445588f2 0x7dc3de8309878e 0x11e429483750ce6) (w 0x11ee00d867708aa 0x774059829512f9 0xcfc4e5870503b6 0x18bc33281fd0ec2))) (q (q (w 0xc243ed42958d5a 0xc261f183750f7a 0xf940008421052a 0x11ec22a84790a52) (w 0x87c38944558036 0xe443b5447b859a 0x1054000445588aa 0x209ec13d094f)) (q (w 0x4f41f284bb8842 0xa9c196413d8036 0x272c09f83c703b6 0x15ac3dc84fb0ec2) (w 0x19dc10581f70cb6 0x19cc310867d0cf2 0x101422385a083ef 0xe740f2845b09f6)))) (q (q (q (w 0x71433584230fb6 0x71631d86c50d96 0x76c0ee801f013d 0x130c3e7845b09f6) (w 0x27743dc83750fb6 0x1b8c3338661041e 0x108c12a409f88be 0x210c05483c50042)) (q (w 0x27c0fe825b0486 0x7dc0e2829508be 0x1154294813d0566 0x154c0b440218036) (w 0x19940fe876104b6 0xcba04fc6ad0c5e 0x42618487039a 0x1741c8835f06c2))) (q (q (w 0x1ba4083813b027b 0x1a8c1bd87cf13ba 0x142435286710d52 0x8600d84550042) (w 0xf1c1e682670a2d 0x19dc22f84e10dde 0x19cc310867d0cfe 0x1b1c18486d282d3)) (q (w 0x268425d41c588f2 0x6c0b481c504b2 0x99a0fbc02108f2 0x1bbc330861d079a) (w 0xb7404f83f704b6 0x7dc270829b103e 0x6c0b481c504b2 0x17aa04fc4790042))))))) (q (q (q (q (q (q (w 0x98c134815713da 0x206416e865f03ba 0x138422f829b0632 0x1aa435186ab0496) (w 0x11e404f86710d3e 0x54204fc0210036 0x82420e41698aea 0xab422083c70706)) (q (w 0x272c09f835b0a2e 0x5a4101823904b6 0x191416484cb0116 0x19dc10584e10992) (w 0x188433e86790cfe 0x208438a408b8ce6 0xefa09fc7bd078a 0x210c0548385078a))) (q (q (w 0x7f412d8243099e 0x1f3c181813f0cda 0x1b1c36986cd0846 0x5a63d983ae827f) (w 0x1b2c3bb8097092a 0x25e35c863b0d8a 0x14c451e86330441 0x59404b84e10c8a)) (q (w 0x4fc14d8819060e 0x27c010801b0116 0x13ec1cc84a48117 0x1914164849b02ca) (w 0x206426482dd0fd2 0x1a8c35584e10536 0x19c4314869f0d52 0x27c04585090d4a)))) (q (q (q (w 0x12f2010c01b0042 0x1a0a045c209092e 0x6c344868f0612 0x181204bc02108f2) (w 0x19bc06880d7054a 0xf1c0d1865c813f 0x1f6c3dc80010842 0x1a14312806d0f7a)) (q (w 0x1a2422f808b0cde 0x1e0c345809f020e 0x1a3c04b86830d22 0xfb2045c01b0042) (w 0x14c41fa82750512 0x25e06884e10a5e 0x197422783031041 0x179c094897502c2))) (q (q (w 0xf341e883ab075e 0xe0c28b8515078a 0x13ac1fd83f70546 0x1a14312852f0a62) (w 0x1eba09fc4e10cde 0x105400980010796 0xd3c4ba865d05e2 0xf1c1e6849f0676)) (q (w 0x1a14312813f0fce 0x1bbc489845f0cde 0x22c270801b0d12 0x8434180210d1e) (w 0x22e3ee84508043 0x114209fc0210ce2 0x1b4c30a81a3881e 0x18220e2c0d701a2))))) (q (q (q (q (w 0x34404541f781e6 0xd0a101c0210117 0x34406b81f70042 0x7de068813f0406) (w 0x4340d880450141 0xe4c05b802f0e22 0x17641a1845102aa 0xdc41e2871502b2)) (q (w 0x1aac35e86c707ba 0x35c0e281f70c2e 0x344010801b027e 0x55405f82f0808b) (w 0x4fe05481548143 0x10c403381dd0895 0x2a41a18a2a82b3 0xea409241b1820a))) (q (q (w 0x6c0d841c5863e 0x28da0fbc0450042 0x1e427c8203878a 0x8400d867d0cee) (w 0xce421542098152 0xd0c0148459084e 0x18542fb840f00ea 0x2a433581e5015e)) (q (w 0x12240f1842680eb 0x3ec14987390672 0x24c4e5842b00e6 0xa40aa84f90f36) (w 0x82403a83430096 0x7dc08280a90042 0x15a03ac0450036 0x13e43cd842b019a)))) (q (q (q (w 0x185c2fc83430052 0x19fc33681e5015e 0x7dc08280a900ea 0x11602280210036) (w 0x1f6c1e283f5029d 0x4c18040758f7a 0x2049c2f102a2 0x284338407180e2)) (q (w 0x6c01080d10cfa 0x33600d80210362 0x168c204833d0745 0x9a416e40fb8c2a) (w 0x2fc07d80a10bd6 0x5541c984510176 0x35c068834302de 0x14c2050c29b0a52))) (q (q (w 0x28205dc439086e 0x11406680210036 0xcc44a880008143 0x3dc1818459043e) (w 0x21c43cd83c30c6a 0xd0c08280a902aa 0x286010801b0142 0x90c084808707ad)) (q (w 0x14a420980ef010f 0x26c054865b0c42 0xd0c0aa84510f3a 0x1e401080450036) (w 0x1e608280d10142 0x1f0c22c840d0c05 0xf1402b86710672 0x2a405784f90bca)))))) (q (q (q (q (q (w 0x6c014842b00f2 0x28432d80450042 0x2e405b85a280f3 0x273c068812f02aa) (w 0x79406489870856 0xa6c16e804b0052 0x1e414d82dd09d2 0x6c01080450142)) (q (w 0x24c223865c808b 0x1d203cc69102a2 0x24e02286830042 0x36c30281a300f1) (w 0x189406880d701ba 0xf7203cc66f0d0a 0x14a434284f9078a 0x1974065802e8137))) (q (q (w 0x26c3488151088e 0x41408380a900ce 0x19bc342862500f2 0x10ac01086890d1e) (w 0x1a0c00d80450126 0xd2425e4021808a 0xf82017c34f092e 0x8ac20240458562)) (q (w 0x77417040798b42 0xc6c403882e8127 0x26e2b682f5062a 0x267a049c2570125) (w 0x2f40a940a180d6 0x201c3c2889a816f 0xe2c00040b98536 0x2f631086730962)))) (q (q (q (w 0x11205fc3db0a4d 0xdd40eb89f5086a 0x2fa022c00100da 0x31c25140bf88de) (w 0x11625880448193 0xc02065c3890fc9 0x414035808905aa 0x13ec1e480ab0212)) (q (w 0x12bc1e786790416 0x5b431185e50072 0x188433982cd043e 0xdd420f83c5083a) (w 0xe601083ff0002 0x134168814b0395 0x39402883ef0202 0xba028c117009b))) (q (q (w 0xf3c36087f3061e 0x5b42f884af10b6 0xe740ee81db0002 0x5c41c587db078a) (w 0x1434356862f0f7a 0x42405484b8805f 0x136048804c8113 0x174c0d4805100ed)) (q (w 0xe1426f84c90846 0x12bc00683a90366 0xf1440480a513ee 0x22402e87dd0f7a) (w 0xb344df821b120a 0x11401c802f0292 0x3601080c3043e 0x2a41ba84570f79))))) (q (q (q (q (w 0x1fcc1d740518212 0x1b3442d83cf1032 0xf2203bc6330be6 0x18fc2fc81c900f6) (w 0x1dc21180b909f6 0x1ef41f183c502da 0x19c25787db06ea 0xbc006805100d6)) (q (w 0x3601080450072 0xe400683770001 0x1e64267400d808a 0x4240548871070a) (w 0x10ac21481c4805f 0x1f6c03a83c507ea 0x2dc01cc3430f7a 0x147a006c00d008a))) (q (q (w 0x1161a18373018e 0x132028c00d0801 0x38c4388471030e 0x241405482930532) (w 0x6a4082822f00a6 0x26fc1bd89450436 0x17435280c3059a 0x142401780610b9e)) (q (w 0x410f847b095e 0x19c4314869f0716 0x136006802100a2 0x7340bb84df0d6d) (w 0xa6c40c88e70a62 0x17402686ab0332 0x12bc3528509005e 0x18a41c58001043e)))) (q (q (q (w 0x14435186710d3e 0x26a2017c021001a 0x1a94258800100da 0x10b2026c671095a) (w 0x12bc21581990a8a 0x19c402286ab0536 0x144451800080a3 0x19c402286ab0536)) (q (w 0x84006802f009a 0xbe0438104801b 0x136358826b0d99 0xb7a028c8a90d8d) (w 0xde40834053868a 0x2030c0a102b2 0x105a035c4b10566 0x228c06e8069052e))) (q (q (w 0x1de049840307b2 0x1f1a035c00d00d5 0x2ac03d40878c86 0xc4c1a7807b887e) (w 0x83c27d845b010e 0x41ce84af0cce 0x15ec17e838b0fb6 0x1434330865b0c3a)) (q (w 0x10fc1d0864e8113 0x21c189834f065a 0x12bc33c820b09f6 0xf143ed8001073a) (w 0x18842b583ff0142 0x224294850d0ce6 0x246010800d00d6 0x2234226845d049d)))))))) (q (q (q (q (q (q (q (w 0x29608c811f0c5e 0x18403cc39d00f1 0xf8c3de87db02b2 0x14a4055c0a103ca) (w 0x18f41a98538816f 0x132c26784df070a 0x24405280b68187 0x84035800d0112)) (q (w 0x19b44d0847480d7 0x226006806b0cb6 0xf8c150863f0155 0x2e4026409188f2) (w 0xf8c1ba838b0156 0x18cc4c2863e8157 0x2aa05bc11b023e 0x2443de80b7078a))) (q (q (w 0x1ac04480bd0123 0x34405140898042 0xf540fc831304fa 0x1674130866704de) (w 0x18041fa81db0aee 0xfdc04d81650172 0x24b4132881906da 0xbf42c083750536)) (q (w 0x196c30e857b0cda 0x10fa04dc50d0cc2 0xfe2051c39d0336 0x1f6c05183130196) (w 0x15ac1b683c50126 0x143433986210cfe 0x24604d80910136 0x34010806b0112)))) (q (q (q (w 0x5d42ff879c8113 0x2a42298525071e 0xa41a184f9076e 0x1e7405785fe8137) (w 0x26c1ef80c50bca 0x56204dc04b0686 0x28407c80b707c6 0x26c1a880c90686)) (q (w 0x224006804b0052 0x464124409b8042 0x18c00040ab82c2 0x18c0b186a48173) (w 0x1e6c07b80570fbe 0x26441c28609077a 0x7f434f86290eaa 0xb3c1c28768817b))) (q (q (w 0x344304818701e6 0x403687af13ca 0x2a405e86ab0962 0x42a05ec67103fa) (w 0x2f408288a101b6 0x18a40fe800f0142 0x110c00486a90ce2 0x1f6c1ce8404801f)) (q (w 0xcdc1f181390f7a 0x3742c985a105d6 0x1ebc11589e506f2 0x110c23a806d0562) (w 0x31e05980b1017b 0x18843398375080d 0x1cc41540cb8f72 0x336181830b12a2))))) (q (q (q (q (w 0x3341e083c50ad5 0x1ebc06880cb0cfe 0x2c4258800100da 0x31c33e80a90166) (w 0xe24245400f801e 0x11d2063c3bd0782 0x3e00780cb9142 0x55406884b10ab5)) (q (w 0x3e06580a9001e 0x7f41ef808d0e3d 0x2f2046c6710bd6 0x139c00040bd8142) (w 0x172c1ef82cb0782 0x2340a480bd0bca 0x3c05480b1015e 0x36c0558244811b))) (q (q (w 0x32a055c1fd1262 0x23bc2f5408d811a 0x13e41e183df0606 0x1b405480af0686) (w 0x23400784b10002 0x12c4000806d0212 0x12c42688000801f 0x2a41ba83c10606)) (q (w 0x3c004865f0af6 0x15c063400f8196 0x250c4c2866c811b 0x1b1a05ec20f0cce) (w 0x4640a186ad0282 0x2f40fe8403134a 0x103c1ab40bd82fe 0x27942498601018f)))) (q (q (q (w 0x24332806d03ce 0x1b403c40cb82fe 0x225c22387bd0fb6 0x269406b80dd0232) (w 0x5fc06581fd0806 0x3c00580bd0a52 0xe3410b40798012 0xfba05ec4d70832)) (q (w 0x31e20780c71296 0x10ac00080790051 0xfc203cc00f0012 0xcc42678777070a) (w 0x239c3d2827904ee 0xa40688665041e 0x19b4007842b0016 0x264c17140cb8012))) (q (q (w 0x2403c806305d2 0x2433680cb020e 0x135426681f28197 0x14f41c2827909be) (w 0x103c16780f3018e 0x2406880d70c02 0xfd40e4841a818f 0xa4c01f853f016a)) (q (w 0x121c24983470106 0x19840f3828104fe 0x41c00a80090c3a 0x118c0a2403f820a) (w 0x132c12a80850452 0x38e054827d099e 0x9cc20884630941 0x5f4071808303f2)))))) (q (q (q (q (q (w 0x83c2bd803f0306 0x1874330800f0cca 0x41c00a80a90012 0x32c0638029020a) (w 0x1e4031800b0856 0x1c3a01fc009001e 0x1b1416583df006a 0x17c424a810f012e)) (q (w 0xd600786c70e86 0x133c265839b070d 0x166c01a8423012f 0x2a405980af06f2) (w 0xd605b81fd01b6 0x10f424c817d03cd 0xbbc05584230996 0x4244988245002e))) (q (q (w 0x3740da80b7006a 0x2401481fd01b6 0xfc03c800b0856 0x18ac3874017801e) (w 0x11ac19340358d8a 0x152c024803509c2 0x177c2f8829f021e 0x108c14986ad0d8e)) (q (w 0xd8c0018597012e 0x1d140cf811b0306 0x24014876d03fa 0xc041d787da8093) (w 0x2cc05780488157 0x5c08280a90162 0xfc03c800b0856 0x1bc403e4017801e)))) (q (q (q (w 0x1d0c167840f0b5e 0x7f42824049801e 0x12406880090052 0xd2024c00f0856) (w 0x235c4a340359222 0x462db8011021e 0x11ac446815f097d 0x183c14e854b04ba)) (q (w 0x11f42f880350022 0x165c04b84330846 0x46c0c183630006 0x7f43a28293033e) (w 0x4600480290eda 0x60c0018597012d 0x7f43a284230236 0xd608280b30162))) (q (q (w 0x2c405980af0021 0x5c02481050152 0x2c007842b007e 0x12bc008c07900c6) (w 0x164c19b88a6802f 0x2cc158822b06f2 0x228423c80dd0206 0x1ebc00b80010022)) (q (w 0x228201fc0170002 0x1263d780d1027e 0x73402b861903d5 0x18240bb88551126) (w 0x34406b89a50206 0x17c2e781b70022 0x17ac05483950d46 0x225c0fe8465015e))))) (q (q (q (q (w 0x1ebc00780090002 0x12400b8001007e 0x1f6a008c0170002 0x344036803f81aa) (w 0x197c00087af0002 0x4600b80090022 0x13341c383971385 0x5e40b28129044e)) (q (w 0x50c2888855111a 0x166c04b8433084a 0xac41bc82ef0b52 0x3740fe80b30206) (w 0x423c855501b6 0xd9c18a83b0802f 0xdd42b587db01be 0xc0408186710ce6))) (q (q (w 0x3b432d80b10166 0x15e31086790416 0x121c24081ff0341 0xfbc1c28331099e) (w 0x196c3ed83f507da 0x42400c820b0ce2 0x4433b86790012 0x82c0768057001e)) (q (w 0x4400780090cf2 0x19c404580d1036a 0xb2c2e540198022 0x2bc2f280578f56) (w 0x2432d8019020a 0x7d40bd40198022 0x424122806903fe 0x2bc38785e480bf)))) (q (q (q (w 0x118c33e81b900be 0x19cc24189dd08ba 0x2432d81430cf2 0xa2031c00f0cee) (w 0x18c004800f0856 0x6600880190002 0x1040ce82ef0429 0x2cc081851110aa)) (q (w 0x18843d780418162 0x3c00c84790cee 0x18e00880090cb6 0xe7402183010771) (w 0x15ac3ed88a70456 0x19dc31086730206 0x3c00c84790ce2 0x4432d80b10166))) (q (q (w 0x2bc2f280570012 0x400880090cb6 0x27bc083400f80c6 0x1b43b5401180ce) (w 0x3e00c800f0212 0x133c1c28927090d 0x10e0f480008033 0x202bc1930001)) (q (w 0xecc00040638386 0x1a60a6800080cf 0x203cc2510001 0x6d40f7407d9222) (w 0x31e16080008117 0x202cc1b500b1 0x1b8400040cb8242 0x36e0da85fc81ab))))))) (q (q (q (q (q (q (w 0x206ec48d0001 0x6d4191409d813a 0x3962ee800081c7 0x5a000c1470001) (w 0x3c0104017836a 0x148c4cc88dc81df 0xf40b940f38a4e 0x188433b88550dea)) (q (w 0x1ef41e280f281ef 0x3c337868303fa 0x10e421984ca81e7 0x16c4052855881f3) (w 0x69c1a586d901ee 0x117426184bf086e 0x75c2948239049e 0x228c04986f9044a))) (q (q (w 0x1dac23c804501e6 0x94c07b40a581de 0x4c40eb88a30126 0x3ce00786730cde) (w 0xe1422787850999 0x2a41e083bd0606 0x22433840f7848a 0xee207dc00f0cde)) (q (w 0x1f6c00883f7088e 0x1a24341869106da 0x11e400786250203 0x3ec0fe80f9014a) (w 0x9ac04486aa8207 0x11e400780f90206 0x40e07d81fd014a 0x3c13d80170f5d)))) (q (q (q (w 0x11e408180f3014a 0x50c1ef80f6802f 0x26843f886c70bf2 0x1d433840f383fa) (w 0x1a1408040f7802e 0x29423c800f0c4a 0x1d603a86aa8203 0x47414d80bb067d)) (q (w 0x59412981570476 0xa6c05d83071032 0x5c052847900ea 0x5c02480f70202) (w 0x75c25f4017895a 0xd3c18a882e80eb 0x4422340a58b26 0x19bc04d86708177))) (q (q (w 0x27c01a40f7801e 0x3c344868b0f06 0x14240614035802e 0xd404481e5030e) (w 0x5c07d81fd001e 0x2ec0b487da806b 0x1a0c348868b092a 0xcaa080c6250d12)) (q (w 0x18426783330732 0x1aac28482370a6a 0x2440f286290332 0x5c0fe80f90472) (w 0x3e401a810101de 0x3c00b80fb03fa 0x3e401a8101009a 0x5c00780fb03fa))))) (q (q (q (q (w 0x1b2c18486c0809b 0x12dc46940618d4a 0x1a2c3c185610426 0x2232048c2390d12) (w 0x26340a1821305b6 0x244337410183fa 0x2460268017001e 0x1d743d283610dd9)) (q (w 0x82c33c867f0286 0x24402680170cee 0x3cc2224103806a 0x13400b8239001e) (w 0x3ce08180350122 0x7f40bf810100a1 0x24401a810301e6 0x13623a8035809a))) (q (q (w 0x103c29e84df03f5 0x35c34882930c0a 0x4e40bf8403131a 0x1894342868b03fa) (w 0x5c026800f0cde 0x6e007801a80a3 0x144007806b0721 0xdf434b406b809a)) (q (w 0x1dbc03a8253055a 0x19fc24a86f91146 0x14422186210cf2 0x5c01a801b0a1a) (w 0x3c026806b04f6 0x268403b86cc8037 0x6c0fe80f9016e 0x14400b804d00d6)))) (q (q (q (w 0xd608d843a8037 0x13624a82ad0769 0x106405e822d0e0d 0x14600d80170472) (w 0x3bc02880f70855 0xe7c2774051802e 0x201a035c81d0836 0x11041be841f0636)) (q (w 0xaa43a685b900d6 0x19c4077850d0132 0x3c33786730c42 0x3c337801b0126) (w 0x5c33c80510cfe 0x1ae007809a80a3 0x1d6077801b0191 0x2ec1fb831b069d))) (q (q (w 0x1ef43ed878906da 0x1a2c342862500a2 0x5c03a86830d22 0x8e40144077801e) (w 0x1ac00b842b0036 0x14400d82b500ee 0x3bc286801700ea 0x894026401780ee)) (q (w 0x1974044865e8037 0x12a014c017001e 0x2a41a04017802e 0x13645087bd09a2) (w 0x3c028ca330d05 0x3c006406b8ed6 0x1aa03ac02900d6 0x3c03a8017001a)))))) (q (q (q (q (q (w 0x934176850080d7 0x27c08280a90a46 0x73c34483c50042 0x1ec1d74075801e) (w 0x1d434884950f66 0x107427d839d0022 0x73c3448783083e 0xdd434586850c4a)) (q (w 0x13400780210a1a 0xa4007868306ea 0xa4006806b01f6 0x131c01c4021801e) (w 0x1ac006842b0d06 0x73c0108017001e 0x8400b800f001a 0x3c00680508053))) (q (q (w 0x360148021002e 0x71c2c6400f84e2 0xaf405c88cb0086 0x11242364017801a) (w 0x34162851d081e 0xd8421783b08043 0x1ccc3dc80298fb6 0x1a0c3c180ad0c0a)) (q (w 0x1a3c32e86250d0a 0x124c3ee83a48087 0xb1c3ed404d83ce 0x1d844e587b900d7) (w 0x199436286ad0c1e 0xbfc1c280e1009a 0x5dc0264075917a 0x440ed8368809b)))) (q (q (q (w 0x1ab43b08093020a 0x13433286c50c5e 0x22d42368503043a 0x8403a80d1050a) (w 0x272a026c00d02ee 0x197c354806f0dd6 0x84021804d00eb 0x86294806102ee)) (q (w 0x82026c06b0ec1 0x15c0b5876b002e 0x15cc0c24021801a 0x63425e83b1034a) (w 0x443dc845f0fb6 0x1a241ba80430c0a 0x3c34786850d06 0x77413188f28087))) (q (q (w 0xa4c16f82dd1396 0x10dc24c853b096a 0x7c3da800d0926 0x117c4ee87cf0dc6) (w 0xd6447e406b8846 0x175c1fa806904be 0x3a43d587db0002 0x34141809d01a2)) (q (w 0x183c02689ca8003 0x1ac332862f0d5a 0x3446480010f72 0x184021828300ea) (w 0x8400688c90a52 0x2462000c76b002e 0x14bc24283f50662 0x108c36286c7092a))))) (q (q (q (q (w 0x39c4ff81f10032 0x239c3694017801a 0x1d4c44a40218d8a 0x199c36586cd11f2) (w 0x19b431f8028809b 0x239c24387cf086e 0xa63dc842303ce 0xa4030c92d0d8d)) (q (w 0x5c234802100d7 0x5e0bb800b0172 0x2774017823f0031 0x1a44363825b0846) (w 0x1102017c00f0cda 0x199434486ad0126 0xbc473836b147a 0x22f41c280e10f72))) (q (q (w 0x84035846901ce 0x79a010c00d009a 0x84017c6a30332 0x5dc02b8017009a) (w 0x217c0064017801a 0x20407683808043 0xb4c02e81070212 0x4ec00f81cd033a)) (q (w 0x117c4ee87cf1366 0x1ac030800f0846 0x2e40108469148a 0x1dac00080170016) (w 0x28f44e6820480bb 0x24c00885c680c3 0x91c33686ab0052 0x10c07c82ab055e)))) (q (q (q (w 0x39c0f8821d08d2 0xa4c147828b096a 0x3c026801700c2 0x24b42344029801a) (w 0x27435486d301ce 0x17400680170052 0x146a000c76b0002 0x3419482bd00fa)) (q (w 0xbe441c841e802f 0x27fc06a807d038e 0x340b580b90576 0x13cc08985f88053) (w 0xa14083864f05ce 0x121c19883ef01a2 0x1b1c3ed842307ea 0x10e00681770cda))) (q (q (w 0x136473892d0c1d 0x5c01481770086 0x1dac05c800b02d6 0x5a014c00d0002) (w 0x16d200bc00d0506 0xe1408286530776 0xcc41f783eb01a2 0x108c1fa839d090e)) (q (w 0x1b1c3de87db0022 0x134021c66d0c7e 0x19c26288bc809b 0x176006885d0522) (w 0x2bc27980230bf1 0x2c405540238cda 0x24b400a86010c16 0xdf441a860e80c3))))))))) (q (q (q (q (q (q (q (w 0xf424a80610f66 0x414011804d0236 0x5c02e80d1020e 0x2c05c80290042) (w 0x2e000850d0ed6 0x3200bc02f0d49 0xadc0064021841a 0xa615f800c8047)) (q (w 0x32017c1910019 0xd540064061832a 0x1ae075800c80cf 0x3203ac0e90019) (w 0xa1c006407781ce 0x1f6147800c80f7 0x32044c28d0019 0x3c0c440918522))) (q (q (w 0x26e108800c8133 0x3204ec16b0019 0xaf4006405780ae 0x2ae15c800c813f) (w 0x32056c2850019 0xfa400640b78b22 0x13e027800c8177 0xe0205ec7ff0019)) (q (w 0x232c00640c9801e 0x35e467800c81ab 0x32070c8c90019 0x119c00640e7826a) (w 0x37e00780de81d3 0x32063c0c70019 0x32c00640eb9232 0x3be0cb800c8197)))) (q (q (q (w 0x32079c7eb0019 0x124400640db81b6 0x37606e800c81ef 0x3207dc51d0019) (w 0x63c0064101840e 0x42e26e800c8207 0x32013c0270019 0x1cc4006410f8506)) (q (w 0x1fe03f800c8233 0x3208ec85d0019 0x39400640e381c6 0xae015800c81cb) (w 0x3208fc7670019 0x3c020400d8586 0x45c4ab89d4801f 0x18c01880a700b6))) (q (q (w 0x2dc12f815b01f6 0xb41c48071013a 0xb602b80f70246 0x28c07583050639) (w 0x1b3441a836d0c22 0xfd40a485d3005a 0x1ef43ed8375078a 0x18cc36086b10126)) (q (w 0x1dac34586670d4a 0x10600580010a1a 0x1cc29b80c50f21 0x16e1f780890816) (w 0x2a420583e7026d 0x34405681050a7e 0x35c08f821900b6 0x124c19880d702b6))))) (q (q (q (q (w 0x108c02dc1e7090e 0xb42e8406382ee 0xf141fa805303be 0x18bc3de87db06ea) (w 0x2c28680630d12 0x2e0008041013a 0x2c351850900b5 0x2740bb80010ed6)) (q (w 0xfd4075400b8082 0x125424287db0662 0x5c016c04d0086 0x14343b580410016) (w 0x292005c1770002 0xe741fe80b10602 0xdd40508011020a 0x17406887bd0fb6))) (q (q (w 0x1a9431986b10c22 0x30a00bc0e10cce 0xd841fa88d5047e 0x41c21184870fb6) (w 0x10602e80d1020a 0x17c40348473128d 0x2bc020857d0402 0x41403a806b021e)) (q (w 0x21a020c05d01a2 0x83c30f83c1061a 0x1d403580410af6 0x17406881050152) (w 0x12640ce87ca8083 0x21410784ce8087 0x322026c0b10106 0x10401ec03d0086)))) (q (q (q (w 0x1340838015002e 0x5e02e80d1020a 0x11c1ef82fb010d 0x10632f85090e26) (w 0x1d403580d1002e 0x24b4308401780ba 0xf401640438d9a 0x5c28680410086)) (q (w 0x5403a806b00ee 0x344082804d020e 0x1dac000800b00ba 0x7cc03d85208003) (w 0x1dac215800100ae 0xf4c01981268017 0x1ba00ac343006e 0x11426f80390172))) (q (q (w 0x1dac2158037085a 0xeb41d440178002 0x10b41a180150a16 0xc84067401587a6) (w 0x31402a80f5076e 0x14060823303c2 0x14840aa84510f3a 0x11a002c34300fa)) (q (w 0x10a423083c50f7a 0x14068806b00ce 0xdc0f980150316 0x43b5842b0096) (w 0x80a000c0170016 0x2a405a83c104d2 0x41c084808101da 0x4ec00f8303027a)))))) (q (q (q (q (q (w 0x1a0c28489dd0f9e 0x1a8c31486a50dd2 0x2411c84a70d52 0x1404d81f2800b) (w 0x163b580010856 0x22aa005c56f0201 0x31c0ad893b046a 0x27401580e500ea)) (q (w 0x5600080050016 0x37403a807913ed 0x5e00080150122 0x39c00684b30201) (w 0x1ac065400d8016 0x5c0818015001a 0xb4a006c001000a 0x4ac0d784ab004e))) (q (q (w 0x3a425480dd05ae 0x3404d80bb098e 0x14005801501de 0x4004876b0856) (w 0x1994473866c8003 0x2e26982e4800b 0x2002c0050ccd 0x1b4192400188ea)) (q (w 0x2540038870801b 0x46410c8007898a 0xbdc012835c802b 0x3cc018875707de) (w 0x123c03082190246 0x5400685e103da 0xbc0ad800102ee 0x439f848f023e)))) (q (q (q (w 0x106c04785ea802f 0xfd429183c50af6 0x123c1f983ef074e 0xbc0ad800d0bc2) (w 0x5c00a81770002 0x242006c0010e7e 0x1e006810b000e 0x415985c10001)) (q (w 0x6ac0d6846c801b 0x5e0eb8976802b 0x7e0bb80070019 0x1974007c00f020d) (w 0xacc450806d0d12 0x3623c800d0236 0x1b4007c00f0211 0x4003800c804b))) (q (q (w 0x1974111868a801b 0x1f2013c6890d1e 0x3401388a30526 0x3600f80070002) (w 0x1a2431284790049 0x4003865d003f 0x179c1ef83c0804b 0x6e402f80a9015e)) (q (w 0x15840ae84630606 0x1a140a180250d16 0x3400386890cba 0x5dc03e40078002) (w 0x41598006801b 0x961c5865c800f 0x25a015c5630131 0x5ec18081f50b36))))) (q (q (q (q (w 0x60402f804d0166 0x1e0c0a188e708c6 0x1a14348868b0ac2 0x1b1a016c6890c4a) (w 0x90200dc6c10036 0x5ea017c1f504a6 0x2cc0e988c3086a 0x42442a800f009a)) (q (w 0x3a017c11b005e 0x222007c06d0562 0x7344bb40318156 0xf22019c17701aa) (w 0x193c3e1834d0742 0x7342f886a30c1e 0x1fc17281130222 0x18bc36386990ba2))) (q (q (w 0x4c07c8023001e 0x7c401081250066 0x474044817700c2 0x11e400080070046) (w 0x5dc00b801e801f 0x3c0008007023a 0x4e015854a801f 0x127424f812d04d9)) (q (w 0x1bbc0b38397062e 0x15e422f87551226 0x148c330861d0cd6 0x7c411880330cda) (w 0x8c08e808902ee 0x942bd821d05b2 0x3c30e86610cca 0x2812007c001000e)))) (q (q (q (w 0x5e09980e30462 0xb940e6806d10a9 0x7641e4401f8046 0xd34384803b01a6) (w 0x1a8c307864f0f86 0x18bc35686c70be2 0x22c0898111003e 0x5c03f82e5039a)) (q (w 0xacc013401f8046 0xb2010c0290e0e 0x280421a811b0716 0x9c0328012804f) (w 0x1d3c017837f033e 0x228c37c803504ae 0x840a1802d03ae 0x1c1c3624013843a))) (q (q (w 0x1be412d82930036 0x18bc34481d71146 0x12009c01f0026 0x940118017001a) (w 0x3c009861d0cc2 0xb92002c0070002 0x152400240078046 0x1b400040058002)) (q (w 0x7d423f8096801b 0x754341817b114e 0x60400185970d0a 0x2cc00082b10162) (w 0x6fc0de81d70212 0xfc34140038002 0x8f437c810701a2 0xe00081090006))))))) (q (q (q (q (w 0xc35883d90d15 0x3f2001c0010562 0x46400a84c5017e 0xc04f8017017a) (w 0xe000810701a2 0xa007c0d90379 0xf02001c005001a 0x2a40688001019a)) (q (w 0x15ec00081090f5e 0x40368003000a 0x12001c005095a 0xdd4341400d895a) (w 0xf7c1e0830309a2 0x3a009c0010bce 0xc40ad400f83ae 0x6ec0e680070016))) (q (q (w 0x11dc06d804f02ee 0x41c068800f0026 0x3408480a9015e 0x1b400080050006) (w 0xcd41b240078002 0x138c2a882f306de 0x8fc00c84cd09ca 0x6ec0df81d503a2)) (q (w 0x13c3ce8177070a 0x415880db011a 0x1b4c2fc86910152 0x2bc05886cd0d7a) (w 0x16403e400b8166 0x3c408a810d01fe 0xc441b5829307ea 0x1a3c34585e70382)))) (q (q (q (w 0x4406f400f81a2 0x1d543544011925a 0x5dc1c281bf047e 0x36c046804f0f3a) (w 0x2bc2f580a90002 0x2cc05882b10022 0x408380d10212 0x2bc159800b001e)) (q (w 0x408380d10212 0xc002800700da 0x1342002c001001a 0x41c0408011003a) (w 0x430e83751142 0x4036866d0cbe 0x142001c003000a 0xc000800913d2))) (w 0xc02480008007 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h95 h97 h103 h107 h109 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2524254 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1254,Z2348,Z3944⟩,⟨(R u1 Z417 1),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4065⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3004,Z722⟩,⟨Z1039,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3633,Z1039⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1293 18),Z2488,Z3985⟩,⟨Z497,Z1508,Z2778,(R Z4134 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3749,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u98 (R u82 Z2587 82) 98),Z4016⟩,⟨(R Z559 u79 79),Z1534,(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4153⟩,⟨Z934,Z1905,(R Z3228 u125 125),Z934⟩,⟨Z1156,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3895,Z1156⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1406,(R u56 Z2653 56),Z4042⟩,⟨(R u109 Z651 109),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2966,(R u109 Z651 109)⟩,⟨(R u18 Z972 18),(R u39 Z1971 39),Z3496,(R u18 Z972 18)⟩,⟨Z1210,Z2265,Z3922,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1264,(R u109 Z2362 109),(R Z3952 u112 112)⟩,⟨(R u1 Z424 1),(R Z1494 u95 95),Z2732,Z4073⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z1770 u43 43),Z3016,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1048,(R u109 (R u107 Z2091 107) 109),Z3644,Z1048⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1306 18),Z2525,(R Z3999 u112 112)⟩,⟨Z512,Z1513,(R Z2800 u120 120),(R Z4139 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z3177,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3774,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1388 u92 92) u95 95),Z2610,Z4020⟩,⟨(R Z612 u92 92),Z1539,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4159⟩,⟨Z941,(R u34 Z1916 34),Z3321,Z941⟩,⟨(R u119 Z1171 119),Z2236,Z3901,(R u119 Z1171 119)⟩⟩,⟨⟨(R u15 Z317 15),Z1413,(R u56 Z2664 56),Z4047⟩,⟨(R u109 Z663 109),(R (R Z1656 u95 95) u128 128),Z2972,(R u109 Z663 109)⟩,⟨(R u18 Z985 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3506,(R u18 Z985 18)⟩,⟨Z1216,(R u109 Z2311 109),Z3926,Z1216⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1274,Z2374,Z3956⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z4078⟩,⟨Z817,(R (R Z1795 u97 97) u103 103),Z3087,Z817⟩,⟨Z1058,(R u109 (R u107 Z2103 107) 109),Z3665,Z1058⟩⟩,⟨⟨Z173,(R u82 Z1323 82),Z2541,Z4006⟩,⟨(R u15 Z524 15),Z1519,(R u127 (R u119 Z2850 119) 127),Z4143⟩,⟨(R u82 Z909 82),Z1852,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z909 82)⟩,⟨(R u82 Z1115 82),(R u98 Z2163 98),Z3813,(R u82 Z1115 82)⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4028⟩,⟨Z618,Z1545,Z2946,Z4166⟩,⟨Z952,(R u98 Z1936 98),Z3328,Z952⟩,⟨(R u56 Z1186 56),Z2242,Z3912,(R u56 Z1186 56)⟩⟩,⟨⟨Z332,Z1447,Z2682,(R Z4056 u112 112)⟩,⟨Z681,(R u34 (R u1 Z1668 1) 34),Z2990,Z681⟩,⟨(R u82 Z1009 82),(R u39 Z2016 39),Z3524,(R u82 Z1009 82)⟩,⟨Z1235,(R (R u109 Z2327 109) u125 125),Z3934,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1285,(R (R (R Z2457 u16 16) u47 47) u176 176),Z3981⟩,⟨(R u65 Z449 65),Z1503,(R u56 Z2757 56),Z4093⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1072,(R u34 Z2122 34),Z3704,Z1072⟩⟩,⟨⟨Z194,Z1341,(R u34 (R u18 Z2561 18) 34),Z4012⟩,⟨(R u107 Z547 107),Z1528,(R u56 Z2875 56),Z4149⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1886 109),(R (R Z3224 u125 125) u128 128),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u107 Z2211 107),Z3849,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z287,Z1400,(R u119 Z2633 119),Z4033⟩,⟨Z624,Z1606,(R (R Z2960 u123 123) u125 125),Z624⟩,⟨Z966,(R u98 Z1944 98),Z3489,Z966⟩,⟨(R u56 Z1192 56),(R u107 Z2253 107),Z3917,(R u56 Z1192 56)⟩⟩,⟨⟨Z401,Z1464,Z2700,Z4060⟩,⟨Z716,(R u98 Z1736 98),Z2995,Z716⟩,⟨Z1025,(R u56 (R u39 Z2021 39) 56),Z3602,Z1025⟩,⟨Z1242,Z2342,Z3939,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1256,(R Z2351 u45 45),Z3945⟩,⟨(R u1 Z420 1),Z1479,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4070 u112 112)⟩,⟨(R u15 Z735 15),Z1746,Z3010,(R u15 Z735 15)⟩,⟨Z1043,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3635,Z1043⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1297 18),Z2499,Z3986⟩,⟨Z498,Z1509,Z2787,(R Z4135 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3756,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2594,Z4017⟩,⟨Z575,Z1535,(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4155⟩,⟨Z935,(R u34 Z1906 34),Z3317,Z935⟩,⟨(R u119 Z1159 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3896,(R u119 Z1159 119)⟩⟩,⟨⟨(R u39 Z310 39),Z1407,(R u56 Z2654 56),Z4043⟩,⟨Z652,(R (R Z1653 u92 92) u95 95),Z2968,Z652⟩,⟨(R u18 Z974 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3498,(R u18 Z974 18)⟩,⟨Z1211,Z2269,Z3923,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,(R u109 Z2363 109),Z3953⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),(R u119 Z2738 119),Z4074⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u107 Z1780 107),Z3017,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1051,(R u107 Z2093 107),Z3649,Z1051⟩⟩,⟨⟨(R u65 Z128 65),(R Z1311 u154 154),(R Z2537 u97 97),(R Z4000 u112 112)⟩,⟨(R u15 Z513 15),Z1514,(R Z2802 u120 120),(R Z4140 u112 112)⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),Z3194,(R u82 Z902 82)⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3799,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4025 u112 112)⟩,⟨(R Z615 u92 92),Z1540,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4160⟩,⟨Z948,(R u34 Z1917 34),Z3323,Z948⟩,⟨(R Z1176 u95 95),Z2239,Z3902,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1414,(R u56 Z2665 56),Z4048⟩,⟨(R u109 Z664 109),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2978,(R u109 Z664 109)⟩,⟨(R u82 Z997 82),Z2011,Z3517,(R u82 Z997 82)⟩,⟨Z1222,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3931 u112 112),Z1222⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R Z2381 u112 112),Z3958⟩,⟨(R u65 Z443 65),Z1500,Z2753,(R Z4085 u112 112)⟩,⟨Z820,Z1799,Z3091,Z820⟩,⟨Z1063,(R u107 Z2106 107),Z3670,Z1063⟩⟩,⟨⟨Z184,(R u82 Z1331 82),(R u34 (R u18 Z2551 18) 34),Z4007⟩,⟨(R u15 Z529 15),Z1521,(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4144⟩,⟨(R u82 Z910 82),(R u39 Z1855 39),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),Z2166,Z3823,(R u82 Z1120 82)⟩⟩,⟨⟨Z276,Z1395,Z2623,Z4029⟩,⟨(R u15 Z619 15),Z1546,Z2947,Z4167⟩,⟨Z960,(R u98 Z1937 98),Z3424,Z960⟩,⟨Z1187,Z2243,Z3913,Z1187⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1452,Z2683,Z4057⟩,⟨Z700,(R u34 (R u1 Z1669 1) 34),Z2991,Z700⟩,⟨(R u82 Z1012 82),(R u56 (R u39 Z2017 39) 56),Z3525,(R u82 Z1012 82)⟩,⟨Z1236,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3935,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1286,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3982⟩,⟨(R u65 Z450 65),Z1504,Z2762,Z4097⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1074,(R u34 Z2125 34),Z3706,Z1074⟩⟩,⟨⟨(R u1 Z205 1),Z1344,(R u98 (R u82 Z2577 82) 98),Z4013⟩,⟨(R u107 Z548 107),Z1529,(R u56 Z2878 56),Z4150⟩,⟨Z917,(R u109 Z1887 109),(R (R Z3225 u125 125) u128 128),Z917⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3854,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1401,(R Z2644 u123 123),Z4034⟩,⟨(R u15 Z630 15),Z1617,(R (R Z2961 u123 123) u125 125),(R u15 Z630 15)⟩,⟨Z969,(R u98 Z1948 98),Z3491,Z969⟩,⟨(R u56 Z1197 56),(R u107 Z2257 107),Z3918,(R u56 Z1197 56)⟩⟩,⟨⟨Z402,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2706,Z4062⟩,⟨Z718,(R u98 Z1737 98),Z2997,Z718⟩,⟨Z1027,(R u56 Z2025 56),Z3604,Z1027⟩,⟨Z1247,Z2343,Z3941,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1259,(R Z2354 u45 45),Z3946⟩,⟨(R u1 Z421 1),Z1481,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4071⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1752 39),Z3013,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1044,Z2064,Z3639,Z1044⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1299 18),Z2511,Z3987⟩,⟨(R Z509 u66 66),Z1510,Z2788,(R Z4136 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R (R Z3121 u92 92) u123 123),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),Z3765,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2597,Z4018⟩,⟨Z593,Z1536,Z2912,Z4156⟩,⟨Z938,(R u34 Z1910 34),Z3318,Z938⟩,⟨(R u119 Z1162 119),Z2223,Z3899,(R u119 Z1162 119)⟩⟩,⟨⟨(R u15 Z314 15),Z1410,Z2655,Z4044⟩,⟨(R u109 Z653 109),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2969,(R u109 Z653 109)⟩,⟨(R u18 Z981 18),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3500,(R u18 Z981 18)⟩,⟨Z1213,(R Z2275 u112 112),Z3924,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1267,(R u109 Z2364 109),Z3954⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R u119 Z2739 119),Z4076⟩,⟨Z814,(R u107 Z1781 107),Z3071,Z814⟩,⟨Z1052,(R u109 Z2096 109),Z3661,Z1052⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),(R Z2538 u97 97),Z4002⟩,⟨(R u15 Z517 15),Z1515,(R u127 (R u119 Z2843 119) 127),Z4141⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z3197,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3800,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4026⟩,⟨(R Z616 u92 92),Z1541,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4161⟩,⟨Z949,(R u34 Z1922 34),Z3325,Z949⟩,⟨Z1182,Z2240,Z3903,Z1182⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1415,Z2671,Z4049⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1663 1) 34),Z2981,(R Z665 u79 79)⟩,⟨(R u82 Z1000 82),(R u39 Z2013 39),Z3519,(R u82 Z1000 82)⟩,⟨Z1225,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3932,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1280,Z2446,Z3959⟩,⟨(R u65 Z446 65),Z1501,(R u56 Z2755 56),Z4088⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1801 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z825 u79 79) u112 112)⟩,⟨Z1069,(R u109 Z2109 109),Z3697,Z1069⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z4008⟩,⟨(R Z536 u43 43),Z1525,(R u56 Z2871 56),Z4147⟩,⟨(R u82 Z912 82),(R u39 Z1868 39),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 Z912 82)⟩,⟨Z1129,(R u107 Z2200 107),Z3842,Z1129⟩⟩,⟨⟨Z281,Z1398,Z2630,Z4031⟩,⟨(R u15 Z620 15),Z1551,Z2948,(R u15 Z620 15)⟩,⟨Z961,(R u98 Z1938 98),Z3445,Z961⟩,⟨(R u56 Z1189 56),(R Z2247 u43 43),Z3915,(R u56 Z1189 56)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1453,Z2693,Z4058⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),Z2992,Z713⟩,⟨(R Z1021 u92 92),(R u56 (R u39 Z2019 39) 56),Z3561,(R Z1021 u92 92)⟩,⟨Z1239,Z2329,Z3937,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1288,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3983⟩,⟨(R u65 Z452 65),Z1506,(R u56 Z2767 56),Z4099⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3111,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3726,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1349,(R u98 (R u82 Z2583 82) 98),Z4014⟩,⟨(R u107 Z554 107),Z1530,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4151⟩,⟨Z922,(R u109 Z1898 109),(R (R Z3226 u125 125) u128 128),Z922⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3866,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z300,Z1403,Z2647,Z4035⟩,⟨(R u15 Z632 15),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2964 u123 123) u125 125),(R u15 Z632 15)⟩,⟨Z970,(R u98 Z1949 98),Z3493,Z970⟩,⟨(R u56 Z1200 56),(R u107 Z2258 107),Z3920,(R u56 Z1200 56)⟩⟩,⟨⟨Z403,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2707,Z4063⟩,⟨Z719,(R u98 Z1739 98),Z2998,Z719⟩,⟨Z1032,(R u56 Z2028 56),Z3613,Z1032⟩,⟨Z1248,Z2344,Z3942,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1262,(R u109 Z2361 109),Z3947⟩,⟨(R u1 Z423 1),Z1490,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4072⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1765 39),Z3015,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1046,(R (R Z2086 u43 43) u45 45),Z3641,Z1046⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1303 18),Z2512,Z3988⟩,⟨(R Z510 u66 66),Z1512,Z2799,(R Z4138 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3773,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1381,Z2598,Z4019⟩,⟨Z595,Z1538,Z2921,Z4157⟩,⟨Z940,(R u34 Z1911 34),Z3319,Z940⟩,⟨(R u119 Z1168 119),Z2235,Z3900,(R u119 Z1168 119)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1412,Z2656,Z4045⟩,⟨(R u109 Z654 109),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2971,(R u109 Z654 109)⟩,⟨(R u18 Z983 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3505,(R u18 Z983 18)⟩,⟨Z1214,(R u109 Z2309 109),Z3925,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1273,(R u109 Z2365 109),Z3955⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),(R u119 Z2742 119),Z4077⟩,⟨Z815,(R u107 Z1792 107),Z3085,Z815⟩,⟨Z1057,(R u109 (R u107 Z2102 107) 109),Z3663,Z1057⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1322 82),(R Z2539 u97 97),Z4005⟩,⟨(R u15 Z518 15),Z1516,(R u127 (R u119 Z2847 119) 127),Z4142⟩,⟨(R u82 Z907 82),Z1850,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),(R u98 Z2161 98),Z3810,(R u82 Z1113 82)⟩⟩,⟨⟨Z244,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4027⟩,⟨(R Z617 u92 92),Z1542,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4165⟩,⟨Z951,(R u98 Z1932 98),Z3327,Z951⟩,⟨Z1185,Z2241,(R Z3909 u112 112),Z1185⟩⟩,⟨⟨Z329,Z1418,Z2681,Z4050⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2989,Z671⟩,⟨(R u82 Z1008 82),(R u56 (R u39 Z2014 39) 56),Z3521,(R u82 Z1008 82)⟩,⟨(R Z1231 u120 120),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3933,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1282,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3960⟩,⟨(R u65 Z447 65),Z1502,(R u56 Z2756 56),Z4091⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1810 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z826 u79 79) u112 112)⟩,⟨Z1071,(R u34 Z2119 34),Z3703,Z1071⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),Z4011⟩,⟨(R u107 Z542 107),Z1527,(R u56 Z2872 56),Z4148⟩,⟨(R u82 Z914 82),(R Z1877 u45 45),Z3222,(R u82 Z914 82)⟩,⟨Z1130,(R u107 Z2205 107),Z3848,Z1130⟩⟩,⟨⟨Z282,Z1399,(R u119 Z2632 119),Z4032⟩,⟨(R u15 Z621 15),Z1552,(R (R Z2959 u123 123) u125 125),(R u15 Z621 15)⟩,⟨Z963,(R u98 Z1942 98),Z3488,Z963⟩,⟨(R u56 Z1191 56),(R u107 Z2252 107),Z3916,(R u56 Z1191 56)⟩⟩,⟨⟨Z400,Z1455,(R Z2696 u120 120),Z4059⟩,⟨Z714,(R u98 Z1735 98),Z2994,Z714⟩,⟨Z1023,(R u39 Z2020 39),Z3582,Z1023⟩,⟨Z1241,Z2341,Z3938,Z1241⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1290 18),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3984⟩,⟨Z469,Z1507,(R u56 Z2768 56),(R Z4133 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3745,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1355,(R u98 (R u82 Z2586 82) 98),Z4015⟩,⟨(R u107 Z558 107),Z1533,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4152⟩,⟨Z926,(R (R Z1901 u97 97) u103 103),(R (R Z3227 u125 125) u128 128),Z926⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R u107 Z2220 107) u123 123),Z3868,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z308 15),Z1404,(R u56 Z2652 56),(R Z4041 u112 112)⟩,⟨(R Z643 u45 45),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2965,(R Z643 u45 45)⟩,⟨(R u18 Z971 18),(R u39 Z1965 39),Z3495,(R u18 Z971 18)⟩,⟨(R u56 Z1202 56),(R u107 Z2259 107),Z3921,(R u56 Z1202 56)⟩⟩,⟨⟨Z404,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2719,Z4064⟩,⟨Z721,(R u98 Z1742 98),Z3003,Z721⟩,⟨Z1038,(R u56 Z2031 56),Z3632,Z1038⟩,⟨Z1251,Z2345,Z3943,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
