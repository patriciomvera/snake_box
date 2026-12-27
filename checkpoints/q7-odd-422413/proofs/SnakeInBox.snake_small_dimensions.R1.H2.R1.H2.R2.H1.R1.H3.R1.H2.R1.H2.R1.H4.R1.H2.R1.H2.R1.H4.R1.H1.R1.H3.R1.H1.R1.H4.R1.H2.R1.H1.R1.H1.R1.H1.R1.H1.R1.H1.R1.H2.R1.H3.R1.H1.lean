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
private def s2568861 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023605) (lf 3326245) (lf 141838208024582)) (node (lf 118207768879251) (lf 12027736550504451858438) (lf 138550679928886) (lf 118207768879251)) (node (lf 11879653513) (lf 14899822746) (lf 11879653513) (lf 11879653513)) (node (lf 35737416622121) (lf 16040943847) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13355901063) (lf 35738222026805) (lf 3162451) (lf 13355901063)) (node (lf 10537361547) (lf 7181262859) (lf 136355146301546) (lf 10537361547)) (node (lf 129204361732267) (lf 16242262243) (lf 129204361732267) (lf 129204361732267)) (node (lf 106114751733905) (lf 134706483585203) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 7453250302387237781643) (lf 139101174472891) (lf 102264245534736) (lf 7453250302387237781643)) (node (lf 106113677893777) (lf 185823237136402) (lf 106113677893777) (lf 106113677893777)) (node (lf 7315365933) (lf 66527500754985) (lf 7315365933) (lf 7315365933)) (node (lf 102816619585683) (lf 134706483601589) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 5570224147) (lf 4362567736) (lf 136349911810076) (lf 5570224147)) (node (lf 127005338443943) (lf 118211661586583) (lf 127005338443943) (lf 127005338443943)) (node (lf 26391433494542) (lf 131407411765419) (lf 26391433494542) (lf 26391433494542)) (node (lf 1499191) (lf 16980541676) (lf 1499191) (lf 1499191)))) (node (node (node (lf 9799024774) (lf 32989308665898) (lf 3326251) (lf 9799024774)) (node (lf 118209782145171) (lf 117661167575174) (lf 136351925076026) (lf 118209782145171)) (node (lf 1400875) (lf 630813) (lf 1400875) (lf 1400875)) (node (lf 35737416605713) (lf 7315726385) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 22541129293831) (lf 33539064504349) (lf 3309923) (lf 22541129293831)) (node (lf 837755303000948874) (lf 15772246155) (lf 138555109113976) (lf 837755303000948874)) (node (lf 102816082649227) (lf 57181517660198) (lf 102816082649227) (lf 102816082649227)) (node (lf 32439284441139) (lf 2007157) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1140973575) (lf 139100906021037) (lf 85772107743256) (lf 1140973575)) (node (lf 1417385) (lf 16309215443) (lf 1417385) (lf 1417385)) (node (lf 15906218155) (lf 136904835915945) (lf 15906218155) (lf 15906218155)) (node (lf 837769598330101906) (lf 1117027414004367540) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 12013723795) (lf 12953551024) (lf 1523770) (lf 12013723795)) (node (lf 127005875364007) (lf 999917328870719638) (lf 127005875364007) (lf 127005875364007)) (node (lf 131403519221931) (lf 1071985919098699946) (lf 131403519221931) (lf 131403519221931)) (node (lf 100617327796375) (lf 1958111) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2617368583) (lf 103916399648923) (lf 3227973) (lf 2617368583)) (node (lf 3825410071) (lf 7047028807) (lf 138551351017536) (lf 3825410071)) (node (lf 32438747488267) (lf 1859683) (lf 32438747488267) (lf 32438747488267)) (node (lf 3288670225) (lf 852016) (lf 3288670225) (lf 3288670225))) (node (node (lf 5033517067) (lf 68723570860061) (lf 3285391) (lf 5033517067)) (node (lf 4093878285) (lf 15906480331) (lf 4093878285) (lf 4093878285)) (node (lf 837765199746654346) (lf 1071984270166999238) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 63225878470707) (lf 68727597867061) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 96216999387275) (lf 106115557073053) (lf 128653061865496) (lf 96216999387275)) (node (lf 1368103) (lf 1089988771796639890) (lf 1368103) (lf 1368103)) (node (lf 15906349229) (lf 1925227) (lf 15906349229) (lf 15906349229)) (node (lf 4094074931) (lf 8121131113) (lf 4094074931) (lf 4094074931))) (node (node (lf 14161436819) (lf 21743894600) (lf 1917034) (lf 14161436819)) (node (lf 1035923583082487942) (lf 991305) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 792729753094504590) (lf 68726792478765) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100617260679318) (lf 3293443) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 10134610055) (lf 103366643826842) (lf 3211591) (lf 10134610055)) (node (lf 1269787) (lf 13490512009) (lf 128658296356966) (lf 1269787)) (node (lf 10994736874783114616842) (lf 194621209395299) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 106114751783081) (lf 63779392733234) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13624270987) (lf 68723839311901) (lf 3252619) (lf 13624270987)) (node (lf 846763051944411276) (lf 606222) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009387) (lf 1908841) (lf 4094009387) (lf 4094009387)) (node (lf 100617462112403) (lf 136905641320661) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 9346788458504) (lf 139100905906333) (lf 100066027552796) (lf 9346788458504)) (node (lf 56628540203047) (lf 1761367) (lf 56628540203047) (lf 56628540203047)) (node (lf 26941189316623) (lf 59380809154602) (lf 26941189316623) (lf 26941189316623)) (node (lf 12685058227) (lf 2040052) (lf 12685058227) (lf 12685058227))) (node (node (lf 1237015) (lf 14228750536) (lf 117659958689846) (lf 1237015)) (node (lf 7046897705) (lf 14966939803) (lf 7046897705) (lf 7046897705)) (node (lf 1071952929991475342) (lf 139104127639757) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66524816023607) (lf 3195173) (lf 66524816023607) (lf 66524816023607))))) (node (node (node (node (lf 1138823) (lf 35737953443865) (lf 3211559) (lf 1138823)) (node (lf 100615582834823) (lf 127007083520135) (lf 105565599039546) (lf 100615582834823)) (node (lf 15637815465) (lf 14094516378) (lf 15637815465) (lf 15637815465)) (node (lf 3288719401) (lf 16040943791) (lf 3288719401) (lf 3288719401))) (node (node (lf 13356032135) (lf 35738222026797) (lf 3211609) (lf 13356032135)) (node (lf 12550643867) (lf 1486246156249423882) (lf 138554169589866) (lf 12550643867)) (node (lf 102815948431499) (lf 1892455) (lf 102815948431499) (lf 102815948431499)) (node (lf 797232803100295312) (lf 134156727894226) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 128652524994576) (lf 95118293082253)) (node (lf 106113677861009) (lf 14430150867) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879686315) (lf 8121032745) (lf 11879686315) (lf 11879686315)) (node (lf 133603213631667) (lf 139104933028021) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 5570453523) (lf 4362567728) (lf 138548935098396) (lf 5570453523)) (node (lf 100616656707719) (lf 122060220809414) (lf 100616656707719) (lf 100616656707719)) (node (lf 25841342136334) (lf 1071986469458690250) (lf 25841342136334) (lf 25841342136334)) (node (lf 30790016974886) (lf 139104597409980) (lf 30790016974886) (lf 30790016974886)))) (node (node (node (lf 1543577607) (lf 32989308665882) (lf 3350935) (lf 1543577607)) (node (lf 118209782145159) (lf 126457260597382) (lf 126456722931776) (lf 118209782145159)) (node (lf 32438747504683) (lf 1024029) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362477613) (lf 884840) (lf 4362477613) (lf 4362477613))) (node (node (lf 2885804043) (lf 68723570860085) (lf 3342691) (lf 2885804043)) (node (lf 1286173) (lf 128656552321162) (lf 1286173) (lf 1286173)) (node (lf 129205167055019) (lf 57181517430822) (lf 129205167055019) (lf 129205167055019)) (node (lf 63225610018867) (lf 68727597867123) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 3154255887) (lf 139100906021021) (lf 1245208) (lf 3154255887)) (node (lf 1482921) (lf 14430134419) (lf 1482921) (lf 1482921)) (node (lf 12685025453) (lf 136904835670185) (lf 12685025453) (lf 12685025453)) (node (lf 1089971177462849682) (lf 1135041812513849524) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 14161207443) (lf 12953551008) (lf 1572928) (lf 14161207443)) (node (lf 127005338427527) (lf 712777) (lf 127005338427527) (lf 127005338427527)) (node (lf 131403519221927) (lf 1941613) (lf 131403519221927) (lf 131403519221927)) (node (lf 12282380454) (lf 1949918) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 4764852231) (lf 103916399583387) (lf 3260741) (lf 4764852231)) (node (lf 87971199107220) (lf 860233) (lf 126458199326806) (lf 87971199107220)) (node (lf 58827831894059) (lf 63229100089443) (lf 58827831894059) (lf 58827831894059)) (node (lf 4362477585) (lf 1990771) (lf 4362477585) (lf 4362477585))) (node (node (lf 11476770955) (lf 35738221977629) (lf 3277173) (lf 11476770955)) (node (lf 103914654638235) (lf 15906513101) (lf 103914654638235) (lf 103914654638235)) (node (lf 1053937981860438154) (lf 1071984270166999206) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 63225610002451) (lf 1675405039932162100) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 96216999387271) (lf 139101174472877) (lf 136349643374616) (lf 96216999387271)) (node (lf 30239724216359) (lf 16443416787) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906218125) (lf 59930564976683) (lf 15906218125) (lf 15906218125)) (node (lf 4094107701) (lf 8121032761) (lf 4094107701) (lf 4094107701))) (node (node (lf 86321931657363) (lf 1679561) (lf 1982578) (lf 86321931657363)) (node (lf 1035927981128999046) (lf 598041) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1071953480082866342) (lf 8389501005) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 35737953558581) (lf 3326211) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 11208351879) (lf 103366643761306) (lf 3162443) (lf 11208351879)) (node (lf 32437539397651) (lf 15638077641) (lf 133056342933606) (lf 32437539397651)) (node (lf 10994736881380184383498) (lf 133606435250403) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 97318524493969) (lf 63779392602162) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11476885643) (lf 106115557187765) (lf 3187075) (lf 11476885643)) (node (lf 846764701413179532) (lf 573454) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7315234859) (lf 8121032807) (lf 7315234859) (lf 7315234859)) (node (lf 133602945179827) (lf 136905641320629) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 26389420032012) (lf 9298010295745849426076) (lf 105563585773596) (lf 26389420032012)) (node (lf 10846928735012546469894) (lf 5839151175) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 25841409253391) (lf 58830449360938) (lf 25841409253391) (lf 25841409253391)) (node (lf 12148170901) (lf 2040040) (lf 12148170901) (lf 12148170901))) (node (node (lf 47832446984211) (lf 1630279) (lf 126456051843126) (lf 47832446984211)) (node (lf 11879653543) (lf 14161633435) (lf 11879653543) (lf 11879653543)) (node (lf 1450033) (lf 139104127639725) (lf 1450033) (lf 1450033)) (node (lf 66524279136297) (lf 3227941) (lf 66524279136297) (lf 66524279136297))))) (node (node (node (node (lf 1204359) (lf 66524816023593) (lf 3162411) (lf 1204359)) (node (lf 118207768879239) (lf 127008023044231) (lf 117660227125306) (lf 118207768879239)) (node (lf 15637749897) (lf 122059885199514) (lf 15637749897) (lf 15637749897)) (node (lf 4362477615) (lf 16040911023) (lf 4362477615) (lf 4362477615))) (node (node (lf 7305658333200028598407) (lf 35738222026781) (lf 3244381) (lf 7305658333200028598407)) (node (lf 12550627475) (lf 15772262603) (lf 136355683172466) (lf 12550627475)) (node (lf 129205167038635) (lf 57731273252903) (lf 129205167038635) (lf 129205167038635)) (node (lf 864788446778294416) (lf 134156727894194) (lf 864788446778294416) (lf 864788446778294416))) (node (node (lf 1171471) (lf 139100906021045) (lf 136349106503696) (lf 1171471)) (node (lf 88521156264080) (lf 133605092925651) (lf 88521156264080) (lf 88521156264080)) (node (lf 12684992683) (lf 13282196222757367775272) (lf 12684992683) (lf 12684992683)) (node (lf 133602945163411) (lf 139104664330421) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 12013707411) (lf 4362534960) (lf 1425454) (lf 12013707411)) (node (lf 127005875314855) (lf 122060220809366) (lf 127005875314855) (lf 127005875314855)) (node (lf 97318524510375) (lf 1071986469458690218) (lf 97318524510375) (lf 97318524510375)) (node (lf 30790016974870) (lf 16980541628) (lf 30790016974870) (lf 30790016974870)))) (node (node (node (lf 2617319431) (lf 32438948806682) (lf 3178821) (lf 2617319431)) (node (lf 819738705199775878) (lf 1646665) (lf 128655746220096) (lf 819738705199775878)) (node (lf 58827026571307) (lf 191323345354780) (lf 58827026571307) (lf 58827026571307)) (node (lf 35737416572945) (lf 7248609328) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 5033287691) (lf 33539064438813) (lf 3342697) (lf 5033287691)) (node (lf 1946378253) (lf 630859) (lf 1946378253) (lf 1946378253)) (node (lf 129204361715851) (lf 56631426072614) (lf 129204361715851) (lf 129204361715851)) (node (lf 63225878454323) (lf 66528306159669) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 3154239499) (lf 106115557138589) (lf 117657945423896) (lf 3154239499)) (node (lf 1482925) (lf 133605092909203) (lf 1482925) (lf 1482925)) (node (lf 11879686285) (lf 128108541313192) (lf 11879686285) (lf 11879686285)) (node (lf 1089973376486105234) (lf 1135043461982617780) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 12013756563) (lf 12953452704) (lf 1753174) (lf 12013756563)) (node (lf 127005875298439) (lf 991319) (lf 127005875298439) (lf 127005875298439)) (node (lf 131403384971431) (lf 8389501035) (lf 131403384971431) (lf 131403384971431)) (node (lf 12282380438) (lf 3162371) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 4765048839) (lf 102816351084699) (lf 3293509) (lf 4765048839)) (node (lf 84122707067016) (lf 14027399367) (lf 136353804124246) (lf 84122707067016)) (node (lf 58827026554891) (lf 194620672491619) (lf 58827026554891) (lf 58827026554891)) (node (lf 106114751783085) (lf 63228563054643) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 10403045515) (lf 68723839311925) (lf 3309941) (lf 10403045515)) (node (lf 846764701413228692) (lf 15906480269) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1053944578930204810) (lf 1071984270166769830) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 63225878437907) (lf 1675407239156768820) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 95667176464522) (lf 139101174472861) (lf 138548666662936) (lf 95667176464522)) (node (lf 56628540153895) (lf 14295916693) (lf 56628540153895) (lf 56628540153895)) (node (lf 1433647) (lf 59380809351242) (lf 1433647) (lf 1433647)) (node (lf 7852204085) (lf 66528238960696) (lf 7852204085) (lf 7852204085))) (node (node (lf 117108525703317) (lf 1745097) (lf 2031736) (lf 117108525703317)) (node (lf 1384489) (lf 991257) (lf 1384489) (lf 1384489)) (node (lf 1071953480082866318) (lf 8389500973) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 66524279136309) (lf 3350935) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 13355835527) (lf 102816283967642) (lf 3195211) (lf 13355835527)) (node (lf 32437539397643) (lf 15638012041) (lf 136354877866086) (lf 32437539397643)) (node (lf 102816082665643) (lf 15705358563) (lf 102816082665643) (lf 102816082665643)) (node (lf 106114751783057) (lf 63228495937586) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13624369291) (lf 106115557187757) (lf 3219847) (lf 13624369291)) (node (lf 88521223381137) (lf 1728595) (lf 88521223381137) (lf 88521223381137)) (node (lf 4094042157) (lf 7047274569) (lf 4094042157) (lf 4094042157)) (node (lf 133603213615283) (lf 139104664576213) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 26389420032008) (lf 9298023808193998979228) (lf 117658213859356) (lf 26389420032008)) (node (lf 100617059377319) (lf 5839052823) (lf 100617059377319) (lf 100617059377319)) (node (lf 26391433527334) (lf 130307900137643) (lf 26391433527334) (lf 26391433527334)) (node (lf 16443154611) (lf 2072701) (lf 16443154611) (lf 16443154611))) (node (node (lf 47832446984199) (lf 5839069255) (lf 128655075131446) (lf 47832446984199)) (node (lf 11342766217) (lf 14899888330) (lf 11342766217) (lf 11342766217)) (node (lf 35737416622125) (lf 130307833036972) (lf 35737416622125) (lf 35737416622125)) (node (lf 66524279136281) (lf 3260709) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1204363) (lf 1531963) (lf 3244331) (lf 1204363)) (node (lf 118209782161559) (lf 126458200129735) (lf 126456320278586) (lf 118209782161559)) (node (lf 1044931881915957384) (lf 1024077) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 3288719377) (lf 131407344877742) (lf 3288719377) (lf 3288719377))) (node (node (lf 13745036271623) (lf 68723839311931) (lf 3318163) (lf 13745036271623)) (node (lf 12550627467) (lf 13758980235) (lf 138554706460786) (lf 12550627467)) (node (lf 129204227498123) (lf 57181517660230) (lf 129204227498123) (lf 129204227498123)) (node (lf 1466419) (lf 133605831098546) (lf 1466419) (lf 1466419))) (node (node (lf 1140973579) (lf 103916399599773) (lf 138548129792016) (lf 1140973579)) (node (lf 160532187676712) (lf 16309199059) (lf 160532187676712) (lf 160532187676712)) (node (lf 11611234445) (lf 136904835915977) (lf 11611234445) (lf 11611234445)) (node (lf 133603213598867) (lf 1135043461982863540) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 10403111059) (lf 106115557105825) (lf 1490998) (lf 10403111059)) (node (lf 100617059360903) (lf 122060220711062) (lf 100617059360903) (lf 100617059360903)) (node (lf 97318524510351) (lf 1071986469458493610) (lf 97318524510351) (lf 97318524510351)) (node (lf 30239925518358) (lf 16980476092) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 1543626759) (lf 103916399648939) (lf 3195205) (lf 1543626759)) (node (lf 963853893275631750) (lf 598087) (lf 136352327729216) (lf 963853893275631750)) (node (lf 58827831877675) (lf 1827031) (lf 58827831877675) (lf 58827831877675)) (node (lf 4362477609) (lf 884784) (lf 4362477609) (lf 4362477609))) (node (node (lf 2885902347) (lf 68723570860077) (lf 3244397) (lf 2885902347)) (node (lf 4093878299) (lf 893005) (lf 4093878299) (lf 4093878299)) (node (lf 129205167022219) (lf 131407277777063) (lf 129205167022219) (lf 129205167022219)) (node (lf 32439284424723) (lf 68727329415221) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 3154239495) (lf 139101174472885) (lf 126454038577176) (lf 3154239495)) (node (lf 12081004712) (lf 16309182611) (lf 12081004712) (lf 12081004712)) (node (lf 15906250925) (lf 136355079848104) (lf 15906250925) (lf 15906250925)) (node (lf 1482805) (lf 2039929) (lf 1482805) (lf 1482805))) (node (node (lf 14161240211) (lf 630857) (lf 1884262) (lf 14161240211)) (node (lf 819750800968704134) (lf 712729) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131403384971407) (lf 7315742765) (lf 131403384971407) (lf 131403384971407)) (node (lf 12282282134) (lf 3187075) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 13355786375) (lf 103366643826858) (lf 3342661) (lf 13355786375)) (node (lf 87971199107208) (lf 15638012103) (lf 138552827412566) (lf 87971199107208)) (node (lf 58827831861259) (lf 194621209362531) (lf 58827831861259) (lf 58827831861259)) (node (lf 97318524526737) (lf 63779392733266) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 11476787339) (lf 68723839311917) (lf 3342709) (lf 11476787339)) (node (lf 846764701413228684) (lf 606278) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3288703019) (lf 1071983720075411622) (lf 3288703019) (lf 3288703019)) (node (lf 102816619602099) (lf 139104933028083) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 95667176464518) (lf 139100905971869) (lf 1277980) (lf 95667176464518)) (node (lf 30239724199943) (lf 16443416725) (lf 30239724199943) (lf 30239724199943)) (node (lf 26941189349391) (lf 59380809351210) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852236853) (lf 16712106216) (lf 7852236853) (lf 7852236853))) (node (node (lf 954862087519248530) (lf 1745101) (lf 2064508) (lf 954862087519248530)) (node (lf 3825606697) (lf 1549304248285069336) (lf 3825606697) (lf 3825606697)) (node (lf 1071953480082833550) (lf 13429788191944845393964) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 35737953558569) (lf 3178789) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 11208417415) (lf 1548349) (lf 3342667) (lf 11208417415)) (node (lf 10537361555) (lf 1663051) (lf 138553901154406) (lf 10537361555)) (node (lf 96218878664843) (lf 16242229475) (lf 96218878664843) (lf 96218878664843)) (node (lf 106114751766673) (lf 134706483716275) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13624500363) (lf 106115557187741) (lf 1179664) (lf 13624500363)) (node (lf 106113677893785) (lf 63227757748243) (lf 106113677893785) (lf 106113677893785)) (node (lf 7315267629) (lf 7047274537) (lf 7315267629) (lf 7315267629)) (node (lf 133602810945683) (lf 139104664576181) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 7674638247921714299016) (lf 35738222010417) (lf 126454307012636) (lf 7674638247921714299016)) (node (lf 96218610196615) (lf 47834259308566) (lf 96218610196615) (lf 96218610196615)) (node (lf 26391433527310) (lf 131407411962059) (lf 26391433527310) (lf 26391433527310)) (node (lf 16443220149) (lf 68727262249020) (lf 16443220149) (lf 16443220149))) (node (node (lf 100615582834835) (lf 6912925767) (lf 136351656640566) (lf 100615582834835)) (node (lf 15637749927) (lf 14899888282) (lf 15637749927) (lf 15637749927)) (node (lf 3288719405) (lf 138554371571884) (lf 3288719405) (lf 3288719405)) (node (lf 35737953542169) (lf 3309861) (lf 35737953542169) (lf 35737953542169))))))
set_option maxRecDepth 65536 in
private def p2568861 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113a255c2c905c5 0xcc2227c49d05ea 0x3fc1a744ad8636 0x104421c842e895f) (w 0x5721bbc27106ee 0x39c0f7442f81b2 0x70c10b44b18106 0x12d60c282648967)) (q (w 0x57a042c08505cd 0x119423484b78226 0x9941e983908973 0x71e0e380088977) (w 0xec61d8822b07bd 0x12f60c183430719 0x100413883f5082d 0x130608f8174897f))) (q (q (w 0x11fa261c2ed08e9 0x33a23cc47905da 0x664067447f81fe 0x131e0ca80ce898b) (w 0x1002264c40d04e1 0xf621fac0c707ea 0x29c10d4401876e 0x131e0cc84c68997)) (q (w 0xf641ed83bb08fd 0x86401d821688ff 0xb2e16582e4899b 0xe92267c12b02e5) (w 0x7640f544d1876e 0x1356074817889a7 0x11c226bc33b0655 0x136e23984d98626)))) (q (q (q (w 0x85a03bc1db00ed 0x7b226ec23b036e 0xd9a26fc07f0382 0xdfa270c14502a2) (w 0x10ec1f642b38566 0x31c00083f709c7 0x11d208ac10d022a 0x7e424644e58756)) (q (w 0x139423b44e78942 0xfbc1f6800089cb 0xfbe1d5839a87db 0xcb2274c1430269) (w 0xf41b444eb81b2 0xdac1ef44ed8076 0xdc01c836889df 0x25e080809689e3))) (q (q (w 0x11aa080c33b0721 0x29417f44f383f2 0x13de0d8820a89eb 0x106a210c43b0841) (w 0x5ec1c7441b8876 0x13ee164830489f3 0x69227ec36d071d 0xf415544ff819a)) (q (w 0x140619c83da8557 0x9c400084e30819 0xe141c1831c881b 0x140e0e181f089c7) (w 0xb9225fc4bf018d 0xaac17e45058592 0xe841e442ab85fe 0x2fc13543a183ba))))) (q (q (q (q (w 0x7740ef82168a0f 0x142e0e183a48a13 0x9b2286c2a906d1 0x38c0f7450f8342) (w 0x144e11f85068a23 0x7aa20bc41704e1 0x4bc0e34515803e 0x146614582e28a2f)) (q (w 0x146e171802105c9 0x7c07845198a32 0xe2a28ec1eb03da 0xcec193451f8672) (w 0x1ae03581ec8a43 0xcca291c34907b5 0xe92292c34901ca 0x9c2293c3bb0376))) (q (q (w 0x8c14444118822 0xcda294c3310666 0xf82257c331095e 0x3fc1a6452b876e) (w 0x105620a82708a5b 0xe8c1d381dd0799 0x4fe09f83768a5f 0xada298c23f0431)) (q (w 0xa7c15b453384fe 0x14de15282788a6b 0x7b229cc0d10651 0x19403b45158a2a) (w 0x13ee18784fa80ef 0x2288c0830a21 0xfcc00043f187e2 0xfce1fb80c68003)))) (q (q (q (w 0x31a1fbc3f9018d 0xff406343f987f6 0x31e1ff80c687f7 0x9c21fec40f04e1) (w 0x10ec20242718826 0x101621e841c87ff 0xff21fbc43d07ed 0x10e41fc43fd887a)) (q (w 0x103e21c841087f3 0x9c21fdc43107f5 0x109c1f842718862 0x1046213841487e3) (w 0x2204c40b0811 0xb4c1d040018816 0x102e07681c88743 0x4ca209c03b0265))) (q (q (w 0x1bc10e8219028a 0xb4c1d34133800e 0x8dc1fa4415874a 0x109e000842a883b) (w 0x7aa218c24107cd 0xaf417f443981f6 0x5241bf40998132 0x6c004443b86d2)) (q (w 0x146c0338008887b 0xdcc25f453b85ca 0x52c0d1453d86ea 0x9aa29fc26d04d6) (w 0xdb41c54541843e 0x15161d483d88a87 0xba22a3c1df0791 0x151c1f342e984f6)))))) (q (q (q (q (q (w 0xc441ce454787c2 0xe4407b83d48a93 0xa14042454b8686 0x12b61c084ac810b) (w 0xe042a6c31b06c5 0xef416283a28a9f 0xef61df83a4858b 0x22a8c2ad056d)) (q (w 0xaec15b802d001e 0x103c212830c801f 0xe5c03182c0861b 0xaa429d40638732) (w 0x934067440f85fe 0xadc01682a2884b 0xabc09f402d8576 0x4fe19d838b0722))) (q (q (w 0xd5615782ad06a9 0x1412216c3f50859 0xe041f5453b810e 0x29c15483008aa7) (w 0x155e14f82b88aab 0x156619b82970665 0x8622adc2410435 0x7640e5455d8146)) (q (w 0x158610e821b0abf 0x4ca2b1c22704c5 0x49410d413380e2 0xaf41cd4565847a) (w 0x15a60e181ea8acf 0xfe61fc84070231 0x101e016841b0991 0xbac13f82ad855a)))) (q (q (q (w 0x8c07745338a66 0xe5a2b5c3330662 0x9e21cbc2bd0a8a 0x89c130437986f2) (w 0x15b604f82fe8a8b 0xf9a193c501064d 0xf922b7c37b0492 0x72a2b8c3c3048a)) (q (w 0x15ce10b821b00da 0xf622bac25907cd 0x148c2b545778776 0x15ee16783a68af3) (w 0x7ba2bec15107c9 0x9a2076c08301da 0x524098457f847a 0x160e1bd83e28b03))) (q (q (w 0x16161d781ab0731 0x161e0c5818f07e9 0x3561a080d50651 0xd6a1a0c2c70745) (w 0xb3c2b64117822e 0xdf613b837c8adb 0xf622c4c1a703d5 0xf0c1f2458b8786)) (q (w 0x163e0bd82688b1b 0x46a257c31b095d 0x86a2c8c3f307fe 0xec00445938252) (w 0x8840ff82608b2b 0x86c0ec821c8443 0x1666051821a8b2f 0xf922cdc05302ed))))) (q (q (q (q (w 0x13a40bc459d83b2 0x93413544e982ee 0x153418d843a849b 0x240e3857a8877) (w 0x6f41dd83a48b3f 0x86c03682168b43 0x169611884568b47 0x222d3c36b071d)) (q (w 0xdc41ef45a980d2 0x16ae16483a686e3 0xb241d181dd074d 0x16b40e483a68b5b) (w 0x64c2b145af8592 0x16ce07481ee8b63 0xcc419b80ff01dd 0x896112826281df))) (q (q (w 0xcc61b4858106c5 0xfca220c1870881 0x6c40f143ff87fe 0x6c00e83368b03) (w 0x16d61d583d4803b 0x8242c4c0d10b11 0x8ac10445b782ba 0xdb41ef41a98352)) (q (w 0x142e1db850a8457 0xac61b282b106d1 0xaea2dcc04b087d 0xb241d145bb84fe) (w 0x14d629a83688b7b 0x16fe1c1812d02f1 0x10f209ac1450269 0x10f60ba8173006a)))) (q (q (q (w 0x4742e0c21b0b46 0x1716052843c8b87 0x7c22e3c30f08d9 0x8622e4c0e70106) (w 0xa220a2c21d028a 0x9242b945cb8ab2 0xf862be83e08b9b 0x13a60bc812109d1)) (q (w 0xe0c090837b06c9 0xf1e1f383c68afb 0xc5e1fa842b062d 0x9aa0f8c0e703e1) (w 0x91410b442b8476 0x17461b684708b9f 0x174e172851b0119 0x175602980510011))) (q (q (w 0x66c06f805302e1 0x6400f817681bf 0x33a2ecc3e90baf 0x17642d445db8292) (w 0x170a2ecc1ef03d6 0x170e0a8814f0706 0xf2c13a852d07b5 0x284180452d87b2)) (q (w 0xec10c45dd8552 0x177e0ee81df0a12 0xfa40a4814f02e5 0x178e19d838c8bc3) (w 0x9a22f2c24b0b31 0xf405445e78482 0x2a6177844a807b 0x17a623984db0731))))))) (q (q (q (q (q (q (w 0xd5a12bc25707c9 0x1c19845eb8226 0x33c07280e10392 0xe8c1d383bb0a2e) (w 0x10ea198c31b0702 0xc3c17245ed8702 0x15642f8c2890bdf 0xe04067813101c2)) (q (w 0x17c2070c03f0636 0x324090856b052e 0x6fc0e2806901c2 0xc6c1c0800500e2) (w 0x169605c85a481c3 0xe8c1e081ef0391 0x841528279058e 0x38400482830046))) (q (q (w 0x2a2070c03f0636 0xb1c1d182d7012a 0x11b418d82a504f2 0xa1414180170042) (w 0x5e01f80e1038e 0x8614282cd0011 0x14dc14182cf0011 0xfc00b83a7082a)) (q (w 0xaa400440178636 0x14d2142c2cf01c3 0xc6c1c0801704f6 0x9dc16285ec802f) (w 0xde429742c58636 0x153c18d8021058a 0x147c29442c5802e 0xe0400b854f06d6)))) (q (q (q (w 0xec16242c78636 0x5c1b482c709f6 0x17a01dc31b0702 0x58c0ae85b902f6) (w 0x17c2dc82ba858b 0xcc1628464858f 0xda408484f1025a 0x34414c8295002e)) (q (w 0xc6c1c0803b0ab2 0xe9c0368302852b 0xa0c14a8009059e 0x5e18d80170076) (w 0x52401dc523019d 0xa0c142854f06d2 0x5c1dd831b0702 0x153c1a485da852b))) (q (q (w 0x9e429b85290562 0xc6c1c08021052a 0x8600b83bb0772 0xd2419980230661) (w 0xe042a78149019e 0x2214ac0170636 0xccc2b58023038a 0xac415282948047)) (q (w 0xeec1dc838104f2 0xf7a14ac31b002e 0xdac0a981510b4a 0x324011812106ca) (w 0x11a401d831b0702 0x240e3806d00ca 0xe9c14a83470506 0xc6c1d483bb0042))))) (q (q (q (q (w 0x5c1ec8477002e 0x49c1c0850c8043 0xc6c00b84010042 0x5c0dd8525019e) (w 0x33a011c31b0702 0xd1c29185790b86 0x145c1b282b104f2 0xe041dc83bb0392)) (q (w 0x8400380030636 0xf6401180170802 0x3f41634007802e 0x33c159846501f6) (w 0x8e0a4812d0066 0xc1c0828506d1 0xe9c00b84010042 0x8a07ec31b000e))) (q (q (w 0xfc2a784f104f6 0x49c06783490666 0xeec200802101fa 0xc6c00b8007074a) (w 0x9cc21d40078702 0xeec00bc3bf069e 0x3bc06781bb074a 0xc01f812d024e)) (q (w 0xc6c1c0833701fe 0x22010c007095a 0xe94098807101d6 0x8e1dd85a10746) (w 0x6f400480eb0261 0xfe1d183a500e2 0xd740678023002e 0xe0419b80ff0292)))) (q (q (q (w 0x8400384ad0636 0x4c417d8218802f 0x14bc0ef80170a9a 0xfc0ee83bf0782) (w 0xcdc01080cd0046 0x3f618d8381000e 0x3f4093c0eb0509 0xfc1e083bf0a5e)) (q (w 0xc6c19b80cd0046 0x5c2a68021000e 0x102c00440238702 0x14da07ec071007f) (w 0xe9420a83cd068e 0x5c2a6802101fa 0x8c06783dd024a 0xc6c1c0833701fe))) (q (q (w 0x3ba00bc007095a 0xcdc01f8005038a 0x84090857b007f 0x3fc01180cf024a) (w 0x12b418d8381066e 0x61c0ae40fd800e 0x2400e805f087e 0xd3c07e829b053a)) (q (w 0xe9c00b8477076e 0x494232803f074a 0x33c0a181470242 0x34408480210046) (w 0xc6c1c0833701fe 0x78a00bc007095a 0x7c04a844b03fa 0xcdc068815501de)))))) (q (q (q (q (q (w 0x49c232402188ce 0x69c0dd81db0042 0xa741df83a3074a 0xdec23a834f019e) (w 0x12b419b80ff0802 0x5c1b28369000e 0x722010c3810636 0x8e06680e90b86)) (q (w 0x10fc2dc818702c1 0x34401f84f100be 0xe0418d8007066e 0x61c1c6403f88ca) (w 0x3bc00e805f087e 0x8c232803f0386 0xa6c14e83cd074a 0x3fc19c834f04ea))) (q (q (w 0xdac00384ad066e 0xdfc0a9814f019a 0x5c1b280210562 0xd02010c3810636) (w 0x841a382790772 0x5c1588007095a 0x12ba010c31b0702 0x8e1c082750772)) (q (w 0x8c297834704f1 0x6fc1d180cf06f6 0x12b419b80ff00e2 0x5c1588365000e) (w 0x86010831b0702 0x8e067837b0799 0x8c06683bf06fd 0xe9420a8279068e)))) (q (q (q (w 0x5c1b282b10042 0x1c256833701fe 0x11d2003c3810636 0x86176801787b6) (w 0x114a011c3130659 0x113201fc2ed05de 0xfe01f849505ea 0x2202fc1dd03d5)) (q (w 0xa5c28c40958112 0x94c13440ef85c6 0xdc0b940fd832a 0x7ac03481cc806f) (w 0xe0c1f5412783de 0x6f6176846c8263 0x2fc0dfc30b08ad 0x9ce043846c83fb))) (q (q (w 0x5da13cc2510849 0x3fc0bb4037806e 0xf6c01f42838206 0x86c09485a8850b) (w 0xe141f542958432 0xa8c018815e8537 0xe3c1b984c90836 0x13f415c82bb04fa)) (q (w 0x9f60d080ce8063 0xc3c255429d833e 0xa9605f824c8547 0x7c2159c0c30a1d) (w 0xc02b41f18116 0xf341d2405580aa 0xe1426a4057882a 0x4d609a8170858b))))) (q (q (q (q (w 0x127a163c3130651 0x640f742cd84fe 0xccc2ac834e85f7 0x127c19d84a8865b) (w 0x36e20180da8663 0xd1202ec04900b9 0xac41bf4333885a 0xcec25042b186ca)) (q (w 0x172c19b43418932 0x236033808c868b 0x8621a3c0670431 0x33426e834f8826) (w 0x21c0f6435d8476 0x5260a4821686e7 0x15fa1bcc1b7019d 0xb4c1e5438d832a))) (q (q (w 0x11c4095859885a7 0xeee0cc82688773 0x17021e0c33b07a9 0x1662201c12b0706) (w 0xb2428d440b847e 0x105605183008827 0x9b411e823b04f9 0x29c10e441b84d6)) (q (w 0xde4123821a885b 0x6841bc443b843a 0x7c0f6419f833e 0x7b2226c1c30ad2) (w 0x7e00f80e306f2 0xf2204ac1f10129 0x38e1f283e706fa 0xf2a17dc01b05f5)))) (q (q (q (w 0x112a1bec1c3036e 0x53c1f343c9810e 0x61c21f43cb81c6 0x36e1fb80da88a7) (w 0x7aa182c29f0609 0x40c1ed43f781d2 0x8641348379092b 0x136c19d83288957)) (q (w 0x17a42778364895b 0x135604581ee895f 0x90426dc30b08ed 0x11c2277c23f08ae) (w 0x792278c473000e 0x91410c450d8362 0x6e60dc81ea8a2f 0xbfa28dc241042d))) (q (q (w 0xa8a28fc30f0592 0x6141314297852e 0x6be0d781e68a4b 0x17aa15ac2b506fd) (w 0x7e4132452986da 0x14d607485e08a5f 0x10da11ac2350839 0xac08d441d8b0e)) (q (w 0x65c0cd80ce8237 0x153618384168a6f 0x10760ea841d0765 0x46e0ae811b02c1) (w 0x49a2a7c3070821 0x7d41fa456b8726 0x4bc26541f583f6 0xdde15783768af3)))))))) (q (q (q (q (q (q (q (w 0xa222bdc12d02e9 0xa262ac8337003a 0x1ae0e2806b074d 0x9b22acc0bf04d9) (w 0xa9426345998182 0xea42b345598ab2 0x16961db83e48acf 0x1632116c22d07e5)) (q (w 0x6142b143f3849e 0x170e08982088b1b 0xb022e5c3b50731 0x1c40e442c180c2) (w 0x17a607c83908bc3 0xbde1fe842305ed 0x108e0a1814f06cd 0x7ac01b85d70b51))) (q (q (w 0x14b22ebc0e90b66 0x17622f5c3d903ba 0x1fc00445d9806e 0xef60dd83bc8bdb) (w 0x49a2f8c1850975 0x14041c845f38802 0x2ce05982fe8beb 0x49a2fbc0dd024d)) (q (w 0x7e413045f98786 0x31a240c48103f3 0x98c0f981f70312 0x28c21d45fb84c2) (w 0x10ec0a380b88bfb 0xbb42474147848e 0x12a418584608877 0x11922ffc2ed091f)))) (q (q (q (w 0x114068815902ee 0xb44181415982f6 0x7dc0c6826485a3 0x153c11a85fa831b) (w 0x10fc0c682eb0a9a 0x63623b8467017a 0x51e2888147019d 0xce10d80330171)) (q (w 0xd24237831f095d 0x87c123820f019e 0xf6c0a380090066 0xf641d4837d00ea) (w 0x137c0d381c3036e 0x33c07f83da8067 0x8640f58243048e 0x130c0c680a30066))) (q (q (w 0x9fc275403388ee 0x51e0df847680eb 0x4a400440338066 0x12be0ef83d8831b) (w 0x33a019c03308d5 0x2fc0a344eb8bbe 0x65c0ba40338066 0x3740bb45df823a)) (q (w 0x3640b045fb8336 0x52612481488c03 0xe3a1a7c34f042d 0xce40104603830a) (w 0x181e0c285f48c0b 0x18261f482a906cd 0x125a1cfc39f06d1 0xc3c305c45d0616))))) (q (q (q (q (w 0x183e18484168c1b 0x86a072c0e5024d 0x145a308c2490246 0x153228bc0cf06f2) (w 0x3fc0934613846a 0x2230ac3db0802 0x14ba04fc0a1013e 0x145400440a1830a)) (q (w 0x16240b144cd899a 0xf622c4c1130b86 0xfa4144437d86fa 0x185e084815e8513) (w 0x130a30cc4c308d9 0xc3c232846d0c0e 0x90e12180ce8c37 0xe961d185e10749))) (q (q (w 0x11aa2f0c15106c9 0x50c067461b8c36 0x9ac12780ce8287 0x187e2dd846e8c3b) (w 0x1872310c0c30b72 0x15c42b9461d84a6 0x30c2dc815f0212 0x9042f3826b02f6)) (q (w 0x189606c82c68c47 0x12da30fc61f08d9 0x9a4061817b0b72 0x6c42e1821f04d6) (w 0x119430d847108d2 0x52c13e44b788ce 0x2fc152850704da 0x11d418781bc84fb)))) (q (q (q (w 0x119430d8623037b 0x13bc1354623896e 0x1832314c61b0c4f 0xfa4314860d8066) (w 0x12dc311861b0a26 0x10040de44b788e6 0x93c1f24623896e 0x5ec2d384308c53)) (q (w 0x1254067462b8bce 0x9ac13682a50296 0x15dc12d462d8c36 0x9b40a584b70c5a) (w 0x12de311861b04d6 0x1862316c251019d 0xcd424c44b7896e 0xe441a98339064a))) (q (q (w 0xae415d827b071e 0xfa40b0815f01a2 0xc9618784b68577 0x30c2dc84530575) (w 0xc96232861b064a 0x11da19ac61b0c4e 0x2fc306435389fa 0xfa43118325066a)) (q (w 0x187413543258c36 0x143c2dc82ba866b 0xaee136817b066a 0x11c4232858908d1) (w 0xaec06185b9043e 0xcd6192861b08ca 0x12de06580cd0345 0x9a40bd84b908e1)))))) (q (q (q (q (q (w 0xaec06185b9066a 0x16da15dc4650c36 0x11c423483358226 0x9ac136821f02f6) (w 0x186c19284650186 0x11c422983528b13 0xaee23282bb0b12 0x16a405386110955)) (q (w 0x137c12084cd0106 0xd4c0e183ca86a7 0x179c12084df099a 0x7bc068816086a7) (w 0x12dc2dc83530957 0x179c135817b0186 0x186c19284650482 0x30c20d43538576))) (q (q (w 0xfa4306826c8837 0x13bc15d44b78a26 0x9cc25545898c36 0x5ec2c4826b0066) (w 0xd4c20d85b9096e 0xc9423283e90576 0xa7413642738c36 0x186c15dc26b049e)) (q (w 0xc3c010846c864b 0x14fc13683538206 0xd9a192c61b064a 0x57c14f81090b4e) (w 0x12e02583e90572 0x111a255c2a5028d 0x143c2dc804b0062 0x9cc23684ab019e)))) (q (q (q (w 0x9b40bd826b0296 0xc3c192861b08ca 0x188401d81bc8063 0x1194236824f04a6) (w 0xc3c30d82690062 0x148c1bd81a28077 0x11b431081bd07ce 0x99c061846504e6)) (q (w 0xc401d830f0c36 0x96c2ab84e08077 0xfa40de83d903be 0x17d40de404b8b72) (w 0xec025826902f6 0xc406180bf04e6 0x108a018c61b08ca 0x30c0d1856505f2))) (q (q (w 0xfa4277826b04d2 0xee018861b04e6 0x12e30d84ef0061 0x85c17c839f07c9) (w 0x185c1f4855b0ae6 0x9a40bd84650b72 0x96c019860a84b7 0x9ac28980cb07d2)) (q (w 0xec159804b061e 0xce30d82730062 0x12e0f685150bd9 0x4bc30482b50081) (w 0x3241208009014e 0x38628884df01c2 0xc4070835304d1 0xcc01d82b300aa))))) (q (q (q (q (w 0xf92018c61b04e6 0xd1c2664033877e 0xbd423a403b83da 0x171a097c44b01c3) (w 0x554018825b8152 0x1154177849684cf 0xace0d0859884e7 0x140a15ac4d3024d)) (q (w 0x70c0f643258032 0x39606580e4868f 0x160a1a9c1b706b9 0xcbc2fc435d84a6) (w 0xcbe1f583db07b2 0x94c1bd83c706b9 0x147400281cc86bb 0xf0c09380ff01e2))) (q (q (w 0xde2002c3db07b2 0xf6c081851d0ade 0xde2078c24104d2 0x179c0f681ef01f6) (w 0x9ac159827881ff 0xe421bdc0c10567 0xc2c22b837b08a6 0x11d41ed833908ee)) (q (w 0x16e425c437b85ea 0xcba1cfc15508a6 0xdec133832f8802 0xf1c2008004878f) (w 0x386070837b02aa 0x85c0f680670b29 0x70c22684ef0432 0xf1e277826880cf)))) (q (q (q (w 0x154c1a985f50795 0x9042f3817b04ce 0x554070837b00ce 0xfac078838680cf) (w 0x55403382f508ea 0x19e1bd80e104ce 0x68a070c2a50c59 0x38428340f1829e)) (q (w 0x24c16a807681c3 0x1de043837305ca 0x2fc070810304d9 0x68e29681268127) (w 0xb5619d81870721 0x12641bdc3ab0455 0x16da211c49f0936 0x141c136821f02f6))) (q (q (w 0x19c22580bf0226 0x6fc234800708e2 0x384225400788ee 0x6fc00380e500ce) (w 0x24c1ed400788ee 0xb5413e843e8127 0x19c225809308ea 0x11dc0df800708de)) (q (w 0x954283844a800f 0x112a049c067000e 0xcbc00340e180ce 0x1dc236425584ce) (w 0x11d41cf80c305da 0x99c2a9847104aa 0x11b203bc09301c2 0x100423a82ed0a76))))))) (q (q (q (q (q (q (w 0x24e070800704ce 0x11d212ac0c30575 0x24c237800505aa 0x38412a843f00ee) (w 0x182a002c155000e 0x144c0df40078bfe 0x14033844b08ee 0x24e078843080ef)) (q (w 0xf6c30c808701fd 0x179c04980c90206 0x14225841b00ee 0x1172002c15500ce) (w 0x104a033c44905de 0x3341ae4077861e 0x3861c285d68127 0x1852078c3e90bb1))) (q (q (w 0xe418040ff8196 0x9f626e80ce84cf 0x11ba15dc0a30a61 0x61c22142d584fe) (w 0xec418b432f8226 0xc5e1b68529097a 0xd7606e8383099d 0xcb21cfc1c10011)) (q (w 0x9f2196c0e9070a 0xbb4242427d8256 0x127c11884228827 0x1c2ac803e8837) (w 0xfaa003c00508ca 0x654212444382d6 0x1096136826b0332 0x1192223c53903d5)))) (q (q (q (w 0x3740674449800a 0x7b40f781b7089b 0x12b42374455871a 0x6dc22ec1eb01a2) (w 0x5c2242c38d098a 0x374004812900a2 0x1154067808b0112 0x8ec136838d018a)) (q (w 0x11d42428269047e 0x15a044c449000e 0x70c2b4816d09ba 0x4c418e808907d6) (w 0xe3422640578892 0x21c0f781b70892 0x15e003805706e6 0x113a044c1310891))) (q (q (w 0x106c22f444d8202 0x5ec226441b890e 0x12a427e84a0889b 0xcaa226c17b089a) (w 0x3440f4807105d2 0x49e0ec8127039a 0x87c211833b08ba 0xc4c0938446839b)) (q (w 0x129c251849f0662 0xcfc19e84be824f 0x43c15a80d10652 0xf7c1ab83af06aa) (w 0x1224250836d0626 0x49c0e684a5093a 0x1c02b8269043e 0xa94080841a821f))))) (q (q (q (q (w 0x1124226817b098e 0x43e23a8057021e 0x49e1ef83a90b79 0x5ec0e6c269043e) (w 0xa96003836d0bc6 0xc7415ac5ad098d 0xbd40fe845085d3 0x11dc15282e904da)) (q (w 0xc74003800508ca 0x8bc2db42a5821e 0x1192174c113062e 0xe4c0bd82e9056a) (w 0x121c24c836d039a 0xc7400382a5093e 0x49a0e6c10f00ae 0xcd423241278462))) (q (q (w 0x49e0938460854b 0x5ec13482c90165 0x5ec15240b3871e 0x9ac1368425043e) (w 0x49c244836d0166 0x12841b68489000e 0xc7408781cd0952 0x17da003c08900ae)) (q (w 0x65413440578196 0x14f41c5408984a2 0x43e0c384fc8167 0x1122093c2c905f9) (w 0x1e00381878536 0x9041e5816909b9 0x9f40cc835c82d3 0x5a42f340938126)))) (q (q (q (w 0x1c224809307d6 0x12cc0b681ea8127 0x112404983eb0386 0x1472049c0070482) (w 0x93c13441698872 0x9460ce8268839b 0x11d417681010925 0x33c127826902f6)) (q (w 0x112400380fd00ae 0x104c244427d8126 0x5c4022861e854b 0x87c15282090212) (w 0x3740f58269034e 0xef407e80cf0332 0x1c13e8131063a 0x135a13ec4490126))) (q (q (w 0xb9c0f7827b01a2 0xa9617a844b010e 0x3f41d08629019d 0x113c043837305ca) (w 0x112413e8057054a 0x24e23a8093000e 0xa642638107019d 0x7a414580fd052e)) (q (w 0x16ac03b82a305ca 0xc7404983bd0592 0x1c224827d0262 0x59410b4007830e) (w 0x1262049c37903d6 0x41e080849f09fa 0x145a0c3c0510af5 0x10b213ec21b0492)))))) (q (q (q (q (q (w 0x48c28b428b8252 0xe7c10c427d84fa 0xbb4152846c852f 0xa8e23a829988de) (w 0x5ca0c3c383030d 0x164c14b42a581ba 0xad60ee859c852f 0x1b6036806f074d)) (q (w 0xbf2037c2bf0819 0x58a153c2ab054e 0x3ac2cd42ab81b2 0xafe081817281d7) (w 0xda172c4eb07b1 0xb9406e83db0206 0x6c07942e587d2 0xba6179841681e7))) (q (q (w 0xe3a02fc05f07b1 0x54c05c42af855e 0xc5e07c83328173 0xfd2194c1130419) (w 0x1442ef432b827a 0x7b4073839e8663 0x3bc1eb433583de 0xdce06e80f086bb)) (q (w 0xe861f481210bc1 0xe341dd809304d1 0x90e12382428127 0x47411e81950b81) (w 0x5d40798172848f 0x1c603881ca81e7 0xbc411983f50c1d 0xf8a0bac18f0316)))) (q (q (q (w 0x1102122c2450a12 0xcbe0b08163065e 0xbfa1d7c2eb082d 0xa5a1dec2fd007a) (w 0x6921e5c003014e 0x4a401b817900a2 0x9fc189832682f3 0xc9e132846a834b)) (q (w 0x5721ebc1b10419 0xecc1ef440d830a 0x4cc17f43b3844e 0xe41814133814a) (w 0x9a416982110b52 0x6dc0e181030bce 0xc0e1ec83db0032 0x15fc1c6819f00a9))) (q (q (w 0x1560db8303019e 0x324172803504cd 0x5e40a5829485cb 0xd400c838501c2) (w 0xd3413a837c8033 0xb9400c817987b6 0x11c200cc05503d2 0x156236846f034a)) (q (w 0x22c23680830151 0x150c23b4083873e 0xe1a0d2c4710117 0xce4142427582aa) (w 0x11941e58082850b 0x5c40818178852b 0x7a41ed8019058a 0x9f200cc0830252))))) (q (q (q (q (w 0xa540418211092a 0x5c2081c4650032 0x9f4081837304ce 0x4a40f482950422) (w 0x6623280190106 0x23e018830f011d 0x7041a4838707d6 0x640aa80830006)) (q (w 0x48c265410387b6 0x20c0db8103019e 0xb4a081c0830af2 0xe1c29183d904fa) (w 0x23c1f5855505fe 0x40c10881b70006 0x704041801902aa 0x20e0f780198386))) (q (q (w 0x50c0cf85fd0189 0x3240db857f04d6 0x23e1c68031047a 0x16002809308c9) (w 0xfa406781990549 0x141078449036e 0x16277803b011e 0xee067819906e5)) (q (w 0xf9c047c253049e 0x33c27c81cc8127 0x24c047836b0776 0x3f426d408f81fa) (w 0xcb2044c08908ae 0x17c2df81bb0642 0x41a049c0e907ee 0x11d40bd81650562)))) (q (q (q (w 0xf64134831f011e 0x16cc0ee81d90376 0x2241f481ef03da 0x11d4080846e8207) (w 0x5ec2fa410782f6 0x1862083c1070247 0x41c13481df07b2 0x9dc1684107861e)) (q (w 0xe4190836706fe 0xd4047832d02ce 0x21c004805f0126 0x40c06580890962) (w 0x3a41f480e10372 0xd608383f70376 0xfdc0ee83d9007d 0xd61878107006a))) (q (q (w 0xd601a80890075 0x112201cc0fb0be5 0x74274403b806a 0x3a41c283450006) (w 0x77c22182688007 0xd4c2a98168803b 0xfe0e681b7000a 0xc92041c08303d5)) (q (w 0x3342e6401b8036 0x22616182fe810f 0xca047c0e708c9 0xfdc0184033849e) (w 0x40e0c281608127 0x49a083c24b0ab9 0xedc1d14127861e 0x3ae1c280ea82cb))))))))) (q (q (q (q (q (q (q (q (w 0x119a044c30f0111 0xa6c232416789e6 0x5e6117837082d3 0xe4003c03b000d) (w 0x37423240398196 0x33c200805681bb 0x1a02bc00701fa 0x15c22441998b16)) (q (w 0x33a02bc1cd0bce 0x15c01c80fd0332 0x53c21840398892 0xfac0b5803f019e) (w 0xe4041800501f6 0x4c2002c00700ae 0x68a01cc449006a 0xd414d800500be))) (q (q (w 0xfe00380830892 0xe4263813504d1 0xfc2bb808305f6 0x1a400480070892) (w 0x2201cc1eb03de 0xc7401c80e700d6 0xfe22480350536 0xfc296801d07b1)) (q (w 0xe422480350536 0xd40988007000a 0xc2c033401d8892 0x14042a1403584e6) (w 0x17742384007800e 0x11dc185800708ae 0x1601d801d000a 0x5241f3400788ce)))) (q (q (q (w 0x484079401d8492 0xee0b384748073 0xfe23783c108e9 0x15e2d281510a55) (w 0x10fa02fc197030d 0x1a623580678326 0xda2079c3bf04ad 0x103a07dc3630bb6)) (q (w 0x3f618781270592 0xfe209ac2ad056d 0x82c104802f026e 0xbb403b846c805f) (w 0x11ac03382628293 0x44402682aa82a3 0x59e03d81ae8223 0x13fa01fc4e5007d))) (q (q (w 0xf4c05940cb8196 0xcaa0b5c201040a 0x61e1ef838f03a6 0xdd400281f508b1) (w 0x5ac2a5818708b6 0x5ae1d582f10a9a 0x11641f782c103c9 0x116c1fa800503a2)) (q (w 0x8ac27e8235027a 0xf041a18063062a 0x1324214842107aa 0xbb4178854d0a9e) (w 0x11841d5830702d6 0x9e013805c80c7 0x1762c384370765 0x105a09ec1f30a89))))) (q (q (q (q (w 0xc4c199416b8526 0x161c0b5826f06aa 0x62c244836d00ba 0x128427e8543031e) (w 0x135202ec489027a 0x80c13240e781ce 0x754130413d8302 0x5ae2c382350456)) (q (w 0x11aa05cc2d70171 0xe240ae4187800a 0x16ac239415d858e 0xf5c04c839a8327) (w 0x68413440998362 0x67e1d384728333 0x67a0d0c241069d 0x68e15e8311072a))) (q (q (w 0x6be11481ad0415 0x6de248837b0919 0xec2358067064d 0x6760ce826c80cf) (w 0x3dc0d881f3005d 0x3de14e85b8805f 0x119c0d885410415 0x6e6002842b08d2)) (q (w 0x93c1e185a707c5 0x16042f480c68383 0x8c4104815b0216 0x26c1f881c108ee) (w 0x13402784570372 0x10ac23481b1049a 0x1360028467039e 0x115c18581c108ed)))) (q (q (q (w 0x11cc0bd804d0182 0xb24239404d8b72 0x42e0dd8472809f 0x11ca0adc31b08e5) (w 0xe4c19041b9838e 0x7061c981ca8377 0x11ca0e3c3b708e5 0x70c23941cb859e)) (q (w 0x7160e284728387 0x11ca0e6c47f08e5 0xe4c2a341d189f6 0x77e2bb847283b3) (w 0x11ca0f2c56d08e5 0x142c23941e98b5e 0x7d62d0847283db 0x11ca101c59f08e5))) (q (q (w 0x1dc239420589a2 0x846259847280ef 0x11ca071c39301c5 0x1694239422f8a3e) (w 0x8f620084728463 0x17aa126c52708e5 0xe4c2b9424f8726 0x95e1d2847284a7)) (q (w 0x11ca133c34708e5 0xe4c072406b80d6 0x1b6036847281cb 0x157a093c12708e5) (w 0x59423942738726 0x9de1c9856082cb 0x21a00dc01b08e5 0x15c23940878726)))))) (q (q (q (q (q (w 0x3f607e847280af 0x11ca079c0f308e5 0x141423941498292 0x1c61c9807084fb) (w 0x132019c03308e5 0x16e4197404d8726 0xa7602782fe852b 0xb1a152c31306ad)) (q (w 0x10cc2e542ad8676 0xb060d883288563 0x8ba110c2210b0d 0x7a60f4806d80da) (w 0xbfc05380770405 0x80e027830f03d2 0x702141c283019d 0x86405a81db00ca))) (q (q (w 0xa2409081ba80cb 0x33c1f4817702e6 0x4b40dd40b581d2 0xa92096c009068a) (w 0x12d4241417386da 0x11ac01d84b482ef 0xfb4114822c8383 0x6c404e809b0b86)) (q (w 0x34e06980d70582 0x98a06bc2850a85 0x76e1158261083a 0x942062c0c50c4d) (w 0xfcc23b421989de 0x5ec0ca84fd019e 0xeec1c18471078e 0x13f41dc419589de)))) (q (q (q (w 0x9a41f9817b08ee 0xeec12380c5019e 0x3160ca821909de 0xeec06783f309b5) (w 0x15641c6845709de 0x65623480c5818a 0x15c410cc6050349 0x136a114c5970256)) (q (w 0x8a405184570ae2 0x20a114c30f08da 0x90c201401f803e 0x8b609c85908457) (w 0xf6a01cc0c90071 0xfa409581cd057e 0x92410d40c98192 0xfa409180388257))) (q (q (w 0xc3c10c846c8073 0x8f401880390247 0x48e11e81228073 0x14f2064c0c9019d) (w 0x15141d483df03e6 0x11a407a83d9044e 0x8f423580cf08ee 0x48c064846703be)) (q (w 0x77c23682eb0072 0x11aa01cc30f0062 0x119c1fa80050312 0x152064c1b1035a) (w 0x46407f80b506a2 0x79c1048467026e 0x2c014800d0192 0x402d805902f6))))) (q (q (q (q (w 0x26c04e80ad015e 0x8f42c5803102aa 0x2e2048469061e 0xfd410581390419) (w 0x1a006c1910192 0x894058846b09ee 0x2c0d7800d00b6 0xe6a003c469047a)) (q (w 0x26c0da81af076a 0x11c024800100de 0xebc2088435000e 0x115c1848469087e) (w 0xc3c23682eb047a 0x51c1ee81bd079e 0x1e054846c8003 0x672005c00104b5))) (q (q (w 0xc3c165400d8186 0xde42e740298102 0xc3c13e4047819e 0x47c0a680408093) (w 0x50c096810a8083 0x16cc070809300fe 0xb14074852301da 0x156018830f07d2)) (q (w 0xb740078551075d 0xa8408b400f80f6 0x10c12c80ba80b3 0x16e0ae82a48087) (w 0xe4425d8339002d 0x74c1498316802f 0x50403dc26304ca 0x118a040c391071e)))) (q (q (q (w 0x10c067406380c6 0x5c4232404380e6 0x24e18383ae80e7 0x4600880130045) (w 0x11b2009c11d08c9 0x69c0d1409b85de 0x27606c807503ce 0x32a054c22304c5)) (q (w 0x20c03f856b0baa 0x3a402a85b301c2 0x97c017405584b6 0x51a056c50d005f) (w 0x8ac20180cf0492 0x5ec05684690452 0xc40aa8351002e 0x33a056c25b0a46))) (q (q (w 0x86423483c3003a 0x79c0d381b107b2 0x1a4075834501a2 0x2b40dd801702f6) (w 0x11b423583e90a46 0x6f4187805508ce 0x119c007825b0062 0x6f412d803100aa)) (q (w 0xcb200ec30f08da 0xbac09a405581ca 0xd44187846d05aa 0x56401140ad803a) (w 0x11c416a85bb002e 0x171c1f4846b08de 0x151200ec01d015a 0x2017c563005e))))))) (q (q (q (q (q (q (w 0x156412d4001801a 0x742ac8000815b 0x6fa000c25b0062 0x431584770ab2) (w 0x600e825b0062 0x4074810b03d5 0x2be29a8574803b 0x15a058c00101e5)) (q (w 0x89c0ed40578002 0x33c0cb80f0816b 0x411e40bb81d2 0x32e0de81470193) (w 0x11a4235803b0a89 0xc400e80b108ee 0x40ef80cb04b6 0xbe405c83cc803b))) (q (q (w 0x95c1d0857d06ca 0x56c07d81210006 0xc4000830f07d2 0xc2001c0cf04b6) (w 0x1112057c25b015e 0x11dc17684890b62 0xc40c380bb015e 0x33c187846d04b6)) (q (w 0x2da057c0cb003a 0xfa405e8043087a 0x19c1f385db04b6 0x9641f3814f02a6) (w 0x172021c25b0062 0x11dc23c843b05da 0xc3c23680af0086 0x32c00e8003019e)))) (q (q (q (w 0x10e03485f48007 0x11a427880b508d5 0x402b8477079e 0xe001801d019e) (w 0xe00185230379 0x7600481c50095 0x72025c00103bd 0x96c258800100be)) (q (w 0x33c0cd8372803b 0x96c018804b003a 0x11ac0348562803b 0x32423b801d08d2) (w 0xe412d401d837a 0x6f400e80398002 0x1304067401d8006 0xfa402885370bf6))) (q (q (w 0xa0c02084c08097 0xadc0108045053e 0x12c005809f0b76 0xfa423782d50012) (w 0x1ac126830f08da 0x4001801d063a 0x96c01881bd0962 0xe0de80030072)) (q (w 0x1724004807f04cd 0xc400081c30516 0x6e40a2401d84b6 0x177c0cb80530b8a) (w 0x41f4811d0662 0x33c021825b0062 0x6f400081df0a46 0xc00e80390006))))) (q (q (q (q (w 0x3140054001837a 0xc405681bd001a 0xc62000c00104b6 0x40984003884e) (w 0x3603d83908017 0xc1c0ff83f505d1 0x860058464803b 0xe04018c00107d5)) (q (w 0x106054800c8073 0x161a021c2e103dd 0x1192022c60f0466 0x414d404b870a) (w 0x794153800880a3 0x1192029c001009e 0xea404c405780a2 0x17e000829880bb))) (q (q (w 0x98a033c2f1027d 0x39c2324069846e 0x1fe137813e80f7 0x2662c580e90ad5) (w 0xb204fc18f04c9 0xff414782930a86 0x7dc04f40a9880a 0x10e0218336813f)) (q (w 0x402781c706b9 0x2060408262815b 0x2be00083970a31 0x59410281cb0391) (w 0x2de0f4846c8163 0xe3c09d829306ed 0x87c0bd82090722 0x2e61ee826b04da)))) (q (q (q (w 0x9b4225809704f1 0x160403c809104d6 0x2c23280d903ce 0x2e40a384690362) (w 0xd44234846f0362 0x404240918072 0xaf42a484ec810b 0x2415482fd0602)) (q (w 0x21604280010052 0x105c1d6836f07e9 0x3541aa83990716 0x6c426c833b05e2) (w 0x25e234846f08ea 0x2ee04880b988e2 0x1ba05ec00106b9 0x11b42dd82eb0022))) (q (q (w 0xe741d482bd017a 0x136402c83550732 0x166234846f0362 0x1be04884710176) (w 0x170a04bc059012d 0x6c402884650a82 0x244238806f08d2 0x3f4299846c80a3)) (q (w 0xd44278846f00df 0xb7a05dc0510123 0x59c001807d013a 0x36413f80750222) (w 0xa401e400386a2 0x11b414e812700a6 0x11d4176812f0292 0x14e11e803d8002)))))) (q (q (q (q (q (w 0x31a03ac0510176 0xf442a783b102f2 0x694178836d0686 0x1f6234847508ee) (w 0x138c2ac81e901ad 0xacc21f810f08ca 0x1423b830b08ae 0x11c4028800107d6)) (q (w 0x12fa028c0bb00ea 0xa4c0c1817f0352 0x44c04584fd060e 0x11c4234805308ee) (w 0x14028846680a7 0x11bc1c0808480a3 0x11d4261806708da 0xef203ac3dd06a2))) (q (q (w 0x401483d90ace 0xb6c18a839c8053 0xbac20884070852 0x1d4014846d0a66) (w 0xd4405f84570612 0xc3422982ae8053 0xed203ac0ab0182 0x1e41cd850d03aa)) (q (w 0x9ec17182e7057a 0xc2413884070866 0x40d8807508ae 0xbd4236813108ca) (w 0xa422582ef05e6 0xd4423481b107ba 0x180414040298002 0x119422985b9004e)))) (q (q (q (w 0xbcc0058419080e 0x112c054843f05de 0x51c0fe83070182 0x1441a8802908ee) (w 0x5a406982948017 0x14406180bf08ae 0x2c238809708d2 0x44c02e40278002)) (q (w 0xa6c067846507c2 0x9c09783f30a46 0x2c2388469012e 0x140403e40278002) (w 0x2c2388027034a 0x2da013c0910017 0xc74005800505da 0x14a014c475004e))) (q (q (w 0xa414d8465004e 0x1192014c0010016 0x2c418e829b00a6 0xa401380050066) (w 0x2da014c0010016 0x11dc0fe844b05de 0x5a2019c31d000a 0x421f8477021e)) (q (w 0x11dc18584570182 0x2c02880290066 0xd6a005c02708e2 0x41ce82bd060a) (w 0xa60008300804f 0x174a019c00109e9 0x407740518002 0x17600082fe80a7))))) (q (q (q (q (w 0x105203ac0010545 0x4099407d8002 0x21609484648003 0x1192048c0e908c9) (w 0x5b4232409782de 0x2a606f8464813b 0x1192055c5c908c9 0xdc23240b183e2)) (q (w 0x2de1dd8464806f 0x119204ac09508c9 0xcd423240bb852e 0x60aa8000817b) (w 0x68205fc28b08c9 0x63423240c382aa 0x3260ca8464818b 0x119204cc09908c9))) (q (q (w 0x2c233405580aa 0x75c063400b800a 0x7e403f84110316 0xbc4132809f07aa) (w 0xd4419d800b08d6 0x2c01d846f08ea 0x11da03fc3dd03c2 0x11ac01d807f0a8a)) (q (w 0xee00581e108d2 0xf6c1ec856700a5 0x10bc015822c80a7 0x8c2015c4870c02) (w 0x11b203fc525043e 0x3640f3800f00a6 0x2c241848b0362 0xc245400f8c0e)))) (q (q (q (w 0x11b403f800b0906 0xec010800f015a 0x27c0f9802a8007 0x120c0bb81850a4a) (w 0x2c235400f8016 0xac01784768057 0xbe234800306a2 0xc015858d08ed)) (q (w 0x3e1a8802f001e 0xbe1a8806f093d 0x161c07e809308d9 0xbc2b1854503e6) (w 0x11a4015800f0006 0xa3c01640038072 0x2e2007c41f082e 0x164238402d8006))) (q (q (w 0x1262016c02d0006 0xac2017c4a100ce 0xee08a83fb0366 0x1532029c0570059) (w 0x2c0e040598526 0xc8c0c2804080cf 0x14c03383cf0056 0xb623481e1005a)) (q (w 0xe01680030079 0xf6001802d0479 0x11da020c07f08d5 0xc1c007403d807a) (w 0x158c1e78587016a 0xc016826103e6 0xac234803d044e 0x11dc05a84708007)))))))) (q (q (q (q (q (q (w 0xe0018466801f 0xac016c185002d 0x15402f403d8042 0x88420b405388ea) (w 0xd54057828d05ee 0xf3c238846f09b2 0x16a404a405585b2 0x24402180370bde)) (q (w 0x5c0bd80550096 0x11a403d81bb00a6 0x5e01e80030056 0xb5401180d10ad5) (w 0x11b42c5809908de 0x6ec0298471002e 0x16200bc003007a 0x63c23b808b02d6))) (q (q (w 0x5c23b822704c6 0xf4015847108d2 0x12200bc02b005a 0x11b423a82f50792) (w 0x5c001847505da 0xf3c11e800e8007 0x2c234846b0006 0xba2001c017007a)) (q (w 0x81c001400b860e 0x5e3158002801f 0x92c08382b501c5 0xdac0ec402b8006) (w 0x5d40fc4037854a 0x11ec24e845f0a5e 0xda01ec089006e 0x38c1e2846f0212)))) (q (q (q (w 0xac01e821307ca 0x11ac30c80030212 0x14ba015c3dd005e 0x5c0154037808a) (w 0xae00180130042 0x7e40c7820101b5 0x94c10f826304c2 0xc1b5836f048a)) (q (w 0xab429080150716 0x7e200ac3130676 0x5423d845f006e 0xc2f2847505e2) (w 0xac1ee802f08d6 0x1f200ac021002e 0x127c1b68359053e 0xaec0d380270626))) (q (q (w 0x12a2013c0030146 0x16d2015c49d02e6 0x1284251834109ce 0x5cc23b402f88fa) (w 0xf6185849e806f 0x11c40138063006e 0x27c30940278212 0x5cc1bd847b0916)) (q (w 0xbc01582f108ee 0xa013c109004e 0xcec0d2402b8816 0xac031848f007a) (w 0xae0108015004e 0xf61bd8481036d 0x18c235823908ed 0xf410f821b0146))))) (q (q (q (q (w 0x11d4001802f004e 0x5601080150056 0x165c10e807100b9 0x32400a40278006) (w 0xdc237402b801e 0xf611d8002805f 0xa021c1250005 0x2940014045814e)) (q (w 0x14e05180028097 0xa02ac2150005 0x85c0014059847e 0x17e10d800280bb) (w 0xa031c21d0005 0x4c00140678386 0x1be04280028027 0xa03dc2410005))) (q (q (w 0x924001407f841e 0x2261098002810b 0xa045c5090005 0xcc00140918ade) (w 0x24e0f680028067 0xa04ac5a30005 0x179c001409983ea 0x2961bc80028147)) (q (w 0xa053c5130005 0x3c08d40ad8422 0x2d62778002815f 0xa05cc51b0005) (w 0x1f400140bb8176 0x2f605e800280fb 0xa065c2530005 0x400140d18bfa)))) (q (q (q (w 0x2fe05f80028003 0xa041c0830005 0x9dc00140198032 0x6e00d800281a7) (w 0xa043c0870005 0x30c00140d58b2e 0x31606280028187 0x322032c0650005)) (q (w 0x7c001400f801e 0x3260958002803f 0x11c2001c0470005 0x22401440478042) (w 0xd6c1b5829f07ce 0x4242378313054a 0x424023802f008e 0x87c0548150805f))) (q (q (w 0x242c580cb019e 0x21c01380450096 0x21e0298146808f 0xac0178047004e) (w 0x1541174015802a 0x5430c80278326 0xf92015c021063a 0xbe0e3820500fe)) (q (w 0x1e416f85430599 0xd2c0828287004a 0x72c00483db0672 0x27403f819f057a) (w 0xc423880b7012e 0xbc04c80cf08da 0xc7403780270026 0x76c19e8612804b)))))) (q (q (q (q (q (w 0x11dc23881a508d6 0x3d41e7802508de 0x4c0178099019e 0x54010802b063a) (w 0x9e18e8202804b 0x84013823d0c31 0x84013402b802a 0x2d421d4027802a)) (q (w 0x11d402f821f03f2 0xbe2368479010e 0x11dc23881db08d5 0xf3c02f821f001e) (w 0xac013802f010e 0x3e00a8021004a 0x214001401580ea 0x9606e80828007))) (q (q (w 0x12c05d84af019d 0x94009801f018a 0xd2009c00f002a 0x2405880ab0006) (w 0x18c05f804b004a 0x4c01280d100ba 0x20a001c00f002a 0x9405280c9049e)) (q (w 0x7c02280bc803f 0x5400180190026 0x6c0394003801e 0x974004814b011e) (w 0x1ac056824d017e 0x34400180670126 0xc7400a80250026 0xe00780050042)))) (q (q (q (w 0x26237803708e1 0xf92007c27304d1 0xa009c0cb0116 0xd84014400380ae) (w 0xc01882750062 0x18c0388032802b 0x2ba00ac01501a6 0x6e09c801987fe)) (q (w 0x7e0d581f303c5 0x424237858f085d 0xc00a803d01aa 0x7dc00d840c8043) (w 0x6e0c28525096a 0x84237846b01b2 0xd440018015039e 0x774314402188ce))) (q (q (w 0x1802012c0cd0186 0xf4134817b009a 0x79c030839c804f 0x180400881150366) (w 0x9c2358185081a 0x1894156833f08ea 0x11bc23884d901b2 0xc0108467039e)) (q (w 0xa3c0594015802a 0xfc19d84d703f6 0x11dc06c802708ea 0x73c001846f08ce) (w 0x33c0cc84528043 0x4240448043085e 0x2d4065402788de 0xc0108467004e))))) (q (q (q (q (w 0x8dc00c4015802a 0x7c2928185013e 0x11bc23b846b01b2 0x119c001801506a2) (w 0x42400780b8802b 0x3e0b0816302f6 0xaac00781090129 0x33a007c07b01b2)) (q (w 0x11d42c581990122 0x16e412a844b05ea 0x1ec001846f001e 0x7c00d400f802a) (w 0x364007846b06a2 0x3e233800308de 0x36401182910a9d 0x1614004810d018e))) (q (q (w 0x189419f847709b2 0xc237800f08e2 0x99407c803a8013 0x189400881570a5e) (w 0x36400f805b021a 0x4a008c0d90206 0x424008846b00f6 0x11c426c80d900b6)) (q (w 0xc00483dd08de 0x32004c467001e 0x614050815f021a 0x5ec051400d8006) (w 0x94065810902be 0xc8c006846b00f6 0x3600184710012 0x3e001802d08d5)))) (q (q (q (w 0x3c01280f70145 0xe4233800d0006 0xe4004400d8012 0x51c14f807c8013) (w 0x192008c00d0572 0x51c02c80c100a6 0x242e8860308d6 0x442dc800d08ee)) (q (w 0x8d417440098006 0x4043038474801b 0x11ac0c2803908de 0x460018009000a) (w 0x11ac0c285f10101 0xc8c0018009000a 0x2413a80308013 0x982004c0030022))) (q (q (w 0x36183801d001a 0x60400e823504c1 0x4ba005c00b02fa 0x4600480030082) (w 0x11dc00580690019 0x112c235813d0022 0x13c028400b8006 0x1b2000c0050002)) (q (w 0x14404681d106be 0x2c002804900ee 0x1c0188009009e 0xc000800a800b) (w 0x112c04d80050012 0x51c00b800e8003 0x78001014e 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568861 : (runProg 5 (evenMask 217) (s2568861,get4 s2568861 0) p2568861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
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
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1407,Z3496,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z542,(R Z1770 u33 33),Z4049,Z542⟩,⟨(R u82 Z1008 82),(R (R (R u109 Z2326 109) u110 110) u125 125),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1187,(R u127 Z2843 127),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z129 65),Z1501,Z3697,(R u65 Z129 65)⟩,⟨(R u109 Z653 109),(R u39 Z1868 39),Z4160,(R u109 Z653 109)⟩,⟨Z1053,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1053,Z1053⟩,⟨Z1225,Z2948,Z1225,Z1225⟩⟩,⟨⟨Z244,Z1530,Z3902,Z244⟩,⟨Z817,(R (R (R Z2086 u33 33) u42 42) u45 45),Z817,Z817⟩,⟨(R u18 Z1094 18),Z2656,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1273,Z3001,Z1273,Z1273⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3959,(R u1 Z421 1)⟩,⟨Z950,Z2211,Z950,Z950⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2742,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1341,(R (R (R Z3224 u110 110) u125 125) u128 128),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1469 u31 31) u61 61) u157 157),Z3525,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z554,(R (R Z1794 u97 97) u103 103),Z4063,Z554⟩,⟨Z1023,(R u48 (R u46 Z2344 46) 48),Z1023,Z1023⟩,⟨Z1196,(R u56 Z2872 56),Z1196,Z1196⟩⟩,⟨⟨Z147,Z1506,Z3773,Z147⟩,⟨(R Z665 u79 79),(R u109 Z1898 109),Z4167,(R Z665 u79 79)⟩,⟨Z1063,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1063,Z1063⟩,⟨Z1236,Z2965,Z1236,Z1236⟩⟩,⟨⟨(R u39 Z307 39),Z1535,Z3918,(R u39 Z307 39)⟩,⟨(R u82 Z906 82),(R u109 Z2102 109),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),Z2682,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1282 u81 81),(R Z3015 u114 114),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3965 u15 15) u79 79),(R u65 Z446 65)⟩,⟨Z961,(R Z2222 u123 123),Z961,Z961⟩,⟨Z1159,(R Z2752 u125 125),Z1159,Z1159⟩,⟨Z1381,(R u127 Z3260 127),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1479,Z3635,(R u1 Z100 1)⟩,⟨(R u44 Z575 44),(R u34 Z1802 34),Z4078,(R u44 Z575 44)⟩,⟨Z1037,Z2488,Z1037,Z1037⟩,⟨(R u56 Z1201 56),(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R u1 Z213 1),Z1510,Z3823,(R u1 Z213 1)⟩,⟨(R u46 Z691 46),(R u98 Z1937 98),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R Z1070 u81 81),(R Z2641 u123 123),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1248,Z2978,Z1248,Z1248⟩⟩,⟨⟨Z329,Z1540,Z3935,Z329⟩,⟨Z917,(R Z2114 u97 97),Z917,Z917⟩,⟨(R u82 Z1120 82),Z2700,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u18 Z1293 18),(R u44 Z3085 44),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u42 42) u50 50),(R (R Z3976 u15 15) u79 79),(R u65 Z452 65)⟩,⟨(R Z966 u81 81),(R u48 (R u44 Z2240 44) 48),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1176 u95 95),Z2762,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3325,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1496 u95 95) u125 125),Z3644,(R u65 Z125 65)⟩,⟨Z618,(R u98 Z1829 98),Z4153,Z618⟩,⟨(R Z1046 u17 17),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1213,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1213,Z1213⟩⟩,⟨⟨(R u65 Z233 65),Z1516,Z3854,(R u65 Z233 65)⟩,⟨(R Z722 u110 110),(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u18 Z1081 18),Z2647,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1264,Z2994,Z1264,Z1264⟩⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z1546,Z3944,(R (R (R Z375 u16 16) u40 40) u136 136)⟩,⟨Z935,Z2170,Z935,Z935⟩,⟨Z1135,(R (R (R Z2724 u55 55) u61 61) u181 181),Z1135,Z1135⟩,⟨(R u82 Z1319 82),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4039,Z512⟩,⟨(R u18 Z985 18),(R u109 Z2317 109),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1181 u95 95),Z2787,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1401,Z3489,Z1401,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1411,Z3500,(R u65 Z24 65)⟩,⟨Z546,Z1782,Z4050,Z546⟩,⟨(R u82 Z1009 82),(R (R (R u109 Z2327 109) u110 110) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u56 Z1189 56),(R u127 Z2847 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1502,Z3726,(R u65 Z130 65)⟩,⟨(R u109 Z654 109),(R (R Z1877 u33 33) u45 45),Z4161,(R u109 Z654 109)⟩,⟨Z1057,Z2594,Z1057,Z1057⟩,⟨(R Z1231 u120 120),(R (R Z2959 u123 123) u125 125),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z287,Z1532,Z3913,Z287⟩,⟨Z820,(R u109 Z2091 109),Z820,Z820⟩,⟨(R u82 Z1103 82),(R u56 Z2665 56),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1274,Z3004,Z1274,Z1274⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3960,(R u1 Z426 1)⟩,⟨Z951,(R (R Z2217 u108 108) u123 123),Z951,Z951⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2747 u125 125),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z3225 u125 125) u128 128),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z3613,(R u1 Z90 1)⟩,⟨Z558,(R (R Z1795 u97 97) u103 103),Z4073,Z558⟩,⟨Z1025,(R u48 (R u46 Z2345 46) 48),Z1025,Z1025⟩,⟨(R u56 Z1197 56),(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u1 Z206 1),Z1507,Z3774,(R u1 Z206 1)⟩,⟨Z671,(R (R Z1901 u97 97) u103 103),Z671,Z671⟩,⟨Z1064,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1064,Z1064⟩,⟨Z1239,Z2966,Z1239,Z1239⟩⟩,⟨⟨(R u39 Z310 39),Z1536,(R (R Z3919 u15 15) u79 79),(R u39 Z310 39)⟩,⟨(R u82 Z907 82),(R u109 Z2103 109),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),Z2693,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1285 u81 81),(R Z3016 u114 114),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3966 u15 15) u79 79),(R u65 Z447 65)⟩,⟨Z962,(R u48 (R u44 Z2228 44) 48),Z962,Z962⟩,⟨Z1162,Z2753,Z1162,Z1162⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1481,Z3637,(R u1 Z101 1)⟩,⟨(R (R Z614 u92 92) u108 108),(R u44 (R u34 Z1813 34) 44),Z4118,(R (R Z614 u92 92) u108 108)⟩,⟨Z1038,Z2499,Z1038,Z1038⟩,⟨(R u56 Z1202 56),Z2912,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z226 65),Z1512,Z3847,(R u65 Z226 65)⟩,⟨Z700,(R u98 Z1943 98),Z700,Z700⟩,⟨(R Z1072 u81 81),(R Z2642 u123 123),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1251,(R (R Z2989 u42 42) u50 50),Z1251,Z1251⟩⟩,⟨⟨Z332,Z1541,Z3938,Z332⟩,⟨Z922,(R u98 Z2151 98),Z922,Z922⟩,⟨(R u82 Z1121 82),Z2710,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u18 Z1299 18),(R u44 Z3091 44),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z486,(R u98 Z1735 98),(R (R Z3978 u15 15) u79 79),Z486⟩,⟨(R Z967 u81 81),(R u48 (R u44 Z2241 44) 48),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1177 u95 95),(R u56 Z2767 56),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1395,Z3327,Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1497 u95 95) u125 125),Z3661,(R u65 Z126 65)⟩,⟨Z624,(R u98 Z1837 98),Z4155,Z624⟩,⟨(R Z1048 u17 17),Z2525,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1214,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z237 65),Z1527,Z3866,(R u65 Z237 65)⟩,⟨(R Z723 u110 110),(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u18 Z1083 18),(R u56 Z2652 56),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1265,Z2995,Z1265,Z1265⟩⟩,⟨⟨(R (R (R Z377 u16 16) u40 40) u136 136),Z1551,Z3946,(R (R (R Z377 u16 16) u40 40) u136 136)⟩,⟨(R Z938 u17 17),(R u44 Z2172 44),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1141,(R (R (R Z2726 u55 55) u61 61) u181 181),Z1141,Z1141⟩,⟨(R u82 Z1322 82),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z528,Z1746,Z4044,Z528⟩,⟨(R u82 Z997 82),(R u109 Z2320 109),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1182,Z2788,Z1182,Z1182⟩,⟨Z1403,Z3491,Z1403,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1412,Z3517,(R u65 Z25 65)⟩,⟨Z547,Z1792,Z4054,Z547⟩,⟨(R u82 Z1012 82),(R (R u109 Z2328 109) u125 125),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u56 Z1191 56),(R u127 Z2850 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z139,Z1503,Z3745,Z139⟩,⟨(R u109 Z663 109),(R u109 Z1886 109),Z4165,(R u109 Z663 109)⟩,⟨Z1058,Z2604,Z1058,Z1058⟩,⟨(R Z1234 u120 120),(R (R Z2960 u123 123) u125 125),(R Z1234 u120 120),(R Z1234 u120 120)⟩⟩,⟨⟨Z300,Z1533,Z3916,Z300⟩,⟨(R (R Z825 u79 79) u112 112),Z2093,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1107 82),(R Z2671 u50 50),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1277,Z3010,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R Z3963 u15 15) u79 79),(R u65 Z440 65)⟩,⟨Z952,(R (R Z2219 u108 108) u123 123),Z952,Z952⟩,⟨Z1156,(R Z2748 u125 125),Z1156,Z1156⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z3226 u110 110) u125 125) u128 128),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1473 u31 31) u61 61) u157 157),Z3632,(R u1 Z91 1)⟩,⟨(R Z559 u79 79),Z1799,Z4074,(R Z559 u79 79)⟩,⟨Z1027,(R u46 (R (R Z2354 u42 42) u45 45) 46),Z1027,Z1027⟩,⟨Z1199,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z1199,Z1199⟩⟩,⟨⟨(R u1 Z207 1),Z1508,Z3800,(R u1 Z207 1)⟩,⟨(R u46 Z680 46),(R u46 (R u34 Z1910 34) 46),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1065,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1065,Z1065⟩,⟨Z1242,Z2969,Z1242,Z1242⟩⟩,⟨⟨(R u39 Z316 39),Z1538,Z3929,(R u39 Z316 39)⟩,⟨(R u82 Z910 82),Z2106,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1114 82),(R (R Z2696 u114 114) u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1286 u81 81),(R Z3017 u114 114),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3970 u15 15) u79 79),(R u65 Z449 65)⟩,⟨Z963,(R u48 (R u44 Z2229 44) 48),Z963,Z963⟩,⟨Z1168,(R u56 Z2755 56),Z1168,Z1168⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3317,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1490,Z3639,(R u1 Z104 1)⟩,⟨(R (R Z615 u92 92) u108 108),(R u98 Z1826 98),Z4122,(R (R Z615 u92 92) u108 108)⟩,⟨Z1039,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1039,Z1039⟩,⟨Z1210,Z2932,Z1210,Z1210⟩⟩,⟨⟨(R u65 Z231 65),Z1513,Z3848,(R u65 Z231 65)⟩,⟨(R Z720 u110 110),(R u98 Z1950 98),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1074 u81 81),(R Z2645 u123 123),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1254,(R (R Z2991 u42 42) u50 50),Z1254,Z1254⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1542,Z3939,(R (R Z350 u79 79) u103 103)⟩,⟨Z926,(R u98 Z2152 98),Z926,Z926⟩,⟨Z1129,(R (R (R Z2721 u55 55) u61 61) u181 181),Z1129,Z1129⟩,⟨(R u18 Z1303 18),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z498,(R u98 Z1736 98),(R (R Z3979 u15 15) u79 79),Z498⟩,⟨Z970,(R u48 (R u44 Z2242 44) 48),Z970,Z970⟩,⟨(R Z1179 u95 95),(R u56 Z2768 56),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1398,Z3328,Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1499 u95 95) u125 125),Z3663,(R u65 Z127 65)⟩,⟨Z626,(R u98 Z1841 98),Z4156,Z626⟩,⟨Z1051,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1051,Z1051⟩,⟨Z1216,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z238 65),Z1528,Z3868,(R u65 Z238 65)⟩,⟨Z814,Z2064,Z814,Z814⟩,⟨(R u18 Z1087 18),(R u56 Z2653 56),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1268,Z2997,Z1268,Z1268⟩⟩,⟨⟨(R (R (R Z378 u16 16) u40 40) u136 136),Z1552,Z3950,(R (R (R Z378 u16 16) u40 40) u136 136)⟩,⟨Z948,(R u44 Z2179 44),Z948,Z948⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2736,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u82 Z1323 82),Z3177,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z532,(R u39 Z1751 39),Z4045,Z532⟩,⟨(R u82 Z999 82),(R (R (R u109 Z2323 109) u110 110) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1184,(R (R Z2802 u114 114) u120 120),Z1184,Z1184⟩,⟨Z1404,Z3493,Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1447,Z3521,(R u65 Z28 65)⟩,⟨Z548,(R (R Z1793 u97 97) u103 103),Z4059,Z548⟩,⟨(R Z1021 u92 92),(R u48 (R u46 Z2343 46) 48),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u56 Z1192 56),(R (R Z2855 u103 103) u120 120),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z146,Z1504,Z3756,Z146⟩,⟨(R u109 Z664 109),(R u109 Z1887 109),Z4166,(R u109 Z664 109)⟩,⟨Z1059,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1059,Z1059⟩,⟨Z1235,(R (R Z2964 u123 123) u125 125),Z1235,Z1235⟩⟩,⟨⟨(R u39 Z304 39),Z1534,Z3917,(R u39 Z304 39)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u109 Z2096 109),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1108 82),Z2681,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1280,(R Z3013 u114 114),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z443 65),Z1646,(R (R Z3964 u15 15) u79 79),(R u65 Z443 65)⟩,⟨Z960,(R (R Z2221 u108 108) u123 123),Z960,Z960⟩,⟨Z1158,(R Z2750 u125 125),Z1158,Z1158⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z3227 u110 110) u125 125) u128 128),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1478,Z3633,(R u1 Z99 1)⟩,⟨(R Z560 u79 79),(R u44 (R u34 Z1801 34) 44),Z4077,(R Z560 u79 79)⟩,⟨Z1032,(R u127 (R u109 Z2420 109) 127),Z1032,Z1032⟩,⟨(R u56 Z1200 56),(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨(R u1 Z211 1),Z1509,Z3813,(R u1 Z211 1)⟩,⟨(R u46 Z681 46),(R u46 (R u34 Z1922 34) 46),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1069,Z2627,Z1069,Z1069⟩,⟨Z1247,Z2972,Z1247,Z1247⟩⟩,⟨⟨(R u39 Z319 39),Z1539,Z3934,(R u39 Z319 39)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u109 Z2109 109),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1115 82),(R (R Z2699 u114 114) u120 120),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1288,Z3071,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1719 34),(R (R Z3975 u15 15) u79 79),(R u65 Z450 65)⟩,⟨(R Z964 u81 81),(R u48 (R u44 Z2230 44) 48),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1171,(R u56 Z2757 56),Z1171,Z1171⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3318,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1495 u95 95) u125 125),Z3641,(R u65 Z118 65)⟩,⟨(R (R Z616 u92 92) u108 108),(R u98 Z1828 98),Z4123,(R (R Z616 u92 92) u108 108)⟩,⟨Z1043,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1043,Z1043⟩,⟨Z1211,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z232 65),Z1515,Z3849,(R u65 Z232 65)⟩,⟨(R Z721 u110 110),(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u18 Z1077 18),(R Z2646 u123 123),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1262,Z2992,Z1262,Z1262⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1545,(R (R Z3940 u15 15) u79 79),(R (R Z351 u79 79) u103 103)⟩,⟨Z934,(R u98 Z2163 98),Z934,Z934⟩,⟨Z1132,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1132,Z1132⟩,⟨(R u18 Z1306 18),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1739 98),(R (R Z3980 u15 15) u79 79),(R Z510 u66 66)⟩,⟨(R u18 Z981 18),(R u44 (R Z2247 u42 42) 44),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1180 u95 95),(R Z2778 u50 50),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1399,Z3488,Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1500,Z3670,(R u65 Z128 65)⟩,⟨(R u109 Z651 109),Z1852,Z4157,(R u109 Z651 109)⟩,⟨Z1052,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1052,Z1052⟩,⟨Z1222,Z2947,Z1222,Z1222⟩⟩,⟨⟨(R u65 Z239 65),Z1529,(R (R Z3897 u15 15) u79 79),(R u65 Z239 65)⟩,⟨Z815,Z2080,Z815,Z815⟩,⟨(R u18 Z1089 18),(R u56 Z2654 56),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1271,Z2998,Z1271,Z1271⟩⟩,⟨⟨Z402,Z1617,Z3955,Z402⟩,⟨Z949,(R (R (R Z2196 u47 47) u59 59) u171 171),Z949,Z949⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2738,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R u82 Z1332 82),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z541,(R u39 Z1763 39),Z4048,Z541⟩,⟨(R u82 Z1000 82),(R (R (R u109 Z2325 109) u110 110) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u56 Z1186 56),(R (R Z2805 u114 114) u120 120),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1406,Z3495,Z1406,Z1406⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568861 ok2568861)
